module

public import PaperLib.Probability.JumpDirichletHeatKernel.WeightedPoincare
public import PaperLib.Probability.JumpDirichletHeatKernel.ParabolicCylinder
public import PaperLib.Probability.JumpDirichletHeatKernel.TailCaccioppoli

/-!
# Moser Logarithmic ODE Weak-$L^1$ Tail Bounds

Establishes the Moser 1D logarithmic ODE weak-$L^1$ upper-tail estimates
`ProbabilityTheory.steklov_log_weak_l1_tails` on `harnackCylinderMinus gp` and
`harnackCylinderPlus gp`, supplying the distribution hypothesis of the Bombieri–Giusti lemma.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The indicator of a function that is continuous on an open set is measurable. -/
theorem measurable_indicator_of_continuousOn_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hpre : U.indicator f ⁻¹' s = (U ∩ f ⁻¹' s) ∪ (Uᶜ ∩ {x : X | (0 : ℝ) ∈ s}) := by
    ext x
    by_cases hx : x ∈ U
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [hpre]
  have h1 : IsOpen (U ∩ f ⁻¹' s) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxs⟩
    have hnhds : f ⁻¹' s ∈ 𝓝[U] x := (hf x hxU) (hs.mem_nhds hxs)
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hxU)] at hnhds
    exact Filter.inter_mem (hU.mem_nhds hxU) hnhds
  refine h1.measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ s
  · simp only [h0, ofPred_true, inter_univ]
    exact hU.measurableSet.compl
  · simp only [h0, ofPred_false, inter_empty]
    exact MeasurableSet.empty

section MoserLogWeakL1

/-- Abstract 1D Moser log-ODE weak-$L^1$ tail bound for the backward cylinder $Q_-(1)$. -/
private lemma moser_ode_tail_minus {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {a b τ c_M lam c_star S₀ : ℝ} {B : Set E}
    (hab : a ≤ b) (hB_meas : MeasurableSet B) (hB_fin : μ B ≠ ⊤) (hB_pos : 0 < μ.real B)
    (hτ : 0 < τ) (hcM : 0 < c_M) (hlam : 0 < lam)
    {g : ℝ → E → ℝ} (hg_meas : Measurable (Function.uncurry g))
    {W_η W_tilde W_tilde' : ℝ → ℝ}
    (hWt_deriv : ∀ t ∈ Icc a b, HasDerivAt W_tilde (W_tilde' t) t)
    (hWt'_cont : ContinuousOn W_tilde' (Icc a b))
    (hWt_ge : ∀ t ∈ Icc a b, c_star ≤ W_tilde t)
    (hshift : ∀ t ∈ Icc a b, W_tilde t - S₀ ≤ W_η t)
    (hint_g : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ (g t x - W_η t) ^ 2) B μ)
    (hdiff : ∀ t ∈ Icc a b,
      W_tilde' t + (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ ≤ 0) :
    (volume.prod μ).real ((Icc a b ×ˢ B) ∩ {ω | g ω.1 ω.2 < c_star - S₀ - lam}) ≤
      τ * μ.real B / (c_M * lam) := by
  let S := (Icc a b ×ˢ B) ∩ {ω : ℝ × E | g ω.1 ω.2 < c_star - S₀ - lam}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod hB_meas).inter (measurableSet_lt hg_meas measurable_const)
  let F : ℝ → ℝ := fun t ↦ (W_tilde t - c_star + lam)⁻¹
  let F' : ℝ → ℝ := fun t ↦ (-W_tilde' t) / (W_tilde t - c_star + lam) ^ 2
  have hdenom_pos : ∀ t ∈ Icc a b, 0 < W_tilde t - c_star + lam := fun t ht ↦ by
    linarith [hWt_ge t ht]
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ W_tilde s - c_star + lam) (W_tilde' t) t :=
      ((hWt_deriv t ht).sub_const c_star).add_const lam
    exact h1.inv (hdenom_pos t ht).ne'
  have hWt_cont : ContinuousOn W_tilde (Icc a b) :=
    fun t ht ↦ (hWt_deriv t ht).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Icc a b) :=
    hWt'_cont.neg.div (((hWt_cont.sub continuousOn_const).add continuousOn_const).pow 2)
      fun t ht ↦ (sq_pos_of_pos (hdenom_pos t ht)).ne'
  have hslice_le : ∀ t ∈ Icc a b,
      μ (Prod.mk t ⁻¹' S) ≤ ENNReal.ofReal ((τ * μ.real B / c_M) * F' t) := fun t ht ↦ by
    let At := {x ∈ B | g t x < c_star - S₀ - lam}
    have hpre : Prod.mk t ⁻¹' S = At := by
      ext x; simp [S, At, ht]
    rw [hpre]
    have hAt_meas : MeasurableSet At :=
      hB_meas.inter (measurableSet_lt (hg_meas.comp (measurable_const.prodMk measurable_id))
        measurable_const)
    have hAt_fin : μ At ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (sep_subset B _)) hB_fin.lt_top)
    have hcheb : μ.real At * (W_tilde t - c_star + lam) ^ 2 ≤
        ∫ x in B, (g t x - W_η t) ^ 2 ∂μ := by
      have h1 : ∫ _ in At, (W_tilde t - c_star + lam) ^ 2 ∂μ ≤
          ∫ x in At, (g t x - W_η t) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const hAt_fin)
          ((hint_g t ht).mono_set (sep_subset B _)) hAt_meas fun x hx ↦ by
          have hgap : W_tilde t - c_star + lam ≤ W_η t - g t x := by
            linarith [hshift t ht, hx.2]
          have hsq := pow_le_pow_left₀ (hdenom_pos t ht).le hgap 2
          rwa [show (W_η t - g t x) ^ 2 = (g t x - W_η t) ^ 2 by ring] at hsq
      have h2 : ∫ x in At, (g t x - W_η t) ^ 2 ∂μ ≤ ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
        setIntegral_mono_set (hint_g t ht) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (sep_subset B _).eventuallySubset
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans h2
    have hreal : μ.real At ≤ (τ * μ.real B / c_M) * F' t := by
      have hI_le : ∫ x in B, (g t x - W_η t) ^ 2 ∂μ ≤ (τ * μ.real B / c_M) * (-W_tilde' t) := by
        have hmul := mul_le_mul_of_nonneg_left (hdiff t ht)
          (div_nonneg (mul_pos hτ hB_pos).le hcM.le)
        have hcancel : (τ * μ.real B / c_M) * (c_M / (τ * μ.real B)) = 1 := by
          field_simp [hcM.ne', hτ.ne', hB_pos.ne']
        linarith [show (τ * μ.real B / c_M) *
            (W_tilde' t + (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ) =
            (τ * μ.real B / c_M) * W_tilde' t + ∫ x in B, (g t x - W_η t) ^ 2 ∂μ by
          rw [mul_add, ← mul_assoc, hcancel, one_mul]]
      have hd2 : 0 < (W_tilde t - c_star + lam) ^ 2 := sq_pos_of_pos (hdenom_pos t ht)
      rw [show (τ * μ.real B / c_M) * F' t =
          ((τ * μ.real B / c_M) * (-W_tilde' t)) / (W_tilde t - c_star + lam) ^ 2 by
        dsimp only [F']; ring]
      exact (le_div_iff₀ hd2).mpr (hcheb.trans hI_le)
    rw [← ENNReal.ofReal_toReal hAt_fin, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hF'_nn : ∀ t ∈ Icc a b, 0 ≤ F' t := fun t ht ↦ by
    have hI_nn : 0 ≤ ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
      setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
    have hWt'_le : W_tilde' t ≤ 0 := by
      have : 0 ≤ (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
        mul_nonneg (by positivity) hI_nn
      linarith [hdiff t ht]
    exact div_nonneg (neg_nonneg.mpr hWt'_le) (sq_nonneg _)
  have hftc : ∫ t in Icc a b, F' t ≤ lam⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hF_deriv t (by rwa [uIcc_of_le hab] at ht))
        ((hF'_cont.mono fun t ht ↦ by rwa [uIcc_of_le hab] at ht).intervalIntegrable)]
    dsimp only [F]
    have hFb : (W_tilde b - c_star + lam)⁻¹ ≤ lam⁻¹ :=
      inv_anti₀ hlam (by linarith [hWt_ge b ⟨hab, le_rfl⟩])
    have hFa : 0 ≤ (W_tilde a - c_star + lam)⁻¹ :=
      inv_nonneg.mpr (hdenom_pos a ⟨le_rfl, hab⟩).le
    linarith
  have hmeas_le : (volume.prod μ) S ≤ ENNReal.ofReal (τ * μ.real B / (c_M * lam)) := by
    rw [Measure.prod_apply hS_meas]
    have hzero : ∀ t, t ∉ Icc a b → μ (Prod.mk t ⁻¹' S) = 0 := fun t ht ↦ by
      have hemp : Prod.mk t ⁻¹' S = ∅ := by
        ext x; simp only [S, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
        intro h; exact ht h.1.1
      rw [hemp, measure_empty]
    have hcut : ∫⁻ t, μ (Prod.mk t ⁻¹' S) = ∫⁻ t in Icc a b, μ (Prod.mk t ⁻¹' S) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Icc a b
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht, hzero t ht]
    rw [hcut]
    calc ∫⁻ t in Icc a b, μ (Prod.mk t ⁻¹' S)
        ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ((τ * μ.real B / c_M) * F' t) :=
          setLIntegral_mono' measurableSet_Icc hslice_le
      _ = ENNReal.ofReal (∫ t in Icc a b, (τ * μ.real B / c_M) * F' t) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((continuousOn_const.mul hF'_cont).integrableOn_compact isCompact_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              mul_nonneg (by positivity) (hF'_nn t ht))).symm
      _ ≤ ENNReal.ofReal (τ * μ.real B / (c_M * lam)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          calc (τ * μ.real B / c_M) * ∫ t in Icc a b, F' t
              ≤ (τ * μ.real B / c_M) * lam⁻¹ :=
                mul_le_mul_of_nonneg_left hftc (by positivity)
            _ = τ * μ.real B / (c_M * lam) := by ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le

/-- Abstract 1D Moser log-ODE weak-$L^1$ tail bound for the forward cylinder $Q_+(1)$. -/
private lemma moser_ode_tail_plus {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {a b τ c_M lam c_star S₀ : ℝ} {B : Set E}
    (hab : a ≤ b) (hB_meas : MeasurableSet B) (hB_fin : μ B ≠ ⊤) (hB_pos : 0 < μ.real B)
    (hτ : 0 < τ) (hcM : 0 < c_M) (hlam : 0 < lam)
    {g : ℝ → E → ℝ} (hg_meas : Measurable (Function.uncurry g))
    {W_η W_tilde W_tilde' : ℝ → ℝ}
    (hWt_deriv : ∀ t ∈ Icc a b, HasDerivAt W_tilde (W_tilde' t) t)
    (hWt'_cont : ContinuousOn W_tilde' (Icc a b))
    (hWt_le : ∀ t ∈ Icc a b, W_tilde t ≤ c_star)
    (hshift : ∀ t ∈ Icc a b, W_η t ≤ W_tilde t + S₀)
    (hint_g : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ (g t x - W_η t) ^ 2) B μ)
    (hdiff : ∀ t ∈ Icc a b,
      W_tilde' t + (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ ≤ 0) :
    (volume.prod μ).real ((Icc a b ×ˢ B) ∩ {ω | c_star + S₀ + lam < g ω.1 ω.2}) ≤
      τ * μ.real B / (c_M * lam) := by
  let S := (Icc a b ×ˢ B) ∩ {ω : ℝ × E | c_star + S₀ + lam < g ω.1 ω.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod hB_meas).inter (measurableSet_lt measurable_const hg_meas)
  let F : ℝ → ℝ := fun t ↦ -((c_star - W_tilde t + lam)⁻¹)
  let F' : ℝ → ℝ := fun t ↦ (-W_tilde' t) / (c_star - W_tilde t + lam) ^ 2
  have hdenom_pos : ∀ t ∈ Icc a b, 0 < c_star - W_tilde t + lam := fun t ht ↦ by
    linarith [hWt_le t ht]
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ c_star - W_tilde s + lam) (-W_tilde' t) t :=
      ((hasDerivAt_const t c_star).sub (hWt_deriv t ht) |>.congr_deriv (zero_sub _)).add_const lam
    have h2 := (h1.inv (hdenom_pos t ht).ne').neg
    refine h2.congr_deriv ?_
    dsimp only [F']; ring
  have hWt_cont : ContinuousOn W_tilde (Icc a b) :=
    fun t ht ↦ (hWt_deriv t ht).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Icc a b) :=
    hWt'_cont.neg.div (((continuousOn_const.sub hWt_cont).add continuousOn_const).pow 2)
      fun t ht ↦ (sq_pos_of_pos (hdenom_pos t ht)).ne'
  have hslice_le : ∀ t ∈ Icc a b,
      μ (Prod.mk t ⁻¹' S) ≤ ENNReal.ofReal ((τ * μ.real B / c_M) * F' t) := fun t ht ↦ by
    let At := {x ∈ B | c_star + S₀ + lam < g t x}
    have hpre : Prod.mk t ⁻¹' S = At := by
      ext x; simp [S, At, ht]
    rw [hpre]
    have hAt_meas : MeasurableSet At :=
      hB_meas.inter (measurableSet_lt measurable_const
        (hg_meas.comp (measurable_const.prodMk measurable_id)))
    have hAt_fin : μ At ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (sep_subset B _)) hB_fin.lt_top)
    have hcheb : μ.real At * (c_star - W_tilde t + lam) ^ 2 ≤
        ∫ x in B, (g t x - W_η t) ^ 2 ∂μ := by
      have h1 : ∫ _ in At, (c_star - W_tilde t + lam) ^ 2 ∂μ ≤
          ∫ x in At, (g t x - W_η t) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const hAt_fin)
          ((hint_g t ht).mono_set (sep_subset B _)) hAt_meas fun x hx ↦
          pow_le_pow_left₀ (hdenom_pos t ht).le (by linarith [hshift t ht, hx.2]) 2
      have h2 : ∫ x in At, (g t x - W_η t) ^ 2 ∂μ ≤ ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
        setIntegral_mono_set (hint_g t ht) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (sep_subset B _).eventuallySubset
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans h2
    have hreal : μ.real At ≤ (τ * μ.real B / c_M) * F' t := by
      have hI_le : ∫ x in B, (g t x - W_η t) ^ 2 ∂μ ≤ (τ * μ.real B / c_M) * (-W_tilde' t) := by
        have hmul := mul_le_mul_of_nonneg_left (hdiff t ht)
          (div_nonneg (mul_pos hτ hB_pos).le hcM.le)
        have hcancel : (τ * μ.real B / c_M) * (c_M / (τ * μ.real B)) = 1 := by
          field_simp [hcM.ne', hτ.ne', hB_pos.ne']
        linarith [show (τ * μ.real B / c_M) *
            (W_tilde' t + (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ) =
            (τ * μ.real B / c_M) * W_tilde' t + ∫ x in B, (g t x - W_η t) ^ 2 ∂μ by
          rw [mul_add, ← mul_assoc, hcancel, one_mul]]
      have hd2 : 0 < (c_star - W_tilde t + lam) ^ 2 := sq_pos_of_pos (hdenom_pos t ht)
      rw [show (τ * μ.real B / c_M) * F' t =
          ((τ * μ.real B / c_M) * (-W_tilde' t)) / (c_star - W_tilde t + lam) ^ 2 by
        dsimp only [F']; ring]
      exact (le_div_iff₀ hd2).mpr (hcheb.trans hI_le)
    rw [← ENNReal.ofReal_toReal hAt_fin, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hF'_nn : ∀ t ∈ Icc a b, 0 ≤ F' t := fun t ht ↦ by
    have hI_nn : 0 ≤ ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
      setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
    have hWt'_le : W_tilde' t ≤ 0 := by
      have : 0 ≤ (c_M / (τ * μ.real B)) * ∫ x in B, (g t x - W_η t) ^ 2 ∂μ :=
        mul_nonneg (by positivity) hI_nn
      linarith [hdiff t ht]
    exact div_nonneg (neg_nonneg.mpr hWt'_le) (sq_nonneg _)
  have hftc : ∫ t in Icc a b, F' t ≤ lam⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hF_deriv t (by rwa [uIcc_of_le hab] at ht))
        ((hF'_cont.mono fun t ht ↦ by rwa [uIcc_of_le hab] at ht).intervalIntegrable)]
    dsimp only [F]
    have hFa : (c_star - W_tilde a + lam)⁻¹ ≤ lam⁻¹ :=
      inv_anti₀ hlam (by linarith [hWt_le a ⟨le_rfl, hab⟩])
    have hFb : 0 ≤ (c_star - W_tilde b + lam)⁻¹ :=
      inv_nonneg.mpr (hdenom_pos b ⟨hab, le_rfl⟩).le
    linarith
  have hmeas_le : (volume.prod μ) S ≤ ENNReal.ofReal (τ * μ.real B / (c_M * lam)) := by
    rw [Measure.prod_apply hS_meas]
    have hzero : ∀ t, t ∉ Icc a b → μ (Prod.mk t ⁻¹' S) = 0 := fun t ht ↦ by
      have hemp : Prod.mk t ⁻¹' S = ∅ := by
        ext x; simp only [S, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
        intro h; exact ht h.1.1
      rw [hemp, measure_empty]
    have hcut : ∫⁻ t, μ (Prod.mk t ⁻¹' S) = ∫⁻ t in Icc a b, μ (Prod.mk t ⁻¹' S) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Icc a b
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht, hzero t ht]
    rw [hcut]
    calc ∫⁻ t in Icc a b, μ (Prod.mk t ⁻¹' S)
        ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ((τ * μ.real B / c_M) * F' t) :=
          setLIntegral_mono' measurableSet_Icc hslice_le
      _ = ENNReal.ofReal (∫ t in Icc a b, (τ * μ.real B / c_M) * F' t) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((continuousOn_const.mul hF'_cont).integrableOn_compact isCompact_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              mul_nonneg (by positivity) (hF'_nn t ht))).symm
      _ ≤ ENNReal.ofReal (τ * μ.real B / (c_M * lam)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          calc (τ * μ.real B / c_M) * ∫ t in Icc a b, F' t
              ≤ (τ * μ.real B / c_M) * lam⁻¹ :=
                mul_le_mul_of_nonneg_left hftc (by positivity)
            _ = τ * μ.real B / (c_M * lam) := by ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le

/-- **Moser log weak-$L^1$ tail bounds on `harnackCylinderMinus gp` and `harnackCylinderPlus gp`**:
there exist constants $S_0 \ge 0$ and $A_{\mathrm{tail}} \ge 0$ depending only on `hsys` and `gp`
such that for every regularized Steklov heat-kernel solution $w(t, x) = u_h(t, x) + \varepsilon$,
there is a pivot $c_* \in \mathbb{R}$ for which both $\log(e^{c_* - S_0} w)$ on $Q_-(1)$ and
$\log(e^{-(c_* + S_0)} w^{-1})$ on $Q_+(1)$ satisfy weak-$L^1$ upper-tail bounds with constant
$A_{\mathrm{tail}}$. -/
theorem steklov_log_weak_l1_tails {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ S₀ ≥ (0 : ℝ), ∃ A_tail ≥ (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          let Qm := harnackCylinderMinus gp β α x₀ R 1
          let Qp := harnackCylinderPlus gp β α x₀ R 1
          ∃ c_star : ℝ,
            (∀ lam : ℝ, 0 < lam →
              (volume.prod volume).real
                  (Qm ∩ {ω | lam < Real.log (Real.exp (c_star - S₀) * w ω.1 ω.2)}) ≤
                A_tail * (volume.prod volume).real Qm / lam) ∧
            (∀ lam : ℝ, 0 < lam →
              (volume.prod volume).real
                  (Qp ∩ {ω | lam < Real.log (Real.exp (-(c_star + S₀)) * (w ω.1 ω.2)⁻¹)}) ≤
                A_tail * (volume.prod volume).real Qp / lam) := by
  have hadm := hsys.admissible
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  obtain ⟨C_log, hC_log, hLog⟩ := caccioppoli_log_weighted hsys
  obtain ⟨C_WP, hC_WP, hWP⟩ := exists_weighted_radialCutoff_poincare hadm
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  let M₀ : ℝ := C_log * (4 / (1 - gp.δ)) ^ 2 * (2 : ℝ) ^ d
  let c_M : ℝ := (32 * C_WP * (2 : ℝ) ^ d)⁻¹
  let S₀ : ℝ := M₀ * gp.bPlus
  let A_tail : ℝ := (c_M * gp.cVolLo d)⁻¹
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have hcM_pos : 0 < c_M := by dsimp only [c_M]; positivity
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg hM₀_pos.le gp.bPlus_pos.le
  have hA_nn : 0 ≤ A_tail := inv_nonneg.mpr (mul_pos hcM_pos (gp.cVolLo_pos d)).le
  refine ⟨S₀, hS₀_nn, A_tail, hA_nn,
    fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star ↦ ?_⟩
  dsimp only
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let Qm := harnackCylinderMinus gp β α x₀ R 1
  let Qp := harnackCylinderPlus gp β α x₀ R 1
  let τ : ℝ := stableLikeScale β α R
  let r₁ : ℝ := gp.rHi * R
  let ρ₁ : ℝ := ((3 + gp.δ) / 4) * R
  let t_a : ℝ := gp.aMinus 1 * τ
  let t_b : ℝ := gp.bPlus * τ
  let t_mid : ℝ := gp.tMid * τ
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hr₁_pos : 0 < r₁ := mul_pos gp.rHi_pos hR
  have hr₁_lt_ρ₁ : r₁ < ρ₁ := by
    have h1 : gp.rHi < (3 + gp.δ) / 4 := by rw [HarnackParams.rHi_def]; linarith [gp.hδ₁]
    exact mul_lt_mul_of_pos_right h1 hR
  have hρ₁_lt_R : ρ₁ < R := by
    have h1 : (3 + gp.δ) / 4 < 1 := by linarith [gp.hδ₁]
    simpa only [one_mul] using mul_lt_mul_of_pos_right h1 hR
  have hρ₁_pos : 0 < ρ₁ := hr₁_pos.trans hr₁_lt_ρ₁
  have hρ₁_half : ρ₁ / 2 ≤ r₁ := by
    have h1 : (3 + gp.δ) / 8 ≤ gp.rHi := by rw [HarnackParams.rHi_def]; linarith [gp.hδ₀]
    have h2 := mul_le_mul_of_nonneg_right h1 hR.le
    dsimp only [ρ₁, r₁]; linarith
  have hta_pos : 0 < t_a := mul_pos gp.aMinus_one_pos hτ_pos
  have hbm_le_mid : gp.bMinus 1 * τ ≤ t_mid :=
    mul_le_mul_of_nonneg_right gp.bMinus_one_le_tMid hτ_pos.le
  have hmid_le_ap : t_mid ≤ gp.aPlus 1 * τ :=
    mul_le_mul_of_nonneg_right gp.tMid_le_aPlus_one hτ_pos.le
  have hta_le_bm : t_a ≤ gp.bMinus 1 * τ :=
    mul_le_mul_of_nonneg_right
      (by linarith [gp.bMinus_sub_aMinus_ge (by norm_num : (1 / 2 : ℝ) ≤ 1), gp.γt_pos])
      hτ_pos.le
  have hap_le_tb : gp.aPlus 1 * τ ≤ t_b :=
    mul_le_mul_of_nonneg_right
      (by linarith [gp.bPlus_sub_aPlus_ge (by norm_num : (1 / 2 : ℝ) ≤ 1), gp.γt_pos])
      hτ_pos.le
  have htab : t_a ≤ t_b := (hta_le_bm.trans hbm_le_mid).trans (hmid_le_ap.trans hap_le_tb)
  have hlog := hLog hD hr₁_pos hr₁_lt_ρ₁ hρ₁_lt_R hball hs₀ hh hta_pos htab hε hx_star
  dsimp only at hlog
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r₁ ρ₁
  let L : ℝ → ℝ := fun t ↦ ∫ x in Metric.ball x₀ ρ₁,
    η x ^ 2 * (-(w t x)⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x
  let W_vol : ℝ := ∫ x in Metric.ball x₀ ρ₁, η x ^ 2
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁_lt_ρ₁).continuous.measurable
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦ by
    have hb := radialCutoff_bounds x₀ r₁ ρ₁ x; exact ⟨sq_nonneg _, by nlinarith [hb.1, hb.2]⟩
  have hη2_int : IntegrableOn (fun x ↦ η x ^ 2) (Metric.ball x₀ ρ₁) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne (C := (1 : ℝ))).mono'
      (hη_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hη2_bd x).1]; exact (hη2_bd x).2)
  have hvol_r₁_pos : 0 < volume.real (Metric.ball x₀ r₁) := by
    rw [volume_real_ball_eq d x₀ hr₁_pos]; have := volume_real_unitBall_pos d; positivity
  have hvol_ρ₁_le :
      volume.real (Metric.ball x₀ ρ₁) ≤ (2 : ℝ) ^ d * volume.real (Metric.ball x₀ r₁) := by
    rw [volume_real_ball_eq d x₀ hρ₁_pos, volume_real_ball_eq d x₀ hr₁_pos]
    have h1 : ρ₁ ^ d ≤ (2 * r₁) ^ d := pow_le_pow_left₀ hρ₁_pos.le (by linarith) d
    rw [mul_pow (2 : ℝ) r₁ d] at h1
    have := mul_le_mul_of_nonneg_right h1 (volume_real_unitBall_pos d).le
    linarith [show (2 : ℝ) ^ d * r₁ ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      (2 : ℝ) ^ d *
        (r₁ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) by ring]
  have hW_ge_r₁ : volume.real (Metric.ball x₀ r₁) ≤ W_vol := by
    rw [show volume.real (Metric.ball x₀ r₁) = ∫ _ in Metric.ball x₀ r₁, (1 : ℝ) by
      rw [setIntegral_const, smul_eq_mul, mul_one]]
    calc ∫ _ in Metric.ball x₀ r₁, (1 : ℝ)
        ≤ ∫ x in Metric.ball x₀ r₁, η x ^ 2 :=
          setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (hη2_int.mono_set (Metric.ball_subset_ball hr₁_lt_ρ₁.le))
            Metric.isOpen_ball.measurableSet fun x hx ↦ by
            rw [Metric.mem_ball, dist_eq_norm] at hx
            dsimp only [η]
            rw [radialCutoff_eq_one hr₁_lt_ρ₁ hx.le, one_pow]
      _ ≤ W_vol :=
          setIntegral_mono_set hη2_int (ae_of_all _ fun x ↦ (hη2_bd x).1)
            (Metric.ball_subset_ball hr₁_lt_ρ₁.le).eventuallySubset
  have hW_le_ρ₁ : W_vol ≤ volume.real (Metric.ball x₀ ρ₁) := by
    rw [show volume.real (Metric.ball x₀ ρ₁) = ∫ _ in Metric.ball x₀ ρ₁, (1 : ℝ) by
      rw [setIntegral_const, smul_eq_mul, mul_one]]
    exact setIntegral_mono_on hη2_int (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      Metric.isOpen_ball.measurableSet fun x _ ↦ (hη2_bd x).2
  have hW_pos : 0 < W_vol := hvol_r₁_pos.trans_le hW_ge_r₁
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ -Real.log (w t x)
  let g_ind : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (Ioi (0 : ℝ) ×ˢ D).indicator (fun q ↦ -Real.log (w q.1 q.2)) (t, x)
  let W_η : ℝ → ℝ := fun t ↦ W_vol⁻¹ * ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * g t x
  let W_tilde : ℝ → ℝ := fun t ↦ W_η t - (M₀ / τ) * (t - t_mid)
  let W_tilde' : ℝ → ℝ := fun t ↦ W_vol⁻¹ * L t - M₀ / τ
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hw_pos : ∀ t x, 0 < t → 0 < w t x := fun t x ht ↦ by
    have hnn := steklovHeatKernel_nonneg hpD hs₀ hh ht x_star x
    dsimp only [w]; linarith
  have hg_ind_eq : ∀ t ∈ Icc t_a t_b, ∀ x ∈ Metric.ball x₀ ρ₁, g_ind t x = g t x :=
    fun t ht x hx ↦ by
      dsimp only [g_ind, g]
      exact Set.indicator_of_mem (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ D from
        ⟨hta_pos.trans_le ht.1, hball (Metric.ball_subset_ball hρ₁_lt_R.le hx)⟩) _
  have hg_ind_meas : Measurable (Function.uncurry g_ind) := by
    have hw_cont_open : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2)
        (Ioi (0 : ℝ) ×ˢ D) :=
      (continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).add continuousOn_const
    have hg_cont_open : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ -Real.log (w q.1 q.2))
        (Ioi (0 : ℝ) ×ˢ D) :=
      (hw_cont_open.log fun q hq ↦ (hw_pos q.1 q.2 hq.1).ne').neg
    exact measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod hD) hg_cont_open
  have hWt_deriv : ∀ t ∈ Icc t_a t_b, HasDerivAt W_tilde (W_tilde' t) t := fun t ht ↦ by
    have h1 : HasDerivAt W_η (W_vol⁻¹ * L t) t := (hlog.2 t ht).1.const_mul W_vol⁻¹
    have h2 : HasDerivAt (fun s ↦ (M₀ / τ) * (s - t_mid)) (M₀ / τ) t :=
      (((hasDerivAt_id t).sub_const t_mid).const_mul (M₀ / τ)).congr_deriv (by ring)
    exact h1.sub h2
  have hWt'_cont : ContinuousOn W_tilde' (Icc t_a t_b) :=
    (continuousOn_const.mul hlog.1).sub continuousOn_const
  have hg_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2)
      (Icc t_a t_b ×ˢ Metric.closedBall x₀ ρ₁) := by
    have hsub : Icc t_a t_b ×ˢ Metric.closedBall x₀ ρ₁ ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
      ⟨hta_pos.trans_le hq.1.1, hball (Metric.closedBall_subset_ball hρ₁_lt_R hq.2)⟩
    have hw_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2)
        (Icc t_a t_b ×ˢ Metric.closedBall x₀ ρ₁) :=
      ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hsub).add continuousOn_const
    exact (hw_cont.log fun q hq ↦ (hw_pos q.1 q.2 (hta_pos.trans_le hq.1.1)).ne').neg
  have hg_sq_int : ∀ t ∈ Icc t_a t_b,
      IntegrableOn (fun x ↦ g_ind t x ^ 2) (Metric.ball x₀ ρ₁) volume := fun t ht ↦ by
    have hc : ContinuousOn (fun x ↦ g t x ^ 2) (Metric.closedBall x₀ ρ₁) :=
      ((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hx⟩).pow 2)
    exact ((hc.integrableOn_compact (μ := volume) (isCompact_closedBall x₀ ρ₁)).mono_set
      Metric.ball_subset_closedBall).congr_fun
      (fun x hx ↦ by rw [hg_ind_eq t ht x hx]) Metric.isOpen_ball.measurableSet
  have hg_diff_int : ∀ t ∈ Icc t_a t_b,
      IntegrableOn (fun x ↦ (g_ind t x - W_η t) ^ 2) (Metric.ball x₀ r₁) volume := fun t ht ↦ by
    have hc : ContinuousOn (fun x ↦ (g t x - W_η t) ^ 2) (Metric.closedBall x₀ ρ₁) :=
      (((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hx⟩).sub continuousOn_const).pow 2)
    exact ((hc.integrableOn_compact (μ := volume) (isCompact_closedBall x₀ ρ₁)).mono_set
      ((Metric.ball_subset_ball hr₁_lt_ρ₁.le).trans Metric.ball_subset_closedBall)).congr_fun
      (fun x hx ↦ by rw [hg_ind_eq t ht x (Metric.ball_subset_ball hr₁_lt_ρ₁.le hx)])
      Metric.isOpen_ball.measurableSet
  have hdiff : ∀ t ∈ Icc t_a t_b,
      W_tilde' t + (c_M / (τ * volume.real (Metric.ball x₀ r₁))) *
        ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 ≤ 0 := fun t ht ↦ by
    have hlt := hlog.2 t ht
    have hgt_meas : Measurable (g_ind t) :=
      hg_ind_meas.comp (measurable_const.prodMk measurable_id)
    have hEq_sq : ∀ x ∈ Metric.ball x₀ ρ₁, ∀ y ∈ Metric.ball x₀ ρ₁,
        (g_ind t x - g_ind t y) ^ 2 = (Real.log (w t x) - Real.log (w t y)) ^ 2 :=
      fun x hx y hy ↦ by rw [hg_ind_eq t ht x hx, hg_ind_eq t ht y hy]; dsimp only [g]; ring
    have hE_int_g : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (η q.1 ^ 2) (η q.2 ^ 2) * (g_ind t q.1 - g_ind t q.2) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume) :=
      hlt.2.1.congr_fun (fun q hq ↦ by rw [hEq_sq q.1 hq.1 q.2 hq.2])
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
    have hpoinc := hWP x₀ hρ₁_pos hρ₁_half hr₁_lt_ρ₁ hgt_meas (hg_sq_int t ht) hE_int_g
    dsimp only at hpoinc
    have hW_eq : W_vol⁻¹ * ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * g_ind t x = W_η t := by
      congr 1
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [hg_ind_eq t ht x hx]
    rw [hW_eq] at hpoinc
    let E_t := ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
      min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
        stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)
    have hE_eq : ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
        min (η q.1 ^ 2) (η q.2 ^ 2) * (g_ind t q.1 - g_ind t q.2) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) = E_t :=
      setIntegral_congr_fun
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q hq ↦ by
        rw [hEq_sq q.1 hq.1 q.2 hq.2]
    rw [hE_eq] at hpoinc
    have hE_nn : 0 ≤ E_t :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
        fun q _ ↦ mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff q.1 q.2)
    have hr1_le_w : ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 ≤
        ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (g_ind t x - W_η t) ^ 2 := by
      have h1 : ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 =
          ∫ x in Metric.ball x₀ r₁, η x ^ 2 * (g_ind t x - W_η t) ^ 2 :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hx
          dsimp only [η]
          rw [radialCutoff_eq_one hr₁_lt_ρ₁ hx.le, one_pow, one_mul]
      have hint_w :
          IntegrableOn (fun x ↦ η x ^ 2 * (g_ind t x - W_η t) ^ 2) (Metric.ball x₀ ρ₁) volume := by
        have hc : ContinuousOn (fun x ↦ η x ^ 2 * (g t x - W_η t) ^ 2) (Metric.closedBall x₀ ρ₁) :=
          (((lipschitzWith_radialCutoff x₀ hr₁_lt_ρ₁).continuous.continuousOn.pow 2).mul
            (((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun x hx ↦ ⟨ht, hx⟩).sub continuousOn_const).pow 2))
        exact ((hc.integrableOn_compact (μ := volume) (isCompact_closedBall x₀ ρ₁)).mono_set
          Metric.ball_subset_closedBall).congr_fun
          (fun x hx ↦ by rw [hg_ind_eq t ht x hx]) Metric.isOpen_ball.measurableSet
      rw [h1]
      exact setIntegral_mono_set hint_w (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Metric.ball_subset_ball hr₁_lt_ρ₁.le).eventuallySubset
    have hsc_ρ : stableLikeScale β α ρ₁ ≤ τ :=
      stableLikeScale_le_of_le β hα₀ hα₂ hρ₁_pos hρ₁_lt_R.le
    have hinv_step : (stableLikeScale β α (ρ₁ - r₁))⁻¹ ≤ (4 / (1 - gp.δ)) ^ 2 * τ⁻¹ := by
      have hsub_eq : ρ₁ - r₁ = ((1 - gp.δ) / 4) * R := by
        dsimp only [ρ₁, r₁]; rw [HarnackParams.rHi_def]; ring
      have hsub_pos : 0 < ρ₁ - r₁ := sub_pos.mpr hr₁_lt_ρ₁
      have hsub_le : ρ₁ - r₁ ≤ R := by linarith
      have h1 := inv_stableLikeScale_le_of_le β hα₀ hα₂ hsub_pos hsub_le
      have hratio : R / (ρ₁ - r₁) = 4 / (1 - gp.δ) := by
        rw [hsub_eq]; field_simp [hR.ne', h1mδ.ne']
      rwa [hratio] at h1
    have hvol_ratio : W_vol⁻¹ * volume.real (Metric.ball x₀ ρ₁) ≤ (2 : ℝ) ^ d := by
      rw [inv_mul_le_iff₀ hW_pos, mul_comm]
      exact hvol_ρ₁_le.trans (mul_le_mul_of_nonneg_left hW_ge_r₁ (pow_nonneg zero_le_two d))
    have hRHS_le : W_vol⁻¹ * ((C_log / stableLikeScale β α (ρ₁ - r₁)) *
        volume.real (Metric.ball x₀ ρ₁)) ≤ M₀ / τ := by
      calc W_vol⁻¹ * ((C_log / stableLikeScale β α (ρ₁ - r₁)) * volume.real (Metric.ball x₀ ρ₁))
          = C_log * (stableLikeScale β α (ρ₁ - r₁))⁻¹ *
              (W_vol⁻¹ * volume.real (Metric.ball x₀ ρ₁)) := by ring
        _ ≤ C_log * ((4 / (1 - gp.δ)) ^ 2 * τ⁻¹) * (2 : ℝ) ^ d := by
            have h1 := mul_le_mul_of_nonneg_left hinv_step hC_log.le
            exact mul_le_mul h1 hvol_ratio (by positivity) (by positivity)
        _ = M₀ / τ := by dsimp only [M₀]; ring
    have hE_lower : (c_M / (τ * volume.real (Metric.ball x₀ r₁))) *
          ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 ≤
        W_vol⁻¹ * ((1 / 32 : ℝ) * E_t) := by
      have hW_le_2r₁ : W_vol ≤ (2 : ℝ) ^ d * volume.real (Metric.ball x₀ r₁) :=
        hW_le_ρ₁.trans hvol_ρ₁_le
      have hinvW : ((2 : ℝ) ^ d * volume.real (Metric.ball x₀ r₁))⁻¹ ≤ W_vol⁻¹ :=
        inv_anti₀ hW_pos hW_le_2r₁
      have h1 : ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 ≤ C_WP * τ * E_t :=
        (hr1_le_w.trans hpoinc).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc_ρ hC_WP.le) hE_nn)
      calc (c_M / (τ * volume.real (Metric.ball x₀ r₁))) *
            ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2
          ≤ (c_M / (τ * volume.real (Metric.ball x₀ r₁))) * (C_WP * τ * E_t) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 : ℝ) ^ d * volume.real (Metric.ball x₀ r₁))⁻¹ * ((1 / 32 : ℝ) * E_t) := by
            dsimp only [c_M]
            field_simp [hC_WP.ne', hτ_pos.ne', hvol_r₁_pos.ne',
              (pow_pos (zero_lt_two (α := ℝ)) d).ne']
        _ ≤ W_vol⁻¹ * ((1 / 32 : ℝ) * E_t) :=
            mul_le_mul_of_nonneg_right hinvW (by positivity)
    have hlog_div : W_vol⁻¹ * L t + W_vol⁻¹ * ((1 / 32 : ℝ) * E_t) ≤ M₀ / τ := by
      have hmul := mul_le_mul_of_nonneg_left hlt.2.2 (inv_nonneg.mpr hW_pos.le)
      rw [mul_add] at hmul
      exact hmul.trans hRHS_le
    dsimp only [W_tilde']; linarith
  have hWt_anti : AntitoneOn W_tilde (Icc t_a t_b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t_a t_b)
      (fun t ht ↦ (hWt_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hWt_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hWt_deriv t (interior_subset ht)).deriv]
    have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have hterm_nn : 0 ≤ (c_M / (τ * volume.real (Metric.ball x₀ r₁))) *
        ∫ x in Metric.ball x₀ r₁, (g_ind t x - W_η t) ^ 2 :=
      mul_nonneg (by positivity) hI_nn
    linarith [hdiff t (interior_subset ht)]
  let c_star : ℝ := W_tilde t_mid
  refine ⟨c_star, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hsub_Icc : Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ) ⊆ Icc t_a t_b :=
      Icc_subset_Icc le_rfl (hbm_le_mid.trans (hmid_le_ap.trans hap_le_tb))
    have hset_eq : Qm ∩ {ω | lam < Real.log (Real.exp (c_star - S₀) * w ω.1 ω.2)} =
        (Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ) ×ˢ Metric.ball x₀ r₁) ∩
          {ω | g_ind ω.1 ω.2 < c_star - S₀ - lam} := by
      ext ⟨t, x⟩
      simp only [Qm, harnackCylinderMinus_def, gp.rad_one, mem_inter_iff, mem_prod]
      refine and_congr_right fun hmem ↦ ?_
      change lam < Real.log (Real.exp (c_star - S₀) * w t x) ↔ g_ind t x < c_star - S₀ - lam
      have ht_pos : 0 < t := hta_pos.trans_le hmem.1.1
      rw [hg_ind_eq t (hsub_Icc hmem.1) x (Metric.ball_subset_ball hr₁_lt_ρ₁.le hmem.2),
        Real.log_mul (Real.exp_pos _).ne' (hw_pos t x ht_pos).ne', Real.log_exp]
      dsimp only [g]; constructor <;> intro h <;> linarith
    rw [hset_eq]
    have htail := moser_ode_tail_minus (S₀ := S₀) hta_le_bm Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball.measure_lt_top.ne hvol_r₁_pos hτ_pos hcM_pos hlam hg_ind_meas
      (fun t ht ↦ hWt_deriv t (hsub_Icc ht)) (hWt'_cont.mono hsub_Icc)
      (fun t ht ↦ hWt_anti (hsub_Icc ht) ⟨hta_le_bm.trans hbm_le_mid, hmid_le_ap.trans hap_le_tb⟩
        (ht.2.trans hbm_le_mid))
      (fun t ht ↦ by
        dsimp only [W_tilde, S₀]
        have hlen : t_mid - t ≤ gp.bPlus * τ := by
          have : t_mid ≤ t_b := hmid_le_ap.trans hap_le_tb
          linarith [hta_pos, ht.1]
        have hmul := mul_le_mul_of_nonneg_left hlen (div_nonneg hM₀_pos.le hτ_pos.le)
        have hcancel : M₀ / τ * (gp.bPlus * τ) = M₀ * gp.bPlus := by field_simp [hτ_pos.ne']
        have hneg : -(M₀ / τ * (t - t_mid)) = M₀ / τ * (t_mid - t) := by ring
        linarith)
      (fun t ht ↦ hg_diff_int t (hsub_Icc ht))
      (fun t ht ↦ hdiff t (hsub_Icc ht))
    have hQm_ge := harnackCylinderMinus_measureReal_ge gp β α x₀ hR (by norm_num : (1 / 2 : ℝ) ≤ 1)
    refine htail.trans ?_
    have h1 : τ * volume.real (Metric.ball x₀ r₁) ≤
        (gp.cVolLo d)⁻¹ * (volume.prod volume).real Qm := by
      rw [le_inv_mul_iff₀ (gp.cVolLo_pos d)]; exact hQm_ge
    calc τ * volume.real (Metric.ball x₀ r₁) / (c_M * lam)
        ≤ ((gp.cVolLo d)⁻¹ * (volume.prod volume).real Qm) / (c_M * lam) :=
          div_le_div_of_nonneg_right h1 (mul_pos hcM_pos hlam).le
      _ = A_tail * (volume.prod volume).real Qm / lam := by
          dsimp only [A_tail]; rw [mul_inv]; ring
  · have hsub_Icc : Icc (gp.aPlus 1 * τ) (gp.bPlus * τ) ⊆ Icc t_a t_b :=
      Icc_subset_Icc (hta_le_bm.trans (hbm_le_mid.trans hmid_le_ap)) le_rfl
    have hset_eq : Qp ∩ {ω | lam < Real.log (Real.exp (-(c_star + S₀)) * (w ω.1 ω.2)⁻¹)} =
        (Icc (gp.aPlus 1 * τ) (gp.bPlus * τ) ×ˢ Metric.ball x₀ r₁) ∩
          {ω | c_star + S₀ + lam < g_ind ω.1 ω.2} := by
      ext ⟨t, x⟩
      simp only [Qp, harnackCylinderPlus_def, gp.rad_one, mem_inter_iff, mem_prod]
      refine and_congr_right fun hmem ↦ ?_
      change lam < Real.log (Real.exp (-(c_star + S₀)) * (w t x)⁻¹) ↔
        c_star + S₀ + lam < g_ind t x
      have ht_pos : 0 < t :=
        (hta_pos.trans_le (hta_le_bm.trans (hbm_le_mid.trans hmid_le_ap))).trans_le hmem.1.1
      rw [hg_ind_eq t (hsub_Icc hmem.1) x (Metric.ball_subset_ball hr₁_lt_ρ₁.le hmem.2),
        Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr (hw_pos t x ht_pos)).ne',
        Real.log_exp, Real.log_inv]
      dsimp only [g]; constructor <;> intro h <;> linarith
    rw [hset_eq]
    have htail := moser_ode_tail_plus (S₀ := S₀) hap_le_tb Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball.measure_lt_top.ne hvol_r₁_pos hτ_pos hcM_pos hlam hg_ind_meas
      (fun t ht ↦ hWt_deriv t (hsub_Icc ht)) (hWt'_cont.mono hsub_Icc)
      (fun t ht ↦ hWt_anti ⟨hta_le_bm.trans hbm_le_mid, hmid_le_ap.trans hap_le_tb⟩ (hsub_Icc ht)
        (hmid_le_ap.trans ht.1))
      (fun t ht ↦ by
        dsimp only [W_tilde, S₀]
        have htmid_nn : 0 ≤ t_mid := (hta_pos.le.trans hta_le_bm).trans hbm_le_mid
        have hlen : t - t_mid ≤ gp.bPlus * τ := by linarith [ht.2, htmid_nn]
        have hmul := mul_le_mul_of_nonneg_left hlen (div_nonneg hM₀_pos.le hτ_pos.le)
        have hcancel : M₀ / τ * (gp.bPlus * τ) = M₀ * gp.bPlus := by field_simp [hτ_pos.ne']
        linarith)
      (fun t ht ↦ hg_diff_int t (hsub_Icc ht))
      (fun t ht ↦ hdiff t (hsub_Icc ht))
    have hQp_ge := harnackCylinderPlus_measureReal_ge gp β α x₀ hR (by norm_num : (1 / 2 : ℝ) ≤ 1)
    refine htail.trans ?_
    have h1 : τ * volume.real (Metric.ball x₀ r₁) ≤
        (gp.cVolLo d)⁻¹ * (volume.prod volume).real Qp := by
      rw [le_inv_mul_iff₀ (gp.cVolLo_pos d)]; exact hQp_ge
    calc τ * volume.real (Metric.ball x₀ r₁) / (c_M * lam)
        ≤ ((gp.cVolLo d)⁻¹ * (volume.prod volume).real Qp) / (c_M * lam) :=
          div_le_div_of_nonneg_right h1 (mul_pos hcM_pos hlam).le
      _ = A_tail * (volume.prod volume).real Qp / lam := by
          dsimp only [A_tail]; rw [mul_inv]; ring

end MoserLogWeakL1

end ProbabilityTheory
