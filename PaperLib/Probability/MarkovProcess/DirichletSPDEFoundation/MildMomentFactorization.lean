module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.WeightedMildEstimate
public import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Uniform $L^p$ Moment Bounds and Stochastic Factorization for Burgers Mild SPDEs

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

1. **Uniform $L^p$ supremum moment bound and compact factorization decomposition**
   (`PaperLib.ProbabilityTheory.mildSolution_moment_factorization_of_isSpectralEmbedding`):
   realization of Da Prato–Zabczyk's moment and factorization clause (`Theorem 7.5`) for weak
   mild Burgers SPDEs with linear-growth coefficients and basis-symmetric diffusion.

## Main declarations

- `PaperLib.ProbabilityTheory.mildSolution_moment_factorization_of_isSpectralEmbedding`
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Measurability, Kernel, and Stopped-Moment Localization Helpers -/

section Helpers

private lemma eqOn_Icc_of_rat {H : Type*} [TopologicalSpace H] [T2Space H]
    {T : ℝ} (hT : 0 < T) {f g : ℝ → H}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T → f (q : ℝ) = g (q : ℝ)) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using hrat 0 (by simp) (by simpa using hT.le)
  · have hex : ∀ n : ℕ, ∃ q : ℚ,
        max 0 (t - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t := fun n ↦
      exists_rat_btwn (max_lt ht_pos (sub_lt_self t (by positivity)))
    choose q hq1 hq2 using hex
    have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Icc 0 T := fun n ↦
      ⟨(le_max_left _ _).trans (hq1 n).le, (hq2 n).le.trans ht.2⟩
    have hlo_lim : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [one_div, sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
        (fun n ↦ (le_max_right _ _).trans (hq1 n).le) (fun n ↦ (hq2 n).le)
    have hq_nhds : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Icc 0 T] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall hq_mem)
    exact tendsto_nhds_unique ((hf t ht).tendsto.comp hq_nhds)
      (((hg t ht).tendsto.comp hq_nhds).congr (fun n ↦
        (hrat (q n) (hq_mem n).1 (hq_mem n).2).symm))

private lemma aestronglyMeasurable_comp_uncurry_Ioo {Ω H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} {f : ℝ → H → H} (hf : Measurable (Function.uncurry f))
    {X : ℝ≥0 → Ω → H} (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) :=
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  (hf.comp (measurable_id.prodMk ((hX_cont ω).comp
    continuous_real_toNNReal).measurable)).stronglyMeasurable.aestronglyMeasurable

private lemma isStronglyProgressiveOn_stopped_sigma {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {σ : ℝ → H → (H₀ →L[ℝ] H)} {e₀ : ℕ → H₀}
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    {X : ℝ≥0 → Ω → H} (hX_adapt : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    {τ : Ω → ℝ≥0} (hτ_meas : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) (j : ℕ) :
    IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0) (e₀ j)) := by
  rw [isStronglyProgressiveOn_iff]; intro u hu
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hX_prog := hX_adapt.isStronglyProgressive_of_continuous hX_cont
  have hfst : @Measurable (Iic u × Ω) ℝ (Subtype.instMeasurableSpace.prod (ℱ u)) _
      (fun p ↦ ((p.1 : ℝ≥0) : ℝ)) := NNReal.continuous_coe.measurable.comp
    (measurable_subtype_coe.comp (@measurable_fst (Iic u) Ω Subtype.instMeasurableSpace (ℱ u)))
  have hσ_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ u)]
      (fun p : Iic u × Ω ↦ σ ((p.1 : ℝ≥0) : ℝ) (X (p.1 : ℝ≥0) p.2) (e₀ j)) :=
    ((hσ_meas j).comp (hfst.prodMk (hX_prog u).measurable)).stronglyMeasurable
  rw [show (fun p : Iic u × Ω ↦
      (if (p.1 : ℝ≥0) ≤ τ p.2 then σ ((p.1 : ℝ≥0) : ℝ) (X (p.1 : ℝ≥0) p.2) else 0) (e₀ j)) =
      fun p : Iic u × Ω ↦ if (p.1 : ℝ≥0) ≤ τ p.2 then
        σ ((p.1 : ℝ≥0) : ℝ) (X (p.1 : ℝ≥0) p.2) (e₀ j) else 0 from funext fun p ↦ by
      split_ifs <;> simp]
  exact hσ_sm.ite (measurableSet_le_stopping_prod hu hτ_meas) stronglyMeasurable_zero

private lemma aestronglyMeasurable_stopped_growth {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ} (M_g : ℝ) {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    {τ : Ω → ℝ≥0} (hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    (∀ ω, AEStronglyMeasurable
      (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then M_g * (1 + ‖X s.toNNReal ω‖) else 0)
      (volume.restrict (Ioo 0 T))) ∧
    AEStronglyMeasurable
      (fun q : ℝ × Ω ↦ if q.1.toNNReal ≤ τ q.2 then M_g * (1 + ‖X q.1.toNNReal q.2‖) else 0)
      ((volume.restrict (Ioo 0 T)).prod P) := by
  have hX_prog := hX_adapt.isStronglyProgressive_of_continuous hX_cont
  refine ⟨fun ω ↦ ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ M_g * (1 + ‖X s.toNNReal ω‖)) :=
      continuous_const.mul (continuous_const.add
        ((hX_cont ω).comp continuous_real_toNNReal).norm)
    have hs : MeasurableSet {s : ℝ | s.toNNReal ≤ τ ω} :=
      (measurableSet_Iic (a := τ ω)).preimage continuous_real_toNNReal.measurable
    exact (hc.measurable.ite hs measurable_const).aestronglyMeasurable
  · let F₀ : Iic T.toNNReal × Ω → ℝ := fun p ↦
      if (p.1 : ℝ≥0) ≤ τ p.2 then M_g * (1 + ‖X (p.1 : ℝ≥0) p.2‖) else 0
    have hset : @MeasurableSet (Iic T.toNNReal × Ω)
        (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal))
        {p : Iic T.toNNReal × Ω | (p.1 : ℝ≥0) ≤ τ p.2} :=
      measurableSet_le_stopping_prod le_rfl hτ_meas
    have hF₀_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)] F₀ :=
      (stronglyMeasurable_const.mul (stronglyMeasurable_const.add (hX_prog T.toNNReal).norm)).ite
        hset stronglyMeasurable_zero
    have hF₀_m : @Measurable (Iic T.toNNReal × Ω) ℝ
        (Subtype.instMeasurableSpace.prod mΩ) _ F₀ :=
      hF₀_sm.measurable.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal)) le_rfl
    have hsub : @Measurable (ℝ × Ω) (Iic T.toNNReal) (borel ℝ |>.prod mΩ)
        Subtype.instMeasurableSpace
        (fun q ↦ ⟨min T.toNNReal q.1.toNNReal, min_le_left _ _⟩) :=
      (measurable_const.min (continuous_real_toNNReal.measurable.comp measurable_fst)).subtype_mk
    have hmap : @Measurable (ℝ × Ω) (Iic T.toNNReal × Ω)
        ((borel ℝ).prod mΩ) (Subtype.instMeasurableSpace.prod mΩ)
        (fun q ↦ (⟨min T.toNNReal q.1.toNNReal, min_le_left _ _⟩, q.2)) :=
      hsub.prodMk measurable_snd
    refine (hF₀_m.comp hmap).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with q hq1
    have hle : q.1.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal hq1.2.le
    simp [F₀, min_eq_right hle]

private lemma integral_Ioo_sub_rpow_exp_le {δ₁ p L T s : ℝ}
    (hδ₁ : δ₁ < 1) (hp : 0 ≤ p) (hL : 0 ≤ L) (hs : s ∈ Ioo (0 : ℝ) T) :
    ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)) ≤
      T ^ (1 - δ₁) / (1 - δ₁) := by
  have h1δ : 0 < 1 - δ₁ := sub_pos.mpr hδ₁
  have hsT : s ≤ T := hs.2.le
  have hint_ker : IntegrableOn (fun t ↦ (t - s) ^ (-δ₁)) (Ioo s T) volume := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - s)
      (by linarith : -1 < -δ₁)).comp_sub_right s)
    rw [zero_add, sub_add_cancel] at h1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mp h1).mono_set
      Ioo_subset_Ioc_self
  have hint_lhs : IntegrableOn (fun t ↦ (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)))
      (Ioo s T) volume := by
    refine hint_ker.mono'
      ((((measurable_id.sub measurable_const).pow_const (-δ₁)).mul
        (Real.measurable_exp.comp (measurable_const.mul
          (measurable_id.sub measurable_const)))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have hts : 0 ≤ t - s := sub_nonneg.mpr ht.1.le
    have hexp1 : Real.exp (-p * L * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hL) hts)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hts _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hts _) hexp1
  have hle : ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)) ≤
      ∫ t in Ioo s T, (t - s) ^ (-δ₁) := by
    refine setIntegral_mono_on hint_lhs hint_ker measurableSet_Ioo fun t ht ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr ht.1.le
    exact mul_le_of_le_one_right (Real.rpow_nonneg hts _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hL) hts))
  have heq : ∫ t in Ioo s T, (t - s) ^ (-δ₁) = (T - s) ^ (1 - δ₁) / (1 - δ₁) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsT,
      intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ r ^ (-δ₁)) s, sub_self,
      integral_rpow (Or.inl (by linarith : -1 < -δ₁)), Real.zero_rpow (by linarith), sub_zero]
    ring_nf
  refine hle.trans (heq.symm ▸ div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_nonneg.mpr hsT) (sub_le_self T hs.1.le) h1δ.le) h1δ.le)

private lemma mild_eq_ae_forall_Icc {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k}
    (htend : Tendsto ev atTop atTop) {e₀ : ℕ → H₀} {ϑ M_g T p : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {x₀ : H} {X : ℝ≥0 → Ω → H}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb_lg : HasLinearGrowth M_g bDrift) (hF_lg : HasLinearGrowth M_g FDrift)
    (hX_sol : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ x₀ X) :
    (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
    ∃ I : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (X s ω)) I ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
        X t.toNNReal ω =
          b.spectralSemigroupOp ev hev t x₀ +
          factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) t +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) t +
          I t.toNNReal ω := by
  obtain ⟨_, _, hX_cont, I, hI_conv, hX_eq⟩ := isBurgersWeakMildSolution_iff.mp hX_sol
  have hp1 : 1 < p := ((one_lt_div (sub_pos.mpr hϑ.2)).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hI_cont_all := (isMildStochasticConv_iff.mp hI_conv).2.1
  have hI_zero := (isMildStochasticConv_iff.mp hI_conv).2.2.1
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀ := by
    filter_upwards [hX_eq 0] with ω hω
    simpa [HilbertBasis.spectralSemigroupOp_zero, burgersConvOp_zero, hI_zero ω] using hω
  refine ⟨hX0, I, hI_conv, ?_⟩
  have hq_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      X (q : ℝ).toNNReal ω =
        b.spectralSemigroupOp ev hev (q : ℝ) x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) (q : ℝ) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (q : ℝ) +
        I (q : ℝ).toNNReal ω := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hX_eq (q : ℝ).toNNReal] with ω hω hq0 _
    rw [Real.coe_toNNReal _ hq0] at hω
    simpa only [factorizationOp_one_eq, neg_zero, zero_mul, Real.exp_zero, one_smul] using hω
  filter_upwards [hq_all] with ω hω
  have hf_cont : ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc 0 T) :=
    ((hX_cont ω).comp continuous_real_toNNReal).continuousOn
  have hsg_cont : ContinuousOn (fun t : ℝ ↦ b.spectralSemigroupOp ev hev t x₀) (Icc 0 T) :=
    ((continuous_spectralSemigroupOp_joint b ev hev).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hM_ω : ∃ C_ω : ℝ, 0 ≤ C_ω ∧ ∀ s ∈ Ioo 0 T, ‖X s.toNNReal ω‖ ≤ C_ω := by
    let C_ω := sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic T.toNNReal)
    have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
    have hbdd := (hcomp.image (hX_cont ω).norm).bddAbove
    refine ⟨C_ω, (norm_nonneg (X 0 ω)).trans (le_csSup hbdd ⟨0, by simp, rfl⟩), fun s hs ↦ ?_⟩
    exact le_csSup hbdd ⟨s.toNNReal, Real.toNNReal_le_toNNReal hs.2.le, rfl⟩
  obtain ⟨C_ω, _, hC_bd⟩ := hM_ω
  have hb_int : IntegrableOn (fun s ↦ ‖bDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume := by
    have hb_sm := ((aestronglyMeasurable_comp_uncurry_Ioo (T := T)
      hb_meas hX_cont ω).norm.aemeasurable.pow_const p).aestronglyMeasurable
    refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (M_g * (1 + C_ω)) ^ p) (Ioo 0 T) volume)).mono' hb_sm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnorm := (hasLinearGrowth_iff.mp hb_lg).2 s hs.1 (X s.toNNReal ω)
    have hle : ‖bDrift s (X s.toNNReal ω)‖ ≤ M_g * (1 + C_ω) :=
      hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC_bd s hs))
        (hasLinearGrowth_iff.mp hb_lg).1.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  have hF_int : IntegrableOn (fun s ↦ ‖FDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume := by
    have hF_sm := ((aestronglyMeasurable_comp_uncurry_Ioo (T := T)
      hF_meas hX_cont ω).norm.aemeasurable.pow_const p).aestronglyMeasurable
    refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (M_g * (1 + C_ω)) ^ p) (Ioo 0 T) volume)).mono' hF_sm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnorm := (hasLinearGrowth_iff.mp hF_lg).2 s hs.1 (X s.toNNReal ω)
    have hle : ‖FDrift s (X s.toNNReal ω)‖ ≤ M_g * (1 + C_ω) :=
      hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC_bd s hs))
        (hasLinearGrowth_iff.mp hF_lg).1.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  have hb_cont := continuousOn_factorizationOp b hev htend (p := p) (η := 1) (T := T) (lam := 0)
    hp1 (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) le_rfl hT le_rfl
    (aestronglyMeasurable_comp_uncurry_Ioo hb_meas hX_cont ω) hb_int
  have hF_cont := continuousOn_burgersConvOp b hev htend hϑ hp hT le_rfl
    (aestronglyMeasurable_comp_uncurry_Ioo hF_meas hX_cont ω) hF_int
  have hI_cont : ContinuousOn (fun t : ℝ ↦ I t.toNNReal ω) (Icc 0 T) :=
    ((hI_cont_all ω).comp continuous_real_toNNReal).continuousOn
  exact eqOn_Icc_of_rat hT hf_cont (((hsg_cont.add hb_cont).add hF_cont).add hI_cont) hω

private abbrev holderC1 (p L : ℝ) : ℝ :=
  (((p / (p - 1)) * L) ^ (-1 : ℝ) * Real.Gamma 1) ^ (p - 1)

private abbrev holderCTheta (p L ϑ : ℝ) : ℝ :=
  ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (((p / (p - 1)) * L) ^ (ϑ * (p / (p - 1)) - 1) *
      Real.Gamma (1 - ϑ * (p / (p - 1)))) ^ (p - 1)

private abbrev holderCEta (p L η : ℝ) : ℝ :=
  (((p / (p - 1)) * L) ^ ((1 - η) * (p / (p - 1)) - 1) *
    Real.Gamma (1 - (1 - η) * (p / (p - 1)))) ^ (p - 1)

private abbrev holderK₀ (T η r : ℝ) : ℝ :=
  T ^ (1 - (2 * η + r)) / (1 - (2 * η + r))

private abbrev holderCZ (M₀ p η r C₀ C_bdg T : ℝ) : ℝ :=
  C_bdg * (C₀ * M₀ ^ 2) ^ (p / 2) * (holderK₀ T η r) ^ (p / 2 - 1)

private lemma holderConvExponents {p ϑ η : ℝ} (hp : 1 < p) (hϑ : ϑ < 1)
    (hpϑ : 1 / (1 - ϑ) < p) (hη : 1 / p < η) :
    0 < p / (p - 1) ∧ ϑ * (p / (p - 1)) < 1 ∧ (1 - η) * (p / (p - 1)) < 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp_sub
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp_sub.ne']
  have hϑq : ϑ * q < 1 := by
    have h1 : ϑ < 1 - 1 / p := by
      have h2 := (div_lt_iff₀ (sub_pos.mpr hϑ)).mp hpϑ
      have h3 : 1 / p < 1 - ϑ := (div_lt_iff₀ hp0).mpr (by linarith)
      linarith
    have h2 : ϑ * q < (1 / q) * q := mul_lt_mul_of_pos_right (h1p ▸ h1) hq_pos
    rwa [one_div_mul_cancel hq_pos.ne'] at h2
  have hηq : (1 - η) * q < 1 := by
    have h1 : 1 - η < 1 - 1 / p := by linarith
    have h2 : (1 - η) * q < (1 / q) * q := mul_lt_mul_of_pos_right (h1p ▸ h1) hq_pos
    rwa [one_div_mul_cancel hq_pos.ne'] at h2
  exact ⟨hq_pos, hϑq, hηq⟩

private lemma holderConvConsts_nonneg {p L ϑ η : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p) (hη : 1 / p < η) :
    0 ≤ holderC1 p L ∧ 0 ≤ holderCTheta p L ϑ ∧ 0 ≤ holderCEta p L η := by
  obtain ⟨hq_pos, hϑq, hηq⟩ := holderConvExponents hp hϑ.2 hpϑ hη
  have hC1_nn : 0 ≤ holderC1 p L := by dsimp only [holderC1]; positivity
  have hCϑ_nn : 0 ≤ holderCTheta p L ϑ := by
    dsimp only [holderCTheta]
    have hg : 0 < Real.Gamma (1 - ϑ * (p / (p - 1))) := Real.Gamma_pos_of_pos (sub_pos.mpr hϑq)
    exact mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_pos _).le) _) _)
      (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hq_pos.le hL.le) _) hg.le) _)
  have hCη_nn : 0 ≤ holderCEta p L η := by
    dsimp only [holderCEta]
    have hg : 0 < Real.Gamma (1 - (1 - η) * (p / (p - 1))) :=
      Real.Gamma_pos_of_pos (sub_pos.mpr hηq)
    exact Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hq_pos.le hL.le) _) hg.le) _
  exact ⟨hC1_nn, hCϑ_nn, hCη_nn⟩

private lemma exists_large_L_absorption {η₀ M₀ ϑ M_g T p η r C₀ C_bdg : ℝ}
    (hp2 : 2 < p) (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p)
    (hη : η ∈ Ioo (1 / p) (η₀ / 2)) :
    ∃ L ≥ (1 : ℝ),
      let C₁ := holderC1 p L
      let C_ϑ := holderCTheta p L ϑ
      let C_η := holderCEta p L η
      let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
      let K₀ := holderK₀ T η r
      let C_Z := holderCZ M₀ p η r C₀ C_bdg T
      4 ^ (p - 1) * (C₁ + C_ϑ + c_η * C_η * C_Z * K₀) * (T * M_g ^ p * 2 ^ (p - 1)) ≤ 1 / 2 := by
  have hp1 : 1 < p := one_lt_two.trans hp2
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  obtain ⟨hq_pos, hϑq, hηq⟩ := holderConvExponents hp1 hϑ.2 hpϑ hη.1
  have hq_atTop : Tendsto (fun L : ℝ ↦ q * L) atTop atTop :=
    tendsto_id.const_mul_atTop hq_pos
  have h_pow_tend : ∀ {γ : ℝ}, γ < 1 →
      Tendsto (fun L : ℝ ↦ ((q * L) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1)) atTop (𝓝 0) :=
    fun {γ} hγ ↦ by
      have h1 : Tendsto (fun L : ℝ ↦ (q * L) ^ (-(1 - γ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp hq_atTop
      have h2 : Tendsto (fun L : ℝ ↦ ((q * L) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1))
          atTop (𝓝 ((0 * Real.Gamma (1 - γ)) ^ (p - 1))) := by
        refine (Tendsto.mul_const (Real.Gamma (1 - γ)) ?_).rpow_const (Or.inr hp_sub.le)
        simpa [neg_sub] using h1
      simpa [zero_mul, Real.zero_rpow hp_sub.ne'] using h2
  have hC1_t := h_pow_tend (γ := 0) zero_lt_one
  have hCϑ_t : Tendsto (fun L : ℝ ↦ ((ϑ / Real.exp 1) ^ ϑ) ^ p *
      ((q * L) ^ (ϑ * q - 1) * Real.Gamma (1 - ϑ * q)) ^ (p - 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using (h_pow_tend hϑq).const_mul (((ϑ / Real.exp 1) ^ ϑ) ^ p)
  have hCη_t := h_pow_tend hηq
  let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
  let K₀ := holderK₀ T η r
  let C_Z := holderCZ M₀ p η r C₀ C_bdg T
  let Φ : ℝ → ℝ := fun L ↦ 4 ^ (p - 1) *
    (((q * L) ^ (-1 : ℝ) * Real.Gamma 1) ^ (p - 1) +
      ((ϑ / Real.exp 1) ^ ϑ) ^ p * ((q * L) ^ (ϑ * q - 1) * Real.Gamma (1 - ϑ * q)) ^ (p - 1) +
      c_η * ((q * L) ^ ((1 - η) * q - 1) * Real.Gamma (1 - (1 - η) * q)) ^ (p - 1) *
        C_Z * K₀) *
    (T * M_g ^ p * 2 ^ (p - 1))
  have hΦ_t : Tendsto Φ atTop (𝓝 0) := by
    have hsum : Tendsto (fun L : ℝ ↦
        ((q * L) ^ (-1 : ℝ) * Real.Gamma 1) ^ (p - 1) +
        ((ϑ / Real.exp 1) ^ ϑ) ^ p * ((q * L) ^ (ϑ * q - 1) * Real.Gamma (1 - ϑ * q)) ^ (p - 1) +
        c_η * ((q * L) ^ ((1 - η) * q - 1) * Real.Gamma (1 - (1 - η) * q)) ^ (p - 1) *
          C_Z * K₀) atTop (𝓝 0) := by
      have h3 : Tendsto (fun L : ℝ ↦ c_η *
          ((q * L) ^ ((1 - η) * q - 1) * Real.Gamma (1 - (1 - η) * q)) ^ (p - 1) *
          C_Z * K₀) atTop (𝓝 0) := by
        simpa [mul_zero, zero_mul] using ((hCη_t.const_mul c_η).mul_const C_Z).mul_const K₀
      simpa [zero_add, zero_sub] using (hC1_t.add hCϑ_t).add h3
    simpa [Φ, mul_zero, zero_mul] using
      (hsum.const_mul (4 ^ (p - 1))).mul_const (T * M_g ^ p * 2 ^ (p - 1))
  obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp hΦ_t) (Iio (1 / 2)) (by norm_num) isOpen_Iio
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  exact le_of_lt (hN (max N 1) (le_max_left _ _))

private lemma stopped_weighted_sSup_pw_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k}
    {ϑ M_g T p η L : ℝ}
    (hp : 2 < p) (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p)
    (hη : η ∈ Ioo (1 / p) 1) (hM : 0 < M_g) (hT : 0 < T) (hL : 0 < L)
    {bDrift FDrift : ℝ → H → H}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb_lg : HasLinearGrowth M_g bDrift) (hF_lg : HasLinearGrowth M_g FDrift)
    {Ω : Type v} {x₀ : H} {X I I_n Z_n : ℝ≥0 → Ω → H}
    (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (τ : Ω → ℝ≥0) (hτ_le : ∀ ω, τ ω ≤ T.toNNReal)
    (R : ℝ) (hR_nn : 0 ≤ R)
    (hg_X_bd : ∀ s ∈ Ioc (0 : ℝ) T, ∀ ω, s.toNNReal ≤ τ ω → ‖X s.toNNReal ω‖ ≤ R)
    (hZ_n_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_n s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (ω : Ω)
    (hg_sm_ω : AEStronglyMeasurable
      (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then M_g * (1 + ‖X s.toNNReal ω‖) else 0)
      (volume.restrict (Ioo 0 T)))
    (hω_eq : ∀ t ∈ Icc (0 : ℝ) T,
      X t.toNNReal ω =
        b.spectralSemigroupOp ev hev t x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) t +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) t +
        I t.toNNReal ω)
    (hω_I : ∀ t ≤ τ ω, I t ω = I_n t ω)
    (hω_fac : ∀ t ∈ Icc (0 : ℝ) T,
      I_n t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) t)
    (hω_Zint : IntegrableOn (fun s : ℝ ↦ ‖Z_n s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) :
    let S_ω := sSup ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic (τ ω))
    let C₁ := holderC1 p L
    let C_ϑ := holderCTheta p L ϑ
    let C_η := holderCEta p L η
    let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
    let g_ω : ℝ → ℝ := fun s ↦ if s.toNNReal ≤ τ ω then M_g * (1 + ‖X s.toNNReal ω‖) else 0
    let I_g_ω := ∫ s in Ioo 0 T, (Real.exp (-L * s) * g_ω s) ^ p
    let I_Z_ω := ∫ s in Ioo 0 T, (Real.exp (-L * s) * ‖Z_n s.toNNReal ω‖) ^ p
    S_ω ^ p ≤ 4 ^ (p - 1) * (‖x₀‖ ^ p + (C₁ + C_ϑ) * I_g_ω + c_η * C_η * I_Z_ω) := by
  intro S_ω C₁ C_ϑ C_η c_η g_ω I_g_ω I_Z_ω
  have hp1 : 1 < p := one_lt_two.trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hC1_nn, hCϑ_nn, hCη_nn⟩ := holderConvConsts_nonneg hp1 hL hϑ hpϑ hη.1
  have hcη_nn : 0 ≤ c_η := by dsimp [c_η]; positivity
  let b_ω : ℝ → H := fun s ↦ if s.toNNReal ≤ τ ω then bDrift s (X s.toNNReal ω) else 0
  let F_ω : ℝ → H := fun s ↦ if s.toNNReal ≤ τ ω then FDrift s (X s.toNNReal ω) else 0
  have hg_nn : ∀ s, 0 ≤ g_ω s := fun s ↦ by
    dsimp [g_ω]; split_ifs
    · exact mul_nonneg hM.le (by positivity)
    · exact le_rfl
  have hcomp : IsCompact (Iic (τ ω)) := by simpa only [← Icc_bot] using isCompact_Icc
  have hcont : Continuous fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖ :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hX_cont ω).norm
  obtain ⟨t_star, ht_star, ht_eq⟩ :=
    (hcomp.image hcont).sSup_mem ⟨_, 0, by simp, rfl⟩
  have ht_T : t_star ≤ T.toNNReal := ht_star.trans (hτ_le ω)
  have ht_coe : (t_star : ℝ) ≤ T := by
    simpa only [Real.coe_toNNReal T hT.le] using NNReal.coe_le_coe.mpr ht_T
  have ht_Icc : (t_star : ℝ) ∈ Icc (0 : ℝ) T := ⟨t_star.coe_nonneg, ht_coe⟩
  have hX_t := hω_eq (t_star : ℝ) ht_Icc
  rw [Real.toNNReal_coe] at hX_t
  have hI_t : I t_star ω =
      (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (t_star : ℝ) := by
    rw [hω_I t_star ht_star]
    have hfac_t := hω_fac (t_star : ℝ) ht_Icc
    rwa [Real.toNNReal_coe] at hfac_t
  have hb_eq : factorizationOp b ev hev 1 0
        (fun s ↦ bDrift s (X s.toNNReal ω)) (t_star : ℝ) =
      factorizationOp b ev hev 1 0 b_ω (t_star : ℝ) := by
    rw [factorizationOp_apply, factorizationOp_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_le : s.toNNReal ≤ τ ω :=
      (Real.toNNReal_le_toNNReal hs.2.le).trans (by simpa [Real.toNNReal_coe] using ht_star)
    simp [b_ω, hs_le]
  have hF_eq : burgersConvOp b ev hev ϑ 0
        (fun s ↦ FDrift s (X s.toNNReal ω)) (t_star : ℝ) =
      burgersConvOp b ev hev ϑ 0 F_ω (t_star : ℝ) := by
    rw [burgersConvOp_apply, burgersConvOp_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_le : s.toNNReal ≤ τ ω :=
      (Real.toNNReal_le_toNNReal hs.2.le).trans (by simpa [Real.toNNReal_coe] using ht_star)
    simp [F_ω, hs_le]
  have hnorm_sum : ‖X t_star ω‖ ≤
      ‖b.spectralSemigroupOp ev hev (t_star : ℝ) x₀‖ +
      ‖factorizationOp b ev hev 1 0 b_ω (t_star : ℝ)‖ +
      ‖burgersConvOp b ev hev ϑ 0 F_ω (t_star : ℝ)‖ +
      ‖I t_star ω‖ := by
    rw [hX_t, hb_eq, hF_eq]
    have h1 := norm_add_le
      (b.spectralSemigroupOp ev hev (t_star : ℝ) x₀ +
        factorizationOp b ev hev 1 0 b_ω (t_star : ℝ) +
        burgersConvOp b ev hev ϑ 0 F_ω (t_star : ℝ))
      (I t_star ω)
    have h2 := norm_add_le
      (b.spectralSemigroupOp ev hev (t_star : ℝ) x₀ +
        factorizationOp b ev hev 1 0 b_ω (t_star : ℝ))
      (burgersConvOp b ev hev ϑ 0 F_ω (t_star : ℝ))
    have h3 := norm_add_le
      (b.spectralSemigroupOp ev hev (t_star : ℝ) x₀)
      (factorizationOp b ev hev 1 0 b_ω (t_star : ℝ))
    linarith
  have hexp_mul := mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_nonneg (-L * (t_star : ℝ)))
  simp only [mul_add] at hexp_mul
  have hS_pow := Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hexp_mul hp0.le
  dsimp only at ht_eq
  rw [ht_eq] at hS_pow
  have ht1 : (Real.exp (-L * (t_star : ℝ)) *
      ‖b.spectralSemigroupOp ev hev (t_star : ℝ) x₀‖) ^ p ≤ ‖x₀‖ ^ p := by
    have hexp1 : Real.exp (-L * (t_star : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le)
        t_star.coe_nonneg)
    have hsg1 : ‖b.spectralSemigroupOp ev hev (t_star : ℝ) x₀‖ ≤ ‖x₀‖ := by
      simpa only [one_mul] using (ContinuousLinearMap.le_opNorm _ x₀).trans
        (mul_le_mul_of_nonneg_right
          (b.norm_spectralSemigroupOp_le_one ev hev _) (norm_nonneg _))
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      ((mul_le_mul hexp1 hsg1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) hp0.le
  have hIg_mono_t : ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      (∀ s ∈ Ioo (0 : ℝ) T, ‖f s‖ ≤ g_ω s) →
      IntegrableOn (fun s ↦ (Real.exp (-L * s) * ‖f s‖) ^ p) (Ioo 0 (t_star : ℝ)) volume ∧
      ∫ s in Ioo 0 (t_star : ℝ), (Real.exp (-L * s) * ‖f s‖) ^ p ≤ I_g_ω := by
    intro f hf_m hf_bd
    have hIg_ω : IntegrableOn (fun s ↦ (Real.exp (-L * s) * g_ω s) ^ p) (Ioo 0 T) volume := by
      have hM_ω : ∃ C_ω : ℝ, ∀ s ∈ Ioo (0 : ℝ) T, g_ω s ≤ C_ω :=
        ⟨M_g * (1 + R), fun s hs ↦ by
          dsimp [g_ω]; split_ifs with hle
          · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle))
              hM.le
          · exact mul_nonneg hM.le (by linarith)⟩
      obtain ⟨C_ω, hC_ω⟩ := hM_ω
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (Real.exp (-L * s) * g_ω s) ^ p)
          (volume.restrict (Ioo 0 T)) :=
        (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
          hg_sm_ω).aemeasurable.pow_const p).aestronglyMeasurable
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_ω ^ p)).mono' hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn := hg_nn s
      have hexp1 : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hnn) _)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) hnn)
        ((mul_le_of_le_one_left hnn hexp1).trans (hC_ω s hs)) hp0.le
    have hf_lp_T : IntegrableOn (fun s ↦ (Real.exp (-L * s) * ‖f s‖) ^ p) (Ioo 0 T) volume := by
      have hexp_m : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-L * s))
          (volume.restrict (Ioo 0 T)) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      refine hIg_ω.mono'
        (((hexp_m.mul hf_m.norm).aemeasurable.pow_const p).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hf_bd s hs) (Real.exp_nonneg _)) hp0.le
    refine ⟨hf_lp_T.mono_set (Ioo_subset_Ioo_right ht_coe), ?_⟩
    refine (setIntegral_mono_set hf_lp_T (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)
      (Eventually.of_forall (Ioo_subset_Ioo_right ht_coe))).trans ?_
    exact setIntegral_mono_on hf_lp_T hIg_ω measurableSet_Ioo fun s hs ↦
      Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hf_bd s hs) (Real.exp_nonneg _)) hp0.le
  have hb_m : AEStronglyMeasurable b_ω (volume.restrict (Ioo 0 T)) :=
    ((aestronglyMeasurable_comp_uncurry_Ioo (T := T) hb_meas hX_cont ω).indicator
      ((measurableSet_Iic (a := τ ω)).preimage continuous_real_toNNReal.measurable)).congr
      (Eventually.of_forall fun s ↦ by
        by_cases h : s.toNNReal ≤ τ ω <;> simp [b_ω, Set.indicator, h])
  have hb_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖b_ω s‖ ≤ g_ω s := fun s hs ↦ by
    dsimp only [b_ω, g_ω]; split_ifs
    · exact (hasLinearGrowth_iff.mp hb_lg).2 s hs.1 (X s.toNNReal ω)
    · rw [norm_zero]
  have hF_m : AEStronglyMeasurable F_ω (volume.restrict (Ioo 0 T)) :=
    ((aestronglyMeasurable_comp_uncurry_Ioo (T := T) hF_meas hX_cont ω).indicator
      ((measurableSet_Iic (a := τ ω)).preimage continuous_real_toNNReal.measurable)).congr
      (Eventually.of_forall fun s ↦ by
        by_cases h : s.toNNReal ≤ τ ω <;> simp [F_ω, Set.indicator, h])
  have hF_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖F_ω s‖ ≤ g_ω s := fun s hs ↦ by
    dsimp only [F_ω, g_ω]; split_ifs
    · exact (hasLinearGrowth_iff.mp hF_lg).2 s hs.1 (X s.toNNReal ω)
    · rw [norm_zero]
  obtain ⟨hb_lp_t, hb_int_le⟩ := hIg_mono_t hb_m hb_bd
  obtain ⟨hF_lp_t, hF_int_le⟩ := hIg_mono_t hF_m hF_bd
  have ht2 : (Real.exp (-L * (t_star : ℝ)) *
      ‖factorizationOp b ev hev 1 0 b_ω (t_star : ℝ)‖) ^ p ≤ C₁ * I_g_ω := by
    have hconv := exp_neg_mul_norm_factorizationOp_rpow_le b hev (α := 1) hp1
      (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) hL t_star.coe_nonneg
      (hb_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht_coe) le_rfl)) hb_lp_t
    simp only [sub_self, zero_mul, zero_sub, sub_zero] at hconv
    exact hconv.trans (mul_le_mul_of_nonneg_left hb_int_le hC1_nn)
  have ht3 : (Real.exp (-L * (t_star : ℝ)) *
      ‖burgersConvOp b ev hev ϑ 0 F_ω (t_star : ℝ)‖) ^ p ≤ C_ϑ * I_g_ω := by
    have hconv := exp_neg_mul_norm_burgersConvOp_rpow_le b hev hϑ hpϑ hL
      t_star.coe_nonneg
      (hF_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht_coe) le_rfl)) hF_lp_t
    exact hconv.trans (mul_le_mul_of_nonneg_left hF_int_le hCϑ_nn)
  have ht4 : (Real.exp (-L * (t_star : ℝ)) * ‖I t_star ω‖) ^ p ≤ c_η * C_η * I_Z_ω := by
    have hZ_lp_T : IntegrableOn (fun s ↦ (Real.exp (-L * s) * ‖Z_n s.toNNReal ω‖) ^ p)
        (Ioo 0 T) volume := by
      have hexp_m : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-L * s))
          (volume.restrict (Ioo 0 T)) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      refine hω_Zint.mono'
        (((hexp_m.mul (hZ_n_s_meas ω).norm).aemeasurable.pow_const p).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hexp1 : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) hexp1) hp0.le
    have hZ_lp_t := hZ_lp_T.mono_set (Ioo_subset_Ioo_right ht_coe)
    have hZ_int_le : ∫ s in Ioo 0 (t_star : ℝ), (Real.exp (-L * s) * ‖Z_n s.toNNReal ω‖) ^ p ≤
        I_Z_ω :=
      setIntegral_mono_set hZ_lp_T (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)
        (Eventually.of_forall (Ioo_subset_Ioo_right ht_coe))
    have hconv := exp_neg_mul_norm_factorizationOp_rpow_le b hev (α := η) hp1
      hη.1 hL t_star.coe_nonneg
      ((hZ_n_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht_coe) le_rfl))
      hZ_lp_t
    have hnorm_I : ‖I t_star ω‖ = |Real.sin (η * Real.pi) / Real.pi| *
        ‖factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (t_star : ℝ)‖ := by
      rw [hI_t, norm_smul, Real.norm_eq_abs]
    rw [hnorm_I, show Real.exp (-L * (t_star : ℝ)) * (|Real.sin (η * Real.pi) / Real.pi| *
        ‖factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (t_star : ℝ)‖) =
        |Real.sin (η * Real.pi) / Real.pi| * (Real.exp (-L * (t_star : ℝ)) *
        ‖factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (t_star : ℝ)‖) by
      ring, Real.mul_rpow (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hconv.trans (mul_le_mul_of_nonneg_left hZ_int_le hCη_nn))
      hcη_nn).trans_eq (by ring)
  refine hS_pow.trans ((rpow_add_four_le hp1.le (by positivity) (by positivity) (by positivity)
    (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith [ht1, ht2, ht3, ht4])
      (by positivity)))

private lemma stoppedHitStop_measurableSet {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (T : ℝ≥0) (R : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    MeasurableSet[ℱ t]
      {ω | (if ‖X 0 ω‖ ≤ R then boundedHitStop T R X hX_cont ω else 0) ≤ t} := by
  have heq : {ω | (if ‖X 0 ω‖ ≤ R then boundedHitStop T R X hX_cont ω else 0) ≤ t} =
      ({ω | ‖X 0 ω‖ ≤ R} ∩ {ω | boundedHitStop T R X hX_cont ω ≤ t}) ∪
        {ω | R < ‖X 0 ω‖} := by
    ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    split_ifs with h0
    · exact ⟨fun h ↦ Or.inl ⟨h0, h⟩, fun h ↦ h.elim (fun x ↦ x.2)
        (fun hgt ↦ absurd h0 (not_le_of_gt hgt))⟩
    · exact ⟨fun _ ↦ Or.inr (lt_of_not_ge h0), fun _ ↦ bot_le⟩
  rw [heq]
  have hX0_m : Measurable[ℱ t] (fun ω ↦ ‖X 0 ω‖) :=
    ((hX_adapt 0).mono (ℱ.mono bot_le)).norm.measurable
  exact ((measurableSet_Iic.preimage hX0_m).inter
    (boundedHitStop_measurableSet hX_adapt hX_cont T R ht)).union
    (measurableSet_Ioi.preimage hX0_m)

private lemma stopped_weighted_sSup_bound {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p η r C₀ C_bdg L : ℝ}
    (hp : 2 < p) (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p)
    (hη : η ∈ Ioo (1 / p) (η₀ / 2))
    (hM : 0 < M_g) (hT : 0 < T) (hC₀ : 0 < C₀) (h2ηr : 2 * η + r < 1)
    (hC_bdg : 0 < C_bdg) (hL : 0 < L)
    (htr : ∀ {u : ℝ}, 0 < u →
      Summable (fun k : ℕ ↦ Real.exp (-2 * ev k * u)) ∧
      u ^ (-2 * η) * (∑' k : ℕ, Real.exp (-2 * ev k * u)) ≤ C₀ * u ^ (-(2 * η + r)))
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb_lg : HasLinearGrowth M_g bDrift) (hF_lg : HasLinearGrowth M_g FDrift)
    (hσ_lg : HasLinearGrowth M_g σ)
    (hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H}
    (hX_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X)
    (hfac : ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
      (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
      (∃ (I Z : ℝ≥0 → Ω → H),
        IsMildStochasticConv ℱ P β b ev e₀ 0
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
        IsSingularMildStochasticConv ℱ P β b ev e₀ η 0
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
        (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω)
          (volume.restrict (Ioo 0 T))) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
        Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
          I t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at η 0
              (fun s ↦ Z s.toNNReal ω) t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
            ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
              b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
          ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
            ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
              ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                  (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)) ∧
      (∀ {Γ Iτ : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0},
        (∀ ω, τ ω ≤ T.toNNReal) →
        (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
        IsMildStochasticConv ℱ P β b ev e₀ 0 Φ Γ →
        IsMildStochasticConv ℱ P β b ev e₀ 0
          (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ τ ω then Φ s ω else 0) else 0) Iτ →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Γ t ω = Iτ t ω))
    {R : ℝ} (hR0 : ‖x₀‖ ≤ R) :
    let hX_cont := (isBurgersWeakMildSolution_iff.mp hX_sol).2.2.1
    let τ : Ω → ℝ≥0 := fun ω ↦
      if ‖X 0 ω‖ ≤ R then boundedHitStop T.toNNReal R X hX_cont ω else 0
    let S : Ω → ℝ := fun ω ↦
      sSup ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic (τ ω))
    let C₁ := holderC1 p L
    let C_ϑ := holderCTheta p L ϑ
    let C_η := holderCEta p L η
    let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
    let K₀ := holderK₀ T η r
    let C_Z := holderCZ M₀ p η r C₀ C_bdg T
    let κ := 4 ^ (p - 1) * (C₁ + C_ϑ + c_η * C_η * C_Z * K₀) * (T * M_g ^ p * 2 ^ (p - 1))
    Integrable (fun ω ↦ S ω ^ p) P ∧
      ∫ ω, S ω ^ p ∂P ≤ 4 ^ (p - 1) * ‖x₀‖ ^ p + κ * (1 + ∫ ω, S ω ^ p ∂P) := by
  intro hX_cont τ S C₁ C_ϑ C_η c_η K₀ C_Z κ
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hβ := (isBurgersWeakMildSolution_iff.mp hX_sol).1
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hX_adapt := (isBurgersWeakMildSolution_iff.mp hX_sol).2.1
  have hp1 : 1 < p := one_lt_two.trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hR_nn : 0 ≤ R := (norm_nonneg x₀).trans hR0
  have hτ_le : ∀ ω, τ ω ≤ T.toNNReal := fun ω ↦ by
    dsimp [τ]; split_ifs
    · exact boundedHitStop_le T.toNNReal R X hX_cont ω
    · exact bot_le
  have hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t} :=
    fun t ht ↦ stoppedHitStop_measurableSet hX_adapt hX_cont T.toNNReal R ht
  have hS_meas : Measurable (fun ω ↦ S ω) :=
    (measurable_sSup_Iic_stopped hX_adapt hX_cont T.toNNReal hτ_le hτ_meas L).mono
      (ℱ.le T.toNNReal) le_rfl
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (le_csSup
      (((by simpa only [← Icc_bot] using isCompact_Icc : IsCompact (Iic (τ ω))).image
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hX_cont ω).norm)).bddAbove) ⟨0, by simp, rfl⟩)
  obtain ⟨hX0_eq, I, hI_conv, hX_all⟩ :=
    mild_eq_ae_forall_Icc hgap.tendsto_atTop hϑ hpϑ hT hb_meas hF_meas hb_lg hF_lg hX_sol
  have hS_ae_bd : ∀ᵐ ω ∂P, S ω ≤ R := by
    filter_upwards [hX0_eq] with ω hω
    have h0 : ‖X 0 ω‖ ≤ R := hω.symm ▸ hR0
    refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle_hit : s ≤ boundedHitStop T.toNNReal R X hX_cont ω := by
      simpa [τ, h0] using hs
    have hexp1 : Real.exp (-L * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) s.coe_nonneg)
    exact (mul_le_mul hexp1
      (norm_le_of_le_boundedHitStop T.toNNReal R X hX_cont h0 hle_hit)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul R)
  have hS_int : Integrable (fun ω ↦ S ω ^ p) P := by
    refine (integrable_const (R ^ p)).mono'
      ((hS_meas.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [hS_ae_bd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) _)]
    exact Real.rpow_le_rpow (hS_nn ω) hω hp0.le
  refine ⟨hS_int, ?_⟩
  let Φ_n : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦ if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0
  let g_n : ℝ → Ω → ℝ := fun s ω ↦ if s.toNNReal ≤ τ ω then M_g * (1 + ‖X s.toNNReal ω‖) else 0
  have hg_nn : ∀ s ω, 0 ≤ g_n s ω := fun s ω ↦ by
    dsimp [g_n]; split_ifs
    · exact mul_nonneg hM.le (by positivity)
    · exact le_rfl
  have hg_X_bd : ∀ s ∈ Ioc (0 : ℝ) T, ∀ ω,
      s.toNNReal ≤ τ ω → ‖X s.toNNReal ω‖ ≤ R := fun s hs ω hle ↦ by
    have hs_pos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hτ_ne : τ ω ≠ 0 := ne_of_gt (lt_of_lt_of_le hs_pos hle)
    have h0 : ‖X 0 ω‖ ≤ R := by
      by_contra hnot
      exact hτ_ne (by simp [τ, hnot])
    exact norm_le_of_le_boundedHitStop T.toNNReal R X hX_cont h0 (by simpa [τ, h0] using hle)
  have hΦ_bd : ∀ s ∈ Ioc (0 : ℝ) T, ∀ ω, ‖Φ_n s.toNNReal ω‖ ≤ M_g * (1 + R) := fun s hs ω ↦ by
    dsimp only [Φ_n]; split_ifs with hle
    · rw [Real.coe_toNNReal s hs.1.le]
      exact ((hasLinearGrowth_iff.mp hσ_lg).2 s hs.1 (X s.toNNReal ω)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg_X_bd s hs ω hle)) hM.le)
    · rw [norm_zero]; exact mul_nonneg hM.le (by linarith)
  have hΦ_bd_g : ∀ s ∈ Ioo (0 : ℝ) T, ∀ ω, ‖Φ_n s.toNNReal ω‖ ≤ g_n s ω := fun s hs ω ↦ by
    dsimp only [Φ_n, g_n]; split_ifs with hle
    · rw [Real.coe_toNNReal s hs.1.le]
      exact (hasLinearGrowth_iff.mp hσ_lg).2 s hs.1 (X s.toNNReal ω)
    · rw [norm_zero]
  have hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_n s ω (e₀ j)) :=
    fun j ↦ isStronglyProgressiveOn_stopped_sigma hσ_meas hX_adapt hX_cont hτ_meas j
  have hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_n s ω) := by
    intro s ω hs _
    dsimp [Φ_n]; split_ifs
    · exact hσ_symm s hs (X s ω)
    · simp [isSymmetricOnBasis_iff]
  obtain ⟨⟨I_n, Z_n, hI_n_conv, _, hZ_n_s_meas, hZ_n_ae_int, hZ_n_prod_int,
      hI_n_fac, hZ_n_bdg⟩, _⟩ :=
    hfac (Φ := Φ_n) (M_Φ := fun _ ↦ M_g * (1 + R)) hΦ_prog hΦ_symm
      (fun _ ↦ mul_nonneg hM.le (by linarith)) (integrable_const _)
      (Eventually.of_forall fun ω s hs ↦ hΦ_bd s hs ω)
  have hI_eq : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, I t ω = I_n t ω :=
    isMildStochasticConv_ae_eq_stopped hβ hT hτ_le hτ_meas hI_conv hI_n_conv
  have hg_sm := aestronglyMeasurable_stopped_growth (P := P) (T := T) M_g hX_adapt hX_cont hτ_meas
  have hbdg_int := weighted_bdg_trace_rpow_integral_le hemb hp hT hL.le hC_bdg hC₀ h2ηr
    (fun {u} hu ↦ by simpa using htr hu)
    (fun s hs ↦ integral_Ioo_sub_rpow_exp_le h2ηr hp0.le hL.le hs)
    hΦ_prog hΦ_symm hg_nn hg_sm.1 hg_sm.2 (integrable_const _)
    (Eventually.of_forall fun ω s hs ↦ by
      dsimp [g_n]; split_ifs with hle
      · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle))
          hM.le
      · exact mul_nonneg hM.le (by linarith))
    hΦ_bd_g hZ_n_prod_int hZ_n_bdg
  have hZ_exp_prod_int : Integrable
      (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * ‖Z_n q.1.toNNReal q.2‖) ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hZ_norm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖Z_n q.1.toNNReal q.2‖)
        ((volume.restrict (Ioo 0 T)).prod P) := by
      have h1 := (hZ_n_prod_int.aestronglyMeasurable.aemeasurable.pow_const
        (1 / p)).aestronglyMeasurable
      refine h1.congr (Eventually.of_forall fun q ↦ ?_)
      dsimp only
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hexp_m : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Real.exp (-L * q.1))
        ((volume.restrict (Ioo 0 T)).prod P) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable
    refine hZ_n_prod_int.mono'
      ((hexp_m.mul hZ_norm).aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with q hq1
    have hexp1 : Real.exp (-L * q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hq1.1])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)]
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hexp1) hp0.le
  let I_g : Ω → ℝ := fun ω ↦ ∫ s in Ioo 0 T, (Real.exp (-L * s) * g_n s ω) ^ p
  let I_Z : Ω → ℝ := fun ω ↦ ∫ s in Ioo 0 T, (Real.exp (-L * s) * ‖Z_n s.toNNReal ω‖) ^ p
  have hIg_int : Integrable I_g P := hbdg_int.1.integral_prod_right
  have hIZ_int : Integrable I_Z P := hZ_exp_prod_int.integral_prod_right
  have hη_lt1 : η < 1 := by
    have hη₀_lt1 : η₀ < 1 := ((hasSpectralSummabilityGap_iff ev c η₀).mp hgap).2.2.1
    linarith [hη.2]
  have hS_pw_ae : ∀ᵐ ω ∂P,
      S ω ^ p ≤ 4 ^ (p - 1) * (‖x₀‖ ^ p + (C₁ + C_ϑ) * I_g ω + c_η * C_η * I_Z ω) := by
    filter_upwards [hX_all, hI_eq, hI_n_fac, hZ_n_ae_int] with ω hω_eq hω_I hω_fac hω_Zint
    exact stopped_weighted_sSup_pw_le hp hϑ hpϑ ⟨hη.1, hη_lt1⟩ hM hT hL
      hb_meas hF_meas hb_lg hF_lg hX_cont τ hτ_le R hR_nn hg_X_bd hZ_n_s_meas ω
      (hg_sm.1 ω) hω_eq hω_I hω_fac hω_Zint
  obtain ⟨hC1_nn, hCϑ_nn, hCη_nn⟩ := holderConvConsts_nonneg hp1 hL hϑ hpϑ hη.1
  have hcη_nn : 0 ≤ c_η := by dsimp only [c_η]; positivity
  have hK0_nn : 0 ≤ K₀ := div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
  have hCZ_nn : 0 ≤ C_Z := by
    dsimp only [C_Z]
    exact mul_nonneg (mul_nonneg hC_bdg.le (Real.rpow_nonneg (mul_nonneg hC₀.le (sq_nonneg _)) _))
      (Real.rpow_nonneg hK0_nn _)
  have hadd1 : Integrable (fun ω ↦ ‖x₀‖ ^ p + (C₁ + C_ϑ) * I_g ω) P :=
    (integrable_const _).add (hIg_int.const_mul _)
  have hRHS_int : Integrable
      (fun ω ↦ 4 ^ (p - 1) * (‖x₀‖ ^ p + (C₁ + C_ϑ) * I_g ω + c_η * C_η * I_Z ω)) P :=
    (hadd1.add (hIZ_int.const_mul _)).const_mul _
  have h_outer := integral_mono_ae hS_int hRHS_int hS_pw_ae
  rw [integral_const_mul, integral_add hadd1 (hIZ_int.const_mul _),
    integral_add (integrable_const _) (hIg_int.const_mul _),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul] at h_outer
  have hIg_le_ω : ∀ ω, I_g ω ≤ T * M_g ^ p * 2 ^ (p - 1) * (1 + S ω ^ p) := fun ω ↦ by
    have hIg_ω : IntegrableOn (fun s ↦ (Real.exp (-L * s) * g_n s ω) ^ p) (Ioo 0 T) volume := by
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (Real.exp (-L * s) * g_n s ω) ^ p)
          (volume.restrict (Ioo 0 T)) :=
        (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
          (hg_sm.1 ω)).aemeasurable.pow_const p).aestronglyMeasurable
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := (M_g * (1 + R)) ^ p)).mono' hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn := hg_nn s ω
      have hexp1 : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hbd : g_n s ω ≤ M_g * (1 + R) := by
        dsimp [g_n]; split_ifs with hle
        · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle))
            hM.le
        · exact mul_nonneg hM.le (by linarith)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hnn) _)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) hnn)
        ((mul_le_of_le_one_left hnn hexp1).trans hbd) hp0.le
    have hdom_ω : IntegrableOn (fun _ : ℝ ↦ M_g ^ p * 2 ^ (p - 1) * (1 + S ω ^ p))
        (Ioo 0 T) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hmono := setIntegral_mono_on hIg_ω hdom_ω measurableSet_Ioo fun s hs ↦ by
      dsimp [g_n]; split_ifs with hle
      · have hcomp : IsCompact (Iic (τ ω)) := by simpa only [← Icc_bot] using isCompact_Icc
        have hcont : Continuous fun u : ℝ≥0 ↦ Real.exp (-L * u) * ‖X u ω‖ :=
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (hX_cont ω).norm
        have hS_le : Real.exp (-L * s) * ‖X s.toNNReal ω‖ ≤ S ω := by
          have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
          simpa only [hs_coe] using
            le_csSup (hcomp.image hcont).bddAbove ⟨s.toNNReal, hle, rfl⟩
        have hexp1 : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hle1 : Real.exp (-L * s) * (M_g * (1 + ‖X s.toNNReal ω‖)) ≤ M_g * (1 + S ω) := by
          calc Real.exp (-L * s) * (M_g * (1 + ‖X s.toNNReal ω‖))
              = M_g * (Real.exp (-L * s) + Real.exp (-L * s) * ‖X s.toNNReal ω‖) := by ring
            _ ≤ M_g * (1 + S ω) :=
                mul_le_mul_of_nonneg_left (add_le_add hexp1 hS_le) hM.le
        have hpow1 := Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg hM.le (by positivity))) hle1 hp0.le
        rw [Real.mul_rpow hM.le (by linarith [hS_nn ω])] at hpow1
        have h2 := rpow_add_two_le hp1.le zero_le_one (hS_nn ω)
        rw [Real.one_rpow] at h2
        exact hpow1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM.le _)).trans_eq
          (by ring))
      · rw [mul_zero, Real.zero_rpow hp0.ne']
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (by positivity))
          (add_nonneg zero_le_one (Real.rpow_nonneg (hS_nn ω) _))
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le]
    ring
  have hIg_total : ∫ ω, I_g ω ∂P ≤ T * M_g ^ p * 2 ^ (p - 1) * (1 + ∫ ω, S ω ^ p ∂P) := by
    have h1S : Integrable (fun ω ↦ 1 + S ω ^ p) P := (integrable_const (1 : ℝ)).add hS_int
    have h_dom := integral_mono hIg_int (h1S.const_mul (T * M_g ^ p * 2 ^ (p - 1))) hIg_le_ω
    refine h_dom.trans_eq ?_
    rw [integral_const_mul, integral_add (integrable_const _) hS_int, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hIZ_bd : ∫ ω, I_Z ω ∂P ≤ C_Z * K₀ * ∫ ω, I_g ω ∂P := hbdg_int.2
  calc ∫ ω, S ω ^ p ∂P
      ≤ 4 ^ (p - 1) * (‖x₀‖ ^ p + (C₁ + C_ϑ) * ∫ ω, I_g ω ∂P + c_η * C_η * ∫ ω, I_Z ω ∂P) :=
        h_outer
    _ ≤ 4 ^ (p - 1) * (‖x₀‖ ^ p + (C₁ + C_ϑ) * ∫ ω, I_g ω ∂P +
          c_η * C_η * (C_Z * K₀ * ∫ ω, I_g ω ∂P)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIZ_bd
          (mul_nonneg hcη_nn hCη_nn))) (by positivity)
    _ = 4 ^ (p - 1) * ‖x₀‖ ^ p +
          (4 ^ (p - 1) * (C₁ + C_ϑ + c_η * C_η * C_Z * K₀)) * ∫ ω, I_g ω ∂P := by ring
    _ ≤ 4 ^ (p - 1) * ‖x₀‖ ^ p +
          (4 ^ (p - 1) * (C₁ + C_ϑ + c_η * C_η * C_Z * K₀)) *
            (T * M_g ^ p * 2 ^ (p - 1) * (1 + ∫ ω, S ω ^ p ∂P)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hIg_total ?_)
        exact mul_nonneg (by positivity) (add_nonneg (add_nonneg hC1_nn hCϑ_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg hcη_nn hCη_nn) hCZ_nn) hK0_nn))
    _ = 4 ^ (p - 1) * ‖x₀‖ ^ p + κ * (1 + ∫ ω, S ω ^ p ∂P) := by
        dsimp only [κ, C₁, C_ϑ, C_η, K₀, C_Z]; ring

private lemma aestronglyMeasurable_uncurry_mild {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H]
    [BorelSpace H] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ}
    {f : ℝ → H → H} (hf : Measurable (Function.uncurry f))
    {X : ℝ≥0 → Ω → H} (hX_adapt : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1 (X q.1.toNNReal q.2))
      ((volume.restrict (Ioo 0 T)).prod P) := by
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hX_prog := hX_adapt.isStronglyProgressive_of_continuous hX_cont T.toNNReal
  have hX_m : @Measurable (Iic T.toNNReal × Ω) H
      (Subtype.instMeasurableSpace.prod mΩ) _ (fun p ↦ X (p.1 : ℝ≥0) p.2) :=
    hX_prog.measurable.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal)) le_rfl
  have hsub : @Measurable (ℝ × Ω) (Iic T.toNNReal) ((borel ℝ).prod mΩ)
      Subtype.instMeasurableSpace
      (fun q ↦ ⟨min T.toNNReal q.1.toNNReal, min_le_left _ _⟩) :=
    (measurable_const.min (continuous_real_toNNReal.measurable.comp measurable_fst)).subtype_mk
  have hmap : @Measurable (ℝ × Ω) (Iic T.toNNReal × Ω) ((borel ℝ).prod mΩ)
      (Subtype.instMeasurableSpace.prod mΩ)
      (fun q ↦ (⟨min T.toNNReal q.1.toNNReal, min_le_left _ _⟩, q.2)) :=
    hsub.prodMk measurable_snd
  have hf_m : Measurable (fun q : ℝ × Ω ↦
      f q.1 (X (min T.toNNReal q.1.toNNReal) q.2)) :=
    hf.comp (measurable_fst.prodMk (hX_m.comp hmap))
  refine hf_m.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with q hq1
  rw [min_eq_right (Real.toNNReal_le_toNNReal hq1.2.le)]

end Helpers

/-- **Uniform $L^p$ mild supremum-moment bound and Da Prato–Zabczyk compact factorization
decomposition** (Da Prato & Zabczyk, 2014, Theorem 7.5), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem mildSolution_moment_factorization_of_isSpectralEmbedding {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p) :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∃ η ∈ Ioo (1 / p) (η₀ / 2),
      ∀ {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)},
        Measurable (Function.uncurry bDrift) → Measurable (Function.uncurry FDrift) →
        (∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j))) →
        HasLinearGrowth M_g bDrift → HasLinearGrowth M_g FDrift → HasLinearGrowth M_g σ →
        (∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) →
        ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H},
          IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ bDrift FDrift σ x₀ X →
          (Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
          ∃ Y : ℝ≥0 → Ω → H,
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) P ∧
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) P ∧
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) P ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            ∀ᵐ ω ∂P,
              AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (X s.toNNReal ω))
                (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖bDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
              AEStronglyMeasurable (fun s : ℝ ↦ FDrift s (X s.toNNReal ω))
                (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖FDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
              AEStronglyMeasurable (fun s : ℝ ↦ Y s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖Y s.toNNReal ω‖ ^ p) (Ioo 0 T) volume ∧
              ∀ t ∈ Icc (0 : ℝ) T,
                X t.toNNReal ω =
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
                  factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 0
                    (fun s ↦ bDrift s (X s.toNNReal ω)) t +
                  (Real.sin (η * Real.pi) / Real.pi) •
                    factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at η 0
                      (fun s ↦ Y s.toNNReal ω) t +
                  burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
                    (fun s ↦ FDrift s (X s.toNNReal ω)) t := by
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hη₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap
  have hη₀_pos : 0 < η₀ := hη₀.2.1
  have hη₀_lt1 : η₀ < 1 := hη₀.2.2.1
  have hp2η : 2 / η₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpϑ : 1 / (1 - ϑ) < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 < p :=
    ((lt_div_iff₀ hη₀_pos).mpr (by nlinarith) : (2 : ℝ) < 2 / η₀).trans hp2η
  have hp1 : 1 < p := one_lt_two.trans hp2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hη_gap : 1 / p < η₀ / 2 := (div_lt_div_iff₀ hp0 zero_lt_two).mpr
    (by linarith [(div_lt_iff₀ hη₀_pos).mp hp2η])
  let η : ℝ := (1 / p + η₀ / 2) / 2
  have hη : η ∈ Ioo (1 / p) (η₀ / 2) := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hη_pos : 0 < η := lt_trans (div_pos one_pos hp0) hη.1
  obtain ⟨r, _, C₀, hC₀, h2ηr, htr⟩ :=
    exists_uniform_damped_trace_bound hgap ⟨hη_pos.le, hη.2⟩
  obtain ⟨C_bdg, hC_bdg, hfac⟩ :=
    mildConvFactorizationStop_of_isSpectralEmbedding.{u, v} hemb hp2.le
  obtain ⟨L, hL1, hκ⟩ := exists_large_L_absorption (η₀ := η₀) (M₀ := M₀) (ϑ := ϑ)
    (M_g := M_g) (T := T) (p := p) (η := η) (r := r) (C₀ := C₀) (C_bdg := C_bdg)
    hp2 hϑ hpϑ hη
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let K₀ : ℝ := T ^ (1 - (2 * η + r)) / (1 - (2 * η + r))
  let C_Z : ℝ := C_bdg * (C₀ * M₀ ^ 2) ^ (p / 2) * K₀ ^ (p / 2 - 1)
  let C_M : ℝ := Real.exp (p * L * T) * max (2 * 4 ^ (p - 1)) 1
  let C_Φ : ℝ := M_g ^ p * 2 ^ (p - 1) * (1 + C_M)
  let C_mom : ℝ := max (max C_M (T * C_Φ)) (C_Z * K₀ * T * C_Φ)
  have hCM_pos : 0 < C_M :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hCmom_pos : 0 < C_mom :=
    lt_of_lt_of_le hCM_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_mom, hCmom_pos, η, hη, ?_⟩
  intro bDrift FDrift σ hb_meas hF_meas hσ_meas hb_lg hF_lg hσ_lg hσ_symm Ω mΩ ℱ P β x₀ X hX_sol
  have hβ := (isBurgersWeakMildSolution_iff.mp hX_sol).1
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hX_adapt := (isBurgersWeakMildSolution_iff.mp hX_sol).2.1
  have hX_cont := (isBurgersWeakMildSolution_iff.mp hX_sol).2.2.1
  let R : ℕ → ℝ := fun n ↦ ‖x₀‖ + (n : ℝ) + 1
  let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦
    if ‖X 0 ω‖ ≤ R n then boundedHitStop T.toNNReal (R n) X hX_cont ω else 0
  let S_n : ℕ → Ω → ℝ := fun n ω ↦
    sSup ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic (τ n ω))
  let S_L : Ω → ℝ := fun ω ↦
    sSup ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic T.toNNReal)
  let M_T : Ω → ℝ := fun ω ↦
    sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)
  have hτ_le : ∀ n ω, τ n ω ≤ T.toNNReal := fun n ω ↦ by
    dsimp [τ]; split_ifs
    · exact boundedHitStop_le T.toNNReal (R n) X hX_cont ω
    · exact bot_le
  have hτ_mono : ∀ ω, Monotone (fun n ↦ τ n ω) := fun ω ↦ monotone_nat_of_le_succ fun n ↦ by
    dsimp [τ]
    have hR_le : R n ≤ R (n + 1) := by dsimp [R]; push_cast; linarith
    split_ifs with h1 h2
    · exact boundedHitStop_mono T.toNNReal hR_le X hX_cont ω
    · exact absurd (h1.trans hR_le) h2
    · exact bot_le
    · exact bot_le
  have hSn_nn : ∀ n ω, 0 ≤ S_n n ω := fun n ω ↦
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (le_csSup
      (((by simpa only [← Icc_bot] using isCompact_Icc : IsCompact (Iic (τ n ω))).image
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hX_cont ω).norm)).bddAbove) ⟨0, by simp, rfl⟩)
  have hSL_nn : ∀ ω, 0 ≤ S_L ω := fun ω ↦
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (le_csSup
      (((by simpa only [← Icc_bot] using isCompact_Icc : IsCompact (Iic T.toNNReal)).image
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hX_cont ω).norm)).bddAbove) ⟨0, by simp, rfl⟩)
  have hSL_meas : Measurable S_L :=
    (measurable_sSup_Iic_stopped hX_adapt hX_cont T.toNNReal (fun _ ↦ le_rfl)
      (fun t _ ↦ by by_cases h : T.toNNReal ≤ t <;> simp [h]) L).mono
      (ℱ.le T.toNNReal) le_rfl
  have hMT_meas : Measurable M_T :=
    (measurable_sSup_Iic hX_adapt hX_cont T.toNNReal).mono (ℱ.le T.toNNReal) le_rfl
  have hMT_nn : ∀ ω, 0 ≤ M_T ω := fun ω ↦ by
    have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
    exact (norm_nonneg (X 0 ω)).trans
      (le_csSup (hcomp.image (hX_cont ω).norm).bddAbove ⟨0, by simp, rfl⟩)
  have hX_le_MT : ∀ ω {s : ℝ}, s ≤ T → ‖X s.toNNReal ω‖ ≤ M_T ω := fun ω s hs ↦ by
    have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
    exact le_csSup (hcomp.image (hX_cont ω).norm).bddAbove
      ⟨s.toNNReal, Real.toNNReal_le_toNNReal hs, rfl⟩
  have hSn_bd : ∀ n : ℕ, Integrable (fun ω ↦ S_n n ω ^ p) P ∧
      ∫ ω, S_n n ω ^ p ∂P ≤ 2 * 4 ^ (p - 1) * ‖x₀‖ ^ p + 1 := fun n ↦ by
    have hR0 : ‖x₀‖ ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hInt, hle⟩ := stopped_weighted_sSup_bound hemb hp2 hϑ hpϑ hη hM hT hC₀ h2ηr
      hC_bdg hL (fun {u} hu ↦ by simpa only [add_zero] using htr le_rfl hu)
      hb_meas hF_meas hσ_meas hb_lg hF_lg hσ_lg hσ_symm hX_sol
      (fun {Φ M_Φ} hp' hs' hM0 hMI hbd ↦ hfac hβ hη.1 hη.2 le_rfl hT hp' hs' hM0 hMI hbd) hR0
    have hInt_nn : 0 ≤ ∫ ω, S_n n ω ^ p ∂P :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (hSn_nn n ω) _
    have hle' : ∫ ω, S_n n ω ^ p ∂P ≤
        4 ^ (p - 1) * ‖x₀‖ ^ p + (1 / 2 : ℝ) * (1 + ∫ ω, S_n n ω ^ p ∂P) :=
      hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκ (by linarith)))
    exact ⟨hInt, by linarith⟩
  have hSn_mono : Monotone (fun (n : ℕ) (ω : Ω) ↦ ENNReal.ofReal (S_n n ω ^ p)) :=
    monotone_nat_of_le_succ fun n ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hSn_nn n ω)
      (csSup_le_csSup
        (((by simpa only [← Icc_bot] using isCompact_Icc : IsCompact (Iic (τ (n + 1) ω))).image
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (hX_cont ω).norm)).bddAbove) ⟨_, 0, by simp, rfl⟩
        (Set.image_mono (Iic_subset_Iic.mpr (hτ_mono ω (Nat.le_succ n))))) hp0.le)
  have hSn_tend : ∀ ω, Tendsto (fun n : ℕ ↦ ENNReal.ofReal (S_n n ω ^ p)) atTop
      (𝓝 (ENNReal.ofReal (S_L ω ^ p))) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (M_T ω)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
    have hbdd := (hcomp.image (hX_cont ω).norm).bddAbove
    have hlt_all : ∀ t ≤ T.toNNReal, ‖X t ω‖ < R n := fun t ht ↦ by
      dsimp [R]
      linarith [norm_nonneg x₀, le_csSup hbdd ⟨t, ht, rfl⟩, (Nat.cast_le (α := ℝ)).mpr hn]
    have h0_le : ‖X 0 ω‖ ≤ R n := (hlt_all 0 bot_le).le
    have hτ_eq : τ n ω = T.toNNReal := by
      simp only [τ, h0_le, ↓reduceIte]
      exact boundedHitStop_eq_of_forall_lt T.toNNReal (R n) X hX_cont hlt_all
    dsimp [S_n, S_L]; rw [hτ_eq]
  have hSn_meas : ∀ n, Measurable (S_n n) := fun n ↦
    (measurable_sSup_Iic_stopped hX_adapt hX_cont T.toNNReal (hτ_le n)
      (fun t ht ↦ stoppedHitStop_measurableSet hX_adapt hX_cont T.toNNReal (R n) ht) L).mono
      (ℱ.le T.toNNReal) le_rfl
  have hSL_lint_le : ∫⁻ ω, ENNReal.ofReal (S_L ω ^ p) ∂P ≤
      ENNReal.ofReal (2 * 4 ^ (p - 1) * ‖x₀‖ ^ p + 1) := by
    have h_mct := lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((hSn_meas n).pow_const p).ennreal_ofReal.aemeasurable)
      (ae_of_all P fun ω _ _ hmn ↦ hSn_mono hmn ω) (ae_of_all P hSn_tend)
    refine le_of_tendsto h_mct (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hSn_bd n).1
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hSn_nn n ω) _)]
    exact ENNReal.ofReal_le_ofReal (hSn_bd n).2
  have hSL_int : Integrable (fun ω ↦ S_L ω ^ p) P := by
    refine ⟨(hSL_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖S_L ω ^ p‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (S_L ω ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (hSL_nn ω) _)]
      _ ≤ ENNReal.ofReal (2 * 4 ^ (p - 1) * ‖x₀‖ ^ p + 1) := hSL_lint_le
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hSL_int_le : ∫ ω, S_L ω ^ p ∂P ≤ 2 * 4 ^ (p - 1) * ‖x₀‖ ^ p + 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hSL_int
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hSL_nn ω) _)]
    exact hSL_lint_le
  have hMT_le_SL : ∀ ω, M_T ω ≤ Real.exp (L * T) * S_L ω := fun ω ↦ by
    have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
    have hcont : Continuous fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖ :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul (hX_cont ω).norm
    refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_coe : (t : ℝ) ≤ T := by
      simpa only [Real.coe_toNNReal T hT.le] using NNReal.coe_le_coe.mpr ht
    have hS := le_csSup (hcomp.image hcont).bddAbove ⟨t, ht, rfl⟩
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_coe hL.le)
    calc ‖X t ω‖
        = Real.exp (L * (t : ℝ)) * (Real.exp (-L * (t : ℝ)) * ‖X t ω‖) := by
          rw [← mul_assoc, ← Real.exp_add, show L * (t : ℝ) + -L * (t : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (L * T) * S_L ω :=
          mul_le_mul hexp hS (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hMT_pow_le : ∀ ω, M_T ω ^ p ≤ Real.exp (p * L * T) * S_L ω ^ p := fun ω ↦ by
    have h1 := Real.rpow_le_rpow (hMT_nn ω) (hMT_le_SL ω) hp0.le
    rw [Real.mul_rpow (Real.exp_pos _).le (hSL_nn ω), ← Real.exp_mul] at h1
    exact h1.trans_eq (by ring_nf)
  have hMT_int : Integrable (fun ω ↦ M_T ω ^ p) P := by
    refine (hSL_int.const_mul (Real.exp (p * L * T))).mono'
      ((hMT_meas.pow_const p).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hMT_nn ω) _)]; exact hMT_pow_le ω
  have hMT_int_le : ∫ ω, M_T ω ^ p ∂P ≤ C_M * (1 + ‖x₀‖ ^ p) := by
    have h1 := integral_mono hMT_int (hSL_int.const_mul (Real.exp (p * L * T))) hMT_pow_le
    rw [integral_const_mul] at h1
    have h2 : 2 * (4 : ℝ) ^ (p - 1) * ‖x₀‖ ^ p + 1 ≤
        max (2 * (4 : ℝ) ^ (p - 1)) 1 * (1 + ‖x₀‖ ^ p) := by
      nlinarith [le_max_left (2 * (4 : ℝ) ^ (p - 1)) 1, le_max_right (2 * (4 : ℝ) ^ (p - 1)) 1,
        Real.rpow_nonneg (norm_nonneg x₀) p]
    exact h1.trans ((mul_le_mul_of_nonneg_left (hSL_int_le.trans h2)
      (Real.exp_pos _).le).trans_eq (by dsimp [C_M]; ring))
  refine ⟨⟨hMT_int, hMT_int_le.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))⟩, ?_⟩
  let M_Φ : Ω → ℝ := fun ω ↦ M_g * (1 + M_T ω)
  have hMΦ_nn : ∀ ω, 0 ≤ M_Φ ω := fun ω ↦ mul_nonneg hM.le (by linarith [hMT_nn ω])
  have hMΦ_pow_le : ∀ ω, M_Φ ω ^ p ≤ M_g ^ p * 2 ^ (p - 1) * (1 + M_T ω ^ p) := fun ω ↦ by
    dsimp [M_Φ]
    rw [Real.mul_rpow hM.le (by linarith [hMT_nn ω])]
    have h2 := rpow_add_two_le hp1.le zero_le_one (hMT_nn ω)
    rw [Real.one_rpow] at h2
    exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM.le _)).trans_eq (by ring)
  have h1M : Integrable (fun ω ↦ 1 + M_T ω ^ p) P := (integrable_const (1 : ℝ)).add hMT_int
  have hMΦ_int : Integrable (fun ω ↦ M_Φ ω ^ p) P := by
    refine (h1M.const_mul (M_g ^ p * 2 ^ (p - 1))).mono'
      (((hMT_meas.const_add 1 |>.const_mul M_g).pow_const p).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hMΦ_nn ω) _)]; exact hMΦ_pow_le ω
  have hMΦ_int_le : ∫ ω, M_Φ ω ^ p ∂P ≤ C_Φ * (1 + ‖x₀‖ ^ p) := by
    have h1 := integral_mono hMΦ_int (h1M.const_mul (M_g ^ p * 2 ^ (p - 1))) hMΦ_pow_le
    rw [integral_const_mul, integral_add (integrable_const _) hMT_int, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have hle1 : 1 + ∫ ω, M_T ω ^ p ∂P ≤ (1 + C_M) * (1 + ‖x₀‖ ^ p) := by
      have := Real.rpow_nonneg (norm_nonneg x₀) p; nlinarith [hMT_int_le]
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (by dsimp [C_Φ]; ring))
  have hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal
      (fun s ω ↦ σ (s : ℝ) (X s ω) (e₀ j)) := fun j ↦ by
    rw [isStronglyProgressiveOn_iff]; intro u _
    have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
    have hX_prog := hX_adapt.isStronglyProgressive_of_continuous hX_cont
    have hfst : @Measurable (Iic u × Ω) ℝ (Subtype.instMeasurableSpace.prod (ℱ u)) _
        (fun p ↦ ((p.1 : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp (@measurable_fst (Iic u) Ω Subtype.instMeasurableSpace (ℱ u)))
    exact ((hσ_meas j).comp (hfst.prodMk (hX_prog u).measurable)).stronglyMeasurable
  have hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis b e₀ (σ (s : ℝ) (X s ω)) := fun s ω hs _ ↦ hσ_symm s hs (X s ω)
  have hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖σ (s.toNNReal : ℝ) (X s.toNNReal ω)‖ ≤ M_Φ ω :=
    ae_of_all _ fun ω s hs ↦ by
      rw [Real.coe_toNNReal s hs.1.le]
      exact ((hasLinearGrowth_iff.mp hσ_lg).2 s hs.1 (X s.toNNReal ω)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_le_MT ω hs.2)) hM.le)
  obtain ⟨⟨I₁, Y, hI₁_conv, _, hY_s_meas, hY_ae_int, hY_prod_int, hI₁_fac, hY_bdg⟩, _⟩ :=
    hfac hβ hη.1 hη.2 le_rfl hT hΦ_prog hΦ_symm hMΦ_nn hMΦ_int hΦ_bd
  let g_un : ℝ → Ω → ℝ := fun s ω ↦ M_g * (1 + ‖X s.toNNReal ω‖)
  have hg_nn : ∀ s ω, 0 ≤ g_un s ω := fun s ω ↦ mul_nonneg hM.le (by positivity)
  have hg_s_meas : ∀ ω, AEStronglyMeasurable (fun s ↦ g_un s ω) (volume.restrict (Ioo 0 T)) :=
    fun ω ↦ (continuous_const.mul (continuous_const.add
      ((hX_cont ω).comp continuous_real_toNNReal).norm)).aestronglyMeasurable
  have hg_prod_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g_un q.1 q.2)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hraw := (aestronglyMeasurable_stopped_growth (P := P) (T := T) M_g hX_adapt hX_cont
      (τ := fun _ ↦ T.toNNReal) (fun t _ ↦ by by_cases h : T.toNNReal ≤ t <;> simp [h])).2
    refine hraw.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with q hq1
    simp [g_un, Real.toNNReal_le_toNNReal hq1.2.le]
  have hg_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) T, g_un s ω ≤ M_Φ ω := ae_of_all _ fun ω s hs ↦
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_le_MT ω hs.2.le)) hM.le
  have hbdg_Y := weighted_bdg_trace_rpow_integral_le hemb hp2 hT le_rfl hC_bdg hC₀ h2ηr
    (fun {u} hu ↦ by simpa only [add_zero] using htr le_rfl hu)
    (fun s hs ↦ integral_Ioo_sub_rpow_exp_le h2ηr hp0.le le_rfl hs)
    hΦ_prog hΦ_symm hg_nn hg_s_meas hg_prod_meas hMΦ_int hg_bd
    (fun s hs ω ↦ by
      rw [Real.coe_toNNReal s hs.1.le]
      exact (hasLinearGrowth_iff.mp hσ_lg).2 s hs.1 (X s.toNNReal ω))
    hY_prod_int hY_bdg
  have hY_int : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) P :=
    hY_prod_int.integral_prod_right
  have hY_int_le : ∫ ω, (∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) ∂P ≤ C_mom * (1 + ‖x₀‖ ^ p) := by
    have h0_eq : (fun ω ↦ ∫ t in Ioo 0 T, (Real.exp (-0 * t) * ‖Y t.toNNReal ω‖) ^ p) =
        fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p := by ext ω; simp
    have h0_g : ∫ ω, (∫ s in Ioo 0 T, (Real.exp (-0 * s) * g_un s ω) ^ p) ∂P ≤
        T * C_Φ * (1 + ‖x₀‖ ^ p) := by
      have hg_int_p : Integrable (fun ω ↦ ∫ s in Ioo 0 T, g_un s ω ^ p) P := by
        simpa using hbdg_Y.1.integral_prod_right
      have h_pw : ∀ᵐ ω ∂P, ∫ s in Ioo 0 T, g_un s ω ^ p ≤ T * M_Φ ω ^ p :=
        hg_bd.mono fun ω hω ↦ by
          have hint1 : IntegrableOn (fun s ↦ g_un s ω ^ p) (Ioo 0 T) volume := by
            refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M_Φ ω ^ p)).mono'
              (((hg_s_meas ω).aemeasurable.pow_const p).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn s ω) _)]
            exact Real.rpow_le_rpow (hg_nn s ω) (hω s hs) hp0.le
          refine (setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun s hs ↦ Real.rpow_le_rpow (hg_nn s ω) (hω s hs) hp0.le).trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le]
      have h_int := integral_mono_ae hg_int_p (hMΦ_int.const_mul T) h_pw
      rw [integral_const_mul] at h_int
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact h_int.trans ((mul_le_mul_of_nonneg_left hMΦ_int_le hT.le).trans_eq (by ring))
    have hK0_nn : 0 ≤ K₀ := div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
    have hCZ_nn : 0 ≤ C_Z := mul_nonneg (mul_nonneg hC_bdg.le
      (Real.rpow_nonneg (mul_nonneg hC₀.le (sq_nonneg _)) _)) (Real.rpow_nonneg hK0_nn _)
    have hY_bd2 := hbdg_Y.2; rw [h0_eq] at hY_bd2
    exact (hY_bd2.trans (mul_le_mul_of_nonneg_left h0_g (mul_nonneg hCZ_nn hK0_nn))).trans
      ((by ring : C_Z * K₀ * (T * C_Φ * (1 + ‖x₀‖ ^ p)) =
        (C_Z * K₀ * T * C_Φ) * (1 + ‖x₀‖ ^ p)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have h_drift_aux : ∀ {f : ℝ → H → H}, Measurable (Function.uncurry f) → HasLinearGrowth M_g f →
      Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖f s (X s.toNNReal ω)‖ ^ p) P ∧
      (∫ ω, (∫ s in Ioo 0 T, ‖f s (X s.toNNReal ω)‖ ^ p) ∂P ≤ C_mom * (1 + ‖x₀‖ ^ p)) ∧
      ∀ ω, AEStronglyMeasurable (fun s ↦ f s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume := by
    intro f hf_m hf_lg
    have hf_bd : ∀ ω {s : ℝ}, s ∈ Ioo (0 : ℝ) T → ‖f s (X s.toNNReal ω)‖ ^ p ≤ M_Φ ω ^ p :=
      fun ω s hs ↦ Real.rpow_le_rpow (norm_nonneg _)
        (((hasLinearGrowth_iff.mp hf_lg).2 s hs.1 (X s.toNNReal ω)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_le_MT ω hs.2.le)) hM.le)) hp0.le
    have hpw_int : ∀ ω, AEStronglyMeasurable (fun s ↦ f s (X s.toNNReal ω))
          (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume := fun ω ↦ by
      have hsm := aestronglyMeasurable_comp_uncurry_Ioo (T := T) hf_m hX_cont ω
      refine ⟨hsm, (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M_Φ ω ^ p)).mono'
        ((hsm.norm.aemeasurable.pow_const p).aestronglyMeasurable) ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hf_bd ω hs
    have h1_prod : Integrable (fun q : ℝ × Ω ↦ M_Φ q.2 ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) := by
      simpa using (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) volume).mul_prod hMΦ_int
    have hf_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖f q.1 (X q.1.toNNReal q.2)‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) := by
      refine h1_prod.mono'
        (((aestronglyMeasurable_uncurry_mild hf_m hX_adapt hX_cont).norm).aemeasurable.pow_const
          p).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with q hq1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hf_bd q.2 hq1
    have hint_ω : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖f s (X s.toNNReal ω)‖ ^ p) P :=
      hf_prod_int.integral_prod_right
    have h_pw_le : ∀ ω, ∫ s in Ioo 0 T, ‖f s (X s.toNNReal ω)‖ ^ p ≤ T * M_Φ ω ^ p := fun ω ↦
      (setIntegral_mono_on (hpw_int ω).2 (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo (fun s hs ↦ hf_bd ω hs)).trans_eq (by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le])
    have h_int_le : ∫ ω, (∫ s in Ioo 0 T, ‖f s (X s.toNNReal ω)‖ ^ p) ∂P ≤
        C_mom * (1 + ‖x₀‖ ^ p) := by
      have h1 := integral_mono hint_ω (hMΦ_int.const_mul T) h_pw_le
      rw [integral_const_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hMΦ_int_le hT.le).trans
        ((by ring : T * (C_Φ * (1 + ‖x₀‖ ^ p)) = (T * C_Φ) * (1 + ‖x₀‖ ^ p)).le.trans
          (mul_le_mul_of_nonneg_right ((le_max_right C_M (T * C_Φ)).trans (le_max_left _ _))
            (by positivity))))
    exact ⟨hint_ω, h_int_le, hpw_int⟩
  obtain ⟨hb_int, hb_int_le, hb_pw⟩ := h_drift_aux hb_meas hb_lg
  obtain ⟨hF_int, hF_int_le, hF_pw⟩ := h_drift_aux hF_meas hF_lg
  obtain ⟨_, I, hI_conv, hX_all⟩ :=
    mild_eq_ae_forall_Icc hgap.tendsto_atTop hϑ hpϑ hT hb_meas hF_meas hb_lg hF_lg hX_sol
  have hI_eq_I1 : ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, I t ω = I₁ t ω := by
    have hI₁_eq : (fun (s : ℝ≥0) ω ↦ if (s : ℝ) ≤ T then
        (if s ≤ (fun _ ↦ T.toNNReal) ω then σ (s : ℝ) (X s ω) else 0) else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : ℝ) ≤ T then σ (s : ℝ) (X s ω) else 0 := by
      funext s ω; split_ifs with hsT hle
      · rfl
      · exact absurd ((Real.le_toNNReal_iff_coe_le hT.le).mpr hsT) hle
      · rfl
    exact isMildStochasticConv_ae_eq_stopped hβ hT (fun _ ↦ le_rfl)
      (fun t _ ↦ by by_cases h : T.toNNReal ≤ t <;> simp [h])
      hI_conv (hI₁_eq.symm ▸ hI₁_conv)
  refine ⟨Y, hb_int, hF_int, hY_int, hb_int_le, hF_int_le, hY_int_le, ?_⟩
  filter_upwards [hX_all, hI_eq_I1, hI₁_fac, hY_ae_int] with ω hω_eq hω_I hω_fac hω_Yint
  refine ⟨(hb_pw ω).1, (hb_pw ω).2, (hF_pw ω).1, (hF_pw ω).2, hY_s_meas ω, hω_Yint,
    fun t ht ↦ ?_⟩
  rw [hω_eq t ht, hω_I t.toNNReal (Real.toNNReal_le_toNNReal ht.2), hω_fac t ht]
  abel

/-- Non-degenerate $\ell^2(\mathbb{N}, \mathbb{R})$ witness for
`mildSolution_moment_factorization_of_isSpectralEmbedding` with strictly positive $L^8$ supremum
moment. -/
private theorem witness_mildMomentFactorization_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev := fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      ∃ (hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
          (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1)
        (C_mom : ℝ) (_ : 0 < C_mom) (η : ℝ) (_ : η ∈ Ioo (1 / (8 : ℝ)) ((1 / 2 : ℝ) / 2))
        (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℕ → ℝ≥0 → Ω → ℝ)
        (X : ℝ≥0 → Ω → H),
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          (fun k ↦ b k) (1 / 2) 0 0
          (fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0) 0 X ∧
        0 < ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic (1 : ℝ).toNNReal)) ^ (8 : ℝ) ∂P ∧
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic (1 : ℝ).toNNReal)) ^ (8 : ℝ) ∂P ≤
          C_mom * (1 + ‖(0 : H)‖ ^ (8 : ℝ)) := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, hemb⟩ := isSpectralEmbedding_dirichlet_l2
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ (_ : Ω) ↦ (ContinuousLinearMap.id ℝ H) (b j)) := fun _ _ _ ↦
    stronglyMeasurable_const
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b (fun k ↦ b k) (ContinuousLinearMap.id ℝ H) := by
    intro _ _ _ _; simp [isSymmetricOnBasis_iff]
  obtain ⟨I, _, hI_conv, _⟩ :=
    mildConvFactorization_of_isSpectralEmbedding hemb (p := 8) (by norm_num) hβ
      (α := 3 / 16) (lam := 0) (T := 1) (by norm_num) (by norm_num) le_rfl one_pos
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _)
      (Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  obtain ⟨J, hJ, hae⟩ := (isMildStochasticConv_iff.mp hI_conv).2.2.2 1 0
  have hpos_I : 0 < ∫ ω, ⟪I 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
    have heq_lhs : (fun ω ↦ ⟪I 1 ω, b 0⟫_ℝ ^ 2) =ᵐ[P] fun ω ↦ ‖J 1 ω‖ ^ 2 :=
      hae.mono fun ω hω ↦ by simp [hω, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq_lhs, hJ.integral_norm_sq_eq le_rfl]
    simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul, NNReal.coe_one, ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
      sq_abs, mul_pow, Nat.cast_zero, zero_add, add_zero]
    have hcongr : ∫ s in Icc (0 : ℝ) 1, Real.exp (-Real.pi ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2 *
        (innerSL ℝ ((if (s.toNNReal : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0)
          (b 0))).hilbertSchmidtNorm ^ 2 =
        ∫ s in Icc (0 : ℝ) 1, Real.exp (-Real.pi ^ 2 * (1 - s)) ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
        simp only [hs.2, ↓reduceIte, ContinuousLinearMap.id_apply, hilbertSchmidtNorm_innerSL_sq,
          b.orthonormal.norm_eq_one 0, one_pow, mul_one]
    rw [hcongr]
    have hc : Continuous fun s : ℝ ↦ Real.exp (-Real.pi ^ 2 * (1 - s)) ^ 2 := by fun_prop
    refine (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]; exact Real.exp_pos _ :
      0 < ∫ _ in Icc (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2)).trans_le
      (setIntegral_mono_on (integrableOn_const (by simp)) hc.continuousOn.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ by
          rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [Real.pi_pos, hs.1])
  let mH : MeasurableSpace H := borel H
  have hBorel : BorelSpace H := ⟨rfl⟩
  let σ : ℝ → H → (H →L[ℝ] H) := fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0
  have hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (b j)) := fun j ↦ by
    have heq : (fun q : ℝ × H ↦ σ q.1 q.2 (b j)) = fun q ↦ if q.1 ≤ 1 then b j else 0 := by
      ext q; dsimp [σ]; split_ifs <;> simp
    exact heq ▸ Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      measurable_const measurable_const
  have hσ_lg : HasLinearGrowth 1 σ := hasLinearGrowth_iff.mpr ⟨zero_lt_one, fun t _ x ↦ by
    dsimp [σ]; split_ifs
    · exact ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg x])
    · rw [norm_zero]; exact mul_nonneg zero_le_one (by positivity)⟩
  have hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b (fun k ↦ b k) (σ t x) := fun t _ x ↦ by
    dsimp [σ]; split_ifs <;> simp [isSymmetricOnBasis_iff]
  obtain ⟨C_mom, hC_pos, η, hη, hclause⟩ :=
    mildSolution_moment_factorization_of_isSpectralEmbedding hemb
      (ϑ := 1 / 2) (M_g := 1) (T := 1) (p := 8) (by norm_num) one_pos one_pos (by norm_num)
  have hI_sol : IsBurgersWeakMildSolution ℱ P β
      b (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2)
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (fun k ↦ b k) (1 / 2) 0 0 σ 0 I :=
    isBurgersWeakMildSolution_iff.mpr ⟨hβ, (isMildStochasticConv_iff.mp hI_conv).1,
      (isMildStochasticConv_iff.mp hI_conv).2.1, I, hI_conv, fun _ ↦
        ae_of_all _ fun _ ↦ by simp [burgersConvOp_apply]⟩
  have hzero_lg : HasLinearGrowth 1 (0 : ℝ → H → H) := hasLinearGrowth_iff.mpr
    ⟨zero_lt_one, fun _ _ x ↦ by simp only [Pi.zero_apply, norm_zero]; positivity⟩
  obtain ⟨⟨hM_int, hM_le⟩, _⟩ :=
    hclause measurable_const measurable_const hσ_meas hzero_lg hzero_lg hσ_lg hσ_symm hI_sol
  have hcomp : IsCompact (Iic (1 : ℝ).toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
  have hS_nn : ∀ ω, 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic (1 : ℝ).toNNReal) := fun ω ↦
    (norm_nonneg (I 0 ω)).trans (le_csSup
      (hcomp.image ((isMildStochasticConv_iff.mp hI_conv).2.1 ω).norm).bddAbove ⟨0, by simp, rfl⟩)
  have hS_pos :
      0 < ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic (1 : ℝ).toNNReal)) ^ (8 : ℝ) ∂P := by
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) _) (fun heq ↦ ?_)
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ Real.rpow_nonneg (hS_nn ω) _) hM_int).mp heq.symm
    have hae_inner : (fun ω ↦ ⟪I 1 ω, b 0⟫_ℝ ^ 2) =ᵐ[P] 0 := hae0.mono fun ω hω ↦ by
      have hS0 : sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic (1 : ℝ).toNNReal) = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nn ω) (Ne.symm hne)) _).ne' hω
      have h1 : ‖I 1 ω‖ ≤ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic (1 : ℝ).toNNReal) := by
        simpa only [Real.toNNReal_one] using le_csSup (hcomp.image
          ((isMildStochasticConv_iff.mp hI_conv).2.1 ω).norm).bddAbove ⟨1, by simp, rfl⟩
      simp [norm_eq_zero.mp (le_antisymm (h1.trans_eq hS0) (norm_nonneg _))]
    simp only [integral_congr_ae hae_inner, Pi.zero_apply, integral_zero] at hpos_I
    exact lt_irrefl 0 hpos_I
  exact ⟨H, inst1, inst2, inst3, mH, hBorel, instN, b, hemb, C_mom, hC_pos, η, hη, Ω, mΩ,
    hNontriv, ℱ, P, β, I, hI_sol, hS_pos, hM_le⟩

end PaperLib.ProbabilityTheory

end
