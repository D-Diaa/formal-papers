module

public import PaperLib.Probability.Diffusion.JumpDiffusion.Defs

import PaperLib.Probability.StochasticCalculus.PoissonIntegral.FiniteIntensity
import PaperLib.Probability.StochasticIntegration.PoissonIntegral.L2Isometry
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Fast-Scale Time-Rescaling Covariance for Symmetric Jump-Diffusion SDEs

Exact $\alpha$-stable time-rescaling covariance for filtered symmetric pure-jump Lévy drivers,
adapted càdlàg stochastic-integral jump-SDE flows, and full jump-SDE realizations:

1. Under `ν.map (r • ·) = ENNReal.ofReal (r ^ α) • ν` (`α > 0`, `ε > 0`), rescaling time by
   `t ↦ t / ε` and amplitude by `ε ^ (1 / α)` preserves `HasSymmetricLevyDriver`
   (`HasSymmetricLevyDriver.timeRescale`).
2. Using the pathwise finite-intensity decomposition of compensated Poisson integrals
   (`compensatedPoissonIntegral_eq_setIntegral_sub_of_finite`) together with reflection symmetry of
   `ν` on the annulus `closedBall 0 (max 1 ε^(-1/α)) \ closedBall 0 (min 1 ε^(-1/α))`,
   rescaling `Y y t ↦ Y y (t / ε)`, `f ↦ ε⁻¹ • f`, and `δ ↦ ε ^ (-1 / α) • δ` preserves
   `HasCadlagJumpSDEFlow` (`HasCadlagJumpSDEFlow.timeRescale`), `IsSymmetricJumpSDERealization`
   (`IsSymmetricJumpSDERealization.timeRescale`), and its specialization to
   `isotropicStableLevyMeasure d α c`
   (`IsSymmetricJumpSDERealization.timeRescale_isotropicStableLevyMeasure`).

## Main declarations

* `PaperLib.ProbabilityTheory.HasSymmetricLevyDriver.timeRescale`,
* `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow.timeRescale`,
* `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.timeRescale`,
* `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.timeRescale_isotropicStableLevyMeasure`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

section TimeRescaling

private lemma isCadlag_comp_div {E : Type*} [TopologicalSpace E] {g : ℝ≥0 → E}
    (hg : IsCadlag g) {ε : ℝ} (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    IsCadlag (fun t : ℝ≥0 ↦ g (t / cε)) := by
  intro cε
  have hcε : 0 < cε := hε
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · have htend : Tendsto (fun t : ℝ≥0 ↦ t / cε) (𝓝[>] t₀) (𝓝[>] (t₀ / cε)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Tendsto.mono_left ((continuous_id.div_const cε).tendsto t₀) nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      exact div_lt_div_of_pos_right ht hcε
    exact (hg.isRightContinuous (t₀ / cε)).tendsto.comp htend
  · have htend : Tendsto (fun t : ℝ≥0 ↦ t / cε) (𝓝[<] t₀) (𝓝[<] (t₀ / cε)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Tendsto.mono_left ((continuous_id.div_const cε).tendsto t₀) nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
      exact div_lt_div_of_pos_right ht hcε
    exact (hg.tendsto_nhdsLT (t₀ / cε)).imp fun _ hlim ↦ hlim.comp htend

private lemma tendsto_toNNReal_nhdsLT {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦ r.toNNReal) (𝓝[<] (s : ℝ)) (𝓝[<] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Tendsto.mono_left (by simpa only [Real.toNNReal_coe] using
      continuous_real_toNNReal.tendsto (s : ℝ)) nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < (s : ℝ))
  rw [mem_Iio, ← NNReal.coe_lt_coe, Real.coe_toNNReal']
  exact max_lt hr hs

private lemma pathLeftLim_smul_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : IsCadlag g) (rε : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    pathLeftLim (fun r : ℝ ↦ rε • g (r.toNNReal / cε)) (s : ℝ) =
      rε • pathLeftLim (fun r : ℝ ↦ g r.toNNReal) ((s / cε : ℝ≥0) : ℝ) := by
  intro cε
  rcases eq_or_lt_of_le (zero_le (a := s)) with hs0 | hs
  · rw [← hs0]; simp
  · have hsc_pos : 0 < s / cε := div_pos hs hε
    rw [pathLeftLim_def, ite_eq_right (not_le.mpr (show (0 : ℝ) < s from hs)),
      pathLeftLim_def, ite_eq_right (not_le.mpr (show (0 : ℝ) < (s / cε : ℝ≥0) from hsc_pos))]
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT (s / cε)
    have hto_div : Tendsto (fun r : ℝ ↦ r.toNNReal / cε) (𝓝[<] (s : ℝ)) (𝓝[<] (s / cε)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.div_const cε).tendsto s).comp
          ((tendsto_toNNReal_nhdsLT hs).mono_right nhdsWithin_le_nhds)) ?_
      filter_upwards [(tendsto_toNNReal_nhdsLT hs).eventually self_mem_nhdsWithin] with r
        (hr : r.toNNReal < s)
      exact div_lt_div_of_pos_right hr hε
    have h1 : Tendsto (fun r : ℝ ↦ rε • g (r.toNNReal / cε)) (𝓝[<] (s : ℝ)) (𝓝 (rε • l)) :=
      tendsto_const_nhds.smul (hl.comp hto_div)
    have h2 : Tendsto (fun r : ℝ ↦ g r.toNNReal) (𝓝[<] ((s / cε : ℝ≥0) : ℝ)) (𝓝 l) :=
      hl.comp (tendsto_toNNReal_nhdsLT hsc_pos)
    rw [h1.limUnder_eq, h2.limUnder_eq]

private lemma pathLeftLim_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : IsCadlag g) {ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    pathLeftLim (fun r : ℝ ↦ g (r.toNNReal / cε)) (s : ℝ) =
      pathLeftLim (fun r : ℝ ↦ g r.toNNReal) ((s / cε : ℝ≥0) : ℝ) := by
  simpa only [one_smul] using pathLeftLim_smul_comp_div hg 1 hε s

private lemma pathJump_smul_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : IsCadlag g) {rε ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    pathJump (fun r : ℝ ↦ rε • g (r.toNNReal / cε)) (s : ℝ) =
      rε • pathJump (fun r : ℝ ↦ g r.toNNReal) ((s / cε : ℝ≥0) : ℝ) := by
  intro cε
  change rε • g ((s : ℝ).toNNReal / cε) -
      pathLeftLim (fun r : ℝ ↦ rε • g (r.toNNReal / cε)) (s : ℝ) =
    rε • (g ((s / cε : ℝ≥0) : ℝ).toNNReal -
      pathLeftLim (fun r : ℝ ↦ g r.toNNReal) ((s / cε : ℝ≥0) : ℝ))
  rw [Real.toNNReal_coe, Real.toNNReal_coe, pathLeftLim_smul_comp_div hg rε hε s, smul_sub]

private lemma nnvolume_map_mul {c : ℝ≥0} (hc : 0 < c) :
    TauCeti.nnvolume.map (fun s : ℝ≥0 ↦ c * s) = ENNReal.ofReal (c : ℝ)⁻¹ • TauCeti.nnvolume := by
  refine Measure.ext_of_Iic' _ _ (fun s ↦ ?_) (fun s ↦ ?_)
  · have hpre : (fun r : ℝ≥0 ↦ c * r) ⁻¹' Set.Iic s = Set.Iic (s / c) := by
      ext r; simp [mul_comm c r, le_div_iff₀ hc]
    rw [Measure.map_apply (measurable_const_mul c) measurableSet_Iic, hpre, TauCeti.nnvolume_Iic]
    exact ENNReal.coe_ne_top
  · have hpre : (fun r : ℝ≥0 ↦ c * r) ⁻¹' Set.Iic s = Set.Iic (s / c) := by
      ext r; simp [mul_comm c r, le_div_iff₀ hc]
    rw [Measure.map_apply (measurable_const_mul c) measurableSet_Iic, hpre,
      TauCeti.nnvolume_Iic, smul_apply, smul_eq_mul, TauCeti.nnvolume_Iic]
    have hinv : ENNReal.ofReal (c : ℝ)⁻¹ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
    rw [hinv, ← ENNReal.coe_mul, div_eq_inv_mul]

private lemma charFun_map_smul {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ.map (fun x ↦ r • x)) u = charFun μ (r • u) := by
  rw [charFun_apply, charFun_apply,
    integral_map (measurable_const_smul r).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [real_inner_smul_left, real_inner_smul_right]

private lemma isCadlag_smul_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : IsCadlag g) (rε : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    IsCadlag (fun t : ℝ≥0 ↦ rε • g (t / cε)) := by
  intro cε
  have hdiv := isCadlag_comp_div hg hε
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · exact (tendsto_const_nhds.smul (hdiv.isRightContinuous t₀).tendsto :
      Tendsto (fun t ↦ rε • g (t / cε)) (𝓝[>] t₀) (𝓝 (rε • g (t₀ / cε))))
  · obtain ⟨l, hl⟩ := hdiv.tendsto_nhdsLT t₀
    exact ⟨rε • l, tendsto_const_nhds.smul hl⟩

private lemma timeMeasure_map_div {c : ℝ≥0} (hc : 0 < c) (T : ℝ≥0) :
    (TauCeti.Probability.timeMeasure T).map (fun s : ℝ≥0 ↦ s / c) =
      ENNReal.ofReal (c : ℝ) • TauCeti.Probability.timeMeasure (T / c) := by
  refine Measure.ext_of_Iic' _ _ (fun s ↦ ?_) (fun s ↦ ?_)
  · rw [Measure.map_apply (measurable_div_const c) measurableSet_Iic]
    refine ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt ?_)
    rw [TauCeti.Probability.timeMeasure_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, ← TauCeti.nnvolume_def, TauCeti.nnvolume_Ioc]
    exact ENNReal.coe_lt_top
  · have hpre (u M : ℝ≥0) :
        ((fun r : ℝ≥0 ↦ r / c) ⁻¹' Set.Iic u) ∩ Set.Ioc 0 M = Set.Ioc 0 (min (c * u) M) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, le_min_iff,
        div_le_iff₀ hc]
      rw [mul_comm u c]; tauto
    have hpre2 (u M : ℝ≥0) : Set.Iic u ∩ Set.Ioc 0 M = Set.Ioc 0 (min u M) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
    have hmeas (M : ℝ≥0) (S : Set ℝ≥0) :
        TauCeti.Probability.timeMeasure M S = TauCeti.nnvolume (S ∩ Set.Ioc 0 M) := by
      rw [TauCeti.Probability.timeMeasure_def, Measure.restrict_apply' measurableSet_Ioc,
        ← TauCeti.nnvolume_def]
    rw [Measure.map_apply (measurable_div_const c) measurableSet_Iic, hmeas T, hpre s T,
      TauCeti.nnvolume_Ioc, tsub_zero, smul_apply, smul_eq_mul, hmeas (T / c),
      hpre2 s (T / c), TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.coe_mul, ENNReal.coe_inj, mul_min_of_nonneg _ _ (zero_le (a := c)),
      mul_div_cancel₀ _ hc.ne']

private lemma isFilteredPoissonRandomMeasure_timeRescale {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ν] {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    let rε : ℝ := ε ^ (1 / α)
    let ℱε : Filtration ℝ≥0 mΩ :=
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
        fun t ↦ ℱ.le (t / cε)⟩
    IsFilteredPoissonRandomMeasure ℱε
      (fun ω ↦ (N ω).map (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)))
      ν μ := by
  intro cε rε ℱε
  have hcε : 0 < cε := hε
  have hrε : 0 < rε := Real.rpow_pos_of_pos hε _
  have hrε_pow : rε ^ α = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hT_meas : Measurable
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) :=
    ((measurable_const_mul cε).comp measurable_fst).prodMk
      ((measurable_const_smul rε).comp measurable_snd)
  refine ⟨?_, ?_, ?_⟩
  · have hprm := hN.isPoisson.map hT_meas
    have hprod : (TauCeti.nnvolume.prod ν).map
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) =
        TauCeti.nnvolume.prod ν := by
      change (TauCeti.nnvolume.prod ν).map
          (Prod.map (fun s : ℝ≥0 ↦ cε * s) (fun z : EuclideanSpace ℝ (Fin d) ↦ rε • z)) =
        TauCeti.nnvolume.prod ν
      rw [← Measure.map_prod_map _ _ (measurable_const_mul cε) (measurable_const_smul rε),
        nnvolume_map_mul hcε, hscale hrε, hrε_pow]
      have : SFinite (ENNReal.ofReal ε • ν) := inferInstance
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        show (cε : ℝ) = ε from rfl, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
        inv_mul_cancel₀ hε.ne', ENNReal.ofReal_one, one_smul]
    rwa [hprod] at hprm
  · intro t
    have hrest : (fun ω ↦ ((N ω).map
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2))).restrict
          (Set.Iic t ×ˢ Set.univ)) =
        fun ω ↦ (((N ω).restrict (Set.Iic (t / cε) ×ˢ Set.univ)).map
          (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2))) := by
      ext ω S hS
      rw [Measure.restrict_apply hS, Measure.map_apply hT_meas (hS.inter (measurableSet_Iic.prod
        MeasurableSet.univ)), Measure.map_apply hT_meas hS,
        Measure.restrict_apply (hT_meas hS)]
      congr 1; ext ⟨u, z⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, Set.mem_univ,
        and_true, mul_comm cε u, ← le_div_iff₀ hcε]
    rw [hrest]
    exact (Measure.measurable_map _ hT_meas).comp
      (hN.measurable_restrict (t / cε))
  · intro s
    have hrest : (fun ω ↦ ((N ω).map
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2))).restrict
          (Set.Ioi s ×ˢ Set.univ)) =
        fun ω ↦ (((N ω).restrict (Set.Ioi (s / cε) ×ˢ Set.univ)).map
          (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2))) := by
      ext ω S hS
      rw [Measure.restrict_apply hS, Measure.map_apply hT_meas (hS.inter (measurableSet_Ioi.prod
        MeasurableSet.univ)), Measure.map_apply hT_meas hS,
        Measure.restrict_apply (hT_meas hS)]
      congr 1; ext ⟨u, z⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ,
        and_true, mul_comm cε u, ← div_lt_iff₀ hcε]
    rw [hrest]
    refine indep_of_indep_of_le_left (hN.indep_restrict_Ioi (s / cε)) ?_
    change MeasurableSpace.comap
        ((fun μ' : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
            μ'.map (fun p ↦ (cε * p.1, rε • p.2))) ∘
          (fun ω ↦ (N ω).restrict (Set.Ioi (s / cε) ×ˢ Set.univ))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_map _ hT_meas).comap_le

/-- Time-rescaling covariance of `HasSymmetricLevyDriver` under `ν.map (r • ·) = r ^ α • ν`
(`α > 0`, `ε > 0`). -/
theorem HasSymmetricLevyDriver.timeRescale {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hD : HasSymmetricLevyDriver ν μ ℱ L N) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    HasSymmetricLevyDriver ν μ
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
        fun t ↦ ℱ.le (t / cε)⟩
      (fun t ω ↦ ε ^ (1 / α) • L (t / cε) ω)
      (fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, ε ^ (1 / α) • p.2))) := by
  intro cε
  have hcε : 0 < cε := hε
  have hν : IsLevyMeasure ν := hD.isLevyMeasure
  have hsymm : ν.map Neg.neg = ν := hD.map_neg_eq
  have : SigmaFinite ν := hD.sigmaFinite
  have : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  let rε : ℝ := ε ^ (1 / α)
  have hrε : 0 < rε := Real.rpow_pos_of_pos hε _
  have hrε_pow : rε ^ α = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  refine ⟨hν, hsymm, ?_, fun t ↦ (hD.stronglyAdapted_L (t / cε)).const_smul rε, ?_,
    fun ω ↦ isCadlag_smul_comp_div (hD.isCadlag_L ω) rε hε,
    fun ω ↦ by simp [hD.zero_L ω],
    isFilteredPoissonRandomMeasure_timeRescale hD.isFilteredPoissonRandomMeasure hα hscale hε, ?_⟩
  · let τ := pureJumpLevyTriplet ν hν
    have hsem_scale : ∀ t : ℝ≥0,
        (levyKhintchineSemigroup τ (t / cε)).map (fun x ↦ rε • x) =
          levyKhintchineSemigroup τ t := fun t ↦ by
      let μt := (levyKhintchineSemigroup τ (t / cε)).map (fun x ↦ rε • x)
      have : IsProbabilityMeasure μt :=
        (Measure.isProbabilityMeasure_map_iff (measurable_const_smul rε).aemeasurable).mpr
          inferInstance
      refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
      rw [charFun_map_smul, charFun_levyKhintchineSemigroup,
        levyKhintchineExponent_pureJumpLevyTriplet_eq hν hsymm (rε • u),
        levyKhintchineExponent_pureJumpLevyTriplet_eq hν hsymm u,
        symmetricCosineExponent_smul_of_map_smul hrε (hscale hrε) u, hrε_pow]
      congr 1
      have hreal : ((t / cε : ℝ≥0) : ℝ) * (ε * symmetricCosineExponent ν u) =
          (t : ℝ) * symmetricCosineExponent ν u := by
        rw [NNReal.coe_div, show (cε : ℝ) = ε from rfl]; field_simp [hε.ne']
      exact_mod_cast hreal
    refine (isLevyTripletProcess_iff τ _ μ).mpr ⟨ae_of_all _ fun ω ↦ by
      simp [hD.zero_L ω], ?_, ?_, ?_⟩
    · intro s t
      refine ((hD.isLevyTripletProcess.indepFun_increment (s / cε) (t / cε)).comp
        (measurable_const_smul rε) (measurable_const_smul rε)).congr
        (ae_of_all _ fun ω ↦ rfl)
        (ae_of_all _ fun ω ↦ by dsimp only [Function.comp_apply]; rw [add_div, smul_sub])
    · intro t
      have hlaw := hD.isLevyTripletProcess.hasLaw (t / cε)
      refine ⟨(measurable_const_smul rε).comp_aemeasurable hlaw.aemeasurable, ?_⟩
      change μ.map ((fun x ↦ rε • x) ∘ L (t / cε)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_smul rε).aemeasurable
        hlaw.aemeasurable, hlaw.map_eq, hsem_scale t]
    · intro s t
      have hlaw := hD.isLevyTripletProcess.hasLaw_increment (s / cε) (t / cε)
      have heq : (fun ω ↦ rε • L ((s + t) / cε) ω - rε • L (s / cε) ω) =
          (fun x ↦ rε • x) ∘ fun ω ↦ L (s / cε + t / cε) ω - L (s / cε) ω := by
        funext ω; simp [Function.comp_apply, add_div, smul_sub]
      rw [heq]; refine ⟨(measurable_const_smul rε).comp_aemeasurable hlaw.aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_smul rε).aemeasurable
        hlaw.aemeasurable, hlaw.map_eq, hsem_scale t]
  · intro s t hst
    have heq : (fun ω ↦ rε • L (t / cε) ω - rε • L (s / cε) ω) =
        (fun x ↦ rε • x) ∘ fun ω ↦ L (t / cε) ω - L (s / cε) ω := by
      funext ω; simp [Function.comp_apply, smul_sub]
    rw [heq]
    refine indep_of_indep_of_le_left (hD.indep_incr (div_le_div_of_nonneg_right hst hε.le)) ?_
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_smul rε).comap_le
  · have hT_meas : Measurable
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) :=
      ((measurable_const_mul cε).comp measurable_fst).prodMk
        ((measurable_const_smul rε).comp measurable_snd)
    filter_upwards [hD.ae_jumpCount_eq] with ω hω S hS
    rw [Measure.map_apply hT_meas hS, hω (hT_meas hS)]
    let e : ℝ≥0 ≃ ℝ≥0 := Equiv.mulLeft₀ cε hcε.ne'
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun s ↦ ?_
    have he_symm : e.symm s = s / cε := by simp [e, div_eq_inv_mul, mul_comm]
    rw [he_symm]
    have hpos : (0 < s / cε) ↔ 0 < s := by simp [hcε]
    have hjump := pathJump_smul_comp_div (hD.isCadlag_L ω) (rε := rε) hε s
    have hne : pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ) ≠ 0 ↔
        pathJump (fun r : ℝ ↦ rε • L (r.toNNReal / cε) ω) (s : ℝ) ≠ 0 := by
      rw [hjump, smul_ne_zero_iff]
      exact ⟨fun h ↦ ⟨hrε.ne', h⟩, fun h ↦ h.2⟩
    have hmem : (s / cε, pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ)) ∈
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) ⁻¹' S ↔
        (s, pathJump (fun r : ℝ ↦ rε • L (r.toNNReal / cε) ω) (s : ℝ)) ∈ S := by
      rw [Set.mem_preimage, hjump, mul_div_cancel₀ _ hcε.ne']
    by_cases h1 : 0 < s ∧ pathJump (fun r : ℝ ↦ rε • L (r.toNNReal / cε) ω) (s : ℝ) ≠ 0 ∧
        (s, pathJump (fun r : ℝ ↦ rε • L (r.toNNReal / cε) ω) (s : ℝ)) ∈ S
    · have h2 : 0 < s / cε ∧ pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ) ≠ 0 ∧
          (s / cε, pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ)) ∈
            (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) ⁻¹' S :=
        (and_congr hpos (and_congr hne hmem)).mpr h1
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
    · have h2 : ¬ (0 < s / cε ∧
          pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ) ≠ 0 ∧
          (s / cε, pathJump (fun r : ℝ ↦ L r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ)) ∈
            (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) ⁻¹' S) :=
        mt (and_congr hpos (and_congr hne hmem)).mp h1
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1]

private lemma timeMeasure_prod_map_rescaled {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ν : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ν]
    {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) (S : ℝ≥0) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    let rε : ℝ := ε ^ (1 / α)
    (((TauCeti.Probability.timeMeasure S).prod μ).prod ν).map
        (fun p : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) ↦ ((p.1.1 / cε, p.1.2), rε⁻¹ • p.2)) =
      ((TauCeti.Probability.timeMeasure (S / cε)).prod μ).prod ν := by
  intro cε rε
  have hcε : 0 < cε := hε
  have hrε : 0 < rε := Real.rpow_pos_of_pos hε _
  have hrε_pow : rε ^ α = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hψ_map : ν.map (fun w ↦ rε⁻¹ • w) = ENNReal.ofReal ε⁻¹ • ν := by
    have hsc := hscale (inv_pos.mpr hrε)
    have hpow : (rε⁻¹) ^ α = ε⁻¹ := by rw [Real.inv_rpow hrε.le, hrε_pow]
    rwa [hpow] at hsc
  have hfn : (fun p : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) ↦ ((p.1.1 / cε, p.1.2), rε⁻¹ • p.2)) =
      Prod.map (Prod.map (fun s : ℝ≥0 ↦ s / cε) id) (fun w ↦ rε⁻¹ • w) := rfl
  have hm1 : Measurable (Prod.map (fun s : ℝ≥0 ↦ s / cε) (id : Ω → Ω)) :=
    ((measurable_div_const cε).comp measurable_fst).prodMk measurable_snd
  rw [hfn, ← Measure.map_prod_map _ _ hm1 (measurable_const_smul rε⁻¹),
    ← Measure.map_prod_map _ _ (measurable_div_const cε) measurable_id,
    timeMeasure_map_div hcε S, Measure.map_id, hψ_map]
  have : SFinite (ENNReal.ofReal ε⁻¹ • ν) := inferInstance
  rw [Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    show (cε : ℝ) = ε from rfl, ← ENNReal.ofReal_mul hε.le, mul_inv_cancel₀ hε.ne',
    ENNReal.ofReal_one, one_smul]

private lemma measurable_prodMap {α β γ δ : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] [mδ : MeasurableSpace δ]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : α × β ↦ (f p.1, g p.2)) :=
  (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)

private lemma measurable_mul_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ) {a : ℝ≥0} (ha : 0 < a) (hF : ∀ t, ℱ₂ (a * t) ≤ ℱ₁ t) :
    Measurable[ℱ₁.predictable, ℱ₂.predictable] (fun p : ℝ≥0 × Ω ↦ (a * p.1, p.2)) := by
  rw [ℱ₂.predictable_eq_generateFrom_elementarySets]
  refine @measurable_generateFrom (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℱ₁.predictable _ _ fun E hE ↦ ?_
  rcases ℱ₂.mem_elementarySets_iff.mp hE with ⟨A, hA, rfl⟩ | ⟨u, v, A, hA, rfl⟩
  · have hpre : (fun p : ℝ≥0 × Ω ↦ (a * p.1, p.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ A := by
      ext ⟨s, ω⟩; simp [mul_eq_zero, ha.ne']
    rw [hpre]
    have hA' : MeasurableSet[ℱ₂ (a * ⊥)] A := by
      rw [NNReal.bot_eq_zero, mul_zero]; exact (NNReal.bot_eq_zero ▸ hA)
    exact ℱ₁.measurableSet_predictable_of_mem_elementarySets
      (ℱ₁.singleton_bot_prod_mem_elementarySets (hF ⊥ _ hA'))
  · have hpre : (fun p : ℝ≥0 × Ω ↦ (a * p.1, p.2)) ⁻¹' (Set.Ioc u v ×ˢ A) =
        Set.Ioc (u / a) (v / a) ×ˢ A := by
      ext ⟨s, ω⟩; simp [mul_comm a s, ← div_lt_iff₀ ha, ← le_div_iff₀ ha]
    rw [hpre]
    have hA' : MeasurableSet[ℱ₂ (a * (u / a))] A := by
      rw [mul_div_cancel₀ _ ha.ne']; exact hA
    exact ℱ₁.measurableSet_predictable_of_mem_elementarySets
      (ℱ₁.Ioc_prod_mem_elementarySets (u / a) (v / a) (hF (u / a) _ hA'))

private lemma measurePreserving_of_forall_preimage {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (φ : α → β) (hφ : Measurable φ) (μ : Measure α) (ν : Measure β)
    (h : ∀ s : Set β, MeasurableSet s → μ (φ ⁻¹' s) = ν s) :
    MeasurePreserving φ μ ν :=
  ⟨hφ, Measure.ext fun s hs ↦ (Measure.map_apply hφ hs).trans (h s hs)⟩

private lemma measure_map_preimage_eq {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {φ : α → β} (hφ : Measurable φ) (μ : Measure α) {s : Set β} (hs : MeasurableSet s) :
    (μ.map φ) s = μ (φ ⁻¹' s) :=
  Measure.map_apply hφ hs

private lemma lp_ext_ae {α : Type*} [mα : MeasurableSpace α] {μ : Measure α}
    {f g : Lp ℝ 2 μ} (h : (f : α → ℝ) =ᵐ[μ] (g : α → ℝ)) : f = g :=
  Lp.ext h

private noncomputable def lp_comp_lin {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μa : Measure α} {μb : Measure β}
    (φ : β → α) (hmp : MeasurePreserving φ μb μa) :
    Lp ℝ 2 μa →ₗᵢ[ℝ] Lp ℝ 2 μb :=
  Lp.compMeasurePreservingₗᵢ ℝ φ hmp

private lemma lp_compMeasurePreserving_coeFn {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μa : Measure α} {μb : Measure β}
    {φ : β → α} (hmp : MeasurePreserving φ μb μa) (f : Lp ℝ 2 μa) :
    ((lp_comp_lin φ hmp f : Lp ℝ 2 μb) : β → ℝ) =ᵐ[μb] fun x ↦ f (φ x) :=
  Lp.coeFn_compMeasurePreserving f hmp

private lemma ae_comp_of_measurePreserving {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μa : Measure α} {μb : Measure β}
    {φ : β → α} (hmp : MeasurePreserving φ μb μa) {p : α → Prop} (hp : ∀ᵐ x ∂μa, p x) :
    ∀ᵐ y ∂μb, p (φ y) :=
  hmp.quasiMeasurePreserving.ae hp

private lemma indicatorConstLp_coeFn' {α : Type*} [mα : MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hfin : μ s ≠ ∞) (c : ℝ) :
    ((indicatorConstLp 2 hs hfin c : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] s.indicator fun _ ↦ c :=
  indicatorConstLp_coeFn

private lemma compensatedPoissonIntegral_timeRescale_ae {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ν] {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsCompensatedPoissonIntegrable ℱ ν μ H) (T : ℝ≥0) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    let rε : ℝ := ε ^ (1 / α)
    let ℱε : Filtration ℝ≥0 mΩ :=
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
        fun t ↦ ℱ.le (t / cε)⟩
    let Nε : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
      fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, rε • p.2))
    let Hε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s ω w ↦ H (s / cε) ω (rε⁻¹ • w)
    IsCompensatedPoissonIntegrable ℱε ν μ Hε ∧
      (compensatedPoissonIntegral ℱε Nε ν μ Hε T =ᵐ[μ]
        compensatedPoissonIntegral ℱ N ν μ H (T / cε)) := by
  intro cε rε ℱε Nε Hε
  have hcε : 0 < cε := hε
  have hrε : 0 < rε := Real.rpow_pos_of_pos hε _
  have hrε_pow : rε ^ α = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have := hN.isProbabilityMeasure
  have hNε := isFilteredPoissonRandomMeasure_timeRescale hN hα hscale hε
  let φ : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) → (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((p.1.1 / cε, p.1.2), rε⁻¹ • p.2)
  let φInv : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) → (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((cε * p.1.1, p.1.2), rε • p.2)
  have hφ_left : Function.LeftInverse φInv φ := fun ⟨⟨s, ω⟩, w⟩ ↦ by
    simp [φ, φInv, mul_div_cancel₀ _ hcε.ne', smul_inv_smul₀ hrε.ne']
  have hφ_amb_meas : Measurable φ :=
    measurable_prodMap (measurable_prodMap (measurable_div_const cε) measurable_id)
      (measurable_const_smul rε⁻¹)
  have hHε_memLp : ∀ S : ℝ≥0, MemLp
      (fun p : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) ↦ Hε p.1.1 p.1.2 p.2) 2
      (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) := fun S ↦
    (hH.memLp (S / cε)).comp_measurePreserving
      ⟨hφ_amb_meas, timeMeasure_prod_map_rescaled hα hscale hε S⟩
  let mPε : MeasurableSpace ((ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d)) :=
    ℱε.predictable.prod inferInstance
  let mP : MeasurableSpace ((ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d)) :=
    ℱ.predictable.prod inferInstance
  have hle : mP ≤ Prod.instMeasurableSpace := compensatedPoisson_predictable_prod_le ℱ
  have hφ_div_meas : Measurable[ℱε.predictable, ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (p.1 / cε, p.2)) := by
    simpa only [div_eq_inv_mul] using measurable_mul_predictable ℱε ℱ (inv_pos.mpr hcε)
      fun t ↦ le_of_eq (by simp [ℱε, div_eq_inv_mul])
  have hφ_meas : Measurable[mPε, mP] φ :=
    measurable_prodMap (mα := ℱε.predictable) (mγ := ℱ.predictable)
      hφ_div_meas (measurable_const_smul rε⁻¹)
  have hφInv_meas : Measurable[mP, mPε] φInv :=
    measurable_prodMap (mα := ℱ.predictable) (mγ := ℱε.predictable)
      (measurable_mul_predictable ℱ ℱε hcε
        (fun t ↦ le_of_eq (by simp [ℱε, mul_div_cancel_left₀ _ hcε.ne'])))
      (measurable_const_smul rε)
  have hmp_pre : ∀ E : Set ((ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d)), MeasurableSet[mP] E →
      compensatedPoissonMeasure ℱε μ ν T (φ ⁻¹' E) =
        compensatedPoissonMeasure ℱ μ ν (T / cε) E := fun E hE ↦ by
    have h_map := measure_map_preimage_eq (mα := Prod.instMeasurableSpace)
      (mβ := Prod.instMeasurableSpace) hφ_amb_meas
      (((TauCeti.Probability.timeMeasure T).prod μ).prod ν) (hle E hE)
    rw [compensatedPoissonMeasure_apply ℱε μ ν T (hφ_meas hE),
      compensatedPoissonMeasure_apply ℱ μ ν (T / cε) hE, ← h_map]
    exact congrArg (fun m : @Measure _ Prod.instMeasurableSpace ↦ m E)
      (timeMeasure_prod_map_rescaled hα hscale hε T)
  have hmp_symm : @MeasurePreserving _ _ mP mPε φInv
      (compensatedPoissonMeasure ℱ μ ν (T / cε)) (compensatedPoissonMeasure ℱε μ ν T) := by
    refine measurePreserving_of_forall_preimage (mα := mP) (mβ := mPε) φInv hφInv_meas _ _
      fun E hE ↦ ?_
    rw [← hmp_pre (φInv ⁻¹' E) (hφInv_meas hE), Set.preimage_preimage]
    congr 1; ext p; simp [hφ_left p]
  have hHε_sm : StronglyMeasurable[mPε]
      (fun p : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) ↦ Hε p.1.1 p.1.2 p.2) :=
    hH.stronglyMeasurable.comp_measurable hφ_meas
  have hHε : IsCompensatedPoissonIntegrable ℱε ν μ Hε := ⟨hHε_sm, hHε_memLp⟩
  refine ⟨hHε, ?_⟩
  let compLp := lp_comp_lin (mα := mPε) (mβ := mP) φInv hmp_symm
  let U : Lp ℝ 2 (compensatedPoissonMeasure ℱε μ ν T) →L[ℝ] Lp ℝ 2 μ :=
    (compensatedPoissonIntegralL2 hN (T / cε)).toContinuousLinearMap.comp
      compLp.toContinuousLinearMap
  have hU_eq : U = (compensatedPoissonIntegralL2 hNε T).toContinuousLinearMap := by
    refine eq_compensatedPoissonIntegralL2_of_indicatorConstLp hNε T U ?_
    intro a b hab A hA B hB hνB hfin
    let B' : Set (EuclideanSpace ℝ (Fin d)) := (fun z ↦ rε • z) ⁻¹' B
    have hB' : MeasurableSet B' := (measurable_const_smul rε) hB
    have hνB' : ν B' < ∞ := by
      rw [← Measure.map_apply (measurable_const_smul rε) hB, hscale hrε, hrε_pow, smul_apply,
        smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνB
    have hA' : MeasurableSet[ℱ (a / cε)] A := hA
    have hfin' : compensatedPoissonMeasure ℱ μ ν (T / cε)
        ((Set.Ioc (a / cε) (b / cε) ×ˢ A) ×ˢ B') ≠ ∞ := by
      rw [compensatedPoissonMeasure_Ioc_prod_prod _ _ _ _ _ _ hA' hB']
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
        hνB'.ne
    let hSε : MeasurableSet[mPε] ((Set.Ioc a b ×ˢ A) ×ˢ B) :=
      (measurableSet_predictable_Ioc_prod a b hA).prod hB
    let hS : MeasurableSet[mP] ((Set.Ioc (a / cε) (b / cε) ×ˢ A) ×ˢ B') :=
      (measurableSet_predictable_Ioc_prod (a / cε) (b / cε) hA').prod hB'
    let gε : Lp ℝ 2 (compensatedPoissonMeasure ℱε μ ν T) := indicatorConstLp 2 hSε hfin 1
    let g : Lp ℝ 2 (compensatedPoissonMeasure ℱ μ ν (T / cε)) := indicatorConstLp 2 hS hfin' 1
    have hcomp_g : compLp gε = g := by
      refine lp_ext_ae (mα := mP) ?_
      have h1 := lp_compMeasurePreserving_coeFn (mα := mPε) (mβ := mP) hmp_symm gε
      have h2 := indicatorConstLp_coeFn' (mα := mPε) (compensatedPoissonMeasure ℱε μ ν T) hSε hfin 1
      have h3 := indicatorConstLp_coeFn' (mα := mP) (compensatedPoissonMeasure ℱ μ ν (T / cε))
        hS hfin' 1
      filter_upwards [h1, ae_comp_of_measurePreserving (mα := mPε) (mβ := mP) hmp_symm h2,
        h3] with p hp1 hp2 hp3
      change ((compLp gε : _) p) = _ at hp1
      rw [hp1, hp3, show gε (φInv p) = _ from hp2]
      have hmem : φInv p ∈ (Set.Ioc a b ×ˢ A) ×ˢ B ↔
          p ∈ (Set.Ioc (a / cε) (b / cε) ×ˢ A) ×ˢ B' := by
        rcases p with ⟨⟨u, ω⟩, z⟩
        simp only [φInv, Set.mem_prod, Set.mem_Ioc, B', Set.mem_preimage, mul_comm cε u,
          ← div_lt_iff₀ hcε, ← le_div_iff₀ hcε]
      by_cases hp : p ∈ (Set.Ioc (a / cε) (b / cε) ×ˢ A) ×ˢ B'
      · simp [hp, hmem.mpr hp]
      · simp [hp, mt hmem.mp hp]
    change (compensatedPoissonIntegralL2 hN (T / cε)) (compLp gε) = _
    rw [hcomp_g, compensatedPoissonIntegralL2_indicatorConstLp hN (T / cε) (a / cε) (b / cε)
      (div_le_div_of_nonneg_right hab hε.le) hA' hB' hνB' 1, one_smul]
    apply Lp.ext
    filter_upwards [
      (memLp_elemCompPoisson hN (div_le_div_of_nonneg_right hab hε.le) hA' hB' hνB'
        (T / cε)).coeFn_toLp,
      (memLp_elemCompPoisson hNε hab hA hB hνB T).coeFn_toLp] with ω hL hR
    rw [hL, hR]
    simp only [elemCompPoisson_apply]
    have hT_meas : Measurable
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) :=
      measurable_prodMap (measurable_const_mul cε) (measurable_const_smul rε)
    have hN_eq : (N ω) ((fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (cε * p.1, rε • p.2)) ⁻¹'
        (Set.Ioc (min a T) (min b T) ×ˢ B)) =
        (N ω) (Set.Ioc (min (a / cε) (T / cε)) (min (b / cε) (T / cε)) ×ˢ B') := by
      congr 1; ext ⟨u, z⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, B', mul_comm cε u,
        ← div_lt_iff₀ hcε, ← le_div_iff₀ hcε, min_div_div_right hcε.le]
    rw [Measure.map_apply hT_meas (measurableSet_Ioc.prod hB), hN_eq]
    have hν_scale : (ν B).toReal = ε⁻¹ * (ν B').toReal := by
      rw [← Measure.map_apply (measurable_const_smul rε) hB, hscale hrε, hrε_pow, smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
      field_simp [hε.ne']
    rw [TauCeti.Probability.timeMeasure_Ioc, TauCeti.Probability.timeMeasure_Ioc,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', hν_scale]
    simp only [NNReal.coe_min, NNReal.coe_div, show (cε : ℝ) = ε from rfl]
    have hsub : max (min ((b : ℝ) / ε) ((T : ℝ) / ε) - (a : ℝ) / ε) 0 * (ν B').toReal =
        max (min (b : ℝ) (T : ℝ) - (a : ℝ)) 0 * (ε⁻¹ * (ν B').toReal) := by
      have h1 : min ((b : ℝ) / ε) ((T : ℝ) / ε) - (a : ℝ) / ε =
          (min (b : ℝ) (T : ℝ) - (a : ℝ)) * ε⁻¹ := by
        simp only [div_eq_mul_inv, ← sub_mul, ← min_mul_of_nonneg _ _ (inv_nonneg.mpr hε.le)]
      rw [h1]
      rcases le_or_gt 0 (min (b : ℝ) (T : ℝ) - (a : ℝ)) with h | h
      · rw [max_eq_left h, max_eq_left (mul_nonneg h (inv_nonneg.mpr hε.le)), mul_assoc]
      · rw [max_eq_right h.le,
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg h.le (inv_nonneg.mpr hε.le)),
          zero_mul, zero_mul]
    rw [hsub]
  have hcomp_toLp : compLp (hHε.toLp T) = hH.toLp (T / cε) := by
    refine lp_ext_ae (mα := mP) ?_
    filter_upwards [lp_compMeasurePreserving_coeFn (mα := mPε) (mβ := mP) hmp_symm (hHε.toLp T),
      ae_comp_of_measurePreserving (mα := mPε) (mβ := mP) hmp_symm
        (hHε.memLp_compensatedPoissonMeasure T).coeFn_toLp,
      (hH.memLp_compensatedPoissonMeasure (T / cε)).coeFn_toLp] with p hp1 hp2 hp3
    change ((compLp (hHε.toLp T) : _) p) = _ at hp1
    rw [hp1, show (hH.toLp (T / cε)) p = _ from hp3, show (hHε.toLp T) (φInv p) = _ from hp2]
    rcases p with ⟨⟨u, ω⟩, z⟩
    simp [Hε, φInv, mul_div_cancel_left₀ _ hcε.ne', inv_smul_smul₀ hrε.ne']
  have hL2_eq : compensatedPoissonIntegralL2 hNε T (hHε.toLp T) =
      compensatedPoissonIntegralL2 hN (T / cε) (hH.toLp (T / cε)) := by
    have hU_app := DFunLike.congr_fun hU_eq (hHε.toLp T)
    change (compensatedPoissonIntegralL2 hN (T / cε)) (compLp (hHε.toLp T)) = _ at hU_app
    rw [hcomp_toLp] at hU_app
    exact hU_app.symm
  filter_upwards [ae_eq_compensatedPoissonIntegralL2 hNε hHε T,
    ae_eq_compensatedPoissonIntegralL2 hN hH (T / cε)] with ω h1 h2
  rw [h1, h2, hL2_eq]

/-- Time-rescaling covariance of `HasCadlagJumpSDEFlow` under an $\alpha$-scaling symmetric Lévy
measure (`α > 0`, `ε > 0`). -/
theorem HasCadlagJumpSDEFlow.timeRescale {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hν : IsLevyMeasure ν) (hsymm : ν.map Neg.neg = ν)
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ)
    (hF : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y)
    {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    HasCadlagJumpSDEFlow ν (ε⁻¹ • f) (ε ^ (-1 / α) • δ) μ
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
        fun t ↦ ℱ.le (t / cε)⟩
      (fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, ε ^ (1 / α) • p.2)))
      (fun y t ω ↦ Y y (t / cε) ω) := by
  intro cε
  classical
  have hcε : 0 < cε := hε
  let rε : ℝ := ε ^ (1 / α)
  have hrε : 0 < rε := Real.rpow_pos_of_pos hε _
  have hrε_inv : ε ^ (-1 / α) = rε⁻¹ := by
    rw [show (-1 : ℝ) / α = -(1 / α) by ring, Real.rpow_neg hε.le]
  let ℱε : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
      fun t ↦ ℱ.le (t / cε)⟩
  let Nε : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, rε • p.2))
  let Yε : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun y t ω ↦ Y y (t / cε) ω
  have := hN.isProbabilityMeasure
  have : SigmaFinite ν := hν.sigmaFinite
  have hNε := isFilteredPoissonRandomMeasure_timeRescale hN hα hscale hε
  let φN : ℝ≥0 × EuclideanSpace ℝ (Fin d) ≃ₜ ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    Homeomorph.prodCongr (Homeomorph.mulLeft₀ cε hcε.ne') (Homeomorph.smulOfNeZero rε hrε.ne')
  have hNε_eq : ∀ ω, Nε ω = (N ω).map φN := fun _ ↦ rfl
  have hYε_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Ω ↦ Yε q.1 q.2.1 q.2.2) :=
    hF.measurable_Y.comp (measurable_fst.prodMk
      ((((measurable_div_const cε).comp measurable_fst).prodMk measurable_snd).comp
        measurable_snd))
  have hleft_eq : ∀ y (s : ℝ≥0) ω,
      pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) (s : ℝ) =
        pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) ((s / cε : ℝ≥0) : ℝ) := fun y s ω ↦
    pathLeftLim_comp_div (hF.isCadlag_Y y ω) hε s
  have hsmall_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R =
        fun s ω w ↦ (jumpSDESmallIntegrand δ Y y (R / rε)) (s / cε) ω (rε⁻¹ • w) := by
    intro y R hR; ext s ω w
    simp only [jumpSDESmallIntegrand_apply, hrε_inv, hleft_eq y s ω, Pi.smul_apply,
      smul_apply]
    have hmem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ↔
        rε⁻¹ • w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / rε) := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hrε), div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hrε)]
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mp hw), map_smul]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mpr hw)]
  have h_small_int : ∀ y {R : ℝ}, 0 < R →
      IsEuclideanCompensatedPoissonIntegrable ℱε ν μ
        (jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R) ∧
      (∀ t : ℝ≥0,
        euclideanCompensatedPoissonIntegral ℱε Nε ν μ
          (jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R) t =ᵐ[μ]
        euclideanCompensatedPoissonIntegral ℱ N ν μ
          (jumpSDESmallIntegrand δ Y y (R / rε)) (t / cε)) := by
    intro y R hR
    have hH := hF.integrable_small y (div_pos hR hrε)
    have h_coord : ∀ i : Fin d,
        IsCompensatedPoissonIntegrable ℱε ν μ
          (fun s ω w ↦ jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R s ω w i) ∧
        ∀ t : ℝ≥0,
          compensatedPoissonIntegral ℱε Nε ν μ
            (fun s ω w ↦ jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R s ω w i) t =ᵐ[μ]
          compensatedPoissonIntegral ℱ N ν μ
            (fun s ω z ↦ jumpSDESmallIntegrand δ Y y (R / rε) s ω z i) (t / cε) := by
      intro i
      have hres := fun t ↦ compensatedPoissonIntegral_timeRescale_ae hN hα hscale hε
        (isEuclideanCompensatedPoissonIntegrable_iff.mp hH i) t
      have hfun : (fun s ω w ↦ jumpSDESmallIntegrand (ε ^ (-1 / α) • δ) Yε y R s ω w i) =
          fun s ω w ↦ jumpSDESmallIntegrand δ Y y (R / rε) (s / cε) ω (rε⁻¹ • w) i := by
        ext s ω w; rw [hsmall_eq y hR]
      rw [hfun]
      exact ⟨(hres 0).1, fun t ↦ (hres t).2⟩
    refine ⟨isEuclideanCompensatedPoissonIntegrable_iff.mpr fun i ↦ (h_coord i).1, fun t ↦ ?_⟩
    filter_upwards [ae_all_iff.mpr fun i ↦ (h_coord i).2 t] with ω hω
    ext i
    rw [euclideanCompensatedPoissonIntegral_apply, euclideanCompensatedPoissonIntegral_apply, hω i]
  have hpre_big : ∀ (R : ℝ) (t : ℝ≥0),
      φN ⁻¹' (Set.Ioc 0 t ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) =
        Set.Ioc 0 (t / cε) ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / rε))ᶜ := by
    intro R t; ext ⟨u, z⟩
    have hφN : φN (u, z) = (cε * u, rε • z) := rfl
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, hφN]
    have hmul_pos : 0 < cε * u ↔ 0 < u := mul_pos_iff_of_pos_left hcε
    have hmul_le : cε * u ≤ t ↔ u ≤ t / cε := by
      rw [mul_comm, le_div_iff₀ hcε]
    have hnorm : ‖rε • z‖ = rε * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrε]
    rw [hmul_pos, hmul_le, hnorm, le_div_iff₀' hrε]
  have hbig_comp : ∀ y ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)),
      (ε ^ (-1 / α) • δ) (pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) (φN p).1) (φN p).2 =
        δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) p.1) p.2 := fun y ω ⟨u, z⟩ ↦ by
    change (ε ^ (-1 / α) • δ)
        (pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) ((cε * u : ℝ≥0) : ℝ)) (rε • z) =
      δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (u : ℝ)) z
    rw [hleft_eq y (cε * u) ω, mul_div_cancel_left₀ _ hcε.ne', hrε_inv, Pi.smul_apply,
      smul_apply, map_smul, inv_smul_smul₀ hrε.ne']
  have h_big_int : ∀ y {R : ℝ}, 0 < R → ∀ t : ℝ≥0, ∀ᵐ ω ∂μ,
      IntegrableOn
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          (ε ^ (-1 / α) • δ) (pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) (p.1 : ℝ)) p.2)
        (Set.Ioc 0 t ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) (Nε ω) ∧
      (∫ p in Set.Ioc 0 t ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          (ε ^ (-1 / α) • δ) (pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) (p.1 : ℝ)) p.2
          ∂(Nε ω) =
        ∫ q in Set.Ioc 0 (t / cε) ×ˢ
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R / rε))ᶜ,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (q.1 : ℝ)) q.2 ∂(N ω)) := by
    intro y R hR t
    filter_upwards [hF.integrable_big_ae y (div_pos hR hrε) (t / cε)] with ω hω
    have h_int_map : IntegrableOn
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          (ε ^ (-1 / α) • δ) (pathLeftLim (fun r : ℝ ↦ Yε y r.toNNReal ω) (p.1 : ℝ)) p.2)
        (Set.Ioc 0 t ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) (Nε ω) := by
      rw [hNε_eq, φN.measurableEmbedding.integrableOn_map_iff]
      simp_rw [Function.comp_def, hbig_comp y ω, hpre_big R t]
      exact hω
    refine ⟨h_int_map, ?_⟩
    rw [hNε_eq, φN.measurableEmbedding.setIntegral_map, hpre_big R t]
    simp_rw [hbig_comp y ω]
  refine ⟨fun y t ↦ hF.stronglyAdapted_Y y (t / cε),
    fun y ω ↦ isCadlag_comp_div (hF.isCadlag_Y y ω) hε,
    fun y ω ↦ by simp [hF.zero_Y], hYε_meas, ?_,
    fun y {R} hR ↦ (h_small_int y hR).1,
    fun y {R} hR t ↦ (h_big_int y hR t).mono fun _ h ↦ h.1, ?_⟩
  · intro y t
    filter_upwards [hF.integrableOn_drift_ae y (t / cε)] with ω hω
    have h_ivl : IntervalIntegrable (fun u : ℝ ↦ f (Y y u.toNNReal ω)) volume
        0 ((t / cε : ℝ≥0) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg _)).mpr hω
    have h_ivl_div : IntervalIntegrable
        (fun s : ℝ ↦ (ε⁻¹ • f) (Y y (s * ε⁻¹).toNNReal ω)) volume 0 (t : ℝ) := by
      have hc := h_ivl.comp_mul_right (c := ε⁻¹)
      rw [zero_div, NNReal.coe_div, show (cε : ℝ) = ε from rfl, div_inv_eq_mul,
        div_mul_cancel₀ _ hε.ne'] at hc
      exact hc.smul ε⁻¹
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg t)]
    refine h_ivl_div.congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hnn : s.toNNReal / cε = (s * ε⁻¹).toNNReal := by
      ext; simp [Real.coe_toNNReal _ hs0,
        Real.coe_toNNReal _ (mul_nonneg hs0 (inv_nonneg.mpr hε.le)),
        show (cε : ℝ) = ε from rfl, div_eq_mul_inv]
    simp [hnn]
  · intro y t
    let rmin : ℝ := min 1 rε⁻¹
    let rmax : ℝ := max 1 rε⁻¹
    have hrmin : 0 < rmin := lt_min zero_lt_one (inv_pos.mpr hrε)
    have hrmax : 0 < rmax := lt_max_of_lt_left zero_lt_one
    let A : Set (EuclideanSpace ℝ (Fin d)) :=
      Metric.closedBall 0 rmax \ Metric.closedBall 0 rmin
    have hA_meas : MeasurableSet A :=
      isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
    have hνA : ν A < ∞ :=
      (measure_mono fun z hz ↦ (not_le.mp (by simpa [Metric.mem_closedBall] using hz.2)).le
        ).trans_lt (hν.measure_norm_ge_lt_top hrmin)
    let Hdiff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s ω z ↦
      if z ∈ A then δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ)) z else 0
    have hHdiff_eq : Hdiff = jumpSDESmallIntegrand δ Y y rmax -
        jumpSDESmallIntegrand δ Y y rmin := by
      ext s ω z; simp only [Hdiff, Pi.sub_apply, jumpSDESmallIntegrand_apply]
      by_cases hz1 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmin
      · have hz2 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmax :=
          Metric.closedBall_subset_closedBall min_le_max hz1
        simp [A, hz1, hz2]
      · by_cases hz2 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmax
        · simp [A, hz1, hz2]
        · simp [A, hz1, hz2]
    have hHdiff_int : IsEuclideanCompensatedPoissonIntegrable ℱ ν μ Hdiff := by
      rw [hHdiff_eq]; exact (hF.integrable_small y hrmax).sub (hF.integrable_small y hrmin)
    have h_coord_diff : ∀ i : Fin d, ∀ᵐ ω ∂μ,
        IntegrableOn (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ Hdiff p.1 ω p.2 i)
          (Set.Ioc 0 (t / cε) ×ˢ A) (N ω) ∧
        Integrable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ Hdiff p.1 ω p.2 i)
          ((TauCeti.Probability.timeMeasure (t / cε)).prod (ν.restrict A)) ∧
        compensatedPoissonIntegral ℱ N ν μ (fun s ω z ↦ Hdiff s ω z i) (t / cε) ω =
          (∫ p in Set.Ioc 0 (t / cε) ×ˢ A, Hdiff p.1 ω p.2 i ∂(N ω)) -
            ∫ p : ℝ≥0 × EuclideanSpace ℝ (Fin d), Hdiff p.1 ω p.2 i
              ∂((TauCeti.Probability.timeMeasure (t / cε)).prod (ν.restrict A)) := fun i ↦
      compensatedPoissonIntegral_eq_setIntegral_sub_of_finite hN (t / cε) hA_meas hνA
        (isEuclideanCompensatedPoissonIntegrable_iff.mp hHdiff_int i)
        (fun s ω z hz ↦ by simp [Hdiff, hz])
    have hA_sub : A ⊆ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (rmin / 2))ᶜ :=
      fun z hz ↦ by
        dsimp only [A] at hz
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
          not_le] at hz ⊢
        exact (half_lt_self hrmin).trans hz.2
    have hsymmA : (ν.restrict A).map Neg.neg = ν.restrict A := by
      ext S hS
      rw [Measure.map_apply measurable_neg hS, Measure.restrict_apply (measurable_neg hS),
        Measure.restrict_apply hS]
      have hpre : Neg.neg ⁻¹' S ∩ A = Neg.neg ⁻¹' (S ∩ A) := by
        ext z; simp [A, Metric.mem_closedBall]
      rw [hpre, ← Measure.map_apply measurable_neg (hS.inter hA_meas), hsymm]
    have hdiff_comp_eq : euclideanCompensatedPoissonIntegral ℱ N ν μ Hdiff (t / cε) =ᵐ[μ]
        fun ω ↦ ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) := by
      filter_upwards [ae_all_iff.mpr h_coord_diff,
        hF.integrable_big_ae y (half_pos hrmin) (t / cε)] with ω hω_coord hω_big
      have hω_big_A : IntegrableOn (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2)
          (Set.Ioc 0 (t / cε) ×ˢ A) (N ω) :=
        hω_big.mono_set (Set.prod_mono le_rfl hA_sub)
      ext i
      rw [euclideanCompensatedPoissonIntegral_apply, (hω_coord i).2.2]
      have h_zero_comp : ∫ p : ℝ≥0 × EuclideanSpace ℝ (Fin d), Hdiff p.1 ω p.2 i
          ∂((TauCeti.Probability.timeMeasure (t / cε)).prod (ν.restrict A)) = 0 := by
        have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA.ne
        rw [integral_prod _ (hω_coord i).2.1]
        refine integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
        let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
          (EuclideanSpace.proj i).comp (δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ)))
        have h_z_eq : (fun z ↦ Hdiff s ω z i) =ᵐ[ν.restrict A] fun z ↦ L z := by
          filter_upwards [ae_restrict_mem hA_meas] with z hz
          simp [Hdiff, hz, L]
        dsimp only
        change (∫ z, Hdiff s ω z i ∂(ν.restrict A)) = 0
        rw [integral_congr_ae h_z_eq]
        let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.neg _
        have hchg := e.measurableEmbedding.integral_map (μ := ν.restrict A) L
        rw [show (ν.restrict A).map e = ν.restrict A from hsymmA] at hchg
        have hodd : ∀ z, L (e z) = -L z := fun z ↦ map_neg L z
        simp_rw [hodd, integral_neg] at hchg
        linarith
      rw [h_zero_comp, sub_zero]
      have h_N_eq : ∫ p in Set.Ioc 0 (t / cε) ×ˢ A, Hdiff p.1 ω p.2 i ∂(N ω) =
          ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
            EuclideanSpace.proj i
              (δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2) ∂(N ω) := by
        refine setIntegral_congr_fun (measurableSet_Ioc.prod hA_meas) fun p hp ↦ ?_
        simp [Hdiff, hp.2]
      rw [h_N_eq, ContinuousLinearMap.integral_comp_comm _ hω_big_A]; rfl
    have hdrift_eq : ∀ ω, IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω))
          (Set.Icc 0 ((t / cε : ℝ≥0) : ℝ)) volume →
        ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (ε⁻¹ • f) (Yε y s.toNNReal ω) =
          ∫ s in Set.Icc (0 : ℝ) ((t / cε : ℝ≥0) : ℝ), f (Y y s.toNNReal ω) := fun ω hω ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), (ε⁻¹ • f) (Yε y s.toNNReal ω) =
          ∫ s in (0 : ℝ)..(t : ℝ), ε⁻¹ • f (Y y (s / ε).toNNReal ω) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
        have hnn : s.toNNReal / cε = (s / ε).toNNReal := by
          ext; simp [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ (div_nonneg hs.1 hε.le),
            show (cε : ℝ) = ε from rfl]
        simp [Yε, hnn]
      rw [hcongr, intervalIntegral.integral_smul, intervalIntegral.integral_comp_div
        (f := fun u : ℝ ↦ f (Y y u.toNNReal ω)) (c := ε), zero_div, NNReal.coe_div,
        show (cε : ℝ) = ε from rfl, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      exact hε.ne'
    have h1_ind : euclideanCompensatedPoissonIntegral ℱ N ν μ
          (jumpSDESmallIntegrand δ Y y rε⁻¹) (t / cε) =ᵐ[μ]
        fun ω ↦ if 1 ≤ rε⁻¹ then
          euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω +
            euclideanCompensatedPoissonIntegral ℱ N ν μ Hdiff (t / cε) ω
        else
          euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω -
            euclideanCompensatedPoissonIntegral ℱ N ν μ Hdiff (t / cε) ω := by
      rcases le_or_gt 1 rε⁻¹ with h1 | h1
      · have hr1 : rmin = 1 := min_eq_left h1
        have hr2 : rmax = rε⁻¹ := max_eq_right h1
        have hadd : jumpSDESmallIntegrand δ Y y rε⁻¹ =
            jumpSDESmallIntegrand δ Y y 1 + Hdiff := by
          rw [hHdiff_eq, hr1, hr2]; ext s ω z; simp [Pi.add_apply, Pi.sub_apply]
        have hind := euclideanCompensatedPoissonIntegral_add_indist hN
          (hF.integrable_small y zero_lt_one) hHdiff_int
        rw [← hadd] at hind
        filter_upwards [hind] with ω hω
        simp only [h1, ↓reduceIte]; exact hω (t / cε)
      · have hr1 : rmin = rε⁻¹ := min_eq_right h1.le
        have hr2 : rmax = 1 := max_eq_left h1.le
        have hsub : jumpSDESmallIntegrand δ Y y rε⁻¹ =
            jumpSDESmallIntegrand δ Y y 1 - Hdiff := by
          rw [hHdiff_eq, hr1, hr2]; ext s ω z; simp [Pi.sub_apply]
        have hind := euclideanCompensatedPoissonIntegral_sub_indist hN
          (hF.integrable_small y zero_lt_one) hHdiff_int
        rw [← hsub] at hind
        filter_upwards [hind] with ω hω
        simp only [not_le.mpr h1, ↓reduceIte]; exact hω (t / cε)
    filter_upwards [hF.ae_eq_integral y (t / cε), hF.integrableOn_drift_ae y (t / cε),
      hF.integrable_big_ae y (half_pos hrmin) (t / cε),
      (h_small_int y zero_lt_one).2 t, h_big_int y zero_lt_one t,
      hdiff_comp_eq, h1_ind] with ω hY_eq hω_drift hω_big h_sm_ω ⟨_, h_bg_ω⟩ h_df_ω h_ind_ω
    rw [jumpSDEJumpIntegral_apply, h_sm_ω, h_bg_ω, one_div,
      hdrift_eq ω hω_drift, h_ind_ω, h_df_ω]
    have hω_big_min : IntegrableOn (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
        δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2)
        (Set.Ioc 0 (t / cε) ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmin)ᶜ) (N ω) :=
      hω_big.mono_set (Set.prod_mono le_rfl (Set.compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (half_le_self hrmin.le))))
    have h_union_set : (Set.Ioc 0 (t / cε) ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmin)ᶜ) =
        (Set.Ioc 0 (t / cε) ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmax)ᶜ) ∪
          (Set.Ioc 0 (t / cε) ×ˢ A) := by
      ext ⟨u, z⟩
      simp only [A, Set.mem_union, Set.mem_prod, Set.mem_Ioc, Set.mem_compl_iff,
        Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro ⟨hu, hz⟩
        by_cases hzm : ‖z‖ ≤ rmax
        · exact Or.inr ⟨hu, hzm, hz⟩
        · exact Or.inl ⟨hu, hzm⟩
      · rintro (⟨hu, hzm⟩ | ⟨hu, _, hzn⟩)
        · exact ⟨hu, fun h ↦ hzm (h.trans min_le_max)⟩
        · exact ⟨hu, hzn⟩
    have h_disj_set : Disjoint
        (Set.Ioc 0 (t / cε) ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmax)ᶜ)
        (Set.Ioc 0 (t / cε) ×ˢ A) :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ h1.2 h2.2.1
    have h_split :
        (∫ p in Set.Ioc 0 (t / cε) ×ˢ
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmin)ᶜ,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) =
        (∫ p in Set.Ioc 0 (t / cε) ×ˢ
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rmax)ᶜ,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) +
        ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) := by
      rw [← setIntegral_union h_disj_set (measurableSet_Ioc.prod hA_meas)
        (hω_big_min.mono_set (h_union_set ▸ Set.subset_union_left))
        (hω_big_min.mono_set (h_union_set ▸ Set.subset_union_right)), ← h_union_set]
    rcases le_or_gt 1 rε⁻¹ with h1 | h1
    · have hr1 : rmin = 1 := min_eq_left h1
      have hr2 : rmax = rε⁻¹ := max_eq_right h1
      simp only [h1, ↓reduceIte]
      rw [hr1, hr2] at h_split
      have h_rearr :
          (euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω +
            ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
              δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) +
          ∫ p in Set.Ioc 0 (t / cε) ×ˢ
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rε⁻¹)ᶜ,
            δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) =
          euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω +
            ((∫ p in Set.Ioc 0 (t / cε) ×ˢ
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rε⁻¹)ᶜ,
              δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) +
            ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
              δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) := by abel
      rw [h_rearr, ← h_split]
      exact hY_eq.trans (by simp [jumpSDEJumpIntegral_apply])
    · have hr1 : rmin = rε⁻¹ := min_eq_right h1.le
      have hr2 : rmax = 1 := max_eq_left h1.le
      simp only [not_le.mpr h1, ↓reduceIte]
      rw [hr1, hr2] at h_split
      rw [h_split]
      have h_rearr :
          (euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω -
            ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
              δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) +
          ((∫ p in Set.Ioc 0 (t / cε) ×ˢ
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
            δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) +
          ∫ p in Set.Ioc 0 (t / cε) ×ˢ A,
            δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)) =
          euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) (t / cε) ω +
            ∫ p in Set.Ioc 0 (t / cε) ×ˢ
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) := by abel
      rw [h_rearr]
      exact hY_eq.trans (by simp [jumpSDEJumpIntegral_apply])

/-- Time-rescaling covariance of `IsSymmetricJumpSDERealization` under an $\alpha$-scaling
symmetric Lévy measure (`α > 0`, `ε > 0`). -/
theorem IsSymmetricJumpSDERealization.timeRescale {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    IsSymmetricJumpSDERealization ν (ε⁻¹ • f) (ε ^ (-1 / α) • δ) μ
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst zero_le),
        fun t ↦ ℱ.le (t / cε)⟩
      (fun t ω ↦ ε ^ (1 / α) • L (t / cε) ω)
      (fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, ε ^ (1 / α) • p.2)))
      (fun y t ω ↦ Y y (t / cε) ω) :=
  ⟨h.driver.timeRescale hα hscale hε,
    h.flow.timeRescale h.driver.isLevyMeasure h.driver.map_neg_eq
      h.driver.isFilteredPoissonRandomMeasure hα hscale hε⟩

/-- Time-rescaling covariance of `IsSymmetricJumpSDERealization` driven by
`isotropicStableLevyMeasure d α c` (`0 < α < 2`, `c ≥ 0`, `ε > 0`). -/
theorem IsSymmetricJumpSDERealization.timeRescale_isotropicStableLevyMeasure {d : ℕ}
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {α c ε : ℝ} (hα : 0 < α)
    (h : IsSymmetricJumpSDERealization (isotropicStableLevyMeasure d α c) f δ μ ℱ L N Y)
    (hε : 0 < ε) :
    let cε : ℝ≥0 := ⟨ε, hε.le⟩
    IsSymmetricJumpSDERealization (isotropicStableLevyMeasure d α c)
      (ε⁻¹ • f) (ε ^ (-1 / α) • δ) μ
      ⟨fun t ↦ ℱ (t / cε), fun _ _ hst ↦ ℱ.mono (div_le_div_of_nonneg_right hst hε.le),
        fun t ↦ ℱ.le (t / cε)⟩
      (fun t ω ↦ ε ^ (1 / α) • L (t / cε) ω)
      (fun ω ↦ (N ω).map (fun p ↦ (cε * p.1, ε ^ (1 / α) • p.2)))
      (fun y t ω ↦ Y y (t / cε) ω) :=
  h.timeRescale hα (fun _ hr ↦ map_smul_isotropicStableLevyMeasure d α c hr) hε

end TimeRescaling

end PaperLib.ProbabilityTheory
