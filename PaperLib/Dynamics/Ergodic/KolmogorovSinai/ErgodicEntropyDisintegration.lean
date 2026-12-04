module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Disintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.SmallBoundaryPartition

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Probability.Kernel.EquivariantCondExp

/-!
# Ergodic Disintegration of Kolmogorov–Sinai Entropy

This module establishes pointwise Shannon–McMillan–Breiman convergence to ergodic-component
partition entropy, Jacobs' ergodic disintegration of Kolmogorov–Sinai entropy for discrete
transformations and continuous flows, and constancy of time-one fiberwise entropy for ergodic
flows on compact metric Borel probability spaces.

## Main results

- `MeasureTheory.MeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_eq_ergodicComponent`:
  pointwise Shannon–McMillan–Breiman limit equals the fiberwise dynamical partition entropy
  $h_{\kappa_{\mu, T}(\omega)}(T, P)$ for $\mu$-a.e. $\omega$.
- `MeasureTheory.MeasurePreserving.ae_kolmogorovSinaiEntropy_ergodicComponent_eq_iSup`:
  fiberwise Kolmogorov–Sinai entropy equals the supremum along `smallDiameterRefinementSeq`.
- `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_eq_integral_ergodicComponent`:
  $h_\mu(T) = \int^- h_{\kappa_{\mu, T}(\omega)}(T)\,d\mu(\omega)$.
- `MeasureTheory.MeasurePreserving.ae_kolmogorovSinaiEntropy_flowErgodicComponent_eq_iSup` and
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_eq_integral_flowErgodicComponent`:
  sequential representation and ergodic disintegration over `flowErgodicComponentKernel`.
- `MeasureTheory.IsErgodicSemiflow.ae_kolmogorovSinaiEntropy_ergodicComponent_eq`:
  time-one ergodic-component entropy is $\mu$-a.e. equal to $h_\mu(\Phi_1)$ for an ergodic
  flow.
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

private lemma ae_eq_of_forall_setIntegral_eq_subsigma {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} {f g : Ω → ℝ}
    (hf_meas : Measurable[m] f) (hg_meas : Measurable[m] g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (heq : ∀ E : Set Ω, MeasurableSet[m] E → ∫ ω in E, f ω ∂μ = ∫ ω in E, g ω ∂μ) :
    f =ᵐ[μ] g := by
  have hle_ae (u v : Ω → ℝ) (hu_m : Measurable[m] u) (hv_m : Measurable[m] v)
      (hu_int : Integrable u μ) (hv_int : Integrable v μ)
      (huv : ∀ E : Set Ω, MeasurableSet[m] E → ∫ ω in E, u ω ∂μ = ∫ ω in E, v ω ∂μ) :
      u ≤ᵐ[μ] v := by
    let E : Set Ω := {ω : Ω | v ω < u ω}
    have hE_m : MeasurableSet[m] E := measurableSet_lt hv_m hu_m
    have hE : MeasurableSet E := hm E hE_m
    have hint_diff : ∫ ω in E, (u ω - v ω) ∂μ = 0 := by
      rw [integral_sub hu_int.integrableOn hv_int.integrableOn, huv E hE_m, sub_self]
    have hnonneg : 0 ≤ᵐ[μ.restrict E] fun ω ↦ u ω - v ω := by
      rw [EventuallyLE, ae_restrict_iff' hE]
      exact Eventually.of_forall fun ω hω ↦ sub_nonneg.mpr (le_of_lt hω)
    have hzero_ae : ∀ᵐ ω ∂μ.restrict E, u ω - v ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (hu_int.integrableOn.sub hv_int.integrableOn)).mp hint_diff
    rw [ae_restrict_iff' hE] at hzero_ae; filter_upwards [hzero_ae] with ω hω
    by_contra hlt; push Not at hlt; have h0 : u ω - v ω = 0 := hω hlt; linarith
  exact (hle_ae f g hf_meas hg_meas hf_int hg_int heq).antisymm
    (hle_ae g f hg_meas hf_meas hg_int hf_int fun E hE ↦ (heq E hE).symm)

section SMBAndDisintegration

private lemma sum_measureReal_inter_parts_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ A ∈ R.parts, MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∑ A ∈ R.parts, μ.real (A ∩ E) = μ.real E := by
  have huniv : (⋃ A ∈ R.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
  have hdisj : (R.parts : Set (Set Ω)).PairwiseDisjoint (fun A ↦ A ∩ E) := fun A hA B hB hne ↦
    (R.disjoint hA hB hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [← measureReal_biUnion_finset hdisj (fun A hA ↦ (hR A hA).inter hE),
    ← Set.iUnion₂_inter, huniv, Set.univ_inter]

private lemma setIntegral_infoFun_le_cond {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ A ∈ R.parts, MeasurableSet A)
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE0 : μ E ≠ 0) :
    ∫ ω in E, infoFun μ R ω ∂μ ≤ μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R +
        μ.real E * (-Real.log (μ.real E)) := by
  have hEr_pos : 0 < μ.real E := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
  have hsum_int : ∫ ω in E, infoFun μ R ω ∂μ =
      ∑ A ∈ R.parts, μ.real (A ∩ E) * (-Real.log (μ.real A)) := by
    simp_rw [infoFun_def]; rw [integral_finsetSum R.parts fun A hA ↦
      ((integrable_const _).indicator (hR A hA)).integrableOn]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [← integral_indicator hE_meas, Set.indicator_indicator, Set.inter_comm,
      integral_indicator_const _ ((hR A hA).inter hE_meas), smul_eq_mul]
  have hsum_e : μ.real E * (-Real.log (μ.real E)) =
      ∑ A ∈ R.parts, μ.real (A ∩ E) * (-Real.log (μ.real E)) := by
    rw [← sum_measureReal_inter_parts_local hR hE_meas, Finset.sum_mul]
  rw [hsum_int, partitionEntropy_def, Finset.mul_sum, hsum_e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  have hcond_real : (ProbabilityTheory.cond μ E).real A = μ.real (A ∩ E) / μ.real E := by
    rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond_apply hE_meas,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, inv_mul_eq_div]
  rw [hcond_real]; by_cases hAE0 : μ.real (A ∩ E) = 0
  · simp [hAE0, Real.negMulLog_zero]
  · have hAE_pos : 0 < μ.real (A ∩ E) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hAE0)
    have hlog_le := neg_le_neg (Real.log_le_log hAE_pos
      (measureReal_mono (μ := μ) Set.inter_subset_left))
    refine (mul_le_mul_of_nonneg_left hlog_le hAE_pos.le).trans_eq ?_
    simp only [Real.negMulLog, Real.log_div hAE_pos.ne' hEr_pos.ne']; field_simp; ring

private lemma dynamicalPartitionEntropy_smallDiameterRefinementSeq_mono
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Measurable T) (ν : Measure X) [IsProbabilityMeasure ν] :
    Monotone fun k : ℕ ↦ dynamicalPartitionEntropy T ν (smallDiameterRefinementSeq X k) := by
  intro k m hkm
  have hP_m : ∀ C ∈ (smallDiameterRefinementSeq X m).parts, MeasurableSet C :=
    fun _ hC ↦ measurableSet_smallDiameterRefinementSeq m hC
  have hpre_mono {R₁ R₂ : Finpartition (Set.univ : Set X)} (hR : R₁ ≤ R₂) :
      R₁.preimage T ≤ R₂.preimage T := fun C hC ↦ by
    obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
    obtain ⟨B, hB, hAB⟩ := hR hA
    have hneB : (T ⁻¹' B).Nonempty :=
      (Set.nonempty_iff_ne_empty.mpr (Finpartition.ne_bot _ hC)).mono (Set.preimage_mono hAB)
    exact ⟨T ⁻¹' B, Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mp hneB, B, hB, rfl⟩, Set.preimage_mono hAB⟩
  have href_le (n : ℕ) : (smallDiameterRefinementSeq X m).dynamicalRefinement T n ≤
      (smallDiameterRefinementSeq X k).dynamicalRefinement T n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
      exact inf_le_inf (smallDiameterRefinementSeq_antitone X hkm) (hpre_mono ih)
  dsimp only
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  have hbnd : BddBelow ((fun n : ℕ ↦
      partitionEntropy ν ((smallDiameterRefinementSeq X k).dynamicalRefinement T n) /
        (n : ℝ)) '' Set.Ici 1) := ⟨0, by
    rintro _ ⟨n, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_; rintro _ ⟨n, hn, rfl⟩
  exact (csInf_le hbnd ⟨n, hn, rfl⟩).trans (div_le_div_of_nonneg_right (partitionEntropy_anti
    (fun _ hC ↦ (smallDiameterRefinementSeq X m).measurableSet_of_mem_dynamicalRefinement
      hP_m hT n hC) (href_le n)) (Nat.cast_nonneg n))

/-- **Pointwise Shannon–McMillan–Breiman convergence to ergodic-component partition entropy**:
$\frac{1}{n} I_\mu(P_T^{(n)})(\omega) \to h_{\kappa_{\mu, T}(\omega)}(T, P)$ for $\mu$-a.e.
$\omega$. -/
theorem MeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_eq_ergodicComponent
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω)
      atTop (𝓝 (dynamicalPartitionEntropy T
        (ProbabilityTheory.ergodicComponentKernel μ T ω) P)) := by
  let g : X → ℝ :=
    μ[condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P | MeasurableSpace.invariants T]
  let h : X → ℝ := fun ω ↦
    dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P
  have hg_int : Integrable g μ := integrable_condExp
  have hh_int : Integrable h μ := integrable_dynamicalPartitionEntropy_ergodicComponent hT hP
  have hset_le (E : Set X) (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
      ∫ ω in E, g ω ∂μ ≤ ∫ ω in E, h ω ∂μ := by
    have hE_meas : MeasurableSet E := hE.1
    by_cases hE0 : μ E = 0
    · rw [setIntegral_measure_zero _ hE0, setIntegral_measure_zero _ hE0]
    · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
        ⟨by rw [ProbabilityTheory.cond_apply hE_meas, Set.inter_univ,
          ENNReal.inv_mul_cancel hE0 (measure_ne_top μ E)]⟩
      have hmp_cond : MeasurePreserving T
          (ProbabilityTheory.cond μ E) (ProbabilityTheory.cond μ E) := ⟨hT.measurable, by
        ext s hs; rw [Measure.map_apply hT.measurable hs, ProbabilityTheory.cond_apply hE_meas,
          ProbabilityTheory.cond_apply hE_meas]
        conv_lhs => rw [← hE.2, ← Set.preimage_inter,
          hT.measure_preimage (hE_meas.inter hs).nullMeasurableSet]
        rw [hE.2]⟩
      have hlim_lhs : Tendsto (fun n : ℕ ↦
          ∫ ω in E, (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω ∂μ) atTop
          (𝓝 (∫ ω in E, g ω ∂μ)) := by
        refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          (hT.tendsto_integral_abs_infoFun_dynamicalRefinement_div hP)
        have h1 :
            Integrable (fun ω ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω) μ :=
          (integrable_infoFun μ fun _ hC ↦
            P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC).const_mul _
        rw [Real.dist_eq, ← integral_sub h1.integrableOn hg_int.integrableOn]
        calc ‖∫ ω in E, ((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω - g ω) ∂μ‖
            ≤ ∫ ω in E, ‖(1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω - g ω‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω, |(1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω - g ω| ∂μ := by
              simp_rw [← Real.norm_eq_abs]; exact setIntegral_le_integral (h1.sub hg_int).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
      have hlim_rhs : Tendsto (fun n : ℕ ↦
          μ.real E * (partitionEntropy (ProbabilityTheory.cond μ E)
            (P.dynamicalRefinement T n) / (n : ℝ)) +
            (1 / (n : ℝ)) * (μ.real E * (-Real.log (μ.real E)))) atTop
          (𝓝 (μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P)) := by
        have h2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (μ.real E * (-Real.log (μ.real E))))
            atTop (𝓝 0) := by
          simpa only [zero_mul] using
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const
              (μ.real E * (-Real.log (μ.real E)))
        simpa only [add_zero] using
          ((hmp_cond.tendsto_partitionEntropy_div hP).const_mul (μ.real E)).add h2
      refine (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)).trans_eq
        (hT.setIntegral_dynamicalPartitionEntropy_ergodicComponent hP hE).symm
      dsimp only; rw [integral_const_mul]; have h1 := setIntegral_infoFun_le_cond
        (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC) hE_meas hE0
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hset_eq (E : Set X) (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
      ∫ ω in E, g ω ∂μ = ∫ ω in E, h ω ∂μ := by
    have h1 := hset_le E hE; have h2 := hset_le Eᶜ hE.compl
    have hsum_g :
        (∫ ω in E, g ω ∂μ) + (∫ ω in Eᶜ, g ω ∂μ) = dynamicalPartitionEntropy T μ P := by
      rw [integral_add_compl hE.1 hg_int, integral_condExp (MeasurableSpace.invariants_le T),
        hT.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hP]
    have hsum_h :
        (∫ ω in E, h ω ∂μ) + (∫ ω in Eᶜ, h ω ∂μ) = dynamicalPartitionEntropy T μ P := by
      rw [integral_add_compl hE.1 hh_int,
        ← hT.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP]
    linarith
  have hgh_ae : g =ᵐ[μ] h := ae_eq_of_forall_setIntegral_eq_subsigma
    (MeasurableSpace.invariants_le T) stronglyMeasurable_condExp.measurable
    (measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable hP)
    hg_int hh_int hset_eq
  filter_upwards [hT.ae_tendsto_infoFun_dynamicalRefinement_div hP, hgh_ae] with ω hlim heq
  change Tendsto _ atTop (𝓝 (g ω)) at hlim; rwa [heq] at hlim

/-- Almost-everywhere sequential representation of fiberwise Kolmogorov–Sinai entropy:
$h_{\kappa_{\mu, T}(\omega)}(T) = \sup_k h_{\kappa_{\mu, T}(\omega)}(T, P_k)$ for $\mu$-a.e.
$\omega$. -/
theorem MeasurePreserving.ae_kolmogorovSinaiEntropy_ergodicComponent_eq_iSup
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) =
        ⨆ k : ℕ, ENNReal.ofReal
          (dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω)
            (smallDiameterRefinementSeq X k)) := by
  filter_upwards [ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hT] with ω hmp
  exact hmp.kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq

/-- **Ergodic disintegration of Kolmogorov–Sinai entropy**:
$h_\mu(T) = \int^- \omega,\, h_{\kappa_{\mu, T}(\omega)}(T)\,d\mu(\omega)$. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_integral_ergodicComponent
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    kolmogorovSinaiEntropy T μ =
      ∫⁻ ω, kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) ∂μ := by
  let f : ℕ → X → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal
    (dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω)
      (smallDiameterRefinementSeq X k))
  have hf_meas (k : ℕ) : Measurable (f k) := (ENNReal.measurable_ofReal.comp
      (measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable
        (fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC))).mono
      (MeasurableSpace.invariants_le T) le_rfl
  have hf_mono : Monotone f := fun _ _ hkm ω ↦ ENNReal.ofReal_le_ofReal
    (dynamicalPartitionEntropy_smallDiameterRefinementSeq_mono hT.measurable _ hkm)
  rw [hT.kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq,
    lintegral_congr_ae hT.ae_kolmogorovSinaiEntropy_ergodicComponent_eq_iSup,
    lintegral_iSup hf_meas hf_mono]
  refine iSup_congr fun k ↦ ?_
  have hP_meas : ∀ C ∈ (smallDiameterRefinementSeq X k).parts, MeasurableSet C :=
    fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_dynamicalPartitionEntropy_ergodicComponent hT hP_meas)
      (Eventually.of_forall fun _ ↦ dynamicalPartitionEntropy_nonneg T _),
    ← hT.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP_meas]

/-- Almost-everywhere sequential representation of time-one Kolmogorov–Sinai entropy on flow
ergodic component fibers:
$h_{\kappa_{\mu, \Phi}(\omega)}(\Phi_1) = \sup_k h_{\kappa_{\mu, \Phi}(\omega)}(\Phi_1, P_k)$ for
$\mu$-a.e. $\omega$. -/
theorem MeasurePreserving.ae_kolmogorovSinaiEntropy_flowErgodicComponent_eq_iSup
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hΦ : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    ∀ᵐ ω ∂μ, kolmogorovSinaiEntropy (Φ 1) (flowErgodicComponentKernel μ Φ ω) =
      ⨆ k : ℕ, ENNReal.ofReal
        (dynamicalPartitionEntropy (Φ 1) (flowErgodicComponentKernel μ Φ ω)
          (smallDiameterRefinementSeq X k)) := by
  filter_upwards [ae_measurePreserving_flowErgodicComponentKernel Φ hΦ] with ω hmp
  exact (hmp 1).kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq

/-- **Flow ergodic disintegration of time-one Kolmogorov–Sinai entropy**:
$h_\mu(\Phi_1) = \int^- \omega,\, h_{\kappa_{\mu, \Phi}(\omega)}(\Phi_1)\,d\mu(\omega)$. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_integral_flowErgodicComponent
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hΦ : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    kolmogorovSinaiEntropy (Φ 1) μ =
      ∫⁻ ω, kolmogorovSinaiEntropy (Φ 1) (flowErgodicComponentKernel μ Φ ω) ∂μ := by
  let f : ℕ → X → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal
    (dynamicalPartitionEntropy (Φ 1) (flowErgodicComponentKernel μ Φ ω)
      (smallDiameterRefinementSeq X k))
  have hf_meas (k : ℕ) : Measurable (f k) := (ENNReal.measurable_ofReal.comp
      (measurable_semiflowInvariants_dynamicalPartitionEntropy_flowErgodicComponent
        (hΦ 1).measurable (fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC))).mono
      (semiflowInvariants_le Φ) le_rfl
  have hf_mono : Monotone f := fun _ _ hkm ω ↦ ENNReal.ofReal_le_ofReal
    (dynamicalPartitionEntropy_smallDiameterRefinementSeq_mono (hΦ 1).measurable _ hkm)
  rw [(hΦ 1).kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq,
    lintegral_congr_ae (MeasurePreserving.ae_kolmogorovSinaiEntropy_flowErgodicComponent_eq_iSup
      hΦ),
    lintegral_iSup hf_meas hf_mono]
  refine iSup_congr fun k ↦ ?_
  have hP_meas : ∀ C ∈ (smallDiameterRefinementSeq X k).parts, MeasurableSet C :=
    fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_dynamicalPartitionEntropy_flowErgodicComponent (hΦ 1) hP_meas)
      (Eventually.of_forall fun _ ↦ dynamicalPartitionEntropy_nonneg (Φ 1) _),
    ← (hΦ 1).dynamicalPartitionEntropy_eq_integral_flowErgodicComponent hP_meas]

/-- **Constancy of time-$1$ ergodic-component entropy for an ergodic flow**:
$h_{\kappa_{\mu, \Phi_1}(\omega)}(\Phi_1) = h_\mu(\Phi_1)$ for $\mu$-a.e. $\omega$. -/
theorem IsErgodicSemiflow.ae_kolmogorovSinaiEntropy_ergodicComponent_eq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (herg : IsErgodicSemiflow Φ μ) :
    ∀ᵐ ω ∂μ, kolmogorovSinaiEntropy (Φ 1) (ProbabilityTheory.ergodicComponentKernel μ (Φ 1) ω) =
        kolmogorovSinaiEntropy (Φ 1) μ := by
  let h : X → ℝ≥0∞ := fun ω ↦
    kolmogorovSinaiEntropy (Φ 1) (ProbabilityTheory.ergodicComponentKernel μ (Φ 1) ω)
  let hSeq : X → ℝ≥0∞ := fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal
    (dynamicalPartitionEntropy (Φ 1) (ProbabilityTheory.ergodicComponentKernel μ (Φ 1) ω)
      (smallDiameterRefinementSeq X k))
  have hhSeq_meas : Measurable hSeq := Measurable.iSup fun k ↦
    (ENNReal.measurable_ofReal.comp
      (measurable_invariants_dynamicalPartitionEntropy_ergodicComponent (hmp 1).measurable
        (fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC))).mono
      (MeasurableSpace.invariants_le (Φ 1)) le_rfl
  let squish : ℝ≥0∞ → ℝ := fun x ↦ if x = ⊤ then 1 else x.toReal / (1 + x.toReal)
  have hsquish_meas : Measurable squish :=
    Measurable.ite (measurableSet_singleton ⊤) measurable_const
      (ENNReal.measurable_toReal.div (measurable_const.add ENNReal.measurable_toReal))
  have hsquish_mem_Icc (x : ℝ≥0∞) : squish x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [squish]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · have := ENNReal.toReal_nonneg (a := x)
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hsquish_inj : Function.Injective squish := by
    intro x y hxy
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp only [squish, hx, hy, ↓reduceIte] at hxy
    · rw [hx, hy]
    · have := ENNReal.toReal_nonneg (a := y)
      linarith [(div_lt_one (by linarith)).mpr (by linarith : y.toReal < 1 + y.toReal)]
    · have := ENNReal.toReal_nonneg (a := x)
      linarith [(div_lt_one (by linarith)).mpr (by linarith : x.toReal < 1 + x.toReal)]
    · have := ENNReal.toReal_nonneg (a := x); have := ENNReal.toReal_nonneg (a := y)
      have h1 := (div_eq_div_iff (by linarith) (by linarith)).mp hxy
      exact (ENNReal.toReal_eq_toReal_iff' hx hy).mp (by linarith)
  let ψ : X → ℝ := fun ω ↦ squish (hSeq ω); have hψ_int : Integrable ψ μ :=
    Integrable.of_bound (hsquish_meas.comp hhSeq_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsquish_mem_Icc _).1]; exact (hsquish_mem_Icc _).2)
  have hh_eq_hSeq : h =ᵐ[μ] hSeq := (hmp 1).ae_kolmogorovSinaiEntropy_ergodicComponent_eq_iSup
  have hh_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun ω ↦ h (Φ s ω)) =ᵐ[μ] h := by
    intro s _
    let e : X ≃ᵐ X := (Φ.toHomeomorph s).toMeasurableEquiv
    have hcomm (r : ℝ) (x : X) : Φ r (Φ 1 x) = Φ 1 (Φ r x) := by
      rw [← Φ.map_add, ← Φ.map_add, add_comm r 1]
    have hm_inv :
        (MeasurableSpace.invariants (Φ 1)).comap e = MeasurableSpace.invariants (Φ 1) := by
      ext A
      simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_invariants]
      refine ⟨?_, fun hA ↦ ⟨e.symm ⁻¹' A, ⟨e.symm.measurable hA.1, ?_⟩, by ext x; simp⟩⟩
      · rintro ⟨B, hB, rfl⟩; refine ⟨e.measurable hB.1, ?_⟩; ext x; simp only [Set.mem_preimage]
        rw [show e (Φ 1 x) = Φ 1 (e x) from hcomm s x]; exact Set.ext_iff.mp hB.2 (e x)
      · ext x; simp only [Set.mem_preimage]
        rw [show e.symm (Φ 1 x) = Φ 1 (e.symm x) from hcomm (-s) x]
        exact Set.ext_iff.mp hA.2 (e.symm x)
    have hkernel_eq := ProbabilityTheory.ae_map_condExpProba_eq_comp_measureEquiv
      (MeasurableSpace.invariants_le (Φ 1)) e (hmp s) hm_inv
    have hmp_base := ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel (hmp 1)
    have hmp_shift : ∀ᵐ ω ∂μ, MeasurePreserving (Φ 1)
        (ProbabilityTheory.ergodicComponentKernel μ (Φ 1) (e ω))
        (ProbabilityTheory.ergodicComponentKernel μ (Φ 1) (e ω)) := by
      rw [ae_iff] at hmp_base ⊢
      exact ((hmp s).measure_preimage (NullMeasurableSet.of_null hmp_base)).trans hmp_base
    filter_upwards [hkernel_eq, hmp_base, hmp_shift] with ω hkeq hmpω hmpeω
    exact (hmpω.kolmogorovSinaiEntropy_congr_equiv hmpeω ⟨e.measurable, by
      simp only [ProbabilityTheory.ergodicComponentKernel_apply]
      exact congrArg ProbabilityMeasure.toMeasure hkeq⟩ (hcomm s)).symm
  have hψ_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun ω ↦ ψ (Φ s ω)) =ᵐ[μ] ψ := by
    intro s hs; have hhSeq_shift := (hmp s).quasiMeasurePreserving.ae_eq_comp hh_eq_hSeq
    filter_upwards [hh_eq_hSeq, hh_inv hs, hhSeq_shift] with ω h1 h2 h3
    change h (Φ s ω) = hSeq (Φ s ω) at h3; dsimp only [ψ]; rw [← h3, h2, h1]
  obtain ⟨ψ_tilde, hψt_sm, _, hψt_ae⟩ := exists_stronglyMeasurable_semiflowInvariants_eq_ae
    (fun s t _ _ x ↦ by rw [add_comm s t, Φ.map_add])
    Φ.cont'.measurable (fun _ _ ↦ hmp _) hψ_int hψ_inv
  have hce_self : μ[ψ | semiflowInvariants Φ] =ᵐ[μ] ψ := (condExp_congr_ae hψt_ae.symm).trans <|
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (semiflowInvariants_le Φ) hψt_sm
      (hψ_int.congr hψt_ae.symm))).trans hψt_ae
  have hψ_const : ∀ᵐ ω ∂μ, ψ ω = ⨍ y, ψ y ∂μ := by
    filter_upwards [hce_self, herg.condExp_ae_eq_average hψ_int] with ω h1 h2
    exact h1.symm.trans h2
  obtain ⟨ω₀, hω₀⟩ := hψ_const.exists
  have hh_const : ∀ᵐ ω ∂μ, h ω = hSeq ω₀ := by
    filter_upwards [hh_eq_hSeq, hψ_const] with ω h1 h2
    exact h1.trans (hsquish_inj (h2.trans hω₀.symm))
  have hks_eq : kolmogorovSinaiEntropy (Φ 1) μ = hSeq ω₀ := by
    rw [(hmp 1).kolmogorovSinaiEntropy_eq_integral_ergodicComponent,
      lintegral_congr_ae hh_const, lintegral_const, measure_univ, mul_one]
  filter_upwards [hh_const] with ω hω; exact hω.trans hks_eq.symm

end SMBAndDisintegration

end MeasureTheory
