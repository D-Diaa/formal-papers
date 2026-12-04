module

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Survival.CompetingRisks
public import PaperLib.Statistics.Survival.KaplanMeier.Basic

import PaperLib.Probability.Concentration.KolmogorovSmirnovRate
import PaperLib.Statistics.Survival.KaplanMeier.Duhamel

/-!
# Uniform `O_P(n^{-1/2})` Convergence Rate for the Nelson–Aalen Estimator

Establishes deterministic no-ties Breslow–Kaplan–Meier error bounds, reflected empirical
Kolmogorov–Smirnov bounds on the at-risk process, the atomless Stieltjes cumulative-hazard
integral identity, independent right-censoring structural lemmas, and the Gill / Breslow–Crowley
uniform `O_P(n_k^{-1/2})` convergence rate for the Nelson–Aalen estimator on `(-∞, τ]`.

## Main declarations

- `ProbabilityTheory.abs_exp_neg_nelsonAalen_sub_kaplanMeier_le_of_no_ties`: deterministic
  no-ties Breslow–Kaplan–Meier quadratic gap bound.
- `ProbabilityTheory.abs_atRiskCount_div_card_sub_le_kolmogorovSmirnovDist`: reflected
  Kolmogorov–Smirnov bound for the empirical at-risk proportion.
- `ProbabilityTheory.setIntegral_Iic_inv_survivalFun_eq_cumHazardFun`: atomless Stieltjes
  cumulative-hazard integral identity `∫_{(-∞, x]} S(u)⁻¹ dμT(u) = H(x)`.
- `ProbabilityTheory.survivalFun_pos_of_mul_measureReal_Ici_pos`,
  `ProbabilityTheory.map_min_measureReal_Ici`, `ProbabilityTheory.ae_no_uncensored_ties`,
  `ProbabilityTheory.map_pair_comp_hasLaw`,
  `ProbabilityTheory.bddAbove_Iic_abs_nelsonAalen_sub_cumHazardFun`: censoring helpers.
- `ProbabilityTheory.isBigOInProbability_sup_nelsonAalen_sub_cumHazardFun`: Gill /
  Breslow–Crowley uniform `O_P(n_k^{-1/2})` rate for `nelsonAalen` on `(-∞, τ]`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Deterministic Breslow–Kaplan–Meier quadratic gap bound under no uncensored ties: whenever
distinct uncensored observations have distinct observed times and `1 ≤ atRiskCount t τ`,
`|exp(-nelsonAalen t δ x) - kaplanMeier t δ x| ≤ |ι| / (2 * atRiskCount t τ ^ 2)` for
`x ≤ τ`. -/
theorem abs_exp_neg_nelsonAalen_sub_kaplanMeier_le_of_no_ties
    {ι : Type*} [Fintype ι] {t : ι → ℝ} {δ : ι → Bool} {τ x : ℝ}
    (hties : ∀ i j, i ≠ j → δ i = true → δ j = true → t i ≠ t j)
    (hY : 1 ≤ atRiskCount t τ) (hx : x ≤ τ) :
    |Real.exp (-nelsonAalen t δ x) - kaplanMeier t δ x| ≤
      (Fintype.card ι : ℝ) / (2 * (atRiskCount t τ : ℝ) ^ 2) := by
  have hY_pos : (0 : ℝ) < atRiskCount t τ := Nat.cast_pos.mpr hY
  have hd_le : ∀ u : ℝ, eventCountAt t δ u ≤ 1 := fun u ↦ by
    rw [eventCountAt_def, Finset.card_le_one_iff]
    intro i j hi hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij; exact hties i j hij hi.2 hj.2 (hi.1.trans hj.1.symm)
  refine (abs_exp_neg_nelsonAalen_sub_kaplanMeier_le t δ x).trans ?_
  have hterm : ∀ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
      ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) ^ 2 ≤
        (eventCountAt t δ u : ℝ) / (atRiskCount t τ : ℝ) ^ 2 := fun u hu ↦ by
    have hYu : (atRiskCount t τ : ℝ) ≤ atRiskCount t u :=
      Nat.cast_le.mpr (antitone_atRiskCount t ((Finset.mem_filter.mp hu).2.trans hx))
    have hd1 : (eventCountAt t δ u : ℝ) ≤ 1 := mod_cast hd_le u
    have hd0 : 0 ≤ (eventCountAt t δ u : ℝ) := Nat.cast_nonneg _
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hY_pos)
      (pow_le_pow_left₀ hY_pos.le hYu 2)).trans
      (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
  calc (1 / 2 : ℝ) * ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
          (eventCountAt t δ u : ℝ) / (atRiskCount t τ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (cumEventCount t δ x : ℝ) / (2 * (atRiskCount t τ : ℝ) ^ 2) := by
        rw [cumEventCount_eq_sum_eventCountAt, ← Finset.sum_div, Nat.cast_sum]; ring
    _ ≤ (Fintype.card ι : ℝ) / (2 * (atRiskCount t τ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (cumEventCount_le_card t δ x)) (by positivity)

/-- Deterministic reflected-sample Kolmogorov–Smirnov bound for the empirical at-risk
proportion: for every threshold `u : ℝ`, `||ι|⁻¹ * atRiskCount t u - ν([u, ∞))|` is bounded by
the KS distance between the empirical measure of `-t` and `ν.map Neg.neg`. -/
theorem abs_atRiskCount_div_card_sub_le_kolmogorovSmirnovDist
    {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (u : ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * (atRiskCount t u : ℝ) - ν.real (Set.Ici u)| ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -t i) : Measure ℝ)
        (ν.map Neg.neg) := by
  have hemp : (Fintype.card ι : ℝ)⁻¹ * (atRiskCount t u : ℝ) =
      cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -t i) : Measure ℝ) (-u) := by
    change _ = empiricalCdfOfFintype (fun i ↦ -t i) (-u)
    rw [empiricalCdfOfFintype_apply, atRiskCount_def]
    exact congrArg _ (by
      rw [show (∑ i : ι, (Set.Iic (-u)).indicator (1 : ℝ → ℝ) (-t i)) =
          ∑ i : ι, if u ≤ t i then (1 : ℝ) else 0 from Finset.sum_congr rfl fun i _ ↦ by
            simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, neg_le_neg_iff],
        Finset.sum_boole])
  have hpop : ν.real (Set.Ici u) = cdf (ν.map Neg.neg) (-u) := by
    have _ := prob_map (μ := ν) measurable_neg
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic]
    exact congrArg ν.real (by ext z; simp)
  rw [hemp, hpop]; exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ (-u)

/-- **Atomless Stieltjes cumulative-hazard integral identity.**
For any atomless Borel probability measure `μT` on `ℝ` and any threshold `x` with
`0 < survivalFun μT x`, `∫ u in Set.Iic x, (survivalFun μT u)⁻¹ ∂μT = cumHazardFun μT x`. -/
theorem setIntegral_Iic_inv_survivalFun_eq_cumHazardFun
    (μT : Measure ℝ) [IsProbabilityMeasure μT] [NullSingletonClass μT] {x : ℝ}
    (hx : 0 < survivalFun μT x) :
    ∫ u in Set.Iic x, (survivalFun μT u)⁻¹ ∂μT = cumHazardFun μT x := by
  let c : ℝ := cdf μT x
  have hc_nn : 0 ≤ c := cdf_nonneg μT x
  have hc_lt : c < 1 := survivalFun_pos_iff_cdf_lt_one.mp hx
  have hF_meas : Measurable (cdf μT) := (cdf μT).mono.measurable
  have hae_pos : ∀ᵐ u ∂μT, 0 < cdf μT u := by
    rw [ae_iff, show {u : ℝ | ¬0 < cdf μT u} = cdf μT ⁻¹' Set.Iic 0 by ext; simp [not_lt],
      ← Measure.map_apply hF_meas measurableSet_Iic, μT.cdf_map_eq_volume_restrict,
      Measure.restrict_apply measurableSet_Iic]
    exact measure_mono_null (fun v hv ↦ Set.mem_singleton_iff.mpr (le_antisymm hv.1 hv.2.1))
      (measure_singleton 0)
  let g : ℝ → ℝ := (Set.Iic c).indicator (fun v ↦ (1 - v)⁻¹)
  have hae_ind : (Set.Iic x).indicator (fun u ↦ (survivalFun μT u)⁻¹) =ᵐ[μT]
      fun u ↦ g (cdf μT u) := by
    filter_upwards [hae_pos, μT.quantile_cdf_ae] with u hu_pos hqu
    have hiff : u ≤ x ↔ cdf μT u ≤ c := ⟨fun h ↦ monotone_cdf μT h, fun h ↦ by
      have hq := (μT.quantile_le_iff hu_pos (lt_of_le_of_lt h hc_lt)).mpr h
      rwa [hqu, id_eq] at hq⟩
    by_cases hux : u ≤ x <;> simp [g, hux, survivalFun_def,
      show u ≤ x → cdf μT u ≤ c from hiff.mp, show ¬u ≤ x → ¬cdf μT u ≤ c from mt hiff.mpr]
  have hg_meas : Measurable g :=
    (measurable_const.sub measurable_id).inv.indicator measurableSet_Iic
  rw [← integral_indicator measurableSet_Iic, integral_congr_ae hae_ind,
    ← integral_map hF_meas.aemeasurable hg_meas.aestronglyMeasurable,
    μT.cdf_map_eq_volume_restrict, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c from Set.ext fun v ↦
      ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hc_lt.le⟩⟩,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hc_nn]
  have hderiv : ∀ v ∈ Set.uIcc 0 c, HasDerivAt (fun y ↦ -Real.log (1 - y)) ((1 - v)⁻¹) v :=
    fun v hv ↦ by
      rw [Set.uIcc_of_le hc_nn] at hv
      convert ((Real.hasDerivAt_log (by linarith [hv.2] : 1 - v ≠ 0)).comp v
        ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))).neg using 1 <;> [rfl; ring]
  have hint_ivl : IntervalIntegrable (fun v ↦ (1 - v)⁻¹) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hc_nn]
    exact (continuous_const.sub continuous_id').continuousOn.inv₀ fun v hv ↦ by
      dsimp only [Pi.sub_apply]; linarith [hv.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl]
  simp [c, ← survivalFun_def, cumHazardFun_def]

/-- Positivity of `survivalFun μT τ * μC.real (Set.Ici τ)` implies `0 < survivalFun μT τ`. -/
theorem survivalFun_pos_of_mul_measureReal_Ici_pos (μT μC : Measure ℝ) {τ : ℝ}
    (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) : 0 < survivalFun μT τ :=
  lt_of_le_of_ne (survivalFun_nonneg μT τ) fun h0 ↦ by simp [← h0] at hτ

/-- Under atomless `μT`, the upper tail probability of `min T C` under `μT.prod μC` equals
`survivalFun μT u * μC.real (Set.Ici u)`. -/
theorem map_min_measureReal_Ici (μT μC : Measure ℝ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μC] [NullSingletonClass μT] (u : ℝ) :
    ((μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)).real (Set.Ici u) =
      survivalFun μT u * μC.real (Set.Ici u) := by
  rw [map_measureReal_apply (measurable_fst.min measurable_snd) measurableSet_Ici]
  have hμT_Ici : μT.real (Set.Ici u) = survivalFun μT u := by
    rw [show Set.Ici u = {u} ∪ Set.Ioi u by ext; simp [le_iff_eq_or_lt],
      measureReal_union (by simp) measurableSet_Ioi,
      show μT.real {u} = 0 by simp [Measure.real, measure_singleton u], zero_add,
      survivalFun_eq_measureReal_Ioi]
  rw [show (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Ici u = Set.Ici u ×ˢ Set.Ici u from
      Set.ext fun p ↦ by simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_prod, le_min_iff],
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hμT_Ici]

/-- Almost surely under independent censoring with an atomless survival distribution `μT`, no two
distinct uncensored observations share the same observed time. -/
theorem ae_no_uncensored_ties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μT : Measure ℝ} [IsProbabilityMeasure μT] [NullSingletonClass μT]
    {m : ℕ} {T C : Fin m → Ω → ℝ}
    (h_indep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) P) (h_law_T : ∀ i, HasLaw (T i) μT P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin m, i ≠ j →
      eventIndicator (T i) (C i) ω = true → eventIndicator (T j) (C j) ω = true →
      censoredTime (T i) (C i) ω ≠ censoredTime (T j) (C j) ω := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
  · have hD : MeasurableSet ({p : ℝ × ℝ | p.1 = p.2}) :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag_zero : P {ω | T i ω = T j ω} = 0 := by
      rw [show {ω | T i ω = T j ω} = (fun ω ↦ (T i ω, T j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}
          from rfl, ← Measure.map_apply_of_aemeasurable
          ((h_law_T i).aemeasurable.prodMk (h_law_T j).aemeasurable) hD,
        (indepFun_iff_map_prod_eq_prod_map_map (h_law_T i).aemeasurable
          (h_law_T j).aemeasurable).mp
          ((h_indep.indepFun hij).comp measurable_fst measurable_fst),
        (h_law_T i).map_eq, (h_law_T j).map_eq, Measure.prod_apply hD]
      exact (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hD).aemeasurable).mpr
        (ae_of_all _ fun u ↦ measure_mono_null
          (fun v hv ↦ Set.mem_singleton_iff.mpr (show v = u from hv.symm)) (measure_singleton u))
    filter_upwards [ae_iff.mpr (by simpa only [Classical.not_not] using hdiag_zero :
        P {ω | ¬T i ω ≠ T j ω} = 0)] with ω hneq _ hδi hδj
    rw [eventIndicator_eq_true_iff] at hδi hδj
    rw [censoredTime_apply, censoredTime_apply, min_eq_left hδi, min_eq_left hδj]
    exact hneq

/-- Pushing forward an independent pair `(T i, C i)` by a measurable function `g : ℝ × ℝ → ℝ`
produces a random variable with law `(μT.prod μC).map g`. -/
theorem map_pair_comp_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μT μC : Measure ℝ} {m : ℕ} {T C : Fin m → Ω → ℝ}
    (h_indep_TC : ∀ i, IndepFun (T i) (C i) P)
    (h_law_T : ∀ i, HasLaw (T i) μT P) (h_law_C : ∀ i, HasLaw (C i) μC P)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (i : Fin m) :
    HasLaw (fun ω ↦ g (T i ω, C i ω)) ((μT.prod μC).map g) P := by
  have hp : HasLaw (fun ω ↦ (T i ω, C i ω)) (μT.prod μC) P :=
    ⟨(h_law_T i).aemeasurable.prodMk (h_law_C i).aemeasurable, by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (h_law_T i).aemeasurable
        (h_law_C i).aemeasurable).mp (h_indep_TC i), (h_law_T i).map_eq, (h_law_C i).map_eq]⟩
  exact ⟨hg.comp_aemeasurable hp.aemeasurable, by
    change P.map (g ∘ fun ω ↦ (T i ω, C i ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hp.aemeasurable, hp.map_eq]⟩

private lemma nelsonAalen_sub_cumHazardFun_le_card_add {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (μT : Measure ℝ) {τ x : ℝ}
    (hSτ : 0 < survivalFun μT τ) (hx : x ≤ τ) :
    |nelsonAalen t δ x - cumHazardFun μT x| ≤ (Fintype.card ι : ℝ) + cumHazardFun μT τ := by
  have hna_le : nelsonAalen t δ x ≤ Fintype.card ι := by
    rw [nelsonAalen_def]
    refine (Finset.sum_le_sum fun u _ ↦ eventCountAt_div_atRiskCount_le_one t δ u).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, eventTimeFinset_def]
    exact Nat.cast_le.mpr
      ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _)))
  have hch_le : cumHazardFun μT x ≤ cumHazardFun μT τ := by
    rw [cumHazardFun_def, cumHazardFun_def, neg_le_neg_iff]
    exact Real.log_le_log hSτ (antitone_survivalFun μT hx)
  exact abs_le.mpr
    ⟨by linarith [nelsonAalen_nonneg t δ x], by linarith [cumHazardFun_nonneg μT x]⟩

/-- Uniform boundedness of `|nelsonAalen t δ x - cumHazardFun μT x|` over `x ≤ τ` whenever
`0 < survivalFun μT τ`. -/
theorem bddAbove_Iic_abs_nelsonAalen_sub_cumHazardFun {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (μT : Measure ℝ) {τ : ℝ} (hSτ : 0 < survivalFun μT τ) :
    BddAbove ((fun x : ℝ ↦ |nelsonAalen t δ x - cumHazardFun μT x|) '' Set.Iic τ) :=
  ⟨(Fintype.card ι : ℝ) + cumHazardFun μT τ, by
    rintro _ ⟨x, hx, rfl⟩; exact nelsonAalen_sub_cumHazardFun_le_card_add t δ μT hSτ hx⟩

private lemma abs_measureReal_Icc_sub_le_two_mul_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ} (hab : a ≤ b) :
    |μ.real (Set.Icc a b) - ν.real (Set.Icc a b)| ≤ 2 * kolmogorovSmirnovDist μ ν := by
  let I : ℕ → Set ℝ := fun m ↦ Set.Ioc (a - 1 / ((m : ℝ) + 1)) b
  have hI_anti : Antitone I := fun m₁ m₂ hm z hz ↦ ⟨lt_of_le_of_lt (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) a)
      hz.1, hz.2⟩
  have hI_inter : (⋂ m : ℕ, I m) = Set.Icc a b := by
    ext z; simp only [I, mem_iInter, mem_Ioc, mem_Icc]
    refine ⟨fun h ↦ ⟨le_of_not_gt fun hlt ↦ ?_, (h 0).2⟩,
      fun ⟨_, hzb⟩ m ↦ ⟨by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity], hzb⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (a - z))
    have h1 : 1 < (m : ℝ) * (a - z) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
    linarith [(h m).1, (div_lt_iff₀ (by positivity)).mpr (by nlinarith : 1 < (a - z) * (m + 1))]
  have ht : ∀ η : Measure ℝ, IsProbabilityMeasure η →
      Tendsto (fun m ↦ η.real (I m)) atTop (𝓝 (η.real (Set.Icc a b))) := fun η _ ↦
    (ENNReal.tendsto_toReal (measure_ne_top η _)).comp <| hI_inter ▸
      tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
        hI_anti ⟨0, measure_ne_top η _⟩
  exact le_of_tendsto ((ht μ inferInstance).sub (ht ν inferInstance)).abs
    (Eventually.of_forall fun m ↦ abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist μ ν
      (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))

private lemma abs_measureReal_upward_inter_Iic_sub_le
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set ℝ} (hS : ∀ ⦃u v : ℝ⦄, u ∈ S → u ≤ v → v ∈ S) (x : ℝ) :
    |μ.real (S ∩ Set.Iic x) - ν.real (S ∩ Set.Iic x)| ≤ 2 * kolmogorovSmirnovDist μ ν := by
  have hnn : 0 ≤ kolmogorovSmirnovDist μ ν := kolmogorovSmirnovDist_nonneg μ ν
  rcases (S ∩ Set.Iic x).eq_empty_or_nonempty with hemp | ⟨u₀, hu₀S, hu₀x⟩
  · rw [hemp, measureReal_empty, measureReal_empty, sub_self, abs_zero]; positivity
  · by_cases hbdd : BddBelow S
    · let a : ℝ := sInf S
      have hax : a ≤ x := (csInf_le hbdd hu₀S).trans hu₀x
      by_cases haS : a ∈ S
      · rw [show S ∩ Set.Iic x = Set.Icc a x from Set.ext fun _ ↦
          ⟨fun ⟨h1, h2⟩ ↦ ⟨csInf_le hbdd h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hS haS h1, h2⟩⟩]
        exact abs_measureReal_Icc_sub_le_two_mul_kolmogorovSmirnovDist μ ν hax
      · rw [show S ∩ Set.Iic x = Set.Ioc a x from Set.ext fun _ ↦
          ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (csInf_le hbdd h1) fun h ↦ haS (h ▸ h1), h2⟩,
            fun ⟨h1, h2⟩ ↦ let ⟨w, hwS, hwu⟩ := exists_lt_of_csInf_lt ⟨u₀, hu₀S⟩ h1
              ⟨hS hwS hwu.le, h2⟩⟩]
        exact abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist μ ν hax
    · have hSuniv : S = Set.univ := Set.eq_univ_of_forall fun u ↦
        let ⟨w, hwS, hwu⟩ := not_bddBelow_iff.mp hbdd u; hS hwS hwu.le
      rw [hSuniv, Set.univ_inter, ← cdf_eq_real μ, ← cdf_eq_real ν]
      linarith [abs_cdf_sub_le_kolmogorovSmirnovDist μ ν x]

private lemma abs_setIntegral_Iic_inv_antitone_sub_le
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : ℝ → ℝ} (hY_anti : Antitone Y) {τ x : ℝ} (hYτ : 0 < Y τ) (hx : x ≤ τ) :
    |(∫ u in Set.Iic x, (Y u)⁻¹ ∂μ) - ∫ u in Set.Iic x, (Y u)⁻¹ ∂ν| ≤
      (2 / Y τ) * kolmogorovSmirnovDist μ ν := by
  let μL : Measure ℝ := volume.restrict (Set.Ioc 0 (Y τ)⁻¹)
  have hμL_fin : IsFiniteMeasure μL :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let B : Set (ℝ × ℝ) := {p | p.1 ≤ x ∧ p.2 ≤ (Y p.1)⁻¹}
  have hB_meas : MeasurableSet B := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (hY_anti.measurable.inv.comp measurable_fst))
  have hsec_eq : ∀ s : ℝ, 0 < s → (fun u : ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ) (u, s)) =
      ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x).indicator (1 : ℝ → ℝ) := fun s hs ↦ by
    ext u; by_cases hux : u ≤ x
    · have hYu := hYτ.trans_le (hY_anti (hux.trans hx))
      by_cases hsu : s ≤ (Y u)⁻¹
      · simp [B, hux, hsu, (le_inv_comm₀ hs hYu).mp hsu]
      · simp [B, hux, hsu, show ¬Y u ≤ s⁻¹ from fun h ↦ hsu ((le_inv_comm₀ hs hYu).mpr h)]
    · simp [B, hux]
  have hlayer : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Integrable (fun s ↦ η.real ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x)) μL ∧
        ∫ u in Set.Iic x, (Y u)⁻¹ ∂η =
          ∫ s, η.real ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x) ∂μL := fun η _ ↦ by
    have hint_B : Integrable (B.indicator (1 : ℝ × ℝ → ℝ)) (η.prod μL) :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    have hcongr : (fun s ↦ ∫ u, B.indicator (1 : ℝ × ℝ → ℝ) (u, s) ∂η) =ᵐ[μL]
        fun s ↦ η.real ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun s hs ↦ by
        dsimp only; rw [hsec_eq s hs.1, integral_indicator_one
          ((measurableSet_le hY_anti.measurable measurable_const).inter measurableSet_Iic)]
    refine ⟨hint_B.integral_prod_right.congr hcongr, ?_⟩
    have h1 : ∫ p, B.indicator (1 : ℝ × ℝ → ℝ) p ∂(η.prod μL) = ∫ u in Set.Iic x, (Y u)⁻¹ ∂η := by
      rw [integral_prod _ hint_B, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
      by_cases hux : u ≤ x
      · have hYu : 0 < Y u := hYτ.trans_le (hY_anti (hux.trans hx))
        have hind_s : (fun s ↦ B.indicator (1 : ℝ × ℝ → ℝ) (u, s)) =
            (Set.Iic (Y u)⁻¹).indicator (1 : ℝ → ℝ) :=
          funext fun s ↦ by by_cases hs : s ≤ (Y u)⁻¹ <;> simp [B, hux, hs]
        rw [Set.indicator_of_mem hux, hind_s, integral_indicator_one measurableSet_Iic,
          measureReal_def, Measure.restrict_apply measurableSet_Iic,
          Set.Iic_inter_Ioc_of_le (inv_anti₀ hYτ (hY_anti (hux.trans hx))), Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hYu.le)]
      · rw [Set.indicator_of_notMem hux]; convert integral_zero ℝ ℝ using 2 with s; simp [B, hux]
    rw [← h1, integral_prod_symm _ hint_B]; exact integral_congr_ae hcongr
  obtain ⟨hint_μ, hlayer_μ⟩ := hlayer μ; obtain ⟨hint_ν, hlayer_ν⟩ := hlayer ν
  rw [hlayer_μ, hlayer_ν, ← integral_sub hint_μ hint_ν, ← Real.norm_eq_abs]
  have hbd : ∀ s : ℝ, ‖μ.real ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x) -
        ν.real ({u : ℝ | Y u ≤ s⁻¹} ∩ Set.Iic x)‖ ≤ 2 * kolmogorovSmirnovDist μ ν := fun s ↦ by
    rw [Real.norm_eq_abs]
    exact abs_measureReal_upward_inter_Iic_sub_le μ ν (fun _ _ hu huv ↦ (hY_anti huv).trans hu) x
  have hvol : μL.real Set.univ = (Y τ)⁻¹ := by
    dsimp only [μL]; rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (inv_pos.mpr hYτ).le]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono (hint_μ.sub hint_ν).norm
    (integrable_const _) hbd).trans (by rw [integral_const, smul_eq_mul, hvol]; ring_nf; rfl))

private noncomputable def truncatedEventMap (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 ∧ p.1 ≤ τ then p.1 else τ + 1

private lemma measurable_truncatedEventMap (τ : ℝ) : Measurable (truncatedEventMap τ) := by
  classical
  exact Measurable.piecewise ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_fst measurable_const)) measurable_fst measurable_const

private lemma truncatedEventMap_le_iff {τ x : ℝ} (hx : x ≤ τ) (p : ℝ × ℝ) :
    truncatedEventMap τ p ≤ x ↔ p.1 ≤ x ∧ p.1 ≤ p.2 := by
  dsimp only [truncatedEventMap]; split_ifs with h
  · exact ⟨fun hpx ↦ ⟨hpx, h.1⟩, fun hpx ↦ hpx.1⟩
  · exact ⟨fun hbad ↦ absurd hbad (by linarith), fun ⟨hpx, hp12⟩ ↦ absurd ⟨hp12, hpx.trans hx⟩ h⟩

private lemma integral_truncatedEventMap_inv_atRiskPop
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ))
    {x : ℝ} (hx : x ≤ τ) :
    ∫ u in Set.Iic x, (survivalFun μT u * μC.real (Set.Ici u))⁻¹
      ∂((μT.prod μC).map (truncatedEventMap τ)) = cumHazardFun μT x := by
  let Y : ℝ → ℝ := fun u ↦ survivalFun μT u * μC.real (Set.Ici u)
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  have hC_pos : 0 < μC.real (Set.Ici τ) :=
    lt_of_le_of_ne measureReal_nonneg fun h0 ↦ by simp [← h0] at hτ
  have hanti : Antitone Y := fun _ _ hu ↦ mul_le_mul (antitone_survivalFun μT hu)
    (measureReal_mono (Set.Ici_subset_Ici.mpr hu)) measureReal_nonneg (survivalFun_nonneg μT _)
  let g : ℝ → ℝ := (Set.Iic x).indicator (fun u ↦ (Y u)⁻¹)
  have hg_meas : Measurable g := (hanti.measurable.inv).indicator measurableSet_Iic
  rw [← integral_indicator measurableSet_Iic,
    integral_map (measurable_truncatedEventMap τ).aemeasurable hg_meas.aestronglyMeasurable]
  let h : ℝ × ℝ → ℝ := fun p ↦ g (truncatedEventMap τ p)
  have hh_int : Integrable h (μT.prod μC) := (integrable_const (Y τ)⁻¹).mono'
    (hg_meas.comp (measurable_truncatedEventMap τ)).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      dsimp only [h, g]; by_cases hp : truncatedEventMap τ p ≤ x
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg
          (inv_nonneg.mpr (hτ.trans_le (hanti (hp.trans hx))).le)]
        exact inv_anti₀ hτ (hanti (hp.trans hx))
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact inv_nonneg.mpr hτ.le)
  rw [show (fun p : ℝ × ℝ ↦ g (truncatedEventMap τ p)) = h from rfl, integral_prod h hh_int,
    ← setIntegral_Iic_inv_survivalFun_eq_cumHazardFun μT
      (hS_pos.trans_le (antitone_survivalFun μT hx)), ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [h, g]
  by_cases hux : u ≤ x
  · have hCu_pos := hC_pos.trans_le (measureReal_mono (Set.Ici_subset_Ici.mpr (hux.trans hx)))
    have hsec : (fun c ↦ (Set.Iic x).indicator (fun w ↦ (Y w)⁻¹) (truncatedEventMap τ (u, c))) =
        fun c ↦ (Y u)⁻¹ * (Set.Ici u).indicator (1 : ℝ → ℝ) c := funext fun c ↦ by
      by_cases huc : u ≤ c
      · rw [Set.indicator_of_mem ((truncatedEventMap_le_iff hx (u, c)).mpr ⟨hux, huc⟩),
          show truncatedEventMap τ (u, c) = u from
            ite_eq_left_iff.mpr fun hc ↦ absurd ⟨huc, hux.trans hx⟩ hc,
          Set.indicator_of_mem huc, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem fun hle ↦ huc ((truncatedEventMap_le_iff hx (u, c)).mp hle).2,
          Set.indicator_of_notMem huc, mul_zero]
    rw [hsec, integral_const_mul, integral_indicator_one measurableSet_Ici,
      Set.indicator_of_mem hux, show (Y u)⁻¹ * μC.real (Set.Ici u) = (survivalFun μT u)⁻¹ from by
        dsimp only [Y]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hCu_pos.ne', mul_one]]
  · rw [Set.indicator_of_notMem hux, show (fun c' ↦ (Set.Iic x).indicator (fun w ↦ (Y w)⁻¹)
      (truncatedEventMap τ (u, c'))) = fun _ ↦ 0 from funext fun c' ↦
        Set.indicator_of_notMem (f := fun w ↦ (Y w)⁻¹)
          fun hle ↦ hux ((truncatedEventMap_le_iff hx (u, c')).mp hle).1, integral_zero]

private lemma nelsonAalen_sub_cumHazardFun_le_ks (μT μC : Measure ℝ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μC] [NullSingletonClass μT]
    {m : ℕ} (hm : 1 ≤ m) (T C : Fin m → ℝ) {τ : ℝ}
    (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -min (T i) (C i)) : Measure ℝ)
        (((μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)).map Neg.neg) ≤
      (survivalFun μT τ * μC.real (Set.Ici τ)) / 2 →
    ∀ {x : ℝ}, x ≤ τ →
      |nelsonAalen (fun i ↦ min (T i) (C i)) (fun i ↦ decide (T i ≤ C i)) x -
          cumHazardFun μT x| ≤
        (2 / (survivalFun μT τ * μC.real (Set.Ici τ)) ^ 2) * kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun i ↦ -min (T i) (C i)) : Measure ℝ)
            (((μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)).map Neg.neg) +
        (2 / (survivalFun μT τ * μC.real (Set.Ici τ))) * kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun i ↦ truncatedEventMap τ (T i, C i)) : Measure ℝ)
            ((μT.prod μC).map (truncatedEventMap τ)) := by
  dsimp only; let _inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm; intro hDZ x hx
  let t : Fin m → ℝ := fun i ↦ min (T i) (C i)
  let δ : Fin m → Bool := fun i ↦ decide (T i ≤ C i)
  let Y : ℝ → ℝ := fun u ↦ survivalFun μT u * μC.real (Set.Ici u)
  let νZ : Measure ℝ := (μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)
  let νU : Measure ℝ := (μT.prod μC).map (truncatedEventMap τ)
  let U : Fin m → ℝ := fun i ↦ truncatedEventMap τ (T i, C i)
  let PhatU : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype U
  let DZ := kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -t i) : Measure ℝ) (νZ.map Neg.neg)
  let DU := kolmogorovSmirnovDist PhatU νU
  have hY_anti : Antitone Y := fun _ _ hu ↦ mul_le_mul (antitone_survivalFun μT hu)
    (measureReal_mono (Set.Ici_subset_Ici.mpr hu)) measureReal_nonneg (survivalFun_nonneg μT _)
  have hνZ_prob := prob_map (μ := μT.prod μC) (measurable_fst.min measurable_snd)
  have hνU_prob := prob_map (μ := μT.prod μC) (measurable_truncatedEventMap τ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hna_eq_sum : nelsonAalen t δ x = (m : ℝ)⁻¹ * ∑ i : Fin m,
      if t i ≤ x ∧ δ i = true then ((m : ℝ)⁻¹ * (atRiskCount t (t i) : ℝ))⁻¹ else 0 := by
    classical
    let A : Finset (Fin m) := Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = true
    have h1 : nelsonAalen t δ x = ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        ∑ i ∈ A.filter (fun i ↦ t i = u), (atRiskCount t (t i) : ℝ)⁻¹ := by
      rw [nelsonAalen_def]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hfib : A.filter (fun i ↦ t i = u) =
          Finset.univ.filter fun i ↦ t i = u ∧ δ i = true := by
        ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hδ⟩, h⟩ ↦ ⟨h, hδ⟩,
          fun ⟨h, hδ⟩ ↦ ⟨⟨h.symm ▸ (Finset.mem_filter.mp hu).2, hδ⟩, h⟩⟩
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, hfib, ← eventCountAt_def, nsmul_eq_mul, div_eq_mul_inv]
    rw [h1, Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_filter.mpr
        ⟨mem_eventTimeFinset_iff.mpr ⟨i, (Finset.mem_filter.mp hi).2.2, rfl⟩,
          (Finset.mem_filter.mp hi).2.1⟩) (f := fun i ↦ (atRiskCount t (t i) : ℝ)⁻¹),
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [field_simp [hm_pos.ne']; simp]
  have hemp_int : ∫ u in Set.Iic x, (Y u)⁻¹ ∂PhatU =
      (m : ℝ)⁻¹ * ∑ i : Fin m, if t i ≤ x ∧ δ i = true then (Y (t i))⁻¹ else 0 := by
    have hint := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := U)
      (f := (Set.Iic x).indicator fun u ↦ (Y u)⁻¹)
      (hY_anti.measurable.inv.indicator measurableSet_Iic).stronglyMeasurable
    dsimp only [PhatU]
    rw [← integral_indicator measurableSet_Iic, hint, Fintype.card_fin, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hiff : U i ≤ x ↔ t i ≤ x ∧ δ i = true := by
      rw [truncatedEventMap_le_iff hx (T i, C i)]; simp only [t, δ, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(min_eq_left h2).symm ▸ h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨min_eq_left h2 ▸ h1, h2⟩⟩
    by_cases hi : t i ≤ x ∧ δ i = true
    · have h12 : T i ≤ C i := by simpa [δ] using hi.2
      have hU_eq : U i = t i := by
        dsimp only [U, truncatedEventMap, t]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h12,
          (by simpa [t, min_eq_left h12] using hi.1 : T i ≤ x).trans hx⟩ hc, min_eq_left h12]
      rw [Set.indicator_of_mem (hiff.mpr hi), ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hU_eq]
    · rw [Set.indicator_of_notMem (hiff.not.mpr hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
  have hdiff1 : |nelsonAalen t δ x - ∫ u in Set.Iic x, (Y u)⁻¹ ∂PhatU| ≤ (2 / Y τ ^ 2) * DZ := by
    rw [hna_eq_sum, hemp_int, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hterm : ∀ i : Fin m,
        |(if t i ≤ x ∧ δ i = true then ((m : ℝ)⁻¹ * (atRiskCount t (t i) : ℝ))⁻¹ else 0) -
          (if t i ≤ x ∧ δ i = true then (Y (t i))⁻¹ else 0)| ≤ (2 / Y τ ^ 2) * DZ := fun i ↦ by
      split_ifs with hi
      · have hYi_pos := hτ.trans_le (hY_anti (hi.1.trans hx))
        have hks_i := abs_atRiskCount_div_card_sub_le_kolmogorovSmirnovDist t νZ (t i)
        have hks_τ := abs_atRiskCount_div_card_sub_le_kolmogorovSmirnovDist t νZ τ
        rw [Fintype.card_fin, map_min_measureReal_Ici] at hks_i hks_τ
        have hYhat_i : Y τ / 2 ≤ (m : ℝ)⁻¹ * (atRiskCount t (t i) : ℝ) :=
          (by linarith [(abs_le.mp hks_τ).1] : Y τ / 2 ≤ _).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (antitone_atRiskCount t (hi.1.trans hx))) (by positivity))
        have hYhat_pos : 0 < (m : ℝ)⁻¹ * (atRiskCount t (t i) : ℝ) := by linarith
        rw [inv_sub_inv hYhat_pos.ne' hYi_pos.ne', abs_div, abs_sub_comm,
          abs_of_pos (mul_pos hYhat_pos hYi_pos)]
        have hden : Y τ ^ 2 / 2 ≤ ((m : ℝ)⁻¹ * (atRiskCount t (t i) : ℝ)) * Y (t i) := by
          have := mul_le_mul hYhat_i (hY_anti (hi.1.trans hx)) hτ.le (by positivity); linarith
        exact ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans
          (div_le_div_of_nonneg_right hks_i (by positivity))).trans_eq (by ring)
      · rw [sub_self, abs_zero]
        exact mul_nonneg (by positivity) (kolmogorovSmirnovDist_nonneg _ _)
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hterm i)) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hm_pos.ne', one_mul])
  have hdiff2 : |(∫ u in Set.Iic x, (Y u)⁻¹ ∂PhatU) - cumHazardFun μT x| ≤ (2 / Y τ) * DU := by
    rw [← integral_truncatedEventMap_inv_atRiskPop μT μC hτ hx]
    exact abs_setIntegral_Iic_inv_antitone_sub_le PhatU νU hY_anti hτ hx
  linarith [abs_sub_le (nelsonAalen t δ x) (∫ u in Set.Iic x, (Y u)⁻¹ ∂PhatU) (cumHazardFun μT x)]

private lemma abs_sSup_Iic_le {f : ℝ → ℝ} {τ C : ℝ}
    (hbdd : BddAbove (f '' Set.Iic τ)) (hfτ : 0 ≤ f τ) (h : ∀ x ≤ τ, f x ≤ C) :
    |sSup (f '' Set.Iic τ)| ≤ C := by
  rw [abs_of_nonneg (hfτ.trans (le_csSup hbdd ⟨τ, le_rfl, rfl⟩))]
  exact csSup_le ⟨f τ, τ, le_rfl, rfl⟩ fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ h x hx

private lemma measureReal_inv_sqrt_small_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → ℝ} {R M B : ℝ} (hsmall : Real.sqrt (n : ℝ) < R)
    (hBM : max B 0 * (R + 1) ≤ M) (hX : ∀ ω, |X ω| ≤ B) :
    P.real {ω | M * |(Real.sqrt (n : ℝ))⁻¹| < |X ω|} = 0 := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : 1 ≤ (R + 1) * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hsqrt_pos]; linarith
  have hemp : {ω : Ω | M * |(Real.sqrt (n : ℝ))⁻¹| < |X ω|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hlt ↦ by
      rw [mem_ofPred_eq, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hlt
      have hbd := ((hX ω).trans ((le_max_left B 0).trans
        (le_mul_of_one_le_right (le_max_right B 0) h1))).trans_eq (mul_assoc _ _ _).symm
      linarith [mul_le_mul_of_nonneg_right hBM (inv_nonneg.mpr hsqrt_pos.le)]
  rw [hemp, measureReal_empty]

/-- **Gill / Breslow–Crowley uniform `O_P(n_k^{-1/2})` rate for the Nelson–Aalen estimator.**
Under independent right censoring with atomless survival law `μT` and positive horizon at-risk
mass `0 < survivalFun μT τ * μC.real (Set.Ici τ)`, the supremum error of `nelsonAalen` on
`(-∞, τ]` satisfies `sup_{x ≤ τ} |nelsonAalen(x) - cumHazardFun μT x| = O_P(n_k^{-1/2})`. -/
theorem isBigOInProbability_sup_nelsonAalen_sub_cumHazardFun
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (μT μC : Measure ℝ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μC] [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k)) (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        |nelsonAalen (fun i ↦ censoredTime (T k i) (C k i) ω)
            (fun i ↦ eventIndicator (T k i) (C k i) ω) x -
          cumHazardFun μT x|) '' Set.Iic τ))
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := fun ε hε ↦ by
  let Yτ : ℝ := survivalFun μT τ * μC.real (Set.Ici τ)
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  let gZ : ℝ × ℝ → ℝ := fun q ↦ -min q.1 q.2
  have hgZ : Measurable gZ := (measurable_fst.min measurable_snd).neg
  let νZneg : Measure ℝ := (μT.prod μC).map gZ
  let νU : Measure ℝ := (μT.prod μC).map (truncatedEventMap τ)
  have hνZneg_eq : νZneg = ((μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)).map Neg.neg :=
    (Measure.map_map measurable_neg (measurable_fst.min measurable_snd)).symm
  have _ := prob_map (μ := μT.prod μC) hgZ
  have _ := prob_map (μ := μT.prod μC) (measurable_truncatedEventMap τ)
  obtain ⟨MZ, _, htailZ⟩ := exists_kolmogorovSmirnovDist_tail_le (half_pos hε)
  obtain ⟨MU, _, htailU⟩ := exists_kolmogorovSmirnovDist_tail_le (half_pos hε)
  let R₀ : ℝ := 2 * MZ / Yτ
  let M_large : ℝ := (2 / Yτ ^ 2) * MZ + (2 / Yτ) * MU
  let B₀ : ℝ := R₀ ^ 2 + |cumHazardFun μT τ| + 1
  let M : ℝ := M_large + max B₀ 0 * (R₀ + 1) + 1
  refine ⟨M, by positivity, fun k ↦ ?_⟩
  let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
  have hsqrt_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr hnk_pos
  rcases le_or_gt R₀ (Real.sqrt (n k : ℝ)) with hlarge | hsmall
  · have hMZ_le : MZ * (Real.sqrt (n k : ℝ))⁻¹ ≤ Yτ / 2 := by
      dsimp only [R₀] at hlarge
      rw [div_le_iff₀ (show (0 : ℝ) < Yτ from hτ), mul_comm] at hlarge
      rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
    let AZ : Set (Ω k) := {ω | MZ * (Real.sqrt (n k : ℝ))⁻¹ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ gZ (T k i ω, C k i ω)) :
        Measure ℝ) νZneg}
    let AU : Set (Ω k) := {ω | MU * (Real.sqrt (n k : ℝ))⁻¹ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i ↦ truncatedEventMap τ (T k i ω, C k i ω)) : Measure ℝ) νU}
    have hpair : ∀ {g : ℝ × ℝ → ℝ}, Measurable g →
        ∀ i, HasLaw (fun ω ↦ g (T k i ω, C k i ω)) ((μT.prod μC).map g) (P k) :=
      fun hg ↦ map_pair_comp_hasLaw (h_indep_TC k) (h_law_T k) (h_law_C k) hg
    have hA : (P k).real AZ ≤ ε / 2 := htailZ (P k) νZneg (hn k)
      ((h_indep_pairs k).comp (fun _ ↦ gZ) fun _ ↦ hgZ) (hpair hgZ)
    have hB : (P k).real AU ≤ ε / 2 := htailU (P k) νU (hn k)
      ((h_indep_pairs k).comp (fun _ ↦ truncatedEventMap τ)
        fun _ ↦ measurable_truncatedEventMap τ) (hpair (measurable_truncatedEventMap τ))
    refine ((measureReal_mono (s₂ := AZ ∪ AU) fun ω hω ↦ ?_).trans
      (measureReal_union_le AZ AU)).trans (by linarith)
    by_contra hnot; simp only [AZ, AU, mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    have hZ_le : kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -min (T k i ω) (C k i ω)) :
          Measure ℝ) (((μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)).map Neg.neg) ≤
        MZ * (Real.sqrt (n k : ℝ))⁻¹ := by simpa only [gZ, hνZneg_eq] using hnot.1
    have hbd := abs_sSup_Iic_le (bddAbove_Iic_abs_nelsonAalen_sub_cumHazardFun tω δω μT hS_pos)
      (abs_nonneg _) (C := M_large * (Real.sqrt (n k : ℝ))⁻¹) fun x hx ↦ by
        have h0 := nelsonAalen_sub_cumHazardFun_le_ks μT μC (hn k) (fun i ↦ T k i ω)
          (fun i ↦ C k i ω) hτ (hZ_le.trans hMZ_le) hx
        simpa only [tω, δω, censoredTime_apply, eventIndicator_apply] using h0.trans ((add_le_add
          (mul_le_mul_of_nonneg_left hZ_le (by positivity))
          (mul_le_mul_of_nonneg_left hnot.2 (by positivity))).trans_eq
            (by dsimp only [M_large]; ring))
    rw [mem_ofPred_eq, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hω
    linarith [mul_le_mul_of_nonneg_right (show M_large ≤ M by
      dsimp only [M]; linarith [show 0 ≤ max B₀ 0 * (R₀ + 1) + 1 by positivity])
      (inv_nonneg.mpr hsqrt_pos.le)]
  · refine (measureReal_inv_sqrt_small_zero (hn k) hsmall (by
        dsimp only [M]; linarith [show 0 ≤ M_large + 1 by positivity] : max B₀ 0 * (R₀ + 1) ≤ M)
      fun ω ↦ abs_sSup_Iic_le (bddAbove_Iic_abs_nelsonAalen_sub_cumHazardFun _ _ μT hS_pos)
        (abs_nonneg _) (C := B₀) fun x hx ↦ ?_).trans_le hε.le
    have hnk_le : (n k : ℝ) ≤ R₀ ^ 2 :=
      (Real.sq_sqrt hnk_pos.le).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le hsmall.le 2)
    have hdet := nelsonAalen_sub_cumHazardFun_le_card_add (fun i ↦ censoredTime (T k i) (C k i) ω)
      (fun i ↦ eventIndicator (T k i) (C k i) ω) μT hS_pos hx
    rw [Fintype.card_fin] at hdet
    exact hdet.trans (by dsimp only [B₀]; linarith [le_abs_self (cumHazardFun μT τ)])

end ProbabilityTheory
