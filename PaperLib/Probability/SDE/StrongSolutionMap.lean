module

public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.SDE.CompletedWienerSpace
import PaperLib.Probability.StochasticDifferentialEquation.LocalConvergence
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.CompactOpen
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Yamada–Watanabe Universal Measurable Strong Solution Map

This module proves the Yamada–Watanabe universal measurable strong solution map theorem for
multidimensional Carathéodory Itô stochastic differential equations on a finite horizon $[0, T]$
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given Carathéodory coefficients $(b, \sigma)$ with locally integrable ball suprema, if strong
existence and pathwise uniqueness hold on every filtered probability space satisfying the usual
conditions carrying an almost surely continuous $m$-dimensional Brownian motion, then there exists
a Borel measurable path map
$\Gamma : C([0, T], \mathbb{R}^m) \to C([0, T], \mathbb{R}^d)$ such that on every such space,
every strong solution $X$ satisfies $X|_{[0, T]} = \Gamma(B|_{[0, T]})$ almost surely.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_strongSolutionMap_of_strongExistence_pathwiseUniqueness`
-/

public section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Finance TauCeti.Probability ProbabilityTheory
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Canonical Path Filtration and Doob–Dynkin Factorization -/

section CanonicalPathFiltration

@[instance_reducible]
private noncomputable def canonicalPathFiltration (m : ℕ) (T t : ℝ≥0) :
    MeasurableSpace (C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) :=
  ⨆ s : {s : Set.Icc (0 : ℝ≥0) T // s.1 ≤ t},
    MeasurableSpace.comap
      (fun w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) ↦ w s.1)
      inferInstance

private lemma canonicalPathFiltration_le (m : ℕ) (T t : ℝ≥0) :
    canonicalPathFiltration m T t ≤
      (inferInstance : MeasurableSpace (C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)))) :=
  iSup_le fun s ↦ (ContinuousMap.measurable_eval s.1).comap_le

private lemma measurable_continuousPathOnIcc_canonicalFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) {m : ℕ} (T t : ℝ≥0)
    {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k : Fin m, Adapted ℱ (W k))
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω)) :
    @Measurable Ω (C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)))
      (ℱ t) (canonicalPathFiltration m T t) (continuousPathOnIcc T W) := by
  rw [canonicalPathFiltration, measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable[ℱ t] (fun ω : Ω ↦ continuousPathOnIcc T W ω s.1)
  let A : Set Ω :=
    {ω | Continuous (fun r : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k r.1 ω))}
  have hAc_null : P Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ {ω | ∀ k : Fin m, Continuous (fun r ↦ W k r ω)}ᶜ := by
      intro ω hω hc
      apply hω
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun k ↦ (hc k).comp continuous_subtype_val)
    exact measure_mono_null hsub (ae_all_iff.mpr hW_cont)
  have hA_meas : MeasurableSet[ℱ t] A :=
    MeasurableSet.of_compl (ℱ.mono bot_le _ (hℱ.measurableSet_of_null hAc_null))
  have hm_vec : Measurable[ℱ t] (fun ω : Ω ↦ WithLp.toLp 2 (fun k ↦ W k s.1.1 ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      ((@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr fun k ↦
        (hW_ad k s.1.1).mono (ℱ.mono s.2) le_rfl)
  have heq : (fun ω : Ω ↦ continuousPathOnIcc T W ω s.1) =
      A.indicator (fun ω ↦ WithLp.toLp 2 (fun k ↦ W k s.1.1 ω)) := by
    ext ω
    by_cases hω : ω ∈ A
    · have hc : Continuous (fun r : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k r.1 ω)) := hω
      rw [continuousPathOnIcc_def]
      simp [hc, hω]
    · have hnc : ¬ Continuous
          (fun r : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k r.1 ω)) := hω
      rw [continuousPathOnIcc_def]
      simp [hnc, hω]
  rw [heq]
  exact hm_vec.indicator hA_meas

private lemma measurable_of_ae_eq_usualConditions
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {t : ℝ≥0} {f g : Ω → E} (hg : Measurable[ℱ t] g) (hfg : f =ᵐ[P] g) :
    Measurable[ℱ t] f := by
  intro U hU
  let N : Set Ω := {ω | f ω ≠ g ω}
  have hN_null : P N = 0 := hfg
  have hN_meas : MeasurableSet[ℱ t] N := ℱ.mono bot_le _ (hℱ.measurableSet_of_null hN_null)
  have h1 : MeasurableSet[ℱ t] (g ⁻¹' U ∩ Nᶜ) := (hg hU).inter hN_meas.compl
  have h2 : MeasurableSet[ℱ t] (f ⁻¹' U ∩ N) :=
    ℱ.mono bot_le _ (hℱ.measurableSet_of_null (measure_mono_null Set.inter_subset_right hN_null))
  have hpre : f ⁻¹' U = (g ⁻¹' U ∩ Nᶜ) ∪ (f ⁻¹' U ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have heq : f ω = g ω := not_not.mp hω
      simp [hω, heq]
  rw [hpre]
  exact h1.union h2

private lemma exists_factor_completedWiener_of_le.{u}
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {m : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {f : CompletedWienerSpace.{u} m → E}
    (hf : Measurable[completedWienerFiltration.{u} m t] f) :
    ∃ h : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → E,
      @Measurable _ _ (canonicalPathFiltration m T t) inferInstance h ∧
      f =ᵐ[completedWienerMeasure.{u} m]
        h ∘ continuousPathOnIcc T (completedWienerCoord.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  obtain ⟨g, hg_raw, hfg⟩ := exists_measurable_ae_eq_of_nullAug
    (m₀ := completedWienerRawFiltration.{u} m t) (P := completedWienerMeasure.{u} m)
    fun s hs ↦ (completedWienerFiltration_eq_nullAug.{u} m t (f ⁻¹' s)).mp (hf hs)
  have hg_comap : Measurable[(canonicalPathFiltration m T t).comap
      (continuousPathOnIcc T (completedWienerCoord.{u} m))] g := by
    rw [canonicalPathFiltration]
    rwa [← rawWienerFiltration_eq_comap_eval.{u} m ht]
  obtain ⟨h, hh_meas, rfl⟩ := exists_measurable_comp_of_measurable_comap
    (mY := canonicalPathFiltration m T t) hg_comap
  exact ⟨h, hh_meas, hfg⟩

private lemma exists_factor_completedWiener_horizon.{u}
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {m : ℕ} {T : ℝ≥0}
    {f : CompletedWienerSpace.{u} m → E}
    (hf : Measurable[completedWienerFiltration.{u} m T] f) :
    ∃ h : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → E,
      Measurable h ∧
      f =ᵐ[completedWienerMeasure.{u} m]
        h ∘ continuousPathOnIcc T (completedWienerCoord.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  obtain ⟨g, hg_raw, hfg⟩ := exists_measurable_ae_eq_of_nullAug
    (m₀ := completedWienerRawFiltration.{u} m T) (P := completedWienerMeasure.{u} m)
    fun s hs ↦ (completedWienerFiltration_eq_nullAug.{u} m T (f ⁻¹' s)).mp (hf hs)
  have hg_comap : Measurable[(inferInstance :
      MeasurableSpace (C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)))).comap
      (continuousPathOnIcc T (completedWienerCoord.{u} m))] g := by
    rwa [← rawWienerFiltration_eq_comap_continuousPathOnIcc.{u} m T]
  obtain ⟨h, hh_meas, rfl⟩ := exists_measurable_comp_of_measurable_comap hg_comap
  exact ⟨h, hh_meas, hfg⟩

private lemma ae_of_ae_completedWiener_map.{u, v}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m : ℕ} {T : ℝ≥0} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hℱ : SatisfiesUsualConditions ℱ P)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {Q : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → Prop}
    (hQ_meas : MeasurableSet {w | Q w})
    (hQ₀ : ∀ᵐ ω₀ ∂(completedWienerMeasure.{u} m),
      Q (continuousPathOnIcc T (completedWienerCoord.{u} m) ω₀)) :
    ∀ᵐ ω ∂P, Q (continuousPathOnIcc T B ω) := by
  have hmB : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T hB.2.2.1 hB_cont
  have hm₀ : @Measurable _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
      (continuousPathOnIcc T (completedWienerCoord.{u} m)) :=
    @measurable_continuousPathOnIcc _ (completedWienerMeasurableSpace.{u} m)
      (completedWienerFiltration.{u} m) (completedWienerMeasure.{u} m)
      (satisfiesUsualConditions_completedWienerFiltration.{u} m) m T
      (completedWienerCoord.{u} m) (isFilteredIndepPreBrownian_completedWiener.{u} m).2.2.1
      (fun k ↦ .of_forall (continuous_completedWienerCoord.{u} m k))
  rw [ae_iff]
  change P ((continuousPathOnIcc T B) ⁻¹' {w | Q w}ᶜ) = 0
  rw [← Measure.map_apply hmB hQ_meas.compl,
    map_continuousPathOnIcc_eq_completedWiener.{u, v} T hℱ hB hB_cont,
    @Measure.map_apply _ _ (completedWienerMeasurableSpace.{u} m) inferInstance _ _ hm₀ _
      hQ_meas.compl]
  exact ae_iff.mp hQ₀

end CanonicalPathFiltration

/-! ### Section 2: Clamped Path Evaluation and Carathéodory Integrability -/

section CaratheodoryIntegrability

private def clampedEval {d : ℕ} {T : ℝ≥0}
    (f : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d))) (s : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  f ⟨min s T, ⟨zero_le, min_le_right s T⟩⟩

private lemma continuous_clampedEval_left {d : ℕ} {T : ℝ≥0}
    (f : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d))) :
    Continuous (fun s : ℝ≥0 ↦ clampedEval f s) :=
  f.continuous.comp ((continuous_id.min continuous_const).subtype_mk fun s ↦
    ⟨zero_le, min_le_right s T⟩)

private lemma continuous_clampedEval_uncurry {d : ℕ} {T : ℝ≥0} :
    Continuous (fun p : ℝ≥0 × C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)) ↦
      clampedEval p.2 p.1) :=
  continuous_eval.comp (continuous_snd.prodMk
    ((continuous_fst.min continuous_const).subtype_mk fun p ↦ ⟨zero_le, min_le_right p.1 T⟩))

private lemma integrableOn_drift_of_continuous {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : Continuous x) :
    IntegrableOn (fun s ↦ b s (x s)) (Set.Icc 0 T) nnvolume := by
  have hK : IsCompact (x '' Set.Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn hx.continuousOn
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hm : AEStronglyMeasurable (fun s ↦ b s (x s)) (nnvolume.restrict (Set.Icc 0 T)) :=
    (hreg.measurable_b.comp (measurable_id.prodMk hx.measurable)).aestronglyMeasurable
  refine Integrable.mono' (hball R hR_pos) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hnorm : ‖x s‖ ≤ R := by
    have hmem : x s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := hR₀ ⟨s, hs, rfl⟩
    exact (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem : ‖x s‖ ≤ R₀).trans
      (le_max_left R₀ 1)
  exact (le_add_of_nonneg_right (sdeFrobeniusSq_nonneg _)).trans
    (le_caratheodoryBallSup hreg hs.2 hnorm)

private lemma isStronglyPredictable_sigma_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (i : Fin d) (k : Fin m) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then σ s (X s ω) i k else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hX_pred : IsStronglyPredictable ℱ X :=
    (hX_ad.stronglyAdapted).isStronglyPredictable_of_continuous hX_cont
  have hfst : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := ℱ.measurable_fst_predictable
  have hpair : Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (p.1, X p.1 p.2)) :=
    hfst.prodMk hX_pred.measurable
  have hsig_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ s (X s ω) i k) :=
    (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hreg.measurable_sigma)).comp
      hpair).stronglyMeasurable
  have heq : Function.uncurry (fun s ω ↦ if s ≤ T then σ s (X s ω) i k else 0) =
      (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ σ p.1 (X p.1 p.2) i k) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]
  have hset : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
    have hcompl : (Set.Iic T ×ˢ (Set.univ : Set Ω)) = (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext ⟨s, ω⟩; simp [not_lt]
    rw [hcompl]
    exact (measurableSet_predictable_Ioi_prod (i := T) MeasurableSet.univ).compl
  exact hsig_pred.indicator hset

private lemma locallyBrownianIntegrable_sigma_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (i : Fin d) (k : Fin m) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X s ω) i k else 0) := by
  refine ⟨isStronglyPredictable_sigma_stopped hreg hX_ad hX_cont i k, .of_forall fun ω U ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc U, ← nnvolume_def]
  have hK : IsCompact ((fun s ↦ X s ω) '' Set.Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn (hX_cont ω).continuousOn
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hm_sig : Measurable (fun s : ℝ≥0 ↦ if s ≤ T then σ s (X s ω) i k else 0) :=
    (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hreg.measurable_sigma)).comp
      (measurable_id.prodMk (hX_cont ω).measurable)).ite measurableSet_Iic measurable_const
  refine (memLp_two_iff_integrable_sq hm_sig.aestronglyMeasurable).mpr ?_
  have hdom : IntegrableOn (fun s ↦ (Set.Icc (0 : ℝ≥0) T).indicator (caratheodoryBallSup b σ R) s)
      (Set.Ioc 0 U) nnvolume := by
    have h1 : Integrable ((Set.Icc (0 : ℝ≥0) T).indicator (caratheodoryBallSup b σ R)) nnvolume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (hball R hR_pos)
    exact h1.integrableOn
  refine hdom.mono' (hm_sig.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hsT : s ≤ T
  · have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hsT⟩
    simp only [hsT, ↓reduceIte, Set.indicator_of_mem hsIcc]
    have hnorm : ‖X s ω‖ ≤ R := by
      have hmem : X s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := hR₀ ⟨s, hsIcc, rfl⟩
      exact (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem : ‖X s ω‖ ≤ R₀).trans
        (le_max_left R₀ 1)
    have hsq : (σ s (X s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (X s ω)) := by
      rw [sdeFrobeniusSq_def]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    exact hsq.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_caratheodoryBallSup hreg hsT hnorm))
  · have hnot : s ∉ Set.Icc (0 : ℝ≥0) T := fun h ↦ hsT h.2
    simp [hsT, hnot]

private lemma brownianIntegrable_sigma_exitBall
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {r : ℝ} (hr : 0 < r) (i : Fin d) (k : Fin m) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime X r ω then
        (if s ≤ T then σ s (X s ω) i k else 0) else 0) := by
  have hstop : IsStoppingTime ℱ (exitBallTime X r) :=
    isStoppingTime_exitBallTime hX_ad hX_cont r
  have hpred : IsStronglyPredictable ℱ
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime X r ω then
        (if s ≤ T then σ s (X s ω) i k else 0) else 0) :=
    (isStronglyPredictable_sigma_stopped hreg hX_ad hX_cont i k).ite_le hstop
  refine ⟨hpred, fun U ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc U, ← timeMeasure_def]
  have haesm : AEStronglyMeasurable
      (Function.uncurry fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime X r ω then
        (if s ≤ T then σ s (X s ω) i k else 0) else 0)
      ((timeMeasure U).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  let g : ℝ≥0 → ℝ := (Set.Icc (0 : ℝ≥0) T).indicator (caratheodoryBallSup b σ r)
  have hg_int : Integrable g (timeMeasure U) := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr (hball r hr)).integrableOn
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ g p.1) ((timeMeasure U).prod P) :=
    hg_int.comp_fst P
  refine hdom.mono' (haesm.pow 2) ?_
  have hae_pos : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure U).prod P), p.1 ∈ Set.Ioc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure U)
  filter_upwards [hae_pos] with ⟨s, ω⟩ hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [Function.uncurry]
  by_cases hle : (s : WithTop ℝ≥0) ≤ exitBallTime X r ω
  · by_cases hsT : s ≤ T
    · have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hsT⟩
      have h0_lt : (0 : WithTop ℝ≥0) < exitBallTime X r ω :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.1) hle
      have h0_le : ‖X 0 ω‖ ≤ r := (norm_lt_of_lt_exitBallTime h0_lt).le
      have hnorm : ‖X s ω‖ ≤ r := by
        simpa only [stoppedProcess_eq_of_le hle] using
          norm_stoppedProcess_exitBallTime_le (hX_cont ω) h0_le s
      have hsq : (σ s (X s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (X s ω)) := by
        rw [sdeFrobeniusSq_def]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      simp only [hle, hsT, ↓reduceIte, g, Set.indicator_of_mem hsIcc]
      exact hsq.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_caratheodoryBallSup hreg hsT hnorm))
    · have hnot : s ∉ Set.Icc (0 : ℝ≥0) T := fun h ↦ hsT h.2
      simp only [hle, hsT, ↓reduceIte, g, Set.indicator_of_notMem hnot]
      norm_num
  · simp only [hle, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    by_cases hsT : s ≤ T
    · have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hsT⟩
      simp only [g, Set.indicator_of_mem hsIcc]
      have h0mem : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ r := by simp [hr.le]
      exact (add_nonneg (norm_nonneg _) (sdeFrobeniusSq_nonneg _)).trans
        (le_caratheodoryBallSup hreg hsT h0mem)
    · have hnot : s ∉ Set.Icc (0 : ℝ≥0) T := fun h ↦ hsT h.2
      simp [g, hnot]

private lemma exitBallTime_comp {Ω Y E : Type*} [NormedAddCommGroup E]
    (X : ℝ≥0 → Y → E) (φ : Ω → Y) (r : ℝ) (ω : Ω) :
    exitBallTime (fun s ω' ↦ X s (φ ω')) r ω = exitBallTime X r (φ ω) := by
  rw [exitBallTime_eq_sInf_norm, exitBallTime_eq_sInf_norm]

end CaratheodoryIntegrability

/-! ### Section 3: Canonical Borel Representation of Ball-Stopped Itô Integrals -/

section CanonicalItoRepresentation

private lemma exists_borel_itoIntegral_representation.{u}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {Γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) →
      C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d))}
    (hΓ_meas : Measurable Γ)
    (hX₀_ad : Adapted (completedWienerFiltration.{u} m)
      (fun s ω₀ ↦ clampedEval (Γ (continuousPathOnIcc T (completedWienerCoord.{u} m) ω₀)) s))
    {r : ℝ} (hr : 0 < r) (i : Fin d) (k : Fin m) {t : ℝ≥0} (ht : t ≤ T) :
    ∃ J : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ,
      Measurable J ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (_ : SatisfiesUsualConditions ℱ P)
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k' : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k' s ω)),
        Adapted ℱ (fun s ω ↦ clampedEval (Γ (continuousPathOnIcc T B ω)) s) →
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω ↦
            if (s : WithTop ℝ≥0) ≤
                exitBallTime (fun s' ω' ↦ clampedEval (Γ (continuousPathOnIcc T B ω')) s') r ω
            then (if s ≤ T then σ s (clampedEval (Γ (continuousPathOnIcc T B ω)) s) i k else 0)
            else 0) t =ᵐ[P]
          J ∘ continuousPathOnIcc T B := by
  classical
  let E_m := C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))
  let Ω₀ := CompletedWienerSpace.{u} m
  let _ : MeasurableSpace Ω₀ := completedWienerMeasurableSpace.{u} m
  let ℱ₀ := completedWienerFiltration.{u} m
  let P₀ := completedWienerMeasure.{u} m
  let B₀ := completedWienerCoord.{u} m
  let π₀ : Ω₀ → E_m := continuousPathOnIcc T B₀
  have hProb₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_completedWienerMeasure.{u} m
  have hℱ₀ : SatisfiesUsualConditions ℱ₀ P₀ :=
    satisfiesUsualConditions_completedWienerFiltration.{u} m
  have hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀ :=
    isFilteredIndepPreBrownian_completedWiener.{u} m
  have hB₀_cont : ∀ k' : Fin m, ∀ᵐ ω₀ ∂P₀, Continuous (fun s ↦ B₀ k' s ω₀) :=
    fun k' ↦ .of_forall (continuous_completedWienerCoord.{u} m k')
  have hm_π₀ : Measurable π₀ := measurable_continuousPathOnIcc hℱ₀ T hB₀.2.2.1 hB₀_cont
  let W_T : Measure E_m := P₀.map π₀
  have hMP₀ : MeasurePreserving π₀ P₀ W_T := ⟨hm_π₀, rfl⟩
  let X_can : ℝ≥0 → E_m → EuclideanSpace ℝ (Fin d) := fun s w ↦ clampedEval (Γ w) s
  have hX_can_cont : ∀ w : E_m, Continuous (fun s ↦ X_can s w) :=
    fun w ↦ continuous_clampedEval_left (Γ w)
  have hX_can_meas_unc : Measurable (Function.uncurry X_can) :=
    continuous_clampedEval_uncurry.measurable.comp
      (measurable_fst.prodMk (hΓ_meas.comp measurable_snd))
  have hτ_can_meas : Measurable (exitBallTime X_can r) :=
    measurable_exitBallTime
      (fun s ↦ hX_can_meas_unc.comp (measurable_const.prodMk measurable_id)) hX_can_cont r
  let h_can : ℝ≥0 → E_m → ℝ := fun s w ↦
    if (s : WithTop ℝ≥0) ≤ exitBallTime X_can r w then
      (if s ≤ T then σ s (X_can s w) i k else 0) else 0
  have hh_can_meas : Measurable (Function.uncurry h_can) := by
    have hcond1 : MeasurableSet {p : ℝ≥0 × E_m | (p.1 : WithTop ℝ≥0) ≤ exitBallTime X_can r p.2} :=
      measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
        (hτ_can_meas.comp measurable_snd)
    have hcond2 : MeasurableSet {p : ℝ≥0 × E_m | p.1 ≤ T} := measurable_fst measurableSet_Iic
    have hsig : Measurable (fun p : ℝ≥0 × E_m ↦ σ p.1 (X_can p.1 p.2) i k) :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hreg.measurable_sigma)).comp
        (measurable_fst.prodMk hX_can_meas_unc)
    exact (hsig.ite hcond2 measurable_const).ite hcond1 measurable_const
  let Xtil₀ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun s ω₀ ↦ X_can s (π₀ ω₀)
  let H₀ : ℝ≥0 → Ω₀ → ℝ := fun s ω₀ ↦ h_can s (π₀ ω₀)
  have hH₀_eq : H₀ = fun (s : ℝ≥0) ω₀ ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime Xtil₀ r ω₀ then
      (if s ≤ T then σ s (Xtil₀ s ω₀) i k else 0) else 0 := by
    ext s ω₀
    simp only [H₀, h_can, Xtil₀, exitBallTime_comp]
  have hH₀ : BrownianIntegrable ℱ₀ P₀ H₀ := by
    rw [hH₀_eq]
    exact brownianIntegrable_sigma_exitBall hreg hball hX₀_ad (fun ω₀ ↦ hX_can_cont (π₀ ω₀)) hr i k
  -- Obtain simple holding approximation on Ω₀
  obtain ⟨n, τ, a, C, _, hτ_sm, ha_sm, ha_bdd, herr⟩ := hH₀.exists_seq_simpleHolding_tendsto_eLpNorm
  let τ' : ℕ → ℕ → ℝ≥0 := fun q j ↦ min (τ q j) T
  have hτ'_mono (q : ℕ) : MonotoneOn (τ' q) (Set.Iic (n q)) :=
    fun j₁ hj₁ j₂ hj₂ hle ↦ min_le_min_right T ((hτ_sm q).monotoneOn hj₁ hj₂ hle)
  have hτ'_le (q j : ℕ) : τ' q j ≤ T := min_le_right _ _
  let a' : ℕ → ℕ → Ω₀ → ℝ := fun q j ↦ if τ q j ≤ T then a q j else 0
  have ha'_sm (q j : ℕ) (hj : j < n q) : StronglyMeasurable[ℱ₀ (τ' q j)] (a' q j) :=
    stronglyMeasurable_ite_le_min (ha_sm q) T hj
  have ha'_bdd (q j : ℕ) (hj : j < n q) (ω₀ : Ω₀) : ‖a' q j ω₀‖ ≤ max (C q) 0 := by
    dsimp only [a']
    split_ifs
    · exact (ha_bdd q j hj ω₀).trans (le_max_left _ _)
    · simp
  -- Factor each a' q j through canonicalPathFiltration m T (τ' q j) and clamp by max (C q) 0
  have hfac (q j : ℕ) : ∃ α : E_m → ℝ,
      @Measurable E_m ℝ (canonicalPathFiltration m T (τ' q j)) inferInstance α ∧
      (∀ w : E_m, ‖α w‖ ≤ max (C q) 0) ∧
      (j < n q → a' q j =ᵐ[P₀] α ∘ π₀) := by
    by_cases hj : j < n q
    · obtain ⟨α₀, hα₀_meas, hα₀_ae⟩ := exists_factor_completedWiener_of_le.{u} (hτ'_le q j)
        (ha'_sm q j hj).measurable
      let M : ℝ := max (C q) 0
      let clamp : ℝ → ℝ := fun x ↦ max (-M) (min M x)
      have hclamp_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      refine ⟨clamp ∘ α₀, hclamp_cont.measurable.comp hα₀_meas, fun w ↦ ?_, fun _ ↦ ?_⟩
      · rw [Real.norm_eq_abs, abs_le]
        dsimp only [Function.comp_apply, clamp]
        exact ⟨le_max_left _ _, max_le (by linarith [le_max_right (C q) 0]) (min_le_left _ _)⟩
      · filter_upwards [hα₀_ae] with ω₀ hω₀
        have hb : |a' q j ω₀| ≤ M := by
          simpa only [Real.norm_eq_abs] using ha'_bdd q j hj ω₀
        have hle1 : a' q j ω₀ ≤ M := (abs_le.mp hb).2
        have hle2 : -M ≤ a' q j ω₀ := (abs_le.mp hb).1
        have hω₀' : a' q j ω₀ = α₀ (π₀ ω₀) := hω₀
        change a' q j ω₀ = max (-M) (min M (α₀ (π₀ ω₀)))
        rw [← hω₀', min_eq_right hle1, max_eq_right hle2]
    · exact ⟨0, measurable_const, fun _ ↦ by simp, fun h ↦ absurd h hj⟩
  choose α hα_can hα_bdd hα_ae using hfac
  have hα_borel (q j : ℕ) : Measurable (α q j) :=
    (hα_can q j).mono (canonicalPathFiltration_le m T (τ' q j)) le_rfl
  -- Canonical simple holding and gains on E_m
  let g_hold (q : ℕ) (s : ℝ≥0) (w : E_m) : ℝ := simpleHolding (τ' q) (n q) (α q) s w
  let W_can (s : ℝ≥0) (w : E_m) : ℝ := w ⟨min s T, ⟨zero_le, min_le_right s T⟩⟩ k
  let g_gain (q : ℕ) (w : E_m) : ℝ := simpleGains (τ' q) (n q) (α q) W_can t w
  have hg_hold_meas (q : ℕ) : Measurable (Function.uncurry (g_hold q)) := by
    have heq : Function.uncurry (g_hold q) = fun p : ℝ≥0 × E_m ↦
        ∑ j ∈ Finset.range (n q),
          (Set.Ioc (τ' q j) (τ' q (j + 1)) ×ˢ (Set.univ : Set E_m)).indicator
            (fun p' ↦ α q j p'.2) p := by
      ext ⟨s, w⟩
      simp only [Function.uncurry, g_hold, simpleHolding_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hs : s ∈ Set.Ioc (τ' q j) (τ' q (j + 1)) <;> simp [hs]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦
      ((hα_borel q j).comp measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hdiff_meas (q : ℕ) :
      Measurable (fun p : ℝ≥0 × E_m ↦ g_hold q p.1 p.2 - h_can p.1 p.2) :=
    (hg_hold_meas q).sub hh_can_meas
  have hg_gain_meas (q : ℕ) : Measurable (g_gain q) := by
    have heq : g_gain q = fun w : E_m ↦ ∑ j ∈ Finset.range (n q),
        α q j w * (W_can (min (τ' q (j + 1)) t) w - W_can (min (τ' q j) t) w) := by
      ext w; simp [g_gain, simpleGains_def]
    rw [heq]
    refine Finset.measurable_sum _ fun j _ ↦ (hα_borel q j).mul ?_
    exact (((EuclideanSpace.proj k).continuous.measurable.comp
        (ContinuousMap.measurable_eval _)).sub
      ((EuclideanSpace.proj k).continuous.measurable.comp
        (ContinuousMap.measurable_eval _)))
  -- Show g_hold q → h_can in L²((timeMeasure t).prod W_T)
  have hhold_tendsto_W : Tendsto (fun q ↦ eLpNorm
      (fun p : ℝ≥0 × E_m ↦ g_hold q p.1 p.2 - h_can p.1 p.2) 2 ((timeMeasure t).prod W_T))
      atTop (𝓝 0) := by
    have h_eq (q : ℕ) :
        eLpNorm (fun p : ℝ≥0 × E_m ↦ g_hold q p.1 p.2 - h_can p.1 p.2) 2
          ((timeMeasure t).prod W_T) =
        eLpNorm (fun p : ℝ≥0 × Ω₀ ↦ simpleHolding (τ q) (n q) (a q) p.1 p.2 - H₀ p.1 p.2) 2
          ((timeMeasure t).prod P₀) := by
      have hmp_prod : MeasurePreserving (Prod.map id π₀) ((timeMeasure t).prod P₀)
          ((timeMeasure t).prod W_T) := (MeasurePreserving.id (timeMeasure t)).prod hMP₀
      rw [← eLpNorm_comp_measurePreserving (hdiff_meas q).aestronglyMeasurable hmp_prod]
      refine eLpNorm_congr_ae ?_
      have hae_α : ∀ᵐ ω₀ ∂P₀, ∀ j < n q, a' q j ω₀ = α q j (π₀ ω₀) :=
        ae_all_iff.mpr fun j ↦ by
          by_cases hj : j < n q
          · exact (hα_ae q j hj).mono fun ω₀ hω₀ _ ↦ hω₀
          · exact .of_forall fun _ h ↦ absurd h hj
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure t),
        Measure.quasiMeasurePreserving_snd.ae hae_α] with ⟨s, ω₀⟩ hs hω₀
      have hsIocT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht⟩
      change simpleHolding (τ' q) (n q) (α q) s (π₀ ω₀) - H₀ s ω₀ =
        simpleHolding (τ q) (n q) (a q) s ω₀ - H₀ s ω₀
      congr 1
      have h1 : simpleHolding (τ' q) (n q) (α q) s (π₀ ω₀) =
          simpleHolding (τ' q) (n q) (a' q) s ω₀ := by
        simp only [simpleHolding_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hω₀ j (Finset.mem_range.mp hj)]
      have h2 : simpleHolding (τ' q) (n q) (a' q) s ω₀ =
          simpleHolding (τ' q) (n q) (a q) s ω₀ := by
        simp only [simpleHolding_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hmem : s ∈ Set.Ioc (τ' q j) (τ' q (j + 1))
        · have hltT : τ' q j < T := lt_of_lt_of_le hmem.1 (hmem.2.trans (hτ'_le q (j + 1)))
          have hleT : τ q j ≤ T := by
            by_contra hgt; push Not at hgt
            have : τ' q j = T := min_eq_right hgt.le
            exact hltT.ne this
          simp [hmem, a', hleT]
        · simp [hmem]
      rw [h1, h2, simpleHolding_min_horizon]
      simp [hsIocT]
    simpa only [h_eq] using herr t
  -- Pullback helper for simple-holding L² convergence on any space with path law W_T
  have hhold_pull {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {φ : Ω → E_m} (hMP : MeasurePreserving φ P W_T) :
      Tendsto (fun q ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ' q) (n q) (fun j ↦ α q j ∘ φ) p.1 p.2 - h_can p.1 (φ p.2)) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have heq (q : ℕ) : eLpNorm
        (fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ' q) (n q) (fun j ↦ α q j ∘ φ) p.1 p.2 - h_can p.1 (φ p.2)) 2
        ((timeMeasure t).prod P) =
        eLpNorm (fun p : ℝ≥0 × E_m ↦ g_hold q p.1 p.2 - h_can p.1 p.2) 2
          ((timeMeasure t).prod W_T) := by
      have hcomp :
          (fun p : ℝ≥0 × Ω ↦
            simpleHolding (τ' q) (n q) (fun j ↦ α q j ∘ φ) p.1 p.2 - h_can p.1 (φ p.2)) =
          (fun p : ℝ≥0 × E_m ↦ g_hold q p.1 p.2 - h_can p.1 p.2) ∘ Prod.map id φ := by
        ext ⟨s, ω⟩; simp [g_hold, simpleHolding_def]
      rw [hcomp]
      exact eLpNorm_comp_measurePreserving (hdiff_meas q).aestronglyMeasurable
        ((MeasurePreserving.id (timeMeasure t)).prod hMP)
    simpa only [heq] using hhold_tendsto_W
  -- Extract Borel map J : E_m → ℝ for the Itô integral on Ω₀ at time t
  let I₀ : ℝ≥0 → Ω₀ → ℝ := (hB₀.coord_isFilteredPreBrownianReal k).itoIntegral H₀
  have hI₀_meas : Measurable[ℱ₀ T] (I₀ t) :=
    (((hB₀.coord_isFilteredPreBrownianReal k).isStronglyPredictable_itoIntegral (hB₀_cont k)
      hH₀).stronglyAdapted t).measurable.mono (ℱ₀.mono ht) le_rfl
  obtain ⟨J, hJ_meas, hI₀_ae⟩ := exists_factor_completedWiener_horizon.{u} hI₀_meas
  have hJ_memLp_W : MemLp J 2 W_T :=
    (memLp_map_measure_iff hJ_meas.aestronglyMeasurable hm_π₀.aemeasurable).mpr
      (((hB₀.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB₀_cont k) hH₀ t).ae_eq hI₀_ae)
  -- Show g_gain q → J in L²(W_T)
  have hgain_tendsto_W : Tendsto (fun q ↦ eLpNorm (g_gain q - J) 2 W_T) atTop (𝓝 0) := by
    have hα₀_sm (q j : ℕ) (_ : j < n q) : StronglyMeasurable[ℱ₀ (τ' q j)] (α q j ∘ π₀) :=
      ((hα_can q j).comp (measurable_continuousPathOnIcc_canonicalFiltration hℱ₀ T (τ' q j)
        hB₀.2.2.1 hB₀_cont)).stronglyMeasurable
    have hα₀_lp (q j : ℕ) (_ : j < n q) : MemLp (α q j ∘ π₀) 2 P₀ :=
      MemLp.of_bound ((hα_borel q j).comp hm_π₀).aestronglyMeasurable (max (C q) 0)
        (.of_forall fun ω₀ ↦ hα_bdd q j (π₀ ω₀))
    have hito_tend := ((hB₀.coord_isFilteredPreBrownianReal k).isBrownianItoIntegral_itoIntegral
      (hB₀_cont k) hH₀).tendsto_simpleGains t n τ' (fun q j ↦ α q j ∘ π₀)
      hτ'_mono hα₀_sm hα₀_lp (hhold_pull hMP₀)
    have heq_gain (q : ℕ) : eLpNorm (g_gain q - J) 2 W_T =
        eLpNorm (simpleGains (τ' q) (n q) (fun j ↦ α q j ∘ π₀) (B₀ k) t - I₀ t) 2 P₀ := by
      rw [← eLpNorm_comp_measurePreserving ((hg_gain_meas q).sub hJ_meas).aestronglyMeasurable hMP₀]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hI₀_ae] with ω₀ hω₀
      have hω₀' : I₀ t ω₀ = J (π₀ ω₀) := hω₀
      change g_gain q (π₀ ω₀) - J (π₀ ω₀) =
        simpleGains (τ' q) (n q) (fun j ↦ α q j ∘ π₀) (B₀ k) t ω₀ - I₀ t ω₀
      rw [← hω₀']; congr 1; simp only [g_gain, simpleGains_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hW_eq (s : ℝ≥0) (hsT : s ≤ T) : W_can s (π₀ ω₀) = B₀ k s ω₀ := by
        simp only [W_can, π₀]
        rw [continuousPathOnIcc_apply_of_continuous T
          (fun k' ↦ continuous_completedWienerCoord.{u} m k' ω₀)]
        simp [B₀, min_eq_left hsT]
      rw [hW_eq _ (min_le_right _ _ |>.trans ht), hW_eq _ (min_le_right _ _ |>.trans ht)]; rfl
    simpa only [heq_gain] using hito_tend
  -- Transfer to any filtered probability space (Ω, ℱ, P, B)
  refine ⟨J, hJ_meas, ?_⟩
  intro Ω mΩ ℱ P B hℱ hB hB_cont hX_ad
  have hProb : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let φ : Ω → E_m := continuousPathOnIcc T B
  have hm_φ : Measurable φ := measurable_continuousPathOnIcc hℱ T hB.2.2.1 hB_cont
  have hMP : MeasurePreserving φ P W_T :=
    ⟨hm_φ, map_continuousPathOnIcc_eq_completedWiener.{u, u} T hℱ hB hB_cont⟩
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ h_can s (φ ω)
  have hH_eq : H = fun (s : ℝ≥0) ω ↦
      if (s : WithTop ℝ≥0) ≤
          exitBallTime (fun s' ω' ↦ clampedEval (Γ (continuousPathOnIcc T B ω')) s') r ω
      then (if s ≤ T then σ s (clampedEval (Γ (continuousPathOnIcc T B ω)) s) i k else 0)
      else 0 := by
    ext s ω; simp only [H, h_can, X_can, φ]
    rw [exitBallTime_comp (fun s' w ↦ clampedEval (Γ w) s') (continuousPathOnIcc T B) r ω]
  have hH : BrownianIntegrable ℱ P H := by
    rw [hH_eq]
    exact brownianIntegrable_sigma_exitBall hreg hball hX_ad (fun ω ↦ hX_can_cont (φ ω)) hr i k
  have hα_sm (q j : ℕ) (_ : j < n q) : StronglyMeasurable[ℱ (τ' q j)] (α q j ∘ φ) :=
    ((hα_can q j).comp (measurable_continuousPathOnIcc_canonicalFiltration hℱ T (τ' q j)
      hB.2.2.1 hB_cont)).stronglyMeasurable
  have hα_lp (q j : ℕ) (_ : j < n q) : MemLp (α q j ∘ φ) 2 P :=
    MemLp.of_bound ((hα_borel q j).comp hm_φ).aestronglyMeasurable (max (C q) 0)
      (.of_forall fun ω ↦ hα_bdd q j (φ ω))
  have hito_tend := ((hB.coord_isFilteredPreBrownianReal k).isBrownianItoIntegral_itoIntegral
    (hB_cont k) hH).tendsto_simpleGains t n τ' (fun q j ↦ α q j ∘ φ) hτ'_mono hα_sm hα_lp
    (hhold_pull hMP)
  have hJ_tend : Tendsto (fun q ↦ eLpNorm
      (simpleGains (τ' q) (n q) (fun j ↦ α q j ∘ φ) (B k) t - J ∘ φ) 2 P) atTop (𝓝 0) := by
    have heq (q : ℕ) : eLpNorm
        (simpleGains (τ' q) (n q) (fun j ↦ α q j ∘ φ) (B k) t - J ∘ φ) 2 P =
        eLpNorm (g_gain q - J) 2 W_T := by
      rw [← eLpNorm_comp_measurePreserving ((hg_gain_meas q).sub hJ_meas).aestronglyMeasurable hMP]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hB_cont] with ω hω
      change simpleGains (τ' q) (n q) (fun j ↦ α q j ∘ φ) (B k) t ω - J (φ ω) =
        g_gain q (φ ω) - J (φ ω)
      congr 1; simp only [g_gain, simpleGains_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hW_eq (s : ℝ≥0) (hsT : s ≤ T) : W_can s (φ ω) = B k s ω := by
        simp only [W_can,
          φ]; rw [continuousPathOnIcc_apply_of_continuous T hω]; simp [min_eq_left hsT]
      rw [hW_eq _ (min_le_right _ _ |>.trans ht), hW_eq _ (min_le_right _ _ |>.trans ht)]; rfl
    simpa only [heq] using hgain_tendsto_W
  have hres := ae_eq_of_tendsto_eLpNorm_two
    (fun q ↦ (hB.coord_isFilteredPreBrownianReal k).memLp_simpleGains (hτ'_mono q) (hα_sm q)
      (hα_lp q) t)
    ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k) hH t)
    (hJ_memLp_W.comp_measurePreserving hMP) hito_tend hJ_tend
  rw [← hH_eq]; exact hres

end CanonicalItoRepresentation

/-! ### Section 4: Drift Integral Continuity and Dense Rational Extension -/

section DenseExtension

private noncomputable def clampedRat (T : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  min (Real.toNNReal q) T

private lemma clampedRat_le (T : ℝ≥0) (q : ℚ) : clampedRat T q ≤ T :=
  min_le_right _ _

private lemma continuousOn_setIntegral_Icc_nnvolume {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Icc 0 T) nnvolume) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Icc 0 t, g s ∂nnvolume) (Set.Icc 0 T) := by
  let f : ℝ → ℝ := fun r ↦ g (Real.toNNReal r)
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hf_int : IntegrableOn f (Set.uIcc (0 : ℝ) (T : ℝ)) volume := by
    rw [Set.uIcc_of_le (NNReal.coe_nonneg T), IntegrableOn]
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (0 : ℝ) (T : ℝ) = Set.Icc 0 T := by
      ext s; simp
    have hinter : Set.Icc (0 : ℝ) (T : ℝ) ∩ Set.Ici 0 = Set.Icc (0 : ℝ) (T : ℝ) :=
      Set.inter_eq_left.mpr fun _ hr ↦ hr.1
    have hmap_eq : volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)) =
        Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Icc 0 T)) := by
      rw [← hpre, ← Measure.restrict_map hemb.measurable measurableSet_Icc, map_coe_nnvolume,
        Measure.restrict_restrict measurableSet_Icc, hinter]
    rw [hmap_eq, hemb.integrable_map_iff]
    have hcomp : f ∘ ((↑) : ℝ≥0 → ℝ) = g := by ext s; simp [f]
    rw [hcomp]
    exact hg
  have hcont_real : ContinuousOn (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, f r) (Set.Icc 0 (T : ℝ)) := by
    simpa only [Set.uIcc_of_le (NNReal.coe_nonneg T)] using
      intervalIntegral.continuousOn_primitive_interval hf_int
  have hcont_nn : ContinuousOn (fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(t : ℝ), f r) (Set.Icc 0 T) :=
    hcont_real.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨NNReal.coe_nonneg t, ht.2⟩
  refine hcont_nn.congr fun t _ ↦ ?_
  dsimp only
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (0 : ℝ) (t : ℝ) = Set.Icc 0 t := by
    ext s; simp
  have hinter : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Icc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hr ↦ hr.1
  have hmap_int := hemb.setIntegral_map (μ := nnvolume) f (Set.Icc (0 : ℝ) (t : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc, hinter, hpre] at hmap_int
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), restrict_Ioc_eq_restrict_Icc, hmap_int]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  simp [f]

private lemma eq_on_Icc_of_eq_clampedRat {T : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (heq : ∀ q : ℚ, f (clampedRat T q) = g (clampedRat T q)) :
    ∀ t ≤ T, f t = g t := by
  intro t ht
  have hex (n : ℕ) : ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (by linarith [div_pos zero_lt_one (show (0 : ℝ) < (n : ℝ) + 1 by positivity)])
  choose q hq_gt hq_lt using hex
  have hq_tend_real : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hq_tend : Tendsto (fun n : ℕ ↦ clampedRat T (q n)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.toNNReal (q n)) atTop (𝓝 t) := by
      simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (t : ℝ)).comp hq_tend_real
    have h2 : Tendsto (fun n : ℕ ↦ min (Real.toNNReal (q n)) T) atTop (𝓝 (min t T)) :=
      h1.min tendsto_const_nhds
    simpa only [clampedRat, min_eq_left ht] using h2
  have hq_nhdsWithin : Tendsto (fun n : ℕ ↦ clampedRat T (q n)) atTop (𝓝[Set.Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
      (.of_forall fun n ↦ ⟨zero_le, clampedRat_le T (q n)⟩)
  have hf_t := (hf t ⟨zero_le, ht⟩).tendsto.comp hq_nhdsWithin
  have hg_t := (hg t ⟨zero_le, ht⟩).tendsto.comp hq_nhdsWithin
  refine tendsto_nhds_unique hf_t ?_
  simpa only [Function.comp_def, heq] using hg_t

end DenseExtension

/-! ### Section 5: Yamada–Watanabe Universal Measurable Strong Solution Map -/

/-- **Yamada–Watanabe Universal Measurable Strong Solution Map** (T. Yamada and S. Watanabe,
*On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11
(1971), 155–167, Theorem 1 and Corollary 3; N. Ikeda and S. Watanabe, *Stochastic Differential
Equations and Diffusion Processes*, 2nd ed., North-Holland, Amsterdam, 1989, Chapter IV,
Theorem 1.1): whenever a Carathéodory SDE on $[0, T]$ with locally integrable ball suprema enjoys
strong existence and pathwise uniqueness on every filtered Brownian probability space satisfying
the usual conditions, there exists a Borel measurable solution map
$\Gamma : C([0, T], \mathbb{R}^m) \to C([0, T], \mathbb{R}^d)$ such that on every such space, any
strong solution satisfies $X|_{[0, T]} = \Gamma(B|_{[0, T]})$ almost surely. -/
theorem exists_strongSolutionMap_of_strongExistence_pathwiseUniqueness.{u}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hexists : ∀ {Ω₀ : Type u} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
      {P₀ : Measure Ω₀} {B₀ : Fin m → ℝ≥0 → Ω₀ → ℝ}
      (_ : SatisfiesUsualConditions ℱ₀ P₀)
      (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
      (_ : ∀ k : Fin m, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ B₀ k t ω)),
      ∃ X₀ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d),
        IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₀)
    (hunique : ∀ {Ω₀ : Type u} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
      {P₀ : Measure Ω₀} {B₀ : Fin m → ℝ≥0 → Ω₀ → ℝ}
      (_ : SatisfiesUsualConditions ℱ₀ P₀)
      (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
      (_ : ∀ k : Fin m, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ B₀ k t ω))
      {X₁ X₂ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₁ →
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₂ →
      ∀ᵐ ω ∂P₀, ∀ t ≤ T, X₁ t ω = X₂ t ω) :
    ∃ Γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) →
        C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)),
      Measurable Γ ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (_ : SatisfiesUsualConditions ℱ P)
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
        (hX : IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X),
        ∀ᵐ ω ∂P,
          (⟨fun t ↦ X t.1 ω, (hX.continuous_paths ω).comp continuous_subtype_val⟩ :
              C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d))) =
            Γ (continuousPathOnIcc T B ω) := by
  let E_m := C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))
  let E_d := C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d))
  let Ω₀ := CompletedWienerSpace.{u} m
  let _ : MeasurableSpace Ω₀ := completedWienerMeasurableSpace.{u} m
  let ℱ₀ := completedWienerFiltration.{u} m
  let P₀ := completedWienerMeasure.{u} m
  let B₀ := completedWienerCoord.{u} m
  let π₀ : Ω₀ → E_m := continuousPathOnIcc T B₀
  have hProb₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_completedWienerMeasure.{u} m
  have hℱ₀ : SatisfiesUsualConditions ℱ₀ P₀ :=
    satisfiesUsualConditions_completedWienerFiltration.{u} m
  have hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀ :=
    isFilteredIndepPreBrownian_completedWiener.{u} m
  have hB₀_cont : ∀ k : Fin m, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀) :=
    fun k ↦ .of_forall (continuous_completedWienerCoord.{u} m k)
  -- Step 1: Obtain strong solution X₀ on canonical completed Wiener space
  obtain ⟨X₀, hX₀⟩ := hexists hℱ₀ hB₀ hB₀_cont
  -- Step 2: Factor Y₀ = X₀|_{[0, T]} into Borel measurable Γ : E_m → E_d
  let Y₀ : Ω₀ → E_d := fun ω₀ ↦
    ⟨fun t ↦ X₀ t.1 ω₀, (hX₀.continuous_paths ω₀).comp continuous_subtype_val⟩
  have hY₀_meas : Measurable[ℱ₀ T] Y₀ := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, measurable_iff_comap_le]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
    intro s
    rw [← measurable_iff_comap_le]
    exact (hX₀.adapted s.1).mono (ℱ₀.mono s.2.2) le_rfl
  obtain ⟨Γ, hΓ_meas, hY₀_ae⟩ := exists_factor_completedWiener_horizon.{u} hY₀_meas
  let X_can : ℝ≥0 → E_m → EuclideanSpace ℝ (Fin d) := fun s w ↦ clampedEval (Γ w) s
  have hX_can_cont : ∀ w : E_m, Continuous (fun s ↦ X_can s w) :=
    fun w ↦ continuous_clampedEval_left (Γ w)
  have hX_can_meas_unc : Measurable (Function.uncurry X_can) :=
    continuous_clampedEval_uncurry.measurable.comp
      (measurable_fst.prodMk (hΓ_meas.comp measurable_snd))
  -- Adaptedness of Xtil on any space via adapted Borel versions γ_t
  have hγ_exists (t : ℝ≥0) (ht : t ≤ T) : ∃ γ : E_m → EuclideanSpace ℝ (Fin d),
      @Measurable E_m (EuclideanSpace ℝ (Fin d)) (canonicalPathFiltration m T t) inferInstance γ ∧
      X₀ t =ᵐ[P₀] γ ∘ π₀ :=
    exists_factor_completedWiener_of_le.{u} ht (hX₀.adapted t)
  have hXtil_adapted : ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {P : Measure Ω} {B : Fin m → ℝ≥0 → Ω → ℝ}
      (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)),
      Adapted ℱ (fun s ω ↦ X_can s (continuousPathOnIcc T B ω)) := by
    intro Ω mΩ ℱ P B hℱ hB hB_cont t
    obtain ⟨γ, hγ_can, hγ_ae⟩ := hγ_exists (min t T) (min_le_right t T)
    have hγ_borel : Measurable γ := hγ_can.mono (canonicalPathFiltration_le m T (min t T)) le_rfl
    have hX_can_t_meas : Measurable (fun w : E_m ↦ X_can t w) :=
      hX_can_meas_unc.comp (measurable_const.prodMk measurable_id)
    have hQ_meas : MeasurableSet {w : E_m | X_can t w = γ w} :=
      measurableSet_eq_fun hX_can_t_meas hγ_borel
    have hQ₀ : ∀ᵐ ω₀ ∂P₀, X_can t (π₀ ω₀) = γ (π₀ ω₀) := by
      filter_upwards [hY₀_ae, hγ_ae] with ω₀ hY hγ
      have h1 : Y₀ ω₀ ⟨min t T, ⟨zero_le, min_le_right t T⟩⟩ =
          Γ (π₀ ω₀) ⟨min t T, ⟨zero_le, min_le_right t T⟩⟩ :=
        congrArg (fun f : E_d ↦ f ⟨min t T, ⟨zero_le, min_le_right t T⟩⟩) hY
      exact h1.symm.trans hγ
    have hQ := ae_of_ae_completedWiener_map.{u, u} hℱ hB hB_cont hQ_meas hQ₀
    have hγ_comp : Measurable[ℱ t] (γ ∘ continuousPathOnIcc T B) :=
      (hγ_can.comp (measurable_continuousPathOnIcc_canonicalFiltration hℱ T (min t T)
        hB.2.2.1 hB_cont)).mono (ℱ.mono (min_le_left t T)) le_rfl
    exact measurable_of_ae_eq_usualConditions hℱ hγ_comp hQ
  have hXtil₀_ad : Adapted ℱ₀ (fun s ω₀ ↦ X_can s (π₀ ω₀)) := hXtil_adapted hℱ₀ hB₀ hB₀_cont
  -- Step 3: Canonical Borel representations J R i k q of ball-stopped Itô integrals
  have hJ_exists (R : ℕ) (i : Fin d) (k : Fin m) (q : ℚ) :=
    exists_borel_itoIntegral_representation.{u} hreg hball hΓ_meas hXtil₀_ad
      (show (0 : ℝ) < (R : ℝ) + 1 by positivity) i k (clampedRat_le T q)
  choose J hJ_meas hJ_rep using hJ_exists
  -- Step 4: Verify the Borel SDE predicate holds P₀-a.e. on Ω₀
  let driftInt (q : ℚ) (i : Fin d) (w : E_m) : ℝ :=
    ∫ s in Set.Icc 0 (clampedRat T q), b s (X_can s w) i ∂nnvolume
  have hdrift_meas (q : ℚ) (i : Fin d) : Measurable (driftInt q i) := by
    have hunc : StronglyMeasurable
        (Function.uncurry fun (s : ℝ≥0) (w : E_m) ↦ b s (X_can s w) i) :=
      (((EuclideanSpace.proj i).continuous.measurable.comp hreg.measurable_b).comp
        (measurable_fst.prodMk hX_can_meas_unc)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_left
      (μ := nnvolume.restrict (Set.Icc 0 (clampedRat T q))) hunc).measurable
  let sdePred (R : ℕ) (q : ℚ) (i : Fin d) (w : E_m) : Prop :=
    (T : WithTop ℝ≥0) < exitBallTime X_can ((R : ℝ) + 1) w →
      X_can (clampedRat T q) w i = x₀ i + driftInt q i w + ∑ k : Fin m, J R i k q w
  have hsdePred_meas (R : ℕ) (q : ℚ) (i : Fin d) : MeasurableSet {w : E_m | sdePred R q i w} := by
    have hτ_meas : Measurable (exitBallTime X_can ((R : ℝ) + 1)) :=
      measurable_exitBallTime
        (fun s ↦ hX_can_meas_unc.comp (measurable_const.prodMk measurable_id)) hX_can_cont _
    have hA : MeasurableSet {w : E_m | (T : WithTop ℝ≥0) < exitBallTime X_can ((R : ℝ) + 1) w} :=
      measurableSet_lt measurable_const hτ_meas
    have hLHS : Measurable (fun w : E_m ↦ X_can (clampedRat T q) w i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp
        (hX_can_meas_unc.comp (measurable_const.prodMk measurable_id))
    have hRHS : Measurable (fun w : E_m ↦ x₀ i + driftInt q i w + ∑ k : Fin m, J R i k q w) :=
      (measurable_const.add (hdrift_meas q i)).add
        (Finset.measurable_sum _ fun k _ ↦ hJ_meas R i k q)
    have hB : MeasurableSet {w : E_m |
        X_can (clampedRat T q) w i = x₀ i + driftInt q i w + ∑ k : Fin m, J R i k q w} :=
      measurableSet_eq_fun hLHS hRHS
    have heq : {w : E_m | sdePred R q i w} =
        {w : E_m | (T : WithTop ℝ≥0) < exitBallTime X_can ((R : ℝ) + 1) w}ᶜ ∪
        {w : E_m |
          X_can (clampedRat T q) w i = x₀ i + driftInt q i w + ∑ k : Fin m, J R i k q w} := by
      ext w; simp [sdePred, imp_iff_not_or]
    rw [heq]
    exact hA.compl.union hB
  let Xtil₀ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun s ω₀ ↦ X_can s (π₀ ω₀)
  have hX₀_eq_Xtil₀ : ∀ᵐ ω₀ ∂P₀, ∀ s ≤ T, X₀ s ω₀ = Xtil₀ s ω₀ := by
    filter_upwards [hY₀_ae] with ω₀ hω₀ s hs
    have h1 : X₀ s ω₀ = Γ (π₀ ω₀) ⟨s, ⟨zero_le, hs⟩⟩ :=
      congrArg (fun f : E_d ↦ f ⟨s, ⟨zero_le, hs⟩⟩) hω₀
    simpa [Xtil₀, X_can, clampedEval, min_eq_left hs] using h1
  have hloc_congr₀ (i : Fin d) (k : Fin m) :
      (hB₀.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω₀ ↦ if s ≤ T then σ s (X₀ s ω₀) i k else 0) ≡ᵐ[P₀]
        (hB₀.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω₀ ↦ if s ≤ T then σ s (Xtil₀ s ω₀) i k else 0) :=
    (hB₀.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hB₀_cont k)
      (hX₀.locallyBrownianIntegrable_sigma i k)
      (isStronglyPredictable_sigma_stopped hreg hXtil₀_ad (fun ω₀ ↦ hX_can_cont (π₀ ω₀)) i k)
      fun U ↦ hX₀_eq_Xtil₀.mono fun ω₀ hω₀ ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T
        · simp [hs, hω₀ s hs]
        · simp [hs]
  have hstop_eq₀ (R : ℕ) (i : Fin d) (k : Fin m) :
      stoppedProcess ((hB₀.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω₀ ↦ if s ≤ T then σ s (Xtil₀ s ω₀) i k else 0))
          (exitBallTime Xtil₀ ((R : ℝ) + 1)) ≡ᵐ[P₀]
        (hB₀.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω₀ ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime Xtil₀ ((R : ℝ) + 1) ω₀ then
            (if s ≤ T then σ s (Xtil₀ s ω₀) i k else 0) else 0) :=
    (hB₀.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hB₀_cont k)
      (locallyBrownianIntegrable_sigma_stopped hreg hball hXtil₀_ad
        (fun ω₀ ↦ hX_can_cont (π₀ ω₀)) i k)
      (isStoppingTime_exitBallTime hXtil₀_ad (fun ω₀ ↦ hX_can_cont (π₀ ω₀)) _)
      (brownianIntegrable_sigma_exitBall hreg hball hXtil₀_ad
        (fun ω₀ ↦ hX_can_cont (π₀ ω₀)) (by positivity) i k)
  have hsdePred_ae₀ (R : ℕ) (q : ℚ) (i : Fin d) :
      ∀ᵐ ω₀ ∂P₀, sdePred R q i (π₀ ω₀) := by
    filter_upwards [hX₀.ae_eq, hX₀_eq_Xtil₀,
      ae_all_iff.mpr fun k ↦ hloc_congr₀ i k,
      ae_all_iff.mpr fun k ↦ hstop_eq₀ R i k,
      ae_all_iff.mpr fun k ↦ hJ_rep R i k q hℱ₀ hB₀ hB₀_cont hXtil₀_ad]
      with ω₀ hX₀eq hXX hcongr hstop hJ hlt
    have htT : clampedRat T q ≤ T := clampedRat_le T q
    have hmain := hX₀eq (clampedRat T q) htT i
    rw [hXX (clampedRat T q) htT] at hmain
    have hdrift_eq : (∫ s in Set.Icc 0 (clampedRat T q), b s (X₀ s ω₀) i ∂nnvolume) =
        driftInt q i (π₀ ω₀) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hXX s (hs.2.trans htT)]
    rw [hdrift_eq] at hmain
    have hsum_eq :
        (∑ k : Fin m, (hB₀.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X₀ s ω') i k else 0) (clampedRat T q) ω₀) =
        ∑ k : Fin m, J R i k q (π₀ ω₀) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcongr k (clampedRat T q)]
      have hlt' : (T : WithTop ℝ≥0) < exitBallTime Xtil₀ ((R : ℝ) + 1) ω₀ := by
        simpa only [Xtil₀, exitBallTime_comp] using hlt
      have hle : (clampedRat T q : WithTop ℝ≥0) ≤ exitBallTime Xtil₀ ((R : ℝ) + 1) ω₀ :=
        (WithTop.coe_le_coe.mpr htT).trans hlt'.le
      have hst := hstop k (clampedRat T q)
      rw [stoppedProcess_eq_of_le hle] at hst
      exact hst.trans (hJ k)
    rw [hsum_eq] at hmain
    exact hmain
  -- Step 5: Pull back to any (Ω, mΩ, ℱ, P, B) and apply pathwise uniqueness
  refine ⟨Γ, hΓ_meas, ?_⟩
  intro Ω mΩ ℱ P B hℱ hB hB_cont X hX
  have hProb : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let φ : Ω → E_m := continuousPathOnIcc T B
  let Xtil : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ X_can s (φ ω)
  have hXtil_ad : Adapted ℱ Xtil := hXtil_adapted hℱ hB hB_cont
  have hXtil_cont : ∀ ω : Ω, Continuous (fun s ↦ Xtil s ω) := fun ω ↦ hX_can_cont (φ ω)
  have hXtil_lbi (i : Fin d) (k : Fin m) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (Xtil s ω) i k else 0) :=
    locallyBrownianIntegrable_sigma_stopped hreg hball hXtil_ad hXtil_cont i k
  have hstop_eq (R : ℕ) (i : Fin d) (k : Fin m) :
      stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω ↦ if s ≤ T then σ s (Xtil s ω) i k else 0))
          (exitBallTime Xtil ((R : ℝ) + 1)) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ exitBallTime Xtil ((R : ℝ) + 1) ω then
            (if s ≤ T then σ s (Xtil s ω) i k else 0) else 0) :=
    (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hB_cont k) (hXtil_lbi i k) (isStoppingTime_exitBallTime hXtil_ad hXtil_cont _)
      (brownianIntegrable_sigma_exitBall hreg hball hXtil_ad hXtil_cont (by positivity) i k)
  have hsdePred_ae (R : ℕ) (q : ℚ) (i : Fin d) : ∀ᵐ ω ∂P, sdePred R q i (φ ω) :=
    ae_of_ae_completedWiener_map.{u, u} hℱ hB hB_cont (hsdePred_meas R q i) (hsdePred_ae₀ R q i)
  have hXtil_sde : IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ Xtil := by
    refine ⟨hXtil_ad, hXtil_cont, .of_forall fun ω ↦ integrableOn_drift_of_continuous hreg hball
      (hXtil_cont ω), hXtil_lbi, ?_⟩
    filter_upwards [
      ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦ hsdePred_ae R q i,
      ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hstop_eq R i k,
      ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        ae_all_iff.mpr fun q ↦ hJ_rep R i k q hℱ hB hB_cont hXtil_ad,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).ae_continuous_localItoIntegral (hB_cont k)
          (hXtil_lbi i k)]
      with ω hpred hstop hJ hI_cont t ht i
    -- Choose R strictly larger than max_{s ∈ [0, T]} ‖Xtil s ω‖
    have hK : IsCompact ((fun s ↦ ‖Xtil s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      isCompact_Icc.image_of_continuousOn (hXtil_cont ω).norm.continuousOn
    obtain ⟨M, hM⟩ := hK.bddAbove
    obtain ⟨R, hR⟩ := exists_nat_gt M
    have hlt_exit : (T : WithTop ℝ≥0) < exitBallTime Xtil ((R : ℝ) + 1) ω := by
      by_contra hle; push Not at hle
      obtain ⟨u, huT, hu_ge⟩ := (exitBallTime_le_iff_of_continuous (hXtil_cont ω) T).mp hle
      have hu_le : ‖Xtil u ω‖ ≤ M := hM ⟨u, ⟨zero_le, huT⟩, rfl⟩
      linarith
    have heq_rat (q : ℚ) : Xtil (clampedRat T q) ω i = x₀ i +
        (∫ s in Set.Icc 0 (clampedRat T q), b s (Xtil s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Xtil s ω') i k else 0) (clampedRat T q) ω := by
      have hlt_can : (T : WithTop ℝ≥0) < exitBallTime X_can ((R : ℝ) + 1) (φ ω) := by
        simpa only [Xtil, exitBallTime_comp] using hlt_exit
      have h1 := hpred R q i hlt_can
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : (clampedRat T q : WithTop ℝ≥0) ≤ exitBallTime Xtil ((R : ℝ) + 1) ω :=
        (WithTop.coe_le_coe.mpr (clampedRat_le T q)).trans hlt_exit.le
      have hst := hstop R i k (clampedRat T q)
      rw [stoppedProcess_eq_of_le hle] at hst
      exact (hst.trans (hJ R i k q)).symm
    have hLHS_cont : ContinuousOn (fun s ↦ Xtil s ω i) (Set.Icc 0 T) :=
      ((EuclideanSpace.proj i).continuous.comp (hXtil_cont ω)).continuousOn
    have hdrift_int : IntegrableOn (fun s ↦ b s (Xtil s ω) i) (Set.Icc 0 T) nnvolume :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
        (integrableOn_drift_of_continuous hreg hball (hXtil_cont ω))
    have hRHS_cont : ContinuousOn (fun s ↦ x₀ i +
        (∫ u in Set.Icc 0 s, b u (Xtil u ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun u ω' ↦ if u ≤ T then σ u (Xtil u ω') i k else 0) s ω) (Set.Icc 0 T) :=
      (continuousOn_const.add (continuousOn_setIntegral_Icc_nnvolume hdrift_int)).add
        (continuous_finsetSum _ fun k _ ↦ hI_cont i k).continuousOn
    exact eq_on_Icc_of_eq_clampedRat hLHS_cont hRHS_cont heq_rat t ht
  filter_upwards [hunique hℱ hB hB_cont hX hXtil_sde] with ω hω
  ext s i
  have h1 := hω s.1 s.2.2
  have h2 : Xtil s.1 ω = Γ (φ ω) s := by
    simp [Xtil, X_can, clampedEval, min_eq_left s.2.2]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (h1.trans h2)

end PaperLib.ProbabilityTheory
