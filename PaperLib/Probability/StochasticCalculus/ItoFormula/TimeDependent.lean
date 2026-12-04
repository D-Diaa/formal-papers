module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-!
# Time-Dependent `C²` Itô Formulas and Backward-Heat Martingale Representations

One-dimensional time-dependent `C²` Itô formulas for `(t, X t)` where `X` is a continuous Brownian
semimartingale on a raw filtration `ℱ` (without right-continuity or null-completion hypotheses),
together with backward-heat (caloric) martingale representations, stopped `L²` Itô isometries, and
concrete Brownian-motion witnesses:

1. **Concrete filtered continuous Brownian witness** (`exists_filteredContinuousBrownian`):
   packages a probability space, filtration, and everywhere-continuous `W` starting identically at
   `0` with `IsFilteredPreBrownianReal ℱ W P`.
2. **Time-dependent chain-rule local integrability**:
   `locallyBrownianIntegrable_timeDependent_deriv_comp_mul` and
   `locallyBrownianIntegrable_timeDependent_deriv_comp_mul_on`.
3. **Time-dependent 1D `C²` Itô formulas**:
   global (`ito_formula_timeDependent_contDiff`, `ito_formula_timeDependent_contDiff_predictable`),
   open-domain (`ito_formula_timeDependent_contDiffOn`), and the additive Brownian specialization
   (`ito_formula_spaceTime_add_brownian_of_brownianIntegrable`,
   `ito_formula_spaceTime_add_brownian`).
4. **Backward-heat martingale representation and stopped `L²` isometry**:
   `caloric_itoIntegral_eq_of_brownianIntegrable`, `caloric_itoIntegral_eq`,
   `integral_sq_stopped_caloric_eq_of_brownianIntegrable`, and `integral_sq_stopped_caloric_eq`.
5. **Non-vacuity witnesses**:
   `caloric_quadratic_witness`, `caloric_exponential_witness`, and `caloric_sine_witness`.

## Main declarations

* `ProbabilityTheory.exists_filteredContinuousBrownian`.
* `ProbabilityTheory.locallyBrownianIntegrable_timeDependent_deriv_comp_mul`,
  `ProbabilityTheory.locallyBrownianIntegrable_timeDependent_deriv_comp_mul_on`.
* `ProbabilityTheory.ito_formula_timeDependent_contDiff`,
  `ProbabilityTheory.ito_formula_timeDependent_contDiff_predictable`,
  `ProbabilityTheory.ito_formula_timeDependent_contDiffOn`,
  `ProbabilityTheory.brownianIntegrable_spaceTime_deriv_of_bound`,
  `ProbabilityTheory.ito_formula_spaceTime_add_brownian_of_brownianIntegrable`,
  `ProbabilityTheory.ito_formula_spaceTime_add_brownian`.
* `ProbabilityTheory.caloric_itoIntegral_eq_of_brownianIntegrable`,
  `ProbabilityTheory.caloric_itoIntegral_eq`,
  `ProbabilityTheory.integral_sq_stopped_caloric_eq_of_brownianIntegrable`,
  `ProbabilityTheory.integral_sq_stopped_caloric_eq`.
* `ProbabilityTheory.caloric_quadratic_witness`, `ProbabilityTheory.caloric_exponential_witness`,
  `ProbabilityTheory.caloric_sine_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Concrete filtered continuous Brownian motion witness -/

section FilteredBrownianWitness

/-- **Unconditional existence of a filtered everywhere-continuous Brownian motion.**
There exist a probability space `(Ω, mΩ, P)`, a filtration `ℱ` on `ℝ≥0`, and a process
`W : ℝ≥0 → Ω → ℝ` satisfying `IsFilteredPreBrownianReal ℱ W P` such that `W 0 ω = 0` and
`t ↦ W t ω` is continuous for every `ω : Ω`. -/
theorem exists_filteredContinuousBrownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (∀ ω, W 0 ω = 0) ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) := by
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hmeas, gluedWienerProcess,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas,
    gluedWienerProcess_zero, continuous_gluedWienerProcess⟩

end FilteredBrownianWitness

/-! ### Section 2: Space-time partial-derivative regularity and local integrability -/

section SpaceTimeRegularity

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma contDiffOn_partial_time {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun r ↦ F (r, p.2)) p.1) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma contDiffOn_partial_space {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma isStronglyPredictable_coe_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
  (show StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
    NNReal.continuous_coe

private lemma locallyBrownianIntegrable_spaceTime_continuous_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ g ((s : ℝ), predictableLeftSample X s ω) * σ s ω) := by
  have hpredT := isStronglyPredictable_coe_time (Ω := Ω) ℱ
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g ((s : ℝ), predictableLeftSample X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredT.measurable.prodMk hpredX.measurable)
  exact hσ.mul_continuous_predictable hg_pred (hX_cont.mono fun ω hcX ↦
    (hg.comp (NNReal.continuous_coe.prodMk hcX)).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcX s])

/-- Time-dependent chain-rule local Brownian integrability for `∂_y F(s, X_s)` with
`F ∈ C²(ℝ × ℝ)` on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_timeDependent_deriv_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun y ↦ F ((s : ℝ), y)) (predictableLeftSample X s ω) * σ s ω) :=
  locallyBrownianIntegrable_spaceTime_continuous_mul
    (contDiff_partial2 (n := 1) hF).continuous hX_ad hX_cont hσ

/-- Time-dependent open-domain chain-rule local Brownian integrability for `∂_y F(s, X_s)` on
`Iic T` with `ContDiffOn ℝ 2 F V` (`IsOpen V`) on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_timeDependent_deriv_comp_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, ((t : ℝ), X t ω) ∈ V)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2)
        ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2
  have hg : ContinuousOn g V := (contDiffOn_partial_space (n := 1) hV hF).continuousOn
  have hpredT := isStronglyPredictable_coe_time (Ω := Ω) ℱ
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ V.indicator g ((s : ℝ), predictableLeftSample X s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator g ((p.1 : ℝ), predictableLeftSample X p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hV hg).comp
        (hpredT.measurable.prodMk hpredX.measurable)).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ V.indicator g ((p.1 : ℝ), predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hprod_eq : (fun (s : ℝ≥0) (ω : Ω) ↦ (Iic T).indicator (fun _ ↦
      V.indicator g ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp (NNReal.continuous_coe.prodMk hcX).continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs),
      predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

end SpaceTimeRegularity

/-! ### Section 3: Time-dependent `C²` Itô formulas -/

section TimeDependentIto

private lemma intervalIntegral_eq_nnvolume_Iic {h : ℝ → ℝ} {t : ℝ≥0}
    (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
    (∫ r in (0 : ℝ)..(t : ℝ), h r) = ∫ s in Iic t, h (s : ℝ) ∂nnvolume := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Iic_eq_Ioc]
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]
  have haesm : AEStronglyMeasurable h ((nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ)) :=
    hmap ▸ (hh.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  rw [← integral_map NNReal.continuous_coe.aemeasurable haesm, hmap]

private lemma integrableOn_timeDependent_drift {gt gy gyy b σ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hgt : ContinuousOn gt (Icc 0 t)) (hgy : ContinuousOn gy (Icc 0 t))
    (hgyy : ContinuousOn gyy (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn gt (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gy s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gyy s * (σ s) ^ 2) (Iic t) nnvolume := by
  have hmul {g h : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 t))
      (hh : IntegrableOn h (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hh.norm.const_mul C).mono'
      (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hh.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  refine ⟨?_, hmul hgy hb, ?_⟩
  · exact hgt.integrableOn_Icc.mono_set fun _ (hs : _ ≤ t) ↦ ⟨zero_le, hs⟩
  · simpa only [IntegrableOn, mul_assoc] using
      ((hmul hgyy ((integrableOn_Iic_iff_Ioc t).mpr hσ)) : Integrable _ _).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_ito_timeDep_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma localItoIntegral_predictableLeftSample_spaceTime_congr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    hW.localItoIntegral
      (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ g ((u : ℝ), X u ω'')) s ω' * σ s ω') ≡ᵐ[P]
    hW.localItoIntegral (fun s ω' ↦ g ((s : ℝ), predictableLeftSample X s ω') * σ s ω') :=
  hW.localItoIntegral_congr_indist hc
    (hσ.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ g ((u : ℝ), X u ω))
        fun u ↦ (hg.measurable.comp (measurable_const.prodMk (hX_ad u))).stronglyMeasurable)
      (hX_cont.mono fun _ hcX ↦
        (hg.comp (NNReal.continuous_coe.prodMk hcX)).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous
            (X := fun u ω' ↦ g ((u : ℝ), X u ω'))
            (hg.comp (NNReal.continuous_coe.prodMk hcX)) s).symm))
    (locallyBrownianIntegrable_spaceTime_continuous_mul hg hX_ad hX_cont hσ).isStronglyPredictable
    fun _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ g ((u : ℝ), X u ω'))
        (hg.comp (NNReal.continuous_coe.prodMk hcX)) s,
        predictableLeftSample_eq_of_continuous hcX s]

private lemma ito_formula_timeDependent_contDiff_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + hW.localItoIntegral σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ F ((t : ℝ), X t ω) - F (0, X 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun y ↦ F ((s : ℝ), y)) (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
         deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hσ' := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) hσ
  let Ft : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r ↦ F (r, p.2)) p.1
  let Fy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2
  have hFt1 : ContDiff ℝ ((0 : ℕ) + 1) Ft := contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) Fy := contDiff_partial2 (n := 1) hF
  have hFyy0 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Fy (p.1, y)) p.2) :=
    (contDiff_partial2 hFy1).continuous
  have hS := hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (G := fun s ω ↦ Fy ((s : ℝ), X s ω))
    (fun s ↦ hFy1.continuous.measurable.comp (measurable_const.prodMk (hX_ad s)))
    (hX_cont.mono fun _ hcX ↦ hFy1.continuous.comp (NNReal.continuous_coe.prodMk hcX))
    hX_ad hσ hb hX
  have hG_eq := localItoIntegral_predictableLeftSample_spaceTime_congr hW hc hFy1.continuous
    hX_ad hX_cont hσ
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      F ((t : ℝ), X t ω) - F (0, X 0 ω) =
        hW.localItoIntegral (fun s ω' ↦
          Fy ((s : ℝ), predictableLeftSample X s ω') * σ s ω') t ω +
        ∫ s in Iic t,
          (Ft ((s : ℝ), X s ω) + Fy ((s : ℝ), X s ω) * b s ω +
           (1 / 2) * deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
    let σR (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ hW'.itoIntegral σR s ω)
          (fun s ↦ hW'.itoIntegral σR s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (σR s ω) ^ 2 ∂nnvolume) := by
      simpa only [itoQuadVar_def] using
        hW'.tendstoInMeasure_covariationSum_itoIntegral hc (hτ_bi R)
          (fun m ↦ isGridPartition_min hu (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := hW'.itoIntegral σR) (g := fun s ω ↦ (σR s ω) ^ 2)
      (hW'.ae_continuous_itoIntegral hc (hτ_bi R)) (fun _ _ ↦ sq_nonneg _)
      (hτ_bi R).locallyBrownianIntegrable.ae_integrableOn_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, hσ.ae_integrableOn_sq, hqv, hS_ae,
      hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime R) (hτ_bi R), hG_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hst := hstop r.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, ← hloc_aug r.toNNReal, hst, min_eq_left hr_le,
        integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_spacetime_ito t.coe_nonneg (F := Function.curry F) hF
    change Tendsto (fun k ↦ ∑ i : Fin (2 ^ (φ (ψ k))),
        deriv (fun y ↦ F ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ), y))
          (X (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal ω) *
          (X (uniformNNRealGrid t (φ (ψ k)) i.succ : ℝ).toNNReal ω -
            X (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal ω)) atTop
        (𝓝 (F ((t : ℝ), X (t : ℝ).toNNReal ω) - F (0, X (0 : ℝ).toNNReal ω) -
          (∫ s in (0 : ℝ)..(t : ℝ), deriv (fun r ↦ F (r, X s.toNNReal ω)) s) -
          (1 / 2) * ∫ s in Ioc (0 : ℝ) (t : ℝ),
            deriv (deriv (fun y ↦ F (s, y))) (X s.toNNReal ω)
              ∂(densityStieltjes (fun _ ↦ sq_nonneg _) hgω).measure)) at hpath
    have hFt_eq :
        (∫ r in (0 : ℝ)..(t : ℝ), deriv (fun u ↦ F (u, X r.toNNReal ω)) r) =
          ∫ s in Iic t, Ft ((s : ℝ), X s ω) ∂nnvolume := by
      have hFt_int := intervalIntegral_eq_nnvolume_Iic (t := t)
        (h := fun r ↦ deriv (fun u ↦ F (u, X r.toNNReal ω)) r)
        ((hFt1.continuous.comp
          (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn)
      rw [hFt_int]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        simp only [Ft, Real.toNNReal_coe]
    have hFyy_eq :
        (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv (deriv (fun y ↦ F (r, y))) (X r.toNNReal ω)
          ∂(densityStieltjes (fun _ ↦ sq_nonneg _) hgω).measure) =
          ∫ s in Iic t, deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      rw [setIntegral_densityStieltjes_eq _ hgω t
        (h := fun r ↦ deriv (deriv (fun y ↦ F (r, y))) (X r.toNNReal ω))
        ((hFyy0.comp (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn),
        ← integral_Iic_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      have hσ_eq : σR s ω = σ s ω := by
        dsimp only [σR]; split_ifs with h
        · rfl
        · exact absurd (le_trans (WithTop.coe_le_coe.mpr (show s ≤ t from hs)) htτ.le) h
      simp only [Real.toNNReal_coe, Fy, hσ_eq]
    rw [Real.toNNReal_coe, Real.toNNReal_zero, hFt_eq, hFyy_eq] at hpath
    have hSω' : Tendsto (fun k ↦ ∑ i : Fin (2 ^ (φ (ψ k))),
        deriv (fun y ↦ F ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ), y))
          (X (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω) *
          (X (uniformNNRealGrid t (φ (ψ k)) i.succ) ω -
            X (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω)) atTop
        (𝓝 (hW.localItoIntegral (fun s ω' ↦
          Fy ((s : ℝ), predictableLeftSample X s ω') * σ s ω') t ω +
          ∫ s in Iic t, Fy ((s : ℝ), X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Fy, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
    have hpath' : Tendsto (fun k ↦ ∑ i : Fin (2 ^ (φ (ψ k))),
        deriv (fun y ↦ F ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ), y))
          (X (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω) *
          (X (uniformNNRealGrid t (φ (ψ k)) i.succ) ω -
            X (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω)) atTop
        (𝓝 (F ((t : ℝ), X t ω) - F (0, X 0 ω) -
          ∫ s in Iic t, Ft ((s : ℝ), X s ω) ∂nnvolume -
          (1 / 2) * ∫ s in Iic t, deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω) * (σ s ω) ^ 2
            ∂nnvolume)) := by
      refine hpath.congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [Real.toNNReal_coe]
    have heq := tendsto_nhds_unique hSω' hpath'
    obtain ⟨hI1, hI2, hI3⟩ := integrableOn_timeDependent_drift
      (gt := fun s ↦ Ft ((s : ℝ), X s ω))
      (gy := fun s ↦ Fy ((s : ℝ), X s ω))
      (gyy := fun s ↦ deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω))
      (hFt1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFy1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFyy0.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn hbω (hσsq t)
    have ha1 := integral_add (hI1.add hI2) hI3
    have ha2 := integral_add hI1 hI2
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, show ∫ s in Iic t,
        (1 / 2) * deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume =
        (1 / 2) * ∫ s in Iic t,
          deriv (fun y ↦ Fy ((s : ℝ), y)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume by
        simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Time-dependent 1D `C²(ℝ × ℝ)` Itô formula for continuous Brownian semimartingales on a raw
filtration `ℱ`**: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_timeDependent_contDiff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun y ↦ F ((s : ℝ), y)) (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
         deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hFt1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun r ↦ F (r, p.2)) p.1) :=
    contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) :=
    contDiff_partial2 (n := 1) hF
  have hFyy0 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun y' ↦ F (p.1, y')) y) p.2) :=
    (contDiff_partial2 hFy1).continuous
  have hG_loc := locallyBrownianIntegrable_timeDependent_deriv_comp_mul hF hX_ad hX_cont hσ
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
      deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
      (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
      (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, hσ.ae_integrableOn_sq] with ω hcX hbω hσsq
    obtain ⟨h1, h2, h3⟩ := integrableOn_timeDependent_drift
      (hFt1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFy1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFyy0.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn hbω (hσsq T)
    exact (h1.add h2).add h3
  have hfix (t : ℝ≥0) (ht : t ≤ T) :=
    ito_formula_timeDependent_contDiff_fixed_time hW hc hF t hX_ad hX_cont hσ
      (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ hcX ↦
      ((hF.continuous.comp (NNReal.continuous_coe.prodMk hcX)).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_timeDep_rhs (hW.ae_continuous_localItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_timeDependent_contDiff` where `X` appears
directly inside `hW.localItoIntegral`. -/
theorem ito_formula_timeDependent_contDiff_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ deriv (fun y ↦ F ((s : ℝ), y)) (X s ω') * σ s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
         deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hFy_cont := (contDiff_partial2 (n := 1) hF).continuous
  have hpredT := isStronglyPredictable_coe_time (Ω := Ω) ℱ
  have hFy_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * σ s ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hFy_cont.stronglyMeasurable.comp_measurable
      (hpredT.measurable.prodMk hX_pred.measurable)).mul hσ.isStronglyPredictable
  have hcongr := hW.localItoIntegral_congr_indist hc
    (locallyBrownianIntegrable_timeDependent_deriv_comp_mul hF
      (fun t ↦ (hX_pred.stronglyAdapted t).measurable) hX_cont hσ)
    hFy_pred fun _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcX s]
  filter_upwards [ito_formula_timeDependent_contDiff hW hc hF
      (fun t ↦ (hX_pred.stronglyAdapted t).measurable) hX_cont hσ hb hX, hcongr]
    with ω hito heq t ht
  rw [← heq t]; exact hito t ht

private lemma spaceTime_derivs_eq_of_eqOn_isOpen {W : Set (ℝ × ℝ)} {g F : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (heq : ∀ p ∈ W, g p = F p) {t y : ℝ} (hty : (t, y) ∈ W) :
    deriv (fun r ↦ g (r, y)) t = deriv (fun r ↦ F (r, y)) t ∧
      deriv (fun u ↦ g (t, u)) y = deriv (fun u ↦ F (t, u)) y ∧
      deriv (fun u ↦ deriv (fun u' ↦ g (t, u')) u) y =
        deriv (fun u ↦ deriv (fun u' ↦ F (t, u')) u) y := by
  have h1_ev : (fun r ↦ g (r, y)) =ᶠ[𝓝 t] (fun r ↦ F (r, y)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hty)] with r hr
    exact heq (r, y) hr
  have h2_ev : (fun u ↦ g (t, u)) =ᶠ[𝓝 y] (fun u ↦ F (t, u)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hty)] with u hu
    exact heq (t, u) hu
  exact ⟨h1_ev.deriv_eq, h2_ev.deriv_eq, h2_ev.deriv.deriv_eq⟩

private lemma localItoIntegral_spaceTime_indicator_eq_of_eqOn_open
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {V U : Set (ℝ × ℝ)} (hU_sub : U ⊆ V)
    {dF dg : ℝ × ℝ → ℝ} (hdg_cont : Continuous dg) {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator
      (fun _ ↦ V.indicator dF ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s))
    (hd_eq : ∀ p ∈ U, dg p = dF p) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, ((s : ℝ), X s ω) ∈ U) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator dF ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω =
      hW.localItoIntegral (fun s ω' ↦
        dg ((s : ℝ), predictableLeftSample X s ω') * σ s ω') t ω := by
  have hHg := locallyBrownianIntegrable_spaceTime_continuous_mul hdg_cont hX_ad hX_cont hσ
  filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hsub hzero hmemU
  have h0 : hW.localItoIntegral ((fun (s : ℝ≥0) (ω' : Ω) ↦ (Iic T).indicator (fun _ ↦
      V.indicator dF ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) -
      fun (s : ℝ≥0) (ω' : Ω) ↦ dg ((s : ℝ), predictableLeftSample X s ω') * σ s ω') t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hpU := hmemU s hsT
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        indicator_of_mem hsT, indicator_of_mem (hU_sub hpU), hd_eq _ hpU, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

/-- **Open-domain time-dependent 1D `C²(V)` Itô formula (`ContDiffOn ℝ 2 F V`, `IsOpen V`)** on a
raw filtration `ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_timeDependent_contDiffOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, ((t : ℝ), X t ω) ∈ V)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2)
          ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
         deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hHF := locallyBrownianIntegrable_timeDependent_deriv_comp_mul_on
    hV hF hX_ad hX_cont hX_mem hσ
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hV
    (isCompact_closure_openExhaustion V n) (closure_openExhaustion_subset hV n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F :
      ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ F ((t : ℝ), X t ω) - F (0, X 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hX_mem] with _ hcX hmem
    exact (hF.continuousOn.comp (NNReal.continuous_coe.prodMk hcX).continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ≥0) T) ↦ hmem s hs.2).sub continuousOn_const
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
      deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
      (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
      (Iic T) nnvolume := by
    have hFt1 := contDiffOn_partial_time (n := 1) hV hF
    have hFy1 := contDiffOn_partial_space (n := 1) hV hF
    have hFyy0 := (contDiffOn_partial_space hV hFy1).continuousOn
    filter_upwards [hX_cont, hX_mem, hb, hσ.ae_integrableOn_sq] with ω hcX hmem hbω hσsq
    have hmap : MapsTo (fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) (Icc (0 : ℝ≥0) T) V :=
      fun s hs ↦ hmem s hs.2
    obtain ⟨h1, h2, h3⟩ := integrableOn_timeDependent_drift
      (hFt1.continuousOn.comp (NNReal.continuous_coe.prodMk hcX).continuousOn hmap)
      (hFy1.continuousOn.comp (NNReal.continuous_coe.prodMk hcX).continuousOn hmap)
      (hFyy0.comp (NNReal.continuous_coe.prodMk hcX).continuousOn hmap) hbω (hσsq T)
    exact (h1.add h2).add h3
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ F ((t : ℝ), X t ω) - F (0, X 0 ω)) =ᵐ[P] fun ω ↦
        hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2)
            ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
        ∫ s in Iic t,
          (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
           deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * b s ω +
           (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (X s ω) * (σ s ω) ^ 2)
          ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        ito_formula_timeDependent_contDiff hW hc (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ localItoIntegral_spaceTime_indicator_eq_of_eqOn_open hW hc (hWn_sub n)
        (contDiff_partial2 (n := 1) (hgn_c2 n)).continuous ht hX_ad hX_cont hσ hHF
        (fun p hp ↦ (spaceTime_derivs_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hp).2.1)]
      with ω hcX hmem hgn_ito hloc
    have hK_cpct : IsCompact ((fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) '' Icc (0 : ℝ≥0) T) :=
      isCompact_Icc.image_of_continuousOn (NNReal.continuous_coe.prodMk hcX).continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion V)
      (isOpen_openExhaustion V) fun p ⟨s, hs, hps⟩ ↦
        Set.mem_iUnion.mpr (hps ▸ mem_openExhaustion_eventually hV (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : ((s : ℝ), X s ω) ∈ W_n n := by
      obtain ⟨k, hkS, hpk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion V (Finset.le_sup (f := id) hkS) hpk))
    have h1 := hgn_ito n t ht
    have hmem0 : ((0 : ℝ), X 0 ω) ∈ W_n n := by
      simpa only [NNReal.coe_zero] using hmemW 0 zero_le
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ hmem0, ← hloc n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    obtain ⟨hdt, hdy, hdyy⟩ := spaceTime_derivs_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n)
      (hmemW s (hs.trans ht))
    rw [hdt, hdy, hdyy]
  exact ae_forall_Iic_of_rat_and_T hcont_F
    (ae_continuousOn_ito_timeDep_rhs (hW.ae_continuous_localItoIntegral hc hHF) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le)
    fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

private lemma isStronglyPredictable_spaceTime_deriv_indicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW_ad : Adapted ℱ W) (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (T : ℝ≥0) (x : ℝ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) ((s : ℝ), x + W s ω)
      else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpredT := isStronglyPredictable_coe_time (Ω := Ω) ℱ
  have hpredX : IsStronglyPredictable ℱ (fun s ω ↦ x + W s ω) :=
    (show StronglyAdapted ℱ (fun s ω ↦ x + W s ω) from
      fun t ↦ ((hW_ad t).const_add x).stronglyMeasurable).isStronglyPredictable_of_continuous
      fun ω ↦ continuous_const.add (hcont ω)
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) V :=
    (contDiffOn_partial_space (n := 1) hV hF).continuousOn
  have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      V.indicator (fun q : ℝ × ℝ ↦ deriv (fun y ↦ F (q.1, y)) q.2)
        ((p.1 : ℝ), x + W p.1 p.2)) :=
    ((measurable_indicator_of_isOpen_continuousOn hV hg).comp
      (hpredT.measurable.prodMk hpredX.measurable)).stronglyMeasurable
  have heq : Function.uncurry (fun s ω ↦ if s ≤ T then
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) ((s : ℝ), x + W s ω)
      else 0) =
      (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun y ↦ F (q.1, y)) q.2)
          ((p.1 : ℝ), x + W p.1 p.2)) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
  rw [heq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)

/-- If `ContDiffOn ℝ 2 F V` on an open `V ⊇ [0, T] × ℝ` and `|∂_y F(t, y)| ≤ M` on `[0, T] × ℝ`,
then `H s ω := if s ≤ T then ∂_y F(s, x + W s ω) else 0` belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_spaceTime_deriv_of_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ, |deriv (fun u ↦ F (t, u)) y| ≤ M)
    (x : ℝ) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω) else 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω) else 0
  have hH_eq : H = fun s ω ↦ if s ≤ T then
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) ((s : ℝ), x + W s ω)
      else 0 := by
    ext s ω; by_cases hs : s ≤ T
    · simp only [H, ite_eq_left hs]
      rw [indicator_of_mem (hVT ⟨⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs⟩, trivial⟩)]
    · simp [H, hs]
  have hH_pred : IsStronglyPredictable ℱ H := by
    rw [hH_eq]; exact isStronglyPredictable_spaceTime_deriv_indicator hW.adapted hcont hV hF T x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, T.coe_nonneg⟩ 0)
  refine ⟨hH_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable M
    (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, H]
      by_cases hp : p.1 ≤ T
      · rw [ite_eq_left hp]
        exact hM (p.1 : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hp⟩ (x + W p.1 p.2)
      · rw [ite_eq_right hp, abs_zero]; exact hM0)

/-- **Space-time Itô formula for `x + W_t`** assuming `BrownianIntegrable` of the truncated
spatial derivative `H s ω := if s ≤ T then ∂_y F(s, x + W s ω) else 0`. -/
theorem ito_formula_spaceTime_add_brownian_of_brownianIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) (x : ℝ)
    (hH : BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω) else 0)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), x + W t ω) - F (0, x + W 0 ω) =
      hW.itoIntegral (fun s ω' ↦
        if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω') else 0) t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, x + W s ω)) (s : ℝ) +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (x + W s ω))
        ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + W t ω
  have hX_ad : Adapted ℱ X := fun t ↦ (hW.adapted t).const_add x
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    .of_forall fun ω ↦ continuous_const.add (hcont ω)
  have hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, ((t : ℝ), X t ω) ∈ V :=
    .of_forall fun ω t ht ↦ hVT ⟨⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩, trivial⟩
  have h1_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have h0_int : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Iic T) nnvolume :=
    .of_forall fun _ ↦ integrableOn_zero
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcont
  have hX_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω +
        ∫ _ in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc] with ω h0 h1 t _
    have h1t : hW.localItoIntegral 1 t ω = W t ω := h1 t
    simp only [X, h0, add_zero, integral_zero, add_zero]
    rw [show hW.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = hW.localItoIntegral 1 t ω from rfl,
      h1t]
  have hito := ito_formula_timeDependent_contDiffOn hW hc hV hF hX_ad hX_cont hX_mem h1_loc h0_int
    hX_eq
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω) else 0
  have h_ind_eq : (fun (s : ℝ≥0) (ω' : Ω) ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2)
        ((s : ℝ), predictableLeftSample X s ω') * (1 : ℝ)) s) = H := by
    ext s ω'
    have hcX' : Continuous (fun t ↦ X t ω') := continuous_const.add (hcont ω')
    rw [predictableLeftSample_eq_of_continuous hcX' s]
    by_cases hs : s ≤ T
    · rw [indicator_of_mem (show s ∈ Iic T from hs), mul_one,
        indicator_of_mem (hVT ⟨⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs⟩, trivial⟩)]
      simp [H, hs, X]
    · rw [indicator_of_notMem (show s ∉ Iic T from hs)]
      simp [H, hs]
  have hloc_ito := hW.localItoIntegral_eq_itoIntegral_indist hc hH
  filter_upwards [hito, hloc_ito] with ω hω hli t ht
  have hωt := hω t ht
  rw [h_ind_eq, hli t] at hωt
  refine hωt.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_))
  simp [X]

/-- **Space-time Itô formula for `x + W_t`** under bounded spatial derivative `|∂_y F| ≤ M` on
`[0, T] × ℝ`, expressing the stochastic term directly via `hW.itoIntegral`. -/
theorem ito_formula_spaceTime_add_brownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ, |deriv (fun u ↦ F (t, u)) y| ≤ M)
    (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), x + W t ω) - F (0, x + W 0 ω) =
      hW.itoIntegral (fun s ω' ↦
        if s ≤ T then deriv (fun y ↦ F ((s : ℝ), y)) (x + W s ω') else 0) t ω +
      ∫ s in Iic t,
        (deriv (fun r ↦ F (r, x + W s ω)) (s : ℝ) +
         (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (x + W s ω))
        ∂nnvolume :=
  ito_formula_spaceTime_add_brownian_of_brownianIntegrable hW hcont hV hVT hF x
    (brownianIntegrable_spaceTime_deriv_of_bound hW hcont hV hVT hF hM x)

end TimeDependentIto

/-! ### Section 4: Backward-heat martingale representation and stopped `L²` isometry -/

section CaloricMartingaleAndIsometry

/-- **Backward-heat (caloric) Itô integral representation** under `BrownianIntegrable` of the
truncated spatial derivative. -/
theorem caloric_itoIntegral_eq_of_brownianIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hpde : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0)
    (x : ℝ)
    (hH : BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω) else 0)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), x + W t ω) =
      F (0, x + W 0 ω) +
        hW.itoIntegral (fun s ω' ↦
          if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω') else 0) t ω := by
  filter_upwards [ito_formula_spaceTime_add_brownian_of_brownianIntegrable hW hcont hV hVT hF x hH]
    with ω hω t ht
  have hdrift : ∫ s in Iic t,
      (deriv (fun r ↦ F (r, x + W s ω)) (s : ℝ) +
        (1 / 2) * deriv (fun y ↦ deriv (fun y' ↦ F ((s : ℝ), y')) y) (x + W s ω))
      ∂nnvolume = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic fun s (hs : s ≤ t) ↦
      hpde (s : ℝ) ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr (hs.trans ht)⟩ (x + W s ω),
      integral_zero]
  have hωt := hω t ht
  rw [hdrift, add_zero] at hωt
  linarith

/-- **Backward-heat (caloric) Itô integral representation** under bounded spatial derivative
`|∂_y F| ≤ M` on `[0, T] × ℝ`. -/
theorem caloric_itoIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hpde : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ, |deriv (fun u ↦ F (t, u)) y| ≤ M)
    (x : ℝ) :
    BrownianIntegrable ℱ P
        (fun s ω ↦ if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω) else 0) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), x + W t ω) =
        F (0, x + W 0 ω) +
          hW.itoIntegral (fun s ω' ↦
            if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω') else 0) t ω :=
  let hH := brownianIntegrable_spaceTime_deriv_of_bound hW hcont hV hVT hF hM x
  ⟨hH, caloric_itoIntegral_eq_of_brownianIntegrable hW hcont hV hVT hF hpde x hH⟩

/-- **Stopped `L²` isometry for caloric solutions** under `BrownianIntegrable` of the truncated
spatial derivative: for any `ℱ`-stopping time `σ`,
`E[F(σ ∧ T, x + W_{σ ∧ T})²] = F(0, x)² + E[∫₀^{σ ∧ T} (∂_y F(t, x + W_t))² dt]`. -/
theorem integral_sq_stopped_caloric_eq_of_brownianIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hpde : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0)
    (x : ℝ)
    (hH : BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω) else 0))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    ∫ ω, (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), x + W t ω'))
        (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω) ^ 2 ∂P =
      (F (0, x)) ^ 2 +
        ∫ ω, ∫ t in Set.Iic T,
          (if (t : WithTop ℝ≥0) ≤ σ ω then
            (if t ≤ T then deriv (fun u ↦ F ((t : ℝ), u)) (x + W t ω) else 0) ^ 2
          else 0) ∂nnvolume ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if s ≤ T then deriv (fun u ↦ F ((s : ℝ), u)) (x + W s ω) else 0
  let Hσ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0
  have hHσ : BrownianIntegrable ℱ P Hσ := hH.ite_le hσ
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcont
  have hrep := caloric_itoIntegral_eq_of_brownianIntegrable hW hcont hV hVT hF hpde x hH
  have hstop := hW.stoppedProcess_itoIntegral_indist hc hH hσ
  have hae_val : (fun ω ↦ stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), x + W t ω'))
      (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω) =ᵐ[P]
      fun ω ↦ F (0, x) + hW.itoIntegral Hσ T ω := by
    filter_upwards [hrep, hW.eval_zero_ae_eq_zero, hstop] with ω hω hW0 hst
    cases hmin : min (σ ω) (T : WithTop ℝ≥0) with
    | top => exact False.elim (WithTop.not_top_le_coe T (hmin ▸ min_le_right _ _))
    | coe u =>
      have hu : u ≤ T := WithTop.coe_le_coe.mp (hmin ▸ min_le_right _ _)
      have hsv : stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), x + W t ω'))
          (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω = F ((u : ℝ), x + W u ω) := by
        dsimp only [stoppedValue]; rw [hmin]; rfl
      rw [hsv, hω u hu, hW0, add_zero]
      have hsp : hW.itoIntegral H u ω = hW.itoIntegral Hσ T ω := by
        have h1 : stoppedProcess (hW.itoIntegral H) σ T ω = hW.itoIntegral H u ω := by
          rw [stoppedProcess_eq_stoppedValue_apply]
          dsimp only [stoppedValue]
          rw [min_comm (T : WithTop ℝ≥0) (σ ω), hmin]; rfl
        exact h1.symm.trans (hst T)
      rw [hsp]
  have hae_sq : (fun ω ↦ (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), x + W t ω'))
      (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω) ^ 2) =ᵐ[P]
      fun ω ↦ (F (0, x)) ^ 2 + (2 * F (0, x)) * hW.itoIntegral Hσ T ω +
        (hW.itoIntegral Hσ T ω) ^ 2 :=
    hae_val.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
  have hint_c : Integrable (fun _ : Ω ↦ (F (0, x)) ^ 2) P := integrable_const _
  have hint_I : Integrable (fun ω ↦ (2 * F (0, x)) * hW.itoIntegral Hσ T ω) P :=
    ((hW.memLp_itoIntegral hc hHσ T).integrable one_le_two).const_mul _
  have hint_sq : Integrable (fun ω ↦ (hW.itoIntegral Hσ T ω) ^ 2) P :=
    (hW.memLp_itoIntegral hc hHσ T).integrable_sq
  have hadd1 := integral_add (hint_c.add hint_I) hint_sq
  have hadd2 := integral_add hint_c hint_I
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [integral_congr_ae hae_sq, hadd1, hadd2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hW.integral_itoIntegral_eq_zero hc hHσ T, mul_zero, add_zero,
    hW.integral_sq_itoIntegral hc hHσ T]
  have hint_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (Hσ p.1 p.2) ^ 2) ((timeMeasure T).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def] using
      (hHσ.memLp T).integrable_sq
  rw [integral_prod_symm _ hint_prod]
  refine congrArg (fun r ↦ (F (0, x)) ^ 2 + r) (integral_congr_ae (.of_forall fun ω ↦ ?_))
  dsimp only
  rw [timeMeasure_def, ← nnvolume_def, ← integral_Iic_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  dsimp only [Hσ, H]
  split_ifs <;> simp

/-- **Stopped `L²` isometry for caloric solutions** under bounded spatial derivative
`|∂_y F| ≤ M`. -/
theorem integral_sq_stopped_caloric_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {T : ℝ≥0}
    (hVT : Icc (0 : ℝ) (T : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hpde : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ, |deriv (fun u ↦ F (t, u)) y| ≤ M)
    (x : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    ∫ ω, (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), x + W t ω'))
        (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω) ^ 2 ∂P =
      (F (0, x)) ^ 2 +
        ∫ ω, ∫ t in Set.Iic T,
          (if (t : WithTop ℝ≥0) ≤ σ ω then
            (if t ≤ T then deriv (fun u ↦ F ((t : ℝ), u)) (x + W t ω) else 0) ^ 2
          else 0) ∂nnvolume ∂P :=
  integral_sq_stopped_caloric_eq_of_brownianIntegrable hW hcont hV hVT hF hpde x
    (brownianIntegrable_spaceTime_deriv_of_bound hW hcont hV hVT hF hM x) hσ

end CaloricMartingaleAndIsometry

/-! ### Section 5: Non-vacuity witnesses -/

section Witnesses

/-- **Quadratic backward-heat witness**: on an explicit filtered continuous Brownian motion,
`F(t, y) = y ^ 2 - t` satisfies the backward heat equation, its truncated spatial derivative
`2 * W_t` is Brownian integrable, `W_t ^ 2 - t = ∫₀^t 2 W_s dW_s`, and at horizon `T = 1` the
stopped second moment satisfies `E[(W_1 ^ 2 - 1) ^ 2] = ∫ Ω ∫_{[0, 1]} (2 W_t) ^ 2 dt dP`. -/
theorem caloric_quadratic_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : @IsFilteredPreBrownianReal Ω mΩ ℱ W P),
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      @BrownianIntegrable Ω mΩ ℱ P (fun s ω ↦ if s ≤ (1 : ℝ≥0) then 2 * W s ω else 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), W t ω ^ 2 - (t : ℝ) =
        hW.itoIntegral (fun s ω' ↦ if s ≤ (1 : ℝ≥0) then 2 * W s ω' else 0) t ω) ∧
      ∫ ω, (W 1 ω ^ 2 - 1) ^ 2 ∂P =
        ∫ ω, ∫ t in Set.Iic (1 : ℝ≥0), (2 * W t ω) ^ 2 ∂nnvolume ∂P := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hW0, hcont⟩ := exists_filteredContinuousBrownian
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 - p.1
  have hF : ContDiff ℝ 2 F := (contDiff_snd.pow 2).sub contDiff_fst
  have hpde : ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0 := by
    intro t _ y
    have hdt : deriv (fun r : ℝ ↦ y ^ 2 - r) t = -1 := by simp
    have hdy : (fun u : ℝ ↦ deriv (fun v : ℝ ↦ v ^ 2 - t) u) = fun u ↦ 2 * u := by
      ext u; simp
    have hdyy : deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ v ^ 2 - t) u) y = 2 := by
      rw [hdy]; simp
    dsimp only [F]
    rw [hdt, hdyy]; norm_num
  have hWp : IsStronglyPredictable ℱ W :=
    (show StronglyAdapted ℱ W from
      fun t ↦ (hW.adapted t).stronglyMeasurable).isStronglyPredictable_of_continuous hcont
  have hW_bi : BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ (1 : ℝ≥0) then 2 * W s ω else 0) := by
    have h2W := (hW.brownianIntegrable_self hWp).const_mul 2
    simpa only [WithTop.coe_le_coe] using h2W.ite_le (isStoppingTime_const ℱ (1 : ℝ≥0))
  have hderiv_eq : (fun s ω ↦ if s ≤ (1 : ℝ≥0) then
      deriv (fun u ↦ F ((s : ℝ), u)) (0 + W s ω) else 0) =
      fun s ω ↦ if s ≤ (1 : ℝ≥0) then 2 * W s ω else 0 := by
    ext s ω; by_cases hs : s ≤ (1 : ℝ≥0) <;> simp [hs, F]
  have hH : BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ (1 : ℝ≥0) then deriv (fun u ↦ F ((s : ℝ), u)) (0 + W s ω) else 0) := by
    rwa [hderiv_eq]
  have hrep := caloric_itoIntegral_eq_of_brownianIntegrable hW hcont isOpen_univ (subset_univ _)
    hF.contDiffOn hpde 0 hH
  have hisom := integral_sq_stopped_caloric_eq_of_brownianIntegrable hW hcont isOpen_univ
    (subset_univ _) hF.contDiffOn hpde 0 hH (isStoppingTime_const ℱ (1 : ℝ≥0))
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, hcont, hW_bi, ?_, ?_⟩
  · filter_upwards [hrep] with ω hω t ht
    have h1 := hω t ht
    rw [hderiv_eq] at h1
    simp only [F, zero_add, hW0 ω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h1
    exact h1
  · have hlhs : (fun ω ↦ (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), 0 + W t ω'))
        (fun _ ↦ min ((1 : ℝ≥0) : WithTop ℝ≥0) ((1 : ℝ≥0) : WithTop ℝ≥0)) ω) ^ 2) =
        fun ω ↦ (W 1 ω ^ 2 - 1) ^ 2 := by
      ext ω
      rw [min_self, stoppedValue_const]
      simp [F]
    have hrhs : (fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0), (if (t : WithTop ℝ≥0) ≤ (1 : ℝ≥0) then
        (if t ≤ (1 : ℝ≥0) then deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) else 0) ^ 2 else 0)
        ∂nnvolume) =
        fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0), (2 * W t ω) ^ 2 ∂nnvolume := by
      ext ω; refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
      have ht1 : t ≤ (1 : ℝ≥0) := ht
      have ht' : (t : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
      have hdy : deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) = 2 * W t ω := by simp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht'),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1), hdy]
    rw [hlhs, hrhs, show F (0, 0) = 0 by simp [F], zero_pow two_ne_zero, zero_add] at hisom
    exact hisom

/-- **Exponential martingale backward-heat witness**: on an explicit filtered continuous Brownian
motion, `F(t, y) = exp (y - t / 2)` satisfies the backward heat equation, its truncated spatial
derivative belongs to `BrownianIntegrable`, and
`exp (W_t - t / 2) = 1 + ∫₀^t exp (W_s - s / 2) dW_s`. -/
theorem caloric_exponential_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : @IsFilteredPreBrownianReal Ω mΩ ℱ W P),
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      @BrownianIntegrable Ω mΩ ℱ P (fun s ω ↦
        if s ≤ (1 : ℝ≥0) then Real.exp (W s ω - (s : ℝ) / 2) else 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), Real.exp (W t ω - (t : ℝ) / 2) =
        1 + hW.itoIntegral
          (fun s ω' ↦ if s ≤ (1 : ℝ≥0) then Real.exp (W s ω' - (s : ℝ) / 2) else 0) t ω) ∧
      ∫ ω, (Real.exp (W 1 ω - 1 / 2)) ^ 2 ∂P =
        1 + ∫ ω, ∫ t in Set.Iic (1 : ℝ≥0), (Real.exp (W t ω - (t : ℝ) / 2)) ^ 2 ∂nnvolume ∂P := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hW0, hcont⟩ := exists_filteredContinuousBrownian
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.2 - p.1 / 2)
  have hF : ContDiff ℝ 2 F :=
    Real.contDiff_exp.comp (contDiff_snd.sub (contDiff_fst.div_const 2))
  have hpde : ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0 := by
    intro t _ y
    have hdt : deriv (fun r : ℝ ↦ Real.exp (y - r / 2)) t =
        -(1 / 2) * Real.exp (y - t / 2) := by
      have hd := ((hasDerivAt_const t y).sub ((hasDerivAt_id t).div_const 2)).exp
      exact hd.deriv.trans (by simp; ring)
    have hdy : (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Real.exp (v - t / 2)) u) =
        fun u ↦ Real.exp (u - t / 2) := by
      ext u; simp
    have hdyy : deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Real.exp (v - t / 2)) u) y =
        Real.exp (y - t / 2) := by
      rw [hdy]; simp
    dsimp only [F]
    rw [hdt, hdyy]; ring
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ (1 : ℝ≥0) then Real.exp (W s ω - (s : ℝ) / 2) else 0
  have hH_eq_expM : H = fun (s : ℝ≥0) (ω : Ω) ↦
      if (s : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) then
        exponentialMartingale 1 W s ω else 0 := by
    ext s ω; dsimp only [H]
    rw [exponentialMartingale_def]
    by_cases hs : s ≤ (1 : ℝ≥0)
    · have hs' : (s : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hs')]
      simp
    · have hs' : ¬ (s : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) :=
        fun h ↦ hs (WithTop.coe_le_coe.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hs' h)]
  have hZ_pred : IsStronglyPredictable ℱ (exponentialMartingale 1 W) := by
    refine (hW.adapted.stronglyAdapted_exponentialMartingale 1).isStronglyPredictable_of_continuous
      fun ω ↦ ?_
    simp_rw [exponentialMartingale_def]
    exact Real.continuous_exp.comp
      (((continuous_const (y := (1 : ℝ))).mul (hcont ω)).sub
        (((continuous_const (y := (1 ^ 2 : ℝ))).mul NNReal.continuous_coe).div_const 2))
  have hZ_bi : BrownianIntegrable ℱ P (exponentialMartingale 1 W) := by
    refine ⟨hZ_pred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have haesm := (hZ_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (timeMeasure S).prod P)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal,
      timeMeasure_def, ← nnvolume_def]
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.exp (S : ℝ))) measurable_const
      fun s hs ↦ ?_).trans_lt (by
        rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    change (∫⁻ ω, ENNReal.ofReal (exponentialMartingale 1 W s ω ^ 2) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hW.toIsPreBrownianReal.memLp_exponentialMartingale 1 s ENNReal.coe_ne_top).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    have hsq : (fun ω ↦ exponentialMartingale 1 W s ω ^ 2) =
        fun ω ↦ Real.exp (s : ℝ) * exponentialMartingale 2 W s ω := by
      ext ω
      rw [← Real.rpow_two, rpow_exponentialMartingale,
        show (2 : ℝ) * (2 - 1) * 1 ^ 2 * (s : ℝ) / 2 = (s : ℝ) by ring,
        show (2 : ℝ) * 1 = 2 by ring]
    rw [hsq, integral_const_mul, hW.toIsPreBrownianReal.integral_exponentialMartingale 2 s,
      mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hs.2))
  have hW_bi : BrownianIntegrable ℱ P H := by
    rw [hH_eq_expM]; exact hZ_bi.ite_le (isStoppingTime_const ℱ (1 : ℝ≥0))
  have hderiv_eq : (fun s ω ↦ if s ≤ (1 : ℝ≥0) then
      deriv (fun u ↦ F ((s : ℝ), u)) (0 + W s ω) else 0) = H := by
    ext s ω; by_cases hs : s ≤ (1 : ℝ≥0) <;> simp [H, hs, F]
  have hH : BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ (1 : ℝ≥0) then deriv (fun u ↦ F ((s : ℝ), u)) (0 + W s ω) else 0) := by
    rwa [hderiv_eq]
  have hrep := caloric_itoIntegral_eq_of_brownianIntegrable hW hcont isOpen_univ (subset_univ _)
    hF.contDiffOn hpde 0 hH
  have hisom := integral_sq_stopped_caloric_eq_of_brownianIntegrable hW hcont isOpen_univ
    (subset_univ _) hF.contDiffOn hpde 0 hH (isStoppingTime_const ℱ (1 : ℝ≥0))
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, hcont, hW_bi, ?_, ?_⟩
  · filter_upwards [hrep] with ω hω t ht
    have h1 := hω t ht
    rw [hderiv_eq] at h1
    simp only [F, zero_add, hW0 ω, zero_div, sub_zero, Real.exp_zero] at h1
    exact h1
  · have hlhs : (fun ω ↦ (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), 0 + W t ω'))
        (fun _ ↦ min ((1 : ℝ≥0) : WithTop ℝ≥0) ((1 : ℝ≥0) : WithTop ℝ≥0)) ω) ^ 2) =
        fun ω ↦ (Real.exp (W 1 ω - 1 / 2)) ^ 2 := by
      ext ω; rw [min_self, stoppedValue_const]; simp [F]
    have hrhs : (fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0), (if (t : WithTop ℝ≥0) ≤ (1 : ℝ≥0) then
        (if t ≤ (1 : ℝ≥0) then deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) else 0) ^ 2 else 0)
        ∂nnvolume) =
        fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0), (Real.exp (W t ω - (t : ℝ) / 2)) ^ 2 ∂nnvolume := by
      ext ω; refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
      have ht1 : t ≤ (1 : ℝ≥0) := ht
      have ht' : (t : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
      have hdy : deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) =
          Real.exp (W t ω - (t : ℝ) / 2) := by simp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht'),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1), hdy]
    rw [hlhs, hrhs, show F (0, 0) = 1 by simp [F], one_pow] at hisom
    exact hisom

/-- **Bounded-derivative caloric witness**: `F(t, y) = exp (t / 2) * sin y` solves the backward
heat equation and has uniformly bounded spatial derivative `|∂_y F(t, y)| ≤ exp (1 / 2)` on
`[0, 1] × ℝ`, directly exercising `caloric_itoIntegral_eq` and `integral_sq_stopped_caloric_eq`. -/
theorem caloric_sine_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : @IsFilteredPreBrownianReal Ω mΩ ℱ W P),
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), Real.exp ((t : ℝ) / 2) * Real.sin (W t ω) =
        hW.itoIntegral
          (fun s ω' ↦ if s ≤ (1 : ℝ≥0) then
            Real.exp ((s : ℝ) / 2) * Real.cos (W s ω') else 0) t ω) ∧
      ∫ ω, (Real.exp ((1 : ℝ) / 2) * Real.sin (W 1 ω)) ^ 2 ∂P =
        ∫ ω, ∫ t in Set.Iic (1 : ℝ≥0),
          (Real.exp ((t : ℝ) / 2) * Real.cos (W t ω)) ^ 2 ∂nnvolume ∂P := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hW0, hcont⟩ := exists_filteredContinuousBrownian
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 / 2) * Real.sin p.2
  have hF : ContDiff ℝ 2 F :=
    (Real.contDiff_exp.comp (contDiff_fst.div_const 2)).mul
      (Real.contDiff_sin.comp contDiff_snd)
  have hpde : ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ∀ y : ℝ,
      deriv (fun r ↦ F (r, y)) t + (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ F (t, v)) u) y = 0 := by
    intro t _ y
    have hdt : deriv (fun r : ℝ ↦ Real.exp (r / 2) * Real.sin y) t =
        (1 / 2) * (Real.exp (t / 2) * Real.sin y) := by
      have hd := (((hasDerivAt_id t).div_const 2).exp).mul_const (Real.sin y)
      exact hd.deriv.trans (by simp; ring)
    have hdy : (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Real.exp (t / 2) * Real.sin v) u) =
        fun u ↦ Real.exp (t / 2) * Real.cos u := by
      ext u; simp
    have hdyy : deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Real.exp (t / 2) * Real.sin v) u) y =
        -(Real.exp (t / 2) * Real.sin y) := by
      rw [hdy]; simp
    dsimp only [F]
    rw [hdt, hdyy]; ring
  have hbd : ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ∀ y : ℝ,
      |deriv (fun u ↦ F (t, u)) y| ≤ Real.exp (1 / 2) := by
    intro t ht y
    have hdy : deriv (fun u : ℝ ↦ Real.exp (t / 2) * Real.sin u) y =
        Real.exp (t / 2) * Real.cos y := by simp
    dsimp only [F]
    rw [hdy, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht1 : t ≤ 1 := by simpa using ht.2
    have hexp : Real.exp (t / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul hexp (Real.abs_cos_le_one y) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
      (mul_one _)
  have hrep := (caloric_itoIntegral_eq hW hcont isOpen_univ (subset_univ _)
    hF.contDiffOn hpde hbd 0).2
  have hisom := integral_sq_stopped_caloric_eq hW hcont isOpen_univ (subset_univ _)
    hF.contDiffOn hpde hbd 0 (isStoppingTime_const ℱ (1 : ℝ≥0))
  have hderiv_eq : (fun s ω ↦ if s ≤ (1 : ℝ≥0) then
      deriv (fun u ↦ F ((s : ℝ), u)) (0 + W s ω) else 0) =
      fun s ω ↦ if s ≤ (1 : ℝ≥0) then Real.exp ((s : ℝ) / 2) * Real.cos (W s ω) else 0 := by
    ext s ω; by_cases hs : s ≤ (1 : ℝ≥0) <;> simp [hs, F]
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, hcont, ?_, ?_⟩
  · filter_upwards [hrep] with ω hω t ht
    have h1 := hω t ht
    rw [hderiv_eq] at h1
    simp only [F, zero_add, hW0 ω, zero_div, Real.exp_zero, Real.sin_zero,
      mul_zero] at h1
    exact h1
  · have hlhs : (fun ω ↦ (stoppedValue (fun (t : ℝ≥0) (ω' : Ω) ↦ F ((t : ℝ), 0 + W t ω'))
        (fun _ ↦ min ((1 : ℝ≥0) : WithTop ℝ≥0) ((1 : ℝ≥0) : WithTop ℝ≥0)) ω) ^ 2) =
        fun ω ↦ (Real.exp ((1 : ℝ) / 2) * Real.sin (W 1 ω)) ^ 2 := by
      ext ω; rw [min_self, stoppedValue_const]; simp [F]
    have hrhs : (fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0), (if (t : WithTop ℝ≥0) ≤ (1 : ℝ≥0) then
        (if t ≤ (1 : ℝ≥0) then deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) else 0) ^ 2 else 0)
        ∂nnvolume) =
        fun ω ↦ ∫ t in Set.Iic (1 : ℝ≥0),
          (Real.exp ((t : ℝ) / 2) * Real.cos (W t ω)) ^ 2 ∂nnvolume := by
      ext ω; refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
      have ht1 : t ≤ (1 : ℝ≥0) := ht
      have ht' : (t : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
      have hdy : deriv (fun u ↦ F ((t : ℝ), u)) (0 + W t ω) =
          Real.exp ((t : ℝ) / 2) * Real.cos (W t ω) := by simp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht'),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1), hdy]
    rw [hlhs, hrhs, show F (0, 0) = 0 by simp [F], zero_pow two_ne_zero, zero_add] at hisom
    exact hisom

end Witnesses

end ProbabilityTheory

end
end
