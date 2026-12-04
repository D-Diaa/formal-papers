module

public import PaperLib.Probability.StochasticCalculus.TimeChangedMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Changed Lévy Itô Processes and Expectation Product Formula

Foundational stochastic calculus on `[0, T]` for time-changed Lévy martingale random measures
parameterized by a Hilbert-space linear isometry
`I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P`:

1. **Predictable time-slice restriction**: `ProbabilityTheory.lpIndicatorCLM` and
   `ProbabilityTheory.timeRestrictPredictable` projecting elements of
   `predictableL2Submodule P 𝒢 T lamB lamH ν` onto `Ω × (Ioc 0 t ×ˢ ℝ)`, with boundary and
   orthogonality identities.
2. **Martingale stochastic integrals and time-changed Lévy Itô processes**:
   `ProbabilityTheory.IsMartingaleIntegralOn`, `ProbabilityTheory.IsTimeChangedItoProcess`, and the
   expectation Itô product formula `ProbabilityTheory.IsTimeChangedItoProcess.integral_mul_sub_eq`.

## Main declarations

* `ProbabilityTheory.lpIndicatorCLM`, `ProbabilityTheory.predictableTimeSlice`,
  `ProbabilityTheory.mem_predictableL2Submodule_lpIndicator`,
  `ProbabilityTheory.timeRestrictPredictable`, `ProbabilityTheory.timeRestrictPredictable_coe`,
  `ProbabilityTheory.timeRestrictPredictable_zero`, `ProbabilityTheory.timeRestrictPredictable_top`,
  `ProbabilityTheory.timeRestrictPredictable_comp_of_le`
* `ProbabilityTheory.IsMartingaleIntegralOn`, `ProbabilityTheory.isMartingaleIntegralOn_iff`,
  `ProbabilityTheory.IsTimeChangedItoProcess`, `ProbabilityTheory.isTimeChangedItoProcess_iff`,
  `ProbabilityTheory.IsTimeChangedItoProcess.eq_zero`,
  `ProbabilityTheory.IsTimeChangedItoProcess.eq_top`,
  `ProbabilityTheory.IsTimeChangedItoProcess.integral_mul_sub_eq`
-/

@[expose] public section

noncomputable section

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Orthogonal `L²` indicator projection and predictable time-slice restriction -/

section TimeRestrictPredictable

/-- Continuous linear orthogonal projection `f ↦ 𝟏_E · f` on `Lp ℝ 2 μ` for a measurable set
`E`. -/
def lpIndicatorCLM {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let φ : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f ↦ ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hE.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hE.nullMeasurableSet), Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f))
            (((Lp.memLp g).indicator hE.nullMeasurableSet).toLp (E.indicator g))] with
          x hfg hf hg hadd1 hadd2
        rw [hfg, hadd2]; dsimp only [Pi.add_apply]; rw [hf, hg]
        by_cases hx : x ∈ E
        · simp only [Set.indicator_of_mem hx]; exact hadd1
        · simp [hx]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hE.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f))]
          with x hcf hf hsmul1 hsmul2
        simp only [RingHom.id_apply] at hsmul2 ⊢
        rw [hcf, hsmul2]; dsimp only [Pi.smul_apply]; rw [hf]
        by_cases hx : x ∈ E
        · simp only [Set.indicator_of_mem hx]; exact hsmul1
        · simp [hx] }
  LinearMap.mkContinuous φ 1 fun f ↦ by
    change ‖((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet))]
    exact eLpNorm_mono (((Lp.memLp f).indicator hE.nullMeasurableSet).aestronglyMeasurable)
      fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]

/-- Almost-everywhere representative of `lpIndicatorCLM μ hE f`. -/
theorem lpIndicatorCLM_coeFn {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (f : Lp ℝ 2 μ) :
    (lpIndicatorCLM μ hE f : α → ℝ) =ᵐ[μ] E.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet)

/-- Nested `lpIndicatorCLM` projections compose to the smaller set when `E₁ ⊆ E₂`. -/
theorem lpIndicatorCLM_comp_of_subset {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hsub : E₁ ⊆ E₂)
    (f : Lp ℝ 2 μ) :
    lpIndicatorCLM μ hE₁ (lpIndicatorCLM μ hE₂ f) = lpIndicatorCLM μ hE₁ f := by
  ext1
  filter_upwards [lpIndicatorCLM_coeFn μ hE₁ (lpIndicatorCLM μ hE₂ f),
    lpIndicatorCLM_coeFn μ hE₂ f, lpIndicatorCLM_coeFn μ hE₁ f] with x h1 h2 h3
  rw [h1, h3]; by_cases hx : x ∈ E₁ <;> simp [hx, h2, fun h ↦ hsub h]

/-- `lpIndicatorCLM` is idempotent. -/
theorem lpIndicatorCLM_idempotent {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (f : Lp ℝ 2 μ) :
    lpIndicatorCLM μ hE (lpIndicatorCLM μ hE f) = lpIndicatorCLM μ hE f :=
  lpIndicatorCLM_comp_of_subset μ hE hE Subset.rfl f

private lemma lp_two_inner_eq' {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]; simp [mul_comm]

/-- `lpIndicatorCLM` is an orthogonal projection in `Lp ℝ 2 μ` (left argument). -/
theorem lpIndicatorCLM_inner_left {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (f g : Lp ℝ 2 μ) :
    ⟪lpIndicatorCLM μ hE f, g⟫_ℝ = ⟪lpIndicatorCLM μ hE f, lpIndicatorCLM μ hE g⟫_ℝ := by
  rw [lp_two_inner_eq', lp_two_inner_eq']
  refine integral_congr_ae ?_
  filter_upwards [lpIndicatorCLM_coeFn μ hE f, lpIndicatorCLM_coeFn μ hE g] with x hf hg
  rw [hf, hg]; by_cases hx : x ∈ E <;> simp [hx]

/-- `lpIndicatorCLM` is an orthogonal projection in `Lp ℝ 2 μ` (right argument). -/
theorem lpIndicatorCLM_inner_right {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (f g : Lp ℝ 2 μ) :
    ⟪f, lpIndicatorCLM μ hE g⟫_ℝ = ⟪lpIndicatorCLM μ hE f, lpIndicatorCLM μ hE g⟫_ℝ := by
  rw [real_inner_comm, lpIndicatorCLM_inner_left, real_inner_comm]

/-- `lpIndicatorCLM` vanishes on null sets. -/
theorem lpIndicatorCLM_eq_zero_of_measure_zero {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (hμE : μ E = 0) (f : Lp ℝ 2 μ) :
    lpIndicatorCLM μ hE f = 0 := by
  ext1
  have hae : ∀ᵐ x ∂μ, x ∉ E := ae_iff.mpr (by simpa using hμE)
  filter_upwards [lpIndicatorCLM_coeFn μ hE f, hae, Lp.coeFn_zero ℝ 2 μ] with x hx hxE hz
  rw [hx, hz, Pi.zero_apply, Set.indicator_of_notMem hxE]

/-- `lpIndicatorCLM` equals the identity when `Eᶜ` is null. -/
theorem lpIndicatorCLM_eq_self_of_compl_measure_zero {α : Type*} {mα : MeasurableSpace α}
    (μ : Measure α) {E : Set α} (hE : MeasurableSet E) (hμEc : μ Eᶜ = 0) (f : Lp ℝ 2 μ) :
    lpIndicatorCLM μ hE f = f := by
  ext1
  filter_upwards [lpIndicatorCLM_coeFn μ hE f, ae_iff.mpr hμEc] with x hx hxE
  simp [hx, hxE]

/-- `predictableL2Submodule` is a Hilbert space (complete inner product space) as a closed
submodule of `Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)`. -/
instance instCompleteSpacePredictableL2Submodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) :
    CompleteSpace (predictableL2Submodule P 𝒢 T lamB lamH ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Space-time horizon slice `Ω × (Ioc 0 t ×ˢ ℝ)` used to truncate predictable `L²(P ⊗ Λ)`
integrands at time `t`. -/
def predictableTimeSlice {Ω : Type*} (t : ℝ) : Set (Ω × (ℝ × ℝ)) :=
  univ ×ˢ (Ioc 0 t ×ˢ univ)

@[simp]
theorem mem_predictableTimeSlice_iff {Ω : Type*} (t : ℝ) (p : Ω × (ℝ × ℝ)) :
    p ∈ predictableTimeSlice t ↔ p.2.1 ∈ Ioc 0 t := by
  simp [predictableTimeSlice]

/-- `predictableTimeSlice t` is measurable in the product σ-algebra. -/
theorem measurableSet_predictableTimeSlice {Ω : Type*} {mΩ : MeasurableSpace Ω} (t : ℝ) :
    MeasurableSet (predictableTimeSlice (Ω := Ω) t) :=
  MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)

/-- Multiplying by the indicator of `Ω × (Ioc 0 t ×ˢ ℝ)` preserves `predictableL2Submodule`. -/
theorem mem_predictableL2Submodule_lpIndicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (t : ℝ) {f : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)}
    (hf : f ∈ predictableL2Submodule P 𝒢 T lamB lamH ν) :
    lpIndicatorCLM (timeChangeProdMeasure P T lamB lamH ν)
        (measurableSet_predictableTimeSlice t) f ∈
      predictableL2Submodule P 𝒢 T lamB lamH ν := by
  let μ := timeChangeProdMeasure P T lamB lamH ν
  let L := lpIndicatorCLM μ (measurableSet_predictableTimeSlice (Ω := Ω) t)
  let K : Submodule ℝ (Lp ℝ 2 μ) := (predictableL2Submodule P 𝒢 T lamB lamH ν).comap L.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 μ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ S : Set (Ω × (ℝ × ℝ)),
      elementaryPredictableSet P 𝒢 T lamB lamH ν S ∧
        ∀ᵐ p ∂μ, g p = S.indicator (fun _ ↦ (1 : ℝ)) p} ≤ K := by
    refine Submodule.span_le.mpr fun g hg ↦ ?_
    change L g ∈ predictableL2Submodule P 𝒢 T lamB lamH ν
    rcases hg with ⟨S, ⟨a, b, F, A, ha0, hab, hbT, hF, hA, hfin, rfl⟩, hg_ae⟩
    by_cases hta : t ≤ a
    · have hzero : L g = 0 := by
        ext1
        filter_upwards [lpIndicatorCLM_coeFn μ (measurableSet_predictableTimeSlice t) g,
          hg_ae, Lp.coeFn_zero ℝ 2 μ] with p hp1 hp2 hp0
        rw [hp1, hp0]
        by_cases hpE : p ∈ predictableTimeSlice (Ω := Ω) t
        · rw [Set.indicator_of_mem hpE, hp2]
          have hp_not : p ∉ F ×ˢ (Ioc a b ×ˢ A) := by
            rintro ⟨_, hpt, _⟩; linarith [hpE.2.1.2, hpt.1]
          simp [hp_not]
        · simp [hpE]
      rw [hzero]; exact Submodule.zero_mem _
    · push Not at hta
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      have hsub : (univ : Set Ω) ×ˢ (Ioc a (min b t) ×ˢ A) ⊆ (univ : Set Ω) ×ˢ (Ioc a b ×ˢ A) :=
        fun _ hp ↦ ⟨trivial, ⟨hp.2.1.1, hp.2.1.2.trans (min_le_left b t)⟩, hp.2.2⟩
      refine ⟨F ×ˢ (Ioc a (min b t) ×ˢ A),
        ⟨a, min b t, F, A, ha0, lt_min hab hta, (min_le_left b t).trans hbT, hF, hA,
          lt_of_le_of_lt (measure_mono hsub) hfin, rfl⟩, ?_⟩
      filter_upwards [lpIndicatorCLM_coeFn μ (measurableSet_predictableTimeSlice t) g,
        hg_ae] with p hp1 hp2
      rw [hp1]
      by_cases hpE : p ∈ predictableTimeSlice (Ω := Ω) t
      · rw [Set.indicator_of_mem hpE, hp2]
        have hiff : p ∈ F ×ˢ (Ioc a b ×ˢ A) ↔ p ∈ F ×ˢ (Ioc a (min b t) ×ˢ A) :=
          ⟨fun h ↦ ⟨h.1, ⟨h.2.1.1, le_min h.2.1.2 hpE.2.1.2⟩, h.2.2⟩,
            fun h ↦ ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans (min_le_left b t)⟩, h.2.2⟩⟩
        by_cases hmem : p ∈ F ×ˢ (Ioc a b ×ˢ A)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
      · rw [Set.indicator_of_notMem hpE]
        have hnot : p ∉ F ×ˢ (Ioc a (min b t) ×ˢ A) := fun h ↦
          hpE ⟨trivial, ⟨lt_of_le_of_lt ha0 h.2.1.1, h.2.1.2.trans (min_le_right b t)⟩, trivial⟩
        rw [Set.indicator_of_notMem hnot]
  exact Submodule.topologicalClosure_minimal _ hspan hK_closed hf

/-- Time-truncation operator `β ↦ β · 𝟏_{Ω × (Ioc 0 t ×ˢ ℝ)}` on the predictable Hilbert space
`predictableL2Submodule P 𝒢 T lamB lamH ν`. -/
def timeRestrictPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (t : ℝ) :
    predictableL2Submodule P 𝒢 T lamB lamH ν →L[ℝ] predictableL2Submodule P 𝒢 T lamB lamH ν :=
  (lpIndicatorCLM (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice t)).restrict
    (fun _ hf ↦ mem_predictableL2Submodule_lpIndicator P 𝒢 T lamB lamH ν t hf)

/-- Almost-everywhere representative of `timeRestrictPredictable P 𝒢 T lamB lamH ν t β`. -/
theorem timeRestrictPredictable_coe {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (t : ℝ)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ((timeRestrictPredictable P 𝒢 T lamB lamH ν t β :
        Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[
      timeChangeProdMeasure P T lamB lamH ν]
      (predictableTimeSlice t).indicator (β : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) :=
  lpIndicatorCLM_coeFn (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice t) β

/-- At `t = 0`, `timeRestrictPredictable` vanishes identically. -/
@[simp, grind =]
theorem timeRestrictPredictable_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    timeRestrictPredictable P 𝒢 T lamB lamH ν 0 β = 0 := by
  ext1
  have hemp : predictableTimeSlice (Ω := Ω) 0 = ∅ := by simp [predictableTimeSlice]
  exact lpIndicatorCLM_eq_zero_of_measure_zero (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice 0) (by simp [hemp]) β

/-- At `t = T`, `timeRestrictPredictable` equals the identity because `P ⊗ Λ` is supported on
`Ω × (Ioc 0 T ×ˢ ℝ)`. -/
@[simp, grind =]
theorem timeRestrictPredictable_top {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) [SigmaFinite ν]
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    timeRestrictPredictable P 𝒢 T lamB lamH ν T β = β := by
  ext1
  have := sigmaFinite_jumpDiffusionMeasure ν
  refine lpIndicatorCLM_eq_self_of_compl_measure_zero (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice T) ?_ β
  rw [timeChangeProdMeasure_def,
    withDensity_apply _ (measurableSet_predictableTimeSlice (Ω := Ω) T).compl]
  have hbase : (P.prod ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν)))
      (predictableTimeSlice (Ω := Ω) T)ᶜ = 0 := by
    have hsub : (predictableTimeSlice (Ω := Ω) T)ᶜ ⊆
        (univ : Set Ω) ×ˢ ((Ioc 0 T) ×ˢ (univ : Set ℝ))ᶜ := by
      intro p hp
      rw [Set.mem_prod, Set.mem_compl_iff, Set.mem_prod]
      exact ⟨trivial, fun hmem ↦ hp ⟨trivial, hmem.1, trivial⟩⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod]
    have hinner : ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν))
        (((Ioc 0 T) ×ˢ (univ : Set ℝ))ᶜ) = 0 := by
      have hsub2 : (((Ioc 0 T) ×ˢ (univ : Set ℝ))ᶜ : Set (ℝ × ℝ)) ⊆ (Ioc 0 T)ᶜ ×ˢ univ :=
        fun (_ : ℝ × ℝ) htz ↦ ⟨fun ht ↦ htz ⟨ht, trivial⟩, trivial⟩
      refine measure_mono_null hsub2 ?_
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self]
      simp
    simp [hinner]
  exact setLIntegral_measure_zero _ _ hbase

/-- Nested time restrictions compose to the earlier horizon `s` whenever `s ≤ t`. -/
theorem timeRestrictPredictable_comp_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    {s t : ℝ} (hst : s ≤ t) (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    timeRestrictPredictable P 𝒢 T lamB lamH ν s
        (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) =
      timeRestrictPredictable P 𝒢 T lamB lamH ν s β := by
  ext1
  exact lpIndicatorCLM_comp_of_subset (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice s) (measurableSet_predictableTimeSlice t)
    (fun _ hp ↦ ⟨trivial, Ioc_subset_Ioc_right hst hp.2.1, trivial⟩) β

/-- Orthogonal projection inner-product identity for `timeRestrictPredictable` (left). -/
theorem inner_timeRestrictPredictable_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : Filtration ℝ mΩ) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (t : ℝ)
    (β₁ β₂ : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ⟪timeRestrictPredictable P 𝒢 T lamB lamH ν t β₁, β₂⟫_ℝ =
      ⟪timeRestrictPredictable P 𝒢 T lamB lamH ν t β₁,
        timeRestrictPredictable P 𝒢 T lamB lamH ν t β₂⟫_ℝ :=
  lpIndicatorCLM_inner_left (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice t) β₁ β₂

/-- Orthogonal projection inner-product identity for `timeRestrictPredictable` (right). -/
theorem inner_timeRestrictPredictable_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : Filtration ℝ mΩ) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (t : ℝ)
    (β₁ β₂ : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ⟪β₁, timeRestrictPredictable P 𝒢 T lamB lamH ν t β₂⟫_ℝ =
      ⟪timeRestrictPredictable P 𝒢 T lamB lamH ν t β₁,
        timeRestrictPredictable P 𝒢 T lamB lamH ν t β₂⟫_ℝ :=
  lpIndicatorCLM_inner_right (timeChangeProdMeasure P T lamB lamH ν)
    (measurableSet_predictableTimeSlice t) β₁ β₂

end TimeRestrictPredictable

/-! ### 2. Martingale stochastic integrals, Itô processes, and expectation Itô product formula -/

section ItoProductFormula

/-- A linear-isometry stochastic integral `I_μ` is a `𝒢`-martingale integral on `[0, T]` if every
increment `I_μ(β|_{[0, t]}) - I_μ(β|_{[0, s]})` (`0 ≤ s ≤ t ≤ T`) is `L²(P)`-orthogonal to every
`𝒢_s`-measurable `L²(P)` random variable `η`. -/
def IsMartingaleIntegralOn {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ {η : Ω → ℝ}, Measurable[𝒢 s] η → MemLp η 2 P →
    ∀ (β : predictableL2Submodule P 𝒢 T lamB lamH ν),
      ∫ ω, ((I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω -
          (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω) * η ω ∂P = 0

/-- Unfolding characterization of `IsMartingaleIntegralOn`. -/
theorem isMartingaleIntegralOn_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P) :
    IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ ↔
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ {η : Ω → ℝ}, Measurable[𝒢 s] η → MemLp η 2 P →
        ∀ (β : predictableL2Submodule P 𝒢 T lamB lamH ν),
          ∫ ω, ((I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω -
              (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω) * η ω ∂P = 0 :=
  Iff.rfl

/-- Martingale projection property `𝔼[M_t η] = 𝔼[M_s η]` for `0 ≤ s ≤ t ≤ T` and
`η ∈ L²(𝒢_s)`. -/
theorem IsMartingaleIntegralOn.integral_mul_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℝ mΩ} {T : ℝ}
    {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ}
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {η : Ω → ℝ} (hη_meas : Measurable[𝒢 s] η) (hη_mem : MemLp η 2 P)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ∫ ω, (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω * η ω ∂P =
      ∫ ω, (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω * η ω ∂P := by
  have horth := hI hs hst ht hη_meas hη_mem β
  have hint_t : Integrable (fun ω ↦
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω * η ω) P :=
    (Lp.memLp _).integrable_mul hη_mem
  have hint_s : Integrable (fun ω ↦
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω * η ω) P :=
    (Lp.memLp _).integrable_mul hη_mem
  rw [show (fun ω ↦ ((I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω -
        (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω) * η ω) = fun ω ↦
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω * η ω -
        (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν s β) : Lp ℝ 2 P) ω * η ω by ext ω; ring,
    integral_sub hint_t hint_s] at horth; linarith

/-- Orthogonality of `M_t` (`0 ≤ t ≤ T`) against any `𝒢₀`-measurable `L²(P)` random variable. -/
theorem IsMartingaleIntegralOn.integral_mul_eq_zero_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℝ mΩ} {T : ℝ}
    {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ}
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {η : Ω → ℝ} (hη_meas : Measurable[𝒢 0] η) (hη_mem : MemLp η 2 P)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ∫ ω, (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω * η ω ∂P = 0 := by
  rw [hI.integral_mul_eq le_rfl ht0 htT hη_meas hη_mem β, timeRestrictPredictable_zero, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h0; rw [h0, Pi.zero_apply, zero_mul]

/-- A process `U : ℝ → Lp ℝ 2 P` is a *time-changed Lévy Itô process* on `[0, T]` with initial
value `U₀`, drift rate `α`, and predictable `L²(P ⊗ Λ)` integrand `β` if `U₀` has a
`𝒢₀`-measurable version, `α` is jointly measurable, `𝒢`-adapted, and `L²`-integrable on
`[0, T] × Ω` with `L²(P)` slices, and for every `t ∈ [0, T]`,
`U t = U₀ + ∫₀ᵗ α_s ds + I_μ(β|_{[0, t]})` in `Lp ℝ 2 P`. -/
def IsTimeChangedItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (U : ℝ → Lp ℝ 2 P) (U₀ : Lp ℝ 2 P) (α : ℝ → Ω → ℝ)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) : Prop :=
  (∃ u₀ : Ω → ℝ, Measurable[𝒢 0] u₀ ∧ (U₀ : Ω → ℝ) =ᵐ[P] u₀) ∧
    Measurable (Function.uncurry α) ∧ (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (α t)) ∧
    MemLp (Function.uncurry α) 2 ((volume.restrict (Ioc 0 T)).prod P) ∧
    (∀ t ∈ Icc 0 T, MemLp (α t) 2 P) ∧
    ∀ t ∈ Icc 0 T, ∃ hα : MemLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω) 2 P,
      U t = U₀ + hα.toLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω) +
        I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β)

/-- Unfolding characterization of `IsTimeChangedItoProcess`. -/
theorem isTimeChangedItoProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (U : ℝ → Lp ℝ 2 P) (U₀ : Lp ℝ 2 P) (α : ℝ → Ω → ℝ)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U U₀ α β ↔
      (∃ u₀ : Ω → ℝ, Measurable[𝒢 0] u₀ ∧ (U₀ : Ω → ℝ) =ᵐ[P] u₀) ∧
        Measurable (Function.uncurry α) ∧ (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (α t)) ∧
        MemLp (Function.uncurry α) 2 ((volume.restrict (Ioc 0 T)).prod P) ∧
        (∀ t ∈ Icc 0 T, MemLp (α t) 2 P) ∧
        ∀ t ∈ Icc 0 T, ∃ hα : MemLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω) 2 P,
          U t = U₀ + hα.toLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω) +
            I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) :=
  Iff.rfl

section ItoProcessTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝒢 : Filtration ℝ mΩ} {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ}
  {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}

/-- At `t = 0`, a time-changed Lévy Itô process equals its initial value `U₀` in `Lp ℝ 2 P`. -/
theorem IsTimeChangedItoProcess.eq_zero (hT : 0 ≤ T)
    {U : ℝ → Lp ℝ 2 P} {U₀ : Lp ℝ 2 P} {α : ℝ → Ω → ℝ}
    {β : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hU : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U U₀ α β) :
    U 0 = U₀ := by
  rcases hU.2.2.2.2.2 0 ⟨le_rfl, hT⟩ with ⟨hα, hEq⟩
  have hzero : hα.toLp (fun ω ↦ ∫ s in Ioc 0 0, α s ω) = 0 := by
    ext1; filter_upwards [hα.coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω h1 h0
    rw [h1, h0, Pi.zero_apply]; simp
  rw [hEq, hzero, timeRestrictPredictable_zero, map_zero, add_zero, add_zero]

/-- At `t = T`, a time-changed Lévy Itô process decomposes as `U₀ + ∫₀ᵀ α_s ds + I_μ β`. -/
theorem IsTimeChangedItoProcess.eq_top (hT : 0 ≤ T) [SigmaFinite ν]
    {U : ℝ → Lp ℝ 2 P} {U₀ : Lp ℝ 2 P} {α : ℝ → Ω → ℝ}
    {β : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hU : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U U₀ α β) :
    ∃ hα : MemLp (fun ω ↦ ∫ s in Ioc 0 T, α s ω) 2 P,
      U T = U₀ + hα.toLp (fun ω ↦ ∫ s in Ioc 0 T, α s ω) + I_μ β := by
  rcases hU.2.2.2.2.2 T ⟨hT, le_rfl⟩ with ⟨hα, hEq⟩
  rw [timeRestrictPredictable_top] at hEq; exact ⟨hα, hEq⟩

end ItoProcessTheorems

private lemma measurable_setIntegral_Ioc_min_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {T : ℝ} {α : ℝ → Ω → ℝ} (hα_meas : Measurable (Function.uncurry α)) :
    Measurable (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 (min p.1 T), α s p.2) := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hmeas_ind : Measurable (fun q : ℝ × (ℝ × Ω) ↦
      {r : ℝ × (ℝ × Ω) | r.1 ≤ r.2.1}.indicator (fun r : ℝ × (ℝ × Ω) ↦ α r.1 r.2.2) q) :=
    (hα_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).indicator
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
  have hfn : (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 (min p.1 T), α s p.2) =
      fun p : ℝ × Ω ↦ ∫ s, {r : ℝ × (ℝ × Ω) | r.1 ≤ r.2.1}.indicator
        (fun r : ℝ × (ℝ × Ω) ↦ α r.1 r.2.2) (s, p) ∂μT := by
    ext ⟨t, ω⟩
    dsimp only
    have hcongr : ∀ s ∈ Ioc 0 T,
        {r : ℝ × (ℝ × Ω) | r.1 ≤ r.2.1}.indicator (fun r : ℝ × (ℝ × Ω) ↦ α r.1 r.2.2) (s, (t, ω)) =
          (Ioc 0 t).indicator (fun s ↦ α s ω) s := by
      intro s hsT
      by_cases hs : s ≤ t
      · have hs1 : s ∈ Ioc 0 t := ⟨hsT.1, hs⟩
        rw [Set.indicator_of_mem (show s ≤ t from hs), Set.indicator_of_mem hs1]
      · have hs1 : s ∉ Ioc 0 t := fun h ↦ hs h.2
        rw [Set.indicator_of_notMem (show ¬ s ≤ t from hs), Set.indicator_of_notMem hs1]
    have hrew : (∫ s, {r : ℝ × (ℝ × Ω) | r.1 ≤ r.2.1}.indicator
        (fun r : ℝ × (ℝ × Ω) ↦ α r.1 r.2.2) (s, (t, ω)) ∂μT) =
        ∫ s in Ioc 0 T, (Ioc 0 t).indicator (fun s ↦ α s ω) s :=
      setIntegral_congr_fun measurableSet_Ioc hcongr
    rw [hrew, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, sup_idem]
  rw [hfn]
  exact (StronglyMeasurable.integral_prod_left' hmeas_ind.stronglyMeasurable).measurable

private lemma integrableOn_mul_setIntegral_Ioc {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume) :
    IntegrableOn (fun t ↦ (∫ s in Ioc 0 t, f s) * g t) (Ioc 0 T) volume := by
  let f' : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hmeas : Measurable (fun t ↦ ∫ s in Ioc 0 (min t T), f' s) :=
    (measurable_setIntegral_Ioc_min_prod (T := T) (α := fun s (_ : ℝ) ↦ f' s)
      (hf.aestronglyMeasurable.measurable_mk.comp measurable_fst)).comp
      (measurable_id.prodMk measurable_id)
  have hae_mk : f =ᵐ[volume.restrict (Ioc 0 T)] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hint' : IntegrableOn (fun t ↦ (∫ s in Ioc 0 (min t T), f' s) * g t) (Ioc 0 T) volume := by
    refine hg.bdd_mul (c := ∫ s in Ioc 0 T, ‖f s‖)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmin_le : Ioc 0 (min t T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right t T)
    calc ‖∫ s in Ioc 0 (min t T), f' s‖
        ≤ ∫ s in Ioc 0 (min t T), ‖f' s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 T, ‖f' s‖ :=
        setIntegral_mono_set (hf.congr_fun_ae hae_mk).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hmin_le)
      _ = ∫ s in Ioc 0 T, ‖f s‖ :=
        integral_congr_ae (hae_mk.symm.mono fun _ h ↦ congrArg norm h)
  refine hint'.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [min_eq_left ht.2]
  congr 1
  exact setIntegral_congr_ae measurableSet_Ioc
    ((ae_imp_of_ae_restrict hae_mk.symm).mono fun x hx hxt ↦ hx (Ioc_subset_Ioc_right ht.2 hxt))

/-- Pathwise Lebesgue integration by parts on `(0, T]`: for two functions `f, g` integrable on
`(0, T]`, `(∫₀ᵀ f) * (∫₀ᵀ g) = ∫₀ᵀ ((∫₀ᵗ f) g(t) + (∫₀ᵗ g) f(t)) dt`. -/
private lemma integral_Ioc_mul_integral_Ioc {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume) :
    (∫ s in Ioc 0 T, f s) * (∫ t in Ioc 0 T, g t) =
      ∫ t in Ioc 0 T, ((∫ s in Ioc 0 t, f s) * g t + (∫ s in Ioc 0 t, g s) * f t) := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μT.prod μT) := hf.mul_prod hg
  let D₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hD₁ : MeasurableSet D₁ := measurableSet_le measurable_fst measurable_snd
  have hI₁ : ∫ p in D₁, f p.1 * g p.2 ∂(μT.prod μT) =
      ∫ t in Ioc 0 T, (∫ s in Ioc 0 t, f s) * g t := by
    rw [← integral_indicator hD₁,
      MeasureTheory.integral_prod _ (hprod.indicator hD₁),
      MeasureTheory.integral_integral_swap (f := fun s t ↦
        D₁.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t)) (hprod.indicator hD₁)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← integral_mul_const]
    have hcongr : ∀ s ∈ Ioc 0 T,
        D₁.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t) =
          (Ioc 0 t).indicator (fun s ↦ f s * g t) s := by
      intro s hsT
      by_cases hs : s ≤ t
      · have hs1 : s ∈ Ioc 0 t := ⟨hsT.1, hs⟩
        rw [Set.indicator_of_mem (show s ≤ t from hs), Set.indicator_of_mem hs1]
      · have hs1 : s ∉ Ioc 0 t := fun h ↦ hs h.2
        rw [Set.indicator_of_notMem (show ¬ s ≤ t from hs), Set.indicator_of_notMem hs1]
    change ∫ s in Ioc 0 T, D₁.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t) = _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
  have hI₂ : ∫ p in D₁ᶜ, f p.1 * g p.2 ∂(μT.prod μT) =
      ∫ t in Ioc 0 T, (∫ s in Ioc 0 t, g s) * f t := by
    rw [← integral_indicator hD₁.compl,
      MeasureTheory.integral_prod _ (hprod.indicator hD₁.compl :
        Integrable (Function.uncurry fun s t ↦ D₁ᶜ.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t))
          (μT.prod μT))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← integral_mul_const]
    have hcongr : ∀ t ∈ Ioc 0 T,
        D₁ᶜ.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t) =
          (Ioo 0 s).indicator (fun t ↦ f s * g t) t := by
      intro t htT
      by_cases ht : t < s
      · have ht2 : t ∈ Ioo 0 s := ⟨htT.1, ht⟩
        rw [Set.indicator_of_mem (show ¬ s ≤ t from not_le_of_gt ht), Set.indicator_of_mem ht2]
      · have ht2 : t ∉ Ioo 0 s := fun h ↦ ht h.2
        rw [Set.indicator_of_notMem (show ¬ ¬ s ≤ t from not_not.mpr (not_lt.mp ht)),
          Set.indicator_of_notMem ht2]
    change ∫ t in Ioc 0 T, D₁ᶜ.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, t) = _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ mul_comm _ _
  rw [(integral_prod_mul f g).symm, ← integral_add_compl hD₁ hprod, hI₁, hI₂,
    ← integral_add (integrableOn_mul_setIntegral_Ioc hf hg)
      (integrableOn_mul_setIntegral_Ioc hg hf)]

private lemma memLp_setIntegral_Ioc_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {α : ℝ → Ω → ℝ}
    (hα_meas : Measurable (Function.uncurry α))
    (hα_memLp : MemLp (Function.uncurry α) 2 ((volume.restrict (Ioc 0 T)).prod P)) :
    MemLp (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 p.1, α s p.2) 2
      ((volume.restrict (Ioc 0 T)).prod P) := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hsq_int : Integrable (fun p : ℝ × Ω ↦ ‖α p.1 p.2‖ ^ 2) (μT.prod P) :=
    (hα_memLp.integrable_norm_rpow (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).congr
      (ae_of_all _ fun p ↦ by simp [Function.uncurry])
  have hbound_int : Integrable (fun p : ℝ × Ω ↦ T * ∫ s in Ioc 0 T, ‖α s p.2‖ ^ 2) (μT.prod P) := by
    have h1 : Integrable (fun ω : Ω ↦ T * ∫ s, ‖α s ω‖ ^ 2 ∂μT) P :=
      hsq_int.integral_prod_right.const_mul T
    simpa [μT] using h1.comp_snd μT
  change MemLp (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 p.1, α s p.2) 2 (μT.prod P)
  have haeq : (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 (min p.1 T), α s p.2) =ᵐ[μT.prod P]
      fun p : ℝ × Ω ↦ ∫ s in Ioc 0 p.1, α s p.2 := by
    have hfst : ∀ᵐ p : ℝ × Ω ∂(μT.prod P), p.1 ∈ Ioc 0 T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ ae_of_all _ fun _ ↦ ht)
    filter_upwards [hfst] with p hp
    rw [min_eq_left hp.2]
  have hm_min : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 (min p.1 T), α s p.2) (μT.prod P) :=
    (measurable_setIntegral_Ioc_min_prod (T := T) hα_meas).aestronglyMeasurable
  have hmem_min : MemLp (fun p : ℝ × Ω ↦ ∫ s in Ioc 0 (min p.1 T), α s p.2) 2 (μT.prod P) := by
    rw [memLp_two_iff_integrable_sq hm_min]
    refine hbound_int.mono' (hm_min.pow 2) ?_
    have hω_ae : ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ α s ω) (Ioc 0 T) volume ∧
          IntegrableOn (fun s ↦ ‖α s ω‖ ^ 2) (Ioc 0 T) volume :=
      (hα_memLp.integrable one_le_two).prod_left_ae.and hsq_int.prod_left_ae
    have h1 : ∀ᵐ p : ℝ × Ω ∂(μT.prod P), p.1 ∈ Ioc 0 T := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ ae_of_all _ fun _ ↦ ht
    have h2 : ∀ᵐ p : ℝ × Ω ∂(μT.prod P),
        IntegrableOn (fun s ↦ α s p.2) (Ioc 0 T) volume ∧
          IntegrableOn (fun s ↦ ‖α s p.2‖ ^ 2) (Ioc 0 T) volume :=
      (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).ae hω_ae
    filter_upwards [h1, h2] with ⟨t, ω⟩ ht hω_int
    have hlin : IntegrableOn (fun s ↦ α s ω) (Ioc 0 T) volume := hω_int.1
    have hsq : IntegrableOn (fun s ↦ ‖α s ω‖ ^ 2) (Ioc 0 T) volume := hω_int.2
    rw [min_eq_left ht.2, Real.norm_eq_abs, abs_pow]
    have habs_le : |∫ s in Ioc 0 t, α s ω| ≤ ∫ s in Ioc 0 T, ‖α s ω‖ :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hlin.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Ioc_subset_Ioc_right ht.2).eventuallySubset)
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp at ht
    · let A : ℝ := ∫ s in Ioc 0 T, ‖α s ω‖
      let B : ℝ := ∫ s in Ioc 0 T, ‖α s ω‖ ^ 2
      let c : ℝ := A / T
      have hquad_nonneg : 0 ≤ ∫ s in Ioc 0 T, (c - ‖α s ω‖) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun s ↦ (c - ‖α s ω‖) ^ 2) =
          fun s ↦ (c ^ 2 - 2 * c * ‖α s ω‖) + ‖α s ω‖ ^ 2 := by
        ext s; ring
      have hsub_int : IntegrableOn (fun s ↦ c ^ 2 - 2 * c * ‖α s ω‖) (Ioc 0 T) volume :=
        (integrableOn_const (by simp)).sub (hlin.norm.const_mul (2 * c))
      have hc2_int : IntegrableOn (fun _ ↦ c ^ 2) (Ioc 0 T) volume :=
        integrableOn_const (by simp)
      have h2c_int : IntegrableOn (fun s ↦ 2 * c * ‖α s ω‖) (Ioc 0 T) volume :=
        hlin.norm.const_mul (2 * c)
      have hquad_eq : ∫ s in Ioc 0 T, (c - ‖α s ω‖) ^ 2 = c ^ 2 * T - 2 * c * A + B := by
        rw [hexp, integral_add hsub_int hsq, integral_sub hc2_int h2c_int,
          integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT]
        simp [A, B, mul_comm]
      have hcs : A ^ 2 ≤ T * B := by
        have h1 : 0 ≤ T * (c ^ 2 * T - 2 * c * A + B) :=
          mul_nonneg hT (hquad_nonneg.trans_eq hquad_eq)
        have h2 : T * (c ^ 2 * T - 2 * c * A + B) = T * B - A ^ 2 := by
          dsimp [c]; field_simp [hTpos.ne']; ring
        linarith
      have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hA_nonneg]
        exact habs_le)).trans hcs
  exact hmem_min.ae_eq haeq

private lemma inner_martingale_init_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℝ mΩ} {T : ℝ}
    {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ) (hT : 0 ≤ T)
    {U₀ : Lp ℝ 2 P} {u₀ : Ω → ℝ} (hu₀_meas : Measurable[𝒢 0] u₀)
    (hu₀_ae : (U₀ : Ω → ℝ) =ᵐ[P] u₀)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ⟪I_μ β, U₀⟫_ℝ = 0 := by
  rw [lp_two_inner_eq' P, ← timeRestrictPredictable_top P 𝒢 T lamB lamH ν β]
  have hcongr : (fun ω ↦ (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν T β) : Lp ℝ 2 P) ω *
      (U₀ : Ω → ℝ) ω) =ᵐ[P]
      fun ω ↦ (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν T β) : Lp ℝ 2 P) ω * u₀ ω := by
    filter_upwards [hu₀_ae] with ω hω; rw [hω]
  rw [integral_congr_ae hcongr]
  exact hI.integral_mul_eq_zero_of_zero hT le_rfl hu₀_meas ((Lp.memLp U₀).ae_eq hu₀_ae) β

private lemma inner_martingale_drift_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ mΩ} {T : ℝ}
    {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    (β : predictableL2Submodule P 𝒢 T lamB lamH ν) {α : ℝ → Ω → ℝ}
    (hα_adapt : ∀ t ∈ Icc 0 T, Measurable[𝒢 t] (α t))
    (hα_memLp : MemLp (Function.uncurry α) 2 ((volume.restrict (Ioc 0 T)).prod P))
    (hα_slice : ∀ t ∈ Icc 0 T, MemLp (α t) 2 P)
    (hA_mem : MemLp (fun ω ↦ ∫ s in Ioc 0 T, α s ω) 2 P) :
    ⟪I_μ β, hA_mem.toLp (fun ω ↦ ∫ s in Ioc 0 T, α s ω)⟫_ℝ =
      ∫ t in Ioc 0 T, ∫ ω,
        (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω * α t ω ∂P := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hprod : Integrable (fun p : ℝ × Ω ↦ (I_μ β : Ω → ℝ) p.2 * α p.1 p.2) (μT.prod P) :=
    ((Lp.memLp (I_μ β)).comp_snd μT).integrable_mul hα_memLp
  rw [lp_two_inner_eq' P]
  have hA_ae : (fun ω ↦ (I_μ β : Ω → ℝ) ω *
      (hA_mem.toLp (fun ω' ↦ ∫ s in Ioc 0 T, α s ω') : Ω → ℝ) ω) =ᵐ[P]
      fun ω ↦ ∫ t in Ioc 0 T, (I_μ β : Ω → ℝ) ω * α t ω := by
    filter_upwards [hA_mem.coeFn_toLp] with ω hω; rw [hω, ← integral_const_mul]
  rw [integral_congr_ae hA_ae, ← integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  conv_lhs => rw [← timeRestrictPredictable_top P 𝒢 T lamB lamH ν β]
  exact hI.integral_mul_eq ht.1.le ht.2 le_rfl (hα_adapt t (Ioc_subset_Icc_self ht))
    (hα_slice t (Ioc_subset_Icc_self ht)) β

private lemma itoProcess_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒢 : Filtration ℝ mΩ} {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ}
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    {U : ℝ → Lp ℝ 2 P} {U₀ : Lp ℝ 2 P} {α : ℝ → Ω → ℝ}
    {β : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hU : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U U₀ α β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (U t : Ω → ℝ) =ᵐ[P] fun ω ↦ (U₀ : Ω → ℝ) ω + (∫ s in Ioc 0 t, α s ω) +
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β) : Lp ℝ 2 P) ω := by
  rcases hU.2.2.2.2.2 t ht with ⟨hA_mem, hUt_eq⟩
  let M_t : Lp ℝ 2 P := I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β)
  filter_upwards [Lp.coeFn_add (U₀ + hA_mem.toLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω)) M_t,
    Lp.coeFn_add U₀ (hA_mem.toLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω)), hA_mem.coeFn_toLp] with
    ω hadd1 hadd2 hA
  rw [hUt_eq, hadd1]; dsimp only [Pi.add_apply]; rw [hadd2]; dsimp only [Pi.add_apply]; rw [hA]

/-- **Expectation Itô product formula**: for two time-changed Lévy Itô processes `U₁, U₂` on
`[0, T]` driven by a martingale stochastic integral `I_μ`,
`𝔼[U₁(T) U₂(T)] - 𝔼[U₁(0) U₂(0)] = ∫₀ᵀ 𝔼[U₁(t) α₂(t) + U₂(t) α₁(t)] dt + ⟪β₁, β₂⟫_ℝ`. -/
theorem IsTimeChangedItoProcess.integral_mul_sub_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℝ mΩ} {T : ℝ} (hT : 0 ≤ T)
    {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
    {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    {U₁ U₂ : ℝ → Lp ℝ 2 P} {U₁₀ U₂₀ : Lp ℝ 2 P} {α₁ α₂ : ℝ → Ω → ℝ}
    {β₁ β₂ : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hU₁ : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U₁ U₁₀ α₁ β₁)
    (hU₂ : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ U₂ U₂₀ α₂ β₂) :
    ∫ ω, (U₁ T : Ω → ℝ) ω * (U₂ T : Ω → ℝ) ω ∂P -
      ∫ ω, (U₁ 0 : Ω → ℝ) ω * (U₂ 0 : Ω → ℝ) ω ∂P =
      (∫ t in Ioc 0 T, ∫ ω, ((U₁ t : Ω → ℝ) ω * α₂ t ω + (U₂ t : Ω → ℝ) ω * α₁ t ω) ∂P) +
        ⟪β₁, β₂⟫_ℝ := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hU₁0 : U₁ 0 = U₁₀ := hU₁.eq_zero hT
  have hU₂0 : U₂ 0 = U₂₀ := hU₂.eq_zero hT
  have hU₁_cp := hU₁; have hU₂_cp := hU₂
  rcases hU₁ with ⟨⟨u₁₀, hu₁₀_meas, hu₁₀_ae⟩, hα₁_meas, hα₁_adapt, hα₁_memLp, hα₁_slice, hU₁_eq⟩
  rcases hU₂ with ⟨⟨u₂₀, hu₂₀_meas, hu₂₀_ae⟩, hα₂_meas, hα₂_adapt, hα₂_memLp, hα₂_slice, hU₂_eq⟩
  rcases hU₁_eq T ⟨hT, le_rfl⟩ with ⟨hA₁T_mem, hU₁T_eq⟩
  rcases hU₂_eq T ⟨hT, le_rfl⟩ with ⟨hA₂T_mem, hU₂T_eq⟩
  rw [timeRestrictPredictable_top] at hU₁T_eq hU₂T_eq
  let A₁T : Lp ℝ 2 P := hA₁T_mem.toLp (fun ω ↦ ∫ s in Ioc 0 T, α₁ s ω)
  let A₂T : Lp ℝ 2 P := hA₂T_mem.toLp (fun ω ↦ ∫ s in Ioc 0 T, α₂ s ω)
  let M₁ : ℝ → Lp ℝ 2 P := fun t ↦ I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β₁)
  let M₂ : ℝ → Lp ℝ 2 P := fun t ↦ I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t β₂)
  rw [← lp_two_inner_eq' P (U₁ T) (U₂ T), ← lp_two_inner_eq' P (U₁ 0) (U₂ 0),
    hU₁T_eq, hU₂T_eq, hU₁0, hU₂0,
    show ⟪U₁₀ + A₁T + I_μ β₁, U₂₀ + A₂T + I_μ β₂⟫_ℝ - ⟪U₁₀, U₂₀⟫_ℝ =
      ⟪U₁₀, A₂T⟫_ℝ + ⟪U₁₀, I_μ β₂⟫_ℝ + ⟪A₁T, U₂₀⟫_ℝ + ⟪A₁T, A₂T⟫_ℝ +
        ⟪A₁T, I_μ β₂⟫_ℝ + ⟪I_μ β₁, U₂₀⟫_ℝ + ⟪I_μ β₁, A₂T⟫_ℝ + ⟪I_μ β₁, I_μ β₂⟫_ℝ by
      simp only [inner_add_left, inner_add_right]; ring]
  have hU₁₀_M₂ : ⟪U₁₀, I_μ β₂⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_martingale_init_eq_zero hI hT hu₁₀_meas hu₁₀_ae β₂
  have hM₁_U₂₀ : ⟪I_μ β₁, U₂₀⟫_ℝ = 0 :=
    inner_martingale_init_eq_zero hI hT hu₂₀_meas hu₂₀_ae β₁
  have hcross1 : ⟪I_μ β₁, A₂T⟫_ℝ = ∫ t in Ioc 0 T, ∫ ω, (M₁ t : Ω → ℝ) ω * α₂ t ω ∂P :=
    inner_martingale_drift_eq hI β₁ hα₂_adapt hα₂_memLp hα₂_slice hA₂T_mem
  have hcross2 : ⟪A₁T, I_μ β₂⟫_ℝ = ∫ t in Ioc 0 T, ∫ ω, (M₂ t : Ω → ℝ) ω * α₁ t ω ∂P := by
    rw [real_inner_comm]
    exact inner_martingale_drift_eq hI β₂ hα₁_adapt hα₁_memLp hα₁_slice hA₁T_mem
  have hfub_int : Integrable (fun p : ℝ × Ω ↦
      ((U₁₀ : Ω → ℝ) p.2 + ∫ s in Ioc 0 p.1, α₁ s p.2) * α₂ p.1 p.2 +
        ((U₂₀ : Ω → ℝ) p.2 + ∫ s in Ioc 0 p.1, α₂ s p.2) * α₁ p.1 p.2) (μT.prod P) :=
    (((Lp.memLp U₁₀).comp_snd μT).add (memLp_setIntegral_Ioc_prod hT hα₁_meas hα₁_memLp)
      |>.integrable_mul hα₂_memLp).add
      (((Lp.memLp U₂₀).comp_snd μT).add (memLp_setIntegral_Ioc_prod hT hα₂_meas hα₂_memLp)
        |>.integrable_mul hα₁_memLp)
  have hdrift : ⟪U₁₀, A₂T⟫_ℝ + ⟪A₁T, U₂₀⟫_ℝ + ⟪A₁T, A₂T⟫_ℝ =
      ∫ t in Ioc 0 T, ∫ ω, (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
        ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) ∂P := by
    rw [lp_two_inner_eq' P U₁₀ A₂T, lp_two_inner_eq' P A₁T U₂₀, lp_two_inner_eq' P A₁T A₂T]
    have hi1 : Integrable (fun ω ↦ (U₁₀ : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω) P :=
      (Lp.memLp U₁₀).integrable_mul (Lp.memLp A₂T)
    have hi2 : Integrable (fun ω ↦ (A₁T : Ω → ℝ) ω * (U₂₀ : Ω → ℝ) ω) P :=
      (Lp.memLp A₁T).integrable_mul (Lp.memLp U₂₀)
    have hi3 : Integrable (fun ω ↦ (A₁T : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω) P :=
      (Lp.memLp A₁T).integrable_mul (Lp.memLp A₂T)
    rw [← integral_add (f := fun ω ↦ (U₁₀ : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω)
        (g := fun ω ↦ (A₁T : Ω → ℝ) ω * (U₂₀ : Ω → ℝ) ω) hi1 hi2,
      ← integral_add (f := fun ω ↦
        (U₁₀ : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω + (A₁T : Ω → ℝ) ω * (U₂₀ : Ω → ℝ) ω)
        (g := fun ω ↦ (A₁T : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω) (hi1.add hi2) hi3]
    have hae_ibp : (fun ω ↦ (U₁₀ : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω +
        (A₁T : Ω → ℝ) ω * (U₂₀ : Ω → ℝ) ω + (A₁T : Ω → ℝ) ω * (A₂T : Ω → ℝ) ω) =ᵐ[P]
        fun ω ↦ ∫ t in Ioc 0 T, (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) := by
      filter_upwards [hA₁T_mem.coeFn_toLp, hA₂T_mem.coeFn_toLp,
        (hα₁_memLp.integrable one_le_two).prod_left_ae,
        (hα₂_memLp.integrable one_le_two).prod_left_ae] with ω h1 h2 hint1 hint2
      have hα1_i : IntegrableOn (fun s ↦ α₁ s ω) (Ioc 0 T) volume := hint1
      have hα2_i : IntegrableOn (fun s ↦ α₂ s ω) (Ioc 0 T) volume := hint2
      have hc1 : IntegrableOn (fun t ↦ (U₁₀ : Ω → ℝ) ω * α₂ t ω) (Ioc 0 T) volume :=
        hα2_i.const_mul _
      have hc2 : IntegrableOn (fun t ↦ (U₂₀ : Ω → ℝ) ω * α₁ t ω) (Ioc 0 T) volume :=
        hα1_i.const_mul _
      have hi12 := integrableOn_mul_setIntegral_Ioc hα1_i hα2_i
      have hi21 := integrableOn_mul_setIntegral_Ioc hα2_i hα1_i
      have hsum1 : IntegrableOn (fun t ↦ (U₁₀ : Ω → ℝ) ω * α₂ t ω + (U₂₀ : Ω → ℝ) ω * α₁ t ω)
          (Ioc 0 T) volume := Integrable.add hc1 hc2
      have hsum2 : IntegrableOn (fun t ↦
          (∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω + (∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω)
          (Ioc 0 T) volume := Integrable.add hi12 hi21
      rw [h1, h2, (integral_const_mul ((U₁₀ : Ω → ℝ) ω) _).symm,
        show (∫ t in Ioc 0 T, α₁ t ω) * (U₂₀ : Ω → ℝ) ω =
          ∫ t in Ioc 0 T, (U₂₀ : Ω → ℝ) ω * α₁ t ω by rw [mul_comm, ← integral_const_mul],
        integral_Ioc_mul_integral_Ioc hα1_i hα2_i,
        ← integral_add hc1 hc2, ← integral_add hsum1 hsum2]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    rw [integral_congr_ae hae_ibp, ← integral_integral_swap hfub_int]
  have hint_t1 : IntegrableOn (fun t ↦ ∫ ω,
      (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
        ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) ∂P) (Ioc 0 T) volume :=
    hfub_int.integral_prod_left
  have hint_t2 : IntegrableOn (fun t ↦ ∫ ω, (M₁ t : Ω → ℝ) ω * α₂ t ω ∂P) (Ioc 0 T) volume := by
    refine (show IntegrableOn (fun t ↦ ∫ ω, (I_μ β₁ : Ω → ℝ) ω * α₂ t ω ∂P) (Ioc 0 T) volume from
      (((Lp.memLp (I_μ β₁)).comp_snd μT).integrable_mul hα₂_memLp).integral_prod_left).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [← timeRestrictPredictable_top P 𝒢 T lamB lamH ν β₁]
    exact hI.integral_mul_eq ht.1.le ht.2 le_rfl (hα₂_adapt t (Ioc_subset_Icc_self ht))
      (hα₂_slice t (Ioc_subset_Icc_self ht)) β₁
  have hint_t3 : IntegrableOn (fun t ↦ ∫ ω, (M₂ t : Ω → ℝ) ω * α₁ t ω ∂P) (Ioc 0 T) volume := by
    refine (show IntegrableOn (fun t ↦ ∫ ω, (I_μ β₂ : Ω → ℝ) ω * α₁ t ω ∂P) (Ioc 0 T) volume from
      (((Lp.memLp (I_μ β₂)).comp_snd μT).integrable_mul hα₁_memLp).integral_prod_left).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [← timeRestrictPredictable_top P 𝒢 T lamB lamH ν β₂]
    exact hI.integral_mul_eq ht.1.le ht.2 le_rfl (hα₁_adapt t (Ioc_subset_Icc_self ht))
      (hα₁_slice t (Ioc_subset_Icc_self ht)) β₂
  have hcombine :
      (⟪U₁₀, A₂T⟫_ℝ + ⟪A₁T, U₂₀⟫_ℝ + ⟪A₁T, A₂T⟫_ℝ) + ⟪I_μ β₁, A₂T⟫_ℝ + ⟪A₁T, I_μ β₂⟫_ℝ =
        ∫ t in Ioc 0 T, ∫ ω, ((U₁ t : Ω → ℝ) ω * α₂ t ω + (U₂ t : Ω → ℝ) ω * α₁ t ω) ∂P := by
    rw [hdrift, hcross1, hcross2,
      ← integral_add (f := fun t ↦ ∫ ω,
        (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) ∂P)
        (g := fun t ↦ ∫ ω, (M₁ t : Ω → ℝ) ω * α₂ t ω ∂P) hint_t1 hint_t2,
      ← integral_add (f := fun t ↦
        (∫ ω, (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) ∂P) +
          ∫ ω, (M₁ t : Ω → ℝ) ω * α₂ t ω ∂P)
        (g := fun t ↦ ∫ ω, (M₂ t : Ω → ℝ) ω * α₁ t ω ∂P) (hint_t1.add hint_t2) hint_t3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_cc := Ioc_subset_Icc_self ht
    rcases hU₁_eq t ht_cc with ⟨hA₁t_mem, _⟩; rcases hU₂_eq t ht_cc with ⟨hA₂t_mem, _⟩
    have h1_int : Integrable (fun ω ↦
        ((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) P :=
      (((Lp.memLp U₁₀).add hA₁t_mem).integrable_mul (hα₂_slice t ht_cc)).add
        (((Lp.memLp U₂₀).add hA₂t_mem).integrable_mul (hα₁_slice t ht_cc))
    have h2_int : Integrable (fun ω ↦ (M₁ t : Ω → ℝ) ω * α₂ t ω) P :=
      (Lp.memLp (M₁ t)).integrable_mul (hα₂_slice t ht_cc)
    have h3_int : Integrable (fun ω ↦ (M₂ t : Ω → ℝ) ω * α₁ t ω) P :=
      (Lp.memLp (M₂ t)).integrable_mul (hα₁_slice t ht_cc)
    rw [← integral_add (f := fun ω ↦
        ((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω)
        (g := fun ω ↦ (M₁ t : Ω → ℝ) ω * α₂ t ω) h1_int h2_int,
      ← integral_add (f := fun ω ↦
        (((U₁₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₁ s ω) * α₂ t ω +
          ((U₂₀ : Ω → ℝ) ω + ∫ s in Ioc 0 t, α₂ s ω) * α₁ t ω) +
          (M₁ t : Ω → ℝ) ω * α₂ t ω)
        (g := fun ω ↦ (M₂ t : Ω → ℝ) ω * α₁ t ω) (h1_int.add h2_int) h3_int]
    refine integral_congr_ae ?_
    filter_upwards [itoProcess_ae_eq hU₁_cp ht_cc, itoProcess_ae_eq hU₂_cp ht_cc] with ω h1 h2
    rw [h1, h2]; ring
  calc ⟪U₁₀, A₂T⟫_ℝ + ⟪U₁₀, I_μ β₂⟫_ℝ + ⟪A₁T, U₂₀⟫_ℝ + ⟪A₁T, A₂T⟫_ℝ +
        ⟪A₁T, I_μ β₂⟫_ℝ + ⟪I_μ β₁, U₂₀⟫_ℝ + ⟪I_μ β₁, A₂T⟫_ℝ + ⟪I_μ β₁, I_μ β₂⟫_ℝ
      = ((⟪U₁₀, A₂T⟫_ℝ + ⟪A₁T, U₂₀⟫_ℝ + ⟪A₁T, A₂T⟫_ℝ) + ⟪I_μ β₁, A₂T⟫_ℝ + ⟪A₁T, I_μ β₂⟫_ℝ) +
          ⟪U₁₀, I_μ β₂⟫_ℝ + ⟪I_μ β₁, U₂₀⟫_ℝ + ⟪I_μ β₁, I_μ β₂⟫_ℝ := by ring
    _ = (∫ t in Ioc 0 T, ∫ ω, ((U₁ t : Ω → ℝ) ω * α₂ t ω + (U₂ t : Ω → ℝ) ω * α₁ t ω) ∂P) +
          ⟪β₁, β₂⟫_ℝ := by rw [hcombine, hU₁₀_M₂, hM₁_U₂₀, I_μ.inner_map_map]; ring

end ItoProductFormula

end ProbabilityTheory
