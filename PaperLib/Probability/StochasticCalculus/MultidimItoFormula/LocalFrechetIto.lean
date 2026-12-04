module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FrechetIto

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Open-Domain Banach-Space $C^2$ Fréchet Itô Formulas and Bilinear Product Rule

This module builds on the global finite-dimensional Banach-space $C^2$ Fréchet Itô formula in
`FrechetIto` to establish:

1. **Open-domain chain-rule local Brownian integrability**:
   `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul_on` and all-time
   `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul_on_all_time`.
2. **Open-domain `ContDiffOn ℝ 2` Fréchet Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_frechet`,
   `ito_formula_contDiffOn_frechet_predictable`, and `ito_formula_contDiffOn_frechet_all_time`.
3. **Norm-squared, bilinear stochastic integration by parts, and `[Nontrivial]` witnesses**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_norm_sq_eq`,
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_bilinear_product_rule`,
   `ProbabilityTheory.exists_nontrivial_frechetIto_euclideanBrownian_witness`, and
   `ProbabilityTheory.not_frechetIto_without_secondOrder_correction`.

## Main declarations

* `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul_on`,
  `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul_on_all_time`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_frechet`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_frechet_predictable`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_frechet_all_time`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_norm_sq_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_bilinear_product_rule`,
  `ProbabilityTheory.exists_nontrivial_frechetIto_euclideanBrownian_witness`,
  `ProbabilityTheory.not_frechetIto_without_secondOrder_correction`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

/-! ### Section 1: Open-domain Fréchet regularity and local Brownian integrability -/

section OpenDomainLocalIntegrability

private lemma nnvolume_restrict_Iic_eq_Ioc' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc' {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc']

private def coordCLM' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (α : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (e.coord α).toContinuousLinearMap

private lemma sum_coordCLM_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : E) :
    ∑ α : Fin (Module.finrank ℝ E), coordCLM' e α x • e α = x := by
  simpa only [coordCLM', ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    e.coord_apply] using e.sum_repr x

private lemma locallyBrownianIntegrable_finset_sum' {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (H a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, H a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun t ω ↦ ∑ a ∈ (∅ : Finset ι), H a t ω) = fun _ _ ↦ (0 : ℝ) by ext; simp]
    exact (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
      stronglyMeasurable_const
  | @insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ b ∈ insert a s, H b t ω) =
        H a + fun t ω ↦ ∑ b ∈ s, H b t ω := by
      ext t ω; simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [heq]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_fderiv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fderiv ℝ F) U :=
  ((hF.fderivWithin hU.uniqueDiffOn (m := 1) le_rfl).congr
    fun _ hx ↦ (fderivWithin_of_isOpen hU hx).symm).continuousOn

private lemma continuousOn_fderiv_two_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ F) x) U := by
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    (hF.fderivWithin hU.uniqueDiffOn (m := 1) le_rfl).congr
      fun _ hx ↦ (fderivWithin_of_isOpen hU hx).symm
  exact ((hF1.fderivWithin hU.uniqueDiffOn (m := 0) le_rfl).congr
    fun _ hx ↦ (fderivWithin_of_isOpen hU hx).symm).continuousOn

private lemma fderiv_eq_of_eqOn_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {g F : E → ℝ} (heq : ∀ x ∈ W, g x = F x)
    {x : E} (hx : x ∈ W) : fderiv ℝ g x = fderiv ℝ F x :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hW.mem_nhds hx) heq)

private lemma fderiv_two_eq_of_eqOn_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {g F : E → ℝ} (heq : ∀ x ∈ W, g x = F x)
    {x : E} (hx : x ∈ W) :
    fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ F) x :=
  Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hW.mem_nhds hx) fun _ hy ↦ fderiv_eq_of_eqOn_isOpen hW heq hy)

private lemma measurable_indicator_of_isOpen_continuousOn_banach {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : U.indicator g ⁻¹' V = (U ∩ g ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hU hV).measurableSet.union ?_
  split_ifs
  · exact hU.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma locallyBrownianIntegrable_continuousOn_comp_mul_on {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : ContinuousOn g U) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator g (predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ U.indicator g (predictableLeftSample X s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator g (predictableLeftSample X p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn_banach hU hg).comp
        hpredX.measurable).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ U.indicator g (predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod_univ ℱ T)
  have hprod_eq : (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator g (predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp hcX.continuousOn fun s hs ↦ hmemω s hs.2)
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

private lemma locallyBrownianIntegrable_continuousOn_comp_mul_all_time {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : ContinuousOn g U)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ U.indicator g (predictableLeftSample X s ω) * σ s ω) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ := U.indicator g (predictableLeftSample X s ω)
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((measurable_indicator_of_isOpen_continuousOn_banach hU hg).comp
      hpredX.measurable).stronglyMeasurable
  refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    (hg.comp hcX.continuousOn fun s _ ↦ hmemω s)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem (hmemω s)]
  simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩

namespace ProbabilityTheory

/-- Basis-free chain-rule local Brownian integrability for `fderiv ℝ F` of an open-domain
`ContDiffOn ℝ 2 F U` function (`IsOpen U`), stopped at time `T` on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_fderiv_comp_mul_on {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → E} {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {T : ℝ≥0} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ L : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω)) (predictableLeftSample X s ω)) s) := by
  classical
  let e := Module.finBasis ℝ E
  have hDF_cont : ContinuousOn (fderiv ℝ F) U := continuousOn_fderiv_of_contDiffOn hU hF
  have heq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω)) (predictableLeftSample X s ω)) s) =
      fun s ω ↦ ∑ α : Fin (Module.finrank ℝ E), (Iic T).indicator (fun _ ↦
        U.indicator (fun x ↦ fderiv ℝ F x (e α)) (predictableLeftSample X s ω) *
          coordCLM' e α (σ s ω)) s := by
    ext s ω
    by_cases hs : s ≤ T
    · simp only [indicator_of_mem (show s ∈ Iic T from hs)]
      by_cases hx : predictableLeftSample X s ω ∈ U
      · rw [indicator_of_mem hx]
        conv_lhs => rw [← sum_coordCLM_smul' e (σ s ω)]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm, indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact (Finset.sum_eq_zero fun α _ ↦ by rw [indicator_of_notMem hx, zero_mul]).symm
    · simp only [indicator_of_notMem (show s ∉ Iic T from hs), Finset.sum_const_zero]
  rw [heq]
  refine locallyBrownianIntegrable_finset_sum' Finset.univ _ fun α _ ↦ ?_
  exact locallyBrownianIntegrable_continuousOn_comp_mul_on hU
    (hDF_cont.clm_apply continuousOn_const) hX_ad hX_cont hX_mem (hσ (coordCLM' e α))

/-- All-time open-domain `LocallyBrownianIntegrable` chain rule when `X` stays in `U` for all
`t : ℝ≥0` `P`-almost surely. -/
theorem locallyBrownianIntegrable_fderiv_comp_mul_on_all_time {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → E} {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hσ : ∀ L : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω)) (predictableLeftSample X s ω)) := by
  classical
  let e := Module.finBasis ℝ E
  have hDF_cont : ContinuousOn (fderiv ℝ F) U := continuousOn_fderiv_of_contDiffOn hU hF
  have heq : (fun s ω ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω)) (predictableLeftSample X s ω)) =
      fun s ω ↦ ∑ α : Fin (Module.finrank ℝ E),
        U.indicator (fun x ↦ fderiv ℝ F x (e α)) (predictableLeftSample X s ω) *
          coordCLM' e α (σ s ω) := by
    ext s ω; by_cases hx : predictableLeftSample X s ω ∈ U
    · rw [indicator_of_mem hx]
      conv_lhs => rw [← sum_coordCLM_smul' e (σ s ω)]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm, indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact (Finset.sum_eq_zero fun α _ ↦ by rw [indicator_of_notMem hx, zero_mul]).symm
  rw [heq]
  refine locallyBrownianIntegrable_finset_sum' Finset.univ _ fun α _ ↦ ?_
  exact locallyBrownianIntegrable_continuousOn_comp_mul_all_time hU
    (hDF_cont.clm_apply continuousOn_const) hX_ad hX_cont hX_mem (hσ (coordCLM' e α))

end ProbabilityTheory

end OpenDomainLocalIntegrability

/-! ### Section 2: Open-domain `C²(U, ℝ)` Fréchet Itô formulas -/

section OpenDomainFrechetIto

private lemma localItoIntegral_indicator_eq_of_eqOn_open_frechet
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {X σ : ℝ≥0 → Ω → E}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {U V : Set E} (hV_open : IsOpen V) (hVU : V ⊆ U)
    {F g : E → ℝ} (hg_c2 : ContDiff ℝ 2 g) (hg_eq : ∀ x ∈ V, g x = F x)
    {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ L : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ s ω)))
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω')) (predictableLeftSample X s ω')) s)) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ V) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun x ↦ fderiv ℝ F x (σ s ω')) (predictableLeftSample X s ω')) s) t ω =
      hW.localItoIntegral
        (fun s ω' ↦ fderiv ℝ g (predictableLeftSample X s ω') (σ s ω')) t ω := by
  classical
  have hHg := locallyBrownianIntegrable_fderiv_comp_mul hg_c2 hX_ad hX_cont hσ
  filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hsub hzero hmemV
  have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ fderiv ℝ F x (σ s ω')) (predictableLeftSample X s ω')) s) -
      fun s ω' ↦ fderiv ℝ g (predictableLeftSample X s ω') (σ s ω')) t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hxV : X s ω ∈ V := hmemV s hsT
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        indicator_of_mem hsT, indicator_of_mem (hVU hxV),
        fderiv_eq_of_eqOn_isOpen hV_open hg_eq hxV, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section OpenDomainIto

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Open-domain `C²(U, ℝ)` Fréchet Itô formula** (`ContDiffOn ℝ 2 F U`, `IsOpen U`) on a
finite-dimensional real normed space `E` and raw filtration `ℱ`: simultaneous `P`-almost-sure
identity for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_frechet
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω')) (predictableLeftSample X s ω')) s) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  let e := Module.finBasis ℝ E
  have hHF (i : ι) :=
    locallyBrownianIntegrable_fderiv_comp_mul_on hU hF hX_ad hX_cont hX_mem (hσ i)
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (X t ω) - F (X 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hX_mem] with _ hcX hmem
    exact (hF.continuousOn.comp hcX.continuousOn
      fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
            (predictableLeftSample X s ω')) s) t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral
        (hcB i) (hHF i)] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ ↦ hω i
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω) +
      (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω))
      (Iic T) nnvolume := by
    have hDF_cont := continuousOn_fderiv_of_contDiffOn hU hF
    have hD2F_cont := continuousOn_fderiv_two_of_contDiffOn hU hF
    filter_upwards [hX_cont, hX_mem, hb, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun α ↦
        (hσ i (coordCLM' e α)).ae_memLp] with ω hcX hmem hbω hσ_lp
    have hmap : MapsTo (fun s ↦ X s ω) (Icc 0 T) U := fun s hs ↦ hmem s hs.2
    obtain ⟨h1, h2⟩ := integrableOn_frechet_ito_drift
      (hDF_cont.comp hcX.continuousOn hmap) (hD2F_cont.comp hcX.continuousOn hmap) hbω
      fun i L ↦ by
        have hL : L = ∑ α : Fin (Module.finrank ℝ E), L (e α) • coordCLM' e α := by
          ext v; conv_lhs => rw [← sum_coordCLM_smul' e v]
          simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
            Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
        have heq_f : (fun s ↦ L (σ i s ω)) =
            fun s ↦ ∑ α : Fin (Module.finrank ℝ E), L (e α) * coordCLM' e α (σ i s ω) := by
          ext s; conv_lhs => rw [hL]
          simp [smul_eq_mul]
        rw [heq_f]
        refine memLp_finsetSum _ fun α _ ↦ ?_
        have hlp' : MemLp (fun s ↦ coordCLM' e α (σ i s ω)) 2 (nnvolume.restrict (Ioc 0 T)) := by
          simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσ_lp i α T
        exact hlp'.const_mul _
    exact h1.add h2
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
        ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ (Iic T).indicator (fun _ ↦
            U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
              (predictableLeftSample X s ω')) s) t ω +
        ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem,
      ae_all_iff.mpr fun n ↦ hB.ito_formula_contDiff_frechet hcB (hgn_c2 n)
        hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
        localItoIntegral_indicator_eq_of_eqOn_open_frechet
          (hB.coord_isFilteredPreBrownianReal i) (hcB i) (hWn_open n) (hWn_sub n)
          (hgn_c2 n) (hgn_eq n) ht hX_ad hX_cont (hσ i) (hHF i)]
      with ω hcX hmem hgn_ito hloc
    have hK_cpct : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hcX.continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion U)
      (isOpen_openExhaustion U) fun x ⟨s, hs, hxs⟩ ↦
        Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkS) hxk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le)] at h1
    have hsum_loc : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ (g_n n) (predictableLeftSample X s ω') (σ i s ω')) t ω) =
        ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ (Iic T).indicator (fun _ ↦
            U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
              (predictableLeftSample X s ω')) s) t ω :=
      Finset.sum_congr rfl fun i _ ↦ (hloc n i hmemW).symm
    rw [hsum_loc] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    have hxW := hmemW s (hs.trans ht)
    rw [fderiv_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hxW,
      fderiv_two_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hxW]
  exact ae_forall_Iic_of_rat_and_T hcont_F (ae_continuousOn_frechet_ito_rhs hMc hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le)
    fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_frechet` where `X` appears
directly inside each local Itô integral. -/
theorem ito_formula_contDiffOn_frechet_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω')) (X s ω')) s) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  let e := Module.finBasis ℝ E
  have hDF_cont := continuousOn_fderiv_of_contDiffOn hU hF
  have hcongr (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
            (predictableLeftSample X s ω')) s) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω')) (X s ω')) s) := by
    have hp : IsStronglyPredictable ℱ (fun s ω ↦ (Iic T).indicator
        (fun _ ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω)) (X s ω)) s) := by
      have heq : (fun s ω ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω)) (X s ω)) s) =
          fun s ω ↦ ∑ α : Fin (Module.finrank ℝ E), (Iic T).indicator (fun _ ↦
            U.indicator (fun x ↦ fderiv ℝ F x (e α)) (X s ω) * coordCLM' e α (σ i s ω)) s := by
        ext s ω; by_cases hs : s ≤ T
        · simp only [indicator_of_mem (show s ∈ Iic T from hs)]
          by_cases hx : X s ω ∈ U
          · rw [indicator_of_mem hx]
            conv_lhs => rw [← sum_coordCLM_smul' e (σ i s ω)]
            simp only [map_sum, map_smul, smul_eq_mul, mul_comm, indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            exact (Finset.sum_eq_zero fun α _ ↦ by rw [indicator_of_notMem hx, zero_mul]).symm
        · simp only [indicator_of_notMem (show s ∉ Iic T from hs), Finset.sum_const_zero]
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_
      have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
          U.indicator (fun x ↦ fderiv ℝ F x (e α)) (X p.1 p.2) *
            coordCLM' e α (σ i p.1 p.2)) :=
        (((measurable_indicator_of_isOpen_continuousOn_banach hU
          (hDF_cont.clm_apply continuousOn_const)).comp
            hX_pred.measurable).stronglyMeasurable).mul
          (hσ i (coordCLM' e α)).isStronglyPredictable
      have hind_eq : (fun p : ℝ≥0 × Ω ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (e α)) (X p.1 p.2) *
            coordCLM' e α (σ i p.1 p.2)) p.1) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦
            U.indicator (fun x ↦ fderiv ℝ F x (e α)) (X p.1 p.2) *
              coordCLM' e α (σ i p.1 p.2)) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs]
      exact hind_eq ▸ hsm.indicator (measurableSet_predictable_Iic_prod_univ ℱ T)
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (locallyBrownianIntegrable_fderiv_comp_mul_on hU hF hX_ad hX_cont hX_mem (hσ i)) hp
      fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_contDiffOn_frechet hcB hU hF hX_ad hX_cont hX_mem hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have heq_sum : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
      (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) s) t ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω')) (X s ω')) s) t ω :=
    Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← heq_sum]; exact hito t ht

/-- All-time open-domain `C²(U, ℝ)` Fréchet Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`) when `X`
remains in `U` for all `t : ℝ≥0` `P`-almost surely. -/
theorem ito_formula_contDiffOn_frechet_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  classical
  have hN_on (N : ℕ) (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0),
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        (Iic (N : ℝ≥0)).indicator (fun _ ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) s) t ω =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) t ω := by
    have h1 := locallyBrownianIntegrable_fderiv_comp_mul_on hU hF (T := (N : ℝ≥0))
      hX_ad hX_cont (hX_mem.mono fun _ h t _ ↦ h t) (hσ i)
    have h2 := locallyBrownianIntegrable_fderiv_comp_mul_on_all_time hU hF
      hX_ad hX_cont hX_mem (hσ i)
    have h_ae (t : ℝ≥0) : ∀ᵐ ω ∂P, t ≤ (N : ℝ≥0) →
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
          (Iic (N : ℝ≥0)).indicator (fun _ ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
            (predictableLeftSample X s ω')) s) t ω =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
          U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
            (predictableLeftSample X s ω')) t ω := by
      filter_upwards [((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist
          (hcB i) h1 h2).ae_eq_eval t,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_zero_on_event_ae
          (hcB i) (h1.sub h2) t] with ω hsub hzero htN
      have h0 := hzero fun s hs ↦ by
        simp only [Pi.sub_apply, indicator_of_mem (show s ∈ Iic (N : ℝ≥0) from hs.2.trans htN),
          sub_self]
      dsimp only [Pi.sub_apply] at hsub; linarith
    exact ae_forall_Iic_of_rat_and_T
      (((hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral
        (hcB i) h1).mono fun _ h ↦ h.continuousOn)
      (((hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral
        (hcB i) h2).mono fun _ h ↦ h.continuousOn)
      ((h_ae (N : ℝ≥0)).mono fun _ h ↦ h le_rfl) ((h_ae 0).mono fun _ h ↦ h zero_le)
      fun q hq ↦ (h_ae ⟨q, hq.1⟩).mono fun _ h ↦ h (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
      hB.ito_formula_contDiffOn_frechet hcB hU hF (T := (N : ℝ≥0)) hX_ad hX_cont
        (hX_mem.mono fun _ h t _ ↦ h t) hσ (hb (N : ℝ≥0))
        fun L ↦ (hX L).mono fun _ h t _ ↦ h t,
      ae_all_iff.mpr fun N : ℕ ↦ ae_all_iff.mpr (hN_on N)] with ω hito hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  have htN : t ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp hle
  have h := hito N t htN
  have heq_sum : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        (Iic (N : ℝ≥0)).indicator (fun _ ↦ U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) s) t ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        U.indicator (fun x ↦ fderiv ℝ F x (σ i s ω'))
          (predictableLeftSample X s ω')) t ω :=
    Finset.sum_congr rfl fun i _ ↦ hN N i t htN
  rwa [heq_sum] at h

end OpenDomainIto

end ProbabilityTheory.IsFilteredIndepPreBrownian

end OpenDomainFrechetIto

/-! ### Section 3: Norm-squared, bilinear product rule, and `[Nontrivial]` witnesses -/

section ApplicationsAndWitnesses

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section Applications

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Multidimensional norm-squared Itô identity**: applying `ito_formula_contDiff_frechet` to
`x ↦ ‖x‖ ^ 2` on a finite-dimensional real inner product space `E`. -/
theorem ito_norm_sq_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℝ≥0} {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ^ 2 - ‖X 0 ω‖ ^ 2 =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * ⟪predictableLeftSample X s ω', σ i s ω'⟫_ℝ) t ω +
      ∫ s in Iic t, (2 * ⟪X s ω, b s ω⟫_ℝ + ∑ i : ι, ‖σ i s ω‖ ^ 2) ∂nnvolume := by
  have hF : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := ContDiff.norm_sq ℝ contDiff_id
  have hd1 (x v : E) : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
    rw [fderiv_norm_sq_apply]; simp
  have hd2 (x v w : E) :
      fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v w = 2 * ⟪v, w⟫_ℝ := by
    have hf : (fderiv ℝ fun y : E ↦ ‖y‖ ^ 2) =
        ⇑(2 • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) := fderiv_norm_sq
    rw [hf, ContinuousLinearMap.fderiv]
    simp only [two_smul, add_apply]; rw [innerSL_apply_apply]; ring
  filter_upwards [hB.ito_formula_contDiff_frechet hcB hF hX_ad hX_cont hσ hb hX] with ω hito t ht
  have h := hito t ht
  simp_rw [hd1, hd2] at h
  refine h.trans (congrArg₂ (· + ·) rfl (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_))
  rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]; ring

/-- **Multidimensional bilinear stochastic integration by parts**: applying
`ito_formula_contDiff_frechet` on `E₁ × E₂` to a continuous bilinear form
`Bilin : E₁ →L[ℝ] E₂ →L[ℝ] ℝ`. -/
theorem ito_bilinear_product_rule {E₁ E₂ : Type*}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (Bilin : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {T : ℝ≥0}
    {X bX : ℝ≥0 → Ω → E₁} {σX : ι → ℝ≥0 → Ω → E₁}
    {Y bY : ℝ≥0 → Ω → E₂} {σY : ι → ℝ≥0 → Ω → E₂}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : ∀ (i : ι) (L : E₁ →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σX i s ω)))
    (hσY : ∀ (i : ι) (L : E₂ →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σY i s ω)))
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ L : E₁ →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σX i s ω')) t ω +
      ∫ s in Iic t, L (bX s ω) ∂nnvolume)
    (hY : ∀ L : E₂ →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (Y t ω) = L (Y 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σY i s ω')) t ω +
      ∫ s in Iic t, L (bY s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Bilin (X t ω) (Y t ω) - Bilin (X 0 ω) (Y 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ Bilin (predictableLeftSample X s ω') (σY i s ω') +
          Bilin (σX i s ω') (predictableLeftSample Y s ω')) t ω +
      ∫ s in Iic t, (Bilin (X s ω) (bY s ω) + Bilin (bX s ω) (Y s ω) +
        ∑ i : ι, Bilin (σX i s ω) (σY i s ω)) ∂nnvolume := by
  let F : E₁ × E₂ → ℝ := fun p ↦ Bilin p.1 p.2
  have hF : ContDiff ℝ 2 F := Bilin.isBoundedBilinearMap.contDiff
  let DF_clm (p : E₁ × E₂) : (E₁ × E₂) →L[ℝ] ℝ :=
    (Bilin p.1).comp (ContinuousLinearMap.snd ℝ E₁ E₂) +
      (Bilin.flip p.2).comp (ContinuousLinearMap.fst ℝ E₁ E₂)
  have hDF (p : E₁ × E₂) : HasFDerivAt F (DF_clm p) p := by
    refine (Bilin.isBoundedBilinearMap.hasFDerivAt p).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rw [Bilin.isBoundedBilinearMap.deriv_apply]
    simp [DF_clm]
  have hDF_eq (p : E₁ × E₂) : fderiv ℝ F p = DF_clm p := (hDF p).fderiv
  let D2F_clm : (E₁ × E₂) →L[ℝ] ((E₁ × E₂) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ ℝ).flip
        (ContinuousLinearMap.snd ℝ E₁ E₂)).comp
        (Bilin.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ ℝ).flip
        (ContinuousLinearMap.fst ℝ E₁ E₂)).comp
        (Bilin.flip.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  have hD2F (p : E₁ × E₂) : fderiv ℝ (fderiv ℝ F) p = D2F_clm := by
    rw [show fderiv ℝ F = DF_clm from funext hDF_eq]
    have heq : (DF_clm : E₁ × E₂ → (E₁ × E₂) →L[ℝ] ℝ) = D2F_clm := by
      refine funext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
      simp [DF_clm, D2F_clm]
    rw [heq, ContinuousLinearMap.fderiv]
  have hXY_ad : Adapted ℱ (fun t ω ↦ (X t ω, Y t ω)) := fun t ↦ (hX_ad t).prodMk (hY_ad t)
  have hXY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω, Y t ω)) := by
    filter_upwards [hX_cont, hY_cont] with _ h1 h2; exact h1.prodMk h2
  have hσXY (i : ι) (L : E₁ × E₂ →L[ℝ] ℝ) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σX i s ω, σY i s ω)) := by
    let L₁ : E₁ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
    let L₂ : E₂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ E₁ E₂)
    have heq : (fun s ω ↦ L (σX i s ω, σY i s ω)) =
        (fun s ω ↦ L₁ (σX i s ω)) + fun s ω ↦ L₂ (σY i s ω) := by
      ext s ω; simp [L₁, L₂, ← L.map_add]
    rw [heq]; exact (hσX i L₁).add (hσY i L₂)
  have hbXY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (bX s ω, bY s ω)) (Iic T) nnvolume := by
    filter_upwards [hbX, hbY] with _ hx hy; exact hx.prodMk hy
  have hXY (L : E₁ × E₂ →L[ℝ] ℝ) : ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω, Y t ω) = L (X 0 ω, Y 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σX i s ω', σY i s ω')) t ω +
      ∫ s in Iic t, L (bX s ω, bY s ω) ∂nnvolume := by
    let L₁ : E₁ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
    let L₂ : E₂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ E₁ E₂)
    have hadd_i (i : ι) := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_add_indist
      (hcB i) (hσX i L₁) (hσY i L₂)
    filter_upwards [hX L₁, hY L₂, hbX, hbY, ae_all_iff.mpr hadd_i]
      with ω hXω hYω hbXω hbYω hadd t ht
    have hL_pair (a : E₁) (b : E₂) : L (a, b) = L₁ a + L₂ b := by
      simp [L₁, L₂, ← L.map_add]
    have hint : ∫ s in Iic t, L (bX s ω, bY s ω) ∂nnvolume =
        (∫ s in Iic t, L₁ (bX s ω) ∂nnvolume) + ∫ s in Iic t, L₂ (bY s ω) ∂nnvolume := by
      simp_rw [hL_pair]
      exact integral_add (IntegrableOn.mono_set (L₁.integrable_comp hbXω) (Iic_subset_Iic.mpr ht))
        (IntegrableOn.mono_set (L₂.integrable_comp hbYω) (Iic_subset_Iic.mpr ht))
    have hsum_i : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σX i s ω', σY i s ω')) t ω) =
        (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ L₁ (σX i s ω')) t ω) +
        (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ L₂ (σY i s ω')) t ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_f : (fun s ω' ↦ L (σX i s ω', σY i s ω')) =
          (fun s ω' ↦ L₁ (σX i s ω')) + fun s ω' ↦ L₂ (σY i s ω') := by
        ext s ω'; exact hL_pair _ _
      rw [heq_f]; exact hadd i t
    rw [hL_pair, hL_pair, hXω t ht, hYω t ht, hint, hsum_i]; ring
  have hpred_fst (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        fderiv ℝ F (predictableLeftSample (fun u ω'' ↦ (X u ω'', Y u ω'')) s ω')
          (σX i s ω', σY i s ω')) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        Bilin (predictableLeftSample X s ω') (σY i s ω') +
          Bilin (σX i s ω') (predictableLeftSample Y s ω')) := by
    have h_p1 : LocallyBrownianIntegrable ℱ P (fun s ω' ↦
        fderiv ℝ F (predictableLeftSample (fun u ω'' ↦ (X u ω'', Y u ω'')) s ω')
          (σX i s ω', σY i s ω')) :=
      locallyBrownianIntegrable_fderiv_comp_mul hF hXY_ad hXY_cont (hσXY i)
    have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
    have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
    have h_p2 : IsStronglyPredictable ℱ (fun s ω' ↦
        Bilin (predictableLeftSample X s ω') (σY i s ω') +
          Bilin (σX i s ω') (predictableLeftSample Y s ω')) := by
      let e₁ := Module.finBasis ℝ E₁
      let e₂ := Module.finBasis ℝ E₂
      have heq : (fun s ω' ↦ Bilin (predictableLeftSample X s ω') (σY i s ω') +
            Bilin (σX i s ω') (predictableLeftSample Y s ω')) =
          fun s ω' ↦
            (∑ α, (Bilin.flip (e₂ α)) (predictableLeftSample X s ω') *
              coordCLM' e₂ α (σY i s ω')) +
            (∑ β, (Bilin (e₁ β)) (predictableLeftSample Y s ω') *
              coordCLM' e₁ β (σX i s ω')) := by
        ext s ω'; congr 1
        · conv_lhs => rw [← sum_coordCLM_smul' e₂ (σY i s ω')]
          simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · conv_lhs => rw [← sum_coordCLM_smul' e₁ (σX i s ω')]
          simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum,
            FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_).add
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun β _ ↦ ?_)
      · exact (((Bilin.flip (e₂ α)).continuous.stronglyMeasurable.comp_measurable
          hpredX.measurable).mul (hσY i (coordCLM' e₂ α)).isStronglyPredictable)
      · exact (((Bilin (e₁ β)).continuous.stronglyMeasurable.comp_measurable
          hpredY.measurable).mul (hσX i (coordCLM' e₁ β)).isStronglyPredictable)
    refine (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i) h_p1 h_p2
      fun _ ↦ by
        filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        refine .of_forall fun s ↦ ?_
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω'' ↦ (X u ω'', Y u ω''))
          (hcX.prodMk hcY) s, predictableLeftSample_eq_of_continuous hcX s,
          predictableLeftSample_eq_of_continuous hcY s, hDF_eq]
        simp [DF_clm]
  filter_upwards [hB.ito_formula_contDiff_frechet hcB hF hXY_ad hXY_cont hσXY hbXY hXY,
    ae_all_iff.mpr hpred_fst] with ω hito hpr t ht
  have h := hito t ht
  have hsum_pr : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
      (fun s ω' ↦ fderiv ℝ F (predictableLeftSample (fun u ω'' ↦ (X u ω'', Y u ω'')) s ω')
        (σX i s ω', σY i s ω')) t ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ Bilin (predictableLeftSample X s ω') (σY i s ω') +
          Bilin (σX i s ω') (predictableLeftSample Y s ω')) t ω :=
    Finset.sum_congr rfl fun i _ ↦ hpr i t
  rw [hsum_pr] at h
  refine h.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_))
  rw [hDF_eq, hD2F]
  simp only [DF_clm, D2F_clm, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end Applications

end ProbabilityTheory.IsFilteredIndepPreBrownian

namespace ProbabilityTheory

/-- **Positive `[Nontrivial]` 2D Euclidean Brownian witness** under standard Lean axioms: on the
canonical 2D product Wiener space `(Fin 2 → ℕ → C(unitInterval, ℝ), piGluedWienerMeasure (Fin 2))`,
`X_t = ∑ i, B_i(t) e_i` satisfies every hypothesis of `ito_formula_contDiff_frechet` and
`ito_norm_sq_eq`, yielding `‖X_t‖² = ∑ i, ∫₀^t 2 B_i(s) dB_i(s) + 2 t` for all `t ≤ 1` and
`E[‖X_1‖²] = 2`. -/
theorem exists_nontrivial_frechetIto_euclideanBrownian_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), ‖X t ω‖ ^ 2 =
        ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ 2 * B i s ω') t ω + 2 * (t : ℝ)) ∧
      ∫ ω, ‖X 1 ω‖ ^ 2 ∂P = 2 := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure (Fin 2)
  let hm : ∀ u, StronglyMeasurable (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) :=
    fun u ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) hm
  let B := piGluedWienerProcess (Fin 2)
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)
  let E := EuclideanSpace ℝ (Fin 2)
  let eᵢ (i : Fin 2) : E := EuclideanSpace.single i (1 : ℝ)
  let X (t : ℝ≥0) (ω : Ω) : E := ∑ i : Fin 2, B i t ω • eᵢ i
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_gluedWienerProcess (ω i)).smul continuous_const
  have hX_ad : Adapted ℱ X := fun t ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    (((hB.coord_isFilteredPreBrownianReal i).adapted t).smul_const (eᵢ i))
  have hσ : ∀ (i : Fin 2) (L : E →L[ℝ] ℝ),
      LocallyBrownianIntegrable ℱ P (fun _ _ ↦ L (eᵢ i)) := fun i L ↦
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ L (eᵢ i))).mpr
      stronglyMeasurable_const
  have hb : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ (0 : E)) (Iic (1 : ℝ≥0)) nnvolume :=
    .of_forall fun _ ↦ integrableOn_zero
  have hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), L (X t ω) = L (X 0 ω) +
      ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun _ _ ↦ L (eᵢ i)) t ω +
      ∫ _ in Iic t, L 0 ∂nnvolume := fun L ↦ by
    have hconst (i : Fin 2) := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_const_indist
      (hcB i) (stronglyMeasurable_const (b := L (eᵢ i)))
    filter_upwards [ae_all_iff.mpr hconst] with ω hc t _
    have hX0 : X 0 ω = 0 := by simp [X, B, piGluedWienerProcess_apply, gluedWienerProcess_zero]
    rw [hX0, map_zero, zero_add, integral_zero, add_zero]
    simp only [X, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i t, show B i 0 ω = 0 from gluedWienerProcess_zero (ω i), sub_zero, mul_comm]
  have hito := ProbabilityTheory.IsFilteredIndepPreBrownian.ito_norm_sq_eq hB hcB (T := 1)
    (σ := fun i _ _ ↦ eᵢ i) (b := fun _ _ ↦ (0 : E)) hX_ad (.of_forall hX_cont) hσ hb hX
  have hX_inner (s : ℝ≥0) (ω : Ω) (i : Fin 2) : ⟪X s ω, eᵢ i⟫_ℝ = B i s ω := by
    have ho : Orthonormal ℝ eᵢ := EuclideanSpace.orthonormal_single
    dsimp only [X]
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [ho.2 hji, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq, ho.1 i]
    ring
  have he_norm (i : Fin 2) : ‖eᵢ i‖ ^ 2 = 1 := by
    have ho : Orthonormal ℝ eᵢ := EuclideanSpace.orthonormal_single
    rw [ho.1 i, one_pow]
  have hcongr (i : Fin 2) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * ⟪predictableLeftSample X s ω', eᵢ i⟫_ℝ) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦ 2 * B i s ω') := by
    have hpred_eq : predictableLeftSample (B i) = B i := by
      ext s ω'
      exact predictableLeftSample_eq_of_continuous (continuous_gluedWienerProcess (ω' i)) s
    have hBi_pred : IsStronglyPredictable ℱ (B i) := by
      rw [← hpred_eq]
      exact isStronglyPredictable_predictableLeftSample fun t ↦
        ((hB.coord_isFilteredPreBrownianReal i).adapted t).stronglyMeasurable
    have h2Bi_pred : IsStronglyPredictable ℱ (fun s ω' ↦ 2 * B i s ω') :=
      stronglyMeasurable_const.mul hBi_pred
    have hF_loc : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ 2 * ⟪predictableLeftSample X s ω', eᵢ i⟫_ℝ) := by
      have hF : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := ContDiff.norm_sq ℝ contDiff_id
      have hloc := locallyBrownianIntegrable_fderiv_comp_mul hF
        hX_ad (.of_forall hX_cont) (hσ i)
      simpa only [fderiv_norm_sq_apply, two_smul, add_apply, innerSL_apply_apply,
        real_inner_comm, ← two_mul] using hloc
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      hF_loc h2Bi_pred fun _ ↦ .of_forall fun ω' ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (hX_cont ω') s, hX_inner]
  have hnorm_id : ∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), ‖X t ω‖ ^ 2 =
      ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * B i s ω') t ω + 2 * (t : ℝ) := by
    filter_upwards [hito, ae_all_iff.mpr hcongr] with ω hito_ω hcongr_ω t ht
    have hX0 : X 0 ω = 0 := by simp [X, B, piGluedWienerProcess_apply, gluedWienerProcess_zero]
    have h := hito_ω t ht
    rw [hX0, norm_zero, zero_pow two_ne_zero, sub_zero] at h
    have hsum_congr : (∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * ⟪predictableLeftSample X s ω', eᵢ i⟫_ℝ) t ω) =
        ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ 2 * B i s ω') t ω :=
      Finset.sum_congr rfl fun i _ ↦ hcongr_ω i t
    have hdrift : (∫ s in Iic t, (2 * ⟪X s ω, (0 : E)⟫_ℝ +
        ∑ i : Fin 2, ‖eᵢ i‖ ^ 2) ∂nnvolume) = 2 * (t : ℝ) := by
      simp_rw [inner_zero_right, mul_zero, zero_add, he_norm, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, integral_Iic_eq_Ioc', setIntegral_const,
        smul_eq_mul, measureReal_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      norm_num; ring
    rwa [hsum_congr, hdrift] at h
  have hE : ∫ ω, ‖X 1 ω‖ ^ 2 ∂P = 2 := by
    have hsq (ω : Ω) : ‖X 1 ω‖ ^ 2 = ∑ i : Fin 2, (B i 1 ω) ^ 2 := by
      have h_inner (i : Fin 2) : ⟪eᵢ i, X 1 ω⟫_ℝ = B i 1 ω := by
        rw [real_inner_comm, hX_inner 1 ω i]
      calc ‖X 1 ω‖ ^ 2
          = ⟪∑ i : Fin 2, B i 1 ω • eᵢ i, X 1 ω⟫_ℝ := (real_inner_self_eq_norm_sq (X 1 ω)).symm
        _ = ∑ i : Fin 2, B i 1 ω * ⟪eᵢ i, X 1 ω⟫_ℝ := by
            rw [sum_inner]; simp_rw [real_inner_smul_left]
        _ = ∑ i : Fin 2, (B i 1 ω) ^ 2 := by
            simp_rw [h_inner]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hsq]
    have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩
    have h_law (i : Fin 2) : HasLaw (B i 1) (gaussianReal 0 1) P := by
      simpa using (hB.coord_isFilteredPreBrownianReal i).hasLaw_eval 1
    have h_lp (i : Fin 2) : MemLp (B i 1) 2 P :=
      ((hB.coord_isFilteredPreBrownianReal i).memLp_itoIntegral (hcB i) h1_bi 1).ae_eq
        (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_one_indist (hcB i)).ae_eq_eval 1)
    have hi_int (i : Fin 2) : Integrable (fun ω ↦ (B i 1 ω) ^ 2) P :=
      (h_lp i).integrable_sq
    rw [integral_finsetSum _ fun i _ ↦ hi_int i]
    have hcoord (i : Fin 2) : ∫ ω, (B i 1 ω) ^ 2 ∂P = 1 := by
      have hm0 := (hB.coord_isFilteredPreBrownianReal i).integral_eval 1
      have hvar := (h_law i).variance_eq
      rw [variance_id_gaussianReal, NNReal.coe_one, variance_eq_sub (h_lp i)] at hvar
      simpa [hm0] using hvar
    simp [hcoord]
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, X, inferInstance, hX_cont, hnorm_id, hE⟩

/-- **Sharpness witness**: on the canonical 2D Euclidean Brownian motion `(X, B)` with
`F(x) = ‖x‖²`, the first-order Fréchet identity without the second-order Hessian correction
`(1 / 2) * ∑ i, D²F(X_s)(σ_i, σ_i)` fails almost surely at `t = 1`. -/
theorem not_frechetIto_without_secondOrder_correction :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (σ : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
      ContDiff ℝ 2 F ∧
      Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin 2) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω))) ∧
      (∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0),
        L (X t ω) = L (X 0 ω) +
          ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ L (σ i s ω')) t ω + ∫ _ in Iic t, L 0 ∂nnvolume) ∧
      ¬ (∀ᵐ ω ∂P, F (X 1 ω) - F (X 0 ω) =
        ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) 1 ω +
        ∫ s in Iic (1 : ℝ≥0), fderiv ℝ F (X s ω) 0 ∂nnvolume) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure (Fin 2)
  let hm : ∀ u, StronglyMeasurable (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) :=
    fun u ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) hm
  let B := piGluedWienerProcess (Fin 2)
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)
  let E := EuclideanSpace ℝ (Fin 2)
  let eᵢ (i : Fin 2) : E := EuclideanSpace.single i (1 : ℝ)
  let X (t : ℝ≥0) (ω : Ω) : E := ∑ i : Fin 2, B i t ω • eᵢ i
  let σ : Fin 2 → ℝ≥0 → Ω → E := fun i _ _ ↦ eᵢ i
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_gluedWienerProcess (ω i)).smul continuous_const
  have hX_ad : Adapted ℱ X := fun t ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    (((hB.coord_isFilteredPreBrownianReal i).adapted t).smul_const (eᵢ i))
  have hσ : ∀ (i : Fin 2) (L : E →L[ℝ] ℝ),
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)) := fun i L ↦
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ L (eᵢ i))).mpr
      stronglyMeasurable_const
  have hb : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ (0 : E)) (Iic (1 : ℝ≥0)) nnvolume :=
    .of_forall fun _ ↦ integrableOn_zero
  have hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), L (X t ω) = L (X 0 ω) +
      ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ _ in Iic t, L 0 ∂nnvolume := fun L ↦ by
    have hconst (i : Fin 2) := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_const_indist
      (hcB i) (stronglyMeasurable_const (b := L (eᵢ i)))
    filter_upwards [ae_all_iff.mpr hconst] with ω hc t _
    have hX0 : X 0 ω = 0 := by simp [X, B, piGluedWienerProcess_apply, gluedWienerProcess_zero]
    rw [hX0, map_zero, zero_add, integral_zero, add_zero]
    simp only [X, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i t, show B i 0 ω = 0 from gluedWienerProcess_zero (ω i), sub_zero, mul_comm]
  have hF : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := ContDiff.norm_sq ℝ contDiff_id
  have he_norm (i : Fin 2) : ‖eᵢ i‖ ^ 2 = 1 := by
    have ho : Orthonormal ℝ eᵢ := EuclideanSpace.orthonormal_single
    rw [ho.1 i, one_pow]
  have hito := ProbabilityTheory.IsFilteredIndepPreBrownian.ito_norm_sq_eq hB hcB (T := 1)
    (σ := σ) (b := fun _ _ ↦ (0 : E)) hX_ad (.of_forall hX_cont) hσ hb hX
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, X, σ, hF, hX_ad, hX_cont, hσ, hX, ?_⟩
  intro hfalse
  have hcontra : ∀ᵐ ω ∂P, (2 : ℝ) = 0 := by
    filter_upwards [hfalse, hito] with ω hfω hiω
    have hX0 : X 0 ω = 0 := by simp [X, B, piGluedWienerProcess_apply, gluedWienerProcess_zero]
    have h2 := hiω 1 le_rfl
    rw [hX0, norm_zero, zero_pow two_ne_zero, sub_zero] at h2
    have hdrift2 : (∫ s in Iic (1 : ℝ≥0), (2 * ⟪X s ω, (0 : E)⟫_ℝ +
        ∑ i : Fin 2, ‖σ i s ω‖ ^ 2) ∂nnvolume) = 2 := by
      simp_rw [σ, inner_zero_right, mul_zero, zero_add, he_norm, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, integral_Iic_eq_Ioc', setIntegral_const,
        smul_eq_mul, measureReal_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      norm_num
    have hf1 : ‖X 1 ω‖ ^ 2 - ‖X 0 ω‖ ^ 2 =
        ∑ i : Fin 2, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ fderiv ℝ (fun x : E ↦ ‖x‖ ^ 2)
            (predictableLeftSample X s ω') (σ i s ω')) 1 ω +
        ∫ s in Iic (1 : ℝ≥0), fderiv ℝ (fun x : E ↦ ‖x‖ ^ 2) (X s ω) 0 ∂nnvolume := hfω
    rw [hX0, norm_zero, zero_pow two_ne_zero, sub_zero] at hf1
    have hfω' : ‖X 1 ω‖ ^ 2 = ∑ i : Fin 2,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ 2 * ⟪predictableLeftSample X s ω', σ i s ω'⟫_ℝ) 1 ω := by
      simpa [fderiv_norm_sq_apply, σ] using hf1
    rw [hfω', hdrift2] at h2
    linarith
  obtain ⟨_, h20⟩ := hcontra.exists
  norm_num at h20

end ProbabilityTheory

end ApplicationsAndWitnesses

end
end
