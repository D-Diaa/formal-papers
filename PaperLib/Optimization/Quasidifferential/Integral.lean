module

public import PaperLib.Optimization.Quasidifferential.Selectors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quasidifferentials of Integral Functionals and Integral Max–Min Interchange

Quasidifferentiability of integral functionals on `VariationalAnalysis.PiecewiseContIcc` and exact
interchange of $L^2$ max–min optimization with timewise integration:

1. **Measurability and integrability of piecewise-continuous compositions**: Borel measurability of
   `PiecewiseContIcc.extend` (`PiecewiseContIcc.measurable_extend`) and `ContIcc.extend`, plus
   interval integrability of continuous compositions and inner products with bounded measurable
   selectors.
2. **Integral quasidifferentiability**:
   - Dominated-convergence criterion (`hasQuasidiffAt_integral_of_dominated`): requires only
     pointwise inner quasidifferentials `[V_m t, V_p t]`, Effros measurability of the trivial
     extensions, uniform fiber norm bounds, and dominated `IntervalIntegrable` difference quotients
     (no `HasAbsUnifQuasidiffOn` required).
   - Uniform local Lipschitz criterion (`hasQuasidiffAt_integral_of_lipschitz`): specializes
     domination to integrands continuous on `E × [a, b]` and uniformly locally Lipschitz near
     `ξ.extend t`.
   - Piecewise upper-continuous and everywhere upper-continuous theorems
     (`hasQuasidiffAt_integral_of_piecewiseUpperContinuous`, `hasQuasidiffAt_integral`), proving
     that `η ↦ ∫ t in a..b, φ (η.extend t) t` has quasidifferential
     `[integralDualSelectors V_m a b hab, integralDualSelectors V_p a b hab]`.
3. **Integral max–min interchange and steepest descent**:
   `sInf_integralLpSelectors_norm_add_sq_eq`,
   `sSup_sInf_integralLpSelectors_norm_add_sq_eq_integral`,
   `sSup_sInf_integralDualSelectors_norm_add_sq_eq_integral`, directional descent bounds
   `rightDirDeriv_integral_approx_le` and `rightDirDeriv_integral_descent_le`, and the
   non-vacuity witness `integral_abs_add_mul_witness` on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `VariationalAnalysis.PiecewiseContIcc.measurable_extend`,
  `VariationalAnalysis.ContIcc.measurable_extend`.
- `VariationalAnalysis.hasQuasidiffAt_integral_of_dominated`,
  `VariationalAnalysis.hasQuasidiffAt_integral_of_lipschitz`,
  `VariationalAnalysis.hasQuasidiffAt_integral_of_piecewiseUpperContinuous`,
  `VariationalAnalysis.hasQuasidiffAt_integral`.
- `VariationalAnalysis.sInf_integralLpSelectors_norm_add_sq_eq`,
  `VariationalAnalysis.sSup_sInf_integralLpSelectors_norm_add_sq_eq_integral`,
  `VariationalAnalysis.sSup_sInf_integralDualSelectors_norm_add_sq_eq_integral`,
  `VariationalAnalysis.rightDirDeriv_integral_approx_le`,
  `VariationalAnalysis.rightDirDeriv_integral_descent_le`,
  `VariationalAnalysis.integral_abs_add_mul_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Part 1: Measurability, Integrability, and Selector Extrema -/

section MeasurabilityAndExtrema

/-- Every `g : PiecewiseContIcc E a b hab` has Borel measurable extension `g.extend`. -/
lemma PiecewiseContIcc.measurable_extend {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {a b : ℝ} {hab : a < b}
    (g : PiecewiseContIcc E a b hab) : Measurable g.extend := by
  classical
  obtain ⟨S, hS, hcont⟩ := g.isRegulatedPiecewiseContOn_extend.2.1
  set T : Set ℝ := Set.Icc a b \ S
  have hT_meas : MeasurableSet T := measurableSet_Icc.diff hS.measurableSet
  have hcont_sub : Continuous (fun t : T ↦ g.extend t.1) :=
    continuousOn_iff_continuous_domRestrict.1 hcont
  intro A hA
  have hpre_T : MeasurableSet (g.extend ⁻¹' A ∩ T) := by
    have him : Subtype.val '' {t : T | g.extend t.1 ∈ A} = g.extend ⁻¹' A ∩ T := by
      ext t
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_inter_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨_, htT, htA, rfl⟩ ↦ ⟨htA, htT⟩, fun ⟨htA, htT⟩ ↦ ⟨t, htT, htA, rfl⟩⟩
    rw [← him]
    exact hT_meas.subtype_image (hcont_sub.measurable hA)
  have hpre_S : MeasurableSet (g.extend ⁻¹' A ∩ (Set.Icc a b ∩ S)) :=
    (hS.subset (Set.inter_subset_right.trans Set.inter_subset_right)).measurableSet
  have hpre_compl : MeasurableSet (g.extend ⁻¹' A ∩ (Set.Icc a b)ᶜ) := by
    by_cases h0 : (0 : E) ∈ A
    · have heq : g.extend ⁻¹' A ∩ (Set.Icc a b)ᶜ = (Set.Icc a b)ᶜ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h ↦ h.2, fun ht ↦ ⟨by rwa [g.extend_of_notMem ht], ht⟩⟩
      rw [heq]
      exact measurableSet_Icc.compl
    · have heq : g.extend ⁻¹' A ∩ (Set.Icc a b)ᶜ = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro htA ht
        rw [g.extend_of_notMem ht] at htA
        exact h0 htA
      rw [heq]
      exact MeasurableSet.empty
  have hsplit : g.extend ⁻¹' A =
      (g.extend ⁻¹' A ∩ T) ∪ (g.extend ⁻¹' A ∩ (Set.Icc a b ∩ S)) ∪
        (g.extend ⁻¹' A ∩ (Set.Icc a b)ᶜ) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff,
      Set.mem_compl_iff, T]
    by_cases ht : t ∈ Set.Icc a b
    · by_cases htS : t ∈ S <;> simp [ht, htS]
    · simp [ht]
  rw [hsplit]
  exact (hpre_T.union hpre_S).union hpre_compl

/-- Every `f : ContIcc E a b hab` has Borel measurable extension `f.extend`. -/
lemma ContIcc.measurable_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {a b : ℝ} {hab : a < b}
    (f : ContIcc E a b hab) : Measurable f.extend := by
  have heq : f.extend = (ContIcc.toPiecewise f).extend :=
    funext fun t ↦ (ContIcc.extend_toPiecewise f t).symm
  rw [heq]
  exact (ContIcc.toPiecewise f).measurable_extend

private lemma intervalIntegrable_piecewise_comp {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {φ : E → ℝ → ℝ}
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Icc a b))
    (η : PiecewiseContIcc E a b hab) :
    IntervalIntegrable (fun t ↦ φ (η.extend t) t) volume a b := by
  obtain ⟨S, hS, hcont⟩ := η.isRegulatedPiecewiseContOn_extend.2.1
  have hcomp_cont : ContinuousOn (fun t ↦ φ (η.extend t) t) (Set.Icc a b \ S) :=
    hφ_cont.comp (hcont.prodMk continuousOn_id) fun t ht ↦ ⟨Set.mem_univ _, ht.1⟩
  have hnotS : ∀ᵐ t ∂volume, t ∉ S := by
    rw [ae_iff]; simpa using hS.countable.measure_zero volume
  have hcongr : (Set.Icc a b \ S : Set ℝ) =ᵐ[volume] Set.Icc a b := by
    filter_upwards [hnotS] with t ht
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
  have haesm : AEStronglyMeasurable (fun t ↦ φ (η.extend t) t) (volume.restrict (Set.Icc a b)) := by
    rw [← Measure.restrict_congr_set hcongr]
    exact hcomp_cont.aestronglyMeasurable (measurableSet_Icc.diff hS.countable.measurableSet)
  set K : Set E := closure (η.extend '' Set.Icc a b)
  have hcomp_box : IsCompact (K ×ˢ Set.Icc a b) :=
    η.isRegulatedPiecewiseContOn_extend.isCompact_closure_image.prod isCompact_Icc
  have hbox_ne : (K ×ˢ Set.Icc a b).Nonempty :=
    ⟨(η.extend a, a), subset_closure (Set.mem_image_of_mem _ (left_mem_Icc.2 hab.le)),
      left_mem_Icc.2 hab.le⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hcomp_box.exists_isMaxOn hbox_ne
    (hφ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).norm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top haesm ‖φ p₀.1 p₀.2‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hp₀_max (Set.mk_mem_prod (subset_closure (Set.mem_image_of_mem _ ht)) ht)

private lemma isCompact_image_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} (hF : IsCompact F) (x : E) :
    IsCompact ((fun v : E ↦ ⟪v, x⟫_ℝ) '' F) :=
  hF.image (continuous_id.inner continuous_const)

private lemma bdd_image_inner_of_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} (hF : IsCompact F) (x : E) :
    BddAbove ((fun v : E ↦ ⟪v, x⟫_ℝ) '' F) ∧ BddBelow ((fun v : E ↦ ⟪v, x⟫_ℝ) '' F) :=
  ⟨(isCompact_image_inner hF x).bddAbove, (isCompact_image_inner hF x).bddBelow⟩

private lemma intervalIntegrable_inner_measurable_piecewise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b R : ℝ} (hab : a < b) {v : ℝ → E}
    (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ R)
    (g : PiecewiseContIcc E a b hab) :
    IntervalIntegrable (fun t ↦ ⟪v t, g.extend t⟫_ℝ) volume a b := by
  obtain ⟨Mg, hMg⟩ := g.isRegulatedPiecewiseContOn_extend.1.exists_norm_le
  have haesm : AEStronglyMeasurable (fun t ↦ ⟪v t, g.extend t⟫_ℝ)
      (volume.restrict (Set.Icc a b)) :=
    continuous_inner.comp_aestronglyMeasurable₂
      hv_meas.aestronglyMeasurable g.isRegulatedPiecewiseContOn_extend.aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top haesm (max R 0 * max Mg 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ‖⟪v t, g.extend t⟫_ℝ‖ ≤ ‖v t‖ * ‖g.extend t‖ := norm_inner_le_norm _ _
    _ ≤ max R 0 * max Mg 0 := mul_le_mul ((hv_bdd t ht).trans (le_max_left _ _))
        ((hMg _ (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)) (norm_nonneg _)
        (le_max_right _ _)

private lemma sSup_dual_eval_eq_integral_of_isEffrosMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b R : ℝ} {hab : a < b} {V : ℝ → Set E}
    (hne : ∀ t ∈ Set.Icc a b, (V t).Nonempty) (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (V t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V t else {(0 : E)}))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ v ∈ V t, ‖v‖ ≤ R)
    (g : PiecewiseContIcc E a b hab) :
    ∃ vbar : ℝ → E, Measurable vbar ∧ (∀ t ∈ Set.Icc a b, vbar t ∈ V t) ∧
      (∀ t ∈ Set.Icc a b, ‖vbar t‖ ≤ R) ∧
      (∀ t ∈ Set.Icc a b,
        sSup ((fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V t) = ⟪vbar t, g.extend t⟫_ℝ) ∧
      sSup ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
        integralDualSelectors V a b hab) = ∫ t in a..b, ⟪vbar t, g.extend t⟫_ℝ := by
  obtain ⟨vbar, hvbar_m, hvbar_prop⟩ :=
    exists_measurable_argmax_of_isEffrosMeasurable hne hcomp hmeas g.measurable_extend
  have hvbar_bdd : ∀ t ∈ Set.Icc a b, ‖vbar t‖ ≤ R := fun t ht ↦ hbdd t ht _ (hvbar_prop t ht).1
  have hsup_pt : ∀ t ∈ Set.Icc a b,
      sSup ((fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V t) = ⟪vbar t, g.extend t⟫_ℝ := fun t ht ↦
    le_antisymm
      (csSup_le ((hne t ht).image _) (by rintro _ ⟨v, hv, rfl⟩; exact (hvbar_prop t ht).2 v hv))
      (le_csSup (bdd_image_inner_of_compact (hcomp t ht) (g.extend t)).1
        ⟨vbar t, (hvbar_prop t ht).1, rfl⟩)
  obtain ⟨ubar, hubar_mem, hubar_ae⟩ := memLp_toLp_mem_integralLpSelectors hvbar_m
    ⟨R, hvbar_bdd⟩ (fun t ht ↦ (hvbar_prop t ht).1)
  set ι := PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)
  set hι := PiecewiseContIcc.toLpIsometry_denseRange (E := E) (a := a) (b := b) (hab := hab)
  have hle_all : ∀ y ∈ (fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
      integralDualSelectors V a b hab, y ≤ ∫ t in a..b, ⟪vbar t, g.extend t⟫_ℝ := by
    rintro _ ⟨η, ⟨u, ⟨v, hv_m, ⟨Mv, hMv⟩, hv_F, huv⟩, rfl⟩, rfl⟩
    dsimp only
    rw [eval_integralDualSelectors_eq huv g]
    exact intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_inner_measurable_piecewise hab hv_m hMv g)
      (intervalIntegrable_inner_measurable_piecewise hab hvbar_m hvbar_bdd g)
      fun t ht ↦ (hvbar_prop t ht).2 (v t) (hv_F t ht)
  have hmem : ∫ t in a..b, ⟪vbar t, g.extend t⟫_ℝ ∈
      (fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
        integralDualSelectors V a b hab :=
    ⟨(denseLinearIsometryDualEquiv ι hι).symm ubar, ⟨ubar, hubar_mem, rfl⟩,
      eval_integralDualSelectors_eq hubar_ae g⟩
  exact ⟨vbar, hvbar_m, fun t ht ↦ (hvbar_prop t ht).1, hvbar_bdd, hsup_pt,
    le_antisymm (csSup_le ⟨_, hmem⟩ hle_all) (le_csSup ⟨_, hle_all⟩ hmem)⟩

private lemma sInf_dual_eval_eq_integral_of_isEffrosMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b R : ℝ} {hab : a < b} {W : ℝ → Set E}
    (hne : ∀ t ∈ Set.Icc a b, (W t).Nonempty) (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (W t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then W t else {(0 : E)}))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ w ∈ W t, ‖w‖ ≤ R)
    (g : PiecewiseContIcc E a b hab) :
    ∃ wbar : ℝ → E, Measurable wbar ∧ (∀ t ∈ Set.Icc a b, wbar t ∈ W t) ∧
      (∀ t ∈ Set.Icc a b, ‖wbar t‖ ≤ R) ∧
      (∀ t ∈ Set.Icc a b,
        sInf ((fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' W t) = ⟪wbar t, g.extend t⟫_ℝ) ∧
      sInf ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
        integralDualSelectors W a b hab) = ∫ t in a..b, ⟪wbar t, g.extend t⟫_ℝ := by
  obtain ⟨wbar, hwbar_m, hwbar_prop⟩ :=
    exists_measurable_argmin_of_isEffrosMeasurable hne hcomp hmeas g.measurable_extend
  have hwbar_bdd : ∀ t ∈ Set.Icc a b, ‖wbar t‖ ≤ R := fun t ht ↦ hbdd t ht _ (hwbar_prop t ht).1
  have hinf_pt : ∀ t ∈ Set.Icc a b,
      sInf ((fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' W t) = ⟪wbar t, g.extend t⟫_ℝ := fun t ht ↦
    le_antisymm
      (csInf_le (bdd_image_inner_of_compact (hcomp t ht) (g.extend t)).2
        ⟨wbar t, (hwbar_prop t ht).1, rfl⟩)
      (le_csInf ((hne t ht).image _) (by rintro _ ⟨w, hw, rfl⟩; exact (hwbar_prop t ht).2 w hw))
  obtain ⟨ubar, hubar_mem, hubar_ae⟩ := memLp_toLp_mem_integralLpSelectors hwbar_m
    ⟨R, hwbar_bdd⟩ (fun t ht ↦ (hwbar_prop t ht).1)
  set ι := PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)
  set hι := PiecewiseContIcc.toLpIsometry_denseRange (E := E) (a := a) (b := b) (hab := hab)
  have hge_all : ∀ y ∈ (fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
      integralDualSelectors W a b hab, ∫ t in a..b, ⟪wbar t, g.extend t⟫_ℝ ≤ y := by
    rintro _ ⟨η, ⟨u, ⟨w, hw_m, ⟨Mw, hMw⟩, hw_F, huw⟩, rfl⟩, rfl⟩
    dsimp only
    rw [eval_integralDualSelectors_eq huw g]
    exact intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_inner_measurable_piecewise hab hwbar_m hwbar_bdd g)
      (intervalIntegrable_inner_measurable_piecewise hab hw_m hMw g)
      fun t ht ↦ (hwbar_prop t ht).2 (w t) (hw_F t ht)
  have hmem : ∫ t in a..b, ⟪wbar t, g.extend t⟫_ℝ ∈
      (fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η g) ''
        integralDualSelectors W a b hab :=
    ⟨(denseLinearIsometryDualEquiv ι hι).symm ubar, ⟨ubar, hubar_mem, rfl⟩,
      eval_integralDualSelectors_eq hubar_ae g⟩
  exact ⟨wbar, hwbar_m, fun t ht ↦ (hwbar_prop t ht).1, hwbar_bdd, hinf_pt,
    le_antisymm (csInf_le ⟨_, hge_all⟩ hmem) (le_csInf ⟨_, hmem⟩ hge_all)⟩

end MeasurabilityAndExtrema

/-! ### Part 2: Quasidifferentiability of Integral Functionals -/

section IntegralQuasidiff

/-- Dominated-convergence integral quasidifferentiability theorem on `PiecewiseContIcc`:
if `φ (·, t)` has inner quasidifferential `[V_m t, V_p t]` at `ξ.extend t` for every
`t ∈ [a, b]`, the trivial extensions of `V_m, V_p` are Effros measurable and uniformly norm
bounded on `[a, b]`, and along every `g : PiecewiseContIcc E a b hab` the difference quotients
are interval-integrable and dominated for small `α > 0` by an interval-integrable bound, then
`η ↦ ∫ t in a..b, φ (η.extend t) t` has quasidifferential
`[integralDualSelectors V_m a b hab, integralDualSelectors V_p a b hab]` at `ξ`. -/
theorem hasQuasidiffAt_integral_of_dominated {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b Rm Rp : ℝ} (hab : a < b) {φ : E → ℝ → ℝ} (ξ : PiecewiseContIcc E a b hab)
    {V_m V_p : ℝ → Set E}
    (hqd_pt : ∀ t ∈ Set.Icc a b,
      HasInnerQuasidiffAt (fun y ↦ φ y t) (ξ.extend t) (V_m t) (V_p t))
    (hmeas_m : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_m t else {(0 : E)}))
    (hmeas_p : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_p t else {(0 : E)}))
    (hbdd_m : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm)
    (hbdd_p : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp)
    (hφ_ξ : IntervalIntegrable (fun t ↦ φ (ξ.extend t) t) volume a b)
    (hdom : ∀ g : PiecewiseContIcc E a b hab, ∃ bound : ℝ → ℝ, ∃ α₀ > 0,
      IntervalIntegrable bound volume a b ∧
      (∀ α ∈ Set.Ioo 0 α₀,
        IntervalIntegrable (fun t ↦ φ (ξ.extend t + α • g.extend t) t) volume a b ∧
        ∀ᵐ t ∂volume, t ∈ Set.Ioc a b →
          |(φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) / α| ≤ bound t)) :
    HasQuasidiffAt (fun η : PiecewiseContIcc E a b hab ↦ ∫ t in a..b, φ (η.extend t) t) ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab) := by
  have hne_m : ∀ t ∈ Set.Icc a b, (V_m t).Nonempty := fun t ht ↦ (hqd_pt t ht).subdiff_nonempty
  have hconv_m : ∀ t ∈ Set.Icc a b, Convex ℝ (V_m t) := fun t ht ↦ (hqd_pt t ht).subdiff_convex
  have hcomp_m : ∀ t ∈ Set.Icc a b, IsCompact (V_m t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).subdiff_isCompact_toWeakSpace
  have hne_p : ∀ t ∈ Set.Icc a b, (V_p t).Nonempty := fun t ht ↦ (hqd_pt t ht).superdiff_nonempty
  have hconv_p : ∀ t ∈ Set.Icc a b, Convex ℝ (V_p t) := fun t ht ↦ (hqd_pt t ht).superdiff_convex
  have hcomp_p : ∀ t ∈ Set.Icc a b, IsCompact (V_p t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).superdiff_isCompact_toWeakSpace
  set Rm' : ℝ := max Rm 0
  set Rp' : ℝ := max Rp 0
  have hRm' : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm' :=
    fun t ht v hv ↦ (hbdd_m t ht v hv).trans (le_max_left _ _)
  have hRp' : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp' :=
    fun t ht w hw ↦ (hbdd_p t ht w hw).trans (le_max_left _ _)
  obtain ⟨s_m, hs_m_meas, hs_m_prop⟩ :=
    exists_measurable_argmax_of_isEffrosMeasurable hne_m hcomp_m hmeas_m
      (measurable_const (a := (0 : E)))
  obtain ⟨u_m, hu_m_mem, _⟩ := memLp_toLp_mem_integralLpSelectors hs_m_meas
    ⟨Rm', fun t ht ↦ hRm' t ht _ (hs_m_prop t ht).1⟩ (fun t ht ↦ (hs_m_prop t ht).1)
  obtain ⟨s_p, hs_p_meas, hs_p_prop⟩ :=
    exists_measurable_argmax_of_isEffrosMeasurable hne_p hcomp_p hmeas_p
      (measurable_const (a := (0 : E)))
  obtain ⟨u_p, hu_p_mem, _⟩ := memLp_toLp_mem_integralLpSelectors hs_p_meas
    ⟨Rp', fun t ht ↦ hRp' t ht _ (hs_p_prop t ht).1⟩ (fun t ht ↦ (hs_p_prop t ht).1)
  refine ⟨⟨_, ⟨u_m, hu_m_mem, rfl⟩⟩, convex_integralDualSelectors hconv_m,
    isWeakStarCompact_integralDualSelectors (le_max_right Rm 0) ⟨u_m, hu_m_mem⟩
      (fun t ht ↦ (hcomp_m t ht).isClosed) hconv_m hRm',
    ⟨_, ⟨u_p, hu_p_mem, rfl⟩⟩, convex_integralDualSelectors hconv_p,
    isWeakStarCompact_integralDualSelectors (le_max_right Rp 0) ⟨u_p, hu_p_mem⟩
      (fun t ht ↦ (hcomp_p t ht).isClosed) hconv_p hRp',
    fun g ↦ ?_⟩
  obtain ⟨vbar, hvbar_m, _, hvbar_bdd, hvbar_sup, hsup_dual⟩ :=
    sSup_dual_eval_eq_integral_of_isEffrosMeasurable hne_m hcomp_m hmeas_m hRm' g
  obtain ⟨wbar, hwbar_m, _, hwbar_bdd, hwbar_inf, hinf_dual⟩ :=
    sInf_dual_eval_eq_integral_of_isEffrosMeasurable hne_p hcomp_p hmeas_p hRp' g
  obtain ⟨bound, α₀, hα₀, hbound_int, hdom_ev⟩ := hdom g
  have hv_int := intervalIntegrable_inner_measurable_piecewise hab hvbar_m hvbar_bdd g
  have hw_int := intervalIntegrable_inner_measurable_piecewise hab hwbar_m hwbar_bdd g
  rw [hsup_dual, hinf_dual, ← intervalIntegral.integral_add hv_int hw_int, hasRightDirDeriv_iff]
  have hquot_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ((∫ t in a..b, φ ((ξ + α • g).extend t) t) - ∫ t in a..b, φ (ξ.extend t) t) / α =
        ∫ t in a..b, (φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) / α := by
    filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
    have h1 : (∫ t in a..b, φ ((ξ + α • g).extend t) t) - ∫ t in a..b, φ (ξ.extend t) t =
        ∫ t in a..b, (φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) := by
      have hcongr : ∫ t in a..b, φ ((ξ + α • g).extend t) t =
          ∫ t in a..b, φ (ξ.extend t + α • g.extend t) t :=
        intervalIntegral.integral_congr fun t _ ↦ by simp
      rw [hcongr]
      exact (intervalIntegral.integral_sub (hdom_ev α hα).1 hφ_ξ).symm
    rw [h1, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    hbound_int ?_).congr' (hquot_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
    have hsub := ((hdom_ev α hα).1.sub hφ_ξ).const_mul α⁻¹
    have hfun : (fun t ↦ (φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) / α) =
        fun t ↦ α⁻¹ * (φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) := by
      ext t; ring
    rw [hfun]
    exact hsub.aestronglyMeasurable_restrict_uIoc
  · filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
    filter_upwards [(hdom_ev α hα).2] with t ht_ae ht_uIoc
    rw [Set.uIoc_of_le hab.le] at ht_uIoc
    rw [Real.norm_eq_abs]
    exact ht_ae ht_uIoc
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le hab.le] at ht
    have ht_icc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have hdir := (hqd_pt t ht_icc).hasRightDirDeriv (g.extend t)
    rwa [hasRightDirDeriv_iff, hvbar_sup t ht_icc, hwbar_inf t ht_icc] at hdir

/-- Integral quasidifferentiability under continuity of `φ` on `E × [a, b]`, Effros measurability
of `[V_m, V_p]`, uniform fiber bounds, and a uniform local Lipschitz condition near `ξ.extend t`
across `t ∈ [a, b]`. -/
theorem hasQuasidiffAt_integral_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b Rm Rp : ℝ} (hab : a < b) {φ : E → ℝ → ℝ} (ξ : PiecewiseContIcc E a b hab)
    {V_m V_p : ℝ → Set E}
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Icc a b))
    (hqd_pt : ∀ t ∈ Set.Icc a b,
      HasInnerQuasidiffAt (fun y ↦ φ y t) (ξ.extend t) (V_m t) (V_p t))
    (hmeas_m : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_m t else {(0 : E)}))
    (hmeas_p : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_p t else {(0 : E)}))
    (hbdd_m : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm)
    (hbdd_p : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp)
    (hlip : ∃ L : ℝ≥0, ∃ δ > 0,
      ∀ t ∈ Set.Icc a b, LipschitzOnWith L (fun y ↦ φ y t) (Metric.ball (ξ.extend t) δ)) :
    HasQuasidiffAt (fun η : PiecewiseContIcc E a b hab ↦ ∫ t in a..b, φ (η.extend t) t) ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab) := by
  rcases hlip with ⟨L, δ, hδ, hL⟩
  refine hasQuasidiffAt_integral_of_dominated hab ξ hqd_pt hmeas_m hmeas_p hbdd_m hbdd_p
    (intervalIntegrable_piecewise_comp hab hφ_cont ξ) fun g ↦ ?_
  obtain ⟨Mg0, hMg0⟩ := g.isRegulatedPiecewiseContOn_extend.1.exists_norm_le
  set Mg : ℝ := max Mg0 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  refine ⟨fun _ ↦ (L : ℝ) * Mg, δ / Mg, div_pos hδ hMg_pos, intervalIntegrable_const,
    fun α hα ↦ ⟨?_, Eventually.of_forall fun t ht ↦ ?_⟩⟩
  · have heq : (fun t ↦ φ (ξ.extend t + α • g.extend t) t) =
        fun t ↦ φ ((ξ + α • g).extend t) t := by ext t; simp
    rw [heq]
    exact intervalIntegrable_piecewise_comp hab hφ_cont (ξ + α • g)
  · have ht_icc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have hg_le : ‖g.extend t‖ ≤ Mg :=
      (hMg0 _ (Set.mem_image_of_mem _ ht_icc)).trans (by linarith [le_max_left Mg0 0])
    have hball : ξ.extend t + α • g.extend t ∈ Metric.ball (ξ.extend t) δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hα.1.le]
      calc α * ‖g.extend t‖ ≤ α * Mg := mul_le_mul_of_nonneg_left hg_le hα.1.le
        _ < (δ / Mg) * Mg := mul_lt_mul_of_pos_right hα.2 hMg_pos
        _ = δ := div_mul_cancel₀ δ hMg_pos.ne'
    have hdist := (hL t ht_icc).dist_le_mul (ξ.extend t + α • g.extend t) hball
      (ξ.extend t) (Metric.mem_ball_self hδ)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hα.1.le] at hdist
    rw [abs_div, abs_of_pos hα.1, div_le_iff₀ hα.1]
    calc |φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t|
        ≤ (L : ℝ) * (α * ‖g.extend t‖) := hdist
      _ ≤ (L : ℝ) * (α * Mg) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_le hα.1.le) L.coe_nonneg
      _ = (L : ℝ) * Mg * α := by ring

/-- Piecewise upper-continuous integral quasidifferentiability theorem: if `φ : E → ℝ → ℝ` is
continuous on `E × [a, b]` and absolutely uniformly quasidifferentiable along `ξ.extend` on
`[a, b]` with quasidifferentials `[toDual '' V_m t, toDual '' V_p t]`, and if `V_m, V_p` are
uniformly bounded on `[a, b]` and upper continuous off finite exceptional sets `S_m, S_p`, then
the integral functional `η ↦ ∫ t in a..b, φ (η.extend t) t` on `PiecewiseContIcc E a b hab` has
quasidifferential `[integralDualSelectors V_m a b hab, integralDualSelectors V_p a b hab]` at `ξ`.
-/
theorem hasQuasidiffAt_integral_of_piecewiseUpperContinuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a < b) {φ : E → ℝ → ℝ} (ξ : PiecewiseContIcc E a b hab)
    {V_m V_p : ℝ → Set E} {S_m S_p : Set ℝ} (hS_m : S_m.Finite) (hS_p : S_p.Finite)
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Icc a b))
    (hφ_qd : HasAbsUnifQuasidiffOn φ ξ.extend a b
      (fun t ↦ InnerProductSpace.toDual ℝ E '' V_m t)
      (fun t ↦ InnerProductSpace.toDual ℝ E '' V_p t))
    (hupper_m : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S_m) V_m)
    (hupper_p : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S_p) V_p)
    (hbdd_m : ∃ R, ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ R)
    (hbdd_p : ∃ R, ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ R) :
    HasQuasidiffAt (fun η : PiecewiseContIcc E a b hab ↦ ∫ t in a..b, φ (η.extend t) t) ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab) := by
  have hqd_pt : ∀ t ∈ Set.Icc a b,
      HasInnerQuasidiffAt (fun y ↦ φ y t) (ξ.extend t) (V_m t) (V_p t) :=
    fun t ht ↦ hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.1 (hφ_qd.hasQuasidiffAt ht)
  have hcomp_m : ∀ t ∈ Set.Icc a b, IsCompact (V_m t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).subdiff_isCompact_toWeakSpace
  have hcomp_p : ∀ t ∈ Set.Icc a b, IsCompact (V_p t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).superdiff_isCompact_toWeakSpace
  obtain ⟨Rm0, hRm0⟩ := hbdd_m
  obtain ⟨Rp0, hRp0⟩ := hbdd_p
  set Rm : ℝ := max Rm0 0
  set Rp : ℝ := max Rp0 0
  have hRm : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm :=
    fun t ht v hv ↦ (hRm0 t ht v hv).trans (le_max_left _ _)
  have hRp : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp :=
    fun t ht w hw ↦ (hRp0 t ht w hw).trans (le_max_left _ _)
  have hmeas_m : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_m t else {(0 : E)}) :=
    isEffrosMeasurable_Icc_extension hS_m hcomp_m hupper_m 0
  have hmeas_p : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V_p t else {(0 : E)}) :=
    isEffrosMeasurable_Icc_extension hS_p hcomp_p hupper_p 0
  refine hasQuasidiffAt_integral_of_dominated hab ξ hqd_pt hmeas_m hmeas_p hRm hRp
    (intervalIntegrable_piecewise_comp hab hφ_cont ξ) fun g ↦ ?_
  obtain ⟨Mg0, hMg0⟩ := g.isRegulatedPiecewiseContOn_extend.1.exists_norm_le
  set Mg : ℝ := max Mg0 0
  have hMg : ∀ t ∈ Set.Icc a b, ‖g.extend t‖ ≤ Mg :=
    fun t ht ↦ (hMg0 _ (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  obtain ⟨α₀, hα₀, hrem⟩ := hφ_qd.2 g.extend ⟨Mg, hMg⟩ 1 zero_lt_one
  refine ⟨fun _ ↦ (Rm + Rp) * Mg + 1, α₀, hα₀, intervalIntegrable_const,
    fun α hα ↦ ⟨?_, Eventually.of_forall fun t ht ↦ ?_⟩⟩
  · have heq : (fun t ↦ φ (ξ.extend t + α • g.extend t) t) =
        fun t ↦ φ ((ξ + α • g).extend t) t := by ext t; simp
    rw [heq]
    exact intervalIntegrable_piecewise_comp hab hφ_cont (ξ + α • g)
  · have ht_icc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have hpt := hrem α hα t ht_icc
    have hdir_bound :
        |sSup ((fun v : StrongDual ℝ E ↦ v (g.extend t)) ''
            (InnerProductSpace.toDual ℝ E '' V_m t)) +
          sInf ((fun w : StrongDual ℝ E ↦ w (g.extend t)) ''
            (InnerProductSpace.toDual ℝ E '' V_p t))| ≤ (Rm + Rp) * Mg := by
      have him_m : (fun v : StrongDual ℝ E ↦ v (g.extend t)) ''
          (InnerProductSpace.toDual ℝ E '' V_m t) =
          (fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V_m t := by
        ext r; simp [Set.mem_image]
      have him_p : (fun w : StrongDual ℝ E ↦ w (g.extend t)) ''
          (InnerProductSpace.toDual ℝ E '' V_p t) =
          (fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' V_p t := by
        ext r; simp [Set.mem_image]
      rw [him_m, him_p]
      have hsup_abs : |sSup ((fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V_m t)| ≤ Rm * Mg := by
        obtain ⟨v, hv_mem, hv₀_eq⟩ :=
          (isCompact_image_inner (hcomp_m t ht_icc) (g.extend t)).isClosed.csSup_mem
            ((hqd_pt t ht_icc).subdiff_nonempty.image _)
            (bdd_image_inner_of_compact (hcomp_m t ht_icc) (g.extend t)).1
        rw [← hv₀_eq]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hRm t ht_icc v hv_mem) (hMg t ht_icc) (norm_nonneg _) (by positivity))
      have hinf_abs : |sInf ((fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' V_p t)| ≤ Rp * Mg := by
        obtain ⟨w, hw_mem, hw₀_eq⟩ :=
          (isCompact_image_inner (hcomp_p t ht_icc) (g.extend t)).isClosed.csInf_mem
            ((hqd_pt t ht_icc).superdiff_nonempty.image _)
            (bdd_image_inner_of_compact (hcomp_p t ht_icc) (g.extend t)).2
        rw [← hw₀_eq]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hRp t ht_icc w hw_mem) (hMg t ht_icc) (norm_nonneg _) (by positivity))
      calc |sSup ((fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V_m t) +
              sInf ((fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' V_p t)|
          ≤ |sSup ((fun v : E ↦ ⟪v, g.extend t⟫_ℝ) '' V_m t)| +
              |sInf ((fun w : E ↦ ⟪w, g.extend t⟫_ℝ) '' V_p t)| := abs_add_le _ _
        _ ≤ Rm * Mg + Rp * Mg := add_le_add hsup_abs hinf_abs
        _ = (Rm + Rp) * Mg := by ring
    have htri := abs_sub_abs_le_abs_sub
      ((φ (ξ.extend t + α • g.extend t) t - φ (ξ.extend t) t) / α)
      (sSup ((fun v : StrongDual ℝ E ↦ v (g.extend t)) ''
          (InnerProductSpace.toDual ℝ E '' V_m t)) +
        sInf ((fun w : StrongDual ℝ E ↦ w (g.extend t)) ''
          (InnerProductSpace.toDual ℝ E '' V_p t)))
    linarith

/-- Quasidifferentiability of integral functionals: when `t ↦ V_m t` and `t ↦ V_p t` are upper
continuous everywhere on `[a, b]`, uniform boundedness is derived automatically from compactness
of `[a, b]`. -/
theorem hasQuasidiffAt_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a < b) {φ : E → ℝ → ℝ} (ξ : PiecewiseContIcc E a b hab)
    {V_m V_p : ℝ → Set E}
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Icc a b))
    (hφ_qd : HasAbsUnifQuasidiffOn φ ξ.extend a b
      (fun t ↦ InnerProductSpace.toDual ℝ E '' V_m t)
      (fun t ↦ InnerProductSpace.toDual ℝ E '' V_p t))
    (hupper_m : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b) V_m)
    (hupper_p : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b) V_p) :
    HasQuasidiffAt (fun η : PiecewiseContIcc E a b hab ↦ ∫ t in a..b, φ (η.extend t) t) ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab) := by
  have hcomp_m : ∀ t ∈ Set.Icc a b, IsCompact (V_m t) := fun t ht ↦
    isCompact_of_isCompact_toWeakSpace
      (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.1
        (hφ_qd.hasQuasidiffAt ht)).subdiff_isCompact_toWeakSpace
  have hcomp_p : ∀ t ∈ Set.Icc a b, IsCompact (V_p t) := fun t ht ↦
    isCompact_of_isCompact_toWeakSpace
      (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.1
        (hφ_qd.hasQuasidiffAt ht)).superdiff_isCompact_toWeakSpace
  obtain ⟨Rm, _, hRm⟩ := uniform_norm_bound_of_isUpperContinuousOn hab.le hcomp_m hupper_m
  obtain ⟨Rp, _, hRp⟩ := uniform_norm_bound_of_isUpperContinuousOn hab.le hcomp_p hupper_p
  exact hasQuasidiffAt_integral_of_piecewiseUpperContinuous hab ξ finite_empty finite_empty
    hφ_cont hφ_qd (by simpa using hupper_m) (by simpa using hupper_p) ⟨Rm, hRm⟩ ⟨Rp, hRp⟩

end IntegralQuasidiff

/-! ### Part 3: Integral Max–Min Interchange and Steepest Descent -/

section IntegralMaxMin

private lemma norm_sq_integral_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {u : Lp E 2 (volume.restrict (Set.Icc a b))} {f : ℝ → E}
    (huf : u =ᵐ[volume.restrict (Set.Icc a b)] f) :
    ‖u‖ ^ 2 = ∫ t in a..b, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      ⟪(u : ℝ → E) t, (u : ℝ → E) t⟫_ℝ = ‖f t‖ ^ 2 := by
    filter_upwards [huf] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma intervalIntegrable_norm_add_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b : ℝ} (hab : a ≤ b) {v w : ℝ → E} (hv : Measurable v) (hw : Measurable w)
    (hbdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖v t + w t‖ ≤ M) :
    IntervalIntegrable (fun t ↦ ‖v t + w t‖ ^ 2) volume a b := by
  obtain ⟨M, hM⟩ := hbdd
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    ((hv.add hw).norm.pow_const 2).aestronglyMeasurable ((max M 0) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa using pow_le_pow_left₀ (norm_nonneg _) ((hM t ht).trans (le_max_left _ _)) 2

/-- Pointwise nearest-point minimization commutes with the $L^2$-integral over
`integralLpSelectors V a b`: for any bounded measurable `w`, there exists a bounded measurable
selector `vbar_f` inducing `vbar ∈ integralLpSelectors V a b` and achieving both the pointwise
and integral infima. -/
theorem sInf_integralLpSelectors_norm_add_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b R : ℝ} (hab : a < b) {V : ℝ → Set E} {w : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (V t).Nonempty)
    (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (V t))
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (V t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V t else {(0 : E)}))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ v ∈ V t, ‖v‖ ≤ R)
    (hw_m : Measurable w) (hw_bdd : ∃ Mw, ∀ t ∈ Set.Icc a b, ‖w t‖ ≤ Mw)
    {w_lp : Lp E 2 (volume.restrict (Set.Icc a b))}
    (hw_ae : w_lp =ᵐ[volume.restrict (Set.Icc a b)] w) :
    ∃ vbar ∈ integralLpSelectors V a b, ∃ vbar_f : ℝ → E, Measurable vbar_f ∧
      (∀ t ∈ Set.Icc a b, vbar_f t ∈ V t) ∧
      (∀ t ∈ Set.Icc a b, ∀ v ∈ V t, ‖vbar_f t + w t‖ ^ 2 ≤ ‖v + w t‖ ^ 2) ∧
      vbar =ᵐ[volume.restrict (Set.Icc a b)] vbar_f ∧
      ‖vbar + w_lp‖ ^ 2 = ∫ t in a..b, ‖vbar_f t + w t‖ ^ 2 ∧
      sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w_lp‖ ^ 2) ''
        integralLpSelectors V a b) = ∫ t in a..b, sInf ((fun v : E ↦ ‖v + w t‖ ^ 2) '' V t) := by
  obtain ⟨vbar_f, hvbar_m, hvbar_prop⟩ := exists_measurable_nearest_of_isEffrosMeasurable hne hconv
    (fun t ht ↦ (hcomp t ht).isClosed) hmeas hw_m
  obtain ⟨Mw, hMw⟩ := hw_bdd
  have hvbar_bdd : ∀ t ∈ Set.Icc a b, ‖vbar_f t‖ ≤ R := fun t ht ↦ hbdd t ht _ (hvbar_prop t ht).1
  obtain ⟨vbar, hvbar_mem, hvbar_ae⟩ := memLp_toLp_mem_integralLpSelectors hvbar_m
    ⟨R, hvbar_bdd⟩ (fun t ht ↦ (hvbar_prop t ht).1)
  have hsum_ae : vbar + w_lp =ᵐ[volume.restrict (Set.Icc a b)] fun t ↦ vbar_f t + w t := by
    filter_upwards [hvbar_ae, hw_ae, Lp.coeFn_add vbar w_lp] with t htv htw hta
    rw [hta, Pi.add_apply, htv, htw]
  have hnorm_vbar : ‖vbar + w_lp‖ ^ 2 = ∫ t in a..b, ‖vbar_f t + w t‖ ^ 2 :=
    norm_sq_integral_eq_integral_norm_sq hab.le hsum_ae
  have hpt_inf : ∀ t ∈ Set.Icc a b,
      sInf ((fun v : E ↦ ‖v + w t‖ ^ 2) '' V t) = ‖vbar_f t + w t‖ ^ 2 := fun t ht ↦
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
      ⟨vbar_f t, (hvbar_prop t ht).1, rfl⟩)
      (le_csInf ((hne t ht).image _) (by rintro _ ⟨v, hv, rfl⟩; exact (hvbar_prop t ht).2 v hv))
  have hint_vbar := intervalIntegrable_norm_add_sq hab.le hvbar_m hw_m
    ⟨max R 0 + max Mw 0, fun t ht ↦ (norm_add_le _ _).trans (add_le_add
      ((hvbar_bdd t ht).trans (le_max_left _ _)) ((hMw t ht).trans (le_max_left _ _)))⟩
  have hinf_eq : sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w_lp‖ ^ 2) ''
      integralLpSelectors V a b) = ∫ t in a..b, sInf ((fun v : E ↦ ‖v + w t‖ ^ 2) '' V t) := by
    have hcongr : ∫ t in a..b, sInf ((fun v : E ↦ ‖v + w t‖ ^ 2) '' V t) =
        ∫ t in a..b, ‖vbar_f t + w t‖ ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ hpt_inf t (by
        rw [Set.uIcc_of_le hab.le] at ht; exact ht)
    rw [hcongr]
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨vbar, hvbar_mem, rfl⟩⟩ ?_)
    · rw [← hnorm_vbar]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨vbar, hvbar_mem, rfl⟩
    · rintro _ ⟨u, ⟨vf, hvf_m, ⟨Mv, hMv⟩, hvf_V, huvf⟩, rfl⟩
      have hu_ae : u + w_lp =ᵐ[volume.restrict (Set.Icc a b)] fun t ↦ vf t + w t := by
        filter_upwards [huvf, hw_ae, Lp.coeFn_add u w_lp] with t htv htw hta
        rw [hta, Pi.add_apply, htv, htw]
      have hint_vf := intervalIntegrable_norm_add_sq hab.le hvf_m hw_m
        ⟨max Mv 0 + max Mw 0, fun t ht ↦ (norm_add_le _ _).trans (add_le_add
          ((hMv t ht).trans (le_max_left _ _)) ((hMw t ht).trans (le_max_left _ _)))⟩
      dsimp only
      rw [norm_sq_integral_eq_integral_norm_sq hab.le hu_ae]
      exact intervalIntegral.integral_mono_on hab.le hint_vbar hint_vf
        fun t ht ↦ (hvbar_prop t ht).2 (vf t) (hvf_V t ht)
  exact ⟨vbar, hvbar_mem, vbar_f, hvbar_m, fun t ht ↦ (hvbar_prop t ht).1,
    fun t ht ↦ (hvbar_prop t ht).2, hvbar_ae, hnorm_vbar, hinf_eq⟩

private noncomputable def argmaxFinRange {α : Type*} (N : ℕ) (val : ℕ → α → ℝ) (t : α) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).exists_max_image (fun k ↦ val k t)
    ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩).choose

private lemma argmaxFinRange_mem {α : Type*} (N : ℕ) (val : ℕ → α → ℝ) (t : α) :
    argmaxFinRange N val t ≤ N := by
  classical
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1
    ((Finset.range (N + 1)).exists_max_image (fun k ↦ val k t)
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩).choose_spec.1)

private lemma argmaxFinRange_spec {α : Type*} (N : ℕ) (val : ℕ → α → ℝ) (t : α)
    {k : ℕ} (hk : k ≤ N) : val k t ≤ val (argmaxFinRange N val t) t := by
  classical
  exact ((Finset.range (N + 1)).exists_max_image (fun k ↦ val k t)
    ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩).choose_spec.2 k
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

private lemma measurable_selectFinRange {E : Type*} [MeasurableSpace E]
    (N : ℕ) (τ : ℕ → ℝ → E) (hτ : ∀ k, Measurable (τ k))
    (val : ℕ → ℝ → ℝ) (hval : ∀ k, Measurable (val k)) :
    ∃ kfn : ℝ → ℕ, (∀ t, kfn t ≤ N) ∧ (∀ k ≤ N, MeasurableSet {t | kfn t = k}) ∧
      (∀ t, ∀ k ≤ N, val k t ≤ val (kfn t) t) ∧
      Measurable (fun t ↦ τ (kfn t) t) := by
  classical
  have hex : ∀ t, ∃ m ≤ N, ∀ k ≤ N, val k t ≤ val m t := fun t ↦
    ⟨argmaxFinRange N val t, argmaxFinRange_mem N val t, fun k hk ↦ argmaxFinRange_spec N val t hk⟩
  let kfn : ℝ → ℕ := fun t ↦ Nat.find (hex t)
  have hkfn_mem : ∀ t, kfn t ≤ N := fun t ↦ (Nat.find_spec (hex t)).1
  have hkfn_max : ∀ t, ∀ k ≤ N, val k t ≤ val (kfn t) t := fun t ↦ (Nat.find_spec (hex t)).2
  have hP_meas : ∀ m : ℕ, MeasurableSet {t | m ≤ N ∧ ∀ k ≤ N, val k t ≤ val m t} := fun m ↦ by
    by_cases hm : m ≤ N
    · have heq : {t | m ≤ N ∧ ∀ k ≤ N, val k t ≤ val m t} =
          ⋂ k : Fin (N + 1), {t | val k.1 t ≤ val m t} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k ↦ h.2 k.1 (Nat.lt_succ_iff.1 k.2),
          fun h ↦ ⟨hm, fun k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩⟩
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le (hval k.1) (hval m)
    · have heq : {t : ℝ | m ≤ N ∧ ∀ k ≤ N, val k t ≤ val m t} = ∅ := by ext t; simp [hm]
      rw [heq]; exact MeasurableSet.empty
  have hkfn_eq_meas : ∀ k ≤ N, MeasurableSet {t | kfn t = k} := fun k _ ↦ by
    have heq : {t | kfn t = k} = {t | k ≤ N ∧ ∀ j ≤ N, val j t ≤ val k t} ∩
        ⋂ m < k, {t | m ≤ N ∧ ∀ j ≤ N, val j t ≤ val m t}ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, kfn,
        Nat.find_eq_iff]
    rw [heq]
    exact (hP_meas k).inter (MeasurableSet.biInter (Set.finite_lt_nat k).countable fun m _ ↦
      (hP_meas m).compl)
  have hmeas_sel : Measurable (fun t ↦ τ (kfn t) t) := by
    intro A hA
    have heq : (fun t ↦ τ (kfn t) t) ⁻¹' A =
        ⋃ k : Fin (N + 1), {t | kfn t = k.1} ∩ (τ k.1 ⁻¹' A) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨⟨kfn t, Nat.lt_succ_of_le (hkfn_mem t)⟩, rfl, h⟩,
        fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hkfn_eq_meas k.1 (Nat.lt_succ_iff.1 k.2)).inter (hτ k.1 hA)
  exact ⟨kfn, hkfn_mem, hkfn_eq_meas, hkfn_max, hmeas_sel⟩

private lemma measurable_sup'_range (val : ℕ → ℝ → ℝ) (hval : ∀ k, Measurable (val k)) (N : ℕ) :
    Measurable (fun t ↦ (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun j ↦ val j t)) := by
  induction N with
  | zero => simpa using hval 0
  | succ N ih =>
    have heq : (fun t ↦ (Finset.range (N + 2)).sup'
          ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ (N + 1))⟩ (fun j ↦ val j t)) =
        fun t ↦ max (val (N + 1) t) ((Finset.range (N + 1)).sup'
          ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun j ↦ val j t)) := by
      ext t
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
        (max_le (Finset.le_sup' (fun j ↦ val j t) (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))))
          (Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' (fun j ↦ val j t)
            (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans (Nat.lt_succ_self (N + 1))))))
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with hlt | rfl
      · exact le_max_of_le_right (Finset.le_sup' (fun j ↦ val j t) (Finset.mem_range.2 hlt))
      · exact le_max_left _ _
    rw [heq]
    exact (hval (N + 1)).max ih

/-- Exact integral max–min interchange in $L^2$:
`sSup_{w ∈ W_sel} sInf_{v ∈ V_sel} ‖v + w‖² = ∫ t in a..b, sSup_{w ∈ W t} sInf_{v ∈ V t} ‖v + w‖²`.
-/
theorem sSup_sInf_integralLpSelectors_norm_add_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b R_v R_w : ℝ} (hab : a < b) {V W : ℝ → Set E}
    (hne_V : ∀ t ∈ Set.Icc a b, (V t).Nonempty)
    (hconv_V : ∀ t ∈ Set.Icc a b, Convex ℝ (V t))
    (hcomp_V : ∀ t ∈ Set.Icc a b, IsCompact (V t))
    (hmeas_V : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V t else {(0 : E)}))
    (hbdd_V : ∀ t ∈ Set.Icc a b, ∀ v ∈ V t, ‖v‖ ≤ R_v)
    (hne_W : ∀ t ∈ Set.Icc a b, (W t).Nonempty)
    (hcomp_W : ∀ t ∈ Set.Icc a b, IsCompact (W t))
    (hmeas_W : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then W t else {(0 : E)}))
    (hbdd_W : ∀ t ∈ Set.Icc a b, ∀ w ∈ W t, ‖w‖ ≤ R_w) :
    sSup ((fun w : Lp E 2 (volume.restrict (Set.Icc a b)) ↦
        sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w‖ ^ 2) ''
          integralLpSelectors V a b)) '' integralLpSelectors W a b) =
      ∫ t in a..b, sSup ((fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) '' W t) := by
  classical
  let Φ_V : ℝ → Set E := fun t ↦ if t ∈ Set.Icc a b then V t else {(0 : E)}
  let Φ_W : ℝ → Set E := fun t ↦ if t ∈ Set.Icc a b then W t else {(0 : E)}
  have hΦ_V_ne : ∀ t, (Φ_V t).Nonempty := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ_V, ite_eq_left ht]; exact hne_V t ht
    · simp only [Φ_V, ite_eq_right ht]; exact ⟨0, rfl⟩
  have hΦ_V_cl : ∀ t, IsClosed (Φ_V t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ_V, ite_eq_left ht]; exact (hcomp_V t ht).isClosed
    · simp only [Φ_V, ite_eq_right ht]; exact isClosed_singleton
  have hΦ_W_ne : ∀ t, (Φ_W t).Nonempty := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ_W, ite_eq_left ht]; exact hne_W t ht
    · simp only [Φ_W, ite_eq_right ht]; exact ⟨0, rfl⟩
  have hΦ_W_cl : ∀ t, IsClosed (Φ_W t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ_W, ite_eq_left ht]; exact (hcomp_W t ht).isClosed
    · simp only [Φ_W, ite_eq_right ht]; exact isClosed_singleton
  obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ := exists_castaing_seq hΦ_V_ne hΦ_V_cl hmeas_V
  obtain ⟨τ, hτ_meas, hτ_mem, hτ_dense⟩ := exists_castaing_seq hΦ_W_ne hΦ_W_cl hmeas_W
  let f : ℝ → E → ℝ := fun t w ↦ ⨅ k : ℕ, ‖σ k t + w‖ ^ 2
  have hf_eq_sInf : ∀ t ∈ Set.Icc a b, ∀ w : E,
      f t w = sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t) := fun t ht w ↦ by
    have hV_eq : V t = closure (Set.range (fun k ↦ σ k t)) := by
      have h := hσ_dense t; rwa [show Φ_V t = V t from ite_eq_left ht] at h
    refine le_antisymm ?_ ?_
    · refine le_csInf ((hne_V t ht).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      by_contra! hlt
      have hf0 : 0 ≤ f t w := le_ciInf fun k ↦ sq_nonneg _
      obtain ⟨_, ⟨k, rfl⟩, hk_dist⟩ :=
        (Metric.mem_closure_iff.1 (hV_eq ▸ hv)) (|√(f t w) - ‖v + w‖|) (by
          by_contra! h0
          have heq : √(f t w) = ‖v + w‖ :=
            sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
          have hsq := congrArg (· ^ 2) heq
          rw [Real.sq_sqrt hf0] at hsq
          linarith)
      have hk_bound : ‖σ k t + w‖ < √(f t w) := by
        have htri : ‖σ k t + w‖ ≤ ‖v + w‖ + dist v (σ k t) := by
          calc ‖σ k t + w‖ = ‖(v + w) + (σ k t - v)‖ := by abel_nf
            _ ≤ ‖v + w‖ + ‖σ k t - v‖ := norm_add_le _ _
            _ = ‖v + w‖ + dist v (σ k t) := by rw [dist_eq_norm', norm_sub_rev]
        rw [abs_of_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt hlt))] at hk_dist
        linarith
      have hle := ciInf_le (f := fun k' : ℕ ↦ ‖σ k' t + w‖ ^ 2)
        ⟨(0 : ℝ), by rintro _ ⟨k', rfl⟩; exact sq_nonneg _⟩ k
      have hsq := pow_lt_pow_left₀ hk_bound (norm_nonneg _) two_ne_zero
      rw [Real.sq_sqrt hf0] at hsq
      linarith
    · refine le_ciInf fun k ↦ csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ?_
      have hkV : σ k t ∈ V t := by
        have h := hσ_mem k t; rwa [show Φ_V t = V t from ite_eq_left ht] at h
      exact ⟨σ k t, hkV, rfl⟩
  have hval_meas : ∀ j : ℕ, Measurable (fun t ↦ f t (τ j t)) := fun j ↦
    Measurable.iInf fun k ↦ ((hσ_meas k).add (hτ_meas j)).norm.pow_const 2
  have hbound_C : ∀ t ∈ Set.Icc a b, ∀ w ∈ W t,
      sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t) ≤ (max R_v 0 + max R_w 0) ^ 2 := fun t ht w hw ↦ by
    obtain ⟨v₀, hv₀⟩ := hne_V t ht
    have hcs : sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t) ≤ ‖v₀ + w‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨v₀, hv₀, rfl⟩
    exact hcs.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add ((hbdd_V t ht v₀ hv₀).trans (le_max_left _ _))
        ((hbdd_W t ht w hw).trans (le_max_left _ _)))) 2)
  have hM_bdd_range : ∀ t ∈ Set.Icc a b, BddAbove (Set.range fun j : ℕ ↦ f t (τ j t)) :=
    fun t ht ↦ ⟨(max R_v 0 + max R_w 0) ^ 2, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [hf_eq_sInf t ht]
      exact hbound_C t ht _ (by
        have h := hτ_mem j t; rwa [show Φ_W t = W t from ite_eq_left ht] at h)⟩
  have hM_eq : ∀ t ∈ Set.Icc a b,
      sSup ((fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) '' W t) =
        ⨆ j : ℕ, f t (τ j t) := fun t ht ↦ by
    have hW_eq : W t = closure (Set.range (fun j ↦ τ j t)) := by
      have h := hτ_dense t; rwa [show Φ_W t = W t from ite_eq_left ht] at h
    have hcont_g : Continuous (fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) := by
      have heq_dist : (fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) =
          fun w ↦ (Metric.infDist (-w) (V t)) ^ 2 := by
        ext w
        have h1 : Metric.infDist (-w) (V t) = sInf ((fun v : E ↦ ‖v + w‖) '' V t) := by
          let _ : Nonempty (V t) := (hne_V t ht).to_subtype
          rw [Metric.infDist_eq_iInf]
          refine le_antisymm (le_csInf ((hne_V t ht).image _) ?_) (le_ciInf fun v ↦ ?_)
          · rintro _ ⟨v, hv, rfl⟩
            have hle := ciInf_le (f := fun v' : V t ↦ dist (-w) (v' : E))
              ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨v, hv⟩
            have hnorm : dist (-w) v = ‖v + w‖ := by rw [dist_eq_norm', sub_neg_eq_add]
            dsimp only
            rw [← hnorm]; exact hle
          · refine csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨v.1, v.2, ?_⟩
            dsimp only; rw [dist_eq_norm', sub_neg_eq_add]
        obtain ⟨v₀, hv₀, hv₀_min⟩ := (hcomp_V t ht).exists_isMinOn (hne_V t ht)
          (continuous_id.add continuous_const).norm.continuousOn
        have hs1 : sInf ((fun v : E ↦ ‖v + w‖) '' V t) = ‖v₀ + w‖ :=
          le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨v₀, hv₀, rfl⟩)
            (le_csInf ((hne_V t ht).image _) (by rintro _ ⟨v, hv, rfl⟩; exact hv₀_min hv))
        have hs2 : sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t) = ‖v₀ + w‖ ^ 2 :=
          le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨v₀, hv₀, rfl⟩)
            (le_csInf ((hne_V t ht).image _)
              (by rintro _ ⟨v, hv, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hv₀_min hv) 2))
        rw [h1, hs1, hs2]
      rw [heq_dist]
      exact ((Metric.lipschitz_infDist_pt (V t)).continuous.comp continuous_neg).pow 2
    have hbdd_M : BddAbove ((fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) '' W t) :=
      ((hcomp_W t ht).image hcont_g).bddAbove
    refine le_antisymm (csSup_le ((hne_W t ht).image _) ?_) (ciSup_le fun j ↦ ?_)
    · rintro _ ⟨w, hwW, rfl⟩
      rw [hW_eq] at hwW
      by_contra! hlt
      obtain ⟨U, hU_sub, hUo, hwU⟩ := mem_nhds_iff.1
        ((isOpen_Ioi (a := ⨆ j : ℕ, f t (τ j t))).preimage hcont_g |>.mem_nhds hlt)
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.1 hUo w hwU
      obtain ⟨_, ⟨j, rfl⟩, hjU⟩ := Metric.mem_closure_iff.1 hwW δ hδ
      have hj_gt : ⨆ m : ℕ, f t (τ m t) < f t (τ j t) := by
        rw [hf_eq_sInf t ht]; exact hU_sub (hδ_ball (by simpa [dist_comm] using hjU))
      linarith [le_ciSup (hM_bdd_range t ht) j]
    · have hjW : τ j t ∈ W t := by
        have h := hτ_mem j t; rwa [show Φ_W t = W t from ite_eq_left ht] at h
      rw [hf_eq_sInf t ht]; exact le_csSup hbdd_M ⟨τ j t, hjW, rfl⟩
  let M_fun : ℝ → ℝ := fun t ↦ ⨆ j : ℕ, f t (τ j t)
  have hM_meas : Measurable M_fun := Measurable.iSup hval_meas
  have hM_bdd : ∀ t ∈ Set.Icc a b, ‖M_fun t‖ ≤ (max R_v 0 + max R_w 0) ^ 2 := fun t ht ↦ by
    rw [Real.norm_of_nonneg (le_ciSup_of_le (hM_bdd_range t ht) 0 (le_ciInf fun k ↦ sq_nonneg _))]
    refine ciSup_le fun j ↦ ?_
    rw [hf_eq_sInf t ht]
    exact hbound_C t ht (τ j t) (by
      have h := hτ_mem j t; rwa [show Φ_W t = W t from ite_eq_left ht] at h)
  have hM_int : IntervalIntegrable M_fun volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top hM_meas.aestronglyMeasurable
      ((max R_v 0 + max R_w 0) ^ 2)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hM_bdd t ht)
  rw [intervalIntegral.integral_congr fun t ht ↦
    hM_eq t (by rw [Set.uIcc_of_le hab.le] at ht; exact ht)]
  have hσ0_mem : ∀ t ∈ Set.Icc a b, τ 0 t ∈ W t := fun t ht ↦ by
    have h := hτ_mem 0 t; rwa [show Φ_W t = W t from ite_eq_left ht] at h
  obtain ⟨w₀_lp, hw₀_lp_mem, _⟩ := memLp_toLp_mem_integralLpSelectors (hτ_meas 0)
    ⟨R_w, fun t ht ↦ hbdd_W t ht _ (hσ0_mem t ht)⟩ hσ0_mem
  have hupper_all : ∀ y ∈ (fun w : Lp E 2 (volume.restrict (Set.Icc a b)) ↦
      sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w‖ ^ 2) ''
        integralLpSelectors V a b)) '' integralLpSelectors W a b,
      y ≤ ∫ t in a..b, M_fun t := by
    rintro _ ⟨w_lp, ⟨w_f, hw_m, hw_bdd, hw_W, hw_ae⟩, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, hinf_eq⟩ := sInf_integralLpSelectors_norm_add_sq_eq hab hne_V
      hconv_V hcomp_V hmeas_V hbdd_V hw_m hw_bdd hw_ae
    dsimp only
    rw [hinf_eq]
    have hinf_int : IntervalIntegrable (fun t ↦ sInf ((fun v : E ↦ ‖v + w_f t‖ ^ 2) '' V t))
        volume a b := by
      have hwf_meas : Measurable (fun t ↦ f t (w_f t)) :=
        Measurable.iInf fun k ↦ ((hσ_meas k).add hw_m).norm.pow_const 2
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      refine (IntegrableOn.of_bound isCompact_Icc.measure_lt_top hwf_meas.aestronglyMeasurable
        ((max R_v 0 + max R_w 0) ^ 2)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [Real.norm_of_nonneg (le_ciInf fun k ↦ sq_nonneg _)]
            change f t (w_f t) ≤ _
            rw [hf_eq_sInf t ht]
            exact hbound_C t ht _ (hw_W t ht))).congr_fun
        (fun t ht ↦ hf_eq_sInf t ht (w_f t)) measurableSet_Icc
    refine intervalIntegral.integral_mono_on hab.le hinf_int hM_int fun t ht ↦ ?_
    dsimp only [M_fun]
    rw [← hM_eq t ht]
    exact le_csSup ⟨(max R_v 0 + max R_w 0) ^ 2, fun _ ⟨w', hw', h⟩ ↦ h ▸ hbound_C t ht w' hw'⟩
      ⟨w_f t, hw_W t ht, rfl⟩
  have hbdd_sup : BddAbove ((fun w : Lp E 2 (volume.restrict (Set.Icc a b)) ↦
      sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w‖ ^ 2) ''
        integralLpSelectors V a b)) '' integralLpSelectors W a b) :=
    ⟨∫ t in a..b, M_fun t, hupper_all⟩
  refine le_antisymm (csSup_le ⟨_, ⟨w₀_lp, hw₀_lp_mem, rfl⟩⟩ hupper_all) ?_
  let G : ℕ → ℝ → ℝ := fun N t ↦
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun j ↦ f t (τ j t))
  have hG_meas : ∀ N, Measurable (G N) := measurable_sup'_range _ hval_meas
  have hG_bdd : ∀ N, ∀ t ∈ Set.Icc a b, ‖G N t‖ ≤ (max R_v 0 + max R_w 0) ^ 2 := fun N t ht ↦ by
    have hnn : 0 ≤ G N t := (le_ciInf fun k ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun j ↦ f t (τ j t)) (Finset.mem_range.2 (Nat.zero_lt_succ N)))
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [hf_eq_sInf t ht]
    exact hbound_C t ht _ (by
      have h := hτ_mem j t; rwa [show Φ_W t = W t from ite_eq_left ht] at h)
  have hG_lim : ∀ t ∈ Set.Icc a b, Tendsto (fun N ↦ G N t) atTop (𝓝 (M_fun t)) := fun t ht ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := exists_lt_of_lt_ciSup (by linarith : M_fun t - ε < ⨆ j : ℕ, f t (τ j t))
    refine ⟨j₀, fun N hN ↦ ?_⟩
    have hle1 : M_fun t - ε < G N t := hj₀.trans_le
      (Finset.le_sup' (fun j ↦ f t (τ j t)) (Finset.mem_range.2 (Nat.lt_succ_of_le hN)))
    have hle2 : G N t ≤ M_fun t := Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hM_bdd_range t ht) j
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hlim_seq : Tendsto (fun N : ℕ ↦ ∫ t in a..b, G N t) atTop (𝓝 (∫ t in a..b, M_fun t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (max R_v 0 + max R_w 0) ^ 2) (Eventually.of_forall fun N ↦
        (hG_meas N).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N ↦ Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le hab.le] at ht
      exact hG_bdd N t ⟨ht.1.le, ht.2⟩
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le hab.le] at ht
      exact hG_lim t ⟨ht.1.le, ht.2⟩
  refine le_of_tendsto hlim_seq (Eventually.of_forall fun N ↦ ?_)
  obtain ⟨kfn, hkfn_le, _, hkfn_max, hkfn_meas⟩ :=
    measurable_selectFinRange N τ hτ_meas (fun j t ↦ f t (τ j t)) hval_meas
  let wN_f : ℝ → E := fun t ↦ τ (kfn t) t
  have hwN_W : ∀ t ∈ Set.Icc a b, wN_f t ∈ W t := fun t ht ↦ by
    have h := hτ_mem (kfn t) t; rwa [show Φ_W t = W t from ite_eq_left ht] at h
  have hwN_bdd : ∃ Mw, ∀ t ∈ Set.Icc a b, ‖wN_f t‖ ≤ Mw :=
    ⟨R_w, fun t ht ↦ hbdd_W t ht _ (hwN_W t ht)⟩
  obtain ⟨wN_lp, hwN_mem, hwN_ae⟩ := memLp_toLp_mem_integralLpSelectors hkfn_meas hwN_bdd hwN_W
  obtain ⟨_, _, _, _, _, _, _, _, hinfN⟩ := sInf_integralLpSelectors_norm_add_sq_eq hab hne_V
    hconv_V hcomp_V hmeas_V hbdd_V hkfn_meas hwN_bdd hwN_ae
  have hGN_eq : ∀ t ∈ Set.Icc a b, G N t = sInf ((fun v : E ↦ ‖v + wN_f t‖ ^ 2) '' V t) :=
    fun t ht ↦ by
      rw [← hf_eq_sInf t ht (wN_f t)]
      exact le_antisymm
        (Finset.sup'_le _ _ fun j hj ↦ hkfn_max t j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
        (Finset.le_sup' (fun j ↦ f t (τ j t))
          (Finset.mem_range.2 (Nat.lt_succ_of_le (hkfn_le t))))
  have hint_GN : ∫ t in a..b, G N t =
      sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + wN_lp‖ ^ 2) ''
        integralLpSelectors V a b) := by
    rw [hinfN]
    exact intervalIntegral.integral_congr fun t ht ↦ hGN_eq t (by
      rw [Set.uIcc_of_le hab.le] at ht; exact ht)
  rw [hint_GN]
  exact le_csSup hbdd_sup ⟨wN_lp, hwN_mem, rfl⟩

/-- Exact integral max–min interchange in `StrongDual ℝ (PiecewiseContIcc E a b hab)`. -/
theorem sSup_sInf_integralDualSelectors_norm_add_sq_eq_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b R_v R_w : ℝ} (hab : a < b) {V W : ℝ → Set E}
    (hne_V : ∀ t ∈ Set.Icc a b, (V t).Nonempty)
    (hconv_V : ∀ t ∈ Set.Icc a b, Convex ℝ (V t))
    (hcomp_V : ∀ t ∈ Set.Icc a b, IsCompact (V t))
    (hmeas_V : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then V t else {(0 : E)}))
    (hbdd_V : ∀ t ∈ Set.Icc a b, ∀ v ∈ V t, ‖v‖ ≤ R_v)
    (hne_W : ∀ t ∈ Set.Icc a b, (W t).Nonempty)
    (hcomp_W : ∀ t ∈ Set.Icc a b, IsCompact (W t))
    (hmeas_W : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then W t else {(0 : E)}))
    (hbdd_W : ∀ t ∈ Set.Icc a b, ∀ w ∈ W t, ‖w‖ ≤ R_w) :
    sSup ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦
        sInf ((fun ζ : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ ‖ζ + η‖ ^ 2) ''
          integralDualSelectors V a b hab)) '' integralDualSelectors W a b hab) =
      ∫ t in a..b, sSup ((fun w : E ↦ sInf ((fun v : E ↦ ‖v + w‖ ^ 2) '' V t)) '' W t) := by
  let Φ := (denseLinearIsometryDualEquiv
    (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab))
    PiecewiseContIcc.toLpIsometry_denseRange).symm
  have hnorm_eq : ∀ u v : Lp E 2 (volume.restrict (Set.Icc a b)), ‖Φ u + Φ v‖ ^ 2 = ‖u + v‖ ^ 2 :=
    fun u v ↦ by rw [← map_add Φ u v, Φ.norm_map]
  have him :
      ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦
          sInf ((fun ζ : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ ‖ζ + η‖ ^ 2) ''
            integralDualSelectors V a b hab)) '' integralDualSelectors W a b hab) =
        ((fun w : Lp E 2 (volume.restrict (Set.Icc a b)) ↦
          sInf ((fun v : Lp E 2 (volume.restrict (Set.Icc a b)) ↦ ‖v + w‖ ^ 2) ''
            integralLpSelectors V a b)) '' integralLpSelectors W a b) := by
    ext r
    simp only [Set.mem_image, mem_integralDualSelectors_iff, exists_exists_and_eq_and]
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
    have him_in : ((fun ζ ↦ ‖ζ + Φ w‖ ^ 2) '' integralDualSelectors V a b hab) =
        ((fun v ↦ ‖v + w‖ ^ 2) '' integralLpSelectors V a b) := by
      ext s
      simp only [Set.mem_image, mem_integralDualSelectors_iff, exists_exists_and_eq_and]
      exact exists_congr fun v ↦ and_congr_right fun _ ↦ by rw [hnorm_eq v w]
    rw [him_in]
  rw [him]
  exact sSup_sInf_integralLpSelectors_norm_add_sq_eq_integral hab hne_V hconv_V hcomp_V hmeas_V
    hbdd_V hne_W hcomp_W hmeas_W hbdd_W

/-- Approximate steepest-descent bound for an integral quasidifferentiable functional along any
direction `G : PiecewiseContIcc E a b hab` relative to measurable selectors `wbar_f ∈ V_p` and
`vbar_f ∈ V_m` with `vbar_f t` nearest to `-wbar_f t` in `V_m t`. -/
theorem rightDirDeriv_integral_approx_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b Rm Rp : ℝ} (hab : a < b) {J : PiecewiseContIcc E a b hab → ℝ}
    {ξ : PiecewiseContIcc E a b hab} {V_m V_p : ℝ → Set E}
    (hJ : HasQuasidiffAt J ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab))
    (hbdd_m : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm)
    (hbdd_p : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp)
    (hconv_m : ∀ t ∈ Set.Icc a b, Convex ℝ (V_m t))
    {vbar_f wbar_f : ℝ → E}
    (hv_meas : Measurable vbar_f) (hw_meas : Measurable wbar_f)
    (hv_mem : ∀ t ∈ Set.Icc a b, vbar_f t ∈ V_m t)
    (hw_mem : ∀ t ∈ Set.Icc a b, wbar_f t ∈ V_p t)
    (hmin : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖vbar_f t + wbar_f t‖ ^ 2 ≤ ‖v + wbar_f t‖ ^ 2)
    (G : PiecewiseContIcc E a b hab) :
    rightDirDeriv J ξ G ≤ -(∫ t in a..b, ‖vbar_f t + wbar_f t‖ ^ 2) +
      (√(b - a) * (max Rm 0 + max Rp 0)) *
        √(∫ t in a..b, ‖G.extend t + (vbar_f t + wbar_f t)‖ ^ 2) := by
  have hv_bdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖vbar_f t‖ ≤ M :=
    ⟨max Rm 0, fun t ht ↦ (hbdd_m t ht _ (hv_mem t ht)).trans (le_max_left _ _)⟩
  have hw_bdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖wbar_f t‖ ≤ M :=
    ⟨max Rp 0, fun t ht ↦ (hbdd_p t ht _ (hw_mem t ht)).trans (le_max_left _ _)⟩
  obtain ⟨vbar_lp, _, hvbar_ae⟩ := memLp_toLp_mem_integralLpSelectors hv_meas hv_bdd hv_mem
  obtain ⟨wbar_lp, hwbar_mem, hwbar_ae⟩ := memLp_toLp_mem_integralLpSelectors hw_meas hw_bdd hw_mem
  let p_lp : Lp E 2 (volume.restrict (Set.Icc a b)) := -(vbar_lp + wbar_lp)
  have hp_ae : p_lp =ᵐ[volume.restrict (Set.Icc a b)] fun t ↦ -(vbar_f t + wbar_f t) := by
    filter_upwards [hvbar_ae, hwbar_ae, Lp.coeFn_neg (vbar_lp + wbar_lp),
      Lp.coeFn_add vbar_lp wbar_lp] with t htv htw hneg hadd
    simp only [p_lp, hneg, Pi.neg_apply, hadd, Pi.add_apply, htv, htw]
  have hvar : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, 0 ≤ ⟪vbar_f t + wbar_f t, v - vbar_f t⟫_ℝ :=
    fun t ht v hv' ↦ by
      by_contra hlt
      push Not at hlt
      set a₀ : ℝ := ⟪vbar_f t + wbar_f t, v - vbar_f t⟫_ℝ
      set b₀ : ℝ := ‖v - vbar_f t‖ ^ 2
      set s : ℝ := min (1 / 2) (-a₀ / (b₀ + 1))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (neg_pos.2 hlt) (by positivity))
      have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hmem : (1 - s) • vbar_f t + s • v ∈ V_m t :=
        hconv_m t ht (hv_mem t ht) hv' (sub_nonneg.2 hs_lt_one.le) hs_pos.le (sub_add_cancel 1 s)
      have hsq : ‖(1 - s) • vbar_f t + s • v + wbar_f t‖ ^ 2 =
          ‖vbar_f t + wbar_f t‖ ^ 2 + 2 * s * a₀ + s ^ 2 * b₀ := by
        have heq : (1 - s) • vbar_f t + s • v + wbar_f t =
            (vbar_f t + wbar_f t) + s • (v - vbar_f t) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
          mul_pow]
        dsimp [a₀, b₀]; ring
      have hle := hmin t ht ((1 - s) • vbar_f t + s • v) hmem
      rw [hsq] at hle
      have hneg_quad : 2 * a₀ + s * b₀ < 0 := by
        have hsb : s * (b₀ + 1) ≤ -a₀ :=
          (le_div_iff₀ (by positivity : 0 < b₀ + 1)).1 (min_le_right _ _)
        nlinarith
      have hpos_quad : 0 ≤ s * (2 * a₀ + s * b₀) := by nlinarith
      exact not_lt_of_ge hpos_quad (mul_neg_of_pos_of_neg hs_pos hneg_quad)
  have hdiff_ae : G.toLp - p_lp =ᵐ[volume.restrict (Set.Icc a b)]
      fun t ↦ G.extend t + (vbar_f t + wbar_f t) := by
    filter_upwards [G.toLp_ae_eq, hp_ae, Lp.coeFn_sub G.toLp p_lp] with t htg htp hsub
    rw [hsub, Pi.sub_apply, htg, htp, sub_neg_eq_add]
  have hdiff_norm : ‖G.toLp - p_lp‖ = √(∫ t in a..b, ‖G.extend t + (vbar_f t + wbar_f t)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_integral_eq_integral_norm_sq hab.le hdiff_ae]
  have hsum_norm : ‖vbar_lp + wbar_lp‖ ^ 2 = ∫ t in a..b, ‖vbar_f t + wbar_f t‖ ^ 2 := by
    have hae : vbar_lp + wbar_lp =ᵐ[volume.restrict (Set.Icc a b)]
        fun t ↦ vbar_f t + wbar_f t := by
      filter_upwards [hvbar_ae, hwbar_ae, Lp.coeFn_add vbar_lp wbar_lp] with t htv htw hadd
      rw [hadd, Pi.add_apply, htv, htw]
    exact norm_sq_integral_eq_integral_norm_sq hab.le hae
  have hsup_le : sSup ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η G) ''
      integralDualSelectors V_m a b hab) ≤
      ⟪vbar_lp, p_lp⟫_ℝ + √(b - a) * max Rm 0 * ‖G.toLp - p_lp‖ := by
    refine csSup_le (hJ.subdiff_nonempty.image _) ?_
    rintro _ ⟨η, ⟨u, hu_mem, rfl⟩, rfl⟩
    rcases hu_mem with ⟨vf, hvf_m, _, hvf_mem, huvf⟩
    dsimp only
    rw [eval_integralDualSelectors_eq huvf G]
    have heq_G : ∫ t in a..b, ⟪vf t, G.extend t⟫_ℝ = ⟪u, G.toLp⟫_ℝ := by
      rw [L2.inner_def]
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
          ⟪(u : ℝ → E) t, (G.toLp : ℝ → E) t⟫_ℝ = ⟪vf t, G.extend t⟫_ℝ := by
        filter_upwards [huvf, G.toLp_ae_eq] with t htu htg
        rw [htu, htg]
      rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
    have hle_p : ⟪u, p_lp⟫_ℝ ≤ ⟪vbar_lp, p_lp⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
          ⟪(u : ℝ → E) t, (p_lp : ℝ → E) t⟫_ℝ ≤ ⟪(vbar_lp : ℝ → E) t, (p_lp : ℝ → E) t⟫_ℝ := by
        filter_upwards [huvf, hvbar_ae, hp_ae, ae_restrict_mem measurableSet_Icc]
          with t htu htv htp ht_icc
        rw [htu, htv, htp]
        have h1 := hvar t ht_icc (vf t) (hvf_mem t ht_icc)
        have h2 : ⟪vf t, -(vbar_f t + wbar_f t)⟫_ℝ - ⟪vbar_f t, -(vbar_f t + wbar_f t)⟫_ℝ =
            -⟪vbar_f t + wbar_f t, vf t - vbar_f t⟫_ℝ := by
          rw [← inner_sub_left, inner_neg_right, real_inner_comm]
        linarith
      exact integral_mono_ae (L2.integrable_inner u p_lp) (L2.integrable_inner vbar_lp p_lp) hle_ae
    have hu_norm : ‖u‖ ≤ √(b - a) * max Rm 0 :=
      norm_le_of_mem_integralLpSelectors hab.le (le_max_right Rm 0)
        (fun t ht v hv ↦ (hbdd_m t ht v hv).trans (le_max_left _ _)) ⟨vf, hvf_m,
          ⟨max Rm 0, fun t ht ↦ (hbdd_m t ht _ (hvf_mem t ht)).trans (le_max_left _ _)⟩,
          hvf_mem, huvf⟩
    calc ∫ t in a..b, ⟪vf t, G.extend t⟫_ℝ = ⟪u, G.toLp⟫_ℝ := heq_G
      _ = ⟪u, p_lp⟫_ℝ + ⟪u, G.toLp - p_lp⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
      _ ≤ ⟪vbar_lp, p_lp⟫_ℝ + ‖u‖ * ‖G.toLp - p_lp‖ :=
          add_le_add hle_p (real_inner_le_norm _ _)
      _ ≤ ⟪vbar_lp, p_lp⟫_ℝ + (√(b - a) * max Rm 0) * ‖G.toLp - p_lp‖ := by
          gcongr
  have hinf_le : sInf ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η G) ''
      integralDualSelectors V_p a b hab) ≤
      ⟪wbar_lp, p_lp⟫_ℝ + √(b - a) * max Rp 0 * ‖G.toLp - p_lp‖ := by
    set ι := PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)
    set hι := PiecewiseContIcc.toLpIsometry_denseRange (E := E) (a := a) (b := b) (hab := hab)
    have hmem_eval : sInf ((fun η : StrongDual ℝ (PiecewiseContIcc E a b hab) ↦ η G) ''
        integralDualSelectors V_p a b hab) ≤
        ((denseLinearIsometryDualEquiv ι hι).symm wbar_lp) G :=
      csInf_le (hJ.superdiff_isWeakStarCompact.bddBelow_eval G)
        ⟨(denseLinearIsometryDualEquiv ι hι).symm wbar_lp, ⟨wbar_lp, hwbar_mem, rfl⟩, rfl⟩
    have hw_eq : ((denseLinearIsometryDualEquiv ι hι).symm wbar_lp) G = ⟪wbar_lp, G.toLp⟫_ℝ := by
      rw [denseLinearIsometryDualEquiv_symm_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
        PiecewiseContIcc.toLpIsometry_apply]
    have hw_norm : ‖wbar_lp‖ ≤ √(b - a) * max Rp 0 :=
      norm_le_of_mem_integralLpSelectors hab.le (le_max_right Rp 0)
        (fun t ht w hw ↦ (hbdd_p t ht w hw).trans (le_max_left _ _)) hwbar_mem
    have hle_err :
        ⟪wbar_lp, G.toLp⟫_ℝ ≤ ⟪wbar_lp, p_lp⟫_ℝ + (√(b - a) * max Rp 0) * ‖G.toLp - p_lp‖ :=
      calc ⟪wbar_lp, G.toLp⟫_ℝ = ⟪wbar_lp, p_lp⟫_ℝ + ⟪wbar_lp, G.toLp - p_lp⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
        _ ≤ ⟪wbar_lp, p_lp⟫_ℝ + ‖wbar_lp‖ * ‖G.toLp - p_lp‖ :=
            add_le_add le_rfl (real_inner_le_norm _ _)
        _ ≤ ⟪wbar_lp, p_lp⟫_ℝ + (√(b - a) * max Rp 0) * ‖G.toLp - p_lp‖ := by gcongr
    linarith [hmem_eval, hw_eq, hle_err]
  have hinner_sum : ⟪vbar_lp, p_lp⟫_ℝ + ⟪wbar_lp, p_lp⟫_ℝ = -‖vbar_lp + wbar_lp‖ ^ 2 := by
    rw [← inner_add_left]
    simp only [p_lp, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [hJ.rightDirDeriv_eq G, ← hdiff_norm, ← hsum_norm]
  have hbound := add_le_add hsup_le hinf_le
  linarith [hbound, hinner_sum,
    show √(b - a) * max Rm 0 * ‖G.toLp - p_lp‖ + √(b - a) * max Rp 0 * ‖G.toLp - p_lp‖ =
      √(b - a) * (max Rm 0 + max Rp 0) * ‖G.toLp - p_lp‖ by ring]

/-- Exact steepest-descent bound when `G : PiecewiseContIcc E a b hab` realizes
`-(vbar_f + wbar_f)` almost everywhere on `[a, b]`. -/
theorem rightDirDeriv_integral_descent_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b Rm Rp : ℝ} (hab : a < b) {J : PiecewiseContIcc E a b hab → ℝ}
    {ξ : PiecewiseContIcc E a b hab} {V_m V_p : ℝ → Set E}
    (hJ : HasQuasidiffAt J ξ
      (integralDualSelectors V_m a b hab) (integralDualSelectors V_p a b hab))
    (hbdd_m : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖v‖ ≤ Rm)
    (hbdd_p : ∀ t ∈ Set.Icc a b, ∀ w ∈ V_p t, ‖w‖ ≤ Rp)
    (hconv_m : ∀ t ∈ Set.Icc a b, Convex ℝ (V_m t))
    {vbar_f wbar_f : ℝ → E}
    (hv_meas : Measurable vbar_f) (hw_meas : Measurable wbar_f)
    (hv_mem : ∀ t ∈ Set.Icc a b, vbar_f t ∈ V_m t)
    (hw_mem : ∀ t ∈ Set.Icc a b, wbar_f t ∈ V_p t)
    (hmin : ∀ t ∈ Set.Icc a b, ∀ v ∈ V_m t, ‖vbar_f t + wbar_f t‖ ^ 2 ≤ ‖v + wbar_f t‖ ^ 2)
    (G : PiecewiseContIcc E a b hab)
    (hG : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), G.extend t = -(vbar_f t + wbar_f t)) :
    rightDirDeriv J ξ G ≤ -∫ t in a..b, ‖vbar_f t + wbar_f t‖ ^ 2 := by
  have happrox := rightDirDeriv_integral_approx_le hab hJ hbdd_m hbdd_p hconv_m hv_meas hw_meas
    hv_mem hw_mem hmin G
  have hzero : ∫ t in a..b, ‖G.extend t + (vbar_f t + wbar_f t)‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hG] with t ht
    simp [ht]
  rw [hzero, Real.sqrt_zero, mul_zero, add_zero] at happrox
  exact happrox

end IntegralMaxMin

/-! ### Part 4: Non-Vacuity Witness -/

section Witnesses

private lemma witness_e0_inner (e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ = WithLp.toLp 2 ![1])
    (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ⟪c • e₀, y⟫_ℝ = c * y 0 := by
  subst he₀
  rw [inner_smul_left, PiLp.inner_apply]
  simp

private lemma witness_e0_norm_sq (e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ = WithLp.toLp 2 ![1])
    (c : ℝ) : ‖c • e₀‖ ^ 2 = c ^ 2 := by
  subst he₀
  have hn : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]

private lemma witness_diff_quot (t α x : ℝ) (hα : 0 < α) :
    (|α * x| + (t + 2) * (α * x) - (|(0 : ℝ)| + (t + 2) * 0)) / α = |x| + (t + 2) * x := by
  simp only [abs_zero, mul_zero, add_zero, sub_zero, abs_mul, abs_of_pos hα]
  field_simp [hα.ne']

/-- Non-vacuity witness for `hasQuasidiffAt_integral`,
`sSup_sInf_integralDualSelectors_norm_add_sq_eq_integral`, and `rightDirDeriv_integral_descent_le`
on `EuclideanSpace ℝ (Fin 1)` for
`J η = ∫ t in 0..1, (|(η.extend t) 0| + (t + 2) * (η.extend t) 0)` at `ξ = 0`. -/
theorem integral_abs_add_mul_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let V_m : ℝ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ (fun c : ℝ ↦ c • e₀) '' Set.Icc (t + 1) (t + 3)
    let V_p : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {0}
    let J : PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one → ℝ :=
      fun η ↦ ∫ t in (0 : ℝ)..1, (|(η.extend t) 0| + (t + 2) * (η.extend t) 0)
    let G : PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one :=
      ContIcc.toPiecewise ⟨fun t ↦ (-(t.1 + 1)) • e₀,
        ((continuous_subtype_val.add continuous_const).neg).smul continuous_const⟩
    HasQuasidiffAt J 0 (integralDualSelectors V_m 0 1 zero_lt_one)
        (integralDualSelectors V_p 0 1 zero_lt_one) ∧
      sSup ((fun η :
          StrongDual ℝ (PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one) ↦
          sInf ((fun ζ ↦ ‖ζ + η‖ ^ 2) '' integralDualSelectors V_m 0 1 zero_lt_one)) ''
        integralDualSelectors V_p 0 1 zero_lt_one) = (7 / 3 : ℝ) ∧
      rightDirDeriv J 0 G = (-7 / 3 : ℝ) := by
  intro e₀ V_m V_p J G
  have heval_inner : ∀ (t : ℝ) (g : EuclideanSpace ℝ (Fin 1)),
      sSup ((fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪v, g⟫_ℝ) '' V_m t) =
        |g 0| + (t + 2) * g 0 := fun t g ↦ by
    have him : (fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪v, g⟫_ℝ) '' V_m t =
        (fun c : ℝ ↦ c * g 0) '' Set.Icc (t + 1) (t + 3) := by
      ext r
      simp only [V_m, Set.mem_image, exists_exists_and_eq_and]
      exact exists_congr fun c ↦ and_congr_right fun _ ↦ by rw [witness_e0_inner e₀ rfl]
    rw [him]
    have hne : ((fun c : ℝ ↦ c * g 0) '' Set.Icc (t + 1) (t + 3)).Nonempty :=
      ⟨(t + 1) * g 0, t + 1, ⟨le_rfl, by linarith⟩, rfl⟩
    have hbdd : BddAbove ((fun c : ℝ ↦ c * g 0) '' Set.Icc (t + 1) (t + 3)) :=
      ⟨4 * |g 0| + |t| * |g 0|, by
        rintro _ ⟨c, hc, rfl⟩
        have hc_abs : |c| ≤ |t| + 3 :=
          abs_le.2 ⟨by linarith [hc.1, neg_abs_le t], by linarith [hc.2, le_abs_self t]⟩
        calc c * g 0 ≤ |c * g 0| := le_abs_self _
          _ = |c| * |g 0| := abs_mul _ _
          _ ≤ (|t| + 3) * |g 0| := mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _)
          _ ≤ (4 + |t|) * |g 0| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = 4 * |g 0| + |t| * |g 0| := by ring⟩
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      rcases le_total 0 (g 0) with hg | hg
      · rw [abs_of_nonneg hg]; nlinarith [hc.2]
      · rw [abs_of_nonpos hg]; nlinarith [hc.1]
    · rcases le_total 0 (g 0) with hg | hg
      · rw [abs_of_nonneg hg]
        exact (le_csSup hbdd ⟨t + 3, ⟨by linarith, le_rfl⟩, rfl⟩).trans_eq' (by ring)
      · rw [abs_of_nonpos hg]
        exact (le_csSup hbdd ⟨t + 1, ⟨le_rfl, by linarith⟩, rfl⟩).trans_eq' (by ring)
  have hqd_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasInnerQuasidiffAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| + (t + 2) * y 0) 0
        (V_m t) (V_p t) := fun t _ ↦ by
    have hvm_eq : V_m t =
        ⇑(LinearMap.smulRight (LinearMap.id (R := ℝ)) e₀) '' Set.Icc (t + 1) (t + 3) := rfl
    refine ⟨⟨(t + 1) • e₀, t + 1, ⟨le_rfl, by linarith⟩, rfl⟩,
      hvm_eq ▸ (convex_Icc (t + 1) (t + 3)).linear_image
        (LinearMap.smulRight (LinearMap.id (R := ℝ)) e₀),
      (isCompact_Icc.image (continuous_id.smul continuous_const)).image
        (toWeakSpaceCLM ℝ _).continuous,
      ⟨0, rfl⟩, convex_singleton 0,
      by rw [Set.image_singleton, map_zero]; exact isCompact_singleton, fun g ↦ ?_⟩
    have hinf : sInf ((fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪w, g⟫_ℝ) '' V_p t) = 0 := by simp [V_p]
    rw [heval_inner t g, hinf, add_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simpa [PiLp.smul_apply, smul_eq_mul, e₀] using (witness_diff_quot t α (g 0) hα).symm
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ |p.1 0| + (p.2 + 2) * p.1 0)
      (Set.univ ×ˢ Set.Icc 0 1) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).abs.add
      ((continuous_snd.add continuous_const).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst))).continuousOn
  have hupper_m : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc (0 : ℝ) 1) V_m := by
    rw [PaperLib.VariationalAnalysis.isUpperContinuousOn_iff]
    intro t ht
    rw [PaperLib.VariationalAnalysis.isUpperContinuousAt_iff]
    refine ⟨ht, fun U hUo hsub ↦ ?_⟩
    have hι : Continuous (fun c : ℝ ↦ c • e₀) := continuous_id.smul continuous_const
    obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open (hUo.preimage hι)
      (fun c hc ↦ hsub ⟨c, hc, rfl⟩)
    refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, fun s hs y hy ↦ ?_⟩
    rcases hy with ⟨c, hc, rfl⟩
    have hst : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs.1
    let c' : ℝ := max (t + 1) (min (t + 3) c)
    have hc' : c' ∈ Set.Icc (t + 1) (t + 3) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hdist : dist c c' < δ := by
      rw [Real.dist_eq]
      rcases le_total c (t + 1) with h1 | h1
      · dsimp only [c']
        rw [max_eq_left (min_le_of_right_le h1), abs_of_nonpos (by linarith)]
        linarith [hc.1, (abs_lt.1 hst).1]
      · rcases le_total c (t + 3) with h2 | h2
        · rw [show c' = c by simp [c', min_eq_right h2, max_eq_right h1], sub_self, abs_zero]
          exact hδ
        · rw [show c' = t + 3 by simp [c', min_eq_left h2], abs_of_nonneg (by linarith)]
          linarith [hc.2, (abs_lt.1 hst).2]
    exact hthick (Metric.mem_thickening_iff.2 ⟨c', hc', hdist⟩)
  have hupper_p : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc (0 : ℝ) 1) V_p :=
    PaperLib.VariationalAnalysis.isUpperContinuousOn_const _ _
  have hqd_dual : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasQuasidiffAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| + (t + 2) * y 0)
        ((0 : PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one).extend t)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) '' V_m t)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) '' V_p t) := fun t ht ↦ by
    rw [PiecewiseContIcc.extend_zero]
    exact hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 (hqd_pt t ht)
  have hφ_qd : HasAbsUnifQuasidiffOn
      (fun (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ |y 0| + (t + 2) * y 0)
      (0 : PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one).extend 0 1
      (fun t ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) '' V_m t)
      (fun t ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) '' V_p t) := by
    refine ⟨hqd_dual, fun g _ ε hε ↦ ⟨1, zero_lt_one, fun α hα t ht ↦ ?_⟩⟩
    have hdir0 : HasRightDirDeriv
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| + (t + 2) * y 0) 0 (g t)
        (|(g t) 0| + (t + 2) * (g t) 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      simpa [PiLp.smul_apply, smul_eq_mul] using (witness_diff_quot t a ((g t) 0) ha).symm
    have hdir := (hqd_dual t ht).hasRightDirDeriv (g t)
    rw [PiecewiseContIcc.extend_zero] at hdir ⊢
    rw [hdir.unique hdir0]
    have hquot : (|((0 : EuclideanSpace ℝ (Fin 1)) + α • g t) 0| +
          (t + 2) * ((0 : EuclideanSpace ℝ (Fin 1)) + α • g t) 0 -
          (|(0 : EuclideanSpace ℝ (Fin 1)) 0| + (t + 2) * (0 : EuclideanSpace ℝ (Fin 1)) 0)) / α =
        |(g t) 0| + (t + 2) * (g t) 0 := by
      simpa [PiLp.smul_apply, smul_eq_mul] using witness_diff_quot t α ((g t) 0) hα.1
    rw [hquot, sub_self, abs_zero]
    exact hε
  have hJ_qd : HasQuasidiffAt J 0 (integralDualSelectors V_m 0 1 zero_lt_one)
      (integralDualSelectors V_p 0 1 zero_lt_one) :=
    hasQuasidiffAt_integral zero_lt_one 0 hcont hφ_qd hupper_m hupper_p
  have hne_m : ∀ t ∈ Set.Icc (0 : ℝ) 1, (V_m t).Nonempty :=
    fun t ht ↦ (hqd_pt t ht).subdiff_nonempty
  have hconv_m : ∀ t ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (V_m t) :=
    fun t ht ↦ (hqd_pt t ht).subdiff_convex
  have hcomp_m : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact (V_m t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).subdiff_isCompact_toWeakSpace
  have hmeas_m : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then V_m t else {0}) :=
    isEffrosMeasurable_Icc_extension finite_empty hcomp_m (by simpa using hupper_m) 0
  have hbdd_m : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V_m t, ‖v‖ ≤ (4 : ℝ) := by
    rintro t ht _ ⟨c, hc, rfl⟩
    have hc_le : ‖c • e₀‖ = |c| := by
      rw [← Real.sqrt_sq (norm_nonneg _), witness_e0_norm_sq e₀ rfl, Real.sqrt_sq_eq_abs]
    rw [hc_le, abs_of_nonneg (by linarith [ht.1, hc.1])]
    linarith [ht.2, hc.2]
  have hne_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, (V_p t).Nonempty :=
    fun t ht ↦ (hqd_pt t ht).superdiff_nonempty
  have hcomp_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact (V_p t) :=
    fun t ht ↦ isCompact_of_isCompact_toWeakSpace (hqd_pt t ht).superdiff_isCompact_toWeakSpace
  have hmeas_p : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then V_p t else {0}) :=
    isEffrosMeasurable_Icc_extension finite_empty hcomp_p (by simpa using hupper_p) 0
  have hbdd_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ V_p t, ‖w‖ ≤ (0 : ℝ) := by
    rintro t _ w hw; simp only [V_p, Set.mem_singleton_iff] at hw; simp [hw]
  have hint_sq : ∫ t in (0 : ℝ)..1, (t + 1) ^ 2 = (7 / 3 : ℝ) := by
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ 2) 1, integral_pow]
    norm_num
  have hpt_min_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V_m t,
      ‖(t + 1) • e₀ + (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤
        ‖v + (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
    rintro t ht _ ⟨c, hc, rfl⟩
    simp only [add_zero, witness_e0_norm_sq e₀ rfl]
    nlinarith [ht.1, hc.1]
  have hmaxmin : sSup ((fun η :
      StrongDual ℝ (PiecewiseContIcc (EuclideanSpace ℝ (Fin 1)) 0 1 zero_lt_one) ↦
      sInf ((fun ζ ↦ ‖ζ + η‖ ^ 2) '' integralDualSelectors V_m 0 1 zero_lt_one)) ''
      integralDualSelectors V_p 0 1 zero_lt_one) = (7 / 3 : ℝ) := by
    rw [sSup_sInf_integralDualSelectors_norm_add_sq_eq_integral zero_lt_one hne_m hconv_m hcomp_m
      hmeas_m hbdd_m hne_p hcomp_p hmeas_p hbdd_p]
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        sSup ((fun w ↦ sInf ((fun v ↦ ‖v + w‖ ^ 2) '' V_m t)) '' V_p t) = (t + 1) ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have him : (fun w ↦ sInf ((fun v ↦ ‖v + w‖ ^ 2) '' V_m t)) '' V_p t =
          {sInf ((fun v ↦ ‖v + (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) '' V_m t)} := by simp [V_p]
      rw [him, csSup_singleton]
      refine le_antisymm ?_ ?_
      · have hcs : sInf ((fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v + 0‖ ^ 2) '' V_m t) ≤
            ‖(t + 1) • e₀ + 0‖ ^ 2 :=
          csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
            ⟨(t + 1) • e₀, ⟨t + 1, ⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩
        exact hcs.trans_eq (by rw [add_zero, witness_e0_norm_sq e₀ rfl])
      · refine le_csInf ((hne_m t ht).image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact (hpt_min_sq t ht v hv).trans_eq' (by rw [add_zero, witness_e0_norm_sq e₀ rfl])
    rw [intervalIntegral.integral_congr hcongr, hint_sq]
  have hdesc_le : rightDirDeriv J 0 G ≤ (-7 / 3 : ℝ) := by
    have happrox := rightDirDeriv_integral_descent_le zero_lt_one hJ_qd hbdd_m hbdd_p hconv_m
      (vbar_f := fun t ↦ (t + 1) • e₀) (wbar_f := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      ((measurable_id.add measurable_const).smul measurable_const) measurable_const
      (fun t _ ↦ ⟨t + 1, ⟨le_rfl, by linarith⟩, rfl⟩) (fun _ _ ↦ rfl)
      hpt_min_sq G (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [G.extend_of_mem ht, ContIcc.toPiecewise_apply]
        simp only [ContIcc.coe_mk, add_zero, neg_smul])
    have hint_eq : ∫ t in (0 : ℝ)..1, ‖(t + 1) • e₀ + (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        (7 / 3 : ℝ) := by
      have hcongr : ∫ t in (0 : ℝ)..1, ‖(t + 1) • e₀ + (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          ∫ t in (0 : ℝ)..1, (t + 1) ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [add_zero, witness_e0_norm_sq e₀ rfl]
      rw [hcongr, hint_sq]
    rw [hint_eq] at happrox
    linarith
  have hdir_ge : (-7 / 3 : ℝ) ≤ rightDirDeriv J 0 G := by
    refine le_of_eq (Eq.symm (HasRightDirDeriv.rightDirDeriv_eq ?_))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hJ0 : J 0 = 0 := by simp [J, PiecewiseContIcc.extend_zero]
    have hJ_int : J (0 + α • G) = α * (-7 / 3 : ℝ) := by
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          |((0 + α • G).extend t) 0| + (t + 2) * ((0 + α • G).extend t) 0 =
            (-α) * (t + 1) ^ 2 := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [zero_add, PiecewiseContIcc.extend_smul, G.extend_of_mem ht, ContIcc.toPiecewise_apply]
        simp only [ContIcc.coe_mk, PiLp.smul_apply, smul_eq_mul]
        have he0_0 : e₀ 0 = 1 := rfl
        rw [he0_0, mul_one, abs_mul, abs_of_pos hα, abs_neg, abs_of_nonneg (by linarith [ht.1])]
        ring
      dsimp only [J]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hint_sq]
      ring
    rw [hJ0, hJ_int, sub_zero]
    field_simp [hα.ne']
  exact ⟨hJ_qd, hmaxmin, le_antisymm hdesc_le hdir_ge⟩

end Witnesses

end VariationalAnalysis
