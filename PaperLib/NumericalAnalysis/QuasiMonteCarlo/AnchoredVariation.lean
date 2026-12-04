module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.AnchoredDecomposition

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Almost-Everywhere Mixed Derivatives and Hardy–Krause Variation of Anchored Extensions

This module proves the almost-everywhere mixed partial derivative formula and the differential-form
Hardy–Krause variation bound for anchored integral extensions `QMC.anchoredExtension` on `[0, 1]^s`
under standard Lean axioms, using parametric Bochner primitives in `C(X, ℝ)`, the one-dimensional
Lebesgue differentiation theorem along rational difference quotients, and product-measure Fubini
disintegration.

## Main declarations

- `QMC.anchoredExtension_zero`, `QMC.hardyKrauseVariation_const`,
  `QMC.hardyKrauseVariation_anchoredExtension_zero`: vanishing-derivative and constant-function
  identities for `anchoredExtension` and `hardyKrauseVariation`.
- `QMC.ae_mixedPartialDeriv_anchoredExtension`: almost-everywhere formula for
  `mixedPartialDeriv (firstOrderMultiIndex v) (anchoredExtension g₀ c f) (coordGlue v z 1)` on
  `[0, 1]^s`.
- `QMC.hardyKrauseVariation_anchoredExtension_le`: upper bound on
  `hardyKrauseVariation (anchoredExtension g₀ c f)` for any anchor `c ∈ QMC.unitCube s` and
  integrable candidate derivative family `f`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators Topology

namespace QMC

/-! ### 1. Constant Anchored Extensions and Vanishing Hardy–Krause Variation -/

/-- When all candidate mixed partial derivatives vanish, `anchoredExtension g₀ c 0` is the constant
function `g₀`. -/
@[simp, grind =]
theorem anchoredExtension_zero {s : ℕ} (g₀ : ℝ) (c : Fin s → ℝ) :
    anchoredExtension g₀ c 0 = fun _ ↦ g₀ := by
  ext t; simp

/-- Every constant function on `Fin s → ℝ` has zero differential-form Hardy–Krause variation. -/
@[simp]
theorem hardyKrauseVariation_const {s : ℕ} (g₀ : ℝ) :
    hardyKrauseVariation (fun _ : Fin s → ℝ ↦ g₀) = 0 := by
  rw [hardyKrauseVariation_def]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hne : firstOrderMultiIndex u ≠ 0 := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1
    intro h0
    have hj0 := congrFun h0 j
    simp [hj] at hj0
  simp [mixedPartialDeriv_const, hne]

/-- The anchored integral extension with identically zero derivative family `0` has zero
Hardy–Krause variation. -/
theorem hardyKrauseVariation_anchoredExtension_zero {s : ℕ} (g₀ : ℝ) (c : Fin s → ℝ) :
    hardyKrauseVariation (anchoredExtension g₀ c 0) = 0 := by
  simp

/-! ### 2. Product-Measure, Parametric Primitive, and Lebesgue Differentiation Helpers -/

private lemma isProb_restrict_Icc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma ae_ne_restrict_Icc (a : ℝ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)), x ≠ a :=
  ae_restrict_of_ae (by simp [ae_iff, measure_singleton])

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → β} {μ : Measure α} {ν : Measure β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  calc ∫ x, g (f x) ∂μ = ∫ y, g y ∂(μ.map f) :=
        (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)).symm
    _ = ∫ y, g y ∂ν := by rw [hmp.map_eq]

private lemma integrable_smul_of_abs_le_one {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : α → ℝ} {g : α → E}
    (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x • g x) μ := by
  refine hg.norm.mono' (hk_meas.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk_le x)

private lemma integrable_mul_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k g : α → ℝ} (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x * g x) μ := by
  simpa only [smul_eq_mul] using integrable_smul_of_abs_le_one hk_meas hk_le hg

private lemma measurable_prod_le {s : ℕ} (S : Finset (Fin s)) (c : Fin s → ℝ) :
    Measurable (fun z : Fin s → ℝ ↦ ∏ j ∈ S, if c j ≤ z j then (1 : ℝ) else 0) :=
  Finset.measurable_prod S fun j _ ↦
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
      measurable_const measurable_const

private lemma abs_prod_le_le_one {s : ℕ} (S : Finset (Fin s)) (c z : Fin s → ℝ) :
    |∏ j ∈ S, if c j ≤ z j then (1 : ℝ) else 0| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num

private lemma abs_orientedKernel1D_le (a b x : ℝ) :
    |((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0))| ≤ 1 := by
  split_ifs <;> norm_num

private lemma integral_Icc_orientedKernel1D_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ψ : ℝ → E) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x =
      ∫ x in a..b, ψ x := by
  rcases le_or_gt a b with hab | hba
  · have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
    have hae : (fun x ↦ ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] Set.indicator (Set.Ioc a b) ψ := by
      filter_upwards [ae_ne_restrict_Icc a] with x hxa
      by_cases h1 : a ≤ x
      · have h1' : a < x := lt_of_le_of_ne h1 hxa.symm
        by_cases h2 : b < x
        · simp [h1, h2, Set.mem_Ioc, not_le.mpr h2]
        · simp [h1, h2, Set.mem_Ioc, h1', not_lt.mp h2]
      · simp [h1, show ¬ b < x by linarith [not_le.mp h1], Set.mem_Ioc,
          show ¬ a < x by linarith [not_le.mp h1]]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, intervalIntegral.integral_of_le hab]
  · have hsub : Set.Ioc b a ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨hb.1.trans hx.1.le, hx.2.trans ha.2⟩
    have hae : (fun x ↦ ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ -Set.indicator (Set.Ioc b a) ψ x := by
      filter_upwards [ae_ne_restrict_Icc a] with x hxa
      by_cases h2 : b < x
      · by_cases h1 : a ≤ x
        · have h1' : a < x := lt_of_le_of_ne h1 hxa.symm
          simp [h1, h2, Set.mem_Ioc, not_le.mpr h1']
        · simp [h1, h2, Set.mem_Ioc, (not_le.mp h1).le]
      · simp [h2, show ¬ a ≤ x by linarith [not_lt.mp h2], Set.mem_Ioc]
    rw [integral_congr_ae hae, integral_neg, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, intervalIntegral.integral_of_ge hba.le]

private lemma integral_Icc_orientedKernel1D_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (ψ : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) * ψ x =
      ∫ x in a..b, ψ x := by
  simpa only [smul_eq_mul] using integral_Icc_orientedKernel1D_smul ha hb ψ

private lemma measurePreserving_tail_cube (s : ℕ) :
    MeasurePreserving (fun z : Fin (s + 1) → ℝ ↦ Fin.tail z)
      (ProbabilityTheory.uniformCubeMeasure (s + 1))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  rw [uniformCubeMeasure_eq_restrict_unitCube, uniformCubeMeasure_eq_restrict_unitCube]
  exact measurePreserving_tail_unitCube s

private lemma measurePreserving_cons_cube (s : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin s → ℝ) ↦ Fin.cons p.1 p.2)
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        (ProbabilityTheory.uniformCubeMeasure s))
      (ProbabilityTheory.uniformCubeMeasure (s + 1)) := by
  have := isProb_restrict_Icc
  rw [ProbabilityTheory.uniformCubeMeasure_def, ProbabilityTheory.uniformCubeMeasure_def]
  have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).symm) =
      fun p : ℝ × (Fin s → ℝ) ↦ Fin.cons p.1 p.2 := by
    ext ⟨a, y⟩ i
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← heq]
  exact (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) 0).symm

private lemma measurePreserving_head_tail_cube (s : ℕ) :
    MeasurePreserving (fun z : Fin (s + 1) → ℝ ↦ (z 0, Fin.tail z))
      (ProbabilityTheory.uniformCubeMeasure (s + 1))
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        (ProbabilityTheory.uniformCubeMeasure s)) := by
  have := isProb_restrict_Icc
  rw [ProbabilityTheory.uniformCubeMeasure_def, ProbabilityTheory.uniformCubeMeasure_def]
  have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0)) =
      fun z : Fin (s + 1) → ℝ ↦ (z 0, Fin.tail z) := by
    funext z
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [MeasurableEquiv.piFinSuccAbove_apply]
    · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
  rw [← heq]
  exact MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) 0

private abbrev mapSucc {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  u'.map ⟨Fin.succ, Fin.succ_injective s⟩

private abbrev insZero {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  insert 0 (mapSucc u')

private lemma mapSucc_injective (s : ℕ) : Function.Injective (mapSucc (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [mapSucc] using Finset.ext_iff.mp h j.succ

private lemma insZero_injective (s : ℕ) : Function.Injective (insZero (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [insZero, mapSucc] using Finset.ext_iff.mp h j.succ

private lemma sum_nonempty_finset_succ {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin (s + 1)) → M) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅, F u =
      (∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, F (mapSucc u')) +
      ∑ u' : Finset (Fin s), F (insZero u') := by
  rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅) (fun u ↦ (0 : Fin (s + 1)) ∈ u) F,
    add_comm,
    ← Finset.sum_image (f := F) (g := mapSucc) (fun _ _ _ _ h ↦ mapSucc_injective s h),
    ← Finset.sum_image (f := F) (g := insZero) (fun _ _ _ _ h ↦ insZero_injective s h)]
  congr 1
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    refine ⟨fun ⟨hne, h0⟩ ↦ ?_, ?_⟩
    · let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
      refine ⟨u', ?_, ?_⟩
      · intro hemp; apply hne; ext i
        refine Fin.cases (by simp [h0]) (fun j ↦ ?_) i
        simpa [u'] using (show j ∉ u' by simp [hemp])
      · ext i; exact Fin.cases (by simp [mapSucc, h0]) (fun j ↦ by simp [mapSucc, u']) i
    · rintro ⟨u', hne, rfl⟩
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp
        ⟨j.succ, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩, by simp [mapSucc]⟩
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      true_and]
    refine ⟨fun ⟨_, h0⟩ ↦ ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn, ?_⟩, ?_⟩
    · ext i; exact Fin.cases (by simp [insZero, h0]) (fun j ↦ by simp [insZero, mapSucc]) i
    · rintro ⟨u', rfl⟩; exact ⟨by simp [insZero], by simp [insZero]⟩

private noncomputable def primSlice {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (a₀ : ℝ) (ψ : ℝ → C(X, ℝ)) : C(X × Set.Icc (0 : ℝ) 1, ℝ) := by
  classical
  exact if h : Integrable ψ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) then
    (⟨fun b : Set.Icc (0 : ℝ) 1 ↦ ∫ r in a₀..(b : ℝ), (if r ∈ Set.Icc (0 : ℝ) 1 then ψ r else 0),
      by
        have h_ind : Integrable (fun r ↦ if r ∈ Set.Icc (0 : ℝ) 1 then ψ r else 0) volume := by
          have heq : (fun r ↦ if r ∈ Set.Icc (0 : ℝ) 1 then ψ r else 0) =
              Set.indicator (Set.Icc (0 : ℝ) 1) ψ := funext fun r ↦ by simp [Set.indicator]
          rw [heq, integrable_indicator_iff measurableSet_Icc]
          exact h
        exact (h_ind.continuous_primitive a₀).comp continuous_subtype_val⟩ :
      C(Set.Icc (0 : ℝ) 1, C(X, ℝ))).uncurry.comp ContinuousMap.prodSwap
  else 0

private lemma primSlice_apply_of_integrable {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) {ψ : ℝ → C(X, ℝ)}
    (hψ : Integrable ψ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
    (p : X × Set.Icc (0 : ℝ) 1) :
    primSlice a₀ ψ p = ∫ r in a₀..(p.2 : ℝ), ψ r p.1 := by
  classical
  simp only [primSlice, hψ, ↓reduceDIte]
  change (∫ r in a₀..(p.2 : ℝ), (if r ∈ Set.Icc (0 : ℝ) 1 then ψ r else 0)) p.1 = _
  have heq_int : (∫ r in a₀..(p.2 : ℝ), (if r ∈ Set.Icc (0 : ℝ) 1 then ψ r else 0)) =
      ∫ r in a₀..(p.2 : ℝ), ψ r :=
    intervalIntegral.integral_congr fun r hr ↦ by simp [Set.uIcc_subset_Icc ha₀ p.2.2 hr]
  rw [heq_int]
  have hii : IntervalIntegrable ψ volume a₀ (p.2 : ℝ) :=
    (IntegrableOn.mono_set hψ (Set.uIcc_subset_Icc ha₀ p.2.2)).intervalIntegrable
  rcases le_total a₀ (p.2 : ℝ) with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact ContinuousMap.integral_apply hii.1 p.1
  · rw [intervalIntegral.integral_of_ge hba, intervalIntegral.integral_of_ge hba]
    simp only [ContinuousMap.coe_neg, Pi.neg_apply, neg_inj]
    exact ContinuousMap.integral_apply hii.symm.1 p.1

private lemma norm_primSlice_le {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (ψ : ℝ → C(X, ℝ)) :
    ‖primSlice a₀ ψ‖ ≤ ∫ r in Set.Icc (0 : ℝ) 1, ‖ψ r‖ := by
  classical
  have hnonneg : 0 ≤ ∫ r in Set.Icc (0 : ℝ) 1, ‖ψ r‖ := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hψ : Integrable ψ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  · refine (ContinuousMap.norm_le _ hnonneg).mpr fun p ↦ ?_
    rw [primSlice_apply_of_integrable ha₀ hψ p]
    have hsub : Set.uIoc a₀ (p.2 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₀ p.2.2)
    have hpt_int : Integrable (fun r ↦ ‖ψ r p.1‖) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      hψ.norm.mono' ((ContinuousMap.evalCLM ℝ p.1).continuous.comp_aestronglyMeasurable
        hψ.aestronglyMeasurable).norm
        (Filter.Eventually.of_forall fun r ↦ by simpa using (ψ r).norm_coe_le_norm p.1)
    calc ‖∫ r in a₀..(p.2 : ℝ), ψ r p.1‖
        ≤ ∫ r in Set.uIoc a₀ (p.2 : ℝ), ‖ψ r p.1‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r in Set.uIoc a₀ (p.2 : ℝ), ‖ψ r‖ :=
          setIntegral_mono_on (IntegrableOn.mono_set hpt_int hsub)
            (IntegrableOn.mono_set hψ.norm hsub)
            measurableSet_uIoc fun r _ ↦ (ψ r).norm_coe_le_norm p.1
      _ ≤ ∫ r in Set.Icc (0 : ℝ) 1, ‖ψ r‖ :=
          setIntegral_mono_set hψ.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsub)
  · simp [primSlice, hψ, hnonneg]

private lemma integrable_primSlice {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) {s : ℕ}
    {Ψ : ℝ × (Fin s → ℝ) → C(X, ℝ)}
    (hΨ : Integrable Ψ
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        (ProbabilityTheory.uniformCubeMeasure s))) :
    Integrable (fun y : Fin s → ℝ ↦ primSlice a₀ (fun r ↦ Ψ (r, y)))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  classical
  have := isProb_restrict_Icc
  have hswap := hΨ.swap
  have hae_int : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      Integrable (fun r ↦ Ψ (r, y)) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_prod_iff hswap.aestronglyMeasurable).mp hswap |>.1
  let Ψ_mk := hΨ.aestronglyMeasurable.mk Ψ
  have hΨ_sm : StronglyMeasurable Ψ_mk := hΨ.aestronglyMeasurable.stronglyMeasurable_mk
  let G : (Fin s → ℝ) → C(X × Set.Icc (0 : ℝ) 1, ℝ) := fun y ↦ primSlice a₀ (fun r ↦ Ψ_mk (r, y))
  have hae_mk : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      (fun r ↦ Ψ (r, y)) =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)]
        fun r ↦ Ψ_mk (r, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hΨ.aestronglyMeasurable.ae_eq_mk)
  have hae_eq_G : (fun y ↦ primSlice a₀ (fun r ↦ Ψ (r, y)))
      =ᵐ[ProbabilityTheory.uniformCubeMeasure s] G := by
    filter_upwards [hae_int, hae_mk] with y hy hmk
    ext p
    rw [primSlice_apply_of_integrable ha₀ hy p,
      primSlice_apply_of_integrable ha₀ (hy.congr hmk) p]
    refine intervalIntegral.integral_congr_ae ?_
    have hmk_pt : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1),
        Ψ (r, y) p.1 = Ψ_mk (r, y) p.1 := hmk.mono fun r hr ↦ congrArg (· p.1) hr
    rw [ae_restrict_iff' measurableSet_Icc] at hmk_pt
    filter_upwards [hmk_pt] with r hr hr_uIoc
    exact hr (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₀ p.2.2) hr_uIoc)
  have hmG : AEStronglyMeasurable (fun y ↦ primSlice a₀ (fun r ↦ Ψ (r, y)))
      (ProbabilityTheory.uniformCubeMeasure s) := by
    refine AEStronglyMeasurable.congr ?_ hae_eq_G.symm
    refine Measurable.aestronglyMeasurable ?_
    rw [ContinuousMap.measurable_iff_eval]; intro p
    have hsub : Set.uIoc a₀ (p.2 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₀ p.2.2)
    have hsm_pt : StronglyMeasurable (fun q : ℝ × (Fin s → ℝ) ↦
        (if q.1 ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk q p.1) :=
      (Measurable.ite (measurable_fst measurableSet_uIoc) measurable_const
        measurable_const).stronglyMeasurable.mul
        ((ContinuousMap.evalCLM ℝ p.1).continuous.comp_stronglyMeasurable hΨ_sm)
    have hmeas_int : Measurable (fun y : Fin s → ℝ ↦ ∫ r in a₀..(p.2 : ℝ), Ψ_mk (r, y) p.1) := by
      have hbase : StronglyMeasurable (fun y : Fin s → ℝ ↦
          ∫ r, (if r ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk (r, y) p.1
            ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
        (hsm_pt.comp_measurable measurable_swap).integral_prod_right'
      have hind : ∀ y : Fin s → ℝ,
          (∫ r, (if r ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk (r, y) p.1
            ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) =
          ∫ r in Set.uIoc a₀ (p.2 : ℝ), Ψ_mk (r, y) p.1 := fun y ↦ by
        have hcongr : (fun r ↦
            (if r ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk (r, y) p.1) =
            Set.indicator (Set.uIoc a₀ (p.2 : ℝ)) (fun r ↦ Ψ_mk (r, y) p.1) :=
          funext fun r ↦ by by_cases hr : r ∈ Set.uIoc a₀ (p.2 : ℝ) <;> simp [hr]
        rw [hcongr, setIntegral_indicator measurableSet_uIoc,
          Set.inter_eq_self_of_subset_right hsub]
      rcases le_total a₀ (p.2 : ℝ) with hab | hba
      · have heq : (fun y : Fin s → ℝ ↦ ∫ r in a₀..(p.2 : ℝ), Ψ_mk (r, y) p.1) =
            fun y ↦ ∫ r, (if r ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk (r, y) p.1
              ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
          ext y; rw [hind y, intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
        rw [heq]; exact hbase.measurable
      · have heq : (fun y : Fin s → ℝ ↦ ∫ r in a₀..(p.2 : ℝ), Ψ_mk (r, y) p.1) =
            -(fun y ↦ ∫ r, (if r ∈ Set.uIoc a₀ (p.2 : ℝ) then (1 : ℝ) else 0) * Ψ_mk (r, y) p.1
              ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
          ext y; rw [Pi.neg_apply, hind y, intervalIntegral.integral_of_ge hba, Set.uIoc_of_ge hba]
        rw [heq]; exact hbase.neg.measurable
    have hmeas_cond : MeasurableSet {y : Fin s → ℝ |
        Integrable (fun r ↦ Ψ_mk (r, y)) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))} := by
      have heq_set : {y : Fin s → ℝ |
          Integrable (fun r ↦ Ψ_mk (r, y)) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))} =
          {y : Fin s → ℝ | ∫⁻ r, ‖Ψ_mk (r, y)‖ₑ
            ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) < ⊤} := by
        ext y; simp only [Set.mem_ofPred_eq, Integrable, HasFiniteIntegral]
        exact and_iff_right ((hΨ_sm.comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      rw [heq_set]
      exact measurableSet_lt
        (((hΨ_sm.comp_measurable measurable_swap).eNorm).lintegral_prod_right') measurable_const
    have heq_eval : (fun y : Fin s → ℝ ↦ G y p) =
        fun y ↦ if Integrable (fun r ↦ Ψ_mk (r, y))
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          then ∫ r in a₀..(p.2 : ℝ), Ψ_mk (r, y) p.1 else 0 := by
      ext y; by_cases hy : Integrable (fun r ↦ Ψ_mk (r, y))
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      · simp [G, hy, primSlice_apply_of_integrable ha₀ hy p]
      · simp [G, primSlice, hy]
    rw [heq_eval]; exact Measurable.ite hmeas_cond hmeas_int measurable_const
  exact hswap.norm.integral_prod_left.mono' hmG
    (Filter.Eventually.of_forall fun y ↦ norm_primSlice_le ha₀ _)

private lemma ae_hasDerivAt_primitive_prod {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c₀ : ℝ}
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) {M : ℝ × (Fin s → ℝ) → E} (hM_sm : StronglyMeasurable M)
    (hM_int : Integrable M (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) :
    ∀ᵐ p : ℝ × (Fin s → ℝ) ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ HasDerivAt (fun x : ℝ ↦ ∫ r in c₀..x, M (r, p.2)) (M p) p.1 := by
  classical
  have := isProb_restrict_Icc
  let P_int : Set (ℝ × (Fin s → ℝ)) :=
    {p | Integrable (fun r ↦ M (r, p.2)) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))}
  have hP_int_meas : MeasurableSet P_int := by
    have heq : P_int = {p | ∫⁻ r, ‖M (r, p.2)‖ₑ
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) < ⊤} := by
      ext p; simp only [P_int, Set.mem_ofPred_eq, Integrable, HasFiniteIntegral]
      exact and_iff_right ((hM_sm.comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    rw [heq]
    exact measurableSet_lt
      (((hM_sm.comp_measurable measurable_swap).eNorm.lintegral_prod_right').comp measurable_snd)
      measurable_const
  let K_prim : ℝ × (Fin s → ℝ) → E := fun p ↦
    ∫ r, ((if c₀ ≤ r then (1 : ℝ) else 0) - (if p.1 < r then (1 : ℝ) else 0)) • M (r, p.2)
      ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  have hK_prim_sm : StronglyMeasurable K_prim := by
    have hk_m : Measurable (fun w : (ℝ × (Fin s → ℝ)) × ℝ ↦
        ((if c₀ ≤ w.2 then (1 : ℝ) else 0) - (if w.1.1 < w.2 then (1 : ℝ) else 0))) :=
      (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
          measurable_const measurable_const)
    exact (hk_m.stronglyMeasurable.smul
      (hM_sm.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).integral_prod_right'
  have hK_prim_eq : ∀ {b : ℝ}, b ∈ Set.Icc (0 : ℝ) 1 → ∀ z' : Fin s → ℝ,
      K_prim (b, z') = ∫ r in c₀..b, M (r, z') :=
    fun hb z' ↦ integral_Icc_orientedKernel1D_smul hc₀ hb (fun r ↦ M (r, z'))
  let P_rat : Set (ℝ × (Fin s → ℝ)) :=
    ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ,
      {p | ((q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
          |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)) →
        ‖((q : ℝ) - p.1)⁻¹ • (K_prim (q, p.2) - K_prim p) - M p‖ ≤ 1 / ((k : ℝ) + 1)}
  have hP_rat_meas : MeasurableSet P_rat := by
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iInter fun q ↦ ?_
    have hm_cond : MeasurableSet {p : ℝ × (Fin s → ℝ) |
        (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
          |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)} := by
      by_cases hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · have heq_q : {p : ℝ × (Fin s → ℝ) |
            (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
              |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)} =
            {p : ℝ × (Fin s → ℝ) | 0 < |(q : ℝ) - p.1| ∧
              |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)} := by
          ext p; simp [hq]
        rw [heq_q]
        have hm_abs : Measurable (fun p : ℝ × (Fin s → ℝ) ↦ |(q : ℝ) - p.1|) :=
          continuous_abs.measurable.comp ((measurable_const (a := (q : ℝ))).sub measurable_fst)
        exact (measurableSet_lt measurable_const hm_abs).inter
          (measurableSet_lt hm_abs measurable_const)
      · have heq_emp : {p : ℝ × (Fin s → ℝ) |
            (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
              |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)} = ∅ := by
          ext p; simp [hq]
        rw [heq_emp]; exact MeasurableSet.empty
    have hm_val : MeasurableSet {p : ℝ × (Fin s → ℝ) |
        ‖((q : ℝ) - p.1)⁻¹ • (K_prim (q, p.2) - K_prim p) - M p‖ ≤ 1 / ((k : ℝ) + 1)} :=
      measurableSet_le
        ((((((measurable_const (a := (q : ℝ))).sub measurable_fst).inv.stronglyMeasurable.smul
          ((hK_prim_sm.comp_measurable
            ((measurable_const (a := (q : ℝ))).prodMk measurable_snd)).sub
            hK_prim_sm)).sub hM_sm).norm).measurable)
        measurable_const
    have heq_imp : {p : ℝ × (Fin s → ℝ) |
        ((q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
          |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)) →
          ‖((q : ℝ) - p.1)⁻¹ • (K_prim (q, p.2) - K_prim p) - M p‖ ≤ 1 / ((k : ℝ) + 1)} =
        {p | (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < |(q : ℝ) - p.1| ∧
          |(q : ℝ) - p.1| < 1 / ((m : ℝ) + 1)}ᶜ ∪
        {p | ‖((q : ℝ) - p.1)⁻¹ • (K_prim (q, p.2) - K_prim p) - M p‖ ≤ 1 / ((k : ℝ) + 1)} := by
      ext p; simp [imp_iff_not_or]
    rw [heq_imp]; exact hm_cond.compl.union hm_val
  let Good : Set (ℝ × (Fin s → ℝ)) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∩ P_int ∩ P_rat
  have hGood_meas : MeasurableSet Good :=
    ((measurableSet_Ioo.prod MeasurableSet.univ).inter hP_int_meas).inter hP_rat_meas
  have hGood_ae : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s)), p ∈ Good := by
    have hswap_M := hM_int.swap
    have hae_int_M : ∀ᵐ z' ∂ProbabilityTheory.uniformCubeMeasure s,
        Integrable (fun r ↦ M (r, z')) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
      (integrable_prod_iff hswap_M.aestronglyMeasurable).mp hswap_M |>.1
    have hswap_good : ∀ᵐ p ∂((ProbabilityTheory.uniformCubeMeasure s).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))), p ∈ Prod.swap ⁻¹' Good := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurable_swap hGood_meas)]
      filter_upwards [hae_int_M] with z' hz'
      have hii_01 : IntervalIntegrable (fun r ↦ M (r, z')) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact IntegrableOn.mono_set hz' Set.Ioc_subset_Icc_self
      have hae_ioo : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1),
          r ∈ Set.Ioo (0 : ℝ) 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_restrict_Icc 0,
          ae_ne_restrict_Icc 1] with r hr hr0 hr1
        exact ⟨lt_of_le_of_ne hr.1 hr0.symm, lt_of_le_of_ne hr.2 hr1⟩
      filter_upwards [hae_ioo, ae_restrict_of_ae hii_01.ae_hasDerivAt_integral] with r hr_ioo hldt
      have hr_u : r ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self hr_ioo
      have hc₀_u : c₀ ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact hc₀
      refine ⟨⟨⟨hr_ioo, trivial⟩, hz'⟩, ?_⟩
      simp only [P_rat, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap]
      intro k
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (hldt hr_u c₀ hc₀_u)) (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨m, fun q ⟨hq_ioo, hq_ne, hq_lt⟩ ↦ ?_⟩
      have h1 := (hδ (sub_ne_zero.mp (abs_pos.mp hq_ne))
        (by rw [Real.dist_eq]; exact hq_lt.trans hm)).le
      rwa [dist_eq_norm, slope_def_module, ← hK_prim_eq (Set.Ioo_subset_Icc_self hq_ioo) z',
        ← hK_prim_eq (Set.Ioo_subset_Icc_self hr_ioo) z'] at h1
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap_good
  filter_upwards [hGood_ae] with ⟨r₀, z'⟩ ⟨⟨⟨hr₀, _⟩, hz'⟩, hrat⟩
  refine ⟨hr₀, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  simp only [P_rat, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hrat
  obtain ⟨m, hm⟩ := hrat k
  refine ⟨min (1 / ((m : ℝ) + 1)) (min r₀ (1 - r₀)),
    lt_min (by positivity) (lt_min hr₀.1 (sub_pos.mpr hr₀.2)), fun x hx_ne hx_dist ↦ ?_⟩
  rw [Real.dist_eq] at hx_dist
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hd1 : |x - r₀| < min r₀ (1 - r₀) := hx_dist.trans_le (min_le_right _ _)
    rw [abs_lt] at hd1
    exact ⟨by linarith [min_le_left r₀ (1 - r₀)], by linarith [min_le_right r₀ (1 - r₀)]⟩
  have hx_m : |x - r₀| < 1 / ((m : ℝ) + 1) := hx_dist.trans_le (min_le_left _ _)
  have hprim_cont : ContinuousOn (fun y : ℝ ↦ ∫ r in c₀..y, M (r, z')) (Set.Icc (0 : ℝ) 1) := by
    have hii : IntervalIntegrable (fun r ↦ M (r, z')) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact IntegrableOn.mono_set hz' Set.Ioc_subset_Icc_self
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hii (by rwa [Set.uIcc_of_le zero_le_one])
  let Φ : ℝ → ℝ := fun y ↦
    ‖(y - r₀)⁻¹ • ((∫ r in c₀..y, M (r, z')) - (∫ r in c₀..r₀, M (r, z'))) - M (r₀, z')‖
  have hΦ_cont : ContinuousAt Φ x :=
    (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hx_ne)).smul
      ((hprim_cont.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).sub continuousAt_const)).sub
      continuousAt_const |>.norm
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 2) (half_pos hε)
  let lo := max 0 (max (x - η) (r₀ - 1 / ((m : ℝ) + 1)))
  let hi := min 1 (min (x + η) (r₀ + 1 / ((m : ℝ) + 1)))
  have hx_lo : lo < x := max_lt hx_ioo.1 (max_lt (by linarith) (by linarith [(abs_lt.mp hx_m).1]))
  have hx_hi : x < hi := lt_min hx_ioo.2 (lt_min (by linarith) (by linarith [(abs_lt.mp hx_m).2]))
  obtain ⟨q, hq1, hq_hi, hq_ne⟩ : ∃ q : ℚ, lo < (q : ℝ) ∧ (q : ℝ) < hi ∧ (q : ℝ) ≠ r₀ := by
    rcases lt_or_gt_of_ne hx_ne with hxr | hrx
    · obtain ⟨q, hq_l, hq_r⟩ := exists_rat_btwn (lt_min hx_hi hxr)
      exact ⟨q, hx_lo.trans hq_l, hq_r.trans_le (min_le_left _ _),
        (hq_r.trans_le (min_le_right _ _)).ne⟩
    · obtain ⟨q, hq_l, hq_r⟩ := exists_rat_btwn (max_lt hx_lo hrx)
      exact ⟨q, (le_max_left _ _).trans_lt hq_l, hq_r.trans hx_hi,
        ((le_max_right _ _).trans_lt hq_l).ne'⟩
  have hq_ioo : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans_lt hq1, hq_hi.trans_le (min_le_left _ _)⟩
  have hq_η : dist (q : ℝ) x < η := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans_lt hq1],
      by linarith [hq_hi.trans_le ((min_le_right (1 : ℝ) _).trans (min_le_left _ _))]⟩
  have hq_m : |(q : ℝ) - r₀| < 1 / ((m : ℝ) + 1) := by
    rw [abs_lt]
    exact ⟨by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans_lt hq1],
      by linarith [hq_hi.trans_le ((min_le_right (1 : ℝ) _).trans (min_le_right _ _))]⟩
  have hΦq : Φ q ≤ 1 / ((k : ℝ) + 1) := by
    have hqm := hm q ⟨hq_ioo, abs_pos.mpr (sub_ne_zero.mpr hq_ne), hq_m⟩
    rwa [hK_prim_eq (Set.Ioo_subset_Icc_self hq_ioo) z',
      hK_prim_eq (Set.Ioo_subset_Icc_self hr₀) z'] at hqm
  have hΦdiff : |Φ q - Φ x| < ε / 2 := by simpa [Real.dist_eq] using hη hq_η
  rw [dist_eq_norm, slope_def_module]; change Φ x < ε; linarith [(abs_lt.mp hΦdiff).1, hk]

private lemma integral_Icc_kernel_mul_cubeIntegral {s : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {k : (Fin s → ℝ) → ℝ} (hk_meas : Measurable k) (hk_le : ∀ y, |k y| ≤ 1)
    {φ : ℝ × (Fin s → ℝ) → ℝ}
    (hφ : Integrable φ (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) :
    ∫ r in Set.Icc (0 : ℝ) 1,
      ((if a ≤ r then (1 : ℝ) else 0) - (if b < r then (1 : ℝ) else 0)) *
        ∫ y, k y * φ (r, y) ∂ProbabilityTheory.uniformCubeMeasure s =
    ∫ y, k y * (∫ r in a..b, φ (r, y)) ∂ProbabilityTheory.uniformCubeMeasure s := by
  have := isProb_restrict_Icc
  let F : ℝ × (Fin s → ℝ) → ℝ := fun p ↦
    ((if a ≤ p.1 then (1 : ℝ) else 0) - (if b < p.1 then (1 : ℝ) else 0)) * (k p.2 * φ p)
  have hF : Integrable F (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s)) :=
    integrable_mul_of_abs_le_one
      ((Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
          measurable_const measurable_const))
      (fun p ↦ abs_orientedKernel1D_le a b p.1)
      (integrable_mul_of_abs_le_one (hk_meas.comp measurable_snd) (fun p ↦ hk_le p.2) hφ)
  have h1 : (∫ p, F p ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) =
      ∫ r in Set.Icc (0 : ℝ) 1,
        ((if a ≤ r then (1 : ℝ) else 0) - (if b < r then (1 : ℝ) else 0)) *
          ∫ y, k y * φ (r, y) ∂ProbabilityTheory.uniformCubeMeasure s := by
    rw [integral_prod F hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    exact integral_smul ((if a ≤ r then (1 : ℝ) else 0) - (if b < r then (1 : ℝ) else 0))
      (fun y ↦ k y * φ (r, y))
  have h2 : (∫ p, F p ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) =
      ∫ y, k y * (∫ r in a..b, φ (r, y)) ∂ProbabilityTheory.uniformCubeMeasure s := by
    rw [← integral_prod_swap, integral_prod (fun z ↦ F z.swap) hF.swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F, Prod.swap]
    rw [← integral_Icc_orientedKernel1D_mul ha hb, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact h1.symm.trans h2

private lemma sum_filter_subset_succ_of_mem {s : ℕ} {M : Type*} [AddCommMonoid M]
    {v : Finset (Fin (s + 1))} (h0v : (0 : Fin (s + 1)) ∈ v) (F : Finset (Fin (s + 1)) → M) :
    ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ v ⊆ u), F u =
      ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦
        v.preimage Fin.succ (Fin.succ_injective s).injOn ⊆ u'), F (insZero u') := by
  rw [← Finset.sum_image (f := F) (g := insZero) (fun _ _ _ _ h ↦ insZero_injective s h)]
  congr 1; ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hvu ↦ ?_, ?_⟩
  · have h0u : (0 : Fin (s + 1)) ∈ u := hvu h0v
    refine ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn,
      fun j hj ↦ Finset.mem_preimage.mpr (hvu (by simpa using hj)), ?_⟩
    ext i; exact Fin.cases (by simp [insZero, h0u]) (fun j ↦ by simp [insZero, mapSucc]) i
  · rintro ⟨u', hvu', rfl⟩ j hj
    exact Fin.cases (by simp [insZero])
      (fun k hk ↦ by simp [insZero, mapSucc, hvu' (Finset.mem_preimage.mpr hk)]) j hj

private lemma sum_filter_subset_succ_of_notMem {s : ℕ} {M : Type*} [AddCommMonoid M]
    {v : Finset (Fin (s + 1))} (h0v : (0 : Fin (s + 1)) ∉ v) (F : Finset (Fin (s + 1)) → M) :
    ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ v ⊆ u), F u =
      (∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦
        v.preimage Fin.succ (Fin.succ_injective s).injOn ⊆ u'), F (mapSucc u')) +
      ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦
        v.preimage Fin.succ (Fin.succ_injective s).injOn ⊆ u'), F (insZero u') := by
  rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ v ⊆ u))
      (fun u ↦ (0 : Fin (s + 1)) ∈ u) F, add_comm,
    ← Finset.sum_image (f := F) (g := mapSucc) (fun _ _ _ _ h ↦ mapSucc_injective s h),
    ← Finset.sum_image (f := F) (g := insZero) (fun _ _ _ _ h ↦ insZero_injective s h)]
  congr 1
  · congr 1; ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hvu, h0u⟩ ↦ ?_, ?_⟩
    · refine ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn,
        fun j hj ↦ Finset.mem_preimage.mpr (hvu (by simpa using hj)), ?_⟩
      ext i; exact Fin.cases (by simp [mapSucc, h0u]) (fun j ↦ by simp [mapSucc]) i
    · rintro ⟨u', hvu', rfl⟩
      refine ⟨fun j hj ↦ Fin.cases (fun h0 ↦ absurd h0 h0v)
        (fun k hk ↦ by simp [mapSucc, hvu' (Finset.mem_preimage.mpr hk)]) j hj, by simp [mapSucc]⟩
  · congr 1; ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hvu, h0u⟩ ↦ ?_, ?_⟩
    · refine ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn,
        fun j hj ↦ Finset.mem_preimage.mpr (hvu (by simpa using hj)), ?_⟩
      ext i; exact Fin.cases (by simp [insZero, h0u]) (fun j ↦ by simp [insZero, mapSucc]) i
    · rintro ⟨u', hvu', rfl⟩
      refine ⟨fun j hj ↦ Fin.cases (fun h0 ↦ absurd h0 h0v)
        (fun k hk ↦ by simp [insZero, mapSucc, hvu' (Finset.mem_preimage.mpr hk)]) j hj,
        by simp [insZero]⟩

private lemma integral_primSlice_cubeIntegral {s : ℕ} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    {c₀ a : ℝ} (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {k : (Fin s → ℝ) → ℝ} (hk_meas : Measurable k) (hk_le : ∀ w', |k w'| ≤ 1)
    {ψ : ℝ × (Fin s → ℝ) → C(X, ℝ)}
    (hψ : Integrable ψ (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) (q : X) :
    ∫ w', k w' * primSlice c₀ (fun r ↦ ψ (r, w')) (q, ⟨a, ha⟩)
      ∂ProbabilityTheory.uniformCubeMeasure s =
    ∫ r in c₀..a, ∫ w', k w' * ψ (r, w') q ∂ProbabilityTheory.uniformCubeMeasure s := by
  have := isProb_restrict_Icc
  have hae_eq : (fun w' ↦ k w' * primSlice c₀ (fun r ↦ ψ (r, w')) (q, ⟨a, ha⟩))
      =ᵐ[ProbabilityTheory.uniformCubeMeasure s]
      fun w' ↦ k w' * (∫ r in c₀..a, ψ (r, w') q) := by
    have hswap := hψ.swap
    filter_upwards [(integrable_prod_iff hswap.aestronglyMeasurable).mp hswap |>.1] with w' hw'
    rw [primSlice_apply_of_integrable (ψ := fun r ↦ ψ (r, w')) hc₀ hw' (q, ⟨a, ha⟩)]
  rw [integral_congr_ae hae_eq,
    ← integral_Icc_kernel_mul_cubeIntegral hc₀ ha hk_meas hk_le (φ := fun p ↦ ψ p q)
      ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp hψ),
    integral_Icc_orientedKernel1D_mul hc₀ ha]

private lemma integral_tail_mapSucc {s : ℕ} (S : Finset (Fin s)) (c : Fin (s + 1) → ℝ)
    {h : (Fin s → ℝ) → ℝ} (hh : Integrable h (ProbabilityTheory.uniformCubeMeasure s)) :
    ∫ w : Fin (s + 1) → ℝ,
        (∏ j ∈ mapSucc S, if c j ≤ w j then (1 : ℝ) else 0) * h (Fin.tail w)
        ∂ProbabilityTheory.uniformCubeMeasure (s + 1) =
      ∫ w' : Fin s → ℝ,
        (∏ j ∈ S, if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) * h w'
        ∂ProbabilityTheory.uniformCubeMeasure s := by
  have hfn : (fun w : Fin (s + 1) → ℝ ↦
      (∏ j ∈ mapSucc S, if c j ≤ w j then (1 : ℝ) else 0) * h (Fin.tail w)) =
      fun w ↦ (∏ j ∈ S, if Fin.tail c j ≤ Fin.tail w j then (1 : ℝ) else 0) * h (Fin.tail w) := by
    ext w; dsimp only [mapSucc]; rw [Finset.prod_map]; rfl
  rw [hfn]
  exact integral_comp_mp (measurePreserving_tail_cube s)
    (integrable_mul_of_abs_le_one (measurable_prod_le S (Fin.tail c))
      (abs_prod_le_le_one S (Fin.tail c)) hh)

private lemma integral_head_tail_insZero {s : ℕ} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (S : Finset (Fin s)) {c : Fin (s + 1) → ℝ} (hc0 : c 0 ∈ Set.Icc (0 : ℝ) 1)
    {ψ : ℝ × (Fin s → ℝ) → C(X, ℝ)}
    (hψ : Integrable ψ (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s))) (q : X) :
    ∫ w : Fin (s + 1) → ℝ,
        (∏ j ∈ insZero S, if c j ≤ w j then (1 : ℝ) else 0) * ψ (w 0, Fin.tail w) q
        ∂ProbabilityTheory.uniformCubeMeasure (s + 1) =
      ∫ w' : Fin s → ℝ,
        (∏ j ∈ S, if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
          primSlice (c 0) (fun r ↦ ψ (r, w')) (q, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
        ∂ProbabilityTheory.uniformCubeMeasure s := by
  have := isProb_restrict_Icc
  let G : ℝ × (Fin s → ℝ) → ℝ := fun pw ↦
    (if c 0 ≤ pw.1 then (1 : ℝ) else 0) *
      ((∏ j ∈ S, if Fin.tail c j ≤ pw.2 j then (1 : ℝ) else 0) * ψ pw q)
  have hprod : Integrable G (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.uniformCubeMeasure s)) :=
    integrable_mul_of_abs_le_one
      (Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const measurable_const)
      (fun _ ↦ by split_ifs <;> norm_num)
      (integrable_mul_of_abs_le_one ((measurable_prod_le S (Fin.tail c)).comp measurable_snd)
        (fun pw ↦ abs_prod_le_le_one S (Fin.tail c) pw.2)
        ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp hψ))
  have hfn : (fun w : Fin (s + 1) → ℝ ↦
      (∏ j ∈ insZero S, if c j ≤ w j then (1 : ℝ) else 0) * ψ (w 0, Fin.tail w) q) =
      fun w ↦ G (w 0, Fin.tail w) := by
    ext w; dsimp only [G, insZero, mapSucc]
    rw [Finset.prod_insert (by simp), Finset.prod_map, mul_assoc]; rfl
  rw [hfn, integral_comp_mp (measurePreserving_head_tail_cube s) hprod,
    ← integral_prod_swap, integral_prod (fun z ↦ G z.swap) hprod.swap]
  have hswap := hψ.swap
  refine integral_congr_ae ?_
  filter_upwards [(integrable_prod_iff hswap.aestronglyMeasurable).mp hswap |>.1] with w' hw'
  dsimp only [G, Prod.swap]
  rw [primSlice_apply_of_integrable (ψ := fun r ↦ ψ (r, w')) hc0 hw'
      (q, ⟨1, ⟨zero_le_one, le_rfl⟩⟩),
    ← integral_Icc_orientedKernel1D_mul hc0 ⟨zero_le_one, le_rfl⟩, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  simp [not_lt.mpr hr.2]

/-! ### 3. Almost-Everywhere Mixed Partial Derivative and Variation Bound -/

private lemma ae_mixedPartialDeriv_param :
    ∀ {s : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
      [LocallyCompactSpace X] {c : Fin s → ℝ}, c ∈ unitCube s →
      ∀ (g₀ : C(X, ℝ)) (f : Finset (Fin s) → (Fin s → ℝ) → C(X, ℝ)),
      (∀ u : Finset (Fin s),
        Integrable (fun z ↦ f u (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) →
      ∀ (v : Finset (Fin s)),
      ∀ᵐ z ∂ProbabilityTheory.uniformCubeMeasure s, ∀ q : X,
        mixedPartialDeriv (firstOrderMultiIndex v)
          (fun t ↦ g₀ q + ∑ u ∈ Finset.univ.erase ∅, orientedBoxIntegral u c t (fun y ↦ f u y q))
          (coordGlue v z 1) =
        if v = ∅ then
          g₀ q + ∑ u ∈ Finset.univ.erase ∅,
            ∫ w, (∏ j ∈ u, if c j ≤ w j then (1 : ℝ) else 0) * f u (coordGlue u w c) q
              ∂ProbabilityTheory.uniformCubeMeasure s
        else
          ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
            ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
              f u (coordGlue u (coordGlue v z w) c) q ∂ProbabilityTheory.uniformCubeMeasure s
  | 0, _, _, _, _, _, _, _, g₀, _, _, v => by
    have hv : v = ∅ := Finset.eq_empty_of_isEmpty v
    subst hv; filter_upwards with z q
    have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
      ext u; simp [Finset.eq_empty_of_isEmpty u]
    rw [mixedPartialDeriv_zero_dim, hemp]; simp
  | s + 1, X, _, _, _, _, c, hc, g₀, f, hf, v => by
    classical
    have hc0 : c 0 ∈ Set.Icc (0 : ℝ) 1 := hc 0 trivial
    have hc' : Fin.tail c ∈ unitCube s := tail_mem_unitCube hc
    have := isProb_restrict_Icc
    let v' : Finset (Fin s) := v.preimage Fin.succ (Fin.succ_injective s).injOn
    have htail_int : ∀ u' : Finset (Fin s),
        Integrable (fun y ↦ f (mapSucc u') (Fin.cons (c 0) (coordGlue u' y (Fin.tail c))))
          (ProbabilityTheory.uniformCubeMeasure s) := fun u' ↦ by
      have hint0 := (measurePreserving_cons_cube s).integrable_comp_of_integrable (hf (mapSucc u'))
      have heq : (fun p : ℝ × (Fin s → ℝ) ↦
            f (mapSucc u') (coordGlue (mapSucc u') (Fin.cons p.1 p.2) c)) =
          fun p ↦ f (mapSucc u') (Fin.cons (c 0) (coordGlue u' p.2 (Fin.tail c))) := by
        funext p
        exact congrArg (f (mapSucc u'))
          (funext fun i ↦ Fin.cases (by simp [mapSucc]) (fun j ↦ by simp [mapSucc, Fin.tail]) i)
      have hswap := (hint0.congr (Filter.Eventually.of_forall (congrFun heq))).swap
      exact ((integrable_prod_iff' hswap.aestronglyMeasurable).mp hswap).1.exists.choose_spec
    have hins_int : ∀ u' : Finset (Fin s),
        Integrable (fun p : ℝ × (Fin s → ℝ) ↦
          f (insZero u') (Fin.cons p.1 (coordGlue u' p.2 (Fin.tail c))))
          (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)) := fun u' ↦ by
      refine ((measurePreserving_cons_cube s).integrable_comp_of_integrable
        (hf (insZero u'))).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def]
      exact congrArg (f (insZero u')) (funext fun i ↦
        Fin.cases (by simp [insZero]) (fun j ↦ by simp [insZero, mapSucc, Fin.tail]) i)
    let X' := X × Set.Icc (0 : ℝ) 1
    have hfst : ∀ p : X', (ContinuousMap.fst : C(X', X)) p = p.1 := fun _ ↦ by simp
    let g₀' : C(X', ℝ) :=
      g₀.comp ContinuousMap.fst + primSlice (c 0) (fun r ↦ f {0} (Fin.cons r (Fin.tail c)))
    let f' : Finset (Fin s) → (Fin s → ℝ) → C(X', ℝ) := fun u' y ↦
      (f (mapSucc u') (Fin.cons (c 0) y)).comp ContinuousMap.fst +
        primSlice (c 0) (fun r ↦ f (insZero u') (Fin.cons r y))
    have hf'_int : ∀ u' : Finset (Fin s),
        Integrable (fun y ↦ f' u' (coordGlue u' y (Fin.tail c)))
          (ProbabilityTheory.uniformCubeMeasure s) := fun u' ↦
      ((ContinuousMap.compCLM ℝ (R := ℝ) (ContinuousMap.fst : C(X', X))).integrable_comp
        (htail_int u')).add (integrable_primSlice hc0 (hins_int u'))
    have hsplit_w : ∀ (S : Finset (Fin s)) (z₀ : Fin s → ℝ) (u' : Finset (Fin s))
        (q : X) (a : Set.Icc (0 : ℝ) 1),
        Integrable (fun w' ↦ f (mapSucc u')
            (Fin.cons (c 0) (coordGlue u' (coordGlue S z₀ w') (Fin.tail c))))
          (ProbabilityTheory.uniformCubeMeasure s) →
        Integrable (fun pw : ℝ × (Fin s → ℝ) ↦
            f (insZero u') (Fin.cons pw.1 (coordGlue u' (coordGlue S z₀ pw.2) (Fin.tail c))))
          (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)) →
        (∫ w', (∏ j ∈ u' \ S, if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
          f' u' (coordGlue u' (coordGlue S z₀ w') (Fin.tail c)) (q, a)
          ∂ProbabilityTheory.uniformCubeMeasure s) =
        (∫ w', (∏ j ∈ u' \ S, if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
          f (mapSucc u')
            (Fin.cons (c 0) (coordGlue u' (coordGlue S z₀ w') (Fin.tail c))) q
          ∂ProbabilityTheory.uniformCubeMeasure s) +
        (∫ w', (∏ j ∈ u' \ S, if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
          primSlice (c 0) (fun r ↦ f (insZero u')
            (Fin.cons r (coordGlue u' (coordGlue S z₀ w') (Fin.tail c)))) (q, a)
          ∂ProbabilityTheory.uniformCubeMeasure s) := fun S z₀ u' q a hft hff ↦ by
      have hi1 := integrable_mul_of_abs_le_one
        (g := fun w' ↦ f (mapSucc u')
          (Fin.cons (c 0) (coordGlue u' (coordGlue S z₀ w') (Fin.tail c))) q)
        (measurable_prod_le (u' \ S) (Fin.tail c))
        (abs_prod_le_le_one (u' \ S) (Fin.tail c))
        ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp hft)
      have hi2 := integrable_mul_of_abs_le_one
        (g := fun w' ↦ primSlice (c 0) (fun r ↦ f (insZero u')
          (Fin.cons r (coordGlue u' (coordGlue S z₀ w') (Fin.tail c)))) (q, a))
        (measurable_prod_le (u' \ S) (Fin.tail c))
        (abs_prod_le_le_one (u' \ S) (Fin.tail c))
        ((ContinuousMap.evalCLM ℝ (q, a) : C(X', ℝ) →L[ℝ] ℝ).integrable_comp
          (integrable_primSlice hc0 hff))
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [f', ContinuousMap.add_apply, ContinuousMap.comp_apply, hfst]
        ring)
    have hslice_eq : ∀ (a : Set.Icc (0 : ℝ) 1) (y : Fin s → ℝ) (q : X),
        g₀ q + ∑ u ∈ (Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅,
          orientedBoxIntegral u c (Fin.cons (a : ℝ) y) (fun z ↦ f u z q) =
        g₀' (q, a) + ∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          orientedBoxIntegral u' (Fin.tail c) y (fun y' ↦ f' u' y' (q, a)) := fun a y q ↦ by
      rw [sum_nonempty_finset_succ]
      have h1 : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          orientedBoxIntegral (mapSucc u') c (Fin.cons (a : ℝ) y) (fun z ↦ f (mapSucc u') z q) =
          orientedBoxIntegral u' (Fin.tail c) y
            (fun y' ↦ f (mapSucc u') (Fin.cons (c 0) y') q) := fun u' _ ↦ by
        simpa [mapSucc, Fin.tail_cons] using
          orientedBoxIntegral_map_succ u' c (Fin.cons (a : ℝ) y)
            (F := fun z ↦ f (mapSucc u') z q)
            ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (htail_int u'))
      have h2 : ∀ u' : Finset (Fin s),
          orientedBoxIntegral (insZero u') c (Fin.cons (a : ℝ) y) (fun z ↦ f (insZero u') z q) =
          orientedBoxIntegral u' (Fin.tail c) y
            (fun y' ↦ primSlice (c 0) (fun r ↦ f (insZero u') (Fin.cons r y')) (q, a)) :=
        fun u' ↦ by
        rw [orientedBoxIntegral_insert_zero u' hc0 a.2
          (F := fun z ↦ f (insZero u') z q)
          ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (hf (insZero u')))]
        simp only [Fin.cons_zero, Fin.tail_cons, orientedBoxIntegral_def]
        exact (integral_primSlice_cubeIntegral hc0 a.2 (measurable_orientedKernel u' (Fin.tail c) y)
          (fun y' ↦ by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_orientedKernel1D_le (Fin.tail c j) (y j) (y' j))
          (hins_int u') q).symm
      rw [Finset.sum_congr rfl h1]; simp_rw [h2]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s))),
        orientedBoxIntegral_empty]
      have h0eq : insZero (∅ : Finset (Fin s)) = {0} := by simp [insZero, mapSucc]
      rw [h0eq]
      have hsp : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          orientedBoxIntegral u' (Fin.tail c) y (fun y' ↦ f' u' y' (q, a)) =
          orientedBoxIntegral u' (Fin.tail c) y
            (fun y' ↦ f (mapSucc u') (Fin.cons (c 0) y') q) +
          orientedBoxIntegral u' (Fin.tail c) y
            (fun y' ↦ primSlice (c 0) (fun r ↦ f (insZero u') (Fin.cons r y')) (q, a)) :=
        fun u' _ ↦ by
        rw [orientedBoxIntegral_def, orientedBoxIntegral_def, orientedBoxIntegral_def,
          ← integral_add
            (integrable_orientedBoxIntegrand u' (Fin.tail c) y
              (h := fun y' ↦ f (mapSucc u') (Fin.cons (c 0) y') q)
              ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (htail_int u')))
            (integrable_orientedBoxIntegrand u' (Fin.tail c) y
              (h := fun y' ↦ primSlice (c 0) (fun r ↦ f (insZero u') (Fin.cons r y')) (q, a))
              ((ContinuousMap.evalCLM ℝ (q, a) : C(X', ℝ) →L[ℝ] ℝ).integrable_comp
                (integrable_primSlice hc0 (hins_int u'))))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          simp only [f', ContinuousMap.add_apply, ContinuousMap.comp_apply, hfst]
          ring)
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      simp only [g₀', ContinuousMap.add_apply, ContinuousMap.comp_apply, hfst]
      ring
    have hih := ae_mixedPartialDeriv_param hc' g₀' f' hf'_int v'
    have htail_f : Fin.tail (firstOrderMultiIndex v) = firstOrderMultiIndex v' := by
      ext j; simp [v', Fin.tail]
    have hM_joint : ∀ u' : Finset (Fin s),
        Integrable (fun q : (ℝ × (Fin s → ℝ)) × (Fin s → ℝ) ↦
          f (insZero u') (Fin.cons q.1.1 (coordGlue u' (coordGlue v' q.1.2 q.2) (Fin.tail c))))
          ((((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)).prod
            (ProbabilityTheory.uniformCubeMeasure s)) := fun u' ↦
      (((MeasurePreserving.id ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).prod
        (measurePreserving_coordGlue_prod v')).comp
        (MeasureTheory.measurePreserving_prodAssoc _ _ _)).integrable_comp_of_integrable
        (hins_int u')
    have hae_fib_f : ∀ᵐ z' ∂ProbabilityTheory.uniformCubeMeasure s,
        ∀ u' : Finset (Fin s),
          Integrable (fun pw : ℝ × (Fin s → ℝ) ↦
              f (insZero u') (Fin.cons pw.1 (coordGlue u' (coordGlue v' z' pw.2) (Fin.tail c))))
            (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
              (ProbabilityTheory.uniformCubeMeasure s)) := by
      refine ae_all_iff.mpr fun u' ↦ ?_
      have hreord : MeasurePreserving
          (fun q : (Fin s → ℝ) × (ℝ × (Fin s → ℝ)) ↦ ((q.2.1, q.1), q.2.2))
          ((ProbabilityTheory.uniformCubeMeasure s).prod
            (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
              (ProbabilityTheory.uniformCubeMeasure s)))
          ((((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)).prod
            (ProbabilityTheory.uniformCubeMeasure s)) :=
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
          ((MeasureTheory.measurePreserving_prodAssoc _ _ _).symm)
      have h3 := hreord.integrable_comp_of_integrable (hM_joint u')
      exact (integrable_prod_iff h3.aestronglyMeasurable).mp h3 |>.1
    have hae_fib_tail : ∀ᵐ z' ∂ProbabilityTheory.uniformCubeMeasure s,
        ∀ u' : Finset (Fin s),
          Integrable (fun w' ↦ f (mapSucc u')
            (Fin.cons (c 0) (coordGlue u' (coordGlue v' z' w') (Fin.tail c))))
            (ProbabilityTheory.uniformCubeMeasure s) := by
      refine ae_all_iff.mpr fun u' ↦ ?_
      have hcomp := (measurePreserving_coordGlue_prod v').integrable_comp_of_integrable
        (htail_int u')
      exact (integrable_prod_iff hcomp.aestronglyMeasurable).mp hcomp |>.1
    by_cases h0v : (0 : Fin (s + 1)) ∈ v
    · have hv_ne : v ≠ ∅ := fun h ↦ by simp [h] at h0v
      let M_sum : ℝ × (Fin s → ℝ) → C(X, ℝ) := fun p ↦
        ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u'),
          ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) •
            f (insZero u')
              (Fin.cons p.1 (coordGlue u' (coordGlue v' p.2 w') (Fin.tail c)))
            ∂ProbabilityTheory.uniformCubeMeasure s
      have hM_term_int : ∀ u' : Finset (Fin s),
          Integrable (fun q : (ℝ × (Fin s → ℝ)) × (Fin s → ℝ) ↦
            (∏ j ∈ u' \ v', if Fin.tail c j ≤ q.2 j then (1 : ℝ) else 0) •
              f (insZero u')
                (Fin.cons q.1.1 (coordGlue u' (coordGlue v' q.1.2 q.2) (Fin.tail c))))
            ((((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
              (ProbabilityTheory.uniformCubeMeasure s)).prod
              (ProbabilityTheory.uniformCubeMeasure s)) := fun u' ↦
        integrable_smul_of_abs_le_one
          ((measurable_prod_le (u' \ v') (Fin.tail c)).comp measurable_snd)
          (fun q ↦ abs_prod_le_le_one (u' \ v') (Fin.tail c) q.2) (hM_joint u')
      have hM_int : Integrable M_sum
          (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)) :=
        integrable_finsetSum _ fun u' _ ↦ (hM_term_int u').integral_prod_left
      let M_mk := hM_int.aestronglyMeasurable.mk M_sum
      have hGood_ae := ae_hasDerivAt_primitive_prod hc0
        hM_int.aestronglyMeasurable.stronglyMeasurable_mk
        (hM_int.congr hM_int.aestronglyMeasurable.ae_eq_mk)
      have hae_fib_M := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          hM_int.aestronglyMeasurable.ae_eq_mk)
      have hae_snd := (MeasureTheory.measurePreserving_snd
        (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (ν := ProbabilityTheory.uniformCubeMeasure s)).quasiMeasurePreserving.ae
        (hih.and (hae_fib_M.and (hae_fib_f.and hae_fib_tail)))
      have hae_joint_w : ∀ᵐ p : ℝ × (Fin s → ℝ)
          ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)),
          ∀ u' : Finset (Fin s),
            Integrable (fun w' ↦
                f (insZero u')
                  (Fin.cons p.1 (coordGlue u' (coordGlue v' p.2 w') (Fin.tail c))))
              (ProbabilityTheory.uniformCubeMeasure s) :=
        ae_all_iff.mpr fun u' ↦
          (integrable_prod_iff (hM_joint u').aestronglyMeasurable).mp (hM_joint u') |>.1
      have hae_prod_goal : ∀ᵐ p : ℝ × (Fin s → ℝ)
          ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
            (ProbabilityTheory.uniformCubeMeasure s)),
          ∀ q : X,
            mixedPartialDeriv (firstOrderMultiIndex v)
              (fun t ↦ g₀ q + ∑ u ∈ Finset.univ.erase ∅,
                orientedBoxIntegral u c t (fun y ↦ f u y q))
              (coordGlue v (Fin.cons p.1 p.2) 1) =
            ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
              ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                f u (coordGlue u (coordGlue v (Fin.cons p.1 p.2) w) c) q
                ∂ProbabilityTheory.uniformCubeMeasure (s + 1) := by
        filter_upwards [hGood_ae, hM_int.aestronglyMeasurable.ae_eq_mk, hae_snd, hae_joint_w] with
          ⟨r₀, z'⟩ ⟨hr₀_ioo, hderiv_C⟩ hM_eq ⟨hih_z', hfib_M, hfib_f, hfib_t⟩ hjoint_w q
        dsimp only at hr₀_ioo hderiv_C hih_z' hfib_M hfib_f hfib_t hjoint_w
        have hderiv_q : HasDerivAt
            (fun x : ℝ ↦ (∫ r in (c 0)..x, M_mk (r, z')) q) (M_mk (r₀, z') q) r₀ := by
          simpa [Function.comp_def] using
            (ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r₀ hderiv_C
        have hev_inner : (fun a : ℝ ↦
            mixedPartialDeriv (firstOrderMultiIndex v')
              (fun y ↦ g₀ q + ∑ u ∈ Finset.univ.erase ∅,
                orientedBoxIntegral u c (Fin.cons a y) (fun y' ↦ f u y' q))
              (coordGlue v' z' 1))
            =ᶠ[𝓝 r₀]
            fun a : ℝ ↦
              (if v' = ∅ then
                g₀ q + ∑ u' ∈ Finset.univ.erase ∅,
                  ∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                    f (mapSucc u') (Fin.cons (c 0) (coordGlue u' w' (Fin.tail c))) q
                    ∂ProbabilityTheory.uniformCubeMeasure s
              else
                ∑ u' ∈ Finset.univ.filter (fun u' ↦ v' ⊆ u'),
                  ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                    f (mapSucc u')
                      (Fin.cons (c 0) (coordGlue u' (coordGlue v' z' w') (Fin.tail c))) q
                    ∂ProbabilityTheory.uniformCubeMeasure s) +
              (∫ r in (c 0)..a, M_mk (r, z')) q := by
          filter_upwards [isOpen_Ioo.mem_nhds hr₀_ioo] with a ha_ioo
          have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ha_ioo
          let a_sub : Set.Icc (0 : ℝ) 1 := ⟨a, ha_icc⟩
          rw [funext fun y ↦ hslice_eq a_sub y q, hih_z' (q, a_sub)]
          have hM_int_eq : (∫ r in (c 0)..a, M_mk (r, z')) = ∫ r in (c 0)..a, M_sum (r, z') := by
            refine intervalIntegral.integral_congr_ae ?_
            have h1 : ∀ᵐ r ∂(volume : Measure ℝ),
                r ∈ Set.Icc (0 : ℝ) 1 → M_sum (r, z') = M_mk (r, z') := by
              simpa only [Prod.swap, ae_restrict_iff' measurableSet_Icc] using hfib_M
            filter_upwards [h1] with r hr hr_uIoc
            exact (hr (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hc0 ha_icc) hr_uIoc)).symm
          have hM_eval : (∫ r in (c 0)..a, M_mk (r, z')) q =
              ∑ u' ∈ Finset.univ.filter (fun u' ↦ v' ⊆ u'),
                ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                  primSlice (c 0) (fun r ↦ f (insZero u')
                    (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c)))) (q, a_sub)
                  ∂ProbabilityTheory.uniformCubeMeasure s := by
            rw [hM_int_eq]
            have hii_sum : ∀ u' ∈ Finset.univ.filter (fun u' ↦ v' ⊆ u'),
                IntervalIntegrable (fun r ↦
                  ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) •
                    f (insZero u')
                      (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c)))
                    ∂ProbabilityTheory.uniformCubeMeasure s) volume (c 0) a :=
              fun u' _ ↦ (IntegrableOn.mono_set
                ((integrable_smul_of_abs_le_one
                  ((measurable_prod_le (u' \ v') (Fin.tail c)).comp measurable_snd)
                  (fun pw ↦ abs_prod_le_le_one (u' \ v') (Fin.tail c) pw.2)
                  (hfib_f u')).integral_prod_left)
                (Set.uIcc_subset_Icc hc0 ha_icc)).intervalIntegrable
            dsimp only [M_sum]
            rw [intervalIntegral.integral_finsetSum hii_sum, ContinuousMap.coe_sum,
              Finset.sum_apply]
            refine Finset.sum_congr rfl fun u' hu' ↦ ?_
            have hii_u := hii_sum u' hu'
            have heval_int : (∫ r in (c 0)..a,
                ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) •
                  f (insZero u')
                    (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c)))
                  ∂ProbabilityTheory.uniformCubeMeasure s) q =
                ∫ r in (c 0)..a,
                  ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                    f (insZero u')
                      (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c))) q
                    ∂ProbabilityTheory.uniformCubeMeasure s := by
              have hci := integrable_smul_of_abs_le_one
                ((measurable_prod_le (u' \ v') (Fin.tail c)).comp measurable_snd)
                (fun pw ↦ abs_prod_le_le_one (u' \ v') (Fin.tail c) pw.2) (hfib_f u')
              have hcongr_r : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1),
                  (∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) •
                    f (insZero u')
                      (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c)))
                    ∂ProbabilityTheory.uniformCubeMeasure s) q =
                  ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                    f (insZero u')
                      (Fin.cons r (coordGlue u' (coordGlue v' z' w') (Fin.tail c))) q
                    ∂ProbabilityTheory.uniformCubeMeasure s := by
                filter_upwards [(integrable_prod_iff hci.aestronglyMeasurable).mp hci |>.1] with
                  r hr
                exact ContinuousMap.integral_apply hr q
              rcases le_total (c 0) a with hca | hac
              · have hsub_ca : Set.Ioc (c 0) a ⊆ Set.Icc (0 : ℝ) 1 :=
                  fun _ hx ↦ ⟨hc0.1.trans hx.1.le, hx.2.trans ha_icc.2⟩
                rw [intervalIntegral.integral_of_le hca, intervalIntegral.integral_of_le hca,
                  ContinuousMap.integral_apply hii_u.1 q]
                exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub_ca le_rfl) hcongr_r)
              · have hsub_ac : Set.Ioc a (c 0) ⊆ Set.Icc (0 : ℝ) 1 :=
                  fun _ hx ↦ ⟨ha_icc.1.trans hx.1.le, hx.2.trans hc0.2⟩
                rw [intervalIntegral.integral_of_ge hac, intervalIntegral.integral_of_ge hac,
                  ContinuousMap.coe_neg, Pi.neg_apply, neg_inj,
                  ContinuousMap.integral_apply hii_u.symm.1 q]
                exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub_ac le_rfl) hcongr_r)
            rw [heval_int]
            exact (integral_primSlice_cubeIntegral hc0 ha_icc
              (measurable_prod_le (u' \ v') (Fin.tail c))
              (abs_prod_le_le_one (u' \ v') (Fin.tail c))
              (hfib_f u') q).symm
          rw [hM_eval]
          by_cases hv'_emp : v' = ∅
          · have hfilt : Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u') = Finset.univ := by
              ext; simp [hv'_emp]
            rw [hfilt]; simp only [hv'_emp, ↓reduceIte, Finset.sdiff_empty]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s)))]
            have h0_eq : insZero (∅ : Finset (Fin s)) = {0} := by simp [insZero, mapSucc]
            simp only [Finset.prod_empty, one_mul, h0_eq, coordGlue_empty, integral_const,
              probReal_univ, one_smul]
            have hsp : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
                (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                  f' u' (coordGlue u' w' (Fin.tail c)) (q, a_sub)
                  ∂ProbabilityTheory.uniformCubeMeasure s) =
                (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                  f (mapSucc u') (Fin.cons (c 0) (coordGlue u' w' (Fin.tail c))) q
                  ∂ProbabilityTheory.uniformCubeMeasure s) +
                (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                  primSlice (c 0) (fun r ↦ f (insZero u')
                    (Fin.cons r (coordGlue u' w' (Fin.tail c)))) (q, a_sub)
                  ∂ProbabilityTheory.uniformCubeMeasure s) := fun u' _ ↦ by
              simpa only [Finset.sdiff_empty, coordGlue_empty] using hsplit_w ∅ z' u' q a_sub
                (by simpa only [coordGlue_empty] using htail_int u')
                (by simpa only [coordGlue_empty] using hins_int u')
            rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
            simp only [g₀', ContinuousMap.add_apply, ContinuousMap.comp_apply, hfst]; ring
          · simp only [hv'_emp, ↓reduceIte, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u' _ ↦ hsplit_w v' z' u' q a_sub (hfib_t u') (hfib_f u')
        have hcg_v : coordGlue v (Fin.cons r₀ z') 1 = Fin.cons r₀ (coordGlue v' z' 1) := by
          ext i; exact Fin.cases (by simp [h0v]) (fun j ↦ by simp [v']) i
        have hν0 : firstOrderMultiIndex v 0 = 1 := by simp [h0v]
        rw [hcg_v, mixedPartialDeriv_succ, htail_f, hν0, iteratedDeriv_one]
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hderiv_lhs : HasDerivAt (fun a : ℝ ↦
            mixedPartialDeriv (firstOrderMultiIndex v')
              (fun y ↦ g₀ q + ∑ u ∈ Finset.univ.erase ∅,
                orientedBoxIntegral u c (Fin.cons a y) (fun y' ↦ f u y' q)) (coordGlue v' z' 1))
            (M_mk (r₀, z') q) r₀ :=
          ((hasDerivAt_const r₀ _).add hderiv_q |>.congr_of_eventuallyEq hev_inner)
            |>.congr_deriv (zero_add _)
        have hM_eq_q : M_mk (r₀, z') q = M_sum (r₀, z') q := congrArg (· q) hM_eq.symm
        rw [hderiv_lhs.deriv, hM_eq_q, sum_filter_subset_succ_of_mem h0v]
        dsimp only [M_sum]; rw [ContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        have hsmul_int := integrable_smul_of_abs_le_one
          (measurable_prod_le (u' \ v') (Fin.tail c))
          (abs_prod_le_le_one (u' \ v') (Fin.tail c)) (hjoint_w u')
        rw [ContinuousMap.integral_apply hsmul_int q]
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hsdiff : insZero u' \ v = mapSucc (u' \ v') := by
          ext i; exact Fin.cases (by simp [insZero, mapSucc, h0v])
            (fun j ↦ by simp [insZero, mapSucc, v']) i
        have hrhs_eq : (∫ w, (∏ j ∈ insZero u' \ v, if c j ≤ w j then (1 : ℝ) else 0) *
            f (insZero u') (coordGlue (insZero u') (coordGlue v (Fin.cons r₀ z') w) c) q
            ∂ProbabilityTheory.uniformCubeMeasure (s + 1)) =
          ∫ w, (∏ j ∈ mapSucc (u' \ v'), if c j ≤ w j then (1 : ℝ) else 0) *
            f (insZero u') (Fin.cons r₀ (coordGlue u' (coordGlue v' z' (Fin.tail w)) (Fin.tail c)))
              q ∂ProbabilityTheory.uniformCubeMeasure (s + 1) := by
          rw [hsdiff]; refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f (insZero u') y q) (funext fun i ↦
            Fin.cases (by simp [insZero, h0v])
              (fun j ↦ by simp [insZero, mapSucc, v', Fin.tail]) i)
        rw [hrhs_eq]
        exact (integral_tail_mapSucc (u' \ v') c
          (h := fun w' ↦ f (insZero u')
            (Fin.cons r₀ (coordGlue u' (coordGlue v' z' w') (Fin.tail c))) q)
          ((ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (hjoint_w u'))).symm
      filter_upwards [(measurePreserving_head_tail_cube s).quasiMeasurePreserving.ae hae_prod_goal]
        with z hz q
      simp only [hv_ne, ↓reduceIte]; simpa only [Fin.cons_self_tail] using hz q
    · have hv_eq : v = mapSucc v' := by
        ext i; exact Fin.cases (by simp [mapSucc, h0v]) (fun j ↦ by simp [mapSucc, v']) i
      filter_upwards [(measurePreserving_tail_cube s).quasiMeasurePreserving.ae
        (hih.and (hae_fib_f.and hae_fib_tail))] with z ⟨hih_z, hfib_f, hfib_t⟩ q
      let one_sub : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      have hcg_v : coordGlue v z 1 = Fin.cons 1 (coordGlue v' (Fin.tail z) 1) := by
        ext i; exact Fin.cases (by simp [h0v]) (fun j ↦ by simp [v', Fin.tail]) i
      have hν0 : firstOrderMultiIndex v 0 = 0 := by simp [h0v]
      rw [hcg_v, mixedPartialDeriv_succ, htail_f, hν0, iteratedDeriv_zero]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [funext fun y ↦ hslice_eq one_sub y q, hih_z (q, one_sub)]
      by_cases hv'_emp : v' = ∅
      · have hv_emp : v = ∅ := by rw [hv_eq, hv'_emp]; simp [mapSucc]
        simp only [hv'_emp, hv_emp, ↓reduceIte, sum_nonempty_finset_succ]
        have h0_eq : insZero (∅ : Finset (Fin s)) = {0} := by simp [insZero, mapSucc]
        have hg0'_1 : g₀' (q, one_sub) =
            g₀ q + ∫ w, (∏ j ∈ ({0} : Finset (Fin (s + 1))), if c j ≤ w j then (1 : ℝ) else 0) *
              f {0} (coordGlue {0} w c) q ∂ProbabilityTheory.uniformCubeMeasure (s + 1) := by
          have h0_ins : Integrable (fun pw : ℝ × (Fin s → ℝ) ↦ f {0} (Fin.cons pw.1 (Fin.tail c)))
              (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
                (ProbabilityTheory.uniformCubeMeasure s)) := by simpa [h0_eq] using hfib_f ∅
          have h1 := integral_head_tail_insZero (∅ : Finset (Fin s)) hc0 h0_ins q
          simp only [h0_eq, Finset.prod_empty, one_mul, integral_const, probReal_univ,
            one_smul] at h1
          simp only [g₀', ContinuousMap.add_apply, ContinuousMap.comp_apply, hfst]
          rw [show one_sub = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ from rfl, ← h1]
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f {0} y q)
            (funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i)
        rw [hg0'_1]
        have hno0_u' : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (∫ w, (∏ j ∈ mapSucc u', if c j ≤ w j then (1 : ℝ) else 0) *
              f (mapSucc u') (coordGlue (mapSucc u') w c) q
              ∂ProbabilityTheory.uniformCubeMeasure (s + 1)) =
            ∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
              f (mapSucc u') (Fin.cons (c 0) (coordGlue u' w' (Fin.tail c))) q
              ∂ProbabilityTheory.uniformCubeMeasure s := fun u' _ ↦ by
          have hint_q : Integrable
              (fun w' ↦ f (mapSucc u') (Fin.cons (c 0) (coordGlue u' w' (Fin.tail c))) q)
              (ProbabilityTheory.uniformCubeMeasure s) :=
            (ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (htail_int u')
          rw [← integral_tail_mapSucc u' c hint_q]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f (mapSucc u') y q)
            (funext fun i ↦ Fin.cases (by simp [mapSucc]) (fun j ↦ by simp [mapSucc, Fin.tail]) i)
        have hins_u' : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (∫ w, (∏ j ∈ insZero u', if c j ≤ w j then (1 : ℝ) else 0) *
              f (insZero u') (coordGlue (insZero u') w c) q
              ∂ProbabilityTheory.uniformCubeMeasure (s + 1)) =
            ∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
              primSlice (c 0) (fun r ↦ f (insZero u')
                (Fin.cons r (coordGlue u' w' (Fin.tail c)))) (q, one_sub)
              ∂ProbabilityTheory.uniformCubeMeasure s := fun u' _ ↦ by
          rw [show one_sub = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ from rfl,
            ← integral_head_tail_insZero u' hc0 (hins_int u') q]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f (insZero u') y q) (funext fun i ↦
            Fin.cases (by simp [insZero]) (fun j ↦ by simp [insZero, mapSucc, Fin.tail]) i)
        rw [Finset.sum_congr rfl hno0_u',
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s))),
          h0_eq, Finset.sum_congr rfl hins_u']
        have hsp : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
              f' u' (coordGlue u' w' (Fin.tail c)) (q, one_sub)
              ∂ProbabilityTheory.uniformCubeMeasure s) =
            (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
              f (mapSucc u') (Fin.cons (c 0) (coordGlue u' w' (Fin.tail c))) q
              ∂ProbabilityTheory.uniformCubeMeasure s) +
            (∫ w', (∏ j ∈ u', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
              primSlice (c 0) (fun r ↦ f (insZero u')
                (Fin.cons r (coordGlue u' w' (Fin.tail c)))) (q, one_sub)
              ∂ProbabilityTheory.uniformCubeMeasure s) := fun u' _ ↦ by
          simpa only [Finset.sdiff_empty, coordGlue_empty] using hsplit_w ∅ (Fin.tail z) u' q
            one_sub (by simpa only [coordGlue_empty] using htail_int u')
            (by simpa only [coordGlue_empty] using hins_int u')
        rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]; ring
      · have hv_ne : v ≠ ∅ := by
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hv'_emp
          exact Finset.nonempty_iff_ne_empty.mp ⟨j.succ, by rw [hv_eq]; simp [mapSucc, hj]⟩
        simp only [hv'_emp, hv_ne, ↓reduceIte, sum_filter_subset_succ_of_notMem h0v]
        have hsum_no0 :
            ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u'),
              (∫ w, (∏ j ∈ mapSucc u' \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                f (mapSucc u') (coordGlue (mapSucc u') (coordGlue v z w) c) q
                ∂ProbabilityTheory.uniformCubeMeasure (s + 1)) =
            ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u'),
              ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                f (mapSucc u')
                  (Fin.cons (c 0) (coordGlue u' (coordGlue v' (Fin.tail z) w') (Fin.tail c))) q
                ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          have hsdiff : mapSucc u' \ v = mapSucc (u' \ v') := by
            ext i; exact Fin.cases (by simp [mapSucc]) (fun j ↦ by simp [mapSucc, v']) i
          have hint_q : Integrable (fun w' ↦ f (mapSucc u')
              (Fin.cons (c 0) (coordGlue u' (coordGlue v' (Fin.tail z) w') (Fin.tail c))) q)
              (ProbabilityTheory.uniformCubeMeasure s) :=
            (ContinuousMap.evalCLM ℝ q : C(X, ℝ) →L[ℝ] ℝ).integrable_comp (hfib_t u')
          rw [hsdiff, ← integral_tail_mapSucc (u' \ v') c hint_q]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f (mapSucc u') y q) (funext fun i ↦
            Fin.cases (by simp [mapSucc]) (fun j ↦ by simp [mapSucc, v', Fin.tail]) i)
        have hsum_with0 :
            ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u'),
              (∫ w, (∏ j ∈ insZero u' \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                f (insZero u') (coordGlue (insZero u') (coordGlue v z w) c) q
                ∂ProbabilityTheory.uniformCubeMeasure (s + 1)) =
            ∑ u' ∈ Finset.univ.filter (fun u' : Finset (Fin s) ↦ v' ⊆ u'),
              ∫ w', (∏ j ∈ u' \ v', if Fin.tail c j ≤ w' j then (1 : ℝ) else 0) *
                primSlice (c 0) (fun r ↦ f (insZero u')
                  (Fin.cons r (coordGlue u' (coordGlue v' (Fin.tail z) w') (Fin.tail c))))
                  (q, one_sub)
                ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          have hsdiff : insZero u' \ v = insZero (u' \ v') := by
            ext i; exact Fin.cases (by simp [insZero, h0v])
              (fun j ↦ by simp [insZero, mapSucc, v']) i
          rw [hsdiff, show one_sub = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ from rfl,
            ← integral_head_tail_insZero (u' \ v') hc0 (hfib_f u') q]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; congr 1; exact congrArg (fun y ↦ f (insZero u') y q) (funext fun i ↦
            Fin.cases (by simp [insZero, h0v]) (fun j ↦ by simp [insZero, mapSucc, v', Fin.tail]) i)
        rw [hsum_no0, hsum_with0, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u' _ ↦
          hsplit_w v' (Fin.tail z) u' q one_sub (hfib_t u') (hfib_f u')

/-- Almost-everywhere mixed partial derivative formula for `anchoredExtension` on `[0, 1]^s` via
the Lebesgue differentiation theorem and Fubini's theorem. -/
theorem ae_mixedPartialDeriv_anchoredExtension {s : ℕ} (g₀ : ℝ) {c : Fin s → ℝ}
    (hc : c ∈ unitCube s) {f : Finset (Fin s) → (Fin s → ℝ) → ℝ}
    (hf : ∀ u ∈ Finset.univ.erase ∅,
      Integrable (fun z ↦ f u (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s))
    {v : Finset (Fin s)} (hv : v ∈ Finset.univ.erase ∅) :
    ∀ᵐ z ∂ProbabilityTheory.uniformCubeMeasure s,
      mixedPartialDeriv (firstOrderMultiIndex v) (anchoredExtension g₀ c f) (coordGlue v z 1) =
        ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
          ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
            f u (coordGlue u (coordGlue v z w) c) ∂ProbabilityTheory.uniformCubeMeasure s := by
  classical
  have hv_ne : v ≠ ∅ := (Finset.mem_erase.mp hv).1
  let hclm : ℝ →L[ℝ] C(Unit, ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1
  let fC : Finset (Fin s) → (Fin s → ℝ) → C(Unit, ℝ) := fun u y ↦
    if u = ∅ then (0 : C(Unit, ℝ)) else hclm (f u y)
  have hfC_int : ∀ u : Finset (Fin s),
      Integrable (fun z ↦ fC u (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s) :=
    fun u ↦ by
      by_cases hu : u = ∅
      · simp [fC, hu]
      · have heq : (fun z ↦ fC u (coordGlue u z c)) = fun z ↦ hclm (f u (coordGlue u z c)) :=
          funext fun z ↦ by simp [fC, hu]
        rw [heq]; exact hclm.integrable_comp (hf u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩))
  filter_upwards [ae_mixedPartialDeriv_param hc (hclm g₀) fC hfC_int v] with z hz
  have hz_pt := hz ()
  simp only [hv_ne, ↓reduceIte] at hz_pt
  have hfn_eq : anchoredExtension g₀ c f =
      fun t ↦ (hclm g₀) () +
        ∑ u ∈ Finset.univ.erase ∅, orientedBoxIntegral u c t (fun y ↦ fC u y ()) := by
    ext t
    have hg0_eq : (hclm g₀) () = g₀ := by simp [hclm]
    rw [anchoredExtension_apply, hg0_eq]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [fC, hclm, (Finset.mem_erase.mp hu).1]
  rw [hfn_eq, hz_pt]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_ne : u ≠ ∅ := fun hemp ↦
    hv_ne (Finset.subset_empty.mp (hemp ▸ (Finset.mem_filter.mp hu).2))
  simp [fC, hclm, hu_ne]

private lemma sum_finset_subset_comm {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin s) → Finset (Fin s) → M) :
    ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u), F v u =
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∑ v ∈ u.powerset.erase ∅, F v u := by
  classical
  have rewrite_lhs :
      (∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u), F v u) =
      ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          if v ⊆ u then F v u else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hvu ↦ ⟨fun hemp ↦ (Finset.mem_erase.mp hv).1
      (Finset.subset_empty.mp (hemp ▸ hvu)), hvu⟩, fun ⟨_, hvu⟩ ↦ hvu⟩
  have rewrite_rhs :
      (∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ v ∈ u.powerset.erase ∅, F v u) =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          if v ⊆ u then F v u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext v
    simp [Finset.mem_erase, Finset.mem_powerset]
  rw [rewrite_lhs, rewrite_rhs, Finset.sum_comm]

/-- Upper bound on `hardyKrauseVariation (anchoredExtension g₀ c f)` for any anchor
`c ∈ QMC.unitCube s` and integrable family `f`. -/
theorem hardyKrauseVariation_anchoredExtension_le {s : ℕ} (g₀ : ℝ) {c : Fin s → ℝ}
    (hc : c ∈ unitCube s) {f : Finset (Fin s) → (Fin s → ℝ) → ℝ}
    (hf : ∀ u ∈ Finset.univ.erase ∅,
      Integrable (fun z ↦ f u (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) :
    hardyKrauseVariation (anchoredExtension g₀ c f) ≤
      ∑ u ∈ Finset.univ.erase ∅, ∑ v ∈ u.powerset.erase ∅,
        ∫ z, (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) * |f u (coordGlue u z c)|
          ∂ProbabilityTheory.uniformCubeMeasure s := by
  classical
  rw [hardyKrauseVariation_def]
  have hv_le : ∀ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      subcubeIntegral v (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex v)
        (anchoredExtension g₀ c f) t|) ≤
      ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
        ∫ z, (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) * |f u (coordGlue u z c)|
          ∂ProbabilityTheory.uniformCubeMeasure s := fun v hv ↦ by
    have hv_ne : v ≠ ∅ := (Finset.mem_erase.mp hv).1
    rw [subcubeIntegral_def,
      integral_congr_ae ((ae_mixedPartialDeriv_anchoredExtension g₀ hc hf hv).mono
        fun _ hz ↦ congrArg abs hz)]
    have hint_u : ∀ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ v ⊆ u),
        Integrable (fun z ↦ (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) *
          |f u (coordGlue u z c)|) (ProbabilityTheory.uniformCubeMeasure s) := fun u hu ↦ by
      have hu_ne : u ≠ ∅ := fun hemp ↦
        hv_ne (Finset.subset_empty.mp (hemp ▸ (Finset.mem_filter.mp hu).2))
      exact integrable_mul_of_abs_le_one (measurable_prod_le (u \ v) c)
        (abs_prod_le_le_one (u \ v) c)
        (hf u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩)).abs
    have hint_inner : ∀ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ v ⊆ u),
        Integrable (fun z ↦ ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
          |f u (coordGlue u (coordGlue v z w) c)| ∂ProbabilityTheory.uniformCubeMeasure s)
          (ProbabilityTheory.uniformCubeMeasure s) := fun u hu ↦ by
      have hcomp := (measurePreserving_coordGlue_prod v).integrable_comp_of_integrable
        (hint_u u hu)
      have hcongr : (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦
          (∏ j ∈ u \ v, if c j ≤ (coordGlue v p.1 p.2) j then (1 : ℝ) else 0) *
            |f u (coordGlue u (coordGlue v p.1 p.2) c)|) =
          fun p ↦ (∏ j ∈ u \ v, if c j ≤ p.2 j then (1 : ℝ) else 0) *
            |f u (coordGlue u (coordGlue v p.1 p.2) c)| := by
        ext p; congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      exact (hcomp.congr (Filter.Eventually.of_forall (congrFun hcongr))).integral_prod_left
    calc ∫ z, |∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
            ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
              f u (coordGlue u (coordGlue v z w) c) ∂ProbabilityTheory.uniformCubeMeasure s|
            ∂ProbabilityTheory.uniformCubeMeasure s
        ≤ ∫ z, (∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
            ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
              |f u (coordGlue u (coordGlue v z w) c)| ∂ProbabilityTheory.uniformCubeMeasure s)
            ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_finsetSum _ hint_inner) (Filter.Eventually.of_forall fun z ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
          calc |∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                  f u (coordGlue u (coordGlue v z w) c) ∂ProbabilityTheory.uniformCubeMeasure s|
              ≤ ∫ w, |(∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                  f u (coordGlue u (coordGlue v z w) c)| ∂ProbabilityTheory.uniformCubeMeasure s :=
                abs_integral_le_integral_abs
            _ = ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
                  |f u (coordGlue u (coordGlue v z w) c)| ∂ProbabilityTheory.uniformCubeMeasure s :=
                integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
                  dsimp only; rw [abs_mul, abs_of_nonneg
                    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)])
      _ = ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
            ∫ z, (∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
              |f u (coordGlue u (coordGlue v z w) c)| ∂ProbabilityTheory.uniformCubeMeasure s)
              ∂ProbabilityTheory.uniformCubeMeasure s :=
          integral_finsetSum _ hint_inner
      _ = ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
            ∫ z, (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) * |f u (coordGlue u z c)|
              ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [integral_uniformCubeMeasure_coordGlue v (hint_u u hu)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_))
          dsimp only; congr 1
          exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  exact (Finset.sum_le_sum hv_le).trans_eq (sum_finset_subset_comm _)

end QMC

end
