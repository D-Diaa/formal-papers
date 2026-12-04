module

public import PaperLib.Dynamics.Ergodic.LindenstraussErgodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.Condexp

import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Group.CountableAction
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.Invariant

/-!
# Ergodic Decomposition of Group-Invariant Probability Measures

Regular conditional probability given `MeasurableSpace.invariantsAction G Ω` disintegrates any
finite $G$-invariant measure on a standard Borel space $(\Omega, \mathcal{B})$ into $G$-invariant
probability fibers that are a.e. $G$-ergodic under a countable discrete group $G$ with a tempered
compact left Følner sequence, with Choquet uniqueness on `MeasureTheory.ProbabilityMeasure Ω`.

## Main declarations

* `MeasurableSpace.invariantsAction` and API (`invariantsAction_le`,
  `measurableSet_invariantsAction_iff`, `smul_comp_eq_of_measurable_invariantsAction`).
* `MeasureTheory.aestronglyMeasurable_invariantsAction_of_forall_smul_ae_eq`,
  `MeasureTheory.tendsto_folnerAverage_count_ae_condExp`,
  `MeasureTheory.ergodicSMul_prob_iff_tendsto_folner_of_generateFrom_isSetAlgebra`.
* `ProbabilityTheory.groupErgodicComponentKernel`, `ProbabilityTheory.groupErgodicMixingMeasure`,
  `ProbabilityTheory.ae_ergodicSMul_groupErgodicComponentKernel`,
  `ProbabilityTheory.measurableSet_ergodicSMul_probabilityMeasure`,
  `ProbabilityTheory.eq_groupErgodicMixingMeasure_of_bind_eq_of_ae_ergodicSMul`,
  `ProbabilityTheory.ergodicSMul_iff_groupErgodicMixingMeasure_eq_dirac`.
* `MeasureTheory.isCompactLeftFolnerSeq_count_univ`, `MeasureTheory.isTemperedSeq_count_univ`,
  `ProbabilityTheory.groupErgodicMixingMeasure_uniformFin2Measure_perm`,
  `ProbabilityTheory.exists_nontrivial_groupErgodicMixingMeasure_dirac_and_not_dirac`.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace MeasurableSpace

/-- Sub-`σ`-algebra of ambient-measurable sets strictly invariant under `(g • ·)` for all `g`. -/
@[expose, instance_reducible]
public def invariantsAction (G Ω : Type*) [SMul G Ω] [mΩ : MeasurableSpace Ω] :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∀ g : G, (g • ·) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ Set.preimage_empty⟩
  measurableSet_compl _ hs := ⟨hs.1.compl, fun g ↦ by rw [Set.preimage_compl, hs.2 g]⟩
  measurableSet_iUnion _ hs := ⟨MeasurableSet.iUnion fun i ↦ (hs i).1,
    fun g ↦ by rw [Set.preimage_iUnion]; exact Set.iUnion_congr fun i ↦ (hs i).2 g⟩

/-- Every `invariantsAction G Ω`-measurable set is ambient-measurable on `Ω`. -/
public theorem invariantsAction_le (G Ω : Type*) [SMul G Ω] [MeasurableSpace Ω] :
    invariantsAction G Ω ≤ ‹MeasurableSpace Ω› := fun _ ↦ And.left

/-- Characterization of sets measurable in `MeasurableSpace.invariantsAction G Ω`. -/
public theorem measurableSet_invariantsAction_iff {G Ω : Type*} [SMul G Ω]
    [mΩ : MeasurableSpace Ω] {s : Set Ω} :
    MeasurableSet[invariantsAction G Ω] s ↔ MeasurableSet[mΩ] s ∧ ∀ g : G, (g • ·) ⁻¹' s = s :=
  Iff.rfl

/-- Orbit-constancy of `invariantsAction G Ω`-measurable maps to measurable-singleton spaces. -/
public theorem smul_comp_eq_of_measurable_invariantsAction {G Ω β : Type*} [SMul G Ω]
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω → β} (hf : Measurable[invariantsAction G Ω] f) (g : G) (ω : Ω) : f (g • ω) = f ω := by
  simpa using show ω ∈ (g • ·) ⁻¹' (f ⁻¹' {f ω}) from by
    rw [(hf (measurableSet_singleton (f ω))).2 g]; exact Set.mem_singleton (f ω)

end MeasurableSpace

open MeasurableSpace (countableGeneratingSet countable_countableGeneratingSet
  generateFrom_countableGeneratingSet invariantsAction invariantsAction_le
  measurableSet_invariantsAction_iff)
open TauCeti.MeasureTheory

namespace MeasureTheory

/-- An ambient-a.e. strongly measurable real function that is `μ`-a.e. `G`-invariant has an
`invariantsAction G Ω`-measurable representative. -/
public theorem aestronglyMeasurable_invariantsAction_of_forall_smul_ae_eq
    {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [MulAction G Ω]
    [MeasurableConstSMul G Ω] {μ : Measure Ω} [SMulInvariantMeasure G Ω μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hinv : ∀ g : G, (fun ω ↦ f (g • ω)) =ᵐ[μ] f) :
    AEStronglyMeasurable[invariantsAction G Ω] f μ := by
  let h0 := hf.mk f; have hh0 : h0 =ᵐ[μ] f := hf.ae_eq_mk.symm
  let f' (ω : Ω) : ℝ := (⨆ g : G, (h0 (g • ω) : EReal)).toReal
  have hf'_inv : Measurable[invariantsAction G Ω] f' := fun _ hs ↦
    ⟨(measurable_ereal_toReal.comp (Measurable.iSup fun g ↦ measurable_coe_real_ereal.comp
      (hf.stronglyMeasurable_mk.measurable.comp (measurable_const_smul g)))) hs, fun g ↦ by
      ext ω; simp only [Set.mem_preimage, f']
      rw [show (⨆ γ : G, (h0 (γ • g • ω) : EReal)) = ⨆ γ : G, (h0 (γ • ω) : EReal) from by
        simp_rw [smul_smul]
        exact (Equiv.mulRight g).iSup_comp (g := fun γ ↦ (h0 (γ • ω) : EReal))]⟩
  have hf'_h0 : f' =ᵐ[μ] h0 := (ae_all_iff.mpr fun g ↦
    ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hh0).trans
      ((hinv g).trans hh0.symm)).mono fun ω hω ↦ by dsimp at hω; simp [f', hω]
  exact hf'_inv.stronglyMeasurable.aestronglyMeasurable.congr (hf'_h0.trans hh0)

/-- Conditional expectation limit for discrete Følner averages along a tempered Følner seq. -/
public theorem tendsto_folnerAverage_count_ae_condExp
    {G Ω : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableSMul₂ G Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G Ω μ] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • ω)) atTop
      (𝓝 (μ[f | invariantsAction G Ω] ω)) := by
  obtain ⟨fbar, hfbar_int, hfbar_inv, _, hfbar_lim⟩ :=
    tendsto_folnerAverage_count_ae_of_isTemperedSeq hF hT hf
  have hce : fbar =ᵐ[μ] μ[f | invariantsAction G Ω] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (invariantsAction_le G Ω) hf
      (fun _ _ _ ↦ hfbar_int.integrableOn) (fun E hE _ ↦ ?_)
      (aestronglyMeasurable_invariantsAction_of_forall_smul_ae_eq
        hfbar_int.aestronglyMeasurable hfbar_inv)
    obtain ⟨hEm, hEinv⟩ := measurableSet_invariantsAction_iff.mp hE
    obtain ⟨gbar, _, _, hgbar_eq_int, hgbar_lim⟩ :=
      tendsto_folnerAverage_count_ae_of_isTemperedSeq hF hT (hf.indicator hEm)
    have h_ind (n : ℕ) (ω : Ω) : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, (E.indicator f) (g • ω) =
        E.indicator (fun y ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • y)) ω := by
      have hmem (g : G) : g • ω ∈ E ↔ ω ∈ E := by rw [← Set.mem_preimage, hEinv g]
      by_cases hω : ω ∈ E <;> simp [hω, hmem]
    have hgbar_eq : gbar =ᵐ[μ] E.indicator fbar := by
      filter_upwards [hfbar_lim, hgbar_lim] with ω hfω hgω
      refine tendsto_nhds_unique hgω ?_; simp_rw [h_ind]; by_cases hω : ω ∈ E <;> simp [hω, hfω]
    rw [← integral_indicator hEm, integral_congr_ae hgbar_eq.symm, hgbar_eq_int,
      integral_indicator hEm]
  filter_upwards [hfbar_lim, hce] with ω hfω hceω; rwa [hceω] at hfω

private lemma card_pos_of_folner {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G))) (n : ℕ) :
    (0 : ℝ) < (F n).card := by
  have h := hF.measure_pos n; rw [Measure.count_apply_finset] at h
  exact Nat.cast_pos.mpr (Nat.cast_pos.mp h)

private lemma abs_measureReal_inter_smul_preimage_sub_le
    {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] [SMulInvariantMeasure G Ω ν] {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet E) (hGE : ∀ g : G, (g • ·) ⁻¹' E = E) (g : G) :
    |ν.real (A ∩ (g • ·) ⁻¹' A) - ν.real E| ≤ 2 * ν.real (A ∆ E) := by
  have hmp := measurePreserving_smul g ν
  have hsub : (A ∩ (g • ·) ⁻¹' A) ∆ E ⊆ (A ∆ E) ∪ (g • ·) ⁻¹' (A ∆ E) := fun ω hω ↦ by
    have hωE : g • ω ∈ E ↔ ω ∈ E := by rw [← mem_preimage, hGE g]
    simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hω ⊢; grind
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (hA.inter (hmp.measurable hA)).nullMeasurableSet hE.nullMeasurableSet).trans
    ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_))
  rw [hmp.measureReal_preimage (hA.symmDiff hE).nullMeasurableSet]; ring

private lemma tendsto_folnerAverage_inter_of_ae_tendsto
    {G Ω : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G))) {A : Set Ω}
    (hA : MeasurableSet A) {c : ℝ} (hpt_avg : ∀ᵐ ω ∂ν, Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ *
      ∑ g ∈ F n, A.indicator (fun _ ↦ (1 : ℝ)) (g • ω)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ν.real (A ∩ (g • ·) ⁻¹' A))
      atTop (𝓝 (ν.real A * c)) := by
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hbd (n : ℕ) (ω : Ω) : ‖f ω * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • ω))‖ ≤ 1 := by
    have hcr := card_pos_of_folner hF n
    have hf1 (z : Ω) : |f z| ≤ 1 := by by_cases hz : z ∈ A <;> simp [f, hz]
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hf1 ω) ?_ (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcr.le)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun g _ ↦ hf1 (g • ω)).trans_eq (by simp)))
      (inv_nonneg.mpr hcr.le)).trans_eq (inv_mul_cancel₀ hcr.ne')
  have hm (n : ℕ) : Measurable (fun ω ↦ f ω * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • ω))) :=
    (measurable_const.indicator hA).mul (measurable_const.mul (Finset.measurable_sum (F n)
      fun g _ ↦ (measurable_const.indicator hA).comp (measurable_const_smul g)))
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall (hbd n)) (hpt_avg.mono fun _ hω ↦ hω.const_mul _)
  rw [integral_mul_const, show ∫ ω, f ω ∂ν = ν.real A by
    simpa only [f, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA] at hdom
  refine hdom.congr fun n ↦ ?_
  have hfn (ω : Ω) : f ω * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • ω)) =
      ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, (A ∩ (g • ·) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [← mul_assoc, mul_comm (f ω), mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun g _ ↦ by
      by_cases hωA : ω ∈ A <;> by_cases hgA : g • ω ∈ A <;> simp [f, hωA, hgA]
  rw [integral_congr_ae (Eventually.of_forall hfn), integral_const_mul, integral_finsetSum (F n)
    fun g _ ↦ (integrable_const (1 : ℝ)).indicator (hA.inter ((measurable_const_smul g) hA))]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  simpa only [smul_eq_mul, mul_one] using
    integral_indicator_const (1 : ℝ) (hA.inter ((measurable_const_smul g) hA))

/-- **Generating set-algebra criterion for group-action ergodicity on a probability space.** -/
public theorem ergodicSMul_prob_iff_tendsto_folner_of_generateFrom_isSetAlgebra
    {G Ω : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableSMul₂ G Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν]
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›)
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) :
    ErgodicSMul G Ω ν ↔ ∀ A ∈ 𝒜, Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)⁻¹ *
        ∑ g ∈ F n, ν.real (A ∩ (g • ·) ⁻¹' A)) atTop (𝓝 ((ν.real A) ^ 2)) := by
  have h𝒜_meas {A : Set Ω} (hA : A ∈ 𝒜) : MeasurableSet A :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  refine ⟨fun herg A hA ↦ ?_, fun hlim ↦ ?_⟩
  · have : ErgodicSMul G Ω ν := herg; have hAm := h𝒜_meas hA
    have hae := tendsto_folnerAverage_count_ae_of_ergodicSMul_prob hF hT
      ((integrable_const (1 : ℝ) (μ := ν)).indicator hAm)
    rw [integral_indicator_const (1 : ℝ) hAm, smul_eq_mul, mul_one] at hae
    simpa only [sq] using tendsto_folnerAverage_inter_of_ae_tendsto hF hAm hae
  · refine ergodicSMul_iff_forall_smul_invariant.mpr fun E hE hGE ↦ ?_
    have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ ν (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    have h_eq : (ν.real E) ^ 2 = ν.real E := by
      refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
      rw [zero_add]
      obtain ⟨A, hA_mem, hAE_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
        h𝒜.isSetRing hcov hgen.symm hE (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5))
      have hA_meas := h𝒜_meas hA_mem
      have hAE_real : ν.real (A ∆ E) ≤ ε / 5 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hAE_lt.le
      have hfol_bd (n : ℕ) : |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ν.real (A ∩ (g • ·) ⁻¹' A) -
          ν.real E| ≤ 2 * ν.real (A ∆ E) := by
        have hcr := card_pos_of_folner hF n
        have hconst (c : ℝ) : ((F n).card : ℝ)⁻¹ * ∑ _g ∈ F n, c = c := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcr.ne', one_mul]
        rw [← hconst (ν.real E), ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hcr.le)]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun g _ ↦ abs_measureReal_inter_smul_preimage_sub_le
            hA_meas hE hGE g)) (inv_nonneg.mpr hcr.le)).trans_eq (hconst _)
      have hlim_bd := le_of_tendsto (((hlim A hA_mem).sub_const (ν.real E)).abs)
        (Eventually.of_forall hfol_bd)
      have hsq_bd : |(ν.real E) ^ 2 - (ν.real A) ^ 2| ≤ 2 * ν.real (A ∆ E) := by
        have hdiff : |ν.real E - ν.real A| ≤ ν.real (A ∆ E) := by
          rw [abs_sub_comm]; exact abs_measureReal_sub_le_measureReal_symmDiff
            hA_meas.nullMeasurableSet hE.nullMeasurableSet
        have hsum_le : ν.real E + ν.real A ≤ 2 := by
          linarith [(measureReal_mono (subset_univ E) (μ := ν)).trans_eq probReal_univ,
            (measureReal_mono (subset_univ A) (μ := ν)).trans_eq probReal_univ]
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        exact (mul_le_mul hsum_le hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [abs_sub_le ((ν.real E) ^ 2) ((ν.real A) ^ 2) (ν.real E)]
    have hprod : ν.real E * ν.real Eᶜ = 0 := by rw [measureReal_compl hE, probReal_univ]; linarith
    rcases mul_eq_zero.mp hprod with h0 | h0 <;>
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0 <;>
      refine eventuallyEmptyOrUniv_iff.mpr ?_
    · exact Or.inr (ae_iff.mpr (by simpa using h0.resolve_right (measure_ne_top ν E)))
    · exact Or.inl (ae_iff.mpr (h0.resolve_right (measure_ne_top ν Eᶜ)))

end MeasureTheory

namespace ProbabilityTheory

section Definitions

variable (G : Type*) {Ω : Type*} [SMul G Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The **group ergodic component kernel** of $\mu$ given `MeasurableSpace.invariantsAction`. -/
noncomputable def groupErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ] : Kernel Ω Ω :=
  (condExpKernel μ (invariantsAction G Ω)).comap id (measurable_id'' (invariantsAction_le G Ω))

/-- Definitional expansion of `groupErgodicComponentKernel`. -/
theorem groupErgodicComponentKernel_def (μ : Measure Ω) [IsFiniteMeasure μ] :
    groupErgodicComponentKernel G μ = (condExpKernel μ (invariantsAction G Ω)).comap id
      (measurable_id'' (invariantsAction_le G Ω)) := rfl

/-- Pointwise evaluation of `groupErgodicComponentKernel` agrees with `condExpKernel`. -/
@[simp, grind =]
theorem groupErgodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (ω : Ω) :
    groupErgodicComponentKernel G μ ω = condExpKernel μ (invariantsAction G Ω) ω := rfl

/-- `groupErgodicComponentKernel` is a Markov kernel. -/
instance instIsMarkovKernelGroupErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMarkovKernel (groupErgodicComponentKernel G μ) := by
  rw [groupErgodicComponentKernel_def]; infer_instance

/-- Bundled fiber of `groupErgodicComponentKernel` in `MeasureTheory.ProbabilityMeasure Ω`. -/
noncomputable def groupErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (ω : Ω) :
    ProbabilityMeasure Ω := ⟨groupErgodicComponentKernel G μ ω, inferInstance⟩

/-- Definitional expansion of `groupErgodicComponentProbMeasure`. -/
theorem groupErgodicComponentProbMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (ω : Ω) :
    groupErgodicComponentProbMeasure G μ ω = ⟨groupErgodicComponentKernel G μ ω, inferInstance⟩ :=
  rfl

/-- Coercing `groupErgodicComponentProbMeasure` recovers `groupErgodicComponentKernel`. -/
@[simp, grind =]
theorem coe_groupErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (ω : Ω) :
    (groupErgodicComponentProbMeasure G μ ω : Measure Ω) = groupErgodicComponentKernel G μ ω :=
  rfl

/-- `groupErgodicComponentProbMeasure` is measurable into `ProbabilityMeasure Ω`. -/
@[fun_prop]
theorem measurable_groupErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] :
    Measurable (groupErgodicComponentProbMeasure G μ) :=
  (groupErgodicComponentKernel G μ).measurable.subtype_mk

/-- The **group ergodic mixing measure** on `ProbabilityMeasure Ω`. -/
noncomputable def groupErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] :
    Measure (ProbabilityMeasure Ω) := μ.map (groupErgodicComponentProbMeasure G μ)

/-- Definitional expansion of `groupErgodicMixingMeasure`. -/
theorem groupErgodicMixingMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] :
    groupErgodicMixingMeasure G μ = μ.map (groupErgodicComponentProbMeasure G μ) := rfl

/-- Evaluation of `groupErgodicMixingMeasure` on a Giry-measurable set. -/
theorem groupErgodicMixingMeasure_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Set (ProbabilityMeasure Ω)} (hW : MeasurableSet W) :
    groupErgodicMixingMeasure G μ W = μ (groupErgodicComponentProbMeasure G μ ⁻¹' W) :=
  Measure.map_apply (measurable_groupErgodicComponentProbMeasure G μ) hW

/-- For finite $\mu$, `groupErgodicMixingMeasure` is a finite measure. -/
instance instIsFiniteMeasureGroupErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure (groupErgodicMixingMeasure G μ) := by
  rw [groupErgodicMixingMeasure_def]; infer_instance

/-- For probability $\mu$, `groupErgodicMixingMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGroupErgodicMixingMeasure (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (groupErgodicMixingMeasure G μ) :=
  ⟨by rw [groupErgodicMixingMeasure_apply G μ MeasurableSet.univ, preimage_univ, measure_univ]⟩

end Definitions

section OrbitInvarianceAndDisintegration

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Fiber map $\omega \mapsto \kappa_{\mu, G}(\omega, s)$ is `invariantsAction`-measurable. -/
theorem measurable_invariantsAction_groupErgodicComponentKernel_apply (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    Measurable[invariantsAction G Ω] (fun ω ↦ groupErgodicComponentKernel G μ ω s) := by
  simpa only [groupErgodicComponentKernel_apply] using measurable_condExpKernel hs

/-- Every bundled fiber `groupErgodicComponentProbMeasure` is constant along $G$-orbits. -/
@[simp]
theorem groupErgodicComponentProbMeasure_smul_apply (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : G) (ω : Ω) :
    groupErgodicComponentProbMeasure G μ (g • ω) = groupErgodicComponentProbMeasure G μ ω := by
  apply probabilityMeasureCode_injective; funext s
  simp only [probabilityMeasureCode_apply, coe_groupErgodicComponentProbMeasure]
  exact MeasurableSpace.smul_comp_eq_of_measurable_invariantsAction
    (measurable_invariantsAction_groupErgodicComponentKernel_apply G μ
      (measurableSet_probabilityMeasureCodeIndex s)) g ω

/-- Fibers are $G$-orbit invariant: $\kappa_{\mu, G}(g\cdot\omega) = \kappa_{\mu, G}(\omega)$. -/
theorem groupErgodicComponentKernel_smul_apply (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : G) (ω : Ω) :
    groupErgodicComponentKernel G μ (g • ω) = groupErgodicComponentKernel G μ ω :=
  congrArg ProbabilityMeasure.toMeasure (groupErgodicComponentProbMeasure_smul_apply G μ g ω)

/-- Composing `groupErgodicComponentKernel` with $\mu$ reconstructs $\mu$. -/
@[simp]
theorem groupErgodicComponentKernel_comp_self (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : groupErgodicComponentKernel G μ ∘ₘ μ = μ := by
  have hm := invariantsAction_le G Ω; ext s hs
  rw [Measure.bind_apply hs (groupErgodicComponentKernel G μ).aemeasurable,
    ← lintegral_trim hm (measurable_invariantsAction_groupErgodicComponentKernel_apply G μ hs)]
  simp_rw [groupErgodicComponentKernel_apply]
  rw [← Measure.bind_apply hs (condExpKernel μ _).aemeasurable, condExpKernel_comp_trim hm]

/-- Setwise Lebesgue integral disintegration of $\mu$ along `groupErgodicComponentKernel`. -/
theorem lintegral_groupErgodicComponentKernel_apply (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ ω, groupErgodicComponentKernel G μ ω s ∂μ = μ s := by
  rw [← Measure.bind_apply hs (groupErgodicComponentKernel G μ).aemeasurable,
    groupErgodicComponentKernel_comp_self]

/-- Binding `groupErgodicMixingMeasure G μ` via `ProbabilityMeasure.toMeasure` recovers $\mu$. -/
@[simp]
theorem groupErgodicMixingMeasure_bind (G : Type*) [SMul G Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    (groupErgodicMixingMeasure G μ).bind
      (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ := by
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) :=
    measurable_subtype_coe
  rw [groupErgodicMixingMeasure_def, Measure.bind_map
    (measurable_groupErgodicComponentProbMeasure G μ).aemeasurable hcoe.aemeasurable]
  exact groupErgodicComponentKernel_comp_self G μ

/-- Conditional expectation $\mu[f \mid \mathcal{I}_G]$ equals fiberwise integration a.e. -/
theorem condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : Type*) [SMul G Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → F} (hf : Integrable f μ) :
    μ[f | invariantsAction G Ω] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(groupErgodicComponentKernel G μ ω) := by
  simpa only [groupErgodicComponentKernel_apply] using
    condExp_ae_eq_integral_condExpKernel (invariantsAction_le G Ω) hf

end OrbitInvarianceAndDisintegration

section AeInvarianceAndErgodicity

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}

/-- For countable $G$ preserving $\mu$ measurably, $\mu$-a.e. fiber is $G$-invariant. -/
theorem ae_smulInvariantMeasure_groupErgodicComponentKernel {G : Type*} [Countable G] [SMul G Ω]
    [MeasurableConstSMul G Ω] [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ] :
    ∀ᵐ ω ∂μ, SMulInvariantMeasure G Ω (groupErgodicComponentKernel G μ ω) := by
  have hmap (g : G) : ∀ᵐ ω ∂μ,
      (groupErgodicComponentKernel G μ ω).map (g • ·) = groupErgodicComponentKernel G μ ω := by
    simpa only [groupErgodicComponentKernel_apply] using
      TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant (m := invariantsAction G Ω)
        (measurePreserving_smul g μ) fun s hs ↦ by rw [hs.2 g]
  filter_upwards [ae_all_iff.mpr hmap] with ω hω
  exact ⟨fun g s hs ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs, hω g]⟩

private lemma ae_fiber_const_groupErgodicComponentKernel_real {G : Type*} [SMul G Ω]
    [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(groupErgodicComponentKernel G μ ω),
      (groupErgodicComponentKernel G μ y).real A =
        (groupErgodicComponentKernel G μ ω).real A := by
  let κ := groupErgodicComponentKernel G μ; let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hg_inv : Measurable[invariantsAction G Ω] g := ENNReal.measurable_toReal.comp
    (measurable_invariantsAction_groupErgodicComponentKernel_apply G μ hA)
  have hg_m : Measurable g := hg_inv.mono (invariantsAction_le G Ω) le_rfl
  have hg_bd (ω : Ω) : ‖g ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hint (ν : Measure Ω) [IsFiniteMeasure ν] :
      Integrable g ν ∧ Integrable (fun y ↦ (g y) ^ 2) ν :=
    ⟨Integrable.of_bound hg_m.aestronglyMeasurable 1 (Eventually.of_forall hg_bd),
     Integrable.of_bound (hg_m.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦
       by rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bd ω)⟩
  have hce {u : Ω → ℝ} (hu : Measurable[invariantsAction G Ω] u) (hi : Integrable u μ) :
      ∀ᵐ ω ∂μ, ∫ y, u y ∂(κ ω) = u ω := by
    have h := condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel G hi
    rw [condExp_of_stronglyMeasurable (invariantsAction_le G Ω) hu.stronglyMeasurable hi] at h
    exact h.symm
  filter_upwards [hce hg_inv (hint μ).1, hce (hg_inv.pow_const 2) (hint μ).2] with ω hω1 hω2
  obtain ⟨hg_ω, hg2_ω⟩ := hint (κ ω)
  have hsub : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
    hg2_ω.sub (hg_ω.const_mul (2 * g ω))
  have hexp (y : Ω) : (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := by ring
  have hint0 : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hexp), integral_add hsub
      (integrable_const ((g ω) ^ 2)), integral_sub hg2_ω (hg_ω.const_mul (2 * g ω)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hsub.add (integrable_const ((g ω) ^ 2))).congr
      (Eventually.of_forall fun y ↦ (hexp y).symm))).mp hint0] with y hy using
    sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

section FolnerErgodicity

variable {G : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [MulAction G Ω] [MeasurableSMul₂ G Ω] [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ]

private lemma ae_tendsto_folner_groupErgodicComponentKernel_inter
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n,
      (groupErgodicComponentKernel G μ ω).real (A ∩ (g • ·) ⁻¹' A))
      atTop (𝓝 (((groupErgodicComponentKernel G μ ω).real A) ^ 2)) := by
  let κ := groupErgodicComponentKernel G μ; let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hfol_μ : ∀ᵐ y ∂(κ ∘ₘ μ), Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ γ ∈ F n, f (γ • y))
      atTop (𝓝 ((κ y).real A)) := by
    have hint : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
    rw [groupErgodicComponentKernel_comp_self G μ]
    filter_upwards [tendsto_folnerAverage_count_ae_condExp hF hT hint,
      condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel G hint] with y hy hce
    simpa only [hce, f, smul_eq_mul, mul_one, integral_indicator_const (1 : ℝ) hA] using hy
  filter_upwards [Measure.ae_ae_of_ae_comp hfol_μ,
    ae_fiber_const_groupErgodicComponentKernel_real (G := G) (μ := μ) hA] with ω hω_fol hω_const
  simpa only [sq] using tendsto_folnerAverage_inter_of_ae_tendsto (ν := κ ω) hF hA
    (by filter_upwards [hω_fol, hω_const] with y hy hgy; rwa [hgy] at hy)

/-- **Almost-everywhere ergodicity of group ergodic component fibers.** Under a tempered compact
left Følner sequence, $\mu$-a.e. fiber `groupErgodicComponentKernel G μ ω` is $G$-ergodic. -/
theorem ae_ergodicSMul_groupErgodicComponentKernel
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) :
    ∀ᵐ ω ∂μ, ErgodicSMul G Ω (groupErgodicComponentKernel G μ ω) := by
  let 𝒜 := generateSetAlgebra (countableGeneratingSet Ω)
  have h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := countableGeneratingSet Ω)
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  filter_upwards [ae_smulInvariantMeasure_groupErgodicComponentKernel (G := G) (μ := μ),
    (ae_ball_iff (countable_generateSetAlgebra countable_countableGeneratingSet)).mpr fun A hA ↦
      ae_tendsto_folner_groupErgodicComponentKernel_inter (μ := μ) hF hT
        (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA)] with ω hinv hfol
  have : SMulInvariantMeasure G Ω (groupErgodicComponentKernel G μ ω) := hinv
  exact (ergodicSMul_prob_iff_tendsto_folner_of_generateFrom_isSetAlgebra
    h𝒜 h𝒜_gen hF hT).mpr hfol

/-- Fiberwise Følner ergodic limit for $f \in L^1(\mu)$ against `groupErgodicComponentKernel`. -/
theorem ae_tendsto_folnerAverage_count_integral_groupErgodicComponentKernel
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • ω)) atTop
      (𝓝 (∫ y, f y ∂(groupErgodicComponentKernel G μ ω))) := by
  filter_upwards [tendsto_folnerAverage_count_ae_condExp hF hT hf,
    condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel G hf] with ω hlim hce
  rwa [hce] at hlim

end FolnerErgodicity

end AeInvarianceAndErgodicity

section GiryMeasurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]

/-- On a countably generated space, $G$-ergodic measures form a Giry-measurable set. -/
theorem measurableSet_ergodicSMul_probabilityMeasure
    (G : Type*) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    [MulAction G Ω] [MeasurableSMul₂ G Ω]
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) :
    MeasurableSet {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} := by
  let 𝒜 := generateSetAlgebra (countableGeneratingSet Ω)
  have h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := countableGeneratingSet Ω)
  have h𝒜_count := countable_generateSetAlgebra (countable_countableGeneratingSet (α := Ω))
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have h𝒜_meas {A : Set Ω} (hA : A ∈ 𝒜) : MeasurableSet A :=
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hchar : {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} =
      (⋂ g : G, ⋂ A ∈ 𝒜,
        {P : ProbabilityMeasure Ω | (P : Measure Ω) ((g • ·) ⁻¹' A) = (P : Measure Ω) A}) ∩
        ⋂ A ∈ 𝒜, {P : ProbabilityMeasure Ω | Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)⁻¹ *
          ∑ g ∈ F n, (P : Measure Ω).real (A ∩ (g • ·) ⁻¹' A))
          atTop (𝓝 (((P : Measure Ω).real A) ^ 2))} := by
    ext P; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun herg ↦ ⟨fun g A hA ↦ herg.toSMulInvariantMeasure.measure_preimage_smul g
        (h𝒜_meas hA), (ergodicSMul_prob_iff_tendsto_folner_of_generateFrom_isSetAlgebra
        h𝒜 h𝒜_gen hF hT).mp herg⟩, fun ⟨hinv, hfol⟩ ↦ ?_⟩
    have : SMulInvariantMeasure G Ω (P : Measure Ω) := ⟨fun g s hs ↦ by
      have : IsProbabilityMeasure ((P : Measure Ω).map (g • ·)) := ⟨by
        rw [Measure.map_apply (measurable_const_smul g) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
      have hmap_eq : (P : Measure Ω).map (g • ·) = (P : Measure Ω) :=
        ext_of_generate_finite 𝒜 h𝒜_gen.symm h𝒜.isSetRing.isSetSemiring.isPiSystem (fun A hA ↦
          by rw [Measure.map_apply (measurable_const_smul g) (h𝒜_meas hA)]; exact hinv g A hA)
          (by simp)
      rw [← Measure.map_apply (measurable_const_smul g) hs, hmap_eq]⟩
    exact (ergodicSMul_prob_iff_tendsto_folner_of_generateFrom_isSetAlgebra
      h𝒜 h𝒜_gen hF hT).mpr hfol
  let hmP {s : Set Ω} (hs : MeasurableSet s) := measurable_probabilityMeasure_toMeasure_apply hs
  let hmPr {s : Set Ω} (hs : MeasurableSet s) :=
    measurable_probabilityMeasure_toMeasure_apply_toReal hs
  rw [hchar]
  refine MeasurableSet.inter (MeasurableSet.iInter fun g ↦ MeasurableSet.biInter h𝒜_count
    fun A hA ↦ measurableSet_eq_fun (hmP ((measurable_const_smul g) (h𝒜_meas hA)))
      (hmP (h𝒜_meas hA)))
    (MeasurableSet.biInter h𝒜_count fun A hA ↦ MeasureTheory.measurableSet_tendsto_fun
      (fun n ↦ measurable_const.mul (Finset.measurable_sum (F n) fun g _ ↦
        hmPr ((h𝒜_meas hA).inter ((measurable_const_smul g) (h𝒜_meas hA)))))
      ((hmPr (h𝒜_meas hA)).pow_const 2))

end GiryMeasurability

section ChoquetUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}

private lemma measure_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) (h : ∀ᵐ x ∂ν, x ∈ s) :
    ν s = 1 := by
  have h0 : ν sᶜ = 0 := ae_iff.mp h
  rw [← compl_compl s, measure_compl hs.compl (measure_ne_top ν sᶜ), h0, tsub_zero, measure_univ]

private noncomputable def folnerEmpiricalMeasureCode {G : Type*} [SMul G Ω]
    (F : ℕ → Finset G) (ω : Ω) : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω → ℝ≥0∞ :=
  fun s ↦ ENNReal.ofReal (limsup (fun n : ℕ ↦ ((((F n).card : ℝ)⁻¹ *
    ∑ g ∈ F n, s.1.indicator (fun _ ↦ (1 : ℝ)) (g • ω) : ℝ) : EReal)) atTop).toReal

private lemma measurable_folnerEmpiricalMeasureCode {G : Type*} [SMul G Ω]
    [MeasurableConstSMul G Ω] (F : ℕ → Finset G) :
    Measurable (folnerEmpiricalMeasureCode (Ω := Ω) F) :=
  Measurable.of_eval fun s ↦ ENNReal.measurable_ofReal.comp (measurable_ereal_toReal.comp
    (Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp (measurable_const.mul
      (Finset.measurable_sum (F n) fun g _ ↦ (measurable_const.indicator
        (measurableSet_probabilityMeasureCodeIndex s)).comp (measurable_const_smul g)))))

section FolnerChoquet

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MulAction G Ω] [MeasurableSMul₂ G Ω]

/-- `groupErgodicMixingMeasure` concentrates a.e. on $G$-ergodic measures. -/
theorem ae_ergodicSMul_groupErgodicMixingMeasure [Countable G] [IsFiniteMeasure μ]
    [SMulInvariantMeasure G Ω μ] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) :
    ∀ᵐ P : ProbabilityMeasure Ω ∂(groupErgodicMixingMeasure G μ),
      ErgodicSMul G Ω (P : Measure Ω) := by
  rw [groupErgodicMixingMeasure_def, ae_map_iff
    (measurable_groupErgodicComponentProbMeasure G μ).aemeasurable
    (measurableSet_ergodicSMul_probabilityMeasure G hF hT)]
  exact ae_ergodicSMul_groupErgodicComponentKernel hF hT

/-- For $G$-invariant probability $\mu$, the $G$-ergodic set has mixing measure $1$. -/
theorem groupErgodicMixingMeasure_ergodicSMul_eq_one [Countable G] [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G))) :
    groupErgodicMixingMeasure G μ {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} =
      1 :=
  measure_eq_one_of_ae_mem (measurableSet_ergodicSMul_probabilityMeasure G hF hT)
    (ae_ergodicSMul_groupErgodicMixingMeasure hF hT)

private lemma ae_folnerEmpiricalMeasureCode_eq_probabilityMeasureCode
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)))
    {P : ProbabilityMeasure Ω} (herg : ErgodicSMul G Ω (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω), folnerEmpiricalMeasureCode F ω = probabilityMeasureCode P := by
  have : ErgodicSMul G Ω (P : Measure Ω) := herg
  refine (ae_all_iff.mpr fun s ↦ ?_).mono fun _ hω ↦ funext hω
  have hs := measurableSet_probabilityMeasureCodeIndex s
  filter_upwards [tendsto_folnerAverage_count_ae_of_ergodicSMul_prob hF hT
    ((integrable_const (1 : ℝ)).indicator hs)] with ω hω
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] at hω
  rw [folnerEmpiricalMeasureCode, (EReal.tendsto_coe.mpr hω).limsup_eq, EReal.toReal_coe,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ s.1), probabilityMeasureCode_apply]

private lemma map_probabilityMeasureCode_eq_map_folnerEmpiricalMeasureCode
    {F : ℕ → Finset G} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)))
    {π : Measure (ProbabilityMeasure Ω)}
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω)) :
    π.map probabilityMeasureCode = μ.map (folnerEmpiricalMeasureCode F) := by
  have hΦ := measurable_folnerEmpiricalMeasureCode (Ω := Ω) F
  have hΨ : Measurable (probabilityMeasureCode (α := Ω)) := measurable_probabilityMeasureCode
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) :=
    measurable_subtype_coe
  ext U hU
  rw [Measure.map_apply hΨ hU, Measure.map_apply hΦ hU, ← hbind,
    Measure.bind_apply (hΦ hU) hcoe.aemeasurable, ← lintegral_indicator_one (hΨ hU)]
  refine lintegral_congr_ae ?_
  filter_upwards [herg] with P hP
  have hae := ae_folnerEmpiricalMeasureCode_eq_probabilityMeasureCode hF hT hP
  by_cases hmem : P ∈ probabilityMeasureCode ⁻¹' U
  · rw [measure_eq_one_of_ae_mem (hΦ hU) (hae.mono fun ω hω ↦ by
        simpa only [mem_preimage, hω] using mem_preimage.mp hmem),
      indicator_of_mem hmem, Pi.one_apply]
  · have hsub : folnerEmpiricalMeasureCode F ⁻¹' U ⊆
        {ω : Ω | folnerEmpiricalMeasureCode F ω ≠ probabilityMeasureCode P} :=
      fun ω hω heq ↦ hmem (mem_preimage.mpr (heq ▸ mem_preimage.mp hω))
    rw [measure_mono_null hsub (ae_iff.mp hae), indicator_of_notMem hmem]

/-- **Choquet uniqueness (`Measure.bind` form).** Any measure $\pi$ on `ProbabilityMeasure Ω`
with barycenter $\mu$ and $\pi$-a.e. $G$-ergodic fibers equals `groupErgodicMixingMeasure G μ`. -/
theorem eq_groupErgodicMixingMeasure_of_bind_eq_of_ae_ergodicSMul [Countable G]
    [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)))
    {π : Measure (ProbabilityMeasure Ω)}
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω)) :
    π = groupErgodicMixingMeasure G μ := by
  have hΨ : Measurable (probabilityMeasureCode (α := Ω)) := measurable_probabilityMeasureCode
  have hcode_eq :=
    (map_probabilityMeasureCode_eq_map_folnerEmpiricalMeasureCode hF hT hbind herg).trans
      (map_probabilityMeasureCode_eq_map_folnerEmpiricalMeasureCode hF hT
        (groupErgodicMixingMeasure_bind G μ)
        (ae_ergodicSMul_groupErgodicMixingMeasure hF hT)).symm
  ext W hW
  have hW_comap : MeasurableSet[MeasurableSpace.comap
      (probabilityMeasureCode (α := Ω)) inferInstance] W := by
    rwa [← measurableSpace_probabilityMeasure_eq_comap_probabilityMeasureCode]
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hW_comap
  rw [← Measure.map_apply hΨ hU, ← Measure.map_apply hΨ hU, hcode_eq]

/-- **Choquet uniqueness (barycenter form).** If $\int^- P,\,P(B)\,d\pi = \mu(B)$ for all
measurable $B$ and $\pi$-a.e. $P$ is $G$-ergodic, then $\pi = \pi_{\mu, G}$. -/
theorem eq_groupErgodicMixingMeasure_of_forall_lintegral_eq_of_ae_ergodicSMul [Countable G]
    [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ] {F : ℕ → Finset G}
    (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)))
    {π : Measure (ProbabilityMeasure Ω)}
    (hbary : ∀ B : Set Ω, MeasurableSet B → ∫⁻ P, (P : Measure Ω) B ∂π = μ B)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω)) :
    π = groupErgodicMixingMeasure G μ := by
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) :=
    measurable_subtype_coe
  exact eq_groupErgodicMixingMeasure_of_bind_eq_of_ae_ergodicSMul hF hT
    (by ext B hB; rw [Measure.bind_apply hB hcoe.aemeasurable, hbary B hB]) herg

end FolnerChoquet

/-- For a $G$-ergodic probability measure $\mu$, `groupErgodicMixingMeasure G μ` is Dirac. -/
theorem groupErgodicMixingMeasure_eq_dirac_of_ergodicSMul (G : Type*) [SMul G Ω]
    [IsProbabilityMeasure μ] (hG : ErgodicSMul G Ω μ) :
    groupErgodicMixingMeasure G μ =
      Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  let P₀ : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  have hset (s : Set Ω) (hs : MeasurableSet s) :
      (fun ω ↦ (groupErgodicComponentProbMeasure G μ ω : Measure Ω) s) =ᵐ[μ]
        fun _ ↦ (P₀ : Measure Ω) s := by
    let f : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
    have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hs
    have hce_const : μ[f | invariantsAction G Ω] =ᵐ[μ] fun _ ↦ μ.real s := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (invariantsAction_le G Ω)
        hf_int (fun _ _ _ ↦ (integrable_const (μ.real s)).integrableOn) (fun E hE _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      rcases eventuallyEmptyOrUniv_iff.mp (@aeconst_of_forall_preimage_smul_ae_eq G Ω _ μ _ hG E
        hE.1.nullMeasurableSet fun g ↦ by rw [hE.2 g]) with h_in | h_out
      · have hE_ae : E =ᵐ[μ] (Set.univ : Set Ω) := eventuallyEqSet_univ.mpr h_in
        rw [setIntegral_congr_set hE_ae, setIntegral_congr_set hE_ae, setIntegral_univ,
          setIntegral_univ, integral_const, probReal_univ, one_smul,
          integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
      · rw [Measure.restrict_eq_zero.mpr (by simpa using ae_iff.mp h_out),
          integral_zero_measure, integral_zero_measure]
    filter_upwards [condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel G hf_int,
      hce_const] with ω h1 h2
    have hreal : (groupErgodicComponentKernel G μ ω).real s = μ.real s := by
      simpa only [f, smul_eq_mul, mul_one, integral_indicator_const (1 : ℝ) hs, h1] using h2
    change (groupErgodicComponentProbMeasure G μ ω : Measure Ω) s = μ s
    rw [coe_groupErgodicComponentProbMeasure, ← ENNReal.ofReal_toReal (measure_ne_top _ s),
      ← ENNReal.ofReal_toReal (measure_ne_top μ s), ← measureReal_def, ← measureReal_def, hreal]
  rw [groupErgodicMixingMeasure_def,
    Measure.map_congr (ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq hset), Measure.map_const,
    measure_univ, one_smul]

/-- **Dirac mixing-measure characterization of ergodicity.** For a countable measurable
measure-preserving action on $(\Omega, \mu)$, ergodicity holds iff the mixing measure is Dirac. -/
theorem ergodicSMul_iff_groupErgodicMixingMeasure_eq_dirac
    (G : Type*) [Group G] [Countable G] [MulAction G Ω] [MeasurableConstSMul G Ω]
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G Ω μ] :
    ErgodicSMul G Ω μ ↔
      groupErgodicMixingMeasure G μ =
        Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  let P₀ : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  refine ⟨groupErgodicMixingMeasure_eq_dirac_of_ergodicSMul G, fun hdirac ↦ ?_⟩
  refine ergodicSMul_iff_forall_smul_invariant.mpr fun t ht hinv ↦ ?_
  let W : Set (ProbabilityMeasure Ω) := {P : ProbabilityMeasure Ω | (P : Measure Ω) t = μ t}
  have hW : MeasurableSet W :=
    measurableSet_eq_fun (measurable_probabilityMeasure_toMeasure_apply ht) measurable_const
  have hae_eval : ∀ᵐ ω ∂μ, (groupErgodicComponentKernel G μ ω) t = μ t := by
    have h1 : μ (groupErgodicComponentProbMeasure G μ ⁻¹' W) = 1 := by
      rw [← groupErgodicMixingMeasure_apply G μ hW, hdirac]
      change Measure.dirac P₀ W = 1
      rw [Measure.dirac_apply' P₀ hW, indicator_of_mem (rfl : P₀ ∈ W), Pi.one_apply]
    have h0 : μ (groupErgodicComponentProbMeasure G μ ⁻¹' W)ᶜ = 0 := by
      rw [measure_compl ((measurable_groupErgodicComponentProbMeasure G μ) hW)
        (measure_ne_top μ _), h1, measure_univ, tsub_self]
    filter_upwards [ae_iff.mpr h0] with ω hω; simpa [W] using hω
  let f : Ω → ℝ := t.indicator fun _ ↦ (1 : ℝ)
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator ht
  have hf_ae : f =ᵐ[μ] fun _ ↦ μ.real t := by
    have hce := condExp_invariantsAction_ae_eq_integral_groupErgodicComponentKernel G hf_int
    rw [condExp_of_stronglyMeasurable (invariantsAction_le G Ω)
      (stronglyMeasurable_const.indicator ⟨ht, hinv⟩) hf_int] at hce
    filter_upwards [hce, hae_eval] with ω h2 h3
    simpa only [f, smul_eq_mul, mul_one, integral_indicator_const (1 : ℝ) ht,
      measureReal_def, h3] using h2
  by_cases ht0 : μ.real t = 0
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at ht0
    exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_iff.mpr (by simpa using ht0.resolve_right (measure_ne_top μ t))))
  · refine eventuallyEmptyOrUniv_iff.mpr (Or.inl (hf_ae.mono fun ω hω ↦ ?_))
    by_contra hnot; simp only [f, Set.indicator_of_notMem hnot] at hω; exact ht0 hω.symm

end ChoquetUniqueness

end ProbabilityTheory

namespace MeasureTheory

/-- On any finite topological group `G` with measurable singletons,
`fun _ ↦ (Finset.univ : Finset G)` is a compact left Følner sequence for counting measure. -/
theorem isCompactLeftFolnerSeq_count_univ (G : Type*) [Group G] [Fintype G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    IsCompactLeftFolnerSeq (Measure.count : Measure G)
      (fun _ : ℕ ↦ ((Finset.univ : Finset G) : Set G)) := by
  refine ⟨fun _ ↦ (Finset.univ : Finset G).finite_toSet.isCompact, fun _ ↦ by
    rw [Measure.count_apply_finset, Finset.card_univ]; exact Nat.cast_pos.mpr Fintype.card_pos,
    fun K _ ⟨k, hk⟩ ↦ by
      have hKu : K * (Set.univ : Set G) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_mul.mpr ⟨k, hk, k⁻¹ * x, mem_univ _, by simp⟩
      simp [Finset.coe_univ, hKu]⟩

/-- On any finite measurable group `G`, `fun _ ↦ (Finset.univ : Finset G)` is tempered. -/
theorem isTemperedSeq_count_univ (G : Type*) [Group G] [Fintype G] [MeasurableSpace G] :
    IsTemperedSeq (Measure.count : Measure G) (fun _ : ℕ ↦ ((Finset.univ : Finset G) : Set G)) :=
  ⟨1, one_pos, fun _ ↦ by rw [ENNReal.coe_one, one_mul]; exact measure_mono (by simp)⟩

end MeasureTheory

namespace ProbabilityTheory

private lemma isProbabilityMeasure_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)) :=
  ⟨by
    simp only [smul_add, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma ae_half_dirac_add {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) {p : α → Prop}
    (hp : ∀ᵐ x ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)), p x) : p a ∧ p b := by
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at hp
  have h0 := hp.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hpt (z : α) (hz : Measure.dirac a {z} + Measure.dirac b {z} ≠ 0) : p z :=
    by_contra fun hn ↦ hz (measure_mono_null (Set.singleton_subset_iff.mpr hn) h0)
  exact ⟨hpt a (by simp), hpt b (by simp)⟩

/-- Canonical Dirac witness: `Equiv.Perm (Fin 2)` acting on `Fin 2` with uniform probability
measure has mixing measure equal to the Dirac mass at that uniform measure. -/
theorem groupErgodicMixingMeasure_uniformFin2Measure_perm :
    ∃ (P : ProbabilityMeasure (Fin 2)),
      (P : Measure (Fin 2)) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) ∧
      SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) (P : Measure (Fin 2)) ∧
      groupErgodicMixingMeasure (Equiv.Perm (Fin 2)) (P : Measure (Fin 2)) =
        Measure.dirac P := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  let P : ProbabilityMeasure (Fin 2) := ⟨μ, isProbabilityMeasure_half_dirac_add (0 : Fin 2) 1⟩
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have hinv : SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) μ := ⟨fun σ s _ ↦ by
    classical
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_apply, Set.mem_preimage, Equiv.Perm.smul_def, Pi.one_apply]
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1 <;>
      simp_all [add_comm]⟩
  have herg : ErgodicSMul (Equiv.Perm (Fin 2)) (Fin 2) μ := ⟨fun {s} _ hs ↦ by
    have hiff : (1 : Fin 2) ∈ s ↔ (0 : Fin 2) ∈ s := by
      simpa [Set.preimage, Equiv.swap_apply_left] using
        (ae_half_dirac_add (0 : Fin 2) 1 (hs (Equiv.swap 0 1))).1
    by_cases h0 : (0 : Fin 2) ∈ s
    · have h1 := hiff.mpr h0; exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall
        fun i ↦ by rcases hfin2 i with rfl | rfl <;> assumption))
    · have h1 : (1 : Fin 2) ∉ s := fun h ↦ h0 (hiff.mp h); exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (Eventually.of_forall fun i ↦ by rcases hfin2 i with rfl | rfl <;> assumption))⟩
  exact ⟨P, rfl, hinv,
    groupErgodicMixingMeasure_eq_dirac_of_ergodicSMul (Equiv.Perm (Fin 2)) herg⟩

/-- Separation witness: on `Equiv.Perm (Fin 2)` acting on `Fin 2` with uniform probability
measure, the canonical permutation action yields a Dirac mixing measure while the trivial action
yields a non-Dirac mixing measure. -/
theorem exists_nontrivial_groupErgodicMixingMeasure_dirac_and_not_dirac :
    ∃ (G : Type) (_ : Group G) (_ : Countable G) (Ω : Type) (_ : MeasurableSpace Ω)
      (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω) (P : ProbabilityMeasure Ω)
      (act₁ act₂ : MulAction G Ω),
      (@MeasurableConstSMul G Ω act₁.toSMul _ ∧
        @SMulInvariantMeasure G Ω act₁.toSMul _ (P : Measure Ω) ∧
        ∃ Q, @groupErgodicMixingMeasure G Ω act₁.toSMul _ _ (P : Measure Ω) _ =
          Measure.dirac Q) ∧
      (@MeasurableConstSMul G Ω act₂.toSMul _ ∧
        @SMulInvariantMeasure G Ω act₂.toSMul _ (P : Measure Ω) ∧
        ∀ Q, @groupErgodicMixingMeasure G Ω act₂.toSMul _ _ (P : Measure Ω) _ ≠
          Measure.dirac Q) := by
  obtain ⟨P, hP, hinv₁, hmix₁⟩ := groupErgodicMixingMeasure_uniformFin2Measure_perm
  let act₁ : MulAction (Equiv.Perm (Fin 2)) (Fin 2) := inferInstance
  let act₂ : MulAction (Equiv.Perm (Fin 2)) (Fin 2) :=
    { smul := fun _ i ↦ i, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hinv₂ : @SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) act₂.toSMul _
      (P : Measure (Fin 2)) := ⟨fun _ _ _ ↦ rfl⟩
  refine ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance, Fin 2, inferInstance, inferInstance,
    inferInstance, P, act₁, act₂,
    ⟨@MeasurableConstSMul.mk _ _ act₁.toSMul _ fun _ ↦ measurable_of_countable _,
      hinv₁, ⟨P, hmix₁⟩⟩,
    ⟨@MeasurableConstSMul.mk _ _ act₂.toSMul _ fun _ ↦ measurable_id, hinv₂, fun Q heq ↦ ?_⟩⟩
  let _ : MulAction (Equiv.Perm (Fin 2)) (Fin 2) := act₂
  have : MeasurableConstSMul (Equiv.Perm (Fin 2)) (Fin 2) := ⟨fun _ ↦ measurable_id⟩
  have : SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) (P : Measure (Fin 2)) := hinv₂
  have hcoe : Measurable (fun R : ProbabilityMeasure (Fin 2) ↦ (R : Measure (Fin 2))) :=
    measurable_subtype_coe
  have hQP : Q = P := Subtype.ext <| by
    change (Q : Measure (Fin 2)) = (P : Measure (Fin 2))
    rw [← Measure.dirac_bind hcoe, ← heq, groupErgodicMixingMeasure_bind]
  have herg := (ergodicSMul_iff_groupErgodicMixingMeasure_eq_dirac (Equiv.Perm (Fin 2))).mpr
    (hQP ▸ heq)
  rcases eventuallyEmptyOrUniv_iff.mp (@aeconst_of_forall_preimage_smul_ae_eq
      (Equiv.Perm (Fin 2)) (Fin 2) _ (P : Measure (Fin 2)) _ herg {0}
      (MeasurableSet.singleton 0).nullMeasurableSet fun _ ↦ EventuallyEqSet.rfl) with h0 | h0 <;>
    rw [hP] at h0
  · exact absurd (ae_half_dirac_add (0 : Fin 2) 1 h0).2 (by decide)
  · exact (ae_half_dirac_add (0 : Fin 2) 1 h0).1 rfl

end ProbabilityTheory
