module

public import PaperLib.Probability.StochasticControl.LinearSDEVariation

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Two-Point Flow, Expectation Formula, Superposition, and Closed-Loop Linear Itô SDEs

This module develops the flow, first-moment, superposition, and state-feedback invariance
properties of finite-horizon linear Itô stochastic differential equations under standard Lean
axioms:

1. **Two-point flow and Duhamel representation**:
   `ProbabilityTheory.IsLinearItoProcessOn.ae_eq_detWienerIntegralIoc` and
   `ProbabilityTheory.IsLinearItoProcessOn.two_point_ae_eq`, expressing `X t₁` almost surely in
   terms of `X t₀`, the Carathéodory fundamental matrix `Matrix.fundamentalMatrix`, and
   `ProbabilityTheory.detWienerIntegralIoc` on `(t₀, t₁]`.
2. **Expectation variation-of-constants formula**:
   `ProbabilityTheory.IsLinearItoProcessOn.integral_eq_variationOfConstants` and
   `ProbabilityTheory.IsLinearItoProcessOn.integral_eq_zero_of_zero`, computing `∫ ω, X t ω ∂P`
   via the deterministic Duhamel formula for `∫ ω, X₀ ω ∂P` and `∫ ω, f s ω ∂P`.
3. **Linear superposition and scaling**:
   `ProbabilityTheory.IsLinearItoProcessOn.smul`, `ProbabilityTheory.IsLinearItoProcessOn.neg`,
   `ProbabilityTheory.IsLinearItoProcessOn.add`, and
   `ProbabilityTheory.IsLinearItoProcessOn.sub`.
4. **Closed-loop state-feedback invariance**:
   `ProbabilityTheory.isLinearItoProcessOn_closedLoop_iff` and
   `ProbabilityTheory.IsLinearItoProcessOn.closedLoop`, moving linear state feedback `B * K * X`
   between the forcing and the Carathéodory drift generator.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Private Measure, Measurability, and Fundamental-Matrix Helpers -/

section PrivateHelpers

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma comap_Ioc_eq_timeMeasure (S : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (S : ℝ))) = timeMeasure S := by
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]

private lemma timeMeasure_eq_nnvolume_restrict_local (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma brownianIntegrable_of_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hmem : ∀ S : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P)) :
    BrownianIntegrable ℱ P H :=
  ⟨hpred, fun S ↦ by simpa only [comap_Ioc_eq_timeMeasure] using hmem S⟩

private lemma brownianIntegrable_memLp_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P) := by
  rw [← comap_Ioc_eq_timeMeasure S]; exact hH.memLp S

private lemma aestronglyMeasurable_of_indicator_Icc {E : Type*} [TopologicalSpace E] [Zero E]
    {a b : ℝ} {g : ℝ → E} (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact Set.indicator_of_mem hu g

private lemma continuousOn_stronglyMeasurable_indicator_Icc {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [Zero E] {a b : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)) :
    StronglyMeasurable ((Set.Icc a b).indicator g) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [stronglyMeasurable_iff_measurable]
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hg U hU
  by_cases h0 : (0 : E) ∈ U
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = (V ∩ Set.Icc a b) ∪ (Set.Icc a b)ᶜ := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simp [hx, hxeq]
      · simp [hx, h0]
    rw [hpre]
    exact (hV_open.measurableSet.inter measurableSet_Icc).union measurableSet_Icc.compl
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = V ∩ Set.Icc a b := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simpa [hx] using hxeq
      · simp [hx, h0]
    rw [hpre]
    exact hV_open.measurableSet.inter measurableSet_Icc

private lemma isStronglyPredictable_ite_le_of_indicator {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ℝ≥0 mΩ) {T : ℝ≥0} {g : ℝ → E}
    (hg : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator g)) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then g (s : ℝ) else 0) := by
  have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Filtration.measurable_fst_predictable ℱ)
  have heq : (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0) =
      fun p ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator g (p.1 : ℝ) := by
    ext ⟨s, _⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    by_cases hsT : s ≤ T
    · have hmem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs0, NNReal.coe_le_coe.mpr hsT⟩
      rw [ite_left hsT, Set.indicator_of_mem hmem]
    · have hnmem : (s : ℝ) ∉ Set.Icc (0 : ℝ) (T : ℝ) := fun h ↦ hsT (NNReal.coe_le_coe.mp h.2)
      rw [ite_right hsT, Set.indicator_of_notMem hnmem]
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0)
  rw [heq]; exact hg.comp_measurable hm

private lemma continuousOn_fundamentalMatrix_right_indicator_Icc {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {T : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc 0 T).indicator A))
    {KA : ℝ} (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖A u‖ ≤ KA) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 T) :
    StronglyMeasurable ((Set.Icc 0 T).indicator (fun s ↦ Matrix.fundamentalMatrix A t₁ s)) ∧
      ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ‖Matrix.fundamentalMatrix A t₁ s‖ ≤ C := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hcont := Matrix.continuousOn_fundamentalMatrix_right hA_ae hA_bdd ht₁
  refine ⟨continuousOn_stronglyMeasurable_indicator_Icc hcont, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hcont.norm
  exact ⟨C, fun s hs ↦ le_trans (le_abs_self _) (hC s hs)⟩

private lemma brownianIntegrable_mul_bounded_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {a : ℝ → ℝ} {Ca : ℝ} (ha_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator a))
    (ha_bdd : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), |a u| ≤ Ca)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ (if s ≤ T then a (s : ℝ) else 0) * H s ω) := by
  have ha_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then a (s : ℝ) else 0) :=
    isStronglyPredictable_ite_le_of_indicator ℱ ha_meas
  have hpred := ha_pred.mul hH.isStronglyPredictable
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦
    ((brownianIntegrable_memLp_timeMeasure hH S).const_mul (max Ca 0)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right Ca 0)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hs : s ≤ T
  · rw [ite_left hs, Real.norm_eq_abs]
    exact (ha_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩).trans (le_max_left _ _)
  · rw [ite_right hs, norm_zero]; exact le_max_right _ _

private lemma brownianIntegrable_fundamentalMatrix_mul_sigma {n : Type*} [Fintype n] [DecidableEq n]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) (k : n) (j : ι) :
    BrownianIntegrable ℱ P
      (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) * σ (s : ℝ)) k j
        else 0) := by
  obtain ⟨hΦ_meas, CΦ, hΦ_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩
  have hterm : ∀ r : n, BrownianIntegrable ℱ P
      (fun s ω ↦ (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0)) := fun r ↦ by
    have hr_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
        fun u ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) u k r) := by
      have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦
            Matrix.fundamentalMatrix A (t₁ : ℝ) u k r) =
          fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator
            (fun v ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) v) u k r := by
        ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
      rw [heq]
      exact ((continuous_apply r).comp (continuous_apply k)).comp_stronglyMeasurable hΦ_meas
    refine brownianIntegrable_mul_bounded_indicator hr_meas (Ca := CΦ) (fun u hu ↦ ?_) (hσ_bi r j)
    simpa only [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_l2_opNorm (Matrix.fundamentalMatrix A (t₁ : ℝ) u) k r).trans
        (hΦ_bdd u hu)
  have hsum : ∀ S : Finset n, BrownianIntegrable ℱ P
      (fun s ω ↦ ∑ r ∈ S, (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0)) := by
    classical
    refine Finset.induction ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩ fun r S hrS ih ↦ ?_
    simp_rw [Finset.sum_insert hrS]; exact (hterm r).add ih
  have heq :
      (fun s (_ : Ω) ↦
        if s ≤ T then (Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) * σ (s : ℝ)) k j else 0) =
      fun s ω ↦ ∑ r : n, (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0) := by
    ext s _; by_cases hs : s ≤ T
    · rw [ite_left hs, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [ite_left hs, ite_left hs]
    · rw [ite_right hs]
      exact (Finset.sum_eq_zero fun r _ ↦ by rw [ite_right hs, zero_mul]).symm
  rw [heq]; exact hsum Finset.univ

private lemma brownianIntegrable_Ioc_fundamentalMatrix_mul_sigma {n : Type*} [Fintype n]
    [DecidableEq n] {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T a b r : ℝ≥0} (hbT : b ≤ T) (hrT : r ≤ T)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    ∀ k j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then
        (Matrix.fundamentalMatrix A (r : ℝ) (s : ℝ) * σ (s : ℝ)) k j else 0) :=
  brownianIntegrable_Ioc_of_le hbT
    (K := fun u ↦ Matrix.fundamentalMatrix A (r : ℝ) u * σ u)
    (brownianIntegrable_fundamentalMatrix_mul_sigma hA_meas hA_bdd hσ_bi hrT)

private noncomputable def mulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  { toFun := fun v ↦ M *ᵥ v
    map_add' := Matrix.mulVec_add M
    map_smul' := fun r v ↦ Matrix.mulVec_smul M r v
    cont := continuous_pi fun i ↦ by
      change Continuous fun v : n → ℝ ↦ ∑ j : n, M i j * v j
      exact continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j) }

private lemma ae_integrableOn_of_isPredictableL2ProcessOn {Ω m : Type*} [Fintype m]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {T : ℝ≥0} {U : ℝ≥0 → Ω → (m → ℝ)} (hU : IsPredictableL2ProcessOn ℱ P T U) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t) nnvolume := by
  have hcoord : ∀ᵐ ω ∂P, ∀ k : m, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then U s ω k else 0) (Set.Ioc 0 S) nnvolume :=
    ae_all_iff.mpr fun k ↦
      ((isPredictableL2ProcessOn_iff.mp hU) k).locallyBrownianIntegrable.ae_integrableOn
  filter_upwards [hcoord] with ω hω t ht
  rw [IntegrableOn, integrable_pi_iff]
  intro k
  exact (hω k t).congr_fun (fun s hs ↦ ite_left (hs.2.trans ht) _ _) measurableSet_Ioc

private lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [SFinite ν] {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 := by
  let N := toMeasurable μ {a | ¬p a}
  have hN0 : μ N = 0 := by rw [measure_toMeasurable, ← ae_iff]; exact hp
  rw [ae_iff]
  refine measure_mono_null (s := {q : α × β | ¬p q.1}) (t := N ×ˢ Set.univ)
    (fun q hq ↦ ⟨subset_toMeasurable μ _ hq, Set.mem_univ _⟩) ?_
  rw [Measure.prod_prod, hN0, zero_mul]

private lemma integrable_prod_of_isPredictableL2ProcessOn {Ω m : Type*} [Fintype m]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {U : ℝ≥0 → Ω → (m → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T U) :
    Integrable (Function.uncurry U) ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
  have : IsFiniteMeasure (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict_local]
    exact ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hcoord : ∀ k : m,
      Integrable (Function.uncurry fun s ω ↦ U s ω k)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := fun k ↦ by
    have hmem : MemLp (Function.uncurry fun s ω ↦ if s ≤ T then U s ω k else 0) 2
        ((timeMeasure t).prod P) :=
      brownianIntegrable_memLp_timeMeasure ((isPredictableL2ProcessOn_iff.mp hU) k) t
    have hint : Integrable (Function.uncurry fun s ω ↦ if s ≤ T then U s ω k else 0)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
      rw [← timeMeasure_eq_nnvolume_restrict_local]
      exact hmem.integrable one_le_two
    refine hint.congr ?_
    filter_upwards [ae_prod_of_ae_fst P (ae_restrict_mem measurableSet_Ioc)] with ⟨s, ω⟩ hs
    exact ite_left (hs.2.trans ht) _ _
  rw [integrable_pi_iff]
  exact hcoord

private lemma fundamentalMatrix_mulVec_detWienerIntegralIoc_ae_eq {Ω n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {r t : ℝ≥0} (hr : r ≤ T) (ht : t ≤ T) :
    (fun ω ↦ Matrix.fundamentalMatrix A (r : ℝ) 0 *ᵥ fun k ↦
        ∑ j : ι, (hW j).itoIntegral
          (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j else 0)
          t ω) =ᵐ[P]
      detWienerIntegralIoc hW 0 t (fun s ↦ Matrix.fundamentalMatrix A (r : ℝ) s * σ s) := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hΦ0_bi : ∀ k j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j else 0) :=
    brownianIntegrable_fundamentalMatrix_mul_sigma hA_meas hA_bdd hσ_bi zero_le
  have h1 := detWienerIntegralIoc_zero_left_ae_eq hW hW_cont ht
    (σ := fun u ↦ Matrix.fundamentalMatrix A 0 u * σ u) hΦ0_bi
  have h2 := mulVec_detWienerIntegralIoc_ae_eq hW hW_cont
    (Matrix.fundamentalMatrix A (r : ℝ) 0)
    (K := fun u ↦ Matrix.fundamentalMatrix A 0 u * σ u)
    (brownianIntegrable_Ioc_fundamentalMatrix_mul_sigma (a := 0) ht zero_le hA_meas hA_bdd hσ_bi)
  have hcocycle : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ),
      Matrix.fundamentalMatrix A (r : ℝ) 0 * (Matrix.fundamentalMatrix A 0 u * σ u) =
        Matrix.fundamentalMatrix A (r : ℝ) u * σ u := fun u hu ↦ by
    have huT : u ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hu.1, hu.2.trans (NNReal.coe_le_coe.mpr ht)⟩
    rw [← Matrix.mul_assoc,
      Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd huT ⟨le_rfl, T.coe_nonneg⟩
        ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr⟩]
  have h3 : detWienerIntegralIoc hW 0 t
      (fun s ↦ Matrix.fundamentalMatrix A (r : ℝ) 0 *
        (Matrix.fundamentalMatrix A 0 s * σ s)) =
      detWienerIntegralIoc hW 0 t (fun s ↦ Matrix.fundamentalMatrix A (r : ℝ) s * σ s) := by
    ext ω i
    simp only [detWienerIntegralIoc_apply]
    split_ifs
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then
            (Matrix.fundamentalMatrix A (r : ℝ) 0 *
              (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ))) i j else 0) =
          fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then
            (Matrix.fundamentalMatrix A (r : ℝ) (s : ℝ) * σ (s : ℝ)) i j else 0 := by
        ext s _
        by_cases hs : s ∈ Set.Ioc 0 t
        · rw [ite_left hs, ite_left hs,
            hcocycle (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩]
        · rw [ite_right hs, ite_right hs]
      rw [heq]
    · rfl
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [← hω1, hω2, h3]

end PrivateHelpers

/-! ### 1. Two-Point Flow and Deterministic-Kernel Duhamel Representation -/

section FlowAndExpectation

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Two-point stochastic flow formula** on `[0, T]`: for `0 ≤ t₀ ≤ t₁ ≤ T`,
`X t₁ =ᵐ[P] Φ_A(t₁, t₀) X t₀ + ∫_{(t₀, t₁]} Φ_A(t₁, s) f_s ds +`
`∫_{(t₀, t₁]} Φ_A(t₁, s) σ(s) dW_s`. -/
theorem IsLinearItoProcessOn.two_point_ae_eq [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t₀ t₁ : ℝ≥0} (ht0 : t₀ ≤ t₁) (ht1 : t₁ ≤ T) :
    X t₁ =ᵐ[P] fun ω ↦
      Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ) *ᵥ X t₀ ω +
        (∫ s in Set.Ioc t₀ t₁, Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
        detWienerIntegralIoc hW t₀ t₁
          (fun s ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) s * σ s) ω := by
  have ht0T : t₀ ≤ T := ht0.trans ht1
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  rcases isLinearItoProcessOn_iff.mp hX with ⟨_, _, _, _, hf_pred, hσ_bi, _⟩
  have hX1 := hX.ae_eq_linearItoVariation hW_cont hA_meas hA_bdd ht1
  have hX0 := hX.ae_eq_linearItoVariation hW_cont hA_meas hA_bdd ht0T
  have hN1 := fundamentalMatrix_mulVec_detWienerIntegralIoc_ae_eq
    hW hW_cont hA_meas hA_bdd hσ_bi ht1 ht1
  have hN0 := fundamentalMatrix_mulVec_detWienerIntegralIoc_ae_eq
    hW hW_cont hA_meas hA_bdd hσ_bi ht1 ht0T
  have hsplit_W := detWienerIntegralIoc_split_ae_eq hW hW_cont zero_le ht0
    (K := fun s ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) s * σ s)
    (brownianIntegrable_Ioc_fundamentalMatrix_mul_sigma ht1 ht1 hA_meas hA_bdd hσ_bi)
  obtain ⟨hΦ0_meas, CΦ0, hΦ0_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr ht0T⟩
  obtain ⟨hΦ1_meas, CΦ1, hΦ1_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht1⟩
  have hΦ0_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖Matrix.fundamentalMatrix A (t₀ : ℝ) u‖ ≤ CΦ0 :=
    (ae_restrict_mem measurableSet_Icc).mono hΦ0_bdd
  have hΦ1_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖Matrix.fundamentalMatrix A (t₁ : ℝ) u‖ ≤ CΦ1 :=
    (ae_restrict_mem measurableSet_Icc).mono hΦ1_bdd
  have hf0_int := ae_integrableOn_of_isPredictableL2ProcessOn
    (hf_pred.mulVec_of_bounded hΦ0_meas hΦ0_ae)
  have hf1_int := ae_integrableOn_of_isPredictableL2ProcessOn
    (hf_pred.mulVec_of_bounded hΦ1_meas hΦ1_ae)
  have ht1_icc : (t₁ : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht1⟩
  have ht0_icc : (t₀ : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr ht0T⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  filter_upwards [hX1, hX0, hN1, hN0, hsplit_W, hf0_int, hf1_int] with
    ω hω1 hω0 hωn1 hωn0 hωsp hfi0 hfi1
  have hfi0_t0 : IntegrableOn
      (fun (s : ℝ≥0) ↦ Matrix.fundamentalMatrix A (t₀ : ℝ) (s : ℝ) *ᵥ f s ω)
      (Set.Ioc 0 t₀) nnvolume := hfi0 t₀ ht0T
  have hfi1_t1 : IntegrableOn
      (fun (s : ℝ≥0) ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω)
      (Set.Ioc 0 t₁) nnvolume := hfi1 t₁ ht1
  have hfi1_0t0 : IntegrableOn
      (fun (s : ℝ≥0) ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω)
      (Set.Ioc 0 t₀) nnvolume := hfi1_t1.mono_set (Set.Ioc_subset_Ioc_right ht0)
  have hfi1_t0t1 : IntegrableOn
      (fun (s : ℝ≥0) ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω)
      (Set.Ioc t₀ t₁) nnvolume := hfi1_t1.mono_set (Set.Ioc_subset_Ioc_left zero_le)
  have hdrift_split :
      (∫ s in Set.Ioc 0 t₁, Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) =
        (∫ s in Set.Ioc 0 t₀, Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
          ∫ s in Set.Ioc t₀ t₁, Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le ht0]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hfi1_0t0 hfi1_t0t1
  have hcomm_drift :
      Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ) *ᵥ
          (∫ s in Set.Ioc 0 t₀, Matrix.fundamentalMatrix A (t₀ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) =
        ∫ s in Set.Ioc 0 t₀, Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume := by
    change mulVecCLM (Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ)) _ = _
    rw [← (mulVecCLM (Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ))).integral_comp_comm hfi0_t0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_icc : (s : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
      ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs.2.trans ht0T)⟩
    change Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ) *ᵥ
        (Matrix.fundamentalMatrix A (t₀ : ℝ) (s : ℝ) *ᵥ f s ω) = _
    rw [Matrix.mulVec_mulVec,
      Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd hs_icc ht0_icc ht1_icc]
  have hcocycle_0 : Matrix.fundamentalMatrix A (t₁ : ℝ) (t₀ : ℝ) *
      Matrix.fundamentalMatrix A (t₀ : ℝ) 0 = Matrix.fundamentalMatrix A (t₁ : ℝ) 0 :=
    Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd h0_icc ht0_icc ht1_icc
  rw [hω0, linearItoVariation_def]
  simp only [min_eq_left ht0T]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, hcocycle_0, hcomm_drift,
    Matrix.mulVec_mulVec, hcocycle_0]
  rw [hωn0, hω1, linearItoVariation_def]
  simp only [min_eq_left ht1]
  rw [hωn1, ← hωsp, hdrift_split]
  abel

/-- **Zero-to-`t` deterministic-kernel Duhamel representation**: specializing
`two_point_ae_eq` to `t₀ = 0` and identifying `X 0 =ᵐ[P] X₀` expresses `X t` via
`detWienerIntegralIoc hW 0 t (fun s ↦ Φ_A(t, s) σ(s))`. -/
theorem IsLinearItoProcessOn.ae_eq_detWienerIntegralIoc [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T) :
    X t =ᵐ[P] fun ω ↦
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω +
        (∫ s in Set.Ioc 0 t, Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
        detWienerIntegralIoc hW 0 t
          (fun s ↦ Matrix.fundamentalMatrix A (t : ℝ) s * σ s) ω := by
  have hflow := hX.two_point_ae_eq hW_cont hA_meas hA_bdd zero_le ht
  have hz := hX.zero_ae_eq hW_cont
  filter_upwards [hflow, hz] with ω hω h0
  simpa only [NNReal.coe_zero, h0] using hω

/-- **Expectation variation-of-constants formula** for a finite-horizon linear Itô process:
`𝔼[X_t] = Φ_A(t, 0) 𝔼[X₀] + ∫_{(0, t]} Φ_A(t, s) 𝔼[f_s] ds`. -/
theorem IsLinearItoProcessOn.integral_eq_variationOfConstants [Fintype n] [DecidableEq n]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, X t ω ∂P =
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ (∫ ω, X₀ ω ∂P) +
        ∫ s in Set.Ioc 0 t,
          Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ (∫ ω, f s ω ∂P) ∂nnvolume := by
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, _, _, _, hf_pred, hσ_bi, _⟩
  have hrep := hX.ae_eq_detWienerIntegralIoc hW_cont hA_meas hA_bdd ht
  have hX₀_int : Integrable X₀ P := by
    rw [integrable_pi_iff]
    exact fun i ↦ (hX₀ i).2.integrable one_le_two
  have h1_int : Integrable (fun ω ↦ Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω) P :=
    (mulVecCLM (Matrix.fundamentalMatrix A (t : ℝ) 0)).integrable_comp hX₀_int
  have h1_eq : ∫ ω, Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω ∂P =
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ (∫ ω, X₀ ω ∂P) :=
    (mulVecCLM (Matrix.fundamentalMatrix A (t : ℝ) 0)).integral_comp_comm hX₀_int
  obtain ⟨hΦ_meas, CΦ, hΦ_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hΦ_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖Matrix.fundamentalMatrix A (t : ℝ) u‖ ≤ CΦ :=
    (ae_restrict_mem measurableSet_Icc).mono hΦ_bdd
  have hf_prod : Integrable (Function.uncurry f) ((nnvolume.restrict (Set.Ioc 0 t)).prod P) :=
    integrable_prod_of_isPredictableL2ProcessOn ht hf_pred
  have hΦf_prod :
      Integrable
        (Function.uncurry fun (s : ℝ≥0) ω ↦ Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) :=
    integrable_prod_of_isPredictableL2ProcessOn ht (hf_pred.mulVec_of_bounded hΦ_meas hΦ_ae)
  have h2_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc 0 t, Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) P :=
    hΦf_prod.integral_prod_right
  have h2_swap :
      (∫ ω, (∫ s in Set.Ioc 0 t,
          Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) ∂P) =
        ∫ s in Set.Ioc 0 t,
          (∫ ω, Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂P) ∂nnvolume :=
    (integral_integral_swap hΦf_prod).symm
  have h2_eq :
      (∫ ω, (∫ s in Set.Ioc 0 t,
          Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) ∂P) =
        ∫ s in Set.Ioc 0 t,
          Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ (∫ ω, f s ω ∂P) ∂nnvolume := by
    rw [h2_swap]
    refine integral_congr_ae ?_
    filter_upwards [hf_prod.prod_right_ae] with s hs_int
    exact (mulVecCLM (Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ))).integral_comp_comm hs_int
  have hK_bi : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc 0 t then
        (Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) * σ (s : ℝ)) i j else 0) :=
    brownianIntegrable_Ioc_fundamentalMatrix_mul_sigma ht ht hA_meas hA_bdd hσ_bi
  have h3_int : Integrable
      (detWienerIntegralIoc hW 0 t (fun s ↦ Matrix.fundamentalMatrix A (t : ℝ) s * σ s)) P :=
    (memLp_detWienerIntegralIoc hW hW_cont hK_bi).integrable one_le_two
  have h3_eq : ∫ ω, detWienerIntegralIoc hW 0 t
      (fun s ↦ Matrix.fundamentalMatrix A (t : ℝ) s * σ s) ω ∂P = 0 :=
    integral_detWienerIntegralIoc_eq_zero hW hW_cont hK_bi
  have h12_int : Integrable (fun ω ↦
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω +
        ∫ s in Set.Ioc 0 t, Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) P :=
    h1_int.add h2_int
  rw [integral_congr_ae hrep, integral_add h12_int h3_int,
    integral_add h1_int h2_int, h1_eq, h2_eq, h3_eq, add_zero]

/-- **Mean-zero invariance**: if `𝔼[X₀] = 0` and `𝔼[f_s] = 0` almost everywhere on `(0, t]`, then
`𝔼[X_t] = 0`. -/
theorem IsLinearItoProcessOn.integral_eq_zero_of_zero [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T)
    (hX₀_mean : ∫ ω, X₀ ω ∂P = 0)
    (hf_mean : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)), ∫ ω, f s ω ∂P = 0) :
    ∫ ω, X t ω ∂P = 0 := by
  rw [hX.integral_eq_variationOfConstants hW_cont hA_meas hA_bdd ht, hX₀_mean, Matrix.mulVec_zero,
    zero_add]
  have hint_zero :
      (fun (s : ℝ≥0) ↦ Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ (∫ ω, f s ω ∂P)) =ᵐ[
        nnvolume.restrict (Set.Ioc 0 t)] 0 := by
    filter_upwards [hf_mean] with s hs
    simp [hs]
  rw [integral_congr_ae hint_zero]
  simp

end FlowAndExpectation

/-! ### 2. Superposition, Scaling, and Closed-Loop Feedback Invariance -/

section AlgebraAndFeedback

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Scalar multiplication** of a finite-horizon linear Itô process. -/
theorem IsLinearItoProcessOn.smul [Fintype n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (c : ℝ) (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) :
    IsLinearItoProcessOn ℱ W P hW T (fun t ω ↦ c • X t ω) (fun ω ↦ c • X₀ ω) A
      (fun s ω ↦ c • f s ω) (fun s ↦ c • σ s) := by
  rcases isLinearItoProcessOn_iff.mp hX with
    ⟨hX₀, hX_pred, hX_cont, hX_lp, hf_pred, hσ_bi, hX_eq⟩
  have hcσ : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ≤ T then (c • σ (s : ℝ)) i j else 0) := fun i j ↦ by
    have heq : (fun s (_ : Ω) ↦ if s ≤ T then (c • σ (s : ℝ)) i j else 0) =
        fun s ω ↦ c * (if s ≤ T then σ (s : ℝ) i j else 0) := by
      ext s _; by_cases hs : s ≤ T <;> simp [hs]
    rw [heq]; exact (hσ_bi i j).const_mul c
  refine isLinearItoProcessOn_iff.mpr ⟨fun i ↦ ⟨(hX₀ i).1.const_smul c, (hX₀ i).2.const_smul c⟩,
    hX_pred.smul c, hX_cont.mono fun ω hω ↦ (hω.const_smul c).congr (fun _ _ ↦ rfl),
    fun t ht i ↦ (hX_lp t ht i).const_smul c, hf_pred.smul c, hcσ, fun t ht i ↦ ?_⟩
  have hcm : ∀ j : ι,
      (hW j).itoIntegral (fun s _ ↦ if s ≤ T then (c • σ (s : ℝ)) i j else 0) t =ᵐ[P]
        fun ω ↦ c * (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω :=
    fun j ↦ by
      have heq : (fun s (_ : Ω) ↦ if s ≤ T then (c • σ (s : ℝ)) i j else 0) =
          fun s ω ↦ c * (if s ≤ T then σ (s : ℝ) i j else 0) := by
        ext s _; by_cases hs : s ≤ T <;> simp [hs]
      rw [heq]
      exact ((hW j).itoIntegral_const_mul_indist (hW_cont j) (hσ_bi i j) c).ae_eq_eval t
  filter_upwards [hX_eq t ht i, ae_all_iff.mpr hcm] with ω hω hσ_ω
  have hmul : (fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ (c • X s ω) + c • f s ω) i) =
      fun s : ℝ≥0 ↦ c * (A (s : ℝ) *ᵥ X s ω + f s ω) i := by
    ext s; rw [Matrix.mulVec_smul]; simp [smul_eq_mul]; ring
  rw [Pi.smul_apply, smul_eq_mul, hω, hmul, integral_const_mul]
  have hsum : ∑ j : ι, (hW j).itoIntegral
        (fun s _ ↦ if s ≤ T then (c • σ (s : ℝ)) i j else 0) t ω =
      c * ∑ j : ι, (hW j).itoIntegral
        (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hσ_ω j
  rw [hsum]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Negation** of a finite-horizon linear Itô process. -/
theorem IsLinearItoProcessOn.neg [Fintype n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) :
    IsLinearItoProcessOn ℱ W P hW T (fun t ω ↦ -X t ω) (fun ω ↦ -X₀ ω) A
      (fun s ω ↦ -f s ω) (fun s ↦ -σ s) := by
  simpa only [neg_one_smul] using hX.smul hW_cont (-1)

/-- **Linear superposition (addition)** of two finite-horizon linear Itô processes with common
Carathéodory drift `A`. -/
theorem IsLinearItoProcessOn.add [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X₁ X₂ : ℝ≥0 → Ω → (n → ℝ)} {X₀₁ X₀₂ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f₁ f₂ : ℝ≥0 → Ω → (n → ℝ)} {σ₁ σ₂ : ℝ → Matrix n ι ℝ}
    (hX₁ : IsLinearItoProcessOn ℱ W P hW T X₁ X₀₁ A f₁ σ₁)
    (hX₂ : IsLinearItoProcessOn ℱ W P hW T X₂ X₀₂ A f₂ σ₂) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) :
    IsLinearItoProcessOn ℱ W P hW T (fun t ω ↦ X₁ t ω + X₂ t ω) (fun ω ↦ X₀₁ ω + X₀₂ ω) A
      (fun s ω ↦ f₁ s ω + f₂ s ω) (fun s ↦ σ₁ s + σ₂ s) := by
  rcases isLinearItoProcessOn_iff.mp hX₁ with
    ⟨hX₀₁, hX₁_pred, hX₁_cont, hX₁_lp, hf₁_pred, hσ₁_bi, hX₁_eq⟩
  rcases isLinearItoProcessOn_iff.mp hX₂ with
    ⟨hX₀₂, hX₂_pred, hX₂_cont, hX₂_lp, hf₂_pred, hσ₂_bi, hX₂_eq⟩
  have hσ_add : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ≤ T then (σ₁ (s : ℝ) + σ₂ (s : ℝ)) i j else 0) := fun i j ↦ by
    have heq : (fun s (_ : Ω) ↦ if s ≤ T then (σ₁ (s : ℝ) + σ₂ (s : ℝ)) i j else 0) =
        (fun s _ ↦ if s ≤ T then σ₁ (s : ℝ) i j else 0) +
          (fun s _ ↦ if s ≤ T then σ₂ (s : ℝ) i j else 0) := by
      ext s _; dsimp only [Pi.add_apply]; by_cases hs : s ≤ T <;> simp [hs]
    rw [heq]; exact (hσ₁_bi i j).add (hσ₂_bi i j)
  have ha₁_int := ae_integrableOn_of_isPredictableL2ProcessOn
    ((hX₁_pred.mulVec_of_bounded hA_meas hA_bdd).add hf₁_pred)
  have ha₂_int := ae_integrableOn_of_isPredictableL2ProcessOn
    ((hX₂_pred.mulVec_of_bounded hA_meas hA_bdd).add hf₂_pred)
  refine isLinearItoProcessOn_iff.mpr ⟨fun i ↦ ⟨(hX₀₁ i).1.add (hX₀₂ i).1,
      (hX₀₁ i).2.add (hX₀₂ i).2⟩,
    hX₁_pred.add hX₂_pred,
    by filter_upwards [hX₁_cont, hX₂_cont] with ω h1 h2; exact h1.add h2,
    fun t ht i ↦ (hX₁_lp t ht i).add (hX₂_lp t ht i),
    hf₁_pred.add hf₂_pred, hσ_add, fun t ht i ↦ ?_⟩
  have hito_add : ∀ j : ι,
      (hW j).itoIntegral (fun s _ ↦ if s ≤ T then (σ₁ (s : ℝ) + σ₂ (s : ℝ)) i j else 0) t =ᵐ[P]
        fun ω ↦
          (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ₁ (s : ℝ) i j else 0) t ω +
            (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ₂ (s : ℝ) i j else 0) t ω :=
    fun j ↦ by
      have heq : (fun s (_ : Ω) ↦ if s ≤ T then (σ₁ (s : ℝ) + σ₂ (s : ℝ)) i j else 0) =
          (fun s _ ↦ if s ≤ T then σ₁ (s : ℝ) i j else 0) +
            (fun s _ ↦ if s ≤ T then σ₂ (s : ℝ) i j else 0) := by
        ext s _; dsimp only [Pi.add_apply]; by_cases hs : s ≤ T <;> simp [hs]
      rw [heq]
      exact ((hW j).itoIntegral_add_indist (hW_cont j) (hσ₁_bi i j) (hσ₂_bi i j)).ae_eq_eval t
  filter_upwards [hX₁_eq t ht i, hX₂_eq t ht i, ha₁_int, ha₂_int, ae_all_iff.mpr hito_add] with
    ω h1 h2 hi1 hi2 hσ_ω
  have hi1c : IntegrableOn (fun (s : ℝ≥0) ↦ (A (s : ℝ) *ᵥ X₁ s ω + f₁ s ω) i)
      (Set.Ioc 0 t) nnvolume :=
    (integrable_pi_iff.mp (hi1 t ht)) i
  have hi2c : IntegrableOn (fun (s : ℝ≥0) ↦ (A (s : ℝ) *ᵥ X₂ s ω + f₂ s ω) i)
      (Set.Ioc 0 t) nnvolume :=
    (integrable_pi_iff.mp (hi2 t ht)) i
  have hmul : (fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ (X₁ s ω + X₂ s ω) + (f₁ s ω + f₂ s ω)) i) =
      fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ X₁ s ω + f₁ s ω) i + (A (s : ℝ) *ᵥ X₂ s ω + f₂ s ω) i := by
    ext s; rw [Matrix.mulVec_add]; simp [Pi.add_apply]; ring
  rw [Pi.add_apply, h1, h2, hmul, integral_add hi1c hi2c]
  have hsum : ∑ j : ι, (hW j).itoIntegral
        (fun s _ ↦ if s ≤ T then (σ₁ (s : ℝ) + σ₂ (s : ℝ)) i j else 0) t ω =
      (∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ₁ (s : ℝ) i j else 0) t ω) +
        ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ₂ (s : ℝ) i j else 0) t ω := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hσ_ω j
  rw [hsum, Pi.add_apply]; ring

/-- **Difference** of two finite-horizon linear Itô processes with common Carathéodory drift `A`. -/
theorem IsLinearItoProcessOn.sub [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X₁ X₂ : ℝ≥0 → Ω → (n → ℝ)} {X₀₁ X₀₂ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f₁ f₂ : ℝ≥0 → Ω → (n → ℝ)} {σ₁ σ₂ : ℝ → Matrix n ι ℝ}
    (hX₁ : IsLinearItoProcessOn ℱ W P hW T X₁ X₀₁ A f₁ σ₁)
    (hX₂ : IsLinearItoProcessOn ℱ W P hW T X₂ X₀₂ A f₂ σ₂) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) :
    IsLinearItoProcessOn ℱ W P hW T (fun t ω ↦ X₁ t ω - X₂ t ω) (fun ω ↦ X₀₁ ω - X₀₂ ω) A
      (fun s ω ↦ f₁ s ω - f₂ s ω) (fun s ↦ σ₁ s - σ₂ s) := by
  simpa only [sub_eq_add_neg] using hX₁.add hW_cont (hX₂.neg hW_cont) hA_meas hA_bdd

/-- **Closed-loop state-feedback equivalence**: for Borel measurable and essentially bounded
control and feedback matrices `B : ℝ → Matrix n m ℝ` and `K : ℝ → Matrix m n ℝ` on `[0, T]`,
solving the open-loop equation with forcing `B *ᵥ (K *ᵥ X) + g` is equivalent to solving the
closed-loop equation with drift `A + B * K` and forcing `g`. -/
theorem isLinearItoProcessOn_closedLoop_iff [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {K : ℝ → Matrix m n ℝ}
    {g : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ} {KB KK : ℝ}
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    (hB_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hK_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator K))
    (hK_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖K u‖ ≤ KK) :
    IsLinearItoProcessOn ℱ W P hW T X X₀ A
        (fun s ω ↦ B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω) + g s ω) σ ↔
      IsLinearItoProcessOn ℱ W P hW T X X₀ (fun s ↦ A s + B s * K s) g σ := by
  have heq_int : ∀ (s : ℝ≥0) ω (i : n),
      (A (s : ℝ) *ᵥ X s ω + (B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω) + g s ω)) i =
        ((A (s : ℝ) + B (s : ℝ) * K (s : ℝ)) *ᵥ X s ω + g s ω) i := fun s ω i ↦ by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, add_assoc]
  constructor
  · intro hX
    rcases isLinearItoProcessOn_iff.mp hX with
      ⟨hX₀, hX_pred, hX_cont, hX_lp, hfg_pred, hσ_bi, hX_eq⟩
    have hBKX : IsPredictableL2ProcessOn ℱ P T
        (fun (s : ℝ≥0) ω ↦ B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω)) :=
      (hX_pred.mulVec_of_bounded hK_meas hK_bdd).mulVec_of_bounded hB_meas hB_bdd
    have hg_pred : IsPredictableL2ProcessOn ℱ P T g := by
      have heq_g : g = fun (s : ℝ≥0) ω ↦
          (B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω) + g s ω) -
            B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω) := by
        ext s ω i; simp
      rw [heq_g]; exact hfg_pred.sub hBKX
    refine isLinearItoProcessOn_iff.mpr
      ⟨hX₀, hX_pred, hX_cont, hX_lp, hg_pred, hσ_bi, fun t ht i ↦ ?_⟩
    filter_upwards [hX_eq t ht i] with ω hω
    simp_rw [heq_int] at hω
    exact hω
  · intro hX
    rcases isLinearItoProcessOn_iff.mp hX with
      ⟨hX₀, hX_pred, hX_cont, hX_lp, hg_pred, hσ_bi, hX_eq⟩
    have hBKX : IsPredictableL2ProcessOn ℱ P T
        (fun (s : ℝ≥0) ω ↦ B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω)) :=
      (hX_pred.mulVec_of_bounded hK_meas hK_bdd).mulVec_of_bounded hB_meas hB_bdd
    refine isLinearItoProcessOn_iff.mpr
      ⟨hX₀, hX_pred, hX_cont, hX_lp, hBKX.add hg_pred, hσ_bi, fun t ht i ↦ ?_⟩
    filter_upwards [hX_eq t ht i] with ω hω
    simp_rw [heq_int]
    exact hω

/-- **Closed-loop state-feedback form** (`→` direction of `isLinearItoProcessOn_closedLoop_iff`). -/
theorem IsLinearItoProcessOn.closedLoop [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {K : ℝ → Matrix m n ℝ}
    {g : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A
      (fun s ω ↦ B (s : ℝ) *ᵥ (K (s : ℝ) *ᵥ X s ω) + g s ω) σ)
    {KB KK : ℝ}
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    (hB_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hK_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator K))
    (hK_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖K u‖ ≤ KK) :
    IsLinearItoProcessOn ℱ W P hW T X X₀ (fun s ↦ A s + B s * K s) g σ :=
  (isLinearItoProcessOn_closedLoop_iff hB_meas hB_bdd hK_meas hK_bdd).mp hX

end AlgebraAndFeedback

end ProbabilityTheory

end
