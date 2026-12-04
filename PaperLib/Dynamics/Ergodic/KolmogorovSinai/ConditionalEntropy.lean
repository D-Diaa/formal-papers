module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Conditional Shannon Partition Entropy Given a Sub-σ-Algebra

Conditional Shannon entropy `MeasureTheory.condPartitionEntropySigma` (in nats) and
`MeasureTheory.condPartitionEntropySigmaBase2` (in bits) of a finite measurable partition `P` of
`Set.univ` given an arbitrary sub-σ-algebra `m ≤ m₀` on a general measurable space
`(Ω, m₀, μ)` without requiring `StandardBorelSpace`.

## Main declarations

- `MeasureTheory.condPartitionEntropySigma`, `MeasureTheory.condPartitionEntropySigma_def`,
  `MeasureTheory.condPartitionEntropySigmaBase2`,
  `MeasureTheory.condPartitionEntropySigmaBase2_def`.
- `MeasureTheory.condPartitionEntropySigma_nonneg`,
  `MeasureTheory.condPartitionEntropySigmaBase2_nonneg`,
  `MeasureTheory.condPartitionEntropySigma_bot`, `MeasureTheory.condPartitionEntropySigma_top`,
  `MeasureTheory.condPartitionEntropySigma_generateFrom_parts`.
- Core properties (bounds, monotonicity, chain rule, subadditivity, conditional-independence
  equality criteria, and monotone convergence) for general `[MeasurableSpace Ω]`:
  `MeasureTheory.condPartitionEntropySigma_le_partitionEntropy`,
  `MeasureTheory.condPartitionEntropySigma_le_log_card`,
  `MeasureTheory.condPartitionEntropySigmaBase2_le_logb_card`,
  `MeasureTheory.condPartitionEntropySigmaBase2_le_one_of_card_le_two`,
  `MeasureTheory.condPartitionEntropySigma_anti`,
  `MeasureTheory.condPartitionEntropySigma_inf_eq_add`,
  `MeasureTheory.condPartitionEntropySigma_inf_le_add`,
  `MeasureTheory.condPartitionEntropySigma_inf_eq_add_iff`,
  `MeasureTheory.condPartitionEntropySigma_inf_eq_add_iff_condIndep`,
  `MeasureTheory.condPartitionEntropySigma_inf_eq_add_iff_condIndepFun`,
  `MeasureTheory.tendsto_condPartitionEntropySigma_of_monotone`.
- `MeasureTheory.MeasurePreserving.condPartitionEntropySigma_preimage`,
  `MeasureTheory.condPartitionEntropySigma_mono_left_of_le`,
  `MeasureTheory.condPartitionEntropySigma_congr_sigma`.
- `MeasureTheory.condPartitionEntropySigma_le_integral_log_card_of_subset`,
  `MeasureTheory.condPartitionEntropySigma_eq_integral_log_card_iff`,
  `MeasureTheory.condPartitionEntropySigmaBase2_le_integral_logb_card_of_subset`,
  `MeasureTheory.condPartitionEntropySigmaBase2_eq_integral_logb_card_iff`,
  `MeasureTheory.condPartitionEntropySigmaBase2_le_measureReal_of_ae_zero`,
  `MeasureTheory.condPartitionEntropySigmaBase2_eq_half_on_set_iff`,
  `MeasureTheory.condExp_indicator_ae_eq_zero_of_measure_diff_eq_zero`.
- `MeasureTheory.exists_boolProd_condPartitionEntropySigmaBase2_separation`.
-/

public section

open Filter Finset Function
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section Defs

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Conditional Shannon entropy `H_μ(P | m) = ∑ A ∈ P.parts, ∫ ω, -μ[1_A | m] log μ[1_A | m] dμ`
(in natural units) of a finite partition `P` of `Set.univ` given a sub-σ-algebra `m`. -/
@[expose] noncomputable def condPartitionEntropySigma (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) : ℝ :=
  ∑ A ∈ P.parts, ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ

/-- Definitional equality unfolding `MeasureTheory.condPartitionEntropySigma`. -/
lemma condPartitionEntropySigma_def (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) :
    condPartitionEntropySigma μ P m =
      ∑ A ∈ P.parts, ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ := rfl

/-- Base-2 conditional Shannon entropy `H_μ(P | m) / log 2` (in bits) of a finite partition `P`
of `Set.univ` given a sub-σ-algebra `m`. -/
@[expose] noncomputable def condPartitionEntropySigmaBase2 (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) : ℝ :=
  condPartitionEntropySigma μ P m / Real.log 2

/-- Definitional equality unfolding `MeasureTheory.condPartitionEntropySigmaBase2`. -/
lemma condPartitionEntropySigmaBase2_def (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) :
    condPartitionEntropySigmaBase2 μ P m = condPartitionEntropySigma μ P m / Real.log 2 := rfl

end Defs

section Helpers

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

private lemma condExp_indicator_ae_mem_Icc (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (A : Set Ω) :
    ∀ᵐ ω ∂μ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : ∀ᵐ ω ∂μ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hω])
  filter_upwards [h0, h1] with ω hω0 hω1; exact ⟨hω0, hω1⟩

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    rw [h12] at hd; exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

omit m₀ in
private lemma sum_parts_inf {M : Type*} [AddCommMonoid M] (P Q : Finpartition (Set.univ : Set Ω))
    (g : Set Ω → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma indicator_one_integrable [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const (1 : ℝ)).indicator hA

private lemma condExp_inter_ae_le [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] :=
  condExp_mono (indicator_one_integrable (hA.inter hB)) (indicator_one_integrable hA)
    (Eventually.of_forall fun ω ↦
      Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ ↦ zero_le_one) ω)

private lemma condExp_inter_div_ae_mem_Icc [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    ∀ᵐ ω ∂μ, μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω /
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [condExp_indicator_ae_mem_Icc μ m (A ∩ B),
    condExp_inter_ae_le (m := m) hA hB, condExp_indicator_ae_mem_Icc μ m A] with ω hAB hle hA01
  exact ⟨div_nonneg hAB.1 hA01.1, div_le_one_of_le₀ hle hA01.1⟩

private lemma abs_negMulLog_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.negMulLog x| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg hx.1 hx.2)]
  exact (Real.negMulLog_le_one_sub_self hx.1).trans (sub_le_self 1 hx.1)

private lemma integrable_negMulLog_of_ae_mem_Icc [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_sm : AEStronglyMeasurable f μ) (hf01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.negMulLog (f ω)) μ :=
  Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable hf_sm) 1
    (hf01.mono fun _ hω ↦ by rw [Real.norm_eq_abs]; exact abs_negMulLog_le_one_of_mem_Icc hω)

private lemma integrable_negMulLog_condExp_indicator [IsFiniteMeasure μ] (hm : m ≤ m₀) {A : Set Ω} :
    Integrable (fun ω ↦ Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω)) μ :=
  integrable_negMulLog_of_ae_mem_Icc
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable (condExp_indicator_ae_mem_Icc μ m A)

private lemma integrable_mul_negMulLog_of_ae_mem_Icc [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf_sm : AEStronglyMeasurable f μ) (hg_sm : AEStronglyMeasurable g μ)
    (hf01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ f ω * Real.negMulLog (g ω)) μ := by
  refine Integrable.of_bound
    (hf_sm.mul (Real.continuous_negMulLog.comp_aestronglyMeasurable hg_sm)) 1 ?_
  filter_upwards [hf01, hg01] with ω hf hg; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [hf.1], hf.2⟩)
    (abs_negMulLog_le_one_of_mem_Icc hg) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit m₀ in
private lemma exists_mem_parts (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) :
    ∃ A ∈ P.parts, ω ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hωA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ ω)
  exact ⟨A, hA, hωA⟩

omit m₀ in
private lemma sum_indicator_of_mem_parts (P : Finpartition (Set.univ : Set Ω))
    (f : Set Ω → Ω → ℝ) {A : Set Ω} (hA : A ∈ P.parts) {ω : Ω} (hωA : ω ∈ A) :
    ∑ C ∈ P.parts, C.indicator (f C) ω = f A ω :=
  (Finset.sum_eq_single A (fun _ hC hCA ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (P.disjoint hA hC hCA.symm) hωA) _)
    (fun h ↦ absurd hA h)).trans (Set.indicator_of_mem hωA _)

omit m₀ in
private lemma sum_indicator_parts_eq_one (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) :
    ∑ A ∈ P.parts, A.indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
  let ⟨_, hA, hωA⟩ := exists_mem_parts P ω; sum_indicator_of_mem_parts P _ hA hωA

private lemma sum_condExp_indicator_parts_ae_eq_one [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    (fun ω ↦ ∑ A ∈ P.parts, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have hsum : (∑ A ∈ P.parts, A.indicator (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ by simpa only [Finset.sum_apply] using sum_indicator_parts_eq_one P ω
  have hce := condExp_finsetSum (μ := μ) (s := P.parts)
    (fun A hA ↦ indicator_one_integrable (hP A hA)) m
  rw [hsum, condExp_const hm (1 : ℝ)] at hce
  filter_upwards [hce.symm] with ω hω; simpa only [Finset.sum_apply] using hω

private lemma condPartitionEntropySigma_eq_integral_sum [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P : Finpartition (Set.univ : Set Ω)} :
    condPartitionEntropySigma μ P m =
      ∫ ω, ∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ :=
  (condPartitionEntropySigma_def μ P m).trans (integral_finsetSum (μ := μ) _ fun _ _ ↦
    integrable_negMulLog_condExp_indicator hm).symm

omit m₀ in
private lemma negMulLog_sum_eq_sum_negMulLog_of_finpartition (P : Finpartition (Set.univ : Set Ω))
    (f : Set Ω → Ω → ℝ) (ω : Ω) :
    Real.negMulLog (∑ A ∈ P.parts, A.indicator (f A) ω) =
      ∑ A ∈ P.parts, A.indicator (fun x ↦ Real.negMulLog (f A x)) ω := by
  obtain ⟨A, hA, hωA⟩ := exists_mem_parts P ω
  rw [sum_indicator_of_mem_parts P f hA hωA,
    sum_indicator_of_mem_parts P (fun C x ↦ Real.negMulLog (f C x)) hA hωA]

private lemma condExp_indicator_generateFrom_finpartition [IsFiniteMeasure μ]
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    μ[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] =ᵐ[μ]
      fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω := by
  have hmQ : MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) ≤ m₀ :=
    MeasurableSpace.generateFrom_le hQ
  let g : Ω → ℝ := fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] g :=
    (Finset.measurable_sum (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) Q.parts
      fun _ hB ↦ Measurable.indicator (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)))
        measurable_const (MeasurableSpace.measurableSet_generateFrom hB)).stronglyMeasurable
  have hg_int : Integrable g μ :=
    integrable_finsetSum Q.parts fun B hB ↦ (integrable_const _).indicator (hQ B hB)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmQ (indicator_one_integrable hA)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  classical
  have hparts_s : s = ⋃ B ∈ Q.parts.filter (· ⊆ s), B := by
    rw [← Finpartition.comap_indexedPartition_index_top] at hs
    obtain ⟨U, -, rfl⟩ := hs; ext x; simp only [Set.mem_preimage, Set.mem_iUnion, mem_filter]
    exact ⟨fun hx ↦ ⟨Q.indexedPartition.index x, ⟨(Q.indexedPartition.index x).2, fun y hy ↦ by
      simpa [Q.indexedPartition.mem_iff_index_eq.mp hy] using hx⟩,
      Q.indexedPartition.mem_iff_index_eq.mpr rfl⟩, fun ⟨B, ⟨_, hBs⟩, hxB⟩ ↦ hBs hxB⟩
  have hdisj : (Q.parts.filter (· ⊆ s) : Set (Set Ω)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ Q.disjoint (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne
  rw [hparts_s, integral_biUnion_finset _ (fun B hB ↦ hQ B (mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset _ (fun B hB ↦ hQ B (mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ (indicator_one_integrable hA).integrableOn)]
  refine sum_congr rfl fun B hB ↦ ?_
  have hBm := (mem_filter.mp hB).1
  rw [setIntegral_congr_fun (hQ B hBm) (fun _ hω ↦ sum_indicator_of_mem_parts Q _ hBm hω),
    setIntegral_const, smul_eq_mul, setIntegral_indicator hA, setIntegral_const, smul_eq_mul,
    mul_one, Set.inter_comm]
  by_cases hB0 : μ.real B = 0
  · rw [hB0, le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hB0) measureReal_nonneg,
      zero_mul]
  · exact mul_div_cancel₀ _ hB0

private lemma integral_negMulLog_condExp_le_of_le [IsFiniteMeasure μ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (A : Set Ω) :
    ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₂] ω) ∂μ ≤
      ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω) ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  let f := A.indicator (fun _ ↦ (1 : ℝ)); let g := μ[f | m₂]
  have hj := Real.concaveOn_negMulLog.condExp_map_le hm₁
    Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
    ((condExp_indicator_ae_mem_Icc μ m₂ A).mono fun _ h ↦ h.1) isClosed_Ici
    integrable_condExp (integrable_negMulLog_condExp_indicator hm₂)
  have hle : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ] fun ω ↦ Real.negMulLog (μ[f | m₁] ω) := by
    filter_upwards [hj, condExp_condExp_of_le (μ := μ) (f := f) hm₁₂ hm₂] with ω h1 h2
    exact h1.trans_eq (congrArg Real.negMulLog h2)
  change ∫ ω, (Real.negMulLog ∘ g) ω ∂μ ≤ _
  rw [← integral_condExp (μ := μ) (f := Real.negMulLog ∘ g) hm₁]
  exact integral_mono_ae integrable_condExp (integrable_negMulLog_condExp_indicator hm₁) hle

end Helpers

section BasicFacts

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Conditional Shannon partition entropy is unconditionally nonnegative. -/
theorem condPartitionEntropySigma_nonneg (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) :
    0 ≤ condPartitionEntropySigma μ P m :=
  (condPartitionEntropySigma_def μ P m).symm ▸ sum_nonneg fun A _ ↦ integral_nonneg_of_ae
    ((condExp_indicator_ae_mem_Icc μ m A).mono fun _ hω ↦ Real.negMulLog_nonneg hω.1 hω.2)

/-- Base-2 conditional Shannon partition entropy is unconditionally nonnegative. -/
theorem condPartitionEntropySigmaBase2_nonneg (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (m : MeasurableSpace Ω) :
    0 ≤ condPartitionEntropySigmaBase2 μ P m :=
  div_nonneg (condPartitionEntropySigma_nonneg μ P m) (Real.log_pos one_lt_two).le

end BasicFacts

section Bridges

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {P Q : Finpartition (Set.univ : Set Ω)}

/-- Conditioning on the trivial σ-algebra `⊥` recovers unconditional Shannon partition entropy on
any probability space. -/
theorem condPartitionEntropySigma_bot [IsProbabilityMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigma μ P ⊥ = partitionEntropy μ P := by
  rw [condPartitionEntropySigma_def, partitionEntropy_def]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [condExp_bot, integral_indicator (hP A hA), setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul]

/-- Conditioning a measurable partition on the ambient σ-algebra `m₀` yields zero conditional
Shannon entropy. -/
theorem condPartitionEntropySigma_top (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigma μ P m₀ = 0 := by
  classical
  rw [condPartitionEntropySigma_def]; refine sum_eq_zero fun A hA ↦ ?_
  by_cases hσ : SigmaFinite (μ.trim le_rfl)
  · by_cases hInt : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ
    · rw [condExp_of_stronglyMeasurable le_rfl
        (stronglyMeasurable_const.indicator (hP A hA)) hInt]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ A <;> simp [hω])
    · rw [condExp_of_not_integrable hInt]; simp
  · rw [condExp_of_not_sigmaFinite le_rfl hσ]; simp

/-- Conditioning on the σ-algebra generated by the parts of a finite measurable partition `Q`
recovers `MeasureTheory.condPartitionEntropy μ P Q`. -/
theorem condPartitionEntropySigma_generateFrom_parts [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condPartitionEntropySigma μ P (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) =
      condPartitionEntropy μ P Q := by
  have hint_P (A : Set Ω) (hA : A ∈ P.parts) :
      ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] ω) ∂μ =
      ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    have hneg : (fun ω ↦ Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] ω)) =ᵐ[μ]
        fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ Real.negMulLog (μ.real (A ∩ B) / μ.real B)) ω :=
      (condExp_indicator_generateFrom_finpartition (μ := μ) hQ (hP A hA)).mono fun ω hω ↦ by
        dsimp only; rw [hω, negMulLog_sum_eq_sum_negMulLog_of_finpartition Q]
    rw [integral_congr_ae hneg, integral_finsetSum (μ := μ) _ fun B hB ↦
      (integrable_const _).indicator (hQ B hB)]
    exact sum_congr rfl fun B hB ↦ by
      rw [integral_indicator (hQ B hB), setIntegral_const, smul_eq_mul]
  rw [condPartitionEntropySigma_def, sum_congr rfl hint_P, condPartitionEntropy_def,
    partitionEntropy_def, partitionEntropy_def, sum_parts_inf P Q _ (by simp), sum_comm]
  have hsumP (B : Set Ω) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
    conv_rhs => rw [← show (⋃ A ∈ P.parts, A ∩ B) = B from Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := exists_mem_parts P x; Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩]
    exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun A hA ↦ (hP A hA).inter (hQ B hB))).symm
  have hterm (B : Set Ω) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · rw [sum_eq_zero fun A _ ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
        Set.inter_subset_right).trans_eq hB0) measureReal_nonneg, Real.negMulLog_zero],
        hB0, Real.negMulLog_zero, zero_add, sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set Ω) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        rw [← Real.negMulLog_mul, mul_div_cancel₀ _ hB0]
      rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div, hsumP B hB, div_self hB0,
        one_mul]
  conv_rhs => rw [sum_comm, sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left]

end Bridges

section Properties

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {P Q : Finpartition (Set.univ : Set Ω)}

/-- **Conditioning monotonicity**: enlarging the conditioning σ-algebra does not increase
conditional Shannon partition entropy (`m₁ ≤ m₂ ≤ m₀ → H_μ(P | m₂) ≤ H_μ(P | m₁)`). -/
theorem condPartitionEntropySigma_anti [IsFiniteMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    condPartitionEntropySigma μ P m₂ ≤ condPartitionEntropySigma μ P m₁ := by
  rw [condPartitionEntropySigma_def, condPartitionEntropySigma_def]
  exact sum_le_sum fun A _ ↦ integral_negMulLog_condExp_le_of_le hm₁₂ hm₂ A

/-- Conditioning does not increase entropy: `H_μ(P | m) ≤ H_μ(P)`. -/
theorem condPartitionEntropySigma_le_partitionEntropy [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigma μ P m ≤ partitionEntropy μ P :=
  (condPartitionEntropySigma_anti bot_le hm).trans_eq (condPartitionEntropySigma_bot hP)

/-- Logarithmic cardinality bound: `H_μ(P | m) ≤ log |P|`. -/
theorem condPartitionEntropySigma_le_log_card [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigma μ P m ≤ Real.log P.parts.card :=
  (condPartitionEntropySigma_le_partitionEntropy hm hP).trans (partitionEntropy_le_log_card hP)

/-- Base-2 logarithmic cardinality bound: `H_{μ,2}(P | m) ≤ log₂ |P|`. -/
theorem condPartitionEntropySigmaBase2_le_logb_card [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigmaBase2 μ P m ≤ Real.logb 2 P.parts.card := by
  rw [condPartitionEntropySigmaBase2_def, Real.logb]
  exact div_le_div_of_nonneg_right (condPartitionEntropySigma_le_log_card hm hP)
    (Real.log_pos one_lt_two).le

/-- Binary partition upper bound in bits: if `|P| ≤ 2`, then `H_{μ,2}(P | m) ≤ 1`. -/
theorem condPartitionEntropySigmaBase2_le_one_of_card_le_two [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hcard : P.parts.card ≤ 2) :
    condPartitionEntropySigmaBase2 μ P m ≤ 1 := by
  have huniv : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hpos : (0 : ℝ) < P.parts.card := Nat.cast_pos.mpr (P.parts_nonempty huniv).card_pos
  exact (condPartitionEntropySigmaBase2_le_logb_card hm hP).trans
    ((Real.logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hcard)).trans_eq
      (Real.logb_self_eq_one one_lt_two))

omit m₀ in
private lemma measurableSet_sup_inter_part_exists (P : Finpartition (Set.univ : Set Ω))
    (m : MeasurableSpace Ω) {A S : Set Ω} (hA : A ∈ P.parts)
    (hS : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] S) :
    ∃ E : Set Ω, MeasurableSet[m] E ∧ S ∩ A = E ∩ A := by
  have hle : MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m ≤
      ({ MeasurableSet' := fun T ↦ ∃ E : Set Ω, MeasurableSet[m] E ∧ T ∩ A = E ∩ A
         measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, by simp⟩
         measurableSet_compl := fun _ ⟨E, hE, hTE⟩ ↦ ⟨Eᶜ, hE.compl, by
           ext ω; have hmem := Set.ext_iff.mp hTE ω
           simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hmem ⊢; tauto⟩
         measurableSet_iUnion := fun _ hf ↦ by
           choose E hEm hEf using hf
           refine ⟨⋃ n, E n, @MeasurableSet.iUnion Ω ℕ m _ E hEm, ?_⟩
           simp_rw [Set.iUnion_inter, hEf] } : MeasurableSpace Ω) := by
    refine sup_le (MeasurableSpace.generateFrom_le fun B hB ↦ ?_) (fun T hT ↦ ⟨T, hT, rfl⟩)
    by_cases hBA : B = A
    · exact ⟨Set.univ, @MeasurableSet.univ Ω m, by subst hBA; simp⟩
    · have hdisj : Disjoint B A := P.disjoint hB hA hBA
      exact ⟨∅, @MeasurableSet.empty Ω m, by rw [Set.empty_inter, hdisj.inter_eq]⟩
  exact hle S hS

private lemma condExp_indicator_inter_sup_ae_eq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {B : Set Ω} (hB : MeasurableSet[m₀] B) :
    μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] =ᵐ[μ]
      fun ω ↦ ∑ A ∈ P.parts,
        A.indicator (fun ω ↦ μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω /
          μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ω := by
  have hmPm : MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m ≤ m₀ :=
    sup_le (MeasurableSpace.generateFrom_le hP) hm
  let q : Set Ω → Ω → ℝ := fun A ω ↦
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω / μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω
  let g : Ω → ℝ := fun ω ↦ ∑ A ∈ P.parts, A.indicator (q A) ω
  have hq_meas (A : Set Ω) : Measurable[m] (q A) :=
    stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable
  have hq_int (A : Set Ω) (hA : A ∈ P.parts) : Integrable (q A) μ := by
    refine Integrable.of_bound ((hq_meas A).mono hm le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [condExp_inter_div_ae_mem_Icc (m := m) (hP A hA) hB] with ω hω
    dsimp only [q]; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] g :=
    (Finset.measurable_sum (m := MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m)
      P.parts fun A hA ↦ Measurable.indicator
        (m := MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m)
        ((hq_meas A).mono le_sup_right le_rfl)
        ((le_sup_left : MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ≤ _)
          A (MeasurableSpace.measurableSet_generateFrom hA))).stronglyMeasurable
  have hg_int : Integrable g μ :=
    integrable_finsetSum P.parts fun A hA ↦ (hq_int A hA).indicator (hP A hA)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmPm (indicator_one_integrable hB)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  have hS_split (f : Ω → ℝ) (hf : Integrable f μ) :
      ∫ ω in S, f ω ∂μ = ∑ A ∈ P.parts, ∫ ω in S ∩ A, f ω ∂μ := by
    conv_lhs => rw [show S = ⋃ A ∈ P.parts, S ∩ A by
      ext ω; exact ⟨fun hω ↦ let ⟨A, hA, hωA⟩ := exists_mem_parts P ω
        Set.mem_iUnion₂.mpr ⟨A, hA, hω, hωA⟩, fun h ↦ by
        obtain ⟨_, _, hω, _⟩ := Set.mem_iUnion₂.mp h; exact hω⟩]
    exact integral_biUnion_finset P.parts (fun A hA ↦ (hmPm S hS).inter (hP A hA))
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_right
        Set.inter_subset_right) (fun _ _ ↦ hf.integrableOn)
  rw [hS_split g hg_int, hS_split (B.indicator (fun _ ↦ (1 : ℝ))) (indicator_one_integrable hB)]
  refine sum_congr rfl fun A hA ↦ ?_
  obtain ⟨E, hEm, hSEA⟩ := measurableSet_sup_inter_part_exists P m hA hS
  have hEm₀ : MeasurableSet[m₀] E := hm E hEm; rw [hSEA]
  have hmul_eq : (A.indicator (fun _ ↦ (1 : ℝ)) * E.indicator (q A)) = (A ∩ E).indicator (q A) :=
    funext fun ω ↦ by by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ E <;> simp [h1, h2]
  have hpull : μ[A.indicator (fun _ ↦ (1 : ℝ)) * E.indicator (q A) | m] =ᵐ[μ]
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] * E.indicator (q A) :=
    condExp_mul_of_aestronglyMeasurable_right
      ((hq_meas A).indicator hEm).stronglyMeasurable.aestronglyMeasurable
      (hmul_eq ▸ (hq_int A hA).indicator ((hP A hA).inter hEm₀))
      (indicator_one_integrable (hP A hA))
  have hrhs_eq : (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] * E.indicator (q A)) =ᵐ[μ]
      E.indicator (μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m]) := by
    filter_upwards [condExp_indicator_ae_mem_Icc μ m (A ∩ B),
      condExp_inter_ae_le (m := m) (hP A hA) hB] with ω hω0 hωle
    rw [Pi.mul_apply]; by_cases hωE : ω ∈ E
    · simp only [Set.indicator_of_mem hωE, q]
      by_cases hA0 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0
      · rw [hA0, le_antisymm (hωle.trans_eq hA0) hω0.1, zero_mul]
      · exact mul_div_cancel₀ _ hA0
    · simp [hωE]
  rw [setIntegral_congr_fun (hEm₀.inter (hP A hA))
      (fun _ hω ↦ sum_indicator_of_mem_parts P q hA hω.2),
    ← integral_indicator (hEm₀.inter (hP A hA)), Set.inter_comm E A, ← hmul_eq,
    ← integral_condExp (μ := μ) hm, integral_congr_ae (hpull.trans hrhs_eq),
    integral_indicator hEm₀, setIntegral_condExp hm (indicator_one_integrable ((hP A hA).inter hB))
      hEm, setIntegral_indicator ((hP A hA).inter hB), setIntegral_indicator hB,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Measure.real, Measure.real,
    show E ∩ (A ∩ B) = A ∩ E ∩ B by ext ω; simp only [Set.mem_inter_iff]; tauto]

/-- **Chain rule**: `H_μ(P ⊓ Q | m) = H_μ(P | m) + H_μ(Q | σ(P) ⊔ m)`. -/
theorem condPartitionEntropySigma_inf_eq_add [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condPartitionEntropySigma μ (P ⊓ Q) m = condPartitionEntropySigma μ P m +
      condPartitionEntropySigma μ Q (MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m) := by
  let q : Set Ω → Set Ω → Ω → ℝ := fun A B ω ↦
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω / μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω
  have hq_aesm (A B : Set Ω) : AEStronglyMeasurable (q A B) μ :=
    ((stronglyMeasurable_condExp.mono hm).measurable.div
      (stronglyMeasurable_condExp.mono hm).measurable).aestronglyMeasurable
  have hQ_term (B : Set Ω) (hB : B ∈ Q.parts) :
      ∫ ω, Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] ω) ∂μ =
      ∑ A ∈ P.parts, ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
        Real.negMulLog (q A B ω) ∂μ := by
    have hneg : (fun ω ↦ Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] ω)) =ᵐ[μ]
        fun ω ↦ ∑ A ∈ P.parts, A.indicator (fun x ↦ Real.negMulLog (q A B x)) ω :=
      (condExp_indicator_inter_sup_ae_eq (μ := μ) hm hP (hQ B hB)).mono fun ω hω ↦ by
        dsimp only; rw [hω, negMulLog_sum_eq_sum_negMulLog_of_finpartition P]
    have hterm_int (A : Set Ω) (hA : A ∈ P.parts) := (integrable_negMulLog_of_ae_mem_Icc
      (hq_aesm A B) (condExp_inter_div_ae_mem_Icc (hP A hA) (hQ B hB))).indicator (hP A hA)
    rw [integral_congr_ae hneg, integral_finsetSum (μ := μ) _ hterm_int]
    refine sum_congr rfl fun A hA ↦ ?_
    have hmul_ind : A.indicator (fun x ↦ Real.negMulLog (q A B x)) =
        A.indicator (fun _ ↦ (1 : ℝ)) * fun x ↦ Real.negMulLog (q A B x) :=
      funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
    rw [hmul_ind, ← integral_condExp (μ := μ) hm]
    exact integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right
      (Real.continuous_negMulLog.measurable.comp (stronglyMeasurable_condExp.measurable.div
        stronglyMeasurable_condExp.measurable)).stronglyMeasurable.aestronglyMeasurable
      (hmul_ind ▸ hterm_int A hA) (indicator_one_integrable (hP A hA)))
  have hPQ_term (A : Set Ω) (hA : A ∈ P.parts) :
      ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ +
        ∑ B ∈ Q.parts, ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
          Real.negMulLog (q A B ω) ∂μ =
      ∑ B ∈ Q.parts, ∫ ω, Real.negMulLog (μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ := by
    have hsum_ind : ∑ B ∈ Q.parts, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
        A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [Finset.sum_apply]; by_cases hωA : ω ∈ A
      · have hB_ind : (∑ B ∈ Q.parts, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) ω) =
            ∑ B ∈ Q.parts, B.indicator (fun _ ↦ (1 : ℝ)) ω :=
          sum_congr rfl fun B _ ↦ by by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
        rw [Set.indicator_of_mem hωA, hB_ind, sum_indicator_parts_eq_one Q ω]
      · simp [hωA]
    have hsum_ce : (fun ω ↦ ∑ B ∈ Q.parts, μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω) =ᵐ[μ]
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] := by
      have hce := condExp_finsetSum (μ := μ) (s := Q.parts)
        (fun B hB ↦ indicator_one_integrable ((hP A hA).inter (hQ B hB))) m
      rw [hsum_ind] at hce; filter_upwards [hce.symm] with ω hω
      simpa only [Finset.sum_apply] using hω
    have hint1 (B : Set Ω) (hB : B ∈ Q.parts) := integrable_mul_negMulLog_of_ae_mem_Icc (μ := μ)
      (hq_aesm A B) (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      (condExp_inter_div_ae_mem_Icc (hP A hA) (hQ B hB)) (condExp_indicator_ae_mem_Icc μ m A)
    have hint2 (B : Set Ω) (hB : B ∈ Q.parts) := integrable_mul_negMulLog_of_ae_mem_Icc (μ := μ)
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable (hq_aesm A B)
      (condExp_indicator_ae_mem_Icc μ m A) (condExp_inter_div_ae_mem_Icc (hP A hA) (hQ B hB))
    have hsplit : ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ =
        ∑ B ∈ Q.parts, ∫ ω, q A B ω * Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω)
          ∂μ := by
      rw [← integral_finsetSum (μ := μ) _ hint1]
      refine integral_congr_ae (hsum_ce.mono fun ω hsum ↦ ?_); dsimp only [q]
      by_cases hA0 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0
      · simp [hA0]
      · rw [← sum_mul, ← sum_div]; exact (by rw [show ∑ i ∈ Q.parts,
          μ[(A ∩ i).indicator (fun _ ↦ (1 : ℝ)) | m] ω = μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω
          from hsum, div_self hA0, one_mul])
    rw [hsplit, ← sum_add_distrib]; refine sum_congr rfl fun B hB ↦ ?_
    rw [← integral_add (hint1 B hB) (hint2 B hB)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_indicator_ae_mem_Icc μ m (A ∩ B),
      condExp_inter_ae_le (m := m) (hP A hA) (hQ B hB)] with ω hω0 hωle
    by_cases hA0 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0
    · simp [q, hA0, le_antisymm (hωle.trans_eq hA0) hω0.1]
    · conv_rhs => rw [show μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω * q A B ω from (mul_div_cancel₀ _ hA0).symm]
      exact (Real.negMulLog_mul _ _).symm
  rw [condPartitionEntropySigma_def, sum_parts_inf P Q _ (by simp), condPartitionEntropySigma_def,
    condPartitionEntropySigma_def, sum_congr rfl hQ_term]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]; exact (sum_congr rfl hPQ_term).symm

/-- **Conditional subadditivity**: `H_μ(P ⊓ Q | m) ≤ H_μ(P | m) + H_μ(Q | m)`. -/
theorem condPartitionEntropySigma_inf_le_add [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condPartitionEntropySigma μ (P ⊓ Q) m ≤
      condPartitionEntropySigma μ P m + condPartitionEntropySigma μ Q m := by
  rw [condPartitionEntropySigma_inf_eq_add hm hP hQ]
  have hle : condPartitionEntropySigma μ Q
      (MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m) ≤
      condPartitionEntropySigma μ Q m :=
    condPartitionEntropySigma_anti le_sup_right (sup_le (MeasurableSpace.generateFrom_le hP) hm)
  linarith

private lemma negMulLog_bregman_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.negMulLog y + (-Real.log y - 1) * (x - y) - Real.negMulLog x =
      y * ((1 - x / y) - Real.negMulLog (x / y)) := by
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_div hx.ne' hy.ne']
  field_simp [hy.ne']; ring

private lemma negMulLog_bregman_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ Real.negMulLog y + (-Real.log y - 1) * (x - y) - Real.negMulLog x := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [Real.negMulLog, Real.log_zero, mul_zero, neg_zero, sub_zero, zero_sub]
    nlinarith [hy]
  · rw [negMulLog_bregman_eq (lt_of_le_of_ne hx (Ne.symm hx0)) hy]
    exact mul_nonneg hy.le (sub_nonneg.mpr (Real.negMulLog_le_one_sub_self (div_nonneg hx hy.le)))

private lemma negMulLog_bregman_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog y + (-Real.log y - 1) * (x - y) - Real.negMulLog x = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩; by_contra hxy
  have hlt : Real.negMulLog (x / y) < 1 - x / y :=
    Real.negMulLog_lt_one_sub_self (div_nonneg hx hy.le) fun hdiv ↦
      hxy (by rw [← mul_one y, ← hdiv, mul_div_cancel₀ _ hy.ne'])
  have hpos : 0 < Real.negMulLog y + (-Real.log y - 1) * (x - y) - Real.negMulLog x := by
    by_cases hx0 : x = 0
    · subst hx0; simp only [Real.negMulLog, Real.log_zero, mul_zero, neg_zero, sub_zero, zero_sub]
      linarith [show -y * Real.log y + (-Real.log y - 1) * (-y) = y by ring]
    · rw [negMulLog_bregman_eq (lt_of_le_of_ne hx (Ne.symm hx0)) hy]
      exact mul_pos hy (sub_pos.mpr hlt)
  linarith

private lemma ae_eq_condExp_of_integral_negMulLog_eq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf_int : Integrable f μ) (hf01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∫ ω, Real.negMulLog (μ[f | m] ω) ∂μ ≤ ∫ ω, Real.negMulLog (f ω) ∂μ) :
    f =ᵐ[μ] μ[f | m] := by
  have hy_mem : ∀ᵐ ω ∂μ, μ[f | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : μ[f | m] ≤ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | m] :=
      condExp_mono hf_int (integrable_const (1 : ℝ)) (hf01.mono fun _ h ↦ h.2)
    rw [condExp_const hm (1 : ℝ)] at h1
    filter_upwards [condExp_nonneg (hf01.mono fun _ h ↦ h.1), h1] with ω h0 h1; exact ⟨h0, h1⟩
  have hnf_int : Integrable (Real.negMulLog ∘ f) μ :=
    integrable_negMulLog_of_ae_mem_Icc hf_int.aestronglyMeasurable hf01
  have hny_int : Integrable (Real.negMulLog ∘ μ[f | m]) μ :=
    integrable_negMulLog_of_ae_mem_Icc (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      hy_mem
  have hj := Real.concaveOn_negMulLog.condExp_map_le hm
    Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
    (hf01.mono fun _ h ↦ h.1) isClosed_Ici hf_int hnf_int
  have hce_nml : μ[Real.negMulLog ∘ f | m] =ᵐ[μ] Real.negMulLog ∘ μ[f | m] := by
    have hce_int : Integrable (μ[Real.negMulLog ∘ f | m]) μ := integrable_condExp
    have hle_int := integral_mono_ae hce_int hny_int hj
    rw [integral_condExp (μ := μ) (f := Real.negMulLog ∘ f) hm] at hle_int
    refine ((integral_eq_zero_iff_of_nonneg_ae (hj.mono fun _ h ↦ sub_nonneg.mpr h)
      (hny_int.sub hce_int)).mp ?_).mono fun _ hω ↦ (sub_eq_zero.mp hω).symm
    rw [integral_sub hny_int hce_int, integral_condExp (μ := μ) (f := Real.negMulLog ∘ f) hm]
    dsimp only [Function.comp_def] at hle_int ⊢; linarith
  have hzero_set : ∀ᵐ ω ∂μ, μ[f | m] ω ≤ 0 → f ω = μ[f | m] ω := by
    let S₀ : Set Ω := {ω | μ[f | m] ω ≤ 0}
    have hS₀_m : MeasurableSet[m] S₀ :=
      (stronglyMeasurable_condExp (m := m) (f := f)).measurable measurableSet_Iic
    have hint_zero : ∫ ω in S₀, f ω ∂μ = 0 := le_antisymm
      (by rw [← setIntegral_condExp hm hf_int hS₀_m]
          exact setIntegral_nonpos (hm S₀ hS₀_m) fun _ h ↦ h)
      (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (hf01.mono fun _ h ↦ h.1)))
    filter_upwards [ae_imp_of_ae_restrict ((integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hf01.mono fun _ h ↦ h.1)) hf_int.integrableOn).mp hint_zero), hy_mem]
      with ω hωf hωy hle0; rw [hωf hle0, Pi.zero_apply, le_antisymm hle0 hωy.1]
  have hpos_band : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (1 / ((n : ℝ) + 1) ≤ μ[f | m] ω ∧ μ[f | m] ω ≤ 1) → f ω = μ[f | m] ω := by
    intro n; let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
    let S : Set Ω := {ω | ε ≤ μ[f | m] ω ∧ μ[f | m] ω ≤ 1}
    have hS_m : MeasurableSet[m] S :=
      ((stronglyMeasurable_condExp (m := m) (f := f)).measurable measurableSet_Ici).inter
        ((stronglyMeasurable_condExp (m := m) (f := f)).measurable measurableSet_Iic)
    have hS_m₀ : MeasurableSet[m₀] S := hm S hS_m
    let w : Ω → ℝ := S.indicator fun ω ↦ -Real.log (μ[f | m] ω) - 1
    have hw_sm : StronglyMeasurable[m] w :=
      ((stronglyMeasurable_condExp.measurable.log.neg.sub measurable_const).indicator
        hS_m).stronglyMeasurable
    have hwf_int : Integrable (w * (f - μ[f | m])) μ := Integrable.bdd_mul
      (hf_int.sub integrable_condExp) (hw_sm.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        classical
        rw [Real.norm_eq_abs]; by_cases hω : ω ∈ S
        · simp only [w, Set.indicator_of_mem hω]
          have h_abs : |Real.log (μ[f | m] ω)| ≤ |Real.log ε| := by
            rw [abs_of_nonpos (Real.log_nonpos (hε.trans_le hω.1).le hω.2), abs_of_nonpos
              (Real.log_nonpos hε.le (div_le_one_of_le₀ (by linarith) (by positivity)))]
            linarith [Real.log_le_log hε hω.1]
          calc |-Real.log (μ[f | m] ω) - 1| ≤ |-Real.log (μ[f | m] ω)| + |1| := abs_sub _ _
            _ ≤ |Real.log ε| + 1 := by rw [abs_neg, abs_one]; linarith
        · simp only [w, Set.indicator_of_notMem hω, abs_zero]; positivity)
    have hw_eq_ind : S.indicator (fun ω ↦ (-Real.log (μ[f | m] ω) - 1) * (f ω - μ[f | m] ω)) =
        w * (f - μ[f | m]) := funext fun ω ↦ by
      classical
      rw [Pi.mul_apply]; by_cases hω : ω ∈ S <;> simp [w, hω]
    have hw_on : IntegrableOn (fun ω ↦ (-Real.log (μ[f | m] ω) - 1) * (f ω - μ[f | m] ω)) S μ :=
      (integrable_indicator_iff hS_m₀).mp (hw_eq_ind ▸ hwf_int)
    have hw_on_zero : ∫ ω in S, (-Real.log (μ[f | m] ω) - 1) * (f ω - μ[f | m] ω) ∂μ = 0 := by
      rw [← integral_indicator hS_m₀, hw_eq_ind, ← integral_condExp (μ := μ) hm]
      have hself : μ[μ[f | m] | m] = μ[f | m] :=
        condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hw_sm.aestronglyMeasurable hwf_int
        (hf_int.sub integrable_condExp),
        condExp_sub hf_int (integrable_condExp (μ := μ) (m := m) (f := f)) m] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.sub_apply, hself, sub_self, mul_zero, Pi.zero_apply]
    have hnml_eq :
        ∫ ω in S, Real.negMulLog (μ[f | m] ω) ∂μ = ∫ ω in S, Real.negMulLog (f ω) ∂μ := by
      change ∫ ω in S, (Real.negMulLog ∘ μ[f | m]) ω ∂μ = ∫ ω in S, (Real.negMulLog ∘ f) ω ∂μ
      rw [← setIntegral_condExp hm hnf_int hS_m]
      exact setIntegral_congr_ae hS_m₀ (hce_nml.mono fun ω hω _ ↦ hω.symm)
    let Δ : Ω → ℝ := fun ω ↦ Real.negMulLog (μ[f | m] ω) +
      (-Real.log (μ[f | m] ω) - 1) * (f ω - μ[f | m] ω) - Real.negMulLog (f ω)
    have hΔ_int_zero : ∫ ω in S, Δ ω ∂μ = 0 := by
      have hsub := integral_sub (hny_int.integrableOn.add hw_on) hnf_int.integrableOn
      have hadd := integral_add hny_int.integrableOn hw_on
      dsimp only [Δ, Function.comp_def, Pi.add_apply] at hsub hadd ⊢; linarith
    have hΔ_ae := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem hS_m₀, ae_restrict_of_ae hf01] with ω hωS hωf
          exact negMulLog_bregman_nonneg hωf.1 (hε.trans_le hωS.1))
      ((hny_int.integrableOn.add hw_on).sub hnf_int.integrableOn)).mp hΔ_int_zero
    filter_upwards [ae_imp_of_ae_restrict hΔ_ae, hf01] with ω hωΔ hωf hωS
    exact (negMulLog_bregman_eq_zero_iff hωf.1 (hε.trans_le hωS.1)).mp (hωΔ hωS)
  filter_upwards [hzero_set, ae_all_iff.mpr hpos_band, hy_mem] with ω h0 hpos hωy
  rcases le_or_gt (μ[f | m] ω) 0 with hle | hlt
  · exact h0 hle
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt; exact hpos n ⟨hn.le, hωy.2⟩

private lemma sum_sum_condExp_mul_negMulLog [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
        ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
          Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ =
      condPartitionEntropySigma μ P m := by
  rw [condPartitionEntropySigma_def]; refine sum_congr rfl fun A _ ↦ ?_
  rw [← integral_finsetSum (μ := μ) _ fun B _ ↦ integrable_mul_negMulLog_of_ae_mem_Icc
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
    (condExp_indicator_ae_mem_Icc μ m B) (condExp_indicator_ae_mem_Icc μ m A)]
  refine integral_congr_ae ((sum_condExp_indicator_parts_ae_eq_one hm hQ).mono fun ω hsum ↦ ?_)
  simp_rw [← sum_mul, hsum, one_mul]

/-- **Equality characterization of conditional subadditivity**:
`H_μ(P ⊓ Q | m) = H_μ(P | m) + H_μ(Q | m)` if and only if `P` and `Q` are conditionally
independent given `m` at the level of partition indicators. -/
theorem condPartitionEntropySigma_inf_eq_add_iff [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condPartitionEntropySigma μ (P ⊓ Q) m =
        condPartitionEntropySigma μ P m + condPartitionEntropySigma μ Q m ↔
      ∀ A ∈ P.parts, ∀ B ∈ Q.parts,
        μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
          μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] * μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] := by
  constructor
  · intro heq A hA B hB
    have hchain := condPartitionEntropySigma_inf_eq_add (μ := μ) hm hP hQ
    have hQ_eq : condPartitionEntropySigma μ Q
        (MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m) =
        condPartitionEntropySigma μ Q m := by linarith
    have hmPm : MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m ≤ m₀ :=
      sup_le (MeasurableSpace.generateFrom_le hP) hm
    have hB_eq : ∫ ω, Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] ω) ∂μ =
        ∫ ω, Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ := by
      have hsum_zero : ∑ C ∈ Q.parts,
          (∫ ω, Real.negMulLog (μ[C.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ -
            ∫ ω, Real.negMulLog (μ[C.indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] ω) ∂μ) = 0 := by
        rw [sum_sub_distrib, ← condPartitionEntropySigma_def, ← condPartitionEntropySigma_def,
          hQ_eq, sub_self]
      linarith [(sum_eq_zero_iff_of_nonneg fun C _ ↦ sub_nonneg.mpr
        (integral_negMulLog_condExp_le_of_le le_sup_right hmPm C)).mp hsum_zero B hB]
    have hce_eq : μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] =ᵐ[μ]
        μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] := by
      have htower := condExp_condExp_of_le (μ := μ) (f := B.indicator (fun _ ↦ (1 : ℝ)))
        le_sup_right hmPm
      refine (ae_eq_condExp_of_integral_negMulLog_eq hm integrable_condExp
        (condExp_indicator_ae_mem_Icc μ _ B) ?_).trans htower
      rw [integral_congr_ae (htower.mono fun _ h ↦ congrArg Real.negMulLog h), hB_eq]
    have h_ind_eq : μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m] =ᵐ[μ]
        A.indicator (fun _ ↦ (1 : ℝ)) * μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] := by
      rw [show (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) = A.indicator (B.indicator (fun _ ↦ (1 : ℝ)))
        from funext fun ω ↦ by by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]]
      refine (condExp_indicator (μ := μ)
        (m := MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔ m)
        (indicator_one_integrable (hQ B hB)) ((le_sup_left :
          MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ≤ _) A
          (MeasurableSpace.measurableSet_generateFrom hA))).trans ?_
      filter_upwards [hce_eq] with ω hω
      classical
      by_cases hωA : ω ∈ A <;> simp [hωA, hω]
    have hprod_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B.indicator (fun _ ↦ (1 : ℝ)) | m]) μ :=
      (show A.indicator (fun _ ↦ (1 : ℝ)) * μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] =
          A.indicator (μ[B.indicator (fun _ ↦ (1 : ℝ)) | m]) from
        funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]) ▸
          integrable_condExp.indicator (hP A hA)
    exact (condExp_condExp_of_le le_sup_right hmPm).symm.trans ((condExp_congr_ae h_ind_eq).trans
      (condExp_mul_of_aestronglyMeasurable_right
        (stronglyMeasurable_condExp (m := m)).aestronglyMeasurable hprod_int
        (indicator_one_integrable (hP A hA))))
  · intro hind
    rw [condPartitionEntropySigma_def, sum_parts_inf P Q _ (by simp)]
    have hterm (A : Set Ω) (hA : A ∈ P.parts) (B : Set Ω) (hB : B ∈ Q.parts) :
        ∫ ω, Real.negMulLog (μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ =
        ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
          Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ +
        ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
          Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ := by
      have hint_ce (X Y : Set Ω) := integrable_mul_negMulLog_of_ae_mem_Icc (μ := μ)
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
        (condExp_indicator_ae_mem_Icc μ m X) (condExp_indicator_ae_mem_Icc μ m Y)
      rw [← integral_add (hint_ce B A) (hint_ce A B)]
      refine integral_congr_ae ?_
      filter_upwards [hind A hA B hB] with ω hω; rw [hω, Pi.mul_apply, Real.negMulLog_mul]
    simp_rw [sum_congr rfl fun A hA ↦ sum_congr rfl (hterm A hA), sum_add_distrib]
    rw [sum_sum_condExp_mul_negMulLog hm hQ, sum_comm, sum_sum_condExp_mul_negMulLog hm hP]

private lemma indicator_preimage_indexedPartition {Ω : Type*}
    (P : Finpartition (Set.univ : Set Ω)) (s : Set P.parts) [DecidablePred (· ∈ s)] :
    (P.indexedPartition.index ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =
      ∑ A ∈ Finset.univ.filter (fun A : P.parts ↦ A ∈ s), A.1.indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  ext ω; rw [Finset.sum_apply, Set.indicator_apply]
  by_cases hω : P.indexedPartition.index ω ∈ s
  · have hmem : P.indexedPartition.index ω ∈
        Finset.univ.filter (fun A : P.parts ↦ A ∈ s) := mem_filter.mpr ⟨mem_univ _, hω⟩
    have hself : ω ∈ (P.indexedPartition.index ω).1 := P.indexedPartition.mem_iff_index_eq.mpr rfl
    simp only [Set.mem_preimage, hω, ↓reduceIte]
    calc (1 : ℝ) = (P.indexedPartition.index ω).1.indicator (fun _ ↦ (1 : ℝ)) ω :=
          (Set.indicator_of_mem hself (fun _ ↦ (1 : ℝ))).symm
      _ = ∑ A ∈ Finset.univ.filter (fun A : P.parts ↦ A ∈ s),
            A.1.indicator (fun _ ↦ (1 : ℝ)) ω := by
          symm; refine Finset.sum_eq_single (P.indexedPartition.index ω) (fun A _ hAne ↦ ?_)
            (fun h' ↦ absurd hmem h')
          exact Set.indicator_of_notMem (Set.disjoint_left.mp
            (P.disjoint (P.indexedPartition.index ω).2 A.2 (fun h ↦ hAne (Subtype.ext h.symm)))
            hself) _
  · simp only [Set.mem_preimage, hω, ↓reduceIte]
    refine (sum_eq_zero fun A hA ↦ Set.indicator_of_notMem (fun hωA ↦ hω ?_) _).symm
    simpa [P.indexedPartition.mem_iff_index_eq.mp hωA] using (mem_filter.mp hA).2

/-- **Conditional independence (`ProbabilityTheory.CondIndepFun`) characterization** of
equality in conditional subadditivity on a standard Borel space. -/
theorem condPartitionEntropySigma_inf_eq_add_iff_condIndepFun {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropySigma μ (P ⊓ Q) m =
        condPartitionEntropySigma μ P m + condPartitionEntropySigma μ Q m ↔
      let _ : MeasurableSpace P.parts := ⊤
      let _ : MeasurableSpace Q.parts := ⊤
      ProbabilityTheory.CondIndepFun m hm P.indexedPartition.index Q.indexedPartition.index μ := by
  classical
  let mP : MeasurableSpace P.parts := ⊤; let mQ : MeasurableSpace Q.parts := ⊤
  rw [condPartitionEntropySigma_inf_eq_add_iff hm hP hQ]
  change _ ↔ @ProbabilityTheory.CondIndepFun Ω m m₀ _ hm P.parts Q.parts mP mQ
    P.indexedPartition.index Q.indexedPartition.index μ _
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul
    (Finpartition.measurable_indexedPartition_index P hP)
    (Finpartition.measurable_indexedPartition_index Q hQ)]
  refine ⟨fun h s t _ _ ↦ ?_, fun hCI A hA B hB ↦ ?_⟩
  · let Fs := Finset.univ.filter (fun A : P.parts ↦ A ∈ s)
    let Gt := Finset.univ.filter (fun B : Q.parts ↦ B ∈ t)
    have hs_ind := indicator_preimage_indexedPartition P s
    have ht_ind := indicator_preimage_indexedPartition Q t
    have hst_ind : (P.indexedPartition.index ⁻¹' s ∩ Q.indexedPartition.index ⁻¹' t).indicator
        (fun _ ↦ (1 : ℝ)) = ∑ ab ∈ Fs ×ˢ Gt, (ab.1.1 ∩ ab.2.1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hmul : (P.indexedPartition.index ⁻¹' s ∩ Q.indexedPartition.index ⁻¹' t).indicator
          (fun _ ↦ (1 : ℝ)) ω = (P.indexedPartition.index ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Q.indexedPartition.index ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases h1 : ω ∈ P.indexedPartition.index ⁻¹' s <;>
          by_cases h2 : ω ∈ Q.indexedPartition.index ⁻¹' t <;> simp [h1, h2]
      rw [hmul, hs_ind, ht_ind, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, sum_mul_sum,
        sum_product' (s := Fs) (t := Gt) (f := fun A B ↦ (A.1 ∩ B.1).indicator (fun _ ↦ (1 : ℝ)) ω)]
      exact sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ by
        by_cases hA : ω ∈ A.1 <;> by_cases hB : ω ∈ B.1 <;> simp [hA, hB]
    have h_ind_all : ∀ᵐ ω ∂μ, ∀ A ∈ (Fs : Set P.parts), ∀ B ∈ (Gt : Set Q.parts),
        μ[(A.1 ∩ B.1).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
          μ[A.1.indicator (fun _ ↦ (1 : ℝ)) | m] ω * μ[B.1.indicator (fun _ ↦ (1 : ℝ)) | m] ω :=
      (ae_ball_iff Fs.countable_toSet).mpr fun A _ ↦
        (ae_ball_iff Gt.countable_toSet).mpr fun B _ ↦ h A.1 A.2 B.1 B.2
    filter_upwards [hst_ind ▸ condExp_finsetSum (μ := μ) (s := Fs ×ˢ Gt) (fun ab _ ↦
        indicator_one_integrable ((hP ab.1.1 ab.1.2).inter (hQ ab.2.1 ab.2.2))) m,
      hs_ind ▸ condExp_finsetSum (μ := μ) (s := Fs)
        (fun A _ ↦ indicator_one_integrable (hP A.1 A.2)) m,
      ht_ind ▸ condExp_finsetSum (μ := μ) (s := Gt)
        (fun B _ ↦ indicator_one_integrable (hQ B.1 B.2)) m,
      h_ind_all] with ω hst hs' ht' hind'
    rw [hst, hs', ht']; simp only [Finset.sum_apply]
    rw [sum_product' (s := Fs) (t := Gt)
      (f := fun A B ↦ μ[(A.1 ∩ B.1).indicator (fun _ ↦ (1 : ℝ)) | m] ω), sum_mul_sum]
    exact sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ hind' A hA B hB
  · have h := hCI ({⟨A, hA⟩}) ({⟨B, hB⟩}) trivial trivial
    rw [show P.indexedPartition.index ⁻¹' ({⟨A, hA⟩} : Set P.parts) = A from
        Set.ext fun _ ↦ P.indexedPartition.mem_iff_index_eq.symm,
      show Q.indexedPartition.index ⁻¹' ({⟨B, hB⟩} : Set Q.parts) = B from
        Set.ext fun _ ↦ Q.indexedPartition.mem_iff_index_eq.symm] at h
    exact h

/-- **(E4d) Conditional independence (`ProbabilityTheory.CondIndep`) characterization** of
equality in conditional subadditivity on a standard Borel space. -/
theorem condPartitionEntropySigma_inf_eq_add_iff_condIndep {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropySigma μ (P ⊓ Q) m =
        condPartitionEntropySigma μ P m + condPartitionEntropySigma μ Q m ↔
      ProbabilityTheory.CondIndep m (MeasurableSpace.generateFrom (P.parts : Set (Set Ω)))
        (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) hm μ := by
  rw [condPartitionEntropySigma_inf_eq_add_iff_condIndepFun hm hP hQ,
    ProbabilityTheory.condIndepFun_iff_condIndep,
    Finpartition.comap_indexedPartition_index_top,
    Finpartition.comap_indexedPartition_index_top]

private lemma abs_negMulLog_sub_le {ε δ : ℝ} (hδ : 0 < δ)
    (huc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| < δ → |Real.negMulLog u - Real.negMulLog v| ≤ ε)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |Real.negMulLog u - Real.negMulLog v| ≤ ε + (2 / δ) * |u - v| := by
  by_cases huv : |u - v| < δ
  · exact (huc u hu v hv huv).trans (le_add_of_nonneg_right (by positivity))
  · have hmul : 2 ≤ (2 / δ) * |u - v| :=
      (by field_simp [hδ.ne'] : (2 : ℝ) = (2 / δ) * δ).le.trans
        (mul_le_mul_of_nonneg_left (not_lt.mp huv) (by positivity))
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (huc u hu u hu (by simpa using hδ))
    linarith [(abs_sub _ _).trans (add_le_add (abs_negMulLog_le_one_of_mem_Icc hu)
      (abs_negMulLog_le_one_of_mem_Icc hv))]

/-- **(E5) Martingale continuity**: if `A : ℕ → MeasurableSpace Ω` is monotone nondecreasing
with `A n ≤ m₀` and `⨆ n, A n = m`, then `H_μ(P | A n) → H_μ(P | m)`. -/
theorem tendsto_condPartitionEntropySigma_of_monotone [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) {A : ℕ → MeasurableSpace Ω}
    (hmono : Monotone A) (hA : ∀ n, A n ≤ m₀) (hsup : ⨆ n, A n = m) :
    Tendsto (fun n ↦ condPartitionEntropySigma μ P (A n)) atTop
      (𝓝 (condPartitionEntropySigma μ P m)) := by
  have hm : m ≤ m₀ := hsup ▸ iSup_le hA
  simp_rw [condPartitionEntropySigma_def]; refine tendsto_finsetSum P.parts fun S hS ↦ ?_
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_mem : MemLp f 2 μ := MemLp.of_bound
    (indicator_one_integrable (hP S hS)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ S <;> simp [f, h])
  have hl2 := hsup ▸ ProbabilityTheory.tendsto_eLpNorm_two_condExp_monotone hA hmono hf_mem
  have hl1 : Tendsto (fun n ↦ ∫ ω, |μ[f | A n] ω - μ[f | m] ω| ∂μ) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦
        (eLpNorm (μ[f | A n] - μ[f | m]) 2 μ).toReal * ((μ Set.univ) ^ (1 - 2⁻¹ : ℝ)).toReal)
        atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl2).mul_const
        ((μ Set.univ ^ (1 - 2⁻¹ : ℝ)).toReal)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    have hdiff_aesm : AEStronglyMeasurable (μ[f | A n] - μ[f | m]) μ :=
      (((stronglyMeasurable_condExp (m := A n) (f := f)).mono (hA n)).sub
        ((stronglyMeasurable_condExp (m := m) (f := f)).mono hm)).aestronglyMeasurable
    have hne : eLpNorm (μ[f | A n] - μ[f | m]) 2 μ * μ Set.univ ^ (1 - 2⁻¹ : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ((hf_mem.condExp one_le_two).sub
        (hf_mem.condExp one_le_two)).eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
    rw [show ∫ ω, |μ[f | A n] ω - μ[f | m] ω| ∂μ = (eLpNorm (μ[f | A n] - μ[f | m]) 1 μ).toReal
      by rw [eLpNorm_one_eq_lintegral_eNorm hdiff_aesm,
        ← integral_norm_eq_lintegral_eNorm hdiff_aesm]; simp [Real.norm_eq_abs],
      ← ENNReal.toReal_mul]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (f := μ[f | A n] - μ[f | m]) (p := 1) (q := 2) (by norm_num) hdiff_aesm
    simp only [one_div, ENNReal.toReal_one, inv_one, ENNReal.toReal_ofNat] at hle
    exact ENNReal.toReal_mono hne hle
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε' : ℝ := ε / (2 * (μ.real Set.univ + 1))
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn)
    ε' (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl1) (ε / (2 * (2 / δ + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_negMulLog_condExp_indicator (hA n))
    (integrable_negMulLog_condExp_indicator hm)]
  have hc1 : Integrable (fun _ : Ω ↦ ε') μ := integrable_const ε'
  have hc2 : Integrable (fun ω ↦ (2 / δ) * |μ[f | A n] ω - μ[f | m] ω|) μ :=
    ((integrable_condExp (μ := μ) (m := A n) (f := f)).sub
      (integrable_condExp (μ := μ) (m := m) (f := f))).abs.const_mul (2 / δ)
  have hbound : ∫ ω, |Real.negMulLog (μ[f | A n] ω) - Real.negMulLog (μ[f | m] ω)| ∂μ ≤
      ε' * μ.real Set.univ + (2 / δ) * ∫ ω, |μ[f | A n] ω - μ[f | m] ω| ∂μ :=
    (integral_mono_ae ((integrable_negMulLog_condExp_indicator (hA n)).sub
      (integrable_negMulLog_condExp_indicator hm)).abs (hc1.add hc2) (by
        filter_upwards [condExp_indicator_ae_mem_Icc μ (A n) S,
          condExp_indicator_ae_mem_Icc μ m S] with ω hωn hωm
        exact abs_negMulLog_sub_le hδ
          (fun u hu v hv huv ↦ (huc u hu v hv huv).le) hωn hωm)).trans_eq
      (by rw [integral_add' hc1 hc2, integral_const, smul_eq_mul,
        mul_comm (μ.real Set.univ) ε', integral_const_mul])
  have h1 : ε' * μ.real Set.univ < ε / 2 := (mul_lt_mul_of_pos_left (lt_add_one _)
    (by positivity)).trans_eq (by dsimp only [ε']; field_simp)
  have hN' : ∫ ω, |μ[f | A n] ω - μ[f | m] ω| ∂μ < ε / (2 * (2 / δ + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hN n hn
  have h2 : (2 / δ) * ∫ ω, |μ[f | A n] ω - μ[f | m] ω| ∂μ < ε / 2 :=
    (mul_lt_mul_of_pos_left hN' (by positivity)).trans_le (calc
      (2 / δ) * (ε / (2 * (2 / δ + 1))) ≤ (2 / δ + 1) * (ε / (2 * (2 / δ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp)
  exact abs_integral_le_integral_abs.trans_lt (hbound.trans_lt (by linarith))

end Properties

section PullbackAndCongruence

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {P Q : Finpartition (Set.univ : Set Ω)}

/-- Measure-preserving pullback invariance: `H_μ(P.preimage f | m.comap f) = H_ν(P | m)`. -/
theorem MeasurePreserving.condPartitionEntropySigma_preimage {X Y : Type*}
    [MeasurableSpace X] {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    [IsFiniteMeasure ν] {P : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hm : m ≤ mY) :
    condPartitionEntropySigma μ (P.preimage f) (m.comap f) = condPartitionEntropySigma ν P m := by
  rw [condPartitionEntropySigma_def, Finpartition.parts_preimage,
    sum_erase_empty_image P.parts (f ⁻¹' ·)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) _ (by simp),
    condPartitionEntropySigma_def]
  refine sum_congr rfl fun A hA ↦ ?_
  have hae : (fun x ↦ Real.negMulLog (μ[(f ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | m.comap f] x)) =ᵐ[μ]
      fun x ↦ Real.negMulLog (ν[A.indicator (fun _ ↦ (1 : ℝ)) | m] (f x)) :=
    (ProbabilityTheory.condExp_comp_measurePreserving hm hf
      (indicator_one_integrable (hP A hA))).symm.mono fun x hx ↦ congrArg Real.negMulLog hx
  rw [integral_congr_ae hae, ← integral_map hf.aemeasurable
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable), hf.map_eq]

/-- Refinement monotonicity in the partition argument: if `P` refines `Q` (`P ≤ Q`), then
`H_μ(Q | m) ≤ H_μ(P | m)`. -/
theorem condPartitionEntropySigma_mono_left_of_le [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hPQ : P ≤ Q) :
    condPartitionEntropySigma μ Q m ≤ condPartitionEntropySigma μ P m := by
  have hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B := fun _ hB ↦
    Finpartition.measurableSet_of_mem_of_le hP hPQ hB
  have hchain := condPartitionEntropySigma_inf_eq_add (μ := μ) hm hQ hP
  rw [inf_of_le_right hPQ] at hchain
  linarith [condPartitionEntropySigma_nonneg μ P
    (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) ⊔ m)]

private lemma measurableSet_sup_exists_ae_eq (μ : Measure[m₀] Ω) (m₁ m₂ : MeasurableSpace Ω)
    (h₁₂ : ∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ s =ᵐ[μ] t) :
    ∀ s, MeasurableSet[m₁ ⊔ m₂] s → ∃ t, MeasurableSet[m₂] t ∧ s =ᵐ[μ] t :=
  (sup_le h₁₂ (fun t ht ↦ ⟨t, ht, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩) : m₁ ⊔ m₂ ≤
    { MeasurableSet' := fun s ↦ ∃ t, MeasurableSet[m₂] t ∧ s =ᵐ[μ] t
      measurableSet_empty :=
        ⟨∅, @MeasurableSet.empty Ω m₂, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
      measurableSet_compl := fun _ ⟨t, ht, hst⟩ ↦
        ⟨tᶜ, ht.compl, MeasureTheory.ae_eq_set_compl_compl.2 hst⟩
      measurableSet_iUnion := fun _ hf ↦ by
        choose t htm hft using hf
        refine ⟨⋃ n, t n, @MeasurableSet.iUnion Ω ℕ m₂ _ t htm, ?_⟩
        filter_upwards [ae_all_iff.mpr hft] with ω hω
        simp only [Set.mem_iUnion]; exact exists_congr fun n ↦ hω n })

/-- Congruence under null-equivalent sub-σ-algebras: if `m₁, m₂ ≤ m₀` contain the same measurable
sets up to `μ`-null sets, then `H_μ(P | m₁) = H_μ(P | m₂)`. -/
theorem condPartitionEntropySigma_congr_sigma (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (h₁₂ : ∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ s =ᵐ[μ] t)
    (h₂₁ : ∀ t, MeasurableSet[m₂] t → ∃ s, MeasurableSet[m₁] s ∧ t =ᵐ[μ] s) :
    condPartitionEntropySigma μ P m₁ = condPartitionEntropySigma μ P m₂ := by
  have hmSup : m₁ ⊔ m₂ ≤ m₀ := sup_le hm₁ hm₂
  rw [condPartitionEntropySigma_def, condPartitionEntropySigma_def]
  refine sum_congr rfl fun A _ ↦ integral_congr_ae ?_
  have h1 := TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq
    (f := A.indicator (fun _ ↦ (1 : ℝ))) le_sup_left hmSup
    (sup_comm m₁ m₂ ▸ measurableSet_sup_exists_ae_eq μ m₂ m₁ h₂₁)
  have h2 := TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq
    (f := A.indicator (fun _ ↦ (1 : ℝ))) le_sup_right hmSup
    (measurableSet_sup_exists_ae_eq μ m₁ m₂ h₁₂)
  exact (h1.symm.trans h2).mono fun _ h ↦ congrArg Real.negMulLog h

end PullbackAndCongruence

section SupportRigidity

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {P : Finpartition (Set.univ : Set Ω)}

private lemma sum_negMulLog_le_log_card_and_eq_iff {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ Real.log (s.card : ℝ) ∧
      (∑ i ∈ s, Real.negMulLog (p i) = Real.log (s.card : ℝ) ↔
        ∀ i ∈ s, p i = (s.card : ℝ)⁻¹) := by
  have hs_ne : s.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hp_sum
    exact zero_ne_one hp_sum
  have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hw_pos : ∀ i ∈ s, (0 : ℝ) < (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_pos.mpr hc_pos
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by simp [hc_pos.ne']
  have hw_avg : ∑ i ∈ s, (s.card : ℝ)⁻¹ • p i = (s.card : ℝ)⁻¹ := by
    simp [smul_eq_mul, ← mul_sum, hp_sum]
  have h_le_avg := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
    (fun i hi ↦ (hw_pos i hi).le) hw_sum fun i hi ↦ hp_nn i hi
  have h_mul_lhs : (s.card : ℝ) * ∑ i ∈ s, (s.card : ℝ)⁻¹ • Real.negMulLog (p i) =
      ∑ i ∈ s, Real.negMulLog (p i) := by simp [smul_eq_mul, mul_sum, hc_pos.ne']
  have h_mul_rhs : (s.card : ℝ) * Real.negMulLog ((s.card : ℝ)⁻¹) = Real.log (s.card : ℝ) := by
    rw [Real.negMulLog, Real.log_inv]; field_simp [hc_pos.ne']
  have h_iff := Real.strictConcaveOn_negMulLog.map_sum_eq_iff hw_pos hw_sum fun i hi ↦ hp_nn i hi
  rw [hw_avg] at h_le_avg h_iff
  exact ⟨h_mul_lhs.symm ▸ (mul_le_mul_of_nonneg_left h_le_avg hc_pos.le).trans_eq h_mul_rhs,
    ⟨fun heq ↦ h_iff.mp (mul_left_cancel₀ hc_pos.ne' (by rw [h_mul_lhs, h_mul_rhs, heq])),
      fun hconst ↦ by rw [← h_mul_lhs, ← h_iff.mpr hconst, h_mul_rhs]⟩⟩

private lemma ae_sum_negMulLog_le_log_card_and_integrable [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (S : Ω → Finset (Set Ω))
    (hS_meas : AEMeasurable (fun ω ↦ (S ω).card) μ) (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ P.parts)
    (hS_supp : ∀ A ∈ P.parts, ∀ᵐ ω ∂μ, A ∉ S ω → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    Integrable (fun ω ↦ Real.log ((S ω).card : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, ∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ≤
          Real.log ((S ω).card : ℝ)) ∧
      (∀ᵐ ω ∂μ, (∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) =
          Real.log ((S ω).card : ℝ)) ↔
          ∀ A ∈ S ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = ((S ω).card : ℝ)⁻¹) := by
  have h_int : Integrable (fun ω ↦ Real.log ((S ω).card : ℝ)) μ :=
    Integrable.of_bound ((Real.measurable_log.comp
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))).comp_aemeasurable
        hS_meas).aestronglyMeasurable (max (Real.log (P.parts.card : ℝ)) 0)
      (hS_sub.mono fun ω hsub ↦ by
        rw [Real.norm_eq_abs]; rcases Nat.eq_zero_or_pos (S ω).card with h0 | hpos
        · simp [h0]
        · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpos))]
          exact (Real.log_le_log (by exact_mod_cast hpos)
            (by exact_mod_cast card_le_card hsub)).trans (le_max_left _ _))
  have h_pt : ∀ᵐ ω ∂μ,
      ∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ≤
          Real.log ((S ω).card : ℝ) ∧
        ((∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) =
            Real.log ((S ω).card : ℝ)) ↔
          ∀ A ∈ S ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = ((S ω).card : ℝ)⁻¹) := by
    filter_upwards [hS_sub, (ae_ball_iff P.parts.countable_toSet).mpr fun A _ ↦
        condExp_indicator_ae_mem_Icc μ m A, (ae_ball_iff P.parts.countable_toSet).mpr hS_supp,
      sum_condExp_indicator_parts_ae_eq_one hm hP] with ω hsub hmem hsupp hsum1
    rw [(sum_subset hsub fun A hAP hAS ↦ by rw [hsupp A hAP hAS, Real.negMulLog_zero]).symm]
    exact sum_negMulLog_le_log_card_and_eq_iff (S ω) (fun A hAS ↦ (hmem A (hsub hAS)).1)
      ((sum_subset hsub fun A hAP hAS ↦ hsupp A hAP hAS).trans hsum1)
  exact ⟨h_int, h_pt.mono fun _ h ↦ h.1, h_pt.mono fun _ h ↦ h.2⟩

/-- **Fiberwise support upper bound**: `H_μ(P | m) ≤ ∫ ω, log |S ω| dμ`. -/
theorem condPartitionEntropySigma_le_integral_log_card_of_subset [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (S : Ω → Finset (Set Ω))
    (hS_meas : AEMeasurable (fun ω ↦ (S ω).card) μ) (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ P.parts)
    (hS_supp : ∀ A ∈ P.parts, ∀ᵐ ω ∂μ,
      A ∉ S ω → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigma μ P m ≤ ∫ ω, Real.log ((S ω).card : ℝ) ∂μ := by
  obtain ⟨hS_int, h_le, _⟩ :=
    ae_sum_negMulLog_le_log_card_and_integrable hm hP S hS_meas hS_sub hS_supp
  rw [condPartitionEntropySigma_eq_integral_sum hm]
  exact integral_mono_ae
    (integrable_finsetSum P.parts fun _ _ ↦ integrable_negMulLog_condExp_indicator hm) hS_int h_le

/-- **Fiberwise uniform rigidity**: `H_μ(P | m) = ∫ ω, log |S ω| dμ` iff for `μ`-a.e. `ω`,
every `A ∈ S ω` has conditional probability `|S ω|⁻¹`. -/
theorem condPartitionEntropySigma_eq_integral_log_card_iff [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (S : Ω → Finset (Set Ω))
    (hS_meas : AEMeasurable (fun ω ↦ (S ω).card) μ) (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ P.parts)
    (hS_supp : ∀ A ∈ P.parts, ∀ᵐ ω ∂μ,
      A ∉ S ω → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigma μ P m = ∫ ω, Real.log ((S ω).card : ℝ) ∂μ ↔
      ∀ᵐ ω ∂μ, ∀ A ∈ S ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = ((S ω).card : ℝ)⁻¹ := by
  obtain ⟨hS_int, h_le, h_eq⟩ :=
    ae_sum_negMulLog_le_log_card_and_integrable hm hP S hS_meas hS_sub hS_supp
  have hLHS_int : Integrable (fun ω ↦
      ∑ A ∈ P.parts, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω)) μ :=
    integrable_finsetSum P.parts fun _ _ ↦ integrable_negMulLog_condExp_indicator hm
  rw [condPartitionEntropySigma_eq_integral_sum hm]
  refine ⟨fun heq ↦ ?_, fun hunif ↦ integral_congr_ae (by
    filter_upwards [hunif, h_eq] with ω hω heq_iff; exact heq_iff.mpr hω)⟩
  have hdiff_zero := (integral_eq_zero_iff_of_nonneg_ae (h_le.mono fun _ h ↦ sub_nonneg.mpr h)
    (hS_int.sub hLHS_int)).mp (by rw [integral_sub hS_int hLHS_int, heq, sub_self])
  filter_upwards [hdiff_zero, h_eq] with ω hdiff heq_iff
  exact heq_iff.mp (sub_eq_zero.mp hdiff).symm

/-- **Base-2 fiberwise support upper bound**: `H_{μ,2}(P | m) ≤ ∫ ω, log₂ |S ω| dμ`. -/
theorem condPartitionEntropySigmaBase2_le_integral_logb_card_of_subset [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (S : Ω → Finset (Set Ω))
    (hS_meas : AEMeasurable (fun ω ↦ (S ω).card) μ) (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ P.parts)
    (hS_supp : ∀ A ∈ P.parts, ∀ᵐ ω ∂μ,
      A ∉ S ω → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigmaBase2 μ P m ≤ ∫ ω, Real.logb 2 ((S ω).card : ℝ) ∂μ := by
  rw [condPartitionEntropySigmaBase2_def]; simp_rw [Real.logb, integral_div]
  exact div_le_div_of_nonneg_right
    (condPartitionEntropySigma_le_integral_log_card_of_subset hm hP S hS_meas hS_sub hS_supp)
    (Real.log_pos one_lt_two).le

/-- **Base-2 fiberwise uniform rigidity**: `H_{μ,2}(P | m) = ∫ ω, log₂ |S ω| dμ` iff every
`A ∈ S ω` has conditional probability `|S ω|⁻¹` for `μ`-a.e. `ω`. -/
theorem condPartitionEntropySigmaBase2_eq_integral_logb_card_iff [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (S : Ω → Finset (Set Ω))
    (hS_meas : AEMeasurable (fun ω ↦ (S ω).card) μ) (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ P.parts)
    (hS_supp : ∀ A ∈ P.parts, ∀ᵐ ω ∂μ,
      A ∉ S ω → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigmaBase2 μ P m = ∫ ω, Real.logb 2 ((S ω).card : ℝ) ∂μ ↔
      ∀ᵐ ω ∂μ, ∀ A ∈ S ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = ((S ω).card : ℝ)⁻¹ := by
  rw [condPartitionEntropySigmaBase2_def]; simp_rw [Real.logb, integral_div]
  rw [div_left_inj₀ (Real.log_pos one_lt_two).ne']
  exact condPartitionEntropySigma_eq_integral_log_card_iff hm hP S hS_meas hS_sub hS_supp

/-- If `E` is `m`-measurable and `μ (A \ E) = 0`, then `μ[1_A | m] = 0` `μ`-a.e. off `E`. -/
theorem condExp_indicator_ae_eq_zero_of_measure_diff_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {A E : Set Ω} (hA : MeasurableSet[m₀] A) (hE : MeasurableSet[m] E) (hnull : μ (A \ E) = 0) :
    ∀ᵐ ω ∂μ, ω ∉ E → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0 := by
  have hint : ∫ ω in Eᶜ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = 0 := by
    rw [setIntegral_condExp hm (indicator_one_integrable hA) hE.compl, setIntegral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm Eᶜ A,
      show A ∩ Eᶜ = A \ E from rfl, Measure.real, hnull, ENNReal.toReal_zero]
  exact ae_imp_of_ae_restrict ((integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae ((condExp_indicator_ae_mem_Icc μ m A).mono fun _ h ↦ h.1))
    integrable_condExp.integrableOn).mp hint)

private lemma binary_support_finset_props {A E : Set Ω} [DecidablePred (· ∈ E)]
    (hE : MeasurableSet[m₀] E)
    (hzero : ∀ᵐ ω ∂μ, ω ∉ E → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    let S : Ω → Finset (Set Ω) := fun ω ↦ if ω ∈ E then P.parts else P.parts.erase A
    AEMeasurable (fun ω ↦ (S ω).card) μ ∧ (∀ᵐ ω ∂μ, S ω ⊆ P.parts) ∧
      (∀ C ∈ P.parts, ∀ᵐ ω ∂μ, C ∉ S ω → μ[C.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) := by
  let S : Ω → Finset (Set Ω) := fun ω ↦ if ω ∈ E then P.parts else P.parts.erase A
  refine ⟨?_, Eventually.of_forall fun ω ↦ by
      dsimp only [S]; split_ifs <;> [exact Subset.rfl; exact erase_subset _ _],
    fun C hC ↦ ?_⟩
  · rw [show (fun ω ↦ (S ω).card) = fun ω ↦ if ω ∈ E then P.parts.card else
        (P.parts.erase A).card from funext fun ω ↦ by dsimp only [S]; split_ifs <;> rfl]
    exact (Measurable.ite hE measurable_const measurable_const).aemeasurable
  · filter_upwards [hzero] with ω hω hCS; split_ifs at hCS with hEω
    · exact absurd hC hCS
    · obtain rfl : C = A := by by_contra hne; exact hCS (mem_erase.mpr ⟨hne, hC⟩)
      exact hω hEω

/-- **Binary fiberwise support bound**: if `|P| ≤ 2` and a part `A ∈ P.parts` satisfies
`μ[1_A | m] = 0` `μ`-a.e. outside a measurable set `E`, then `H_{μ,2}(P | m) ≤ μ.real E`. -/
theorem condPartitionEntropySigmaBase2_le_measureReal_of_ae_zero [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ C ∈ P.parts, MeasurableSet[m₀] C) (hcard : P.parts.card ≤ 2)
    {A E : Set Ω} (hA : A ∈ P.parts) (hE : MeasurableSet[m₀] E)
    (hzero : ∀ᵐ ω ∂μ, ω ∉ E → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigmaBase2 μ P m ≤ μ.real E := by
  classical
  let S : Ω → Finset (Set Ω) := fun ω ↦ if ω ∈ E then P.parts else P.parts.erase A
  obtain ⟨hS_meas, hS_sub, hS_supp⟩ := binary_support_finset_props (P := P) hE hzero
  refine (condPartitionEntropySigmaBase2_le_integral_logb_card_of_subset hm hP S hS_meas hS_sub
    hS_supp).trans ?_
  have hle_ind : ∀ ω, Real.logb 2 ((S ω).card : ℝ) ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; dsimp only [S]; split_ifs with hEω
    · rw [Set.indicator_of_mem hEω]
      rcases Nat.eq_zero_or_pos P.parts.card with h0 | hpos
      · simp [h0]
      · exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos)
          (by exact_mod_cast hcard)).trans_eq (Real.logb_self_eq_one one_lt_two)
    · rw [Set.indicator_of_notMem hEω]
      have h1 : (P.parts.erase A).card ≤ 1 := by rw [card_erase_of_mem hA]; omega
      rcases Nat.eq_zero_or_pos (P.parts.erase A).card with h0 | hpos
      · simp [h0]
      · exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos)
          (by exact_mod_cast h1)).trans_eq Real.logb_one
  have hS_int : Integrable (fun ω ↦ Real.logb 2 ((S ω).card : ℝ)) μ := by
    simpa only [Real.logb] using (ae_sum_negMulLog_le_log_card_and_integrable hm hP S hS_meas
      hS_sub hS_supp).1.div_const (Real.log 2)
  exact (integral_mono hS_int (indicator_one_integrable hE) hle_ind).trans_eq
    (by rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one])

/-- **Binary uniform rigidity**: if `|P| = 2` and `A ∈ P.parts` satisfies `μ[1_A | m] = 0`
`μ`-a.e. outside a measurable set `E`, then `H_{μ,2}(P | m) = μ.real E` if and only if
`μ[1_A | m] = 1 / 2` `μ`-a.e. on `E`. -/
theorem condPartitionEntropySigmaBase2_eq_half_on_set_iff [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hP : ∀ C ∈ P.parts, MeasurableSet[m₀] C) (hcard : P.parts.card = 2)
    {A E : Set Ω} (hA : A ∈ P.parts) (hE : MeasurableSet[m₀] E)
    (hzero : ∀ᵐ ω ∂μ, ω ∉ E → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0) :
    condPartitionEntropySigmaBase2 μ P m = μ.real E ↔
      ∀ᵐ ω ∂μ, ω ∈ E → μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 1 / 2 := by
  classical
  let S : Ω → Finset (Set Ω) := fun ω ↦ if ω ∈ E then P.parts else P.parts.erase A
  obtain ⟨hS_meas, hS_sub, hS_supp⟩ := binary_support_finset_props (P := P) hE hzero
  have hint_eq : ∫ ω, Real.logb 2 ((S ω).card : ℝ) ∂μ = μ.real E := by
    rw [show (fun ω ↦ Real.logb 2 ((S ω).card : ℝ)) = E.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun ω ↦ by
          dsimp only [S]; split_ifs with hEω
          · rw [Set.indicator_of_mem hEω, hcard]; norm_num
          · rw [Set.indicator_of_notMem hEω, card_erase_of_mem hA, hcard]; norm_num,
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hint_eq, condPartitionEntropySigmaBase2_eq_integral_logb_card_iff hm hP S hS_meas hS_sub
    hS_supp]
  refine ⟨fun h ↦ h.mono fun ω hω hEω ↦ by
      simpa [S, hEω, hA, hcard, one_div] using hω A (by simp [S, hEω, hA]), fun h ↦ ?_⟩
  have hpair (C : Set Ω) (hC : C ∈ P.parts) (hCA : C ≠ A) : P.parts = {A, C} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hC⟩)
      (by rw [card_pair (Ne.symm hCA), hcard])).symm
  filter_upwards [h, hzero, sum_condExp_indicator_parts_ae_eq_one hm hP] with ω hωA hω0 hsum1 C hCS
  dsimp only [S] at hCS; split_ifs at hCS with hEω
  · rw [show (S ω).card = 2 by simp [S, hEω, hcard]]; norm_num
    by_cases hCA : C = A
    · subst hCA; exact (hωA hEω).trans (by norm_num)
    · rw [hpair C hCS hCA, sum_pair (Ne.symm hCA)] at hsum1; linarith [hωA hEω]
  · rw [hpair C (mem_erase.mp hCS).2 (mem_erase.mp hCS).1,
      sum_pair (Ne.symm (mem_erase.mp hCS).1)] at hsum1
    rw [show (S ω).card = 1 by simp [S, hEω, card_erase_of_mem hA, hcard]]; norm_num
    linarith [hω0 hEω]

end SupportRigidity

section Witnesses

private noncomputable def boolProdWeighted (a b c d : NNReal) : Measure (Bool × Bool) :=
  (a : ℝ≥0∞) • Measure.dirac (false, false) + (b : ℝ≥0∞) • Measure.dirac (true, false) +
    (c : ℝ≥0∞) • Measure.dirac (false, true) + (d : ℝ≥0∞) • Measure.dirac (true, true)

private lemma boolProdWeighted_isProb {a b c d : NNReal} (h : a + b + c + d = 1) :
    IsProbabilityMeasure (boolProdWeighted a b c d) :=
  ⟨by simp [boolProdWeighted, ← ENNReal.coe_add, h]⟩

private lemma boolProdWeighted_real (a b c d : NNReal) (S : Set (Bool × Bool)) :
    (boolProdWeighted a b c d).real S = S.indicator (fun _ ↦ (a : ℝ)) (false, false) +
      S.indicator (fun _ ↦ (b : ℝ)) (true, false) +
      S.indicator (fun _ ↦ (c : ℝ)) (false, true) +
      S.indicator (fun _ ↦ (d : ℝ)) (true, true) := by
  classical
  have hne (x : NNReal) (p : Bool × Bool) : (x : ℝ≥0∞) * Measure.dirac p S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  simp only [boolProdWeighted, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨hne a (false, false), hne b (true, false)⟩, hne c (false, true)⟩) (hne d (true, true)),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne a (false, false), hne b (true, false)⟩)
      (hne c (false, true)),
    ENNReal.toReal_add (hne a (false, false)) (hne b (true, false))]
  simp only [Measure.dirac_apply' _ (Set.toFinite S).measurableSet, Set.indicator_apply,
    Pi.one_apply]
  by_cases h1 : (false, false) ∈ S <;> by_cases h2 : (true, false) ∈ S <;>
    by_cases h3 : (false, true) ∈ S <;> by_cases h4 : (true, true) ∈ S <;> simp [h1, h2, h3, h4]

private lemma boolProdWeighted_entropies (a b c d : NNReal) :
    let P : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.fst
    let Q : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.snd
    let μ := boolProdWeighted a b c d
    partitionEntropy μ P = Real.negMulLog ((a : ℝ) + c) + Real.negMulLog ((b : ℝ) + d) ∧
    partitionEntropy μ Q = Real.negMulLog ((a : ℝ) + b) + Real.negMulLog ((c : ℝ) + d) ∧
    partitionEntropy μ (P ⊓ Q) = Real.negMulLog a + Real.negMulLog b +
      Real.negMulLog c + Real.negMulLog d := by
  classical
  let P : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.fst
  let Q : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.snd
  have hP_parts : P.parts =
      {(Prod.fst : Bool × Bool → Bool) ⁻¹' {false}, Prod.fst ⁻¹' {true}} := by
    ext S; simp [P, Finpartition.mem_ofFibers_parts, Bool.exists_bool, eq_comm]
  have hQ_parts : Q.parts =
      {(Prod.snd : Bool × Bool → Bool) ⁻¹' {false}, Prod.snd ⁻¹' {true}} := by
    ext S; simp [Q, Finpartition.mem_ofFibers_parts, Bool.exists_bool, eq_comm]
  have hP_ne : (Prod.fst : Bool × Bool → Bool) ⁻¹' {false} ≠ Prod.fst ⁻¹' {true} :=
    fun h ↦ by have := Set.ext_iff.mp h (false, false); simp at this
  have hQ_ne : (Prod.snd : Bool × Bool → Bool) ⁻¹' {false} ≠ Prod.snd ⁻¹' {true} :=
    fun h ↦ by have := Set.ext_iff.mp h (false, false); simp at this
  have hpair (x y : Bool) : ((Prod.fst : Bool × Bool → Bool) ⁻¹' {x} ∩ Prod.snd ⁻¹' {y}) =
      {(x, y)} := by ext ⟨u, v⟩; simp
  exact ⟨by rw [partitionEntropy_def, hP_parts, sum_pair hP_ne, boolProdWeighted_real,
      boolProdWeighted_real]; simp [add_zero, zero_add],
    by rw [partitionEntropy_def, hQ_parts, sum_pair hQ_ne, boolProdWeighted_real,
      boolProdWeighted_real]; simp [add_zero, zero_add],
    by
      rw [partitionEntropy_def, sum_parts_inf P Q _ (by simp), hP_parts, hQ_parts, sum_pair hP_ne,
        sum_pair hQ_ne, sum_pair hQ_ne, hpair, hpair, hpair, hpair]
      simp [boolProdWeighted_real]; ring⟩

/-- Nontrivial separation witnesses on `Bool × Bool`:
1. Uniform product `μ₁` attains `H_{μ₁,2}(P | σ(Q)) = 1` and `(E4)` equality.
2. Asymmetric 3-point `μ₂` has `0 < μ₂.real E < 1`, `μ₂[1_A | σ(Q)] = 0` a.e. off `E`,
   `H_{μ₂,2}(P | σ(Q)) = μ₂.real E`, `0 < H_{μ₂,2}(P | σ(Q)) < H_{μ₂,2}(P | ⊥)`,
   and strict subadditivity `H_{μ₂}(P ⊓ Q | ⊥) < H_{μ₂}(P | ⊥) + H_{μ₂}(Q | ⊥)`.
3. Biased 3-point `μ₃` has `μ₃[1_A | σ(Q)] = 0` a.e. off `E` and
   `0 < H_{μ₃,2}(P | σ(Q)) < μ₃.real E`. -/
theorem exists_boolProd_condPartitionEntropySigmaBase2_separation :
    let P : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.fst
    let Q : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.snd
    let A : Set (Bool × Bool) := Prod.fst ⁻¹' {false}
    let E : Set (Bool × Bool) := Prod.snd ⁻¹' {false}
    ∃ (μ₁ μ₂ μ₃ : Measure (Bool × Bool)),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure μ₃ ∧
      condPartitionEntropySigmaBase2 μ₁ P (MeasurableSpace.generateFrom (Q.parts : Set _)) = 1 ∧
      condPartitionEntropySigma μ₁ (P ⊓ Q) ⊥ =
        condPartitionEntropySigma μ₁ P ⊥ + condPartitionEntropySigma μ₁ Q ⊥ ∧
      0 < μ₂.real E ∧ μ₂.real E < 1 ∧
      (∀ᵐ ω ∂μ₂, ω ∉ E → μ₂[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set _)] ω = 0) ∧
      condPartitionEntropySigmaBase2 μ₂ P (MeasurableSpace.generateFrom (Q.parts : Set _)) =
        μ₂.real E ∧
      0 < condPartitionEntropySigmaBase2 μ₂ P (MeasurableSpace.generateFrom (Q.parts : Set _)) ∧
      condPartitionEntropySigmaBase2 μ₂ P (MeasurableSpace.generateFrom (Q.parts : Set _)) <
        condPartitionEntropySigmaBase2 μ₂ P ⊥ ∧
      condPartitionEntropySigma μ₂ (P ⊓ Q) ⊥ <
        condPartitionEntropySigma μ₂ P ⊥ + condPartitionEntropySigma μ₂ Q ⊥ ∧
      (∀ᵐ ω ∂μ₃, ω ∉ E → μ₃[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set _)] ω = 0) ∧
      0 < condPartitionEntropySigmaBase2 μ₃ P (MeasurableSpace.generateFrom (Q.parts : Set _)) ∧
      condPartitionEntropySigmaBase2 μ₃ P (MeasurableSpace.generateFrom (Q.parts : Set _)) <
        μ₃.real E := by
  classical
  let P : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.fst
  let Q : Finpartition (Set.univ : Set (Bool × Bool)) := Finpartition.ofFibers Prod.snd
  let A : Set (Bool × Bool) := Prod.fst ⁻¹' {false}
  let E : Set (Bool × Bool) := Prod.snd ⁻¹' {false}
  let μ₁ := boolProdWeighted (1 / 4) (1 / 4) (1 / 4) (1 / 4)
  let μ₂ := boolProdWeighted (1 / 4) (1 / 4) 0 (1 / 2)
  let μ₃ := boolProdWeighted (1 / 8) (3 / 8) 0 (1 / 2)
  have hprob₁ : IsProbabilityMeasure μ₁ := boolProdWeighted_isProb (by ext; norm_num)
  have hprob₂ : IsProbabilityMeasure μ₂ := boolProdWeighted_isProb (by ext; norm_num)
  have hprob₃ : IsProbabilityMeasure μ₃ := boolProdWeighted_isProb (by ext; norm_num)
  have hmeas (S : Set (Bool × Bool)) : MeasurableSet S := (Set.toFinite S).measurableSet
  have hE_mQ : MeasurableSet[MeasurableSpace.generateFrom (Q.parts : Set _)] E :=
    MeasurableSpace.measurableSet_generateFrom (by
      rw [show Q.parts = {(Prod.snd : Bool × Bool → Bool) ⁻¹' {false}, Prod.snd ⁻¹' {true}} by
        ext S; simp [Q, Finpartition.mem_ofFibers_parts, Bool.exists_bool, eq_comm]]; simp [E])
  have hmQ_le : MeasurableSpace.generateFrom (Q.parts : Set _) ≤
      (inferInstance : MeasurableSpace (Bool × Bool)) :=
    MeasurableSpace.generateFrom_le fun _ _ ↦ hmeas _
  have hAE_diff : A \ E = {(false, true)} := by ext ⟨a, b⟩; simp [A, E]
  have hμ₂_zero := condExp_indicator_ae_eq_zero_of_measure_diff_eq_zero (μ := μ₂) hmQ_le
    (hmeas A) hE_mQ (by rw [hAE_diff]; simp [μ₂, boolProdWeighted])
  have hμ₃_zero := condExp_indicator_ae_eq_zero_of_measure_diff_eq_zero (μ := μ₃) hmQ_le
    (hmeas A) hE_mQ (by rw [hAE_diff]; simp [μ₃, boolProdWeighted])
  obtain ⟨h1P, h1Q, h1PQ⟩ := boolProdWeighted_entropies (1 / 4) (1 / 4) (1 / 4) (1 / 4)
  obtain ⟨h2P, h2Q, h2PQ⟩ := boolProdWeighted_entropies (1 / 4) (1 / 4) 0 (1 / 2)
  obtain ⟨-, h3Q, h3PQ⟩ := boolProdWeighted_entropies (1 / 8) (3 / 8) 0 (1 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hμ₂_E : μ₂.real E = 1 / 2 := by rw [boolProdWeighted_real]; simp [E]; norm_num
  have hμ₃_E : μ₃.real E = 1 / 2 := by rw [boolProdWeighted_real]; simp [E]; norm_num
  norm_num [Real.negMulLog, hlog12, hlog14] at h1P h1Q h1PQ h2Q h2PQ h3Q
  have hμ₂_cond : condPartitionEntropySigmaBase2 μ₂ P
      (MeasurableSpace.generateFrom (Q.parts : Set _)) = 1 / 2 := by
    rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigma_generateFrom_parts
      (fun _ _ ↦ hmeas _) (fun _ _ ↦ hmeas _), condPartitionEntropy_def, h2PQ, h2Q]
    field_simp [hlog2.ne']; ring
  have hμ₃_cond : condPartitionEntropySigmaBase2 μ₃ P
      (MeasurableSpace.generateFrom (Q.parts : Set _)) =
      ((1 / 2) * (Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4))) / Real.log 2 := by
    rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigma_generateFrom_parts
      (fun _ _ ↦ hmeas _) (fun _ _ ↦ hmeas _), condPartitionEntropy_def, h3PQ, h3Q]; norm_num
    rw [show (1 / 8 : ℝ) = (1 / 2) * (1 / 4) by norm_num, Real.negMulLog_mul,
      show (3 / 8 : ℝ) = (1 / 2) * (3 / 4) by norm_num, Real.negMulLog_mul,
      show Real.negMulLog (1 / 2) = (1 / 2) * Real.log 2 by rw [Real.negMulLog, hlog12]; ring]; ring
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_lt : Real.log (4 / 3) < 1 / 3 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)]
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num), hlog12]
  have hlog2_lt_nml : (1 / 2) * Real.log 2 < Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4) := by
    rw [Real.negMulLog, Real.negMulLog, hlog14, show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num,
      Real.log_inv]; linarith
  have hnml_lt_log2 : Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4) < Real.log 2 := by
    rw [Real.negMulLog, Real.negMulLog, hlog14, show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num,
      Real.log_inv]; linarith
  push_cast at h2P; norm_num at h2P
  refine ⟨μ₁, μ₂, μ₃, hprob₁, hprob₂, hprob₃, ?_, ?_,
    by rw [hμ₂_E]; norm_num, by rw [hμ₂_E]; norm_num, hμ₂_zero, by rw [hμ₂_cond, hμ₂_E],
    by rw [hμ₂_cond]; norm_num, ?_, ?_,
    hμ₃_zero, by rw [hμ₃_cond]; exact div_pos (mul_pos (by norm_num) (by linarith)) hlog2,
    by rw [hμ₃_cond, hμ₃_E, div_lt_iff₀ hlog2]; linarith⟩
  · rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigma_generateFrom_parts
      (fun _ _ ↦ hmeas _) (fun _ _ ↦ hmeas _), condPartitionEntropy_def, h1PQ, h1Q]
    field_simp [hlog2.ne']; ring
  · rw [condPartitionEntropySigma_bot (fun _ _ ↦ hmeas _), condPartitionEntropySigma_bot
      (fun _ _ ↦ hmeas _), condPartitionEntropySigma_bot (fun _ _ ↦ hmeas _), h1PQ, h1P, h1Q]
    ring
  · rw [hμ₂_cond, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigma_bot (fun _ _ ↦ hmeas _), h2P, lt_div_iff₀ hlog2]
    exact hlog2_lt_nml
  · rw [condPartitionEntropySigma_bot (fun _ _ ↦ hmeas _), condPartitionEntropySigma_bot
      (fun _ _ ↦ hmeas _), condPartitionEntropySigma_bot (fun _ _ ↦ hmeas _), h2PQ, h2P, h2Q]
    linarith

end Witnesses

end MeasureTheory
