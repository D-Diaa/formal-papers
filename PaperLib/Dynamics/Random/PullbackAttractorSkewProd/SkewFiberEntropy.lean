module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Conditional Sub-σ-Algebra Entropy and Abramov–Rokhlin Skew-Product Fiber Entropy

Conditional Shannon entropy of a finite measurable partition given an arbitrary sub-σ-algebra
`m ≤ m₀`, together with fiberwise dynamical partition entropy, fiberwise Kolmogorov–Sinai
entropy, and the Abramov–Rokhlin skew-product entropy addition theorem for general measurable
skew products.

## Main declarations

- `Dynamics.PullbackDichotomySewing.condSubalgebraEntropy`: conditional Shannon entropy of a
  finite measurable partition given a sub-σ-algebra, with monotonicity, chain rule,
  subadditivity, and measure-preserving invariance.
- `Dynamics.PullbackDichotomySewing.fiberPartitionEntropy`,
  `Dynamics.PullbackDichotomySewing.fiberKolmogorovSinaiEntropy`,
  `Dynamics.PullbackDichotomySewing.measurePreserving_base_marginal`: fiberwise dynamical
  entropy and base marginal preservation.
- `Dynamics.PullbackDichotomySewing.abramovRohlin_skewProduct_fiberEntropy_add`,
  `Dynamics.PullbackDichotomySewing.fiberKolmogorovSinaiEntropy_prodMap`:
  Abramov–Rokhlin skew-product entropy addition and direct-product specialization.
-/

public section

open Filter MeasureTheory Set Topology Finset Function
open scoped ENNReal NNReal symmDiff

namespace Dynamics.PullbackDichotomySewing

/-! ### 1. Conditional Partition Entropy Given a Sub-σ-Algebra -/

section CondSubalgebra

variable {Y : Type*} {m m₁ m₂ m₀ : MeasurableSpace Y} {μ : Measure[m₀] Y}
  {P Q : Finpartition (Set.univ : Set Y)}

/-- Conditional Shannon entropy of a finite partition `P` given a sub-σ-algebra `m`. -/
noncomputable def condSubalgebraEntropy (μ : Measure[m₀] Y)
    (P : Finpartition (Set.univ : Set Y)) (m : MeasurableSpace Y) : ℝ :=
  ∑ A ∈ P.parts, ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ

/-- Definitional equality unfolding `condSubalgebraEntropy`. -/
lemma condSubalgebraEntropy_def (μ : Measure[m₀] Y)
    (P : Finpartition (Set.univ : Set Y)) (m : MeasurableSpace Y) :
    condSubalgebraEntropy μ P m =
      ∑ A ∈ P.parts, ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ∂μ := by rfl

private lemma ae_mem_Icc_condExp_indicator (μ : Measure[m₀] Y) (m : MeasurableSpace Y)
    (A : Set Y) :
    ∀ᵐ ω ∂μ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : ∀ᵐ ω ∂μ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hω])
  filter_upwards [h0, h1] with ω hω0 hω1; exact ⟨hω0, hω1⟩

private lemma sum_erase_empty_image {α Z M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set Z) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set Z → M) (hg : g ∅ = 0) :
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
private lemma sum_parts_inf {M : Type*} [AddCommMonoid M] (P Q : Finpartition (Set.univ : Set Y))
    (g : Set Y → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma indicator_one_integrable [IsFiniteMeasure μ] {A : Set Y} (hA : MeasurableSet[m₀] A) :
    Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const (1 : ℝ)).indicator hA

private lemma condExp_inter_ae_le [IsFiniteMeasure μ] {A B : Set Y}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] :=
  condExp_mono (indicator_one_integrable (hA.inter hB)) (indicator_one_integrable hA)
    (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ ↦ zero_le_one) ω)

private lemma condExp_inter_div_ae_mem_Icc [IsFiniteMeasure μ] {A B : Set Y}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    ∀ᵐ ω ∂μ, μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω /
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Icc_condExp_indicator μ m (A ∩ B),
    condExp_inter_ae_le (m := m) hA hB, ae_mem_Icc_condExp_indicator μ m A] with ω hAB hle hA01
  exact ⟨div_nonneg hAB.1 hA01.1, div_le_one_of_le₀ hle hA01.1⟩

private lemma abs_negMulLog_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.negMulLog x| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg hx.1 hx.2)]
  exact (Real.negMulLog_le_one_sub_self hx.1).trans (sub_le_self 1 hx.1)

private lemma integrable_negMulLog_of_ae_mem_Icc [IsFiniteMeasure μ] {f : Y → ℝ}
    (hf_sm : AEStronglyMeasurable f μ) (hf01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.negMulLog (f ω)) μ :=
  Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable hf_sm) 1
    (hf01.mono fun _ hω ↦ by rw [Real.norm_eq_abs]; exact abs_negMulLog_le_one_of_mem_Icc hω)

private lemma integrable_negMulLog_condExp_indicator [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {A : Set Y} :
    Integrable (fun ω ↦ Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω)) μ :=
  integrable_negMulLog_of_ae_mem_Icc
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable (ae_mem_Icc_condExp_indicator μ m A)

private lemma integrable_mul_negMulLog_of_ae_mem_Icc [IsFiniteMeasure μ] {f g : Y → ℝ}
    (hf_sm : AEStronglyMeasurable f μ) (hg_sm : AEStronglyMeasurable g μ)
    (hf01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ f ω * Real.negMulLog (g ω)) μ := by
  refine Integrable.of_bound
    (hf_sm.mul (Real.continuous_negMulLog.comp_aestronglyMeasurable hg_sm)) 1 ?_
  filter_upwards [hf01, hg01] with ω hf hg; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [hf.1], hf.2⟩)
    (abs_negMulLog_le_one_of_mem_Icc hg) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit m₀ in
private lemma exists_mem_parts (P : Finpartition (Set.univ : Set Y)) (ω : Y) :
    ∃ A ∈ P.parts, ω ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hωA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ ω)
  exact ⟨A, hA, hωA⟩

omit m₀ in
private lemma sum_indicator_of_mem_parts (P : Finpartition (Set.univ : Set Y))
    (f : Set Y → Y → ℝ) {A : Set Y} (hA : A ∈ P.parts) {ω : Y} (hωA : ω ∈ A) :
    ∑ C ∈ P.parts, C.indicator (f C) ω = f A ω :=
  (Finset.sum_eq_single A (fun _ hC hCA ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (P.disjoint hA hC hCA.symm) hωA) _)
    (fun h ↦ absurd hA h)).trans (Set.indicator_of_mem hωA _)

omit m₀ in
private lemma sum_indicator_parts_eq_one (P : Finpartition (Set.univ : Set Y)) (ω : Y) :
    ∑ A ∈ P.parts, A.indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
  let ⟨_, hA, hωA⟩ := exists_mem_parts P ω; sum_indicator_of_mem_parts P _ hA hωA

omit m₀ in
private lemma negMulLog_sum_eq_sum_negMulLog_of_finpartition (P : Finpartition (Set.univ : Set Y))
    (f : Set Y → Y → ℝ) (ω : Y) :
    Real.negMulLog (∑ A ∈ P.parts, A.indicator (f A) ω) =
      ∑ A ∈ P.parts, A.indicator (fun x ↦ Real.negMulLog (f A x)) ω := by
  obtain ⟨A, hA, hωA⟩ := exists_mem_parts P ω
  rw [sum_indicator_of_mem_parts P f hA hωA,
    sum_indicator_of_mem_parts P (fun C x ↦ Real.negMulLog (f C x)) hA hωA]

private lemma condExp_indicator_generateFrom_finpartition [IsFiniteMeasure μ]
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B)
    {A : Set Y} (hA : MeasurableSet[m₀] A) :
    μ[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.generateFrom (Q.parts : Set (Set Y))] =ᵐ[μ]
      fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω := by
  have hmQ : MeasurableSpace.generateFrom (Q.parts : Set (Set Y)) ≤ m₀ :=
    MeasurableSpace.generateFrom_le hQ
  let g : Y → ℝ := fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (Q.parts : Set (Set Y))] g :=
    (Finset.measurable_sum (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Y))) Q.parts
      fun _ hB ↦ Measurable.indicator (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Y)))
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
  have hdisj : (Q.parts.filter (· ⊆ s) : Set (Set Y)).PairwiseDisjoint id :=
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
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (A : Set Y) :
    ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₂] ω) ∂μ ≤
      ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω) ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  let f := A.indicator (fun _ ↦ (1 : ℝ)); let g := μ[f | m₂]
  have hj := Real.concaveOn_negMulLog.condExp_map_le hm₁
    Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
    ((ae_mem_Icc_condExp_indicator μ m₂ A).mono fun _ h ↦ h.1) isClosed_Ici
    integrable_condExp (integrable_negMulLog_condExp_indicator hm₂)
  have hle : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ] fun ω ↦ Real.negMulLog (μ[f | m₁] ω) := by
    filter_upwards [hj, condExp_condExp_of_le (μ := μ) (f := f) hm₁₂ hm₂] with ω h1 h2
    exact h1.trans_eq (congrArg Real.negMulLog h2)
  change ∫ ω, (Real.negMulLog ∘ g) ω ∂μ ≤ _
  rw [← integral_condExp (μ := μ) (f := Real.negMulLog ∘ g) hm₁]
  exact integral_mono_ae integrable_condExp (integrable_negMulLog_condExp_indicator hm₁) hle

/-- Conditional sub-σ-algebra partition entropy is nonnegative. -/
lemma condSubalgebraEntropy_nonneg (μ : Measure[m₀] Y)
    (P : Finpartition (Set.univ : Set Y)) (m : MeasurableSpace Y) :
    0 ≤ condSubalgebraEntropy μ P m :=
  (condSubalgebraEntropy_def μ P m).symm ▸ sum_nonneg fun A _ ↦ integral_nonneg_of_ae
    ((ae_mem_Icc_condExp_indicator μ m A).mono fun _ hω ↦ Real.negMulLog_nonneg hω.1 hω.2)

/-- Conditional sub-σ-algebra entropy of the trivial partition `⊤` is zero. -/
lemma condSubalgebraEntropy_top_partition [IsFiniteMeasure μ] (m : MeasurableSpace Y) :
    condSubalgebraEntropy μ (⊤ : Finpartition (Set.univ : Set Y)) m = 0 := by
  rw [condSubalgebraEntropy_def]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  have hAu : A = Set.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)
  subst hAu
  by_cases hm : m ≤ m₀
  · rw [Set.indicator_univ, condExp_const hm (1 : ℝ)]; simp
  · rw [condExp_of_not_le hm]; simp

/-- Conditional entropy given the σ-algebra generated by a measurable partition `Q` equals
`condPartitionEntropy μ P Q`. -/
lemma condSubalgebraEntropy_generateFrom_parts [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condSubalgebraEntropy μ P (MeasurableSpace.generateFrom (Q.parts : Set (Set Y))) =
      condPartitionEntropy μ P Q := by
  have hint_P (A : Set Y) (hA : A ∈ P.parts) :
      ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set (Set Y))] ω) ∂μ =
      ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    have hneg : (fun ω ↦ Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Q.parts : Set (Set Y))] ω)) =ᵐ[μ]
        fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ Real.negMulLog (μ.real (A ∩ B) / μ.real B)) ω :=
      (condExp_indicator_generateFrom_finpartition (μ := μ) hQ (hP A hA)).mono fun ω hω ↦ by
        dsimp only; rw [hω, negMulLog_sum_eq_sum_negMulLog_of_finpartition Q]
    rw [integral_congr_ae hneg, integral_finsetSum (μ := μ) _ fun B hB ↦
      (integrable_const _).indicator (hQ B hB)]
    exact sum_congr rfl fun B hB ↦ by
      rw [integral_indicator (hQ B hB), setIntegral_const, smul_eq_mul]
  rw [condSubalgebraEntropy_def, sum_congr rfl hint_P, condPartitionEntropy_def,
    partitionEntropy_def, partitionEntropy_def, sum_parts_inf P Q _ (by simp), sum_comm]
  have hsumP (B : Set Y) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
    conv_rhs => rw [← show (⋃ A ∈ P.parts, A ∩ B) = B from Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := exists_mem_parts P x; Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩]
    exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun A hA ↦ (hP A hA).inter (hQ B hB))).symm
  have hterm (B : Set Y) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · rw [sum_eq_zero fun A _ ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
        Set.inter_subset_right).trans_eq hB0) measureReal_nonneg, Real.negMulLog_zero],
        hB0, Real.negMulLog_zero, zero_add, sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set Y) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        rw [← Real.negMulLog_mul, mul_div_cancel₀ _ hB0]
      rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div, hsumP B hB, div_self hB0,
        one_mul]
  conv_rhs => rw [sum_comm, sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left]

/-- Conditional sub-σ-algebra partition entropy is antitone in the conditioning σ-algebra. -/
lemma condSubalgebraEntropy_anti [IsFiniteMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    condSubalgebraEntropy μ P m₂ ≤ condSubalgebraEntropy μ P m₁ := by
  rw [condSubalgebraEntropy_def, condSubalgebraEntropy_def]
  exact sum_le_sum fun A _ ↦ integral_negMulLog_condExp_le_of_le hm₁₂ hm₂ A

omit m₀ in
private lemma measurableSet_sup_inter_part_exists (P : Finpartition (Set.univ : Set Y))
    (m : MeasurableSpace Y) {A S : Set Y} (hA : A ∈ P.parts)
    (hS : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m] S) :
    ∃ E : Set Y, MeasurableSet[m] E ∧ S ∩ A = E ∩ A := by
  have hle : MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m ≤
      ({ MeasurableSet' := fun T ↦ ∃ E : Set Y, MeasurableSet[m] E ∧ T ∩ A = E ∩ A
         measurableSet_empty := ⟨∅, @MeasurableSet.empty Y m, by simp⟩
         measurableSet_compl := fun _ ⟨E, hE, hTE⟩ ↦ ⟨Eᶜ, hE.compl, by
           ext ω; have hmem := Set.ext_iff.mp hTE ω
           simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hmem ⊢; tauto⟩
         measurableSet_iUnion := fun _ hf ↦ by
           choose E hEm hEf using hf
           refine ⟨⋃ n, E n, @MeasurableSet.iUnion Y ℕ m _ E hEm, ?_⟩
           simp_rw [Set.iUnion_inter, hEf] } : MeasurableSpace Y) := by
    refine sup_le (MeasurableSpace.generateFrom_le fun B hB ↦ ?_) (fun T hT ↦ ⟨T, hT, rfl⟩)
    by_cases hBA : B = A
    · exact ⟨Set.univ, @MeasurableSet.univ Y m, by subst hBA; simp⟩
    · have hdisj : Disjoint B A := P.disjoint hB hA hBA
      exact ⟨∅, @MeasurableSet.empty Y m, by rw [Set.empty_inter, hdisj.inter_eq]⟩
  exact hle S hS

private lemma condExp_indicator_inter_sup_ae_eq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {P : Finpartition (Set.univ : Set Y)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {B : Set Y} (hB : MeasurableSet[m₀] B) :
    μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m] =ᵐ[μ]
      fun ω ↦ ∑ A ∈ P.parts,
        A.indicator (fun ω ↦ μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω /
          μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ω := by
  have hmPm : MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m ≤ m₀ :=
    sup_le (MeasurableSpace.generateFrom_le hP) hm
  let q : Set Y → Y → ℝ := fun A ω ↦
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω / μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω
  let g : Y → ℝ := fun ω ↦ ∑ A ∈ P.parts, A.indicator (q A) ω
  have hq_meas (A : Set Y) : Measurable[m] (q A) :=
    stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable
  have hq_int (A : Set Y) (hA : A ∈ P.parts) : Integrable (q A) μ := by
    refine Integrable.of_bound ((hq_meas A).mono hm le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [condExp_inter_div_ae_mem_Icc (m := m) (hP A hA) hB] with ω hω
    dsimp only [q]; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m] g :=
    (Finset.measurable_sum (m := MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m)
      P.parts fun A hA ↦ Measurable.indicator
        (m := MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m)
        ((hq_meas A).mono le_sup_right le_rfl)
        ((le_sup_left : MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ≤ _)
          A (MeasurableSpace.measurableSet_generateFrom hA))).stronglyMeasurable
  have hg_int : Integrable g μ :=
    integrable_finsetSum P.parts fun A hA ↦ (hq_int A hA).indicator (hP A hA)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmPm (indicator_one_integrable hB)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  have hS_split (f : Y → ℝ) (hf : Integrable f μ) :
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
    filter_upwards [ae_mem_Icc_condExp_indicator μ m (A ∩ B),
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

/-- Chain rule for conditional sub-σ-algebra partition entropy. -/
lemma condSubalgebraEntropy_inf_eq_add [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condSubalgebraEntropy μ (P ⊓ Q) m = condSubalgebraEntropy μ P m +
      condSubalgebraEntropy μ Q (MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m) := by
  let q : Set Y → Set Y → Y → ℝ := fun A B ω ↦
    μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω / μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω
  have hq_aesm (A B : Set Y) : AEStronglyMeasurable (q A B) μ :=
    ((stronglyMeasurable_condExp.mono hm).measurable.div
      (stronglyMeasurable_condExp.mono hm).measurable).aestronglyMeasurable
  have hQ_term (B : Set Y) (hB : B ∈ Q.parts) :
      ∫ ω, Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m] ω) ∂μ =
      ∑ A ∈ P.parts, ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
        Real.negMulLog (q A B ω) ∂μ := by
    have hneg : (fun ω ↦ Real.negMulLog (μ[B.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m] ω)) =ᵐ[μ]
        fun ω ↦ ∑ A ∈ P.parts, A.indicator (fun x ↦ Real.negMulLog (q A B x)) ω :=
      (condExp_indicator_inter_sup_ae_eq (μ := μ) hm hP (hQ B hB)).mono fun ω hω ↦ by
        dsimp only; rw [hω, negMulLog_sum_eq_sum_negMulLog_of_finpartition P]
    have hterm_int (A : Set Y) (hA : A ∈ P.parts) := (integrable_negMulLog_of_ae_mem_Icc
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
  have hPQ_term (A : Set Y) (hA : A ∈ P.parts) :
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
    have hint1 (B : Set Y) (hB : B ∈ Q.parts) := integrable_mul_negMulLog_of_ae_mem_Icc (μ := μ)
      (hq_aesm A B) (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      (condExp_inter_div_ae_mem_Icc (hP A hA) (hQ B hB)) (ae_mem_Icc_condExp_indicator μ m A)
    have hint2 (B : Set Y) (hB : B ∈ Q.parts) := integrable_mul_negMulLog_of_ae_mem_Icc (μ := μ)
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable (hq_aesm A B)
      (ae_mem_Icc_condExp_indicator μ m A) (condExp_inter_div_ae_mem_Icc (hP A hA) (hQ B hB))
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
    filter_upwards [ae_mem_Icc_condExp_indicator μ m (A ∩ B),
      condExp_inter_ae_le (m := m) (hP A hA) (hQ B hB)] with ω hω0 hωle
    by_cases hA0 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0
    · simp [q, hA0, le_antisymm (hωle.trans_eq hA0) hω0.1]
    · conv_rhs => rw [show μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω * q A B ω from (mul_div_cancel₀ _ hA0).symm]
      exact (Real.negMulLog_mul _ _).symm
  rw [condSubalgebraEntropy_def, sum_parts_inf P Q _ (by simp), condSubalgebraEntropy_def,
    condSubalgebraEntropy_def, sum_congr rfl hQ_term]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]; exact (sum_congr rfl hPQ_term).symm

/-- Subadditivity of conditional sub-σ-algebra partition entropy under partition refinement. -/
lemma condSubalgebraEntropy_inf_le_add [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condSubalgebraEntropy μ (P ⊓ Q) m ≤
      condSubalgebraEntropy μ P m + condSubalgebraEntropy μ Q m := by
  rw [condSubalgebraEntropy_inf_eq_add hm hP hQ]
  have hle : condSubalgebraEntropy μ Q
      (MeasurableSpace.generateFrom (P.parts : Set (Set Y)) ⊔ m) ≤
      condSubalgebraEntropy μ Q m :=
    condSubalgebraEntropy_anti le_sup_right (sup_le (MeasurableSpace.generateFrom_le hP) hm)
  linarith

/-- Conditional sub-σ-algebra partition entropy is invariant under measure-preserving maps. -/
lemma condSubalgebraEntropy_preimage {X Z : Type*} [MeasurableSpace X]
    {m : MeasurableSpace Z} [mZ : MeasurableSpace Z] {μ : Measure X} {ν : Measure Z}
    {f : X → Z} (hf : MeasurePreserving f μ ν) [IsFiniteMeasure ν]
    {P : Finpartition (Set.univ : Set Z)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (hm : m ≤ mZ) :
    condSubalgebraEntropy μ (P.preimage f) (m.comap f) = condSubalgebraEntropy ν P m := by
  rw [condSubalgebraEntropy_def, Finpartition.parts_preimage,
    sum_erase_empty_image P.parts (f ⁻¹' ·)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) _ (by simp),
    condSubalgebraEntropy_def]
  refine sum_congr rfl fun A hA ↦ ?_
  have hae : (fun x ↦ Real.negMulLog (μ[(f ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | m.comap f] x)) =ᵐ[μ]
      fun x ↦ Real.negMulLog (ν[A.indicator (fun _ ↦ (1 : ℝ)) | m] (f x)) :=
    (ProbabilityTheory.condExp_comp_measurePreserving hm hf
      (indicator_one_integrable (hP A hA))).symm.mono fun x hx ↦ congrArg Real.negMulLog hx
  rw [integral_congr_ae hae, ← integral_map hf.aemeasurable
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable), hf.map_eq]

end CondSubalgebra

/-! ### 2. Fiberwise Entropy and Abramov–Rokhlin Skew-Product Entropy Addition -/

section AbramovRokhlin

section FiberEntropy

variable {Ω X : Type*} [instΩ : MeasurableSpace Ω] [MeasurableSpace X]

private lemma iterate_semiconj_comp {Y Z : Type*} {π : Y → Z} {T : Y → Y} {S : Z → Z}
    (h : π ∘ T = S ∘ π) (n : ℕ) : π ∘ T^[n] = S^[n] ∘ π := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc, ih, Function.comp_assoc, h,
      ← Function.comp_assoc, ← Function.iterate_succ]

/-- Fiberwise dynamical partition entropy `h_μ^fib(Θ, α)`. -/
noncomputable def fiberPartitionEntropy (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X))
    (α : Finpartition (Set.univ : Set X)) : ℝ :=
  sInf ((fun n : ℕ ↦ (∑ A ∈ ((α.preimage Prod.snd).dynamicalRefinement Θ n).parts,
    ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Prod.fst instΩ] ω) ∂μ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional equality unfolding `fiberPartitionEntropy`. -/
lemma fiberPartitionEntropy_def (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X))
    (α : Finpartition (Set.univ : Set X)) :
    fiberPartitionEntropy Θ μ α = sInf ((fun n : ℕ ↦
      (∑ A ∈ ((α.preimage Prod.snd).dynamicalRefinement Θ n).parts,
        ∫ ω, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Prod.fst instΩ] ω) ∂μ) / (n : ℝ)) '' Set.Ici 1) := by rfl

private lemma fiberPartitionEntropy_eq (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X))
    (α : Finpartition (Set.univ : Set X)) :
    fiberPartitionEntropy Θ μ α = sInf ((fun n : ℕ ↦ condSubalgebraEntropy μ
      ((α.preimage Prod.snd).dynamicalRefinement Θ n)
      (MeasurableSpace.comap Prod.fst instΩ) / (n : ℝ)) '' Set.Ici 1) := by rfl

/-- Fiberwise Kolmogorov–Sinai entropy `h_μ^fib(Θ)`. -/
noncomputable def fiberKolmogorovSinaiEntropy (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X)) : ℝ≥0∞ :=
  ⨆ (α : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ α.parts, MeasurableSet A),
    ENNReal.ofReal (fiberPartitionEntropy Θ μ α)

/-- Definitional equality unfolding `fiberKolmogorovSinaiEntropy`. -/
lemma fiberKolmogorovSinaiEntropy_def (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X)) :
    fiberKolmogorovSinaiEntropy Θ μ =
      ⨆ (α : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ α.parts, MeasurableSet A),
        ENNReal.ofReal (fiberPartitionEntropy Θ μ α) := by rfl

omit [MeasurableSpace X] in
private lemma comap_fst_iterate_le {θ : Ω → Ω} {Θ : Ω × X → Ω × X}
    (hθ : Measurable θ) (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) (m : ℕ) :
    (MeasurableSpace.comap Prod.fst instΩ).comap (Θ^[m]) ≤
      MeasurableSpace.comap Prod.fst instΩ := by
  rw [MeasurableSpace.comap_comp, iterate_semiconj_comp hfst m, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (hθ.iterate m).comap_le

/-- Base marginal preservation `MeasurePreserving θ (μ.map Prod.fst) (μ.map Prod.fst)`. -/
theorem measurePreserving_base_marginal {μ : Measure (Ω × X)} {θ : Ω → Ω} {Θ : Ω × X → Ω × X}
    (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ) (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) :
    MeasurePreserving θ (μ.map Prod.fst) (μ.map Prod.fst) where
  measurable := hθ
  map_eq := by rw [Measure.map_map hθ measurable_fst, ← hfst,
    ← Measure.map_map measurable_fst hΘ.measurable, hΘ.map_eq]

private lemma subadditive_condSubalgebraEntropy {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {Θ : Ω × X → Ω × X} (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) :
    Subadditive fun n : ℕ ↦ condSubalgebraEntropy μ
      ((α.preimage Prod.snd).dynamicalRefinement Θ n) (MeasurableSpace.comap Prod.fst instΩ) := by
  intro m n; let α' := α.preimage (Prod.snd : Ω × X → X)
  have hα' : ∀ A ∈ α'.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd
  have hn : ∀ A ∈ (α'.dynamicalRefinement Θ n).parts, MeasurableSet A :=
    fun _ ↦ α'.measurableSet_of_mem_dynamicalRefinement hα' hΘ.measurable n
  dsimp only; rw [α'.dynamicalRefinement_add Θ m n]
  exact (condSubalgebraEntropy_inf_le_add measurable_fst.comap_le
    (fun _ ↦ α'.measurableSet_of_mem_dynamicalRefinement hα' hΘ.measurable m)
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hn (hΘ.iterate m).measurable)).trans
    (add_le_add le_rfl ((condSubalgebraEntropy_anti (comap_fst_iterate_le hθ hfst m)
      measurable_fst.comap_le).trans_eq
      (condSubalgebraEntropy_preimage (hΘ.iterate m) hn measurable_fst.comap_le)))

/-- Nonnegativity of `fiberPartitionEntropy`. -/
theorem fiberPartitionEntropy_nonneg (Θ : Ω × X → Ω × X) (μ : Measure (Ω × X))
    (α : Finpartition (Set.univ : Set X)) : 0 ≤ fiberPartitionEntropy Θ μ α :=
  le_csInf (Set.image_nonempty.mpr ⟨1, Set.mem_Ici.mpr le_rfl⟩)
    (fun _ ⟨n, _, h⟩ ↦ h ▸ div_nonneg (condSubalgebraEntropy_nonneg μ _ _) (Nat.cast_nonneg n))

/-- Fiberwise dynamical partition entropy of the trivial partition `⊤` is zero. -/
@[simp]
theorem fiberPartitionEntropy_top {μ : Measure (Ω × X)} [IsFiniteMeasure μ] (Θ : Ω × X → Ω × X) :
    fiberPartitionEntropy Θ μ (⊤ : Finpartition (Set.univ : Set X)) = 0 := by
  have htop (n : ℕ) :
      ((⊤ : Finpartition (Set.univ : Set X)).preimage Prod.snd).dynamicalRefinement Θ n = ⊤ := by
    rw [Finpartition.preimage_top]; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_top, top_inf_eq]
  rw [fiberPartitionEntropy_eq]
  have hset : ((fun n : ℕ ↦ condSubalgebraEntropy μ
      (((⊤ : Finpartition (Set.univ : Set X)).preimage Prod.snd).dynamicalRefinement Θ n)
      (MeasurableSpace.comap Prod.fst instΩ) / (n : ℝ)) '' Set.Ici 1) = {0} := by
    ext r; simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, _, hr⟩ ↦ by rw [← hr, htop n, condSubalgebraEntropy_top_partition, zero_div],
      fun hr ↦ ⟨1, le_rfl, by rw [htop 1, condSubalgebraEntropy_top_partition, zero_div, hr]⟩⟩
  rw [hset, csInf_singleton]

private lemma tendsto_condSubalgebraEntropy_div {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {Θ : Ω × X → Ω × X} (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ condSubalgebraEntropy μ
      ((α.preimage Prod.snd).dynamicalRefinement Θ n) (MeasurableSpace.comap Prod.fst instΩ) /
      (n : ℝ)) atTop (𝓝 (fiberPartitionEntropy Θ μ α)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ condSubalgebraEntropy μ
      ((α.preimage Prod.snd).dynamicalRefinement Θ n) (MeasurableSpace.comap Prod.fst instΩ) /
      (n : ℝ)) := ⟨0, fun _ ⟨n, h⟩ ↦
    h ▸ div_nonneg (condSubalgebraEntropy_nonneg μ _ _) (Nat.cast_nonneg n)⟩
  simpa [Subadditive.lim, fiberPartitionEntropy_eq] using
    (subadditive_condSubalgebraEntropy hθ hΘ hfst hα).tendsto_lim hbdd

end FiberEntropy

section AbramovRokhlinMain

variable {Ω X : Type*} [instΩ : MeasurableSpace Ω] [instX : MeasurableSpace X]

private lemma parts_bipartition_subset_local {Y : Type*} (s : Set Y) {B : Set Y}
    (hB : B ∈ (Finpartition.bipartition s).parts) : B = s ∨ B = sᶜ := by
  classical
  exact (Finset.mem_insert.mp (Finset.mem_erase.mp
    ((Finpartition.parts_bipartition s).symm ▸ hB)).2).imp_right Finset.mem_singleton.mp

private lemma preimage_dynamicalRefinement_semiconj_local {Y Z : Type*} {π : Y → Z}
    {T : Y → Y} {S : Z → Z} (hconj : π ∘ T = S ∘ π) (Q : Finpartition (Set.univ : Set Z))
    (n : ℕ) : (Q.preimage π).dynamicalRefinement T n = (Q.dynamicalRefinement S n).preimage π := by
  induction n with | zero => simp | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.preimage_comp, hconj,
      Finpartition.preimage_comp, ← Finpartition.preimage_inf,
      Finpartition.dynamicalRefinement_succ]

private lemma dynamicalRefinement_inf_distrib {Y : Type*} (P Q : Finpartition (Set.univ : Set Y))
    (T : Y → Y) (n : ℕ) :
    (P ⊓ Q).dynamicalRefinement T n = P.dynamicalRefinement T n ⊓ Q.dynamicalRefinement T n := by
  induction n with | zero => simp | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_inf,
      Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]; ac_rfl

private lemma dynamicalRefinement_iterate_mul_local {Y : Type*}
    (P : Finpartition (Set.univ : Set Y)) (T : Y → Y) (k n : ℕ) :
    (P.dynamicalRefinement T k).dynamicalRefinement (T^[k]) n =
      P.dynamicalRefinement T (n * k) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.dynamicalRefinement_add,
      Nat.succ_mul, Nat.add_comm]

private lemma dynamicalRefinement_le_preimage_iterate_local {Y : Type*}
    (P : Finpartition (Set.univ : Set Y)) (T : Y → Y) {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) := by
  rw [show n = j + (1 + (n - 1 - j)) by omega, Finpartition.dynamicalRefinement_add,
    Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
  exact inf_le_right.trans (Finpartition.preimage_mono inf_le_left _)

private lemma exists_commonRefinement_bipartition {Y : Type*} [MeasurableSpace Y]
    (ℱ : Finset (Set Y)) (hℱ : ∀ s ∈ ℱ, MeasurableSet s) : ∃ P : Finpartition (Set.univ : Set Y),
      (∀ A ∈ P.parts, MeasurableSet A) ∧ ∀ s ∈ ℱ, P ≤ Finpartition.bipartition s := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => exact ⟨⊤, fun _ hA ↦ (Finset.mem_singleton.mp
      (Finpartition.parts_top_subset Set.univ hA)) ▸ .univ,
      fun _ hs ↦ absurd hs (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨P, hP, hP_le⟩ := ih fun t ht ↦ hℱ t (Finset.mem_insert_of_mem ht)
    exact ⟨P ⊓ Finpartition.bipartition a, fun _ ↦ Finpartition.measurableSet_of_mem_inf hP
        (fun _ ↦ Finpartition.measurableSet_of_mem_bipartition (hℱ a (Finset.mem_insert_self a s))),
      fun t ht ↦ (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ inf_le_right)
        (fun hts ↦ inf_le_left.trans (hP_le t hts))⟩

private lemma negMulLog_sub_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    Real.negMulLog u - Real.negMulLog (u + v) ≤ v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨by linarith, by linarith⟩; simp
  · have hmul : Real.negMulLog u =
        (u / (u + v)) * Real.negMulLog (u + v) + (u + v) * Real.negMulLog (u / (u + v)) := by
      conv_lhs => rw [show u = (u + v) * (u / (u + v)) from (mul_div_cancel₀ _ hpos.ne').symm]
      exact Real.negMulLog_mul _ _
    have h1 : (u / (u + v)) * Real.negMulLog (u + v) ≤ Real.negMulLog (u + v) :=
      mul_le_of_le_one_left (Real.negMulLog_nonneg (add_nonneg hu hv) huv)
        ((div_le_one hpos).mpr (by linarith))
    have h2 : (u + v) * Real.negMulLog (u / (u + v)) ≤ v := by
      have hstep := mul_le_mul_of_nonneg_left
        (Real.negMulLog_le_one_sub_self (div_nonneg hu hpos.le)) hpos.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne', add_sub_cancel_left] at hstep
    linarith

private lemma condPartitionEntropy_bipartition_le_self {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {C E : Set Y} (hC : MeasurableSet C) :
    condPartitionEntropy μ (Finpartition.bipartition C) (Finpartition.bipartition E) ≤
      2 * μ.real (C ∆ E) + Real.negMulLog (μ.real (C \ E)) + Real.negMulLog (μ.real (E \ C)) := by
  classical
  have hf_nn (S : Set Y) : 0 ≤ Real.negMulLog (μ.real S) := Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ S)).trans_eq (by simp [Measure.real]))
  have hsum_ins (a : Set Y) (s : Finset (Set Y)) : ∑ x ∈ insert a s, Real.negMulLog (μ.real x) ≤
      Real.negMulLog (μ.real a) + ∑ x ∈ s, Real.negMulLog (μ.real x) := by
    by_cases ha : a ∈ s
    · rw [Finset.insert_eq_of_mem ha]; exact le_add_of_nonneg_left (hf_nn a)
    · rw [Finset.sum_insert ha]
  have hparts_sub : (Finpartition.bipartition C ⊓ Finpartition.bipartition E).parts ⊆
      ({C ∩ E, C \ E, E \ C, Cᶜ ∩ Eᶜ} : Finset (Set Y)) := fun S hS ↦ by
    rw [Finpartition.parts_inf] at hS
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hS).2 with ⟨⟨A, B⟩, hAB, rfl⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rcases parts_bipartition_subset_local C hA with rfl | rfl <;>
      rcases parts_bipartition_subset_local E hB with rfl | rfl <;> simp [Set.sdiff_eq,
        Set.inter_comm]
  have hPQ_le : partitionEntropy μ (Finpartition.bipartition C ⊓ Finpartition.bipartition E) ≤
      Real.negMulLog (μ.real (C ∩ E)) + Real.negMulLog (μ.real (C \ E)) +
        Real.negMulLog (μ.real (E \ C)) + Real.negMulLog (μ.real (Cᶜ ∩ Eᶜ)) := by
    rw [partitionEntropy_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hparts_sub fun _ _ _ ↦ hf_nn _).trans ?_
    have h1 := hsum_ins (C ∩ E) {C \ E, E \ C, Cᶜ ∩ Eᶜ}
    have h2 := hsum_ins (C \ E) {E \ C, Cᶜ ∩ Eᶜ}
    have h3 := hsum_ins (E \ C) {Cᶜ ∩ Eᶜ}; simp only [Finset.sum_singleton] at h3; linarith
  have hQ_eq : partitionEntropy μ (Finpartition.bipartition E) =
      Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ) := by
    have hne : E ≠ Eᶜ := fun h ↦ by
      have hu : (Set.univ : Set Y) = ∅ := by
        ext x; simp only [Set.mem_univ, Set.mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ E
        · exact fun _ ↦ (Set.ext_iff.mp h x).mp hx hx
        · exact fun _ ↦ hx ((Set.ext_iff.mp h x).mpr hx)
      exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (hu ▸ measure_empty))
    rw [partitionEntropy_def, Finpartition.parts_bipartition, Set.bot_eq_empty]
    by_cases h0 : (∅ : Set Y) ∈ ({E, Eᶜ} : Finset (Set Y))
    · have hsum := Finset.add_sum_erase ({E, Eᶜ} : Finset (Set Y))
        (fun A ↦ Real.negMulLog (μ.real A)) h0
      rw [measureReal_empty, Real.negMulLog_zero, zero_add, Finset.sum_pair hne] at hsum
      exact hsum
    · rw [Finset.erase_eq_of_notMem h0, Finset.sum_pair hne]
  have hE_split : μ.real (C ∩ E) + μ.real (E \ C) = μ.real E := by
    rw [Set.inter_comm C E, measureReal_inter_add_sdiff hC]
  have hEc_split : μ.real (Cᶜ ∩ Eᶜ) + μ.real (C \ E) = μ.real Eᶜ := by
    rw [Set.inter_comm Cᶜ Eᶜ, show C \ E = Eᶜ \ Cᶜ from by ext; simp [and_comm],
      measureReal_inter_add_sdiff hC.compl]
  have h1 := negMulLog_sub_add_le (u := μ.real (C ∩ E)) (v := μ.real (E \ C)) measureReal_nonneg
    measureReal_nonneg (hE_split ▸
      (measureReal_mono (Set.subset_univ E)).trans_eq (by simp [Measure.real]))
  have h2 := negMulLog_sub_add_le (u := μ.real (Cᶜ ∩ Eᶜ)) (v := μ.real (C \ E)) measureReal_nonneg
    measureReal_nonneg (hEc_split ▸
      (measureReal_mono (Set.subset_univ Eᶜ)).trans_eq (by simp [Measure.real]))
  have hm1 : μ.real (E \ C) ≤ μ.real (C ∆ E) := measureReal_mono fun _ hx ↦ Or.inr hx
  have hm2 : μ.real (C \ E) ≤ μ.real (C ∆ E) := measureReal_mono fun _ hx ↦ Or.inl hx
  rw [hE_split] at h1; rw [hEc_split] at h2; rw [condPartitionEntropy_def, hQ_eq]; linarith

private lemma condPartitionEntropy_le_sum_bipartition {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] (P R : Finpartition (Set.univ : Set Y))
    (hP : ∀ C ∈ P.parts, MeasurableSet C) (hR : ∀ B ∈ R.parts, MeasurableSet B) :
    condPartitionEntropy μ P R ≤
      ∑ C ∈ P.parts, condPartitionEntropy μ (Finpartition.bipartition C) R := by
  classical
  have hind : ∀ S ⊆ P.parts, ∃ F : Finpartition (Set.univ : Set Y),
      (∀ A ∈ F.parts, MeasurableSet A) ∧ (∀ C ∈ S, F ≤ Finpartition.bipartition C) ∧
      condPartitionEntropy μ F R ≤
        ∑ C ∈ S, condPartitionEntropy μ (Finpartition.bipartition C) R := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; exact ⟨⊤, fun _ hA ↦ (Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hA)) ▸ .univ,
        fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [condPartitionEntropy_def]⟩
    | @insert C S hCS ih =>
      intro hS; obtain ⟨F, hF_m, hF_le, hF_ent⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert C S) hS)
      have hCb : ∀ A ∈ (Finpartition.bipartition C).parts, MeasurableSet A := fun _ ↦
        Finpartition.measurableSet_of_mem_bipartition (hP C (hS (Finset.mem_insert_self C S)))
      refine ⟨Finpartition.bipartition C ⊓ F,
        fun _ ↦ Finpartition.measurableSet_of_mem_inf hCb hF_m,
        fun D hD ↦ (Finset.mem_insert.mp hD).elim (fun h ↦ h ▸ inf_le_left)
          (fun h ↦ inf_le_right.trans (hF_le D h)), ?_⟩
      rw [Finset.sum_insert hCS]
      exact (condPartitionEntropy_inf_le_add hCb hF_m hR).trans (add_le_add le_rfl hF_ent)
  obtain ⟨F, hF_m, hF_le, hF_ent⟩ := hind P.parts Finset.Subset.rfl
  have hFP : F ≤ P := fun A hA ↦ by
    obtain ⟨x, hxA⟩ := Set.nonempty_iff_ne_empty.mpr (F.ne_bot hA)
    have huniv : (⋃ C ∈ P.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
    obtain ⟨D, hD, hAD⟩ := hF_le C hC hA
    rcases parts_bipartition_subset_local C hD with hDC | hDC
    · exact ⟨C, hC, hDC ▸ hAD⟩
    · exact absurd hxC ((hDC ▸ hAD) hxA)
  exact (sub_le_sub_right (partitionEntropy_anti (fun _ ↦
    Finpartition.measurableSet_of_mem_inf hF_m hR) (inf_le_inf_right R hFP)) _).trans
    (by simpa only [condPartitionEntropy_def] using hF_ent)

private lemma rect_proj_dichotomy {Y Z : Type*} (R : Finpartition (Set.univ : Set Y))
    (π : Y → Z) (P₀ : Finpartition (Set.univ : Set Z)) (z : Set Z)
    (hRP : R ≤ P₀.preimage π) (hPz : P₀ ≤ Finpartition.bipartition z) :
    ∀ B ∈ R.parts, B ⊆ π ⁻¹' z ∨ Disjoint B (π ⁻¹' z) := fun B hB ↦ by
  obtain ⟨D, hD, hBD⟩ := (hRP.trans (Finpartition.preimage_mono hPz π)) hB
  obtain ⟨_, D₀, hD₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
  rcases parts_bipartition_subset_local z hD₀ with rfl | rfl
  · exact Or.inl hBD
  · rw [Set.preimage_compl] at hBD; exact Or.inr (Set.subset_compl_iff_disjoint_right.mp hBD)

private lemma exists_rect_approx_condPartitionEntropy_lt {μ : Measure (Ω × X)}
    [IsProbabilityMeasure μ] {γ : Finpartition (Set.univ : Set (Ω × X))}
    (hγ : ∀ C ∈ γ.parts, MeasurableSet C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (β₀ : Finpartition (Set.univ : Set Ω)) (α : Finpartition (Set.univ : Set X)),
      (∀ B ∈ β₀.parts, MeasurableSet B) ∧ (∀ A ∈ α.parts, MeasurableSet A) ∧
      condPartitionEntropy μ γ (β₀.preimage Prod.fst ⊓ α.preimage Prod.snd) < ε := by
  classical
  let 𝒞 : Set (Set (Ω × X)) := {E | ∃ s : Finset (Set Ω × Set X),
    (∀ p ∈ s, MeasurableSet p.1 ∧ MeasurableSet p.2) ∧ E = ⋃ p ∈ s, p.1 ×ˢ p.2}
  have hsdiff_rect : ∀ E ∈ 𝒞, ∀ U V, MeasurableSet U → MeasurableSet V → E \ (U ×ˢ V) ∈ 𝒞 := by
    rintro E ⟨s, hs, rfl⟩ U V hU hV
    refine ⟨s.biUnion fun p ↦ {(p.1 \ U, p.2), (p.1 ∩ U, p.2 \ V)}, fun q hq ↦ ?_, ?_⟩
    · obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      rcases Finset.mem_insert.mp hqp with rfl | hq2
      · exact ⟨(hs p hp).1.diff hU, (hs p hp).2⟩
      · rw [Finset.mem_singleton.mp hq2]; exact ⟨(hs p hp).1.inter hU, (hs p hp).2.diff hV⟩
    · ext ⟨ω, x⟩; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_prod, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨p, hp, h1, h2⟩, hnot⟩
        by_cases hω : ω ∈ U
        · exact ⟨_, ⟨p, hp, .inr rfl⟩, ⟨h1, hω⟩, h2, fun hx ↦ hnot ⟨hω, hx⟩⟩
        · exact ⟨_, ⟨p, hp, .inl rfl⟩, ⟨h1, hω⟩, h2⟩
      · rintro ⟨_, ⟨p, hp, hq⟩, hq'⟩
        rcases hq with rfl | rfl
        · exact ⟨⟨p, hp, hq'.1.1, hq'.2⟩, fun h ↦ hq'.1.2 h.1⟩
        · exact ⟨⟨p, hp, hq'.1.1, hq'.2.1⟩, fun h ↦ hq'.2.2 h.2⟩
  have hC_ring : IsSetRing 𝒞 :=
    { empty_mem := ⟨∅, by simp⟩
      union_mem := by
        rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
        refine ⟨s₁ ∪ s₂, fun p hp ↦ (Finset.mem_union.mp hp).elim (hs₁ p) (hs₂ p), ?_⟩
        ext; simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_union, or_and_right,
          exists_or]
      sdiff_mem := by
        rintro E₁ _ hE₁ ⟨s₂, hs₂, rfl⟩; induction s₂ using Finset.induction_on generalizing E₁ with
        | empty => simpa using hE₁ | @insert p s₂ _ ih =>
          rw [show E₁ \ (⋃ q ∈ insert p s₂, q.1 ×ˢ q.2) =
            (E₁ \ ⋃ q ∈ s₂, q.1 ×ˢ q.2) \ (p.1 ×ˢ p.2) by ext; simp; tauto]
          have hp := hs₂ p (Finset.mem_insert_self p s₂)
          exact hsdiff_rect _ (ih hE₁ fun q hq ↦ hs₂ q (Finset.mem_insert_of_mem hq))
            p.1 p.2 hp.1 hp.2 }
  have hC_cov : ∃ D : Set (Set (Ω × X)), D.Countable ∧ D ⊆ 𝒞 ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ⟨{(Set.univ, Set.univ)},
      fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact ⟨.univ, .univ⟩, by ext; simp⟩, by simp⟩
  have hm_prod : (inferInstance : MeasurableSpace (Ω × X)) = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨s, hs, hE⟩ ↦ hE ▸
      Finset.measurableSet_biUnion s fun p hp ↦ (hs p hp).1.prod (hs p hp).2)
    rw [← generateFrom_prod]; refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, V, hV, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom
      ⟨{(U, V)}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact ⟨hU, hV⟩, by ext; simp⟩
  have huniv_ne : (Set.univ : Set (Ω × X)) ≠ ⊥ := fun h ↦ one_ne_zero
    ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : (0 : ℝ) < γ.parts.card := Nat.cast_pos.mpr (γ.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / γ.parts.card; have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 4) (by positivity)
  let δ : ℝ := min (ε' / 4) δ₁
  choose E_approx hE_C hE_lt using fun C : γ.parts ↦
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hm_prod (hγ C.1 C.2)
      (ENNReal.ofReal_pos.mpr (lt_min (div_pos hε' four_pos) hδ₁) : 0 < ENNReal.ofReal δ)
  choose s hs_meas hs_eq using hE_C
  obtain ⟨β₀, hβ₀, hβ₀_le⟩ := exists_commonRefinement_bipartition
    (γ.parts.attach.biUnion fun C ↦ (s C).image Prod.fst) fun U hU ↦ by
      obtain ⟨C, _, hUC⟩ := Finset.mem_biUnion.mp hU
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hUC; exact (hs_meas C p hp).1
  obtain ⟨α, hα, hα_le⟩ := exists_commonRefinement_bipartition
    (γ.parts.attach.biUnion fun C ↦ (s C).image Prod.snd) fun V hV ↦ by
      obtain ⟨C, _, hVC⟩ := Finset.mem_biUnion.mp hV
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hVC; exact (hs_meas C p hp).2
  let R := β₀.preimage Prod.fst ⊓ α.preimage Prod.snd
  have hR_meas : ∀ B ∈ R.parts, MeasurableSet B := fun _ ↦ Finpartition.measurableSet_of_mem_inf
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ₀ measurable_fst)
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd)
  have hR_le_E (C : γ.parts) : R ≤ Finpartition.bipartition (E_approx C) := fun B hB ↦ by
    have hrect (p : Set Ω × Set X) (hp : p ∈ s C) : B ⊆ p.1 ×ˢ p.2 ∨ Disjoint B (p.1 ×ˢ p.2) := by
      have hm1 : p.1 ∈ γ.parts.attach.biUnion fun D ↦ (s D).image Prod.fst :=
        Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hp⟩
      have hm2 : p.2 ∈ γ.parts.attach.biUnion fun D ↦ (s D).image Prod.snd :=
        Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hp⟩
      rcases rect_proj_dichotomy R Prod.fst β₀ p.1 inf_le_left (hβ₀_le p.1 hm1) B hB with h1 | h1
      · rcases rect_proj_dichotomy R Prod.snd α p.2 inf_le_right (hα_le p.2 hm2) B hB with h2 | h2
        · exact Or.inl fun x hx ↦ ⟨h1 hx, h2 hx⟩
        · exact Or.inr (h2.mono_right fun _ hx ↦ hx.2)
      · exact Or.inr (h1.mono_right fun _ hx ↦ hx.1)
    by_cases hex : ∃ p ∈ s C, B ⊆ p.1 ×ˢ p.2
    · obtain ⟨p, hp, hBp⟩ := hex
      have hBE : B ⊆ E_approx C := hBp.trans ((hs_eq C) ▸
        Set.subset_biUnion_of_mem (u := fun q : Set Ω × Set X ↦ q.1 ×ˢ q.2) hp)
      exact ⟨E_approx C, Finpartition.mem_bipartition_of_ne_bot (Set.nonempty_iff_ne_empty.mp
        ((Set.nonempty_iff_ne_empty.mpr (R.ne_bot hB)).mono hBE)), hBE⟩
    · push Not at hex
      have hBEc : B ⊆ (E_approx C)ᶜ := by
        rw [hs_eq C, Set.subset_compl_iff_disjoint_right]
        exact Set.disjoint_iUnion₂_right.mpr fun p hp ↦ (hrect p hp).resolve_left (hex p hp)
      exact ⟨(E_approx C)ᶜ,
        (Finpartition.parts_bipartition (E_approx C)).symm ▸ Finset.mem_erase.mpr
        ⟨Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr (R.ne_bot hB)).mono hBEc),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hBEc⟩
  refine ⟨β₀, α, hβ₀, hα, (condPartitionEntropy_le_sum_bipartition γ R hγ hR_meas).trans_lt ?_⟩
  have hlt_each (C : γ.parts) : condPartitionEntropy μ (Finpartition.bipartition C.1) R < ε' := by
    have hle := (condPartitionEntropy_mono_right
      (fun _ ↦ Finpartition.measurableSet_of_mem_bipartition (hγ C.1 C.2)) hR_meas
      (hR_le_E C)).trans (condPartitionEntropy_bipartition_le_self (μ := μ) (hγ C.1 C.2))
    have hdiff_lt : μ.real (C.1 ∆ E_approx C) < δ := by
      rw [symmDiff_comm]; exact ENNReal.toReal_lt_of_lt_ofReal (hE_lt C)
    have hnml {S : Set (Ω × X)} (hS : S ⊆ C.1 ∆ E_approx C) :
        Real.negMulLog (μ.real S) < ε' / 4 := by
      have hd := hη (x := μ.real S) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono (μ := μ) hS).trans_lt hdiff_lt).trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    have h1 := hnml (S := C.1 \ E_approx C) fun _ hx ↦ Or.inl hx
    have h2 := hnml (S := E_approx C \ C.1) fun _ hx ↦ Or.inr hx
    have hq : μ.real (C.1 ∆ E_approx C) < ε' / 4 := hdiff_lt.trans_le (min_le_left _ _)
    linarith
  rw [← Finset.sum_coe_sort γ.parts]; obtain ⟨C₀, hC₀⟩ := γ.parts_nonempty huniv_ne
  exact (Finset.sum_lt_sum (fun C _ ↦ (hlt_each C).le)
    ⟨⟨C₀, hC₀⟩, Finset.mem_univ _, hlt_each ⟨C₀, hC₀⟩⟩).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne'])

private lemma base_approx_term_le {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    (m₁ mβ : MeasurableSpace (Ω × X)) (hmβ_le : mβ ≤ m₁) (hm₁ : m₁ ≤ instΩ.prod instX)
    {M : ℕ} {η δ₀ : ℝ} (h2M_lt : 2 / (M : ℝ) < η)
    (hη_uc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist x y < η → dist (Real.negMulLog x) (Real.negMulLog y) < δ₀)
    {A : Set (Ω × X)} (hA : Ω × X → ℝ)
    (hhA_ae : hA =ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁]) (u : Ω × X → ℝ)
    (hu_sm : StronglyMeasurable[mβ] u) (hu_int : Integrable u μ)
    (hdiff_u : ∀ p, |hA p - u p| ≤ 1 / (M : ℝ)) :
    ∫ p, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | mβ] p) ∂μ ≤
      ∫ p, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] p) ∂μ + δ₀ := by
  have hhA_int : Integrable hA μ := integrable_condExp.congr hhA_ae.symm
  have hcond_u : μ[u | mβ] = u := condExp_of_stronglyMeasurable (hmβ_le.trans hm₁) hu_sm hu_int
  have hcond_diff : ∀ᵐ p ∂μ, |μ[hA | mβ] p - u p| ≤ 1 / (M : ℝ) := by
    have h1 := condExp_mono hhA_int (hu_int.add (integrable_const (1 / (M : ℝ))))
      (Filter.Eventually.of_forall fun p ↦ by dsimp; linarith [(abs_le.mp (hdiff_u p)).2]) (m := mβ)
    have h2 := condExp_mono (hu_int.sub (integrable_const (1 / (M : ℝ)))) hhA_int
      (Filter.Eventually.of_forall fun p ↦ by dsimp; linarith [(abs_le.mp (hdiff_u p)).1]) (m := mβ)
    filter_upwards [h1, h2, condExp_add hu_int (integrable_const (1 / (M : ℝ))) mβ,
      condExp_sub hu_int (integrable_const (1 / (M : ℝ))) mβ] with p hp1 hp2 ha hs
    rw [condExp_const (hmβ_le.trans hm₁), hcond_u] at ha hs
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs
    exact abs_le.mpr ⟨by linarith [hs.symm.trans_le hp2], by linarith [hp1.trans_eq ha]⟩
  have htower : μ[A.indicator (fun _ ↦ (1 : ℝ)) | mβ] =ᵐ[μ] μ[hA | mβ] :=
    (condExp_condExp_of_le hmβ_le hm₁).symm.trans (condExp_congr_ae hhA_ae.symm)
  have hclose : ∀ᵐ p ∂μ, |Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | mβ] p) -
      Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] p)| < δ₀ := by
    filter_upwards [ae_mem_Icc_condExp_indicator μ mβ A,
      ae_mem_Icc_condExp_indicator μ m₁ A, hcond_diff, htower, hhA_ae] with p hpβ hp₁ hcd htw hae
    have h2M : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    have hdist : dist (μ[A.indicator (fun _ ↦ (1 : ℝ)) | mβ] p)
        (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] p) < η := by
      rw [htw, ← hae, Real.dist_eq]
      exact ((abs_sub_le (μ[hA | mβ] p) (u p) (hA p)).trans (add_le_add hcd
        ((abs_sub_comm (u p) (hA p)).trans_le (hdiff_u p)))).trans_lt (by linarith)
    simpa [Real.dist_eq] using hη_uc _ hpβ _ hp₁ hdist
  have hint1 := integrable_negMulLog_condExp_indicator (μ := μ) (hmβ_le.trans hm₁) (A := A)
  have hint2 := integrable_negMulLog_condExp_indicator (μ := μ) hm₁ (A := A)
  exact (integral_mono_ae hint1 (hint2.add (integrable_const δ₀))
    (hclose.mono fun p hp ↦ by dsimp; linarith [(abs_lt.mp hp).2])).trans_eq (by
      change ∫ p, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₁] p) + δ₀ ∂μ = _
      rw [integral_add hint2 (integrable_const δ₀), integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul])

private lemma exists_base_approx_condPartitionEntropy_le {μ : Measure (Ω × X)}
    [IsProbabilityMeasure μ] {Q : Finpartition (Set.univ : Set (Ω × X))}
    (hQ : ∀ A ∈ Q.parts, MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₁ : Finpartition (Set.univ : Set Ω), (∀ B ∈ β₁.parts, MeasurableSet B) ∧
      condPartitionEntropy μ Q (β₁.preimage Prod.fst) ≤
        condSubalgebraEntropy μ Q (MeasurableSpace.comap Prod.fst instΩ) + δ := by
  classical
  have hm₁ : MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ ≤ instΩ.prod instX :=
    measurable_fst.comap_le
  have huniv_ne : (Set.univ : Set (Ω × X)) ≠ ⊥ := fun h ↦ one_ne_zero
    ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hne_prod : Nonempty (Ω × X) := by
    by_contra h; rw [not_nonempty_iff] at h; exact huniv_ne (Set.univ_eq_empty_iff.mpr h)
  let x₀ : X := hne_prod.some.2
  have hcard_pos : (0 : ℝ) < Q.parts.card := Nat.cast_pos.mpr (Q.parts_nonempty huniv_ne).card_pos
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      Real.continuous_negMulLog.continuousOn) (δ / Q.parts.card) (div_pos hδ hcard_pos)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 / η)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hM0 ↦ by
    simp [hM0] at hM_gt; linarith [div_pos two_pos hη])
  have h2M_lt : 2 / (M : ℝ) < η :=
    (div_lt_iff₀ hM_real).mpr (((div_lt_iff₀ hη).mp hM_gt).trans_eq (mul_comm _ _))
  let I : Fin (M + 1) → Set ℝ := fun j ↦ Set.Ico ((j : ℝ) / M) (((j : ℝ) + 1) / M)
  have hI_cov (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : ∃ j : Fin (M + 1), y ∈ I j := by
    have hyM : 0 ≤ y * M := mul_nonneg hy.1 hM_real.le
    exact ⟨⟨Nat.floor (y * M), (Nat.floor_lt hyM).mpr (by
      push_cast; linarith [mul_le_of_le_one_left hM_real.le hy.2])⟩,
      (div_le_iff₀ hM_real).mpr (Nat.floor_le hyM),
        (lt_div_iff₀ hM_real).mpr (Nat.lt_floor_add_one _)⟩
  let hA : Set (Ω × X) → Ω × X → ℝ := fun A p ↦
    max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ] p))
  have hhA_meas (A : Set (Ω × X)) :
      Measurable[MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ] (hA A) :=
    measurable_const.max (measurable_const.min
      (stronglyMeasurable_condExp (m := MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ)
        (μ := μ) (f := A.indicator (fun _ ↦ (1 : ℝ)))).measurable)
  have hhA_Icc (A : Set (Ω × X)) (p : Ω × X) : hA A p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  choose T hT_meas hT_eq using fun (A : Q.parts) (j : Fin (M + 1)) ↦
    hhA_meas A.1 (measurableSet_Ico : MeasurableSet (I j))
  obtain ⟨β₁, hβ₁, hβ₁_le⟩ := exists_commonRefinement_bipartition
    ((Q.parts.attach ×ˢ Finset.univ).image fun p ↦ T p.1 p.2)
    fun S hS ↦ by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS; exact hT_meas p.1 p.2
  refine ⟨β₁, hβ₁, ?_⟩
  have hmβ_le : MeasurableSpace.generateFrom
      ((β₁.preimage (Prod.fst : Ω × X → Ω)).parts : Set (Set (Ω × X))) ≤
      MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ :=
    MeasurableSpace.generateFrom_le fun S hS ↦ by
      obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hS; exact ⟨B, hβ₁ B hB, rfl⟩
  rw [← condSubalgebraEntropy_generateFrom_parts hQ
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ₁ measurable_fst),
    condSubalgebraEntropy_def, condSubalgebraEntropy_def]
  have hterm_le (A : Set (Ω × X)) (hA_mem : A ∈ Q.parts) :
      ∫ p, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.generateFrom
            ((β₁.preimage (Prod.fst : Ω × X → Ω)).parts : Set (Set (Ω × X)))] p) ∂μ ≤
        ∫ p, Real.negMulLog (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ] p) ∂μ + δ / Q.parts.card := by
    let c (B : Set Ω) : ℝ :=
      if hB : B ∈ β₁.parts then hA A ((Set.nonempty_iff_ne_empty.mpr (β₁.ne_bot hB)).some,
        x₀) else 0
    let u (p : Ω × X) : ℝ := ∑ B ∈ β₁.parts, (Prod.fst ⁻¹' B).indicator (fun _ ↦ c B) p
    have hu_sm : StronglyMeasurable[MeasurableSpace.generateFrom
        ((β₁.preimage (Prod.fst : Ω × X → Ω)).parts : Set (Set (Ω × X)))] u := by
      rw [show u = ∑ B ∈ β₁.parts, ((Prod.fst : Ω × X → Ω) ⁻¹' B).indicator (fun _ ↦ c B) from by
        ext p; simp [u]]
      refine Finset.stronglyMeasurable_sum β₁.parts fun B hB ↦ ?_
      by_cases hne : (Prod.fst : Ω × X → Ω) ⁻¹' B = ∅
      · rw [hne, Set.indicator_empty]; exact stronglyMeasurable_zero
      · exact stronglyMeasurable_const.indicator (MeasurableSpace.measurableSet_generateFrom
          (Finpartition.mem_parts_preimage_iff.mpr ⟨hne, B, hB, rfl⟩))
    have hu_part (p : Ω × X) : ∃ B₀ ∈ β₁.parts, p.1 ∈ B₀ ∧ u p = c B₀ := by
      have huniv : (⋃ B ∈ β₁.parts, B) = Set.univ := by
        simpa [sup_id_set_eq_sUnion] using β₁.sup_parts
      obtain ⟨B₀, hB₀, hpB₀⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ p.1)
      refine ⟨B₀, hB₀, hpB₀, (Finset.sum_eq_single_of_mem B₀ hB₀
        (f := fun B' ↦ ((Prod.fst : Ω × X → Ω) ⁻¹' B').indicator (fun _ ↦ c B') p)
        (fun B' hB' hne ↦ Set.indicator_of_notMem (fun hp' : p ∈ (Prod.fst : Ω × X → Ω) ⁻¹' B' ↦
          Set.disjoint_left.mp (β₁.disjoint hB₀ hB' hne.symm) hpB₀ hp') _)).trans
        (Set.indicator_of_mem (s := (Prod.fst : Ω × X → Ω) ⁻¹' B₀) hpB₀ _)⟩
    have hu_int : Integrable u μ := (integrable_const (1 : ℝ)).mono'
      (hu_sm.mono (hmβ_le.trans hm₁)).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        obtain ⟨B₀, hB₀, _, hu_eq⟩ := hu_part p
        have hc := hhA_Icc A ((Set.nonempty_iff_ne_empty.mpr (β₁.ne_bot hB₀)).some, x₀)
        rw [hu_eq, Real.norm_eq_abs]; dsimp [c]
        simp only [hB₀, dite_true, abs_of_nonneg hc.1]; exact hc.2)
    have hdiff_u (p : Ω × X) : |hA A p - u p| ≤ 1 / (M : ℝ) := by
      obtain ⟨B₀, hB₀, hpB₀, hu_eq⟩ := hu_part p
      rw [hu_eq]; dsimp only [c]; simp only [hB₀, dite_true]
      let ω₀ := (Set.nonempty_iff_ne_empty.mpr (β₁.ne_bot hB₀)).some
      have hω₀ : ω₀ ∈ B₀ := (Set.nonempty_iff_ne_empty.mpr (β₁.ne_bot hB₀)).some_mem
      obtain ⟨j, hj⟩ := hI_cov (hA A (ω₀, x₀)) (hhA_Icc A _)
      have hω₀_T : ω₀ ∈ T ⟨A, hA_mem⟩ j := by
        change (ω₀, x₀) ∈ Prod.fst ⁻¹' T ⟨A, hA_mem⟩ j; rw [hT_eq]; exact hj
      obtain ⟨D, hD, hBD⟩ := hβ₁_le (T ⟨A, hA_mem⟩ j) (Finset.mem_image.mpr ⟨(⟨A, hA_mem⟩, j),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩) hB₀
      have hB₀_sub : B₀ ⊆ T ⟨A, hA_mem⟩ j := (parts_bipartition_subset_local _ hD).elim
        (fun h ↦ h ▸ hBD) (fun h ↦ absurd hω₀_T (h ▸ hBD <| hω₀))
      have hp_I : hA A p ∈ I j := by
        change p ∈ hA A ⁻¹' I j; rw [← hT_eq ⟨A, hA_mem⟩ j]; exact hB₀_sub hpB₀
      rw [abs_le]; constructor <;>
        linarith [hj.1, hj.2, hp_I.1, hp_I.2, show ((j : ℝ) + 1) / M - (j : ℝ) / M = 1 / M by ring]
    exact base_approx_term_le _ _ hmβ_le hm₁ h2M_lt hη_uc (hA A)
      ((ae_mem_Icc_condExp_indicator μ (MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ)
        A).mono fun p hp ↦ by
        dsimp only [hA]; rw [min_eq_right hp.2, max_eq_right hp.1]) u hu_sm hu_int hdiff_u
  exact (Finset.sum_le_sum hterm_le).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'])

private lemma abramovRohlin_block_bound {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {Θ : Ω × X → Ω × X} (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) {α : Finpartition (Set.univ : Set X)}
    {β : Finpartition (Set.univ : Set Ω)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    (hβ : ∀ B ∈ β.parts, MeasurableSet B) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    condPartitionEntropy μ ((α.preimage Prod.snd).dynamicalRefinement Θ (k * N))
        ((β.dynamicalRefinement θ (k * N)).preimage Prod.fst) ≤
      (k : ℝ) * condPartitionEntropy μ ((α.preimage Prod.snd).dynamicalRefinement Θ N)
        (β.preimage Prod.fst) := by
  let α' := α.preimage (Prod.snd : Ω × X → X); let β' := β.preimage (Prod.fst : Ω × X → Ω)
  let Q := α'.dynamicalRefinement Θ N
  let R := (β.dynamicalRefinement θ (k * N)).preimage (Prod.fst : Ω × X → Ω)
  have hα' : ∀ A ∈ α'.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd
  have hβ' : ∀ B ∈ β'.parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ measurable_fst
  have hQ : ∀ A ∈ Q.parts, MeasurableSet A :=
    fun _ ↦ α'.measurableSet_of_mem_dynamicalRefinement hα' hΘ.measurable N
  have hR : ∀ B ∈ R.parts, MeasurableSet B := fun _ ↦ Finpartition.measurableSet_of_mem_preimage
    (fun _ ↦ β.measurableSet_of_mem_dynamicalRefinement hβ hθ (k * N)) measurable_fst
  rw [← dynamicalRefinement_iterate_mul_local α' Θ N k]
  have hstep : ∀ m ≤ k, condPartitionEntropy μ (Q.dynamicalRefinement (Θ^[N]) m) R ≤
      (m : ℝ) * condPartitionEntropy μ Q β' := fun m ↦ by
    induction m with | zero => intro _; simp [condPartitionEntropy_def] | succ m ih =>
      intro hm; rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hQpre : ∀ A ∈ (Q.preimage ((Θ^[N])^[m])).parts, MeasurableSet A :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ ((hΘ.iterate N).iterate m).measurable
      have h_j : R ≤ β'.preimage ((Θ^[N])^[m]) := by
        have hcomp : Prod.fst ∘ (Θ^[N])^[m] = θ^[N * m] ∘ Prod.fst :=
          Function.iterate_mul Θ N m ▸ iterate_semiconj_comp hfst (N * m)
        change (β.dynamicalRefinement θ (k * N)).preimage Prod.fst ≤
          (β.preimage Prod.fst).preimage ((Θ^[N])^[m])
        rw [← Finpartition.preimage_comp, hcomp, Finpartition.preimage_comp]
        exact Finpartition.preimage_mono (dynamicalRefinement_le_preimage_iterate_local β θ
          (Nat.mul_comm k N ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_succ_le hm) hN)) Prod.fst
      have hterm2 : condPartitionEntropy μ (Q.preimage ((Θ^[N])^[m])) R ≤
          condPartitionEntropy μ Q β' := (condPartitionEntropy_mono_right hQpre hR h_j).trans_eq (by
        rw [← Function.iterate_mul Θ N m, condPartitionEntropy_def, condPartitionEntropy_def,
          ← Finpartition.preimage_inf, (hΘ.iterate (N * m)).partitionEntropy_preimage
            (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQ hβ'),
          (hΘ.iterate (N * m)).partitionEntropy_preimage hβ'])
      exact (condPartitionEntropy_inf_le_add
        (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ (hΘ.iterate N).measurable m)
        hQpre hR).trans (add_le_add (ih (Nat.le_of_succ_le hm)) hterm2)
  exact hstep k le_rfl

private lemma abramovRohlin_split_eq {μ : Measure (Ω × X)} {θ : Ω → Ω} {Θ : Ω × X → Ω × X}
    (hθ : Measurable θ) (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst)
    {β : Finpartition (Set.univ : Set Ω)} (hβ : ∀ B ∈ β.parts, MeasurableSet B)
    (α : Finpartition (Set.univ : Set X)) (n : ℕ) :
    partitionEntropy μ ((β.preimage Prod.fst ⊓ α.preimage Prod.snd).dynamicalRefinement Θ n) =
      partitionEntropy (μ.map Prod.fst) (β.dynamicalRefinement θ n) + condPartitionEntropy μ
        ((α.preimage Prod.snd).dynamicalRefinement Θ n)
        ((β.dynamicalRefinement θ n).preimage Prod.fst) := by
  have hfst_mp : MeasurePreserving Prod.fst μ (μ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  rw [dynamicalRefinement_inf_distrib, preimage_dynamicalRefinement_semiconj_local hfst β n,
    inf_comm, partitionEntropy_inf_eq_add_condPartitionEntropy,
    hfst_mp.partitionEntropy_preimage
      (fun _ ↦ β.measurableSet_of_mem_dynamicalRefinement hβ hθ n)]

private lemma abramovRohlin_lower {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {Θ : Ω × X → Ω × X} (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) :
    kolmogorovSinaiEntropy θ (μ.map Prod.fst) + fiberKolmogorovSinaiEntropy Θ μ ≤
      kolmogorovSinaiEntropy Θ μ := by
  let ν := μ.map Prod.fst
  have hν : MeasurePreserving θ ν ν := measurePreserving_base_marginal hθ hΘ hfst
  have hfst_mp : MeasurePreserving Prod.fst μ ν := ⟨measurable_fst, rfl⟩
  have hpair (β : Finpartition (Set.univ : Set Ω)) (hβ : ∀ B ∈ β.parts, MeasurableSet B)
      (α : Finpartition (Set.univ : Set X)) (hα : ∀ A ∈ α.parts, MeasurableSet A) :
      ENNReal.ofReal (dynamicalPartitionEntropy θ ν β) +
        ENNReal.ofReal (fiberPartitionEntropy Θ μ α) ≤ kolmogorovSinaiEntropy Θ μ := by
    let β' := β.preimage (Prod.fst : Ω × X → Ω); let α' := α.preimage (Prod.snd : Ω × X → X)
    have hβ' : ∀ B ∈ β'.parts, MeasurableSet B :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ measurable_fst
    have hα' : ∀ A ∈ α'.parts, MeasurableSet A :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd
    have hpart_le : dynamicalPartitionEntropy θ ν β + fiberPartitionEntropy Θ μ α ≤
        dynamicalPartitionEntropy Θ μ (β' ⊓ α') := by
      refine le_of_tendsto_of_tendsto ((hν.tendsto_partitionEntropy_div hβ).add
        (tendsto_condSubalgebraEntropy_div hθ hΘ hfst hα))
        (hΘ.tendsto_partitionEntropy_div (fun _ ↦ Finpartition.measurableSet_of_mem_inf hβ' hα'))
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      dsimp only; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hβn : ∀ B ∈ (β.dynamicalRefinement θ n).parts, MeasurableSet B :=
        fun _ ↦ β.measurableSet_of_mem_dynamicalRefinement hβ hθ n
      have hm_sub : MeasurableSpace.generateFrom (((β.dynamicalRefinement θ n).preimage
          (Prod.fst : Ω × X → Ω)).parts : Set (Set (Ω × X))) ≤
          MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ :=
        MeasurableSpace.generateFrom_le fun S hS ↦ by
          obtain ⟨_, B, hB, rfl⟩ :=
            Finpartition.mem_parts_preimage_iff.mp hS; exact ⟨B, hβn B hB, rfl⟩
      have hcond_le := (condSubalgebraEntropy_anti hm_sub measurable_fst.comap_le).trans_eq
        (condSubalgebraEntropy_generateFrom_parts (μ := μ)
          (fun _ ↦ α'.measurableSet_of_mem_dynamicalRefinement hα' hΘ.measurable n)
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβn measurable_fst))
      rw [abramovRohlin_split_eq hθ hfst hβ α n, add_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hcond_le hn_pos.le)
    rw [← ENNReal.ofReal_add (dynamicalPartitionEntropy_nonneg θ β)
      (fiberPartitionEntropy_nonneg Θ μ α), kolmogorovSinaiEntropy_def]
    exact (ENNReal.ofReal_le_ofReal hpart_le).trans (le_iSup_of_le (β' ⊓ α')
      (le_iSup_of_le (fun _ ↦ Finpartition.measurableSet_of_mem_inf hβ' hα') le_rfl))
  have hS1_le : kolmogorovSinaiEntropy θ ν ≤ kolmogorovSinaiEntropy Θ μ :=
    hν.kolmogorovSinaiEntropy_le_of_semiconj hfst_mp (congr_fun hfst)
  by_cases htop : kolmogorovSinaiEntropy Θ μ = ⊤
  · rw [htop]; exact le_top
  have hfib_le : fiberKolmogorovSinaiEntropy Θ μ ≤
      kolmogorovSinaiEntropy Θ μ - kolmogorovSinaiEntropy θ ν := by
    rw [fiberKolmogorovSinaiEntropy_def]; refine iSup₂_le fun α hα ↦ ?_
    have htop_meas : ∀ B ∈ (⊤ : Finpartition (Set.univ : Set Ω)).parts, MeasurableSet B :=
      fun _ hB ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸ .univ
    have hx_le : ENNReal.ofReal (fiberPartitionEntropy Θ μ α) ≤ kolmogorovSinaiEntropy Θ μ :=
      le_add_of_nonneg_left zero_le |>.trans (hpair ⊤ htop_meas α hα)
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top htop hS1_le) ?_
    rw [kolmogorovSinaiEntropy_def]
    exact (add_le_add (iSup₂_le fun β hβ ↦
      ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (hpair β hβ α hα)) le_rfl).trans_eq
      (tsub_add_cancel_of_le hx_le)
  exact (add_le_add le_rfl hfib_le).trans_eq (add_tsub_cancel_of_le hS1_le)

private lemma abramovRohlin_upper {μ : Measure (Ω × X)} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {Θ : Ω × X → Ω × X} (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) :
    kolmogorovSinaiEntropy Θ μ ≤
      kolmogorovSinaiEntropy θ (μ.map Prod.fst) + fiberKolmogorovSinaiEntropy Θ μ := by
  let ν := μ.map Prod.fst
  have hν : MeasurePreserving θ ν ν := measurePreserving_base_marginal hθ hΘ hfst
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun γ hγ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε' : ℝ := ε; have hε' : 0 < ε' := NNReal.coe_pos.mpr hε
  obtain ⟨β₀, α, hβ₀, hα, hγ_lt⟩ :=
    exists_rect_approx_condPartitionEntropy_lt (μ := μ) hγ (by positivity : 0 < ε' / 3)
  obtain ⟨N, hN_ge, hN_lt⟩ : ∃ N ≥ 1, condSubalgebraEntropy μ
      ((α.preimage Prod.snd).dynamicalRefinement Θ N)
      (MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ) / (N : ℝ) <
      fiberPartitionEntropy Θ μ α + ε' / 3 := by
    have hbdd : BddBelow ((fun n : ℕ ↦ condSubalgebraEntropy μ
        ((α.preimage Prod.snd).dynamicalRefinement Θ n)
        (MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ) / (n : ℝ)) '' Set.Ici 1) :=
      ⟨0, fun _ ⟨m, _, h⟩ ↦
        h ▸ div_nonneg (condSubalgebraEntropy_nonneg μ _ _) (Nat.cast_nonneg m)⟩
    obtain ⟨_, ⟨N, hN1, rfl⟩, hN_lt⟩ := (csInf_lt_iff (a := fiberPartitionEntropy Θ μ α + ε' / 3)
      hbdd (Set.image_nonempty.mpr ⟨1, Set.mem_Ici.mpr le_rfl⟩)).mp
      (by rw [← fiberPartitionEntropy_eq]; linarith)
    exact ⟨N, Set.mem_Ici.mp hN1, hN_lt⟩
  let Q := (α.preimage Prod.snd).dynamicalRefinement Θ N
  have hQ : ∀ A ∈ Q.parts, MeasurableSet A := fun _ ↦
    (α.preimage Prod.snd).measurableSet_of_mem_dynamicalRefinement
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd) hΘ.measurable N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge
  obtain ⟨β₁, hβ₁, hβ₁_le⟩ :=
    exists_base_approx_condPartitionEntropy_le (μ := μ) hQ (by positivity : 0 < (N : ℝ) * (ε' / 3))
  let β := β₀ ⊓ β₁; let β' := β.preimage (Prod.fst : Ω × X → Ω)
  let α' := α.preimage (Prod.snd : Ω × X → X)
  have hβ : ∀ B ∈ β.parts, MeasurableSet B := fun _ ↦ Finpartition.measurableSet_of_mem_inf hβ₀ hβ₁
  have hβ' : ∀ B ∈ β'.parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ measurable_fst
  have hba' : ∀ A ∈ (β' ⊓ α').parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hβ'
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα measurable_snd)
  have hQ_β' : condPartitionEntropy μ Q β' ≤
      condSubalgebraEntropy μ Q (MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ) +
        (N : ℝ) * (ε' / 3) :=
    (condPartitionEntropy_mono_right hQ hβ'
      (Finpartition.preimage_mono inf_le_right Prod.fst)).trans hβ₁_le
  have hmain_real : dynamicalPartitionEntropy Θ μ γ ≤
      dynamicalPartitionEntropy θ ν β + fiberPartitionEntropy Θ μ α + ε' := by
    have h1 : dynamicalPartitionEntropy Θ μ γ ≤ dynamicalPartitionEntropy Θ μ (β' ⊓ α') + ε' / 3 :=
      (hΘ.dynamicalPartitionEntropy_le_add hba' hγ).trans (add_le_add le_rfl
        ((condPartitionEntropy_mono_right hγ hba' (inf_le_inf_right _
          (Finpartition.preimage_mono inf_le_left Prod.fst))).trans hγ_lt.le))
    have hmul_top : Tendsto (fun k : ℕ ↦ k * N) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hN_ge) tendsto_id
    have h2 : dynamicalPartitionEntropy Θ μ (β' ⊓ α') ≤
        dynamicalPartitionEntropy θ ν β + fiberPartitionEntropy Θ μ α + 2 * (ε' / 3) := by
      rw [add_assoc]
      refine le_of_tendsto_of_tendsto ((hΘ.tendsto_partitionEntropy_div hba').comp hmul_top)
        (((hν.tendsto_partitionEntropy_div hβ).comp hmul_top).add_const
          (fiberPartitionEntropy Θ μ α + 2 * (ε' / 3)))
        ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      dsimp only [Function.comp_apply]
      have hkN_pos : (0 : ℝ) < (k * N : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hN_ge)
      have h_est2 : ((k : ℝ) * (condSubalgebraEntropy μ Q
          (MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ) + (N : ℝ) * (ε' / 3))) /
          ((k * N : ℕ) : ℝ) ≤ fiberPartitionEntropy Θ μ α + 2 * (ε' / 3) := by
        rw [Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), add_div,
          mul_div_cancel_left₀ _ hN_pos.ne']; linarith
      rw [abramovRohlin_split_eq hθ hfst hβ α (k * N), add_div]
      exact add_le_add le_rfl ((div_le_div_of_nonneg_right
        ((abramovRohlin_block_bound hθ hΘ hfst hα hβ hN_ge k).trans
          (mul_le_mul_of_nonneg_left hQ_β' (Nat.cast_nonneg k))) hkN_pos.le).trans h_est2)
    linarith
  have h_en : ENNReal.ofReal (dynamicalPartitionEntropy Θ μ γ) ≤
      ENNReal.ofReal (dynamicalPartitionEntropy θ ν β) +
        ENNReal.ofReal (fiberPartitionEntropy Θ μ α) + (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (dynamicalPartitionEntropy_nonneg θ β)
      (fiberPartitionEntropy_nonneg Θ μ α), ← ENNReal.ofReal_add
      (add_nonneg (dynamicalPartitionEntropy_nonneg θ β)
        (fiberPartitionEntropy_nonneg Θ μ α)) hε'.le]
    exact ENNReal.ofReal_le_ofReal hmain_real
  rw [kolmogorovSinaiEntropy_def, fiberKolmogorovSinaiEntropy_def]
  exact h_en.trans (add_le_add (add_le_add (le_iSup_of_le β (le_iSup_of_le hβ le_rfl))
    (le_iSup_of_le α (le_iSup_of_le hα le_rfl))) le_rfl)

/-- **Abramov–Rokhlin Skew-Product Entropy Addition Theorem**:
`h_μ(Θ) = h_{μ.map fst}(θ) + h_μ^fib(Θ)` whenever `Θ` preserves `μ` and `fst ∘ Θ = θ ∘ fst`. -/
theorem abramovRohlin_skewProduct_fiberEntropy_add (μ : Measure (Ω × X)) [IsProbabilityMeasure μ]
    (θ : Ω → Ω) (Θ : Ω × X → Ω × X) (hθ : Measurable θ) (hΘ : MeasurePreserving Θ μ μ)
    (hfst : Prod.fst ∘ Θ = θ ∘ Prod.fst) :
    kolmogorovSinaiEntropy Θ μ =
      kolmogorovSinaiEntropy θ (μ.map Prod.fst) + fiberKolmogorovSinaiEntropy Θ μ :=
  le_antisymm (abramovRohlin_upper hθ hΘ hfst) (abramovRohlin_lower hθ hΘ hfst)

/-- For a direct product map `Prod.map θ ψ` on a product probability measure `ν.prod ρ`, the
fiberwise Kolmogorov–Sinai entropy equals the fiber-space entropy `kolmogorovSinaiEntropy ψ ρ`. -/
theorem fiberKolmogorovSinaiEntropy_prodMap {ν : Measure Ω} {ρ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {θ : Ω → Ω} {ψ : X → X} (hψ : Measurable ψ) :
    fiberKolmogorovSinaiEntropy (Prod.map θ ψ) (ν.prod ρ) = kolmogorovSinaiEntropy ψ ρ := by
  have hm₁ : MeasurableSpace.comap (Prod.fst : Ω × X → Ω) instΩ ≤ instΩ.prod instX :=
    measurable_fst.comap_le
  have hcond (P : Finpartition (Set.univ : Set X)) (hP : ∀ A ∈ P.parts, MeasurableSet A) :
      condSubalgebraEntropy (ν.prod ρ) (P.preimage Prod.snd)
        (MeasurableSpace.comap Prod.fst instΩ) = partitionEntropy ρ P := by
    rw [condSubalgebraEntropy_def, partitionEntropy_def, Finpartition.parts_preimage,
      sum_erase_empty_image P.parts (Prod.snd ⁻¹' ·)
        (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage Prod.snd) _ (by simp)]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have h_ae : (ν.prod ρ)[(Prod.snd ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Prod.fst instΩ] =ᵐ[ν.prod ρ] fun _ ↦ ρ.real A := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁
        ((integrable_const (1 : ℝ)).indicator (measurable_snd (hP A hA)))
        (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun s ⟨T, _, hs_eq⟩ _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      subst hs_eq
      rw [setIntegral_const, smul_eq_mul, setIntegral_indicator (measurable_snd (hP A hA)),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.real_def,
        Measure.real_def, show Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set X) from by ext ⟨_, _⟩; simp,
        show (T ×ˢ (Set.univ : Set X)) ∩ Prod.snd ⁻¹' A = T ×ˢ A from by ext ⟨_, _⟩; simp,
        Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
        measure_univ, ENNReal.toReal_one, mul_one]
    rw [integral_congr_ae (h_ae.mono fun _ hp ↦ congrArg Real.negMulLog hp)]
    simp [Measure.real_def]
  have hpart_eq (α : Finpartition (Set.univ : Set X)) (hα : ∀ A ∈ α.parts, MeasurableSet A) :
      fiberPartitionEntropy (Prod.map θ ψ) (ν.prod ρ) α = dynamicalPartitionEntropy ψ ρ α := by
    rw [fiberPartitionEntropy_eq, dynamicalPartitionEntropy_def]
    congr 1; ext r; constructor <;> rintro ⟨n, hn, rfl⟩ <;> refine ⟨n, hn, ?_⟩ <;> dsimp only <;>
      rw [preimage_dynamicalRefinement_semiconj_local (π := Prod.snd) (T := Prod.map θ ψ)
        (S := ψ) rfl α n, hcond _ (fun _ ↦ α.measurableSet_of_mem_dynamicalRefinement hα hψ n)]
  rw [fiberKolmogorovSinaiEntropy_def, kolmogorovSinaiEntropy_def]
  exact iSup_congr fun α ↦ iSup_congr fun hα ↦ congrArg ENNReal.ofReal (hpart_eq α hα)

/-- Concrete skew-product fiber entropy witnesses: direct products over the uniform `Bool`
Bernoulli shift yield both fiber entropy `0` (with `id`) and `Real.log 2 > 0` (with `shift`). -/
theorem exists_abramovRohlin_fiberEntropy_zero_and_pos :
    (∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (_ : Nontrivial Ω)
        (_ : Nontrivial X) (μ : Measure (Ω × X)) (_ : IsProbabilityMeasure μ) (θ : Ω → Ω)
        (Θ : Ω × X → Ω × X), Measurable θ ∧ MeasurePreserving Θ μ μ ∧
        Prod.fst ∘ Θ = θ ∘ Prod.fst ∧ fiberKolmogorovSinaiEntropy Θ μ = 0 ∧
        kolmogorovSinaiEntropy Θ μ = ENNReal.ofReal (Real.log 2)) ∧
    (∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (_ : Nontrivial Ω)
        (_ : Nontrivial X) (μ : Measure (Ω × X)) (_ : IsProbabilityMeasure μ) (θ : Ω → Ω)
        (Θ : Ω × X → Ω × X), Measurable θ ∧ MeasurePreserving Θ μ μ ∧
        Prod.fst ∘ Θ = θ ∘ Prod.fst ∧
        fiberKolmogorovSinaiEntropy Θ μ = ENNReal.ofReal (Real.log 2) ∧
        0 < fiberKolmogorovSinaiEntropy Θ μ ∧
        kolmogorovSinaiEntropy Θ μ =
          ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.log 2)) := by
  let ν : Measure (ℕ → Bool) :=
    Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  let θ : (ℕ → Bool) → (ℕ → Bool) := TauCeti.Probability.shift Bool
  have hmp := measurePreserving_shift_infinitePi (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
  have hf0 : fiberKolmogorovSinaiEntropy (Prod.map θ (id : (ℕ → Bool) → (ℕ → Bool)))
      (ν.prod ν) = 0 := by
    rw [fiberKolmogorovSinaiEntropy_prodMap measurable_id, kolmogorovSinaiEntropy_id]
  have hf1 : fiberKolmogorovSinaiEntropy (Prod.map θ θ) (ν.prod ν) =
      ENNReal.ofReal (Real.log 2) :=
    (fiberKolmogorovSinaiEntropy_prodMap hmp.measurable).trans
      kolmogorovSinaiEntropy_shift_bool_uniform
  have htot0 : kolmogorovSinaiEntropy (Prod.map θ (id : (ℕ → Bool) → (ℕ → Bool)))
      (ν.prod ν) = ENNReal.ofReal (Real.log 2) := by
    rw [abramovRohlin_skewProduct_fiberEntropy_add (ν.prod ν) θ _ hmp.measurable
        (hmp.prod (MeasurePreserving.id ν)) rfl, Measure.map_fst_prod, measure_univ, one_smul, hf0,
      add_zero]; exact kolmogorovSinaiEntropy_shift_bool_uniform
  have htot1 : kolmogorovSinaiEntropy (Prod.map θ θ) (ν.prod ν) =
      ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.log 2) := by
    rw [abramovRohlin_skewProduct_fiberEntropy_add (ν.prod ν) θ _ hmp.measurable (hmp.prod hmp) rfl,
      Measure.map_fst_prod, measure_univ, one_smul, hf1, kolmogorovSinaiEntropy_shift_bool_uniform]
  exact ⟨⟨ℕ → Bool, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance, ν.prod ν,
      inferInstance, θ, Prod.map θ id, hmp.measurable, hmp.prod (MeasurePreserving.id ν), rfl, hf0,
      htot0⟩, ⟨ℕ → Bool, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
      ν.prod ν, inferInstance, θ, Prod.map θ θ, hmp.measurable, hmp.prod hmp, rfl, hf1,
      hf1 ▸ ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)), htot1⟩⟩

end AbramovRokhlinMain

end AbramovRokhlin

end Dynamics.PullbackDichotomySewing
