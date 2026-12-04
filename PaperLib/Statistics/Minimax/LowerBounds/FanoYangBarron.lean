module

public import PaperLib.Statistics.Minimax.LowerBounds.LeCamMixture
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Generalized Fano and Yang–Barron Minimax Lower Bounds

This module establishes the multi-hypothesis Fano testing inequality, generalized Fano minimax
lower bounds (in mutual-information, reference-KL, average pairwise-KL, and i.i.d. product-sample
forms), and the Yang–Barron global metric-entropy minimax lower bound on canonical measure-theoretic
carriers.
-/

public section

namespace Statistics.MinimaxBounds

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem measure_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ j ∈ s, μ j) E = ∑ j ∈ s, μ j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Uniform Hypothesis Prior and Joint Measure -/

/-- The discrete uniform probability measure on `Fin M`. -/
noncomputable def uniformFinMeasure (M : ℕ) : Measure (Fin M) :=
  (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac j

theorem uniformFinMeasure_def (M : ℕ) :
    uniformFinMeasure M = (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac j := by
  rfl

@[simp]
theorem uniformFinMeasure_apply (M : ℕ) (s : Set (Fin M)) :
    uniformFinMeasure M s = (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, Measure.dirac j s := by
  simp [uniformFinMeasure_def]

theorem uniformFinMeasure_singleton (M : ℕ) (j : Fin M) :
    uniformFinMeasure M {j} = (M : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformFinMeasure_apply]
  have hsum : ∑ k : Fin M, Measure.dirac k ({j} : Set (Fin M)) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, mul_one]

theorem isProbabilityMeasure_uniformFinMeasure (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformFinMeasure M) where
  measure_univ := by
    rw [uniformFinMeasure_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    exact ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)

theorem uniformFinMeasure_real_singleton (M : ℕ) (j : Fin M) :
    (uniformFinMeasure M).real {j} = (M : ℝ)⁻¹ := by
  rw [Measure.real, uniformFinMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The uniform mixture `M⁻¹ ∑ j, P j` of a `Fin M`-indexed family of measures. -/
noncomputable def uniformMixture {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) : Measure X :=
  finsetMixture Finset.univ (fun _ ↦ (M : ℝ≥0)⁻¹) P

theorem uniformMixture_def {X : Type*} [MeasurableSpace X] {M : ℕ} (P : Fin M → Measure X) :
    uniformMixture P = finsetMixture Finset.univ (fun _ ↦ (M : ℝ≥0)⁻¹) P := by
  rfl

@[simp]
theorem uniformMixture_apply {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) (A : Set X) :
    uniformMixture P A = ∑ j : Fin M, (M : ℝ≥0∞)⁻¹ * P j A := by
  cases M <;> simp [uniformMixture_def, finsetMixture_apply]

theorem isProbabilityMeasure_uniformMixture {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    IsProbabilityMeasure (uniformMixture P) := by
  rw [uniformMixture_def]
  refine isProbabilityMeasure_finsetMixture Finset.univ (fun _ ↦ (M : ℝ≥0)⁻¹) ?_ P
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  exact mul_inv_cancel₀ hM0

/-- The joint distribution of a uniform hypothesis index `J ~ Unif(Fin M)` and `X | J = j ~ P j`. -/
noncomputable def uniformHypothesisJoint {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) : Measure (Fin M × X) :=
  (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, (Measure.dirac j).prod (P j)

theorem uniformHypothesisJoint_def {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) :
    uniformHypothesisJoint P = (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, (Measure.dirac j).prod (P j) := by
  rfl

theorem isProbabilityMeasure_uniformHypothesisJoint {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    IsProbabilityMeasure (uniformHypothesisJoint P) where
  measure_univ := by
    rw [uniformHypothesisJoint_def, smul_apply, measure_sum_apply, smul_eq_mul]
    have hsum : ∑ j : Fin M, ((Measure.dirac j).prod (P j)) Set.univ = (M : ℝ≥0∞) := by
      simp [← Set.univ_prod_univ, Measure.prod_prod]
    rw [hsum]
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    exact ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)

theorem fst_uniformHypothesisJoint {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    (uniformHypothesisJoint P).fst = uniformFinMeasure M := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.fst_apply hs, uniformHypothesisJoint_def, uniformFinMeasure_apply,
    smul_apply, measure_sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set X) := by ext p; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

theorem snd_uniformHypothesisJoint {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) [∀ j, IsFiniteMeasure (P j)] :
    (uniformHypothesisJoint P).snd = uniformMixture P := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.snd_apply hA, uniformHypothesisJoint_def, uniformMixture_apply,
    smul_apply, measure_sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpre : Prod.snd ⁻¹' A = (Set.univ : Set (Fin M)) ×ˢ A := by ext p; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

private theorem prod_uniformFinMeasure_eq {X : Type*} [MeasurableSpace X] (M : ℕ) [NeZero M]
    (Q : Measure X) [IsFiniteMeasure Q] :
    (uniformFinMeasure M).prod Q = (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, (Measure.dirac j).prod Q := by
  have hunif : IsProbabilityMeasure (uniformFinMeasure M) :=
    isProbabilityMeasure_uniformFinMeasure M
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [uniformFinMeasure_apply, smul_apply, measure_sum_apply, smul_eq_mul]
  simp only [Measure.prod_prod, Finset.sum_mul, Finset.mul_sum, mul_assoc]

private theorem klDiv_add_add_of_support {α : Type*} [MeasurableSpace α]
    (A₁ A₂ B₁ B₂ : Measure α)
    [IsFiniteMeasure A₁] [IsFiniteMeasure A₂] [IsFiniteMeasure B₁] [IsFiniteMeasure B₂]
    {E : Set α} (hE : MeasurableSet E)
    (hA₁ : A₁ Eᶜ = 0) (hB₁ : B₁ Eᶜ = 0) (hA₂ : A₂ E = 0) (hB₂ : B₂ E = 0) :
    klDiv (A₁ + A₂) (B₁ + B₂) = klDiv A₁ B₁ + klDiv A₂ B₂ := by
  have hac_iff : A₁ + A₂ ≪ B₁ + B₂ ↔ A₁ ≪ B₁ ∧ A₂ ≪ B₂ := by
    constructor
    · intro h
      refine ⟨Measure.AbsolutelyContinuous.mk fun T _ hT0 ↦ ?_,
        Measure.AbsolutelyContinuous.mk fun T _ hT0 ↦ ?_⟩
      · have hB12 : (B₁ + B₂) (T ∩ E) = 0 := by
          simp only [add_apply]
          have h1 : B₁ (T ∩ E) = 0 := measure_mono_null Set.inter_subset_left hT0
          have h2 : B₂ (T ∩ E) = 0 := measure_mono_null Set.inter_subset_right hB₂
          rw [h1, h2, add_zero]
        have hA12 : (A₁ + A₂) (T ∩ E) = 0 := h hB12
        have hA1E : A₁ (T ∩ E) = 0 := by
          have hle : A₁ (T ∩ E) ≤ (A₁ + A₂) (T ∩ E) := le_self_add
          exact nonpos_iff_eq_zero.mp (hle.trans_eq hA12)
        have hA1Ec : A₁ (T \ E) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) hA₁
        have hunion : T ⊆ (T ∩ E) ∪ (T \ E) := fun x hx ↦ by
          by_cases hxE : x ∈ E
          · exact Or.inl ⟨hx, hxE⟩
          · exact Or.inr ⟨hx, hxE⟩
        exact measure_mono_null hunion (measure_union_null hA1E hA1Ec)
      · have hB12 : (B₁ + B₂) (T ∩ Eᶜ) = 0 := by
          simp only [add_apply]
          have h1 : B₁ (T ∩ Eᶜ) = 0 := measure_mono_null Set.inter_subset_right hB₁
          have h2 : B₂ (T ∩ Eᶜ) = 0 := measure_mono_null Set.inter_subset_left hT0
          rw [h1, h2, add_zero]
        have hA12 : (A₁ + A₂) (T ∩ Eᶜ) = 0 := h hB12
        have hA2Ec : A₂ (T ∩ Eᶜ) = 0 := by
          have hle : A₂ (T ∩ Eᶜ) ≤ (A₁ + A₂) (T ∩ Eᶜ) := le_add_self
          exact nonpos_iff_eq_zero.mp (hle.trans_eq hA12)
        have hA2E : A₂ (T ∩ E) = 0 := measure_mono_null Set.inter_subset_right hA₂
        have hunion : T ⊆ (T ∩ Eᶜ) ∪ (T ∩ E) := fun x hx ↦ by
          by_cases hxE : x ∈ E
          · exact Or.inr ⟨hx, hxE⟩
          · exact Or.inl ⟨hx, hxE⟩
        exact measure_mono_null hunion (measure_union_null hA2Ec hA2E)
    · rintro ⟨h1, h2⟩
      exact h1.add h2
  have hac_B1 : B₁ ≪ B₁ + B₂ :=
    Measure.AbsolutelyContinuous.mk fun _ _ hT0 ↦ nonpos_iff_eq_zero.mp (le_self_add.trans_eq hT0)
  have hac_B2 : B₂ ≪ B₁ + B₂ :=
    Measure.AbsolutelyContinuous.mk fun _ _ hT0 ↦ nonpos_iff_eq_zero.mp (le_add_self.trans_eq hT0)
  by_cases hac : A₁ ≪ B₁ ∧ A₂ ≪ B₂
  · rcases hac with ⟨h1, h2⟩
    have h12 : A₁ + A₂ ≪ B₁ + B₂ := hac_iff.mpr ⟨h1, h2⟩
    have hA₂B₁ : A₂ ⟂ₘ B₁ := ⟨E, hE, hA₂, hB₁⟩
    have hA₁B₂ : A₁ ⟂ₘ B₂ := ⟨Eᶜ, hE.compl, hA₁, by rw [compl_compl]; exact hB₂⟩
    have hB₁B₂ : B₁ ⟂ₘ B₂ := ⟨Eᶜ, hE.compl, hB₁, by rw [compl_compl]; exact hB₂⟩
    have hB₂B₁ : B₂ ⟂ₘ B₁ := ⟨E, hE, hB₂, hB₁⟩
    have hrn1 : (A₁ + A₂).rnDeriv (B₁ + B₂) =ᵐ[A₁] A₁.rnDeriv B₁ := by
      have hadd := hac_B1.ae_eq (Measure.rnDeriv_add A₁ A₂ (B₁ + B₂))
      have ha1 : A₁.rnDeriv (B₁ + B₂) =ᵐ[B₁] A₁.rnDeriv B₁ :=
        Measure.rnDeriv_add_right_of_mutuallySingular hB₁B₂
      have ha2 : A₂.rnDeriv (B₁ + B₂) =ᵐ[B₁] 0 := by
        have hzero : A₂.rnDeriv B₁ =ᵐ[B₁] 0 :=
          Measure.rnDeriv_eq_zero_of_mutuallySingular hA₂B₁ Measure.AbsolutelyContinuous.rfl
        have hright : A₂.rnDeriv (B₁ + B₂) =ᵐ[B₁] A₂.rnDeriv B₁ :=
          Measure.rnDeriv_add_right_of_mutuallySingular hB₁B₂
        exact hright.trans hzero
      refine h1.ae_eq ?_
      filter_upwards [hadd, ha1, ha2] with x hx1 hx2 hx3
      simp [hx1, hx2, hx3]
    have hrn2 : (A₁ + A₂).rnDeriv (B₁ + B₂) =ᵐ[A₂] A₂.rnDeriv B₂ := by
      have hadd := hac_B2.ae_eq (Measure.rnDeriv_add A₁ A₂ (B₁ + B₂))
      have hb2 : A₂.rnDeriv (B₁ + B₂) =ᵐ[B₂] A₂.rnDeriv B₂ := by
        simpa [add_comm] using Measure.rnDeriv_add_right_of_mutuallySingular hB₂B₁
      have hb1 : A₁.rnDeriv (B₁ + B₂) =ᵐ[B₂] 0 := by
        have hzero : A₁.rnDeriv B₂ =ᵐ[B₂] 0 :=
          Measure.rnDeriv_eq_zero_of_mutuallySingular hA₁B₂ Measure.AbsolutelyContinuous.rfl
        have hright : A₁.rnDeriv (B₁ + B₂) =ᵐ[B₂] A₁.rnDeriv B₂ := by
          simpa [add_comm] using Measure.rnDeriv_add_right_of_mutuallySingular hB₂B₁
        exact hright.trans hzero
      refine h2.ae_eq ?_
      filter_upwards [hadd, hb1, hb2] with x hx1 hx2 hx3
      simp [hx1, hx2, hx3]
    have hllr1 : llr (A₁ + A₂) (B₁ + B₂) =ᵐ[A₁] llr A₁ B₁ :=
      hrn1.mono fun x hx ↦ by simp [llr, hx]
    have hllr2 : llr (A₁ + A₂) (B₁ + B₂) =ᵐ[A₂] llr A₂ B₂ :=
      hrn2.mono fun x hx ↦ by simp [llr, hx]
    have hint_iff : Integrable (llr (A₁ + A₂) (B₁ + B₂)) (A₁ + A₂) ↔
        Integrable (llr A₁ B₁) A₁ ∧ Integrable (llr A₂ B₂) A₂ := by
      rw [integrable_add_measure, integrable_congr hllr1, integrable_congr hllr2]
    by_cases hint : Integrable (llr A₁ B₁) A₁ ∧ Integrable (llr A₂ B₂) A₂
    · rcases hint with ⟨hint1, hint2⟩
      have hint12 : Integrable (llr (A₁ + A₂) (B₁ + B₂)) (A₁ + A₂) := hint_iff.mpr ⟨hint1, hint2⟩
      rw [klDiv_of_ac_of_integrable h12 hint12,
        klDiv_of_ac_of_integrable h1 hint1,
        klDiv_of_ac_of_integrable h2 hint2]
      have hnonneg1 : 0 ≤ ∫ x, llr A₁ B₁ x ∂A₁ + B₁.real Set.univ - A₁.real Set.univ := by
        have hkl := klDiv_of_ac_of_integrable h1 hint1
        by_contra hlt
        push Not at hlt
        have hzero : klDiv A₁ B₁ = 0 := hkl.trans (ENNReal.ofReal_of_nonpos hlt.le)
        have heq : A₁ = B₁ := klDiv_eq_zero_iff.mp hzero
        subst heq
        rw [integral_congr_ae (llr_self _)] at hlt
        simp at hlt
      have hnonneg2 : 0 ≤ ∫ x, llr A₂ B₂ x ∂A₂ + B₂.real Set.univ - A₂.real Set.univ := by
        have hkl := klDiv_of_ac_of_integrable h2 hint2
        by_contra hlt
        push Not at hlt
        have hzero : klDiv A₂ B₂ = 0 := hkl.trans (ENNReal.ofReal_of_nonpos hlt.le)
        have heq : A₂ = B₂ := klDiv_eq_zero_iff.mp hzero
        subst heq
        rw [integral_congr_ae (llr_self _)] at hlt
        simp at hlt
      rw [← ENNReal.ofReal_add hnonneg1 hnonneg2]
      congr 1
      have hint_eq : ∫ x, llr (A₁ + A₂) (B₁ + B₂) x ∂(A₁ + A₂) =
          (∫ x, llr A₁ B₁ x ∂A₁) + ∫ x, llr A₂ B₂ x ∂A₂ := by
        rw [integral_add_measure (hint1.congr hllr1.symm) (hint2.congr hllr2.symm),
          integral_congr_ae hllr1, integral_congr_ae hllr2]
      rw [hint_eq, measureReal_add_apply, measureReal_add_apply]
      ring
    · have hnot12 : ¬ Integrable (llr (A₁ + A₂) (B₁ + B₂)) (A₁ + A₂) :=
        fun h ↦ hint (hint_iff.mp h)
      rw [klDiv_of_not_integrable hnot12]
      by_cases hint1 : Integrable (llr A₁ B₁) A₁
      · have hnot2 : ¬ Integrable (llr A₂ B₂) A₂ := fun h2' ↦ hint ⟨hint1, h2'⟩
        rw [klDiv_of_not_integrable hnot2, add_top]
      · rw [klDiv_of_not_integrable hint1, top_add]
  · have hnot12 : ¬ (A₁ + A₂ ≪ B₁ + B₂) := fun h ↦ hac (hac_iff.mp h)
    rw [klDiv_of_not_ac hnot12]
    by_cases h1 : A₁ ≪ B₁
    · have hnot2 : ¬ (A₂ ≪ B₂) := fun h2 ↦ hac ⟨h1, h2⟩
      rw [klDiv_of_not_ac hnot2, add_top]
    · rw [klDiv_of_not_ac h1, top_add]

private theorem klDiv_dirac_prod_dirac_prod {X : Type*} [MeasurableSpace X] {M : ℕ}
    (j : Fin M) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv ((Measure.dirac j).prod μ) ((Measure.dirac j).prod ν) = klDiv μ ν := by
  have h := klDiv_prod_eq_mutualInfo_add ((Measure.dirac j).prod μ) (Measure.dirac j) ν
  rw [Measure.fst_prod, Measure.snd_prod, klDiv_self] at h
  have hmi : mutualInfo ((Measure.dirac j).prod μ) = 0 := by
    rw [mutualInfo_def, Measure.fst_prod, Measure.snd_prod, klDiv_self]
  rw [hmi, zero_add, zero_add] at h
  exact h

private theorem klDiv_sum_dirac_prod {X : Type*} [MeasurableSpace X] {M : ℕ}
    (s : Finset (Fin M)) (μ ν : Fin M → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    klDiv (∑ j ∈ s, (Measure.dirac j).prod (μ j))
      (∑ j ∈ s, (Measure.dirac j).prod (ν j)) =
      ∑ j ∈ s, klDiv (μ j) (ν j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [klDiv_self]
  | @insert j₀ s hj₀ ih =>
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    set E : Set (Fin M × X) := ({j₀} : Set (Fin M)) ×ˢ Set.univ
    have hE : MeasurableSet E := (measurableSet_singleton j₀).prod MeasurableSet.univ
    have hdir_compl : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
        ((Measure.dirac j₀).prod ρ) Eᶜ = 0 := by
      intro ρ _
      have hEc : Eᶜ = ({j₀}ᶜ : Set (Fin M)) ×ˢ Set.univ := by ext p; simp [E]
      rw [hEc, Measure.prod_prod]
      simp
    have hsum_E : ∀ (ξ : Fin M → Measure X) [∀ j, IsProbabilityMeasure (ξ j)],
        (∑ j ∈ s, (Measure.dirac j).prod (ξ j)) E = 0 := by
      intro ξ _
      rw [measure_sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
      rw [Measure.prod_prod, Measure.dirac_apply' j (measurableSet_singleton j₀)]
      simp [Ne.symm hjne]
    rw [klDiv_add_add_of_support _ _ _ _ hE (hdir_compl (μ j₀)) (hdir_compl (ν j₀))
      (hsum_E μ) (hsum_E ν), ih, klDiv_dirac_prod_dirac_prod]

/-- Exact formula for the KL divergence between the uniform joint measure `uniformHypothesisJoint P`
and the product of the uniform prior with a reference distribution `Q`. -/
theorem klDiv_uniformHypothesisJoint_prod {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (Q : Measure X) [IsProbabilityMeasure Q] :
    klDiv (uniformHypothesisJoint P) ((uniformFinMeasure M).prod Q) =
      (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P j) Q := by
  rw [uniformHypothesisJoint_def, prod_uniformFinMeasure_eq]
  have hsmul : ∀ (μ : Measure (Fin M × X)),
      (M : ℝ≥0∞)⁻¹ • μ = ((M : ℝ≥0)⁻¹ : ℝ≥0) • μ := by
    intro μ
    ext A _
    simp [smul_apply, ENNReal.smul_def]
  rw [hsmul, hsmul, klDiv_smul_same, klDiv_sum_dirac_prod]
  simp

/-- Mutual information of `uniformHypothesisJoint P` equals the average KL divergence from each
component `P j` to the uniform mixture `uniformMixture P`. -/
theorem mutualInfo_uniformHypothesisJoint_eq {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    mutualInfo (uniformHypothesisJoint P) =
      (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P j) (uniformMixture P) := by
  have hjoint : IsProbabilityMeasure (uniformHypothesisJoint P) :=
    isProbabilityMeasure_uniformHypothesisJoint P
  have hunif : IsProbabilityMeasure (uniformFinMeasure M) :=
    isProbabilityMeasure_uniformFinMeasure M
  have hmix : IsProbabilityMeasure (uniformMixture P) :=
    isProbabilityMeasure_uniformMixture P
  have h1 := klDiv_prod_eq_mutualInfo_add (uniformHypothesisJoint P)
    (uniformFinMeasure M) (uniformMixture P)
  rw [fst_uniformHypothesisJoint, snd_uniformHypothesisJoint, klDiv_self, klDiv_self,
    add_zero, add_zero] at h1
  rw [← h1, klDiv_uniformHypothesisJoint_prod]

/-- Upper bound on the mutual information of `uniformHypothesisJoint P` via any reference
probability measure `Q`. -/
theorem mutualInfo_uniformHypothesisJoint_le_klDiv {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (Q : Measure X) [IsProbabilityMeasure Q] :
    mutualInfo (uniformHypothesisJoint P) ≤ (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P j) Q := by
  have hjoint : IsProbabilityMeasure (uniformHypothesisJoint P) :=
    isProbabilityMeasure_uniformHypothesisJoint P
  have h := mutualInfo_le_klDiv_fst_prod (uniformHypothesisJoint P) Q
  rw [fst_uniformHypothesisJoint, klDiv_uniformHypothesisJoint_prod] at h
  exact h

/-- Variational characterization of `mutualInfo (uniformHypothesisJoint P)` as the infimum of
average KL divergences over all reference probability measures `Q`. -/
theorem mutualInfo_uniformHypothesisJoint_eq_iInf_klDiv {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    mutualInfo (uniformHypothesisJoint P) =
      ⨅ (Q : Measure X) (_ : IsProbabilityMeasure Q),
        (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P j) Q := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Q ↦ le_iInf fun _ ↦ ?_
    exact mutualInfo_uniformHypothesisJoint_le_klDiv P Q
  · have hmix : IsProbabilityMeasure (uniformMixture P) :=
      isProbabilityMeasure_uniformMixture P
    exact (iInf₂_le (uniformMixture P) hmix).trans_eq (mutualInfo_uniformHypothesisJoint_eq P).symm

/-- Pairwise KL upper bound on `mutualInfo (uniformHypothesisJoint P)` via convexity of KL
divergence in its second argument. -/
theorem mutualInfo_uniformHypothesisJoint_le_pairwise_klDiv {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)] :
    mutualInfo (uniformHypothesisJoint P) ≤
      (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, klDiv (P j) (P k)) := by
  have hw : ∑ _k : Fin M, (M : ℝ≥0)⁻¹ = (1 : ℝ≥0) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hmix_eq : (∑ k : Fin M, (M : ℝ≥0)⁻¹ • P k) = uniformMixture P := by
    ext A _
    simp [smul_apply, ENNReal.smul_def]
  have hterm : ∀ j : Fin M,
      klDiv (P j) (uniformMixture P) ≤ (M : ℝ≥0∞)⁻¹ * ∑ k : Fin M, klDiv (P j) (P k) := by
    intro j
    have hconv := klDiv_finset_sum_le (s := Finset.univ) (w := fun _ : Fin M ↦ (M : ℝ≥0)⁻¹) hw
      (μ := fun _ : Fin M ↦ P j) (ν := P)
    have hconst : (∑ _k : Fin M, (M : ℝ≥0)⁻¹ • P j) = P j := by
      rw [← Finset.sum_smul, hw, one_smul]
    rw [hconst, hmix_eq] at hconv
    simpa [Finset.mul_sum] using hconv
  rw [mutualInfo_uniformHypothesisJoint_eq]
  have hsum_le : ∑ j : Fin M, klDiv (P j) (uniformMixture P) ≤
      (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, klDiv (P j) (P k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  exact mul_le_mul_of_nonneg_left hsum_le bot_le

/-! ### Fano's Discrete Testing Inequality -/

/-- Binary Shannon entropy is bounded above by `log 2`, i.e.,
`0 ≤ p log p + (1 - p) log (1 - p) + log 2` for `p ∈ [0, 1]`. -/
theorem binaryKL_le_of_log_two (p : unitInterval) :
    0 ≤ (p : ℝ) * Real.log (p : ℝ) + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) + Real.log 2 := by
  by_cases hp0 : (p : ℝ) = 0
  · simp [hp0, Real.log_nonneg]
  · by_cases hp1 : (p : ℝ) = 1
    · simp [hp1, Real.log_nonneg]
    · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
      have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
      have h1 : -(p : ℝ) * (Real.log 2 + Real.log (p : ℝ)) ≤ 1 / 2 - (p : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (zero_lt_two' ℝ) hp_pos))
        rw [Real.log_inv, Real.log_mul (by norm_num) hp_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hcancel : (p : ℝ) * ((2 * (p : ℝ))⁻¹ - 1) = 1 / 2 - (p : ℝ) := by
          field_simp [hp_pos.ne']
        linarith
      have h2 : -(1 - (p : ℝ)) * (Real.log 2 + Real.log (1 - (p : ℝ))) ≤
          1 / 2 - (1 - (p : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (zero_lt_two' ℝ) h1p_pos))
        rw [Real.log_inv, Real.log_mul (by norm_num) h1p_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog h1p_pos.le
        have hcancel : (1 - (p : ℝ)) * ((2 * (1 - (p : ℝ)))⁻¹ - 1) = 1 / 2 - (1 - (p : ℝ)) := by
          field_simp [h1p_pos.ne']
        linarith
      linarith

theorem avg_error_prob_mem_unitInterval {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (Ψ : X → Fin M) :
    (M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j} ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  · have hsum : ∑ j : Fin M, (P j).real {x | Ψ x ≠ j} ≤ (M : ℝ) := by
      calc ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}
        _ ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simpa [Measure.real] using
              (measureReal_mono (μ := P j) (Set.subset_univ {x | Ψ x ≠ j}))
        _ = (M : ℝ) := by simp
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    calc (M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}
      _ ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'

theorem one_sub_inv_mem_unitInterval (M : ℕ) [NeZero M] :
    1 - (M : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (NeZero.pos M)
  have hpos : (0 : ℝ) < M := by linarith
  refine ⟨?_, ?_⟩
  · have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · have : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
    linarith

/-- Binary-KL form of Fano's discrete testing inequality obtained by data processing on the error
event `{Ψ x ≠ j}`. -/
theorem fano_testing_binaryKL {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    {Ψ : X → Fin M} (hΨ : Measurable Ψ) :
    binaryKL
        ⟨(M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j},
          avg_error_prob_mem_unitInterval P Ψ⟩
        ⟨1 - (M : ℝ)⁻¹, one_sub_inv_mem_unitInterval M⟩ ≤
      mutualInfo (uniformHypothesisJoint P) := by
  have hjoint : IsProbabilityMeasure (uniformHypothesisJoint P) :=
    isProbabilityMeasure_uniformHypothesisJoint P
  have hunif : IsProbabilityMeasure (uniformFinMeasure M) :=
    isProbabilityMeasure_uniformFinMeasure M
  have hmix : IsProbabilityMeasure (uniformMixture P) :=
    isProbabilityMeasure_uniformMixture P
  let E : Set (Fin M × X) := {p | Ψ p.2 ≠ p.1}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (hΨ.comp measurable_snd) measurable_fst).compl
  have hρE : (uniformHypothesisJoint P).real E =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j} := by
    simp only [Measure.real, uniformHypothesisJoint_def, smul_apply,
      measure_sum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have htoR_sum : (∑ j : Fin M, ((Measure.dirac j).prod (P j)) E).toReal =
        ∑ j : Fin M, (((Measure.dirac j).prod (P j)) E).toReal :=
      ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _
    rw [htoR_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hsplit : ((Measure.dirac j).prod (P j)) E =
        ((Measure.dirac j).prod (P j)) (E ∩ (({j} : Set (Fin M)) ×ˢ Set.univ)) +
          ((Measure.dirac j).prod (P j)) (E \ (({j} : Set (Fin M)) ×ˢ Set.univ)) :=
      (measure_inter_add_sdiff E ((measurableSet_singleton j).prod MeasurableSet.univ)).symm
    have hdiff : ((Measure.dirac j).prod (P j)) (E \ (({j} : Set (Fin M)) ×ˢ Set.univ)) = 0 := by
      have hnull : ((Measure.dirac j).prod (P j))
          (({j}ᶜ : Set (Fin M)) ×ˢ (Set.univ : Set X)) = 0 := by
        rw [Measure.prod_prod]
        simp
      refine measure_mono_null (fun p hp ↦ ?_) hnull
      show p ∈ (({j}ᶜ : Set (Fin M)) ×ˢ (Set.univ : Set X))
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
        Set.mem_compl_iff] at hp ⊢
      exact hp.2
    have hinter : E ∩ (({j} : Set (Fin M)) ×ˢ Set.univ) =
        ({j} : Set (Fin M)) ×ˢ {x | Ψ x ≠ j} := by
      ext ⟨k, x⟩
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      constructor
      · rintro ⟨hkx, rfl⟩
        exact ⟨rfl, hkx⟩
      · rintro ⟨rfl, hxj⟩
        exact ⟨hxj, rfl⟩
    rw [hsplit, hdiff, add_zero, hinter, Measure.prod_prod]
    simp
  have hπE : ((uniformHypothesisJoint P).fst.prod (uniformHypothesisJoint P).snd).real E =
      1 - (M : ℝ)⁻¹ := by
    rw [fst_uniformHypothesisJoint, snd_uniformHypothesisJoint]
    set π := (uniformFinMeasure M).prod (uniformMixture P)
    have hcompl : π.real E = 1 - π.real Eᶜ := by
      have hc := measureReal_compl (μ := π) hE
      have huniv : π.real Set.univ = 1 := probReal_univ
      linarith
    rw [hcompl]
    congr 1
    have hEc : Eᶜ = ⋃ j : Fin M, (({j} : Set (Fin M)) ×ˢ {x | Ψ x = j}) := by
      ext ⟨k, x⟩
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff]
      constructor
      · intro hkx
        exact ⟨k, rfl, hkx⟩
      · rintro ⟨j, rfl, hxj⟩
        exact hxj
    have hdisj : Pairwise (Function.onFun Disjoint
        fun j : Fin M ↦ (({j} : Set (Fin M)) ×ˢ {x | Ψ x = j})) := by
      intro j k hjk
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro ⟨i, x⟩ ⟨hi1, _⟩ ⟨hi2, _⟩
      exact hjk (hi1.symm.trans hi2)
    have hmeas : ∀ j : Fin M,
        MeasurableSet (({j} : Set (Fin M)) ×ˢ {x | Ψ x = j}) := fun j ↦
      (measurableSet_singleton j).prod (measurableSet_eq_fun hΨ measurable_const)
    have hπEc : π Eᶜ = (M : ℝ≥0∞)⁻¹ := by
      rw [hEc, measure_iUnion hdisj hmeas]
      simp only [π, Measure.prod_prod, uniformFinMeasure_singleton]
      rw [ENNReal.tsum_mul_left]
      have hpart : (⋃ j : Fin M, {x | Ψ x = j}) = Set.univ := by
        ext x; simp
      have hdisjX : Pairwise (Function.onFun Disjoint fun j : Fin M ↦ {x | Ψ x = j}) := by
        intro j k hjk
        simp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hjk (hx1.symm.trans hx2)
      rw [← measure_iUnion hdisjX (fun j ↦ measurableSet_eq_fun hΨ measurable_const), hpart,
        measure_univ, mul_one]
    simp [Measure.real, hπEc]
  have hdp := binaryKL_measureReal_le_klDiv (uniformHypothesisJoint P)
    ((uniformHypothesisJoint P).fst.prod (uniformHypothesisJoint P).snd) hE
  rw [← mutualInfo_def] at hdp
  convert hdp using 2
  · exact Subtype.ext hρE.symm
  · exact Subtype.ext hπE.symm

private theorem binaryKL_fano_real_eq {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * Real.log (p / (1 - (M : ℝ)⁻¹)) +
      (1 - p) * Real.log ((1 - p) / (1 - (1 - (M : ℝ)⁻¹))) =
      (p * Real.log p + (1 - p) * Real.log (1 - p)) -
        p * Real.log ((M : ℝ) - 1) + Real.log M := by
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hMm1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hq : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) := by
    field_simp [hMpos.ne']
  have h1q : 1 - ((M : ℝ) - 1) / (M : ℝ) = (M : ℝ)⁻¹ := by
    field_simp [hMpos.ne']
    ring
  rw [hq, h1q]
  by_cases hp_zero : p = 0
  · subst hp_zero
    simp
  · by_cases hp_one : p = 1
    · subst hp_one
      simp only [sub_self, zero_div, Real.log_zero, mul_zero, add_zero, one_mul, Real.log_one]
      rw [one_div, Real.log_inv, Real.log_div hMm1.ne' hMpos.ne']
      ring
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_one)
      have hdiv1 : p / (((M : ℝ) - 1) / (M : ℝ)) = (p * (M : ℝ)) / ((M : ℝ) - 1) := by
        field_simp [hMpos.ne', hMm1.ne']
      have hdiv2 : (1 - p) / (M : ℝ)⁻¹ = (1 - p) * (M : ℝ) := by
        field_simp [hMpos.ne']
      rw [hdiv1, hdiv2, Real.log_div (mul_ne_zero hp_pos.ne' hMpos.ne') hMm1.ne',
        Real.log_mul hp_pos.ne' hMpos.ne', Real.log_mul h1p_pos.ne' hMpos.ne']
      ring

/-- Sharp `log (M - 1)` form of Fano's discrete testing inequality. -/
theorem fano_testing_log_pred {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (hM : 2 ≤ M) (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (hfin : mutualInfo (uniformHypothesisJoint P) ≠ ∞)
    {Ψ : X → Fin M} (hΨ : Measurable Ψ) :
    Real.log M - Real.log 2 -
        ((M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}) * Real.log ((M : ℝ) - 1) ≤
      (mutualInfo (uniformHypothesisJoint P)).toReal := by
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hq0 : 0 < 1 - (M : ℝ)⁻¹ := by
    have : (M : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hM2
    linarith
  have hq1 : 1 - (M : ℝ)⁻¹ < 1 := by
    have : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
    linarith
  let perr : unitInterval :=
    ⟨(M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}, avg_error_prob_mem_unitInterval P Ψ⟩
  have hbkl := fano_testing_binaryKL P hΨ
  rw [binaryKL_of_pos_of_lt_one perr hq0 hq1] at hbkl
  have hreal : (perr : ℝ) * Real.log ((perr : ℝ) / (1 - (M : ℝ)⁻¹)) +
      (1 - (perr : ℝ)) * Real.log ((1 - (perr : ℝ)) / (1 - (1 - (M : ℝ)⁻¹))) ≤
      (mutualInfo (uniformHypothesisJoint P)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hbkl
  rw [binaryKL_fano_real_eq hM perr.2.1 perr.2.2] at hreal
  have hent := binaryKL_le_of_log_two perr
  dsimp [perr] at hreal hent
  linarith

/-- Fano's discrete testing inequality in standard `log M` form. -/
theorem fano_testing_mutualInfo {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]
    (hM : 2 ≤ M) (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (hfin : mutualInfo (uniformHypothesisJoint P) ≠ ∞)
    {Ψ : X → Fin M} (hΨ : Measurable Ψ) :
    1 - ((mutualInfo (uniformHypothesisJoint P)).toReal + Real.log 2) / Real.log M ≤
      (M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j} := by
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hpred := fano_testing_log_pred hM P hfin hΨ
  set errProb := (M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}
  have herr0 : 0 ≤ errProb := (avg_error_prob_mem_unitInterval P Ψ).1
  have hlog_mono : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul : errProb * Real.log ((M : ℝ) - 1) ≤ errProb * Real.log M :=
    mul_le_mul_of_nonneg_left hlog_mono herr0
  rw [sub_le_comm, le_div_iff₀ hlogM]
  nlinarith

/-! ### Generalized Fano Minimax Lower Bounds -/

private theorem ofReal_avg_error_prob_le_ennreal {X : Type*} [MeasurableSpace X]
    {M : ℕ} [NeZero M] (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (Ψ : X → Fin M) :
    ENNReal.ofReal ((M : ℝ)⁻¹ * ∑ j : Fin M, (P j).real {x | Ψ x ≠ j}) ≤
      (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, P j {x | Ψ x ≠ j} := by
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg M)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos M)),
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  refine mul_le_mul_right ?_ _
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (P j) _)]

/-- Generalized Fano minimax lower bound in mutual-information form. -/
theorem fano_minimax_mutualInfo {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (θ : Fin M → Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (hfin : mutualInfo (uniformHypothesisJoint (P ∘ θ)) ≠ ∞) :
    ENNReal.ofReal
        (Φ δ * (1 - ((mutualInfo (uniformHypothesisJoint (P ∘ θ))).toReal + Real.log 2) /
          Real.log M)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have hPθ : ∀ j : Fin M, IsProbabilityMeasure ((P ∘ θ) j) := fun j ↦
    (inferInstance : IsProbabilityMeasure (P (θ j)))
  rw [ENNReal.ofReal_mul hΦ0]
  refine minimaxRisk_ge_of_testing_lower P Φ hΦ ψ θ hδ hsep fun Ψ hΨ ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (fano_testing_mutualInfo hM (P ∘ θ) hfin hΨ)).trans
    (ofReal_avg_error_prob_le_ennreal (P ∘ θ) Ψ)

/-- Generalized Fano minimax lower bound with respect to an arbitrary reference probability
measure `Q`. -/
theorem fano_minimax_kl_reference {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (θ : Fin M → Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hfin : ∀ j : Fin M, klDiv (P (θ j)) Q ≠ ∞) :
    ENNReal.ofReal
        (Φ δ * (1 - ((M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Q).toReal + Real.log 2) /
          Real.log M)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have hPθ : ∀ j : Fin M, IsProbabilityMeasure ((P ∘ θ) j) := fun j ↦
    (inferInstance : IsProbabilityMeasure (P (θ j)))
  have hle := mutualInfo_uniformHypothesisJoint_le_klDiv (P ∘ θ) Q
  have hsum_ne : (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P (θ j)) Q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne M)))
      (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin j)
  have hmi_ne : mutualInfo (uniformHypothesisJoint (P ∘ θ)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_ne hle
  have htoReal : (mutualInfo (uniformHypothesisJoint (P ∘ θ))).toReal ≤
      (M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Q).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun j _ ↦ hfin j)] at h1
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hmono : Φ δ * (1 - ((M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Q).toReal + Real.log 2) /
      Real.log M) ≤
      Φ δ * (1 - ((mutualInfo (uniformHypothesisJoint (P ∘ θ))).toReal + Real.log 2) /
        Real.log M) := by
    refine mul_le_mul_of_nonneg_left ?_ hΦ0
    gcongr
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (fano_minimax_mutualInfo hM P Φ hΦ ψ θ hδ hΦ0 hsep hmi_ne)

/-- Generalized Fano minimax lower bound in average pairwise KL divergence form. -/
theorem fano_minimax_kl_pairwise {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (θ : Fin M → Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (hfin : ∀ j k : Fin M, klDiv (P (θ j)) (P (θ k)) ≠ ∞) :
    ENNReal.ofReal
        (Φ δ * (1 - (((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
          (klDiv (P (θ j)) (P (θ k))).toReal + Real.log 2) / Real.log M)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have hPθ : ∀ j : Fin M, IsProbabilityMeasure ((P ∘ θ) j) := fun j ↦
    (inferInstance : IsProbabilityMeasure (P (θ j)))
  have hle := mutualInfo_uniformHypothesisJoint_le_pairwise_klDiv (P ∘ θ)
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum_ne : (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞)⁻¹ *
      ∑ j : Fin M, ∑ k : Fin M, klDiv (P (θ j)) (P (θ k))) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hM0)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hM0)
        (ENNReal.sum_ne_top.mpr fun j _ ↦ ENNReal.sum_ne_top.mpr fun k _ ↦ hfin j k))
  have hmi_ne : mutualInfo (uniformHypothesisJoint (P ∘ θ)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_ne hle
  have htoReal : (mutualInfo (uniformHypothesisJoint (P ∘ θ))).toReal ≤
      ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun j _ ↦ ENNReal.sum_ne_top.mpr fun k _ ↦ hfin j k)] at h1
    have h2 : ∑ j : Fin M, (∑ k : Fin M, klDiv (P (θ j)) (P (θ k))).toReal =
        ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal :=
      Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_sum (fun k _ ↦ hfin j k)
    rw [h2, ← mul_assoc, ← mul_inv, ← sq] at h1
    exact h1
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hmono : Φ δ * (1 - (((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
      (klDiv (P (θ j)) (P (θ k))).toReal + Real.log 2) / Real.log M) ≤
      Φ δ * (1 - ((mutualInfo (uniformHypothesisJoint (P ∘ θ))).toReal + Real.log 2) /
        Real.log M) := by
    refine mul_le_mul_of_nonneg_left ?_ hΦ0
    gcongr
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (fano_minimax_mutualInfo hM P Φ hΦ ψ θ hδ hΦ0 hsep hmi_ne)

/-- Generalized Fano minimax lower bound under a uniform pairwise KL bound `(klDiv).toReal ≤ β`. -/
theorem fano_minimax_kl_pairwise_of_le {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (θ : Fin M → Θ)
    {δ β : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (hfin : ∀ j k : Fin M, klDiv (P (θ j)) (P (θ k)) ≠ ∞)
    (hβ : ∀ j k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal ≤ β) :
    ENNReal.ofReal (Φ δ * (1 - (β + Real.log 2) / Real.log M)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have havg : ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
      (klDiv (P (θ j)) (P (θ k))).toReal ≤ β := by
    have hsum : ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal ≤
        (M : ℝ) ^ 2 * β := by
      calc ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal
        _ ≤ ∑ _j : Fin M, ∑ _k : Fin M, β := Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ hβ j k
        _ = (M : ℝ) ^ 2 * β := by simp [sq, mul_assoc]
    calc ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal
      _ ≤ ((M : ℝ) ^ 2)⁻¹ * ((M : ℝ) ^ 2 * β) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))
      _ = β := inv_mul_cancel_left₀ (pow_ne_zero 2 hMpos.ne') β
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hmono : Φ δ * (1 - (β + Real.log 2) / Real.log M) ≤
      Φ δ * (1 - (((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
        (klDiv (P (θ j)) (P (θ k))).toReal + Real.log 2) / Real.log M) := by
    refine mul_le_mul_of_nonneg_left ?_ hΦ0
    gcongr
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (fano_minimax_kl_pairwise hM P Φ hΦ ψ θ hδ hΦ0 hsep hfin)

/-- Generalized Fano minimax lower bound for `n` i.i.d. observations. -/
theorem fano_minimax_iid_sample {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (n : ℕ) (θ : Fin M → Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (hfin : ∀ j k : Fin M, klDiv (P (θ j)) (P (θ k)) ≠ ∞) :
    ENNReal.ofReal
        (Φ δ * (1 - ((n : ℝ) * (((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
          (klDiv (P (θ j)) (P (θ k))).toReal) + Real.log 2) / Real.log M)) ≤
      minimaxRisk (fun θ₀ ↦ Measure.pi fun _ : Fin n ↦ P θ₀) (metricLoss Φ ψ) := by
  let Pn : Θ → Measure (Fin n → X) := fun θ₀ ↦ Measure.pi fun _ : Fin n ↦ P θ₀
  have hfin_n : ∀ j k : Fin M, klDiv (Pn (θ j)) (Pn (θ k)) ≠ ∞ := by
    intro j k
    dsimp [Pn]
    rw [klDiv_pi_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (hfin j k)
  have hpair := fano_minimax_kl_pairwise hM Pn Φ hΦ ψ θ hδ hΦ0 hsep hfin_n
  have hsum_eq : ∑ j : Fin M, ∑ k : Fin M, (klDiv (Pn (θ j)) (Pn (θ k))).toReal =
      (n : ℝ) * ∑ j : Fin M, ∑ k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal := by
    simp only [Pn, klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [hsum_eq] at hpair
  convert hpair using 3
  ring

/-- Generalized Fano minimax lower bound for `n` i.i.d. observations under a uniform pairwise
KL bound `(klDiv (P (θ j)) (P (θ k))).toReal ≤ β`. -/
theorem fano_minimax_iid_sample_of_le {Θ : Type*} {X : Type*} {E : Type*}
    {M : ℕ} [NeZero M] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (n : ℕ) (θ : Fin M → Θ)
    {δ β : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (hfin : ∀ j k : Fin M, klDiv (P (θ j)) (P (θ k)) ≠ ∞)
    (hβ : ∀ j k : Fin M, (klDiv (P (θ j)) (P (θ k))).toReal ≤ β) :
    ENNReal.ofReal (Φ δ * (1 - ((n : ℝ) * β + Real.log 2) / Real.log M)) ≤
      minimaxRisk (fun θ₀ ↦ Measure.pi fun _ : Fin n ↦ P θ₀) (metricLoss Φ ψ) := by
  let Pn : Θ → Measure (Fin n → X) := fun θ₀ ↦ Measure.pi fun _ : Fin n ↦ P θ₀
  have hfin_n : ∀ j k : Fin M, klDiv (Pn (θ j)) (Pn (θ k)) ≠ ∞ := by
    intro j k
    dsimp [Pn]
    rw [klDiv_pi_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (hfin j k)
  have hβ_n : ∀ j k : Fin M, (klDiv (Pn (θ j)) (Pn (θ k))).toReal ≤ (n : ℝ) * β := by
    intro j k
    dsimp [Pn]
    rw [klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left (hβ j k) (Nat.cast_nonneg n)
  exact fano_minimax_kl_pairwise_of_le hM Pn Φ hΦ ψ θ hδ hΦ0 hsep hfin_n hβ_n

/-! ### Yang–Barron Global Metric-Entropy Minimax Lower Bound -/

/-- A family `Q : Fin N → Measure X` of probability measures is an `ε`-KL cover of `{P θ | θ ∈ S}`
if every `P θ` (`θ ∈ S`) lies within KL divergence `ENNReal.ofReal ε` of some `Q i`. -/
def IsKLCover {Θ : Type*} {X : Type*} [MeasurableSpace X] {N : ℕ}
    (P : Θ → Measure X) (S : Set Θ) (Q : Fin N → Measure X) (ε : ℝ) : Prop :=
  (∀ i, IsProbabilityMeasure (Q i)) ∧
    ∀ θ ∈ S, ∃ i : Fin N, klDiv (P θ) (Q i) ≤ ENNReal.ofReal ε

theorem isKLCover_def {Θ : Type*} {X : Type*} [MeasurableSpace X] {N : ℕ}
    (P : Θ → Measure X) (S : Set Θ) (Q : Fin N → Measure X) (ε : ℝ) :
    IsKLCover P S Q ε ↔
      (∀ i, IsProbabilityMeasure (Q i)) ∧
        ∀ θ ∈ S, ∃ i : Fin N, klDiv (P θ) (Q i) ≤ ENNReal.ofReal ε := by
  rfl

@[simp]
theorem isKLCover_iff {Θ : Type*} {X : Type*} [MeasurableSpace X] {N : ℕ}
    (P : Θ → Measure X) (S : Set Θ) (Q : Fin N → Measure X) (ε : ℝ) :
    IsKLCover P S Q ε ↔
      (∀ i, IsProbabilityMeasure (Q i)) ∧
        ∀ θ ∈ S, ∃ i : Fin N, klDiv (P θ) (Q i) ≤ ENNReal.ofReal ε := by
  rfl

private theorem lintegral_ofReal_neg_llr_le {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∫⁻ x, ENNReal.ofReal (-llr μ ν x) ∂μ ≤ ν Set.univ := by
  have hdens : μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
  have hmeas : Measurable (μ.rnDeriv ν) := Measure.measurable_rnDeriv μ ν
  have hmeas_neg : Measurable fun x ↦ ENNReal.ofReal (-llr μ ν x) :=
    ENNReal.measurable_ofReal.comp (hmeas.ennreal_toReal.log.neg)
  calc ∫⁻ x, ENNReal.ofReal (-llr μ ν x) ∂μ
    _ = ∫⁻ x, ENNReal.ofReal (-llr μ ν x) ∂(ν.withDensity (μ.rnDeriv ν)) := by
      nth_rw 1 [hdens]
    _ = ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (-llr μ ν x) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul₀ hmeas.aemeasurable hmeas_neg.aemeasurable
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
      set y := (μ.rnDeriv ν x).toReal
      have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
      have hy_cast : μ.rnDeriv ν x = ENNReal.ofReal y := (ENNReal.ofReal_toReal hx).symm
      rw [hy_cast, ← ENNReal.ofReal_mul hy0, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [llr]
      by_cases hy_zero : y = 0
      · simp [hy_zero]
      · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_zero)
        by_cases hy_le : y ≤ 1
        · have hlog : -Real.log y ≤ y⁻¹ := by
            have h1 : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
            rw [Real.log_inv] at h1
            linarith
          calc y * (-Real.log y) ≤ y * y⁻¹ := mul_le_mul_of_nonneg_left hlog hy0
            _ = 1 := mul_inv_cancel₀ hy_pos.ne'
        · push Not at hy_le
          have hlog : 0 ≤ Real.log y := Real.log_nonneg hy_le.le
          nlinarith
    _ = ν Set.univ := by simp

/-- Mixture domination bound: the KL divergence from a probability measure `μ` to the uniform
mixture `uniformMixture Q` exceeds `klDiv μ (Q i)` by at most `log N`. -/
theorem klDiv_le_uniformMixture_add_log {X : Type*} [MeasurableSpace X]
    {N : ℕ} [NeZero N] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Fin N → Measure X) [∀ i, IsProbabilityMeasure (Q i)] (i : Fin N) :
    klDiv μ (uniformMixture Q) ≤ klDiv μ (Q i) + ENNReal.ofReal (Real.log N) := by
  by_cases hfin : klDiv μ (Q i) = ∞
  · simp [hfin]
  obtain ⟨hμQ, hintQ⟩ := klDiv_ne_top_iff.mp hfin
  have hmix_prob : IsProbabilityMeasure (uniformMixture Q) :=
    isProbabilityMeasure_uniformMixture Q
  let c : ℝ≥0 := (N : ℝ≥0)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hle_mix : c • Q i ≤ uniformMixture Q := by
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    rw [uniformMixture_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hcoeff : (c : ℝ≥0∞) = (N : ℝ≥0∞)⁻¹ := by
      simp [c, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    rw [hcoeff]
    exact Finset.single_le_sum (f := fun k : Fin N ↦ (N : ℝ≥0∞)⁻¹ * Q k A)
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have hfin_cQ : IsFiniteMeasure (c • Q i) := by infer_instance
  have hμcQ : μ ≪ c • Q i :=
    hμQ.trans (Measure.AbsolutelyContinuous.smul_right Measure.AbsolutelyContinuous.rfl
      (ENNReal.coe_ne_zero.mpr hc0))
  have hcQM : c • Q i ≪ uniformMixture Q := Measure.absolutelyContinuous_of_le hle_mix
  have hμM : μ ≪ uniformMixture Q := hμcQ.trans hcQM
  have hrn_le : μ.rnDeriv (uniformMixture Q) ≤ᵐ[μ] fun x ↦ (N : ℝ≥0∞) * μ.rnDeriv (Q i) x := by
    have h1 := Measure.rnDeriv_mul_rnDeriv
      (μ := μ) (ν := c • Q i) (κ := uniformMixture Q) hμcQ
    have h2 : (c • Q i).rnDeriv (uniformMixture Q) ≤ᵐ[uniformMixture Q] 1 :=
      Measure.rnDeriv_le_one_of_le hle_mix
    have h3 : μ.rnDeriv (c • Q i) =ᵐ[Q i] c⁻¹ • μ.rnDeriv (Q i) :=
      Measure.rnDeriv_smul_right μ (Q i) hc0
    have h1' := hμM.ae_eq h1
    have h2' := hμM h2
    have h3' := hμQ.ae_eq h3
    filter_upwards [h1', h2', h3'] with x hx1 hx2 hx3
    have hc_inv : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = (N : ℝ≥0∞) := by
      simp [c]
    calc μ.rnDeriv (uniformMixture Q) x
      _ = μ.rnDeriv (c • Q i) x * (c • Q i).rnDeriv (uniformMixture Q) x := hx1.symm
      _ ≤ μ.rnDeriv (c • Q i) x * 1 := mul_le_mul_right hx2 _
      _ = (N : ℝ≥0∞) * μ.rnDeriv (Q i) x := by
        rw [mul_one, hx3, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, hc_inv]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hllr_le : llr μ (uniformMixture Q) ≤ᵐ[μ] fun x ↦ Real.log N + llr μ (Q i) x := by
    filter_upwards [hrn_le, Measure.rnDeriv_pos hμM,
      hμM (Measure.rnDeriv_ne_top μ (uniformMixture Q)),
      Measure.rnDeriv_pos hμQ, hμQ (Measure.rnDeriv_ne_top μ (Q i))] with
      x hle hposM htopM hposQ htopQ
    dsimp [llr]
    have hyM : 0 < (μ.rnDeriv (uniformMixture Q) x).toReal :=
      ENNReal.toReal_pos hposM.ne' htopM
    have hyQ : 0 < (μ.rnDeriv (Q i) x).toReal :=
      ENNReal.toReal_pos hposQ.ne' htopQ
    have htoR : (μ.rnDeriv (uniformMixture Q) x).toReal ≤
        (N : ℝ) * (μ.rnDeriv (Q i) x).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) htopQ) hle
      simpa using h
    calc Real.log (μ.rnDeriv (uniformMixture Q) x).toReal
      _ ≤ Real.log ((N : ℝ) * (μ.rnDeriv (Q i) x).toReal) := Real.log_le_log hyM htoR
      _ = Real.log N + Real.log (μ.rnDeriv (Q i) x).toReal :=
        Real.log_mul hNpos.ne' hyQ.ne'
  have hint_upper : Integrable (fun x ↦ Real.log N + llr μ (Q i) x) μ :=
    (integrable_const (Real.log N)).add hintQ
  have hintM : Integrable (llr μ (uniformMixture Q)) μ := by
    have hmeas_llr : Measurable (llr μ (uniformMixture Q)) :=
      (Measure.measurable_rnDeriv μ (uniformMixture Q)).ennreal_toReal.log
    have hpos_part : Integrable (fun x ↦ max (llr μ (uniformMixture Q) x) 0) μ := by
      refine ⟨(hmeas_llr.sup measurable_const).aestronglyMeasurable, ?_⟩
      have h0 : (0 : X → ℝ) ≤ᵐ[μ] fun x ↦ max (llr μ (uniformMixture Q) x) 0 :=
        Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
      rw [hasFiniteIntegral_iff_ofReal h0]
      have hmax_eq : ∀ x, ENNReal.ofReal (max (llr μ (uniformMixture Q) x) 0) =
          ENNReal.ofReal (llr μ (uniformMixture Q) x) := fun x ↦ by
        rcases le_total (llr μ (uniformMixture Q) x) 0 with hle | hge
        · simp [max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
        · simp [max_eq_left hge]
      simp_rw [hmax_eq]
      have hupper_max : Integrable (fun x ↦ max (Real.log N + llr μ (Q i) x) 0) μ :=
        hint_upper.sup (integrable_zero _ _ μ)
      have hupper_lt : ∫⁻ x, ENNReal.ofReal (Real.log N + llr μ (Q i) x) ∂μ < ⊤ := by
        have h0u : (0 : X → ℝ) ≤ᵐ[μ] fun x ↦ max (Real.log N + llr μ (Q i) x) 0 :=
          Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
        have h1 := (hasFiniteIntegral_iff_ofReal h0u).1 hupper_max.2
        have hmax_u : ∀ x, ENNReal.ofReal (max (Real.log N + llr μ (Q i) x) 0) =
            ENNReal.ofReal (Real.log N + llr μ (Q i) x) := fun x ↦ by
          rcases le_total (Real.log N + llr μ (Q i) x) 0 with hle | hge
          · simp [max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
          · simp [max_eq_left hge]
        simpa [hmax_u] using h1
      calc ∫⁻ x, ENNReal.ofReal (llr μ (uniformMixture Q) x) ∂μ
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.log N + llr μ (Q i) x) ∂μ :=
          lintegral_mono_ae (hllr_le.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
        _ < ⊤ := hupper_lt
    have hneg_part : Integrable (fun x ↦ max (-llr μ (uniformMixture Q) x) 0) μ := by
      refine ⟨(hmeas_llr.neg.sup measurable_const).aestronglyMeasurable, ?_⟩
      have h0 : (0 : X → ℝ) ≤ᵐ[μ] fun x ↦ max (-llr μ (uniformMixture Q) x) 0 :=
        Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
      rw [hasFiniteIntegral_iff_ofReal h0]
      have hmax_eq : ∀ x, ENNReal.ofReal (max (-llr μ (uniformMixture Q) x) 0) =
          ENNReal.ofReal (-llr μ (uniformMixture Q) x) := fun x ↦ by
        rcases le_total (-llr μ (uniformMixture Q) x) 0 with hle | hge
        · simp [max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
        · simp [max_eq_left hge]
      simp_rw [hmax_eq]
      calc ∫⁻ x, ENNReal.ofReal (-llr μ (uniformMixture Q) x) ∂μ
        _ ≤ (uniformMixture Q) Set.univ := lintegral_ofReal_neg_llr_le μ (uniformMixture Q) hμM
        _ < ⊤ := measure_lt_top _ _
    have hsub_eq : (fun x ↦ max (llr μ (uniformMixture Q) x) 0 -
        max (-llr μ (uniformMixture Q) x) 0) = llr μ (uniformMixture Q) := by
      ext x
      rcases le_total (llr μ (uniformMixture Q) x) 0 with hle | hge
      · have hneg : 0 ≤ -llr μ (uniformMixture Q) x := neg_nonneg.mpr hle
        simp [max_eq_right hle, max_eq_left hneg]
      · have hneg : -llr μ (uniformMixture Q) x ≤ 0 := neg_nonpos.mpr hge
        simp [max_eq_left hge, max_eq_right hneg]
    rw [← hsub_eq]
    exact hpos_part.sub hneg_part
  rw [klDiv_of_ac_of_integrable hμM hintM, klDiv_of_ac_of_integrable hμQ hintQ]
  simp only [probReal_univ, add_sub_cancel_right]
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (NeZero.pos N))
  have hint_le : ∫ x, llr μ (uniformMixture Q) x ∂μ ≤
      (∫ x, llr μ (Q i) x ∂μ) + Real.log N := by
    calc ∫ x, llr μ (uniformMixture Q) x ∂μ
      _ ≤ ∫ x, (Real.log N + llr μ (Q i) x) ∂μ := integral_mono_ae hintM hint_upper hllr_le
      _ = (∫ _x, Real.log N ∂μ) + ∫ x, llr μ (Q i) x ∂μ :=
        integral_add (integrable_const _) hintQ
      _ = (∫ x, llr μ (Q i) x ∂μ) + Real.log N := by
        simp [add_comm]
  have hkl_nonneg : 0 ≤ ∫ x, llr μ (Q i) x ∂μ := by
    have h0 := klDiv_of_ac_of_integrable hμQ hintQ
    simp only [probReal_univ, add_sub_cancel_right] at h0
    by_contra hlt
    push Not at hlt
    have hzero : klDiv μ (Q i) = 0 := h0.trans (ENNReal.ofReal_of_nonpos hlt.le)
    have heq : μ = Q i := klDiv_eq_zero_iff.mp hzero
    subst heq
    rw [integral_congr_ae (llr_self _)] at hlt
    simp at hlt
  exact (ENNReal.ofReal_le_ofReal hint_le).trans (ENNReal.ofReal_add hkl_nonneg hlogN).le

/-- Yang–Barron global metric-entropy minimax lower bound combining a `2δ`-separated packing of
size `M` in `S` with an `ε`-KL cover of size `N`. -/
theorem yangBarron_packing_covering_lower {Θ : Type*} {X : Type*} {E : Type*}
    {M N : ℕ} [NeZero M] [NeZero N] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (S : Set Θ)
    (θ : Fin M → Θ) (hθS : ∀ j : Fin M, θ j ∈ S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (Q : Fin N → Measure X) {ε : ℝ} (hε : 0 ≤ ε) (hcov : IsKLCover P S Q ε) :
    ENNReal.ofReal (Φ δ * (1 - (ε + Real.log N + Real.log 2) / Real.log M)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  rcases hcov with ⟨hQprob, hQcov⟩
  let Qbar := uniformMixture Q
  have hQbar : IsProbabilityMeasure Qbar := isProbabilityMeasure_uniformMixture Q
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (NeZero.pos N))
  have hkl_j : ∀ j : Fin M, klDiv (P (θ j)) Qbar ≤ ENNReal.ofReal (ε + Real.log N) := by
    intro j
    obtain ⟨i, hi⟩ := hQcov (θ j) (hθS j)
    calc klDiv (P (θ j)) Qbar
      _ ≤ klDiv (P (θ j)) (Q i) + ENNReal.ofReal (Real.log N) :=
        klDiv_le_uniformMixture_add_log (P (θ j)) Q i
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (Real.log N) := by gcongr
      _ = ENNReal.ofReal (ε + Real.log N) := (ENNReal.ofReal_add hε hlogN).symm
  have hfin_j : ∀ j : Fin M, klDiv (P (θ j)) Qbar ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_j j)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have havg : (M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Qbar).toReal ≤ ε + Real.log N := by
    have hsum : ∑ j : Fin M, (klDiv (P (θ j)) Qbar).toReal ≤ (M : ℝ) * (ε + Real.log N) := by
      calc ∑ j : Fin M, (klDiv (P (θ j)) Qbar).toReal
        _ ≤ ∑ _j : Fin M, (ε + Real.log N) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_j j)
            rwa [ENNReal.toReal_ofReal (add_nonneg hε hlogN)] at h1
        _ = (M : ℝ) * (ε + Real.log N) := by simp; ring
    calc (M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Qbar).toReal
      _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (ε + Real.log N)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
      _ = ε + Real.log N := inv_mul_cancel_left₀ hMpos.ne' _
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hmono : Φ δ * (1 - (ε + Real.log N + Real.log 2) / Real.log M) ≤
      Φ δ * (1 - ((M : ℝ)⁻¹ * ∑ j : Fin M, (klDiv (P (θ j)) Qbar).toReal + Real.log 2) /
        Real.log M) := by
    refine mul_le_mul_of_nonneg_left ?_ hΦ0
    gcongr
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (fano_minimax_kl_reference hM P Φ hΦ ψ θ hδ hΦ0 hsep Qbar hfin_j)

/-- Corollary of `yangBarron_packing_covering_lower` under the standard entropy-balance condition
`ε + log N + log 2 ≤ (log M) / 2`. -/
theorem yangBarron_half_lower_of_entropy_balance {Θ : Type*} {X : Type*} {E : Type*}
    {M N : ℕ} [NeZero M] [NeZero N] [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hM : 2 ≤ M) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (S : Set Θ)
    (θ : Fin M → Θ) (hθS : ∀ j : Fin M, θ j ∈ S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    (Q : Fin N → Measure X) {ε : ℝ} (hε : 0 ≤ ε) (hcov : IsKLCover P S Q ε)
    (hbal : ε + Real.log N + Real.log 2 ≤ Real.log M / 2) :
    ENNReal.ofReal (Φ δ / 2) ≤ minimaxRisk P (metricLoss Φ ψ) := by
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hdiv : (ε + Real.log N + Real.log 2) / Real.log M ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogM]
    linarith
  have hmono : Φ δ / 2 ≤ Φ δ * (1 - (ε + Real.log N + Real.log 2) / Real.log M) := by
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (yangBarron_packing_covering_lower hM P Φ hΦ ψ S θ hθS hδ hΦ0 hsep Q hε hcov)

/-! ### Non-Vacuity Witnesses -/

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h
    linarith
  have hpos := Real.exp_pos (1 / 2)
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
    calc (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  linarith

/-- Concrete multi-point Gaussian location witness (`M = 8`, `n ≥ 1` i.i.d. samples) verifying
non-vacuity and strict positivity of `fano_minimax_iid_sample`. -/
theorem exists_fano_gaussian_witness (n : ℕ) (hn : 0 < n) :
    let P : ℝ → Measure (Fin n → ℝ) := fun θ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal θ 1
    let δ : ℝ := Real.sqrt (Real.log 8 / (196 * n))
    0 < δ ^ 2 * (1 - ((n : ℝ) * (98 * δ ^ 2) + Real.log 2) / Real.log 8) ∧
      ENNReal.ofReal (δ ^ 2 * (1 - ((n : ℝ) * (98 * δ ^ 2) + Real.log 2) / Real.log 8)) ≤
        minimaxRisk P (metricLoss (fun t ↦ t ^ 2) id) := by
  intro P δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8_pos : 0 < Real.log 8 := by linarith
  have hrad_pos : 0 < Real.log 8 / (196 * (n : ℝ)) := by positivity
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = Real.log 8 / (196 * (n : ℝ)) := Real.sq_sqrt hrad_pos.le
  have hval : δ ^ 2 * (1 - ((n : ℝ) * (98 * δ ^ 2) + Real.log 2) / Real.log 8) = δ ^ 2 / 6 := by
    have hn_eq : (n : ℝ) * (98 * δ ^ 2) = Real.log 8 / 2 := by
      rw [hδ_sq]
      field_simp [hn_pos.ne']
      norm_num
    rw [hn_eq, hlog8]
    field_simp [hlog2_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hval, hδ_sq]
    positivity
  · let θ : Fin 8 → ℝ := fun j ↦ 2 * δ * (j : ℝ)
    have hΦ : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) := fun _ ha _ _ hab ↦
      pow_le_pow_left₀ ha hab 2
    have hsep : ∀ j k : Fin 8, j ≠ k → 2 * δ ≤ dist (id (θ j)) (id (θ k)) := by
      intro j k hjk
      simp only [id_eq, Real.dist_eq, θ]
      have hdiff : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
        have hne : (j : ℤ) ≠ (k : ℤ) := fun h ↦ hjk (Fin.ext (Int.ofNat.inj h))
        have habs : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast habs
      have heq : 2 * δ * (j : ℝ) - 2 * δ * (k : ℝ) = 2 * δ * ((j : ℝ) - (k : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith
    have hfin : ∀ j k : Fin 8, klDiv (gaussianReal (θ j) 1) (gaussianReal (θ k) 1) ≠ ∞ :=
      fun j k ↦ klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
    have hβ : ∀ j k : Fin 8,
        (klDiv (gaussianReal (θ j) 1) (gaussianReal (θ k) 1)).toReal ≤ 98 * δ ^ 2 := by
      intro j k
      rw [toReal_klDiv_gaussianReal_same_var (θ j) (θ k) one_ne_zero]
      simp only [NNReal.coe_one, mul_one, θ]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hj7 : (j : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ k.2
      have hsq : ((j : ℝ) - (k : ℝ)) ^ 2 ≤ 49 := by nlinarith
      have hdiff_sq : (2 * δ * (j : ℝ) - 2 * δ * (k : ℝ)) ^ 2 / 2 =
          2 * δ ^ 2 * ((j : ℝ) - (k : ℝ)) ^ 2 := by ring
      rw [hdiff_sq]
      nlinarith [sq_nonneg δ]
    exact fano_minimax_iid_sample_of_le (by decide : 2 ≤ 8) (fun θ₀ ↦ gaussianReal θ₀ 1)
      (fun t ↦ t ^ 2) hΦ id n θ hδ0 (sq_nonneg δ) hsep hfin hβ

private theorem gaussian_cover_Icc_half :
    IsKLCover (fun θ : ℝ ↦ gaussianReal θ 1) (Set.Icc (-1 : ℝ) 1)
      (fun _ : Fin 1 ↦ gaussianReal 0 1) (1 / 2) := by
  refine ⟨fun _ ↦ inferInstance, fun θ₀ hθ₀ ↦ ⟨0, ?_⟩⟩
  rw [klDiv_gaussianReal_same_var θ₀ 0 one_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rcases hθ₀ with ⟨hlo, hhi⟩
  nlinarith

private theorem gaussian_grid8_mem_Icc (j : Fin 8) :
    (-1 + 2 * (j : ℝ) / 7) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj7 : (j : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.2
  refine ⟨?_, ?_⟩ <;> linarith

private theorem gaussian_grid8_sep (j k : Fin 8) (hjk : j ≠ k) :
    2 * (1 / 7 : ℝ) ≤ dist (id (-1 + 2 * (j : ℝ) / 7)) (id (-1 + 2 * (k : ℝ) / 7)) := by
  simp only [id_eq, Real.dist_eq]
  have hdiff : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
    have hne : (j : ℤ) ≠ (k : ℤ) := fun h ↦ hjk (Fin.ext (Int.ofNat.inj h))
    have habs : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast habs
  have heq : (-1 + 2 * (j : ℝ) / 7) - (-1 + 2 * (k : ℝ) / 7) =
      (2 / 7 : ℝ) * ((j : ℝ) - (k : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
  nlinarith

private theorem yangBarron_abstract_grid8_bound
    (P : ℝ → Measure ℝ) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Fin 1 → Measure ℝ) (hcov : IsKLCover P (Set.Icc (-1 : ℝ) 1) Q (1 / 2)) :
    ENNReal.ofReal ((1 / 7 : ℝ) ^ 2 * (1 - (1 / 2 + Real.log 1 + Real.log 2) / Real.log 8)) ≤
      minimaxRisk P (metricLoss (fun t ↦ t ^ 2) id) := by
  have hΦ : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) := fun _ ha _ _ hab ↦
    pow_le_pow_left₀ ha hab 2
  have hδ0 : (0 : ℝ) ≤ 1 / 7 := by norm_num
  have hΦ0 : (0 : ℝ) ≤ (fun t : ℝ ↦ t ^ 2) (1 / 7) := by norm_num
  have hε0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    yangBarron_packing_covering_lower (M := 8) (N := 1) (by decide : 2 ≤ 8)
      P (fun t ↦ t ^ 2) hΦ id (Set.Icc (-1) 1) (fun j : Fin 8 ↦ -1 + 2 * (j : ℝ) / 7)
      gaussian_grid8_mem_Icc hδ0 hΦ0 gaussian_grid8_sep Q hε0 hcov

/-- Concrete Gaussian cover and 8-point grid packing witness on `[-1, 1]` verifying non-vacuity
and strict positivity of `yangBarron_packing_covering_lower`. -/
theorem exists_yangBarron_cover_witness :
    let P : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let S : Set ℝ := Set.Icc (-1) 1
    let Q : Fin 1 → Measure ℝ := fun _ ↦ gaussianReal 0 1
    0 < (1 / 7 : ℝ) ^ 2 * (1 - (1 / 2 + Real.log 1 + Real.log 2) / Real.log 8) ∧
      IsKLCover P S Q (1 / 2) ∧
      ENNReal.ofReal ((1 / 7 : ℝ) ^ 2 * (1 - (1 / 2 + Real.log 1 + Real.log 2) / Real.log 8)) ≤
        minimaxRisk P (metricLoss (fun t ↦ t ^ 2) id) := by
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog2_half := one_half_le_log_two
  refine ⟨?_, gaussian_cover_Icc_half,
    yangBarron_abstract_grid8_bound (fun θ : ℝ ↦ gaussianReal θ 1)
      (fun _ : Fin 1 ↦ gaussianReal 0 1) gaussian_cover_Icc_half⟩
  rw [Real.log_one, hlog8]
  have hpos_fac : 0 < 1 - (1 / 2 + 0 + Real.log 2) / (3 * Real.log 2) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  positivity

end Statistics.MinimaxBounds
