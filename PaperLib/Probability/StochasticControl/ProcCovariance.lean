module

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import PaperLib.Probability.StochasticControl.ControllabilityGramian
public import PaperLib.Probability.StochasticControl.LinearSDEVariation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Process Covariance, Itô Orthogonality, and Open-Loop Covariance Steering

This module builds directly on `ProbabilityTheory.vecMean`, `ProbabilityTheory.vecCov`,
`ProbabilityTheory.IsVecUncorrelated`, `ProbabilityTheory.detWienerIntegralIoc`,
`ProbabilityTheory.IsLinearItoProcessOn`, and `Matrix.caratheodorySteeringControl` to develop
second-order covariance calculus for deterministic-kernel multidimensional Wiener–Itô integrals
and exact finite-horizon open-loop covariance steering for linear Itô SDEs under standard Lean
axioms:

1. **Vector moment congruence and orthogonal additivity helpers**:
   `ProbabilityTheory.vecMean_congr_ae`, `ProbabilityTheory.vecCov_congr_ae`,
   `ProbabilityTheory.isVecUncorrelated_of_integral_mul_eq_zero`,
   `ProbabilityTheory.isVecUncorrelated_of_integral_mul_eq_zero_left`,
   `ProbabilityTheory.vecCov_add_of_integral_mul_eq_zero`, and
   `ProbabilityTheory.vecCov_add_of_integral_mul_eq_zero_left`.
2. **Itô orthogonality, covariance matrix, and quadratic expectations of
   `detWienerIntegralIoc`**:
   `ProbabilityTheory.integral_mul_detWienerIntegralIoc_eq_zero`,
   `ProbabilityTheory.isVecUncorrelated_detWienerIntegralIoc_of_stronglyMeasurable`,
   `ProbabilityTheory.integral_detWienerIntegralIoc_mul_detWienerIntegralIoc`,
   `ProbabilityTheory.vecCov_detWienerIntegralIoc`,
   `ProbabilityTheory.vecCov_add_detWienerIntegralIoc`, and
   `ProbabilityTheory.integral_quadForm_add_detWienerIntegralIoc`.
3. **Non-delayed finite-horizon open-loop covariance steering**:
   `ProbabilityTheory.exists_isLinearItoProcessOn_vecCov_eq_of_init`,
   `ProbabilityTheory.exists_isLinearItoProcessOn_vecCov_eq`, and the concrete `Fin 2`
   non-vacuity witness `ProbabilityTheory.exists_linearItoProcessOn_vecCov_eq_fin_two`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Private Measure, Integrability, Predictability, and Positivity Helpers -/

section PrivateHelpers

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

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
  ⟨hpred, fun S ↦ by simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hmem S⟩

private lemma nnvolume_map_coe_Ioc (a b : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b =
      ((↑) : ℝ≥0 → ℝ) ⁻¹' (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) := by
    ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [hpre, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc),
    TauCeti.map_coe_nnvolume, Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, a.coe_nonneg.trans h2.le⟩⟩

private lemma intervalIntegral_eq_setIntegral_Ioc_nnvolume {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → E) :
    ∫ s in (a : ℝ)..(b : ℝ), g s = ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    ← nnvolume_map_coe_Ioc a b, hemb.integral_map]

private lemma intervalIntegrable_of_integrableOn_nnvolume {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ → E}
    (hg : IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Set.Ioc a b) nnvolume) :
    IntervalIntegrable g volume (a : ℝ) (b : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [IntegrableOn, ← nnvolume_map_coe_Ioc a b, hemb.integrable_map_iff]
  exact hg

private lemma det_prod_memLp_of_brownianIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ≥0 → ℝ} (hg : BrownianIntegrable ℱ P (fun s _ ↦ g s)) (b : ℝ≥0) :
    MemLp g 2 (timeMeasure b) := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hg_sm : StronglyMeasurable g :=
    (hg.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω₀)))
  have hsq_left : Integrable (fun s : ℝ≥0 ↦ ∫ _ : Ω, g s ^ 2 ∂P) (timeMeasure b) :=
    (hg.memLp_timeMeasure b).integrable_sq.integral_prod_left
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq_left
  exact (memLp_two_iff_integrable_sq hg_sm.aestronglyMeasurable).mpr hsq_left

private lemma integral_detWiener_prod_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ≥0} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then g₁ (s : ℝ) else 0))
    (hg₂ : BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then g₂ (s : ℝ) else 0)) :
    (∫ p : ℝ≥0 × Ω,
        (if p.1 ∈ Set.Ioc a b then g₁ (p.1 : ℝ) else 0) *
          (if p.1 ∈ Set.Ioc a b then g₂ (p.1 : ℝ) else 0) ∂((timeMeasure b).prod P)) =
        (∫ s in (a : ℝ)..(b : ℝ), g₁ s * g₂ s) ∧
      IntervalIntegrable (fun s ↦ g₁ s * g₂ s) volume (a : ℝ) (b : ℝ) := by
  let φ₁ : ℝ≥0 → ℝ := fun s ↦ if s ∈ Set.Ioc a b then g₁ (s : ℝ) else 0
  let φ₂ : ℝ≥0 → ℝ := fun s ↦ if s ∈ Set.Ioc a b then g₂ (s : ℝ) else 0
  have hφ_int : Integrable (fun s : ℝ≥0 ↦ φ₁ s * φ₂ s) (timeMeasure b) :=
    (det_prod_memLp_of_brownianIntegrable hg₁ b).integrable_mul
      (det_prod_memLp_of_brownianIntegrable hg₂ b)
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ φ₁ p.1 * φ₂ p.1) ((timeMeasure b).prod P) :=
    (hg₁.memLp_timeMeasure b).integrable_mul (hg₂.memLp_timeMeasure b)
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 b := Set.Ioc_subset_Ioc_left zero_le
  have hind_int : IntegrableOn (fun s : ℝ≥0 ↦ g₁ (s : ℝ) * g₂ (s : ℝ)) (Set.Ioc a b) nnvolume := by
    rw [timeMeasure_eq_nnvolume_restrict_local] at hφ_int
    refine IntegrableOn.congr_fun (hφ_int.mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun s hs ↦ ?_) (measurableSet_Ioc (a := a) (b := b))
    dsimp only [φ₁, φ₂]; rw [ite_left hs, ite_left hs]
  refine ⟨?_, intervalIntegrable_of_integrableOn_nnvolume hab hind_int⟩
  calc ∫ p : ℝ≥0 × Ω, φ₁ p.1 * φ₂ p.1 ∂((timeMeasure b).prod P)
      = ∫ s : ℝ≥0, ∫ _ : Ω, φ₁ s * φ₂ s ∂P ∂(timeMeasure b) :=
        integral_prod _ hprod_int
    _ = ∫ s : ℝ≥0, φ₁ s * φ₂ s ∂(timeMeasure b) := by
        simp [integral_const, probReal_univ]
    _ = ∫ s in Set.Ioc 0 b,
        (Set.Ioc a b).indicator (fun u ↦ g₁ (u : ℝ) * g₂ (u : ℝ)) s ∂nnvolume := by
        rw [timeMeasure_eq_nnvolume_restrict_local]
        refine setIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := b)) fun s _ ↦ ?_
        dsimp only [φ₁, φ₂]
        by_cases hs : s ∈ Set.Ioc a b
        · rw [ite_left hs, ite_left hs, Set.indicator_of_mem hs]
        · rw [ite_right hs, ite_right hs, mul_zero, Set.indicator_of_notMem hs]
    _ = ∫ s in Set.Ioc a b, g₁ (s : ℝ) * g₂ (s : ℝ) ∂nnvolume := by
        rw [setIntegral_indicator (measurableSet_Ioc (a := a) (b := b)),
          Set.inter_eq_right.mpr hsub]
    _ = ∫ s in (a : ℝ)..(b : ℝ), g₁ s * g₂ s :=
        (intervalIntegral_eq_setIntegral_Ioc_nnvolume hab (fun s ↦ g₁ s * g₂ s)).symm

private lemma integral_detWienerIntegralIoc_coord_eq_zero {Ω n ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    (i : n) :
    ∫ ω, detWienerIntegralIoc hW a b K ω i ∂P = 0 := by
  by_cases hab : a < b
  · have hsum_int : ∀ j : ι, Integrable (fun ω ↦
        (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω) P :=
      fun j ↦ by
        have : IsProbabilityMeasure P := ((hW j).hasLaw_eval 0).isProbabilityMeasure
        exact (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).sub
          ((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a)).integrable one_le_two
    simp_rw [detWienerIntegralIoc_apply, ite_left hab]
    refine (integral_finsetSum Finset.univ fun j _ ↦ hsum_int j).trans ?_
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : IsProbabilityMeasure P := ((hW j).hasLaw_eval 0).isProbabilityMeasure
    rw [integral_sub
        (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).integrable one_le_two)
        (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a).integrable one_le_two),
      (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hK i j) b,
      (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hK i j) a, sub_zero]
  · simp [detWienerIntegralIoc_apply, hab]

private lemma itoIntegral_Ioc_left_ae_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} {g : ℝ → ℝ}
    (hg : BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then g (s : ℝ) else 0)) :
    hW.itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then g (s : ℝ) else 0) a =ᵐ[P] 0 := by
  have hstop := (hW.itoIntegral_indicator_Iic_indist hW_cont hg a).ae_eq_eval a
  have hcut0 : (fun t (_ : Ω) ↦ if t ≤ a then
      (if t ∈ Set.Ioc a b then g (t : ℝ) else 0) else 0) = 0 := by
    ext t _
    by_cases hta : t ≤ a
    · simp [hta, not_lt.mpr hta]
    · simp [hta]
  rw [min_self, hcut0] at hstop
  exact hstop.symm.trans ((hW.itoIntegral_zero_indist hW_cont).ae_eq_eval a)

private lemma aestronglyMeasurable_of_indicator_Icc {E : Type*} [TopologicalSpace E] [Zero E]
    {a b : ℝ} {g : ℝ → E} (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact Set.indicator_of_mem hu g

private lemma isStronglyPredictable_ite_lt_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a : ℝ≥0} {z : Ω → ℝ} (hz : StronglyMeasurable[ℱ a] z) :
    IsStronglyPredictable ℱ (fun s ω ↦ if a < s then z ω else 0) := by
  classical
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ if a < p.1 then z p.2 else 0)
  have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _
      (fun p ↦ if a < p.1 then z p.2 else 0) := by
    intro B hB
    have hpre : (fun p : ℝ≥0 × Ω ↦ if a < p.1 then z p.2 else 0) ⁻¹' B =
        (if (0 : ℝ) ∈ B then (Prod.fst ⁻¹' Set.Iic a) else ∅) ∪
          (Set.Ioi a ×ˢ (z ⁻¹' B)) := by
      ext ⟨s, ω⟩
      by_cases hsa : a < s <;> by_cases h0B : (0 : ℝ) ∈ B
      · simp [hsa, h0B]
      · simp [hsa, h0B]
      · simp [hsa, h0B, not_lt.mp hsa]
      · simp [hsa, h0B]
    rw [hpre]
    have h1 : MeasurableSet[ℱ.predictable]
        (if (0 : ℝ) ∈ B then (Prod.fst ⁻¹' Set.Iic a) else ∅) := by
      by_cases h0B : (0 : ℝ) ∈ B
      · rw [ite_left h0B]
        exact (Filtration.measurable_fst_predictable ℱ) measurableSet_Iic
      · rw [ite_right h0B]; exact @MeasurableSet.empty _ ℱ.predictable
    exact h1.union (measurableSet_predictable_Ioi_prod (hz.measurable hB))
  exact hm.stronglyMeasurable

private lemma isPredictableL2ProcessOn_ite_lt_const {Ω n : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (T a : ℝ≥0)
    {Z : Ω → (n → ℝ)} (hZ_meas : ∀ r, StronglyMeasurable[ℱ a] (fun ω ↦ Z ω r))
    (hZ_lp : ∀ r, MemLp (fun ω ↦ Z ω r) 2 P) :
    IsPredictableL2ProcessOn ℱ P T (fun s ω ↦ if a < s then Z ω else 0) := by
  rw [isPredictableL2ProcessOn_iff]
  intro r
  have hcut : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ≤ T then (if a < s then Z ω r else 0) else 0) :=
    (isStronglyPredictable_ite_lt_const ℱ (hZ_meas r)).measurable.isStronglyPredictable_ite_zero
      (P := fun s ↦ s ≤ T) measurableSet_Iic
  have heq : (fun s ω ↦ if s ≤ T then (if a < s then Z ω else 0) r else 0) =
      fun s ω ↦ if s ≤ T then (if a < s then Z ω r else 0) else 0 := by
    ext s ω; by_cases hs : s ≤ T <;> by_cases ha : a < s <;> simp [hs, ha]
  rw [heq]
  refine brownianIntegrable_of_timeMeasure hcut fun S ↦ ?_
  have : IsFiniteMeasure (timeMeasure S) :=
    ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  refine ((hZ_lp r).comp_snd (timeMeasure S)).mono
    (hcut.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  by_cases hs : s ≤ T <;> by_cases ha : a < s <;> simp [hs, ha]

private lemma exists_norm_sq_le_dotProduct_mulVec {n : Type*} [Fintype n]
    {S_target : Matrix n n ℝ} (hS : S_target.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : n → ℝ, μ * ‖x‖ ^ 2 ≤ x ⬝ᵥ (S_target *ᵥ x) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := funext fun i ↦ isEmptyElim i
    rw [hx0, norm_zero, sq, mul_zero, mul_zero, zero_dotProduct]
  · let S : Set (n → ℝ) := Metric.sphere (0 : n → ℝ) 1
    have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by
      simp only [S, Metric.mem_sphere, dist_zero_right]
      exact (pi_norm_const (1 : ℝ)).trans (by simp)⟩
    let f : (n → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (S_target *ᵥ x)
    have hf_cont : Continuous f := by
      change Continuous fun x : n → ℝ ↦ ∑ i : n, x i * ∑ j : n, S_target i j * x j
      fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hS_ne hf_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0; simp only [Metric.mem_sphere, h0, dist_self] at hx₀_mem; norm_num at hx₀_mem
    have hμ_pos : 0 < f x₀ := by simpa only [f, star_trivial] using hS.dotProduct_mulVec_pos hx₀_ne
    refine ⟨f x₀, hμ_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, sq, mul_zero, mul_zero, zero_dotProduct]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ‖x‖⁻¹ • x ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
      have hfu : f (‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * f x := by
        dsimp only [f]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← inv_pow, ← sq]
      have hmin : f x₀ ≤ f (‖x‖⁻¹ • x) := hx₀_min hu_mem
      rw [hfu] at hmin
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx_pos
      calc f x₀ * ‖x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹ * f x) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin hsq_pos.le
        _ = f x := by rw [mul_right_comm, inv_mul_cancel₀ hsq_pos.ne', one_mul]

section MatrixL2Helpers

open scoped Matrix.Norms.L2Operator

private lemma intervalIntegrable_matrix_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} {M : ℝ → Matrix n n ℝ}
    (hM : ∀ i j : n, IntervalIntegrable (fun s ↦ M s i j) volume a b) :
    IntervalIntegrable M volume a b := by
  have heq : M = ∑ i : n, ∑ j : n, fun s ↦ M s i j • Matrix.single i j (1 : ℝ) := by
    ext s r c
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    symm
    calc ∑ i : n, ∑ j : n, M s i j * (if i = r ∧ j = c then 1 else 0)
        = ∑ i : n, (if i = r then M s i c else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hir : i = r
          · subst hir; simp [Finset.sum_ite_eq']
          · simp [hir]
      _ = M s r c := by simp
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ (hM i j).smul_continuousOn continuousOn_const

private noncomputable def evalMatrixEntryCLM {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix n n ℝ →ₗ[ℝ] ℝ)
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma exists_Ioo_posDef_sub_of_tendsto_zero {n : Type*} [Finite n]
    {T : ℝ} (hT : 0 < T) {S_target : Matrix n n ℝ} (hS : S_target.PosDef)
    {M : ℝ → Matrix n n ℝ} (hM_symm : ∀ τ, (M τ).IsSymm)
    (hM_tendsto : Tendsto M (nhdsWithin T (Set.Icc 0 T)) (nhds 0)) :
    ∃ a ∈ Set.Ioo (0 : ℝ) T, (S_target - M a).PosDef := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩,
      Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦
        False.elim (hx (funext fun i ↦ isEmptyElim i))⟩
    rw [Matrix.isHermitian_iff_isSymm]
    exact hS.isHermitian.isSymm.sub (hM_symm (T / 2))
  · obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_norm_sq_le_dotProduct_mulVec hS
    let ε : ℝ := μ / ((Fintype.card n : ℝ) ^ 2 + 1)
    have hε_pos : 0 < ε := by positivity
    have h_entry_ev : ∀ i j : n, ∀ᶠ τ in nhdsWithin T (Set.Icc 0 T), |M τ i j| < ε := by
      intro i j
      have ht : Tendsto (fun τ ↦ M τ i j) (nhdsWithin T (Set.Icc 0 T)) (nhds 0) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM_tendsto) i)) j
      filter_upwards [ht (Metric.ball_mem_nhds 0 hε_pos)] with τ hτ
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] using hτ
    have hall : ∀ᶠ τ in nhdsWithin T (Set.Icc 0 T), ∀ i j : n, |M τ i j| < ε :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ h_entry_ev i j
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hall
    let d : ℝ := min (T / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hT) (half_pos hδ_pos)
    let a : ℝ := T - d
    have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) T := by
      have ha_ge : T / 2 ≤ a := by dsimp only [a, d]; linarith [min_le_left (T / 2) (δ / 2)]
      exact ⟨lt_of_lt_of_le (half_pos hT) ha_ge, sub_lt_self T hd_pos⟩
    have ha_dist : dist a T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_Ioo.2), neg_sub]
      dsimp only [a, d]; linarith [min_le_right (T / 2) (δ / 2), half_lt_self hδ_pos]
    have hM_entry : ∀ i j : n, |M a i j| < ε :=
      hδ ⟨Metric.mem_ball.mpr ha_dist, Set.Ioo_subset_Icc_self ha_Ioo⟩
    refine ⟨a, ha_Ioo, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      exact hS.isHermitian.isSymm.sub (hM_symm a)
    · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_pos]
      have hquad_le : x ⬝ᵥ (M a *ᵥ x) ≤ ((Fintype.card n : ℝ) ^ 2 * ε) * ‖x‖ ^ 2 := by
        have hsum_le : x ⬝ᵥ (M a *ᵥ x) ≤ ∑ i : n, ∑ j : n, |M a i j| * ‖x‖ ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          calc x i * (M a i j * x j) ≤ |x i * (M a i j * x j)| := le_abs_self _
            _ = |M a i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
            _ ≤ |M a i j| * (‖x‖ * ‖x‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j)
                  (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
            _ = |M a i j| * ‖x‖ ^ 2 := by rw [sq]
        have hcoeff : ∑ i : n, ∑ j : n, |M a i j| ≤ (Fintype.card n : ℝ) ^ 2 * ε := by
          calc ∑ i : n, ∑ j : n, |M a i j|
              ≤ ∑ _i : n, ∑ _j : n, ε :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hM_entry i j).le
            _ = (Fintype.card n : ℝ) ^ 2 * ε := by
                simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
        calc x ⬝ᵥ (M a *ᵥ x)
            ≤ ∑ i : n, ∑ j : n, |M a i j| * ‖x‖ ^ 2 := hsum_le
          _ = (∑ i : n, ∑ j : n, |M a i j|) * ‖x‖ ^ 2 := by simp_rw [← Finset.sum_mul]
          _ ≤ ((Fintype.card n : ℝ) ^ 2 * ε) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have hlt : (Fintype.card n : ℝ) ^ 2 * ε < μ := by
        dsimp only [ε]
        have hden : 0 < (Fintype.card n : ℝ) ^ 2 + 1 := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith [hμ_pos]
      exact lt_of_le_of_lt hquad_le
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr hx)))
          (hμ_le x))

private lemma brownianIntegrable_matrix_of_bounded {Ω p q : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype p] [Fintype q] [DecidableEq q]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {M : ℝ → Matrix p q ℝ} {KM : ℝ}
    (hM_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator M))
    (hM_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖M u‖ ≤ KM) :
    ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then M (s : ℝ) i j else 0) := by
  intro i
  have hrow_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u j ↦ M u i j) := by
    have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u j ↦ M u i j) =
        fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator M u i := by
      ext u j; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
    rw [heq]; exact (continuous_apply i).comp_stronglyMeasurable hM_meas
  have hrow_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖fun j ↦ M u i j‖ ≤ max KM 0 := by
    filter_upwards [hM_bdd] with u hu
    refine (pi_norm_le_iff_of_nonneg (le_max_right KM 0)).mpr fun j ↦ ?_
    exact (Matrix.norm_apply_le_l2_opNorm (M u) i j).trans (hu.trans (le_max_left KM 0))
  exact isPredictableL2ProcessOn_iff.mp
    (isPredictableL2ProcessOn_of_bounded ℱ P T hrow_meas hrow_bdd)

private lemma stronglyMeasurable_and_bounded_fundamentalMatrix_mul {n q : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    {A : ℝ → Matrix n n ℝ} {KA : ℝ} {T r : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc 0 T).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖A u‖ ≤ KA)
    (hr : r ∈ Set.Icc 0 T)
    {M : ℝ → Matrix n q ℝ} {KM : ℝ}
    (hM_meas : StronglyMeasurable ((Set.Icc 0 T).indicator M))
    (hM_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖M u‖ ≤ KM) :
    StronglyMeasurable
        ((Set.Icc 0 T).indicator (fun s ↦ Matrix.fundamentalMatrix A r s * M s)) ∧
      ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
        ‖Matrix.fundamentalMatrix A r s * M s‖ ≤ C := by
  have hΦ_cont : ContinuousOn (fun s ↦ Matrix.fundamentalMatrix A r s) (Set.Icc 0 T) :=
    Matrix.continuousOn_fundamentalMatrix_right (aestronglyMeasurable_of_indicator_Icc hA_meas)
      hA_bdd hr
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  let Φ₀ : ℝ → Matrix n n ℝ := fun s ↦ Matrix.fundamentalMatrix A r (max 0 (min T s))
  have hΦ₀_cont : Continuous Φ₀ := hΦ_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left 0 _, max_le (hr.1.trans hr.2) (min_le_left T s)⟩
  have hmul_cont : Continuous (fun p : Matrix n n ℝ × Matrix n q ℝ ↦ p.1 * p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    change Continuous fun p : Matrix n n ℝ × Matrix n q ℝ ↦ ∑ j : n, p.1 i j * p.2 j k; fun_prop
  have hprod_sm : StronglyMeasurable (fun s ↦ Φ₀ s * ((Set.Icc 0 T).indicator M s)) :=
    hmul_cont.comp_stronglyMeasurable (hΦ₀_cont.stronglyMeasurable.prodMk hM_meas)
  have heq_ind : ((Set.Icc 0 T).indicator (fun s ↦ Matrix.fundamentalMatrix A r s * M s)) =
      (Set.Icc 0 T).indicator (fun s ↦ Φ₀ s * ((Set.Icc 0 T).indicator M s)) := by
    ext s i j
    by_cases hs : s ∈ Set.Icc 0 T
    · have hcl : max 0 (min T s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
      simp [Φ₀, hs, hcl]
    · simp [hs]
  refine ⟨heq_ind ▸ hprod_sm.indicator measurableSet_Icc, max CΦ 0 * max KM 0, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hM_bdd] with s hs hMs
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((hCΦ s hs).trans (le_max_left CΦ 0))
    (hMs.trans (le_max_left KM 0)) (norm_nonneg _) (le_max_right CΦ 0))

end MatrixL2Helpers

end PrivateHelpers

/-! ### 1. Vector Moment Congruence and Orthogonal Additivity Helpers -/

section VectorMomentHelpers

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Almost-everywhere congruence for the coordinatewise mean vector `vecMean`. -/
theorem vecMean_congr_ae {P : Measure Ω} {X Y : Ω → ι → ℝ} (hXY : X =ᵐ[P] Y) :
    vecMean P X = vecMean P Y := by
  ext i
  rw [vecMean_apply, vecMean_apply]
  exact integral_congr_ae (hXY.mono fun _ h ↦ congrFun h i)

/-- Almost-everywhere congruence for the coordinatewise covariance matrix `vecCov`. -/
theorem vecCov_congr_ae {P : Measure Ω} {X Y : Ω → ι → ℝ} (hXY : X =ᵐ[P] Y) :
    vecCov P X = vecCov P Y := by
  ext i j
  rw [vecCov_apply, vecCov_apply, covariance, covariance]
  have hi : (fun ω ↦ X ω i) =ᵐ[P] fun ω ↦ Y ω i := hXY.mono fun _ h ↦ congrFun h i
  have hj : (fun ω ↦ X ω j) =ᵐ[P] fun ω ↦ Y ω j := hXY.mono fun _ h ↦ congrFun h j
  rw [integral_congr_ae hi, integral_congr_ae hj]
  exact integral_congr_ae (by filter_upwards [hi, hj] with ω h1 h2; rw [h1, h2])

/-- Pairwise coordinatewise orthogonality $\mathbb{E}[X_i Y_j] = 0$ together with zero mean of
$Y$ implies `IsVecUncorrelated P X Y`. -/
theorem isVecUncorrelated_of_integral_mul_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hY_mean : vecMean P Y = 0) (hmul : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) :
    IsVecUncorrelated P X Y := by
  intro i j
  rw [covariance_eq_sub (hX i) (hY j)]
  have hj0 : ∫ ω, Y ω j ∂P = 0 := by
    simpa only [vecMean_apply, Pi.zero_apply] using congrFun hY_mean j
  change ∫ ω, X ω i * Y ω j ∂P - (∫ ω, X ω i ∂P) * (∫ ω, Y ω j ∂P) = 0
  rw [hmul i j, hj0, mul_zero, sub_zero]

/-- Pairwise coordinatewise orthogonality $\mathbb{E}[X_i Y_j] = 0$ together with zero mean of
$X$ implies `IsVecUncorrelated P X Y`. -/
theorem isVecUncorrelated_of_integral_mul_eq_zero_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hX_mean : vecMean P X = 0) (hmul : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) :
    IsVecUncorrelated P X Y := by
  refine (isVecUncorrelated_of_integral_mul_eq_zero hY hX hX_mean fun j i ↦ ?_).symm
  simpa only [mul_comm] using hmul i j

/-- Additivity of `vecCov` when $X, Y \in L^2(P)$ satisfy $\mathbb{E}[X_i Y_j] = 0$ for all
$i, j$ and $\mathbb{E}[Y] = 0$. -/
theorem vecCov_add_of_integral_mul_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hY_mean : vecMean P Y = 0) (hmul : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) :
    vecCov P (fun ω ↦ X ω + Y ω) = vecCov P X + vecCov P Y :=
  vecCov_add_of_isVecUncorrelated hX hY
    (isVecUncorrelated_of_integral_mul_eq_zero hX hY hY_mean hmul)

/-- Additivity of `vecCov` when $X, Y \in L^2(P)$ satisfy $\mathbb{E}[X_i Y_j] = 0$ for all
$i, j$ and $\mathbb{E}[X] = 0$. -/
theorem vecCov_add_of_integral_mul_eq_zero_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hX_mean : vecMean P X = 0) (hmul : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) :
    vecCov P (fun ω ↦ X ω + Y ω) = vecCov P X + vecCov P Y :=
  vecCov_add_of_isVecUncorrelated hX hY
    (isVecUncorrelated_of_integral_mul_eq_zero_left hX hY hX_mean hmul)

end VectorMomentHelpers

/-! ### 2. Itô Orthogonality, Covariance, and Quadratic Forms of `detWienerIntegralIoc` -/

section DetWienerIntegralCovariance

variable {Ω n n' n₁ n₂ ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Martingale increment orthogonality**: every $\mathcal{F}_a$-measurable square-integrable
scalar random variable $\xi$ is orthogonal in $L^2(P)$ to every coordinate of
`detWienerIntegralIoc hW a b K`. -/
theorem integral_mul_detWienerIntegralIoc_eq_zero [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ a] ξ) (hξ_lp : MemLp ξ 2 P) (i : n) :
    ∫ ω, ξ ω * detWienerIntegralIoc hW a b K ω i ∂P = 0 := by
  by_cases hab : a < b
  · have hterm_int : ∀ j : ι, Integrable (fun ω ↦ ξ ω *
        ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
         (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω)) P :=
      fun j ↦ hξ_lp.integrable_mul
        (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).sub
          ((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a))
    simp_rw [detWienerIntegralIoc_apply, ite_left hab, Finset.mul_sum]
    refine (integral_finsetSum Finset.univ fun j _ ↦ hterm_int j).trans ?_
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : IsProbabilityMeasure P := ((hW j).hasLaw_eval 0).isProbabilityMeasure
    let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0
    let M : ℝ≥0 → Ω → ℝ := (hW j).itoIntegral H
    have hMb_lp : MemLp (M b) 2 P := (hW j).memLp_itoIntegral (hW_cont j) (hK i j) b
    have hMa_lp : MemLp (M a) 2 P := (hW j).memLp_itoIntegral (hW_cont j) (hK i j) a
    have hmul_b : Integrable (fun ω ↦ ξ ω * M b ω) P := hξ_lp.integrable_mul hMb_lp
    have hmul_a : Integrable (fun ω ↦ ξ ω * M a ω) P := hξ_lp.integrable_mul hMa_lp
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) hξ_meas hmul_b
      (hMb_lp.integrable one_le_two)
    have hmart_ae := ((hW j).martingale_itoIntegral (hW_cont j) (hK i j)).condExp_ae_eq hab.le
    have hcond_eq : P[fun ω ↦ ξ ω * M b ω | ℱ a] =ᵐ[P] fun ω ↦ ξ ω * M a ω := by
      filter_upwards [hpull, hmart_ae] with ω h1 h2
      change P[ξ * M b | ℱ a] ω = ξ ω * M a ω
      rw [h1, Pi.mul_apply, h2]
    have heq_ba : ∫ ω, ξ ω * M b ω ∂P = ∫ ω, ξ ω * M a ω ∂P :=
      (integral_condExp (ℱ.le a)).symm.trans (integral_congr_ae hcond_eq)
    simp_rw [mul_sub]
    rw [integral_sub hmul_b hmul_a, heq_ba, sub_self]
  · have h0 : ∀ ω, ξ ω * detWienerIntegralIoc hW a b K ω i = 0 := fun ω ↦ by
      rw [detWienerIntegralIoc_of_le hW (not_lt.mp hab), Pi.zero_apply, mul_zero]
    simp [h0]

/-- Any $\mathcal{F}_a$-measurable coordinatewise $L^2(P)$ random vector $Z$ is uncorrelated
with `detWienerIntegralIoc hW a b K`. -/
theorem isVecUncorrelated_detWienerIntegralIoc_of_stronglyMeasurable [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    {Z : Ω → (n' → ℝ)}
    (hZ : ∀ r, StronglyMeasurable[ℱ a] (fun ω ↦ Z ω r) ∧ MemLp (fun ω ↦ Z ω r) 2 P) :
    IsVecUncorrelated P Z (detWienerIntegralIoc hW a b K) := by
  intro r i
  rw [covariance_eq_sub (hZ r).2 (memLp_detWienerIntegralIoc_coord hW hW_cont hK i)]
  change (∫ ω, Z ω r * detWienerIntegralIoc hW a b K ω i ∂P) -
      (∫ ω, Z ω r ∂P) * (∫ ω, detWienerIntegralIoc hW a b K ω i ∂P) = 0
  rw [integral_mul_detWienerIntegralIoc_eq_zero hW hW_cont hK (hZ r).1 (hZ r).2 i,
    integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK i, mul_zero, sub_zero]

/-- **Itô isometry / cross-covariance of `detWienerIntegralIoc`** under pairwise
cross-orthogonal Brownian motions `hW_orth`: for `a ≤ b`,
$$\mathbb{E}\bigl[I_W(a, b; K_1)_{i_1}\,I_W(a, b; K_2)_{i_2}\bigr]
  = \int_a^b (K_1(s)\,K_2(s)^\top)_{i_1, i_2}\,\mathrm{d}s.$$ -/
theorem integral_detWienerIntegralIoc_mul_detWienerIntegralIoc [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {a b : ℝ≥0} (hab : a ≤ b)
    {K₁ : ℝ → Matrix n₁ ι ℝ} {K₂ : ℝ → Matrix n₂ ι ℝ}
    (hK₁ : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0))
    (hK₂ : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0))
    (i₁ : n₁) (i₂ : n₂) :
    ∫ ω, detWienerIntegralIoc hW a b K₁ ω i₁ * detWienerIntegralIoc hW a b K₂ ω i₂ ∂P =
      ∫ s in (a : ℝ)..(b : ℝ), (K₁ s * (K₂ s)ᵀ) i₁ i₂ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · let H₁ : ι → ℝ≥0 → Ω → ℝ := fun j s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i₁ j else 0
    let H₂ : ι → ℝ≥0 → Ω → ℝ := fun j s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i₂ j else 0
    have ha0₁ : ∀ j : ι, (hW j).itoIntegral (H₁ j) a =ᵐ[P] 0 := fun j ↦
      itoIntegral_Ioc_left_ae_zero (hW j) (hW_cont j) (g := fun s ↦ K₁ s i₁ j) (hK₁ i₁ j)
    have ha0₂ : ∀ j : ι, (hW j).itoIntegral (H₂ j) a =ᵐ[P] 0 := fun j ↦
      itoIntegral_Ioc_left_ae_zero (hW j) (hW_cont j) (g := fun s ↦ K₂ s i₂ j) (hK₂ i₂ j)
    have hae_prod : (fun ω ↦ detWienerIntegralIoc hW a b K₁ ω i₁ *
          detWienerIntegralIoc hW a b K₂ ω i₂) =ᵐ[P]
        fun ω ↦ ∑ j₁ : ι, ∑ j₂ : ι,
          (hW j₁).itoIntegral (H₁ j₁) b ω * (hW j₂).itoIntegral (H₂ j₂) b ω := by
      filter_upwards [ae_all_iff.mpr ha0₁, ae_all_iff.mpr ha0₂] with ω h1 h2
      rw [detWienerIntegralIoc_apply, ite_left hab_lt, detWienerIntegralIoc_apply, ite_left hab_lt]
      have hs1 : ∑ j : ι, ((hW j).itoIntegral (H₁ j) b ω - (hW j).itoIntegral (H₁ j) a ω) =
          ∑ j : ι, (hW j).itoIntegral (H₁ j) b ω :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h1 j, Pi.zero_apply, sub_zero]
      have hs2 : ∑ j : ι, ((hW j).itoIntegral (H₂ j) b ω - (hW j).itoIntegral (H₂ j) a ω) =
          ∑ j : ι, (hW j).itoIntegral (H₂ j) b ω :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h2 j, Pi.zero_apply, sub_zero]
      rw [hs1, hs2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
    have hint_pair : ∀ j₁ j₂ : ι, Integrable (fun ω ↦
        (hW j₁).itoIntegral (H₁ j₁) b ω * (hW j₂).itoIntegral (H₂ j₂) b ω) P := fun j₁ j₂ ↦
      ((hW j₁).memLp_itoIntegral (hW_cont j₁) (hK₁ i₁ j₁) b).integrable_mul
        ((hW j₂).memLp_itoIntegral (hW_cont j₂) (hK₂ i₂ j₂) b)
    have hdiag_int : ∀ j : ι,
        (∫ ω, (hW j).itoIntegral (H₁ j) b ω * (hW j).itoIntegral (H₂ j) b ω ∂P) =
            (∫ s in (a : ℝ)..(b : ℝ), K₁ s i₁ j * K₂ s i₂ j) ∧
          IntervalIntegrable (fun s ↦ K₁ s i₁ j * K₂ s i₂ j) volume (a : ℝ) (b : ℝ) := fun j ↦ by
      have hmul := (hW j).integral_mul_itoIntegral (hW_cont j) (hK₁ i₁ j) (hK₂ i₂ j) b
      have hprod := integral_detWiener_prod_eq hab
        (g₁ := fun s ↦ K₁ s i₁ j) (g₂ := fun s ↦ K₂ s i₂ j) (hK₁ i₁ j) (hK₂ i₂ j)
      exact ⟨hmul.trans hprod.1, hprod.2⟩
    rw [integral_congr_ae hae_prod,
      integral_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂]
    have hcollapse : (∑ j₁ : ι, ∫ ω, (∑ j₂ : ι,
          (hW j₁).itoIntegral (H₁ j₁) b ω * (hW j₂).itoIntegral (H₂ j₂) b ω) ∂P) =
        ∑ j : ι, ∫ s in (a : ℝ)..(b : ℝ), K₁ s i₁ j * K₂ s i₂ j := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂]
      rw [Finset.sum_eq_single j₁
        (fun j₂ _ hne ↦ (isCrossOrthogonalBrownian_iff.mp hW_orth)
          j₁ j₂ hne.symm (H₁ j₁) (H₂ j₂) (hK₁ i₁ j₁) (hK₂ i₂ j₂) b)
        (fun hj ↦ absurd (Finset.mem_univ j₁) hj)]
      exact (hdiag_int j₁).1
    rw [hcollapse, ← intervalIntegral.integral_finsetSum fun j _ ↦ (hdiag_int j).2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply]

section MatrixCov

open scoped Matrix.Norms.L2Operator

/-- **Covariance matrix of `detWienerIntegralIoc`**: under cross-orthogonal Brownian motions
and `a ≤ b`,
$$\mathrm{Cov}_P\bigl(I_W(a, b; K)\bigr) = \int_a^b K(s)\,K(s)^\top\,\mathrm{d}s.$$ -/
theorem vecCov_detWienerIntegralIoc [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {a b : ℝ≥0} (hab : a ≤ b) {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)) :
    vecCov P (detWienerIntegralIoc hW a b K) = ∫ s in (a : ℝ)..(b : ℝ), K s * (K s)ᵀ := by
  have hint_entries : ∀ i₁ i₂ : n,
      IntervalIntegrable (fun s ↦ (K s * (K s)ᵀ) i₁ i₂) volume (a : ℝ) (b : ℝ) := by
    intro i₁ i₂
    have hj : ∀ j : ι,
        IntervalIntegrable (fun s ↦ K s i₁ j * K s i₂ j) volume (a : ℝ) (b : ℝ) := fun j ↦
      (integral_detWiener_prod_eq hab (g₁ := fun s ↦ K s i₁ j) (g₂ := fun s ↦ K s i₂ j)
        (hK i₁ j) (hK i₂ j)).2
    have heq : (fun s ↦ (K s * (K s)ᵀ) i₁ i₂) = ∑ j : ι, fun s ↦ K s i₁ j * K s i₂ j := by
      ext s; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hj j
  have hint_mat : IntervalIntegrable (fun s ↦ K s * (K s)ᵀ) volume (a : ℝ) (b : ℝ) :=
    intervalIntegrable_matrix_of_entries hint_entries
  ext i₁ i₂
  have hmean₁ := integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK i₁
  have hmean₂ := integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK i₂
  rw [vecCov_apply, covariance, hmean₁, hmean₂]
  simp_rw [sub_zero]
  rw [integral_detWienerIntegralIoc_mul_detWienerIntegralIoc hW_cont hW_orth hab hK hK i₁ i₂]
  exact (evalMatrixEntryCLM i₁ i₂).intervalIntegral_comp_comm hint_mat

end MatrixCov

/-- **Covariance additivity for past-adapted vectors plus future Itô integrals**: if `Z` is
coordinatewise $\mathcal{F}_a$-strongly measurable and $L^2(P)$, then
$\mathrm{Cov}_P(Z + I_W(a, b; K)) = \mathrm{Cov}_P(Z) + \mathrm{Cov}_P(I_W(a, b; K))$. -/
theorem vecCov_add_detWienerIntegralIoc [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    {Z : Ω → (n → ℝ)}
    (hZ : ∀ r, StronglyMeasurable[ℱ a] (fun ω ↦ Z ω r) ∧ MemLp (fun ω ↦ Z ω r) 2 P) :
    vecCov P (fun ω ↦ Z ω + detWienerIntegralIoc hW a b K ω) =
      vecCov P Z + vecCov P (detWienerIntegralIoc hW a b K) :=
  vecCov_add_of_isVecUncorrelated (fun r ↦ (hZ r).2)
    (memLp_detWienerIntegralIoc_coord hW hW_cont hK)
    (isVecUncorrelated_detWienerIntegralIoc_of_stronglyMeasurable hW hW_cont hK hZ)

/-- **Quadratic expectation splitting for past-adapted vectors plus future Itô integrals**:
under cross-orthogonal Brownian motions and `a ≤ b`,
$$\mathbb{E}\bigl[(Z + I_W(a, b; K))^\top Q\,(Z + I_W(a, b; K))\bigr]
  = \mathbb{E}[Z^\top Q Z] + \int_a^b \mathrm{tr}\bigl(K(s)^\top Q K(s)\bigr)\,\mathrm{d}s.$$ -/
theorem integral_quadForm_add_detWienerIntegralIoc [Fintype n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {a b : ℝ≥0} (hab : a ≤ b) {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    {Z : Ω → (n → ℝ)}
    (hZ : ∀ r, StronglyMeasurable[ℱ a] (fun ω ↦ Z ω r) ∧ MemLp (fun ω ↦ Z ω r) 2 P)
    (Q : Matrix n n ℝ) :
    ∫ ω, (Z ω + detWienerIntegralIoc hW a b K ω) ⬝ᵥ
        (Q *ᵥ (Z ω + detWienerIntegralIoc hW a b K ω)) ∂P =
      (∫ ω, Z ω ⬝ᵥ (Q *ᵥ Z ω) ∂P) + ∫ s in (a : ℝ)..(b : ℝ), ((K s)ᵀ * Q * K s).trace := by
  let I : Ω → (n → ℝ) := detWienerIntegralIoc hW a b K
  have hI_lp : ∀ i, MemLp (fun ω ↦ I ω i) 2 P :=
    memLp_detWienerIntegralIoc_coord hW hW_cont hK
  have hZI_lp : ∀ i, MemLp (fun ω ↦ (Z ω + I ω) i) 2 P := fun i ↦ (hZ i).2.add (hI_lp i)
  have hI_mean : vecMean P I = 0 := by
    ext i; rw [vecMean_apply, Pi.zero_apply]
    exact integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK i
  have hZI_mean : vecMean P (fun ω ↦ Z ω + I ω) = vecMean P Z := by
    rw [vecMean_add (fun i ↦ (hZ i).2.integrable one_le_two)
        (fun i ↦ (hI_lp i).integrable one_le_two), hI_mean, add_zero]
  rw [integral_dotProduct_mulVec_eq_trace_add Q hZI_lp,
    integral_dotProduct_mulVec_eq_trace_add Q (fun i ↦ (hZ i).2),
    vecCov_add_detWienerIntegralIoc hW hW_cont hK hZ, hZI_mean,
    Matrix.mul_add, Matrix.trace_add]
  have htr : (Q * vecCov P I).trace = ∫ s in (a : ℝ)..(b : ℝ), ((K s)ᵀ * Q * K s).trace := by
    have hint_ij : ∀ i k : n,
        IntervalIntegrable (fun s ↦ Q i k * (K s * (K s)ᵀ) k i) volume (a : ℝ) (b : ℝ) := by
      intro i k
      have hj : ∀ j : ι,
          IntervalIntegrable (fun s ↦ K s k j * K s i j) volume (a : ℝ) (b : ℝ) := fun j ↦
        (integral_detWiener_prod_eq hab (g₁ := fun s ↦ K s k j) (g₂ := fun s ↦ K s i j)
          (hK k j) (hK i j)).2
      have heq : (fun s ↦ (K s * (K s)ᵀ) k i) = ∑ j : ι, fun s ↦ K s k j * K s i j := by
        ext s; simp [Matrix.mul_apply, Matrix.transpose_apply]
      have hint_ki : IntervalIntegrable (fun s ↦ (K s * (K s)ᵀ) k i) volume (a : ℝ) (b : ℝ) := by
        rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hj j
      exact hint_ki.const_mul (Q i k)
    have hint_i : ∀ i : n, IntervalIntegrable
        (fun s ↦ ∑ k : n, Q i k * (K s * (K s)ᵀ) k i) volume (a : ℝ) (b : ℝ) := fun i ↦ by
      have heq_sum : (fun s ↦ ∑ k : n, Q i k * (K s * (K s)ᵀ) k i) =
          ∑ k : n, fun s ↦ Q i k * (K s * (K s)ᵀ) k i := by ext s; simp [Finset.sum_apply]
      rw [heq_sum]; exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_ij i k
    have hcov_entry : ∀ i k : n,
        vecCov P I k i = ∫ s in (a : ℝ)..(b : ℝ), (K s * (K s)ᵀ) k i := fun i k ↦ by
      rw [vecCov_apply, covariance,
        integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK k,
        integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK i]
      simp_rw [sub_zero]
      exact integral_detWienerIntegralIoc_mul_detWienerIntegralIoc hW_cont hW_orth hab hK hK k i
    calc (Q * vecCov P I).trace
        = ∑ i : n, ∑ k : n, Q i k * vecCov P I k i := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = ∑ i : n, ∑ k : n, ∫ s in (a : ℝ)..(b : ℝ), Q i k * (K s * (K s)ᵀ) k i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcov_entry i k, ← intervalIntegral.integral_const_mul]
      _ = ∑ i : n, ∫ s in (a : ℝ)..(b : ℝ), ∑ k : n, Q i k * (K s * (K s)ᵀ) k i :=
          Finset.sum_congr rfl fun i _ ↦
            (intervalIntegral.integral_finsetSum fun k _ ↦ hint_ij i k).symm
      _ = ∫ s in (a : ℝ)..(b : ℝ), ∑ i : n, ∑ k : n, Q i k * (K s * (K s)ᵀ) k i :=
          (intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i).symm
      _ = ∫ s in (a : ℝ)..(b : ℝ), (Q * (K s * (K s)ᵀ)).trace := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = ∫ s in (a : ℝ)..(b : ℝ), ((K s)ᵀ * Q * K s).trace := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr]; ring

end DetWienerIntegralCovariance

/-! ### 3. Non-Delayed Finite-Horizon Open-Loop Covariance Steering -/

section OpenLoopCovarianceSteering

open scoped Matrix.Norms.L2Operator

private lemma exists_stronglyMeasurable_orthonormal_vec
    {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Finite n] [DecidableEq n] [Finite ι] [Nonempty ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {a : ℝ≥0} (ha_pos : 0 < a) :
    ∃ ξ : Ω → (n → ℝ),
      (∀ r, StronglyMeasurable[ℱ a] (fun ω ↦ ξ ω r)) ∧
      (∀ r, MemLp (fun ω ↦ ξ ω r) 2 P) ∧
      vecMean P ξ = 0 ∧
      vecCov P ξ = 1 := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have _ : Fintype ι := Fintype.ofFinite ι
  let j₀ : ι := Classical.arbitrary ι
  let N : ℕ := Fintype.card n
  let e : n ≃ Fin N := Fintype.equivFin n
  let t₀ : n → ℝ := fun r ↦ ((e r : ℕ) : ℝ) / (N : ℝ) * (a : ℝ)
  let t₁ : n → ℝ := fun r ↦ (((e r : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * (a : ℝ)
  let c : ℝ := Real.sqrt ((N : ℝ) / (a : ℝ))
  let Φ_basis : ℝ → Matrix n ι ℝ := fun s ↦
    ∑ r : n, (Set.Ioc (t₀ r) (t₁ r)).indicator (fun _ ↦ Matrix.single r j₀ c) s
  have hΦ_apply : ∀ s r j, Φ_basis s r j =
      if j = j₀ ∧ s ∈ Set.Ioc (t₀ r) (t₁ r) then c else 0 := fun s r j ↦ by
    dsimp only [Φ_basis]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single r
      (fun r' _ hne ↦ by
        by_cases hs : s ∈ Set.Ioc (t₀ r') (t₁ r')
        · rw [Set.indicator_of_mem hs, Matrix.single_apply, ite_right (fun h ↦ hne h.1)]
        · rw [Set.indicator_of_notMem hs, Matrix.zero_apply])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    by_cases hs : s ∈ Set.Ioc (t₀ r) (t₁ r)
    · rw [Set.indicator_of_mem hs, Matrix.single_apply]
      by_cases hj : j = j₀ <;> simp [hs, hj, eq_comm]
    · rw [Set.indicator_of_notMem hs, Matrix.zero_apply]; simp [hs]
  have hΦ_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (a : ℝ)).indicator Φ_basis) :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
      stronglyMeasurable_const.indicator measurableSet_Ioc).indicator measurableSet_Icc
  have hΦ_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (a : ℝ)),
      ‖Φ_basis u‖ ≤ ∑ r : n, ‖Matrix.single r j₀ c‖ := by
    refine Filter.Eventually.of_forall fun u ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    by_cases hu : u ∈ Set.Ioc (t₀ r) (t₁ r)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
  have hΦ_bi : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc 0 a then Φ_basis (s : ℝ) i j else 0) :=
    brownianIntegrable_Ioc_of_bounded hΦ_meas hΦ_bdd
  refine ⟨detWienerIntegralIoc hW 0 a Φ_basis,
    fun r ↦ stronglyMeasurable_detWienerIntegralIoc_coord hW hW_cont hΦ_bi r,
    fun r ↦ memLp_detWienerIntegralIoc_coord hW hW_cont hΦ_bi r, ?_, ?_⟩
  · ext r; rw [vecMean_apply, Pi.zero_apply]
    exact integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hΦ_bi r
  · rw [vecCov_detWienerIntegralIoc hW_cont hW_orth zero_le hΦ_bi]
    ext r₁ r₂
    have : Nonempty n := ⟨r₁⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
    have hint_mat :
        IntervalIntegrable (fun s ↦ Φ_basis s * (Φ_basis s)ᵀ) volume (0 : ℝ) (a : ℝ) := by
      refine intervalIntegrable_matrix_of_entries fun i₁ i₂ ↦ ?_
      have hj : ∀ j : ι, IntervalIntegrable
          (fun s ↦ Φ_basis s i₁ j * Φ_basis s i₂ j) volume (0 : ℝ) (a : ℝ) := fun j ↦
        (integral_detWiener_prod_eq zero_le (g₁ := fun s ↦ Φ_basis s i₁ j)
          (g₂ := fun s ↦ Φ_basis s i₂ j) (hΦ_bi i₁ j) (hΦ_bi i₂ j)).2
      have heq : (fun s ↦ (Φ_basis s * (Φ_basis s)ᵀ) i₁ i₂) =
          ∑ j : ι, fun s ↦ Φ_basis s i₁ j * Φ_basis s i₂ j := by
        ext s; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hj j
    simp only [NNReal.coe_zero]
    rw [← show (evalMatrixEntryCLM r₁ r₂) (∫ s in (0 : ℝ)..(a : ℝ), Φ_basis s * (Φ_basis s)ᵀ) =
          (∫ s in (0 : ℝ)..(a : ℝ), Φ_basis s * (Φ_basis s)ᵀ) r₁ r₂ from rfl,
      ← (evalMatrixEntryCLM r₁ r₂).intervalIntegral_comp_comm hint_mat]
    have hprod_entry : ∀ s : ℝ, (Φ_basis s * (Φ_basis s)ᵀ) r₁ r₂ =
        Φ_basis s r₁ j₀ * Φ_basis s r₂ j₀ := fun s ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hΦ_apply, hne])
        (fun hj ↦ absurd (Finset.mem_univ j₀) hj)
    have heval : ∀ M : Matrix n n ℝ, evalMatrixEntryCLM r₁ r₂ M = M r₁ r₂ := fun _ ↦ rfl
    simp_rw [heval, hprod_entry, hΦ_apply]
    by_cases h12 : r₁ = r₂
    · subst h12; rw [Matrix.one_apply_eq]
      have ht₀_nn : 0 ≤ t₀ r₁ := by dsimp only [t₀]; positivity
      have ht₁_le : t₁ r₁ ≤ (a : ℝ) := by
        dsimp only [t₁]
        have hkN : (((e r₁ : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (e r₁).isLt
        calc (((e r₁ : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * (a : ℝ)
            ≤ 1 * (a : ℝ) := mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr hkN) a.coe_nonneg
          _ = (a : ℝ) := one_mul _
      have ht₀₁ : t₀ r₁ ≤ t₁ r₁ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (e r₁ : ℕ)) hN_pos.le)
        a.coe_nonneg
      have heq_ind : (fun s : ℝ ↦ (if True ∧ s ∈ Set.Ioc (t₀ r₁) (t₁ r₁) then c else 0) *
            (if True ∧ s ∈ Set.Ioc (t₀ r₁) (t₁ r₁) then c else 0)) =
          (Set.Ioc (t₀ r₁) (t₁ r₁)).indicator (fun _ ↦ c ^ 2) := by
        ext s; by_cases hs : s ∈ Set.Ioc (t₀ r₁) (t₁ r₁) <;> simp [hs, sq]
      simp_rw [heq_ind, intervalIntegral.integral_of_le a.coe_nonneg,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc ht₀_nn ht₁_le),
        setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀₁), smul_eq_mul]
      have hdiff : t₁ r₁ - t₀ r₁ = (a : ℝ) / (N : ℝ) := by
        dsimp only [t₁, t₀]; push_cast; ring
      have hc2 : c ^ 2 = (N : ℝ) / (a : ℝ) := Real.sq_sqrt (by positivity)
      have ha_ne : (a : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ha_pos).ne'
      rw [hdiff, hc2]; field_simp [hN_pos.ne', ha_ne]
    · rw [Matrix.one_apply_ne h12]
      have he_ne : (e r₁ : ℕ) ≠ (e r₂ : ℕ) := fun heq ↦ h12 (e.injective (Fin.ext heq))
      have hdisj : ∀ s : ℝ, ¬(s ∈ Set.Ioc (t₀ r₁) (t₁ r₁) ∧ s ∈ Set.Ioc (t₀ r₂) (t₁ r₂)) := by
        intro s ⟨hs1, hs2⟩
        rcases lt_or_gt_of_ne he_ne with hlt | hlt
        · have hle : t₁ r₁ ≤ t₀ r₂ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN_pos.le) a.coe_nonneg
          linarith [hs1.2, hs2.1]
        · have hle : t₁ r₂ ≤ t₀ r₁ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN_pos.le) a.coe_nonneg
          linarith [hs2.2, hs1.1]
      have h0 : (fun s : ℝ ↦ (if True ∧ s ∈ Set.Ioc (t₀ r₁) (t₁ r₁) then c else 0) *
            (if True ∧ s ∈ Set.Ioc (t₀ r₂) (t₁ r₂) then c else 0)) = fun _ ↦ 0 := by
        ext s; by_cases hs1 : s ∈ Set.Ioc (t₀ r₁) (t₁ r₁)
        · have hs2 : s ∉ Set.Ioc (t₀ r₂) (t₁ r₂) := fun h ↦ hdisj s ⟨hs1, h⟩
          simp [hs1, hs2]
        · simp [hs1]
      rw [h0, intervalIntegral.integral_zero]

/-- **Non-delayed finite-horizon open-loop covariance steering (arbitrary $\mathcal{F}_0$-initial
state)**: on `[0, T₁]` with `0 < T₁`, under Borel essentially bounded Carathéodory
coefficients `(A, B, σ)`, cross-orthogonal driving Brownian motions with `Nonempty ι`,
full controllability Gramian invertibility on `[τ, T₁]` for all `τ ∈ [0, T₁)`, and any
symmetric positive definite target covariance `S_target`, there exist a predictable $L^2$
control `U` and a linear Itô SDE solution `X` starting from `X₀` such that
$\mathbb{E}[X_{T_1}] = 0$ and $\mathrm{Cov}_P(X_{T_1}) = S_{\mathrm{target}}$. -/
theorem exists_isLinearItoProcessOn_vecCov_eq_of_init
    {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T₁ : ℝ≥0} (hT₁ : 0 < T₁)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖A u‖ ≤ KA)
    {B : ℝ → Matrix n m ℝ} {KB : ℝ}
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator B))
    (hB_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖B u‖ ≤ KB)
    {σ : ℝ → Matrix n ι ℝ} {Kσ : ℝ}
    (hσ_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator σ))
    (hσ_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖σ u‖ ≤ Kσ)
    (hG : ∀ τ ∈ Set.Icc (0 : ℝ) (T₁ : ℝ), τ < T₁ →
      IsUnit (Matrix.caratheodoryGramian A B τ (T₁ : ℝ)))
    {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {S_target : Matrix n n ℝ} (hS : S_target.PosDef) :
    ∃ U : ℝ≥0 → Ω → (m → ℝ),
      IsPredictableL2ProcessOn ℱ P T₁ U ∧
      ∃ X : ℝ≥0 → Ω → (n → ℝ),
        IsLinearItoProcessOn ℱ W P hW T₁ X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ ∧
          vecMean P (X T₁) = 0 ∧ vecCov P (X T₁) = S_target := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hB_ae := aestronglyMeasurable_of_indicator_Icc hB_meas
  have hσ_ae := aestronglyMeasurable_of_indicator_Icc hσ_meas
  have hT₁_mem : (T₁ : ℝ) ∈ Set.Icc (0 : ℝ) (T₁ : ℝ) := ⟨T₁.coe_nonneg, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T₁ : ℝ) := ⟨le_rfl, T₁.coe_nonneg⟩
  obtain ⟨a_real, ha_Ioo, hS_rem⟩ := exists_Ioo_posDef_sub_of_tendsto_zero
    (NNReal.coe_pos.mpr hT₁) hS (fun τ ↦ Matrix.isSymm_caratheodoryGramian A σ τ (T₁ : ℝ))
    (Matrix.tendsto_caratheodoryGramian_left_self hA_ae hA_bdd hσ_ae hσ_bdd hT₁_mem)
  let a : ℝ≥0 := ⟨a_real, ha_Ioo.1.le⟩
  have ha_pos : 0 < a := NNReal.coe_pos.mp ha_Ioo.1
  have ha_lt : a < T₁ := NNReal.coe_lt_coe.mp ha_Ioo.2
  have ha_le : a ≤ T₁ := ha_lt.le
  have ha_mem : (a : ℝ) ∈ Set.Icc (0 : ℝ) (T₁ : ℝ) := Set.Ioo_subset_Icc_self ha_Ioo
  let S_tail : Matrix n n ℝ := Matrix.caratheodoryGramian A σ (a : ℝ) (T₁ : ℝ)
  let C : Matrix n n ℝ := CFC.sqrt (S_target - S_tail)
  have hCCt : C * Cᵀ = S_target - S_tail := hS_rem.posSemidef.sqrt_mul_transpose_sqrt
  obtain ⟨ξ, hξ_meas, hξ_lp, hξ_mean, hξ_cov⟩ :=
    exists_stronglyMeasurable_orthonormal_vec (n := n) hW_cont hW_orth ha_pos
  have hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T₁ then σ (s : ℝ) i j else 0) :=
    brownianIntegrable_matrix_of_bounded hσ_meas hσ_bdd
  let X_free : ℝ≥0 → Ω → (n → ℝ) := linearItoVariation hW T₁ X₀ A 0 σ
  have hX_free : IsLinearItoProcessOn ℱ W P hW T₁ X_free X₀ A 0 σ :=
    isLinearItoProcessOn_linearItoVariation hW_cont hX₀ hA_meas hA_bdd
      (IsPredictableL2ProcessOn.zero ℱ P T₁) hσ_bi
  let Xa : Ω → (n → ℝ) := X_free a
  have hXa_meas : ∀ i : n, StronglyMeasurable[ℱ a] (fun ω ↦ Xa ω i) :=
    fun i ↦ (isLinearItoProcessOn_iff.mp hX_free).2.1.stronglyMeasurable_eval ha_le i
  have hXa_lp : ∀ i : n, MemLp (fun ω ↦ Xa ω i) 2 P :=
    fun i ↦ (isLinearItoProcessOn_iff.mp hX_free).2.2.2.1 a ha_le i
  let G_inv : Matrix n n ℝ := (Matrix.caratheodoryGramian A B (a : ℝ) (T₁ : ℝ))⁻¹
  let Φ_Ta : Matrix n n ℝ := Matrix.fundamentalMatrix A (T₁ : ℝ) (a : ℝ)
  let Z : Ω → (n → ℝ) := fun ω ↦ G_inv *ᵥ (C *ᵥ ξ ω - Φ_Ta *ᵥ Xa ω)
  have hZ_meas : ∀ r : n, StronglyMeasurable[ℱ a] (fun ω ↦ Z ω r) := fun r ↦ by
    have hZ_eq : (fun ω ↦ Z ω r) = fun ω ↦ ∑ i : n, G_inv r i *
        ((∑ j : n, C i j * ξ ω j) - ∑ j : n, Φ_Ta i j * Xa ω j) := by
      ext ω; simp [Z, Matrix.mulVec, dotProduct]
    rw [hZ_eq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      StronglyMeasurable.const_mul ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hξ_meas j).const_mul _).sub
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hXa_meas j).const_mul _)) _
  have hZ_lp : ∀ r : n, MemLp (fun ω ↦ Z ω r) 2 P := fun r ↦ by
    have hZ_eq : (fun ω ↦ Z ω r) = fun ω ↦ ∑ i : n, G_inv r i *
        ((∑ j : n, C i j * ξ ω j) - ∑ j : n, Φ_Ta i j * Xa ω j) := by
      ext ω; simp [Z, Matrix.mulVec, dotProduct]
    rw [hZ_eq]
    refine memLp_finsetSum Finset.univ fun i _ ↦ MemLp.const_mul
      ((memLp_finsetSum Finset.univ fun j _ ↦ (hξ_lp j).const_mul _).sub
        (memLp_finsetSum Finset.univ fun j _ ↦ (hXa_lp j).const_mul _)) _
  let Φ_clamp : ℝ → Matrix n n ℝ := fun s ↦
    Matrix.fundamentalMatrix A (T₁ : ℝ) (max 0 (min (T₁ : ℝ) s))
  let g_mat : ℝ → Matrix m n ℝ := fun s ↦
    ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator B s)ᵀ * (Φ_clamp s)ᵀ
  let U₀ : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ if a < s then Z ω else 0
  let U : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ g_mat (s : ℝ) *ᵥ U₀ s ω
  have hU_pred : IsPredictableL2ProcessOn ℱ P T₁ U := by
    have hΦ_cont : ContinuousOn (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) s)
        (Set.Icc 0 (T₁ : ℝ)) :=
      Matrix.continuousOn_fundamentalMatrix_right hA_ae hA_bdd hT₁_mem
    obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
    have hΦ_clamp_cont : Continuous Φ_clamp :=
      hΦ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun s ↦ ⟨le_max_left 0 _, max_le T₁.coe_nonneg (min_le_left (T₁ : ℝ) s)⟩
    have hcont_tB : Continuous (Matrix.transpose : Matrix n m ℝ → Matrix m n ℝ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun M : Matrix n m ℝ ↦ M j i; fun_prop
    have hcont_tΦ : Continuous (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun M : Matrix n n ℝ ↦ M j i; fun_prop
    have hcont_mul : Continuous (fun p : Matrix m n ℝ × Matrix n n ℝ ↦ p.1 * p.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun p : Matrix m n ℝ × Matrix n n ℝ ↦ ∑ r : n, p.1 i r * p.2 r j; fun_prop
    have hg_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator g_mat) :=
      (hcont_mul.comp_stronglyMeasurable ((hcont_tB.comp_stronglyMeasurable hB_meas).prodMk
        (hcont_tΦ.comp hΦ_clamp_cont).stronglyMeasurable)).indicator measurableSet_Icc
    have hg_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)),
        ‖g_mat u‖ ≤ max KB 0 * max CΦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hB_bdd] with u hu hBu
      have hu_cl : max 0 (min (T₁ : ℝ) u) = u := by
        rw [min_eq_right hu.2, max_eq_right hu.1]
      have hg_eq : g_mat u = (B u)ᵀ * (Matrix.fundamentalMatrix A (T₁ : ℝ) u)ᵀ := by
        dsimp only [g_mat, Φ_clamp]; rw [Set.indicator_of_mem hu, hu_cl]
      have hBT : ‖(B u)ᵀ‖ = ‖B u‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose _
      have hΦT : ‖(Matrix.fundamentalMatrix A (T₁ : ℝ) u)ᵀ‖ =
          ‖Matrix.fundamentalMatrix A (T₁ : ℝ) u‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose _
      rw [hg_eq]
      exact (Matrix.l2_opNorm_mul _ _).trans (by
        rw [hBT, hΦT]; exact mul_le_mul (hBu.trans (le_max_left KB 0))
          ((hCΦ u hu).trans (le_max_left CΦ 0)) (norm_nonneg _) (le_max_right KB 0))
    exact (isPredictableL2ProcessOn_ite_lt_const T₁ a hZ_meas hZ_lp).mulVec_of_bounded
      hg_meas hg_bdd
  let f : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ B (s : ℝ) *ᵥ U s ω
  let X : ℝ≥0 → Ω → (n → ℝ) := linearItoVariation hW T₁ X₀ A f σ
  have hX : IsLinearItoProcessOn ℱ W P hW T₁ X X₀ A f σ :=
    isLinearItoProcessOn_linearItoVariation hW_cont hX₀ hA_meas hA_bdd
      (hU_pred.mulVec_of_bounded hB_meas hB_bdd) hσ_bi
  let K₀ : ℝ → Matrix n ι ℝ := fun s ↦ Matrix.fundamentalMatrix A 0 s * σ s
  let K₁ : ℝ → Matrix n ι ℝ := fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) s * σ s
  obtain ⟨hK₀_meas, CK₀, hK₀_bdd⟩ :=
    stronglyMeasurable_and_bounded_fundamentalMatrix_mul hA_meas hA_bdd h0_mem hσ_meas hσ_bdd
  obtain ⟨hK₁_meas, _, hK₁_bdd⟩ :=
    stronglyMeasurable_and_bounded_fundamentalMatrix_mul hA_meas hA_bdd hT₁_mem hσ_meas hσ_bdd
  have hK₀_T₁ := brownianIntegrable_matrix_of_bounded (ℱ := ℱ) (P := P) hK₀_meas hK₀_bdd
  have hK₁_aT := brownianIntegrable_Ioc_of_le (a := a) le_rfl
    (brownianIntegrable_matrix_of_bounded (ℱ := ℱ) (P := P) hK₁_meas hK₁_bdd)
  have hK₀_mul_aT : ∀ i j, BrownianIntegrable ℱ P
      (fun s _ ↦ if s ∈ Set.Ioc a T₁ then
        (Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ (s : ℝ)) i j else 0) := by
    have hK₀_mul_ind : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator
        (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ s)) := by
      have hcont_mul : Continuous (fun M : Matrix n ι ℝ ↦
          Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * M) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        change Continuous fun M : Matrix n ι ℝ ↦
          ∑ r : n, Matrix.fundamentalMatrix A (T₁ : ℝ) 0 i r * M r j; fun_prop
      have heq : ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator
          (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ s)) =
          (Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator
            (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 *
              ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator K₀ s)) := by
        ext s i j; by_cases hs : s ∈ Set.Icc (0 : ℝ) (T₁ : ℝ) <;> simp [hs]
      rw [heq]; exact (hcont_mul.comp_stronglyMeasurable hK₀_meas).indicator measurableSet_Icc
    have hK₀_mul_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)),
        ‖Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ u‖ ≤
          ‖Matrix.fundamentalMatrix A (T₁ : ℝ) 0‖ * max CK₀ 0 := by
      filter_upwards [hK₀_bdd] with u hu
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (hu.trans (le_max_left CK₀ 0)) (norm_nonneg _))
    exact brownianIntegrable_Ioc_of_le le_rfl
      (brownianIntegrable_matrix_of_bounded hK₀_mul_ind hK₀_mul_bdd)
  let M_sto : ℝ≥0 → Ω → (n → ℝ) := fun t ω k ↦
    ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T₁ then K₀ (s : ℝ) k j else 0) t ω
  have hX_T₁_pt : ∀ ω, X T₁ ω = C *ᵥ ξ ω +
      Matrix.fundamentalMatrix A (T₁ : ℝ) 0 *ᵥ (M_sto T₁ ω - M_sto a ω) := fun ω ↦ by
    have hXa_eq : Xa ω = Matrix.fundamentalMatrix A (a : ℝ) 0 *ᵥ X₀ ω +
        Matrix.fundamentalMatrix A (a : ℝ) 0 *ᵥ M_sto a ω := by
      dsimp only [Xa, X_free, M_sto, K₀]; rw [linearItoVariation_def]
      simp only [min_eq_left ha_le, Pi.zero_apply, Matrix.mulVec_zero, integral_zero, add_zero]
    let u_ω := Matrix.caratheodorySteeringControl A B (a : ℝ) (T₁ : ℝ) (Xa ω) (C *ᵥ ξ ω)
    let g_ω : ℝ → (n → ℝ) := fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) s *ᵥ (B s *ᵥ u_ω s)
    have hcongr : (fun s : ℝ≥0 ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) (s : ℝ) *ᵥ f s ω) =
        (Set.Ioc a T₁).indicator (fun s : ℝ≥0 ↦ g_ω (s : ℝ)) := by
      ext s i
      by_cases hs : s ∈ Set.Ioc a T₁
      · have hs0T : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T₁ : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
        have hs_Icc : (s : ℝ) ∈ Set.Icc (a : ℝ) (T₁ : ℝ) :=
          ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
        have hcl : max 0 (min (T₁ : ℝ) (s : ℝ)) = (s : ℝ) := by
          rw [min_eq_right hs0T.2, max_eq_right hs0T.1]
        rw [Set.indicator_of_mem hs]
        dsimp only [f, U, g_mat, U₀, Φ_clamp, g_ω, u_ω, Z, G_inv, Φ_Ta]
        rw [ite_left hs.1, Set.indicator_of_mem hs0T, hcl,
          Matrix.caratheodorySteeringControl_of_mem_Icc A B (Xa ω) (C *ᵥ ξ ω) hs_Icc]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · rw [Set.indicator_of_notMem hs]
        by_cases hsT : s ≤ T₁
        · have hnsa : ¬ a < s := fun ha ↦ hs ⟨ha, hsT⟩
          dsimp only [f, U, U₀]; rw [ite_right hnsa]
          simp only [Matrix.mulVec_zero, Pi.zero_apply]
        · have hnmem : (s : ℝ) ∉ Set.Icc (0 : ℝ) (T₁ : ℝ) :=
            fun h ↦ hsT (NNReal.coe_le_coe.mp h.2)
          dsimp only [f, U, g_mat]
          rw [Set.indicator_of_notMem hnmem, Matrix.transpose_zero, Matrix.zero_mul]
          simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, Pi.zero_apply]
    have hint_eq : (∫ s in Set.Ioc 0 T₁,
          Matrix.fundamentalMatrix A (T₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) =
        ∫ s in (a : ℝ)..(T₁ : ℝ), g_ω s := by
      rw [hcongr, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le),
        intervalIntegral_eq_setIntegral_Ioc_nnvolume ha_le g_ω]
    have hint_steer : (∫ s in Set.Ioc 0 T₁,
          Matrix.fundamentalMatrix A (T₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) =
        C *ᵥ ξ ω - Matrix.fundamentalMatrix A (T₁ : ℝ) (a : ℝ) *ᵥ Xa ω := by
      rw [hint_eq]
      exact eq_sub_of_add_eq' (Matrix.variationOfConstants_caratheodorySteeringControl
        hA_ae hA_bdd hB_ae hB_bdd a.coe_nonneg (NNReal.coe_le_coe.mpr ha_le) le_rfl
        (hG (a : ℝ) ha_mem (NNReal.coe_lt_coe.mpr ha_lt)) (Xa ω) (C *ᵥ ξ ω))
    have hcoc : Matrix.fundamentalMatrix A (T₁ : ℝ) (a : ℝ) *
        Matrix.fundamentalMatrix A (a : ℝ) 0 = Matrix.fundamentalMatrix A (T₁ : ℝ) 0 :=
      Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd h0_mem ha_mem hT₁_mem
    dsimp only [X]; rw [linearItoVariation_def]; simp only [min_self]
    change Matrix.fundamentalMatrix A (T₁ : ℝ) 0 *ᵥ X₀ ω +
        (∫ s in Set.Ioc 0 T₁, Matrix.fundamentalMatrix A (T₁ : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
        Matrix.fundamentalMatrix A (T₁ : ℝ) 0 *ᵥ M_sto T₁ ω = _
    rw [hint_steer, hXa_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcoc,
      Matrix.mulVec_sub]
    abel
  have hM_diff : (fun ω ↦ M_sto T₁ ω - M_sto a ω) =ᵐ[P] detWienerIntegralIoc hW a T₁ K₀ := by
    have hM_T₁ := detWienerIntegralIoc_zero_left_ae_eq hW hW_cont le_rfl (σ := K₀) hK₀_T₁
    have hM_a := detWienerIntegralIoc_zero_left_ae_eq hW hW_cont ha_le (σ := K₀) hK₀_T₁
    have hsplit := detWienerIntegralIoc_split_ae_eq hW hW_cont zero_le ha_le
      (brownianIntegrable_Ioc_of_le (K := K₀) le_rfl hK₀_T₁)
    filter_upwards [hM_T₁, hM_a, hsplit] with ω h1 h2 h3
    dsimp only [M_sto]; rw [← h1, ← h2, ← h3, add_sub_cancel_left]
  have hΦ_diff : (fun ω ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 *ᵥ (M_sto T₁ ω - M_sto a ω)) =ᵐ[P]
      detWienerIntegralIoc hW a T₁ (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ s) := by
    have hmul := mulVec_detWienerIntegralIoc_ae_eq hW hW_cont
      (Matrix.fundamentalMatrix A (T₁ : ℝ) 0)
      (brownianIntegrable_Ioc_of_le (a := a) (K := K₀) le_rfl hK₀_T₁)
    filter_upwards [hM_diff, hmul] with ω h1 h2; rw [h1, h2]
  have hK_congr : detWienerIntegralIoc hW a T₁
        (fun s ↦ Matrix.fundamentalMatrix A (T₁ : ℝ) 0 * K₀ s) =ᵐ[P]
      detWienerIntegralIoc hW a T₁ K₁ := by
    refine detWienerIntegralIoc_congr_ae hW hW_cont hK₀_mul_aT hK₁_aT ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [K₀, K₁]
    rw [← Matrix.mul_assoc, Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd
      ⟨a.coe_nonneg.trans hs.1, hs.2⟩ h0_mem hT₁_mem]
  have hX_T₁_ae : X T₁ =ᵐ[P] fun ω ↦ C *ᵥ ξ ω + detWienerIntegralIoc hW a T₁ K₁ ω := by
    filter_upwards [hΦ_diff, hK_congr] with ω h1 h2; rw [hX_T₁_pt ω, h1, h2]
  have hCξ_meas : ∀ i : n, StronglyMeasurable[ℱ a] (fun ω ↦ (C *ᵥ ξ ω) i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hξ_meas j).const_mul _
  have hCξ_lp : ∀ i : n, MemLp (fun ω ↦ (C *ᵥ ξ ω) i) 2 P := memLp_mulVec C hξ_lp
  have hmean_T₁ : vecMean P (X T₁) = 0 := by
    rw [vecMean_congr_ae hX_T₁_ae,
      vecMean_add (fun i ↦ (hCξ_lp i).integrable one_le_two)
        (fun i ↦ (memLp_detWienerIntegralIoc_coord hW hW_cont hK₁_aT i).integrable one_le_two),
      vecMean_mulVec C (fun i ↦ (hξ_lp i).integrable one_le_two), hξ_mean, Matrix.mulVec_zero,
      zero_add]
    ext i; rw [vecMean_apply, Pi.zero_apply]
    exact integral_detWienerIntegralIoc_coord_eq_zero hW hW_cont hK₁_aT i
  have hcov_T₁ : vecCov P (X T₁) = S_target := by
    rw [vecCov_congr_ae hX_T₁_ae,
      vecCov_add_detWienerIntegralIoc hW hW_cont hK₁_aT (fun i ↦ ⟨hCξ_meas i, hCξ_lp i⟩),
      vecCov_mulVec C hξ_lp, hξ_cov, Matrix.mul_one, hCCt,
      vecCov_detWienerIntegralIoc hW_cont hW_orth ha_le hK₁_aT]
    have htail_eq : (∫ s in (a : ℝ)..(T₁ : ℝ), K₁ s * (K₁ s)ᵀ) = S_tail := by
      dsimp only [S_tail]; rw [Matrix.caratheodoryGramian_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [K₁]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [htail_eq, sub_add_cancel]
  exact ⟨U, hU_pred, X, hX, hmean_T₁, hcov_T₁⟩

/-- **Non-delayed finite-horizon open-loop covariance steering (deterministic initial state)**:
on `[0, T₁]` with `0 < T₁`, under Borel essentially bounded Carathéodory coefficients
`(A, B, σ)`, cross-orthogonal driving Brownian motions with `Nonempty ι`, full controllability
Gramian invertibility on `[τ, T₁]` for all `τ ∈ [0, T₁)`, deterministic `x₀ : n → ℝ`, and
symmetric positive definite target covariance `S_target`, there exist a predictable $L^2$
control `U` and a linear Itô SDE solution `X` with $X_0 = x_0$ such that
$\mathbb{E}[X_{T_1}] = 0$ and $\mathrm{Cov}_P(X_{T_1}) = S_{\mathrm{target}}$. -/
theorem exists_isLinearItoProcessOn_vecCov_eq
    {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T₁ : ℝ≥0} (hT₁ : 0 < T₁)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖A u‖ ≤ KA)
    {B : ℝ → Matrix n m ℝ} {KB : ℝ}
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator B))
    (hB_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖B u‖ ≤ KB)
    {σ : ℝ → Matrix n ι ℝ} {Kσ : ℝ}
    (hσ_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T₁ : ℝ)).indicator σ))
    (hσ_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T₁ : ℝ)), ‖σ u‖ ≤ Kσ)
    (hG : ∀ τ ∈ Set.Icc (0 : ℝ) (T₁ : ℝ), τ < T₁ →
      IsUnit (Matrix.caratheodoryGramian A B τ (T₁ : ℝ)))
    (x₀ : n → ℝ) {S_target : Matrix n n ℝ} (hS : S_target.PosDef) :
    ∃ U : ℝ≥0 → Ω → (m → ℝ),
      IsPredictableL2ProcessOn ℱ P T₁ U ∧
      ∃ X : ℝ≥0 → Ω → (n → ℝ),
        IsLinearItoProcessOn ℱ W P hW T₁ X (fun _ ↦ x₀) A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ ∧
          vecMean P (X T₁) = 0 ∧ vecCov P (X T₁) = S_target :=
  exists_isLinearItoProcessOn_vecCov_eq_of_init (X₀ := fun _ ↦ x₀) hW_cont hW_orth hT₁
    hA_meas hA_bdd hB_meas hB_bdd hσ_meas hσ_bdd hG
    (fun i ↦ ⟨stronglyMeasurable_const, memLp_const (x₀ i)⟩) hS

/-- **Non-vacuity witness on `MultiWienerSpace (Fin 2)`**: all hypotheses of
`exists_isLinearItoProcessOn_vecCov_eq` hold jointly for a nontrivial 2-dimensional system
with nonzero initial state `![1, -1]` and target covariance `(2 : ℝ) • 1`. -/
theorem exists_linearItoProcessOn_vecCov_eq_fin_two :
    ∃ (U : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ))
      (X : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ)),
      IsPredictableL2ProcessOn (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2)) 1 U ∧
      IsLinearItoProcessOn (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2))
        (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) 1 X
        (fun _ ↦ ![1, -1]) (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (fun s ω ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ U s ω)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      vecMean (multiWienerMeasure (Fin 2)) (X 1) = 0 ∧
      vecCov (multiWienerMeasure (Fin 2)) (X 1) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hA_meas : StronglyMeasurable
      ((Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)).indicator (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)) :=
    (stronglyMeasurable_const :
      StronglyMeasurable (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)).indicator measurableSet_Icc
  have hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)),
      ‖(0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) u‖ ≤ 0 :=
    Filter.Eventually.of_forall fun _ ↦ by simp
  have h1_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)).indicator
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
    stronglyMeasurable_const.indicator measurableSet_Icc
  have h1_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)),
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ Matrix.l2_opNorm_one_le
  have hG : ∀ τ ∈ Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), τ < ((1 : ℝ≥0) : ℝ) →
      IsUnit (Matrix.caratheodoryGramian (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) τ ((1 : ℝ≥0) : ℝ)) := by
    intro τ _ hτ
    have hgr : Matrix.caratheodoryGramian (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) τ 1 =
        (1 - τ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.caratheodoryGramian_def]
      simp_rw [Matrix.fundamentalMatrix_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        intervalIntegral.integral_const]
    rw [NNReal.coe_one] at hτ ⊢
    rw [hgr, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hτ))
  have hS : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  obtain ⟨U, hU, X, hX, hm, hc⟩ := exists_isLinearItoProcessOn_vecCov_eq
    (fun k ↦ Filter.Eventually.of_forall (continuous_multiWienerCoord k))
    isCrossOrthogonalBrownian_multiWienerCoord zero_lt_one
    hA_meas hA_bdd h1_meas h1_bdd h1_meas h1_bdd hG ![1, -1] hS
  exact ⟨U, X, hU, hX, hm, hc⟩

end OpenLoopCovarianceSteering

end ProbabilityTheory

end
