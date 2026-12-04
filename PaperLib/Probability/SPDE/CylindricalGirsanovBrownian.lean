/-
Copyright (c) 2026 Formal-Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL

import PaperLib.Probability.VariationalSPDE.CylindricalQuadVar
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Full Cylindrical Girsanov Theorem and Reverse Relative-Entropy Identity

Establishes two foundational cylindrical Girsanov theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for a uniformly Hilbert–Schmidt bounded integrand
`v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)` on `[0, T]` with Doléans–Dade exponential
`E := cylindricalStochasticExp M_v v T` and tilted probability measure
`Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))`:

1. **`PaperLib.ProbabilityTheory.klDiv_self_girsanovMeasure_eq`**: closed-form reverse relative
   entropy
   `InformationTheory.klDiv P Q = ENNReal.ofReal ((1 / 2) * ∫ ω, cylindricalQuadVar v T T ω ∂P)`.
2. **`PaperLib.ProbabilityTheory.isNormalCylindricalBrownian_girsanovDrift_of_hsNorm_le`**: full
   normal cylindrical Brownian motion theorem for the drift-shifted family
   `W k t ω := β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume` under `(ℱ, Q)`,
   including joint increment independence from `ℱ s`, pairwise mode independence, and mutual
   trajectory independence `iIndepFun`.

## References

- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Encyclopedia
  of Mathematics and its Applications 152, Cambridge University Press, 2014, Chapter 10,
  Theorem 10.14, ISBN `978-1-107-05584-1`, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Reverse Relative Entropy of the Cylindrical Doléans–Dade Exponential -/

section ReverseKL

private lemma setIntegral_withDensity_ofReal_eq' {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {f : Ω → ℝ}
    (hf_aem : AEMeasurable f P) (hf_nn : 0 ≤ᵐ[P] f) {A : Set Ω} (hA : MeasurableSet A)
    (g : Ω → E) :
    ∫ ω in A, g ω ∂(P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) =
      ∫ ω in A, (f ω) • g ω ∂P := by
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) (P.restrict A) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_aem.restrict
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hof
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g hA]
  refine setIntegral_congr_ae hA (hf_nn.mono fun ω hnn _ ↦ ?_)
  rw [ENNReal.toReal_ofReal hnn]

private lemma integral_Ioc_nnvolume_eq_Icc_volume' {u : ℝ≥0} (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc 0 u, f s ∂nnvolume =
      ∫ r in Set.Icc (0 : ℝ) (u : ℝ), f r.toNNReal := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hmap : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici 0) := map_coe_nnvolume
  have heq_f : (Set.Ioc 0 u).indicator f =
      fun s : ℝ≥0 ↦ (Set.Ioc (0 : ℝ) (u : ℝ)).indicator (fun x : ℝ ↦ f x.toNNReal) (s : ℝ) := by
    ext s
    by_cases hs : s ∈ Set.Ioc 0 u
    · have hs' : (s : ℝ) ∈ Set.Ioc (0 : ℝ) (u : ℝ) :=
        ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · have hs' : (s : ℝ) ∉ Set.Ioc (0 : ℝ) (u : ℝ) := fun h ↦
        hs ⟨NNReal.coe_pos.mp h.1, NNReal.coe_le_coe.mp h.2⟩
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  have hsub_Ici : Set.Ioc (0 : ℝ) (u : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [← integral_indicator measurableSet_Ioc, heq_f, ← he.integral_map, hmap,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub_Ici, ← integral_Icc_eq_integral_Ioc]

private lemma withDensity_inv_eq_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_aem : AEMeasurable f P) (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) :
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
    Q.withDensity (fun ω ↦ ENNReal.ofReal (f ω)⁻¹) = P := by
  intro Q
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_aem
  have hof_inv : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)⁻¹) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_aem.inv
  dsimp only [Q]
  rw [← withDensity_mul₀ hof hof_inv]
  have h1 : ((fun ω ↦ ENNReal.ofReal (f ω)) * (fun ω ↦ ENNReal.ofReal (f ω)⁻¹)) =ᵐ[P]
      fun _ ↦ (1 : ℝ≥0∞) :=
    hf_pos.mono fun ω hpos ↦ by
      change ENNReal.ofReal (f ω) * ENNReal.ofReal (f ω)⁻¹ = 1
      rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  rw [withDensity_congr_ae h1]
  exact withDensity_one

private lemma integrable_finset_sum_real' {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hf_a.add hf_s

private lemma integral_finset_sum_real' {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hf_s, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isHilbertSchmidt_finset_sum {U ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (s : Finset ι) {f : ι → (U →L[ℝ] ℝ)}
    (hf : ∀ i ∈ s, (f i).IsHilbertSchmidt) :
    (∑ i ∈ s, f i).IsHilbertSchmidt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cylindricalQuadVar_le_of_hsNorm_le' {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T r : ℝ≥0}
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ))
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    {R : ℝ} (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) (ω : Ω) :
    cylindricalQuadVar v T r ω ≤ R ^ 2 * (min r T : ℝ) := by
  rw [cylindricalQuadVar_apply]
  have hsub : Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
    fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (v s ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hv_prog hv_hs
  have hsm_sq : AEStronglyMeasurable (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)))) :=
    ((hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by simp [hsub hs])
  have hbd_ae : ∀ s ∈ Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ R ^ 2 := fun s hs ↦
    pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω) 2
  have hint_sq : IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) volume :=
    (integrableOn_const (C := R ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hsm_sq
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_ae s hs)
  have hmono := setIntegral_mono_on hint_sq (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    measurableSet_Ioo hbd_ae
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min r.coe_nonneg T.coe_nonneg)), sub_zero] at hmono
  exact hmono.trans_eq (mul_comm _ _)

/-- **Reverse relative entropy of the cylindrical Doléans–Dade exponential**: for a uniformly
Hilbert–Schmidt bounded integrand `v` on `[0, T]` with stopped Wiener integral `M_v`,
`Q := P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))` satisfies
`InformationTheory.klDiv P Q = ENNReal.ofReal ((1 / 2) * ∫ ω, cylindricalQuadVar v T T ω ∂P)`. -/
theorem klDiv_self_girsanovMeasure_eq
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) :
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    IsProbabilityMeasure Q ∧
      InformationTheory.klDiv P Q =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, cylindricalQuadVar v T T ω ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E Q
  obtain ⟨hE_int, _, hE_mean, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_pos : ∀ᵐ ω ∂P, 0 < E T ω :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_pos _ _ _ _ _
  have hET_nn : 0 ≤ᵐ[P] E T := hET_pos.mono fun _ h ↦ h.le
  have hQ_prob : IsProbabilityMeasure Q :=
    (klDiv_cylindricalStochasticExp_le hβ e T hR hv_bd hMv hMv_stop).1
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hP_eq : Q.withDensity (fun ω ↦ ENNReal.ofReal (E T ω)⁻¹) = P :=
    withDensity_inv_eq_self (hE_int T).aestronglyMeasurable.aemeasurable hET_pos
  have hZ_nn : 0 ≤ᵐ[Q] fun ω ↦ (E T ω)⁻¹ :=
    hQP.ae_le (hET_pos.mono fun _ h ↦ inv_nonneg.mpr h.le)
  have hofET : AEMeasurable (fun ω ↦ ENNReal.ofReal (E T ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hE_int T).aestronglyMeasurable.aemeasurable
  have hZ_int : Integrable (fun ω ↦ (E T ω)⁻¹) Q := by
    dsimp only [Q]
    rw [integrable_withDensity_iff_integrable_smul₀' hofET
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hET_pos] with ω hpos
    simp only [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hZ_one : ∫ ω, (E T ω)⁻¹ ∂Q = 1 := by
    have h := setIntegral_withDensity_ofReal_eq' (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      MeasurableSet.univ (fun ω ↦ (E T ω)⁻¹)
    simp only [Measure.restrict_univ, smul_eq_mul] at h
    rw [h]
    have h1 : (fun ω ↦ E T ω * (E T ω)⁻¹) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      hET_pos.mono fun ω hpos ↦ mul_inv_cancel₀ hpos.ne'
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hM_int : Integrable (M_v T) P :=
    (hMv.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two
  have hQV_sm : StronglyMeasurable (cylindricalQuadVar v T T) :=
    (stronglyAdapted_cylindricalQuadVar e hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) T).mono (ℱ.le T)
  have hQV_bd (ω : Ω) : 0 ≤ cylindricalQuadVar v T T ω ∧
      cylindricalQuadVar v T T ω ≤ R ^ 2 * (T : ℝ) :=
    ⟨cylindricalQuadVar_nonneg _ _ _ _,
      (cylindricalQuadVar_le_of_hsNorm_le' e v hMv.isStronglyProgressiveOn
        (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd (r := T) ω).trans_eq (by rw [min_self])⟩
  have hQV_int : Integrable (cylindricalQuadVar v T T) P :=
    Integrable.of_bound hQV_sm.aestronglyMeasurable (R ^ 2 * (T : ℝ))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hQV_bd ω).1]; exact (hQV_bd ω).2)
  have hlog_eq (ω : Ω) : Real.log (E T ω)⁻¹ =
      -M_v T ω + (1 / 2 : ℝ) * cylindricalQuadVar v T T ω := by
    dsimp only [E]
    rw [Real.log_inv, cylindricalStochasticExp_apply, Real.log_exp]
    ring
  have hZlog_int : Integrable (fun ω ↦ (E T ω)⁻¹ * Real.log (E T ω)⁻¹) Q := by
    dsimp only [Q]
    rw [integrable_withDensity_iff_integrable_smul₀' hofET
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hM_int.neg.add (hQV_int.const_mul (1 / 2 : ℝ))).congr ?_
    filter_upwards [hET_pos] with ω hpos
    simp only [ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, hlog_eq ω]
    rfl
  have hkl_raw := klDiv_girsanovMeasure_eq_integral (P := Q)
    (Z := fun _ ω ↦ (E T ω)⁻¹) (T := T) hZ_int hZ_nn hZ_one hZlog_int
  rw [hP_eq] at hkl_raw
  have h_int_eq : ∫ ω, (E T ω)⁻¹ * Real.log (E T ω)⁻¹ ∂Q =
      (1 / 2 : ℝ) * ∫ ω, cylindricalQuadVar v T T ω ∂P := by
    have h := setIntegral_withDensity_ofReal_eq' (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      MeasurableSet.univ (fun ω ↦ (E T ω)⁻¹ * Real.log (E T ω)⁻¹)
    simp only [Measure.restrict_univ, smul_eq_mul] at h
    rw [h]
    have hae : (fun ω ↦ E T ω * ((E T ω)⁻¹ * Real.log (E T ω)⁻¹)) =ᵐ[P]
        fun ω ↦ -M_v T ω + (1 / 2 : ℝ) * cylindricalQuadVar v T T ω :=
      hET_pos.mono fun ω hpos ↦ by
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, hlog_eq ω]
    have h_add : ∫ ω, (-M_v T ω + (1 / 2 : ℝ) * cylindricalQuadVar v T T ω) ∂P =
        (∫ ω, -M_v T ω ∂P) + ∫ ω, (1 / 2 : ℝ) * cylindricalQuadVar v T T ω ∂P :=
      integral_add hM_int.neg (hQV_int.const_mul (1 / 2 : ℝ))
    rw [integral_congr_ae hae, h_add, integral_neg, hMv.integral_eq_zero le_rfl, neg_zero,
      zero_add, integral_const_mul]
  exact ⟨hQ_prob, hkl_raw.trans (congrArg ENNReal.ofReal h_int_eq)⟩

end ReverseKL

/-! ### 2. Multi-Mode Complex Exponential Martingale and Full Cylindrical Girsanov Theorem -/

section MultiModeGirsanov

private def multiLevyExp {Ω κ : Type*} (F : Finset κ) (θ : κ → ℝ)
    (W : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * (∑ j ∈ F, (θ j : ℂ) * (W j t ω : ℂ)) +
    (1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * (t : ℝ))

private lemma norm_multiLevyExp {Ω κ : Type*} (F : Finset κ) (θ : κ → ℝ)
    (W : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖multiLevyExp F θ W t ω‖ = Real.exp ((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2) := by
  dsimp only [multiLevyExp]
  have heq : Complex.I * (∑ j ∈ F, (θ j : ℂ) * (W j t ω : ℂ)) +
      (1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * (t : ℝ) =
      Complex.I * (((∑ j ∈ F, θ j * W j t ω : ℝ) : ℂ)) +
        ((((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [heq, Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]

private lemma isCylindricalHSWienerIntegral_const_finset
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (F : Finset κ) (θ : κ → ℝ) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun _ _ ↦ ∑ j ∈ F, θ j • innerSL ℝ (e j))
      (fun t ω ↦ ∑ j ∈ F, θ j * (β j (min t T) ω - β j 0 ω)) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  induction F using Finset.induction_on with
  | empty =>
    have h0 := isCylindricalHSWienerIntegral_zero (H := ℝ) hβ.isCylindricalPreBrownian e T
    convert h0 using 1
    · ext s ω u; simp
    · ext t ω; simp
  | @insert j F hj ih =>
    have hsingle : IsCylindricalHSWienerIntegral ℱ P β e T
        (fun _ _ ↦ θ j • innerSL ℝ (e j))
        (fun t ω ↦ θ j * (β j (min t T) ω - β j 0 ω)) := by
      let Ψ : ℕ → Ω → (U →L[ℝ] ℝ) := fun _ _ ↦ θ j • innerSL ℝ (e j)
      let τ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then 0 else T
      have hτ : MonotoneOn τ (Set.Iic 1) := by
        intro a _ b _ hab
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [τ, ha, hb] at hab ⊢
      have hΨm : ∀ i < 1, ∀ k ∈ ({j} : Finset κ),
          StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)) := fun _ _ _ _ ↦
        stronglyMeasurable_const
      have hΨ₂ : ∀ i < 1, ∀ k ∈ ({j} : Finset κ),
          MemLp (fun ω ↦ Ψ i ω (e k)) 2 P := fun _ _ _ _ ↦
        memLp_const _
      have hstep := isCylindricalHSWienerIntegral_hsStepApprox hβ e T hτ hΨm hΨ₂
      have helem : (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ {j} 1 ω) =
          fun t ω ↦ θ j * (β j (min t T) ω - β j 0 ω) := by
        ext t ω
        simp [cylindricalElemIntegral_apply, τ, Ψ, innerSL_apply_apply, e.orthonormal.1 j,
          mul_comm, min_comm]
      rw [helem] at hstep
      have h_op_eq (ω : Ω) : (innerSL ℝ (e j)).smulRight (Ψ 0 ω (e j)) =
          θ j • innerSL ℝ (e j) := by
        ext u
        simp [Ψ, innerSL_apply_apply, e.orthonormal.1 j, mul_comm]
      have hconst_prog : IsStronglyProgressiveOn ℱ T
          (fun (_ : ℝ≥0) (_ : Ω) ↦ θ j • innerSL ℝ (e j)) :=
        fun _ _ ↦ stronglyMeasurable_const
      have hconst_hs : ∀ s ≤ T, ∀ (_ : Ω), (θ j • innerSL ℝ (e j)).IsHilbertSchmidt :=
        fun _ _ _ ↦ (isHilbertSchmidt_innerSL (e j)).smul (θ j)
      refine hstep.congr_integrand_ae hconst_prog hconst_hs (Eventually.of_forall fun ω ↦ ?_)
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [hsStepApprox_def, Finset.range_one, Finset.sum_singleton, τ, ↓reduceIte,
        zero_add, one_ne_zero, NNReal.coe_zero]
      have hmem : (s.toNNReal : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) := by
        rw [Real.coe_toNNReal s hs.1.le]
        exact hs
      rw [Set.indicator_of_mem hmem, h_op_eq ω]
    have hadd := hsingle.wAdd hβ ih
    convert hadd using 1
    · ext s ω u; simp [Finset.sum_insert hj]
    · ext t ω; simp [Finset.sum_insert hj]

private lemma stronglyAdapted_girsanovDrift_coord
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} (hv_prog : IsStronglyProgressiveOn ℱ T v) (j : κ) :
    StronglyAdapted ℱ
      (fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e j) ∂nnvolume) := by
  have hH_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ v s ω (e j)) :=
    hv_prog.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous
  intro r
  have hsm : StronglyMeasurable[ℱ r]
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) ((min r T : ℝ≥0) : ℝ), v s.toNNReal ω (e j)) :=
    (hH_prog.stronglyMeasurable_setIntegral_Icc (min_le_right r T)).mono (ℱ.mono (min_le_left r T))
  have heq : (fun ω ↦ ∫ s in Set.Ioc 0 (min r T), v s ω (e j) ∂nnvolume) =
      fun ω ↦ ∫ s in Set.Icc (0 : ℝ) ((min r T : ℝ≥0) : ℝ), v s.toNNReal ω (e j) :=
    funext fun ω ↦ integral_Ioc_nnvolume_eq_Icc_volume' (fun s ↦ v s ω (e j))
  exact (hβ.isCylindricalPreBrownian.stronglyAdapted j r).sub (heq ▸ hsm)

private lemma stronglyAdapted_multiLevyExp {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW_sm : ∀ k, StronglyAdapted ℱ (W k)) (F : Finset κ) (θ : κ → ℝ) :
    StronglyAdapted ℱ (multiLevyExp F θ W) := fun r ↦ by
  have hsum : StronglyMeasurable[ℱ r]
      (fun ω ↦ ∑ j ∈ F, (θ j : ℂ) * (W j r ω : ℂ)) :=
    Finset.stronglyMeasurable_fun_sum F fun j _ ↦
      stronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm j r))
  exact (Complex.continuous_exp.measurable.comp
    (((hsum.measurable.const_mul Complex.I).add_const _))).stronglyMeasurable

private lemma setIntegral_multiLevyExp_on_Icc
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω)
    (F : Finset κ) (θ : κ → ℝ) {u v_t : ℝ≥0} (huv : u ≤ v_t) (hvT : v_t ≤ T)
    {B : Set Ω} (hB : MeasurableSet[ℱ u] B) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    ∫ ω in B, multiLevyExp F θ W v_t ω ∂Q = ∫ ω in B, multiLevyExp F θ W u ω ∂Q := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro W E Q
  obtain ⟨hE_int, hE_mart, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hW_sm (k : κ) := stronglyAdapted_girsanovDrift_coord hβ e T hMv.isStronglyProgressiveOn k
  have hL_sm : StronglyAdapted ℱ (multiLevyExp F θ W) :=
    stronglyAdapted_multiLevyExp hW_sm F θ
  have hbayes (r : ℝ≥0) (hr : r ≤ T) (hur : u ≤ r) :
      ∫ ω in B, multiLevyExp F θ W r ω ∂Q =
        ∫ ω in B, multiLevyExp F θ W r ω * (E r ω : ℂ) ∂P := by
    rw [setIntegral_withDensity_ofReal_eq' (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB)]
    let Mmul : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound Mmul (ℱ.le r) (hL_sm r) (hE_int T)
      (Real.exp ((∑ j ∈ F, θ j ^ 2) * (r : ℝ) / 2))
      (Eventually.of_forall fun ω ↦ (norm_multiLevyExp F θ W r ω).le)
    have hint_prod : Integrable (fun ω ↦ E T ω • multiLevyExp F θ W r ω) P :=
      ((hE_int T).const_mul (Real.exp ((∑ j ∈ F, θ j ^ 2) * (r : ℝ) / 2))).mono'
        ((hE_int T).aestronglyMeasurable.smul ((hL_sm r).mono (ℱ.le r)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _),
            norm_multiLevyExp F θ W r ω, mul_comm])
    have hBr : MeasurableSet[ℱ r] B := ℱ.mono hur B hB
    rw [← setIntegral_condExp (ℱ.le r) hint_prod hBr]
    refine setIntegral_congr_ae (ℱ.le r B hBr) ?_
    filter_upwards [hpull, hE_mart.condExp_ae_eq hr] with ω hp hce _
    dsimp only [Mmul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hce, Complex.real_smul, mul_comm]
  let w : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun _ _ ↦ ∑ j ∈ F, θ j • innerSL ℝ (e j)
  let M_w : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ j ∈ F, θ j * (β j (min t T) ω - β j 0 ω)
  have hw_hs_sq : (∑ j ∈ F, θ j • innerSL ℝ (e j)).hilbertSchmidtNorm ^ 2 =
      ∑ j ∈ F, θ j ^ 2 := by
    let T_op : U →L[ℝ] ℝ := ∑ j ∈ F, θ j • innerSL ℝ (e j)
    have hhs : T_op.IsHilbertSchmidt :=
      isHilbertSchmidt_finset_sum F fun j _ ↦
        (isHilbertSchmidt_innerSL (e j)).smul (θ j)
    rw [← hhs.tsum_norm_sq_apply e]
    have heval (k : κ) : ‖T_op (e k)‖ ^ 2 = if k ∈ F then θ k ^ 2 else 0 := by
      have h1 : T_op (e k) = ∑ j ∈ F, θ j * ⟪e j, e k⟫_ℝ := by
        simp [T_op, innerSL_apply_apply]
      rw [h1]
      have h2 : ∑ j ∈ F, θ j * ⟪e j, e k⟫_ℝ = if k ∈ F then θ k else 0 := by
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one]
          · intro j _ hjk; rw [e.orthonormal.2 hjk, mul_zero]
          · intro hk'; exact absurd hk hk'
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
          rw [e.orthonormal.2 hne, mul_zero]
      rw [h2]; split_ifs <;> simp
    simp_rw [heval]
    rw [tsum_eq_sum (s := F) fun k hk ↦ by simp only [hk, ↓reduceIte]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]
  let R_w : ℝ := Real.sqrt (∑ j ∈ F, θ j ^ 2)
  have hw_bd (s : ℝ≥0) (_ : s ≤ T) (ω : Ω) : (w s ω).hilbertSchmidtNorm ≤ R_w := by
    have hnn : 0 ≤ (w s ω).hilbertSchmidtNorm := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
    rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hw_hs_sq.le
  have hMw_int : IsCylindricalHSWienerIntegral ℱ P β e T w M_w :=
    isCylindricalHSWienerIntegral_const_finset hβ e T F θ
  have hMw_stop (t : ℝ≥0) (ω : Ω) : M_w t ω = M_w (min t T) ω := by simp [M_w]
  obtain ⟨_, hZ_mart, _⟩ := martingale_complexCylindricalExp_of_hsNorm_le hβ e T hR
    (Real.sqrt_nonneg _) hv_bd hw_bd hMv hMw_int hMv_stop hMw_stop
  have hinner_eval (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      (v s ω).hilbertSchmidtInner (w s ω) = ∑ j ∈ F, θ j * v s ω (e j) := by
    have hhs_v := hMv.isHilbertSchmidt hs ω
    have hhs_w := hMw_int.isHilbertSchmidt hs ω
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum hhs_v hhs_w e]
    have hterm (k : κ) : ⟪v s ω (e k), w s ω (e k)⟫_ℝ =
        if k ∈ F then θ k * v s ω (e k) else 0 := by
      have hwk : w s ω (e k) = if k ∈ F then θ k else 0 := by
        simp only [w, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one]
          · intro j _ hjk; rw [e.orthonormal.2 hjk, mul_zero]
          · intro hk'; exact absurd hk hk'
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
          rw [e.orthonormal.2 hne, mul_zero]
      rw [hwk]; split_ifs <;> simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := F) fun k hk ↦ by simp only [hk, ↓reduceIte]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]
  have h0_all : ∀ᵐ ω ∂P, ∀ j ∈ F, β j 0 ω = 0 :=
    (ae_ball_iff F.countable_toSet).mpr fun j _ ↦
      (hβ.isCylindricalPreBrownian.isPreBrownianReal j).eval_zero_ae_eq_zero
  have hZ_eq (r : ℝ≥0) (hr : r ≤ T) :
      complexCylindricalExp M_v M_w v w T r =ᵐ[P]
        fun ω ↦ multiLevyExp F θ W r ω * (E r ω : ℂ) := by
    filter_upwards [h0_all] with ω h0
    have hw_qv : cylindricalQuadVar w T r ω = (∑ j ∈ F, θ j ^ 2) * (r : ℝ) := by
      rw [cylindricalQuadVar_apply, min_eq_left (NNReal.coe_le_coe.mpr hr)]
      have heq : ∫ s in Set.Ioo (0 : ℝ) (r : ℝ), (w s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
          ∫ _ in Set.Ioo (0 : ℝ) (r : ℝ), ∑ j ∈ F, θ j ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ hw_hs_sq
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal r.coe_nonneg, mul_comm]
    have h_cross :
        ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (v s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) =
        ∑ j ∈ F, θ j * ∫ s in Set.Ioc 0 (min r T), v s ω (e j) ∂nnvolume := by
      rw [min_eq_left (NNReal.coe_le_coe.mpr hr), min_eq_left hr,
        Measure.restrict_congr_set Ioo_ae_eq_Icc]
      have hcongr : ∫ s in Set.Icc (0 : ℝ) (r : ℝ),
            (v s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) =
          ∫ s in Set.Icc (0 : ℝ) (r : ℝ), ∑ j ∈ F, θ j * v s.toNNReal ω (e j) :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦
          hinner_eval s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hr) ω
      have hint_j (j : κ) : IntegrableOn (fun s : ℝ ↦ θ j * v s.toNNReal ω (e j))
          (Set.Icc (0 : ℝ) (r : ℝ)) volume := by
        have hprog_j : IsStronglyProgressiveOn ℱ T (fun s ω ↦ v s ω (e j)) :=
          hMv.isStronglyProgressiveOn.comp_continuous
            (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous
        have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ v s.toNNReal ω (e j))
            (volume.restrict (Set.Icc (0 : ℝ) (r : ℝ))) := by
          have hsm0 := (hprog_j.stronglyMeasurable_indicator_Icc.comp_measurable
            (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
            (μ := volume)
          refine (hsm0.restrict.mono_measure
            (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr))
              le_rfl)).congr ?_
          exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
            simp [Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr) hs]
        refine ((integrableOn_const (C := |θ j| * R) (hs := measure_Icc_lt_top.ne)).mono'
          (hsm_s.const_mul (θ j)) (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul]
        have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hr
        have h1 : |v s.toNNReal ω (e j)| ≤ (v s.toNNReal ω).hilbertSchmidtNorm := by
          have hsq : |v s.toNNReal ω (e j)| ^ 2 ≤ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
            rw [← Real.norm_eq_abs, ← (hMv.isHilbertSchmidt hsT ω).tsum_norm_sq_apply e]
            exact ((hMv.isHilbertSchmidt hsT ω).summable_norm_sq_apply e).le_tsum j
              fun _ _ ↦ sq_nonneg _
          nlinarith [abs_nonneg (v s.toNNReal ω (e j)),
            ContinuousLinearMap.hilbertSchmidtNorm_nonneg (v s.toNNReal ω)]
        exact mul_le_mul_of_nonneg_left (h1.trans (hv_bd _ hsT ω)) (abs_nonneg _)
      rw [hcongr, integral_finset_sum_real' F fun j _ ↦ hint_j j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_Ioc_nnvolume_eq_Icc_volume']
    rw [complexCylindricalExp_apply, multiLevyExp, hw_qv, h_cross]
    dsimp only [E, W]
    rw [cylindricalStochasticExp_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hMw_val : M_w r ω = ∑ j ∈ F, θ j * β j r ω := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [min_eq_left hr, h0 j hj, sub_zero]
    rw [hMw_val]
    have hsub_sum : ∑ j ∈ F, (θ j : ℂ) * ((β j r ω -
        ∫ s in Set.Ioc 0 (min r T), v s ω (e j) ∂nnvolume : ℝ) : ℂ) =
        (∑ j ∈ F, (θ j : ℂ) * (β j r ω : ℂ)) -
        ∑ j ∈ F, (θ j : ℂ) * ((∫ s in Set.Ioc 0 (min r T), v s ω (e j) ∂nnvolume : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hsub_sum]
    push_cast
    ring
  rw [hbayes v_t hvT huv, hbayes u (huv.trans hvT) le_rfl]
  rw [← setIntegral_congr_ae (ℱ.le u B hB) ((hZ_eq v_t hvT).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le u B hB) ((hZ_eq u (huv.trans hvT)).mono fun _ h _ ↦ h)]
  exact (hZ_mart.setIntegral_eq huv hB).symm

private lemma setIntegral_multiLevyExp_ge
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω)
    (F : Finset κ) (θ : κ → ℝ) {u v_t : ℝ≥0} (hTu : T ≤ u) (huv : u ≤ v_t)
    {B : Set Ω} (hB : MeasurableSet[ℱ u] B) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    ∫ ω in B, multiLevyExp F θ W v_t ω ∂Q = ∫ ω in B, multiLevyExp F θ W u ω ∂Q := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro W E Q
  obtain ⟨hE_int, hE_mart, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hW_sm (k : κ) := stronglyAdapted_girsanovDrift_coord hβ e T hMv.isStronglyProgressiveOn k
  have hL_sm : StronglyAdapted ℱ (multiLevyExp F θ W) :=
    stronglyAdapted_multiLevyExp hW_sm F θ
  let X : Ω → ℂ := fun ω ↦ (E T ω : ℂ) * multiLevyExp F θ W u ω
  have hET_sm_u : StronglyMeasurable[ℱ u] (E T) :=
    (hE_mart.stronglyAdapted T).mono (ℱ.mono hTu)
  have hX_sm : StronglyMeasurable[ℱ u] X :=
    (Complex.continuous_ofReal.measurable.comp hET_sm_u.measurable).stronglyMeasurable.mul (hL_sm u)
  have hBX_sm : StronglyMeasurable[ℱ u] (B.indicator X) := hX_sm.indicator hB
  let D : Ω → κ → ℝ := fun ω k ↦ β k v_t ω - β k u ω
  have hDm : Measurable D := Measurable.of_eval fun k ↦
    ((hβ.isCylindricalPreBrownian.adapted k v_t).mono (ℱ.le v_t) le_rfl).sub
      ((hβ.isCylindricalPreBrownian.adapted k u).mono (ℱ.le u) le_rfl)
  let Y_fn : (κ → ℝ) → ℂ := fun d ↦
    Complex.exp (Complex.I * (∑ j ∈ F, (θ j : ℂ) * (d j : ℂ)) +
      (1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * ((v_t : ℝ) - u))
  have hY_fn_meas : Measurable Y_fn := by
    have hsum : Measurable (fun d : κ → ℝ ↦ ∑ j ∈ F, (θ j : ℂ) * (d j : ℂ)) :=
      Finset.measurable_sum F fun j _ ↦
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))
    exact Complex.continuous_exp.measurable.comp ((hsum.const_mul Complex.I).add_const _)
  let Y : Ω → ℂ := Y_fn ∘ D
  have hY_meas : Measurable Y := hY_fn_meas.comp hDm
  have hintY : ∫ ω, Y ω ∂P = 1 := by
    have hfactor : Y = fun ω ↦ ∏ j : F, Complex.exp (Complex.I * (θ j.1 : ℂ) * (D ω j.1 : ℂ) +
        (1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u)) := by
      ext ω
      dsimp only [Y, Y_fn, Function.comp_apply]
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_attach F, ← Finset.sum_attach F]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hfactor]
    have hindep_j : iIndepFun (fun (j : F) (ω : Ω) ↦
        Complex.exp (Complex.I * (θ j.1 : ℂ) * (D ω j.1 : ℂ) +
          (1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u))) P := by
      refine (hβ.iIndepFun.precomp Subtype.val_injective).comp
        (fun (j : F) (f : ℝ≥0 → ℝ) ↦
          Complex.exp (Complex.I * (θ j.1 : ℂ) * ((f v_t - f u : ℝ) : ℂ) +
            (1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u))) fun j ↦ ?_
      exact Complex.continuous_exp.measurable.comp
        (((Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply v_t).sub (measurable_pi_apply u))).const_mul _).add_const _)
    have hsm_j (j : F) : AEStronglyMeasurable (fun ω ↦
        Complex.exp (Complex.I * (θ j.1 : ℂ) * (D ω j.1 : ℂ) +
          (1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u))) P :=
      (Complex.continuous_exp.measurable.comp
        (((Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply j.1).comp hDm)).const_mul _).add_const _)).aestronglyMeasurable
    rw [hindep_j.integral_fun_prod_eq_prod_integral hsm_j]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hDj_m : Measurable (β j.1 v_t - β j.1 u) := (measurable_pi_apply j.1).comp hDm
    have hYeq : (fun ω ↦ Complex.exp (Complex.I * (θ j.1 : ℂ) * (D ω j.1 : ℂ) +
        (1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u))) =
        fun ω ↦ Complex.exp ((1 / 2 : ℂ) * ((θ j.1 : ℂ) ^ 2) * ((v_t : ℝ) - u)) *
          Complex.exp ((θ j.1 : ℂ) * (D ω j.1 : ℂ) * Complex.I) := by
      ext ω; rw [← Complex.exp_add]; congr 1; ring
    rw [hYeq, integral_const_mul]
    have hcf : ∫ ω, Complex.exp ((θ j.1 : ℂ) * (D ω j.1 : ℂ) * Complex.I) ∂P =
        charFun (gaussianReal 0 (v_t - u)) (θ j.1) := by
      have hlaw := (hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal j.1).hasLaw_sub_of_le huv
      have hcont_exp :
          Continuous (fun x : ℝ ↦ Complex.exp ((θ j.1 : ℂ) * (x : ℂ) * Complex.I)) := by
        fun_prop
      rw [← hlaw.map_eq, charFun_apply_real,
        integral_map hDj_m.aemeasurable hcont_exp.aestronglyMeasurable]
      rfl
    rw [hcf, charFun_gaussianReal, ← Complex.exp_add]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_sub huv,
      Complex.ofReal_sub]
    convert Complex.exp_zero
    ring
  have hdiff (k : κ) (ω : Ω) : W k v_t ω - W k u ω = D ω k := by
    dsimp only [W, D]
    rw [min_eq_right (hTu.trans huv), min_eq_right hTu]
    ring
  have hprod (ω : Ω) : E T ω • multiLevyExp F θ W v_t ω = X ω * Y ω := by
    dsimp only [X, Y, Y_fn, Function.comp_apply]
    rw [Complex.real_smul, mul_assoc]
    congr 1
    simp only [multiLevyExp, ← Complex.exp_add]
    congr 1
    have hsum_eq : ∑ j ∈ F, (θ j : ℂ) * (W j v_t ω : ℂ) =
        (∑ j ∈ F, (θ j : ℂ) * (W j u ω : ℂ)) + ∑ j ∈ F, (θ j : ℂ) * (D ω j : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := hdiff j ω
      have hsub : W j v_t ω = W j u ω + D ω j := by linarith
      rw [hsub]; push_cast; ring
    rw [hsum_eq]; ring
  have hindep : IndepFun (B.indicator X) Y P := by
    have hind := hβ.isCylindricalPreBrownian.indep_pi_sub huv
    have hBX_ind : IndepFun D (B.indicator X) P :=
      indep_of_indep_of_le_right hind hBX_sm.measurable.comap_le
    exact hBX_ind.symm.comp measurable_id hY_fn_meas
  have hLHS : ∫ ω in B, multiLevyExp F θ W v_t ω ∂Q = ∫ ω, B.indicator X ω * Y ω ∂P := by
    rw [setIntegral_withDensity_ofReal_eq' (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB), ← integral_indicator (ℱ.le u B hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]; exact hprod ω
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  have hRHS : ∫ ω in B, multiLevyExp F θ W u ω ∂Q = ∫ ω, B.indicator X ω ∂P := by
    rw [setIntegral_withDensity_ofReal_eq' (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB), ← integral_indicator (ℱ.le u B hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Complex.real_smul]
    · simp only [Set.indicator_of_notMem hω]
  rw [hLHS, hRHS, hindep.integral_fun_mul_eq_mul_integral
    ((hBX_sm.mono (ℱ.le u)).aestronglyMeasurable) hY_meas.aestronglyMeasurable, hintY, mul_one]

private lemma martingale_multiLevyExp_girsanov
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω)
    (F : Finset κ) (θ : κ → ℝ) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    Martingale (multiLevyExp F θ W) ℱ Q := by
  intro W E Q
  have hQ_prob : IsProbabilityMeasure Q :=
    (klDiv_cylindricalStochasticExp_le hβ e T hR hv_bd hMv hMv_stop).1
  have hW_sm (k : κ) := stronglyAdapted_girsanovDrift_coord hβ e T hMv.isStronglyProgressiveOn k
  have hL_sm : StronglyAdapted ℱ (multiLevyExp F θ W) :=
    stronglyAdapted_multiLevyExp hW_sm F θ
  have hL_int (r : ℝ≥0) : Integrable (multiLevyExp F θ W r) Q :=
    Integrable.of_bound ((hL_sm r).mono (ℱ.le r)).aestronglyMeasurable
      (Real.exp ((∑ j ∈ F, θ j ^ 2) * (r : ℝ) / 2))
      (Eventually.of_forall fun ω ↦ (norm_multiLevyExp F θ W r ω).le)
  refine ⟨hL_sm, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hL_int t)
    (fun _ _ _ ↦ (hL_int s).integrableOn) (fun B hB _ ↦ ?_)
    (hL_sm s).aestronglyMeasurable).symm
  rcases le_total t T with htT | hTt
  · exact (setIntegral_multiLevyExp_on_Icc hβ e T hR hv_bd hMv hMv_stop F θ hst htT hB).symm
  · rcases le_total T s with hTs | hsT
    · exact (setIntegral_multiLevyExp_ge hβ e T hR hv_bd hMv hMv_stop F θ hTs hst hB).symm
    · have hBT : MeasurableSet[ℱ T] B := ℱ.mono hsT B hB
      have h1 := setIntegral_multiLevyExp_ge hβ e T hR hv_bd hMv hMv_stop F θ le_rfl hTt hBT
      have h2 := setIntegral_multiLevyExp_on_Icc hβ e T hR hv_bd hMv hMv_stop F θ hsT le_rfl hB
      exact (h1.trans h2).symm

private lemma map_restrict_finset_sub_eq_gaussianPi
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k, Adapted ℱ (W k))
    (hmart : ∀ (F : Finset κ) (θ : κ → ℝ), Martingale (multiLevyExp F θ W) ℱ Q)
    (F : Finset κ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (Q.restrict A).map (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) =
      (Q A) • Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s)) := by
  classical
  let eF : EuclideanSpace ℝ F ≃L[ℝ] (F → ℝ) := EuclideanSpace.equiv F ℝ
  let D : Ω → F → ℝ := fun ω j ↦ W j.1 t ω - W j.1 s ω
  have hDm : Measurable D := Measurable.of_eval fun j ↦
    ((hW_ad j.1 t).mono (ℱ.le t) le_rfl).sub ((hW_ad j.1 s).mono (ℱ.le s) le_rfl)
  let φ : Ω → EuclideanSpace ℝ F := eF.symm ∘ D
  have hφ_m : Measurable φ := eF.symm.continuous.measurable.comp hDm
  let μ_gauss : Measure (EuclideanSpace ℝ F) :=
    (Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s))).map eF.symm
  have hmap_eucl : (Q.restrict A).map φ = (Q A) • μ_gauss := by
    have : IsFiniteMeasure ((Q.restrict A).map φ) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((Q A) • μ_gauss) := ⟨by
      simp [μ_gauss, Measure.map_apply eF.symm.continuous.measurable MeasurableSet.univ]⟩
    refine Measure.ext_of_charFun ?_
    funext ξ
    rw [charFun_apply, charFun_apply]
    have hcont_c : Continuous (fun x : EuclideanSpace ℝ F ↦
        Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) := by fun_prop
    rw [integral_map hφ_m.aemeasurable hcont_c.aestronglyMeasurable, integral_smul_measure,
      integral_map eF.symm.continuous.measurable.aemeasurable hcont_c.aestronglyMeasurable]
    let θ : κ → ℝ := fun k ↦ if hk : k ∈ F then ξ.ofLp ⟨k, hk⟩ else 0
    have hinner_eq (x : F → ℝ) :
        (((inner ℝ (eF.symm x) ξ : ℝ) : ℂ) * Complex.I) =
          Complex.I * ∑ j : F, (ξ.ofLp j : ℂ) * (x j : ℂ) := by
      rw [mul_comm, PiLp.inner_apply, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
      rfl
    have hRHS_int : ∫ x : F → ℝ, Complex.exp (((inner ℝ (eF.symm x) ξ : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s)) =
        Complex.exp (-(1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * ((t : ℝ) - s)) := by
      have hprod_fn : (fun x : F → ℝ ↦
          Complex.exp (((inner ℝ (eF.symm x) ξ : ℝ) : ℂ) * Complex.I)) =
          fun x : F → ℝ ↦ ∏ j : F, Complex.exp ((ξ.ofLp j : ℂ) * (x j : ℂ) * Complex.I) := by
        ext x
        rw [hinner_eq x, ← Complex.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hprod_fn, integral_fintype_prod_eq_prod
        (f := fun (j : F) (x : ℝ) ↦ Complex.exp ((ξ.ofLp j : ℂ) * (x : ℂ) * Complex.I))]
      have h1 (j : F) : ∫ x : ℝ, Complex.exp ((ξ.ofLp j : ℂ) * (x : ℂ) * Complex.I)
          ∂gaussianReal 0 (t - s) =
          Complex.exp (-(1 / 2 : ℂ) * ((ξ.ofLp j : ℂ) ^ 2) * ((t : ℝ) - s)) := by
        have hcf := charFun_gaussianReal (μ := 0) (v := t - s) (ξ.ofLp j)
        rw [charFun_apply_real] at hcf
        rw [hcf]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
          Complex.ofReal_sub]
        congr 1; ring
      simp_rw [h1]
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_attach F (fun k ↦ (θ k : ℂ) ^ 2)]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ by simp [θ, j.2]
    rw [hRHS_int]
    let f : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * (∑ j ∈ F, (θ j : ℂ) * (W j s ω : ℂ)) -
      (1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * (t : ℝ))
    have hfm : StronglyMeasurable[ℱ s] f := by
      have hsum : StronglyMeasurable[ℱ s] (fun ω ↦ ∑ j ∈ F, (θ j : ℂ) * (W j s ω : ℂ)) :=
        Finset.stronglyMeasurable_fun_sum F fun j _ ↦
          stronglyMeasurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (hW_ad j s)).stronglyMeasurable
      exact (Complex.continuous_exp.measurable.comp
        ((hsum.measurable.const_mul (-Complex.I)).sub_const _)).stronglyMeasurable
    have hfb : ∀ᵐ ω ∂Q, ‖f ω‖ ≤ Real.exp (-((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2)) :=
      Eventually.of_forall fun ω ↦ by
        dsimp only [f]
        have heq : -Complex.I * (∑ j ∈ F, (θ j : ℂ) * (W j s ω : ℂ)) -
            (1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * (t : ℝ) =
            Complex.I * ((-(∑ j ∈ F, θ j * W j s ω) : ℝ) : ℂ) +
              ((-((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq, Complex.norm_exp]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, le_refl]
    have hfg_eq : (fun ω ↦ Complex.exp (((inner ℝ (φ ω) ξ : ℝ) : ℂ) * Complex.I)) =
        fun ω ↦ f ω * multiLevyExp F θ W t ω := by
      ext ω
      dsimp only [φ, Function.comp_apply, f, multiLevyExp]
      rw [hinner_eq (D ω), ← Complex.exp_add]
      congr 1
      have hD_sum : ∑ j : F, (ξ.ofLp j : ℂ) * (D ω j : ℂ) =
          (∑ j ∈ F, (θ j : ℂ) * (W j t ω : ℂ)) - ∑ j ∈ F, (θ j : ℂ) * (W j s ω : ℂ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_attach F]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [D, θ, j.2, ↓reduceDIte]; push_cast; ring
      rw [hD_sum]; ring
    have hmt_int : Integrable (multiLevyExp F θ W t) Q :=
      Integrable.of_bound (((hmart F θ).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
        (Real.exp ((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2))
        (Eventually.of_forall fun ω ↦ (norm_multiLevyExp F θ W t ω).le)
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hfm hmt_int (Real.exp (-((∑ j ∈ F, θ j ^ 2) * (t : ℝ) / 2))) hfb
    have hcond : Q[fun ω ↦ Complex.exp (((inner ℝ (φ ω) ξ : ℝ) : ℂ) * Complex.I) | ℱ s] =ᵐ[Q]
        fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * (∑ j ∈ F, ((θ j : ℂ) ^ 2)) * ((t : ℝ) - s)) := by
      rw [hfg_eq]
      filter_upwards [hpull, (hmart F θ).condExp_ae_eq hst] with ω h1 h2
      dsimp only [ContinuousLinearMap.mul_apply'] at h1
      rw [h1, h2]
      dsimp only [f, multiLevyExp]
      rw [← Complex.exp_add]
      congr 1; ring
    have hint_char : Integrable
        (fun ω ↦ Complex.exp (((inner ℝ (φ ω) ξ : ℝ) : ℂ) * Complex.I)) Q :=
      Integrable.of_bound (hcont_c.measurable.comp hφ_m).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [← setIntegral_condExp (ℱ.le s) hint_char hA,
      setIntegral_congr_ae (ℱ.le s A hA) (hcond.mono fun _ hω _ ↦ hω), setIntegral_const]
    simp only [Measure.real]
  have hcomp := congrArg (Measure.map eF) hmap_eucl
  have hsmul_map : Measure.map eF (Q A • μ_gauss) = Q A • Measure.map eF μ_gauss := by
    rw [Measure.map_smul]
    exact eF.continuous.measurable.aemeasurable
  rw [Measure.map_map eF.continuous.measurable hφ_m, hsmul_map,
    Measure.map_map eF.continuous.measurable eF.symm.continuous.measurable] at hcomp
  have heid :
      (eF : EuclideanSpace ℝ F → (F → ℝ)) ∘ (eF.symm : (F → ℝ) → EuclideanSpace ℝ F) = id :=
    funext fun x ↦ eF.apply_symm_apply x
  have hcomp_D : (eF : EuclideanSpace ℝ F → (F → ℝ)) ∘ φ = D := by
    ext ω j; exact congrFun (eF.apply_symm_apply (D ω)) j
  rw [hcomp_D, heid, Measure.map_id] at hcomp
  exact hcomp

private lemma indep_pi_sub_of_restrict_finset_eq
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k, Adapted ℱ (W k))
    (hkey : ∀ (F : Finset κ) {s t : ℝ≥0} (_ : s ≤ t) {A : Set Ω} (_ : MeasurableSet[ℱ s] A),
      (Q.restrict A).map (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) =
        (Q A) • Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s)))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun ω (k : κ) ↦ W k t ω - W k s ω) inferInstance) (ℱ s) Q := by
  classical
  let D : Ω → κ → ℝ := fun ω k ↦ W k t ω - W k s ω
  have hDm : Measurable D := Measurable.of_eval fun k ↦
    ((hW_ad k t).mono (ℱ.le t) le_rfl).sub ((hW_ad k s).mono (ℱ.le s) le_rfl)
  let 𝒞 : Set (Set Ω) :=
    {E | ∃ (F : Finset κ) (B : κ → Set ℝ), (∀ k ∈ F, MeasurableSet (B k)) ∧
      E = D ⁻¹' (Set.pi (F : Set κ) B)}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro _ ⟨F₁, B₁, hB₁, rfl⟩ _ ⟨F₂, B₂, hB₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, fun k ↦ (if k ∈ F₁ then B₁ k else Set.univ) ∩
        (if k ∈ F₂ then B₂ k else Set.univ), fun k _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with hk
        · exact hB₁ k hk
        · exact MeasurableSet.univ
      · split_ifs with hk
        · exact hB₂ k hk
        · exact MeasurableSet.univ
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ k (hk | hk)
        · refine ⟨by simp [hk, h1 k hk], ?_⟩
          split_ifs with hk2
          · exact h2 k hk2
          · trivial
        · refine ⟨?_, by simp [hk, h2 k hk]⟩
          split_ifs with hk1
          · exact h1 k hk1
          · trivial
      · intro h
        exact ⟨fun k hk ↦ by simpa [hk] using (h k (Or.inl hk)).1,
          fun k hk ↦ by simpa [hk] using (h k (Or.inr hk)).2⟩
  have h𝒞_gen : MeasurableSpace.comap D inferInstance = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      intro E hE
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      refine MeasurableSpace.measurableSet_generateFrom ⟨{k}, fun _ ↦ B, fun _ _ ↦ hB, ?_⟩
      ext ω; simp [D]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨F, B, hB, rfl⟩
      exact ⟨Set.pi (F : Set κ) B, MeasurableSet.pi F.countable_toSet hB, rfl⟩
  have hℱ_pi : IsPiSystem {A : Set Ω | MeasurableSet[ℱ s] A} :=
    fun _ h1 _ h2 _ ↦ h1.inter h2
  have hℱ_gen : ℱ s = MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[ℱ s] A} :=
    (@MeasurableSpace.generateFrom_measurableSet Ω (ℱ s)).symm
  refine IndepSets.indep hDm.comap_le (ℱ.le s) h𝒞_pi hℱ_pi h𝒞_gen hℱ_gen ?_
  rw [IndepSets_iff]
  rintro _ A ⟨F, B, hB, rfl⟩ hA
  have hDF_m : Measurable (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) :=
    Measurable.of_eval fun j ↦
      ((hW_ad j.1 t).mono (ℱ.le t) le_rfl).sub ((hW_ad j.1 s).mono (ℱ.le s) le_rfl)
  let S_F : Set (F → ℝ) := Set.univ.pi (fun j : F ↦ B j.1)
  have hS_m : MeasurableSet S_F := MeasurableSet.univ_pi fun j ↦ hB j.1 j.2
  have hpre : D ⁻¹' (Set.pi (F : Set κ) B) =
      (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) ⁻¹' S_F := by
    ext ω; simp [D, S_F]
  rw [hpre]
  have h1 := congrArg (fun μ : Measure (F → ℝ) ↦ μ S_F) (hkey F hst hA)
  have h2 := congrArg (fun μ : Measure (F → ℝ) ↦ μ S_F) (hkey F hst MeasurableSet.univ)
  simp only [Measure.map_apply hDF_m hS_m, Measure.restrict_apply (hS_m.preimage hDF_m),
    Measure.restrict_univ, measure_univ, one_smul, smul_apply, smul_eq_mul] at h1 h2
  rw [h1, ← h2, mul_comm]

private lemma map_grid_increments_eq_pi
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k, Adapted ℱ (W k))
    (hkey : ∀ (F : Finset κ) {s t : ℝ≥0} (_ : s ≤ t) {A : Set Ω} (_ : MeasurableSet[ℱ s] A),
      (Q.restrict A).map (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) =
        (Q A) • Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s)))
    (F : Finset κ) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t →
      Q.map (fun ω (j : F) (i : Fin m) ↦
          W j.1 (t i.succ) ω - W j.1 (t i.castSucc) ω) =
        Measure.pi (fun _ : F ↦
          Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc))) := by
  intro m
  induction m with
  | zero =>
    intro t _
    have hmeas : Measurable (fun ω (j : F) (i : Fin 0) ↦
        W j.1 (t i.succ) ω - W j.1 (t i.castSucc) ω) :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun i ↦ Fin.elim0 i
    apply Measure.ext
    intro S hS
    have huniq : Unique (F → Fin 0 → ℝ) := inferInstance
    rcases eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    · have hSu : S = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        rwa [Subsingleton.elim y x]
      rw [hSu, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
  | succ m ih =>
    intro t ht
    let t_prev : Fin (m + 1) → ℝ≥0 := fun i ↦ t i.castSucc
    have ht_prev : Monotone t_prev := fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hih := ih t_prev ht_prev
    let X_prev : Ω → (F → Fin m → ℝ) := fun ω j i ↦
      W j.1 (t_prev i.succ) ω - W j.1 (t_prev i.castSucc) ω
    let X_last : Ω → (F → ℝ) := fun ω j ↦
      W j.1 (t (Fin.last (m + 1))) ω - W j.1 (t (Fin.last m).castSucc) ω
    have hXp_m : Measurable[ℱ (t (Fin.last m).castSucc)] X_prev := by
      refine (@measurable_pi_iff _ _ _ (ℱ (t (Fin.last m).castSucc)) _ _).mpr fun j ↦
        (@measurable_pi_iff _ _ _ (ℱ (t (Fin.last m).castSucc)) _ _).mpr fun i ↦ ?_
      have h1 : t_prev i.succ ≤ t (Fin.last m).castSucc :=
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
      have h2 : t_prev i.castSucc ≤ t (Fin.last m).castSucc :=
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))
      exact ((hW_ad j.1 _).mono (ℱ.mono h1) le_rfl).sub
        ((hW_ad j.1 _).mono (ℱ.mono h2) le_rfl)
    have hXl_m : Measurable X_last := Measurable.of_eval fun j ↦
      ((hW_ad j.1 _).mono (ℱ.le _) le_rfl).sub ((hW_ad j.1 _).mono (ℱ.le _) le_rfl)
    have hstep_le : t (Fin.last m).castSucc ≤ t (Fin.last (m + 1)) :=
      ht (Fin.le_last _)
    have hpair : Q.map (fun ω ↦ (X_prev ω, X_last ω)) =
        (Measure.pi (fun _ : F ↦ Measure.pi (fun i : Fin m ↦
          gaussianReal 0 (t_prev i.succ - t_prev i.castSucc)))).prod
        (Measure.pi (fun _ : F ↦
          gaussianReal 0 (t (Fin.last (m + 1)) - t (Fin.last m).castSucc))) := by
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      have hpreA : MeasurableSet[ℱ (t (Fin.last m).castSucc)] (X_prev ⁻¹' A) :=
        hA.preimage hXp_m
      have h1 := congrArg (fun μ : Measure (F → ℝ) ↦ μ B) (hkey F hstep_le hpreA)
      rw [Measure.map_apply hXl_m hB, Measure.restrict_apply (hB.preimage hXl_m), smul_apply,
        smul_eq_mul] at h1
      rw [Measure.map_apply ((hXp_m.mono (ℱ.le _) le_rfl).prodMk hXl_m) (hA.prod hB)]
      have hpre_eq : (fun ω ↦ (X_prev ω, X_last ω)) ⁻¹' (A ×ˢ B) =
          X_last ⁻¹' B ∩ X_prev ⁻¹' A := by
        ext ω; simp [and_comm]
      rw [hpre_eq, h1, ← Measure.map_apply (hXp_m.mono (ℱ.le _) le_rfl) hA, hih]
    let snocEquiv : ((F → Fin m → ℝ) × (F → ℝ)) → (F → Fin (m + 1) → ℝ) :=
      fun p j ↦ Fin.snoc (α := fun _ ↦ ℝ) (p.1 j) (p.2 j)
    have hsnoc_m : Measurable snocEquiv := by
      refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · change Measurable (fun p : (F → Fin m → ℝ) × (F → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (p.1 j) (p.2 j) (Fin.last m))
        simp_rw [Fin.snoc_last]
        exact (measurable_pi_apply j).comp measurable_snd
      · change Measurable (fun p : (F → Fin m → ℝ) × (F → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (p.1 j) (p.2 j) k.castSucc)
        simp_rw [Fin.snoc_castSucc]
        exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
    have hcomp_lhs : snocEquiv ∘ (fun ω ↦ (X_prev ω, X_last ω)) =
        fun ω (j : F) (i : Fin (m + 1)) ↦ W j.1 (t i.succ) ω - W j.1 (t i.castSucc) ω := by
      ext ω j i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [snocEquiv, X_last]
      · simp [snocEquiv, X_prev, t_prev]
    have hmap_snoc := congrArg (Measure.map snocEquiv) hpair
    rw [Measure.map_map hsnoc_m ((hXp_m.mono (ℱ.le _) le_rfl).prodMk hXl_m),
      hcomp_lhs] at hmap_snoc
    rw [hmap_snoc]
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply hsnoc_m (MeasurableSet.univ_pi hS)]
    have hsnoc_meas : Measurable (fun q : (Fin m → ℝ) × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) := by
      refine Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · change Measurable (fun q : (Fin m → ℝ) × ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2 (Fin.last m))
        simp_rw [Fin.snoc_last]
        exact measurable_snd
      · change Measurable (fun q : (Fin m → ℝ) × ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2 k.castSucc)
        simp_rw [Fin.snoc_castSucc]
        exact (measurable_pi_apply k).comp measurable_fst
    have hprod_eval : ∀ (μ₁ : F → Measure (Fin m → ℝ)) (μ₂ : F → Measure ℝ)
        [∀ j, IsProbabilityMeasure (μ₁ j)] [∀ j, IsProbabilityMeasure (μ₂ j)],
        ((Measure.pi μ₁).prod (Measure.pi μ₂)) (snocEquiv ⁻¹' Set.univ.pi S) =
          ∏ j : F, ((μ₁ j).prod (μ₂ j))
            ((fun q : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) ⁻¹' S j) := by
      intro μ₁ μ₂ _ _
      let eP := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) ℝ F).symm
      have hmp : ((Measure.pi μ₁).prod (Measure.pi μ₂)).map eP =
          Measure.pi (fun j : F ↦ (μ₁ j).prod (μ₂ j)) :=
        (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) ℝ F μ₁ μ₂).symm.map_eq
      have hset_eq : snocEquiv ⁻¹' Set.univ.pi S =
          eP ⁻¹' Set.univ.pi (fun j : F ↦
            (fun q : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) ⁻¹' S j) := by
        ext p; rfl
      have hTj (j : F) : MeasurableSet
          ((fun q : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) ⁻¹' S j) :=
        (hS j).preimage hsnoc_meas
      rw [hset_eq, ← Measure.map_apply eP.measurable (MeasurableSet.univ_pi hTj),
        hmp, Measure.pi_pi]
    rw [hprod_eval]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply hsnoc_meas (hS j)]
    congr 1
    refine (Measure.pi_eq fun U hU ↦ ?_).symm
    rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi hU)]
    have hpreU : (fun q : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) ⁻¹' Set.univ.pi U =
        (Set.univ.pi (fun i : Fin m ↦ U i.castSucc)) ×ˢ (U (Fin.last m)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩
      · rintro ⟨ha, hb⟩ i
        refine Fin.lastCases (by simpa using hb) (fun k ↦ by simpa using ha k) i
    rw [hpreU, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
    rfl

private lemma iIndepFun_paths_of_restrict_finset_eq
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k, Adapted ℱ (W k))
    (hW0 : ∀ k, W k 0 =ᵐ[Q] 0)
    (hkey : ∀ (F : Finset κ) {s t : ℝ≥0} (_ : s ≤ t) {A : Set Ω} (_ : MeasurableSet[ℱ s] A),
      (Q.restrict A).map (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) =
        (Q A) • Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s))) :
    iIndepFun (fun k ω t ↦ W k t ω) Q := by
  classical
  let πk : κ → Set (Set Ω) := fun k ↦
    {E | ∃ (I : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ), (∀ t ∈ I, MeasurableSet (B t)) ∧
      E = (fun ω t ↦ W k t ω) ⁻¹' (Set.pi (I : Set ℝ≥0) B)}
  have hpi : ∀ k, IsPiSystem (πk k) := fun k ↦ by
    rintro _ ⟨I₁, B₁, hB₁, rfl⟩ _ ⟨I₂, B₂, hB₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun t ↦ (if t ∈ I₁ then B₁ t else Set.univ) ∩
        (if t ∈ I₂ then B₂ t else Set.univ), fun t _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with ht
        · exact hB₁ t ht
        · exact MeasurableSet.univ
      · split_ifs with ht
        · exact hB₂ t ht
        · exact MeasurableSet.univ
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ t (ht | ht)
        · refine ⟨by simp [ht, h1 t ht], ?_⟩
          split_ifs with ht2
          · exact h2 t ht2
          · trivial
        · refine ⟨?_, by simp [ht, h2 t ht]⟩
          split_ifs with ht1
          · exact h1 t ht1
          · trivial
      · intro h
        exact ⟨fun t ht ↦ by simpa [ht] using (h t (Or.inl ht)).1,
          fun t ht ↦ by simpa [ht] using (h t (Or.inr ht)).2⟩
  have hgen : ∀ k, MeasurableSpace.comap (fun ω t ↦ W k t ω) inferInstance =
      MeasurableSpace.generateFrom (πk k) := fun k ↦ by
    apply le_antisymm
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_comp]
      intro E hE
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ ↦ B, fun _ _ ↦ hB, ?_⟩
      ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, B, hB, rfl⟩
      exact ⟨Set.pi (I : Set ℝ≥0) B, MeasurableSet.pi I.countable_toSet hB, rfl⟩
  have hle : ∀ k, MeasurableSpace.comap (fun ω t ↦ W k t ω) inferInstance ≤ mΩ := fun k ↦
    (Measurable.of_eval fun t ↦ (hW_ad k t).mono (ℱ.le t) le_rfl).comap_le
  refine iIndepSets.iIndep hle πk hpi hgen ?_
  rw [iIndepSets_iff]
  intro F E hE
  choose I B hBm hE_eq using fun (j : F) ↦ hE j.1 j.2
  let allT : Finset ℝ≥0 := insert 0 (Finset.univ.biUnion I)
  have h0_mem : (0 : ℝ≥0) ∈ allT := Finset.mem_insert_self 0 _
  let m : ℕ := allT.card - 1
  have hcard : allT.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0_mem⟩)).symm
  let eT : Fin (m + 1) ≃o allT :=
    (allT.orderIsoOfFin hcard)
  let t : Fin (m + 1) → ℝ≥0 := fun i ↦ (eT i).1
  have ht_mono : Monotone t := fun a b hab ↦ eT.monotone hab
  have ht0 : t 0 = 0 := by
    have hle0 : t 0 ≤ 0 := by
      let i0 : Fin (m + 1) := eT.symm ⟨0, h0_mem⟩
      have h1 : t 0 ≤ t i0 := ht_mono (Fin.zero_le i0)
      simpa [t, i0] using h1
    exact le_antisymm hle0 zero_le
  let recon : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun d i ↦
    ∑ l : Fin m, if l.castSucc < i then d l else 0
  have hrecon_m : Measurable recon := Measurable.of_eval fun i ↦
    Finset.measurable_sum Finset.univ fun l _ ↦ by
      split_ifs
      · exact measurable_pi_apply l
      · exact measurable_const
  have hrecon_eq : ∀ (k : κ), ∀ᵐ ω ∂Q,
      (fun i : Fin (m + 1) ↦ W k (t i) ω) =
        recon (fun l : Fin m ↦ W k (t l.succ) ω - W k (t l.castSucc) ω) := fun k ↦ by
    filter_upwards [hW0 k] with ω h0
    ext i
    dsimp only [recon]
    induction i using Fin.induction with
    | zero =>
      simp only [ht0, h0]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [not_lt.mpr (Fin.zero_le _), ↓reduceIte]
    | succ r ihr =>
      have hsplit : (∑ l : Fin m, if l.castSucc < r.succ then
            W k (t l.succ) ω - W k (t l.castSucc) ω else 0) =
          (∑ l : Fin m, if l.castSucc < r.castSucc then
            W k (t l.succ) ω - W k (t l.castSucc) ω else 0) +
            (W k (t r.succ) ω - W k (t r.castSucc) ω) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ (fun l : Fin m ↦ if l.castSucc < r.castSucc then
            W k (t l.succ) ω - W k (t l.castSucc) ω else 0) (Finset.mem_univ r)]
        simp only [Fin.castSucc_lt_succ_iff, le_refl, ↓reduceIte, lt_self_iff_false, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hne : l ≠ r := (Finset.mem_erase.mp hl).1
        have hiff : l ≤ r ↔ l.castSucc < r.castSucc := by
          rw [Fin.castSucc_lt_castSucc_iff, lt_iff_le_and_ne]
          exact ⟨fun h ↦ ⟨h, hne⟩, fun h ↦ h.1⟩
        rw [if_congr hiff rfl rfl]
      rw [hsplit, ← ihr]; ring
  let S_F : F → Set (Fin (m + 1) → ℝ) := fun j ↦
    {x | ∀ i : Fin (m + 1), t i ∈ I j → x i ∈ B j (t i)}
  have hS_m (j : F) : MeasurableSet (S_F j) := by
    have heq : S_F j = ⋂ i : Fin (m + 1), if t i ∈ I j then
        (fun x : Fin (m + 1) → ℝ ↦ x i) ⁻¹' B j (t i) else Set.univ := by
      ext x; simp [S_F]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs with hi
    · exact (hBm j (t i) hi).preimage (measurable_pi_apply i)
    · exact MeasurableSet.univ
  have hE_ae (j : F) : E j.1 =ᵐ[Q]
      (fun ω ↦ recon (fun l : Fin m ↦
        W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω)) ⁻¹' S_F j := by
    filter_upwards [hrecon_eq j.1] with ω hω
    change (ω ∈ E j.1) ↔
      (recon (fun l ↦ W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω) ∈ S_F j)
    rw [← hω, hE_eq j]
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, S_F, Set.mem_ofPred_eq]
    constructor
    · intro h i hi; exact h (t i) hi
    · intro h u hu
      have hu_all : u ∈ allT := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩)
      let i := eT.symm ⟨u, hu_all⟩
      have hti : t i = u := by simp [t, i]
      rw [← hti]; exact h i (hti.symm ▸ hu)
  have hinc_law := map_grid_increments_eq_pi hW_ad hkey F m t ht_mono
  have hinc_m : Measurable (fun ω (j : F) (l : Fin m) ↦
      W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
      ((hW_ad j.1 _).mono (ℱ.le _) le_rfl).sub ((hW_ad j.1 _).mono (ℱ.le _) le_rfl)
  let U : F → Set (Fin m → ℝ) := fun j ↦ recon ⁻¹' S_F j
  have hUm (j : F) : MeasurableSet (U j) := (hS_m j).preimage hrecon_m
  have hinter_ae : (⋂ k ∈ F, E k) =ᵐ[Q]
      (fun ω (j : F) (l : Fin m) ↦ W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω) ⁻¹'
        Set.univ.pi U := by
    have hall : ∀ᵐ ω ∂Q, ∀ j : F, (ω ∈ E j.1) ↔ (ω ∈ (fun ω ↦
        recon (fun l : Fin m ↦
          W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω)) ⁻¹' S_F j) :=
      ae_all_iff.mpr hE_ae
    filter_upwards [hall] with ω hω
    change (ω ∈ ⋂ k ∈ F, E k) ↔ (ω ∈ _ ⁻¹' Set.univ.pi U)
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi, U]
    constructor
    · intro h j; exact (hω j).mp (h j.1 j.2)
    · intro h k hk; exact (hω ⟨k, hk⟩).mpr (h ⟨k, hk⟩)
  rw [measure_congr hinter_ae, ← Measure.map_apply hinc_m (MeasurableSet.univ_pi hUm),
    hinc_law, Measure.pi_pi, ← Finset.prod_attach F (fun k ↦ Q (E k))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 := measure_congr (hE_ae j)
  have hj_law := map_grid_increments_eq_pi hW_ad hkey {j.1} m t ht_mono
  have hj_m : Measurable (fun ω (l : Fin m) ↦ W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω) :=
    Measurable.of_eval fun l ↦
      ((hW_ad j.1 _).mono (ℱ.le _) le_rfl).sub ((hW_ad j.1 _).mono (ℱ.le _) le_rfl)
  have hproj := congrArg (Measure.map (fun f : ({j.1} : Finset κ) → Fin m → ℝ ↦
      f ⟨j.1, Finset.mem_singleton_self j.1⟩)) hj_law
  have hproj_lhs : (Q.map (fun ω (j' : ({j.1} : Finset κ)) (l : Fin m) ↦
      W j'.1 (t l.succ) ω - W j'.1 (t l.castSucc) ω)).map
        (fun f ↦ f ⟨j.1, Finset.mem_singleton_self j.1⟩) =
      Q.map (fun ω (l : Fin m) ↦ W j.1 (t l.succ) ω - W j.1 (t l.castSucc) ω) := by
    have hj'_m : Measurable (fun ω (j' : ({j.1} : Finset κ)) (l : Fin m) ↦
        W j'.1 (t l.succ) ω - W j'.1 (t l.castSucc) ω) :=
      Measurable.of_eval fun j' ↦ Measurable.of_eval fun l ↦
        ((hW_ad j'.1 _).mono (ℱ.le _) le_rfl).sub ((hW_ad j'.1 _).mono (ℱ.le _) le_rfl)
    rw [Measure.map_map (measurable_pi_apply _) hj'_m]
    rfl
  have hproj_rhs : (Measure.pi (fun _ : ({j.1} : Finset κ) ↦
      Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)))).map
        (fun f ↦ f ⟨j.1, Finset.mem_singleton_self j.1⟩) =
      Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)) := by
    exact (measurePreserving_eval (fun _ : ({j.1} : Finset κ) ↦
      Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)))
      ⟨j.1, Finset.mem_singleton_self j.1⟩).map_eq
  rw [hproj_lhs, hproj_rhs] at hproj
  rw [h1, ← hproj, Measure.map_apply hj_m (hUm j)]
  rfl

/-- **Full Cylindrical Girsanov Theorem for general bounded Hilbert–Schmidt integrands**:
under the tilted probability measure
`Q := P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))`,
the drift-shifted family
`W k t ω := β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume`
is a normal cylindrical Brownian motion relative to `(ℱ, Q)` with `Q ≪ P` and `P ≪ Q`. -/
theorem isNormalCylindricalBrownian_girsanovDrift_of_hsNorm_le
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    IsNormalCylindricalBrownian ℱ W Q ∧ Q ≪ P ∧ P ≪ Q := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro W E Q
  have hQ_prob : IsProbabilityMeasure Q :=
    (klDiv_cylindricalStochasticExp_le hβ e T hR hv_bd hMv hMv_stop).1
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hE_int : Integrable (E T) P :=
    (martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop).1 T
  have hET_pos : ∀ᵐ ω ∂P, 0 < E T ω :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_pos _ _ _ _ _
  have hPQ : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (E T ω)) (P.restrict s) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        hE_int.aestronglyMeasurable.aemeasurable.restrict
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hof] at hQs
    have hzero : ∀ᵐ ω ∂P.restrict s, False := by
      filter_upwards [hQs, ae_restrict_of_ae hET_pos] with ω h0 hpos
      exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
    rw [ae_iff] at hzero
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hzero
  have hW_mode (k : κ) :=
    isBrownianReal_girsanovDrift_mode_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop k
  have hW_ad : ∀ k, Adapted ℱ (W k) := fun k t ↦
    (stronglyAdapted_girsanovDrift_coord hβ e T hMv.isStronglyProgressiveOn k t).measurable
  have hW0 : ∀ k, W k 0 =ᵐ[Q] 0 := fun k ↦
    hQP.ae_eq ((hβ.isCylindricalPreBrownian.isPreBrownianReal k).eval_zero_ae_eq_zero.mono
      fun ω hω ↦ by simp [W, hω])
  have hmart : ∀ (F : Finset κ) (θ : κ → ℝ), Martingale (multiLevyExp F θ W) ℱ Q := fun F θ ↦
    martingale_multiLevyExp_girsanov hβ e T hR hv_bd hMv hMv_stop F θ
  have hkey : ∀ (F : Finset κ) {s t : ℝ≥0} (_ : s ≤ t) {A : Set Ω} (_ : MeasurableSet[ℱ s] A),
      (Q.restrict A).map (fun ω (j : F) ↦ W j.1 t ω - W j.1 s ω) =
        (Q A) • Measure.pi (fun _ : F ↦ gaussianReal 0 (t - s)) :=
    fun F {_ _} hst {_} hA ↦ map_restrict_finset_sub_eq_gaussianPi hW_ad hmart F hst hA
  have hcont : ∀ k ω, Continuous (W k · ω) := fun k ω ↦ by
    have hH_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ v s ω (e k)) :=
      hMv.isStronglyProgressiveOn.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous
    have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ v s.toNNReal ω (e k))
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      (hH_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by simp [hs])
    have hint_on : IntegrableOn (fun s : ℝ ↦ v s.toNNReal ω (e k)) (Set.Icc (0 : ℝ) T) volume :=
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono' hsm_s
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have hsq : ‖v s.toNNReal ω (e k)‖ ^ 2 ≤ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
            rw [← (hMv.isHilbertSchmidt hsT ω).tsum_norm_sq_apply e]
            exact ((hMv.isHilbertSchmidt hsT ω).summable_norm_sq_apply e).le_tsum k
              fun _ _ ↦ sq_nonneg _
          have h1 : ‖v s.toNNReal ω (e k)‖ ≤ (v s.toNNReal ω).hilbertSchmidtNorm := by
            nlinarith [norm_nonneg (v s.toNNReal ω (e k)),
              ContinuousLinearMap.hilbertSchmidtNorm_nonneg (v s.toNNReal ω)]
          exact h1.trans (hv_bd _ hsT ω))
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x, v s.toNNReal ω (e k))
        (Set.Icc (0 : ℝ) T) :=
      intervalIntegral.continuousOn_primitive_Icc hint_on
    have hprim_nn : Continuous (fun t : ℝ≥0 ↦
        ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume) := by
      have heq_int : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume) =
          fun t : ℝ≥0 ↦
            ∫ s in Set.Icc (0 : ℝ) ((min t T : ℝ≥0) : ℝ), v s.toNNReal ω (e k) :=
        funext fun t ↦ integral_Ioc_nnvolume_eq_Icc_volume' (fun s ↦ v s ω (e k))
      rw [heq_int]
      exact hprim.comp_continuous (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
        fun t ↦ ⟨(min t T).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right t T)⟩
    exact (hβ.continuous_path k ω).sub hprim_nn
  have hiIndep : iIndepFun (fun k ω t ↦ W k t ω) Q :=
    iIndepFun_paths_of_restrict_finset_eq hW_ad hW0 hkey
  have hpair : ∀ ⦃k l : κ⦄, k ≠ l → ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      IndepFun (W k t - W k s) (W l t - W l s) Q := fun k l hkl s t _ ↦
    (hiIndep.indepFun hkl).comp
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
  refine ⟨⟨hQ_prob, ⟨fun k ↦ (hW_mode k).2.2.2.1.toIsPreBrownianReal, hW_ad,
      fun s t hst ↦ indep_pi_sub_of_restrict_finset_eq hW_ad hkey hst, hpair⟩,
    hcont, hiIndep,
    fun N hN hQN ↦ hβ.measurableSet_zero_of_null hN (hPQ hQN),
    hβ.isRightContinuous⟩, hQP, hPQ⟩

end MultiModeGirsanov

end PaperLib.ProbabilityTheory

