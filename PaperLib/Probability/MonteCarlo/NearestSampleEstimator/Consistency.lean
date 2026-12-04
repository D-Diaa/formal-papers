module

public import PaperLib.Probability.MonteCarlo.NearestSampleEstimator.Weights
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi

/-!
# Almost-Sure Consistency of Continuous Stochastic Gradient (CSG) Estimators

Asymptotic consistency theory for nearest-sample Voronoi integration estimators
(Grieshammer–Pflug–Stingl–Uihlein 2023, Lemma 4.6 and Remark 4.2): measure-support inclusions and
boundedness under binary products, joint mutual independence and product laws for independent
random processes, bi-Lipschitz equivalence of definite seminorms on finite-dimensional normed
spaces, uniform almost-sure nearest-sample dispersion vanishing, and almost-sure convergence
$\|J(u_n) - \widehat{J}_{n+1}(u_n)\| \to 0$ on totally bounded domains, proper spaces, Lipschitz
integrands, norm-induced distances, and two-source product uncertainties, together with
non-vacuity and sharpness witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.support_prod_subset`, `PaperLib.ProbabilityTheory.support_prod_eq`,
  `PaperLib.ProbabilityTheory.isBounded_support_prod`,
  `PaperLib.ProbabilityTheory.totallyBounded_support_prod`:
  support inclusion/identity and preservation of boundedness and total boundedness under
  `Measure.prod`.
- `PaperLib.ProbabilityTheory.iIndepFun_prod_of_indepFun_of_measurable`,
  `PaperLib.ProbabilityTheory.iIndepFun_prod_of_indepFun`,
  `PaperLib.ProbabilityTheory.identDistrib_prod_of_indepFun`:
  joint mutual independence and product distribution for two independent stochastic processes.
- `PaperLib.ProbabilityTheory.seminorm_le_const_mul_norm`,
  `PaperLib.ProbabilityTheory.exists_lipschitzWith_seminorm_of_finiteDimensional`,
  `PaperLib.ProbabilityTheory.continuous_seminorm_of_finiteDimensional`,
  `PaperLib.ProbabilityTheory.seminorm_bilipschitz_of_eq_zero`:
  Lipschitz continuity and bi-Lipschitz equivalence of definite seminorms in finite dimensions.
- `PaperLib.ProbabilityTheory.ae_eventually_nearestSampleDist_lt`:
  uniform almost-sure nearest-sample dispersion vanishing over `μ.support`.
- `PaperLib.ProbabilityTheory.integrable_of_uniformContinuousOn_totallyBounded_support`,
  `PaperLib.ProbabilityTheory.integrable_of_uniformContinuousOn_support`,
  `PaperLib.ProbabilityTheory.ae_tendsto_norm_integral_sub_csgEstimator_zero`,
  `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_of_lipschitzOn`,
  `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_of_continuousOn`,
  `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_dist_of_continuousOn`,
  `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_seminorm_of_continuousOn`,
  `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_prod_seminorm_of_continuousOn`:
  almost-sure CSG integral consistency across pseudometric, Lipschitz, proper-space,
  finite-dimensional seminorm, and independent two-source product settings.
- `PaperLib.ProbabilityTheory.ae_tendsto_csgEstimator_twoAtom_infinitePi`,
  `PaperLib.ProbabilityTheory.ae_not_tendsto_csgEstimator_dependent_twoAtom`,
  `PaperLib.ProbabilityTheory.not_tendsto_csgEstimator_const_dirac`:
  infinite-product non-vacuity witness and sharpness counterexamples for independence and
  identical distribution.
-/

public section
noncomputable section

open Filter MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal Topology _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product Measure Supports and Boundedness -/

section SupportProd

private lemma totallyBounded_prod_set {Ξ X' : Type*} [PseudoMetricSpace Ξ]
    [PseudoMetricSpace X'] {s : Set Ξ} {t : Set X'}
    (hs : TotallyBounded s) (ht : TotallyBounded t) : TotallyBounded (s ×ˢ t) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA_fin, hA_cov⟩ := Metric.totallyBounded_iff.mp hs ε hε
  obtain ⟨B, hB_fin, hB_cov⟩ := Metric.totallyBounded_iff.mp ht ε hε
  refine ⟨A ×ˢ B, hA_fin.prod hB_fin, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
  obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp (hA_cov hx)
  obtain ⟨b, hbB, hyb⟩ := Set.mem_iUnion₂.mp (hB_cov hy)
  refine Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haA, hbB⟩, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hxa, hyb⟩

/-- The support of a product measure `μ₁.prod μ₂` is always contained in the Cartesian product
`μ₁.support ×ˢ μ₂.support`. -/
theorem support_prod_subset {Ξ X' : Type*} [TopologicalSpace Ξ] [TopologicalSpace X']
    [MeasurableSpace Ξ] [MeasurableSpace X'] (μ₁ : Measure Ξ) (μ₂ : Measure X') :
    (μ₁.prod μ₂).support ⊆ μ₁.support ×ˢ μ₂.support := by
  classical
  by_cases hS : SFinite μ₂
  · rintro ⟨x, y⟩ hxy
    refine ⟨?_, ?_⟩
    · by_contra hx
      obtain ⟨U, hU_nhds, hU0⟩ := Measure.notMem_support_iff_exists.mp hx
      have hUV : U ×ˢ (Set.univ : Set X') ∈ 𝓝 (x, y) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hU_nhds Filter.univ_mem
      have hpos : 0 < (μ₁.prod μ₂) (U ×ˢ (Set.univ : Set X')) :=
        (Measure.mem_support_iff_forall (μ := μ₁.prod μ₂) (x, y)).mp hxy _ hUV
      rw [Measure.prod_prod, hU0, zero_mul] at hpos
      exact lt_irrefl _ hpos
    · by_contra hy
      obtain ⟨V, hV_nhds, hV0⟩ := Measure.notMem_support_iff_exists.mp hy
      have hUV : (Set.univ : Set Ξ) ×ˢ V ∈ 𝓝 (x, y) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem hV_nhds
      have hpos : 0 < (μ₁.prod μ₂) ((Set.univ : Set Ξ) ×ˢ V) :=
        (Measure.mem_support_iff_forall (μ := μ₁.prod μ₂) (x, y)).mp hxy _ hUV
      rw [Measure.prod_prod, hV0, mul_zero] at hpos
      exact lt_irrefl _ hpos
  · rw [Measure.prod_eq_zero_of_not_sfinite hS, Measure.support_zero]
    exact Set.empty_subset _

/-- When `μ₂` is $s$-finite, `(μ₁.prod μ₂).support = μ₁.support ×ˢ μ₂.support`. -/
theorem support_prod_eq {Ξ X' : Type*} [TopologicalSpace Ξ] [TopologicalSpace X']
    [MeasurableSpace Ξ] [MeasurableSpace X'] (μ₁ : Measure Ξ) (μ₂ : Measure X') [SFinite μ₂] :
    (μ₁.prod μ₂).support = μ₁.support ×ˢ μ₂.support := by
  refine Set.Subset.antisymm (support_prod_subset μ₁ μ₂) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine (Measure.mem_support_iff_forall (μ := μ₁.prod μ₂) (x, y)).mpr fun W hW ↦ ?_
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨U, hU, V, hV, hUV⟩ := hW
  have hU_pos : 0 < μ₁ U := (Measure.mem_support_iff_forall (μ := μ₁) x).mp hx U hU
  have hV_pos : 0 < μ₂ V := (Measure.mem_support_iff_forall (μ := μ₂) y).mp hy V hV
  refine lt_of_lt_of_le ?_ (measure_mono hUV)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hU_pos.ne' hV_pos.ne'

/-- If `μ₁.support` and `μ₂.support` are bounded, then `(μ₁.prod μ₂).support` is bounded. -/
theorem isBounded_support_prod {Ξ X' : Type*} [PseudoMetricSpace Ξ] [PseudoMetricSpace X']
    [MeasurableSpace Ξ] [MeasurableSpace X'] {μ₁ : Measure Ξ} {μ₂ : Measure X'}
    (h₁ : Bornology.IsBounded μ₁.support) (h₂ : Bornology.IsBounded μ₂.support) :
    Bornology.IsBounded (μ₁.prod μ₂).support :=
  (h₁.prod h₂).subset (support_prod_subset μ₁ μ₂)

/-- If `μ₁.support` and `μ₂.support` are totally bounded, then `(μ₁.prod μ₂).support` is totally
bounded. -/
theorem totallyBounded_support_prod {Ξ X' : Type*} [PseudoMetricSpace Ξ]
    [PseudoMetricSpace X'] [MeasurableSpace Ξ] [MeasurableSpace X']
    {μ₁ : Measure Ξ} {μ₂ : Measure X'}
    (h₁ : TotallyBounded μ₁.support) (h₂ : TotallyBounded μ₂.support) :
    TotallyBounded (μ₁.prod μ₂).support :=
  (totallyBounded_prod_set h₁ h₂).subset (support_prod_subset μ₁ μ₂)

end SupportProd

/-! ### 2. Joint Mutual Independence and Product Law of Paired Processes -/

section ProdIndep

/-- If two families of measurable random variables `(ξSeq i)` and `(ωSeq i)` are each mutually
independent and the processes `ω₀ ↦ (ξSeq · ω₀)` and `ω₀ ↦ (ωSeq · ω₀)` are independent, then
the paired family `i ↦ (ξSeq i, ωSeq i)` is mutually independent. -/
theorem iIndepFun_prod_of_indepFun_of_measurable {Ω₀ ι Ξ X' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] [MeasurableSpace X']
    {P : Measure Ω₀}
    {ξSeq : ι → Ω₀ → Ξ} {ωSeq : ι → Ω₀ → X'}
    (hξ_m : ∀ i, Measurable (ξSeq i)) (hω_m : ∀ i, Measurable (ωSeq i))
    (hξ : iIndepFun ξSeq P) (hω : iIndepFun ωSeq P)
    (hind : IndepFun (fun ω₀ i ↦ ξSeq i ω₀) (fun ω₀ i ↦ ωSeq i ω₀) P) :
    iIndepFun (fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)) P := by
  classical
  let Z : ι → Ω₀ → Ξ × X' := fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)
  let π : ι → Set (Set Ω₀) := fun i ↦
    {s : Set Ω₀ | ∃ (A : Set Ξ) (B : Set X'),
      MeasurableSet A ∧ MeasurableSet B ∧ Z i ⁻¹' (A ×ˢ B) = s}
  have h_le : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) ≤
      (inferInstance : MeasurableSpace Ω₀) :=
    fun i ↦ (hξ_m i).prodMk (hω_m i) |>.comap_le
  have h_pi : ∀ i, IsPiSystem (π i) := by
    intro i s₁ hs₁ s₂ hs₂ _
    obtain ⟨A₁, B₁, hA₁, hB₁, rfl⟩ := hs₁
    obtain ⟨A₂, B₂, hA₂, hB₂, rfl⟩ := hs₂
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    rw [← Set.preimage_inter, Set.prod_inter_prod]
  have h_gen : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) =
      MeasurableSpace.generateFrom (π i) := by
    intro i
    rw [generateFrom_prod.symm, MeasurableSpace.comap_generateFrom]
    refine congrArg MeasurableSpace.generateFrom ?_
    ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, π]
    constructor
    · rintro ⟨t, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩
      exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  have h_ind : iIndepSets π P := by
    rw [iIndepSets_iff]
    intro S f hf
    choose! A B hA_m hB_m hf_eq using fun i (hi : i ∈ S) ↦ hf i hi
    let A' : ι → Set Ξ := fun i ↦ if hi : i ∈ S then A i else Set.univ
    let B' : ι → Set X' := fun i ↦ if hi : i ∈ S then B i else Set.univ
    have hA'_m : ∀ i, MeasurableSet (A' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [A', hi, hA_m]
    have hB'_m : ∀ i, MeasurableSet (B' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [B', hi, hB_m]
    have hf_eq' : ∀ i ∈ S, f i = ξSeq i ⁻¹' A' i ∩ ωSeq i ⁻¹' B' i := by
      intro i hi
      have hA' : A' i = A i := by simp [A', hi]
      have hB' : B' i = B i := by simp [B', hi]
      rw [hA', hB', ← hf_eq i hi]
      rfl
    have hU_eq : (fun ω₀ i ↦ ξSeq i ω₀) ⁻¹' Set.pi (S : Set ι) A' =
        ⋂ i ∈ S, ξSeq i ⁻¹' A' i := by
      ext ω₀; simp
    have hV_eq : (fun ω₀ i ↦ ωSeq i ω₀) ⁻¹' Set.pi (S : Set ι) B' =
        ⋂ i ∈ S, ωSeq i ⁻¹' B' i := by
      ext ω₀; simp
    have hinter_eq : (⋂ i ∈ S, f i) =
        ((fun ω₀ i ↦ ξSeq i ω₀) ⁻¹' Set.pi (S : Set ι) A') ∩
          ((fun ω₀ i ↦ ωSeq i ω₀) ⁻¹' Set.pi (S : Set ι) B') := by
      rw [hU_eq, hV_eq]
      ext ω₀
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).1,
          fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).2⟩
      · rintro ⟨h1, h2⟩ i hi
        rw [hf_eq' i hi]
        exact ⟨h1 i hi, h2 i hi⟩
    have hSU : MeasurableSet (Set.pi (S : Set ι) A') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hA'_m i
    have hSV : MeasurableSet (Set.pi (S : Set ι) B') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hB'_m i
    rw [hinter_eq, hind.measure_inter_preimage_eq_mul _ _ hSU hSV, hU_eq, hV_eq,
      hξ.measure_inter_preimage_eq_mul S (fun i _ ↦ hA'_m i),
      hω.measure_inter_preimage_eq_mul S (fun i _ ↦ hB'_m i),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hind_i : (ξSeq i) ⟂ᵢ[P] (ωSeq i) :=
      hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
    rw [← hind_i.measure_inter_preimage_eq_mul _ _ (hA'_m i) (hB'_m i), hf_eq' i hi]
  rw [iIndepFun_iff_iIndep]
  exact iIndepSets.iIndep h_le π h_pi h_gen h_ind

/-- `AEMeasurable` version of `iIndepFun_prod_of_indepFun_of_measurable` for countable index
types `ι`. -/
theorem iIndepFun_prod_of_indepFun {Ω₀ ι Ξ X' : Type*} [Countable ι]
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] [MeasurableSpace X']
    {P : Measure Ω₀}
    {ξSeq : ι → Ω₀ → Ξ} {ωSeq : ι → Ω₀ → X'}
    (hξ_ae : ∀ i, AEMeasurable (ξSeq i) P) (hω_ae : ∀ i, AEMeasurable (ωSeq i) P)
    (hξ : iIndepFun ξSeq P) (hω : iIndepFun ωSeq P)
    (hind : IndepFun (fun ω₀ i ↦ ξSeq i ω₀) (fun ω₀ i ↦ ωSeq i ω₀) P) :
    iIndepFun (fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)) P := by
  let ξ' : ι → Ω₀ → Ξ := fun i ↦ (hξ_ae i).mk (ξSeq i)
  let ω' : ι → Ω₀ → X' := fun i ↦ (hω_ae i).mk (ωSeq i)
  have hξ_eq : ∀ i, ξSeq i =ᵐ[P] ξ' i := fun i ↦ (hξ_ae i).ae_eq_mk
  have hω_eq : ∀ i, ωSeq i =ᵐ[P] ω' i := fun i ↦ (hω_ae i).ae_eq_mk
  have hξ_path : (fun ω₀ i ↦ ξSeq i ω₀) =ᵐ[P] (fun ω₀ i ↦ ξ' i ω₀) := by
    filter_upwards [ae_all_iff.mpr hξ_eq] with ω₀ hω₀
    exact funext hω₀
  have hω_path : (fun ω₀ i ↦ ωSeq i ω₀) =ᵐ[P] (fun ω₀ i ↦ ω' i ω₀) := by
    filter_upwards [ae_all_iff.mpr hω_eq] with ω₀ hω₀
    exact funext hω₀
  have hZ' : iIndepFun (fun i ω₀ ↦ (ξ' i ω₀, ω' i ω₀)) P :=
    iIndepFun_prod_of_indepFun_of_measurable
      (fun i ↦ (hξ_ae i).measurable_mk) (fun i ↦ (hω_ae i).measurable_mk)
      (hξ.congr hξ_eq) (hω.congr hω_eq) (hind.congr hξ_path hω_path)
  refine hZ'.congr fun i ↦ ?_
  filter_upwards [hξ_eq i, hω_eq i] with ω₀ h1 h2
  exact Prod.ext h1.symm h2.symm

/-- If the processes `ω₀ ↦ (ξSeq · ω₀)` and `ω₀ ↦ (ωSeq · ω₀)` are independent and at index `i`
their marginals are `μ₁` and `μ₂`, then `(ξSeq i, ωSeq i)` has product distribution `μ₁.prod μ₂`. -/
theorem identDistrib_prod_of_indepFun {Ω₀ ι Ξ X' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] [MeasurableSpace X']
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {μ₁ : Measure Ξ} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure X'} [IsProbabilityMeasure μ₂]
    {ξSeq : ι → Ω₀ → Ξ} {ωSeq : ι → Ω₀ → X'}
    (hind : IndepFun (fun ω₀ i ↦ ξSeq i ω₀) (fun ω₀ i ↦ ωSeq i ω₀) P)
    (i : ι) (hξ_id : IdentDistrib (ξSeq i) id P μ₁)
    (hω_id : IdentDistrib (ωSeq i) id P μ₂) :
    IdentDistrib (fun ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)) id P (μ₁.prod μ₂) := by
  have hξ' : IdentDistrib (ξSeq i) Prod.fst P (μ₁.prod μ₂) :=
    { aemeasurable_fst := hξ_id.aemeasurable_fst
      aemeasurable_snd := measurable_fst.aemeasurable
      map_eq := by
        rw [hξ_id.map_eq, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] }
  have hω' : IdentDistrib (ωSeq i) Prod.snd P (μ₁.prod μ₂) :=
    { aemeasurable_fst := hω_id.aemeasurable_fst
      aemeasurable_snd := measurable_snd.aemeasurable
      map_eq := by
        rw [hω_id.map_eq, Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] }
  have hind_i : (ξSeq i) ⟂ᵢ[P] (ωSeq i) :=
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hprod_ind : (Prod.fst : Ξ × X' → Ξ) ⟂ᵢ[μ₁.prod μ₂] (Prod.snd : Ξ × X' → X') :=
    indepFun_prod measurable_id measurable_id
  exact hξ'.prodMk hω' hind_i hprod_ind

end ProdIndep

/-! ### 3. Continuity and Bi-Lipschitz Equivalence of Definite Seminorms -/

section SeminormEquiv

private lemma seminorm_le_const_mul_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Seminorm ℝ V) : ∃ C > (0 : ℝ), ∀ v : V, N v ≤ C * ‖v‖ := by
  let b := Module.finBasis ℝ V
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := b.equivFunL
  let eL : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := e.toContinuousLinearMap
  let C : ℝ := ‖eL‖ * (∑ i, N (b i)) + 1
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i, N (b i) := Finset.sum_nonneg fun i _ ↦ apply_nonneg N (b i)
    have hmul : 0 ≤ ‖eL‖ * (∑ i, N (b i)) := mul_nonneg (norm_nonneg eL) hsum
    linarith
  refine ⟨C, hC, fun v ↦ ?_⟩
  have hv_eq : v = ∑ i, e v i • b i := (b.sum_equivFun v).symm
  calc N v
      = N (∑ i, e v i • b i) := by rw [← hv_eq]
    _ ≤ ∑ i, N (e v i • b i) :=
      Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i, ‖e v i‖ * N (b i) := by simp_rw [map_smul_eq_mul]
    _ ≤ ∑ i, (‖eL‖ * ‖v‖) * N (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (apply_nonneg N (b i))
      exact (norm_le_pi_norm (e v) i).trans (eL.le_opNorm v)
    _ = (‖eL‖ * ∑ i, N (b i)) * ‖v‖ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (by simp [C]) (norm_nonneg v)

/-- Every real seminorm on a finite-dimensional real normed vector space is continuous. -/
theorem continuous_seminorm_of_finiteDimensional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Seminorm ℝ V) : Continuous N := by
  obtain ⟨C, _, hC⟩ := seminorm_le_const_mul_norm N
  refine continuous_iff_continuousAt.mpr fun v₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), by positivity, fun {v} hv ↦ ?_⟩
  have hC1 : 0 < C + 1 := by
    have h0 : 0 ≤ C * ‖v₀‖ := (apply_nonneg N v₀).trans (hC v₀)
    nlinarith [norm_nonneg v₀]
  calc dist (N v) (N v₀)
      = |N v - N v₀| := Real.dist_eq _ _
    _ ≤ N (v - v₀) := abs_sub_map_le_sub N v v₀
    _ ≤ C * ‖v - v₀‖ := hC (v - v₀)
    _ ≤ (C + 1) * dist v v₀ := by
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hv hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Any definite real seminorm `N` on a finite-dimensional real normed space `V` is bi-Lipschitz
equivalent to the ambient norm metric `dist p q = ‖p - q‖`. -/
theorem seminorm_bilipschitz_of_eq_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Seminorm ℝ V) (hN : ∀ v : V, N v = 0 → v = 0) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ p q : V,
      c₁ * dist p q ≤ N (p - q) ∧ N (p - q) ≤ c₂ * dist p q := by
  obtain ⟨c₂, hc₂, hupper⟩ := seminorm_le_const_mul_norm N
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨1, one_pos, c₂, hc₂, fun p q ↦ ?_⟩
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    simp
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hs_ne : (Metric.sphere (0 : V) 1).Nonempty := by
      refine ⟨‖v₀‖⁻¹ • v₀, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have hcont : ContinuousOn N (Metric.sphere (0 : V) 1) :=
      (continuous_seminorm_of_finiteDimensional N).continuousOn
    obtain ⟨w, hw_mem, hw_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hs_ne hcont
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw_mem
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
    have hc₁ : 0 < N w :=
      lt_of_le_of_ne (apply_nonneg N w) (fun h ↦ hw_ne (hN w h.symm))
    refine ⟨N w, hc₁, c₂, hc₂, fun p q ↦ ⟨?_, ?_⟩⟩
    · rw [dist_eq_norm]
      by_cases hpq : p - q = 0
      · simp [hpq]
      · have hnorm_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr hpq
        have hunit : ‖p - q‖⁻¹ • (p - q) ∈ Metric.sphere (0 : V) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmin := hw_min hunit
        change N w ≤ N (‖p - q‖⁻¹ • (p - q)) at hmin
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hmin
        simpa [mul_comm] using (le_inv_mul_iff₀ hnorm_pos).mp hmin
    · rw [dist_eq_norm]
      exact hupper (p - q)

end SeminormEquiv

/-! ### 4. Almost-Sure Dispersion Vanishing and CSG Integral Consistency -/

section CSGConsistency

private lemma ae_eventually_nearestSampleDist_lt_inv_succ {Ω₀ U X : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {δ : (U × X) → (U × X) → ℝ} {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X}
    (hu : TotallyBounded (Set.range uSeq)) (hμ_tb : TotallyBounded μ.support)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hδ_upper : ∀ p q : U × X, δ p q ≤ c₂ * dist p q)
    (hX_ind : iIndepFun XSeq P) (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (m : ℕ) :
    ∀ᵐ ω₀ ∂P, ∀ᶠ n in Filter.atTop, ∀ x ∈ μ.support,
      δ (uSeq n, x)
        (uSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x),
          XSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x) ω₀) <
        1 / (m + 1 : ℝ) := by
  classical
  let r : ℝ := 1 / (2 * c₂ * (m + 1 : ℝ))
  have hr : 0 < r := by positivity
  obtain ⟨tU, _, htU_fin, htU_cov⟩ := Metric.finite_approx_of_totallyBounded hu r hr
  obtain ⟨tX, htX_sub, htX_fin, htX_cov⟩ := Metric.finite_approx_of_totallyBounded hμ_tb r hr
  let S : U → Set ℕ := fun a ↦ {k : ℕ | uSeq k ∈ Metric.ball a r}
  have hae_pair : ∀ a ∈ tU, (S a).Infinite → ∀ y ∈ tX,
      ∀ᵐ ω₀ ∂P, ∃ k ∈ S a, XSeq k ω₀ ∈ Metric.ball y r := by
    intro a _ hSa y hy
    have hy_supp : y ∈ μ.support := htX_sub hy
    have hball_pos : 0 < μ (Metric.ball y r) :=
      (Measure.mem_support_iff_forall (μ := μ) y).mp hy_supp _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hcompl_lt_one : μ (Metric.ball y r)ᶜ < 1 := by
      rw [measure_compl Metric.isOpen_ball.measurableSet (measure_ne_top μ _), measure_univ]
      exact ENNReal.sub_lt_self (by norm_num) (by norm_num) hball_pos.ne'
    let g : ℕ → ℕ := Nat.nth (· ∈ S a)
    have hg_inj : g.Injective := (Nat.nth_strictMono hSa).injective
    have hg_mem : ∀ j : ℕ, g j ∈ S a := Nat.nth_mem_of_infinite hSa
    have hind_g : iIndepFun (fun j ω₀ ↦ XSeq (g j) ω₀) P := hX_ind.precomp hg_inj
    let E : Set Ω₀ := {ω₀ | ∀ k ∈ S a, XSeq k ω₀ ∉ Metric.ball y r}
    have hE_le : ∀ R : ℕ, P E ≤ (μ (Metric.ball y r)ᶜ) ^ R := by
      intro R
      have hsub : E ⊆ ⋂ j ∈ Finset.range R, XSeq (g j) ⁻¹' (Metric.ball y r)ᶜ := by
        intro ω₀ hω₀
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_compl_iff]
        intro j _
        exact hω₀ (g j) (hg_mem j)
      refine (measure_mono hsub).trans ?_
      rw [hind_g.measure_inter_preimage_eq_mul _ (fun _ _ ↦ Metric.isOpen_ball.measurableSet.compl)]
      have hterm : ∀ j : ℕ, P (XSeq (g j) ⁻¹' (Metric.ball y r)ᶜ) = μ (Metric.ball y r)ᶜ := by
        intro j
        rw [← Measure.map_apply_of_aemeasurable (hX_id (g j)).aemeasurable_fst
          Metric.isOpen_ball.measurableSet.compl, (hX_id (g j)).map_eq, Measure.map_id]
      simp_rw [hterm, Finset.prod_const, Finset.card_range]
      exact le_rfl
    have hE_zero : P E = 0 := by
      refine le_antisymm ?_ bot_le
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcompl_lt_one) hE_le
    rw [ae_iff]
    convert hE_zero using 2
    ext ω₀
    simp [E]
  have hae_all : ∀ᵐ ω₀ ∂P, ∀ a ∈ tU, (S a).Infinite → ∀ y ∈ tX,
      ∃ k ∈ S a, XSeq k ω₀ ∈ Metric.ball y r := by
    refine (ae_ball_iff htU_fin.countable).mpr fun a ha ↦ ?_
    by_cases hSa : (S a).Infinite
    · refine ((ae_ball_iff htX_fin.countable).mpr fun y hy ↦
        hae_pair a ha hSa y hy).mono fun ω₀ hω₀ _ y hy ↦ hω₀ y hy
    · exact Filter.Eventually.of_forall fun _ habs ↦ False.elim (hSa habs)
  refine hae_all.mono fun ω₀ hω₀ ↦ ?_
  choose! kWitness hkWitness_mem hkWitness_ball using hω₀
  let Nfin : U → ℕ := fun a ↦
    if h : (S a).Finite then (h.toFinset.sup id) + 1 else 0
  let N₁ : ℕ := htU_fin.toFinset.sup Nfin
  let N₂ : ℕ := htU_fin.toFinset.sup fun a ↦ htX_fin.toFinset.sup fun y ↦ kWitness a y
  refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn x hx ↦ ?_⟩
  obtain ⟨a, ha, hna⟩ := Set.mem_iUnion₂.mp (htU_cov (Set.mem_range_self n))
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (htX_cov hx)
  have hSa_inf : (S a).Infinite := by
    by_contra hnot
    have hfin : (S a).Finite := Set.not_infinite.mp hnot
    have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hna
    have hn_lt : n < Nfin a := by
      have hNfin_eq : Nfin a = hfin.toFinset.sup id + 1 := by simp [Nfin, hfin]
      rw [hNfin_eq]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn_mem)
    have hNfin_le : Nfin a ≤ N₁ := Finset.le_sup (f := Nfin) (htU_fin.mem_toFinset.mpr ha)
    exact absurd (hn_lt.trans_le (hNfin_le.trans (le_max_left N₁ N₂))) (not_lt_of_ge hn)
  let k : ℕ := kWitness a y
  have hk_S : k ∈ S a := hkWitness_mem a ha hSa_inf y hy
  have hk_ball : XSeq k ω₀ ∈ Metric.ball y r := hkWitness_ball a ha hSa_inf y hy
  have hk_le_n : k ≤ n := by
    have hk_le_N₂ : k ≤ N₂ :=
      (Finset.le_sup (f := fun y' ↦ kWitness a y') (htX_fin.mem_toFinset.mpr hy)).trans
        (Finset.le_sup (f := fun a' ↦ htX_fin.toFinset.sup fun y' ↦ kWitness a' y')
          (htU_fin.mem_toFinset.mpr ha))
    exact hk_le_N₂.trans ((le_max_right N₁ N₂).trans hn)
  let kFin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk_le_n⟩
  have hopt := nearestSampleIdx_le δ (n + 1) uSeq (fun j ↦ XSeq j ω₀) (uSeq n) x kFin
  have hdu : dist (uSeq n) (uSeq k) < 2 * r := by
    calc dist (uSeq n) (uSeq k)
        ≤ dist (uSeq n) a + dist a (uSeq k) := dist_triangle _ _ _
      _ < r + r := add_lt_add (Metric.mem_ball.mp hna) (Metric.mem_ball'.mp hk_S)
      _ = 2 * r := by ring
  have hdx : dist x (XSeq k ω₀) < 2 * r := by
    calc dist x (XSeq k ω₀)
        ≤ dist x y + dist y (XSeq k ω₀) := dist_triangle _ _ _
      _ < r + r := add_lt_add (Metric.mem_ball.mp hxy) (Metric.mem_ball'.mp hk_ball)
      _ = 2 * r := by ring
  have hd_prod : dist (uSeq n, x) (uSeq k, XSeq k ω₀) < 2 * r := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdu, hdx⟩
  have hcr : c₂ * (2 * r) = 1 / (m + 1 : ℝ) := by
    dsimp [r]
    field_simp [hc₂.ne']
  calc δ (uSeq n, x)
        (uSeq (nearestSampleIdx δ (n + 1) uSeq (fun j ↦ XSeq j ω₀) (uSeq n) x),
          XSeq (nearestSampleIdx δ (n + 1) uSeq (fun j ↦ XSeq j ω₀) (uSeq n) x) ω₀)
      ≤ δ (uSeq n, x) (uSeq k, XSeq k ω₀) := hopt
    _ ≤ c₂ * dist (uSeq n, x) (uSeq k, XSeq k ω₀) := hδ_upper _ _
    _ < c₂ * (2 * r) := mul_lt_mul_of_pos_left hd_prod hc₂
    _ = 1 / (m + 1 : ℝ) := hcr

/-- **Uniform almost-sure nearest-sample dispersion vanishing**: when `Set.range uSeq` and
`μ.support` are totally bounded, `(XSeq k)` is i.i.d.\ with law `μ`, and `δ` is upper-bounded
by `c₂ * dist`, almost surely the nearest-sample cost at `(uSeq n, x)` vanishes uniformly over
`x ∈ μ.support` as `n → ∞`. -/
theorem ae_eventually_nearestSampleDist_lt {Ω₀ U X : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {δ : (U × X) → (U × X) → ℝ} {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X}
    (hu : TotallyBounded (Set.range uSeq))
    (hμ_tb : TotallyBounded μ.support)
    (hδ_upper : ∃ c₂ > (0 : ℝ), ∀ p q : U × X, δ p q ≤ c₂ * dist p q)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ) :
    ∀ᵐ ω₀ ∂P, ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ x ∈ μ.support,
      δ (uSeq n, x)
        (uSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x),
          XSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x) ω₀) < ε := by
  obtain ⟨c₂, hc₂, hδ_le⟩ := hδ_upper
  have hae_m : ∀ m : ℕ, ∀ᵐ ω₀ ∂P, ∀ᶠ n in Filter.atTop, ∀ x ∈ μ.support,
      δ (uSeq n, x)
        (uSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x),
          XSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x) ω₀) <
        1 / (m + 1 : ℝ) :=
    fun m ↦ ae_eventually_nearestSampleDist_lt_inv_succ hu hμ_tb hc₂ hδ_le hX_ind hX_id m
  refine (ae_all_iff.mpr hae_m).mono fun ω₀ hω₀ ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hω₀ m).mono fun n hn x hx ↦ (hn x hx).trans hm

/-- Any map `j : U → X → E` that is uniformly continuous on `Set.range uSeq ×ˢ μ.support` has
Bochner `μ`-integrable slices `j (uSeq n)` whenever `μ` is finite with totally bounded and
conull support. -/
theorem integrable_of_uniformContinuousOn_support {U X E : Type*}
    [PseudoMetricSpace U] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ]
    {uSeq : ℕ → U} {j : U → X → E}
    (hμ_tb : TotallyBounded μ.support) (hsupp_ae : μ μ.supportᶜ = 0)
    (hj : UniformContinuousOn (Function.uncurry j) (Set.range uSeq ×ˢ μ.support)) (n : ℕ) :
    Integrable (j (uSeq n)) μ := by
  have hcont_j : ContinuousOn (j (uSeq n)) μ.support := by
    have hpair : ContinuousOn (fun x : X ↦ (uSeq n, x)) μ.support :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hj.continuousOn.comp hpair fun x hx ↦ ⟨Set.mem_range_self n, hx⟩
  have haesm : AEStronglyMeasurable (j (uSeq n)) μ := by
    have hrest : μ.restrict μ.support = μ :=
      Measure.restrict_eq_self_of_ae_mem (by simpa [mem_ae_iff] using hsupp_ae)
    rw [← hrest]
    exact hcont_j.aestronglyMeasurable_of_isSeparable Measure.isClosed_support.measurableSet
      hμ_tb.isSeparable
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hj 1 one_pos
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded hμ_tb η hη
  let M : ℝ := (∑ y ∈ ht_fin.toFinset, ‖j (uSeq n) y‖) + 1
  refine Integrable.of_bound haesm M ?_
  have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := by simpa [mem_ae_iff] using hsupp_ae
  refine hae_supp.mono fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  have hd : dist (uSeq n, x) (uSeq n, y) < η := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hη (Metric.mem_ball.mp hxy)
  have hdiff : dist (j (uSeq n) x) (j (uSeq n) y) < 1 :=
    huc (uSeq n, x) ⟨Set.mem_range_self n, hx⟩ (uSeq n, y)
      ⟨Set.mem_range_self n, ht_sub hy⟩ hd
  have hnorm_diff : ‖j (uSeq n) x - j (uSeq n) y‖ < 1 := by
    simpa [dist_eq_norm] using hdiff
  have hy_le : ‖j (uSeq n) y‖ ≤ ∑ z ∈ ht_fin.toFinset, ‖j (uSeq n) z‖ :=
    Finset.single_le_sum (fun z _ ↦ norm_nonneg (j (uSeq n) z)) (ht_fin.mem_toFinset.mpr hy)
  calc ‖j (uSeq n) x‖
      = ‖(j (uSeq n) x - j (uSeq n) y) + j (uSeq n) y‖ := by simp
    _ ≤ ‖j (uSeq n) x - j (uSeq n) y‖ + ‖j (uSeq n) y‖ := norm_add_le _ _
    _ ≤ 1 + ∑ z ∈ ht_fin.toFinset, ‖j (uSeq n) z‖ := add_le_add hnorm_diff.le hy_le
    _ = M := by ring

/-- **Almost-Sure CSG Integral Consistency** (Grieshammer–Pflug–Stingl–Uihlein 2023, Lemma 4.6
and Remark 4.2): under total boundedness of `Set.range uSeq` and `μ.support`, conull support,
measurable Voronoi slices, bi-Lipschitz equivalence of `δ` to `dist`, i.i.d.\ sampling `XSeq ~ μ`,
and uniform continuity of `j` on `Set.range uSeq ×ˢ μ.support`, the CSG approximation error
`‖∫ x, j (uSeq n) x ∂μ - csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖`
converges to `0` almost surely as `n → ∞`. -/
theorem ae_tendsto_norm_integral_sub_csgEstimator_zero {Ω₀ U X E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {δ : (U × X) → (U × X) → ℝ} {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X} {j : U → X → E}
    (hu : TotallyBounded (Set.range uSeq))
    (hμ_tb : TotallyBounded μ.support)
    (hsupp_ae : μ μ.supportᶜ = 0)
    (hδ_meas : ∀ u p, Measurable (fun x ↦ δ (u, x) p))
    (hδ_bilip : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ p q : U × X,
      c₁ * dist p q ≤ δ p q ∧ δ p q ≤ c₂ * dist p q)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (hj : UniformContinuousOn (Function.uncurry j) (Set.range uSeq ×ˢ μ.support)) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ x, j (uSeq n) x ∂μ -
        csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hδ_bounds⟩ := hδ_bilip
  have hae_disp : ∀ᵐ ω₀ ∂P, ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ x ∈ μ.support,
      δ (uSeq n, x)
        (uSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x),
          XSeq (nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x) ω₀) < ε :=
    ae_eventually_nearestSampleDist_lt hu hμ_tb ⟨c₂, hc₂, fun p q ↦ (hδ_bounds p q).2⟩
      hX_ind hX_id
  have hae_supp_sample : ∀ᵐ ω₀ ∂P, ∀ k : ℕ, XSeq k ω₀ ∈ μ.support := by
    refine ae_all_iff.mpr fun k ↦ ?_
    rw [ae_iff]
    have hpre : {ω₀ | XSeq k ω₀ ∉ μ.support} = XSeq k ⁻¹' μ.supportᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hX_id k).aemeasurable_fst
      Measure.isClosed_support.isOpen_compl.measurableSet, (hX_id k).map_eq, Measure.map_id,
      hsupp_ae]
  have hint_j : ∀ n : ℕ, Integrable (j (uSeq n)) μ :=
    integrable_of_uniformContinuousOn_support hμ_tb hsupp_ae hj
  have hae_x_supp : ∀ᵐ x ∂μ, x ∈ μ.support := by simpa [mem_ae_iff] using hsupp_ae
  refine (hae_disp.and hae_supp_sample).mono fun ω₀ ⟨hdisp, hsamp⟩ ↦ ?_
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hj (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdisp (c₁ * η) (mul_pos hc₁ hη))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist_err : ∀ x ∈ μ.support,
      ‖j (uSeq n) x -
        csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n) x‖ < ε / 2 := by
    intro x hx
    let kIdx := nearestSampleIdx δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) (uSeq n) x
    have hδ_lt : δ (uSeq n, x) (uSeq kIdx, XSeq kIdx ω₀) < c₁ * η := hN n hn x hx
    have hdist_lt : dist (uSeq n, x) (uSeq kIdx, XSeq kIdx ω₀) < η := by
      have h1 : c₁ * dist (uSeq n, x) (uSeq kIdx, XSeq kIdx ω₀) ≤
          δ (uSeq n, x) (uSeq kIdx, XSeq kIdx ω₀) := (hδ_bounds _ _).1
      exact (mul_lt_mul_iff_right₀ hc₁).mp (h1.trans_lt hδ_lt)
    have hp_mem : (uSeq n, x) ∈ Set.range uSeq ×ˢ μ.support :=
      ⟨Set.mem_range_self n, hx⟩
    have hq_mem : (uSeq (kIdx : ℕ), XSeq (kIdx : ℕ) ω₀) ∈ Set.range uSeq ×ˢ μ.support :=
      ⟨Set.mem_range_self _, hsamp _⟩
    have hj_lt := huc (uSeq n, x) hp_mem (uSeq (kIdx : ℕ), XSeq (kIdx : ℕ) ω₀) hq_mem hdist_lt
    rw [csgInterpolant_def]
    simpa [Function.uncurry, dist_eq_norm] using hj_lt
  have hmeas_slice : ∀ k : Fin (n + 1),
      Measurable (fun x ↦ δ (uSeq n, x) (uSeq k, XSeq k ω₀)) :=
    fun k ↦ hδ_meas (uSeq n) (uSeq k, XSeq k ω₀)
  have hint_interp : Integrable
      (csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n)) μ :=
    integrable_csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n) hmeas_slice
  have hest_eq : csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n) =
      ∫ x, csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n) x ∂μ :=
    (integral_csgInterpolant_eq_csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)
      hmeas_slice).symm
  have hae_le : ∀ᵐ x ∂μ,
      ‖j (uSeq n) x -
        csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n) x‖ ≤ ε / 2 :=
    hae_x_supp.mono fun x hx ↦ (hdist_err x hx).le
  have hnorm_int : ‖∫ x, j (uSeq n) x ∂μ -
      csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖ ≤ ε / 2 := by
    rw [hest_eq, ← integral_sub (hint_j n) hint_interp]
    calc ‖∫ x, j (uSeq n) x -
          csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n) x ∂μ‖
        ≤ ∫ x, ‖j (uSeq n) x -
            csgInterpolant δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) j (uSeq n) x‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x : X, ε / 2 ∂μ :=
          integral_mono_ae ((hint_j n).sub hint_interp).norm (integrable_const _) hae_le
      _ = ε / 2 := by simp [integral_const, probReal_univ]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hnorm_int.trans_lt (half_lt_self hε)

/-- Lipschitz specialization of `ae_tendsto_norm_integral_sub_csgEstimator_zero` on general
pseudometric spaces. -/
theorem ae_tendsto_csgEstimator_of_lipschitzOn {Ω₀ U X E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {δ : (U × X) → (U × X) → ℝ} {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X} {j : U → X → E}
    (hu : TotallyBounded (Set.range uSeq))
    (hμ_tb : TotallyBounded μ.support)
    (hsupp_ae : μ μ.supportᶜ = 0)
    (hδ_meas : ∀ u p, Measurable (fun x ↦ δ (u, x) p))
    (hδ_bilip : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ p q : U × X,
      c₁ * dist p q ≤ δ p q ∧ δ p q ≤ c₂ * dist p q)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (hj : ∃ C : NNReal, LipschitzOnWith C (Function.uncurry j) (Set.range uSeq ×ˢ μ.support)) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ x, j (uSeq n) x ∂μ -
        csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖)
      Filter.atTop (nhds 0) :=
  let ⟨_, hLip⟩ := hj
  ae_tendsto_norm_integral_sub_csgEstimator_zero hu hμ_tb hsupp_ae hδ_meas hδ_bilip hX_ind hX_id
    hLip.uniformContinuousOn

/-- Proper-space specialization of `ae_tendsto_norm_integral_sub_csgEstimator_zero`: boundedness of
`Set.range uSeq` and `μ.support`, continuity of `Function.uncurry δ`, and continuity of
`Function.uncurry j` on `closure (Set.range uSeq) ×ˢ μ.support` imply almost-sure CSG
consistency. -/
theorem ae_tendsto_csgEstimator_of_continuousOn {Ω₀ U X E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [ProperSpace U]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {δ : (U × X) → (U × X) → ℝ} {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X} {j : U → X → E}
    (hu : Bornology.IsBounded (Set.range uSeq))
    (hμ_bdd : Bornology.IsBounded μ.support)
    (hδ_cont : Continuous (Function.uncurry δ))
    (hδ_bilip : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ p q : U × X,
      c₁ * dist p q ≤ δ p q ∧ δ p q ≤ c₂ * dist p q)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (hj : ContinuousOn (Function.uncurry j) (closure (Set.range uSeq) ×ˢ μ.support)) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ x, j (uSeq n) x ∂μ -
        csgEstimator δ (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖)
      Filter.atTop (nhds 0) := by
  have hu_tb : TotallyBounded (Set.range uSeq) :=
    hu.isCompact_closure.totallyBounded.subset subset_closure
  have hμ_tb : TotallyBounded μ.support :=
    hμ_bdd.isCompact_closure.totallyBounded.subset subset_closure
  have hμ_comp : IsCompact μ.support := by
    simpa [Measure.isClosed_support.closure_eq] using hμ_bdd.isCompact_closure
  have hj_uc : UniformContinuousOn (Function.uncurry j) (Set.range uSeq ×ˢ μ.support) :=
    ((hu.isCompact_closure.prod hμ_comp).uniformContinuousOn_of_continuous hj).mono
      (Set.prod_mono subset_closure Set.Subset.rfl)
  have hδ_meas : ∀ u p, Measurable (fun x ↦ δ (u, x) p) := fun u p ↦
    (hδ_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).measurable
  exact ae_tendsto_norm_integral_sub_csgEstimator_zero hu_tb hμ_tb Measure.measure_compl_support
    hδ_meas hδ_bilip hX_ind hX_id hj_uc

/-- Proper-space CSG consistency specialized to the canonical product metric `dist` on `U × X`. -/
theorem ae_tendsto_csgEstimator_dist_of_continuousOn {Ω₀ U X E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [PseudoMetricSpace U] [ProperSpace U]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X} {j : U → X → E}
    (hu : Bornology.IsBounded (Set.range uSeq))
    (hμ_bdd : Bornology.IsBounded μ.support)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (hj : ContinuousOn (Function.uncurry j) (closure (Set.range uSeq) ×ˢ μ.support)) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ x, j (uSeq n) x ∂μ -
        csgEstimator (dist : (U × X) → (U × X) → ℝ)
          (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖)
      Filter.atTop (nhds 0) :=
  ae_tendsto_csgEstimator_of_continuousOn hu hμ_bdd continuous_dist
    ⟨1, one_pos, 1, one_pos, fun p q ↦ by simp⟩ hX_ind hX_id hj

/-- Finite-dimensional CSG consistency for an arbitrary definite seminorm `N` on `U × X`. -/
theorem ae_tendsto_csgEstimator_seminorm_of_continuousOn {Ω₀ U X E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (N : Seminorm ℝ (U × X)) (hN : ∀ z : U × X, N z = 0 → z = 0)
    {uSeq : ℕ → U} {XSeq : ℕ → Ω₀ → X} {j : U → X → E}
    (hu : Bornology.IsBounded (Set.range uSeq))
    (hμ_bdd : Bornology.IsBounded μ.support)
    (hX_ind : iIndepFun XSeq P)
    (hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P μ)
    (hj : ContinuousOn (Function.uncurry j) (closure (Set.range uSeq) ×ˢ μ.support)) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ x, j (uSeq n) x ∂μ -
        csgEstimator (fun p q ↦ N (p - q)) (n + 1) uSeq (fun k ↦ XSeq k ω₀) μ j (uSeq n)‖)
      Filter.atTop (nhds 0) :=
  ae_tendsto_csgEstimator_of_continuousOn hu hμ_bdd
    ((continuous_seminorm_of_finiteDimensional N).comp continuous_sub)
    (seminorm_bilipschitz_of_eq_zero N hN) hX_ind hX_id hj

/-- Two-source product-measure CSG consistency on finite-dimensional normed spaces for independent
i.i.d.\ sample sequences `ξSeq ~ μ₁` and `ωSeq ~ μ₂` and an arbitrary definite seminorm `N` on
`U × (Ξ × X')`. -/
theorem ae_tendsto_csgEstimator_prod_seminorm_of_continuousOn {Ω₀ U Ξ X' E : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [FiniteDimensional ℝ Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [FiniteDimensional ℝ X']
    [MeasurableSpace X'] [OpensMeasurableSpace X']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ₁ : Measure Ξ} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure X'} [IsProbabilityMeasure μ₂]
    (N : Seminorm ℝ (U × (Ξ × X'))) (hN : ∀ z : U × (Ξ × X'), N z = 0 → z = 0)
    {uSeq : ℕ → U} {ξSeq : ℕ → Ω₀ → Ξ} {ωSeq : ℕ → Ω₀ → X'} {j : U → (Ξ × X') → E}
    (hu : Bornology.IsBounded (Set.range uSeq))
    (hμ₁_bdd : Bornology.IsBounded μ₁.support)
    (hμ₂_bdd : Bornology.IsBounded μ₂.support)
    (hξ_ind : iIndepFun ξSeq P) (hω_ind : iIndepFun ωSeq P)
    (hind : IndepFun (fun ω₀ n ↦ ξSeq n ω₀) (fun ω₀ n ↦ ωSeq n ω₀) P)
    (hξ_id : ∀ n : ℕ, IdentDistrib (ξSeq n) id P μ₁)
    (hω_id : ∀ n : ℕ, IdentDistrib (ωSeq n) id P μ₂)
    (hj : ContinuousOn (Function.uncurry j)
      (closure (Set.range uSeq) ×ˢ (μ₁.support ×ˢ μ₂.support))) :
    ∀ᵐ ω₀ ∂P, Filter.Tendsto (fun n ↦
      ‖∫ z, j (uSeq n) z ∂(μ₁.prod μ₂) -
        csgEstimator (fun p q ↦ N (p - q)) (n + 1) uSeq
          (fun k ↦ (ξSeq k ω₀, ωSeq k ω₀)) (μ₁.prod μ₂) j (uSeq n)‖)
      Filter.atTop (nhds 0) :=
  ae_tendsto_csgEstimator_seminorm_of_continuousOn N hN hu
    (isBounded_support_prod hμ₁_bdd hμ₂_bdd)
    (iIndepFun_prod_of_indepFun (fun n ↦ (hξ_id n).aemeasurable_fst)
      (fun n ↦ (hω_id n).aemeasurable_fst) hξ_ind hω_ind hind)
    (fun n ↦ identDistrib_prod_of_indepFun hind n (hξ_id n) (hω_id n))
    (hj.mono (Set.prod_mono Set.Subset.rfl (support_prod_subset μ₁ μ₂)))

end CSGConsistency

/-! ### 5. Non-Vacuity Infinite-Product Witness and Sharpness Counterexamples -/

section Witnesses

/-- Infinite-product non-vacuity witness on `twoAtomProbMeasure`: coordinate projections on
`(ℕ → ℝ, Measure.infinitePi fun _ ↦ twoAtomProbMeasure)` satisfy every hypothesis of
`ae_tendsto_csgEstimator_of_continuousOn`, yielding almost-sure CSG consistency for
$j(u, x) = x$. -/
theorem ae_tendsto_csgEstimator_twoAtom_infinitePi :
    ∀ᵐ ω₀ ∂(Measure.infinitePi fun _ : ℕ ↦ twoAtomProbMeasure),
      Filter.Tendsto (fun n ↦
        ‖∫ x, (fun (_ : ℝ) (y : ℝ) ↦ y) 0 x ∂twoAtomProbMeasure -
          csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
            (fun _ ↦ (0 : ℝ)) (fun k ↦ ω₀ k) twoAtomProbMeasure
            (fun (_ : ℝ) (y : ℝ) ↦ y) 0‖)
        Filter.atTop (nhds 0) := by
  let uSeq : ℕ → ℝ := fun _ ↦ 0
  let XSeq : ℕ → (ℕ → ℝ) → ℝ := fun n ω₀ ↦ ω₀ n
  let j : ℝ → ℝ → ℝ := fun _ y ↦ y
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ twoAtomProbMeasure
  have hu : Bornology.IsBounded (Set.range uSeq) :=
    (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
      fun _ ⟨_, hx⟩ ↦ hx ▸ Set.mem_singleton 0
  have hsupp_sub : twoAtomProbMeasure.support ⊆ ({0, 2} : Set ℝ) := by
    refine Measure.support_subset_of_isClosed (isClosed_singleton.union isClosed_singleton) ?_
    rw [mem_ae_iff, twoAtomProbMeasure_apply]
    have h0 : (0 : ℝ) ∉ ({0, 2} : Set ℝ)ᶜ := by simp
    have h2 : (2 : ℝ) ∉ ({0, 2} : Set ℝ)ᶜ := by simp
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2]
    simp
  have hμ_bdd : Bornology.IsBounded twoAtomProbMeasure.support :=
    ((Bornology.isBounded_singleton (x := (2 : ℝ))).insert (0 : ℝ)).subset hsupp_sub
  have hX_ind : iIndepFun XSeq P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hX_id : ∀ n : ℕ, IdentDistrib (XSeq n) id P twoAtomProbMeasure := fun n ↦
    { aemeasurable_fst := (measurable_pi_apply n).aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := by
        rw [Measure.infinitePi_map_eval, Measure.map_id] }
  have hj : ContinuousOn (Function.uncurry j)
      (closure (Set.range uSeq) ×ˢ twoAtomProbMeasure.support) :=
    continuous_snd.continuousOn
  exact ae_tendsto_csgEstimator_dist_of_continuousOn
    (uSeq := uSeq) (XSeq := XSeq) (j := j) hu hμ_bdd hX_ind hX_id hj

/-- Sharpness counterexample for independence: taking `(Ω₀, P) = (ℝ, twoAtomProbMeasure)` and
repeated sample `XSeq n ω₀ = ω₀`, every `XSeq n` has exact distribution `twoAtomProbMeasure`
and every hypothesis of `ae_tendsto_norm_integral_sub_csgEstimator_zero` except `iIndepFun` holds,
yet the CSG error equals `1` at every step almost surely and fails to converge to `0`. -/
theorem ae_not_tendsto_csgEstimator_dependent_twoAtom :
    (∀ _n : ℕ, IdentDistrib (fun ω₀ : ℝ ↦ ω₀) id twoAtomProbMeasure twoAtomProbMeasure) ∧
      (∀ᵐ ω₀ ∂twoAtomProbMeasure,
        ¬ Filter.Tendsto (fun n ↦
          ‖∫ x, (fun (_ : ℝ) (y : ℝ) ↦ y) 0 x ∂twoAtomProbMeasure -
            csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
              (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) twoAtomProbMeasure
              (fun (_ : ℝ) (y : ℝ) ↦ y) 0‖)
          Filter.atTop (nhds 0)) := by
  refine ⟨fun _ ↦ IdentDistrib.refl measurable_id.aemeasurable, ?_⟩
  have hint : ∫ x : ℝ, x ∂twoAtomProbMeasure = 1 := by
    rw [twoAtomProbMeasure_def, integral_add_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    · norm_num
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hae_atoms : ∀ᵐ ω₀ ∂twoAtomProbMeasure, ω₀ = 0 ∨ ω₀ = 2 := by
    rw [ae_iff, twoAtomProbMeasure_apply]
    have h0 : (0 : ℝ) ∉ {a : ℝ | ¬(a = 0 ∨ a = 2)} := by simp
    have h2 : (2 : ℝ) ∉ {a : ℝ | ¬(a = 0 ∨ a = 2)} := by simp
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2]
    simp
  refine hae_atoms.mono fun ω₀ hω₀ htend ↦ ?_
  have hest : ∀ n : ℕ, csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) twoAtomProbMeasure (fun (_ : ℝ) (y : ℝ) ↦ y) 0 = ω₀ := by
    intro n
    have hall : ∀ x : ℝ, nearestSampleIdx (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) 0 x = 0 := fun x ↦ by
      rw [nearestSampleIdx_eq_iff]
      refine ⟨fun _ ↦ le_rfl, fun j hj ↦ False.elim (Fin.not_lt_zero j hj)⟩
    have hw0 : csgExactWeight (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) twoAtomProbMeasure 0 0 = 1 := by
      rw [csgExactWeight_def, measureReal_def, twoAtomProbMeasure_apply]
      have hmem : ∀ x : ℝ, x ∈ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
          (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) 0 0 := fun x ↦ by
        rw [mem_voronoiSlice_iff, hall x]
      rw [Set.indicator_of_mem (hmem 0), Set.indicator_of_mem (hmem 2)]
      simp [ENNReal.inv_two_add_inv_two]
    have hwk : ∀ k : Fin (n + 1), k ≠ 0 → csgExactWeight (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) twoAtomProbMeasure 0 k = 0 := by
      intro k hk
      rw [csgExactWeight_def, measureReal_def, twoAtomProbMeasure_apply]
      have hnot : ∀ x : ℝ, x ∉ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
          (fun _ ↦ (0 : ℝ)) (fun _ ↦ ω₀) 0 k := fun x ↦ by
        rw [mem_voronoiSlice_iff, hall x]
        exact hk.symm
      rw [Set.indicator_of_notMem (hnot 0), Set.indicator_of_notMem (hnot 2)]
      simp
    rw [csgEstimator_def, Finset.sum_eq_single 0]
    · rw [hw0, one_smul]
    · intro k _ hk
      rw [hwk k hk, zero_smul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ 0))
  have hnorm_one : ∀ n : ℕ, ‖∫ x : ℝ, x ∂twoAtomProbMeasure -
      csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1) (fun _ ↦ (0 : ℝ))
        (fun _ ↦ ω₀) twoAtomProbMeasure (fun (_ : ℝ) (y : ℝ) ↦ y) 0‖ = 1 := by
    intro n
    rw [hint, hest n, Real.norm_eq_abs]
    rcases hω₀ with rfl | rfl <;> norm_num
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [hnorm_one] using htend
  exact zero_ne_one (tendsto_nhds_unique hconst tendsto_const_nhds)

/-- Sharpness counterexample for identical distribution: on `(Unit, Measure.dirac ())`, the
constant sequence `XSeq n _ = 0` is mutually independent (`iIndepFun`) and satisfies all
hypotheses except `IdentDistrib ... id P twoAtomProbMeasure`, yet has constant error `1`. -/
theorem not_tendsto_csgEstimator_const_dirac :
    iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ()) ∧
      ¬ Filter.Tendsto (fun n ↦
        ‖∫ x, (fun (_ : ℝ) (y : ℝ) ↦ y) 0 x ∂twoAtomProbMeasure -
          csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
            (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) twoAtomProbMeasure
            (fun (_ : ℝ) (y : ℝ) ↦ y) 0‖)
        Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have h1 : (⋂ i ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iInter₂.mpr fun i hi ↦ h0 i hi⟩
      have h2 : ∀ i ∈ S, ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
        intro i hi; ext ⟨⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ h0 i hi⟩
      rw [h1, measure_univ]
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [h2 i hi, measure_univ]]
      simp
    · push Not at h0
      obtain ⟨i₀, hi₀, hi₀_not⟩ := h0
      have h1 : (⋂ i ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i) = ∅ := by
        ext ⟨⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hi₀_not⟩
      have hi₀_empty : ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i₀) = ∅ := by
        ext ⟨⟩; simp [hi₀_not]
      rw [h1, measure_empty, Finset.prod_eq_zero hi₀ (by rw [hi₀_empty, measure_empty])]
  · intro htend
    have hint : ∫ x : ℝ, x ∂twoAtomProbMeasure = 1 := by
      rw [twoAtomProbMeasure_def, integral_add_measure, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      · norm_num
      · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
      · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hest : ∀ n : ℕ, csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (n + 1)
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) twoAtomProbMeasure
        (fun (_ : ℝ) (y : ℝ) ↦ y) 0 = 0 := by
      intro n
      rw [csgEstimator_def]
      simp [csgExactWeight_twoAtomProbMeasure_collapsed (n + 1)]
    simp [hint, hest] at htend

end Witnesses

end PaperLib.ProbabilityTheory
