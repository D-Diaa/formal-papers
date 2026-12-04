module

public import PaperLib.Dynamics.TopologicalEntropy.SubshiftComplexity
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Subshift Variational Principle, Intrinsic Ergodicity, and Ergodic Singularity

This module proves mutual singularity of distinct ergodic invariant probability measures for
countable additive group actions; establishes shift-invariance and the Misiurewicz upper
semicontinuity bound for weak-star limits of empirical Følner averages on subshifts over countable
discrete abelian groups; constructs uniform pattern measures and proves the Goodwyn–Misiurewicz
variational principle on subshifts; proves weak-star equidistribution of pattern-uniform empirical
Følner averages toward the unique measure of maximal entropy on intrinsically ergodic subshifts;
and provides explicit sharpness witnesses on singleton and two-point shifts.

## Main declarations

- **Mutual singularity of ergodic measures**:
  `MeasureTheory.ErgodicVAdd.eq_or_mutuallySingular`,
  `MeasureTheory.ErgodicVAdd.mutuallySingular_of_ne`.
- **Empirical Følner invariance & Misiurewicz variational principle on subshifts**:
  `Dynamics.vaddInvariantMeasure_of_tendsto_folnerEmpiricalMeasure`,
  `Dynamics.limsup_condPartitionEntropySigmaBase2_le_of_tendsto_folnerEmpiricalMeasure`,
  `Dynamics.exists_uniformPatternMeasure_subshift`,
  `Dynamics.exists_isMeasureOfMaximalEntropyAction_subshift`,
  `Dynamics.actionCoverEntropyBase2_subshift_eq_iSup`.
- **Weak-star equidistribution under intrinsic ergodicity & sharpness witnesses**:
  `Dynamics.tendsto_folnerEmpiricalMeasure_of_isIntrinsicallyErgodicAction`,
  `Dynamics.isIntrinsicallyErgodicAction_constZeroSubshift_int_fin_two`,
  `Dynamics.twoPointSubshift_mutuallySingular_and_not_intrinsicallyErgodic`.
-/

public section

open ENNReal EReal Filter Function MeasureTheory Set
open scoped Finset NNReal Topology

namespace MeasureTheory

/-! ### Mutual singularity of distinct ergodic invariant probability measures -/

section ErgodicSingularity

/-- Two ergodic probability measures for the same measurable action of a countable additive group
`G` are either equal or mutually singular. -/
theorem ErgodicVAdd.eq_or_mutuallySingular {G X : Type*} [AddGroup G] [Countable G]
    [MeasurableSpace X] [AddAction G X] [MeasurableConstVAdd G X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ErgodicVAdd G X μ] [ErgodicVAdd G X ν] :
    μ = ν ∨ μ.MutuallySingular ν := by
  let lam : Measure X := (2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • ν
  have hlam_prob : IsProbabilityMeasure lam := ⟨by
    simp [lam, ENNReal.inv_two_add_inv_two]⟩
  have hμ_ac : μ ≪ lam := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 : (2 : ℝ≥0∞)⁻¹ * μ s + (2 : ℝ≥0∞)⁻¹ * ν s = 0 := by simpa [lam] using hs
    have hμ0 : (2 : ℝ≥0∞)⁻¹ * μ s = 0 := (add_eq_zero.mp h0).1
    exact (mul_eq_zero.mp hμ0).resolve_left (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hmp_μ : ∀ g : G, MeasurePreserving (fun x : X ↦ g +ᵥ x) μ μ := fun g ↦
    ⟨measurable_const_vadd g, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd g) hs,
        VAddInvariantMeasure.measure_preimage_vadd g hs]⟩
  have hmp_lam : ∀ g : G, MeasurePreserving (fun x : X ↦ g +ᵥ x) lam lam := fun g ↦
    ⟨measurable_const_vadd g, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd g) hs]
      simp [lam, VAddInvariantMeasure.measure_preimage_vadd g hs]⟩
  let f : X → ℝ≥0∞ := μ.rnDeriv lam
  have hf_meas : Measurable f := μ.measurable_rnDeriv lam
  let B : Set X := {x : X | 1 < f x}
  have hB_meas : MeasurableSet B := hf_meas measurableSet_Ioi
  let A : Set X := ⋃ g : G, (fun x : X ↦ g +ᵥ x) ⁻¹' B
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iUnion fun g ↦ hB_meas.preimage (measurable_const_vadd g)
  have hB_ae : ∀ g : G, ((fun x : X ↦ g +ᵥ x) ⁻¹' B : Set X) =ᵐ[lam] B := fun g ↦ by
    filter_upwards [(hmp_μ g).rnDeriv_comp_aeEq (hmp_lam g)] with x hx
    have hfx : f (g +ᵥ x) = f x := hx
    simp [B, hfx]
  have hAB : A =ᵐ[lam] B := by
    have hall : ∀ᵐ x ∂lam, ∀ g : G, (x ∈ (fun y : X ↦ g +ᵥ y) ⁻¹' B ↔ x ∈ B) :=
      ae_all_iff.mpr fun g ↦ (hB_ae g).mem_iff
    filter_upwards [hall] with x hx
    simp only [A, Set.mem_iUnion, hx, exists_const]
  have hA_inv : ∀ a : G, (fun x : X ↦ a +ᵥ x) ⁻¹' A = A := fun a ↦ by
    ext x
    simp only [A, Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g + a, by rwa [add_vadd]⟩,
      fun ⟨g, hg⟩ ↦ ⟨g - a, by rwa [← add_vadd, _root_.sub_add_cancel]⟩⟩
  have hA_erg_μ := eventuallyEmptyOrUniv_iff.mp <|
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := G) (μ := μ) hA_meas
      (fun g ↦ by rw [hA_inv g])
  have hA_erg_ν := eventuallyEmptyOrUniv_iff.mp <|
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := G) (μ := ν) hA_meas
      (fun g ↦ by rw [hA_inv g])
  by_cases hlamA : lam A = 0
  · left
    have hlamB : lam B = 0 := (measure_congr hAB).symm.trans hlamA
    have hf_le : f ≤ᵐ[lam] fun _ ↦ (1 : ℝ≥0∞) := by
      rw [Filter.EventuallyLE, ae_iff]
      convert hlamB using 2
      ext x
      simp [B]
    let D : Set X := {x : X | f x < 1}
    have hD_meas : MeasurableSet D := hf_meas measurableSet_Iio
    have hlamD : lam D = 0 := by
      by_contra hD_pos
      have hlt : ∫⁻ x in D, f x ∂lam < ∫⁻ _ in D, (1 : ℝ≥0∞) ∂lam :=
        setLIntegral_strict_mono hD_meas hD_pos measurable_const
          (by rw [Measure.setLIntegral_rnDeriv hμ_ac]; exact (measure_lt_top μ D).ne)
          (Filter.Eventually.of_forall fun _ hx ↦ hx)
      have hle_compl : ∫⁻ x in Dᶜ, f x ∂lam ≤ ∫⁻ _ in Dᶜ, (1 : ℝ≥0∞) ∂lam :=
        setLIntegral_mono_ae' hD_meas.compl (hf_le.mono fun _ hx _ ↦ hx)
      have hsum_f : ∫⁻ x in D, f x ∂lam + ∫⁻ x in Dᶜ, f x ∂lam = 1 := by
        rw [lintegral_add_compl f hD_meas, Measure.lintegral_rnDeriv hμ_ac, measure_univ]
      have hsum_1 : ∫⁻ _ in D, (1 : ℝ≥0∞) ∂lam + ∫⁻ _ in Dᶜ, (1 : ℝ≥0∞) ∂lam = 1 := by
        rw [lintegral_add_compl _ hD_meas, lintegral_const, one_mul, measure_univ]
      have hfin_compl : ∫⁻ x in Dᶜ, f x ∂lam ≠ ∞ :=
        ne_top_of_le_ne_top (by simp [measure_ne_top lam Dᶜ]) hle_compl
      exact (ENNReal.add_lt_add_of_lt_of_le hfin_compl hlt hle_compl).ne
        (hsum_f.trans hsum_1.symm)
    have hf_eq : f =ᵐ[lam] fun _ ↦ (1 : ℝ≥0∞) := by
      have hge : (fun _ : X ↦ (1 : ℝ≥0∞)) ≤ᵐ[lam] f := by
        rw [Filter.EventuallyLE, ae_iff]
        convert hlamD using 2
        ext x
        simp [D]
      exact hf_le.antisymm hge
    have hμ_lam : μ = lam := by
      calc μ = lam.withDensity f := (Measure.withDensity_rnDeriv_eq μ lam hμ_ac).symm
        _ = lam.withDensity 1 := withDensity_congr_ae hf_eq
        _ = lam := withDensity_one
    ext s _
    have heq_s : μ s = (2 : ℝ≥0∞)⁻¹ * μ s + (2 : ℝ≥0∞)⁻¹ * ν s := by
      conv_lhs => rw [hμ_lam]
      simp [lam]
    have hmul2 : 2 * μ s = μ s + ν s := by
      have h2 := congrArg (2 * ·) heq_s
      rwa [mul_add, ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul] at h2
    rw [two_mul] at hmul2
    exact (ENNReal.add_right_inj (measure_ne_top μ s)).mp hmul2
  · right
    have hlamB_pos : lam B ≠ 0 := fun h0 ↦ hlamA ((measure_congr hAB).trans h0)
    have hlt_A : lam A < μ A := by
      calc lam A = lam B := measure_congr hAB
        _ = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂lam := by simp
        _ < ∫⁻ x in B, f x ∂lam := setLIntegral_strict_mono hB_meas hlamB_pos hf_meas
            (by simp [measure_ne_top lam B]) (Filter.Eventually.of_forall fun _ hx ↦ hx)
        _ = ∫⁻ x in A, f x ∂lam := setLIntegral_congr hAB.symm
        _ = μ A := Measure.setLIntegral_rnDeriv hμ_ac A
    have hμA_one : μ Aᶜ = 0 := by
      rcases hA_erg_μ with hμ_univ | hμ0
      · exact ae_iff.mp hμ_univ
      · have h0 : μ A = 0 := by simpa [ae_iff] using hμ0
        rw [h0] at hlt_A
        exact False.elim (_root_.not_lt_zero hlt_A)
    have hμA_val : μ A = 1 := (prob_compl_eq_zero_iff hA_meas).mp hμA_one
    have hνA_zero : ν A = 0 := by
      rcases hA_erg_ν with hν_univ | hν0
      · have hν1 : ν A = 1 := (prob_compl_eq_zero_iff hA_meas).mp (ae_iff.mp hν_univ)
        have hlam1 : lam A = 1 := by
          simp [lam, hμA_val, hν1, ENNReal.inv_two_add_inv_two]
        rw [hlam1, hμA_val] at hlt_A
        exact False.elim (lt_irrefl 1 hlt_A)
      · simpa [ae_iff] using hν0
    exact ⟨Aᶜ, hA_meas.compl, hμA_one, by simpa using hνA_zero⟩

/-- Two distinct ergodic probability measures for the same measurable action of a countable
additive group `G` are mutually singular. -/
theorem ErgodicVAdd.mutuallySingular_of_ne {G X : Type*} [AddGroup G] [Countable G]
    [MeasurableSpace X] [AddAction G X] [MeasurableConstVAdd G X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ErgodicVAdd G X μ] [ErgodicVAdd G X ν] (h : μ ≠ ν) :
    μ.MutuallySingular ν :=
  (ErgodicVAdd.eq_or_mutuallySingular (G := G)).resolve_left h

end ErgodicSingularity

end MeasureTheory

namespace Dynamics

/-! ### Empirical Følner invariance and Misiurewicz variational principle on subshifts -/

section SubshiftVariationalPrinciple

private lemma vadd_subshift_eq_restrictShift_var {G A : Type*} [AddMonoid G] [TopologicalSpace A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (g : G) : (fun x : S ↦ g +ᵥ x) = S.restrictShift g :=
  funext fun x ↦ Subtype.ext ((hshift g x).trans (S.coe_restrictShift g x).symm)

private lemma secondCountableTopology_subshift {G A : Type*} [AddMonoid G] [Countable G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) :
    SecondCountableTopology S :=
  (@Topology.IsInducing.subtypeVal (G → A) _ (S : Set (G → A))).secondCountableTopology

private lemma metrizableSpace_probabilityMeasure_subshift {G A : Type*} [AddMonoid G] [Countable G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [MeasurableSpace S] [BorelSpace S] :
    TopologicalSpace.MetrizableSpace (ProbabilityMeasure S) := by
  have _ : SecondCountableTopology S := secondCountableTopology_subshift S
  have _ : TopologicalSpace.MetrizableSpace S :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable S
  infer_instance

private lemma tendsto_finset_sum_zero_var {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_measureReal_of_isClopen_of_tendsto {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto μs l (𝓝 ν)) {C : Set X} (hC : IsClopen C) :
    Tendsto (fun i ↦ (μs i : Measure X).real C) l (𝓝 ((ν : Measure X).real C)) := by
  have hcont : Continuous (C.indicator (1 : X → ℝ)) :=
    Continuous.indicator (fun a ha ↦ absurd (hC.frontier_eq ▸ ha) (Set.notMem_empty a))
      continuous_const
  let fb : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨C.indicator (1 : X → ℝ), hcont⟩
  have hint : ∀ m : Measure X, ∫ x, fb x ∂m = m.real C := fun m ↦
    MeasureTheory.integral_indicator_one hC.isOpen.measurableSet
  simpa only [hint] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fb

private lemma integral_folnerEmpiricalMeasure {G X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [VAdd G X]
    (hcont : ∀ a : G, Continuous (fun x : X ↦ a +ᵥ x))
    {E : Finset G} (hE : E.Nonempty) (μ : ProbabilityMeasure X)
    (f : BoundedContinuousFunction X ℝ) :
    ∫ x, f x ∂(folnerEmpiricalMeasure hE μ : Measure X) =
      (E.card : ℝ)⁻¹ * ∑ a ∈ E, ∫ x, f (a +ᵥ x) ∂(μ : Measure X) := by
  have isProb_map : ∀ a : G, IsProbabilityMeasure ((μ : Measure X).map (fun x : X ↦ a +ᵥ x)) :=
    fun a ↦ ⟨by
      rw [Measure.map_apply (hcont a).measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  rw [toMeasure_folnerEmpiricalMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_finsetSum_measure fun a _ ↦ by
      have _ := isProb_map a
      exact f.integrable (μ := (μ : Measure X).map (fun x : X ↦ a +ᵥ x))]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦
    integral_map (hcont a).measurable.aemeasurable f.continuous.aestronglyMeasurable

private lemma card_sdiff_image_add_eq {G : Type*} [AddGroup G] [DecidableEq G]
    (E : Finset G) (b : G) :
    (E \ E.image (· + b)).card = (E.image (· + b) \ E).card := by
  have hcard : (E.image (· + b)).card = E.card :=
    Finset.card_image_of_injective E (add_left_injective b)
  have h1 := Finset.card_sdiff_add_card_inter (E.image (· + b)) E
  have h2 := Finset.card_sdiff_add_card_inter E (E.image (· + b))
  rw [Finset.inter_comm] at h1
  omega

/-- Any weak-star limit along a subsequence `φ → ∞` of empirical Følner averages on a subshift `S`
is `G`-invariant. -/
theorem vaddInvariantMeasure_of_tendsto_folnerEmpiricalMeasure {G A : Type*}
    [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [MeasurableSpace S] [BorelSpace S]
    [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (μ : ℕ → ProbabilityMeasure S)
    {ν : ProbabilityMeasure S}
    (hν : Tendsto (fun k ↦ folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k))) atTop (𝓝 ν)) :
    VAddInvariantMeasure G S (ν : Measure S) := by
  have _ : TopologicalSpace.MetrizableSpace (ProbabilityMeasure S) :=
    metrizableSpace_probabilityMeasure_subshift S
  have hcont : ∀ a : G, Continuous (fun x : S ↦ a +ᵥ x) := fun a ↦ by
    rw [vadd_subshift_eq_restrictShift_var hshift a]
    exact S.continuous_restrictShift a
  refine ⟨fun g s hs ↦ ?_⟩
  let Tg : S → S := fun x ↦ g +ᵥ x
  have hTg_cont : Continuous Tg := hcont g
  let emp (k : ℕ) : ProbabilityMeasure S := folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k))
  have hmap_lim1 : Tendsto (fun k ↦ (emp k).map Tg) atTop (𝓝 (ν.map Tg)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous emp ν hν hTg_cont
  have hmap_lim2 : Tendsto (fun k ↦ (emp k).map Tg) atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hbase := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
    have hdiff : Tendsto (fun n : ℕ ↦
        (∫ x, f x ∂(((folnerEmpiricalMeasure (hF_ne n) (μ n)).map Tg :
          ProbabilityMeasure S) : Measure S)) -
          ∫ x, f x ∂(folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S)) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n ↦ 2 * ‖f‖ * (((F n).image (· + g) \ F n).card : ℝ) / (F n).card)
        (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs, ProbabilityMeasure.toMeasure_map,
          integral_map hTg_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
        let fg : BoundedContinuousFunction S ℝ := f.compContinuous ⟨Tg, hTg_cont⟩
        change |(∫ x, fg x ∂(folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S)) -
          ∫ x, f x ∂(folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S)| ≤ _
        rw [integral_folnerEmpiricalMeasure hcont (hF_ne n) (μ n) fg,
          integral_folnerEmpiricalMeasure hcont (hF_ne n) (μ n) f, ← mul_sub]
        let h : G → ℝ := fun a ↦ ∫ x, f (a +ᵥ x) ∂(μ n : Measure S)
        have hfg_sum : ∑ a ∈ F n, ∫ x, fg (a +ᵥ x) ∂(μ n : Measure S) =
            ∑ b ∈ (F n).image (· + g), h b := by
          rw [Finset.sum_image (fun a₁ _ a₂ _ hab ↦ add_right_cancel hab)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [fg, Tg, BoundedContinuousFunction.compContinuous_apply,
            ContinuousMap.coe_mk, h]
          congr 1; ext x; rw [← add_vadd, add_comm g a]
        change |((F n).card : ℝ)⁻¹ * ((∑ a ∈ F n, ∫ x, fg (a +ᵥ x) ∂(μ n : Measure S)) -
          ∑ a ∈ F n, h a)| ≤ _
        rw [hfg_sum, _root_.abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        let A := (F n).image (· + g)
        have hsdiff_card : (F n \ A).card = (A \ F n).card := card_sdiff_image_add_eq (F n) g
        have hsub_eq : (∑ b ∈ A, h b) - ∑ b ∈ F n, h b =
            (∑ b ∈ A \ F n, h b) - ∑ b ∈ F n \ A, h b := by
          have sA : ∑ b ∈ A, h b = ∑ b ∈ A \ F n, h b + ∑ b ∈ A ∩ F n, h b := by
            conv_lhs => rw [← Finset.sdiff_union_inter A (F n)]
            exact Finset.sum_union (Finset.disjoint_sdiff_inter A (F n))
          have sB : ∑ b ∈ F n, h b = ∑ b ∈ F n \ A, h b + ∑ b ∈ F n ∩ A, h b := by
            conv_lhs => rw [← Finset.sdiff_union_inter (F n) A]
            exact Finset.sum_union (Finset.disjoint_sdiff_inter (F n) A)
          rw [sA, sB, Finset.inter_comm (F n) A]
          ring
        have hh_bd : ∀ b : G, |h b| ≤ ‖f‖ := fun b ↦ by
          have _ : IsFiniteMeasure (μ n : Measure S) := inferInstance
          calc |∫ x, f (b +ᵥ x) ∂(μ n : Measure S)|
              ≤ ∫ x, |f (b +ᵥ x)| ∂(μ n : Measure S) := abs_integral_le_integral_abs
            _ ≤ ∫ _, ‖f‖ ∂(μ n : Measure S) := integral_mono
                ((f.compContinuous ⟨_, hcont b⟩).integrable (μ := (μ n : Measure S))).abs
                (integrable_const _) fun x ↦ (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm _
            _ = ‖f‖ := by simp
        have hsum1 : |∑ b ∈ A \ F n, h b| ≤ ((A \ F n).card : ℝ) * ‖f‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun b _ ↦ hh_bd b).trans_eq (by simp))
        have hsum2 : |∑ b ∈ F n \ A, h b| ≤ ((A \ F n).card : ℝ) * ‖f‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun b _ ↦ hh_bd b).trans_eq (by simp [hsdiff_card]))
        rw [hsub_eq]
        linarith [abs_sub (∑ b ∈ A \ F n, h b) (∑ b ∈ F n \ A, h b)]
      · have hf0 := (hF_folner g).const_mul (2 * ‖f‖)
        simpa [mul_div_assoc] using hf0
    have hsum := (hdiff.comp hφ).add hbase
    dsimp only [Function.comp_apply] at hsum
    simpa only [_root_.sub_add_cancel, zero_add] using hsum
  have heq_prob : ν.map Tg = ν := tendsto_nhds_unique hmap_lim1 hmap_lim2
  have heq_meas : (ν : Measure S).map Tg = (ν : Measure S) := by
    rw [← ProbabilityMeasure.toMeasure_map ν (f := Tg), heq_prob]
  calc (ν : Measure S) (Tg ⁻¹' s)
      = ((ν : Measure S).map Tg) s := (Measure.map_apply hTg_cont.measurable hs).symm
    _ = (ν : Measure S) s := by rw [heq_meas]

private lemma shearer_sum_le_of_strong_subadditive {G : Type*} [AddCommGroup G] [DecidableEq G]
    (ψ : Finset G → ℝ) (hψ_empty : ψ ∅ = 0) (hψ_mono : Monotone ψ)
    (hψ_sub : ∀ E₁ E₂ : Finset G, ψ (E₁ ∪ E₂) + ψ (E₁ ∩ E₂) ≤ ψ E₁ + ψ E₂)
    {L W E E' : Finset G} (hE' : E' ⊆ E)
    (hcov : ∀ x ∈ E', W.card ≤ (L.filter fun a ↦ x ∈ W.image (· + a)).card) :
    (W.card : ℝ) * ψ E' ≤ ∑ a ∈ L, ψ (W.image (· + a)) := by
  let U (l : List G) (r : ℕ) : Finset G :=
    E.filter fun x ↦ r ≤ (l.filter fun a ↦ x ∈ W.image (· + a)).length
  have hstep : ∀ l : List G,
      ∑ r ∈ Finset.Icc 1 W.card, ψ (U l r) ≤ (l.map fun a ↦ ψ (W.image (· + a))).sum := by
    intro l
    induction l with
    | nil =>
      have h0 : ∀ r ∈ Finset.Icc 1 W.card, ψ (U [] r) = ψ ∅ := fun r hr ↦ by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        congr 1; ext x
        simp only [U, List.filter_nil, List.length_nil]
        exact ⟨fun h ↦ by have := (Finset.mem_filter.mp h).2; omega,
          fun h ↦ absurd h (Finset.notMem_empty _)⟩
      rw [Finset.sum_congr rfl h0]
      simp [hψ_empty]
    | cons a l ih =>
      let B : Finset G := W.image (· + a) ∩ E
      let V (r : ℕ) : Finset G := U l r ∩ B
      have hlen_a (x : G) :
          ((a :: l).filter fun h ↦ x ∈ W.image (· + h)).length =
            (l.filter fun h ↦ x ∈ W.image (· + h)).length +
              if x ∈ W.image (· + a) then 1 else 0 := by
        by_cases hx : x ∈ W.image (· + a) <;>
          simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte,
            List.length_cons, add_zero]
      have hU_eq (r : ℕ) (hr : 1 ≤ r) : U (a :: l) r = U l r ∪ V (r - 1) := by
        ext x
        by_cases hxE : x ∈ E
        · by_cases hxB : x ∈ W.image (· + a)
          · simp only [U, V, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hlen_a,
              hxE, hxB, true_and, and_true, ↓reduceIte]; omega
          · simp only [U, V, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hlen_a,
              hxE, hxB, true_and, false_and, and_false, or_false, ↓reduceIte, add_zero]
        · simp only [U, V, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hxE,
            false_and, or_self]
      have hU_inter (r : ℕ) (hr : 1 ≤ r) : U l r ∩ V (r - 1) = V r := by
        ext x
        by_cases hxE : x ∈ E
        · by_cases hxB : x ∈ W.image (· + a)
          · simp only [V, U, B, Finset.mem_inter, Finset.mem_filter, hxE, hxB, true_and, and_true]
            omega
          · simp only [V, U, B, Finset.mem_inter, Finset.mem_filter, hxE, hxB, true_and,
              false_and, and_false]
        · simp only [V, U, B, Finset.mem_inter, Finset.mem_filter, hxE, false_and]
      have htel (r : ℕ) (hr : r ∈ Finset.Icc 1 W.card) :
          ψ (U (a :: l) r) + ψ (V r) ≤ ψ (U l r) + ψ (V (r - 1)) := by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [hU_eq r hr1, ← hU_inter r hr1]
        exact hψ_sub _ _
      have hsum_tel : ∑ r ∈ Finset.Icc 1 W.card, ψ (U (a :: l) r) + ψ (V W.card) ≤
          ∑ r ∈ Finset.Icc 1 W.card, ψ (U l r) + ψ (V 0) := by
        rcases Nat.eq_zero_or_pos W.card with hW0 | _
        · simp [hW0, V, U]
        · have hsub_sum := Finset.sum_le_sum htel
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsub_sum
          have hshift_r : ∑ r ∈ Finset.Icc 1 W.card, ψ (V (r - 1)) =
              ∑ r ∈ Finset.Icc 0 (W.card - 1), ψ (V r) := by
            refine Finset.sum_nbij' (fun r ↦ r - 1) (fun r ↦ r + 1) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
            · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
            · intro r hr; rw [Finset.mem_Icc] at hr; omega
            · intro _ _; omega
            · intro _ _; rfl
          have hIcc_top : Finset.Icc 1 W.card = insert W.card (Finset.Icc 1 (W.card - 1)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hIcc_bot : Finset.Icc 0 (W.card - 1) = insert 0 (Finset.Icc 1 (W.card - 1)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_top : W.card ∉ Finset.Icc 1 (W.card - 1) := by simp
          have hnot_bot : (0 : ℕ) ∉ Finset.Icc 1 (W.card - 1) := by simp
          have hV_top : ∑ r ∈ Finset.Icc 1 W.card, ψ (V r) =
              ψ (V W.card) + ∑ r ∈ Finset.Icc 1 (W.card - 1), ψ (V r) := by
            rw [hIcc_top, Finset.sum_insert hnot_top]
          rw [hV_top, hshift_r, hIcc_bot, Finset.sum_insert hnot_bot] at hsub_sum
          linarith
      have hV_nn : 0 ≤ ψ (V W.card) := hψ_empty ▸ hψ_mono (Finset.empty_subset _)
      have hV0_le : ψ (V 0) ≤ ψ (W.image (· + a)) :=
        hψ_mono (Finset.inter_subset_right.trans Finset.inter_subset_left)
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
  have hsub_cov : ∀ r ∈ Finset.Icc 1 W.card, E' ⊆ U L.toList r := fun r hr x hxE' ↦ by
    simp only [U, Finset.mem_filter]
    refine ⟨hE' hxE', ?_⟩
    have hfilt_eq : (L.toList.filter fun a ↦ x ∈ W.image (· + a)).length =
        (L.filter fun a ↦ x ∈ W.image (· + a)).card := by
      rw [← List.toFinset_card_of_nodup (L.nodup_toList.filter _)]
      congr 1; ext a; simp
    rw [hfilt_eq]
    exact (Finset.mem_Icc.mp hr).2.trans (hcov x hxE')
  calc (W.card : ℝ) * ψ E'
      = ∑ _ ∈ Finset.Icc 1 W.card, ψ E' := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, _root_.nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 W.card, ψ (U L.toList r) :=
        Finset.sum_le_sum fun r hr ↦ hψ_mono (hsub_cov r hr)
    _ ≤ (L.toList.map fun a ↦ ψ (W.image (· + a))).sum := hstep L.toList
    _ = ∑ a ∈ L, ψ (W.image (· + a)) := L.sum_map_toList _

/-- **Misiurewicz upper semicontinuity lower bound on subshifts**: if empirical Følner averages of
probability measures `μ (φ k)` along `φ → ∞` converge weak-star to `ν`, then the `limsup` of the
normalized time-zero join entropies of `μ (φ k)` is bounded above by the base-2 dynamical entropy
of `ν`. -/
theorem limsup_condPartitionEntropySigmaBase2_le_of_tendsto_folnerEmpiricalMeasure
    {G A : Type*} [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [MeasurableSpace S] [BorelSpace S]
    [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (μ : ℕ → ProbabilityMeasure S)
    {ν : ProbabilityMeasure S}
    (hν : Tendsto (fun k ↦ folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k))) atTop (𝓝 ν)) :
    Filter.limsup (fun k ↦
      MeasureTheory.condPartitionEntropySigmaBase2 (μ (φ k) : Measure S)
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F (φ k))
          (Finpartition.ofFibers fun x : S ↦ x.1 0)) ⊥ /
        (F (φ k)).card) atTop ≤
      MeasureTheory.dynamicalEntropyBase2 (ν : Measure S) (fun a x ↦ a +ᵥ x) F := by
  have _ : VAddInvariantMeasure G S (ν : Measure S) :=
    vaddInvariantMeasure_of_tendsto_folnerEmpiricalMeasure S hshift hF_ne hF_folner hφ μ hν
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let P₀ : Finpartition (Set.univ : Set S) := Finpartition.ofFibers fun x : S ↦ x.1 0
  have hP₀_meas : ∀ B ∈ P₀.parts, MeasurableSet B := fun B hB ↦ by
    obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
    exact ((isOpen_discrete _).preimage
      ((@continuous_apply G (fun _ ↦ A) _ 0).comp continuous_subtype_val)).measurableSet
  have hT_cont : ∀ a : G, Continuous (fun x : S ↦ a +ᵥ x) := fun a ↦ by
    rw [vadd_subshift_eq_restrictShift_var hshift a]
    exact S.continuous_restrictShift a
  have hT_meas : ∀ a : G, Measurable (fun x : S ↦ a +ᵥ x) := fun a ↦ (hT_cont a).measurable
  have hT_add : ∀ a b : G, (fun x : S ↦ a +ᵥ x) ∘ (fun x : S ↦ b +ᵥ x) =
      fun x : S ↦ (a + b) +ᵥ x := fun a b ↦ funext fun x ↦ (add_vadd a b x).symm
  have hW_bound : ∀ {W : Finset G}, W.Nonempty →
      Filter.limsup (fun k ↦
        MeasureTheory.condPartitionEntropySigmaBase2 (μ (φ k) : Measure S)
          (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F (φ k)) P₀) ⊥ /
          (F (φ k)).card) atTop ≤
      MeasureTheory.condPartitionEntropySigmaBase2 (ν : Measure S)
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) W P₀) ⊥ / W.card := by
    intro W hW
    have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
    let JW := MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) W P₀
    have hJW_meas : ∀ D ∈ JW.parts, MeasurableSet D :=
      MeasureTheory.measurableSet_of_mem_finpartitionVAddJoin hT_meas hP₀_meas (F := W)
    have hn_le : ∀ n : ℕ,
        MeasureTheory.condPartitionEntropySigmaBase2 (μ n : Measure S)
          (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P₀) ⊥ / (F n).card ≤
        MeasureTheory.condPartitionEntropySigmaBase2
          (folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S) JW ⊥ / W.card +
        (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ) / (F n).card) *
          Real.logb 2 P₀.parts.card := fun n ↦ by
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
      let m : Measure S := (μ n : Measure S)
      let ψ : Finset G → ℝ := fun E ↦
        MeasureTheory.condPartitionEntropySigmaBase2 m
          (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E P₀) ⊥
      have hψ_empty : ψ ∅ = 0 := by
        simp [ψ, MeasureTheory.finpartitionVAddJoin_empty,
          MeasureTheory.condPartitionEntropySigmaBase2_def,
          MeasureTheory.condPartitionEntropySigma_top_finpartition, _root_.zero_div]
      have hψ_mono : Monotone ψ := fun E₁ E₂ hE ↦
        sub_nonneg.mp (MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le
          (μ := m) bot_le hT_meas hP₀_meas hE).1
      have hψ_sub : ∀ E₁ E₂ : Finset G, ψ (E₁ ∪ E₂) + ψ (E₁ ∩ E₂) ≤ ψ E₁ + ψ E₂ :=
        MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_union_add_inter_le
          (μ := m) bot_le hT_meas hP₀_meas
      let E' : Finset G := (F n).filter fun x ↦ ∀ w ∈ W, x - w ∈ F n
      have hE'_sub : E' ⊆ F n := Finset.filter_subset _ _
      have hcov : ∀ x ∈ E', W.card ≤ ((F n).filter fun a ↦ x ∈ W.image (· + a)).card :=
        fun x hx ↦ by
          have hxF : ∀ w ∈ W, x - w ∈ F n := (Finset.mem_filter.mp hx).2
          have hinj : Set.InjOn (fun w : G ↦ x - w) (W : Set G) :=
            fun w₁ _ w₂ _ h12 ↦ sub_right_injective h12
          have hsub_img : W.image (fun w ↦ x - w) ⊆
              (F n).filter fun a ↦ x ∈ W.image (· + a) := fun a ha ↦ by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
            exact Finset.mem_filter.mpr ⟨hxF w hw,
              Finset.mem_image.mpr ⟨w, hw, by abel⟩⟩
          simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub_img
      have hshearer := shearer_sum_le_of_strong_subadditive ψ hψ_empty hψ_mono hψ_sub hE'_sub hcov
      have htrans_a : ∀ a : G, ψ (W.image (· + a)) =
          MeasureTheory.condPartitionEntropySigmaBase2 (m.map (fun x : S ↦ a +ᵥ x)) JW ⊥ :=
        fun a ↦ by
          have isProb_a : IsProbabilityMeasure (m.map (fun x : S ↦ a +ᵥ x)) := ⟨by
            rw [Measure.map_apply (hT_meas a) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
          have hmp : MeasurePreserving (fun x : S ↦ a +ᵥ x) m (m.map (fun x : S ↦ a +ᵥ x)) :=
            ⟨hT_meas a, rfl⟩
          dsimp only [ψ]
          rw [← MeasureTheory.finpartitionVAddJoin_preimage hT_add W P₀ a,
            MeasureTheory.condPartitionEntropySigmaBase2_def,
            MeasureTheory.condPartitionEntropySigmaBase2_def,
            MeasureTheory.condPartitionEntropySigma_bot
              (fun _ hA ↦ Finpartition.measurableSet_of_mem_preimage hJW_meas (hT_meas a) hA),
            MeasureTheory.condPartitionEntropySigma_bot hJW_meas,
            hmp.partitionEntropy_preimage hJW_meas]
      have hconc : ((F n).card : ℝ)⁻¹ * ∑ a ∈ F n, ψ (W.image (· + a)) ≤
          MeasureTheory.condPartitionEntropySigmaBase2
            (folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S) JW ⊥ := by
        have isProb_a : ∀ a : G, IsProbabilityMeasure (m.map (fun x : S ↦ a +ᵥ x)) := fun a ↦ ⟨by
          rw [Measure.map_apply (hT_meas a) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        simp_rw [htrans_a, MeasureTheory.condPartitionEntropySigmaBase2_def]
        have hbot_a : ∀ a : G,
            MeasureTheory.condPartitionEntropySigma (m.map (fun x : S ↦ a +ᵥ x)) JW ⊥ =
              MeasureTheory.partitionEntropy (m.map (fun x : S ↦ a +ᵥ x)) JW := fun a ↦ by
          have _ := isProb_a a
          exact MeasureTheory.condPartitionEntropySigma_bot hJW_meas
        simp_rw [hbot_a]
        rw [← Finset.sum_div, ← mul_div_assoc, MeasureTheory.condPartitionEntropySigma_bot hJW_meas]
        refine div_le_div_of_nonneg_right ?_ hlog2.le
        simp_rw [MeasureTheory.partitionEntropy_def]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun D _ ↦ ?_
        have havg : ((F n).card : ℝ)⁻¹ * ∑ a ∈ F n, (m.map (fun x : S ↦ a +ᵥ x)).real D =
            (folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S).real D := by
          rw [Measure.real, toMeasure_folnerEmpiricalMeasure]
          simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
            ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          congr 1
          refine (ENNReal.toReal_sum fun a _ ↦ ?_).symm
          have _ := isProb_a a
          exact measure_ne_top _ D
        have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := F n)
          (w := fun _ ↦ ((F n).card : ℝ)⁻¹)
          (p := fun a ↦ (m.map (fun x : S ↦ a +ᵥ x)).real D)
          (fun _ _ ↦ inv_nonneg.mpr hFn_pos.le)
          (by rw [Finset.sum_const, _root_.nsmul_eq_mul, mul_inv_cancel₀ hFn_pos.ne'])
          (fun _ _ ↦ measureReal_nonneg)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
        rwa [havg] at hjensen
      have hsdiff_ent := (MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le
        (μ := m) bot_le hT_meas hP₀_meas hE'_sub).2
      have hsdiff_sub : F n \ E' ⊆ W.biUnion fun w ↦ F n \ (F n).image (· + w) := fun x hx ↦ by
        obtain ⟨hxF, hxnot⟩ := Finset.mem_sdiff.mp hx
        have hex : ∃ w ∈ W, x - w ∉ F n := by
          by_contra hall; push Not at hall
          exact hxnot (Finset.mem_filter.mpr ⟨hxF, hall⟩)
        obtain ⟨w, hwW, hxw⟩ := hex
        refine Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_sdiff.mpr ⟨hxF, fun himg ↦ ?_⟩⟩
        obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp himg
        exact hxw (by simpa using hyF)
      have hcard_sdiff : ((F n \ E').card : ℝ) ≤
          ∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ) := by
        have hnat : (F n \ E').card ≤ ∑ w ∈ W, ((F n).image (· + w) \ F n).card :=
          (Finset.card_le_card hsdiff_sub).trans
            (Finset.card_biUnion_le.trans_eq
              (Finset.sum_congr rfl fun w _ ↦ card_sdiff_image_add_eq (F n) w))
        exact_mod_cast hnat
      have hE'_div : ψ E' / (F n).card ≤
          MeasureTheory.condPartitionEntropySigmaBase2
            (folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S) JW ⊥ / W.card := by
        have h1 := mul_le_mul_of_nonneg_left hshearer (inv_nonneg.mpr hFn_pos.le)
        have h2 := h1.trans hconc
        have h3 := div_le_div_of_nonneg_right h2 hW_pos.le
        have hlhs : ((F n).card : ℝ)⁻¹ * ((W.card : ℝ) * ψ E') / (W.card : ℝ) =
            ψ E' / (F n).card := by
          field_simp [hFn_pos.ne', hW_pos.ne']
        rwa [hlhs] at h3
      have hlogP_nn : 0 ≤ Real.logb 2 P₀.parts.card := by
        by_cases hcard0 : P₀.parts.card = 0
        · simp [hcard0]
        · exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero hcard0)
      have hF_le : ψ (F n) ≤ ψ E' +
          (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ)) * Real.logb 2 P₀.parts.card := by
        linarith [hsdiff_ent, mul_le_mul_of_nonneg_right hcard_sdiff hlogP_nn]
      calc ψ (F n) / (F n).card
          ≤ (ψ E' + (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ)) *
              Real.logb 2 P₀.parts.card) / (F n).card :=
            div_le_div_of_nonneg_right hF_le hFn_pos.le
        _ = ψ E' / (F n).card +
            (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ) / (F n).card) *
              Real.logb 2 P₀.parts.card := by
            rw [add_div, mul_div_right_comm, Finset.sum_div]
        _ ≤ MeasureTheory.condPartitionEntropySigmaBase2
              (folnerEmpiricalMeasure (hF_ne n) (μ n) : Measure S) JW ⊥ / W.card +
            (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ) / (F n).card) *
              Real.logb 2 P₀.parts.card := by linarith
    have hJW_lim : Tendsto (fun k ↦
        MeasureTheory.condPartitionEntropySigmaBase2
          (folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k)) : Measure S) JW ⊥ / W.card) atTop
        (𝓝 (MeasureTheory.condPartitionEntropySigmaBase2 (ν : Measure S) JW ⊥ / W.card)) := by
      have hpart_lim : Tendsto (fun k ↦
          MeasureTheory.partitionEntropy
            (folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k)) : Measure S) JW) atTop
          (𝓝 (MeasureTheory.partitionEntropy (ν : Measure S) JW)) := by
        simp_rw [MeasureTheory.partitionEntropy_def]
        refine tendsto_finsetSum JW.parts fun D hD ↦ ?_
        have hcl : IsClopen D := isClopen_of_mem_finpartitionVAddJoin_subshift hshift W hD
        exact (Real.continuous_negMulLog.tendsto _).comp
          (tendsto_measureReal_of_isClopen_of_tendsto hν hcl)
      have hcond_eq : ∀ m : Measure S, [IsProbabilityMeasure m] →
          MeasureTheory.condPartitionEntropySigmaBase2 m JW ⊥ / W.card =
            (MeasureTheory.partitionEntropy m JW / Real.log 2) / W.card := fun m _ ↦ by
        rw [MeasureTheory.condPartitionEntropySigmaBase2_def,
          MeasureTheory.condPartitionEntropySigma_bot hJW_meas]
      simp_rw [hcond_eq]
      exact (hpart_lim.div_const (Real.log 2)).div_const (W.card : ℝ)
    have herr_lim : Tendsto (fun k ↦
        (∑ w ∈ W, (((F (φ k)).image (· + w) \ F (φ k)).card : ℝ) / (F (φ k)).card) *
          Real.logb 2 P₀.parts.card) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦
          (∑ w ∈ W, (((F n).image (· + w) \ F n).card : ℝ) / (F n).card) *
            Real.logb 2 P₀.parts.card) atTop (𝓝 0) := by
        simpa using (tendsto_finset_sum_zero_var W fun w _ ↦ hF_folner w).mul_const
          (Real.logb 2 P₀.parts.card)
      exact h0.comp hφ
    have hrhs_lim : Tendsto (fun k ↦
        MeasureTheory.condPartitionEntropySigmaBase2
          (folnerEmpiricalMeasure (hF_ne (φ k)) (μ (φ k)) : Measure S) JW ⊥ / W.card +
        (∑ w ∈ W, (((F (φ k)).image (· + w) \ F (φ k)).card : ℝ) / (F (φ k)).card) *
          Real.logb 2 P₀.parts.card) atTop
        (𝓝 (MeasureTheory.condPartitionEntropySigmaBase2 (ν : Measure S) JW ⊥ / W.card)) := by
      simpa using hJW_lim.add herr_lim
    have hlhs_lo : atTop.IsBoundedUnder (· ≥ ·) (fun k ↦
        MeasureTheory.condPartitionEntropySigmaBase2 (μ (φ k) : Measure S)
          (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F (φ k)) P₀) ⊥ /
          (F (φ k)).card) :=
      isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun k ↦ div_nonneg
        (MeasureTheory.condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _)⟩
    exact (Filter.limsup_le_limsup (Eventually.of_forall fun k ↦ hn_le (φ k))
      hlhs_lo.isCoboundedUnder_le hrhs_lim.isBoundedUnder_le).trans_eq hrhs_lim.limsup_eq
  have hP₀_gen := iSup_comap_generateFrom_subshift_eq S hshift
  rw [MeasureTheory.dynamicalEntropyBase2_eq_of_generates hF_ne hF_folner hP₀_meas hP₀_gen,
    MeasureTheory.dynamicalPartitionEntropyBase2_def,
    MeasureTheory.condDynamicalPartitionEntropyBase2_eq_sInf_of_folner
      (μ := (ν : Measure S)) bot_le (fun _ ↦ MeasurableSpace.comap_bot) hT_meas hP₀_meas
      hF_ne hF_folner]
  refine le_csInf ⟨_, ⟨F 0, hF_ne 0, rfl⟩⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  exact hW_bound hW

/-- For every finite window `E` on a nonempty subshift `S`, there exists a Borel probability
measure `μ` on `S` (uniform across the `E`-cylinders) whose base-2 time-zero `E`-join entropy
equals `log₂ |(LanguageOn S E).ncard|`. -/
theorem exists_uniformPatternMeasure_subshift {G A : Type*} [AddMonoid G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (E : Finset G) :
    ∃ μ : ProbabilityMeasure S,
      MeasureTheory.condPartitionEntropySigmaBase2 (μ : Measure S)
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E
          (Finpartition.ofFibers fun x : S ↦ x.1 0)) ⊥ =
        Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) E).ncard : ℝ) := by
  classical
  let J := MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E
    (Finpartition.ofFibers fun x : S ↦ x.1 0)
  have hJ_meas : ∀ D ∈ J.parts, MeasurableSet D :=
    fun D hD ↦ (isClopen_of_mem_finpartitionVAddJoin_subshift hshift E hD).isOpen.measurableSet
  have hJ_ne : J.parts.Nonempty := by
    let x₀ : S := Classical.arbitrary S
    have hsup : (⋃ D ∈ J.parts, D) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using J.sup_parts
    obtain ⟨D, hD, _⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x₀)
    exact ⟨D, hD⟩
  have hcard_pos : (0 : ℝ) < J.parts.card := Nat.cast_pos.mpr hJ_ne.card_pos
  let pt (D : ↥J.parts) : S := (Set.nonempty_iff_ne_empty.mpr (J.ne_bot D.2)).choose
  have hpt_mem : ∀ D : ↥J.parts, pt D ∈ D.1 :=
    fun D ↦ (Set.nonempty_iff_ne_empty.mpr (J.ne_bot D.2)).choose_spec
  let m : Measure S := (J.parts.card : ℝ≥0∞)⁻¹ • ∑ D ∈ J.parts.attach, Measure.dirac (pt D)
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, smul_apply, sum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_attach, nsmul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hJ_ne.card_pos.ne')
      (ENNReal.natCast_ne_top _)⟩
  refine ⟨⟨m, hm_prob⟩, ?_⟩
  change MeasureTheory.condPartitionEntropySigmaBase2 m J ⊥ = _
  have hm_atom : ∀ B ∈ J.parts, m.real B = (J.parts.card : ℝ)⁻¹ := fun B hB ↦ by
    rw [Measure.real]
    simp only [m, smul_apply, sum_apply, Measure.dirac_apply' _ (hJ_meas B hB), smul_eq_mul]
    have hsum1 : (∑ D ∈ J.parts.attach, B.indicator (1 : S → ℝ≥0∞) (pt D)) = 1 := by
      rw [Finset.sum_eq_single ⟨B, hB⟩]
      · exact Set.indicator_of_mem (hpt_mem ⟨B, hB⟩) _
      · intro D _ hDB
        have hne : D.1 ≠ B := fun hEq ↦ hDB (Subtype.ext hEq)
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (J.disjoint D.2 hB hne) (hpt_mem D)) _
      · intro hnot
        exact absurd (Finset.mem_attach _ ⟨B, hB⟩) hnot
    rw [hsum1, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard_eq : J.parts.card =
      (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) E).ncard :=
    card_parts_finpartitionVAddJoin_subshift hshift E
  rw [MeasureTheory.condPartitionEntropySigmaBase2_def,
    MeasureTheory.condPartitionEntropySigma_bot hJ_meas, MeasureTheory.partitionEntropy_def,
    Finset.sum_congr rfl fun B hB ↦ congrArg Real.negMulLog (hm_atom B hB),
    Finset.sum_const, _root_.nsmul_eq_mul, Real.negMulLog, Real.log_inv, ← hcard_eq]
  dsimp only [Real.logb]
  field_simp [hcard_pos.ne']

private lemma exists_strictMono_tendsto_limsup {u : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hM : ∀ n, u n ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 (Filter.limsup u atTop)) := by
  let L : ℝ := Filter.limsup u atTop
  have hub : atTop.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of (r := (· ≤ ·)) ⟨M, hM⟩
  have hlb : atTop.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of (r := (· ≥ ·)) ⟨0, h0⟩
  have hstep : ∀ N k : ℕ, ∃ n ≥ N, L - 1 / ((k : ℝ) + 1) < u n := fun N k ↦ by
    have hlt : L - 1 / ((k : ℝ) + 1) < L := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_lt_limsup hlb.isCoboundedUnder_le hlt) N
  let φ : ℕ → ℕ := fun k ↦
    Nat.rec (hstep 0 0).choose (fun i prev ↦ (hstep (prev + 1) (i + 1)).choose) k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_of_succ_le (hstep (φ i + 1) (i + 1)).choose_spec.1
  have hφ_lb : ∀ k : ℕ, L - 1 / ((k : ℝ) + 1) < u (φ k) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ i => exact (hstep (φ i + 1) (i + 1)).choose_spec.2
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt (by linarith : L < L + ε) hub)
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div] using h1
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hinv_zero ε hε
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hhi : u (φ k) < L + ε := hN₁ (φ k) ((le_max_left _ _).trans ( hk.trans (hφ_mono.id_le k)))
  have h1k : 1 / ((k : ℝ) + 1) < ε := by
    have hd := hN₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    exact hd
  have hlo : L - ε < u (φ k) := by linarith [hφ_lb k]
  rw [Function.comp_apply, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Existence of a measure of maximal entropy on subshifts**: every nonempty subshift `S` over a
countable discrete abelian group `G` and finite discrete alphabet `A` admits a `G`-invariant Borel
probability measure achieving `actionCoverEntropyBase2 F` along any Følner sequence `F`. -/
theorem exists_isMeasureOfMaximalEntropyAction_subshift {G A : Type*}
    [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0)) :
    ∃ ν : Measure S, IsMeasureOfMaximalEntropyAction (G := G) (X := S) F ν := by
  classical
  let x₀ : S := Classical.arbitrary S
  let _ : Inhabited A := ⟨x₀.1 0⟩
  have _ : TopologicalSpace.MetrizableSpace (ProbabilityMeasure S) :=
    metrizableSpace_probabilityMeasure_subshift S
  choose μ hμ using fun n : ℕ ↦ exists_uniformPatternMeasure_subshift S hshift (F n)
  let u : ℕ → ℝ := fun n ↦
    Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
      (F n).card
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ by
    have hfin : (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).Finite :=
      Set.Finite.subset (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq
        (A := A) (F n)) fun p hp ↦ by
          obtain ⟨x, _, rfl⟩ := SymbolicDynamics.FullShift.mem_languageOn_iff.mp hp
          exact SymbolicDynamics.FullShift.Pattern.fromConfig_support x (F n)
    have hpos : 1 ≤ (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard :=
      (Set.ncard_pos hfin).mpr ⟨SymbolicDynamics.FullShift.Pattern.fromConfig x₀.1 (F n),
        SymbolicDynamics.FullShift.mem_languageOn_iff.mpr ⟨x₀.1, x₀.2, rfl⟩⟩
    exact div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hpos)) (Nat.cast_nonneg _)
  let P₀ : Finpartition (Set.univ : Set S) := Finpartition.ofFibers fun x : S ↦ x.1 0
  have hu_bdd : ∀ n, u n ≤ Real.logb 2 P₀.parts.card := fun n ↦ by
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    dsimp only [u]
    rw [← hμ n]
    have hT_meas : ∀ a : G, Measurable (fun x : S ↦ a +ᵥ x) := fun a ↦ by
      rw [vadd_subshift_eq_restrictShift_var hshift a]
      exact (S.continuous_restrictShift a).measurable
    have hP₀_meas : ∀ B ∈ P₀.parts, MeasurableSet B := fun B hB ↦ by
      obtain ⟨y₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
      exact ((isOpen_discrete _).preimage
        ((@continuous_apply G (fun _ ↦ A) _ 0).comp continuous_subtype_val)).measurableSet
    have hbd := MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb
      (μ := (μ n : Measure S)) bot_le hT_meas (F n) hP₀_meas
    exact (div_le_iff₀ hFn_pos).mpr (by rwa [mul_comm] at hbd)
  obtain ⟨φ₁, hφ₁_mono, hφ₁_lim⟩ := exists_strictMono_tendsto_limsup hu_nn hu_bdd
  obtain ⟨ν, _, φ₂, hφ₂_mono, hν_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k ↦ folnerEmpiricalMeasure (hF_ne (φ₁ k)) (μ (φ₁ k))) (fun _ ↦ Set.mem_univ _)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_top : Tendsto φ atTop atTop := hφ₁_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop
  have hν_inv : VAddInvariantMeasure G S (ν : Measure S) :=
    vaddInvariantMeasure_of_tendsto_folnerEmpiricalMeasure S hshift hF_ne hF_folner hφ_top μ hν_lim
  have hmisi := limsup_condPartitionEntropySigmaBase2_le_of_tendsto_folnerEmpiricalMeasure
    S hshift hF_ne hF_folner hφ_top μ hν_lim
  have hu_φ_lim : Tendsto (u ∘ φ) atTop (𝓝 (Filter.limsup u atTop)) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hseq_eq : (fun k ↦
      MeasureTheory.condPartitionEntropySigmaBase2 (μ (φ k) : Measure S)
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F (φ k))
          (Finpartition.ofFibers fun x : S ↦ x.1 0)) ⊥ / (F (φ k)).card) = u ∘ φ := by
    ext k; dsimp only [Function.comp_apply, u]; rw [hμ (φ k)]
  rw [hseq_eq, hu_φ_lim.limsup_eq] at hmisi
  have hgoodwyn := dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2
    S hshift hF_ne hF_folner (ν : Measure S)
  have htop_eq := actionCoverEntropyBase2_subshift_eq S hshift hF_ne hF_folner
  refine ⟨(ν : Measure S), isMeasureOfMaximalEntropyAction_iff.mpr
    ⟨ν.prop, hν_inv, le_antisymm hgoodwyn ?_⟩⟩
  rw [htop_eq]
  exact EReal.coe_le_coe_iff.mpr hmisi

/-- **Goodwyn–Misiurewicz variational principle on subshifts**: on a nonempty subshift `S` over a
countable discrete abelian group `G` and finite discrete alphabet `A`, the base-2 open-cover
topological entropy along a Følner sequence `F` equals the supremum of base-2 Kolmogorov–Sinai
entropies over all `G`-invariant Borel probability measures on `S`. -/
theorem actionCoverEntropyBase2_subshift_eq_iSup {G A : Type*}
    [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0)) :
    actionCoverEntropyBase2 (G := G) (X := S) F =
      ⨆ (ν : Measure S) (_ : IsProbabilityMeasure ν) (_ : VAddInvariantMeasure G S ν),
        ((MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ν, hν⟩ :=
      exists_isMeasureOfMaximalEntropyAction_subshift S hshift hF_ne hF_folner
    obtain ⟨hprob, hinv, hent⟩ := isMeasureOfMaximalEntropyAction_iff.mp hν
    rw [← hent]
    exact le_iSup_of_le ν (le_iSup_of_le hprob (le_iSup_of_le hinv le_rfl))
  · refine iSup_le fun ν ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
    exact dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2 S hshift hF_ne hF_folner ν

/-- **Weak-star equidistribution on intrinsically ergodic subshifts**: if `(S, G)` is intrinsically
ergodic along a Følner sequence `F` with unique measure of maximal entropy `κ`, the normalized
log-pattern count converges to `h`, and each `μ n` achieves maximal time-zero `F n`-join entropy
`log₂ |(LanguageOn S (F n)).ncard|`, then `folnerEmpiricalMeasure (hF_ne n) (μ n)` converges
weak-star to `κ`. -/
theorem tendsto_folnerEmpiricalMeasure_of_isIntrinsicallyErgodicAction {G A : Type*}
    [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (S : SymbolicDynamics.FullShift.Subshift A G)
    [MeasurableSpace S] [BorelSpace S] [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (hIE : IsIntrinsicallyErgodicAction G S F)
    {κ : Measure S} (hκ : IsMeasureOfMaximalEntropyAction (G := G) (X := S) F κ)
    {h : ℝ} (hlim : Tendsto (fun n ↦
      Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
        (F n).card) atTop (𝓝 h))
    (μ : ℕ → ProbabilityMeasure S)
    (hμ : ∀ n, MeasureTheory.condPartitionEntropySigmaBase2 (μ n : Measure S)
      (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n)
        (Finpartition.ofFibers fun x : S ↦ x.1 0)) ⊥ =
        Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ)) :
    Tendsto (fun n ↦ folnerEmpiricalMeasure (hF_ne n) (μ n)) atTop
      (𝓝 ⟨κ, (isMeasureOfMaximalEntropyAction_iff.mp hκ).1⟩) := by
  have hκ_prob : IsProbabilityMeasure κ := (isMeasureOfMaximalEntropyAction_iff.mp hκ).1
  have _ : Nonempty S := nonempty_of_isProbabilityMeasure κ
  have _ : TopologicalSpace.MetrizableSpace (ProbabilityMeasure S) :=
    metrizableSpace_probabilityMeasure_subshift S
  have htop_eq : actionCoverEntropyBase2 (G := G) (X := S) F = (h : EReal) := by
    rw [actionCoverEntropyBase2_subshift_eq S hshift hF_ne hF_folner, hlim.limsup_eq]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ν, _, ms, hms_mono, hν_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k ↦ folnerEmpiricalMeasure (hF_ne (ns k)) (μ (ns k))) (fun _ ↦ Set.mem_univ _)
  let φ : ℕ → ℕ := ns ∘ ms
  have hφ_top : Tendsto φ atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hν_inv : VAddInvariantMeasure G S (ν : Measure S) :=
    vaddInvariantMeasure_of_tendsto_folnerEmpiricalMeasure S hshift hF_ne hF_folner hφ_top μ hν_lim
  have hmisi := limsup_condPartitionEntropySigmaBase2_le_of_tendsto_folnerEmpiricalMeasure
    S hshift hF_ne hF_folner hφ_top μ hν_lim
  let u : ℕ → ℝ := fun n ↦
    Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
      (F n).card
  have hu_φ : Tendsto (u ∘ φ) atTop (𝓝 h) := hlim.comp hφ_top
  have hseq_eq : (fun k ↦
      MeasureTheory.condPartitionEntropySigmaBase2 (μ (φ k) : Measure S)
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F (φ k))
          (Finpartition.ofFibers fun x : S ↦ x.1 0)) ⊥ / (F (φ k)).card) = u ∘ φ := by
    ext k; dsimp only [Function.comp_apply, u]; rw [hμ (φ k)]
  rw [hseq_eq, hu_φ.limsup_eq] at hmisi
  have hgoodwyn := dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2
    S hshift hF_ne hF_folner (ν : Measure S)
  have hν_mme : IsMeasureOfMaximalEntropyAction (G := G) (X := S) F (ν : Measure S) :=
    isMeasureOfMaximalEntropyAction_iff.mpr
      ⟨ν.prop, hν_inv, le_antisymm hgoodwyn (htop_eq ▸ EReal.coe_le_coe_iff.mpr hmisi)⟩
  obtain ⟨_, _, huniq⟩ := isIntrinsicallyErgodicAction_iff.mp hIE
  have hν_eq : ν = ⟨κ, hκ_prob⟩ :=
    Subtype.ext ((huniq (ν : Measure S) hν_mme).trans (huniq κ hκ).symm)
  exact ⟨ms, hν_eq ▸ hν_lim⟩

end SubshiftVariationalPrinciple

/-! ### Explicit intrinsic-ergodicity and ergodic-singularity witnesses -/

section SharpnessWitnesses

private lemma folner_Icc_int_var (b : ℤ) :
    Tendsto (fun n : ℕ ↦
      ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
        Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) /
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).card)) atTop (𝓝 0) := by
  have hcard : ∀ n : ℕ, (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := fun n ↦ by
    rw [Int.card_Icc]; omega
  have hsdiff_le : ∀ n : ℕ,
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
        Finset.Icc (-(n : ℤ)) (n : ℤ)).card ≤ b.natAbs := fun n ↦ by
    by_cases hb : 0 ≤ b
    · have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
          Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Ioc (n : ℤ) ((n : ℤ) + b) := fun x hx ↦ by
        obtain ⟨hx_img, hx_not⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
        rw [Finset.mem_Icc] at hy hx_not; rw [Finset.mem_Ioc]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ioc]; omega)
    · have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
          Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Ico (-(n : ℤ) + b) (-(n : ℤ)) := fun x hx ↦ by
        obtain ⟨hx_img, hx_not⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
        rw [Finset.mem_Icc] at hy hx_not; rw [Finset.mem_Ico]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
  refine squeeze_zero (g := fun n : ℕ ↦ (b.natAbs : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ (hcard n).symm ▸
      div_le_div_of_nonneg_right (by exact_mod_cast hsdiff_le n) (by positivity)) ?_
  have hinv : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2 * n + 1 by omega) tendsto_id))
  simpa [div_eq_mul_inv] using hinv.const_mul (b.natAbs : ℝ)

/-- The singleton constant-`0` subshift `Subshift.hull {fun _ : ℤ ↦ (0 : Fin 2)}` along `[-n, n]`
is intrinsically ergodic. -/
theorem isIntrinsicallyErgodicAction_constZeroSubshift_int_fin_two :
    let S := SymbolicDynamics.FullShift.Subshift.hull ({fun _ : ℤ ↦ (0 : Fin 2)} : Set (ℤ → Fin 2))
    let _ : AddAction ℤ S :=
      { vadd := fun g x ↦ S.restrictShift g x
        zero_vadd := S.restrictShift_zero
        add_vadd := fun g₁ g₂ x ↦ add_comm g₁ g₂ ▸ S.restrictShift_add g₂ g₁ x }
    IsIntrinsicallyErgodicAction ℤ S (fun n : ℕ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
  intro S _
  let z0 : ℤ → Fin 2 := fun _ ↦ 0
  have hz0_mem : z0 ∈ S :=
    SymbolicDynamics.FullShift.Subshift.subset_hull ({z0} : Set (ℤ → Fin 2)) rfl
  let s0 : S := ⟨z0, hz0_mem⟩
  have _ : Nonempty S := ⟨s0⟩
  have hS_eq : (S : Set (ℤ → Fin 2)) = {z0} := by
    rw [SymbolicDynamics.FullShift.Subshift.coe_hull]
    have horb : (⋃ g : ℤ, SymbolicDynamics.FullShift.shift g '' ({z0} : Set (ℤ → Fin 2))) =
        {z0} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
      exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [horb, IsClosed.closure_eq isClosed_singleton]
  have hF_ne : ∀ n : ℕ, (Finset.Icc (-(n : ℤ)) (n : ℤ)).Nonempty :=
    fun n ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨ν₀, hν₀⟩ := exists_isMeasureOfMaximalEntropyAction_subshift
    S (fun _ _ ↦ rfl) hF_ne folner_Icc_int_var
  refine isIntrinsicallyErgodicAction_iff.mpr ⟨ν₀, hν₀, fun ν hν ↦ ?_⟩
  have _ : IsProbabilityMeasure ν₀ := (isMeasureOfMaximalEntropyAction_iff.mp hν₀).1
  have _ : IsProbabilityMeasure ν := (isMeasureOfMaximalEntropyAction_iff.mp hν).1
  have hall_eq : ∀ x : S, x = s0 := fun x ↦ by
    apply Subtype.ext
    have hx : x.1 ∈ (S : Set (ℤ → Fin 2)) := x.2
    rwa [hS_eq, Set.mem_singleton_iff] at hx
  ext t _
  by_cases hs0 : s0 ∈ t
  · have ht : t = Set.univ := Set.eq_univ_of_forall fun x ↦ hall_eq x ▸ hs0
    rw [ht, measure_univ, measure_univ]
  · have ht : t = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hs0 (hall_eq x ▸ hx)
    rw [ht, measure_empty, measure_empty]

/-- On the two-point constant subshift `{0^ℤ, 1^ℤ}` along `[-n, n]`, the two Dirac fixed-point
measures are distinct, mutually singular `ℤ`-ergodic measures of maximal entropy `0`, witnessing
failure of intrinsic ergodicity. -/
theorem twoPointSubshift_mutuallySingular_and_not_intrinsicallyErgodic :
    let z0 : ℤ → Fin 2 := fun _ ↦ 0
    let z1 : ℤ → Fin 2 := fun _ ↦ 1
    let S := SymbolicDynamics.FullShift.Subshift.hull ({z0, z1} : Set (ℤ → Fin 2))
    let _ : AddAction ℤ S :=
      { vadd := fun g x ↦ S.restrictShift g x
        zero_vadd := S.restrictShift_zero
        add_vadd := fun g₁ g₂ x ↦ add_comm g₁ g₂ ▸ S.restrictShift_add g₂ g₁ x }
    let F : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
    ∃ μ₀ μ₁ : Measure S,
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
      ErgodicVAdd ℤ S μ₀ ∧ ErgodicVAdd ℤ S μ₁ ∧
      IsMeasureOfMaximalEntropyAction (G := ℤ) (X := S) F μ₀ ∧
      IsMeasureOfMaximalEntropyAction (G := ℤ) (X := S) F μ₁ ∧
      μ₀ ≠ μ₁ ∧ μ₀.MutuallySingular μ₁ ∧
      ¬ IsIntrinsicallyErgodicAction ℤ S F := by
  intro z0 z1 S _ F
  have hz0_mem : z0 ∈ S :=
    SymbolicDynamics.FullShift.Subshift.subset_hull ({z0, z1} : Set (ℤ → Fin 2)) (Or.inl rfl)
  have hz1_mem : z1 ∈ S :=
    SymbolicDynamics.FullShift.Subshift.subset_hull ({z0, z1} : Set (ℤ → Fin 2)) (Or.inr rfl)
  let s0 : S := ⟨z0, hz0_mem⟩
  let s1 : S := ⟨z1, hz1_mem⟩
  have _ : Nonempty S := ⟨s0⟩
  have _ : MeasurableConstVAdd ℤ S := ⟨fun g ↦ (S.continuous_restrictShift g).measurable⟩
  have hS_eq : (S : Set (ℤ → Fin 2)) = {z0, z1} := by
    rw [SymbolicDynamics.FullShift.Subshift.coe_hull]
    have horb : (⋃ g : ℤ, SymbolicDynamics.FullShift.shift g '' ({z0, z1} : Set (ℤ → Fin 2))) =
        {z0, z1} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨g, y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨0, x, hx, by simp⟩⟩
      rcases hy with rfl | rfl
      · left; exact hxy.symm
      · right; exact hxy.symm
    have hclosed : IsClosed ({z0, z1} : Set (ℤ → Fin 2)) :=
      ((Set.finite_singleton z1).insert z0).isClosed
    rw [horb, hclosed.closure_eq]
  have hs_ne : s0 ≠ s1 := fun hEq ↦ by
    have h01 : (0 : Fin 2) = 1 := congrFun (congrArg Subtype.val hEq) 0
    exact Fin.zero_ne_one h01
  have hfix : ∀ (s : S), (s = s0 ∨ s = s1) → ∀ g : ℤ, g +ᵥ s = s := fun s hs g ↦ by
    rcases hs with rfl | rfl <;> exact Subtype.ext rfl
  let mkErg : ∀ (s : S), (∀ g : ℤ, g +ᵥ s = s) → ErgodicVAdd ℤ S (Measure.dirac s) :=
    fun s hs_fix ↦
      let _ : VAddInvariantMeasure ℤ S (Measure.dirac s) := ⟨fun c t ht ↦ by
        rw [Measure.dirac_apply' _ (ht.preimage (measurable_const_vadd c)),
          Measure.dirac_apply' _ ht]
        by_cases hst : s ∈ t <;> simp [hs_fix c, hst]⟩
      { aeconst_of_forall_preimage_vadd_ae_eq := fun {t} ht _ ↦ by
          rw [eventuallyEmptyOrUniv_iff]
          by_cases hst : s ∈ t
          · left
            rw [ae_iff, show {x : S | ¬ x ∈ t} = tᶜ from rfl,
              Measure.dirac_apply' _ ht.compl]
            simp [hst]
          · right
            rw [ae_iff, show {x : S | ¬ x ∉ t} = t from by ext; simp,
              Measure.dirac_apply' _ ht]
            simp [hst] }
  have herg0 : ErgodicVAdd ℤ S (Measure.dirac s0) := mkErg s0 (hfix s0 (Or.inl rfl))
  have herg1 : ErgodicVAdd ℤ S (Measure.dirac s1) := mkErg s1 (hfix s1 (Or.inr rfl))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hpos_lang : ∀ n : ℕ,
      1 ≤ (SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard := fun n ↦ by
    have hfin : (SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).Finite :=
      Set.Finite.subset (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq
        (A := Fin 2) (F n)) fun p hp ↦ by
          obtain ⟨x, _, rfl⟩ := SymbolicDynamics.FullShift.mem_languageOn_iff.mp hp
          exact SymbolicDynamics.FullShift.Pattern.fromConfig_support x (F n)
    exact (Set.ncard_pos hfin).mpr ⟨SymbolicDynamics.FullShift.Pattern.fromConfig z0 (F n),
      SymbolicDynamics.FullShift.mem_languageOn_iff.mpr ⟨z0, hz0_mem, rfl⟩⟩
  have htop0 : actionCoverEntropyBase2 (G := ℤ) (X := S) F = 0 := by
    rw [actionCoverEntropyBase2_subshift_eq S (fun _ _ ↦ rfl) hF_ne folner_Icc_int_var]
    have hlim0 : Tendsto (fun n : ℕ ↦ Real.logb 2
        ((SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard : ℝ) /
          (F n).card) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ))
        (fun n ↦ div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hpos_lang n))
          (Nat.cast_nonneg _))
        (fun n ↦ ?_) ?_
      · have hcardF : (F n).card = 2 * n + 1 := by dsimp only [F]; rw [Int.card_Icc]; omega
        have hle2 :
            (SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard ≤ 2 := by
          have hsub : SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n) ⊆
              {SymbolicDynamics.FullShift.Pattern.fromConfig z0 (F n),
                SymbolicDynamics.FullShift.Pattern.fromConfig z1 (F n)} := by
            intro p hp
            obtain ⟨x, hx, rfl⟩ := SymbolicDynamics.FullShift.mem_languageOn_iff.mp hp
            rw [hS_eq] at hx
            rcases hx with rfl | rfl <;> simp
          exact (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
            ((Set.ncard_insert_le _ _).trans (by simp))
        have hlog1 : Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn
            (S : Set (ℤ → Fin 2)) (F n)).ncard : ℝ) ≤ 1 :=
          (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos_lang n)
            (by exact_mod_cast hle2)).trans_eq (Real.logb_self_eq_one one_lt_two)
        rw [hcardF]
        exact div_le_div_of_nonneg_right hlog1 (by positivity)
      · have hinv : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (Filter.tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2 * n + 1 by omega) tendsto_id))
        simpa [one_div] using hinv
    rw [hlim0.limsup_eq]
    rfl
  have hmme_of_erg : ∀ (μ : Measure S) [IsProbabilityMeasure μ] [ErgodicVAdd ℤ S μ],
      IsMeasureOfMaximalEntropyAction (G := ℤ) (X := S) F μ := fun μ _ _ ↦ by
    refine isMeasureOfMaximalEntropyAction_iff.mpr ⟨inferInstance, inferInstance, ?_⟩
    have hle := dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2
      S (fun _ _ ↦ rfl) hF_ne folner_Icc_int_var μ
    have hnn := MeasureTheory.dynamicalEntropyBase2_nonneg μ (fun a x ↦ a +ᵥ x) F
    rw [htop0] at hle ⊢
    exact le_antisymm hle (EReal.coe_nonneg.mpr hnn)
  have hmme0 : IsMeasureOfMaximalEntropyAction (G := ℤ) (X := S) F (Measure.dirac s0) :=
    @hmme_of_erg (Measure.dirac s0) inferInstance herg0
  have hmme1 : IsMeasureOfMaximalEntropyAction (G := ℤ) (X := S) F (Measure.dirac s1) :=
    @hmme_of_erg (Measure.dirac s1) inferInstance herg1
  have hμ_ne : (Measure.dirac s0 : Measure S) ≠ Measure.dirac s1 := fun hEq ↦ by
    have h10 : (Measure.dirac s0 : Measure S) {s0} = (Measure.dirac s1 : Measure S) {s0} :=
      congrArg (fun m : Measure S ↦ m {s0}) hEq
    have hm0 : (Measure.dirac s0 : Measure S) {s0} = 1 := by simp
    have hm1 : (Measure.dirac s1 : Measure S) {s0} = 0 := by simp [hs_ne.symm]
    rw [hm0, hm1] at h10
    exact one_ne_zero h10
  have hsing : (Measure.dirac s0 : Measure S).MutuallySingular (Measure.dirac s1) :=
    @MeasureTheory.ErgodicVAdd.mutuallySingular_of_ne ℤ S _ _ _ _ _
      (Measure.dirac s0) (Measure.dirac s1) inferInstance inferInstance herg0 herg1 hμ_ne
  have hnot_ie : ¬ IsIntrinsicallyErgodicAction ℤ S F := fun hIE ↦ by
    obtain ⟨_, _, huniq⟩ := isIntrinsicallyErgodicAction_iff.mp hIE
    exact hμ_ne ((huniq _ hmme0).trans (huniq _ hmme1).symm)
  exact ⟨Measure.dirac s0, Measure.dirac s1, inferInstance, inferInstance, herg0, herg1,
    hmme0, hmme1, hμ_ne, hsing, hnot_ie⟩

end SharpnessWitnesses

end Dynamics
