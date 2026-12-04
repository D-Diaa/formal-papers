module

public import PaperLib.Probability.MonteCarlo.AcceptanceComplement

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Discrete Proposal Repair on Gaussian Partitions

This module develops discrete proposal repair on monotone partitions of a standard normal variate
`Z ~ N(0, 1)` indexed by an arbitrary excluded subset `S ⊆ ℤ` with `0 < ∑'_{k ∈ S} π_k`:
1. The discrete acceptance probability `discreteRepairAcceptance` on `K = ⌊T_prop Z⌋`.
2. Measurability `measurable_discreteRepairAcceptance`, almost-everywhere bounds
   `ae_mem_Icc_discreteRepairAcceptance`, independence preservation `indepFun_discreteRepair_pair`,
   exact expectation `integral_discreteRepairAcceptance`, and residual-measure characterization
   `acceptanceResidualMeasure_discreteRepair`.
3. Direct non-recycled discrete proposal repair `hasLaw_discreteRepair` (pairing `K` accepted with
   probability `A` with an independent draw `R` proportional to `(π_k)_{k ∈ S}`), together with the
   uniform-recycled variant `hasLaw_discreteRepair_recycle`.
4. A concrete infinite-`S` non-vacuity witness `witness_discreteRepair_infiniteSet`.

## Main declarations

- `ProbabilityTheory.discreteRepairAcceptance`, `discreteRepairAcceptance_def`,
  `discreteRepairAcceptance_apply`.
- `ProbabilityTheory.measurable_discreteRepairAcceptance`,
  `ProbabilityTheory.ae_mem_Icc_discreteRepairAcceptance`,
  `ProbabilityTheory.indepFun_discreteRepair_pair`,
  `ProbabilityTheory.integral_discreteRepairAcceptance`,
  `ProbabilityTheory.acceptanceResidualMeasure_discreteRepair`.
- `ProbabilityTheory.hasLaw_discreteRepair`, `ProbabilityTheory.hasLaw_discreteRepair_recycle`,
  `ProbabilityTheory.witness_discreteRepair_infiniteSet`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Discrete Repair Acceptance Ratio and Moment Properties -/

section DiscreteProposalRepair

private lemma integrable_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} (hA : AEMeasurable A P)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) : Integrable A P :=
  Integrable.of_bound hA.aestronglyMeasurable 1 (hA_mem.mono fun _ hω ↦ by
    rw [Real.norm_of_nonneg hω.1]; exact hω.2)

private lemma summable_of_tsum_eq_one {pi : ℤ → ℝ} (hpi_sum : ∑' k, pi k = 1) : Summable pi := by
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at hpi_sum
  exact one_ne_zero hpi_sum.symm

private lemma summable_indicator_of_nonneg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f)
    (T : Set ℤ) : Summable (T.indicator f) :=
  hsum.of_nonneg_of_le (fun k ↦ indicator_nonneg (fun _ _ ↦ hf k) k)
    (fun k ↦ indicator_le_self' (fun _ _ ↦ hf k) k)

/-- Acceptance probability `A(ω)` for discrete proposal repair on a Gaussian partition
`⌊T_prop Z⌋`, equal to `piHat k ω / (|I_k| * φ(Z ω))` when `k = ⌊T_prop (Z ω)⌋ ∉ S`,
`pi k > 0`, and `|I_k| > 0`, and `0` otherwise. -/
@[expose] def discreteRepairAcceptance {Ω : Type*} (pi : ℤ → ℝ) (S : Set ℤ) (T_prop : ℝ → ℝ)
    (piHat : ℤ → Ω → ℝ) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  Sᶜ.indicator (fun k ↦
    if 0 < pi k ∧ 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) then
      piHat k ω /
        (volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 (Z ω))
    else 0) ⌊T_prop (Z ω)⌋

/-- Definitional unfolding of `discreteRepairAcceptance`. -/
theorem discreteRepairAcceptance_def {Ω : Type*} (pi : ℤ → ℝ) (S : Set ℤ) (T_prop : ℝ → ℝ)
    (piHat : ℤ → Ω → ℝ) (Z : Ω → ℝ) :
    discreteRepairAcceptance pi S T_prop piHat Z = fun ω ↦
      Sᶜ.indicator (fun k ↦
        if 0 < pi k ∧ 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) then
          piHat k ω /
            (volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 (Z ω))
        else 0) ⌊T_prop (Z ω)⌋ := rfl

/-- Pointwise evaluation of `discreteRepairAcceptance`. -/
@[simp, grind =]
theorem discreteRepairAcceptance_apply {Ω : Type*} (pi : ℤ → ℝ) (S : Set ℤ) (T_prop : ℝ → ℝ)
    (piHat : ℤ → Ω → ℝ) (Z : Ω → ℝ) (ω : Ω) :
    discreteRepairAcceptance pi S T_prop piHat Z ω =
      Sᶜ.indicator (fun k ↦
        if 0 < pi k ∧ 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) then
          piHat k ω /
            (volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 (Z ω))
        else 0) ⌊T_prop (Z ω)⌋ := rfl

/-- Under the partition envelope bound on `I_k` for `k ∉ S` with `0 < pi k`, the discrete repair
acceptance ratio lies in `[0, 1]` almost everywhere. -/
theorem ae_mem_Icc_discreteRepairAcceptance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {pi : ℤ → ℝ} {S : Set ℤ} {T_prop : ℝ → ℝ}
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (Z : Ω → ℝ) :
    ∀ᵐ ω ∂P, discreteRepairAcceptance pi S T_prop piHat Z ω ∈ Icc (0 : ℝ) 1 := by
  classical
  let N : ℤ → Set Ω := fun k ↦ {ω | ¬ (∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
    piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)}
  have hN_null : P (⋃ k : ℤ, if k ∉ S ∧ 0 < pi k then N k else ∅) = 0 :=
    measure_iUnion_null fun k ↦ by
      split_ifs with hk
      · exact ae_iff.mp (hpiHat_bound k hk.1 hk.2)
      · exact measure_empty
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
  rw [discreteRepairAcceptance_apply]
  by_cases hkS : ⌊T_prop (Z ω)⌋ ∈ S
  · simp [hkS]
  · rw [indicator_of_mem hkS]
    split_ifs with hk
    · refine ⟨div_nonneg (hpiHat_nonneg _ hkS hk.1 ω) (mul_nonneg measureReal_nonneg
        (gaussianPDFReal_nonneg 0 1 _)), ?_⟩
      have hωk : ω ∉ N ⌊T_prop (Z ω)⌋ := fun hmem ↦ hω (mem_iUnion.mpr ⟨⌊T_prop (Z ω)⌋, by
        simpa [hkS, hk.1] using hmem⟩)
      simp only [N, mem_ofPred_eq, not_not] at hωk
      exact (div_le_one (mul_pos (hI_pos _ hkS hk.1)
        (gaussianPDFReal_pos 0 1 _ one_ne_zero))).mpr (hωk (Z ω) (Int.floor_eq_iff.mp rfl))
    · simp

private lemma measurable_discreteRepair_pair (pi : ℤ → ℝ) (S : Set ℤ) {T_prop : ℝ → ℝ}
    (hT_prop : Monotone T_prop) :
    Measurable (fun q : ℝ × (ℤ → ℝ) ↦
      (⌊T_prop q.1⌋,
        discreteRepairAcceptance pi S T_prop (fun k q' ↦ q'.2 k) Prod.fst q)) := by
  classical
  have hK : Measurable (fun q : ℝ × (ℤ → ℝ) ↦ ⌊T_prop q.1⌋) :=
    Int.measurable_floor.comp (hT_prop.measurable.comp measurable_fst)
  refine hK.prodMk ?_
  have heval : Measurable (fun q : ℝ × (ℤ → ℝ) ↦ q.2 ⌊T_prop q.1⌋) := by
    refine measurable_of_Iic fun c ↦ ?_
    rw [show (fun q : ℝ × (ℤ → ℝ) ↦ q.2 ⌊T_prop q.1⌋) ⁻¹' Iic c =
        ⋃ k : ℤ, ((fun q : ℝ × (ℤ → ℝ) ↦ ⌊T_prop q.1⌋) ⁻¹' {k} ∩
          ((fun q : ℝ × (ℤ → ℝ) ↦ q.2 k) ⁻¹' Iic c)) by ext q; simp]
    exact MeasurableSet.iUnion fun k ↦ (hK (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp measurable_snd) measurableSet_Iic)
  rw [show discreteRepairAcceptance pi S T_prop (fun k (q' : ℝ × (ℤ → ℝ)) ↦ q'.2 k) Prod.fst =
      fun (q : ℝ × (ℤ → ℝ)) ↦ if ⌊T_prop q.1⌋ ∈
          {k : ℤ | k ∉ S ∧ 0 < pi k ∧ 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1))} then
        q.2 ⌊T_prop q.1⌋ /
          (volume.real (T_prop ⁻¹' Ico (⌊T_prop q.1⌋ : ℝ) (⌊T_prop q.1⌋ + 1)) *
            gaussianPDFReal 0 1 q.1)
      else 0 from funext fun q ↦ by
    rw [discreteRepairAcceptance_apply]
    by_cases hq : ⌊T_prop q.1⌋ ∈ S
    · simp [hq]
    · simp [hq]]
  exact Measurable.ite
    (hK (MeasurableSet.of_discrete
      (s := {k : ℤ | k ∉ S ∧ 0 < pi k ∧ 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1))})))
    (heval.div ((Measurable.of_discrete (f := fun k : ℤ ↦
      volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))).comp hK |>.mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_fst)))
    measurable_const

private lemma discreteRepairAcceptance_congr_apply {Ω : Type*} {pi : ℤ → ℝ} {S : Set ℤ}
    {T_prop : ℝ → ℝ} {piHat : ℤ → Ω → ℝ} {Z Z' : Ω → ℝ} {ω : Ω} (h : Z ω = Z' ω) :
    discreteRepairAcceptance pi S T_prop piHat Z ω =
      discreteRepairAcceptance pi S T_prop piHat Z' ω := by
  simp only [discreteRepairAcceptance_apply, h]

/-- Measurability of `discreteRepairAcceptance` when `T_prop` is monotone, `Z` is measurable,
and `piHat k` is measurable for every `k ∉ S` with `0 < pi k`. -/
theorem measurable_discreteRepairAcceptance {Ω : Type*} [MeasurableSpace Ω] (pi : ℤ → ℝ)
    (S : Set ℤ) {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop) {piHat : ℤ → Ω → ℝ}
    (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k)) {Z : Ω → ℝ} (hZ_meas : Measurable Z) :
    Measurable (discreteRepairAcceptance pi S T_prop piHat Z) := by
  classical
  let piHat' : ℤ → Ω → ℝ := fun k ω ↦ if k ∉ S ∧ 0 < pi k then piHat k ω else 0
  have hpiHat'_meas : ∀ k, Measurable (piHat' k) := fun k ↦ by
    dsimp only [piHat']
    by_cases hk : k ∉ S ∧ 0 < pi k
    · simp_rw [ite_eq_left hk]; exact hpiHat_meas k hk.1 hk.2
    · simp_rw [ite_eq_right hk]; exact measurable_const
  have h_eq : discreteRepairAcceptance pi S T_prop piHat Z =
      discreteRepairAcceptance pi S T_prop piHat' Z := by
    ext ω
    simp only [discreteRepairAcceptance_apply]
    by_cases hcS : ⌊T_prop (Z ω)⌋ ∈ S
    · simp [hcS]
    · rw [indicator_of_mem hcS, indicator_of_mem hcS]
      split_ifs with hc
      · dsimp only [piHat']
        rw [ite_eq_left (⟨hcS, hc.1⟩ : ⌊T_prop (Z ω)⌋ ∉ S ∧ 0 < pi ⌊T_prop (Z ω)⌋)]
      · rfl
  rw [h_eq]
  exact (measurable_discreteRepair_pair pi S hT_prop).snd.comp
    (hZ_meas.prodMk (measurable_pi_iff.mpr hpiHat'_meas))

/-- If `(Z, piHat)` is independent of `U` and `T_prop` is monotone, then `(⌊T_prop Z⌋, A)` is
independent of `U`. -/
theorem indepFun_discreteRepair_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (pi : ℤ → ℝ) (S : Set ℤ) {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    {piHat : ℤ → Ω → ℝ} {Z U : Ω → ℝ}
    (hU_indep : IndepFun (fun ω ↦ (Z ω, fun k ↦ piHat k ω)) U P) :
    IndepFun (fun ω ↦ (⌊T_prop (Z ω)⌋, discreteRepairAcceptance pi S T_prop piHat Z ω)) U P := by
  have hcomp := hU_indep.comp (measurable_discreteRepair_pair pi S hT_prop) measurable_id
  exact hcomp.congr (ae_of_all _ fun ω ↦ by
    ext <;> simp [discreteRepairAcceptance_apply]) (ae_eq_refl _)

private lemma setIntegral_discreteRepairAcceptance_singleton {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {pi : ℤ → ℝ} {S : Set ℤ} {T_prop : ℝ → ℝ}
    (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (k : ℤ) :
    ∫ ω in (fun ω ↦ ⌊T_prop (Z ω)⌋) ⁻¹' {k},
        discreteRepairAcceptance pi S T_prop piHat Z ω ∂P =
      Sᶜ.indicator (fun j ↦ if 0 < pi j then pi j else 0) k := by
  classical
  let I_k := T_prop ⁻¹' Ico (k : ℝ) (k + 1)
  have hI_k_meas : MeasurableSet I_k := hT_prop.measurable measurableSet_Ico
  rw [show (fun ω ↦ ⌊T_prop (Z ω)⌋) ⁻¹' {k} = Z ⁻¹' I_k by ext ω; simp [I_k, Int.floor_eq_iff]]
  by_cases hk : k ∉ S ∧ 0 < pi k
  · have hI_k_pos : 0 < volume.real I_k := hI_pos k hk.1 hk.2
    rw [indicator_of_mem hk.1, ite_eq_left hk.2]
    let g : ℝ → ℝ := fun z ↦ if z ∈ I_k then (volume.real I_k * gaussianPDFReal 0 1 z)⁻¹ else 0
    have hg_meas : Measurable g := Measurable.ite hI_k_meas
      (measurable_const.mul (measurable_gaussianPDFReal 0 1)).inv measurable_const
    have hind_eq : (Z ⁻¹' I_k).indicator (discreteRepairAcceptance pi S T_prop piHat Z) =
        fun ω ↦ g (Z ω) * piHat k ω := by
      ext ω; by_cases hω : Z ω ∈ I_k
      · rw [indicator_of_mem (show ω ∈ Z ⁻¹' I_k from hω), discreteRepairAcceptance_apply,
          Int.floor_eq_iff.mpr hω, indicator_of_mem hk.1, ite_eq_left ⟨hk.2, hI_k_pos⟩,
          div_eq_inv_mul]
        dsimp only [g]; rw [ite_eq_left hω]
      · simp [g, hω]
    rw [← integral_indicator (hZ_meas hI_k_meas), hind_eq]
    have hg_int : ∫ ω, g (Z ω) ∂P = 1 := by
      rw [← integral_map hZ_meas.aemeasurable hg_meas.aestronglyMeasurable, hZ.map_eq,
        gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
        TauCeti.Probability.integral_withDensity_ofReal
          (measurable_gaussianPDFReal 0 1).aemeasurable
          (ae_of_all _ (gaussianPDFReal_nonneg 0 1))]
      simp only [smul_eq_mul]
      rw [show (fun z ↦ gaussianPDFReal 0 1 z * g z) =
          I_k.indicator (fun _ ↦ (volume.real I_k)⁻¹) by
        ext z; by_cases hz : z ∈ I_k
        · dsimp only [g]
          rw [ite_eq_left hz, indicator_of_mem hz, mul_inv_rev]
          field_simp [(gaussianPDFReal_pos 0 1 z one_ne_zero).ne']
        · simp [g, hz],
        integral_indicator hI_k_meas, setIntegral_const, smul_eq_mul,
        mul_inv_cancel₀ hI_k_pos.ne']
    have hind_mul := IndepFun.integral_fun_mul_eq_mul_integral
      ((hpiHat_indep k hk.1 hk.2).symm.comp hg_meas measurable_id)
      (hg_meas.comp hZ_meas).aestronglyMeasurable
      (hpiHat_meas k hk.1 hk.2).aestronglyMeasurable
    dsimp only [Function.comp_apply, id_eq] at hind_mul
    rw [hind_mul, hg_int, hpiHat_exp k hk.1 hk.2, one_mul]
  · rw [show Sᶜ.indicator (fun j ↦ if 0 < pi j then pi j else 0) k = 0 by
      by_cases hkS : k ∈ S
      · simp [hkS]
      · have hnp : ¬ 0 < pi k := fun hpos ↦ hk ⟨hkS, hpos⟩
        simp [hkS, hnp]]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      rw [discreteRepairAcceptance_apply, Int.floor_eq_iff.mpr hω]
      by_cases hkS : k ∈ S
      · simp [hkS]
      · rw [indicator_of_mem hkS, ite_eq_right (fun h ↦ hk ⟨hkS, h.1⟩)]

private lemma discreteRepair_partition_summary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pi : ℤ → ℝ} (hpi_nonneg : ∀ k, 0 ≤ pi k)
    (hpi_sum : ∑' k, pi k = 1) (S : Set ℤ)
    {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    let μ : Measure ℤ := (Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))
    IsProbabilityMeasure μ ∧ (∀ k : ℤ, μ {k} = ENNReal.ofReal (pi k)) ∧
    Measurable (discreteRepairAcceptance pi S T_prop piHat Z) ∧
    (∀ᵐ ω ∂P, discreteRepairAcceptance pi S T_prop piHat Z ω ∈ Icc (0 : ℝ) 1) ∧
    (∀ k : ℤ, ∫ ω in (fun ω ↦ ⌊T_prop (Z ω)⌋) ⁻¹' {k},
      discreteRepairAcceptance pi S T_prop piHat Z ω ∂P = Sᶜ.indicator pi k) ∧
    (∫ ω, discreteRepairAcceptance pi S T_prop piHat Z ω ∂P = 1 - ∑' k : ℤ, S.indicator pi k) ∧
    (∀ B : Set ℤ, MeasurableSet B →
      ∫ ω in (fun ω ↦ ⌊T_prop (Z ω)⌋) ⁻¹' B,
        discreteRepairAcceptance pi S T_prop piHat Z ω ∂P ≤ μ.real B) := by
  classical
  intro μ
  have hpi_summable := summable_of_tsum_eq_one hpi_sum
  have hμ_sing : ∀ k : ℤ, μ {k} = ENNReal.ofReal (pi k) := fun k ↦ by
    rw [withDensity_apply _ (measurableSet_singleton k),
      ← lintegral_indicator (measurableSet_singleton k), lintegral_count]
    simp
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hpi_nonneg hpi_summable, hpi_sum, ENNReal.ofReal_one]⟩
  let A := discreteRepairAcceptance pi S T_prop piHat Z
  have hA_meas : Measurable A :=
    measurable_discreteRepairAcceptance pi S hT_prop hpiHat_meas hZ_meas
  have hA_mem := ae_mem_Icc_discreteRepairAcceptance P hI_pos hpiHat_nonneg hpiHat_bound Z
  have hsing : ∀ k : ℤ, ∫ ω in (fun ω ↦ ⌊T_prop (Z ω)⌋) ⁻¹' {k}, A ω ∂P = Sᶜ.indicator pi k :=
    fun k ↦ by
    rw [setIntegral_discreteRepairAcceptance_singleton P hT_prop hI_pos hpiHat_meas hZ_meas
      hpiHat_indep hpiHat_exp hZ k]
    by_cases hkS : k ∈ S
    · simp [hkS]
    · by_cases hk0 : 0 < pi k
      · simp [hkS, hk0]
      · have hpk0 : pi k = 0 := le_antisymm (not_lt.mp hk0) (hpi_nonneg k)
        simp [hkS, hpk0]
  let K : Ω → ℤ := fun ω ↦ ⌊T_prop (Z ω)⌋
  have hK_meas : Measurable K := Int.measurable_floor.comp (hT_prop.measurable.comp hZ_meas)
  have hA_int : Integrable A P := integrable_of_ae_mem_Icc hA_meas.aemeasurable hA_mem
  have hsum_A : ∫ ω, A ω ∂P = 1 - ∑' k : ℤ, S.indicator pi k := by
    rw [← setIntegral_univ, ← show (⋃ k : ℤ, K ⁻¹' {k}) = Set.univ by ext ω; simp [K],
      integral_iUnion (fun k ↦ hK_meas (measurableSet_singleton k))
        (fun i j hij ↦ (disjoint_singleton.mpr hij).preimage K) hA_int.integrableOn]
    dsimp only [K]
    simp_rw [hsing, show (fun k : ℤ ↦ Sᶜ.indicator pi k) = fun k : ℤ ↦ pi k - S.indicator pi k by
      ext k; by_cases hk : k ∈ S <;> simp [hk]]
    rw [Summable.tsum_sub hpi_summable (summable_indicator_of_nonneg hpi_nonneg hpi_summable S),
      hpi_sum]
  have hsub : ∀ B : Set ℤ, MeasurableSet B → ∫ ω in K ⁻¹' B, A ω ∂P ≤ μ.real B := fun B _ ↦ by
    have hset_B : ∫ ω in K ⁻¹' B, A ω ∂P = ∑' k : ℤ, (B ∩ Sᶜ).indicator pi k := by
      rw [show K ⁻¹' B = ⋃ k : ℤ, (if k ∈ B then K ⁻¹' {k} else ∅) by ext ω; simp [K],
        integral_iUnion (fun k ↦ by
          by_cases hkB : k ∈ B
          · rw [ite_eq_left hkB]; exact hK_meas (measurableSet_singleton k)
          · rw [ite_eq_right hkB]; exact MeasurableSet.empty)
          (fun i j hij ↦ by
            dsimp only [Function.onFun]
            by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
            · rw [ite_eq_left hi, ite_eq_left hj]; exact (disjoint_singleton.mpr hij).preimage K
            · rw [ite_eq_left hi, ite_eq_right hj]; exact disjoint_bot_right
            · rw [ite_eq_right hi]; exact disjoint_bot_left
            · rw [ite_eq_right hi]; exact disjoint_bot_left) hA_int.integrableOn]
      refine tsum_congr fun k ↦ ?_
      by_cases hkB : k ∈ B
      · rw [ite_eq_left hkB]
        exact (hsing k).trans (by by_cases hkS : k ∈ S <;> simp [hkB, hkS])
      · rw [ite_eq_right hkB, setIntegral_empty,
          indicator_of_notMem (fun (h : k ∈ B ∩ Sᶜ) ↦ hkB h.1)]
    have h_nnB : ∀ k : ℤ, 0 ≤ B.indicator pi k := fun k ↦
      indicator_nonneg (fun _ _ ↦ hpi_nonneg k) k
    have h_sumB := summable_indicator_of_nonneg hpi_nonneg hpi_summable B
    have hμ_B : μ.real B = ∑' k : ℤ, B.indicator pi k := by
      rw [measureReal_def, withDensity_apply _ MeasurableSet.of_discrete,
        ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count,
        show (fun k : ℤ ↦ B.indicator (fun k ↦ ENNReal.ofReal (pi k)) k) =
          fun k : ℤ ↦ ENNReal.ofReal (B.indicator pi k) by
          ext k; by_cases hk : k ∈ B <;> simp [hk],
        ← ENNReal.ofReal_tsum_of_nonneg h_nnB h_sumB, ENNReal.toReal_ofReal (tsum_nonneg h_nnB)]
    rw [hset_B, hμ_B]
    exact Summable.tsum_le_tsum
      (fun k ↦ by by_cases h1 : k ∈ B <;> by_cases h2 : k ∈ S <;> simp [h1, h2, hpi_nonneg k])
      (summable_indicator_of_nonneg hpi_nonneg hpi_summable (B ∩ Sᶜ))
      h_sumB
  exact ⟨hμ_prob, hμ_sing, hA_meas, hA_mem, hsing, hsum_A, hsub⟩

/-- Expected acceptance rate of the discrete proposal repair equals
`1 - ∑' k : ℤ, S.indicator pi k`. -/
theorem integral_discreteRepairAcceptance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pi : ℤ → ℝ} (hpi_nonneg : ∀ k, 0 ≤ pi k)
    (hpi_sum : ∑' k, pi k = 1) (S : Set ℤ)
    (hS_pos : 0 < ∑' k : ℤ, S.indicator pi k)
    {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    ∫ ω, discreteRepairAcceptance pi S T_prop piHat Z ω ∂P =
        1 - ∑' k : ℤ, S.indicator pi k ∧
      ∫ ω, discreteRepairAcceptance pi S T_prop piHat Z ω ∂P < 1 := by
  let Z' := hZ.aemeasurable.mk Z
  have hZZ' := hZ.aemeasurable.ae_eq_mk
  have hAA' : discreteRepairAcceptance pi S T_prop piHat Z =ᵐ[P]
      discreteRepairAcceptance pi S T_prop piHat Z' :=
    hZZ'.mono fun _ hω ↦ discreteRepairAcceptance_congr_apply hω
  obtain ⟨_, _, _, _, _, h_eq, _⟩ := discreteRepair_partition_summary P hpi_nonneg hpi_sum S
    hT_prop hI_pos hpiHat_meas hZ.aemeasurable.measurable_mk
    (fun k hkS hk0 ↦ (hpiHat_indep k hkS hk0).congr (ae_eq_refl _) hZZ')
    hpiHat_nonneg hpiHat_exp hpiHat_bound (hZ.congr hZZ'.symm)
  rw [integral_congr_ae hAA', h_eq]
  exact ⟨rfl, by linarith⟩

/-- Explicit characterization of the residual probability measure of `discreteRepairAcceptance`:
it assigns mass `pi k / ∑' j, S.indicator pi j` to `k ∈ S` and `0` to `k ∉ S`. -/
theorem acceptanceResidualMeasure_discreteRepair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pi : ℤ → ℝ} (hpi_nonneg : ∀ k, 0 ≤ pi k)
    (hpi_sum : ∑' k, pi k = 1) (S : Set ℤ)
    (hS_pos : 0 < ∑' k : ℤ, S.indicator pi k)
    {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    let μ : Measure ℤ := (Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))
    let K : Ω → ℤ := fun ω ↦ ⌊T_prop (Z ω)⌋
    let A : Ω → ℝ := discreteRepairAcceptance pi S T_prop piHat Z
    ∀ k : ℤ, acceptanceResidualMeasure μ P K A {k} =
      ENNReal.ofReal (S.indicator pi k / ∑' j : ℤ, S.indicator pi j) := by
  intro μ K A k
  obtain ⟨_, hμ_sing, hA_meas, hA_mem, hsing, hsum_A, hsub⟩ :=
    discreteRepair_partition_summary P hpi_nonneg hpi_sum S hT_prop hI_pos hpiHat_meas hZ_meas
      hpiHat_indep hpiHat_nonneg hpiHat_exp hpiHat_bound hZ
  have hK_meas : Measurable K := Int.measurable_floor.comp (hT_prop.measurable.comp hZ_meas)
  have hA_lt : ∫ ω, A ω ∂P < 1 := by
    change ∫ ω, discreteRepairAcceptance pi S T_prop piHat Z ω ∂P < 1
    rw [hsum_A]
    linarith
  rw [acceptanceResidualMeasure_apply μ P hK_meas hA_meas hA_mem hA_lt hsub
      (measurableSet_singleton k), measureReal_def, hμ_sing k,
    ENNReal.toReal_ofReal (hpi_nonneg k), hsing k, hsum_A,
    show 1 - (1 - ∑' j : ℤ, S.indicator pi j) = ∑' j : ℤ, S.indicator pi j by ring]
  by_cases hk : k ∈ S <;> simp [hk]

/-! ### 2. Direct Discrete Repair and Uniform Recycling Theorems -/

/-- **Discrete proposal repair** (direct independent residual variate): for any PMF `(π_k)_{k ∈ ℤ}`
and subset `S ⊆ ℤ` with `∑'_{k ∈ S} π_k > 0`, repairing `K = ⌊T_prop Z⌋` using independent
unbiased sub-envelope estimators `piHat k` on `k ∉ S` with `π_k > 0` gives `A ∈ [0, 1]` a.s., and
returning `K` on `{U ≤ A}` and an independent variate `R` with PMF proportional to
`(π_k)_{k ∈ S}` otherwise produces exact PMF `(π_k)_{k ∈ ℤ}`. -/
theorem hasLaw_discreteRepair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pi : ℤ → ℝ} (hpi_nonneg : ∀ k, 0 ≤ pi k)
    (hpi_sum : ∑' k, pi k = 1) (S : Set ℤ)
    (hS_pos : 0 < ∑' k : ℤ, S.indicator pi k)
    {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hYU : IndepFun (fun ω ↦ (⌊T_prop (Z ω)⌋, discreteRepairAcceptance pi S T_prop piHat Z ω)) U P)
    {R : Ω → ℤ} (hR_meas : Measurable R)
    (hR_law : ∀ k : ℤ, P (R ⁻¹' {k}) =
      ENNReal.ofReal (S.indicator pi k / ∑' j : ℤ, S.indicator pi j))
    (hR_indep : IndepFun
      (fun ω ↦ (⌊T_prop (Z ω)⌋, discreteRepairAcceptance pi S T_prop piHat Z ω, U ω)) R P) :
    let K : Ω → ℤ := fun ω ↦ ⌊T_prop (Z ω)⌋
    let A : Ω → ℝ := discreteRepairAcceptance pi S T_prop piHat Z
    let X : Ω → ℤ := fun ω ↦ if U ω ≤ A ω then K ω else R ω
    (∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) ∧
      HasLaw X ((Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))) P ∧
      (∀ k : ℤ, P (X ⁻¹' {k}) = ENNReal.ofReal (pi k)) := by
  intro K A X
  let Z' := hZ.aemeasurable.mk Z
  have hZ'_meas := hZ.aemeasurable.measurable_mk
  have hZZ' := hZ.aemeasurable.ae_eq_mk
  let K' : Ω → ℤ := fun ω ↦ ⌊T_prop (Z' ω)⌋
  let A' : Ω → ℝ := discreteRepairAcceptance pi S T_prop piHat Z'
  have hK'_meas : Measurable K' := Int.measurable_floor.comp (hT_prop.measurable.comp hZ'_meas)
  have hKK' : K =ᵐ[P] K' := hZZ'.mono fun ω hω ↦ by dsimp only [K, K']; rw [hω]
  have hAA' : A =ᵐ[P] A' := hZZ'.mono fun _ hω ↦ discreteRepairAcceptance_congr_apply hω
  have hZ' : HasLaw Z' (gaussianReal 0 1) P := hZ.congr hZZ'.symm
  have hpiHat_indep' : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z' P := fun k hkS hk0 ↦
    (hpiHat_indep k hkS hk0).congr (ae_eq_refl _) hZZ'
  obtain ⟨hμ_prob, hμ_sing, hA'_meas, hA'_mem, hsing_A', hA'_int_eq, hsub'⟩ :=
    discreteRepair_partition_summary P hpi_nonneg hpi_sum S hT_prop hI_pos hpiHat_meas hZ'_meas
      hpiHat_indep' hpiHat_nonneg hpiHat_exp hpiHat_bound hZ'
  have hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hA'_mem, hAA'] with ω hω hEq
    rwa [hEq]
  have hA'_lt : ∫ ω, A' ω ∂P < 1 := by
    change ∫ ω, discreteRepairAcceptance pi S T_prop piHat Z' ω ∂P < 1
    rw [hA'_int_eq]
    linarith
  let μ : Measure ℤ := (Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))
  have hR_res : HasLaw R (acceptanceResidualMeasure μ P K' A') P := by
    refine ⟨hR_meas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [Measure.map_apply hR_meas (measurableSet_singleton k), hR_law k,
      acceptanceResidualMeasure_discreteRepair P hpi_nonneg hpi_sum S hS_pos hT_prop hI_pos
        hpiHat_meas hZ'_meas hpiHat_indep' hpiHat_nonneg hpiHat_exp hpiHat_bound hZ' k]
  have hYU' : IndepFun (fun ω ↦ (K' ω, A' ω)) U P :=
    hYU.congr (hKK'.prodMk hAA') (ae_eq_refl _)
  have hR_indep' : IndepFun (fun ω ↦ (K' ω, A' ω, U ω)) R P :=
    hR_indep.congr (hKK'.prodMk (hAA'.prodMk (ae_eq_refl _))) (ae_eq_refl _)
  have hX'_law : HasLaw (fun ω ↦ if U ω ≤ A' ω then K' ω else R ω) μ P :=
    hasLaw_acceptanceComplement μ P hK'_meas hA'_meas hA'_mem hA'_lt hsub' hU hR_res hYU' hR_indep'
  have hXX' : X =ᵐ[P] fun ω ↦ if U ω ≤ A' ω then K' ω else R ω := by
    filter_upwards [hKK', hAA'] with ω hK hA
    dsimp only [X]
    rw [hK, hA]
  have hX_law : HasLaw X μ P := hX'_law.congr hXX'
  refine ⟨hA_mem, hX_law, fun k ↦ ?_⟩
  exact (hX_law.measure_eq (measurableSet_singleton k)).trans (hμ_sing k)

/-- **Discrete proposal repair with uniform recycling**: repairing a monotone Gaussian-partition
proposal `K = ⌊T_prop Z⌋` using independent unbiased sub-envelope estimators `piHat k` on `k ∉ S`
with `π_k > 0` and recycling rejected uniforms into a measurable residual sampler `T_comp`
supported on `S` yields exact target law `(π_k)_{k ∈ ℤ}`. -/
theorem hasLaw_discreteRepair_recycle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pi : ℤ → ℝ} (hpi_nonneg : ∀ k, 0 ≤ pi k)
    (hpi_sum : ∑' k, pi k = 1) (S : Set ℤ)
    {T_prop : ℝ → ℝ} (hT_prop : Monotone T_prop)
    (hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)))
    {piHat : ℤ → Ω → ℝ} (hpiHat_meas : ∀ k ∉ S, 0 < pi k → Measurable (piHat k))
    {Z : Ω → ℝ} (hpiHat_indep : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z P)
    (hpiHat_nonneg : ∀ k ∉ S, 0 < pi k → ∀ ω, 0 ≤ piHat k ω)
    (hpiHat_exp : ∀ k ∉ S, 0 < pi k → ∫ ω, piHat k ω ∂P = pi k)
    (hpiHat_bound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ T_prop ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (T_prop ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hYU : IndepFun (fun ω ↦ (⌊T_prop (Z ω)⌋, discreteRepairAcceptance pi S T_prop piHat Z ω)) U P)
    {T_comp : ℝ → ℤ} (hT_comp_meas : Measurable T_comp)
    (hT_comp : ∀ k : ℤ, (TauCeti.Probability.uniformMeasure 0 1).map T_comp {k} =
      ENNReal.ofReal (S.indicator pi k / ∑' j : ℤ, S.indicator pi j)) :
    let K : Ω → ℤ := fun ω ↦ ⌊T_prop (Z ω)⌋
    let A : Ω → ℝ := discreteRepairAcceptance pi S T_prop piHat Z
    let X : Ω → ℤ := fun ω ↦
      if 0 < A ω ∧ U ω < A ω then K ω else T_comp ((U ω - A ω) / (1 - A ω))
    (∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) ∧
      HasLaw X ((Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))) P ∧
      (∀ k : ℤ, P (X ⁻¹' {k}) = ENNReal.ofReal (pi k)) := by
  intro K A X
  let Z' := hZ.aemeasurable.mk Z
  have hZ'_meas := hZ.aemeasurable.measurable_mk
  have hZZ' := hZ.aemeasurable.ae_eq_mk
  let K' : Ω → ℤ := fun ω ↦ ⌊T_prop (Z' ω)⌋
  let A' : Ω → ℝ := discreteRepairAcceptance pi S T_prop piHat Z'
  have hK'_meas : Measurable K' := Int.measurable_floor.comp (hT_prop.measurable.comp hZ'_meas)
  have hKK' : K =ᵐ[P] K' := hZZ'.mono fun ω hω ↦ by dsimp only [K, K']; rw [hω]
  have hAA' : A =ᵐ[P] A' := hZZ'.mono fun _ hω ↦ discreteRepairAcceptance_congr_apply hω
  have hZ' : HasLaw Z' (gaussianReal 0 1) P := hZ.congr hZZ'.symm
  have hpiHat_indep' : ∀ k ∉ S, 0 < pi k → IndepFun (piHat k) Z' P := fun k hkS hk0 ↦
    (hpiHat_indep k hkS hk0).congr (ae_eq_refl _) hZZ'
  obtain ⟨hμ_prob, hμ_sing, hA'_meas, hA'_mem, hsing_A', hA'_int_eq, hsub'⟩ :=
    discreteRepair_partition_summary P hpi_nonneg hpi_sum S hT_prop hI_pos hpiHat_meas hZ'_meas
      hpiHat_indep' hpiHat_nonneg hpiHat_exp hpiHat_bound hZ'
  have hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hA'_mem, hAA'] with ω hω hEq
    rwa [hEq]
  have hS_pos : 0 < ∑' j : ℤ, S.indicator pi j := by
    have hS_nn : 0 ≤ ∑' j : ℤ, S.indicator pi j :=
      tsum_nonneg fun j ↦ indicator_nonneg (fun _ _ ↦ hpi_nonneg j) j
    by_contra hle
    push Not at hle
    have hS0 : (∑' j : ℤ, S.indicator pi j) = 0 := le_antisymm hle hS_nn
    have h1 := measure_iUnion (μ := (TauCeti.Probability.uniformMeasure 0 1).map T_comp)
      (fun _ _ hij ↦ disjoint_singleton.mpr hij) (fun _ ↦ measurableSet_singleton _)
    simp_rw [hT_comp, hS0, div_zero, ENNReal.ofReal_zero, tsum_zero] at h1
    rw [show (⋃ k : ℤ, ({k} : Set ℤ)) = Set.univ by ext x; simp,
      Measure.map_apply hT_comp_meas MeasurableSet.univ, Set.preimage_univ, measure_univ] at h1
    exact one_ne_zero h1
  have hA'_lt : ∫ ω, A' ω ∂P < 1 := by
    change ∫ ω, discreteRepairAcceptance pi S T_prop piHat Z' ω ∂P < 1
    rw [hA'_int_eq]
    linarith
  let μ : Measure ℤ := (Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))
  have hT_comp_law : (TauCeti.Probability.uniformMeasure 0 1).map T_comp =
      acceptanceResidualMeasure μ P K' A' := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [hT_comp k,
      acceptanceResidualMeasure_discreteRepair P hpi_nonneg hpi_sum S hS_pos hT_prop hI_pos
        hpiHat_meas hZ'_meas hpiHat_indep' hpiHat_nonneg hpiHat_exp hpiHat_bound hZ' k]
  have hYU' : IndepFun (fun ω ↦ (K' ω, A' ω)) U P :=
    hYU.congr (hKK'.prodMk hAA') (ae_eq_refl _)
  have hX'_law := hasLaw_acceptanceComplement_recycle_pos
    μ P hK'_meas hA'_meas hA'_mem hA'_lt hsub' hU hYU' hT_comp_meas hT_comp_law
  have hXX' : X =ᵐ[P] (fun ω ↦
      if 0 < A' ω ∧ U ω < A' ω then K' ω else T_comp ((U ω - A' ω) / (1 - A' ω))) := by
    filter_upwards [hKK', hAA'] with ω hK hA
    change (if 0 < A ω ∧ U ω < A ω then K ω else T_comp ((U ω - A ω) / (1 - A ω))) = _
    rw [hK, hA]
  have hX_law : HasLaw X μ P := hX'_law.congr hXX'
  refine ⟨hA_mem, hX_law, fun k ↦ ?_⟩
  exact (hX_law.measure_eq (measurableSet_singleton k)).trans (hμ_sing k)

end DiscreteProposalRepair

/-! ### 3. Concrete Infinite-`S` Non-Vacuity Witness -/

section DiscreteRepairWitness

private lemma geometricPmfWitness_nonneg (k : ℤ) :
    0 ≤ (if k = 0 then (1 / 10 : ℝ) else
      if 0 < k then (9 / 10) * (1 / 2 : ℝ) ^ k.toNat else 0) := by
  split_ifs <;> positivity

private lemma geometricPmfWitness_tsum :
    ∑' k : ℤ,
      (if k = 0 then (1 / 10 : ℝ) else if 0 < k then (9 / 10) * (1 / 2 : ℝ) ^ k.toNat else 0) =
      1 := by
  let pi : ℤ → ℝ := fun k ↦
    if k = 0 then 1 / 10 else if 0 < k then (9 / 10) * (1 / 2 : ℝ) ^ k.toNat else 0
  change ∑' k : ℤ, pi k = 1
  have hhalf : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have htsum_pos : ∑' n : ℕ, pi ((n + 1 : ℕ) : ℤ) = 9 / 10 := by
    have hfun : (fun n : ℕ ↦ pi ((n + 1 : ℕ) : ℤ)) =
        fun n : ℕ ↦ (9 / 10) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := by
      ext n
      dsimp only [pi]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [pow_succ]
    rw [hfun, tsum_mul_left, tsum_mul_right,
      tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hsplit : (∑' k : ℤ, pi k) = pi 0 + ∑' n : ℕ, pi ((n + 1 : ℕ) : ℤ) := by
    have h_inj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
    have h_nat : (∑' k : ℤ, pi k) = ∑' n : ℕ, pi n := by
      refine (h_inj.tsum_eq fun k hk ↦ ?_).symm
      have hk0 : 0 ≤ k := by
        by_contra hlt
        have hpk0 : pi k = 0 := by
          dsimp only [pi]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hk hpk0
      exact ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    have h_sum_nat : Summable (fun n : ℕ ↦ pi n) := by
      refine summable_nat_add_iff 1 |>.mp ?_
      have hfun : (fun n : ℕ ↦ pi ((n + 1 : ℕ) : ℤ)) =
          fun n : ℕ ↦ (9 / 20) * (1 / 2 : ℝ) ^ n := by
        ext n
        dsimp only [pi]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [pow_succ]; ring
      rw [show (fun n : ℕ ↦ pi ↑(n + 1)) =
          fun n : ℕ ↦ (9 / 20) * (1 / 2 : ℝ) ^ n from hfun]
      exact hhalf.mul_left _
    rw [h_nat, h_sum_nat.tsum_eq_zero_add]
    simp
  rw [hsplit, htsum_pos]
  dsimp only [pi]
  norm_num

/-- Active non-vacuity witness for `hasLaw_discreteRepair` on an **infinite** excluded set
`S = {k : ℤ | k ≠ 0}` over the canonical product space
`(gaussianReal 0 1 × uniformMeasure 0 1) × μ_S`. -/
theorem witness_discreteRepair_infiniteSet :
    let pi : ℤ → ℝ := fun k ↦
      if k = 0 then 1 / 10 else if 0 < k then (9 / 10) * (1 / 2 : ℝ) ^ k.toNat else 0
    let S : Set ℤ := {k : ℤ | k ≠ 0}
    let S_sum := ∑' j : ℤ, S.indicator pi j
    let μ_S : Measure ℤ := (Measure.count : Measure ℤ).withDensity
      (fun k ↦ ENNReal.ofReal (S.indicator pi k / S_sum))
    let P : Measure ((ℝ × ℝ) × ℤ) :=
      ((gaussianReal 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).prod μ_S
    let Z : (ℝ × ℝ) × ℤ → ℝ := fun ω ↦ ω.1.1
    let U : (ℝ × ℝ) × ℤ → ℝ := fun ω ↦ ω.1.2
    let R : (ℝ × ℝ) × ℤ → ℤ := fun ω ↦ ω.2
    let piHat : ℤ → ((ℝ × ℝ) × ℤ) → ℝ := fun k _ ↦ pi k
    HasLaw (fun ω ↦ if U ω ≤ discreteRepairAcceptance pi S id piHat Z ω then ⌊Z ω⌋ else R ω)
      ((Measure.count : Measure ℤ).withDensity (fun k ↦ ENNReal.ofReal (pi k))) P := by
  intro pi S S_sum μ_S P Z U R piHat
  have hpi_nn : ∀ k, 0 ≤ pi k := geometricPmfWitness_nonneg
  have hpi_sum : ∑' k, pi k = 1 := geometricPmfWitness_tsum
  have hpi_summable := summable_of_tsum_eq_one hpi_sum
  have hS_eq : S_sum = 9 / 10 := by
    dsimp only [S_sum]
    have hsplit : (∑' j : ℤ, pi j) = pi 0 + ∑' j : ℤ, S.indicator pi j := by
      have h_sub : (fun j : ℤ ↦ S.indicator pi j) =
          fun j : ℤ ↦ pi j - (if j = 0 then pi j else 0) := by
        ext j; by_cases hj : j = 0 <;> simp [S, hj]
      rw [h_sub, Summable.tsum_sub hpi_summable
        (summable_of_ne_finset_zero (s := {0}) (fun k hk ↦ ite_eq_right (by simpa using hk))),
        tsum_eq_single (0 : ℤ) (fun k hk ↦ ite_eq_right hk), ite_eq_left rfl]
      ring
    have h0 : pi 0 = 1 / 10 := by simp [pi]
    linarith [hpi_sum]
  have hS_pos : 0 < S_sum := by rw [hS_eq]; norm_num
  have hμS_prob : IsProbabilityMeasure μ_S := by
    refine ⟨?_⟩
    have hnn : ∀ k : ℤ, 0 ≤ S.indicator pi k / S_sum := fun k ↦
      div_nonneg (indicator_nonneg (fun _ _ ↦ hpi_nn k) k) hS_pos.le
    have hsum_div : Summable (fun k : ℤ ↦ S.indicator pi k / S_sum) :=
      (summable_indicator_of_nonneg hpi_nn hpi_summable S).div_const _
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hnn hsum_div, tsum_div_const, div_self hS_pos.ne',
      ENNReal.ofReal_one]
  have hμS_univ : μ_S Set.univ = 1 := hμS_prob.measure_univ
  have hP_prob : IsProbabilityMeasure P := by
    have := hμS_prob
    exact inferInstance
  have hZ : HasLaw Z (gaussianReal 0 1) P := ⟨measurable_fst.fst.aemeasurable, by
    rw [show Z = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst,
      Measure.map_fst_prod, hμS_univ, one_smul, Measure.map_fst_prod]; simp⟩
  have hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P :=
    ⟨measurable_snd.comp measurable_fst |>.aemeasurable, by
      rw [show U = Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst,
        Measure.map_fst_prod, hμS_univ, one_smul, Measure.map_snd_prod]; simp⟩
  have hI_pos : ∀ k ∉ S, 0 < pi k → 0 < volume.real (id ⁻¹' Ico (k : ℝ) (k + 1)) := by
    intro k _ _
    simp [measureReal_def]
  have hbound : ∀ k ∉ S, 0 < pi k → ∀ᵐ ω ∂P,
      ∀ w ∈ id ⁻¹' Ico (k : ℝ) (k + 1),
        piHat k ω ≤ volume.real (id ⁻¹' Ico (k : ℝ) (k + 1)) * gaussianPDFReal 0 1 w := by
    intro k hkS _
    obtain rfl : k = 0 := by simpa [S] using hkS
    refine ae_of_all _ fun ω w hw ↦ ?_
    simp only [preimage_id_eq, Int.cast_zero, zero_add] at hw
    have hpi0 : piHat 0 ω = 1 / 10 := by simp [piHat, pi]
    have hvol : volume.real (id ⁻¹' Ico ((0 : ℤ) : ℝ) ((0 : ℤ) + 1)) = 1 := by
      simp [measureReal_def]
    rw [hpi0, hvol, one_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hexp : 1 / 2 < Real.exp (-(w ^ 2 / 2)) := by
      have hw2 : -(w ^ 2 / 2) ≥ -1 / 2 := by nlinarith [hw.1, hw.2]
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) h1
      exact h2.trans_le (Real.exp_le_exp.mpr hw2)
    have hinv : 1 / 3 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) hsqrt
    nlinarith [Real.exp_pos (-(w ^ 2 / 2))]
  have hYU : IndepFun (fun ω ↦ (⌊id (Z ω)⌋, discreteRepairAcceptance pi S id piHat Z ω)) U P := by
    have hind : IndepFun Z U P :=
      (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hU.aemeasurable).mpr (by
        rw [show (fun ω : (ℝ × ℝ) × ℤ ↦ (Z ω, U ω)) = Prod.fst from rfl,
          Measure.map_fst_prod, hμS_univ, one_smul, hZ.map_eq, hU.map_eq])
    let f : ℝ → ℤ × ℝ := fun z ↦
      (⌊id z⌋, discreteRepairAcceptance pi S id (fun k _ ↦ pi k) id z)
    have hf : Measurable f := (Int.measurable_floor.comp measurable_id).prodMk
      (measurable_discreteRepairAcceptance pi S monotone_id (fun _ _ _ ↦ measurable_const)
        measurable_id)
    exact (hind.comp hf measurable_id).congr (ae_of_all _ fun ω ↦ by
      simp [f, discreteRepairAcceptance_apply, piHat]) (ae_eq_refl _)
  have hR_law : ∀ k : ℤ, P (R ⁻¹' {k}) =
      ENNReal.ofReal (S.indicator pi k / S_sum) := fun k ↦ by
    rw [show R ⁻¹' {k} = Set.univ ×ˢ ({k} : Set ℤ) by ext ω; simp [R],
      show P (Set.univ ×ˢ ({k} : Set ℤ)) =
        ((gaussianReal 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) Set.univ * μ_S {k} by
          simp [P, Measure.prod_prod],
      measure_univ, one_mul, withDensity_apply _ (measurableSet_singleton k),
      ← lintegral_indicator (measurableSet_singleton k), lintegral_count]
    simp
  have hR_indep :
      IndepFun (fun ω ↦ (⌊id (Z ω)⌋, discreteRepairAcceptance pi S id piHat Z ω, U ω)) R P := by
    have hind : IndepFun (Prod.fst : (ℝ × ℝ) × ℤ → ℝ × ℝ) R P :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mpr (by simp [P])
    let g : ℝ × ℝ → ℤ × ℝ × ℝ := fun q ↦
      (⌊id q.1⌋, discreteRepairAcceptance pi S id (fun k _ ↦ pi k) id q.1, q.2)
    have hg : Measurable g := (Int.measurable_floor.comp measurable_fst).prodMk
      (((measurable_discreteRepairAcceptance pi S monotone_id (fun _ _ _ ↦ measurable_const)
        measurable_id).comp measurable_fst).prodMk measurable_snd)
    exact (hind.comp hg measurable_id).congr (ae_of_all _ fun ω ↦ by
      simp [g, Z, U, discreteRepairAcceptance_apply, piHat]) (ae_eq_refl _)
  exact (hasLaw_discreteRepair P hpi_nn hpi_sum S hS_pos monotone_id hI_pos
    (fun _ _ _ ↦ measurable_const)
    (fun k _ _ ↦ indepFun_const_left (pi k) Z)
    (fun k _ _ _ ↦ hpi_nn k)
    (fun k _ _ ↦ by simp)
    hbound hZ hU hYU measurable_snd hR_law hR_indep).2.1

end DiscreteRepairWitness

end ProbabilityTheory
