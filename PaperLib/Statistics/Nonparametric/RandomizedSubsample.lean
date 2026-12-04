module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Deterministic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Randomized-Subsample Statistical Learning Framework

This module extends `PaperLib.Probability.EmpiricalProcess.UniformStability` with the standard
information-theoretic statistical learning framework, covering i.i.d. product sample laws,
expected generalization error for Markov learning channels, uniform subset-averaging identities,
coordinate-resampling conditional kernels, and the Steinke–Zakynthinou randomized-subsample
(supersample) construction together with the fundamental expectation identity
$\mathbb{E}[\widehat{\mathrm{gen}}] = \mathbb{E}[\mathrm{gen}]$.

These constructions follow A. Xu and M. Raginsky, *Information-theoretic analysis of generalization
capability of learning algorithms*, Advances in Neural Information Processing Systems (NeurIPS) 30,
2017; J. Negrea, M. Haghifam, G. K. Dziugaite, A. Khisti, and D. M. Roy, *Information-theoretic
generalization bounds for SGLD via data-dependent estimates*, NeurIPS 32, 2019; Y. Bu, S. Zou, and
V. V. Veeravalli, *Tightening mutual information-based bounds on generalization error*, IEEE Journal
on Selected Areas in Information Theory 1(1), 121–130, 2020; and T. Steinke and L. Zakynthinou,
*Reasoning about generalization via conditional mutual information*, Proceedings of the 33rd
Conference on Learning Theory (COLT), PMLR 125, 3437–3452, 2020.

## Main declarations (`Statistics.*`)

- `iidSampleMeasure`, `iidSampleMeasure_def`, `instIsProbabilityMeasureIidSampleMeasure`,
  `expectedGenErrorJoint`, `expectedGenErrorJoint_def`, `expectedGenError`,
  `expectedGenError_def`, `expectedGenError_eq_integral_sub`: i.i.d. sample distribution $P^n$ and
  expected generalization error of a Markov learning channel $\kappa$.
- `subsetEmpiricalRisk`, `subsetEmpiricalRisk_def`, `subsetEmpiricalRisk_apply`,
  `subsetEmpiricalRisk_univ`, `subsetGenError`, `subsetGenError_def`, `subsetGenError_apply`,
  `subsetGenError_univ`, `avg_subsetEmpiricalRisk_eq_empiricalRisk`,
  `avg_subsetGenError_eq_generalizationError`: subset empirical risk, subset generalization error,
  and uniform averaging over $m$-element subsets.
- `resampleOn`, `resampleOn_apply`, `resampleOn_empty`, `resampleOn_univ`, `measurable_resampleOn`,
  `resampleKernel`, `resampleKernel_apply`, `instIsMarkovKernelResampleKernel`,
  `resampleKernel_empty`, `resampleKernel_univ`, `resampleKernel_comp_iidSampleMeasure`,
  `subsetComplKernel`, `subsetComplKernel_def`, `instIsMarkovKernelSubsetComplKernel`,
  `subsetComplKernel_empty`, `subsetComplKernel_univ`, `subsetComplKernel_comp_iidSampleMeasure`,
  `singleSampleKernel`, `singleSampleKernel_apply`, `instIsMarkovKernelSingleSampleKernel`,
  `singleSampleKernel_comp_measure`, `subsetComplKernel_compl_singleton_apply`: coordinate
  resampling and conditional forward-channel kernels $P_{W \mid S_{j^c}}$ and $P_{W \mid Z_i}$.
- `supersampleMeasure`, `supersampleMeasure_def`, `instIsProbabilityMeasureSupersampleMeasure`,
  `subsampleBitsMeasure`, `subsampleBitsMeasure_def`,
  `instIsProbabilityMeasureSubsampleBitsMeasure`, `selectPair`, `selectPair_false`,
  `selectPair_true`, `measurable_selectPair`, `trainDataset`, `trainDataset_apply`,
  `measurable_trainDataset`, `ghostDataset`, `ghostDataset_apply`, `measurable_ghostDataset`,
  `empiricalGenError`, `empiricalGenError_def`, `empiricalGenError_apply`,
  `subsetEmpiricalGenError`, `subsetEmpiricalGenError_def`, `subsetEmpiricalGenError_apply`,
  `subsetEmpiricalGenError_univ`, `avg_subsetEmpiricalGenError_eq_empiricalGenError`,
  `rsForwardKernel`, `rsForwardKernel_apply`, `instIsMarkovKernelRsForwardKernel`,
  `rsResampleBitsKernel`, `rsResampleBitsKernel_apply`,
  `instIsMarkovKernelRsResampleBitsKernel`, `rsResampleBitsKernel_empty`,
  `rsResampleBitsKernel_univ`, `rsResampleBitsKernel_comp`, `rsSubsetComplKernel`,
  `rsSubsetComplKernel_def`, `instIsMarkovKernelRsSubsetComplKernel`,
  `rsSubsetComplKernel_empty`, `rsSubsetComplKernel_univ`, `rsSinglePairKernel`,
  `rsSinglePairKernel_apply`, `instIsMarkovKernelRsSinglePairKernel`,
  `rsSinglePairMarginalKernel`, `rsSinglePairMarginalKernel_apply`,
  `instIsMarkovKernelRsSinglePairMarginalKernel`,
  `map_trainDataset_ghostDataset_supersampleMeasure`,
  `integral_empiricalGenError_eq_expectedGenError`: supersample construction, conditional kernels,
  joint law of training and ghost datasets, and $\mathbb{E}[\widehat{\mathrm{gen}}] =
  \mathbb{E}[\mathrm{gen}]$.
- `expectedGenError_memorizingBool_eq_half`, `integral_empiricalGenError_memorizingBool_eq_half`,
  `expectedGenError_constBool_eq_zero`: concrete non-degenerate witnesses on `Bool` and `Fin 2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Statistics

open PaperLib.ProbabilityTheory

/-! ### Standard i.i.d. Learning Setting and Expected Generalization Error -/

section StandardSetting

/-- The i.i.d. $n$-sample product measure $P^{\otimes n}$ on `Fin n → Z`. -/
@[expose] noncomputable def iidSampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) : Measure (Fin n → Z) :=
  Measure.pi (fun _ : Fin n ↦ P)

/-- Definitional unfolding of `iidSampleMeasure`. -/
theorem iidSampleMeasure_def (n : ℕ) {Z : Type*} [MeasurableSpace Z] (P : Measure Z) :
    iidSampleMeasure n P = Measure.pi (fun _ : Fin n ↦ P) :=
  rfl

/-- The i.i.d. sample measure of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureIidSampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (iidSampleMeasure n P) := by
  rw [iidSampleMeasure_def]
  infer_instance

/-- Expected generalization error $\mathbb{E}_{(S, W) \sim \mu}[R_P(W) - \widehat{R}_S(W)]$
under an arbitrary joint measure $\mu$ on `(Fin n → Z) × W`. -/
@[expose] noncomputable def expectedGenErrorJoint {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (μ : Measure ((Fin n → Z) × W)) (ℓ : W → Z → ℝ) : ℝ :=
  ∫ p, generalizationError P ℓ (fun _ ↦ p.2) p.1 ∂μ

/-- Definitional unfolding of `expectedGenErrorJoint`. -/
theorem expectedGenErrorJoint_def {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (μ : Measure ((Fin n → Z) × W)) (ℓ : W → Z → ℝ) :
    expectedGenErrorJoint P μ ℓ = ∫ p, generalizationError P ℓ (fun _ ↦ p.2) p.1 ∂μ :=
  rfl

/-- Expected generalization error of a Markov learning channel `κ : Kernel (Fin n → Z) W` under
i.i.d. data distribution `P` and loss function `ℓ`. -/
@[expose] noncomputable def expectedGenError {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (ℓ : W → Z → ℝ) : ℝ :=
  expectedGenErrorJoint P (iidSampleMeasure n P ⊗ₘ κ) ℓ

/-- Definitional unfolding of `expectedGenError`. -/
theorem expectedGenError_def {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (ℓ : W → Z → ℝ) :
    expectedGenError P κ ℓ = expectedGenErrorJoint P (iidSampleMeasure n P ⊗ₘ κ) ℓ :=
  rfl

/-- Iterated-integral representation of `expectedGenError` under joint integrability. -/
theorem expectedGenError_eq_integral_sub {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel (Fin n → Z) W} [IsSFiniteKernel κ]
    {ℓ : W → Z → ℝ}
    (hint : Integrable (fun p : (Fin n → Z) × W ↦ generalizationError P ℓ (fun _ ↦ p.2) p.1)
      (iidSampleMeasure n P ⊗ₘ κ)) :
    expectedGenError P κ ℓ =
      ∫ s, ∫ w, generalizationError P ℓ (fun _ ↦ w) s ∂(κ s) ∂(iidSampleMeasure n P) := by
  rw [expectedGenError_def, expectedGenErrorJoint_def]
  exact Measure.integral_compProd hint

end StandardSetting

/-! ### Subset Empirical Risk, Subset Generalization Error, and Uniform Subset Averaging -/

section SubsetAveraging

/-- Empirical risk averaged over a subset of indices `j : Finset (Fin n)`. -/
@[expose] noncomputable def subsetEmpiricalRisk {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) (w : W) : ℝ :=
  (j.card : ℝ)⁻¹ * ∑ i ∈ j, ℓ w (s i)

/-- Definitional unfolding of `subsetEmpiricalRisk`. -/
theorem subsetEmpiricalRisk_def {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) :
    subsetEmpiricalRisk ℓ j s = fun w ↦ (j.card : ℝ)⁻¹ * ∑ i ∈ j, ℓ w (s i) :=
  rfl

/-- Evaluation of `subsetEmpiricalRisk` at a hypothesis `w`. -/
@[simp]
theorem subsetEmpiricalRisk_apply {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) (w : W) :
    subsetEmpiricalRisk ℓ j s w = (j.card : ℝ)⁻¹ * ∑ i ∈ j, ℓ w (s i) :=
  rfl

/-- On the full index set `Finset.univ`, `subsetEmpiricalRisk` coincides with `empiricalRisk`. -/
theorem subsetEmpiricalRisk_univ {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (s : Fin n → Z) (w : W) :
    subsetEmpiricalRisk ℓ Finset.univ s w = empiricalRisk ℓ w s := by
  simp [subsetEmpiricalRisk_apply, empiricalRisk_apply]

/-- Generalization error relative to a subset of indices `j : Finset (Fin n)`. -/
@[expose] noncomputable def subsetGenError {n : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) (w : W) : ℝ :=
  populationRisk P ℓ w - subsetEmpiricalRisk ℓ j s w

/-- Definitional unfolding of `subsetGenError`. -/
theorem subsetGenError_def {n : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) :
    subsetGenError P ℓ j s = fun w ↦ populationRisk P ℓ w - subsetEmpiricalRisk ℓ j s w :=
  rfl

/-- Evaluation of `subsetGenError` at a hypothesis `w`. -/
@[simp]
theorem subsetGenError_apply {n : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (s : Fin n → Z) (w : W) :
    subsetGenError P ℓ j s w = populationRisk P ℓ w - subsetEmpiricalRisk ℓ j s w :=
  rfl

/-- On the full index set `Finset.univ`, `subsetGenError` coincides with `generalizationError`. -/
theorem subsetGenError_univ {n : ℕ} {Z W : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : W → Z → ℝ) (s : Fin n → Z) (w : W) :
    subsetGenError P ℓ Finset.univ s w = generalizationError P ℓ (fun _ ↦ w) s := by
  rw [subsetGenError_apply, generalizationError_apply, subsetEmpiricalRisk_univ]

private theorem card_powersetCard_filter_mem {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter (fun j ↦ i ∈ j)).card =
      Nat.choose (n - 1) (m - 1) := by
  have hbij :
      ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter (fun j ↦ i ∈ j)).card =
        (Finset.powersetCard (m - 1) ((Finset.univ : Finset (Fin n)).erase i)).card := by
    refine Finset.card_bij (fun j _ ↦ j.erase i) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hj
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro k hk
        rw [Finset.mem_erase] at hk ⊢
        exact ⟨hk.1, Finset.mem_univ k⟩
      · rw [Finset.card_erase_of_mem hj.2, hj.1.2]
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter] at hj₁ hj₂
      have h1 := Finset.insert_erase hj₁.2
      have h2 := Finset.insert_erase hj₂.2
      rw [← h1, ← h2, heq]
    · intro k hk
      rw [Finset.mem_powersetCard] at hk
      have hi_not : i ∉ k := fun hi ↦ (Finset.mem_erase.mp (hk.1 hi)).1 rfl
      refine ⟨insert i k, ?_, Finset.erase_insert hi_not⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hi_not, hk.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Uniform average of `subsetEmpiricalRisk` over all $m$-element subsets of `Fin n` equals
`empiricalRisk` whenever $1 \le m \le n$. -/
theorem avg_subsetEmpiricalRisk_eq_empiricalRisk {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Z W : Type*} (ℓ : W → Z → ℝ) (s : Fin n → Z) (w : W) :
    (Nat.choose n m : ℝ)⁻¹ *
        ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          subsetEmpiricalRisk ℓ j s w =
      empiricalRisk ℓ w s := by
  have hsum :
      ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        subsetEmpiricalRisk ℓ j s w =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        ∑ i ∈ j, ℓ w (s i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [subsetEmpiricalRisk_apply, (Finset.mem_powersetCard.mp hj).2]
  have hswap :
      ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∑ i ∈ j, ℓ w (s i) =
      (Nat.choose (n - 1) (m - 1) : ℝ) * ∑ i : Fin n, ℓ w (s i) := by
    have h1 :
        ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∑ i ∈ j, ℓ w (s i) =
        ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ∑ i : Fin n, if i ∈ j then ℓ w (s i) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_mem hm i]
  rw [hsum, hswap, empiricalRisk_apply, Fintype.card_fin]
  have hn : 1 ≤ n := hm.trans hmn
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hch_pos : 0 < Nat.choose n m := Nat.choose_pos hmn
  have hch_ne : (Nat.choose n m : ℝ) ≠ 0 := by positivity
  have habs : n * Nat.choose (n - 1) (m - 1) = m * Nat.choose n m := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [hn1, hm1] at h
    simpa [mul_comm] using h
  have habsR : (n : ℝ) * (Nat.choose (n - 1) (m - 1) : ℝ) = (m : ℝ) * (Nat.choose n m : ℝ) := by
    exact_mod_cast habs
  have hcoeff :
      (Nat.choose n m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * (Nat.choose (n - 1) (m - 1) : ℝ)) = (n : ℝ)⁻¹ := by
    field_simp [hm_ne, hn_ne, hch_ne]
    linarith
  calc
    (Nat.choose n m : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
        ((Nat.choose (n - 1) (m - 1) : ℝ) * ∑ i : Fin n, ℓ w (s i)))
      = ((Nat.choose n m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * (Nat.choose (n - 1) (m - 1) : ℝ))) *
          ∑ i : Fin n, ℓ w (s i) := by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (s i) := by rw [hcoeff]

/-- Uniform average of `subsetGenError` over all $m$-element subsets of `Fin n` equals
`generalizationError` whenever $1 \le m \le n$. -/
theorem avg_subsetGenError_eq_generalizationError {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Z W : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : W → Z → ℝ) (s : Fin n → Z) (w : W) :
    (Nat.choose n m : ℝ)⁻¹ *
        ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          subsetGenError P ℓ j s w =
      generalizationError P ℓ (fun _ ↦ w) s := by
  have hch_ne : (Nat.choose n m : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose n m := Nat.choose_pos hmn
    positivity
  have hcard :
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card = Nat.choose n m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [subsetGenError_apply, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_sub]
  rw [← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul,
    avg_subsetEmpiricalRisk_eq_empiricalRisk hm hmn ℓ s w, generalizationError_apply]

end SubsetAveraging

/-! ### Coordinate Resampling and Conditional Forward-Channel Kernels -/

section CoordinateResampling

/-- Replace coordinates in `j` of sample `s` by the corresponding coordinates of `s'`. -/
@[expose] def resampleOn {n : ℕ} {Z : Type*} (j : Finset (Fin n)) (s s' : Fin n → Z) :
    Fin n → Z :=
  fun k ↦ if k ∈ j then s' k else s k

/-- Coordinate evaluation of `resampleOn`. -/
@[simp]
theorem resampleOn_apply {n : ℕ} {Z : Type*} (j : Finset (Fin n)) (s s' : Fin n → Z) (k : Fin n) :
    resampleOn j s s' k = if k ∈ j then s' k else s k :=
  rfl

/-- Resampling on the empty index set leaves the original sample unchanged. -/
@[simp]
theorem resampleOn_empty {n : ℕ} {Z : Type*} (s s' : Fin n → Z) :
    resampleOn ∅ s s' = s := by
  ext k
  simp [resampleOn_apply]

/-- Resampling on all indices replaces the sample completely by `s'`. -/
@[simp]
theorem resampleOn_univ {n : ℕ} {Z : Type*} (s s' : Fin n → Z) :
    resampleOn Finset.univ s s' = s' := by
  ext k
  simp [resampleOn_apply]

/-- `resampleOn j` is jointly measurable as a map `(Fin n → Z) × (Fin n → Z) → (Fin n → Z)`. -/
theorem measurable_resampleOn {n : ℕ} {Z : Type*} [MeasurableSpace Z] (j : Finset (Fin n)) :
    Measurable (fun p : (Fin n → Z) × (Fin n → Z) ↦ resampleOn j p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k ∈ j
  · simpa [resampleOn_apply, hk, Function.comp_def] using
      (measurable_pi_apply k).comp measurable_snd
  · simpa [resampleOn_apply, hk, Function.comp_def] using
      (measurable_pi_apply k).comp measurable_fst

/-- Markov kernel that resamples coordinates in `j` independently from `P` while keeping
coordinates outside `j` fixed. -/
@[expose] noncomputable def resampleKernel {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) (j : Finset (Fin n)) :
    Kernel (Fin n → Z) (Fin n → Z) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → Z) (iidSampleMeasure n P)).map
    (fun p : (Fin n → Z) × (Fin n → Z) ↦ resampleOn j p.1 p.2)

private theorem map_dirac_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (a : α) (μ : Measure β) [SFinite μ] {f : α × β → γ} (hf : Measurable f) :
    ((Measure.dirac a).prod μ).map f = μ.map (fun b ↦ f (a, b)) := by
  have hfa : Measurable (fun b : β ↦ f (a, b)) := hf.comp (measurable_const.prodMk measurable_id)
  ext E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hfa hE,
    Measure.prod_apply (hf hE), lintegral_dirac' _ (measurable_measure_prodMk_left (hf hE))]
  rfl

/-- Explicit pushforward formula for `resampleKernel P j` at a sample `s`. -/
theorem resampleKernel_apply {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (j : Finset (Fin n)) (s : Fin n → Z) :
    resampleKernel P j s = (iidSampleMeasure n P).map (fun s' ↦ resampleOn j s s') := by
  change ((Kernel.id ×ₖ Kernel.const (Fin n → Z) (iidSampleMeasure n P)).map
    (fun p : (Fin n → Z) × (Fin n → Z) ↦ resampleOn j p.1 p.2)) s = _
  rw [Kernel.map_apply _ (measurable_resampleOn j), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  exact map_dirac_prod s (iidSampleMeasure n P) (measurable_resampleOn j)

/-- `resampleKernel P j` is a Markov kernel. -/
instance instIsMarkovKernelResampleKernel {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (j : Finset (Fin n)) :
    IsMarkovKernel (resampleKernel P j) := by
  unfold resampleKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_resampleOn j)

/-- Resampling on the empty index set is the identity kernel. -/
@[simp]
theorem resampleKernel_empty {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    resampleKernel (n := n) P ∅ = (Kernel.id : Kernel (Fin n → Z) (Fin n → Z)) := by
  ext s E _hE
  rw [resampleKernel_apply, Kernel.id_apply]
  have hfun : (fun s' : Fin n → Z ↦ resampleOn ∅ s s') = fun _ ↦ s := by
    ext s' k
    simp
  rw [hfun, Measure.map_const, measure_univ, one_smul]

/-- Resampling on all indices is the constant kernel returning `iidSampleMeasure n P`. -/
@[simp]
theorem resampleKernel_univ {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    resampleKernel P Finset.univ = Kernel.const (Fin n → Z) (iidSampleMeasure n P) := by
  ext s E _hE
  rw [resampleKernel_apply, Kernel.const_apply]
  have hfun : (fun s' : Fin n → Z ↦ resampleOn Finset.univ s s') = id := by
    ext s' k
    simp
  rw [hfun, Measure.map_id]

/-- The i.i.d. product measure `iidSampleMeasure n P` is invariant under `resampleKernel P j`. -/
theorem resampleKernel_comp_iidSampleMeasure {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (j : Finset (Fin n)) :
    resampleKernel P j ∘ₘ iidSampleMeasure n P = iidSampleMeasure n P := by
  rw [iidSampleMeasure_def]
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [← iidSampleMeasure_def, Measure.bind_apply (MeasurableSet.univ_pi ht) (Kernel.aemeasurable _)]
  let A : Set (Fin n → Z) := Set.univ.pi fun k ↦ if k ∈ j then Set.univ else t k
  let B : Set (Fin n → Z) := Set.univ.pi fun k ↦ if k ∈ j then t k else Set.univ
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun k ↦ by
    by_cases hk : k ∈ j <;> simp [hk, ht k]
  have hval : ∀ s : Fin n → Z,
      resampleKernel P j s (Set.univ.pi t) =
        A.indicator (fun _ ↦ iidSampleMeasure n P B) s := by
    intro s
    have hfs : Measurable (fun s' : Fin n → Z ↦ resampleOn j s s') :=
      (measurable_resampleOn j).comp (measurable_const.prodMk measurable_id)
    rw [resampleKernel_apply, Measure.map_apply hfs (MeasurableSet.univ_pi ht)]
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      congr 1
      ext s'
      simp only [Set.mem_preimage, Set.mem_univ_pi, resampleOn_apply, B]
      constructor
      · intro h k
        by_cases hk : k ∈ j
        · simpa [hk] using h k
        · simp [hk]
      · intro h k
        by_cases hk : k ∈ j
        · simpa [hk] using h k
        · have hsk : s k ∈ t k := by
            have := hs k (Set.mem_univ k)
            simpa [hk] using this
          simpa [hk] using hsk
    · rw [Set.indicator_of_notMem hs]
      have hempty : (fun s' ↦ resampleOn j s s') ⁻¹' Set.univ.pi t = ∅ := by
        ext s'
        simp only [Set.mem_preimage, Set.mem_univ_pi, resampleOn_apply, Set.mem_empty_iff_false,
          iff_false, not_forall]
        have hs' : ∃ k : Fin n, k ∉ j ∧ s k ∉ t k := by
          simp only [A, Set.mem_univ_pi, not_forall] at hs
          obtain ⟨k, hk⟩ := hs
          by_cases hkj : k ∈ j
          · simp [hkj] at hk
          · exact ⟨k, hkj, by simpa [hkj] using hk⟩
        obtain ⟨k, hkj, hsk⟩ := hs'
        exact ⟨k, by simpa [hkj] using hsk⟩
      rw [hempty, measure_empty]
  simp_rw [hval]
  rw [lintegral_indicator hA, setLIntegral_const, iidSampleMeasure_def, Measure.pi_pi,
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ j <;> simp [hk, measure_univ]

/-- Forward-channel kernel marginalized over the coordinates in `j`, corresponding to
$P_{W \mid S_{j^c}}$. -/
@[expose] noncomputable def subsetComplKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (j : Finset (Fin n)) :
    Kernel (Fin n → Z) W :=
  κ ∘ₖ resampleKernel P j

/-- Definitional unfolding of `subsetComplKernel`. -/
theorem subsetComplKernel_def {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (j : Finset (Fin n)) :
    subsetComplKernel P κ j = κ ∘ₖ resampleKernel P j :=
  rfl

/-- `subsetComplKernel P κ j` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelSubsetComplKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (j : Finset (Fin n)) :
    IsMarkovKernel (subsetComplKernel P κ j) := by
  rw [subsetComplKernel_def]
  infer_instance

/-- Marginalizing over the empty subset recovers `κ`. -/
@[simp]
theorem subsetComplKernel_empty {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) :
    subsetComplKernel P κ ∅ = κ := by
  rw [subsetComplKernel_def, resampleKernel_empty, Kernel.comp_id]

/-- Marginalizing over all coordinates yields the constant marginal output law
`κ ∘ₘ iidSampleMeasure n P`. -/
@[simp]
theorem subsetComplKernel_univ {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) :
    subsetComplKernel P κ Finset.univ =
      Kernel.const (Fin n → Z) (κ ∘ₘ iidSampleMeasure n P) := by
  ext s E _hE
  rw [subsetComplKernel_def, resampleKernel_univ, Kernel.comp_apply, Kernel.const_apply,
    Kernel.const_apply]

/-- Integrating `subsetComplKernel P κ j` against `iidSampleMeasure n P` yields the same output
marginal as `κ`. -/
theorem subsetComplKernel_comp_iidSampleMeasure {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) (j : Finset (Fin n)) :
    subsetComplKernel P κ j ∘ₘ iidSampleMeasure n P = κ ∘ₘ iidSampleMeasure n P := by
  rw [subsetComplKernel_def, ← Measure.comp_assoc, resampleKernel_comp_iidSampleMeasure]

private theorem measurable_update_pair {n : ℕ} {Z : Type*} [MeasurableSpace Z] (i : Fin n) :
    Measurable (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    simpa using measurable_fst
  · simpa [Function.update_of_ne hk, Function.comp_def] using
      (measurable_pi_apply k).comp measurable_snd

/-- Single-sample conditional forward channel $P_{W \mid Z_i}$ obtained by fixing coordinate `i`
to `z` and integrating out all remaining coordinates under `P`. -/
@[expose] noncomputable def singleSampleKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (i : Fin n) :
    Kernel Z W :=
  κ ∘ₖ ((Kernel.id ×ₖ Kernel.const Z (iidSampleMeasure n P)).map
    (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1))

/-- Explicit formula for `singleSampleKernel P κ i` at a point `z : Z`. -/
theorem singleSampleKernel_apply {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) (i : Fin n) (z : Z) :
    singleSampleKernel P κ i z =
      κ ∘ₘ ((iidSampleMeasure n P).map (fun s ↦ Function.update s i z)) := by
  change (κ ∘ₖ ((Kernel.id ×ₖ Kernel.const Z (iidSampleMeasure n P)).map
    (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1))) z = _
  rw [Kernel.comp_apply, Kernel.map_apply _ (measurable_update_pair i), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  rw [map_dirac_prod z (iidSampleMeasure n P) (measurable_update_pair i)]

/-- `singleSampleKernel P κ i` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelSingleSampleKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (i : Fin n) :
    IsMarkovKernel (singleSampleKernel P κ i) := by
  unfold singleSampleKernel
  have : IsMarkovKernel ((Kernel.id ×ₖ Kernel.const Z (iidSampleMeasure n P)).map
      (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1)) :=
    Kernel.IsMarkovKernel.map _ (measurable_update_pair i)
  infer_instance

/-- Marginalizing `singleSampleKernel P κ i` over `z ~ P` recovers the marginal output law
`κ ∘ₘ iidSampleMeasure n P`. -/
theorem singleSampleKernel_comp_measure {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) (i : Fin n) :
    singleSampleKernel P κ i ∘ₘ P = κ ∘ₘ iidSampleMeasure n P := by
  have hupd :
      ((Kernel.id ×ₖ Kernel.const Z (iidSampleMeasure n P)).map
        (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1)) ∘ₘ P =
      iidSampleMeasure n P := by
    rw [iidSampleMeasure_def]
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.bind_apply (MeasurableSet.univ_pi ht) (Kernel.aemeasurable _)]
    let B : Set (Fin n → Z) := Set.univ.pi fun k ↦ if k = i then Set.univ else t k
    have hval : ∀ z : Z,
        ((Kernel.id ×ₖ Kernel.const Z (iidSampleMeasure n P)).map
          (fun p : Z × (Fin n → Z) ↦ Function.update p.2 i p.1)) z (Set.univ.pi t) =
          (t i).indicator (fun _ ↦ iidSampleMeasure n P B) z := by
      intro z
      have hfz : Measurable (fun s : Fin n → Z ↦ Function.update s i z) :=
        (measurable_update_pair i).comp (measurable_const.prodMk measurable_id)
      rw [Kernel.map_apply _ (measurable_update_pair i), Kernel.prod_apply, Kernel.id_apply,
        Kernel.const_apply, map_dirac_prod z (iidSampleMeasure n P) (measurable_update_pair i),
        Measure.map_apply hfz (MeasurableSet.univ_pi ht)]
      by_cases hz : z ∈ t i
      · rw [Set.indicator_of_mem hz]
        congr 1
        ext s
        simp only [Set.mem_preimage, Set.mem_univ_pi, B]
        constructor
        · intro h k
          by_cases hk : k = i
          · simp [hk]
          · simpa [hk, Function.update_of_ne hk] using h k
        · intro h k
          by_cases hk : k = i
          · subst hk
            simpa using hz
          · simpa [hk, Function.update_of_ne hk] using h k
      · rw [Set.indicator_of_notMem hz]
        have hempty : (fun s ↦ Function.update s i z) ⁻¹' Set.univ.pi t = ∅ := by
          ext s
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨i, by simp [hz]⟩
        rw [hempty, measure_empty]
    simp_rw [← iidSampleMeasure_def, hval]
    rw [lintegral_indicator (ht i), setLIntegral_const, iidSampleMeasure_def, Measure.pi_pi]
    have hBprod :
        (∏ k : Fin n, P (if k = i then Set.univ else t k)) * P (t i) = ∏ k : Fin n, P (t k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ P (t k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ P (if k = i then Set.univ else t k))
          (Finset.mem_univ i)]
      simp only [↓reduceIte, measure_univ, one_mul, mul_comm (P (t i))]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    exact hBprod
  change (κ ∘ₖ _) ∘ₘ P = _
  rw [← Measure.comp_assoc, hupd]

/-- Marginalizing over `{i}ᶜ` in `subsetComplKernel` agrees with `singleSampleKernel` evaluated
at the `i`-th coordinate `s i`. -/
theorem subsetComplKernel_compl_singleton_apply {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) (i : Fin n)
    (s : Fin n → Z) :
    subsetComplKernel P κ ({i}ᶜ) s = singleSampleKernel P κ i (s i) := by
  rw [subsetComplKernel_def, Kernel.comp_apply, resampleKernel_apply, singleSampleKernel_apply]
  congr 2
  ext s' k
  by_cases hk : k = i
  · subst hk
    simp [resampleOn_apply]
  · simp [resampleOn_apply, hk]

end CoordinateResampling

/-! ### Randomized-Subsample (Supersample) Setting and Fundamental Expectation Identity -/

section RandomizedSubsample

/-- The supersample product measure $(P \otimes P)^{\otimes n}$ on `Fin n → Z × Z`. -/
@[expose] noncomputable def supersampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) : Measure (Fin n → Z × Z) :=
  Measure.pi (fun _ : Fin n ↦ P.prod P)

/-- Definitional unfolding of `supersampleMeasure`. -/
theorem supersampleMeasure_def (n : ℕ) {Z : Type*} [MeasurableSpace Z] (P : Measure Z) :
    supersampleMeasure n P = Measure.pi (fun _ : Fin n ↦ P.prod P) :=
  rfl

/-- The supersample measure of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureSupersampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (supersampleMeasure n P) := by
  rw [supersampleMeasure_def]
  infer_instance

/-- Uniform i.i.d. selection-bit measure on `Fin n → Bool`. -/
@[expose] noncomputable def subsampleBitsMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦ InformationTheory.uniformBoolMeasure)

/-- Definitional unfolding of `subsampleBitsMeasure`. -/
theorem subsampleBitsMeasure_def (n : ℕ) :
    subsampleBitsMeasure n = Measure.pi (fun _ : Fin n ↦ InformationTheory.uniformBoolMeasure) :=
  rfl

/-- `subsampleBitsMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureSubsampleBitsMeasure (n : ℕ) :
    IsProbabilityMeasure (subsampleBitsMeasure n) := by
  rw [subsampleBitsMeasure_def]
  infer_instance

/-- Select the first entry of a pair `p : Z × Z` when `b = false` and the second entry when
`b = true`. -/
@[expose] def selectPair {Z : Type*} (p : Z × Z) (b : Bool) : Z :=
  if b then p.2 else p.1

/-- Selecting with `false` returns the first entry of the pair. -/
@[simp]
theorem selectPair_false {Z : Type*} (p : Z × Z) : selectPair p false = p.1 :=
  rfl

/-- Selecting with `true` returns the second entry of the pair. -/
@[simp]
theorem selectPair_true {Z : Type*} (p : Z × Z) : selectPair p true = p.2 :=
  rfl

/-- `selectPair` is jointly measurable as a map `(Z × Z) × Bool → Z`. -/
theorem measurable_selectPair {Z : Type*} [MeasurableSpace Z] :
    Measurable (fun q : (Z × Z) × Bool ↦ selectPair q.1 q.2) := by
  have hcond : MeasurableSet {q : (Z × Z) × Bool | q.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  exact Measurable.ite hcond (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_fst)

/-- Training dataset extracted from supersample `st` and selection bits `u`. -/
@[expose] def trainDataset {n : ℕ} {Z : Type*} (st : Fin n → Z × Z) (u : Fin n → Bool) :
    Fin n → Z :=
  fun i ↦ selectPair (st i) (u i)

/-- Coordinate evaluation of `trainDataset`. -/
@[simp]
theorem trainDataset_apply {n : ℕ} {Z : Type*} (st : Fin n → Z × Z) (u : Fin n → Bool)
    (i : Fin n) :
    trainDataset st u i = selectPair (st i) (u i) :=
  rfl

/-- `trainDataset` is jointly measurable. -/
theorem measurable_trainDataset {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ trainDataset p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    have h₁ : Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h₂ : Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurable_selectPair.comp (h₁.prodMk h₂)

/-- Ghost (held-out) dataset extracted from supersample `st` and negated selection bits `!u`. -/
@[expose] def ghostDataset {n : ℕ} {Z : Type*} (st : Fin n → Z × Z) (u : Fin n → Bool) :
    Fin n → Z :=
  fun i ↦ selectPair (st i) (!(u i))

/-- Coordinate evaluation of `ghostDataset`. -/
@[simp]
theorem ghostDataset_apply {n : ℕ} {Z : Type*} (st : Fin n → Z × Z) (u : Fin n → Bool)
    (i : Fin n) :
    ghostDataset st u i = selectPair (st i) (!(u i)) :=
  rfl

/-- `ghostDataset` is jointly measurable. -/
theorem measurable_ghostDataset {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ ghostDataset p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    have h₁ : Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h₂ : Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦ !(p.2 i)) :=
      (measurable_of_countable Bool.not).comp ((measurable_pi_apply i).comp measurable_snd)
    exact measurable_selectPair.comp (h₁.prodMk h₂)

/-- Empirical (supersample) generalization error $\widehat{R}_{\tilde{S}_{\bar{U}}}(w) -
\widehat{R}_{\tilde{S}_U}(w)$. -/
@[expose] noncomputable def empiricalGenError {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) : ℝ :=
  empiricalRisk ℓ w (ghostDataset st u) - empiricalRisk ℓ w (trainDataset st u)

/-- Definitional unfolding of `empiricalGenError`. -/
theorem empiricalGenError_def {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (st : Fin n → Z × Z) (u : Fin n → Bool) :
    empiricalGenError ℓ st u =
      fun w ↦ empiricalRisk ℓ w (ghostDataset st u) - empiricalRisk ℓ w (trainDataset st u) :=
  rfl

/-- Evaluation of `empiricalGenError` at a hypothesis `w`. -/
@[simp]
theorem empiricalGenError_apply {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) :
    empiricalGenError ℓ st u w =
      empiricalRisk ℓ w (ghostDataset st u) - empiricalRisk ℓ w (trainDataset st u) :=
  rfl

/-- Subset empirical generalization error restricted to an index subset `j : Finset (Fin n)`. -/
@[expose] noncomputable def subsetEmpiricalGenError {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) : ℝ :=
  subsetEmpiricalRisk ℓ j (ghostDataset st u) w - subsetEmpiricalRisk ℓ j (trainDataset st u) w

/-- Definitional unfolding of `subsetEmpiricalGenError`. -/
theorem subsetEmpiricalGenError_def {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (st : Fin n → Z × Z) (u : Fin n → Bool) :
    subsetEmpiricalGenError ℓ j st u =
      fun w ↦ subsetEmpiricalRisk ℓ j (ghostDataset st u) w -
        subsetEmpiricalRisk ℓ j (trainDataset st u) w :=
  rfl

/-- Evaluation of `subsetEmpiricalGenError` at a hypothesis `w`. -/
@[simp]
theorem subsetEmpiricalGenError_apply {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (j : Finset (Fin n)) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) :
    subsetEmpiricalGenError ℓ j st u w =
      subsetEmpiricalRisk ℓ j (ghostDataset st u) w -
        subsetEmpiricalRisk ℓ j (trainDataset st u) w :=
  rfl

/-- On `Finset.univ`, `subsetEmpiricalGenError` reduces to `empiricalGenError`. -/
theorem subsetEmpiricalGenError_univ {n : ℕ} {Z W : Type*}
    (ℓ : W → Z → ℝ) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) :
    subsetEmpiricalGenError ℓ Finset.univ st u w = empiricalGenError ℓ st u w := by
  rw [subsetEmpiricalGenError_apply, empiricalGenError_apply, subsetEmpiricalRisk_univ,
    subsetEmpiricalRisk_univ]

/-- Uniform average of `subsetEmpiricalGenError` over all $m$-element subsets equals
`empiricalGenError` whenever $1 \le m \le n$. -/
theorem avg_subsetEmpiricalGenError_eq_empiricalGenError {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Z W : Type*} (ℓ : W → Z → ℝ) (st : Fin n → Z × Z) (u : Fin n → Bool) (w : W) :
    (Nat.choose n m : ℝ)⁻¹ *
        ∑ j ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          subsetEmpiricalGenError ℓ j st u w =
      empiricalGenError ℓ st u w := by
  simp only [subsetEmpiricalGenError_apply, Finset.sum_sub_distrib, mul_sub]
  rw [avg_subsetEmpiricalRisk_eq_empiricalRisk hm hmn ℓ (ghostDataset st u) w,
    avg_subsetEmpiricalRisk_eq_empiricalRisk hm hmn ℓ (trainDataset st u) w,
    empiricalGenError_apply]

/-- Forward learning channel lifted to the randomized-subsample input `(st, u)` by feeding
`trainDataset st u` to `κ`. -/
@[expose] noncomputable def rsForwardKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (κ : Kernel (Fin n → Z) W) :
    Kernel ((Fin n → Z × Z) × (Fin n → Bool)) W :=
  κ.comap (fun p ↦ trainDataset p.1 p.2) measurable_trainDataset

/-- Evaluation of `rsForwardKernel κ` at `(st, u)`. -/
@[simp]
theorem rsForwardKernel_apply {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : Kernel (Fin n → Z) W) (p : (Fin n → Z × Z) × (Fin n → Bool)) :
    rsForwardKernel κ p = κ (trainDataset p.1 p.2) :=
  rfl

/-- `rsForwardKernel κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelRsForwardKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    IsMarkovKernel (rsForwardKernel κ) := by
  unfold rsForwardKernel
  infer_instance

/-- Markov kernel on `(Fin n → Z × Z) × (Fin n → Bool)` that resamples the selection bits on
subset `j` from `subsampleBitsMeasure n` while fixing the supersample `st` and the remaining bits
on `jᶜ`. -/
@[expose] noncomputable def rsResampleBitsKernel (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (j : Finset (Fin n)) :
    Kernel ((Fin n → Z × Z) × (Fin n → Bool)) ((Fin n → Z × Z) × (Fin n → Bool)) :=
  Kernel.id ∥ₖ resampleKernel InformationTheory.uniformBoolMeasure j

/-- Explicit pushforward formula for `rsResampleBitsKernel n j` at `(st, u)`. -/
theorem rsResampleBitsKernel_apply (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (j : Finset (Fin n)) (p : (Fin n → Z × Z) × (Fin n → Bool)) :
    rsResampleBitsKernel n j p =
      (subsampleBitsMeasure n).map (fun u' ↦ (p.1, resampleOn j p.2 u')) := by
  change (Kernel.id ∥ₖ resampleKernel InformationTheory.uniformBoolMeasure j) p = _
  rw [Kernel.parallelComp_apply, Kernel.id_apply, resampleKernel_apply]
  have hf : Measurable (fun u' : Fin n → Bool ↦ resampleOn j p.2 u') :=
    (measurable_resampleOn j).comp (measurable_const.prodMk measurable_id)
  have hmap :
      (Measure.dirac p.1).prod ((subsampleBitsMeasure n).map (fun u' ↦ resampleOn j p.2 u')) =
      ((Measure.dirac p.1).prod (subsampleBitsMeasure n)).map
        (Prod.map id (fun u' : Fin n → Bool ↦ resampleOn j p.2 u')) := by
    have h := Measure.map_prod_map (Measure.dirac p.1) (subsampleBitsMeasure n) measurable_id hf
    simpa [Measure.map_id] using h
  rw [iidSampleMeasure_def, ← subsampleBitsMeasure_def, hmap]
  exact map_dirac_prod p.1 (subsampleBitsMeasure n) (measurable_id.prodMap hf)

/-- `rsResampleBitsKernel n j` is a Markov kernel. -/
instance instIsMarkovKernelRsResampleBitsKernel (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (j : Finset (Fin n)) :
    IsMarkovKernel (rsResampleBitsKernel n (Z := Z) j) := by
  unfold rsResampleBitsKernel
  infer_instance

/-- Resampling bits on the empty set is the identity kernel. -/
@[simp]
theorem rsResampleBitsKernel_empty (n : ℕ) {Z : Type*} [MeasurableSpace Z] :
    rsResampleBitsKernel n (Z := Z) ∅ = Kernel.id := by
  unfold rsResampleBitsKernel
  rw [resampleKernel_empty]
  ext p E _hE
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.id_apply, Kernel.id_apply,
    Measure.dirac_prod_dirac]

/-- Resampling all selection bits replaces the bit vector by an independent draw from
`subsampleBitsMeasure n` while preserving `st`. -/
@[simp]
theorem rsResampleBitsKernel_univ (n : ℕ) {Z : Type*} [MeasurableSpace Z] :
    rsResampleBitsKernel n (Z := Z) Finset.univ =
      Kernel.id ∥ₖ Kernel.const (Fin n → Bool) (subsampleBitsMeasure n) := by
  unfold rsResampleBitsKernel
  rw [resampleKernel_univ, iidSampleMeasure_def, subsampleBitsMeasure_def]

/-- The joint law `(supersampleMeasure n P).prod (subsampleBitsMeasure n)` is invariant under
`rsResampleBitsKernel n j`. -/
theorem rsResampleBitsKernel_comp {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (j : Finset (Fin n)) :
    rsResampleBitsKernel n j ∘ₘ ((supersampleMeasure n P).prod (subsampleBitsMeasure n)) =
      (supersampleMeasure n P).prod (subsampleBitsMeasure n) := by
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _),
    lintegral_prod _ (Kernel.measurable_coe _ (hA.prod hB)).aemeasurable]
  have hinner : ∀ st : Fin n → Z × Z,
      ∫⁻ u, rsResampleBitsKernel n j (st, u) (A ×ˢ B) ∂(subsampleBitsMeasure n) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) st * subsampleBitsMeasure n B := by
    intro st
    have hpt : ∀ u : Fin n → Bool,
        rsResampleBitsKernel n j (st, u) (A ×ˢ B) =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) st *
            resampleKernel InformationTheory.uniformBoolMeasure j u B := by
      intro u
      change (Kernel.id ∥ₖ resampleKernel InformationTheory.uniformBoolMeasure j) (st, u)
        (A ×ˢ B) = _
      rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_prod, Measure.dirac_apply' _ hA]
      rfl
    simp_rw [hpt]
    rw [lintegral_const_mul _ (Kernel.measurable_coe _ hB)]
    congr 1
    have hcomp := resampleKernel_comp_iidSampleMeasure InformationTheory.uniformBoolMeasure j
    have hB_eq := congrArg (fun μ : Measure (Fin n → Bool) ↦ μ B) hcomp
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), iidSampleMeasure_def,
      ← subsampleBitsMeasure_def] at hB_eq
    exact hB_eq
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_const.indicator hA), lintegral_indicator hA,
    setLIntegral_const, one_mul]

/-- Randomized-subsample conditional forward kernel marginalized over the selection bits in `j`,
corresponding to $P_{W \mid \tilde{S}, U_{j^c}}$. -/
@[expose] noncomputable def rsSubsetComplKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (κ : Kernel (Fin n → Z) W) (j : Finset (Fin n)) :
    Kernel ((Fin n → Z × Z) × (Fin n → Bool)) W :=
  rsForwardKernel κ ∘ₖ rsResampleBitsKernel n j

/-- Definitional unfolding of `rsSubsetComplKernel`. -/
theorem rsSubsetComplKernel_def {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : Kernel (Fin n → Z) W) (j : Finset (Fin n)) :
    rsSubsetComplKernel κ j = rsForwardKernel κ ∘ₖ rsResampleBitsKernel n j :=
  rfl

/-- `rsSubsetComplKernel κ j` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelRsSubsetComplKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (j : Finset (Fin n)) :
    IsMarkovKernel (rsSubsetComplKernel κ j) := by
  rw [rsSubsetComplKernel_def]
  infer_instance

/-- Marginalizing over no bits recovers `rsForwardKernel κ`. -/
@[simp]
theorem rsSubsetComplKernel_empty {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : Kernel (Fin n → Z) W) :
    rsSubsetComplKernel κ ∅ = rsForwardKernel κ := by
  rw [rsSubsetComplKernel_def, rsResampleBitsKernel_empty, Kernel.comp_id]

/-- Marginalizing over all selection bits averages `κ (trainDataset p.1 u')` over
`u' ~ subsampleBitsMeasure n`, independently of `p.2`. -/
theorem rsSubsetComplKernel_univ {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : Kernel (Fin n → Z) W) (p : (Fin n → Z × Z) × (Fin n → Bool)) :
    rsSubsetComplKernel κ Finset.univ p =
      κ ∘ₘ ((subsampleBitsMeasure n).map (fun u' ↦ trainDataset p.1 u')) := by
  ext E hE
  rw [rsSubsetComplKernel_def, Kernel.comp_apply, rsResampleBitsKernel_apply,
    Measure.bind_apply hE (Kernel.aemeasurable _), Measure.bind_apply hE (Kernel.aemeasurable _)]
  have hf₁ : Measurable (fun u' : Fin n → Bool ↦ (p.1, resampleOn Finset.univ p.2 u')) :=
    measurable_const.prodMk ((measurable_resampleOn Finset.univ).comp
      (measurable_const.prodMk measurable_id))
  have hf₂ : Measurable (fun u' : Fin n → Bool ↦ trainDataset p.1 u') :=
    measurable_trainDataset.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map (Kernel.measurable_coe _ hE) hf₁,
    lintegral_map (Kernel.measurable_coe _ hE) hf₂]
  refine lintegral_congr fun u' ↦ ?_
  simp [rsForwardKernel_apply]

/-- Single-pair randomized-subsample forward channel $P_{W \mid \tilde{Z}_i, U_i}$. -/
@[expose] noncomputable def rsSinglePairKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (i : Fin n) :
    Kernel ((Z × Z) × Bool) W :=
  (singleSampleKernel P κ i).comap (fun p ↦ selectPair p.1 p.2) measurable_selectPair

/-- Evaluation of `rsSinglePairKernel P κ i` at `(p, b)`. -/
@[simp]
theorem rsSinglePairKernel_apply {n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (i : Fin n)
    (q : (Z × Z) × Bool) :
    rsSinglePairKernel P κ i q = singleSampleKernel P κ i (selectPair q.1 q.2) :=
  rfl

/-- `rsSinglePairKernel P κ i` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelRsSinglePairKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (i : Fin n) :
    IsMarkovKernel (rsSinglePairKernel P κ i) := by
  unfold rsSinglePairKernel
  infer_instance

/-- Single-pair marginal forward channel $P_{W \mid \tilde{Z}_i}$ obtained by averaging
`rsSinglePairKernel P κ i (p, b)` over a uniform bit `b ~ uniformBoolMeasure`. -/
@[expose] noncomputable def rsSinglePairMarginalKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (i : Fin n) :
    Kernel (Z × Z) W :=
  rsSinglePairKernel P κ i ∘ₖ
    (Kernel.id ×ₖ Kernel.const (Z × Z) InformationTheory.uniformBoolMeasure)

/-- `rsSinglePairMarginalKernel P κ i` is the equal-weight mixture of `singleSampleKernel P κ i`
at the two entries of `p : Z × Z`. -/
theorem rsSinglePairMarginalKernel_apply {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) (κ : Kernel (Fin n → Z) W) (i : Fin n)
    (p : Z × Z) :
    rsSinglePairMarginalKernel P κ i p =
      (2⁻¹ : ℝ≥0∞) • singleSampleKernel P κ i p.1 +
        (2⁻¹ : ℝ≥0∞) • singleSampleKernel P κ i p.2 := by
  ext E hE
  change (rsSinglePairKernel P κ i ∘ₖ
    (Kernel.id ×ₖ Kernel.const (Z × Z) InformationTheory.uniformBoolMeasure)) p E = _
  rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.bind_apply hE (Kernel.aemeasurable _)]
  rw [lintegral_prod _ (Kernel.measurable_coe (rsSinglePairKernel P κ i) hE).aemeasurable,
    lintegral_dirac' _ (Kernel.measurable_coe (rsSinglePairKernel P κ i) hE).lintegral_prod_right']
  rw [InformationTheory.uniformBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp [rsSinglePairKernel_apply, ENNReal.smul_def]

/-- `rsSinglePairMarginalKernel P κ i` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelRsSinglePairMarginalKernel {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (i : Fin n) :
    IsMarkovKernel (rsSinglePairMarginalKernel P κ i) := by
  unfold rsSinglePairMarginalKernel
  infer_instance

private theorem lintegral_fin_prod_eq_prod {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (f : Fin n → Z → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → Z, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin n ↦ P) =
      ∏ i, ∫⁻ z, f i z ∂P := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0
    let g : Z × (Fin m → Z) → ℝ≥0∞ := fun p ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
    have heq : ∀ x : Fin (m + 1) → Z,
        ∏ i, f i (x i) = g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Z) 0 x) := by
      intro x
      simp [g, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    simp_rw [heq]
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding g]
    change ∫⁻ p : Z × (Fin m → Z), f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
        ∂P.prod (Measure.pi fun _ : Fin m ↦ P) = _
    have hprod_meas : Measurable (fun y : Fin m → Z ↦ ∏ j : Fin m, f j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [MeasureTheory.lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private theorem map_arrowProd_supersampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    (supersampleMeasure n P).map
      (fun g : Fin n → Z × Z ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) =
      (iidSampleMeasure n P).prod (iidSampleMeasure n P) := by
  let e : (Fin n → Z × Z) ≃ᵐ (Fin n → Z) × (Fin n → Z) :=
    MeasurableEquiv.arrowProdEquivProdArrow (α := Z) (β := Z) (γ := Fin n)
  have he : (fun g : Fin n → Z × Z ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) = e := rfl
  rw [he]
  suffices hsymm :
      ((iidSampleMeasure n P).prod (iidSampleMeasure n P)).map e.symm =
        supersampleMeasure n P by
    rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
    simp
  rw [supersampleMeasure_def]
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
  have hpre :
      e.symm ⁻¹' Set.univ.pi t = {p : (Fin n → Z) × (Fin n → Z) | ∀ i, (p.1 i, p.2 i) ∈ t i} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rfl
  have hmeas_set : MeasurableSet {p : (Fin n → Z) × (Fin n → Z) | ∀ i, (p.1 i, p.2 i) ∈ t i} := by
    rw [← hpre]
    exact e.symm.measurable (MeasurableSet.univ_pi ht)
  rw [hpre, Measure.prod_apply hmeas_set]
  have hsec : ∀ s : Fin n → Z,
      iidSampleMeasure n P (Prod.mk s ⁻¹' {p | ∀ i, (p.1 i, p.2 i) ∈ t i}) =
        ∏ i : Fin n, P (Prod.mk (s i) ⁻¹' t i) := by
    intro s
    have hset :
        Prod.mk s ⁻¹' {p : (Fin n → Z) × (Fin n → Z) | ∀ i, (p.1 i, p.2 i) ∈ t i} =
          Set.univ.pi fun i ↦ Prod.mk (s i) ⁻¹' t i := by
      ext s'
      simp
    rw [hset, iidSampleMeasure_def, Measure.pi_pi]
  simp_rw [hsec]
  rw [iidSampleMeasure_def,
    lintegral_fin_prod_eq_prod P (fun i z ↦ P (Prod.mk z ⁻¹' t i))
      (fun i ↦ measurable_measure_prodMk_left (ht i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Measure.prod_apply (ht i)).symm

private theorem map_trainGhost_fixedBits (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (u : Fin n → Bool) :
    (supersampleMeasure n P).map (fun st ↦ (trainDataset st u, ghostDataset st u)) =
      (iidSampleMeasure n P).prod (iidSampleMeasure n P) := by
  let swapU : (Fin n → Z × Z) → (Fin n → Z × Z) :=
    fun st i ↦ (selectPair (st i) (u i), selectPair (st i) (!(u i)))
  have hswap_meas : Measurable swapU := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    cases h : u i
    · simpa [swapU, h] using measurable_pi_apply i
    · simpa only [swapU, h, selectPair_true, Bool.not_true, selectPair_false,
        Function.comp_def, Prod.swap] using measurable_swap.comp (measurable_pi_apply i)
  have hswap_pres : (supersampleMeasure n P).map swapU = supersampleMeasure n P := by
    rw [supersampleMeasure_def]
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply hswap_meas (MeasurableSet.univ_pi ht)]
    have hpre :
        swapU ⁻¹' Set.univ.pi t =
          Set.univ.pi fun i ↦ (if u i then Prod.swap else id) ⁻¹' t i := by
      ext st
      simp only [Set.mem_preimage, Set.mem_univ_pi, swapU]
      refine forall_congr' fun i ↦ ?_
      cases u i <;> simp [Prod.swap]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases u i
    · simp
    · simpa [Measure.map_apply measurable_swap (ht i)] using
        congrArg (fun μ : Measure (Z × Z) ↦ μ (t i)) (Measure.prod_swap (μ := P) (ν := P))
  have hsplit_meas :
      Measurable (fun g : Fin n → Z × Z ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hcomp :
      (fun st : Fin n → Z × Z ↦ (trainDataset st u, ghostDataset st u)) =
        (fun g : Fin n → Z × Z ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) ∘ swapU := by
    ext st i <;> rfl
  rw [hcomp, ← Measure.map_map hsplit_meas hswap_meas, hswap_pres]
  exact map_arrowProd_supersampleMeasure n P

/-- The joint distribution of `(trainDataset st u, ghostDataset st u)` under the supersample and
uniform bit measures is `(iidSampleMeasure n P).prod (iidSampleMeasure n P)`. -/
theorem map_trainDataset_ghostDataset_supersampleMeasure (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] :
    ((supersampleMeasure n P).prod (subsampleBitsMeasure n)).map
      (fun p ↦ (trainDataset p.1 p.2, ghostDataset p.1 p.2)) =
      (iidSampleMeasure n P).prod (iidSampleMeasure n P) := by
  have htg : Measurable (fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦
      (trainDataset p.1 p.2, ghostDataset p.1 p.2)) :=
    measurable_trainDataset.prodMk measurable_ghostDataset
  ext E hE
  rw [Measure.map_apply htg hE, Measure.prod_apply_symm (htg hE)]
  have hsec : ∀ u : Fin n → Bool,
      supersampleMeasure n P
        ((fun st : Fin n → Z × Z ↦ (st, u)) ⁻¹'
          ((fun p : (Fin n → Z × Z) × (Fin n → Bool) ↦
            (trainDataset p.1 p.2, ghostDataset p.1 p.2)) ⁻¹' E)) =
        ((iidSampleMeasure n P).prod (iidSampleMeasure n P)) E := by
    intro u
    have hmeas_u : Measurable (fun st : Fin n → Z × Z ↦ (trainDataset st u, ghostDataset st u)) :=
      htg.comp (measurable_id.prodMk measurable_const)
    rw [← map_trainGhost_fixedBits n P u, Measure.map_apply hmeas_u hE]
    rfl
  simp_rw [hsec]
  rw [lintegral_const, measure_univ, mul_one]

private theorem map_compProd_comap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (η : Kernel β γ) [IsSFiniteKernel η]
    {f : α → β} (hf : Measurable f) :
    (μ ⊗ₘ η.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ η := by
  have hprod : Measurable (Prod.map f (id : γ → γ)) := hf.prodMap measurable_id
  ext E hE
  rw [Measure.map_apply hprod hE, Measure.compProd_apply (hprod hE), Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.comap_apply]
  rfl

private theorem map_proj1_trainGhost {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    (((iidSampleMeasure n P).prod (iidSampleMeasure n P)) ⊗ₘ
        (κ.comap Prod.fst measurable_fst)).map
      (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ (q.1.1, q.2)) =
      iidSampleMeasure n P ⊗ₘ κ := by
  have hmap :=
    map_compProd_comap ((iidSampleMeasure n P).prod (iidSampleMeasure n P)) κ measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at hmap
  exact hmap

private theorem map_proj2_trainGhost {n : ℕ} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (i : Fin n) :
    (((iidSampleMeasure n P).prod (iidSampleMeasure n P)) ⊗ₘ
        (κ.comap Prod.fst measurable_fst)).map
      (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ ((q.1.1, q.2), q.1.2 i)) =
      (iidSampleMeasure n P ⊗ₘ κ).prod P := by
  have hproj : Measurable (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦
      ((q.1.1, q.2), q.1.2 i)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hproj (hA.prod hB), Measure.compProd_apply (hproj (hA.prod hB))]
  simp_rw [Kernel.comap_apply]
  have hsec : ∀ p : (Fin n → Z) × (Fin n → Z),
      κ p.1
        (Prod.mk p ⁻¹' ((fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦
          ((q.1.1, q.2), q.1.2 i)) ⁻¹' (A ×ˢ B))) =
        κ p.1 (Prod.mk p.1 ⁻¹' A) *
          ((fun s' : Fin n → Z ↦ s' i) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
    intro p
    by_cases hp : p.2 i ∈ B
    · have hset :
          Prod.mk p ⁻¹' ((fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦
            ((q.1.1, q.2), q.1.2 i)) ⁻¹' (A ×ˢ B)) = Prod.mk p.1 ⁻¹' A := by
        ext w
        simp [hp]
      rw [hset, Set.indicator_of_mem (show p.2 ∈ (fun s' : Fin n → Z ↦ s' i) ⁻¹' B from hp),
        mul_one]
    · have hset :
          Prod.mk p ⁻¹' ((fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦
            ((q.1.1, q.2), q.1.2 i)) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext w
        simp [hp]
      rw [hset, Set.indicator_of_notMem (show p.2 ∉ (fun s' : Fin n → Z ↦ s' i) ⁻¹' B from hp),
        measure_empty, mul_zero]
  simp_rw [hsec]
  have hf₁ : Measurable (fun s : Fin n → Z ↦ κ s (Prod.mk s ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left hA
  have hf₂ : Measurable (fun s' : Fin n → Z ↦
      ((fun s' : Fin n → Z ↦ s' i) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) s') :=
    measurable_const.indicator (measurable_pi_apply i hB)
  rw [MeasureTheory.lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable,
    ← Measure.compProd_apply hA, lintegral_indicator (measurable_pi_apply i hB),
    setLIntegral_const, one_mul]
  have heval :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage
      hB.nullMeasurableSet
  rw [iidSampleMeasure_def, heval]

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_real t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Fundamental randomized-subsample expectation identity: the expected empirical generalization
error under the supersample and uniform selection bits equals the standard expected generalization
error `expectedGenError P κ ℓ`. -/
theorem integral_empiricalGenError_eq_expectedGenError {n : ℕ} (hn : 0 < n)
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ}
    (hℓ_train : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × W ↦ ℓ p.2 (p.1 i)) (iidSampleMeasure n P ⊗ₘ κ))
    (hℓ_test :
      Integrable (fun q : ((Fin n → Z) × W) × Z ↦ ℓ q.1.2 q.2)
        ((iidSampleMeasure n P ⊗ₘ κ).prod P)) :
    ∫ p, empiricalGenError ℓ p.1.1 p.1.2 p.2
      ∂(((supersampleMeasure n P).prod (subsampleBitsMeasure n)) ⊗ₘ rsForwardKernel κ) =
      expectedGenError P κ ℓ := by
  let π₁₂ : (Fin n → Z × Z) × (Fin n → Bool) → (Fin n → Z) × (Fin n → Z) :=
    fun p ↦ (trainDataset p.1 p.2, ghostDataset p.1 p.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_trainDataset.prodMk measurable_ghostDataset
  let ν : Measure (((Fin n → Z) × (Fin n → Z)) × W) :=
    ((iidSampleMeasure n P).prod (iidSampleMeasure n P)) ⊗ₘ (κ.comap Prod.fst measurable_fst)
  have hmap_rs :
      (((supersampleMeasure n P).prod (subsampleBitsMeasure n)) ⊗ₘ rsForwardKernel κ).map
        (Prod.map π₁₂ id) = ν := by
    have hrs : rsForwardKernel κ = (κ.comap Prod.fst measurable_fst).comap π₁₂ hπ₁₂ := by
      ext p E _hE
      rfl
    rw [hrs, map_compProd_comap _ _ hπ₁₂, map_trainDataset_ghostDataset_supersampleMeasure]
  let proj₁ : ((Fin n → Z) × (Fin n → Z)) × W → (Fin n → Z) × W := fun q ↦ (q.1.1, q.2)
  have hproj₁ : Measurable proj₁ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hint_train_i : ∀ i : Fin n,
      Integrable (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ ℓ q.2 (q.1.1 i)) ν := by
    intro i
    have h := hℓ_train i
    rw [← map_proj1_trainGhost P κ] at h
    exact (integrable_map_measure h.aestronglyMeasurable hproj₁.aemeasurable).mp h
  have hint_test_i : ∀ i : Fin n,
      Integrable (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ ℓ q.2 (q.1.2 i)) ν := by
    intro i
    let proj₂ : ((Fin n → Z) × (Fin n → Z)) × W → ((Fin n → Z) × W) × Z :=
      fun q ↦ ((q.1.1, q.2), q.1.2 i)
    have hproj₂ : Measurable proj₂ :=
      hproj₁.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    have h := hℓ_test
    rw [← map_proj2_trainGhost P κ i] at h
    exact (integrable_map_measure h.aestronglyMeasurable hproj₂.aemeasurable).mp h
  have hint_emp_train :
      Integrable (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ empiricalRisk ℓ q.2 q.1.1) ν := by
    simp_rw [empiricalRisk_apply]
    exact (integrable_finset_sum_real Finset.univ fun i _ ↦ hint_train_i i).const_mul _
  have hint_emp_ghost :
      Integrable (fun q : ((Fin n → Z) × (Fin n → Z)) × W ↦ empiricalRisk ℓ q.2 q.1.2) ν := by
    simp_rw [empiricalRisk_apply]
    exact (integrable_finset_sum_real Finset.univ fun i _ ↦ hint_test_i i).const_mul _
  have hstep1 :
      ∫ p, empiricalGenError ℓ p.1.1 p.1.2 p.2
        ∂(((supersampleMeasure n P).prod (subsampleBitsMeasure n)) ⊗ₘ rsForwardKernel κ) =
      ∫ q, (empiricalRisk ℓ q.2 q.1.2 - empiricalRisk ℓ q.2 q.1.1) ∂ν := by
    rw [← hmap_rs, integral_map (hπ₁₂.prodMap measurable_id).aemeasurable
      (by rw [hmap_rs]; exact (hint_emp_ghost.sub hint_emp_train).aestronglyMeasurable)]
    rfl
  rw [hstep1, integral_sub hint_emp_ghost hint_emp_train]
  have hghost_eq :
      ∫ q, empiricalRisk ℓ q.2 q.1.2 ∂ν =
        ∫ p, populationRisk P ℓ p.2 ∂(iidSampleMeasure n P ⊗ₘ κ) := by
    simp_rw [empiricalRisk_apply, Fintype.card_fin]
    rw [integral_const_mul, integral_finset_sum_real _ fun i _ ↦ hint_test_i i]
    have hterm : ∀ i : Fin n,
        ∫ q, ℓ q.2 (q.1.2 i) ∂ν = ∫ p, populationRisk P ℓ p.2 ∂(iidSampleMeasure n P ⊗ₘ κ) := by
      intro i
      let proj₂ : ((Fin n → Z) × (Fin n → Z)) × W → ((Fin n → Z) × W) × Z :=
        fun q ↦ ((q.1.1, q.2), q.1.2 i)
      have hproj₂ : Measurable proj₂ :=
        hproj₁.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
      have h1 :
          ∫ q, ℓ q.2 (q.1.2 i) ∂ν =
            ∫ r, ℓ r.1.2 r.2 ∂((iidSampleMeasure n P ⊗ₘ κ).prod P) := by
        rw [← map_proj2_trainGhost P κ i,
          integral_map hproj₂.aemeasurable
            (by rw [map_proj2_trainGhost]; exact hℓ_test.aestronglyMeasurable)]
      rw [h1, integral_prod _ hℓ_test]
      simp only [populationRisk_apply]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hn_ne, one_mul]
  have htrain_eq :
      ∫ q, empiricalRisk ℓ q.2 q.1.1 ∂ν =
        ∫ p, empiricalRisk ℓ p.2 p.1 ∂(iidSampleMeasure n P ⊗ₘ κ) := by
    have hint_emp :
        Integrable (fun p : (Fin n → Z) × W ↦ empiricalRisk ℓ p.2 p.1)
          (iidSampleMeasure n P ⊗ₘ κ) := by
      simp_rw [empiricalRisk_apply]
      exact (integrable_finset_sum_real Finset.univ fun i _ ↦ hℓ_train i).const_mul _
    rw [← map_proj1_trainGhost P κ,
      integral_map hproj₁.aemeasurable
        (by rw [map_proj1_trainGhost]; exact hint_emp.aestronglyMeasurable)]
  have hint_pop :
      Integrable (fun p : (Fin n → Z) × W ↦ populationRisk P ℓ p.2)
        (iidSampleMeasure n P ⊗ₘ κ) := by
    simp only [populationRisk_apply]
    exact hℓ_test.integral_prod_left
  have hint_emp :
      Integrable (fun p : (Fin n → Z) × W ↦ empiricalRisk ℓ p.2 p.1)
        (iidSampleMeasure n P ⊗ₘ κ) := by
    simp_rw [empiricalRisk_apply]
    exact (integrable_finset_sum_real Finset.univ fun i _ ↦ hℓ_train i).const_mul _
  rw [hghost_eq, htrain_eq, ← integral_sub hint_pop hint_emp, expectedGenError_def,
    expectedGenErrorJoint_def]
  simp only [generalizationError_apply]

end RandomizedSubsample

/-! ### Concrete Non-Degenerate Witnesses -/

section Witnesses

private theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂InformationTheory.uniformBoolMeasure = (2 : ℝ)⁻¹ * f false + (2 : ℝ)⁻¹ * f true := by
  rw [InformationTheory.uniformBoolMeasure_def, integral_add_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  · simp [NNReal.smul_def]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

/-- Non-degenerate overfitting witness on `Bool` ($n = 1$): memorizing the single training bit
under zero-one loss and uniform data distribution yields strictly positive expected generalization
error `1 / 2`. -/
theorem expectedGenError_memorizingBool_eq_half :
    expectedGenError InformationTheory.uniformBoolMeasure
      (Kernel.deterministic (fun s : Fin 1 → Bool ↦ s 0) (measurable_pi_apply (0 : Fin 1)))
      (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) = (2 : ℝ)⁻¹ := by
  have hint :
      Integrable
        (fun p : (Fin 1 → Bool) × Bool ↦
          generalizationError InformationTheory.uniformBoolMeasure
            (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) (fun _ ↦ p.2) p.1)
        (iidSampleMeasure 1 InformationTheory.uniformBoolMeasure ⊗ₘ
          Kernel.deterministic (fun s : Fin 1 → Bool ↦ s 0) (measurable_pi_apply (0 : Fin 1))) :=
    Integrable.of_finite
  rw [expectedGenError_eq_integral_sub hint]
  have hinner : ∀ s : Fin 1 → Bool,
      ∫ w, generalizationError InformationTheory.uniformBoolMeasure
          (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) (fun _ ↦ w) s
        ∂(Kernel.deterministic (fun s : Fin 1 → Bool ↦ s 0) (measurable_pi_apply (0 : Fin 1)) s) =
      (2 : ℝ)⁻¹ := by
    intro s
    rw [Kernel.deterministic_apply, integral_dirac, generalizationError_apply, populationRisk_apply,
      empiricalRisk_apply, Fintype.card_fin, integral_uniformBoolMeasure]
    cases hs : s 0 <;> simp [hs]
  simp_rw [hinner]
  simp

/-- On the memorizing `Bool` witness ($n = 1$), the expected randomized-subsample empirical
generalization error equals `1 / 2`, matching `expectedGenError`. -/
theorem integral_empiricalGenError_memorizingBool_eq_half :
    ∫ p, empiricalGenError (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) p.1.1 p.1.2 p.2
      ∂(((supersampleMeasure 1 InformationTheory.uniformBoolMeasure).prod
          (subsampleBitsMeasure 1)) ⊗ₘ
        rsForwardKernel
          (Kernel.deterministic (fun s : Fin 1 → Bool ↦ s 0) (measurable_pi_apply (0 : Fin 1)))) =
      (2 : ℝ)⁻¹ := by
  rw [integral_empiricalGenError_eq_expectedGenError Nat.one_pos
    (fun _ ↦ Integrable.of_finite) Integrable.of_finite]
  exact expectedGenError_memorizingBool_eq_half

/-- Non-degenerate constant-algorithm witness on `Fin 2 → Bool`: outputting a data-independent
hypothesis under zero-one loss and uniform data distribution yields expected generalization error
`0`. -/
theorem expectedGenError_constBool_eq_zero :
    expectedGenError InformationTheory.uniformBoolMeasure
      (Kernel.deterministic (fun _ : Fin 2 → Bool ↦ false) measurable_const)
      (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) = 0 := by
  let κ₀ : Kernel (Fin 2 → Bool) Bool :=
    Kernel.deterministic (fun _ : Fin 2 → Bool ↦ false) measurable_const
  change expectedGenError InformationTheory.uniformBoolMeasure κ₀
      (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) = 0
  have hint :
      Integrable
        (fun p : (Fin 2 → Bool) × Bool ↦
          generalizationError InformationTheory.uniformBoolMeasure
            (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) (fun _ ↦ p.2) p.1)
        (iidSampleMeasure 2 InformationTheory.uniformBoolMeasure ⊗ₘ κ₀) :=
    Integrable.of_finite
  rw [expectedGenError_eq_integral_sub hint]
  have hinner : ∀ s : Fin 2 → Bool,
      ∫ w, generalizationError InformationTheory.uniformBoolMeasure
          (fun w z : Bool ↦ if w = z then (0 : ℝ) else 1) (fun _ ↦ w) s
        ∂(κ₀ s) =
      (2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ *
        ((if false = s 0 then (0 : ℝ) else 1) + (if false = s 1 then (0 : ℝ) else 1)) := by
    intro s
    rw [Kernel.deterministic_apply, integral_dirac, generalizationError_apply, populationRisk_apply,
      empiricalRisk_apply, Fintype.card_fin, integral_uniformBoolMeasure, Fin.sum_univ_two]
    norm_num
  simp_rw [hinner]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite]
  have hcoord : ∀ i : Fin 2,
      ∫ s : Fin 2 → Bool, (if false = s i then (0 : ℝ) else 1)
        ∂(iidSampleMeasure 2 InformationTheory.uniformBoolMeasure) = (2 : ℝ)⁻¹ := by
    intro i
    have hmap :
        (iidSampleMeasure 2 InformationTheory.uniformBoolMeasure).map (fun s : Fin 2 → Bool ↦ s i) =
          InformationTheory.uniformBoolMeasure := by
      rw [iidSampleMeasure_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦
        InformationTheory.uniformBoolMeasure) i).map_eq
    have heval : Measurable (fun s : Fin 2 → Bool ↦ s i) := measurable_pi_apply i
    have h := integral_map (μ := iidSampleMeasure 2 InformationTheory.uniformBoolMeasure)
      heval.aemeasurable (f := fun z : Bool ↦ if false = z then (0 : ℝ) else 1)
      (measurable_of_countable _).aestronglyMeasurable
    rw [hmap] at h
    rw [← h, integral_uniformBoolMeasure]
    norm_num
  rw [hcoord 0, hcoord 1]
  simp
  ring

end Witnesses

end Statistics
