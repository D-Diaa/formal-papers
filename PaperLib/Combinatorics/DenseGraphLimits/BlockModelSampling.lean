module

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.Basic
public import PaperLib.Combinatorics.DenseGraphLimits.ChatterjeeVaradhan
public import PaperLib.Combinatorics.DenseGraphLimits.StochasticBlockModel
public import PaperLib.Combinatorics.DenseGraphLimits.WeightedSampling
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Block-Conditional Graphon Sampling and SBM Large Deviation Lower Bound

Given a nonzero integer block-proportion vector `α : Fin k → ℕ` and scaling factor `n : ℕ`, this
module constructs the block-conditional sampling measures on the unit interval `I` and on finite
simple graphs `SimpleGraph (Fin (∑ i, n * α i))`, proves convergence in probability of sampled
step graphons in the cut metric, bounds the Kullback--Leibler divergence against the stochastic
block model `sbmGraphLaw (fun i ↦ n * α i) p`, generalizes the finite-space two-atom KL event
lower bound to non-full-support reference measures, and derives the open-set large deviation lower
bound for `sbmQuotLaw (fun i ↦ n * α i) p` with rate `PaperLib.MeasureTheory.lscRegularization
(stepMatrixRate _ _ p)`.

## Main declarations

- `DenseGraphLimits.blockCellMeasure`, `DenseGraphLimits.instIsProbabilityMeasureBlockCellMeasure`,
  `DenseGraphLimits.blockCellMeasure_absolutelyContinuous_restrict`,
  `DenseGraphLimits.blockCellMeasure_absolutelyContinuous_volume`,
  `DenseGraphLimits.sum_blockCellMeasure_eq_volume`: conditional uniform measures on the cells of
  `intervalPartition` and exact reconstruction of scaled Lebesgue measure.
- `DenseGraphLimits.blockSamplePointLaw`, `DenseGraphLimits.blockSampleGraphLaw`,
  `DenseGraphLimits.blockSampleGraphLaw_singleton`,
  `DenseGraphLimits.blockSampleGraphLaw_real_singleton`: block-conditional point and graph
  sampling laws.
- `DenseGraphLimits.tendsto_blockSampleGraphLaw_cutDist_inProbability`: convergence in probability
  of `finiteGraphGraphon G` to `W` in cut distance under `blockSampleGraphLaw`.
- `DenseGraphLimits.klDiv_blockSampleGraphLaw_sbmGraphLaw_le`,
  `DenseGraphLimits.klDiv_blockSampleGraphLaw_sbmGraphLaw_le_ofReal`: Kullback--Leibler divergence
  upper bound against `sbmGraphLaw` (including boundary entries `p i j ∈ {0, 1}`).
- `DenseGraphLimits.measureReal_pos_and_mul_log_le_of_klDiv_le_of_ac`: two-atom KL event lower
  bound on finite probability spaces without full-support assumptions on `P`.
- `DenseGraphLimits.hasLDP_lowerBound_sbmQuotLaw`: open-set large deviation lower bound for
  `sbmQuotLaw` at speed `(n * ∑ i, α i) ^ 2`.

## References

- C. Borgs, J. Chayes, J. Gaudio, S. Petti, and S. Sen, *A large deviation principle for block
  models*, Ann. Probab. 51 (2023), 1373–1428.
- S. Chatterjee and S. R. S. Varadhan, *The large deviation principle for the Erdős–Rényi random
  graph*, European J. Combin. 32 (2011), 1000–1017.
-/

public section

noncomputable section

open Filter Topology MeasureTheory InformationTheory Set
open TauCeti.DenseGraphLimits TauCeti.Probability
open scoped ENNReal NNReal unitInterval

namespace DenseGraphLimits

/-! ### 1. Block-conditional unit-interval measures -/

section BlockCellMeasure

private lemma sum_nat_pos_of_ne_zero {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) :
    0 < ∑ i : Fin k, α i := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private lemma volume_intervalPartition_pos {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) {i : Fin k}
    (hi : α i ≠ 0) :
    0 < volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
      (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i) := by
  rw [volume_intervalPartition]
  exact ENNReal.div_pos (Nat.cast_ne_zero.2 hi)
    (ne_of_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.coe_lt_top))

private lemma mul_inv_volume_intervalPartition {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) (n : ℕ)
    {i : Fin k} (hi : α i ≠ 0) :
    ((n * α i : ℕ) : ℝ≥0∞) *
      (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i))⁻¹ =
      ((n * ∑ j : Fin k, α j : ℕ) : ℝ≥0∞) := by
  have hvol : volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
      (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i) =
      (α i : ℝ≥0∞) / ((∑ j : Fin k, α j : ℕ) : ℝ≥0∞) := by simp
  have hA0 : ((∑ j : Fin k, α j : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (sum_nat_pos_of_ne_zero hα).ne'
  rw [hvol, ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl hA0), ← mul_div_assoc]
  have hmul : ((n * α i : ℕ) : ℝ≥0∞) * ((∑ j : Fin k, α j : ℕ) : ℝ≥0∞) =
      ((n * ∑ j : Fin k, α j : ℕ) : ℝ≥0∞) * (α i : ℝ≥0∞) := by simp only [Nat.cast_mul]; ring
  rw [hmul, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.2 hi) (ENNReal.natCast_ne_top _)]

/-- Conditional uniform probability measure on the `i`-th cell of `intervalPartition` for an integer
proportion vector `α : Fin k → ℕ` (defaulting to `volume` when `α i = 0`). -/
def blockCellMeasure {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (i : Fin k) : Measure I :=
  if α i = 0 then volume
  else (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
    (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i))⁻¹ •
    volume.restrict ((intervalPartition (fun j ↦ (α j : ℝ≥0))
      (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i)

/-- Definitional expansion of `blockCellMeasure`. -/
theorem blockCellMeasure_def {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (i : Fin k) :
    blockCellMeasure α hα i =
      if α i = 0 then volume
      else (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i))⁻¹ •
        volume.restrict ((intervalPartition (fun j ↦ (α j : ℝ≥0))
          (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i) := by rfl

/-- On a zero-weight block, `blockCellMeasure` defaults to `volume`. -/
@[simp] theorem blockCellMeasure_of_eq_zero {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) {i : Fin k}
    (hi : α i = 0) : blockCellMeasure α hα i = volume := by
  rw [blockCellMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- On a positive-weight block, `blockCellMeasure` is the normalized restriction of `volume`. -/
theorem blockCellMeasure_of_ne_zero {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) {i : Fin k}
    (hi : α i ≠ 0) :
    blockCellMeasure α hα i =
      (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i))⁻¹ •
        volume.restrict ((intervalPartition (fun j ↦ (α j : ℝ≥0))
          (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i) := by
  rw [blockCellMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- Each block-conditional cell measure is a probability measure on `I`. -/
instance instIsProbabilityMeasureBlockCellMeasure {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (i : Fin k) : IsProbabilityMeasure (blockCellMeasure α hα i) := by
  by_cases hi : α i = 0
  · rw [blockCellMeasure_of_eq_zero hα hi]; infer_instance
  · constructor
    rw [blockCellMeasure_of_ne_zero hα hi, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (volume_intervalPartition_pos hα hi).ne' (measure_ne_top _ _)

/-- On a positive-weight block, `blockCellMeasure α hα i` is absolutely continuous with respect to
`volume` restricted to the `i`-th cell of `intervalPartition`. -/
theorem blockCellMeasure_absolutelyContinuous_restrict {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0)
    {i : Fin k} (hi : α i ≠ 0) :
    blockCellMeasure α hα i ≪
      volume.restrict ((intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i) := by
  rw [blockCellMeasure_of_ne_zero hα hi]; exact Measure.smul_absolutelyContinuous

/-- Every `blockCellMeasure α hα i` is absolutely continuous with respect to `volume`. -/
theorem blockCellMeasure_absolutelyContinuous_volume {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (i : Fin k) : blockCellMeasure α hα i ≪ (volume : Measure I) := by
  by_cases hi : α i = 0
  · rw [blockCellMeasure_of_eq_zero hα hi]
  · exact (blockCellMeasure_absolutelyContinuous_restrict hα hi).trans
      Measure.restrict_le_self.absolutelyContinuous

/-- Summing `blockCellMeasure` across all vertices of `sbmBlockOf (n * α)` recovers
`(n * ∑ i, α i) • volume` on `I`. -/
theorem sum_blockCellMeasure_eq_volume {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (n : ℕ) :
    (∑ v : Fin (∑ i : Fin k, n * α i),
        blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) v)) =
      ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) • (volume : Measure I) := by
  let a : Fin k → ℕ := fun i ↦ n * α i
  let αNN : Fin k → ℝ≥0 := fun j ↦ (α j : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j))
  let P := intervalPartition αNN hαNN
  have hgroup : (∑ v : Fin (∑ i : Fin k, a i), blockCellMeasure α hα (sbmBlockOf a v)) =
      ∑ i : Fin k, (a i : ℝ≥0∞) • blockCellMeasure α hα i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sbmBlockOf a) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const,
      sbmBlockOf_preimage_card a i, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  have hterm : ∀ i : Fin k, (a i : ℝ≥0∞) • blockCellMeasure α hα i =
      ((n * ∑ j : Fin k, α j : ℕ) : ℝ≥0∞) • volume.restrict (P.parts i) := fun i ↦ by
    by_cases hi : α i = 0
    · have hemp : P.parts i = ∅ :=
        intervalPartition_parts_eq_empty_of_zero hαNN (by simp [αNN, hi])
      simp [a, hi, hemp]
    · rw [blockCellMeasure_of_ne_zero hα hi, smul_smul, mul_inv_volume_intervalPartition hα n hi]
  rw [hgroup, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, ← Measure.sum_fintype,
    ← Measure.restrict_iUnion P.pairwiseDisjoint P.measurable, P.iUnion_eq, Measure.restrict_univ]

end BlockCellMeasure

/-! ### 2. Block-conditional point and graph sampling laws -/

section BlockSamplingLaws

/-- Product probability measure on `Fin (∑ i, n * α i) → I` drawing each vertex position
independently from its assigned block cell in `intervalPartition`. -/
def blockSamplePointLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (n : ℕ) :
    Measure (Fin (∑ i : Fin k, n * α i) → I) :=
  Measure.pi fun v ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) v)

/-- Definitional expansion of `blockSamplePointLaw`. -/
theorem blockSamplePointLaw_def {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (n : ℕ) :
    blockSamplePointLaw α hα n =
      Measure.pi fun v ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) v) := by rfl

/-- `blockSamplePointLaw α hα n` is a probability measure. -/
instance instIsProbabilityMeasureBlockSamplePointLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (n : ℕ) : IsProbabilityMeasure (blockSamplePointLaw α hα n) := by
  rw [blockSamplePointLaw_def]; infer_instance

/-- Law on `SimpleGraph (Fin (∑ i, n * α i))` obtained by drawing block-conditional positions from
`blockSamplePointLaw α hα n` and rounding edge weights sampled from `W`. -/
def blockSampleGraphLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ) :
    Measure (SimpleGraph (Fin (∑ i : Fin k, n * α i))) :=
  (blockSamplePointLaw α hα n).bind fun x ↦ roundingMeasure (sampleWeightedGraph W x)

/-- Definitional expansion of `blockSampleGraphLaw`. -/
theorem blockSampleGraphLaw_def {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ) :
    blockSampleGraphLaw α hα W n =
      (blockSamplePointLaw α hα n).bind fun x ↦ roundingMeasure (sampleWeightedGraph W x) := by rfl

private lemma measurable_rounding_sample {k : ℕ} (α : Fin k → ℕ)
    (W : Graphon I (volume : Measure I)) (n : ℕ) :
    Measurable fun x : Fin (∑ i : Fin k, n * α i) → I ↦
      roundingMeasure (sampleWeightedGraph W x) :=
  measurable_roundingMeasure.comp (measurable_sampleWeightedGraph W)

/-- `blockSampleGraphLaw α hα W n` is a probability measure. -/
instance instIsProbabilityMeasureBlockSampleGraphLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ) :
    IsProbabilityMeasure (blockSampleGraphLaw α hα W n) := by
  constructor
  rw [blockSampleGraphLaw_def, Measure.bind_apply MeasurableSet.univ
    (measurable_rounding_sample α W n).aemeasurable]
  simp

/-- Singleton probability mass under `blockSampleGraphLaw` expressed via `sampleIntegrand`. -/
@[simp] theorem blockSampleGraphLaw_singleton {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ)
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) :
    blockSampleGraphLaw α hα W n {G} =
      ∫⁻ x, ENNReal.ofReal (sampleIntegrand W G x) ∂blockSamplePointLaw α hα n := by
  rw [blockSampleGraphLaw_def, Measure.bind_apply (measurableSet_singleton G)
    (measurable_rounding_sample α W n).aemeasurable]
  simp_rw [roundingMeasure_singleton, roundingWeight_sampleWeightedGraph]

private lemma integrable_sampleIntegrand_block {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ)
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) :
    Integrable (sampleIntegrand W G) (blockSamplePointLaw α hα n) :=
  (integrable_const (1 : ℝ)).mono' (measurable_sampleIntegrand W G).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sampleIntegrand_nonneg W G x)]
      exact sampleIntegrand_le_one W G x)

/-- Real-valued singleton probability mass under `blockSampleGraphLaw`. -/
theorem blockSampleGraphLaw_real_singleton {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ)
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) :
    (blockSampleGraphLaw α hα W n).real {G} =
      ∫ x, sampleIntegrand W G x ∂blockSamplePointLaw α hα n := by
  rw [Measure.real, blockSampleGraphLaw_singleton,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sampleIntegrand_block α hα W n G)
      (ae_of_all _ (sampleIntegrand_nonneg W G)),
    ENNReal.toReal_ofReal (integral_nonneg (sampleIntegrand_nonneg W G))]

end BlockSamplingLaws

/-! ### 3. Cut-distance concentration in probability -/

section Concentration

private lemma sum_lintegral_pi_eq :
    ∀ {m N : ℕ} (ν : Fin N → Measure I) [∀ v, IsFiniteMeasure (ν v)]
      {g : (Fin m → I) → ℝ≥0∞}, Measurable g →
      ∑ φ : Fin m → Fin N, ∫⁻ y, g y ∂(Measure.pi fun j ↦ ν (φ j)) =
        ∫⁻ y, g y ∂(Measure.pi fun _ : Fin m ↦ ∑ v : Fin N, ν v)
  | 0, N, ν, _, g, _ => by
    have huniq : ∀ μ : Fin 0 → Measure I, Measure.pi μ = Measure.dirac Fin.elim0 := fun μ ↦ by
      have : ∀ i : Fin 0, SigmaFinite (μ i) := fun i ↦ i.elim0
      refine Measure.pi_eq (α := fun _ : Fin 0 ↦ I) (μ := μ) fun s _ ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ i.elim0)]; simp [Set.indicator]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin N)
      (fun φ _ hne ↦ absurd (Subsingleton.elim φ Fin.elim0) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h), huniq, huniq]
  | m + 1, N, ν, _, g, hg => by
    let e : Fin N × (Fin m → Fin N) ≃ (Fin (m + 1) → Fin N) :=
      Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin N)
    have hsplit : ∀ μ : Fin (m + 1) → Measure I, [∀ i, SigmaFinite (μ i)] →
        ∫⁻ y, g y ∂(Measure.pi μ) =
          ∫⁻ a, (∫⁻ w, g (Fin.cons a w) ∂(Measure.pi fun j : Fin m ↦ μ j.succ)) ∂(μ 0) := by
      intro μ _
      have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) ↦ I) μ 0
      have hm_symm : Measurable fun p : I × (Fin m → I) ↦
          g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ I) 0).symm p) :=
        hg.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
      rw [← hmp.symm.lintegral_comp hg, lintegral_prod _ hm_symm.aemeasurable]
      simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.succAbove_zero]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (v₀ : Fin N) (φ' : Fin m → Fin N),
        ∫⁻ y, g y ∂(Measure.pi fun j ↦ ν (e (v₀, φ') j)) =
          ∫⁻ a, (∫⁻ w, g (Fin.cons a w) ∂(Measure.pi fun j ↦ ν (φ' j))) ∂(ν v₀) := fun v₀ φ' ↦ by
      rw [hsplit]
      simp_rw [show e (v₀, φ') 0 = v₀ by simp [e],
        show ∀ j : Fin m, e (v₀, φ') j.succ = φ' j by intro j; simp [e]]
    simp_rw [hterm]
    have hinner : ∀ v₀ : Fin N,
        (∑ φ' : Fin m → Fin N,
          ∫⁻ a, (∫⁻ w, g (Fin.cons a w) ∂(Measure.pi fun j ↦ ν (φ' j))) ∂(ν v₀)) =
        ∫⁻ a, (∫⁻ w, g (Fin.cons a w) ∂(Measure.pi fun _ : Fin m ↦ ∑ v : Fin N, ν v)) ∂(ν v₀) := by
      intro v₀
      rw [← lintegral_finsetSum Finset.univ fun φ' _ ↦ (hg.comp_finCons).lintegral_prod_right']
      exact lintegral_congr fun a ↦
        sum_lintegral_pi_eq ν (hg.comp_finCons.comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]; rw [hsplit, lintegral_finsetSum_measure]

private lemma measure_pi_smul_nat (m c : ℕ) (μ : Measure I) [IsFiniteMeasure μ] :
    (Measure.pi fun _ : Fin m ↦ (c : ℝ≥0∞) • μ) =
      (c : ℝ≥0∞) ^ m • Measure.pi fun _ : Fin m ↦ μ := by
  have : IsFiniteMeasure ((c : ℝ≥0∞) • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top c) (measure_lt_top μ Set.univ)⟩
  refine Measure.pi_eq (α := fun _ : Fin m ↦ I) (μ := fun _ ↦ (c : ℝ≥0∞) • μ) fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_integral_pi_blockCellMeasure {k m : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (n : ℕ)
    {f : (Fin m → I) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ 1) :
    (∑ φ : Fin m → Fin (∑ i : Fin k, n * α i),
      ∫ y, f y ∂(Measure.pi fun j ↦
        blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) (φ j)))) =
      ((∑ i : Fin k, n * α i : ℕ) : ℝ) ^ m *
        ∫ y, f y ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure I)) := by
  let a : Fin k → ℕ := fun i ↦ n * α i
  let N : ℕ := ∑ i : Fin k, a i
  have hN_eq : N = n * ∑ i : Fin k, α i := by simp [N, a, Finset.mul_sum]
  let ν : Fin N → Measure I := fun v ↦ blockCellMeasure α hα (sbmBlockOf a v)
  have hint_φ : ∀ φ : Fin m → Fin N, Integrable f (Measure.pi fun j ↦ ν (φ j)) := fun φ ↦
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]; exact hf_le y)
  have hint_vol : Integrable f (Measure.pi fun _ : Fin m ↦ (volume : Measure I)) :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]; exact hf_le y)
  have hsum_ν : (∑ v : Fin N, ν v) = (N : ℝ≥0∞) • (volume : Measure I) :=
    (sum_blockCellMeasure_eq_volume α hα n).trans (by rw [← hN_eq])
  have henn : ENNReal.ofReal (∑ φ : Fin m → Fin N, ∫ y, f y ∂(Measure.pi fun j ↦ ν (φ j))) =
      ENNReal.ofReal ((N : ℝ) ^ m *
        ∫ y, f y ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure I))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ integral_nonneg hf_nn]
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hint_φ _) (ae_of_all _ hf_nn)]
    rw [sum_lintegral_pi_eq ν (g := fun y ↦ ENNReal.ofReal (f y))
        (ENNReal.measurable_ofReal.comp hf_meas),
      hsum_ν, measure_pi_smul_nat, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hint_vol (ae_of_all _ hf_nn),
      ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) m),
      ENNReal.ofReal_pow (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ integral_nonneg hf_nn)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) m) (integral_nonneg hf_nn))).1 henn

private lemma homDensityFin_eq_sum_indicator {m N : ℕ} (F : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin N)) :
    homDensityFin F G = ((N : ℝ) ^ m)⁻¹ * ∑ φ : Fin m → Fin N,
      ({H : SimpleGraph (Fin N) | ∀ u v, F.Adj u v → H.Adj (φ u) (φ v)}.indicator
        (fun _ ↦ (1 : ℝ)) G) := by
  classical
  rw [homDensityFin_def, Fintype.card_fin, Fintype.card_fin, div_eq_inv_mul]; congr 1
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_boole]; norm_cast; rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun (f : F →g G) ↦
        ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u v h ↦ f.map_rel h⟩⟩
      invFun := fun φ ↦ ⟨φ.1, fun h ↦ (Finset.mem_filter.1 φ.2).2 _ _ h⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

private lemma integral_indicator_of_injective {k m : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (n : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    {φ : Fin m → Fin (∑ i : Fin k, n * α i)} (hφ : Function.Injective φ) :
    (∫ G, ({H : SimpleGraph (Fin (∑ i : Fin k, n * α i)) |
          ∀ u v, F.Adj u v → H.Adj (φ u) (φ v)}.indicator (fun _ ↦ (1 : ℝ)) G)
        ∂blockSampleGraphLaw α hα W n) =
      ∫ y : Fin m → I, (∏ e ∈ F.edgeFinset, edgeFactor W y e)
        ∂(Measure.pi fun j ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) (φ j))) := by
  classical
  let a : Fin k → ℕ := fun i ↦ n * α i
  let N : ℕ := ∑ i : Fin k, a i
  rw [integral_fintype (μ := blockSampleGraphLaw α hα W n) Integrable.of_finite]
  simp_rw [smul_eq_mul, blockSampleGraphLaw_real_singleton, ← integral_mul_const]
  rw [← integral_finsetSum _ fun G _ ↦ (integrable_sampleIntegrand_block α hα W n G).mul_const _]
  let T : Finset (Sym2 (Fin N)) := F.edgeFinset.image (Sym2.map φ)
  have hT : T ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
    induction e₀ using Sym2.ind with | _ u v =>
      change s(φ u, φ v) ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset
      simp [hφ.ne (F.ne_of_adj (SimpleGraph.mem_edgeFinset.1 he₀))]
  have hiff : ∀ G : SimpleGraph (Fin N),
      (∀ u v, F.Adj u v → G.Adj (φ u) (φ v)) ↔ (T : Set (Sym2 (Fin N))) ⊆ G.edgeSet := fun G ↦ by
    refine ⟨fun h e he ↦ ?_, fun h u v huv ↦ h (Finset.mem_coe.2
      (Finset.mem_image.2 ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 huv, rfl⟩))⟩
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    induction e₀ using Sym2.ind with | _ u v => exact h u v (SimpleGraph.mem_edgeFinset.1 he₀)
  have hinner : ∀ x : Fin N → I,
      (∑ G : SimpleGraph (Fin N), sampleIntegrand W G x *
          ({H : SimpleGraph (Fin N) | ∀ u v, F.Adj u v → H.Adj (φ u) (φ v)}.indicator
            (fun _ ↦ (1 : ℝ)) G)) =
      ∏ e ∈ F.edgeFinset, edgeFactor W (x ∘ φ) e := fun x ↦ by
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter, hiff]
    rw [sum_sampleIntegrand_superset_eq_prod_edgeFactor W T hT x,
      Finset.prod_image fun e₁ _ e₂ _ heq ↦ Sym2.map.injective hφ heq]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      change edgeFactor W x s(φ u, φ v) = edgeFactor W (x ∘ φ) s(u, v)
      simp [edgeFactor_mk]
  rw [integral_congr_ae (ae_of_all _ hinner)]
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun v ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) v)) ⟨φ, hφ⟩
  have hmp_map :
      (Measure.pi fun v ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) v)).map
          (fun x ↦ x ∘ φ) =
        Measure.pi fun j ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) (φ j)) :=
    hmp.map_eq
  have hmeas : AEStronglyMeasurable
      (fun y : Fin m → I ↦ ∏ e ∈ F.edgeFinset, edgeFactor W y e)
      (Measure.pi fun j ↦ blockCellMeasure α hα (sbmBlockOf (fun i ↦ n * α i) (φ j))) :=
    (measurable_prod_edgeFactor F.edgeFinset fun _ ↦ W).aestronglyMeasurable
  have hφm : Measurable (fun x : Fin (∑ i : Fin k, n * α i) → I ↦ x ∘ φ) := hmp.measurable
  rw [blockSamplePointLaw_def, ← hmp_map]
  exact (integral_map hφm.aemeasurable (hmp_map ▸ hmeas)).symm

private lemma tendsto_descFactorial_div_pow (m : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.descFactorial m : ℝ) / (N : ℝ) ^ m) atTop (𝓝 1) := by
  have hprod : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range m, (1 : ℝ))) :=
    tendsto_finsetProd _ fun i _ ↦ by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 m)] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 ((le_max_left 1 m).trans hN)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (N : ℝ) ^ m = ∏ _i ∈ Finset.range m, (N : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub ((Finset.mem_range.1 hi).le.trans ((le_max_right 1 m).trans hN)),
    sub_div, div_self hNpos.ne']

private lemma tendsto_integral_homDensity_blockSampleGraphLaw {k m : ℕ} (α : Fin k → ℕ)
    (hα : α ≠ 0) (W : Graphon I (volume : Measure I)) (F : SimpleGraph (Fin m))
    [DecidableRel F.Adj] :
    Tendsto (fun n ↦ ∫ G, homDensity F (finiteGraphGraphon G) ∂blockSampleGraphLaw α hα W n)
      atTop (𝓝 (homDensity F W)) := by
  classical
  have hApos : 0 < ∑ i : Fin k, α i := sum_nat_pos_of_ne_zero hα
  have hN_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin k, n * α i) atTop atTop := by
    simpa [Finset.mul_sum] using Filter.Tendsto.atTop_mul_const' hApos tendsto_id
  have herr_tend : Tendsto (fun n : ℕ ↦
      1 - ((∑ i : Fin k, n * α i).descFactorial m : ℝ) /
        ((∑ i : Fin k, n * α i : ℕ) : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_descFactorial_div_pow m).comp hN_tend)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  let a : Fin k → ℕ := fun i ↦ n * α i
  let N : ℕ := ∑ i : Fin k, a i
  have hNpos : 0 < N := by
    rw [show N = n * ∑ i : Fin k, α i by simp [N, a, Finset.mul_sum]]; exact Nat.mul_pos hn hApos
  have hNpow : (0 : ℝ) < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hNpos) m
  let Q := blockSampleGraphLaw α hα W n
  let g (φ : Fin m → Fin N) : ℝ :=
    ∫ G, ({H : SimpleGraph (Fin N) | ∀ u v, F.Adj u v → H.Adj (φ u) (φ v)}.indicator
      (fun _ ↦ (1 : ℝ)) G) ∂Q
  let h (φ : Fin m → Fin N) : ℝ :=
    ∫ y : Fin m → I, (∏ e ∈ F.edgeFinset, edgeFactor W y e)
      ∂(Measure.pi fun j ↦ blockCellMeasure α hα (sbmBlockOf a (φ j)))
  have hLHS : (∫ G, homDensity F (finiteGraphGraphon G) ∂Q) =
      ((N : ℝ) ^ m)⁻¹ * ∑ φ : Fin m → Fin N, g φ := by
    simp_rw [homDensity_finiteGraphGraphon F hNpos, homDensityFin_eq_sum_indicator F]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hRHS : homDensity F W = ((N : ℝ) ^ m)⁻¹ * ∑ φ : Fin m → Fin N, h φ := by
    rw [homDensity_def, sum_integral_pi_blockCellMeasure α hα n
      (measurable_prod_edgeFactor F.edgeFinset fun _ ↦ W)
      (fun y ↦ prod_edgeFactor_nonneg F.edgeFinset (fun _ ↦ W) y)
      (fun y ↦ prod_edgeFactor_le_one F.edgeFinset (fun _ ↦ W) y), inv_mul_cancel_left₀ hNpow.ne']
  rw [Real.norm_eq_abs, hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hNpow.le)]
  let Sbad : Finset (Fin m → Fin N) := Finset.univ.filter fun φ ↦ ¬ Function.Injective φ
  have hsum_bad : (∑ φ : Fin m → Fin N, (g φ - h φ)) = ∑ φ ∈ Sbad, (g φ - h φ) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hnot ↦ ?_
    rw [sub_eq_zero]; exact integral_indicator_of_injective α hα W n F (by simpa [Sbad] using hnot)
  have hterm_le : ∀ φ : Fin m → Fin N, |g φ - h φ| ≤ 1 := fun φ ↦ by
    have hg0 : 0 ≤ g φ := integral_nonneg fun G ↦ by
      simp only [Set.indicator_apply]; split_ifs <;> norm_num
    have hg1 : g φ ≤ 1 := by
      simpa using integral_mono (μ := Q) Integrable.of_finite (integrable_const (1 : ℝ))
        (fun G ↦ by simp only [Set.indicator_apply]; split_ifs <;> norm_num)
    have hh0 : 0 ≤ h φ := integral_nonneg fun y ↦ prod_edgeFactor_nonneg F.edgeFinset _ y
    have hh1 : h φ ≤ 1 := by
      have hint : Integrable (fun y : Fin m → I ↦ ∏ e ∈ F.edgeFinset, edgeFactor W y e)
          (Measure.pi fun j ↦ blockCellMeasure α hα (sbmBlockOf a (φ j))) :=
        (integrable_const (1 : ℝ)).mono'
          (measurable_prod_edgeFactor F.edgeFinset fun _ ↦ W).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (prod_edgeFactor_nonneg F.edgeFinset _ y)]
            exact prod_edgeFactor_le_one F.edgeFinset _ y)
      simpa using integral_mono hint (integrable_const (1 : ℝ))
        (fun y ↦ prod_edgeFactor_le_one F.edgeFinset _ y)
    rw [abs_le]; constructor <;> linarith
  have hcard_inj : (Finset.univ.filter fun φ : Fin m → Fin N ↦ Function.Injective φ).card =
      N.descFactorial m := by
    have hdesc : Fintype.card (Fin m ↪ Fin N) = N.descFactorial m := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [← hdesc, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun φ ↦ ⟨φ.1, (Finset.mem_filter.1 φ.2).2⟩
        invFun := fun e ↦ ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.injective⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  have hcard_real : (Sbad.card : ℝ) = (N : ℝ) ^ m - (N.descFactorial m : ℝ) := by
    have hnat : Sbad.card + N.descFactorial m = N ^ m := by
      rw [← hcard_inj, add_comm]
      simpa [Sbad, Fintype.card_fun, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Fin N)))
          (p := fun φ ↦ Function.Injective φ)
    have hcast : (Sbad.card : ℝ) + (N.descFactorial m : ℝ) = (N : ℝ) ^ m := by exact_mod_cast hnat
    linarith
  calc ((N : ℝ) ^ m)⁻¹ * |∑ φ : Fin m → Fin N, (g φ - h φ)|
      = ((N : ℝ) ^ m)⁻¹ * |∑ φ ∈ Sbad, (g φ - h φ)| := by rw [hsum_bad]
    _ ≤ ((N : ℝ) ^ m)⁻¹ * ∑ φ ∈ Sbad, |g φ - h φ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hNpow.le)
    _ ≤ ((N : ℝ) ^ m)⁻¹ * ∑ _φ ∈ Sbad, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ ↦ hterm_le φ) (inv_nonneg.2 hNpow.le)
    _ = 1 - (N.descFactorial m : ℝ) / (N : ℝ) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_real]; field_simp [hNpow.ne']

private lemma tendsto_homDensity_inProbability {k m : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (blockSampleGraphLaw α hα W n).real
        {G | δ ≤ |homDensity F (finiteGraphGraphon G) - homDensity F W|}) atTop (𝓝 0) := by
  classical
  let F₂ : SimpleGraph (Fin (m + m)) := (F ⊕g F).map finSumFinEquiv.toEmbedding
  have hF₂ : ∀ U : Graphon I (volume : Measure I), homDensity F₂ U = (homDensity F U) ^ 2 :=
    fun U ↦ by
      rw [← homDensityOnSpace_mk, homDensityOnSpace_map_embedding, homDensityOnSpace_sum,
        homDensityOnSpace_mk, sq]
  have h1 := tendsto_integral_homDensity_blockSampleGraphLaw α hα W F
  have h2 := tendsto_integral_homDensity_blockSampleGraphLaw α hα W F₂
  have h2' : Tendsto (fun n ↦
      ∫ G, homDensity F₂ (finiteGraphGraphon G) ∂blockSampleGraphLaw α hα W n)
      atTop (𝓝 ((homDensity F W) ^ 2)) := by
    simpa only [hF₂ W] using h2
  have hvar : Tendsto (fun n ↦
      ∫ G, (homDensity F (finiteGraphGraphon G) - homDensity F W) ^ 2
        ∂blockSampleGraphLaw α hα W n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦
        (∫ G, homDensity F₂ (finiteGraphGraphon G) ∂blockSampleGraphLaw α hα W n) -
          2 * homDensity F W *
            (∫ G, homDensity F (finiteGraphGraphon G) ∂blockSampleGraphLaw α hα W n) +
          (homDensity F W) ^ 2) atTop (𝓝 0) := by
      have h0 : (homDensity F W) ^ 2 - 2 * homDensity F W * homDensity F W +
          (homDensity F W) ^ 2 = 0 := by ring
      rw [← h0]
      exact (h2'.sub ((tendsto_const_nhds (x := 2 * homDensity F W)).mul h1)).add
        (tendsto_const_nhds (x := (homDensity F W) ^ 2))
    refine hlim.congr fun n ↦ ?_
    simp_rw [show ∀ G : SimpleGraph (Fin (∑ i : Fin k, n * α i)),
        (homDensity F (finiteGraphGraphon G) - homDensity F W) ^ 2 =
          homDensity F₂ (finiteGraphGraphon G) -
            2 * homDensity F W * homDensity F (finiteGraphGraphon G) +
            (homDensity F W) ^ 2 from fun G ↦ by rw [hF₂]; ring]
    have hi1 : Integrable (fun G : SimpleGraph (Fin (∑ i : Fin k, n * α i)) ↦
        homDensity F₂ (finiteGraphGraphon G)) (blockSampleGraphLaw α hα W n) := Integrable.of_finite
    have hi2 : Integrable (fun G : SimpleGraph (Fin (∑ i : Fin k, n * α i)) ↦
        2 * homDensity F W * homDensity F (finiteGraphGraphon G))
        (blockSampleGraphLaw α hα W n) := Integrable.of_finite
    symm
    rw [integral_add (f := fun G ↦ homDensity F₂ (finiteGraphGraphon G) -
          2 * homDensity F W * homDensity F (finiteGraphGraphon G))
        (g := fun _ ↦ (homDensity F W) ^ 2) (hi1.sub hi2) (integrable_const _),
      integral_sub hi1 hi2, integral_const_mul, integral_const, probReal_univ, one_smul]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hvar.div_const (δ ^ 2))
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  let S : Finset (SimpleGraph (Fin (∑ i : Fin k, n * α i))) :=
    Finset.univ.filter fun G ↦ δ ≤ |homDensity F (finiteGraphGraphon G) - homDensity F W|
  rw [show {G : SimpleGraph (Fin (∑ i : Fin k, n * α i)) |
        δ ≤ |homDensity F (finiteGraphGraphon G) - homDensity F W|} = (S : Set _) by ext; simp [S],
    ← MeasureTheory.sum_measureReal_singleton, Finset.mul_sum,
    integral_fintype (μ := blockSampleGraphLaw α hα W n) Integrable.of_finite]
  refine (Finset.sum_le_sum fun G hG ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
  rw [smul_eq_mul, mul_comm (δ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hle : δ ≤ |homDensity F (finiteGraphGraphon G) - homDensity F W| :=
    (Finset.mem_filter.1 hG).2
  simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (homDensity F
    (finiteGraphGraphon G) - homDensity F W)]) hle

private lemma exists_finset_homDensity_sep (W : Graphon I (volume : Measure I)) {r : ℝ}
    (hr : 0 < r) :
    ∃ (L : ℕ) (m : Fin L → ℕ) (F : ∀ ℓ, SimpleGraph (Fin (m ℓ)))
      (_ : ∀ ℓ, DecidableRel (F ℓ).Adj) (δ : ℝ), 0 < δ ∧
      ∀ U : GraphonSpaceI, r ≤ dist U (SeparationQuotient.mk W) →
        ∃ ℓ : Fin L,
          δ ≤ |homDensityOnSpace (F ℓ) U - homDensityOnSpace (F ℓ) (SeparationQuotient.mk W)| := by
  classical
  let K : Set GraphonSpaceI := {U | r ≤ dist U (SeparationQuotient.mk W)}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hsep : ∀ U : K, ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (δ : ℝ), 0 < δ ∧
      δ < |homDensityOnSpace F U.1 - homDensityOnSpace F (SeparationQuotient.mk W)| := by
    intro ⟨U, hUK⟩
    have hne : U ≠ SeparationQuotient.mk W := fun h ↦ by
      have : r ≤ 0 := by simpa [K, h] using hUK
      linarith
    have hex : ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        homDensityOnSpace F U ≠ homDensityOnSpace F (SeparationQuotient.mk W) := by
      by_contra hall; push Not at hall
      have htend : Tendsto (fun _ : ℕ ↦ U) atTop (𝓝 (SeparationQuotient.mk W)) :=
        (tendsto_graphonSpace_iff_forall_homDensity (fun _ : ℕ ↦ U) (SeparationQuotient.mk W)).2
          fun m F _ ↦ by
            have heq := hall m F
            have : homDensityOnSpace F U = homDensityOnSpace F (SeparationQuotient.mk W) := by
              convert heq
            rw [this]; exact tendsto_const_nhds
      exact hne (tendsto_nhds_unique tendsto_const_nhds htend)
    obtain ⟨m, F, hFne⟩ := hex
    have hpos : 0 < |homDensityOnSpace F U - homDensityOnSpace F (SeparationQuotient.mk W)| :=
      abs_pos.2 (sub_ne_zero.2 hFne)
    exact ⟨m, F, |homDensityOnSpace F U - homDensityOnSpace F (SeparationQuotient.mk W)| / 2,
      half_pos hpos, half_lt_self hpos⟩
  choose mF GF δF hδF_pos hδF_lt using hsep
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun U : K ↦ {V | δF U < |homDensityOnSpace (GF U) V -
      homDensityOnSpace (GF U) (SeparationQuotient.mk W)|})
    (fun U ↦ isOpen_lt continuous_const
      (((continuous_homDensityOnSpace (GF U)).sub continuous_const).abs))
    (fun U hU ↦ Set.mem_iUnion.2 ⟨⟨U, hU⟩, hδF_lt ⟨U, hU⟩⟩)
  by_cases hs_ne : s.Nonempty
  · let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ⟨s.card, fun ℓ ↦ mF (e ℓ).1, fun ℓ ↦ GF (e ℓ).1, fun _ ↦ inferInstance,
      s.inf' hs_ne δF, (Finset.lt_inf'_iff hs_ne).2 fun U _ ↦ hδF_pos U, fun U hUK ↦ ?_⟩
    obtain ⟨U₀, hU₀s, hmem⟩ := Set.mem_iUnion₂.1 (hs hUK)
    refine ⟨e.symm ⟨U₀, hU₀s⟩, ?_⟩
    have htr : ∀ x : s, x = ⟨U₀, hU₀s⟩ → s.inf' hs_ne δF ≤
        |homDensityOnSpace (GF x.1) U - homDensityOnSpace (GF x.1) (SeparationQuotient.mk W)| := by
      rintro _ rfl; exact (Finset.inf'_le δF hU₀s).trans hmem.le
    exact htr _ (e.apply_symm_apply _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
    exact ⟨0, Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, 1, zero_lt_one,
      fun U hUK ↦ by have hmem := hs hUK; simp [hs_ne] at hmem⟩

/-- **Cut-distance concentration in probability**: under `blockSampleGraphLaw α hα W n`, the step
graphon `finiteGraphGraphon G` converges in probability to `W` in the cut metric as `n → ∞`. -/
theorem tendsto_blockSampleGraphLaw_cutDist_inProbability {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (W : Graphon I (volume : Measure I)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (blockSampleGraphLaw α hα W n).real
        {G | r ≤ cutDist (finiteGraphGraphon G) W}) atTop (𝓝 0) := by
  obtain ⟨L, m, F, hdec, δ, hδ, hsep⟩ := exists_finset_homDensity_sep W hr
  have hsum_tend : Tendsto (fun n ↦ ∑ ℓ : Fin L, (blockSampleGraphLaw α hα W n).real
      {G | δ ≤ |homDensity (F ℓ) (finiteGraphGraphon G) - homDensity (F ℓ) W|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun ℓ _ ↦
      @tendsto_homDensity_inProbability _ _ α hα W (F ℓ) (hdec ℓ) δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  have hsub : {G : SimpleGraph (Fin (∑ i : Fin k, n * α i)) |
        r ≤ cutDist (finiteGraphGraphon G) W} ⊆
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin L)),
        {G | δ ≤ |homDensity (F ℓ) (finiteGraphGraphon G) - homDensity (F ℓ) W|} := by
    intro G hG
    obtain ⟨ℓ, hℓ⟩ := hsep (SeparationQuotient.mk (finiteGraphGraphon G))
      (by simpa [dist_graphonSpace_mk_mk] using hG)
    refine Set.mem_biUnion (Finset.mem_univ ℓ) ?_
    simpa only [Set.mem_ofPred_eq, homDensityOnSpace_mk] using hℓ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)

end Concentration

/-! ### 4. KL divergence upper bound against the stochastic block model -/

section KLUpperBound

private lemma mul_log_div_mul_of_zero_imp {a b c d : ℝ} (hac : c = 0 → a = 0)
    (hbd : d = 0 → b = 0) :
    (a * b) * Real.log ((a * b) / (c * d)) =
      b * (a * Real.log (a / c)) + a * (b * Real.log (b / d)) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [mul_div_mul_comm, Real.log_mul (div_ne_zero ha fun h ↦ ha (hac h))
    (div_ne_zero hb fun h ↦ hb (hbd h))]; ring

private lemma sum_powerset_kl_bernoulli_varying {α : Type*} [DecidableEq α] (A : Finset α)
    {q w : α → ℝ} (h0 : ∀ e ∈ A, q e = 0 → w e = 0) (h1 : ∀ e ∈ A, q e = 1 → w e = 1) :
    ∑ S ∈ A.powerset, (((∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)) *
        Real.log (((∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)) /
          ((∏ e ∈ S, q e) * ∏ e ∈ A \ S, (1 - q e)))) =
      ∑ e ∈ A, (w e * Real.log (w e / q e) + (1 - w e) * Real.log ((1 - w e) / (1 - q e))) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have h0A : ∀ e ∈ A, q e = 0 → w e = 0 := fun e he ↦ h0 e (Finset.mem_insert_of_mem he)
    have h1A : ∀ e ∈ A, q e = 1 → w e = 1 := fun e he ↦ h1 e (Finset.mem_insert_of_mem he)
    have h0a : q a = 0 → w a = 0 := h0 a (Finset.mem_insert_self a A)
    have h1a : 1 - q a = 0 → 1 - w a = 0 := fun h ↦ by
      rw [sub_eq_zero] at h ⊢; exact (h1 a (Finset.mem_insert_self a A) h.symm).symm
    let qS (S : Finset α) : ℝ := (∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)
    let pS (S : Finset α) : ℝ := (∏ e ∈ S, q e) * ∏ e ∈ A \ S, (1 - q e)
    have hpqS : ∀ S ∈ A.powerset, pS S = 0 → qS S = 0 := fun S hS hp ↦ by
      rcases mul_eq_zero.1 hp with hL | hR
      · obtain ⟨e, heS, hqe⟩ := Finset.prod_eq_zero_iff.1 hL
        exact mul_eq_zero_of_left
          (Finset.prod_eq_zero heS (h0A e (Finset.mem_powerset.1 hS heS) hqe)) _
      · obtain ⟨e, heAS, hqe⟩ := Finset.prod_eq_zero_iff.1 hR
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero heAS
          (by rw [h1A e (Finset.mem_sdiff.1 heAS).1 (by linarith), sub_self]))
    rw [Finset.sum_powerset_insert ha]
    have hnot_in : ∀ S ∈ A.powerset,
        ((∏ e ∈ S, w e) * ∏ e ∈ insert a A \ S, (1 - w e)) *
          Real.log (((∏ e ∈ S, w e) * ∏ e ∈ insert a A \ S, (1 - w e)) /
            ((∏ e ∈ S, q e) * ∏ e ∈ insert a A \ S, (1 - q e))) =
        qS S * ((1 - w a) * Real.log ((1 - w a) / (1 - q a))) +
          (1 - w a) * (qS S * Real.log (qS S / pS S)) := fun S hS ↦ by
      have haS : a ∉ S := fun hm ↦ ha (Finset.mem_powerset.1 hS hm)
      have haAS : a ∉ A \ S := fun hm ↦ ha (Finset.mem_sdiff.1 hm).1
      rw [Finset.insert_sdiff_of_notMem A haS, Finset.prod_insert haAS, Finset.prod_insert haAS,
        show (∏ e ∈ S, w e) * ((1 - w a) * ∏ e ∈ A \ S, (1 - w e)) = (1 - w a) * qS S by
          simp only [qS]; ring,
        show (∏ e ∈ S, q e) * ((1 - q a) * ∏ e ∈ A \ S, (1 - q e)) = (1 - q a) * pS S by
          simp only [pS]; ring]
      exact mul_log_div_mul_of_zero_imp h1a (hpqS S hS)
    have hin : ∀ S ∈ A.powerset,
        ((∏ e ∈ insert a S, w e) * ∏ e ∈ insert a A \ insert a S, (1 - w e)) *
          Real.log (((∏ e ∈ insert a S, w e) * ∏ e ∈ insert a A \ insert a S, (1 - w e)) /
            ((∏ e ∈ insert a S, q e) * ∏ e ∈ insert a A \ insert a S, (1 - q e))) =
        qS S * (w a * Real.log (w a / q a)) + w a * (qS S * Real.log (qS S / pS S)) := fun S hS ↦ by
      have haS : a ∉ S := fun hm ↦ ha (Finset.mem_powerset.1 hS hm)
      have hsdiff : insert a A \ insert a S = A \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        have : x ∈ A → x ≠ a := fun hx h ↦ ha (h ▸ hx); tauto
      rw [hsdiff, Finset.prod_insert haS, Finset.prod_insert haS,
        show (w a * ∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e) = w a * qS S by simp only [qS]; ring,
        show (q a * ∏ e ∈ S, q e) * ∏ e ∈ A \ S, (1 - q e) = q a * pS S by simp only [pS]; ring]
      exact mul_log_div_mul_of_zero_imp h0a (hpqS S hS)
    have hsum1 : ∑ S ∈ A.powerset, qS S = 1 := by
      simpa [qS] using (Finset.prod_add (fun e ↦ w e) (fun e ↦ 1 - w e) A).symm
    rw [Finset.sum_congr rfl hnot_in, Finset.sum_congr rfl hin, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum1, one_mul, one_mul, ih h0A h1A, Finset.sum_insert ha]; ring

private lemma bernoulliKL_eq_ofReal_log_ratio {q r : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h0 : q = 0 → r = 0) (h1 : q = 1 → r = 1) :
    bernoulliKL q r =
      ENNReal.ofReal (r * Real.log (r / q) + (1 - r) * Real.log ((1 - r) / (1 - q))) ∧
      0 ≤ r * Real.log (r / q) + (1 - r) * Real.log ((1 - r) / (1 - q)) := by
  rcases hq.1.eq_or_lt with rfl | hq0; · obtain rfl := h0 rfl; simp
  rcases hq.2.eq_or_lt with rfl | hq1; · obtain rfl := h1 rfl; simp
  have hqIoo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have heq : 2 * bernoulliRate q r =
      r * Real.log (r / q) + (1 - r) * Real.log ((1 - r) / (1 - q)) := by
    rw [bernoulliRate_apply_of_mem_Icc hqIoo hr]; ring
  rw [← heq, bernoulliKL_of_mem_Ioo hqIoo]
  exact ⟨rfl, mul_nonneg two_pos.le (bernoulliRate_nonneg hqIoo hr)⟩

private lemma klDiv_eq_ofReal_sum_filter_ne_zero {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q P : Measure α) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hac : Q ≪ P) :
    InformationTheory.klDiv Q P =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x : α ↦ P {x} ≠ 0),
        Q.real {x} * Real.log (Q.real {x} / P.real {x})) := by
  classical
  rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite, probReal_univ,
    probReal_univ, add_sub_cancel_right, integral_fintype (μ := Q) Integrable.of_finite]
  congr 1
  rw [← Finset.sum_subset (Finset.filter_subset (fun x : α ↦ P {x} ≠ 0) Finset.univ)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [smul_eq_mul, MeasureTheory.llr]
    rw [Measure.rnDeriv_eq_measure_singleton_div (Finset.mem_filter.1 hx).2 (measure_ne_top P _),
      ENNReal.toReal_div]; rfl
  · intro x _ hnot
    have hP0 : P {x} = 0 := by simpa using hnot
    simp [Measure.real, hac hP0]

private lemma block_ne_zero_of_mem {k n : ℕ} {α : Fin k → ℕ}
    (u : Fin (∑ i : Fin k, n * α i)) : α (sbmBlockOf (fun i ↦ n * α i) u) ≠ 0 := by
  intro h0; rcases hu : finSigmaFinEquiv.symm u with ⟨i, t⟩
  have hi : sbmBlockOf (fun j ↦ n * α j) u = i := by simp only [sbmBlockOf_def, hu]
  rw [hi] at h0; exact Nat.not_lt_zero t.1 (by simpa [h0] using t.isLt)

private lemma lintegral_edgeFactor_bernoulliKL_block {k n : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0)
    {p : Fin k → Fin k → I} (hp : ∀ i j, p i j = p j i) (V : Graphon I (volume : Measure I))
    {u v : Fin (∑ i : Fin k, n * α i)} (huv : u ≠ v) :
    ∫⁻ x, bernoulliKL (edgeWeight (sbmWeightedGraph (fun i ↦ n * α i) p) s(u, v))
        (edgeFactor V x s(u, v)) ∂blockSamplePointLaw α hα n =
      (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
          (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts
            (sbmBlockOf (fun i ↦ n * α i) u)))⁻¹ *
        (volume ((intervalPartition (fun j ↦ (α j : ℝ≥0))
          (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts
            (sbmBlockOf (fun i ↦ n * α i) v)))⁻¹ *
        ∫⁻ z in (intervalPartition (fun j ↦ (α j : ℝ≥0))
            (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts
              (sbmBlockOf (fun i ↦ n * α i) u) ×ˢ
          (intervalPartition (fun j ↦ (α j : ℝ≥0))
            (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts
              (sbmBlockOf (fun i ↦ n * α i) v),
          bernoulliKL (p (sbmBlockOf (fun i ↦ n * α i) u) (sbmBlockOf (fun i ↦ n * α i) v) : ℝ)
            (V z.1 z.2) ∂(volume.prod volume) := by
  let a : Fin k → ℕ := fun i ↦ n * α i
  have hmp := TauCeti.measurePreserving_eval_pair
    (fun w ↦ blockCellMeasure α hα (sbmBlockOf a w)) huv
  have hmeas : Measurable fun z : I × I ↦
      bernoulliKL (p (sbmBlockOf a u) (sbmBlockOf a v) : ℝ) (V z.1 z.2) :=
    (measurable_bernoulliKL _).comp V.measurable
  simp_rw [edgeWeight_mk, sbmWeightedGraph_weight_of_ne_symm (fun i ↦ n * α i) hp huv,
    edgeFactor_mk]
  rw [blockSamplePointLaw_def]
  change ∫⁻ x, (fun z : I × I ↦ bernoulliKL (p (sbmBlockOf a u) (sbmBlockOf a v) : ℝ)
      (V z.1 z.2)) (x u, x v) ∂(Measure.pi fun w ↦ blockCellMeasure α hα (sbmBlockOf a w)) = _
  rw [hmp.lintegral_comp hmeas, lintegral_prod _ hmeas.aemeasurable,
    blockCellMeasure_of_ne_zero hα (block_ne_zero_of_mem u),
    blockCellMeasure_of_ne_zero hα (block_ne_zero_of_mem v), lintegral_smul_measure, smul_eq_mul]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul _ hmeas.lintegral_prod_right', ← mul_assoc,
    ← lintegral_prod _ hmeas.aemeasurable, ← Measure.prod_restrict]

private lemma two_mul_sum_edgeFinset_top {N : ℕ} (f : Sym2 (Fin N) → ℝ≥0∞) :
    (2 : ℝ≥0∞) * ∑ e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset, f e =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), f s(p.1, p.2) := by
  classical
  let Slt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)
  have hlt : ∑ e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset, f e = ∑ p ∈ Slt, f s(p.1, p.2) := by
    symm; refine Finset.sum_nbij (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp; simp [(Finset.mem_filter.1 hp).2.ne]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.1 hp₁).2; have h2 := (Finset.mem_filter.1 hp₂).2
      rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact absurd ((h1.trans_eq hb).trans (h2.trans_eq ha.symm)) (lt_irrefl _)
    · intro e he
      induction e using Sym2.ind with | _ u v =>
        rcases lt_or_gt_of_ne (by simpa [SimpleGraph.mem_edgeFinset] using he : u ≠ v) with h | h
        · exact ⟨(u, v), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩
        · exact ⟨(v, u), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
            Sym2.eq_swap⟩
  have hgt : ∑ p ∈ Slt, f s(p.1, p.2) = ∑ p ∈ Sgt, f s(p.1, p.2) :=
    Finset.sum_nbij Prod.swap (fun p hp ↦ by simpa [Sgt] using (Finset.mem_filter.1 hp).2)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hp).2⟩), Prod.swap_swap p⟩)
      (fun p _ ↦ by simpa using congrArg f Sym2.eq_swap)
  have hunion : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) = Slt ∪ Sgt := by
    ext p; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  rw [two_mul, hunion, Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2 ↦
    not_lt_of_gt (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2), hlt, ← hgt]

private lemma jensen_sampleIntegrand_log_le {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (V : Graphon I (volume : Measure I)) (n : ℕ) (G : SimpleGraph (Fin (∑ i : Fin k, n * α i)))
    {cG : ℝ} (hcG : 0 < cG) :
    (blockSampleGraphLaw α hα V n).real {G} *
        Real.log ((blockSampleGraphLaw α hα V n).real {G} / cG) ≤
      ∫ x, sampleIntegrand V G x * Real.log (sampleIntegrand V G x / cG)
        ∂blockSamplePointLaw α hα n ∧
      Integrable (fun x ↦ sampleIntegrand V G x * Real.log (sampleIntegrand V G x / cG))
        (blockSamplePointLaw α hα n) := by
  let ν := blockSamplePointLaw α hα n
  let φ : ℝ → ℝ := fun t ↦ t * Real.log t - t * Real.log cG
  have hφ_eq : ∀ {t : ℝ}, 0 ≤ t → t * Real.log (t / cG) = φ t := fun {t} ht ↦ by
    rcases ht.eq_or_lt with rfl | ht'
    · simp [φ]
    · simp only [φ, Real.log_div ht'.ne' hcG.ne']; ring
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_cvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hm := Real.strictConvexOn_mul_log.convexOn.2 hx.1 hy.1 hu hv huv
    simp only [φ, smul_eq_mul] at hm ⊢; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
  have hφ_int : Integrable (φ ∘ sampleIntegrand V G) ν :=
    (integrable_const M).mono'
      (hφ_cont.measurable.comp (measurable_sampleIntegrand V G)).aestronglyMeasurable
      (ae_of_all _ fun x ↦
        hM (sampleIntegrand V G x) ⟨sampleIntegrand_nonneg V G x, sampleIntegrand_le_one V G x⟩)
  have hfun_eq : (fun x ↦ sampleIntegrand V G x * Real.log (sampleIntegrand V G x / cG)) =
      φ ∘ sampleIntegrand V G := funext fun x ↦ hφ_eq (sampleIntegrand_nonneg V G x)
  refine ⟨?_, hfun_eq ▸ hφ_int⟩
  rw [blockSampleGraphLaw_real_singleton, hφ_eq (integral_nonneg (sampleIntegrand_nonneg V G)),
    hfun_eq]
  exact hφ_cvx.map_integral_le hφ_cont.continuousOn isClosed_Icc
    (ae_of_all _ fun x ↦ ⟨sampleIntegrand_nonneg V G x, sampleIntegrand_le_one V G x⟩)
    (integrable_sampleIntegrand_block α hα V n G) hφ_int

private lemma sum_sbm_block_weights_eq {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0) (n : ℕ)
    (Iblk : Fin k → Fin k → ℝ≥0∞)
    (hI0 : ∀ i j : Fin k, α i = 0 ∨ α j = 0 → Iblk i j = 0) :
    (∑ u : Fin (∑ i : Fin k, n * α i), ∑ v : Fin (∑ i : Fin k, n * α i),
        (volume ((intervalPartition (fun l ↦ (α l : ℝ≥0))
            (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts
              (sbmBlockOf (fun i ↦ n * α i) u)))⁻¹ *
          (volume ((intervalPartition (fun l ↦ (α l : ℝ≥0))
            (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts
              (sbmBlockOf (fun i ↦ n * α i) v)))⁻¹ *
          Iblk (sbmBlockOf (fun i ↦ n * α i) u) (sbmBlockOf (fun i ↦ n * α i) v)) =
      ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) ^ 2 * ∑ i : Fin k, ∑ j : Fin k, Iblk i j := by
  let a : Fin k → ℕ := fun i ↦ n * α i
  let P_part := intervalPartition (fun l ↦ (α l : ℝ≥0))
    (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))
  let cN : ℝ≥0∞ := ((n * ∑ l : Fin k, α l : ℕ) : ℝ≥0∞)
  have hinner : ∀ u : Fin (∑ i : Fin k, a i),
      (∑ v : Fin (∑ i : Fin k, a i), (volume (P_part.parts (sbmBlockOf a u)))⁻¹ *
          (volume (P_part.parts (sbmBlockOf a v)))⁻¹ * Iblk (sbmBlockOf a u) (sbmBlockOf a v)) =
        (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * cN * ∑ j : Fin k, Iblk (sbmBlockOf a u) j := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (g := sbmBlockOf a) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ j : Fin k,
        (∑ v ∈ Finset.univ.filter (fun v ↦ sbmBlockOf a v = j),
            (volume (P_part.parts (sbmBlockOf a u)))⁻¹ *
              (volume (P_part.parts (sbmBlockOf a v)))⁻¹ *
              Iblk (sbmBlockOf a u) (sbmBlockOf a v)) =
          (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * (cN * Iblk (sbmBlockOf a u) j) := fun j ↦ by
      have hcongr : (∑ v ∈ Finset.univ.filter (fun v ↦ sbmBlockOf a v = j),
            (volume (P_part.parts (sbmBlockOf a u)))⁻¹ *
              (volume (P_part.parts (sbmBlockOf a v)))⁻¹ *
              Iblk (sbmBlockOf a u) (sbmBlockOf a v)) =
          ∑ _v ∈ Finset.univ.filter (fun v ↦ sbmBlockOf a v = j),
            (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * (volume (P_part.parts j))⁻¹ *
              Iblk (sbmBlockOf a u) j :=
        Finset.sum_congr rfl fun v hv ↦ by simp only [(Finset.mem_filter.1 hv).2]
      rw [hcongr, Finset.sum_const, sbmBlockOf_preimage_card a j, nsmul_eq_mul]
      by_cases hj : α j = 0
      · simp [a, hj, hI0 _ j (Or.inr hj)]
      · calc (a j : ℝ≥0∞) * ((volume (P_part.parts (sbmBlockOf a u)))⁻¹ *
              (volume (P_part.parts j))⁻¹ * Iblk (sbmBlockOf a u) j)
            = (volume (P_part.parts (sbmBlockOf a u)))⁻¹ *
                (((a j : ℝ≥0∞) * (volume (P_part.parts j))⁻¹) * Iblk (sbmBlockOf a u) j) := by ring
          _ = (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * (cN * Iblk (sbmBlockOf a u) j) := by
              rw [mul_inv_volume_intervalPartition hα n hj]
    simp_rw [hfib, ← Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
  rw [← Finset.sum_fiberwise_of_maps_to (g := sbmBlockOf a) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_u : ∀ i : Fin k,
      (∑ u ∈ Finset.univ.filter (fun u ↦ sbmBlockOf a u = i),
          (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * cN * ∑ j : Fin k, Iblk (sbmBlockOf a u) j) =
        cN ^ 2 * ∑ j : Fin k, Iblk i j := fun i ↦ by
    have hcongr : (∑ u ∈ Finset.univ.filter (fun u ↦ sbmBlockOf a u = i),
          (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * cN * ∑ j : Fin k, Iblk (sbmBlockOf a u) j) =
        ∑ _u ∈ Finset.univ.filter (fun u ↦ sbmBlockOf a u = i),
          (volume (P_part.parts i))⁻¹ * cN * ∑ j : Fin k, Iblk i j :=
      Finset.sum_congr rfl fun u hu ↦ by simp only [(Finset.mem_filter.1 hu).2]
    rw [hcongr, Finset.sum_const, sbmBlockOf_preimage_card a i, nsmul_eq_mul]
    by_cases hi : α i = 0
    · have hI0i : ∀ j : Fin k, Iblk i j = 0 := fun j ↦ hI0 i j (Or.inl hi)
      simp [a, hi, hI0i]
    · calc (a i : ℝ≥0∞) * ((volume (P_part.parts i))⁻¹ * cN * ∑ j : Fin k, Iblk i j)
          = ((a i : ℝ≥0∞) * (volume (P_part.parts i))⁻¹) * cN * ∑ j : Fin k, Iblk i j := by ring
        _ = cN ^ 2 * ∑ j : Fin k, Iblk i j := by
            rw [mul_inv_volume_intervalPartition hα n hi, sq]
  simp_rw [hfib_u, ← Finset.mul_sum]; rfl

private lemma klDiv_blockSampleGraphLaw_sbmGraphLaw_le_of_fin {k : ℕ} (α : Fin k → ℕ)
    (hα : α ≠ 0) {p : Fin k → Fin k → I} (hp : ∀ i j, p i j = p j i)
    (V : Graphon I (volume : Measure I)) (n : ℕ)
    (hfin : ∀ i j : Fin k,
      ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
        (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
        bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) < ∞) :
    InformationTheory.klDiv (blockSampleGraphLaw α hα V n) (sbmGraphLaw (fun i ↦ n * α i) p) ≤
      ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) ^ 2 *
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
            (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)) := by
  classical
  let a : Fin k → ℕ := fun i ↦ n * α i
  let N : ℕ := ∑ i : Fin k, a i
  let αNN : Fin k → ℝ≥0 := fun l ↦ (α l : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l))
  let P_part := intervalPartition αNN hαNN
  let ν := blockSamplePointLaw α hα n
  let Q := blockSampleGraphLaw α hα V n
  let P := sbmGraphLaw a p
  let Etop : Finset (Sym2 (Fin N)) := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let q (e : Sym2 (Fin N)) : ℝ := edgeWeight (sbmWeightedGraph a p) e
  let c (G : SimpleGraph (Fin N)) : ℝ := roundingWeight (sbmWeightedGraph a p) G
  have hedge_lt_top : ∀ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν < ∞ := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by simpa [Etop, SimpleGraph.mem_edgeFinset] using he
      rw [lintegral_edgeFactor_bernoulliKL_block hα hp V huv]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.2 (volume_intervalPartition_pos hα (block_ne_zero_of_mem u)))
        (ENNReal.inv_lt_top.2 (volume_intervalPartition_pos hα (block_ne_zero_of_mem v))))
        (hfin _ _)
  have hae_good : ∀ᵐ x ∂ν, ∀ e ∈ Etop,
      (q e = 0 → edgeFactor V x e = 0) ∧ (q e = 1 → edgeFactor V x e = 1) := by
    have hall : ∀ e : {e // e ∈ Etop}, ∀ᵐ x ∂ν,
        (q e.1 = 0 → edgeFactor V x e.1 = 0) ∧ (q e.1 = 1 → edgeFactor V x e.1 = 1) := by
      rintro ⟨e, he⟩
      filter_upwards [ae_lt_top ((measurable_bernoulliKL _).comp (measurable_edgeFactor V e))
        (hedge_lt_top e he).ne] with x hx
      refine ⟨fun hq0 ↦ by_contra fun hne ↦ hx.ne ?_,
        fun hq1 ↦ by_contra fun hne ↦ hx.ne ?_⟩
      · simp only [Function.comp_apply, hq0, bernoulliKL_of_zero_left hne]
      · simp only [Function.comp_apply, hq1, bernoulliKL_of_one_left hne]
    exact (ae_all_iff.2 hall).mono fun x hx e he ↦ hx ⟨e, he⟩
  have hzero_at : ∀ {x : Fin N → I},
      (∀ e ∈ Etop, (q e = 0 → edgeFactor V x e = 0) ∧ (q e = 1 → edgeFactor V x e = 1)) →
      ∀ G : SimpleGraph (Fin N), c G = 0 → sampleIntegrand V G x = 0 := by
    intro x hx G hc0
    dsimp only [c] at hc0; rw [roundingWeight_def] at hc0; rw [sampleIntegrand_def]
    rcases mul_eq_zero.1 hc0 with hL | hR
    · obtain ⟨e, heG, hqe⟩ := Finset.prod_eq_zero_iff.1 hL
      exact mul_eq_zero_of_left
        (Finset.prod_eq_zero heG ((hx e (SimpleGraph.edgeFinset_mono le_top heG)).1 hqe)) _
    · obtain ⟨e, heS, hqe⟩ := Finset.prod_eq_zero_iff.1 hR
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero heS
        (by rw [(hx e (Finset.mem_sdiff.1 heS).1).2 (by linarith), sub_self]))
  have hP_zero_iff : ∀ G : SimpleGraph (Fin N), P {G} = 0 ↔ c G = 0 := fun G ↦ by
    dsimp only [P, c]; rw [sbmGraphLaw_singleton, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ le_antisymm h (roundingWeight_nonneg _ _), fun h ↦ h.le⟩
  have hac : Q ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← s.toFinite.coe_toFinset, ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_eq_zero fun G hG ↦ ?_
    have hc0 : c G = 0 := (hP_zero_iff G).1 (measure_mono_null
      (Set.singleton_subset_iff.2 (s.toFinite.mem_toFinset.1 hG)) hs)
    rw [show Q {G} = blockSampleGraphLaw α hα V n {G} from rfl, blockSampleGraphLaw_singleton,
      lintegral_congr_ae (g := fun _ ↦ 0) (hae_good.mono fun x hx ↦ by simp [hzero_at hx G hc0]),
      lintegral_zero]
  let Supp : Finset (SimpleGraph (Fin N)) := Finset.univ.filter fun G ↦ P {G} ≠ 0
  have hc_pos : ∀ G ∈ Supp, 0 < c G := fun G hG ↦
    lt_of_le_of_ne (roundingWeight_nonneg _ _)
      (Ne.symm fun h0 ↦ (Finset.mem_filter.1 hG).2 ((hP_zero_iff G).2 h0))
  have hP_real : ∀ G : SimpleGraph (Fin N), P.real {G} = c G := fun G ↦ by
    rw [Measure.real, show P {G} = sbmGraphLaw a p {G} from rfl, sbmGraphLaw_singleton,
      ENNReal.toReal_ofReal (roundingWeight_nonneg _ _)]
  let Fsum (x : Fin N → I) : ℝ :=
    ∑ G ∈ Supp, sampleIntegrand V G x * Real.log (sampleIntegrand V G x / c G)
  have hterm_int : ∀ G ∈ Supp, Integrable
      (fun x : Fin N → I ↦ sampleIntegrand V G x * Real.log (sampleIntegrand V G x / c G)) ν :=
    fun G hG ↦ (jensen_sampleIntegrand_log_le α hα V n G (hc_pos G hG)).2
  have hFsum_ae : ∀ᵐ x ∂ν, 0 ≤ Fsum x ∧
      ENNReal.ofReal (Fsum x) = ∑ e ∈ Etop, bernoulliKL (q e) (edgeFactor V x e) := by
    filter_upwards [hae_good] with x hx
    have hsupp_eq : Fsum x = ∑ G : SimpleGraph (Fin N),
        sampleIntegrand V G x * Real.log (sampleIntegrand V G x / c G) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot ↦ by
        simp [hzero_at hx G ((hP_zero_iff G).1 (by simpa [Supp] using hnot))]
    have hbij : (∑ G : SimpleGraph (Fin N),
          sampleIntegrand V G x * Real.log (sampleIntegrand V G x / c G)) =
        ∑ S ∈ Etop.powerset, (((∏ e ∈ S, edgeFactor V x e) *
            ∏ e ∈ Etop \ S, (1 - edgeFactor V x e)) *
          Real.log (((∏ e ∈ S, edgeFactor V x e) * ∏ e ∈ Etop \ S, (1 - edgeFactor V x e)) /
            ((∏ e ∈ S, q e) * ∏ e ∈ Etop \ S, (1 - q e)))) := by
      have hset : ∀ S ∈ Etop.powerset,
          (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin N)))).edgeSet = ↑S := fun S hS ↦
        SimpleGraph.edgeSet_fromEdgeSet_of_subset fun e he ↦
          SimpleGraph.mem_edgeFinset.1 (Finset.mem_powerset.1 hS (Finset.mem_coe.1 he))
      refine Finset.sum_nbij' (fun G ↦ G.edgeFinset)
        (fun S ↦ SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin N))))
        (fun G _ ↦ Finset.mem_powerset.2 (SimpleGraph.edgeFinset_mono le_top))
        (fun _ _ ↦ Finset.mem_univ _) (fun G _ ↦ by simp)
        (fun S hS ↦ by ext e; simp [SimpleGraph.mem_edgeFinset, hset S hS])
        fun G _ ↦ by rw [sampleIntegrand_def, show c G = (∏ e ∈ G.edgeFinset, q e) *
          ∏ e ∈ Etop \ G.edgeFinset, (1 - q e) from roundingWeight_def _ _]
    have hF_eq : Fsum x = ∑ e ∈ Etop,
        (edgeFactor V x e * Real.log (edgeFactor V x e / q e) +
          (1 - edgeFactor V x e) * Real.log ((1 - edgeFactor V x e) / (1 - q e))) := by
      rw [hsupp_eq, hbij]
      exact sum_powerset_kl_bernoulli_varying Etop (fun e he ↦ (hx e he).1) (fun e he ↦ (hx e he).2)
    have hterm : ∀ e ∈ Etop,
        bernoulliKL (q e) (edgeFactor V x e) =
          ENNReal.ofReal (edgeFactor V x e * Real.log (edgeFactor V x e / q e) +
            (1 - edgeFactor V x e) * Real.log ((1 - edgeFactor V x e) / (1 - q e))) ∧
        0 ≤ edgeFactor V x e * Real.log (edgeFactor V x e / q e) +
          (1 - edgeFactor V x e) * Real.log ((1 - edgeFactor V x e) / (1 - q e)) := fun e he ↦
      bernoulliKL_eq_ofReal_log_ratio ⟨edgeWeight_nonneg _ _, edgeWeight_le_one _ _⟩
        ⟨edgeFactor_nonneg V x e, edgeFactor_le_one V x e⟩ (hx e he).1 (hx e he).2
    refine ⟨hF_eq ▸ Finset.sum_nonneg fun e he ↦ (hterm e he).2, ?_⟩
    rw [hF_eq, ENNReal.ofReal_sum_of_nonneg fun e he ↦ (hterm e he).2]
    exact Finset.sum_congr rfl fun e he ↦ (hterm e he).1.symm
  have hkl_le_edges : InformationTheory.klDiv Q P ≤
      ∑ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν := by
    rw [klDiv_eq_ofReal_sum_filter_ne_zero Q P hac]
    calc ENNReal.ofReal (∑ G ∈ Supp, Q.real {G} * Real.log (Q.real {G} / P.real {G}))
        ≤ ENNReal.ofReal (∫ x, Fsum x ∂ν) := ENNReal.ofReal_le_ofReal <|
          (Finset.sum_le_sum fun G hG ↦ hP_real G ▸
            (jensen_sampleIntegrand_log_le α hα V n G (hc_pos G hG)).1).trans_eq
            (integral_finsetSum Supp hterm_int).symm
      _ = ∫⁻ x, ENNReal.ofReal (Fsum x) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum Supp hterm_int)
            (hFsum_ae.mono fun _ h ↦ h.1)
      _ = ∫⁻ x, (∑ e ∈ Etop, bernoulliKL (q e) (edgeFactor V x e)) ∂ν :=
          lintegral_congr_ae (hFsum_ae.mono fun _ h ↦ h.2)
      _ = ∑ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν :=
          lintegral_finsetSum Etop fun e _ ↦
            (measurable_bernoulliKL _).comp (measurable_edgeFactor V e)
  let Iblk (i j : Fin k) : ℝ≥0∞ :=
    ∫⁻ z in P_part.parts i ×ˢ P_part.parts j, bernoulliKL (p i j : ℝ) (V z.1 z.2)
      ∂(volume.prod volume)
  let w (u v : Fin N) : ℝ≥0∞ :=
    (volume (P_part.parts (sbmBlockOf a u)))⁻¹ * (volume (P_part.parts (sbmBlockOf a v)))⁻¹ *
      Iblk (sbmBlockOf a u) (sbmBlockOf a v)
  have h2sum : (2 : ℝ≥0∞) * ∑ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν ≤
      ∑ u : Fin N, ∑ v : Fin N, w u v := by
    have hprod : ∑ u : Fin N, ∑ v : Fin N, w u v = ∑ r : Fin N × Fin N, w r.1 r.2 :=
      (Fintype.sum_prod_type (fun r : Fin N × Fin N ↦ w r.1 r.2)).symm
    rw [two_mul_sum_edgeFinset_top, hprod]
    exact (Finset.sum_congr rfl fun r hr ↦
      lintegral_edgeFactor_bernoulliKL_block hα hp V (Finset.mem_filter.1 hr).2).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le)
  have hI0 : ∀ i j : Fin k, α i = 0 ∨ α j = 0 → Iblk i j = 0 := by
    rintro i j (hi | hj)
    · have hemp : P_part.parts i = ∅ :=
        intervalPartition_parts_eq_empty_of_zero hαNN (show αNN i = 0 by simp [αNN, hi])
      simp [Iblk, hemp]
    · have hemp : P_part.parts j = ∅ :=
        intervalPartition_parts_eq_empty_of_zero hαNN (show αNN j = 0 by simp [αNN, hj])
      simp [Iblk, hemp]
  have hhalf_two : (1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  calc InformationTheory.klDiv Q P
      ≤ ∑ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν := hkl_le_edges
    _ = (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) *
          ∑ e ∈ Etop, ∫⁻ x, bernoulliKL (q e) (edgeFactor V x e) ∂ν) := by
        rw [← mul_assoc, hhalf_two, one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * ∑ u : Fin N, ∑ v : Fin N, w u v := mul_le_mul_right h2sum _
    _ = ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) ^ 2 *
          ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k, Iblk i j) := by
        rw [sum_sbm_block_weights_eq α hα n Iblk hI0]; ring

private lemma blockKL_sum_eq_top_of_not_forall {k : ℕ} (f : Fin k → Fin k → ℝ≥0∞)
    (h : ¬ ∀ i j : Fin k, f i j < ∞) : (∑ i : Fin k, ∑ j : Fin k, f i j) = ∞ := by
  push Not at h; obtain ⟨i₀, j₀, htop⟩ := h
  have h1 : f i₀ j₀ ≤ ∑ j : Fin k, f i₀ j :=
    Finset.single_le_sum (f := fun j ↦ f i₀ j) (fun _ _ ↦ bot_le) (Finset.mem_univ j₀)
  have h2 : (∑ j : Fin k, f i₀ j) ≤ ∑ i : Fin k, ∑ j : Fin k, f i j :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, f i j) (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
  exact top_le_iff.1 (htop.trans (h1.trans h2))

private lemma forall_lt_top_of_half_sum_ne_top {k : ℕ} (f : Fin k → Fin k → ℝ≥0∞)
    (h : (1 / 2 : ℝ≥0∞) * (∑ i : Fin k, ∑ j : Fin k, f i j) ≠ ∞) (i j : Fin k) : f i j < ∞ := by
  by_contra hnot
  have hsum : (∑ i' : Fin k, ∑ j' : Fin k, f i' j') = ∞ :=
    blockKL_sum_eq_top_of_not_forall f (fun hall ↦ hnot (hall i j))
  exact h (by rw [hsum, ENNReal.mul_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)])

/-- **KL divergence upper bound**: for any symmetric matrix `p : Fin k → Fin k → I` and
unit-interval graphon `V`, the Kullback--Leibler divergence of `blockSampleGraphLaw α hα V n`
with respect to `sbmGraphLaw (fun i ↦ n * α i) p` is bounded above by `(n * ∑ i, α i) ^ 2` times
the block-integrated extended binary relative entropy of `V` against `p`. -/
theorem klDiv_blockSampleGraphLaw_sbmGraphLaw_le {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    {p : Fin k → Fin k → I} (hp : ∀ i j, p i j = p j i) (V : Graphon I (volume : Measure I))
    (n : ℕ) :
    InformationTheory.klDiv (blockSampleGraphLaw α hα V n) (sbmGraphLaw (fun i ↦ n * α i) p) ≤
      ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) ^ 2 *
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
            (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)) := by
  let P := intervalPartition (fun l ↦ (α l : ℝ≥0))
    (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))
  let f (i j : Fin k) : ℝ≥0∞ :=
    ∫⁻ z in P.parts i ×ˢ P.parts j, bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∑ i : Fin k, 0 * α i = 0 := by simp
    have heq : blockSampleGraphLaw α hα V 0 = sbmGraphLaw (fun i ↦ 0 * α i) p := by
      refine Measure.ext_of_singleton fun G ↦ ?_
      have huniv : ({G} : Set (SimpleGraph (Fin (∑ i : Fin k, 0 * α i)))) = Set.univ := by
        ext H; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
        ext u _; exact (hzero ▸ u).elim0
      rw [huniv, measure_univ, measure_univ]
    rw [heq, InformationTheory.klDiv_self]; exact bot_le
  · by_cases hfin : ∀ i j : Fin k, f i j < ∞
    · exact klDiv_blockSampleGraphLaw_sbmGraphLaw_le_of_fin α hα hp V n hfin
    · have hNne : ((n * ∑ i : Fin k, α i : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.2 (Nat.mul_pos hn (sum_nat_pos_of_ne_zero hα)).ne')
      change _ ≤ _ * ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k, f i j)
      rw [blockKL_sum_eq_top_of_not_forall f hfin,
        ENNReal.mul_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0), ENNReal.mul_top hNne]
      exact le_top

/-- `ENNReal.ofReal` form of `klDiv_blockSampleGraphLaw_sbmGraphLaw_le` when every block relative
entropy integral is finite. -/
theorem klDiv_blockSampleGraphLaw_sbmGraphLaw_le_ofReal {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    {p : Fin k → Fin k → I} (hp : ∀ i j, p i j = p j i) (V : Graphon I (volume : Measure I))
    (n : ℕ)
    (hfin : ∀ i j : Fin k,
      ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
        (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
        bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) < ∞) :
    let J0 : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
      ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
        (intervalPartition (fun l ↦ (α l : ℝ≥0))
          (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
        bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)
    J0 < ∞ ∧
      InformationTheory.klDiv (blockSampleGraphLaw α hα V n) (sbmGraphLaw (fun i ↦ n * α i) p) ≤
        ENNReal.ofReal (((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2 * J0.toReal) := by
  intro J0
  have hJ0 : J0 < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.sum_lt_top.2 fun j _ ↦ hfin i j)
  refine ⟨hJ0, (klDiv_blockSampleGraphLaw_sbmGraphLaw_le α hα hp V n).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hJ0.ne,
    ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦
      Nat.cast_nonneg _))]
  congr 2; rw [← Nat.cast_sum, ← Nat.cast_mul, ENNReal.ofReal_natCast]

end KLUpperBound

/-! ### 5. Two-atom KL event bound without full-support hypotheses -/

section TwoAtomKL

/-- **Two-atom Kullback--Leibler event lower bound** on a finite probability space without
full-support hypotheses on `P`: if `klDiv Q P ≤ ENNReal.ofReal B` with `0 ≤ B` and `0 < Q.real E`,
then `0 < P.real E` and `Q.real E * log (Q.real E) - exp (-1) - B ≤ Q.real E * log (P.real E)`. -/
theorem measureReal_pos_and_mul_log_le_of_klDiv_le_of_ac {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (Q P : Measure α) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {B : ℝ} (hkl : InformationTheory.klDiv Q P ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B) {E : Set α} (hQE : 0 < Q.real E) :
    0 < P.real E ∧
      Q.real E * Real.log (Q.real E) - Real.exp (-1) - B ≤ Q.real E * Real.log (P.real E) := by
  classical
  have hac : Q ≪ P := (InformationTheory.klDiv_ne_top_iff.1
    (ne_of_lt (hkl.trans_lt ENNReal.ofReal_lt_top))).1
  have hQE_ne : Q E ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hQE
  have hPE_ne : P E ≠ 0 := fun h0 ↦ hQE_ne (hac h0)
  refine ⟨ENNReal.toReal_pos hPE_ne (measure_ne_top P E), ?_⟩
  by_cases hPEc : P Eᶜ = 0
  · have hPE1 : P.real E = 1 := by
      have hadd := probReal_add_probReal_compl (μ := P) E.to_countable.measurableSet
      have hEc0 : P.real Eᶜ = 0 := by simp [Measure.real, hPEc]
      linarith
    rw [hPE1, Real.log_one, mul_zero]
    have hmulQ : Q.real E * Real.log (Q.real E) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQE.le
      (Real.log_nonpos hQE.le ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ))
    linarith [Real.exp_pos (-1 : ℝ)]
  · let g : α → Bool := fun a ↦ decide (a ∈ E)
    have hg : Measurable g := measurable_of_countable g
    let _ : IsProbabilityMeasure (Q.map g) :=
      ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let _ : IsProbabilityMeasure (P.map g) :=
      ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpreT : g ⁻¹' {true} = E := by ext a; simp [g]
    have hpreF : g ⁻¹' {false} = Eᶜ := by ext a; simp [g]
    have hPg_ne : ∀ b : Bool, (P.map g) {b} ≠ 0 := by
      rintro (_ | _)
      · rw [Measure.map_apply hg (MeasurableSet.singleton false), hpreF]; exact hPEc
      · rw [Measure.map_apply hg (MeasurableSet.singleton true), hpreT]; exact hPE_ne
    have hQt : (Q.map g).real {true} = Q.real E := by
      simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton true), hpreT]
    have hPt : (P.map g).real {true} = P.real E := by
      simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton true), hpreT]
    have hres := TauCeti.DenseGraphLimits.measureReal_pos_and_mul_log_le_of_klDiv_le
      (Q.map g) (P.map g) hPg_ne ((InformationTheory.klDiv_map_le Q P hg).trans hkl) hB
      (E := {true}) (hQt ▸ hQE)
    rw [hQt, hPt] at hres; exact hres.2

end TwoAtomKL

/-! ### 6. Open-set large deviation lower bound for `sbmQuotLaw` -/

section LDPLowerBound

private lemma iInf_lscRegularization_eq_of_isOpen {X : Type*} [TopologicalSpace X]
    (f : X → ℝ≥0∞) {G : Set X} (hG : IsOpen G) :
    (⨅ x ∈ G, PaperLib.MeasureTheory.lscRegularization f x) = ⨅ x ∈ G, f x := by
  refine le_antisymm (iInf₂_mono fun x _ ↦ PaperLib.MeasureTheory.lscRegularization_le f x)
    (le_iInf₂ fun x hx ↦ ?_)
  rw [PaperLib.MeasureTheory.lscRegularization_apply]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hG.mem_nhds hx] with z hz; exact iInf₂_le z hz

private lemma lower_bound_sbmQuotLaw_at_repr {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    {G : Set GraphonSpaceI} (hG : IsOpen G)
    {V : Graphon I (volume : Measure I)} (hVG : (SeparationQuotient.mk V : GraphonSpaceI) ∈ G) :
    -(((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts i ×ˢ
            (intervalPartition (fun l ↦ (α l : ℝ≥0))
              (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) n : ℝ) : EReal) *
          ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p G)) Filter.atTop := by
  let P := intervalPartition (fun l ↦ (α l : ℝ≥0))
    (fun h ↦ hα (funext fun l ↦ Nat.cast_eq_zero.1 (congrFun h l)))
  let f (i j : Fin k) : ℝ≥0∞ :=
    ∫⁻ z in P.parts i ×ˢ P.parts j, bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)
  set J0 : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k, f i j
  by_cases hJ0_top : J0 = ∞
  · change -(J0 : EReal) ≤ _; rw [hJ0_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  have hfin : ∀ i j : Fin k, f i j < ∞ := forall_lt_top_of_half_sum_ne_top f hJ0_top
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG _ hVG
  let A : ℝ := ∑ i : Fin k, (α i : ℝ)
  have hApos : 0 < A := by
    dsimp only [A]; rw [← Nat.cast_sum]; exact Nat.cast_pos.2 (sum_nat_pos_of_ne_zero hα)
  let spd (n : ℕ) : ℝ := ((n : ℝ) * A) ^ 2
  let E (n : ℕ) : Set (SimpleGraph (Fin (∑ i : Fin k, n * α i))) :=
    {H | cutDist (finiteGraphGraphon H) V < r}
  have hQ_compl :
      Tendsto (fun n : ℕ ↦ (blockSampleGraphLaw α hα V n).real (E n)ᶜ) atTop (𝓝 0) := by
    simpa [E, Set.compl_ofPred, not_lt] using
      tendsto_blockSampleGraphLaw_cutDist_inProbability α hα V hr
  have hQ_tend : Tendsto (fun n : ℕ ↦ (blockSampleGraphLaw α hα V n).real (E n)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hQ_compl
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    linarith [probReal_add_probReal_compl (μ := blockSampleGraphLaw α hα V n)
      (E n).to_countable.measurableSet]
  let lb (n : ℕ) : ℝ :=
    ((blockSampleGraphLaw α hα V n).real (E n) *
        Real.log ((blockSampleGraphLaw α hα V n).real (E n)) -
      Real.exp (-1) - spd n * J0.toReal) /
      (spd n * (blockSampleGraphLaw α hα V n).real (E n))
  have hlb_tend : Tendsto lb atTop (𝓝 (-J0.toReal)) := by
    have hnum := (hQ_tend.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hQ_tend)).sub_const
      (Real.exp (-1))
    have hspd_inv : Tendsto (fun n : ℕ ↦ (spd n)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * A⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat.mul_const A⁻¹
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * A⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using h1.pow 2
      exact h2.congr fun n ↦ by dsimp only [spd]; rw [← mul_inv, ← inv_pow]
    have hterm1 : Tendsto (fun n : ℕ ↦
        (((blockSampleGraphLaw α hα V n).real (E n) *
            Real.log ((blockSampleGraphLaw α hα V n).real (E n)) - Real.exp (-1)) /
          (blockSampleGraphLaw α hα V n).real (E n)) * (spd n)⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero ((1 * Real.log 1 - Real.exp (-1)) / 1)]
      exact (hnum.div hQ_tend one_ne_zero).mul hspd_inv
    have hterm2 : Tendsto (fun n : ℕ ↦ J0.toReal / (blockSampleGraphLaw α hα V n).real (E n))
        atTop (𝓝 J0.toReal) := by
      have h := (tendsto_const_nhds (x := J0.toReal)).div hQ_tend one_ne_zero
      rw [div_one] at h; exact h
    have hdiff := hterm1.sub hterm2; rw [zero_sub] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      hQ_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hQ
    have hspd_pos : 0 < spd n := by
      dsimp only [spd]; have : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity
    have hQ0 : (blockSampleGraphLaw α hα V n).real (E n) ≠ 0 := by linarith
    dsimp only [lb]; field_simp [hspd_pos.ne', hQ0]
  have hlb_ereal : Tendsto (fun n : ℕ ↦ (lb n : EReal)) atTop (𝓝 ((-J0.toReal : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlb_tend
  have hle : ∀ᶠ n : ℕ in atTop,
      (lb n : EReal) ≤
        ((invSpeed spd n : ℝ) : EReal) * ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p G) := by
    filter_upwards [eventually_ge_atTop 1,
      hQ_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hQ
    have hspd_pos : 0 < spd n := by
      dsimp only [spd]; have : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity
    have hQ_pos : 0 < (blockSampleGraphLaw α hα V n).real (E n) := by linarith
    have hkl := measureReal_pos_and_mul_log_le_of_klDiv_le_of_ac
      (blockSampleGraphLaw α hα V n) (sbmGraphLaw (fun i ↦ n * α i) p)
      (klDiv_blockSampleGraphLaw_sbmGraphLaw_le_ofReal α hα hp V n hfin).2
      (mul_nonneg hspd_pos.le ENNReal.toReal_nonneg) hQ_pos
    have hP_le : (sbmGraphLaw (fun i ↦ n * α i) p).real (E n) ≤
        (sbmQuotLaw (fun i ↦ n * α i) p).real G := by
      rw [Measure.real, Measure.real, sbmQuotLaw_apply _ _ hG.measurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun H hH ↦
        hball (by simpa [Metric.mem_ball, dist_graphonSpace_mk_mk, E] using hH))
    have hP_pos : 0 < (sbmQuotLaw (fun i ↦ n * α i) p).real G := hkl.1.trans_le hP_le
    have hmeas_ne : sbmQuotLaw (fun i ↦ n * α i) p G ≠ 0 := fun h0 ↦ by
      simp [Measure.real, h0] at hP_pos
    have hdiv_le : lb n ≤ (spd n)⁻¹ * Real.log ((sbmQuotLaw (fun i ↦ n * α i) p).real G) := by
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_log hkl.1 hP_le) hQ_pos.le
      refine ((div_le_div_iff_of_pos_right (mul_pos hspd_pos hQ_pos)).2 (hkl.2.trans hmul)).trans_eq
        ?_
      field_simp [hspd_pos.ne', hQ_pos.ne']
    rw [invSpeed_mul_log_of_pos_ne_top hspd_pos hmeas_ne (measure_ne_top _ _)]
    exact EReal.coe_le_coe_iff.2 hdiv_le
  rw [show -(J0 : EReal) = ((-J0.toReal : ℝ) : EReal) by
      rw [← EReal.coe_ennreal_toReal hJ0_top, EReal.coe_neg],
    ← hlb_ereal.liminf_eq]
  exact liminf_le_liminf hle

/-- **Open-set large deviation lower bound for stochastic block models**: for every open set
`G : Set GraphonSpaceI`, the scaled log-probabilities of `sbmQuotLaw (fun i ↦ n * α i) p G` at
speed `(n * ∑ i, α i) ^ 2` satisfy the large deviation lower bound with rate
`PaperLib.MeasureTheory.lscRegularization (stepMatrixRate _ _ p)`. -/
theorem hasLDP_lowerBound_sbmQuotLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    {G : Set GraphonSpaceI} (hG : IsOpen G) :
    -((⨅ x ∈ G, PaperLib.MeasureTheory.lscRegularization
        (stepMatrixRate (fun i ↦ (α i : ℝ≥0))
          (fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))) p) x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) n : ℝ) : EReal) *
          ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p G)) Filter.atTop := by
  let αNN : Fin k → ℝ≥0 := fun i ↦ (α i : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))
  rw [iInf_lscRegularization_eq_of_isOpen (stepMatrixRate αNN hαNN p) hG]
  set rENN : ℝ≥0∞ := ⨅ x ∈ G, stepMatrixRate αNN hαNN p x
  by_cases hr_top : rENN = ∞
  · rw [hr_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  rw [← EReal.coe_ennreal_toReal hr_top, ← EReal.coe_neg]
  by_contra hcontra; push Not at hcontra
  obtain ⟨a, haL, ha_lt⟩ := EReal.exists_between_coe_real hcontra
  have ha_real : a < -rENN.toReal := EReal.coe_lt_coe_iff.1 ha_lt
  have hr_lt : rENN < ENNReal.ofReal (-a) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hr_top).2 (by linarith)
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 hr_lt
  obtain ⟨hxG, hx_lt⟩ := iInf_lt_iff.1 hx
  rw [stepMatrixRate_def] at hx_lt
  obtain ⟨V, hV⟩ := iInf_lt_iff.1 hx_lt
  obtain ⟨hVmk, hV_lt⟩ := iInf_lt_iff.1 hV
  have hVG : (SeparationQuotient.mk V : GraphonSpaceI) ∈ G := by
    have heq : (SeparationQuotient.mk V : GraphonSpaceI) = x := hVmk
    rwa [heq]
  have hpt := lower_bound_sbmQuotLaw_at_repr α hα hp hG hVG
  have hV_ereal :
      (((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition αNN hαNN).parts i ×ˢ (intervalPartition αNN hαNN).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) : ℝ≥0∞) : EReal) <
        ((-a : ℝ) : EReal) :=
    (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hV_lt).trans_eq <| by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith [ENNReal.toReal_nonneg (a := rENN)])]
  have hneg_gt : (a : EReal) <
      -(((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition αNN hαNN).parts i ×ˢ (intervalPartition αNN hαNN).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) : ℝ≥0∞) : EReal) := by
    have hneg := EReal.neg_lt_neg_iff.2 hV_ereal
    rwa [EReal.coe_neg a, neg_neg] at hneg
  exact (haL.trans (hneg_gt.trans_le hpt)).false

end LDPLowerBound

end DenseGraphLimits
end
end
