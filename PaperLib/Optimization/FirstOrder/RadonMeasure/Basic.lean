/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.BoundedLipschitzMeasure
public import PaperLib.MeasureTheory.Measure.DiracCombination
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Sparse Radon Measure Cones, Mass-Ball Extreme Points, and Pre-Dual Forward Operators

Develops the positive-measure, convex-geometric, and Hilbert-space operator foundations for
variational regularization over `MeasureTheory.FiniteMeasure K` and
`MeasureTheory.RadonSignedMeasure K`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.FiniteMeasure.weightedDiracSum`,
  `PaperLib.MeasureTheory.FiniteMeasure.sparseCone`,
  `PaperLib.MeasureTheory.FiniteMeasure.posWeightCount`,
  `PaperLib.MeasureTheory.FiniteMeasure.pruneNodes`,
  `PaperLib.MeasureTheory.FiniteMeasure.pruneWeights`,
  `PaperLib.MeasureTheory.FiniteMeasure.sumCombine`,
  `PaperLib.MeasureTheory.FiniteMeasure.sumFst`,
  `PaperLib.MeasureTheory.FiniteMeasure.sumSnd`,
  `PaperLib.MeasureTheory.FiniteMeasure.sumAddEquiv`.
- `PaperLib.MeasureTheory.posRadonMassBall`.
- `PaperLib.Optimization.radonForwardDual`, `PaperLib.Optimization.radonForward`,
  `PaperLib.Optimization.radonMisfit`, `PaperLib.Optimization.radonDual`,
  `PaperLib.Optimization.radonObjective`, `PaperLib.Optimization.activeSetObjective`.

## Main results

- `PaperLib.MeasureTheory.FiniteMeasure.continuous_dirac`,
  `PaperLib.MeasureTheory.FiniteMeasure.weightedDiracSum_prune_of_nonneg`,
  `PaperLib.MeasureTheory.FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg`,
  `PaperLib.MeasureTheory.FiniteMeasure.integral_sumCombine_continuousMap`,
  `PaperLib.MeasureTheory.FiniteMeasure.exists_injective_split_of_weightedDiracSum_sum`,
  `PaperLib.MeasureTheory.FiniteMeasure.exists_split_of_weightedDiracSum_sum`.
- `PaperLib.MeasureTheory.convex_posRadonMassBall`,
  `PaperLib.MeasureTheory.extremePoints_posRadonMassBall`.
- `PaperLib.Optimization.activeSetObjective_eq_radonObjective_of_nonneg`,
  `PaperLib.Optimization.radonObjective_sub_eq`,
  `PaperLib.Optimization.exists_isMinOn_activeSetObjective`,
  `PaperLib.Optimization.isMinOn_activeSetObjective_iff_dual`,
  `PaperLib.Optimization.integral_sub_radonDual_eq_zero_of_isMinOn_activeSetObjective`,
  `PaperLib.Optimization.continuous_radonForward`,
  `PaperLib.Optimization.continuous_radonForward_dirac`.

## References

- Vladimir I. Bogachev, *Measure Theory*, Springer (2007), DOI `10.1007/978-3-540-34514-5`.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften **317**, Springer (1998), DOI `10.1007/978-3-642-02431-3`.
- Kristian Bredies and Hanna Katriina Pikkarainen, *Inverse problems in spaces of measures*,
  ESAIM: Control, Optimisation and Calculus of Variations (2013), DOI `10.1051/cocv/2011205`.
- Vincent Duval and Gabriel Peyré, *Exact Support Recovery for Sparse Spikes Deconvolution*,
  Foundations of Computational Mathematics (2015), DOI `10.1007/s10208-014-9228-6`.
-/

public section
noncomputable section

open Filter Set Topology MeasureTheory
open MeasureTheory.FiniteMeasure (ennreal_mass toMeasure_injective
  toMeasure_add toMeasure_smul toMeasure_comap toMeasure_zero
  continuous_iff_forall_continuous_lintegral)
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace PaperLib
namespace MeasureTheory
namespace FiniteMeasure

/-! ### 1. Finite Dirac measures, weighted sums, and the sparse positive cone -/

section WeightedDirac
variable {K : Type*} [MeasurableSpace K]

/-- Coercion of `FiniteMeasure.dirac x` to `Measure K` equals `Measure.dirac x`. -/
theorem toMeasure_dirac (x : K) :
    ((dirac x : FiniteMeasure K) : Measure K) = Measure.dirac x := coe_dirac x

/-- Total mass of `FiniteMeasure.dirac x` equals `1`. -/
theorem mass_dirac (x : K) : (dirac x).mass = 1 :=
  ENNReal.coe_injective (by
    rw [ennreal_mass, toMeasure_dirac, Measure.dirac_apply_of_mem (mem_univ x), ENNReal.coe_one])

/-- Narrow continuity of `x ↦ FiniteMeasure.dirac x` on any space with measurable open sets. -/
theorem continuous_dirac [TopologicalSpace K] [OpensMeasurableSpace K] :
    Continuous (dirac : K → FiniteMeasure K) := by
  rw [continuous_iff_forall_continuous_lintegral]; intro f
  have hcont : Continuous fun z : K ↦ (f z : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
  simpa [lintegral_dirac' _ hcont.measurable] using hcont

/-- Finite weighted Dirac combination `∑ i, ENNReal.ofReal (w i) • δ_{x i}` bundled as a
`FiniteMeasure K`. Nonpositive weights are clamped to zero. -/
def weightedDiracSum {N : ℕ} (x : Fin N → K) (w : Fin N → ℝ) : FiniteMeasure K :=
  ⟨MeasureTheory.weightedDiracSum x w, MeasureTheory.instIsFiniteMeasureWeightedDiracSum x w⟩

/-- Definitional unfolding of `weightedDiracSum`. -/
theorem weightedDiracSum_def {N : ℕ} (x : Fin N → K) (w : Fin N → ℝ) :
    weightedDiracSum x w = ⟨MeasureTheory.weightedDiracSum x w,
      MeasureTheory.instIsFiniteMeasureWeightedDiracSum x w⟩ := by rfl

@[simp, grind =] theorem toMeasure_weightedDiracSum {N : ℕ} (x : Fin N → K) (w : Fin N → ℝ) :
    ((weightedDiracSum x w : FiniteMeasure K) : Measure K) =
      MeasureTheory.weightedDiracSum x w := by rfl

@[simp, grind =] theorem weightedDiracSum_zero_len (x : Fin 0 → K) (w : Fin 0 → ℝ) :
    weightedDiracSum x w = 0 := by
  apply toMeasure_injective; simp [MeasureTheory.weightedDiracSum_eq_sum]

@[simp, grind =] theorem weightedDiracSum_zero_weights {N : ℕ} (x : Fin N → K) :
    weightedDiracSum x 0 = 0 := by apply toMeasure_injective; simp

@[simp, grind =] theorem weightedDiracSum_singleton (x : Fin 1 → K) (w : Fin 1 → ℝ) :
    weightedDiracSum x w = (w 0).toNNReal • dirac (x 0) := by
  apply toMeasure_injective
  rw [toMeasure_weightedDiracSum, MeasureTheory.weightedDiracSum_eq_sum, Fin.sum_univ_one,
    toMeasure_smul, toMeasure_dirac, ENNReal.ofReal, ENNReal.smul_def]

@[simp, grind =] theorem weightedDiracSum_append {N₁ N₂ : ℕ} (x₁ : Fin N₁ → K) (x₂ : Fin N₂ → K)
    (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ) :
    weightedDiracSum (Fin.append x₁ x₂) (Fin.append w₁ w₂) =
      weightedDiracSum x₁ w₁ + weightedDiracSum x₂ w₂ := by
  apply toMeasure_injective
  rw [toMeasure_weightedDiracSum, toMeasure_add, toMeasure_weightedDiracSum,
    toMeasure_weightedDiracSum, MeasureTheory.weightedDiracSum_eq_sum,
    MeasureTheory.weightedDiracSum_eq_sum, MeasureTheory.weightedDiracSum_eq_sum,
    Fin.sum_univ_add]; simp

/-- Real total mass of `weightedDiracSum x w` when all weights are nonnegative. -/
@[grind =] theorem real_univ_weightedDiracSum_of_nonneg {N : ℕ} (x : Fin N → K) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (weightedDiracSum x w : Measure K).real Set.univ = ∑ i, w i :=
  MeasureTheory.weightedDiracSum_real_univ_of_nonneg x hw

/-- Bochner integral of a strongly measurable real-valued function against `weightedDiracSum x w`
under nonnegative weights. -/
theorem integral_weightedDiracSum_of_nonneg' {N : ℕ} (x : Fin N → K) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f : K → ℝ} (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(weightedDiracSum x w : Measure K) = ∑ i, w i * f (x i) := by
  rw [toMeasure_weightedDiracSum, MeasureTheory.integral_weightedDiracSum_of_nonneg' x hw hf]
  simp [smul_eq_mul]

/-- Bochner integral against `weightedDiracSum x w` under nonnegative weights when singletons in `K`
are measurable. -/
@[grind =] theorem integral_weightedDiracSum_of_nonneg [MeasurableSingletonClass K] {N : ℕ}
    (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (f : K → ℝ) :
    ∫ z, f z ∂(weightedDiracSum x w : Measure K) = ∑ i, w i * f (x i) := by
  rw [toMeasure_weightedDiracSum, MeasureTheory.integral_weightedDiracSum_of_nonneg x hw f]
  simp [smul_eq_mul]

end WeightedDirac

/-- The sparse positive cone of finite strictly positive Dirac combinations in `FiniteMeasure K`. -/
def sparseCone (K : Type*) [MeasurableSpace K] : Set (FiniteMeasure K) :=
  {μ | ∃ (N : ℕ) (x : Fin N → K) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧ μ = weightedDiracSum x w}

/-- Definitional unfolding of `sparseCone`. -/
theorem sparseCone_def (K : Type*) [MeasurableSpace K] :
    sparseCone K = {μ | ∃ (N : ℕ) (x : Fin N → K) (w : Fin N → ℝ),
      (∀ i, 0 < w i) ∧ μ = weightedDiracSum x w} := by rfl

section SparseCone
variable {K : Type*} [MeasurableSpace K]

/-- Membership characterization for `sparseCone`. -/
@[grind =] theorem mem_sparseCone_iff {μ : FiniteMeasure K} :
    μ ∈ sparseCone K ↔
      ∃ (N : ℕ) (x : Fin N → K) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧ μ = weightedDiracSum x w := by
  rfl

/-- The zero measure belongs to `sparseCone K`. -/
theorem zero_mem_sparseCone : (0 : FiniteMeasure K) ∈ sparseCone K :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, (weightedDiracSum_zero_len _ _).symm⟩

/-- Every nonnegative scalar multiple of a Dirac measure belongs to `sparseCone K`. -/
theorem dirac_smul_mem_sparseCone (c : ℝ≥0) (x : K) : c • dirac x ∈ sparseCone K := by
  by_cases hc0 : c = 0
  · subst hc0; simpa using (zero_mem_sparseCone (K := K))
  · refine ⟨1, fun _ ↦ x, fun _ ↦ (c : ℝ), fun _ ↦ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0), ?_⟩
    rw [weightedDiracSum_singleton, Real.toNNReal_coe]

/-- Every unit Dirac point mass belongs to `sparseCone K`. -/
theorem dirac_mem_sparseCone (x : K) : dirac x ∈ sparseCone K := by
  simpa using dirac_smul_mem_sparseCone 1 x

/-- `sparseCone K` is closed under addition. -/
theorem add_mem_sparseCone {μ₁ μ₂ : FiniteMeasure K} (h₁ : μ₁ ∈ sparseCone K)
    (h₂ : μ₂ ∈ sparseCone K) : μ₁ + μ₂ ∈ sparseCone K := by
  rcases h₁ with ⟨N₁, x₁, w₁, hw₁, rfl⟩; rcases h₂ with ⟨N₂, x₂, w₂, hw₂, rfl⟩
  exact ⟨N₁ + N₂, Fin.append x₁ x₂, Fin.append w₁ w₂,
    fun k ↦ Fin.addCases (fun i ↦ by simpa using hw₁ i) (fun j ↦ by simpa using hw₂ j) k,
    (weightedDiracSum_append x₁ x₂ w₁ w₂).symm⟩

end SparseCone

/-! ### 2. Zero-weight pruning to strictly positive weights -/

section Pruning

/-- Number of strictly positive entries of a weight vector `w : Fin N → ℝ`. -/
@[expose]
def posWeightCount {N : ℕ} (w : Fin N → ℝ) : ℕ :=
  (@Finset.filter (Fin N) (fun i ↦ 0 < w i) (Classical.decPred _) Finset.univ).card

/-- Pruned node tuple retaining only indices `i` with `0 < w i` in strictly increasing order. -/
@[expose]
def pruneNodes {K : Type*} {N : ℕ} (x : Fin N → K) (w : Fin N → ℝ) : Fin (posWeightCount w) → K :=
  fun j ↦ x ((@Finset.filter (Fin N) (fun i ↦ 0 < w i) (Classical.decPred _) Finset.univ
    |>.orderIsoOfFin rfl) j)

/-- Pruned weight tuple retaining only strictly positive weights `0 < w i`. -/
@[expose]
def pruneWeights {N : ℕ} (w : Fin N → ℝ) : Fin (posWeightCount w) → ℝ :=
  fun j ↦ w ((@Finset.filter (Fin N) (fun i ↦ 0 < w i) (Classical.decPred _) Finset.univ
    |>.orderIsoOfFin rfl) j)

/-- Pruning never increases the number of candidate atoms. -/
theorem posWeightCount_le {N : ℕ} (w : Fin N → ℝ) : posWeightCount w ≤ N :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- Every pruned weight is strictly positive. -/
theorem pruneWeights_pos {N : ℕ} {w : Fin N → ℝ} (i : Fin (posWeightCount w)) :
    0 < pruneWeights w i := by
  classical
  exact (Finset.mem_filter.mp
    (((Finset.univ.filter fun k : Fin N ↦ 0 < w k).orderIsoOfFin rfl i).2)).2

/-- Every pruned node belongs to the range of the original node tuple. -/
theorem range_pruneNodes_subset {K : Type*} {N : ℕ} (x : Fin N → K) (w : Fin N → ℝ) :
    Set.range (pruneNodes x w) ⊆ Set.range x := by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩

/-- Pruning preserves injectivity of the node tuple. -/
theorem injective_pruneNodes {K : Type*} {N : ℕ} {x : Fin N → K} (hx : Function.Injective x)
    (w : Fin N → ℝ) : Function.Injective (pruneNodes x w) := fun _ _ hij ↦
  ((@Finset.filter (Fin N) (fun k ↦ 0 < w k) (Classical.decPred _) Finset.univ).orderIsoOfFin
    rfl).injective (Subtype.ext (hx hij))

/-- For nonnegative weights, pruning preserves the weight sum. -/
theorem sum_pruneWeights_of_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, pruneWeights w i = ∑ i, w i := by
  classical
  let S := Finset.univ.filter fun k : Fin N ↦ 0 < w k
  have h1 : (∑ i : Fin (posWeightCount w), pruneWeights w i) = ∑ j : S, w j :=
    Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun j : S ↦ w j)
  rw [h1, Finset.sum_coe_sort S]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    le_antisymm (not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hw i)

/-- For nonnegative weights, pruning zero-weight entries leaves `weightedDiracSum` unchanged. -/
theorem weightedDiracSum_prune_of_nonneg {K : Type*} [MeasurableSpace K] {N : ℕ}
    {x : Fin N → K} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedDiracSum (pruneNodes x w) (pruneWeights w) = weightedDiracSum x w := by
  classical
  apply toMeasure_injective
  rw [toMeasure_weightedDiracSum, toMeasure_weightedDiracSum,
    MeasureTheory.weightedDiracSum_eq_sum, MeasureTheory.weightedDiracSum_eq_sum]
  let S := Finset.univ.filter fun k : Fin N ↦ 0 < w k
  let e := (S.orderIsoOfFin rfl).toEquiv
  let term : Fin N → Measure K := fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (x i)
  have h1 : (∑ j : Fin (posWeightCount w), term (e j)) = ∑ j : S, term j :=
    Equiv.sum_comp e (fun j : S ↦ term j)
  change (∑ j : Fin (posWeightCount w), term (e j)) = ∑ i : Fin N, term i
  rw [h1, Finset.sum_coe_sort S]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : ¬ 0 < w i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
  simp [term, le_antisymm (not_lt.mp hnot) (hw i)]

/-- Every `weightedDiracSum` with nonnegative weights belongs to `sparseCone K`. -/
theorem weightedDiracSum_mem_sparseCone_of_nonneg {K : Type*} [MeasurableSpace K] {N : ℕ}
    {x : Fin N → K} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedDiracSum x w ∈ sparseCone K :=
  ⟨posWeightCount w, pruneNodes x w, pruneWeights w, pruneWeights_pos,
    (weightedDiracSum_prune_of_nonneg hw).symm⟩

end Pruning

/-! ### 3. Disjoint-union two-component product measures (`K₁ ⊕ K₂`) -/

section DisjointUnion

private lemma inl_getLeft {K₁ K₂ : Type*} {z : K₁ ⊕ K₂} (hz : z.isLeft = true) :
    Sum.inl (z.getLeft hz) = z := by cases z with | inl _ => rfl | inr _ => simp at hz

private lemma inr_getRight {K₁ K₂ : Type*} {z : K₁ ⊕ K₂} (hz : z.isRight = true) :
    Sum.inr (z.getRight hz) = z := by cases z with | inl _ => simp at hz | inr _ => rfl

variable {K₁ K₂ : Type*} [MeasurableSpace K₁] [MeasurableSpace K₂]

private lemma measurableEmbedding_inl : MeasurableEmbedding (@Sum.inl K₁ K₂) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

private lemma measurableEmbedding_inr : MeasurableEmbedding (@Sum.inr K₁ K₂) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩

/-- Combine finite measures on `K₁` and `K₂` into a finite measure on `K₁ ⊕ K₂`. -/
def sumCombine (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) : FiniteMeasure (K₁ ⊕ K₂) :=
  μ₁.map Sum.inl + μ₂.map Sum.inr

/-- Definitional unfolding of `sumCombine`. -/
theorem sumCombine_def (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) :
    sumCombine μ₁ μ₂ = μ₁.map Sum.inl + μ₂.map Sum.inr := by rfl

/-- Coercion of `sumCombine μ₁ μ₂` to `Measure (K₁ ⊕ K₂)`. -/
theorem toMeasure_sumCombine (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) :
    ((sumCombine μ₁ μ₂ : FiniteMeasure (K₁ ⊕ K₂)) : Measure (K₁ ⊕ K₂)) =
      (μ₁ : Measure K₁).map Sum.inl + (μ₂ : Measure K₂).map Sum.inr := by rfl

/-- First component projection `FiniteMeasure (K₁ ⊕ K₂) → FiniteMeasure K₁`. -/
def sumFst (μ : FiniteMeasure (K₁ ⊕ K₂)) : FiniteMeasure K₁ := μ.comap Sum.inl

/-- Second component projection `FiniteMeasure (K₁ ⊕ K₂) → FiniteMeasure K₂`. -/
def sumSnd (μ : FiniteMeasure (K₁ ⊕ K₂)) : FiniteMeasure K₂ := μ.comap Sum.inr

/-- Definitional unfolding of `sumFst`. -/
theorem sumFst_def (μ : FiniteMeasure (K₁ ⊕ K₂)) : sumFst μ = μ.comap Sum.inl := by rfl

/-- Definitional unfolding of `sumSnd`. -/
theorem sumSnd_def (μ : FiniteMeasure (K₁ ⊕ K₂)) : sumSnd μ = μ.comap Sum.inr := by rfl

@[simp, grind =] theorem sumCombine_zero :
    sumCombine (0 : FiniteMeasure K₁) (0 : FiniteMeasure K₂) = 0 := by
  ext s _; simp [toMeasure_sumCombine]

/-- Additivity of `sumCombine` in both measure components. -/
theorem sumCombine_add (μ₁ ν₁ : FiniteMeasure K₁) (μ₂ ν₂ : FiniteMeasure K₂) :
    sumCombine (μ₁ + ν₁) (μ₂ + ν₂) = sumCombine μ₁ μ₂ + sumCombine ν₁ ν₂ := by
  rw [sumCombine_def, sumCombine_def, sumCombine_def,
    MeasureTheory.FiniteMeasure.map_add measurable_inl,
    MeasureTheory.FiniteMeasure.map_add measurable_inr]; abel

@[simp, grind =] theorem sumFst_sumCombine (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) :
    sumFst (sumCombine μ₁ μ₂) = μ₁ := by
  ext s hs
  rw [sumFst_def, toMeasure_comap, measurableEmbedding_inl.comap_apply, toMeasure_sumCombine,
    add_apply, Measure.map_apply measurable_inl hs.inl_image,
    Measure.map_apply measurable_inr hs.inl_image, Sum.inl_injective.preimage_image]
  have hempty : Sum.inr ⁻¹' (Sum.inl '' s : Set (K₁ ⊕ K₂)) = ∅ := by ext y; simp
  simp [hempty]

@[simp, grind =] theorem sumSnd_sumCombine (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) :
    sumSnd (sumCombine μ₁ μ₂) = μ₂ := by
  ext s hs
  rw [sumSnd_def, toMeasure_comap, measurableEmbedding_inr.comap_apply, toMeasure_sumCombine,
    add_apply, Measure.map_apply measurable_inl hs.inr_image,
    Measure.map_apply measurable_inr hs.inr_image, Sum.inr_injective.preimage_image]
  have hempty : Sum.inl ⁻¹' (Sum.inr '' s : Set (K₁ ⊕ K₂)) = ∅ := by ext x; simp
  simp [hempty]

@[simp, grind =] theorem sumCombine_sumFst_sumSnd (μ : FiniteMeasure (K₁ ⊕ K₂)) :
    sumCombine (sumFst μ) (sumSnd μ) = μ := by
  ext s hs
  rw [toMeasure_sumCombine, add_apply, Measure.map_apply measurable_inl hs,
    Measure.map_apply measurable_inr hs, sumFst_def, toMeasure_comap,
    measurableEmbedding_inl.comap_apply, sumSnd_def, toMeasure_comap,
    measurableEmbedding_inr.comap_apply]
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' s)) (Sum.inr '' (Sum.inr ⁻¹' s)) :=
    Set.disjoint_left.mpr (by rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; nomatch h)
  have hunion : (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) = s := by
    ext z; rcases z with x | y <;> simp
  rw [← measure_union hdisj (measurableSet_sum_iff.mp hs).2.inr_image, hunion]

/-- Canonical additive equivalence `FiniteMeasure (K₁ ⊕ K₂) ≃+ FiniteMeasure K₁ × FiniteMeasure K₂`.
-/
def sumAddEquiv : FiniteMeasure (K₁ ⊕ K₂) ≃+ FiniteMeasure K₁ × FiniteMeasure K₂ where
  toFun μ := (sumFst μ, sumSnd μ)
  invFun p := sumCombine p.1 p.2
  left_inv := sumCombine_sumFst_sumSnd
  right_inv p := Prod.ext (sumFst_sumCombine p.1 p.2) (sumSnd_sumCombine p.1 p.2)
  map_add' μ ν := by
    refine Prod.ext ?_ ?_ <;> (ext s _; simp [sumFst_def, sumSnd_def,
      measurableEmbedding_inl.comap_apply, measurableEmbedding_inr.comap_apply])

@[simp, grind =] theorem sumAddEquiv_apply (μ : FiniteMeasure (K₁ ⊕ K₂)) :
    sumAddEquiv μ = (sumFst μ, sumSnd μ) := by rfl

@[simp, grind =] theorem sumAddEquiv_symm_apply (p : FiniteMeasure K₁ × FiniteMeasure K₂) :
    sumAddEquiv.symm p = sumCombine p.1 p.2 := by rfl

/-- Total real mass of `sumCombine μ₁ μ₂` splits additively. -/
@[grind =] theorem real_univ_sumCombine (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) :
    (sumCombine μ₁ μ₂ : Measure (K₁ ⊕ K₂)).real Set.univ =
      (μ₁ : Measure K₁).real Set.univ + (μ₂ : Measure K₂).real Set.univ := by
  rw [toMeasure_sumCombine, measureReal_add_apply, measureReal_def, measureReal_def,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ, preimage_univ,
    ← measureReal_def, ← measureReal_def]

/-- Bochner integral against `sumCombine μ₁ μ₂` splits into integrals on `K₁` and `K₂` for every
integrable `f : K₁ ⊕ K₂ → ℝ`. -/
theorem integral_sumCombine_of_integrable (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂)
    {f : K₁ ⊕ K₂ → ℝ} (hf : Integrable f (sumCombine μ₁ μ₂ : Measure (K₁ ⊕ K₂))) :
    ∫ z, f z ∂(sumCombine μ₁ μ₂ : Measure (K₁ ⊕ K₂)) =
      ∫ x, f (Sum.inl x) ∂(μ₁ : Measure K₁) + ∫ y, f (Sum.inr y) ∂(μ₂ : Measure K₂) := by
  rw [toMeasure_sumCombine] at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    measurableEmbedding_inl.integral_map, measurableEmbedding_inr.integral_map]

/-- Bochner integral of `f : C(K₁ ⊕ K₂, ℝ)` against `sumCombine μ₁ μ₂` on compact Borel spaces. -/
@[simp, grind =] theorem integral_sumCombine_continuousMap [TopologicalSpace K₁] [CompactSpace K₁]
    [OpensMeasurableSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂] [OpensMeasurableSpace K₂]
    (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) (f : C(K₁ ⊕ K₂, ℝ)) :
    ∫ z, f z ∂(sumCombine μ₁ μ₂ : Measure (K₁ ⊕ K₂)) =
      ∫ x, f (Sum.inl x) ∂(μ₁ : Measure K₁) + ∫ y, f (Sum.inr y) ∂(μ₂ : Measure K₂) := by
  have hf₁ : Integrable (f ∘ Sum.inl) (μ₁ : Measure K₁) :=
    (f.continuous.comp continuous_inl).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf₂ : Integrable (f ∘ Sum.inr) (μ₂ : Measure K₂) :=
    (f.continuous.comp continuous_inr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_sumCombine_of_integrable μ₁ μ₂ ?_
  rw [toMeasure_sumCombine]
  exact (measurableEmbedding_inl.integrable_map_iff.mpr hf₁).add_measure
    (measurableEmbedding_inr.integrable_map_iff.mpr hf₂)

/-- Bochner integral of any continuous `f : K₁ ⊕ K₂ → ℝ` against `sumCombine μ₁ μ₂` on compact
Borel spaces. -/
theorem integral_sumCombine_of_continuous [TopologicalSpace K₁] [CompactSpace K₁]
    [OpensMeasurableSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂] [OpensMeasurableSpace K₂]
    (μ₁ : FiniteMeasure K₁) (μ₂ : FiniteMeasure K₂) {f : K₁ ⊕ K₂ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(sumCombine μ₁ μ₂ : Measure (K₁ ⊕ K₂)) =
      ∫ x, f (Sum.inl x) ∂(μ₁ : Measure K₁) + ∫ y, f (Sum.inr y) ∂(μ₂ : Measure K₂) :=
  integral_sumCombine_continuousMap μ₁ μ₂ ⟨f, hf⟩

/-- Splitting a strictly positive weighted Dirac representation of `sumCombine μ₁ μ₂` on `K₁ ⊕ K₂`
into strictly positive representations of `μ₁` and `μ₂` with `N₁ + N₂ = N` and injectivity
preservation. -/
theorem exists_injective_split_of_weightedDiracSum_sum {N : ℕ} {μ₁ : FiniteMeasure K₁}
    {μ₂ : FiniteMeasure K₂} {z : Fin N → K₁ ⊕ K₂} {w : Fin N → ℝ}
    (h : sumCombine μ₁ μ₂ = weightedDiracSum z w) (hw : ∀ k, 0 < w k) :
    ∃ (N₁ N₂ : ℕ) (x₁ : Fin N₁ → K₁) (w₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → K₂) (w₂ : Fin N₂ → ℝ),
      N₁ + N₂ = N ∧ (∀ i, 0 < w₁ i) ∧ (∀ j, 0 < w₂ j) ∧
        μ₁ = weightedDiracSum x₁ w₁ ∧ μ₂ = weightedDiracSum x₂ w₂ ∧
        (Function.Injective z → Function.Injective x₁ ∧ Function.Injective x₂) := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun k ↦ (z k).isLeft
  let S₂ : Finset (Fin N) := Finset.univ.filter fun k ↦ (z k).isRight
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by rcases hzk : z k with a | b <;> simp_all
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext k; rcases hzk : z k with a | b <;> simp [S₁, S₂, hzk]
  have hcard : S₁.card + S₂.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let e₁ := (S₁.orderIsoOfFin rfl).toEquiv; let e₂ := (S₂.orderIsoOfFin rfl).toEquiv
  have he₁ (i : Fin S₁.card) : (z (e₁ i)).isLeft = true := (Finset.mem_filter.mp (e₁ i).2).2
  have he₂ (j : Fin S₂.card) : (z (e₂ j)).isRight = true := (Finset.mem_filter.mp (e₂ j).2).2
  let x₁ : Fin S₁.card → K₁ := fun i ↦ (z (e₁ i)).getLeft (he₁ i)
  let w₁ : Fin S₁.card → ℝ := fun i ↦ w (e₁ i)
  let x₂ : Fin S₂.card → K₂ := fun j ↦ (z (e₂ j)).getRight (he₂ j)
  let w₂ : Fin S₂.card → ℝ := fun j ↦ w (e₂ j)
  have hx₁_eq (i : Fin S₁.card) : Sum.inl (x₁ i) = z (e₁ i) := inl_getLeft (he₁ i)
  have hx₂_eq (j : Fin S₂.card) : Sum.inr (x₂ j) = z (e₂ j) := inr_getRight (he₂ j)
  have hcomb : sumCombine (weightedDiracSum x₁ w₁) (weightedDiracSum x₂ w₂) =
      weightedDiracSum z w := by
    apply toMeasure_injective
    rw [toMeasure_sumCombine, toMeasure_weightedDiracSum, toMeasure_weightedDiracSum,
      toMeasure_weightedDiracSum, MeasureTheory.map_weightedDiracSum x₁ w₁ measurable_inl,
      MeasureTheory.map_weightedDiracSum x₂ w₂ measurable_inr,
      MeasureTheory.weightedDiracSum_eq_sum, MeasureTheory.weightedDiracSum_eq_sum,
      MeasureTheory.weightedDiracSum_eq_sum]
    let term : Fin N → Measure (K₁ ⊕ K₂) := fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (z k)
    have hsum₁ : (∑ i : Fin S₁.card, ENNReal.ofReal (w₁ i) • Measure.dirac ((Sum.inl ∘ x₁) i)) =
        ∑ k ∈ S₁, term k :=
      (Finset.sum_congr rfl fun i _ ↦ by simp [term, w₁, hx₁_eq i]).trans
        ((Equiv.sum_comp e₁ (fun k : S₁ ↦ term k)).trans (Finset.sum_coe_sort S₁ term))
    have hsum₂ : (∑ j : Fin S₂.card, ENNReal.ofReal (w₂ j) • Measure.dirac ((Sum.inr ∘ x₂) j)) =
        ∑ k ∈ S₂, term k :=
      (Finset.sum_congr rfl fun j _ ↦ by simp [term, w₂, hx₂_eq j]).trans
        ((Equiv.sum_comp e₂ (fun k : S₂ ↦ term k)).trans (Finset.sum_coe_sort S₂ term))
    rw [hsum₁, hsum₂, ← Finset.sum_union hdisj, hunion]
  have heq := h.trans hcomb.symm
  refine ⟨S₁.card, S₂.card, x₁, w₁, x₂, w₂, hcard, fun i ↦ hw (e₁ i), fun j ↦ hw (e₂ j),
    by simpa [sumFst_sumCombine] using congrArg sumFst heq,
    by simpa [sumSnd_sumCombine] using congrArg sumSnd heq, fun hz ↦
      ⟨fun i i' hii' ↦ e₁.injective (Subtype.ext (hz (by rw [← hx₁_eq i, ← hx₁_eq i', hii']))),
       fun j j' hjj' ↦ e₂.injective (Subtype.ext (hz (by rw [← hx₂_eq j, ← hx₂_eq j', hjj'])))⟩⟩

/-- Sparse decomposition of `sumCombine μ₁ μ₂ = weightedDiracSum z w` with strictly positive
weights into strictly positive weighted Dirac representations of `μ₁` and `μ₂` satisfying
`N₁ + N₂ = N`. -/
theorem exists_split_of_weightedDiracSum_sum {N : ℕ} {μ₁ : FiniteMeasure K₁}
    {μ₂ : FiniteMeasure K₂} {z : Fin N → K₁ ⊕ K₂} {w : Fin N → ℝ}
    (h : sumCombine μ₁ μ₂ = weightedDiracSum z w) (hw : ∀ k, 0 < w k) :
    ∃ (N₁ N₂ : ℕ) (x₁ : Fin N₁ → K₁) (w₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → K₂) (w₂ : Fin N₂ → ℝ),
      N₁ + N₂ = N ∧ (∀ i, 0 < w₁ i) ∧ (∀ j, 0 < w₂ j) ∧
        μ₁ = weightedDiracSum x₁ w₁ ∧ μ₂ = weightedDiracSum x₂ w₂ := by
  obtain ⟨N₁, N₂, x₁, w₁, x₂, w₂, hN, hw₁, hw₂, hμ₁, hμ₂, -⟩ :=
    exists_injective_split_of_weightedDiracSum_sum h hw
  exact ⟨N₁, N₂, x₁, w₁, x₂, w₂, hN, hw₁, hw₂, hμ₁, hμ₂⟩

end DisjointUnion
end FiniteMeasure

/-! ### 4. Extreme points of the positive Radon mass ball -/

section MassBall

/-- The positive Radon mass ball `{μ : RadonSignedMeasure K | 0 ≤ μ ∧ α * ‖μ‖ ≤ 1}`. -/
def posRadonMassBall (K : Type*) [MeasurableSpace K] (α : ℝ) : Set (RadonSignedMeasure K) :=
  {μ | 0 ≤ μ ∧ α * ‖μ‖ ≤ 1}

/-- Definitional unfolding of `posRadonMassBall`. -/
theorem posRadonMassBall_def (K : Type*) [MeasurableSpace K] (α : ℝ) :
    posRadonMassBall K α = {μ | 0 ≤ μ ∧ α * ‖μ‖ ≤ 1} := by rfl

@[grind =] theorem mem_posRadonMassBall_iff {K : Type*} [MeasurableSpace K] {α : ℝ}
    {μ : RadonSignedMeasure K} : μ ∈ posRadonMassBall K α ↔ 0 ≤ μ ∧ α * ‖μ‖ ≤ 1 := by rfl

/-- `posRadonMassBall K α` is convex for `0 ≤ α`. -/
theorem convex_posRadonMassBall (K : Type*) [MeasurableSpace K] {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ (posRadonMassBall K α) := fun μ₁ h₁ μ₂ h₂ a b ha hb hab ↦
  ⟨add_nonneg (smul_nonneg ha h₁.1) (smul_nonneg hb h₂.1),
    calc α * ‖a • μ₁ + b • μ₂‖
        ≤ α * (‖a • μ₁‖ + ‖b • μ₂‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hα
      _ = a * (α * ‖μ₁‖) + b * (α * ‖μ₂‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha)
          (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = 1 := by linarith⟩

private lemma ofMeasure_congr {K : Type*} [MeasurableSpace K] {ρ₁ ρ₂ : Measure K}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    RadonSignedMeasure.ofMeasure ρ₁ = RadonSignedMeasure.ofMeasure ρ₂ := by subst h; rfl

private lemma eq_ofMeasure_posPart_of_nonneg {K : Type*} [MeasurableSpace K]
    {μ : RadonSignedMeasure K} (hμ : 0 ≤ μ) :
    μ = RadonSignedMeasure.ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart := by
  have hneg : μ.negPart = 0 := by
    rw [μ.negPart_def, ofMeasure_congr (RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ)]
    ext s hs; simp [RadonSignedMeasure.ofMeasure_apply hs]
  have hsub := μ.posPart_sub_negPart
  rw [hneg, sub_zero, μ.posPart_def] at hsub; exact hsub.symm

private lemma apply_univ_eq_norm_of_nonneg {K : Type*} [MeasurableSpace K]
    {μ : RadonSignedMeasure K} (hμ : 0 ≤ μ) : μ Set.univ = ‖μ‖ := by
  conv_lhs => rw [eq_ofMeasure_posPart_of_nonneg hμ]
  conv_rhs => rw [eq_ofMeasure_posPart_of_nonneg hμ]
  rw [RadonSignedMeasure.ofMeasure_apply MeasurableSet.univ, RadonSignedMeasure.norm_ofMeasure]

private lemma ofMeasure_add {K : Type*} [MeasurableSpace K] (ρ₁ ρ₂ : Measure K)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    RadonSignedMeasure.ofMeasure (ρ₁ + ρ₂) =
      RadonSignedMeasure.ofMeasure ρ₁ + RadonSignedMeasure.ofMeasure ρ₂ := by
  ext s hs; change RadonSignedMeasure.ofMeasure (ρ₁ + ρ₂) s = _
  simp [RadonSignedMeasure.ofMeasure_apply hs, measureReal_add_apply]

private lemma ofMeasure_nnreal_smul {K : Type*} [MeasurableSpace K] (c : ℝ≥0)
    (ρ : Measure K) [IsFiniteMeasure ρ] :
    RadonSignedMeasure.ofMeasure (c • ρ) = (c : ℝ) • RadonSignedMeasure.ofMeasure ρ := by
  ext s hs; change RadonSignedMeasure.ofMeasure (c • ρ) s = _
  simp [RadonSignedMeasure.ofMeasure_apply hs, measureReal_nnreal_smul_apply]

private lemma inv_mass_smul_mem_posRadonMassBall {K : Type*} [MeasurableSpace K] {α : ℝ}
    (hα : 0 < α) {μ : RadonSignedMeasure K} (hμ : 0 ≤ μ) (hpos : 0 < ‖μ‖) :
    (α * ‖μ‖)⁻¹ • μ ∈ posRadonMassBall K α := by
  have ht : 0 < α * ‖μ‖ := mul_pos hα hpos
  refine ⟨smul_nonneg (inv_nonneg.mpr ht.le) hμ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    show α * ((α * ‖μ‖)⁻¹ * ‖μ‖) = (α * ‖μ‖)⁻¹ * (α * ‖μ‖) by ring, inv_mul_cancel₀ ht.ne']

/-- On any compact metric Borel space `K` and for any `0 < α`, the extreme points of the positive
Radon mass ball `posRadonMassBall K α` are `{0} ∪ {α⁻¹ • dirac x | x : K}`. -/
theorem extremePoints_posRadonMassBall {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {α : ℝ} (hα : 0 < α) :
    extremePoints ℝ (posRadonMassBall K α) =
      {0} ∪ Set.range (fun x : K ↦ (α⁻¹ : ℝ) • RadonSignedMeasure.dirac x) := by
  ext μ; simp only [mem_extremePoints_iff_left, mem_union, mem_singleton_iff, mem_range]
  constructor
  · rintro ⟨⟨hμ0, hμnorm⟩, hext⟩
    let ρ : Measure K := μ.toSignedMeasure.toJordanDecomposition.posPart
    have hμ_eq : μ = RadonSignedMeasure.ofMeasure ρ := eq_ofMeasure_posPart_of_nonneg hμ0
    have hnorm_ρ : ‖μ‖ = ρ.real Set.univ := by rw [hμ_eq, RadonSignedMeasure.norm_ofMeasure]
    rcases eq_or_lt_of_le (norm_nonneg μ) with h0 | hpos
    · exact Or.inl (norm_eq_zero.mp h0.symm)
    · have hα_eq : α * ‖μ‖ = 1 := by
        rcases lt_or_eq_of_le hμnorm with hlt | heq
        · exfalso
          have ht0 : 0 < α * ‖μ‖ := mul_pos hα hpos
          have hseg : μ ∈ openSegment ℝ (0 : RadonSignedMeasure K) ((α * ‖μ‖)⁻¹ • μ) :=
            ⟨1 - α * ‖μ‖, α * ‖μ‖, sub_pos.mpr hlt, ht0, by ring, by
              rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]⟩
          exact hpos.ne (by rw [← hext 0 ⟨le_rfl, by simp⟩ _
            (inv_mass_smul_mem_posRadonMassBall hα hμ0 hpos) hseg, norm_zero])
        · exact heq
      have hρ_univ : ρ.real Set.univ = α⁻¹ := hnorm_ρ ▸ eq_inv_of_mul_eq_one_right hα_eq
      have hdichot : ∀ A : Set K, MeasurableSet A → ρ A = 0 ∨ ρ Aᶜ = 0 := by
        intro A hA; by_contra! hboth
        let μ₁ := RadonSignedMeasure.ofMeasure (ρ.restrict A)
        let μ₂ := RadonSignedMeasure.ofMeasure (ρ.restrict Aᶜ)
        have h1_norm : ‖μ₁‖ = ρ.real A := by simp [μ₁, measureReal_restrict_apply]
        have h2_norm : ‖μ₂‖ = ρ.real Aᶜ := by simp [μ₂, measureReal_restrict_apply]
        have hA_pos : 0 < ‖μ₁‖ := h1_norm ▸ ENNReal.toReal_pos hboth.1 (measure_ne_top ρ A)
        have hAc_pos : 0 < ‖μ₂‖ := h2_norm ▸ ENNReal.toReal_pos hboth.2 (measure_ne_top ρ Aᶜ)
        have ht₁ : 0 < α * ‖μ₁‖ := mul_pos hα hA_pos; have ht₂ : 0 < α * ‖μ₂‖ := mul_pos hα hAc_pos
        have ht_sum : α * ‖μ₁‖ + α * ‖μ₂‖ = 1 := by
          rw [h1_norm, h2_norm, ← mul_add, ← measureReal_union disjoint_compl_right hA.compl,
            union_compl_self, ← hnorm_ρ, hα_eq]
        have hseg : μ ∈ openSegment ℝ ((α * ‖μ₁‖)⁻¹ • μ₁) ((α * ‖μ₂‖)⁻¹ • μ₂) :=
          ⟨α * ‖μ₁‖, α * ‖μ₂‖, ht₁, ht₂, ht_sum, by
            rw [smul_smul, mul_inv_cancel₀ ht₁.ne', one_smul, smul_smul, mul_inv_cancel₀ ht₂.ne',
              one_smul, ← ofMeasure_add, ofMeasure_congr (Measure.restrict_add_restrict_compl hA),
              ← hμ_eq]⟩
        have hμ_Ac : μ Aᶜ = ‖μ₂‖ := by simp [hμ_eq, hA.compl, h2_norm]
        have heval := congrArg (fun τ : RadonSignedMeasure K ↦ τ Aᶜ) (hext _
          (inv_mass_smul_mem_posRadonMassBall hα (RadonSignedMeasure.ofMeasure_nonneg _) hA_pos) _
          (inv_mass_smul_mem_posRadonMassBall hα (RadonSignedMeasure.ofMeasure_nonneg _) hAc_pos)
          hseg)
        rw [hμ_Ac, RadonSignedMeasure.smul_apply,
          RadonSignedMeasure.ofMeasure_apply (ρ := ρ.restrict A) hA.compl,
          measureReal_restrict_apply hA.compl, compl_inter_self, measureReal_empty,
          mul_zero] at heval
        exact hAc_pos.ne heval
      have hexists_pt : ∃ x₀ : K, ∀ U : Set K, IsOpen U → x₀ ∈ U → ρ U ≠ 0 := by
        by_contra! hall; choose U hU_open hxU hρU using hall
        obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open
          (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
        have huniv_zero : ρ Set.univ = 0 := le_antisymm
          ((measure_mono hF).trans ((measure_biUnion_finset_le F U).trans_eq
            (Finset.sum_eq_zero fun x _ ↦ hρU x))) bot_le
        have hreal0 : ρ.real Set.univ = 0 := by simp [measureReal_def, huniv_zero]
        linarith [inv_pos.mpr hα]
      obtain ⟨x₀, hx₀⟩ := hexists_pt
      have hcompl_zero : ρ ({x₀}ᶜ) = 0 := by
        have hcov : ({x₀}ᶜ : Set K) = ⋃ n : ℕ, (Metric.ball x₀ (1 / (n + 1 : ℝ)))ᶜ := by
          ext y; simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, Metric.mem_ball, not_lt]
          refine ⟨fun hy ↦ ?_, ?_⟩
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hy); exact ⟨n, hn.le⟩
          · rintro ⟨n, hn⟩ rfl; rw [dist_self] at hn
            linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        rw [hcov]
        exact measure_iUnion_null fun n ↦ (hdichot _ Metric.isOpen_ball.measurableSet).resolve_left
          (hx₀ _ Metric.isOpen_ball (Metric.mem_ball_self (by positivity)))
      have hρ_dirac : ρ = (α⁻¹).toNNReal • Measure.dirac x₀ := by
        have h1 := ρ.eq_smul_dirac_of_forall_notMem x₀ fun s _ hxs ↦ measure_mono_null
          (by intro z hz hzx; rw [mem_singleton_iff.mp hzx] at hz; exact hxs hz) hcompl_zero
        have huniv_enn : ρ Set.univ = ENNReal.ofReal α⁻¹ := by
          rw [← hρ_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)]
        rw [huniv_enn, ENNReal.ofReal, ← ENNReal.smul_def] at h1; exact h1
      exact Or.inr ⟨x₀, by rw [hμ_eq, ofMeasure_congr hρ_dirac, ofMeasure_nnreal_smul,
        Real.coe_toNNReal _ (inv_nonneg.mpr hα.le), ← RadonSignedMeasure.dirac_def]⟩
  · rintro (rfl | ⟨x, rfl⟩)
    · refine ⟨⟨le_rfl, by simp⟩, fun μ₁ h₁ μ₂ h₂ ⟨a, b, ha, hb, _, hab⟩ ↦ ?_⟩
      ext s hs; have heval := congrArg (fun τ : RadonSignedMeasure K ↦ τ s) hab
      simp only [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply,
        RadonSignedMeasure.zero_apply] at heval
      change μ₁ s = (0 : RadonSignedMeasure K) s; rw [RadonSignedMeasure.zero_apply]
      nlinarith [RadonSignedMeasure.nonneg_iff.mp h₁.1 s hs,
        RadonSignedMeasure.nonneg_iff.mp h₂.1 s hs]
    · refine ⟨⟨smul_nonneg (inv_nonneg.mpr hα.le) (RadonSignedMeasure.dirac_nonneg x), ?_⟩,
        fun μ₁ h₁ μ₂ h₂ ⟨a, b, ha, hb, hab_sum, hab⟩ ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
          RadonSignedMeasure.norm_dirac, mul_one, mul_inv_cancel₀ hα.ne']
      · have huniv := congrArg (fun τ : RadonSignedMeasure K ↦ τ Set.univ) hab
        simp only [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply,
          RadonSignedMeasure.dirac_apply x MeasurableSet.univ, indicator_univ, Pi.one_apply,
          mul_one, apply_univ_eq_norm_of_nonneg h₁.1, apply_univ_eq_norm_of_nonneg h₂.1] at huniv
        have h1_mass : α * ‖μ₁‖ = 1 := by
          have hmul : a * (α * ‖μ₁‖) + b * (α * ‖μ₂‖) = 1 := by
            rw [show a * (α * ‖μ₁‖) + b * (α * ‖μ₂‖) = α * (a * ‖μ₁‖ + b * ‖μ₂‖) by ring,
              huniv, mul_inv_cancel₀ hα.ne']
          nlinarith [h₁.2, h₂.2]
        have hμ₁_univ : μ₁ Set.univ = α⁻¹ :=
          (apply_univ_eq_norm_of_nonneg h₁.1).trans (eq_inv_of_mul_eq_one_right h1_mass)
        have hmc : MeasurableSet ({x}ᶜ : Set K) := (measurableSet_singleton x).compl
        have hcompl := congrArg (fun τ : RadonSignedMeasure K ↦ τ ({x}ᶜ)) hab
        rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply,
          RadonSignedMeasure.smul_apply, RadonSignedMeasure.smul_apply,
          RadonSignedMeasure.dirac_apply x hmc, indicator_of_notMem (by simp), mul_zero] at hcompl
        have hμ₁_compl : μ₁ ({x}ᶜ) = 0 := by
          nlinarith [RadonSignedMeasure.nonneg_iff.mp h₁.1 _ hmc,
            RadonSignedMeasure.nonneg_iff.mp h₂.1 _ hmc]
        have hsub_compl {t : Set K} (ht : MeasurableSet t) (hxt : x ∉ t) : μ₁ t = 0 := by
          have hsub : t ⊆ {x}ᶜ := fun z hzt hzx ↦ hxt (mem_singleton_iff.mp hzx ▸ hzt)
          have hsplit : μ₁ ({x}ᶜ) = μ₁ t + μ₁ ({x}ᶜ \ t) := by
            change μ₁.toSignedMeasure ({x}ᶜ) =
              μ₁.toSignedMeasure t + μ₁.toSignedMeasure ({x}ᶜ \ t)
            rw [← VectorMeasure.of_union disjoint_sdiff_right ht (hmc.diff ht),
              union_sdiff_cancel hsub]
          linarith [RadonSignedMeasure.nonneg_iff.mp h₁.1 t ht,
            RadonSignedMeasure.nonneg_iff.mp h₁.1 _ (hmc.diff ht)]
        ext s hs; change μ₁ s = (α⁻¹ • RadonSignedMeasure.dirac x) s
        rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.dirac_apply x hs]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, Pi.one_apply, mul_one]
          have hsc0 : μ₁ sᶜ = 0 := hsub_compl hs.compl (by simpa using hxs)
          have hsplit : μ₁ Set.univ = μ₁ s + μ₁ sᶜ := by
            change μ₁.toSignedMeasure Set.univ = μ₁.toSignedMeasure s + μ₁.toSignedMeasure sᶜ
            rw [← VectorMeasure.of_union disjoint_compl_right hs hs.compl, union_compl_self]
          linarith
        · rw [indicator_of_notMem hxs, mul_zero]; exact hsub_compl hs hxs

end MassBall
end MeasureTheory

/-! ### 5. Pre-dual forward operators, Tikhonov–Radon objective, and active-set KKT theory -/

namespace Optimization
open MeasureTheory

section HilbertForward

private lemma quad_pert_neg {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (ht0 : 0 < t)
    (ht : t ≤ δ / (2 * (C + 1))) : t ^ 2 * C - t * δ < 0 := by
  have h1 : (δ / (2 * (C + 1))) * (C + 1) = δ / 2 := by
    field_simp [show (2 : ℝ) * (C + 1) ≠ 0 by positivity]
  have h2 : t * (C + 1) ≤ δ / 2 := (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq h1
  have htC : t * C < δ := by nlinarith
  rw [show t ^ 2 * C - t * δ = t * (t * C - δ) by ring]
  exact mul_neg_of_pos_of_neg ht0 (sub_neg.mpr htC)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Continuous linear functional `y ↦ ∫ x, FStar y x ∂μ` on a normed space `Y` induced by a
continuous linear pre-dual operator `FStar : Y →L[ℝ] C(K, ℝ)` and `μ : FiniteMeasure K`. -/
def radonForwardDual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K) : StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∫ x, FStar y x ∂(μ : Measure K)
      map_add' := fun y₁ y₂ ↦ by
        rw [map_add]
        exact integral_add
          ((FStar y₁).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((FStar y₂).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c y ↦ by simp [map_smul, integral_const_mul] }
    (‖FStar‖ * (μ : Measure K).real Set.univ)
    (fun y ↦
      calc ‖∫ x, FStar y x ∂(μ : Measure K)‖
          ≤ ‖FStar y‖ * (μ : Measure K).real Set.univ :=
            norm_integral_le_of_norm_le_const
              (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm (FStar y) x)
        _ ≤ (‖FStar‖ * ‖y‖) * (μ : Measure K).real Set.univ :=
            mul_le_mul_of_nonneg_right (FStar.le_opNorm y) measureReal_nonneg
        _ = ‖FStar‖ * (μ : Measure K).real Set.univ * ‖y‖ := by ring)

@[simp, grind =] theorem radonForwardDual_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K) (y : Y) :
    radonForwardDual FStar μ y = ∫ x, FStar y x ∂(μ : Measure K) := by rfl

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section Complete
variable [CompleteSpace Y]

/-- Forward operator `F : FiniteMeasure K → Y` induced via the Hilbert Riesz representation by a
continuous linear pre-dual operator `FStar : Y →L[ℝ] C(K, ℝ)`. -/
def radonForward (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K) : Y :=
  (InnerProductSpace.toDual ℝ Y).symm (radonForwardDual FStar μ)

/-- Definitional unfolding of `radonForward`. -/
theorem radonForward_def (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K) :
    radonForward FStar μ = (InnerProductSpace.toDual ℝ Y).symm (radonForwardDual FStar μ) := by rfl

@[simp, grind =] theorem inner_radonForward_right (FStar : Y →L[ℝ] C(K, ℝ)) (y : Y)
    (μ : FiniteMeasure K) : ⟪y, radonForward FStar μ⟫_ℝ = ∫ x, FStar y x ∂(μ : Measure K) := by
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_radonForward_left (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K)
    (y : Y) : ⟪radonForward FStar μ, y⟫_ℝ = ∫ x, FStar y x ∂(μ : Measure K) :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem radonForward_zero (FStar : Y →L[ℝ] C(K, ℝ)) : radonForward FStar 0 = 0 :=
  ext_inner_left ℝ fun y ↦ by simp

@[simp, grind =] theorem radonForward_add (FStar : Y →L[ℝ] C(K, ℝ)) (μ ν : FiniteMeasure K) :
    radonForward FStar (μ + ν) = radonForward FStar μ + radonForward FStar ν :=
  ext_inner_left ℝ fun y ↦ by
    rw [inner_radonForward_right, inner_add_right, inner_radonForward_right,
      inner_radonForward_right, FiniteMeasure.toMeasure_add,
      integral_add_measure
        ((FStar y).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((FStar y).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]

@[simp, grind =] theorem radonForward_nnreal_smul (FStar : Y →L[ℝ] C(K, ℝ)) (c : ℝ≥0)
    (μ : FiniteMeasure K) : radonForward FStar (c • μ) = (c : ℝ) • radonForward FStar μ :=
  ext_inner_left ℝ fun y ↦ by
    rw [inner_radonForward_right, inner_smul_right, inner_radonForward_right,
      FiniteMeasure.toMeasure_smul, ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal,
      smul_eq_mul]

/-- Expansion of `radonForward` on `FiniteMeasure.weightedDiracSum` under nonnegative weights. -/
theorem radonForward_weightedDiracSum_of_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) {N : ℕ}
    (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    radonForward FStar (FiniteMeasure.weightedDiracSum x w) =
      ∑ i, w i • radonForward FStar (FiniteMeasure.dirac (x i)) :=
  ext_inner_left ℝ fun y ↦ by
    rw [inner_radonForward_right,
      FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw
        (FStar y).continuous.stronglyMeasurable, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_right, inner_radonForward_right, FiniteMeasure.toMeasure_dirac,
        integral_dirac' _ _ (FStar y).continuous.stronglyMeasurable]

/-- Operator-mass bound `‖radonForward FStar μ‖ ≤ ‖FStar‖ * μ(K)`. -/
theorem norm_radonForward_le (FStar : Y →L[ℝ] C(K, ℝ)) (μ : FiniteMeasure K) :
    ‖radonForward FStar μ‖ ≤ ‖FStar‖ * (μ : Measure K).real Set.univ := by
  rw [radonForward_def, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg FStar) measureReal_nonneg) _

/-- Scaled observation misfit `(1 / σ ^ 2) • (F μ - d)`. -/
def radonMisfit (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) : Y :=
  (1 / σ ^ 2) • (radonForward FStar μ - d)

/-- Definitional unfolding of `radonMisfit`. -/
theorem radonMisfit_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) :
    radonMisfit FStar d σ μ = (1 / σ ^ 2) • (radonForward FStar μ - d) := by rfl

@[simp, grind =] theorem radonMisfit_zero (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) :
    radonMisfit FStar d σ 0 = -(1 / σ ^ 2) • d := by simp [radonMisfit_def]

/-- Continuous dual potential `φ_μ = -FStar (radonMisfit FStar d σ μ) ∈ C(K, ℝ)`. -/
def radonDual (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) : C(K, ℝ) :=
  -FStar (radonMisfit FStar d σ μ)

/-- Definitional unfolding of `radonDual`. -/
theorem radonDual_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) :
    radonDual FStar d σ μ = -FStar (radonMisfit FStar d σ μ) := by rfl

@[grind =] theorem radonDual_apply (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ)
    (μ : FiniteMeasure K) (x : K) :
    radonDual FStar d σ μ x = -FStar (radonMisfit FStar d σ μ) x := by rfl

/-- Quadratic Tikhonov–Radon objective `(1 / (2 * σ ^ 2)) * ‖F μ - d‖ ^ 2 + α * μ(K)`. -/
def radonObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (μ : FiniteMeasure K) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖radonForward FStar μ - d‖ ^ 2 + α * (μ : Measure K).real Set.univ

/-- Definitional unfolding of `radonObjective`. -/
theorem radonObjective_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (μ : FiniteMeasure K) :
    radonObjective FStar d α σ μ =
      (1 / (2 * σ ^ 2)) * ‖radonForward FStar μ - d‖ ^ 2 +
        α * (μ : Measure K).real Set.univ := by rfl

@[simp, grind =] theorem radonObjective_zero (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) :
    radonObjective FStar d α σ 0 = (1 / (2 * σ ^ 2)) * ‖d‖ ^ 2 := by simp [radonObjective_def]

/-- Finite-dimensional active-set intensity objective on candidate nodes `x : Fin N → K`. -/
def activeSetObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) {N : ℕ}
    (x : Fin N → K) (w : Fin N → ℝ) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖∑ i, w i • radonForward FStar (FiniteMeasure.dirac (x i)) - d‖ ^ 2 +
    α * ∑ i, w i

/-- Definitional unfolding of `activeSetObjective`. -/
theorem activeSetObjective_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) {N : ℕ}
    (x : Fin N → K) (w : Fin N → ℝ) : activeSetObjective FStar d α σ x w =
      (1 / (2 * σ ^ 2)) * ‖∑ i, w i • radonForward FStar (FiniteMeasure.dirac (x i)) - d‖ ^ 2 +
        α * ∑ i, w i := by rfl

@[simp, grind =] theorem activeSetObjective_zero (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    {N : ℕ} (x : Fin N → K) : activeSetObjective FStar d α σ x 0 = (1 / (2 * σ ^ 2)) * ‖d‖ ^ 2 := by
  simp [activeSetObjective_def]

/-- On the nonnegative orthant `∀ i, 0 ≤ w i`, `activeSetObjective` agrees with `radonObjective` on
`FiniteMeasure.weightedDiracSum x w`. -/
@[grind =] theorem activeSetObjective_eq_radonObjective_of_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ : ℝ) {N : ℕ} (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    activeSetObjective FStar d α σ x w =
      radonObjective FStar d α σ (FiniteMeasure.weightedDiracSum x w) := by
  rw [activeSetObjective_def, radonObjective_def,
    radonForward_weightedDiracSum_of_nonneg FStar x hw,
    FiniteMeasure.real_univ_weightedDiracSum_of_nonneg x hw]

/-- **Exact quadratic-duality difference identity**: for `σ ≠ 0` and all `μ, ν : FiniteMeasure K`,
`J(μ) - J(ν)` splits into `(1 / (2 * σ ^ 2)) * ‖F μ - F ν‖ ^ 2` plus
`∫ (α - φ_ν) dμ - ∫ (α - φ_ν) dν`. -/
theorem radonObjective_sub_eq (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (μ ν : FiniteMeasure K) :
    radonObjective FStar d α σ μ - radonObjective FStar d α σ ν =
      (1 / (2 * σ ^ 2)) * ‖radonForward FStar μ - radonForward FStar ν‖ ^ 2 +
        ∫ x, (α - radonDual FStar d σ ν x) ∂(μ : Measure K) -
        ∫ x, (α - radonDual FStar d σ ν x) ∂(ν : Measure K) := by
  set u := radonForward FStar μ; set v := radonForward FStar ν
  have hnorm_diff : ‖u - d‖ ^ 2 - ‖v - d‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * ⟪v - d, u - v⟫_ℝ := by
    rw [show u - d = (v - d) + (u - v) by abel, norm_add_sq_real]; ring
  have hquad : (1 / (2 * σ ^ 2)) * ‖u - d‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖v - d‖ ^ 2 =
      (1 / (2 * σ ^ 2)) * ‖u - v‖ ^ 2 + ⟪radonMisfit FStar d σ ν, u⟫_ℝ -
        ⟪radonMisfit FStar d σ ν, v⟫_ℝ := by
    rw [radonMisfit_def, real_inner_smul_left, real_inner_smul_left,
      show (1 / (2 * σ ^ 2)) * ‖u - d‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖v - d‖ ^ 2 =
        (1 / (2 * σ ^ 2)) * (‖u - d‖ ^ 2 - ‖v - d‖ ^ 2) by ring, hnorm_diff, inner_sub_right]
    field_simp [hσ]; ring
  have hint_pair (τ : FiniteMeasure K) :
      ⟪radonMisfit FStar d σ ν, radonForward FStar τ⟫_ℝ + α * (τ : Measure K).real Set.univ =
        ∫ x, (α - radonDual FStar d σ ν x) ∂(τ : Measure K) := by
    have hfn : (fun x : K ↦ α - radonDual FStar d σ ν x) =
        fun x ↦ α + FStar (radonMisfit FStar d σ ν) x := funext fun x ↦ sub_neg_eq_add _ _
    have hint_f : Integrable (FStar (radonMisfit FStar d σ ν)) (τ : Measure K) :=
      (FStar (radonMisfit FStar d σ ν)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hfn, integral_add (integrable_const α) hint_f, integral_const, smul_eq_mul,
      inner_radonForward_right]; ring
  calc radonObjective FStar d α σ μ - radonObjective FStar d α σ ν
      = ((1 / (2 * σ ^ 2)) * ‖u - d‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖v - d‖ ^ 2) +
          (α * (μ : Measure K).real Set.univ - α * (ν : Measure K).real Set.univ) := by
          rw [radonObjective_def, radonObjective_def]; ring
    _ = (1 / (2 * σ ^ 2)) * ‖u - v‖ ^ 2 +
          ∫ x, (α - radonDual FStar d σ ν x) ∂(μ : Measure K) -
          ∫ x, (α - radonDual FStar d σ ν x) ∂(ν : Measure K) := by
          rw [hquad, ← hint_pair μ, ← hint_pair ν]; ring

/-- For `0 < α`, the finite-dimensional active-set objective `activeSetObjective FStar d α σ x`
attains its global minimum over the nonnegative orthant `{w : Fin N → ℝ | ∀ i, 0 ≤ w i}`. -/
theorem exists_isMinOn_activeSetObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 < α)
    (σ : ℝ) {N : ℕ} (x : Fin N → K) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧
      IsMinOn (activeSetObjective FStar d α σ x) {w | ∀ i, 0 ≤ w i} w := by
  let Jx := activeSetObjective FStar d α σ x; let M : ℝ := Jx 0 / α
  have hJ0_nonneg : 0 ≤ Jx 0 := by dsimp [Jx]; rw [activeSetObjective_zero]; positivity
  have hM_nonneg : 0 ≤ M := div_nonneg hJ0_nonneg hα.le
  let box : Set (Fin N → ℝ) := Set.Icc 0 (fun _ ↦ M)
  have hcont : Continuous Jx :=
    (continuous_const.mul (((continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).smul continuous_const).sub continuous_const).norm.pow 2)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i))
  obtain ⟨w, hw_mem, hw_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr fun _ ↦ hM_nonneg⟩ hcont.continuousOn
  have hw_le_zero : Jx w ≤ Jx 0 := hw_min (left_mem_Icc.mpr fun _ ↦ hM_nonneg)
  refine ⟨w, hw_mem.1, fun w' hw' ↦ ?_⟩
  by_cases hw'_box : w' ∈ box
  · exact hw_min hw'_box
  · have hex : ∃ i₀ : Fin N, M < w' i₀ := by by_contra! hall; exact hw'_box ⟨hw', hall⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum : w' i₀ ≤ ∑ i, w' i := Finset.single_le_sum (fun i _ ↦ hw' i) (Finset.mem_univ i₀)
    have hquad_nonneg : 0 ≤ (1 / (2 * σ ^ 2)) *
        ‖∑ i, w' i • radonForward FStar (FiniteMeasure.dirac (x i)) - d‖ ^ 2 := by positivity
    refine hw_le_zero.trans (le_of_lt ?_)
    rw [← mul_div_cancel₀ (Jx 0) hα.ne']
    change α * M < (1 / (2 * σ ^ 2)) *
      ‖∑ i, w' i • radonForward FStar (FiniteMeasure.dirac (x i)) - d‖ ^ 2 + α * ∑ i, w' i
    linarith [mul_lt_mul_of_pos_left hi₀ hα, mul_le_mul_of_nonneg_left hsum hα.le]

/-- **Karush–Kuhn–Tucker characterization for the active-set intensity problem**: for `σ ≠ 0` and
`∀ i, 0 ≤ w i`, `w` minimizes `activeSetObjective FStar d α σ x` over `{w' | ∀ i, 0 ≤ w' i}` if and
only if `φ = radonDual FStar d σ (weightedDiracSum x w)` satisfies `φ (x i) ≤ α` for all `i` and
`φ (x i) = α` whenever `0 < w i`. -/
theorem isMinOn_activeSetObjective_iff_dual (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α : ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) {N : ℕ} (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsMinOn (activeSetObjective FStar d α σ x) {w' | ∀ i, 0 ≤ w' i} w ↔
      (∀ i, radonDual FStar d σ (FiniteMeasure.weightedDiracSum x w) (x i) ≤ α) ∧
        (∀ i, 0 < w i → radonDual FStar d σ (FiniteMeasure.weightedDiracSum x w) (x i) = α) := by
  let μ := FiniteMeasure.weightedDiracSum x w; let φ := radonDual FStar d σ μ
  let g : Fin N → Y := fun i ↦ radonForward FStar (FiniteMeasure.dirac (x i))
  have hcont : StronglyMeasurable fun z : K ↦ α - φ z :=
    (Continuous.sub continuous_const φ.continuous).stronglyMeasurable
  have hdiff (w' : Fin N → ℝ) (hw' : ∀ i, 0 ≤ w' i) :
      activeSetObjective FStar d α σ x w' - activeSetObjective FStar d α σ x w =
        (1 / (2 * σ ^ 2)) * ‖∑ j, (w' j - w j) • g j‖ ^ 2 +
          ∑ j, (w' j - w j) * (α - φ (x j)) := by
    rw [activeSetObjective_eq_radonObjective_of_nonneg FStar d α σ x hw',
      activeSetObjective_eq_radonObjective_of_nonneg FStar d α σ x hw,
      radonObjective_sub_eq FStar d α hσ (FiniteMeasure.weightedDiracSum x w') μ,
      FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw' hcont,
      FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw hcont,
      radonForward_weightedDiracSum_of_nonneg FStar x hw',
      radonForward_weightedDiracSum_of_nonneg FStar x hw]
    have hvec : (∑ j, w' j • g j) - (∑ j, w j • g j) = ∑ j, (w' j - w j) • g j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    have hscal : (∑ j, w' j * (α - φ (x j))) - (∑ j, w j * (α - φ (x j))) =
        ∑ j, (w' j - w j) * (α - φ (x j)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec]; linarith [hscal]
  constructor
  · intro hmin
    have hpert (i : Fin N) (s : ℝ) (hws : 0 ≤ w i + s) :
        0 ≤ s ^ 2 * ((1 / (2 * σ ^ 2)) * ‖g i‖ ^ 2) + s * (α - φ (x i)) := by
      let w' : Fin N → ℝ := fun j ↦ w j + if j = i then s else 0
      have hw' : ∀ j, 0 ≤ w' j := fun j ↦ by
        dsimp [w']; split_ifs with hji
        · subst hji; exact hws
        · linarith [hw j]
      have hle : activeSetObjective FStar d α σ x w ≤ activeSetObjective FStar d α σ x w' :=
        hmin hw'
      have hstep := hdiff w' hw'
      have hsub_w (j : Fin N) : w' j - w j = if j = i then s else 0 := by dsimp [w']; ring
      have hvec_s : (∑ j, (w' j - w j) • g j) = s • g i := by
        simp_rw [hsub_w, ite_smul, zero_smul]; simp
      have hsum_s : (∑ j, (w' j - w j) * (α - φ (x j))) = s * (α - φ (x i)) := by
        simp_rw [hsub_w, ite_mul, zero_mul]; simp
      rw [hvec_s, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsum_s] at hstep; linarith
    have hle_all (i : Fin N) : φ (x i) ≤ α := by
      by_contra! hgt
      set δ := φ (x i) - α; set C := (1 / (2 * σ ^ 2)) * ‖g i‖ ^ 2
      set t := δ / (2 * (C + 1))
      have ht : 0 < t := div_pos (sub_pos.mpr hgt) (by positivity)
      have hp := hpert i t (add_nonneg (hw i) ht.le)
      have hneg := quad_pert_neg (by positivity) (sub_pos.mpr hgt) ht le_rfl
      linarith [show t ^ 2 * C + t * (α - φ (x i)) = t ^ 2 * C - t * δ by dsimp [δ]; ring]
    refine ⟨hle_all, fun i hwi ↦ le_antisymm (hle_all i) ?_⟩
    by_contra! hlt
    set δ := α - φ (x i); set C := (1 / (2 * σ ^ 2)) * ‖g i‖ ^ 2
    set t := min (w i) (δ / (2 * (C + 1)))
    have ht : 0 < t := lt_min hwi (div_pos (sub_pos.mpr hlt) (by positivity))
    have hp := hpert i (-t) (by linarith [min_le_left (w i) (δ / (2 * (C + 1)))])
    have hneg := quad_pert_neg (by positivity) (sub_pos.mpr hlt) ht (min_le_right _ _)
    linarith [show (-t) ^ 2 * C + (-t) * (α - φ (x i)) = t ^ 2 * C - t * δ by dsimp [δ]; ring]
  · rintro ⟨hle, heq⟩ w' hw'
    have hstep := hdiff w' hw'
    have hquad_nn : 0 ≤ (1 / (2 * σ ^ 2)) * ‖∑ j, (w' j - w j) • g j‖ ^ 2 := by positivity
    have hsum_nn : 0 ≤ ∑ j, (w' j - w j) * (α - φ (x j)) :=
      Finset.sum_nonneg fun j _ ↦ by
        rcases eq_or_lt_of_le (hw j) with hwj0 | hwj_pos
        · rw [← hwj0, sub_zero]; exact mul_nonneg (hw' j) (sub_nonneg.mpr (hle j))
        · rw [heq j hwj_pos, sub_self, mul_zero]
    change activeSetObjective FStar d α σ x w ≤ activeSetObjective FStar d α σ x w'
    linarith

/-- At any nonnegative minimizer `w` of `activeSetObjective FStar d α σ x` (`σ ≠ 0`), the
complementarity integral `∫ (α - φ_μ) dμ` vanishes identically. -/
theorem integral_sub_radonDual_eq_zero_of_isMinOn_activeSetObjective
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (x : Fin N → K)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (activeSetObjective FStar d α σ x) {w' | ∀ i, 0 ≤ w' i} w) :
    ∫ z, (α - radonDual FStar d σ (FiniteMeasure.weightedDiracSum x w) z)
        ∂(FiniteMeasure.weightedDiracSum x w : Measure K) = 0 := by
  obtain ⟨_, heq⟩ := (isMinOn_activeSetObjective_iff_dual FStar d α hσ x hw).mp hmin
  let φ := radonDual FStar d σ (FiniteMeasure.weightedDiracSum x w)
  have hcont : StronglyMeasurable fun z : K ↦ α - φ z :=
    (Continuous.sub continuous_const φ.continuous).stronglyMeasurable
  rw [FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw hcont]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hw i) with hwi0 | hwi_pos
  · rw [← hwi0, zero_mul]
  · rw [heq i hwi_pos, sub_self, mul_zero]

end Complete

section FiniteDimensional
variable [FiniteDimensional ℝ Y]

/-- When `Y` is finite-dimensional, `radonForward FStar : FiniteMeasure K → Y` is continuous with
respect to the narrow (weak*) topology on `FiniteMeasure K`. -/
theorem continuous_radonForward (FStar : Y →L[ℝ] C(K, ℝ)) :
    Continuous (radonForward FStar) := by
  let b := stdOrthonormalBasis ℝ Y
  have hexp : radonForward FStar =
      fun μ : FiniteMeasure K ↦ ∑ i, (∫ x, FStar (b i) x ∂(μ : Measure K)) • b i := by
    ext μ : 1
    conv_lhs => rw [← b.sum_repr' (radonForward FStar μ)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_radonForward_right]
  rw [hexp]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (FiniteMeasure.continuous_integral_continuousMap (FStar (b i))).smul continuous_const

/-- When `Y` is finite-dimensional, the point-source response curve
`x ↦ radonForward FStar (FiniteMeasure.dirac x)` is continuous from `K` to `Y`. -/
theorem continuous_radonForward_dirac (FStar : Y →L[ℝ] C(K, ℝ)) :
    Continuous (fun x : K ↦ radonForward FStar (FiniteMeasure.dirac x)) :=
  (continuous_radonForward FStar).comp FiniteMeasure.continuous_dirac

end FiniteDimensional
end HilbertForward
end Optimization
end PaperLib
