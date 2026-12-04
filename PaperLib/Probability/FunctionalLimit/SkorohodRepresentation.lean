module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.FunctionalLimit.DyadicInterleaving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Skorohod Representation Theorem on the Unit Interval

This module proves Skorohod's representation theorem on `(0, 1)` and `[0, 1]` endowed with
Lebesgue measure for Borel probability measures on a Polish space `X`:

1. **Canonical realization (`MeasureTheory.ProbabilityMeasure.skorohodRep`)**: for every Borel
   probability measure `μ` on a complete separable metric space `X`, we construct a Borel
   measurable map `μ.skorohodRep : ℝ → X` whose pushforward under
   `volume.restrict (Set.Ioo 0 1)` equals `(μ : Measure X)`.
2. **Almost-sure convergence
   (`MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto`)**:
   whenever `μs n → μ` weakly in `ProbabilityMeasure X`, we have
   `(μs n).skorohodRep t → μ.skorohodRep t` for Lebesgue-almost every `t ∈ (0, 1)`.
3. **Closed unit-interval formulation
   (`MeasureTheory.exists_skorohodRepresentation_unitInterval`)**:
   every weakly convergent sequence `μs n → μ` in `ProbabilityMeasure X` admits Borel measurable
   representatives `ξ n, ξ₀ : ℝ → X` on `Set.Icc (0 : ℝ) 1` with laws `μs n` and `μ` under
   `volume.restrict (Set.Icc 0 1)` such that `ξ n t → ξ₀ t` almost everywhere on `[0, 1]`.
4. **Dirac witnesses**: for a point mass `⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩`,
   `skorohodRep` is identically equal to `c`, yielding an explicit witness for
   `dirac (1 / (n + 1 : ℝ))` converging to `dirac (0 : ℝ)` on `ℝ`.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.skorohodRep`: canonical unit-interval Skorohod representative
  of a Borel probability measure on a Polish space.
* `MeasureTheory.ProbabilityMeasure.measurable_skorohodRep`: Borel measurability of `skorohodRep μ`.
* `MeasureTheory.ProbabilityMeasure.map_skorohodRep_volume_Ioo`: pushforward identity
  `(volume.restrict (Set.Ioo (0 : ℝ) 1)).map (skorohodRep μ) = (μ : Measure X)`.
* `MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto`: almost-sure convergence
  `skorohodRep (μs n) t → skorohodRep μ t` on `(0, 1)` from weak convergence `μs n → μ`.
* `MeasureTheory.exists_skorohodRepresentation_unitInterval`: existential Skorohod representation
  on `Set.Icc (0 : ℝ) 1`.
* `MeasureTheory.ProbabilityMeasure.skorohodRep_dirac`,
  `MeasureTheory.ProbabilityMeasure.skorohodRep_dirac_ae_eq`,
  `MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_dirac_inv_nat`: concrete Dirac
  witnesses on general Polish spaces and on `ℝ`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Randomized-radius dyadic partitions on a Polish space -/

section PartitionTree

private noncomputable def dyadicRad (u : ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 2) * (1 + u)

private lemma one_div_two_pow_lt_dyadicRad {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (1 / 2 : ℝ) ^ (m + 2) < dyadicRad u m := by
  unfold dyadicRad
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < 1 + u by linarith [hu.1]) hpos]

private lemma dyadicRad_lt_one_div_two_pow {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    dyadicRad u m < (1 / 2 : ℝ) ^ (m + 1) := by
  unfold dyadicRad
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  calc (1 / 2 : ℝ) ^ (m + 2) * (1 + u)
      < (1 / 2 : ℝ) ^ (m + 2) * 2 := mul_lt_mul_of_pos_left (by linarith [hu.2]) hpos
    _ = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private noncomputable def ballAt {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m j : ℕ) : Set X :=
  Metric.ball (@TopologicalSpace.denseSeq X _ _ hX j) (dyadicRad u m)

private noncomputable def levelCell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m j : ℕ) : Set X :=
  disjointed (ballAt hX u m) j

private lemma measurableSet_levelCell {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (hX : Nonempty X) (u : ℝ) (m j : ℕ) :
    MeasurableSet (levelCell hX u m j) :=
  MeasurableSet.disjointed (fun _ ↦ Metric.isOpen_ball.measurableSet) j

private lemma pairwise_disjoint_levelCell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (levelCell hX u m)) :=
  disjoint_disjointed _

private lemma iUnion_levelCell_eq_univ {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (⋃ j : ℕ, levelCell hX u m j) = Set.univ := by
  simp only [levelCell, iUnion_disjointed]; ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, ballAt, Metric.mem_ball]
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (@TopologicalSpace.denseRange_denseSeq X _ _ hX)
    x ((1 / 2 : ℝ) ^ (m + 2)) (by positivity)
  exact ⟨j, lt_trans hj (one_div_two_pow_lt_dyadicRad hu m)⟩

private lemma dist_lt_of_mem_levelCell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {m j : ℕ} {x y : X}
    (hx : x ∈ levelCell hX u m j) (hy : y ∈ levelCell hX u m j) :
    dist x y < (1 / 2 : ℝ) ^ m := by
  have hx' : x ∈ ballAt hX u m j := disjointed_subset (ballAt hX u m) j hx
  have hy' : y ∈ ballAt hX u m j := disjointed_subset (ballAt hX u m) j hy
  rw [ballAt, Metric.mem_ball] at hx' hy'
  calc dist x y
      ≤ dist x (@TopologicalSpace.denseSeq X _ _ hX j) +
          dist (@TopologicalSpace.denseSeq X _ _ hX j) y := dist_triangle _ _ _
    _ = dist x (@TopologicalSpace.denseSeq X _ _ hX j) +
          dist y (@TopologicalSpace.denseSeq X _ _ hX j) := by rw [dist_comm y]
    _ < dyadicRad u m + dyadicRad u m := add_lt_add hx' hy'
    _ < (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) :=
        add_lt_add (dyadicRad_lt_one_div_two_pow hu m) (dyadicRad_lt_one_div_two_pow hu m)
    _ = (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring

private lemma frontier_levelCell_subset {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m j : ℕ) :
    frontier (levelCell hX u m j) ⊆
      ⋃ k ∈ Finset.range (j + 1), frontier (ballAt hX u m k) := by
  have hdisj_eq : levelCell hX u m j =
      ballAt hX u m j \ ⋃ k ∈ Finset.range j, ballAt hX u m k := by
    ext x
    simp only [levelCell, disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
  have hfront_fin : frontier (⋃ k ∈ Finset.range j, ballAt hX u m k) ⊆
      ⋃ k ∈ Finset.range j, frontier (ballAt hX u m k) :=
    (Finset.range j).frontier_biUnion_subset (ballAt hX u m)
  have hsub : frontier (levelCell hX u m j) ⊆
      frontier (ballAt hX u m j) ∪ frontier (⋃ k ∈ Finset.range j, ballAt hX u m k) := by
    rw [hdisj_eq, Set.sdiff_eq]
    intro x hx
    have h := frontier_inter_subset (ballAt hX u m j)
      (⋃ k ∈ Finset.range j, ballAt hX u m k)ᶜ hx
    rw [frontier_compl] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  refine hsub.trans ((Set.union_subset_union_right _ hfront_fin).trans ?_)
  simp [Finset.range_add_one]

private lemma frontier_ballAt_subset_sphere {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m k : ℕ) :
    frontier (ballAt hX u m k) ⊆
      {x : X | dist x (@TopologicalSpace.denseSeq X _ _ hX k) = dyadicRad u m} := by
  intro x hx
  have hcl : x ∈ Metric.closedBall (@TopologicalSpace.denseSeq X _ _ hX k) (dyadicRad u m) :=
    Metric.closure_ball_subset_closedBall hx.1
  have hnot : x ∉ ballAt hX u m k := by
    simpa [ballAt, Metric.isOpen_ball.interior_eq] using hx.2
  rw [Metric.mem_closedBall] at hcl; rw [ballAt, Metric.mem_ball, not_lt] at hnot
  exact le_antisymm hcl hnot

private noncomputable def goodRadiusSet {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] (μ : ProbabilityMeasure X) : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 ∩ ⋂ (m : ℕ) (k : ℕ),
    {u : ℝ | (μ : Measure X)
      {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty k) = dyadicRad u m} = 0}

private lemma measurableSet_goodRadiusSet {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    MeasurableSet (goodRadiusSet μ) := by
  refine measurableSet_Ioo.inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun k ↦ ?_)
  let c : X := @TopologicalSpace.denseSeq X _ _ μ.nonempty k
  have hcl_meas : Measurable fun u : ℝ ↦ (μ : Measure X) (Metric.closedBall c (dyadicRad u m)) :=
    measurable_measure_prodMk_left (ν := (μ : Measure X))
      (isClosed_le (continuous_snd.dist continuous_const)
        (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have hop_meas : Measurable fun u : ℝ ↦ (μ : Measure X) (Metric.ball c (dyadicRad u m)) :=
    measurable_measure_prodMk_left (ν := (μ : Measure X))
      (isOpen_lt (continuous_snd.dist continuous_const)
        (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have heq_set : {u : ℝ | (μ : Measure X) {x : X | dist x c = dyadicRad u m} = 0} =
      {u : ℝ | (μ : Measure X) (Metric.closedBall c (dyadicRad u m)) =
        (μ : Measure X) (Metric.ball c (dyadicRad u m))} := by
    refine Set.ext fun u ↦ ?_
    have hsphere : {x : X | dist x c = dyadicRad u m} =
        Metric.closedBall c (dyadicRad u m) \ Metric.ball c (dyadicRad u m) := by ext x; simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsphere,
      measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
        (measure_ne_top _ _), tsub_eq_zero_iff_le]
    exact ⟨fun h ↦ le_antisymm h (measure_mono Metric.ball_subset_closedBall), fun h ↦ h.le⟩
  rw [heq_set]; exact measurableSet_eq_fun hcl_meas hop_meas

private lemma ae_mem_goodRadiusSet {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u ∈ goodRadiusSet μ := by
  have hmk : ∀ (m k : ℕ), ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (μ : Measure X)
        {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty k) = dyadicRad u m} = 0 := by
    intro m k
    let S : Set.Ioo (0 : ℝ) 1 → Set X := fun u ↦
      {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty k) = dyadicRad u.1 m}
    have hS_meas : ∀ u : Set.Ioo (0 : ℝ) 1, MeasurableSet (S u) := fun _ ↦
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro u v huv; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro x hxu hxv
      have hrad : dyadicRad u.1 m = dyadicRad v.1 m := hxu.symm.trans hxv
      unfold dyadicRad at hrad
      have hpos : (1 / 2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
      exact huv (Subtype.ext (by have := mul_left_cancel₀ hpos hrad; linarith))
    have hcnt : {u : Set.Ioo (0 : ℝ) 1 | (μ : Measure X) (S u) ≠ 0}.Countable := by
      simpa [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion hS_meas hS_disj
    have hnull_img :
        volume (Subtype.val '' {u : Set.Ioo (0 : ℝ) 1 | (μ : Measure X) (S u) ≠ 0}) = 0 :=
      (hcnt.image Subtype.val).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hnull_img] with u hu huIoo
    by_contra hne; exact hu ⟨⟨u, huIoo⟩, hne, rfl⟩
  have hall : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ (m k : ℕ), (μ : Measure X)
        {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty k) = dyadicRad u m} = 0 := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; exact hmk m
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hall] with u huIoo hu_null
  exact ⟨huIoo, Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mpr fun k ↦ hu_null m k⟩

private lemma forall_measure_frontier_levelCell_eq_zero_of_mem_goodRadiusSet {X : Type*}
    [MetricSpace X] [SeparableSpace X] [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {u : ℝ} (hu : u ∈ goodRadiusSet μ) (m j : ℕ) :
    (μ : Measure X) (frontier (levelCell μ.nonempty u m j)) = 0 := by
  have hu_sphere : ∀ k, (μ : Measure X) (frontier (ballAt μ.nonempty u m k)) = 0 := fun k ↦
    le_antisymm ((measure_mono (frontier_ballAt_subset_sphere μ.nonempty u m k)).trans
      (le_of_eq (Set.mem_iInter.mp (Set.mem_iInter.mp hu.2 m) k))) bot_le
  exact le_antisymm ((measure_mono (frontier_levelCell_subset μ.nonempty u m j)).trans
    ((measure_biUnion_finset_le _ _).trans (by simp [hu_sphere]))) bot_le

private noncomputable def cell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m : ℕ) (w : Fin (m + 1) → ℕ) : Set X :=
  ⋂ l : Fin (m + 1), levelCell hX u l.1 (w l)

private lemma measurableSet_cell {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (hX : Nonempty X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) : MeasurableSet (cell hX u m w) :=
  MeasurableSet.iInter fun l ↦ measurableSet_levelCell hX u l.1 (w l)

private lemma pairwise_disjoint_cell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (cell hX u m)) := by
  intro w₁ w₂ hw; dsimp [Function.onFun]
  have hex : ∃ l : Fin (m + 1), w₁ l ≠ w₂ l := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨l, hl⟩ := hex
  exact (pairwise_disjoint_levelCell hX u l.1 hl).mono
    (Set.iInter_subset _ l) (Set.iInter_subset _ l)

private lemma iUnion_cell_eq_univ {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (⋃ w : Fin (m + 1) → ℕ, cell hX u m w) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, cell, Set.mem_iInter, Set.mem_univ, iff_true]
  have hex : ∀ l : Fin (m + 1), ∃ j : ℕ, x ∈ levelCell hX u l.1 j := fun l ↦
    Set.mem_iUnion.mp (by rw [iUnion_levelCell_eq_univ hX hu l.1]; exact Set.mem_univ x)
  choose w hw using hex; exact ⟨w, hw⟩

private lemma cell_succ_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (m : ℕ) (w : Fin (m + 1) → ℕ) (j : ℕ) :
    cell hX u (m + 1) (Fin.snoc w j) = cell hX u m w ∩ levelCell hX u (m + 1) j := by
  ext x; simp only [cell, Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun l ↦ by simpa [Fin.snoc_castSucc] using h l.castSucc,
    by simpa [Fin.snoc_last] using h (Fin.last (m + 1))⟩, fun ⟨hw, hj⟩ l ↦ ?_⟩
  refine Fin.lastCases (by simpa [Fin.snoc_last] using hj)
    (fun i ↦ by simpa [Fin.snoc_castSucc] using hw i) l

private lemma iUnion_cell_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : Fin (m + 1) → ℕ) :
    (⋃ j : ℕ, cell hX u (m + 1) (Fin.snoc w j)) = cell hX u m w := by
  simp_rw [cell_succ_snoc]
  rw [← Set.inter_iUnion, iUnion_levelCell_eq_univ hX hu (m + 1), Set.inter_univ]

private lemma dist_lt_of_mem_cell {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} {w : Fin (m + 1) → ℕ}
    {x y : X} (hx : x ∈ cell hX u m w) (hy : y ∈ cell hX u m w) :
    dist x y < (1 / 2 : ℝ) ^ m :=
  dist_lt_of_mem_levelCell hX hu (Set.mem_iInter.mp hx (Fin.last m))
    (Set.mem_iInter.mp hy (Fin.last m))

private lemma measure_frontier_cell_eq_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] (μ : ProbabilityMeasure X) {u : ℝ}
    (hu : ∀ l j, (μ : Measure X) (frontier (levelCell μ.nonempty u l j)) = 0)
    (m : ℕ) (w : Fin (m + 1) → ℕ) :
    (μ : Measure X) (frontier (cell μ.nonempty u m w)) = 0 := by
  have hfront : ∀ F : Finset (Fin (m + 1)),
      frontier (⋂ l ∈ F, levelCell μ.nonempty u l.1 (w l)) ⊆
        ⋃ l ∈ F, frontier (levelCell μ.nonempty u l.1 (w l)) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.iUnion_iUnion_eq_or_left]
      grind [frontier_inter_subset]
  have heq : cell μ.nonempty u m w = ⋂ l ∈ (Finset.univ : Finset (Fin (m + 1))),
      levelCell μ.nonempty u l.1 (w l) := by simp [cell]
  rw [heq]
  exact le_antisymm ((measure_mono (hfront Finset.univ)).trans
    ((measure_biUnion_finset_le _ _).trans (by simp [hu]))) bot_le

private lemma measurable_measureReal_cell {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (m : ℕ)
    (w : Fin (m + 1) → ℕ) :
    Measurable fun u : ℝ ↦ (ν : Measure X).real (cell ν.nonempty u m w) := by
  have hball : ∀ (l j : ℕ), MeasurableSet {p : ℝ × X | p.2 ∈ ballAt ν.nonempty p.1 l j} := fun _ _ ↦
    (isOpen_lt (continuous_snd.dist continuous_const)
      (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have hlevel : ∀ (l j : ℕ), MeasurableSet {p : ℝ × X | p.2 ∈ levelCell ν.nonempty p.1 l j} := by
    intro l j
    have heq : {p : ℝ × X | p.2 ∈ levelCell ν.nonempty p.1 l j} =
        disjointed (fun k ↦ {p : ℝ × X | p.2 ∈ ballAt ν.nonempty p.1 l k}) j := by
      ext ⟨u, x⟩
      simp [levelCell, disjointed_eq_inter_compl]
    rw [heq]; exact MeasurableSet.disjointed (hball l) j
  have hcell : MeasurableSet {p : ℝ × X | p.2 ∈ cell ν.nonempty p.1 m w} := by
    have heq : {p : ℝ × X | p.2 ∈ cell ν.nonempty p.1 m w} =
        ⋂ l : Fin (m + 1), {p : ℝ × X | p.2 ∈ levelCell ν.nonempty p.1 l.1 (w l)} := by
      ext ⟨u, x⟩; simp [cell]
    rw [heq]; exact MeasurableSet.iInter fun l ↦ hlevel l.1 (w l)
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν := (ν : Measure X)) hcell)

end PartitionTree

/-! ### Inductive interval subdivision of `[0, 1)` -/

section IntervalSubdivision

private lemma iUnion_Ico_partialSum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {L : ℝ} (hL : HasSum a L)
    (base : ℝ) :
    (⋃ j : ℕ, Set.Ico (base + ∑ k ∈ Finset.range j, a k)
      (base + ∑ k ∈ Finset.range (j + 1), a k)) = Set.Ico base (base + L) := by
  ext v; simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨j, hv1, hv2⟩
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range j, a k := Finset.sum_nonneg fun k _ ↦ ha k
    have hsum_le : ∑ k ∈ Finset.range (j + 1), a k ≤ L := by
      rw [← hL.tsum_eq]; exact hL.summable.sum_le_tsum _ fun k _ ↦ ha k
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv1, hv2⟩
    have hex : ∃ N : ℕ, v - base < ∑ k ∈ Finset.range N, a k :=
      ((tendsto_order.mp hL.tendsto_sum_nat).1 (v - base) (by linarith)).exists
    classical
    let N : ℕ := Nat.find hex
    have hN : v - base < ∑ k ∈ Finset.range N, a k := Nat.find_spec hex
    have hN0 : N ≠ 0 := by intro h0; simp [h0] at hN; linarith
    obtain ⟨j, hjN⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    rw [hjN] at hN
    have hj : ¬ v - base < ∑ k ∈ Finset.range j, a k := Nat.find_min hex (show j < N by omega)
    push Not at hj; exact ⟨j, by linarith, by linarith⟩

private lemma pairwise_disjoint_Ico_partialSum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (base : ℝ) :
    Pairwise (Function.onFun Disjoint fun j : ℕ ↦
      Set.Ico (base + ∑ k ∈ Finset.range j, a k) (base + ∑ k ∈ Finset.range (j + 1), a k)) := by
  have hmono : Monotone fun j : ℕ ↦ base + ∑ k ∈ Finset.range j, a k := fun _ _ hij ↦ by
    dsimp only; gcongr; exact fun _ _ _ ↦ ha _
  intro i j hij; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro v hvi hvj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle := hmono (Nat.succ_le_of_lt hlt); linarith [hvi.2, hvj.1]
  · exact hij rfl
  · have hle := hmono (Nat.succ_le_of_lt hgt); linarith [hvj.2, hvi.1]

private noncomputable def leftEnd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) :
    (m : ℕ) → (Fin (m + 1) → ℕ) → ℝ
  | 0 => fun w ↦ ∑ k ∈ Finset.range (w 0), (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ k))
  | m + 1 => fun w ↦ leftEnd ν u m (Fin.init w) +
      ∑ k ∈ Finset.range (w (Fin.last (m + 1))),
        (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc (Fin.init w) k))

private noncomputable def rightEnd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) : ℝ :=
  leftEnd ν u m w + (ν : Measure X).real (cell ν.nonempty u m w)

private noncomputable def cellIco {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) : Set ℝ :=
  Set.Ico (leftEnd ν u m w) (rightEnd ν u m w)

private lemma rightEnd_zero_eq_sum {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (j : ℕ) :
    rightEnd ν u 0 (fun _ ↦ j) =
      ∑ k ∈ Finset.range (j + 1), (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ k)) := by
  simp [rightEnd, leftEnd, Finset.sum_range_succ]

private lemma leftEnd_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) (j : ℕ) :
    leftEnd ν u (m + 1) (Fin.snoc w j) =
      leftEnd ν u m w +
        ∑ k ∈ Finset.range j, (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k)) := by
  simp [leftEnd, Fin.init_snoc, Fin.snoc_last]

private lemma rightEnd_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) (j : ℕ) :
    rightEnd ν u (m + 1) (Fin.snoc w j) =
      leftEnd ν u m w +
        ∑ k ∈ Finset.range (j + 1),
          (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k)) := by
  rw [rightEnd, leftEnd_snoc, Finset.sum_range_succ]; ring

private lemma hasSum_measureReal_iUnion_nat {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) {E : ℕ → Set X} (hmeas : ∀ j, MeasurableSet (E j))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    HasSum (fun j : ℕ ↦ (ν : Measure X).real (E j)) ((ν : Measure X).real (⋃ j, E j)) := by
  have hsum_enn : HasSum (fun j : ℕ ↦ (ν : Measure X) (E j)) ((ν : Measure X) (⋃ j, E j)) := by
    rw [measure_iUnion hdisj hmeas]
    exact (CompleteLattice.summable (f := fun j ↦ (ν : Measure X) (E j))).hasSum
  have hsumm : Summable fun j : ℕ ↦ (ν : Measure X).real (E j) :=
    ENNReal.summable_toReal (by rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _)
  convert hsumm.hasSum
  rw [Measure.real, ← hsum_enn.tsum_eq, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  rfl

private lemma hasSum_measureReal_cell_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ j))) 1 := by
  have huniv : (⋃ j : ℕ, cell ν.nonempty u 0 (fun _ ↦ j)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, cell, Set.mem_iInter, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
      (by rw [iUnion_levelCell_eq_univ ν.nonempty hu 0]; exact Set.mem_univ x)
    refine ⟨j, fun l ↦ ?_⟩; fin_cases l; exact hj
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ cell ν.nonempty u 0 (fun _ ↦ j)) :=
    fun _ _ hij ↦ pairwise_disjoint_cell ν.nonempty u 0 (fun h ↦ hij (congrFun h 0))
  simpa [huniv] using hasSum_measureReal_iUnion_nat ν
    (fun _ ↦ measurableSet_cell ν.nonempty u 0 _) hdisj

private lemma hasSum_measureReal_cell_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : Fin (m + 1) → ℕ) :
    HasSum (fun j : ℕ ↦ (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w j)))
      ((ν : Measure X).real (cell ν.nonempty u m w)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
      cell ν.nonempty u (m + 1) (Fin.snoc w j)) := fun _ _ hij ↦
    pairwise_disjoint_cell ν.nonempty u (m + 1) fun h ↦ hij
      (by simpa [Fin.snoc_last] using congrFun h (Fin.last (m + 1)))
  simpa [iUnion_cell_snoc ν.nonempty hu m w] using hasSum_measureReal_iUnion_nat ν
    (fun _ ↦ measurableSet_cell ν.nonempty u (m + 1) _) hdisj

private lemma iUnion_cellIco_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (⋃ j : ℕ, cellIco ν u 0 (fun _ ↦ j)) = Set.Ico (0 : ℝ) 1 := by
  have heq : (⋃ j : ℕ, cellIco ν u 0 (fun _ ↦ j)) =
      ⋃ j : ℕ, Set.Ico
        (0 + ∑ k ∈ Finset.range j, (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ k)))
        (0 + ∑ k ∈ Finset.range (j + 1),
          (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ k))) := by
    congr 1; ext j; simp [cellIco, leftEnd, rightEnd_zero_eq_sum]
  rw [heq, iUnion_Ico_partialSum (fun _ ↦ measureReal_nonneg) (hasSum_measureReal_cell_zero ν hu) 0,
    zero_add]

private lemma iUnion_cellIco_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : Fin (m + 1) → ℕ) :
    (⋃ j : ℕ, cellIco ν u (m + 1) (Fin.snoc w j)) = cellIco ν u m w := by
  have heq : (⋃ j : ℕ, cellIco ν u (m + 1) (Fin.snoc w j)) =
      ⋃ j : ℕ, Set.Ico
        (leftEnd ν u m w + ∑ k ∈ Finset.range j,
          (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k)))
        (leftEnd ν u m w + ∑ k ∈ Finset.range (j + 1),
          (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k))) := by
    congr 1; ext j; simp [cellIco, leftEnd_snoc, rightEnd_snoc]
  rw [heq, iUnion_Ico_partialSum (fun _ ↦ measureReal_nonneg)
    (hasSum_measureReal_cell_snoc ν hu m w) (leftEnd ν u m w)]
  rfl

private lemma pairwise_disjoint_cellIco_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) :
    Pairwise (Function.onFun Disjoint fun j : ℕ ↦ cellIco ν u 0 (fun _ ↦ j)) := by
  have h := pairwise_disjoint_Ico_partialSum
    (a := fun j : ℕ ↦ (ν : Measure X).real (cell ν.nonempty u 0 (fun _ ↦ j)))
    (fun _ ↦ measureReal_nonneg) 0
  intro _ _ hij; simpa [cellIco, leftEnd, rightEnd_zero_eq_sum] using h hij

private lemma pairwise_disjoint_cellIco_snoc {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) :
    Pairwise (Function.onFun Disjoint fun j : ℕ ↦ cellIco ν u (m + 1) (Fin.snoc w j)) := by
  have h := pairwise_disjoint_Ico_partialSum
    (a := fun j : ℕ ↦ (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w j)))
    (fun _ ↦ measureReal_nonneg) (leftEnd ν u m w)
  intro _ _ hij; simpa [cellIco, leftEnd_snoc, rightEnd_snoc] using h hij

private lemma sum_measureReal_cell_snoc_le {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k))) ≤
      (ν : Measure X).real (cell ν.nonempty u m w) := by
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint fun k ↦
      cell ν.nonempty u (m + 1) (Fin.snoc w k) := fun _ _ _ _ hij ↦
    pairwise_disjoint_cell ν.nonempty u (m + 1) fun h ↦ hij
      (by simpa [Fin.snoc_last] using congrFun h (Fin.last (m + 1)))
  have hsub : (⋃ k ∈ Finset.range K, cell ν.nonempty u (m + 1) (Fin.snoc w k)) ⊆
      cell ν.nonempty u m w :=
    Set.iUnion₂_subset fun _ _ ↦ by rw [cell_succ_snoc]; exact Set.inter_subset_left
  calc (∑ k ∈ Finset.range K, (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc w k)))
      = (ν : Measure X).real (⋃ k ∈ Finset.range K, cell ν.nonempty u (m + 1) (Fin.snoc w k)) :=
        (measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_cell ν.nonempty u (m + 1) _)
          (fun _ _ ↦ measure_ne_top _ _)).symm
    _ ≤ (ν : Measure X).real (cell ν.nonempty u m w) :=
        measureReal_mono hsub (measure_ne_top _ _)

private lemma cellIco_succ_subset {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 2) → ℕ) :
    cellIco ν u (m + 1) w ⊆ cellIco ν u m (Fin.init w) := by
  intro v hv; refine ⟨le_trans ?_ hv.1, lt_of_lt_of_le hv.2 ?_⟩
  · simp only [leftEnd]
    linarith [Finset.sum_nonneg (s := Finset.range (w (Fin.last (m + 1))))
      (f := fun k ↦ (ν : Measure X).real (cell ν.nonempty u (m + 1) (Fin.snoc (Fin.init w) k)))
      fun _ _ ↦ measureReal_nonneg]
  · rw [← Fin.snoc_init_self w, rightEnd_snoc]
    simp only [rightEnd, Fin.init_snoc]; gcongr
    exact sum_measureReal_cell_snoc_le ν u m (Fin.init w) _

private lemma pairwise_disjoint_cellIco {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) :
    ∀ (m : ℕ), Pairwise (Function.onFun Disjoint (cellIco ν u m))
  | 0 => fun w₁ w₂ hw ↦ by
    have hw1 : w₁ = fun _ ↦ w₁ 0 := by ext l; fin_cases l; rfl
    have hw2 : w₂ = fun _ ↦ w₂ 0 := by ext l; fin_cases l; rfl
    rw [hw1, hw2]
    exact pairwise_disjoint_cellIco_zero ν u (fun h ↦ hw (by rw [hw1, hw2, h]))
  | m + 1 => fun w₁ w₂ hw ↦ by
    by_cases hinit : Fin.init w₁ = Fin.init w₂
    · have hj : w₁ (Fin.last (m + 1)) ≠ w₂ (Fin.last (m + 1)) := fun hlast ↦
        hw (by rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, hlast])
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit]
      exact pairwise_disjoint_cellIco_snoc ν u m (Fin.init w₂) hj
    · exact (pairwise_disjoint_cellIco ν u m hinit).mono
        (cellIco_succ_subset ν u m w₁) (cellIco_succ_subset ν u m w₂)

private lemma iUnion_cellIco_eq_Ico_zero_one {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (m : ℕ), (⋃ w : Fin (m + 1) → ℕ, cellIco ν u m w) = Set.Ico (0 : ℝ) 1
  | 0 => by
    have heq : (⋃ w : Fin 1 → ℕ, cellIco ν u 0 w) = ⋃ j : ℕ, cellIco ν u 0 (fun _ ↦ j) := by
      ext v; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, by convert hw⟩, fun ⟨j, hj⟩ ↦ ⟨fun _ ↦ j, hj⟩⟩
    rw [heq, iUnion_cellIco_zero ν hu]
  | m + 1 => by
    have heq : (⋃ w' : Fin (m + 2) → ℕ, cellIco ν u (m + 1) w') =
        ⋃ w : Fin (m + 1) → ℕ, ⋃ j : ℕ, cellIco ν u (m + 1) (Fin.snoc w j) := by
      ext v; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨w', hw'⟩ ↦ ⟨Fin.init w', w' (Fin.last (m + 1)), by simpa using hw'⟩,
        fun ⟨w, j, hwj⟩ ↦ ⟨Fin.snoc w j, hwj⟩⟩
    rw [heq]; simp_rw [iUnion_cellIco_snoc ν hu m]; exact iUnion_cellIco_eq_Ico_zero_one ν hu m

private lemma volume_cellIco {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ)
    (w : Fin (m + 1) → ℕ) :
    volume (cellIco ν u m w) = (ν : Measure X) (cell ν.nonempty u m w) := by
  rw [cellIco, Real.volume_Ico, rightEnd, add_sub_cancel_left,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma nonempty_cell_of_mem_cellIco {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ProbabilityMeasure X} {u v : ℝ} {m : ℕ}
    {w : Fin (m + 1) → ℕ} (hv : v ∈ cellIco ν u m w) :
    (cell ν.nonempty u m w).Nonempty := by
  have hlt : leftEnd ν u m w < rightEnd ν u m w := lt_of_le_of_lt hv.1 hv.2
  rw [rightEnd] at hlt
  have hpos : 0 < (ν : Measure X).real (cell ν.nonempty u m w) := by linarith
  refine nonempty_of_measure_ne_zero (μ := (ν : Measure X)) fun h0 ↦ ?_
  rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma measurable_leftEnd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) :
    ∀ (m : ℕ) (w : Fin (m + 1) → ℕ), Measurable fun u : ℝ ↦ leftEnd ν u m w
  | 0, _ => Finset.measurable_sum _ fun _ _ ↦ measurable_measureReal_cell ν 0 _
  | m + 1, w => (measurable_leftEnd ν m (Fin.init w)).add
      (Finset.measurable_sum _ fun _ _ ↦ measurable_measureReal_cell ν (m + 1) _)

private lemma measurable_rightEnd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (m : ℕ)
    (w : Fin (m + 1) → ℕ) :
    Measurable fun u : ℝ ↦ rightEnd ν u m w :=
  (measurable_leftEnd ν m w).add (measurable_measureReal_cell ν m w)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_measureReal_cell_of_tendsto {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ)) {u : ℝ}
    (hu : ∀ l j, (μ : Measure X) (frontier (levelCell μ.nonempty u l j)) = 0)
    (m : ℕ) (w : Fin (m + 1) → ℕ) :
    Tendsto (fun n ↦ (μs n : Measure X).real (cell μ.nonempty u m w)) atTop
      (𝓝 ((μ : Measure X).real (cell μ.nonempty u m w))) :=
  (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs
      (measure_frontier_cell_eq_zero μ hu m w))

private lemma tendsto_leftEnd_of_tendsto {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ)) {u : ℝ}
    (hu : ∀ l j, (μ : Measure X) (frontier (levelCell μ.nonempty u l j)) = 0) :
    ∀ (m : ℕ) (w : Fin (m + 1) → ℕ),
      Tendsto (fun n ↦ leftEnd (μs n) u m w) atTop (𝓝 (leftEnd μ u m w))
  | 0, _ => tendsto_finset_sum_real _ fun _ _ ↦ tendsto_measureReal_cell_of_tendsto hμs hu 0 _
  | m + 1, w => (tendsto_leftEnd_of_tendsto hμs hu m (Fin.init w)).add
      (tendsto_finset_sum_real _ fun _ _ ↦ tendsto_measureReal_cell_of_tendsto hμs hu (m + 1) _)

private lemma tendsto_rightEnd_of_tendsto {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ)) {u : ℝ}
    (hu : ∀ l j, (μ : Measure X) (frontier (levelCell μ.nonempty u l j)) = 0)
    (m : ℕ) (w : Fin (m + 1) → ℕ) :
    Tendsto (fun n ↦ rightEnd (μs n) u m w) atTop (𝓝 (rightEnd μ u m w)) :=
  (tendsto_leftEnd_of_tendsto hμs hu m w).add (tendsto_measureReal_cell_of_tendsto hμs hu m w)

end IntervalSubdivision

/-! ### Canonical Skorohod representation on `(0, 1)` and `[0, 1]` -/

section SkorohodRep

private noncomputable def branch {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u v : ℝ) :
    (m : ℕ) → Fin (m + 1) → ℕ
  | 0 => fun _ ↦ by
      classical
      exact if h : ∃ j : ℕ, v ∈ cellIco ν u 0 (fun _ ↦ j) then h.choose else 0
  | m + 1 =>
      let w := branch ν u v m
      Fin.snoc w (by
        classical
        exact if h : ∃ j : ℕ, v ∈ cellIco ν u (m + 1) (Fin.snoc w j) then h.choose else 0)

private lemma branch_succ {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u v : ℝ) (k : ℕ) :
    branch ν u v (k + 1) =
      Fin.snoc (branch ν u v k) (branch ν u v (k + 1) (Fin.last (k + 1))) := by
  simp [branch]

private lemma mem_cellIco_branch {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    ∀ (m : ℕ), v ∈ cellIco ν u m (branch ν u v m)
  | 0 => by
    have hex : ∃ j : ℕ, v ∈ cellIco ν u 0 (fun _ ↦ j) :=
      Set.mem_iUnion.mp (by rw [iUnion_cellIco_zero ν hu]; exact hv)
    classical
    have heq : branch ν u v 0 = fun _ ↦ hex.choose := by
      ext l; fin_cases l; simp [branch, dite_eq_left hex]
    rw [heq]; exact hex.choose_spec
  | m + 1 => by
    have ih := mem_cellIco_branch ν hu hv m
    have hex : ∃ j : ℕ, v ∈ cellIco ν u (m + 1) (Fin.snoc (branch ν u v m) j) :=
      Set.mem_iUnion.mp (by rw [iUnion_cellIco_snoc ν hu m]; exact ih)
    classical
    have heq : branch ν u v (m + 1) = Fin.snoc (branch ν u v m) hex.choose := by
      simp [branch, dite_eq_left hex]
    rw [heq]; exact hex.choose_spec

private lemma branch_eq_of_mem_cellIco {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) {m : ℕ}
    {w : Fin (m + 1) → ℕ} (hw : v ∈ cellIco ν u m w) :
    branch ν u v m = w := by
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_cellIco ν u m hne)
    (mem_cellIco_branch ν hu hv m) hw

private lemma cell_branch_anti {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u v : ℝ) :
    ∀ {m n : ℕ}, m ≤ n →
      cell ν.nonempty u n (branch ν u v n) ⊆ cell ν.nonempty u m (branch ν u v m)
  | m, n, hmn => by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      refine Subset.trans ?_ ih
      rw [branch_succ, cell_succ_snoc]; exact Set.inter_subset_left

private noncomputable def defaultPt {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) : X := by
  classical
  exact if h : ∃ x : X, (ν : Measure X) {x} ≠ 0 then h.choose else ν.nonempty.some

private noncomputable def centerOf {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) (m : ℕ) (w : Fin (m + 1) → ℕ) : X :=
  @TopologicalSpace.denseSeq X _ _ hX (w (Fin.last m))

private lemma dist_centerOf_lt {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : Nonempty X) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} {w : Fin (m + 1) → ℕ}
    {x : X} (hx : x ∈ cell hX u m w) :
    dist (centerOf hX m w) x < (1 / 2 : ℝ) ^ m := by
  have hx0 : x ∈ levelCell hX u m (w (Fin.last m)) := by
    simpa [cell] using Set.mem_iInter.mp hx (Fin.last m)
  have hx' : x ∈ ballAt hX u m (w (Fin.last m)) :=
    disjointed_subset (ballAt hX u m) (w (Fin.last m)) hx0
  rw [ballAt, Metric.mem_ball, dist_comm] at hx'
  calc dist (centerOf hX m w) x < dyadicRad u m := hx'
    _ < (1 / 2 : ℝ) ^ (m + 1) := dyadicRad_lt_one_div_two_pow hu m
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private noncomputable def approxPt {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (u v : ℝ) (m : ℕ) : X :=
  centerOf ν.nonempty m (branch ν u v m)

private lemma dist_approxPt_le_of_le {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) {m n : ℕ} (hmn : m ≤ n) :
    dist (approxPt ν u v m) (approxPt ν u v n) ≤ 2 * (1 / 2 : ℝ) ^ m := by
  obtain ⟨y, hy⟩ := nonempty_cell_of_mem_cellIco (mem_cellIco_branch ν hu hv n)
  have hym : y ∈ cell ν.nonempty u m (branch ν u v m) := cell_branch_anti ν u v hmn hy
  have h1 : dist (approxPt ν u v m) y ≤ (1 / 2 : ℝ) ^ m := (dist_centerOf_lt ν.nonempty hu hym).le
  have h2 : dist (approxPt ν u v n) y ≤ (1 / 2 : ℝ) ^ m :=
    (dist_centerOf_lt ν.nonempty hu hy).le.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)
  calc dist (approxPt ν u v m) (approxPt ν u v n)
      ≤ dist (approxPt ν u v m) y + dist y (approxPt ν u v n) := dist_triangle _ _ _
    _ = dist (approxPt ν u v m) y + dist (approxPt ν u v n) y := by rw [dist_comm y]
    _ ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := add_le_add h1 h2
    _ = 2 * (1 / 2 : ℝ) ^ m := by ring

private lemma cauchySeq_approxPt {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    CauchySeq (approxPt ν u v) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (1 / 2 : ℝ) ^ M < ε := by
    have htend : Tendsto (fun M : ℕ ↦ 2 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2
    exact ((tendsto_order.mp htend).2 ε hε).exists
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (dist_approxPt_le_of_le ν hu hv hmn).trans_lt
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
        (by norm_num)).trans_lt hM)
  · rw [dist_comm]
    exact (dist_approxPt_le_of_le ν hu hv hnm).trans_lt
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
        (by norm_num)).trans_lt hM)

private noncomputable def limitPt {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X)
    (u v : ℝ) : X :=
  have : Nonempty X := ν.nonempty
  limUnder atTop (approxPt ν u v)

private lemma tendsto_approxPt_limitPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (approxPt ν u v) atTop (𝓝 (limitPt ν u v)) := by
  unfold limitPt; exact (cauchySeq_approxPt ν hu hv).tendsto_limUnder

private lemma dist_approxPt_limitPt_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    dist (approxPt ν u v m) (limitPt ν u v) ≤ 2 * (1 / 2 : ℝ) ^ m :=
  le_of_tendsto (tendsto_const_nhds.dist (tendsto_approxPt_limitPt ν hu hv))
    (Filter.eventually_atTop.mpr ⟨m, fun _ hmn ↦ dist_approxPt_le_of_le ν hu hv hmn⟩)

private lemma measurable_piecewise_countable {α β ι : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [PseudoMetrizableSpace β]
    [Countable ι] {E : ι → Set α} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E))
    {g : ι → α → β} (hg : ∀ i, Measurable (g i)) (c : β) :
    Measurable fun x : α ↦ by
      classical
      exact if h : ∃ i : ι, x ∈ E i then g h.choose x else c := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hconst : (fun x : α ↦ if h : ∃ i : ι, x ∈ E i then g h.choose x else c) = fun _ ↦ c := by
      ext x; simp [IsEmpty.exists_iff]
    rw [hconst]; exact measurable_const
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let f : ℕ → α → β := Nat.rec (fun _ ↦ c) fun N prev x ↦
      if x ∈ E (e N) then g (e N) x else prev x
    have hf_meas : ∀ N : ℕ, Measurable (f N) := fun N ↦ by
      induction N with
      | zero => exact measurable_const
      | succ N ih => exact Measurable.ite (hE_meas (e N)) (hg (e N)) ih
    refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hex : ∃ i : ι, x ∈ E i
    · rw [dite_eq_left hex]
      obtain ⟨k, hk⟩ := he hex.choose
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
      induction N, hN using Nat.le_induction with
      | base => simp [f, ite_eq_left (hk ▸ hex.choose_spec), hk]
      | succ M _ ih =>
        dsimp [f]
        by_cases hM : e M = hex.choose
        · rw [ite_eq_left (hM ▸ hex.choose_spec), hM]
        · rw [ite_eq_right (Set.disjoint_right.mp (hE_disj hM) hex.choose_spec)]; exact ih
    · rw [dite_eq_right hex]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      induction N with
      | zero => rfl
      | succ M ih => simp [f, ite_eq_right (fun h ↦ hex ⟨e M, h⟩), ih]

private noncomputable def approxPtProd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (m : ℕ) (p : ℝ × ℝ) : X :=
  if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 then approxPt ν p.1 p.2 m else defaultPt ν

private noncomputable def limitPtProd {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X)
    (p : ℝ × ℝ) : X :=
  if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 then limitPt ν p.1 p.2 else defaultPt ν

private lemma measurable_approxPtProd {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) (m : ℕ) :
    Measurable (approxPtProd ν m) := by
  classical
  let E (w : Fin (m + 1) → ℕ) : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ cellIco ν p.1 m w}
  have hE_meas : ∀ w, MeasurableSet (E w) := fun w ↦ by
    have heq : E w = {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1} ∩
        ({p : ℝ × ℝ | leftEnd ν p.1 m w ≤ p.2} ∩ {p : ℝ × ℝ | p.2 < rightEnd ν p.1 m w}) := by
      ext p; simp [E, cellIco, Set.mem_Ico, and_assoc]
    rw [heq]
    exact (measurable_fst measurableSet_Ioo).inter
      ((measurableSet_le ((measurable_leftEnd ν m w).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_rightEnd ν m w).comp measurable_fst)))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hw ↦
    Set.disjoint_left.mpr fun p hp1 hp2 ↦
      Set.disjoint_left.mp (pairwise_disjoint_cellIco ν p.1 m hw) hp1.2 hp2.2
  have h_eq : approxPtProd ν m = fun p : ℝ × ℝ ↦
      if h : ∃ w : Fin (m + 1) → ℕ, p ∈ E w then centerOf ν.nonempty m h.choose
      else defaultPt ν := by
    ext p; dsimp only [approxPtProd]
    by_cases h : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1
    · have hex : ∃ w : Fin (m + 1) → ℕ, p ∈ E w :=
        ⟨branch ν p.1 p.2 m, h.1, mem_cellIco_branch ν h.1 h.2 m⟩
      rw [ite_eq_left h, dite_eq_left hex, approxPt,
        branch_eq_of_mem_cellIco ν h.1 h.2 hex.choose_spec.2]
    · have hnex : ¬ ∃ w : Fin (m + 1) → ℕ, p ∈ E w := by
        rintro ⟨w, hu, hw⟩
        have hv : p.2 ∈ Set.Ico (0 : ℝ) 1 := by
          rw [← iUnion_cellIco_eq_Ico_zero_one ν hu m]; exact Set.mem_iUnion.mpr ⟨w, hw⟩
        exact h ⟨hu, hv⟩
      rw [ite_eq_right h, dite_eq_right hnex]
  rw [h_eq]
  exact measurable_piecewise_countable (g := fun w _ ↦ centerOf ν.nonempty m w)
    hE_meas hE_disj (fun _ ↦ measurable_const) (defaultPt ν)

private lemma measurable_limitPtProd {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X) :
    Measurable (limitPtProd ν) := by
  refine measurable_of_tendsto_metrizable (measurable_approxPtProd ν)
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  dsimp only [approxPtProd, limitPtProd]
  by_cases h : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1
  · simp_rw [ite_eq_left h]; exact tendsto_approxPt_limitPt ν h.1 h.2
  · simp_rw [ite_eq_right h]; exact tendsto_const_nhds

/-- Canonical Skorohod representation of a Borel probability measure `μ` on a Polish space `X`,
realized on the unit interval `(0, 1)` with Lebesgue measure.

For `t ∈ (0, 1)`, the binary digits of `t` are interleaved into a pair `(u, v) ∈ (0, 1) × [0, 1)`:
`u` selects random radii for a nested sequence of countable Borel partitions of `X`, and `v`
traverses the nested interval subdivision of `[0, 1)` weighted by `μ`. -/
noncomputable def ProbabilityMeasure.skorohodRep {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : ℝ → X :=
  fun t ↦ limitPtProd μ (dyadicSplit t)

/-- The canonical Skorohod representative `μ.skorohodRep : ℝ → X` is Borel measurable. -/
theorem ProbabilityMeasure.measurable_skorohodRep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    Measurable μ.skorohodRep :=
  (measurable_limitPtProd μ).comp measurable_dyadicSplit

private lemma map_limitPtProd_mk_volume_Ico {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun v ↦ limitPtProd μ (u, v)) = (μ : Measure X) := by
  let ν₀ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let φ : ℝ → X := fun v ↦ limitPtProd μ (u, v)
  have hφ_meas : Measurable φ :=
    (measurable_limitPtProd μ).comp (measurable_const.prodMk measurable_id)
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀]⟩
  have hmap_prob : IsProbabilityMeasure (ν₀.map φ) := ⟨by
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ]; simp⟩
  let P : ProbabilityMeasure X := ⟨ν₀.map φ, hmap_prob⟩
  suffices hP : P = μ from congrArg (fun q : ProbabilityMeasure X ↦ (q : Measure X)) hP
  have htend_const : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 μ) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f ⟨C, hfC⟩ ⟨L, hfL⟩
    suffices hint : ∫ ω, f ω ∂(P : Measure X) = ∫ ω, f ω ∂(μ : Measure X) by simp [hint]
    rw [show (P : Measure X) = ν₀.map φ from rfl,
      integral_map hφ_meas.aemeasurable hfL.continuous.aestronglyMeasurable]
    let g : ℕ → ℝ → X := fun m v ↦ approxPtProd μ m (u, v)
    have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦
      (measurable_approxPtProd μ m).comp (measurable_const.prodMk measurable_id)
    have hg_lim : ∀ v : ℝ, Tendsto (fun m ↦ g m v) atTop (𝓝 (φ v)) := by
      intro v; dsimp only [g, φ, approxPtProd, limitPtProd]
      by_cases h : u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ico (0 : ℝ) 1
      · simp_rw [ite_eq_left h]; exact tendsto_approxPt_limitPt μ h.1 h.2
      · simp_rw [ite_eq_right h]; exact tendsto_const_nhds
    have hnorm_le : ∀ x : X, ‖f x‖ ≤ ‖f (defaultPt μ)‖ + C := fun x ↦ by
      calc ‖f x‖ ≤ ‖f (defaultPt μ)‖ + ‖f x - f (defaultPt μ)‖ := norm_le_insert' _ _
        _ = ‖f (defaultPt μ)‖ + dist (f x) (f (defaultPt μ)) := by
          rw [Real.dist_eq, ← Real.norm_eq_abs]
        _ ≤ ‖f (defaultPt μ)‖ + C := by gcongr; exact hfC _ _
    have hdom : Tendsto (fun m ↦ ∫ v, f (g m v) ∂ν₀) atTop (𝓝 (∫ v, f (φ v) ∂ν₀)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f (defaultPt μ)‖ + C)
        (fun m ↦ hfL.continuous.aestronglyMeasurable.comp_measurable (hg_meas m))
        (integrable_const _) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hnorm_le _)
        (Filter.Eventually.of_forall fun v ↦ hfL.continuous.continuousAt.tendsto.comp (hg_lim v))
    have hstep_bound : ∀ m : ℕ, ‖(∫ v, f (g m v) ∂ν₀) - ∫ x, f x ∂(μ : Measure X)‖ ≤
        (L : ℝ) * (1 / 2 : ℝ) ^ m := by
      intro m
      have hf_int_μ : Integrable f (μ : Measure X) :=
        Integrable.of_bound hfL.continuous.aestronglyMeasurable (‖f (defaultPt μ)‖ + C)
          (Filter.Eventually.of_forall hnorm_le)
      have hf_int_g : Integrable (fun v ↦ f (g m v)) ν₀ :=
        Integrable.of_bound (hfL.continuous.aestronglyMeasurable.comp_measurable (hg_meas m))
          (‖f (defaultPt μ)‖ + C) (Filter.Eventually.of_forall fun _ ↦ hnorm_le _)
      have hdecomp_ν₀ : (∫ v, f (g m v) ∂ν₀) =
          ∑' w : Fin (m + 1) → ℕ, ∫ v in cellIco μ u m w, f (g m v) ∂ν₀ := by
        have h1 : (∫ v, f (g m v) ∂ν₀) =
            ∫ v in ⋃ w : Fin (m + 1) → ℕ, cellIco μ u m w, f (g m v) ∂volume := by
          rw [iUnion_cellIco_eq_Ico_zero_one μ hu m]
        have h2 : (∫ v in ⋃ w : Fin (m + 1) → ℕ, cellIco μ u m w, f (g m v) ∂volume) =
            ∑' w : Fin (m + 1) → ℕ, ∫ v in cellIco μ u m w, f (g m v) ∂volume :=
          integral_iUnion (fun _ ↦ (measurableSet_Ico : MeasurableSet (cellIco μ u m _)))
            (pairwise_disjoint_cellIco μ u m) (by
              rw [iUnion_cellIco_eq_Ico_zero_one μ hu m]; exact hf_int_g)
        rw [h1, h2]
        refine tsum_congr fun w ↦ ?_
        have hsub : cellIco μ u m w ⊆ Set.Ico (0 : ℝ) 1 := by
          rw [← iUnion_cellIco_eq_Ico_zero_one μ hu m]; exact Set.subset_iUnion _ w
        rw [Measure.restrict_restrict_of_subset hsub]
      have hhasSum_μ : HasSum (fun w : Fin (m + 1) → ℕ ↦
          ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X)) (∫ x, f x ∂(μ : Measure X)) := by
        have h1 := hasSum_integral_iUnion (fun w ↦ measurableSet_cell μ.nonempty u m w)
          (pairwise_disjoint_cell μ.nonempty u m) (by
            rw [iUnion_cell_eq_univ μ.nonempty hu m]; exact hf_int_μ.integrableOn)
        rwa [iUnion_cell_eq_univ μ.nonempty hu m, setIntegral_univ] at h1
      have hterm : ∀ w : Fin (m + 1) → ℕ,
          ‖(∫ v in cellIco μ u m w, f (g m v) ∂ν₀) -
              ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X)‖ ≤
            ((L : ℝ) * (1 / 2 : ℝ) ^ m) * (μ : Measure X).real (cell μ.nonempty u m w) := by
        intro w
        have hsub_ico : cellIco μ u m w ⊆ Set.Ico (0 : ℝ) 1 := by
          rw [← iUnion_cellIco_eq_Ico_zero_one μ hu m]; exact Set.subset_iUnion _ w
        have hconst_int : (∫ v in cellIco μ u m w, f (g m v) ∂ν₀) =
            (μ : Measure X).real (cell μ.nonempty u m w) * f (centerOf μ.nonempty m w) := by
          have heq_on : Set.EqOn (fun v ↦ f (g m v)) (fun _ ↦ f (centerOf μ.nonempty m w))
              (cellIco μ u m w) := fun v hv ↦ by
            have hv0 : v ∈ Set.Ico (0 : ℝ) 1 := hsub_ico hv
            have hbr := branch_eq_of_mem_cellIco μ hu hv0 hv
            simp only [Set.mem_Ioo] at hu
            simp only [Set.mem_Ico] at hv0
            simp [g, approxPtProd, approxPt, hu.1, hu.2, hv0.1, hv0.2, hbr]
          have hcongr := setIntegral_congr_fun (μ := ν₀)
            (measurableSet_Ico : MeasurableSet (cellIco μ u m w)) heq_on
          rw [show (∫ v in cellIco μ u m w, f (g m v) ∂ν₀) =
              ∫ _ in cellIco μ u m w, f (centerOf μ.nonempty m w) ∂ν₀ from hcongr,
            setIntegral_const, smul_eq_mul]
          simp [ν₀, Measure.real, Set.inter_eq_left.mpr hsub_ico, volume_cellIco]
        rw [hconst_int]
        have hsub_eq : (μ : Measure X).real (cell μ.nonempty u m w) * f (centerOf μ.nonempty m w) -
            ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X) =
            ∫ x in cell μ.nonempty u m w, (f (centerOf μ.nonempty m w) - f x) ∂(μ : Measure X) := by
          rw [integral_sub (integrable_const _) hf_int_μ.integrableOn, setIntegral_const,
            smul_eq_mul]
        rw [hsub_eq]
        refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top (μ : Measure X) _)
          fun x hx ↦ ?_).trans (by rw [mul_comm])
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact hfL.dist_le_mul_of_le (dist_centerOf_lt μ.nonempty hu hx).le
      have hsum_μ : HasSum (fun w : Fin (m + 1) → ℕ ↦
          (μ : Measure X).real (cell μ.nonempty u m w)) 1 := by
        have h1 := hasSum_integral_iUnion (fun w ↦ measurableSet_cell μ.nonempty u m w)
          (pairwise_disjoint_cell μ.nonempty u m)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top (μ : Measure X) _))
        simpa [iUnion_cell_eq_univ μ.nonempty hu m, setIntegral_const] using h1
      have hsum_term : Summable fun w : Fin (m + 1) → ℕ ↦
          ((L : ℝ) * (1 / 2 : ℝ) ^ m) * (μ : Measure X).real (cell μ.nonempty u m w) :=
        hsum_μ.summable.mul_left _
      have hsum_diff : Summable fun w : Fin (m + 1) → ℕ ↦
          (∫ v in cellIco μ u m w, f (g m v) ∂ν₀) -
            ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X) :=
        Summable.of_norm_bounded hsum_term hterm
      have hsum_g : Summable fun w : Fin (m + 1) → ℕ ↦ ∫ v in cellIco μ u m w, f (g m v) ∂ν₀ := by
        simpa [sub_add_cancel] using hsum_diff.add hhasSum_μ.summable
      rw [hdecomp_ν₀, ← hhasSum_μ.tsum_eq, ← hsum_g.tsum_sub hhasSum_μ.summable]
      calc ‖∑' w, ((∫ v in cellIco μ u m w, f (g m v) ∂ν₀) -
              ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X))‖
          ≤ ∑' w, ‖(∫ v in cellIco μ u m w, f (g m v) ∂ν₀) -
              ∫ x in cell μ.nonempty u m w, f x ∂(μ : Measure X)‖ :=
            norm_tsum_le_tsum_norm hsum_diff.norm
        _ ≤ ∑' w, ((L : ℝ) * (1 / 2 : ℝ) ^ m) * (μ : Measure X).real (cell μ.nonempty u m w) :=
            hsum_diff.norm.tsum_le_tsum hterm hsum_term
        _ = (L : ℝ) * (1 / 2 : ℝ) ^ m := by rw [tsum_mul_left, hsum_μ.tsum_eq, mul_one]
    have htend_zero : Tendsto (fun m ↦ (∫ v, f (g m v) ∂ν₀) - ∫ x, f x ∂(μ : Measure X))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        hstep_bound ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (L : ℝ)
    exact sub_eq_zero.mp (tendsto_nhds_unique (hdom.sub_const _) htend_zero)
  exact tendsto_const_nhds_iff.mp htend_const

/-- The pushforward of Lebesgue measure on `(0, 1)` under `μ.skorohodRep` equals
`(μ : Measure X)`. -/
theorem ProbabilityMeasure.map_skorohodRep_volume_Ioo {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.skorohodRep = (μ : Measure X) := by
  rw [show μ.skorohodRep = limitPtProd μ ∘ dyadicSplit from rfl,
    ← Measure.map_map (measurable_limitPtProd μ) measurable_dyadicSplit,
    map_dyadicSplit_volume_Ioo]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_limitPtProd μ) hs,
    Measure.prod_apply ((measurable_limitPtProd μ) hs)]
  have hcongr : (fun u : ℝ ↦ (volume.restrict (Set.Ico (0 : ℝ) 1))
      (Prod.mk u ⁻¹' (limitPtProd μ ⁻¹' s))) =ᶠ[ae (volume.restrict (Set.Ioo (0 : ℝ) 1))]
      fun _ ↦ (μ : Measure X) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmeas_u : Measurable fun v : ℝ ↦ limitPtProd μ (u, v) :=
      (measurable_limitPtProd μ).comp (measurable_const.prodMk measurable_id)
    rw [show Prod.mk u ⁻¹' (limitPtProd μ ⁻¹' s) = (fun v ↦ limitPtProd μ (u, v)) ⁻¹' s from rfl,
      ← Measure.map_apply hmeas_u hs, map_limitPtProd_mk_volume_Ico μ hu]
  rw [lintegral_congr_ae hcongr, lintegral_const]
  simp [Measure.restrict_apply MeasurableSet.univ]

/-- Skorohod's almost-sure convergence theorem on `(0, 1)`: if `μs n → μ` weakly in
`ProbabilityMeasure X`, then `(μs n).skorohodRep t → μ.skorohodRep t` for Lebesgue-almost
every `t ∈ (0, 1)`. -/
theorem ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμs : Tendsto μs atTop (𝓝 μ)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto (fun n ↦ (μs n).skorohodRep t) atTop (𝓝 (μ.skorohodRep t)) := by
  let GoodUV : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ goodRadiusSet μ ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (m : ℕ) (w : Fin (m + 1) → ℕ), p.2 ≠ leftEnd μ p.1 m w ∧ p.2 ≠ rightEnd μ p.1 m w}
  have hGoodUV_meas : MeasurableSet GoodUV := by
    have heq : GoodUV = (Prod.fst ⁻¹' goodRadiusSet μ) ∩
        ((Prod.snd ⁻¹' Set.Ico (0 : ℝ) 1) ∩
          ⋂ (m : ℕ) (w : Fin (m + 1) → ℕ),
            {p : ℝ × ℝ | p.2 = leftEnd μ p.1 m w}ᶜ ∩
              {p : ℝ × ℝ | p.2 = rightEnd μ p.1 m w}ᶜ) := by
      ext p; simp [GoodUV, and_assoc]
    rw [heq]
    have hsnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
    refine (measurable_fst (measurableSet_goodRadiusSet μ)).inter
      ((measurable_snd (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))).inter
        (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun w ↦ ?_))
    exact (measurableSet_eq_fun hsnd ((measurable_leftEnd μ m w).comp measurable_fst)).compl.inter
      (measurableSet_eq_fun hsnd ((measurable_rightEnd μ m w).comp measurable_fst)).compl
  have hae_prod : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1)), p ∈ GoodUV := by
    change ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1)), p.1 ∈ goodRadiusSet μ ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ (m : ℕ) (w : Fin (m + 1) → ℕ), p.2 ≠ leftEnd μ p.1 m w ∧ p.2 ≠ rightEnd μ p.1 m w
    rw [Measure.ae_prod_iff_ae_ae hGoodUV_meas]
    filter_upwards [ae_mem_goodRadiusSet μ] with u hu
    have hne_end : ∀ (m : ℕ) (w : Fin (m + 1) → ℕ),
        ∀ᵐ v ∂volume.restrict (Set.Ico (0 : ℝ) 1), v ≠ leftEnd μ u m w ∧ v ≠ rightEnd μ u m w := by
      intro m w
      have hnull : volume ({leftEnd μ u m w, rightEnd μ u m w} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with v hv
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hv
    have hall_end : ∀ᵐ v ∂volume.restrict (Set.Ico (0 : ℝ) 1),
        ∀ (m : ℕ) (w : Fin (m + 1) → ℕ), v ≠ leftEnd μ u m w ∧ v ≠ rightEnd μ u m w := by
      rw [ae_all_iff]; intro m; rw [ae_all_iff]; exact hne_end m
    filter_upwards [ae_restrict_mem measurableSet_Ico, hall_end] with v hv hend
    exact ⟨hu, hv, hend⟩
  have hae_split : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), dyadicSplit t ∈ GoodUV := by
    rw [← map_dyadicSplit_volume_Ioo] at hae_prod
    exact (ae_map_iff measurable_dyadicSplit.aemeasurable hGoodUV_meas).mp hae_prod
  change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
    (dyadicSplit t).1 ∈ goodRadiusSet μ ∧ (dyadicSplit t).2 ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (m : ℕ) (w : Fin (m + 1) → ℕ),
        (dyadicSplit t).2 ≠ leftEnd μ (dyadicSplit t).1 m w ∧
          (dyadicSplit t).2 ≠ rightEnd μ (dyadicSplit t).1 m w at hae_split
  filter_upwards [hae_split] with t ⟨hu_good, hv, hend⟩
  have hu : (dyadicSplit t).1 ∈ Set.Ioo (0 : ℝ) 1 := hu_good.1
  have hu_front : ∀ l j, (μ : Measure X)
      (frontier (levelCell μ.nonempty (dyadicSplit t).1 l j)) = 0 :=
    forall_measure_frontier_levelCell_eq_zero_of_mem_goodRadiusSet hu_good
  dsimp only [ProbabilityMeasure.skorohodRep, limitPtProd]
  have huv : (dyadicSplit t).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (dyadicSplit t).2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hu, hv⟩
  simp_rw [ite_eq_left huv]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 6 * (1 / 2 : ℝ) ^ M < ε := by
    have htend : Tendsto (fun M : ℕ ↦ 6 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 6
    exact ((tendsto_order.mp htend).2 ε hε).exists
  let u := (dyadicSplit t).1
  let v := (dyadicSplit t).2
  let w := branch μ u v M
  have hv_mem : v ∈ cellIco μ u M w := mem_cellIco_branch μ hu hv M
  have hev1 : ∀ᶠ n in atTop, leftEnd (μs n) u M w < v :=
    (tendsto_order.mp (tendsto_leftEnd_of_tendsto hμs hu_front M w)).2 v
      (lt_of_le_of_ne hv_mem.1 (hend M w).1.symm)
  have hev2 : ∀ᶠ n in atTop, v < rightEnd (μs n) u M w :=
    (tendsto_order.mp (tendsto_rightEnd_of_tendsto hμs hu_front M w)).1 v hv_mem.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hv_n : v ∈ cellIco (μs n) u M w := ⟨(hN n hn).1.le, (hN n hn).2⟩
  have hbr_n : branch (μs n) u v M = w := branch_eq_of_mem_cellIco (μs n) hu hv hv_n
  obtain ⟨y, hy⟩ := nonempty_cell_of_mem_cellIco hv_n
  have hdist_mid : dist (approxPt (μs n) u v M) (approxPt μ u v M) ≤ 2 * (1 / 2 : ℝ) ^ M := by
    have h1 : dist (approxPt (μs n) u v M) y ≤ (1 / 2 : ℝ) ^ M := by
      rw [approxPt, hbr_n]; exact (dist_centerOf_lt μ.nonempty hu hy).le
    have h2 : dist (approxPt μ u v M) y ≤ (1 / 2 : ℝ) ^ M :=
      (dist_centerOf_lt μ.nonempty hu hy).le
    calc dist (approxPt (μs n) u v M) (approxPt μ u v M)
        ≤ dist (approxPt (μs n) u v M) y + dist y (approxPt μ u v M) := dist_triangle _ _ _
      _ = dist (approxPt (μs n) u v M) y + dist (approxPt μ u v M) y := by rw [dist_comm y]
      _ ≤ (1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ M := add_le_add h1 h2
      _ = 2 * (1 / 2 : ℝ) ^ M := by ring
  calc dist (limitPt (μs n) u v) (limitPt μ u v)
      ≤ dist (limitPt (μs n) u v) (approxPt (μs n) u v M) +
          dist (approxPt (μs n) u v M) (limitPt μ u v) := dist_triangle _ _ _
    _ ≤ dist (approxPt (μs n) u v M) (limitPt (μs n) u v) +
          (dist (approxPt (μs n) u v M) (approxPt μ u v M) +
            dist (approxPt μ u v M) (limitPt μ u v)) := by
        rw [dist_comm (limitPt (μs n) u v)]; gcongr; exact dist_triangle _ _ _
    _ ≤ 2 * (1 / 2 : ℝ) ^ M + (2 * (1 / 2 : ℝ) ^ M + 2 * (1 / 2 : ℝ) ^ M) :=
        add_le_add (dist_approxPt_limitPt_le (μs n) hu hv M)
          (add_le_add hdist_mid (dist_approxPt_limitPt_le μ hu hv M))
    _ = 6 * (1 / 2 : ℝ) ^ M := by ring
    _ < ε := hM

/-- Skorohod's representation theorem on `[0, 1]`: every weakly convergent sequence of Borel
probability measures `μs n → μ` on a Polish space `X` admits Borel measurable random elements
`ξ n, ξ₀ : ℝ → X` defined on `[0, 1]` with laws `μs n` and `μ` under
`volume.restrict (Set.Icc (0 : ℝ) 1)` such that `ξ n t → ξ₀ t` for Lebesgue-almost every
`t ∈ [0, 1]`. -/
theorem exists_skorohodRepresentation_unitInterval {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μs : ℕ → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμs : Tendsto μs atTop (𝓝 μ)) :
    ∃ (ξ : ℕ → ℝ → X) (ξ₀ : ℝ → X),
      (∀ n, Measurable (ξ n)) ∧
      Measurable ξ₀ ∧
      (∀ n, (volume.restrict (Set.Icc (0 : ℝ) 1)).map (ξ n) = (μs n : Measure X)) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map ξ₀ = (μ : Measure X) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), Tendsto (fun n ↦ ξ n t) atTop (𝓝 (ξ₀ t)) := by
  refine ⟨fun n ↦ (μs n).skorohodRep, μ.skorohodRep,
    fun n ↦ (μs n).measurable_skorohodRep, μ.measurable_skorohodRep,
    fun n ↦ ?_, ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact (μs n).map_skorohodRep_volume_Ioo
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact μ.map_skorohodRep_volume_Ioo
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto hμs

/-- The canonical Skorohod representative of a Dirac point mass `δ_c` is identically equal
to `c`. -/
theorem ProbabilityMeasure.skorohodRep_dirac {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (c : X) :
    ProbabilityMeasure.skorohodRep ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ =
      fun _ ↦ c := by
  let δ : ProbabilityMeasure X := ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩
  have hdef : defaultPt δ = c := by
    classical
    have hex : ∃ x : X, (δ : Measure X) {x} ≠ 0 := ⟨c, by simp [δ]⟩
    dsimp only [defaultPt]
    rw [dite_eq_left hex]
    by_contra hne
    have h0 : (Measure.dirac c) {hex.choose} = 0 := by
      rw [Measure.dirac_apply' c (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))]
    exact hex.choose_spec h0
  ext t
  dsimp only [ProbabilityMeasure.skorohodRep, limitPtProd]
  by_cases h : (dyadicSplit t).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (dyadicSplit t).2 ∈ Set.Ico (0 : ℝ) 1
  · rw [ite_eq_left h]
    have hc_mem : ∀ m : ℕ, c ∈ cell δ.nonempty (dyadicSplit t).1 m
        (branch δ (dyadicSplit t).1 (dyadicSplit t).2 m) := by
      intro m
      have hv := mem_cellIco_branch δ h.1 h.2 m
      have hlt : leftEnd δ (dyadicSplit t).1 m (branch δ (dyadicSplit t).1 (dyadicSplit t).2 m) <
          rightEnd δ (dyadicSplit t).1 m (branch δ (dyadicSplit t).1 (dyadicSplit t).2 m) :=
        lt_of_le_of_lt hv.1 hv.2
      rw [rightEnd] at hlt
      have hpos : 0 < (δ : Measure X).real
          (cell δ.nonempty (dyadicSplit t).1 m
            (branch δ (dyadicSplit t).1 (dyadicSplit t).2 m)) := by linarith
      dsimp [δ] at hpos
      by_contra hnc
      have h0 : (Measure.dirac c)
          (cell δ.nonempty (dyadicSplit t).1 m
            (branch δ (dyadicSplit t).1 (dyadicSplit t).2 m)) = 0 := by
        rw [Measure.dirac_apply' c (measurableSet_cell δ.nonempty _ _ _),
          Set.indicator_of_notMem hnc]
      rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have htend_c : Tendsto (approxPt δ (dyadicSplit t).1 (dyadicSplit t).2) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 / 2 : ℝ) ^ M < ε := by
        have htend : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        exact ((tendsto_order.mp htend).2 ε hε).exists
      refine ⟨M, fun m hm ↦ ?_⟩
      calc dist (approxPt δ (dyadicSplit t).1 (dyadicSplit t).2 m) c
          < (1 / 2 : ℝ) ^ m := dist_centerOf_lt δ.nonempty h.1 (hc_mem m)
        _ ≤ (1 / 2 : ℝ) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        _ < ε := hM
    exact tendsto_nhds_unique (tendsto_approxPt_limitPt δ h.1 h.2) htend_c
  · rw [ite_eq_right h]; exact hdef

/-- Almost-everywhere constant identity for `skorohodRep` at a Dirac point mass on `(0, 1)`. -/
theorem ProbabilityMeasure.skorohodRep_dirac_ae_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (c : X) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ProbabilityMeasure.skorohodRep ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ t =
        c :=
  Filter.Eventually.of_forall fun t ↦ congrFun (ProbabilityMeasure.skorohodRep_dirac c) t

/-- Concrete witness on `ℝ`: the canonical Skorohod representatives of `δ_{1/(n+1)}` converge
pointwise (and hence almost everywhere on `(0, 1)`) to the representative of `δ_0`. -/
theorem ProbabilityMeasure.ae_tendsto_skorohodRep_dirac_inv_nat :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto
        (fun n : ℕ ↦
          ProbabilityMeasure.skorohodRep
            (⟨Measure.dirac ((1 : ℝ) / (n + 1)), Measure.dirac.isProbabilityMeasure⟩ :
              ProbabilityMeasure ℝ) t)
        atTop
        (𝓝 (ProbabilityMeasure.skorohodRep
          (⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩ :
            ProbabilityMeasure ℝ) t)) := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  simp_rw [ProbabilityMeasure.skorohodRep_dirac]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end SkorohodRep

end MeasureTheory
