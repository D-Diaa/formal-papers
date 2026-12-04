module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Order.Filter.ENNReal

/-!
# Distance Sets, Pinned Distance Sets, and Upper Ball Set Density

Foundational metric and measure-theoretic definitions for distance-set geometry and large-scale
Euclidean distance problems: metric distance sets `PaperLib.Metric.distanceSet`, pinned distance
sets `PaperLib.Metric.pinnedDistanceSet`, asymptotic upper ball set density
`PaperLib.MeasureTheory.upperBallSetDensity` (and its real-valued counterpart
`PaperLib.MeasureTheory.upperBallSetDensityReal`), positive upper ball set density
`PaperLib.MeasureTheory.HasPositiveUpperBallSetDensity`, and the canonical statement of the
pinned Falconer distance set conjecture (`PaperLib.MeasureTheory.PinnedFalconerConjecture`).

## Main definitions

- `PaperLib.Metric.distanceSet`, `PaperLib.Metric.pinnedDistanceSet`: metric distance sets $D(A)$
  and pinned distance sets $D_x(A)$ on pseudometric spaces.
- `PaperLib.MeasureTheory.upperBallSetDensity`, `PaperLib.MeasureTheory.upperBallSetDensityReal`,
  `PaperLib.MeasureTheory.HasPositiveUpperBallSetDensity`: upper ball set density
  $\limsup_{R \to \infty} \mu(B(0, R) \cap A) / R^{\dim E}$ on finite-dimensional real normed
  spaces (normalized by $R^{\dim E}$ rather than $\mu(B(0, R))$).
- `PaperLib.MeasureTheory.PinnedFalconerConjecture`: pinned Falconer distance property in
  $d$-dimensional Euclidean space (conjectured for $d \ge 2$).

## Main results

- `PaperLib.Metric.distanceSet_def`, `PaperLib.Metric.pinnedDistanceSet_def`,
  `PaperLib.Metric.mem_distanceSet`, `PaperLib.Metric.mem_pinnedDistanceSet`,
  `PaperLib.Metric.pinnedDistanceSet_eq_image`, `PaperLib.Metric.distanceSet_eq_image_prod`,
  `PaperLib.Metric.distanceSet_eq_iUnion_pinnedDistanceSet`, `PaperLib.Metric.distanceSet_empty`,
  `PaperLib.Metric.pinnedDistanceSet_empty`, `PaperLib.Metric.pinnedDistanceSet_singleton`,
  `PaperLib.Metric.distanceSet_singleton`, `PaperLib.Metric.pinnedDistanceSet_subset_distanceSet`,
  `PaperLib.Metric.distanceSet_mono`, `PaperLib.Metric.pinnedDistanceSet_mono`,
  `PaperLib.Metric.pinnedDistanceSet_union`, `PaperLib.Metric.pinnedDistanceSet_iUnion`,
  `PaperLib.Metric.distanceSet_nonempty_iff`, `PaperLib.Metric.pinnedDistanceSet_nonempty_iff`,
  `PaperLib.Metric.distanceSet_image_isometry`,
  `PaperLib.Metric.pinnedDistanceSet_image_isometry`,
  `PaperLib.Metric.nonneg_of_mem_distanceSet`, `PaperLib.Metric.nonneg_of_mem_pinnedDistanceSet`,
  `PaperLib.Metric.dist_mem_pinnedDistanceSet`, `PaperLib.Metric.dist_mem_distanceSet`,
  `PaperLib.Metric.zero_mem_distanceSet_iff`, `PaperLib.Metric.zero_mem_pinnedDistanceSet_iff`,
  `PaperLib.Metric.pinnedDistanceSet_zero_image_sub`, `PaperLib.Metric.distanceSet_image_sub`:
  structural, monotonicity, union, isometry, and translation API.
- `PaperLib.IsCompact.pinnedDistanceSet`, `PaperLib.IsCompact.distanceSet`,
  `PaperLib.Set.Countable.pinnedDistanceSet`, `PaperLib.Set.Countable.distanceSet`,
  `PaperLib.IsClosed.measurableSet_pinnedDistanceSet`,
  `PaperLib.IsClosed.measurableSet_distanceSet`: compactness, countability, and Borel
  measurability for closed subsets of proper pseudometric spaces.
- `PaperLib.MeasureTheory.upperBallSetDensity_empty`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_empty`,
  `PaperLib.MeasureTheory.upperBallSetDensity_zero_measure`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_nonneg`,
  `PaperLib.MeasureTheory.upperBallSetDensity_mono`,
  `PaperLib.MeasureTheory.upperBallSetDensity_mono_measure`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_mono`,
  `PaperLib.MeasureTheory.upperBallSetDensity_union_le`,
  `PaperLib.MeasureTheory.upperBallSetDensity_smul`,
  `PaperLib.MeasureTheory.HasPositiveUpperBallSetDensity.mono`,
  `PaperLib.MeasureTheory.not_hasPositiveUpperBallSetDensity_empty`,
  `PaperLib.MeasureTheory.HasPositiveUpperBallSetDensity.nonempty`,
  `PaperLib.MeasureTheory.upperBallSetDensity_univ_real`,
  `PaperLib.MeasureTheory.hasPositiveUpperBallSetDensity_univ_real`: elementary density properties
  and a positive density witness on $\mathbb{R}$.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`,
  ISBN 0-521-46576-1.
- K. Falconer, *On the Hausdorff dimensions of distance sets*, Mathematika **32** (1985),
  206–212, `doi:10.1112/s0025579300010998`.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
- J. Bourgain, *A Szemerédi type theorem for sets of positive density in $\mathbb{R}^k$*,
  Israel J. Math. **54** (1986), 307–316, `doi:10.1007/bf02764959`.
- Y. Peres and W. Schlag, *Smoothness of projections, Bernoulli convolutions, and the dimension
  of exceptions*, Duke Math. J. **102** (2000), 193–251, `doi:10.1215/s0012-7094-00-10222-0`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Metric distance sets and pinned distance sets -/

namespace PaperLib.Metric

section PseudoMetric

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- The *distance set* $D(A) := \{\mathrm{dist}(x, y) \mid x, y \in A\}$ of a subset $A$ of a
pseudometric space. -/
def distanceSet (A : Set α) : Set ℝ :=
  {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, dist x y = r}

/-- The *pinned distance set* $D_x(A) := \{\mathrm{dist}(x, y) \mid y \in A\}$ of a subset $A$ of a
pseudometric space at a basepoint $x$. -/
def pinnedDistanceSet (x : α) (A : Set α) : Set ℝ :=
  {r : ℝ | ∃ y ∈ A, dist x y = r}

/-- Definitional unfolding of `PaperLib.Metric.distanceSet`. -/
theorem distanceSet_def (A : Set α) :
    distanceSet A = {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, dist x y = r} := by
  rfl

/-- Definitional unfolding of `PaperLib.Metric.pinnedDistanceSet`. -/
theorem pinnedDistanceSet_def (x : α) (A : Set α) :
    pinnedDistanceSet x A = {r : ℝ | ∃ y ∈ A, dist x y = r} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.distanceSet`. -/
@[grind =]
theorem mem_distanceSet {A : Set α} {r : ℝ} :
    r ∈ distanceSet A ↔ ∃ x ∈ A, ∃ y ∈ A, dist x y = r :=
  Iff.rfl

/-- Membership characterization for `PaperLib.Metric.pinnedDistanceSet`. -/
@[grind =]
theorem mem_pinnedDistanceSet {x : α} {A : Set α} {r : ℝ} :
    r ∈ pinnedDistanceSet x A ↔ ∃ y ∈ A, dist x y = r :=
  Iff.rfl

/-- `pinnedDistanceSet x A` is the image of `A` under `dist x`. -/
theorem pinnedDistanceSet_eq_image (x : α) (A : Set α) :
    pinnedDistanceSet x A = (fun y : α ↦ dist x y) '' A := by
  ext r
  simp [mem_pinnedDistanceSet]

/-- `distanceSet A` is the image of `A ×ˢ A` under `Function.uncurry dist`. -/
theorem distanceSet_eq_image_prod (A : Set α) :
    distanceSet A = (fun p : α × α ↦ dist p.1 p.2) '' (A ×ˢ A) := by
  ext r
  simp [mem_distanceSet]

/-- `distanceSet A` is the union of `pinnedDistanceSet x A` over all `x ∈ A`. -/
theorem distanceSet_eq_iUnion_pinnedDistanceSet (A : Set α) :
    distanceSet A = ⋃ x ∈ A, pinnedDistanceSet x A := by
  ext r
  simp [mem_distanceSet, mem_pinnedDistanceSet]

@[simp, grind =]
theorem distanceSet_empty : distanceSet (∅ : Set α) = ∅ := by
  ext r
  simp [mem_distanceSet]

@[simp, grind =]
theorem pinnedDistanceSet_empty (x : α) : pinnedDistanceSet x (∅ : Set α) = ∅ := by
  ext r
  simp [mem_pinnedDistanceSet]

@[simp, grind =]
theorem pinnedDistanceSet_singleton (x y : α) :
    pinnedDistanceSet x ({y} : Set α) = {dist x y} := by
  ext r
  simp [mem_pinnedDistanceSet, eq_comm]

@[simp, grind =]
theorem distanceSet_singleton (x : α) : distanceSet ({x} : Set α) = {0} := by
  ext r
  simp [mem_distanceSet, eq_comm]

/-- For every `x ∈ A`, the pinned distance set at `x` is contained in the full distance set. -/
theorem pinnedDistanceSet_subset_distanceSet {x : α} {A : Set α} (hx : x ∈ A) :
    pinnedDistanceSet x A ⊆ distanceSet A := fun _ ⟨y, hy, hr⟩ ↦ ⟨x, hx, y, hy, hr⟩

/-- `PaperLib.Metric.distanceSet` is monotone with respect to set inclusion. -/
theorem distanceSet_mono {A B : Set α} (h : A ⊆ B) : distanceSet A ⊆ distanceSet B :=
  fun _ ⟨x, hx, y, hy, hr⟩ ↦ ⟨x, h hx, y, h hy, hr⟩

/-- `PaperLib.Metric.pinnedDistanceSet` is monotone with respect to set inclusion. -/
theorem pinnedDistanceSet_mono (x : α) {A B : Set α} (h : A ⊆ B) :
    pinnedDistanceSet x A ⊆ pinnedDistanceSet x B :=
  fun _ ⟨y, hy, hr⟩ ↦ ⟨y, h hy, hr⟩

/-- `PaperLib.Metric.pinnedDistanceSet` distributes over binary unions. -/
theorem pinnedDistanceSet_union (x : α) (A B : Set α) :
    pinnedDistanceSet x (A ∪ B) = pinnedDistanceSet x A ∪ pinnedDistanceSet x B := by
  simp only [pinnedDistanceSet_eq_image, Set.image_union]

/-- `PaperLib.Metric.pinnedDistanceSet` distributes over indexed unions. -/
theorem pinnedDistanceSet_iUnion {ι : Sort*} (x : α) (A : ι → Set α) :
    pinnedDistanceSet x (⋃ i, A i) = ⋃ i, pinnedDistanceSet x (A i) := by
  simp only [pinnedDistanceSet_eq_image, Set.image_iUnion]

/-- `distanceSet A` is nonempty if and only if `A` is nonempty. -/
theorem distanceSet_nonempty_iff {A : Set α} : (distanceSet A).Nonempty ↔ A.Nonempty := by
  simp [distanceSet_eq_image_prod]

/-- `pinnedDistanceSet x A` is nonempty if and only if `A` is nonempty. -/
theorem pinnedDistanceSet_nonempty_iff {x : α} {A : Set α} :
    (pinnedDistanceSet x A).Nonempty ↔ A.Nonempty := by
  simp [pinnedDistanceSet_eq_image]

/-- Isometries preserve distance sets. -/
theorem distanceSet_image_isometry {f : α → β} (hf : Isometry f) (A : Set α) :
    distanceSet (f '' A) = distanceSet A := by
  ext r
  simp only [mem_distanceSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨x, hx, y, hy, (hf.dist_eq x y).symm.trans hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (hf.dist_eq x y).trans hr⟩

/-- Isometries send the pinned distance set at `x` of `A` to that at `f x` of `f '' A`. -/
theorem pinnedDistanceSet_image_isometry {f : α → β} (hf : Isometry f) (x : α) (A : Set α) :
    pinnedDistanceSet (f x) (f '' A) = pinnedDistanceSet x A := by
  ext r
  simp only [mem_pinnedDistanceSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨y, hy, (hf.dist_eq x y).symm.trans hr⟩
  · rintro ⟨y, hy, hr⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, (hf.dist_eq x y).trans hr⟩

/-- Every element of `distanceSet A` is nonnegative. -/
theorem nonneg_of_mem_distanceSet {A : Set α} {r : ℝ} (hr : r ∈ distanceSet A) : 0 ≤ r := by
  rcases hr with ⟨x, _, y, _, rfl⟩
  exact dist_nonneg

/-- Every element of `pinnedDistanceSet x A` is nonnegative. -/
theorem nonneg_of_mem_pinnedDistanceSet {x : α} {A : Set α} {r : ℝ}
    (hr : r ∈ pinnedDistanceSet x A) : 0 ≤ r := by
  rcases hr with ⟨y, _, rfl⟩
  exact dist_nonneg

/-- Witness: if `y ∈ A`, then `dist x y ∈ pinnedDistanceSet x A`. -/
theorem dist_mem_pinnedDistanceSet {x y : α} {A : Set α} (hy : y ∈ A) :
    dist x y ∈ pinnedDistanceSet x A :=
  ⟨y, hy, rfl⟩

/-- Witness: if `x ∈ A` and `y ∈ A`, then `dist x y ∈ distanceSet A`. -/
theorem dist_mem_distanceSet {x y : α} {A : Set α} (hx : x ∈ A) (hy : y ∈ A) :
    dist x y ∈ distanceSet A :=
  ⟨x, hx, y, hy, rfl⟩

/-- `0` belongs to `distanceSet A` if and only if `A` is nonempty. -/
theorem zero_mem_distanceSet_iff {A : Set α} : 0 ∈ distanceSet A ↔ A.Nonempty := by
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx, x, hx, dist_self x⟩

/-- In a metric space, `0 ∈ pinnedDistanceSet x A` if and only if `x ∈ A`. -/
theorem zero_mem_pinnedDistanceSet_iff {γ : Type*} [MetricSpace γ] {x : γ} {A : Set γ} :
    0 ∈ pinnedDistanceSet x A ↔ x ∈ A := by
  simp [mem_pinnedDistanceSet]

/-- Translating a set `A` by `-x` in a seminormed additive group centers the pinned distance set
at `0`. -/
theorem pinnedDistanceSet_zero_image_sub {E : Type*} [SeminormedAddCommGroup E] (x : E)
    (A : Set E) :
    pinnedDistanceSet (0 : E) ((fun y : E ↦ y - x) '' A) = pinnedDistanceSet x A := by
  ext r
  simp [mem_pinnedDistanceSet, dist_eq_norm, norm_sub_rev]

/-- Translating a set `A` by `-x` in a seminormed additive group preserves its distance set. -/
theorem distanceSet_image_sub {E : Type*} [SeminormedAddCommGroup E] (x : E) (A : Set E) :
    distanceSet ((fun y : E ↦ y - x) '' A) = distanceSet A :=
  distanceSet_image_isometry
    (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, sub_sub_sub_cancel_right]) A

end PseudoMetric

end PaperLib.Metric

section Regularity

open PaperLib.Metric

namespace PaperLib.IsCompact

/-- The pinned distance set of a compact subset of a pseudometric space is compact. -/
theorem pinnedDistanceSet {α : Type*} [PseudoMetricSpace α] (x : α) {A : Set α}
    (hA : _root_.IsCompact A) : _root_.IsCompact (PaperLib.Metric.pinnedDistanceSet x A) := by
  rw [pinnedDistanceSet_eq_image]
  exact hA.image (continuous_const.dist continuous_id)

/-- The distance set of a compact subset of a pseudometric space is compact. -/
theorem distanceSet {α : Type*} [PseudoMetricSpace α] {A : Set α}
    (hA : _root_.IsCompact A) : _root_.IsCompact (PaperLib.Metric.distanceSet A) := by
  rw [distanceSet_eq_image_prod]
  exact (hA.prod hA).image continuous_dist

end PaperLib.IsCompact

namespace PaperLib.Set.Countable

/-- The pinned distance set of a countable subset of a pseudometric space is countable. -/
theorem pinnedDistanceSet {α : Type*} [PseudoMetricSpace α] (x : α)
    {A : Set α} (hA : A.Countable) : (PaperLib.Metric.pinnedDistanceSet x A).Countable := by
  rw [pinnedDistanceSet_eq_image]
  exact hA.image _

/-- The distance set of a countable subset of a pseudometric space is countable. -/
theorem distanceSet {α : Type*} [PseudoMetricSpace α] {A : Set α}
    (hA : A.Countable) : (PaperLib.Metric.distanceSet A).Countable := by
  rw [distanceSet_eq_image_prod]
  exact (hA.prod hA).image _

end PaperLib.Set.Countable

namespace PaperLib.IsClosed

/-- In a proper pseudometric space, the pinned distance set of any closed set is Borel measurable
(being a countable union of compact subsets of `ℝ`). -/
theorem measurableSet_pinnedDistanceSet {α : Type*} [PseudoMetricSpace α]
    [ProperSpace α] (x : α) {A : Set α} (hA : _root_.IsClosed A) :
    MeasurableSet (PaperLib.Metric.pinnedDistanceSet x A) := by
  have hA_eq : A = ⋃ n : ℕ, A ∩ Metric.closedBall x (n : ℝ) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (dist y x)
    exact ⟨n, hy, hn⟩
  have himg : pinnedDistanceSet x A =
      ⋃ n : ℕ, pinnedDistanceSet x (A ∩ Metric.closedBall x (n : ℝ)) := by
    conv_lhs => rw [hA_eq]
    exact pinnedDistanceSet_iUnion x _
  rw [himg]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hcomp : _root_.IsCompact (A ∩ Metric.closedBall x (n : ℝ)) :=
    (isCompact_closedBall x (n : ℝ)).of_isClosed_subset
      (hA.inter Metric.isClosed_closedBall) Set.inter_subset_right
  exact (PaperLib.IsCompact.pinnedDistanceSet x hcomp).isClosed.measurableSet

/-- In a proper pseudometric space, the distance set of any closed set is Borel measurable
(being a countable union of compact subsets of `ℝ`). -/
theorem measurableSet_distanceSet {α : Type*} [PseudoMetricSpace α]
    [ProperSpace α] {A : Set α} (hA : _root_.IsClosed A) :
    MeasurableSet (PaperLib.Metric.distanceSet A) := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x₀, _⟩
  · simp
  have hprod : A ×ˢ A =
      ⋃ p : ℕ × ℕ,
        (A ∩ Metric.closedBall x₀ (p.1 : ℝ)) ×ˢ (A ∩ Metric.closedBall x₀ (p.2 : ℝ)) := by
    ext ⟨y, z⟩
    simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall,
      Prod.exists]
    constructor
    · rintro ⟨hy, hz⟩
      obtain ⟨m, hm⟩ := exists_nat_ge (dist y x₀)
      obtain ⟨n, hn⟩ := exists_nat_ge (dist z x₀)
      exact ⟨m, n, ⟨hy, hm⟩, ⟨hz, hn⟩⟩
    · rintro ⟨_, _, ⟨hy, _⟩, ⟨hz, _⟩⟩
      exact ⟨hy, hz⟩
  have himg : distanceSet A =
      ⋃ p : ℕ × ℕ,
        (fun q : α × α ↦ dist q.1 q.2) ''
          ((A ∩ Metric.closedBall x₀ (p.1 : ℝ)) ×ˢ (A ∩ Metric.closedBall x₀ (p.2 : ℝ))) := by
    rw [distanceSet_eq_image_prod, hprod, Set.image_iUnion]
  rw [himg]
  refine MeasurableSet.iUnion fun p ↦ ?_
  have hc1 : _root_.IsCompact (A ∩ Metric.closedBall x₀ (p.1 : ℝ)) :=
    (isCompact_closedBall x₀ (p.1 : ℝ)).of_isClosed_subset
      (hA.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hc2 : _root_.IsCompact (A ∩ Metric.closedBall x₀ (p.2 : ℝ)) :=
    (isCompact_closedBall x₀ (p.2 : ℝ)).of_isClosed_subset
      (hA.inter Metric.isClosed_closedBall) Set.inter_subset_right
  exact ((hc1.prod hc2).image continuous_dist).isClosed.measurableSet

end PaperLib.IsClosed

end Regularity

/-! ### Upper ball set density and the pinned Falconer conjecture -/

namespace PaperLib.MeasureTheory

section UpperBallSetDensity

/-- The *upper ball set density* of a subset `A ⊆ E` with respect to a measure `μ` on a
finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E`:
$\delta_\mu(A) := \limsup_{R \to +\infty} \mu(B(0, R) \cap A) / R^d \in [0, \infty]$.
Note that the denominator is normalized by $R^d$ rather than $\mu(B(0, R))$ (for an additive
Haar measure such as Lebesgue measure on $\mathbb{R}^d$, these differ by the factor
$\mu(B(0, 1))$). -/
noncomputable def upperBallSetDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [_hfin : FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) (A : Set E) : ℝ≥0∞ :=
  Filter.limsup
    (fun R : ℝ ↦ μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
    Filter.atTop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The real-valued part of `upperBallSetDensity μ A`. -/
noncomputable def upperBallSetDensityReal (μ : Measure E) (A : Set E) : ℝ :=
  (upperBallSetDensity μ A).toReal

/-- A subset `A ⊆ E` has *positive upper ball set density* with respect to `μ` if
`0 < upperBallSetDensity μ A`. -/
def HasPositiveUpperBallSetDensity (μ : Measure E) (A : Set E) : Prop :=
  0 < upperBallSetDensity μ A

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperBallSetDensity`. -/
theorem upperBallSetDensity_def (μ : Measure E) (A : Set E) :
    upperBallSetDensity μ A =
      Filter.limsup
        (fun R : ℝ ↦ μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
        Filter.atTop := by
  rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperBallSetDensityReal`. -/
theorem upperBallSetDensityReal_def (μ : Measure E) (A : Set E) :
    upperBallSetDensityReal μ A = (upperBallSetDensity μ A).toReal := by
  rfl

@[simp, grind =]
theorem hasPositiveUpperBallSetDensity_iff {μ : Measure E} {A : Set E} :
    HasPositiveUpperBallSetDensity μ A ↔ 0 < upperBallSetDensity μ A :=
  Iff.rfl

@[simp, grind =]
theorem upperBallSetDensity_empty (μ : Measure E) :
    upperBallSetDensity μ (∅ : Set E) = 0 := by
  simp [upperBallSetDensity_def]

@[simp, grind =]
theorem upperBallSetDensityReal_empty (μ : Measure E) :
    upperBallSetDensityReal μ (∅ : Set E) = 0 := by
  simp [upperBallSetDensityReal_def]

@[simp, grind =]
theorem upperBallSetDensity_zero_measure (A : Set E) :
    upperBallSetDensity (0 : Measure E) A = 0 := by
  simp [upperBallSetDensity_def]

/-- `upperBallSetDensityReal` is always nonnegative. -/
theorem upperBallSetDensityReal_nonneg (μ : Measure E) (A : Set E) :
    0 ≤ upperBallSetDensityReal μ A :=
  ENNReal.toReal_nonneg

/-- `upperBallSetDensity` is monotone with respect to set inclusion. -/
theorem upperBallSetDensity_mono (μ : Measure E) {A B : Set E} (h : A ⊆ B) :
    upperBallSetDensity μ A ≤ upperBallSetDensity μ B := by
  rw [upperBallSetDensity_def, upperBallSetDensity_def]
  exact Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun R ↦
      ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_right _ h)) _)
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le)
    (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)

/-- `upperBallSetDensity` is monotone in the measure. -/
theorem upperBallSetDensity_mono_measure {μ ν : Measure E} (hμν : μ ≤ ν) (A : Set E) :
    upperBallSetDensity μ A ≤ upperBallSetDensity ν A := by
  rw [upperBallSetDensity_def, upperBallSetDensity_def]
  exact Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun R ↦
      ENNReal.div_le_div_right (hμν (Metric.ball (0 : E) R ∩ A)) _)
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le)
    (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)

/-- `upperBallSetDensityReal` is monotone under set inclusion whenever the larger set has finite
upper ball set density. -/
theorem upperBallSetDensityReal_mono (μ : Measure E) {A B : Set E} (h : A ⊆ B)
    (hB : upperBallSetDensity μ B ≠ ⊤) :
    upperBallSetDensityReal μ A ≤ upperBallSetDensityReal μ B :=
  ENNReal.toReal_mono hB (upperBallSetDensity_mono μ h)

private lemma ennreal_limsup_add_le_atTop (u v : ℝ → ℝ≥0∞) :
    Filter.limsup (fun R ↦ u R + v R) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop := by
  by_cases hu : Filter.limsup u Filter.atTop = ⊤
  · simp [hu]
  by_cases hv : Filter.limsup v Filter.atTop = ⊤
  · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_half : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hε.ne', by simp⟩
  have hu_lt : Filter.limsup u Filter.atTop < Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hu hε_half
  have hv_lt : Filter.limsup v Filter.atTop < Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hv hε_half
  have hev_u : ∀ᶠ R in Filter.atTop, u R < Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt hu_lt (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  have hev_v : ∀ᶠ R in Filter.atTop, v R < Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt hv_lt (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le) ?_
  filter_upwards [hev_u, hev_v] with R hRu hRv
  calc u R + v R
      ≤ (Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2) +
          (Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2) :=
        add_le_add hRu.le hRv.le
    _ = Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- `upperBallSetDensity` is subadditive under binary unions. -/
theorem upperBallSetDensity_union_le (μ : Measure E) (A B : Set E) :
    upperBallSetDensity μ (A ∪ B) ≤
      upperBallSetDensity μ A + upperBallSetDensity μ B := by
  rw [upperBallSetDensity_def, upperBallSetDensity_def, upperBallSetDensity_def]
  have hpoint :
      Filter.limsup
        (fun R : ℝ ↦
          μ (Metric.ball (0 : E) R ∩ (A ∪ B)) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
        Filter.atTop ≤
      Filter.limsup
        (fun R : ℝ ↦
          μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) +
          μ (Metric.ball (0 : E) R ∩ B) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
        Filter.atTop := by
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun R ↦ ?_)
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    rw [Set.inter_union_distrib_left, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (measure_union_le _ _) _
  exact hpoint.trans (ennreal_limsup_add_le_atTop _ _)

/-- Scaling a measure by a finite constant scales `upperBallSetDensity` by the same constant. -/
theorem upperBallSetDensity_smul (μ : Measure E) {c : ℝ≥0∞} (hc : c ≠ ⊤) (A : Set E) :
    upperBallSetDensity (c • μ) A = c * upperBallSetDensity μ A := by
  simp only [upperBallSetDensity_def, smul_apply, smul_eq_mul, mul_div_assoc]
  exact ENNReal.limsup_const_mul_of_ne_top hc

/-- Positive upper ball set density is monotone under set inclusion. -/
theorem HasPositiveUpperBallSetDensity.mono {μ : Measure E} {A B : Set E}
    (hA : HasPositiveUpperBallSetDensity μ A) (hsub : A ⊆ B) :
    HasPositiveUpperBallSetDensity μ B :=
  lt_of_lt_of_le hA (upperBallSetDensity_mono μ hsub)

/-- Negative witness: the empty set does not have positive upper ball set density. -/
theorem not_hasPositiveUpperBallSetDensity_empty (μ : Measure E) :
    ¬ HasPositiveUpperBallSetDensity μ (∅ : Set E) := by
  simp

/-- Every set with positive upper ball set density is nonempty. -/
theorem HasPositiveUpperBallSetDensity.nonempty {μ : Measure E} {A : Set E}
    (hA : HasPositiveUpperBallSetDensity μ A) : A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact not_hasPositiveUpperBallSetDensity_empty μ hA

/-- Positive witness: on `ℝ`, the ambient set `Set.univ` has upper ball set density `2` with
respect to Lebesgue measure. -/
theorem upperBallSetDensity_univ_real :
    upperBallSetDensity (volume : Measure ℝ) (Set.univ : Set ℝ) = 2 := by
  rw [upperBallSetDensity_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hev :
      (fun R : ℝ ↦
        (volume : Measure ℝ) (Metric.ball (0 : ℝ) R ∩ Set.univ) /
          ENNReal.ofReal (R ^ Module.finrank ℝ ℝ)) =ᶠ[Filter.atTop]
      fun _ : ℝ ↦ (2 : ℝ≥0∞) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Set.inter_univ, hfin, pow_one, Real.volume_ball, ← ENNReal.ofReal_div_of_pos hR,
      mul_div_cancel_right₀ _ hR.ne', ENNReal.ofReal_ofNat]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Positive witness: on `ℝ`, `Set.univ` has positive upper ball set density with respect to
Lebesgue measure. -/
theorem hasPositiveUpperBallSetDensity_univ_real :
    HasPositiveUpperBallSetDensity (volume : Measure ℝ) (Set.univ : Set ℝ) := by
  rw [hasPositiveUpperBallSetDensity_iff, upperBallSetDensity_univ_real]
  norm_num

end UpperBallSetDensity

section OpenProblems

/-- **Pinned Falconer distance property** in dimension `d` (conjectured for `d ≥ 2`): every
Borel measurable subset `A ⊆ ℝ^d` with `dimH A > d / 2` admits a basepoint `x ∈ A` whose pinned
distance set `PaperLib.Metric.pinnedDistanceSet x A ⊆ ℝ` has positive one-dimensional Lebesgue
outer measure.

The classical pinned Falconer distance set conjecture asserts `PinnedFalconerConjecture d` for
every integer `d ≥ 2` (whereas for `d = 1`, the corresponding statement is false). -/
def PinnedFalconerConjecture (d : ℕ) : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
    ENNReal.ofReal ((d : ℝ) / 2) < dimH A →
      ∃ x ∈ A, 0 < volume (PaperLib.Metric.pinnedDistanceSet x A)

/-- Definitional unfolding of `PaperLib.MeasureTheory.PinnedFalconerConjecture`. -/
theorem pinnedFalconerConjecture_def (d : ℕ) :
    PinnedFalconerConjecture d =
      (∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
        ENNReal.ofReal ((d : ℝ) / 2) < dimH A →
          ∃ x ∈ A, 0 < volume (PaperLib.Metric.pinnedDistanceSet x A)) := by
  rfl

end OpenProblems

end PaperLib.MeasureTheory
