module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Zero-Boundary Coupling and Convergence in Probability

Topological and measure-theoretic machinery for stability of discrete or finite-valued classifiers
under small perturbations away from measure-zero boundaries:

1. **Frontier neighborhoods and vertical-segment stability**: open metric thickenings
   `ProbabilityTheory.frontierNbhd S ε = Metric.thickening ε (frontier S)` (which vanish when
   `frontier S = ∅`, avoiding the totalized `Metric.infDist x ∅ = 0` pitfall), topological
   constancy on preconnected sets disjoint from `frontier S`, and vertical-segment invariance
   `(u, x) ∈ S ↔ (u, y) ∈ S` when `dist (u, x) (u, y) < r` and `(u, y) ∉ frontierNbhd S r` (or
   `dist (u, x) (u, y) < Metric.infDist (u, y) (frontier S)`).
2. **Shrinking neighborhood measure convergence**: for any finite Borel-open-measurable measure `ν`
   with `ν (frontier S) = 0`, `ν (frontierNbhd S ε) → 0` as `ε → 0⁺`, together with the
   `(frontier S).Nonempty`-guarded `Metric.infDist` formulation and finite unions over classifiers.
3. **Absolute continuity of finite Gaussian mixtures**: finite convex mixtures of nondegenerate
   `gaussianReal` distributions and independent sums `G + B` with `G ~ gaussianReal m v` (`0 < v`)
   and finitely valued `B` are absolutely continuous with respect to Lebesgue `volume`.
4. **Zero-boundary Hamming mismatch convergence in probability**: if normalized squared distances
   `(N n)⁻¹ * ∑ i ∈ S n, (h n i - h_tilde n i) ^ 2` converge to `0` in probability, `U n i` and
   `h_tilde n i` are independent with marginal laws controlled by `(μ_U, ν)`, and every level-set
   frontier of `c` has `(μ_U.prod ν)`-measure `0`, then the normalized Hamming mismatch
   `(N n)⁻¹ * #{i ∈ S n | c (U n i, h n i) ≠ c (U n i, h_tilde n i)}` converges to `0` in
   probability.
5. **Concrete witnesses**: the half-plane threshold classifier `c (u, x) = decide (0 ≤ x)` with
   frontier `ℝ × {0}`, positive per-coordinate mismatch probability, vanishing Hamming mismatch
   limit, and a nondegenerate two-component Gaussian mixture witness.

## Main declarations

* `ProbabilityTheory.frontierNbhd`, `ProbabilityTheory.frontierNbhd_def`,
  `ProbabilityTheory.mem_frontierNbhd_iff`, `ProbabilityTheory.mem_frontierNbhd_iff_infDist_lt`:
  open metric thickening of `frontier S` guarded against `frontier S = ∅`.
* `ProbabilityTheory.isPreconnected_mem_iff_mem_of_disjoint_frontier`,
  `ProbabilityTheory.mem_iff_mem_of_notMem_frontierNbhd`,
  `ProbabilityTheory.mem_iff_mem_of_dist_lt_infDist_frontier`: connected-set and vertical-segment
  invariance away from the frontier.
* `ProbabilityTheory.tendsto_measure_frontierNbhd_zero`,
  `ProbabilityTheory.tendsto_measure_infDist_frontier_lt_zero`: convergence to `0` of shrinking
  frontier-neighborhood measures.
* `ProbabilityTheory.absCont_volume_of_finite_mixture_gaussianReal`,
  `ProbabilityTheory.absCont_volume_add_of_indep_gaussianReal`: Lebesgue absolute continuity of
  finite nondegenerate Gaussian mixtures and independent finite-range shifts.
* `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null`,
  `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_prod_volume_null`: zero-boundary
  Hamming mismatch convergence in probability.
* `ProbabilityTheory.thresholdClassifier`,
  `ProbabilityTheory.exists_nontrivial_zeroBoundaryCoupling_witness`,
  `ProbabilityTheory.exists_nontrivial_finite_mixture_gaussianReal_witness`: non-trivial witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Frontier Neighborhoods and Vertical-Segment Stability -/

section FrontierNeighborhood

variable {X : Type*} [PseudoMetricSpace X]

/-- Open `ε`-neighborhood of `frontier S`, defined via `Metric.thickening ε (frontier S)` so that
empty-frontier clopen sets have empty `ε`-neighborhoods despite Mathlib's totalized
`Metric.infDist x ∅ = 0`. -/
def frontierNbhd (S : Set X) (ε : ℝ) : Set X :=
  Metric.thickening ε (frontier S)

/-- Definitional expansion of `ProbabilityTheory.frontierNbhd`. -/
theorem frontierNbhd_def (S : Set X) (ε : ℝ) :
    frontierNbhd S ε = Metric.thickening ε (frontier S) := by
  rw [frontierNbhd]

/-- Pointwise membership characterization of `ProbabilityTheory.frontierNbhd`. -/
@[simp, grind =]
theorem mem_frontierNbhd_iff (S : Set X) (ε : ℝ) (x : X) :
    x ∈ frontierNbhd S ε ↔ ∃ z ∈ frontier S, dist x z < ε := by
  rw [frontierNbhd_def, Metric.mem_thickening_iff]

/-- On sets with nonempty frontier, `ProbabilityTheory.frontierNbhd` coincides with the sublevel
set `Metric.infDist x (frontier S) < ε`. -/
theorem mem_frontierNbhd_iff_infDist_lt {S : Set X} (hne : (frontier S).Nonempty)
    {ε : ℝ} {x : X} :
    x ∈ frontierNbhd S ε ↔ Metric.infDist x (frontier S) < ε := by
  rw [frontierNbhd_def, Metric.mem_thickening_iff_infDist_lt hne]

/-- If `frontier S = ∅`, then `frontierNbhd S ε = ∅` for every `ε`. -/
theorem frontierNbhd_empty_frontier {S : Set X} (hS : frontier S = ∅) (ε : ℝ) :
    frontierNbhd S ε = ∅ := by
  rw [frontierNbhd_def, hS, Metric.thickening_empty]

/-- The frontier neighborhood of the empty set is empty. -/
@[simp]
theorem frontierNbhd_empty (ε : ℝ) : frontierNbhd (∅ : Set X) ε = ∅ := by
  rw [frontierNbhd_def, frontier_empty, Metric.thickening_empty]

/-- The frontier neighborhood of `Set.univ` is empty. -/
@[simp]
theorem frontierNbhd_univ (ε : ℝ) : frontierNbhd (Set.univ : Set X) ε = ∅ := by
  rw [frontierNbhd_def, frontier_univ, Metric.thickening_empty]

/-- Contrast showing why `(frontier S).Nonempty` is necessary in
`ProbabilityTheory.tendsto_measure_infDist_frontier_lt_zero`: for `S = Set.univ` and `0 < ε`,
`frontierNbhd Set.univ ε = ∅` whereas `{p : X | Metric.infDist p (frontier Set.univ) < ε}`
equals `Set.univ` because `Metric.infDist p ∅ = 0`. -/
theorem setOf_infDist_frontier_univ_lt {ε : ℝ} (hε : 0 < ε) :
    {p : X | Metric.infDist p (frontier (Set.univ : Set X)) < ε} = Set.univ := by
  ext p
  simp [Metric.infDist_empty, hε]

/-- For nonpositive radius `ε ≤ 0`, `frontierNbhd S ε = ∅`. -/
theorem frontierNbhd_of_nonpos (S : Set X) {ε : ℝ} (hε : ε ≤ 0) :
    frontierNbhd S ε = ∅ := by
  rw [frontierNbhd_def, Metric.thickening_of_nonpos hε]

/-- Complementing `S` preserves `ProbabilityTheory.frontierNbhd`. -/
@[simp]
theorem frontierNbhd_compl (S : Set X) (ε : ℝ) :
    frontierNbhd Sᶜ ε = frontierNbhd S ε := by
  rw [frontierNbhd_def, frontierNbhd_def, frontier_compl]

/-- Every frontier neighborhood `frontierNbhd S ε` is open. -/
theorem isOpen_frontierNbhd (S : Set X) (ε : ℝ) : IsOpen (frontierNbhd S ε) := by
  rw [frontierNbhd_def]
  exact Metric.isOpen_thickening

/-- Every frontier neighborhood `frontierNbhd S ε` is measurable in an
`OpensMeasurableSpace`. -/
theorem measurableSet_frontierNbhd [MeasurableSpace X] [OpensMeasurableSpace X]
    (S : Set X) (ε : ℝ) : MeasurableSet (frontierNbhd S ε) :=
  (isOpen_frontierNbhd S ε).measurableSet

/-- Monotonicity of `ProbabilityTheory.frontierNbhd` in the radius `ε`. -/
@[gcongr]
theorem frontierNbhd_mono (S : Set X) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    frontierNbhd S ε₁ ⊆ frontierNbhd S ε₂ := by
  rw [frontierNbhd_def, frontierNbhd_def]
  exact Metric.thickening_mono hle (frontier S)

/-- For `0 < ε`, the frontier is contained in `frontierNbhd S ε`. -/
theorem frontier_subset_frontierNbhd (S : Set X) {ε : ℝ} (hε : 0 < ε) :
    frontier S ⊆ frontierNbhd S ε := by
  rw [frontierNbhd_def]
  exact Metric.self_subset_thickening hε (frontier S)

/-- Since `frontier S` is closed, it equals the intersection of `frontierNbhd S ε` over all
positive radii `ε > 0`. -/
theorem iInter_pos_frontierNbhd_eq_frontier (S : Set X) :
    (⋂ (ε : ℝ) (_ : 0 < ε), frontierNbhd S ε) = frontier S := by
  simp_rw [frontierNbhd_def]
  rw [← Metric.closure_eq_iInter_thickening (frontier S), isClosed_frontier.closure_eq]

/-- Since `frontier S` is closed, it equals the countable intersection
`⋂ n : ℕ, frontierNbhd S (1 / (n + 1 : ℝ))`. -/
theorem iInter_nat_frontierNbhd_eq_frontier (S : Set X) :
    (⋂ n : ℕ, frontierNbhd S (1 / ((n : ℝ) + 1))) = frontier S := by
  apply Subset.antisymm
  · rw [← iInter_pos_frontierNbhd_eq_frontier S]
    refine subset_iInter₂ fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (iInter_subset _ n).trans (frontierNbhd_mono S hn.le)
  · refine subset_iInter fun n ↦ frontier_subset_frontierNbhd S (by positivity)

end FrontierNeighborhood

section ConnectedStability

/-- A preconnected set disjoint from `frontier S` is either contained in `S` or disjoint from
`S`. -/
theorem isPreconnected_subset_or_disjoint_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S C : Set X} (hC : IsPreconnected C) (hdisj : Disjoint C (frontier S)) :
    C ⊆ S ∨ Disjoint C S := by
  have hsub : C ⊆ interior S ∪ interior Sᶜ := by
    intro x hxC
    have hnf : x ∉ frontier S := disjoint_left.mp hdisj hxC
    by_cases hxS : x ∈ S
    · left
      by_contra hni
      exact hnf ((mem_frontier_iff_notMem_interior hxS).mpr hni)
    · right
      rw [← frontier_compl] at hnf
      by_contra hni
      exact hnf ((mem_frontier_iff_notMem_interior (by simpa using hxS)).mpr hni)
  have hdisj_int : Disjoint (interior S) (interior Sᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hC.subset_or_subset isOpen_interior isOpen_interior hdisj_int hsub with h1 | h2
  · exact Or.inl (h1.trans interior_subset)
  · exact Or.inr (Set.subset_compl_iff_disjoint_right.mp (h2.trans interior_subset))

/-- Any two points of a preconnected set disjoint from `frontier S` share membership in `S`. -/
theorem isPreconnected_mem_iff_mem_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S C : Set X} (hC : IsPreconnected C) (hdisj : Disjoint C (frontier S))
    {p q : X} (hp : p ∈ C) (hq : q ∈ C) : p ∈ S ↔ q ∈ S := by
  rcases isPreconnected_subset_or_disjoint_of_disjoint_frontier hC hdisj with hsub | hdisjS
  · exact ⟨fun _ ↦ hsub hq, fun _ ↦ hsub hp⟩
  · exact ⟨fun h ↦ False.elim (disjoint_left.mp hdisjS hp h),
      fun h ↦ False.elim (disjoint_left.mp hdisjS hq h)⟩

/-- The vertical line segment `t ↦ (u, (1 - t) • y + t • x)` for `t ∈ [0, 1]` is preconnected. -/
theorem isPreconnected_verticalSegment {α E : Type*} [TopologicalSpace α]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (u : α) (x y : E) :
    IsPreconnected ((fun t : ℝ ↦ (u, (1 - t) • y + t • x)) '' Set.Icc (0 : ℝ) 1) := by
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  fun_prop

/-- If `frontier S = ∅` (i.e. `S` is clopen), membership in `S` is constant along every vertical
fiber `{u} × E`. -/
theorem mem_iff_mem_of_frontier_eq_empty {α E : Type*} [TopologicalSpace α]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set (α × E)} (hS : frontier S = ∅) (u : α) (x y : E) :
    (u, x) ∈ S ↔ (u, y) ∈ S := by
  refine isPreconnected_mem_iff_mem_of_disjoint_frontier
    (isPreconnected_verticalSegment u x y) (by simp [hS]) ?_ ?_
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private theorem dist_verticalSegment_le {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : α) (x y : E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (u, (1 - t) • y + t • x) (u, y) ≤ dist (u, x) (u, y) := by
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm]
  have hsub : (1 - t) • y + t • x - y = t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- If `dist (u, x) (u, y) < r` and `(u, y) ∉ frontierNbhd S r`, then
`(u, x) ∈ S ↔ (u, y) ∈ S`. -/
theorem mem_iff_mem_of_notMem_frontierNbhd {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (α × E)} {u : α} {x y : E} {r : ℝ}
    (hdist : dist (u, x) (u, y) < r) (hnot : (u, y) ∉ frontierNbhd S r) :
    (u, x) ∈ S ↔ (u, y) ∈ S := by
  refine isPreconnected_mem_iff_mem_of_disjoint_frontier
    (isPreconnected_verticalSegment u x y) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    rintro p ⟨t, ht, rfl⟩ hp_front
    apply hnot
    rw [mem_frontierNbhd_iff]
    refine ⟨_, hp_front, ?_⟩
    rw [dist_comm]
    exact (dist_verticalSegment_le u x y ht).trans_lt hdist
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- Variant of `ProbabilityTheory.mem_iff_mem_of_notMem_frontierNbhd` phrased directly with
`Metric.thickening`. -/
theorem mem_iff_mem_of_notMem_thickening_frontier {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (α × E)} {u : α} {x y : E} {r : ℝ}
    (hdist : dist (u, x) (u, y) < r) (hnot : (u, y) ∉ Metric.thickening r (frontier S)) :
    (u, x) ∈ S ↔ (u, y) ∈ S :=
  mem_iff_mem_of_notMem_frontierNbhd hdist (by rwa [frontierNbhd_def])

/-- Vertical-segment stability away from `frontier S`: if
`dist (u, x) (u, y) < Metric.infDist (u, y) (frontier S)`, then `(u, x) ∈ S ↔ (u, y) ∈ S`.
Holds unconditionally without a nonemptiness hypothesis on `frontier S`, since
`Metric.infDist _ ∅ = 0` renders the hypothesis vacuous when `frontier S = ∅`. -/
theorem mem_iff_mem_of_dist_lt_infDist_frontier {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (α × E)} {u : α} {x y : E}
    (hdist : dist (u, x) (u, y) < Metric.infDist (u, y) (frontier S)) :
    (u, x) ∈ S ↔ (u, y) ∈ S := by
  refine mem_iff_mem_of_notMem_frontierNbhd hdist ?_
  rcases (frontier S).eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  · rw [mem_frontierNbhd_iff_infDist_lt h_ne]
    exact lt_irrefl _

/-- Scalar vertical-segment stability in `α × ℝ`: if
`|x - y| < Metric.infDist (u, y) (frontier S)`, then `(u, x) ∈ S ↔ (u, y) ∈ S`. -/
theorem mem_iff_mem_of_abs_sub_lt_infDist_frontier {α : Type*} [PseudoMetricSpace α]
    {S : Set (α × ℝ)} {u : α} {x y : ℝ}
    (hdist : |x - y| < Metric.infDist (u, y) (frontier S)) :
    (u, x) ∈ S ↔ (u, y) ∈ S := by
  refine mem_iff_mem_of_dist_lt_infDist_frontier ?_
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]

/-- Scalar vertical-segment stability in `α × ℝ` away from `frontierNbhd S r`: if
`|x - y| < r` and `(u, y) ∉ frontierNbhd S r`, then `(u, x) ∈ S ↔ (u, y) ∈ S`. -/
theorem mem_iff_mem_of_abs_sub_lt_notMem_frontierNbhd {α : Type*} [PseudoMetricSpace α]
    {S : Set (α × ℝ)} {u : α} {x y r : ℝ}
    (hdist : |x - y| < r) (hnot : (u, y) ∉ frontierNbhd S r) :
    (u, x) ∈ S ↔ (u, y) ∈ S := by
  refine mem_iff_mem_of_notMem_frontierNbhd ?_ hnot
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]

/-- Normed-space segment stability away from `frontierNbhd S r`: if `dist x y < r` and
`y ∉ frontierNbhd S r`, then `x ∈ S ↔ y ∈ S`. -/
theorem mem_iff_mem_of_notMem_frontierNbhd_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x y : E} {r : ℝ}
    (hdist : dist x y < r) (hnot : y ∉ frontierNbhd S r) : x ∈ S ↔ y ∈ S := by
  let C : Set E := (fun t : ℝ ↦ (1 - t) • y + t • x) '' Set.Icc (0 : ℝ) 1
  have hC : IsPreconnected C := by
    refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
    fun_prop
  refine isPreconnected_mem_iff_mem_of_disjoint_frontier hC ?_
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine disjoint_left.mpr ?_
  rintro p ⟨t, ht, rfl⟩ hp_front
  apply hnot
  rw [mem_frontierNbhd_iff]
  refine ⟨_, hp_front, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsub : (1 - t) • y + t • x - y = t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hdist

/-- Normed-space stability away from `frontier S`: if `dist x y < Metric.infDist y (frontier S)`,
then `x ∈ S ↔ y ∈ S`. -/
theorem mem_iff_mem_of_dist_lt_infDist_frontier_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x y : E}
    (hdist : dist x y < Metric.infDist y (frontier S)) : x ∈ S ↔ y ∈ S := by
  refine mem_iff_mem_of_notMem_frontierNbhd_normed hdist ?_
  rcases (frontier S).eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  · rw [mem_frontierNbhd_iff_infDist_lt h_ne]
    exact lt_irrefl _

end ConnectedStability

/-! ### 2. Shrinking Frontier-Neighborhood Measure Convergence -/

section ShrinkingMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `ν` is a finite measure with `ν (frontier S) = 0`, then the measures of the harmonic
open thickenings `frontierNbhd S (1 / (n + 1 : ℝ))` converge to `0`. -/
theorem tendsto_measure_frontierNbhd_nat_zero {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hnull : ν (frontier S) = 0) :
    Tendsto (fun n : ℕ ↦ ν (frontierNbhd S (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  have hm : ∀ n : ℕ, NullMeasurableSet (frontierNbhd S (1 / ((n : ℝ) + 1))) ν :=
    fun n ↦ (measurableSet_frontierNbhd S _).nullMeasurableSet
  have hanti : Antitone (fun n : ℕ ↦ frontierNbhd S (1 / ((n : ℝ) + 1))) := by
    intro m n hmn
    apply frontierNbhd_mono
    gcongr
  have hfin : ∃ n : ℕ, ν (frontierNbhd S (1 / ((n : ℝ) + 1))) ≠ ∞ :=
    ⟨0, measure_ne_top ν _⟩
  have ht := tendsto_measure_iInter_atTop hm hanti hfin
  rwa [iInter_nat_frontierNbhd_eq_frontier S, hnull] at ht

/-- For any finite measure `ν` on `X` with `ν (frontier S) = 0`,
`ν (frontierNbhd S ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_measure_frontierNbhd_zero {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hnull : ν (frontier S) = 0) :
    Tendsto (fun ε : ℝ ↦ ν (frontierNbhd S ε)) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hnat := (ENNReal.tendsto_nhds_zero.mp (tendsto_measure_frontierNbhd_nat_zero hnull)) δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnat
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hpos] with ε hε
  exact (measure_mono (frontierNbhd_mono S hε.2)).trans (hN N le_rfl)

/-- Real-valued measure version of `ProbabilityTheory.tendsto_measure_frontierNbhd_zero`. -/
theorem tendsto_measureReal_frontierNbhd_zero {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hnull : ν (frontier S) = 0) :
    Tendsto (fun ε : ℝ ↦ ν.real (frontierNbhd S ε)) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_frontierNbhd_zero hnull)

/-- Direct `Metric.thickening` phrasing of `ProbabilityTheory.tendsto_measure_frontierNbhd_zero`. -/
theorem tendsto_measure_thickening_frontier_zero {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hnull : ν (frontier S) = 0) :
    Tendsto (fun ε : ℝ ↦ ν (Metric.thickening ε (frontier S))) (𝓝[>] 0) (𝓝 0) := by
  simpa only [← frontierNbhd_def] using tendsto_measure_frontierNbhd_zero hnull

/-- Guarded `Metric.infDist` version of `ProbabilityTheory.tendsto_measure_frontierNbhd_zero`.
The nonemptiness hypothesis `(frontier S).Nonempty` is essential because `Metric.infDist p ∅ = 0`,
which would otherwise make `{p | Metric.infDist p ∅ < ε} = Set.univ` for `ε > 0`. -/
theorem tendsto_measure_infDist_frontier_lt_zero {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hne : (frontier S).Nonempty) (hnull : ν (frontier S) = 0) :
    Tendsto (fun ε : ℝ ↦ ν {p : X | p ∈ frontier S ∨ Metric.infDist p (frontier S) < ε})
      (𝓝[>] 0) (𝓝 0) := by
  have heq :
      (fun ε : ℝ ↦ ν {p : X | p ∈ frontier S ∨ Metric.infDist p (frontier S) < ε}) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ν (frontierNbhd S ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    congr 1
    ext p
    rw [Set.mem_ofPred_eq, mem_frontierNbhd_iff_infDist_lt hne]
    exact ⟨fun hp ↦ hp.elim (fun hpf ↦ by simpa [Metric.infDist_zero_of_mem hpf] using hε) id,
      Or.inr⟩
  exact (tendsto_measure_frontierNbhd_zero hnull).congr' heq.symm

private theorem tendsto_finset_sum_zero {β α : Type*} {l : Filter α}
    (s : Finset β) (f : β → α → ℝ≥0∞) (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    simpa only [zero_add] using h1.add h2

/-- For any finite family of sets `T b` whose frontiers all have `ν`-measure `0`, the measure of
their union of `ε`-frontier neighborhoods tends to `0` as `ε → 0⁺`. -/
theorem tendsto_measure_biUnion_frontierNbhd_zero {β : Type*} {ν : Measure X}
    [IsFiniteMeasure ν] (s : Finset β) (T : β → Set X)
    (hnull : ∀ b ∈ s, ν (frontier (T b)) = 0) :
    Tendsto (fun ε : ℝ ↦ ν (⋃ b ∈ s, frontierNbhd (T b) ε)) (𝓝[>] 0) (𝓝 0) := by
  have hsum :
      Tendsto (fun ε : ℝ ↦ ∑ b ∈ s, ν (frontierNbhd (T b) ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero s (fun b ε ↦ ν (frontierNbhd (T b) ε))
      fun b hb ↦ tendsto_measure_frontierNbhd_zero (hnull b hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun ε ↦ ?_)
  exact measure_biUnion_finset_le s (fun b ↦ frontierNbhd (T b) ε)

end ShrinkingMeasure

/-! ### 3. Absolute Continuity of Finite Gaussian Mixtures -/

section GaussianMixtures

/-- Any finite `ℝ≥0∞`-weighted combination of measures absolutely continuous with respect to `ν` is
absolutely continuous with respect to `ν`. -/
theorem absolutelyContinuous_finset_sum_smul {κ X : Type*} [MeasurableSpace X]
    (s : Finset κ) (w : κ → ℝ≥0∞) (μ : κ → Measure X) {ν : Measure X}
    (h : ∀ k ∈ s, μ k ≪ ν) :
    (∑ k ∈ s, w k • μ k) ≪ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine Measure.AbsolutelyContinuous.add_left ?_ ?_
    · exact (h k (Finset.mem_insert_self k s)).smul_left (w k)
    · exact ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)

/-- A finite mixture of nondegenerate real Gaussians `gaussianReal (m k) (v k)` (`v k ≠ 0`) is
absolutely continuous with respect to Lebesgue `volume`. -/
theorem absCont_volume_of_finite_mixture_gaussianReal_varying {κ : Type*}
    (s : Finset κ) (w : κ → ℝ≥0∞) (m : κ → ℝ) (v : κ → ℝ≥0)
    (hv : ∀ k ∈ s, v k ≠ 0) :
    (∑ k ∈ s, w k • gaussianReal (m k) (v k)) ≪ volume :=
  absolutelyContinuous_finset_sum_smul s w (fun k ↦ gaussianReal (m k) (v k)) fun k hk ↦
    gaussianReal_absolutelyContinuous (m k) (hv k hk)

/-- A finite mixture of shifted copies `(gaussianReal m v).map (· + b k)` with `0 < v` is
absolutely continuous with respect to Lebesgue `volume`. -/
theorem absCont_volume_of_finite_mixture_gaussianReal {κ : Type*}
    (s : Finset κ) (w : κ → ℝ≥0∞) (b : κ → ℝ) (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (∑ k ∈ s, w k • (gaussianReal m v).map (fun x ↦ x + b k)) ≪ volume := by
  simp_rw [gaussianReal_map_add_const]
  exact absCont_volume_of_finite_mixture_gaussianReal_varying s w (fun k ↦ m + b k)
    (fun _ ↦ v) fun _ _ ↦ hv.ne'

/-- Real-weighted variant of `ProbabilityTheory.absCont_volume_of_finite_mixture_gaussianReal`. -/
theorem absCont_volume_of_finite_mixture_gaussianReal_realWeights {κ : Type*}
    (s : Finset κ) (w : κ → ℝ) (b : κ → ℝ) (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (∑ k ∈ s, ENNReal.ofReal (w k) • (gaussianReal m v).map (fun x ↦ x + b k)) ≪ volume :=
  absCont_volume_of_finite_mixture_gaussianReal s (fun k ↦ ENNReal.ofReal (w k)) b m hv

private theorem finset_sum_measure_apply {κ X : Type*} [MeasurableSpace X]
    (s : Finset κ) (μ : κ → Measure X) (A : Set X) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]

/-- If `G` has law `gaussianReal m v`, `B` is `AEMeasurable` and a.e. supported in a finite set
`s : Finset ℝ`, and `G ⟂ᵢ[P] B`, then the law of `G + B` is the explicit finite mixture
`∑ b ∈ s, P {ω | B ω = b} • gaussianReal (m + b) v`. -/
theorem map_add_eq_sum_smul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G B : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hG : HasLaw G (gaussianReal m v) P) (hB : AEMeasurable B P) (hGB : G ⟂ᵢ[P] B)
    {s : Finset ℝ} (hs : ∀ᵐ ω ∂P, B ω ∈ (s : Set ℝ)) :
    P.map (fun ω ↦ G ω + B ω) = ∑ b ∈ s, P {ω | B ω = b} • gaussianReal (m + b) v := by
  have hGB_ae : AEMeasurable (fun ω ↦ G ω + B ω) P := hG.aemeasurable.add hB
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hGB_ae hA, finset_sum_measure_apply]
  have hAe_eq :
      ((fun ω ↦ G ω + B ω) ⁻¹' A) =ᵐ[P]
        ⋃ b ∈ s, (B ⁻¹' {b} ∩ (fun ω ↦ G ω + b) ⁻¹' A) := by
    filter_upwards [hs] with ω hω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro hmem
      exact ⟨B ω, hω, rfl, hmem⟩
    · rintro ⟨b, _, rfl, hmem⟩
      exact hmem
  rw [measure_congr hAe_eq, measure_biUnion_finset₀]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hind : (fun ω ↦ G ω + b) ⟂ᵢ[P] B :=
      hGB.comp (measurable_id.add measurable_const) measurable_id
    have hpre₂ : MeasurableSet ({b} : Set ℝ) := measurableSet_singleton b
    have hmul :
        P (B ⁻¹' {b} ∩ (fun ω ↦ G ω + b) ⁻¹' A) =
          P (B ⁻¹' {b}) * P ((fun ω ↦ G ω + b) ⁻¹' A) := by
      rw [Set.inter_comm]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A {b} hA hpre₂ |>.trans
        (mul_comm _ _)
    rw [hmul, smul_apply, smul_eq_mul]
    congr 1
    have hGb : HasLaw (fun ω ↦ G ω + b) (gaussianReal (m + b) v) P :=
      gaussianReal_add_const hG b
    rw [← hGb.map_eq, Measure.map_apply_of_aemeasurable hGb.aemeasurable hA]
  · intro b₁ _ b₂ _ hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro ω ⟨hb₁, _⟩ ⟨hb₂, _⟩
    exact hne (hb₁.symm.trans hb₂)
  · intro b _
    exact (hB.nullMeasurable (measurableSet_singleton b)).inter
      ((hG.aemeasurable.add_const b).nullMeasurable hA)

/-- If `G` has nondegenerate Gaussian law `gaussianReal m v` (`0 < v`), `B` is `AEMeasurable` and
a.e. supported in a finite set `s : Finset ℝ`, and `G ⟂ᵢ[P] B`, then `P.map (G + B) ≪ volume`. -/
theorem absCont_volume_add_of_indep_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G B : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hG : HasLaw G (gaussianReal m v) P) (hB : AEMeasurable B P) (hGB : G ⟂ᵢ[P] B)
    {s : Finset ℝ} (hs : ∀ᵐ ω ∂P, B ω ∈ (s : Set ℝ)) :
    P.map (fun ω ↦ G ω + B ω) ≪ volume := by
  rw [map_add_eq_sum_smul_gaussianReal hG hB hGB hs]
  exact absCont_volume_of_finite_mixture_gaussianReal_varying s
    (fun b ↦ P {ω | B ω = b}) (fun b ↦ m + b) (fun _ ↦ v) fun _ _ ↦ hv.ne'

/-- Variant of `ProbabilityTheory.absCont_volume_add_of_indep_gaussianReal` requiring only
`(Set.range B).Finite`. -/
theorem absCont_volume_add_of_indep_finiteRange_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G B : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hG : HasLaw G (gaussianReal m v) P) (hB : AEMeasurable B P) (hGB : G ⟂ᵢ[P] B)
    (hfin : (Set.range B).Finite) :
    P.map (fun ω ↦ G ω + B ω) ≪ volume := by
  refine absCont_volume_add_of_indep_gaussianReal hv hG hB hGB (s := hfin.toFinset) ?_
  exact ae_of_all P fun ω ↦ hfin.mem_toFinset.mpr ⟨ω, rfl⟩

/-- Variant of `ProbabilityTheory.absCont_volume_add_of_indep_gaussianReal` for an independent
shift `g ∘ Z` factoring through a finite type `γ`. -/
theorem absCont_volume_add_of_indep_comp_finite_gaussianReal {Ω γ : Type*} [MeasurableSpace Ω]
    [Finite γ] {P : Measure Ω} {G : Ω → ℝ} {Z : Ω → γ} (g : γ → ℝ) {m : ℝ} {v : ℝ≥0}
    (hv : 0 < v) (hG : HasLaw G (gaussianReal m v) P)
    (hB : AEMeasurable (fun ω ↦ g (Z ω)) P) (hGB : G ⟂ᵢ[P] fun ω ↦ g (Z ω)) :
    P.map (fun ω ↦ G ω + g (Z ω)) ≪ volume :=
  absCont_volume_add_of_indep_finiteRange_gaussianReal hv hG hB hGB
    ((Set.toFinite (Set.range g)).subset (Set.range_comp_subset_range Z g))

end GaussianMixtures

/-! ### 4. Zero-Boundary Hamming Mismatch Convergence in Probability -/

section HammingConvergence

private theorem prod_smul_smul_le {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} {ν₁ ν₂ : Measure ℝ}
    (C₁ C₂ : ℝ≥0) [IsFiniteMeasure ν₂]
    (hμ : μ₁ ≤ (C₁ : ℝ≥0∞) • μ₂) (hν : ν₁ ≤ (C₂ : ℝ≥0∞) • ν₂) :
    μ₁.prod ν₁ ≤ ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) • (μ₂.prod ν₂) := by
  have hfin : IsFiniteMeasure ((C₂ : ℝ≥0∞) • ν₂) := Measure.smul_finite ν₂ ENNReal.coe_ne_top
  refine (Measure.prod_mono hμ hν).trans_eq ?_
  ext s hs
  rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs, smul_eq_mul]
  rw [lintegral_smul_measure]
  simp_rw [smul_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
  rw [← mul_assoc, ENNReal.coe_mul]

/-- General zero-boundary Hamming mismatch convergence in probability for arbitrary finite index
subsets `S n : Finset (ι n)` with `((S n).card : ℝ) ≤ M * N n` and uniform domination of the
marginal laws of `U n i` and `h_tilde n i` by finite reference measures `μ_U` and `ν`. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_null_of_le_smul
    {Ω α β : Type*} {ι : ℕ → Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (ι n)) (M : ℝ) (hM : 0 ≤ M)
    (hcard : ∀ᶠ n in atTop, ((S n).card : ℝ) ≤ M * (N n : ℝ))
    {μ_U : Measure α} [IsFiniteMeasure μ_U] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (C₁ C₂ : ℝ≥0)
    {U : (n : ℕ) → ι n → Ω → α} {h h_tilde : (n : ℕ) → ι n → Ω → ℝ} {c : α × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (μ_U.prod ν) (frontier (c ⁻¹' {b})) = 0)
    (hU_meas : ∀ n (i : ι n), AEMeasurable (U n i) P)
    (h_tilde_meas : ∀ n (i : ι n), AEMeasurable (h_tilde n i) P)
    (hU_dom : ∀ n (i : ι n), P.map (U n i) ≤ (C₁ : ℝ≥0∞) • μ_U)
    (h_tilde_dom : ∀ n (i : ι n), P.map (h_tilde n i) ≤ (C₂ : ℝ≥0∞) • ν)
    (h_indep : ∀ n (i : ι n), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  classical
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  rw [← eventually_atTop]
  let r : ℝ≥0∞ := min η 1
  have hr_pos : 0 < r := lt_min hη zero_lt_one
  have hr_le : r ≤ η := min_le_left _ _
  let s_vals : Finset β := hc_fin.toFinset
  let B : ℝ → Set (α × ℝ) := fun ε ↦ ⋃ b ∈ s_vals, frontierNbhd (c ⁻¹' {b}) ε
  have hB_open : ∀ ε : ℝ, IsOpen (B ε) :=
    fun ε ↦ isOpen_biUnion fun b _ ↦ isOpen_frontierNbhd (c ⁻¹' {b}) ε
  have hB_meas : ∀ ε : ℝ, MeasurableSet (B ε) := fun ε ↦ (hB_open ε).measurableSet
  have hB_tendsto : Tendsto (fun ε : ℝ ↦ (μ_U.prod ν) (B ε)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_measure_biUnion_frontierNbhd_zero s_vals (fun b ↦ c ⁻¹' {b}) fun b hb ↦ ?_
    exact hc_null b (hc_fin.mem_toFinset.mp hb)
  let K : ℝ≥0∞ := ENNReal.ofReal M * ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞)
  have hK_ne_top : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hKB_tendsto : Tendsto (fun ε : ℝ ↦ K * (μ_U.prod ν) (B ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hB_tendsto (Or.inr hK_ne_top)
  let t₂ : ℝ≥0∞ := ENNReal.ofReal (δ / 2) * (r / 2)
  have ht₂_pos : 0 < t₂ := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne' ?_
    exact (ENNReal.div_pos_iff.mpr ⟨hr_pos.ne', ENNReal.ofNat_ne_top⟩).ne'
  obtain ⟨ε, hε_bound, hε_pos⟩ :=
    (((ENNReal.tendsto_nhds_zero.mp hKB_tendsto) t₂ ht₂_pos).and self_mem_nhdsWithin).exists
  have hε_pos' : (0 : ℝ) < ε := hε_pos
  have hl2_evt :
      ∀ᶠ n in atTop,
        P {ω | (δ / 2) * ε ^ 2 ≤
          dist ((N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) 0} ≤ r / 2 := by
    have hδ_sq_pos : 0 < (δ / 2) * ε ^ 2 := by positivity
    have h_ten := (tendstoInMeasure_iff_dist.mp h_l2) ((δ / 2) * ε ^ 2) hδ_sq_pos
    exact eventually_atTop.mpr ((ENNReal.tendsto_atTop_zero.mp h_ten) (r / 2)
      (ENNReal.div_pos_iff.mpr ⟨hr_pos.ne', ENNReal.ofNat_ne_top⟩))
  filter_upwards [hcard, hl2_evt] with n hn_card hn_l2
  let Z : Ω → ℝ := fun ω ↦
    (N n : ℝ)⁻¹ * (((S n).filter
      (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ)
  let Z₁ : Ω → ℝ := fun ω ↦
    (N n : ℝ)⁻¹ * (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ)
  let Z₂ : Ω → ℝ := fun ω ↦
    (N n : ℝ)⁻¹ * (((S n).filter (fun i ↦ (U n i ω, h_tilde n i ω) ∈ B ε)).card : ℝ)
  have hZ_le : ∀ ω, Z ω ≤ Z₁ ω + Z₂ ω := by
    intro ω
    have hsub :
        (S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω)) ⊆
          (S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|) ∪
          (S n).filter (fun i ↦ (U n i ω, h_tilde n i ω) ∈ B ε) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢
      refine (lt_or_ge |h n i ω - h_tilde n i ω| ε).elim (fun hlt ↦ Or.inr ⟨hi.1, ?_⟩)
        (fun hge ↦ Or.inl ⟨hi.1, hge⟩)
      refine mem_biUnion (hc_fin.mem_toFinset.mpr ⟨(U n i ω, h_tilde n i ω), rfl⟩) ?_
      by_contra hnot
      have hdist : dist (U n i ω, h n i ω) (U n i ω, h_tilde n i ω) < ε := by
        rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have hmem := mem_iff_mem_of_notMem_frontierNbhd hdist hnot
      have h_in : (U n i ω, h_tilde n i ω) ∈ c ⁻¹' {c (U n i ω, h_tilde n i ω)} := rfl
      exact hi.2 ((hmem.mpr h_in) : c (U n i ω, h n i ω) = c (U n i ω, h_tilde n i ω))
    have hcard_le :
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ) ≤
          ((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card +
          ((S n).filter (fun i ↦ (U n i ω, h_tilde n i ω) ∈ B ε)).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    dsimp [Z, Z₁, Z₂]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hset_sub :
      {ω | δ ≤ dist (Z ω) 0} ⊆ {ω | δ / 2 ≤ Z₁ ω} ∪ {ω | δ / 2 ≤ Z₂ ω} := by
    intro ω hω
    have hZ_ge : δ ≤ Z ω := by
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [Z]; positivity)] at hω
      exact hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hZ_le ω]
  have hP₁ : P {ω | δ / 2 ≤ Z₁ ω} ≤ r / 2 := by
    refine le_trans (measure_mono fun ω hω ↦ ?_) hn_l2
    have hZ₁_le :
        Z₁ ω ≤ ε⁻¹ ^ 2 * ((N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) := by
      have hcard_sq :
          (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ) * ε ^ 2 ≤
            ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 := by
        calc
          (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ) * ε ^ 2
              = ∑ _i ∈ (S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|), ε ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ (S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|),
                (h n i ω - h_tilde n i ω) ^ 2 := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' : ε ≤ |h n i ω - h_tilde n i ω| := (Finset.mem_filter.mp hi).2
                nlinarith [abs_nonneg (h n i ω - h_tilde n i ω), sq_abs (h n i ω - h_tilde n i ω)]
          _ ≤ ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _
      have hcard_inv :
          (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ) ≤
            ε⁻¹ ^ 2 * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 := by
        have hpos_sq : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε_pos'
        calc
          (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ)
              = ((((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ) * ε ^ 2) *
                  (ε ^ 2)⁻¹ := by
                rw [mul_inv_cancel_right₀ hpos_sq.ne']
          _ ≤ (∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) * (ε ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right hcard_sq (inv_nonneg.mpr hpos_sq.le)
          _ = ε⁻¹ ^ 2 * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 := by
                rw [inv_pow, mul_comm]
      dsimp [Z₁]
      calc
        (N n : ℝ)⁻¹ * (((S n).filter (fun i ↦ ε ≤ |h n i ω - h_tilde n i ω|)).card : ℝ)
            ≤ (N n : ℝ)⁻¹ * (ε⁻¹ ^ 2 * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) :=
              mul_le_mul_of_nonneg_left hcard_inv (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ε⁻¹ ^ 2 * ((N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) := by ring
    have hnonneg : 0 ≤ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hmul : (δ / 2) ≤ ε⁻¹ ^ 2 * ((N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2) :=
      le_trans hω hZ₁_le
    calc
      (δ / 2) * ε ^ 2
          ≤ (ε⁻¹ ^ 2 * ((N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2 := by
            field_simp [hε_pos'.ne']
  have hP₂ : P {ω | δ / 2 ≤ Z₂ ω} ≤ r / 2 := by
    let f : ι n → Ω → ℝ≥0∞ := fun i ω ↦ (B ε).indicator (fun _ ↦ 1) (U n i ω, h_tilde n i ω)
    let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (N n : ℝ)⁻¹ * ∑ i ∈ S n, f i ω
    have hf_meas : ∀ i, AEMeasurable (f i) P := fun i ↦
      ((measurable_const.indicator (hB_meas ε)).aemeasurable).comp_aemeasurable
        ((hU_meas n i).prodMk (h_tilde_meas n i))
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ S n, f i ω) P :=
      Finset.aemeasurable_fun_sum (S n) fun i _ ↦ hf_meas i
    have hg_meas : AEMeasurable g P := hsum_meas.const_mul _
    have hg_eq : ∀ ω, g ω = ENNReal.ofReal (Z₂ ω) := by
      intro ω
      have hcard_eq :
          (((S n).filter (fun i ↦ (U n i ω, h_tilde n i ω) ∈ B ε)).card : ℝ≥0∞) =
            ∑ i ∈ S n, f i ω := by
        simp_rw [f, Set.indicator_apply, Finset.sum_boole]
      dsimp [g, Z₂]
      rw [← hcard_eq, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_natCast]
    have hmarkov :
        ENNReal.ofReal (δ / 2) * P {ω | δ / 2 ≤ Z₂ ω} ≤ ∫⁻ ω, g ω ∂P := by
      have hsub_ge : {ω | δ / 2 ≤ Z₂ ω} ⊆ {ω | ENNReal.ofReal (δ / 2) ≤ g ω} := by
        intro ω hω
        rw [Set.mem_ofPred_eq, hg_eq ω]
        exact ENNReal.ofReal_le_ofReal hω
      refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hg_meas (ENNReal.ofReal (δ / 2)))
      exact mul_le_mul_right (measure_mono hsub_ge) _
    have hint_f :
        ∀ i : ι n, ∫⁻ ω, f i ω ∂P ≤ ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ_U.prod ν) (B ε) := by
      intro i
      have hmap_ind :
          ∫⁻ ω, f i ω ∂P = (P.map (fun ω ↦ (U n i ω, h_tilde n i ω))) (B ε) := by
        rw [← lintegral_indicator_one (hB_meas ε),
          lintegral_map' (measurable_one.indicator (hB_meas ε)).aemeasurable
            ((hU_meas n i).prodMk (h_tilde_meas n i))]
        rfl
      rw [hmap_ind, (indepFun_iff_map_prod_eq_prod_map_map (hU_meas n i)
        (h_tilde_meas n i)).mp (h_indep n i)]
      have hdom := prod_smul_smul_le C₁ C₂ (hU_dom n i) (h_tilde_dom n i)
      exact (hdom (B ε)).trans_eq (by simp [smul_eq_mul])
    have hint_g : ∫⁻ ω, g ω ∂P ≤ K * (μ_U.prod ν) (B ε) := by
      dsimp [g]
      rw [lintegral_const_mul'' _ hsum_meas,
        lintegral_finsetSum' (S n) fun i _ ↦ hf_meas i]
      calc
        ENNReal.ofReal (N n : ℝ)⁻¹ * ∑ i ∈ S n, ∫⁻ ω, f i ω ∂P
            ≤ ENNReal.ofReal (N n : ℝ)⁻¹ *
                ∑ _i ∈ S n, ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ_U.prod ν) (B ε) := by
              gcongr with i _
              exact hint_f i
        _ = (ENNReal.ofReal (N n : ℝ)⁻¹ * ((S n).card : ℝ≥0∞)) *
              (((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ_U.prod ν) (B ε)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ENNReal.ofReal M * (((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ_U.prod ν) (B ε)) := by
              gcongr
              rw [← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
              refine ENNReal.ofReal_le_ofReal ?_
              by_cases hN0 : N n = 0
              · have hSc0 : ((S n).card : ℝ) ≤ 0 := by simpa [hN0] using hn_card
                have hSc_eq : (S n).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hSc0)
                simpa [hSc_eq] using hM
              · have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                rw [inv_mul_le_iff₀ hNpos, mul_comm]
                exact hn_card
        _ = K * (μ_U.prod ν) (B ε) := by rw [← mul_assoc]
    have hmul_le : ENNReal.ofReal (δ / 2) * P {ω | δ / 2 ≤ Z₂ ω} ≤
        ENNReal.ofReal (δ / 2) * (r / 2) :=
      hmarkov.trans (hint_g.trans hε_bound)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
      ENNReal.ofReal_ne_top).mp hmul_le
  calc
    P {ω | δ ≤ dist (Z ω) 0}
        ≤ P ({ω | δ / 2 ≤ Z₁ ω} ∪ {ω | δ / 2 ≤ Z₂ ω}) := measure_mono hset_sub
    _ ≤ P {ω | δ / 2 ≤ Z₁ ω} + P {ω | δ / 2 ≤ Z₂ ω} := measure_union_le _ _
    _ ≤ r / 2 + r / 2 := add_le_add hP₁ hP₂
    _ = r := ENNReal.add_halves r
    _ ≤ η := hr_le

/-- **Zero-boundary Hamming mismatch convergence in probability** on subsets
`S n : Finset (Fin (N n))`: if `(N n)⁻¹ * ∑ i ∈ S n, (h n i - h_tilde n i) ^ 2 →_P 0`, each
`U n i` has law `μ_U` and is independent of `h_tilde n i`, each `h_tilde n i` has law `ν`, and
every level-set frontier of `c` has `(μ_U.prod ν)`-measure `0`, then
`(N n)⁻¹ * #{i ∈ S n | c (U n i, h n i) ≠ c (U n i, h_tilde n i)} →_P 0`. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_null
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U : Measure α} [IsFiniteMeasure μ_U] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {U : (n : ℕ) → Fin (N n) → Ω → α} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : α × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (μ_U.prod ν) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  refine tendstoInMeasure_card_ne_div_of_frontier_null_of_le_smul N S 1 zero_le_one
    (Eventually.of_forall fun n ↦ ?_) 1 1 hc_fin hc_null
    (fun n i ↦ (hU_law n i).aemeasurable) (fun n i ↦ (h_tilde_law n i).aemeasurable)
    (fun n i ↦ by rw [(hU_law n i).map_eq, ENNReal.coe_one, one_smul])
    (fun n i ↦ by rw [(h_tilde_law n i).map_eq, ENNReal.coe_one, one_smul])
    h_indep h_l2
  rw [one_mul]
  exact_mod_cast (Finset.card_le_univ (S n)).trans_eq (Fintype.card_fin (N n))

/-- Finite-codomain variant of `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null`,
requiring no explicit `(Set.range c).Finite` proof. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_null_of_finite
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [Finite β] [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U : Measure α} [IsFiniteMeasure μ_U] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {U : (n : ℕ) → Fin (N n) → Ω → α} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : α × ℝ → β}
    (hc_null : ∀ b : β, (μ_U.prod ν) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_card_ne_div_of_frontier_null N S (Set.toFinite (Set.range c))
    (fun b _ ↦ hc_null b) hU_law h_tilde_law h_indep h_l2

/-- Variant of `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null` when `ν ≪ volume`
and every level-set frontier of `c` has `(μ_U.prod volume)`-measure `0`. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_prod_volume_null
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U : Measure α} [IsFiniteMeasure μ_U] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_ac : ν ≪ volume)
    {U : (n : ℕ) → Fin (N n) → Ω → α} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : α × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (μ_U.prod volume) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hprod_ac : μ_U.prod ν ≪ μ_U.prod volume := Measure.AbsolutelyContinuous.rfl.prod hν_ac
  exact tendstoInMeasure_card_ne_div_of_frontier_null N S hc_fin
    (fun b hb ↦ hprod_ac (hc_null b hb)) hU_law h_tilde_law h_indep h_l2

/-- Variant of `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null` accepting joint
independence `U n i ⟂ᵢ[P] fun ω ↦ (h n i ω, h_tilde n i ω)` without requiring measurability of
`h n i`. -/
theorem tendstoInMeasure_card_ne_div_of_indepFun_prod
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U : Measure α} [IsFiniteMeasure μ_U] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {U : (n : ℕ) → Fin (N n) → Ω → α} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : α × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (μ_U.prod ν) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] fun ω ↦ (h n i ω, h_tilde n i ω))
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_card_ne_div_of_frontier_null N S hc_fin hc_null hU_law h_tilde_law
    (fun n i ↦ (h_indep n i).comp measurable_id measurable_snd) h_l2

/-- Variant of `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null` when
`μ_U ≪ μ_ref`, `ν ≪ ν_ref` (with `[SFinite ν_ref]`), and every level-set frontier of `c` has
`(μ_ref.prod ν_ref)`-measure `0`. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_absCont_null
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U μ_ref : Measure α} [IsFiniteMeasure μ_U]
    {ν ν_ref : Measure ℝ} [IsFiniteMeasure ν] [SFinite ν_ref]
    (hμ_ac : μ_U ≪ μ_ref) (hν_ac : ν ≪ ν_ref)
    {U : (n : ℕ) → Fin (N n) → Ω → α} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : α × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (μ_ref.prod ν_ref) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hprod_ac : μ_U.prod ν ≪ μ_ref.prod ν_ref := hμ_ac.prod hν_ac
  exact tendstoInMeasure_card_ne_div_of_frontier_null N S hc_fin
    (fun b hb ↦ hprod_ac (hc_null b hb)) hU_law h_tilde_law h_indep h_l2

/-- Variant of `ProbabilityTheory.tendstoInMeasure_card_ne_div_of_frontier_null` on `ℝ × ℝ`
when `μ_U ≪ volume`, `ν ≪ volume`, and every level-set frontier of `c` has
`(volume.prod volume)`-measure `0`. -/
theorem tendstoInMeasure_card_ne_div_of_frontier_volume_prod_volume_null
    {Ω β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq β]
    (N : ℕ → ℕ) (S : (n : ℕ) → Finset (Fin (N n)))
    {μ_U ν : Measure ℝ} [IsFiniteMeasure μ_U] [IsFiniteMeasure ν]
    (hμ_ac : μ_U ≪ volume) (hν_ac : ν ≪ volume)
    {U : (n : ℕ) → Fin (N n) → Ω → ℝ} {h h_tilde : (n : ℕ) → Fin (N n) → Ω → ℝ}
    {c : ℝ × ℝ → β}
    (hc_fin : (Set.range c).Finite)
    (hc_null : ∀ b ∈ Set.range c, (volume.prod volume) (frontier (c ⁻¹' {b})) = 0)
    (hU_law : ∀ n (i : Fin (N n)), HasLaw (U n i) μ_U P)
    (h_tilde_law : ∀ n (i : Fin (N n)), HasLaw (h_tilde n i) ν P)
    (h_indep : ∀ n (i : Fin (N n)), U n i ⟂ᵢ[P] h_tilde n i)
    (h_l2 : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i ∈ S n, (h n i ω - h_tilde n i ω) ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        (((S n).filter (fun i ↦ c (U n i ω, h n i ω) ≠ c (U n i ω, h_tilde n i ω))).card : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_card_ne_div_of_frontier_absCont_null N S hμ_ac hν_ac hc_fin hc_null
    hU_law h_tilde_law h_indep h_l2

end HammingConvergence

/-! ### 5. Concrete Threshold and Gaussian-Mixture Witnesses -/

section ConcreteWitnesses

/-- Half-plane sign threshold classifier `c (u, x) = decide (0 ≤ x)` on `ℝ × ℝ`. -/
def thresholdClassifier (p : ℝ × ℝ) : Bool :=
  decide (0 ≤ p.2)

/-- Definitional expansion of `ProbabilityTheory.thresholdClassifier`. -/
theorem thresholdClassifier_def :
    thresholdClassifier = fun p : ℝ × ℝ ↦ decide (0 ≤ p.2) := by
  funext p
  rw [thresholdClassifier]

/-- Pointwise evaluation of `ProbabilityTheory.thresholdClassifier`. -/
@[simp, grind =]
theorem thresholdClassifier_apply (u x : ℝ) :
    thresholdClassifier (u, x) = decide (0 ≤ x) := by
  rw [thresholdClassifier]

/-- Every level-set frontier of `ProbabilityTheory.thresholdClassifier` equals `ℝ × {0}`. -/
theorem frontier_thresholdClassifier_preimage (b : Bool) :
    frontier (thresholdClassifier ⁻¹' {b}) = Set.univ ×ˢ ({0} : Set ℝ) := by
  cases b
  · have hpre : thresholdClassifier ⁻¹' {false} = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext ⟨u, x⟩
      simp [thresholdClassifier_apply, not_le]
    rw [hpre, frontier_prod_eq, frontier_univ, frontier_Iio]
    simp
  · have hpre : thresholdClassifier ⁻¹' {true} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨u, x⟩
      simp [thresholdClassifier_apply]
    rw [hpre, frontier_prod_eq, frontier_univ, frontier_Ici]
    simp

/-- For any measure `μ` on `ℝ`, the product `(μ.prod volume)` assigns zero mass to
every level-set frontier of `ProbabilityTheory.thresholdClassifier`. -/
theorem prod_volume_frontier_thresholdClassifier (μ : Measure ℝ) (b : Bool) :
    (μ.prod volume) (frontier (thresholdClassifier ⁻¹' {b})) = 0 := by
  rw [frontier_thresholdClassifier_preimage, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Non-trivial concrete witness on `Ω = ℝ × ℝ` with
`P = (volume.restrict [0, 1]) × gaussianReal 0 1` and alternating perturbation
`h n i ω = ω.2 + (-1) ^ (i : ℕ) / (n + 1)`: every coordinate has strictly positive
single-coordinate mismatch probability, while the normalized Hamming mismatch converges in
probability to `0`. -/
theorem exists_nontrivial_zeroBoundaryCoupling_witness :
    ∃ (μ_U ν : Measure ℝ) (_ : IsProbabilityMeasure μ_U) (_ : IsProbabilityMeasure ν)
      (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (U : (n : ℕ) → Fin (n + 1) → ℝ × ℝ → ℝ)
      (h h_tilde : (n : ℕ) → Fin (n + 1) → ℝ × ℝ → ℝ),
      (∀ n, 0 < P {ω | thresholdClassifier (U n 0 ω, h n 0 ω) ≠
        thresholdClassifier (U n 0 ω, h_tilde n 0 ω)}) ∧
      TendstoInMeasure P
        (fun n ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          (((Finset.univ : Finset (Fin (n + 1))).filter
            (fun i ↦ thresholdClassifier (U n i ω, h n i ω) ≠
              thresholdClassifier (U n i ω, h_tilde n i ω))).card : ℝ))
        atTop (fun _ ↦ (0 : ℝ)) := by
  let μ_U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_U : IsProbabilityMeasure μ_U := ⟨by simp [μ_U]⟩
  let ν : Measure ℝ := gaussianReal 0 1
  have hν : IsProbabilityMeasure ν := inferInstance
  let P : Measure (ℝ × ℝ) := μ_U.prod ν
  have hP : IsProbabilityMeasure P := inferInstance
  let U : (n : ℕ) → Fin (n + 1) → ℝ × ℝ → ℝ := fun _ _ ω ↦ ω.1
  let h_tilde : (n : ℕ) → Fin (n + 1) → ℝ × ℝ → ℝ := fun _ _ ω ↦ ω.2
  let h : (n : ℕ) → Fin (n + 1) → ℝ × ℝ → ℝ :=
    fun n i ω ↦ ω.2 + (-1 : ℝ) ^ (i : ℕ) / ((n : ℝ) + 1)
  refine ⟨μ_U, ν, hμ_U, hν, P, hP, U, h, h_tilde, ?_, ?_⟩
  · intro n
    have hsub :
        Set.univ ×ˢ Set.Ico (-(1 / ((n : ℝ) + 1))) 0 ⊆
          {ω : ℝ × ℝ | thresholdClassifier (U n 0 ω, h n 0 ω) ≠
            thresholdClassifier (U n 0 ω, h_tilde n 0 ω)} := by
      rintro ⟨u, x⟩ ⟨_, hx₁, hx₂⟩
      simp only [Set.mem_ofPred_eq, U, h, h_tilde, thresholdClassifier_apply, Fin.val_zero,
        pow_zero, ne_eq]
      have hnonneg : 0 ≤ x + 1 / ((n : ℝ) + 1) := by linarith
      have hnot : ¬ 0 ≤ x := not_le.mpr hx₂
      rw [one_div] at hnonneg
      simp [hnonneg, hnot]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    have hμ_pos : μ_U Set.univ = 1 := measure_univ
    rw [hμ_pos, one_mul, gaussianReal_apply _ one_ne_zero]
    have hvol_pos : 0 < volume (Set.Ico (-(1 / ((n : ℝ) + 1))) (0 : ℝ)) := by
      rw [Real.volume_Ico, ENNReal.ofReal_pos]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
    have hsupp : Function.support (gaussianPDF 0 1) = Set.univ := by
      ext x
      exact iff_of_true (gaussianPDF_pos 0 one_ne_zero x).ne' trivial
    rwa [hsupp, Set.univ_inter]
  · refine tendstoInMeasure_card_ne_div_of_frontier_prod_volume_null (fun n ↦ n + 1)
      (fun n ↦ Finset.univ) (gaussianReal_absolutelyContinuous 0 one_ne_zero)
      (Set.toFinite (Set.range thresholdClassifier))
      (fun b _ ↦ prod_volume_frontier_thresholdClassifier μ_U b)
      (fun _ _ ↦ (measurePreserving_fst : MeasurePreserving Prod.fst P μ_U).hasLaw)
      (fun _ _ ↦ (measurePreserving_snd : MeasurePreserving Prod.snd P ν).hasLaw)
      (fun _ _ ↦ by
        rw [indepFun_iff_hasLaw_prodMk_prod
          (measurePreserving_fst : MeasurePreserving Prod.fst P μ_U).hasLaw
          (measurePreserving_snd : MeasurePreserving Prod.snd P ν).hasLaw]
        exact ⟨measurable_id.aemeasurable, by simp⟩) ?_
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hev : ∀ᶠ n in atTop,
        P {ω : ℝ × ℝ | ε ≤ dist (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), (h n i ω - h_tilde n i ω) ^ 2) 0} = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hval : ∀ ω : ℝ × ℝ,
          dist (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (h n i ω - h_tilde n i ω) ^ 2) 0 =
            (((n : ℝ) + 1) ^ 2)⁻¹ := by
        intro ω
        have hsum :
            ∑ i : Fin (n + 1), (h n i ω - h_tilde n i ω) ^ 2 =
              ((n + 1 : ℕ) : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
          have hterm : ∀ i : Fin (n + 1),
              (h n i ω - h_tilde n i ω) ^ 2 = (((n : ℝ) + 1) ^ 2)⁻¹ := by
            intro i
            dsimp [h, h_tilde]
            rw [add_sub_cancel_left, div_pow, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul,
              neg_one_sq, one_pow, one_div]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsum, Nat.cast_add, Nat.cast_one, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul, Real.dist_eq, sub_zero,
          abs_of_nonneg (by positivity)]
      have hlt : (((n : ℝ) + 1) ^ 2)⁻¹ < ε := by
        have h1 : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        exact (h1.trans h2).trans_lt hN
      have hempty :
          {ω : ℝ × ℝ | ε ≤ dist (((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), (h n i ω - h_tilde n i ω) ^ 2) 0} = ∅ := by
        ext ω
        rw [Set.mem_ofPred_eq, hval ω]
        simp [not_le.mpr hlt]
      rw [hempty, measure_empty]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private theorem symmTwoMixture_ne_stdGaussian :
    (1 / 2 : ℝ≥0∞) • gaussianReal (-1) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal 1 1 ≠
      gaussianReal 0 1 := by
  intro h_eq
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • gaussianReal (-1) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal 1 1
  have hmean_μ : ∫ x, x ^ 2 ∂μ = 2 := by
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
    · have hm₁ : ∫ x, x ^ 2 ∂gaussianReal (-1) 1 = 2 := by
        have hv := variance_id_gaussianReal (μ := (-1 : ℝ)) (v := 1)
        rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
        have he : ∫ x, x ∂gaussianReal (-1) 1 = -1 := integral_id_gaussianReal
        simp only [id_eq, Pi.pow_apply, NNReal.coe_one, he] at hv
        linarith
      have hm₂ : ∫ x, x ^ 2 ∂gaussianReal 1 1 = 2 := by
        have hv := variance_id_gaussianReal (μ := (1 : ℝ)) (v := 1)
        rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
        have he : ∫ x, x ∂gaussianReal 1 1 = 1 := integral_id_gaussianReal
        simp only [id_eq, Pi.pow_apply, NNReal.coe_one, he] at hv
        linarith
      rw [hm₁, hm₂]
      norm_num
    · exact ((memLp_id_gaussianReal 2).integrable_sq).smul_measure (by norm_num)
    · exact ((memLp_id_gaussianReal 2).integrable_sq).smul_measure (by norm_num)
  have hmean_0 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    have he : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    simp only [id_eq, Pi.pow_apply, NNReal.coe_one, he] at hv
    linarith
  change ∫ x, x ^ 2 ∂μ = 2 at hmean_μ
  rw [show μ = gaussianReal 0 1 from h_eq, hmean_0] at hmean_μ
  norm_num at hmean_μ

/-- Non-trivial concrete witness for
`ProbabilityTheory.absCont_volume_of_finite_mixture_gaussianReal`: a symmetric two-component
mixture of `gaussianReal (±1) 1` is genuinely distinct from `gaussianReal 0 1` yet absolutely
continuous with respect to Lebesgue `volume`. -/
theorem exists_nontrivial_finite_mixture_gaussianReal_witness :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ ≠ gaussianReal 0 1 ∧ μ ≪ volume := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x ↦ x + (-1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x ↦ x + (1 : ℝ))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, gaussianReal_map_add_const, add_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    exact ENNReal.add_halves 1
  refine ⟨μ, hμ_prob, ?_, ?_⟩
  · simpa [μ, gaussianReal_map_add_const] using symmTwoMixture_ne_stdGaussian
  · have hsum_eq :
        μ = ∑ k : Fin 2,
          (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x ↦ x + if k = 0 then -1 else 1) := by
      rw [Fin.sum_univ_two]
      simp [μ]
    rw [hsum_eq]
    exact absCont_volume_of_finite_mixture_gaussianReal Finset.univ (fun _ ↦ 1 / 2)
      (fun k ↦ if k = 0 then -1 else 1) 0 one_pos

/-- Non-trivial concrete probability-space witness for
`ProbabilityTheory.map_add_eq_sum_smul_gaussianReal` and
`ProbabilityTheory.absCont_volume_add_of_indep_gaussianReal`: on `ℝ × ℝ` with independent
standard Gaussian `G` and symmetric `±1` shift `B`, `G + B` has law distinct from
`gaussianReal 0 1` and absolutely continuous with respect to `volume`. -/
theorem exists_nontrivial_indep_gaussian_shift_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G B : Ω → ℝ),
      HasLaw G (gaussianReal 0 1) P ∧ Measurable B ∧ G ⟂ᵢ[P] B ∧
        (Set.range B).Finite ∧ P.map (fun ω ↦ G ω + B ω) ≠ gaussianReal 0 1 ∧
        P.map (fun ω ↦ G ω + B ω) ≪ volume := by
  let μ_B : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hμ_B : IsProbabilityMeasure μ_B := by
    refine ⟨?_⟩
    simp only [μ_B, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod μ_B
  have hP : IsProbabilityMeasure P := inferInstance
  let G : ℝ × ℝ → ℝ := Prod.fst
  let fB : ℝ → ℝ := fun y ↦ if 0 ≤ y then (1 : ℝ) else (-1 : ℝ)
  let B : ℝ × ℝ → ℝ := fun ω ↦ fB ω.2
  have hfB_meas : Measurable fB :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hB_meas : Measurable B := hfB_meas.comp measurable_snd
  have hG_law : HasLaw G (gaussianReal 0 1) P :=
    (measurePreserving_fst : MeasurePreserving Prod.fst P (gaussianReal 0 1)).hasLaw
  have hfst_snd : G ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_hasLaw_prodMk_prod hG_law
      (measurePreserving_snd : MeasurePreserving Prod.snd P μ_B).hasLaw]
    exact ⟨measurable_id.aemeasurable, by simp [P, G]⟩
  have hGB : G ⟂ᵢ[P] B := hfst_snd.comp measurable_id hfB_meas
  have hB_fin : (Set.range B).Finite := by
    refine ((Set.finite_singleton (1 : ℝ)).insert (-1 : ℝ)).subset ?_
    rintro _ ⟨ω, rfl⟩
    by_cases h : 0 ≤ ω.2 <;> simp [B, fB, h]
  refine ⟨ℝ × ℝ, inferInstance, P, hP, G, B, hG_law, hB_meas, hGB, hB_fin, ?_, ?_⟩
  · let s : Finset ℝ := {-1, 1}
    have hs : ∀ᵐ ω ∂P, B ω ∈ (s : Set ℝ) := ae_of_all P fun ω ↦ by
      by_cases h : 0 ≤ ω.2 <;> simp [s, B, fB, h]
    have hmap := map_add_eq_sum_smul_gaussianReal hG_law hB_meas.aemeasurable hGB hs
    have hpair : (-1 : ℝ) ≠ 1 := by norm_num
    rw [Finset.sum_pair hpair, zero_add, zero_add] at hmap
    have hset1 : {ω : ℝ × ℝ | B ω = -1} = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iio, B, fB]
      split_ifs with h <;> constructor <;> intro h' <;> linarith
    have hset2 : {ω : ℝ × ℝ | B ω = 1} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ici, B, fB]
      split_ifs with h <;> constructor <;> intro h' <;> linarith
    have hm1 : P {ω | B ω = -1} = 1 / 2 := by
      rw [hset1, Measure.prod_prod, measure_univ, one_mul]
      simp [μ_B, Measure.dirac_apply' _ measurableSet_Iio]
    have hm2 : P {ω | B ω = 1} = 1 / 2 := by
      rw [hset2, Measure.prod_prod, measure_univ, one_mul]
      simp [μ_B, Measure.dirac_apply' _ measurableSet_Ici]
    rw [hmap, hm1, hm2]
    exact symmTwoMixture_ne_stdGaussian
  · exact absCont_volume_add_of_indep_finiteRange_gaussianReal one_pos hG_law
      hB_meas.aemeasurable hGB hB_fin

end ConcreteWitnesses

end ProbabilityTheory
