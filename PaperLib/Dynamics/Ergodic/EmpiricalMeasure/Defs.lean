module

public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import PaperLib.Dynamics.Ergodic.UniqueMaximizer
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

import PaperLib.Dynamics.Topological.AlmostWeakSpecification

/-!
# Empirical Measures, Target Sets, Physical-Like Measures, and Measure Center

Foundational definitions and APIs for empirical measure sequences, empirical cluster sets,
target/saturated sets, weak-$*$ metrizability, dense empirical measures, observable measures,
the measure center, and the approximate product property.

## Main declarations

* `PaperLib.Dynamics.empMeasureSeq`, `PaperLib.Dynamics.integral_empMeasureSeq_eq_birkhoffAverage`,
  `PaperLib.Dynamics.empMeasureSeq_eq_occupationProbMeasure`,
  `PaperLib.Dynamics.continuous_empMeasureSeq`.
* `PaperLib.Dynamics.empMeasureClusterSet`, `PaperLib.Dynamics.isClosed_empMeasureClusterSet`,
  `PaperLib.Dynamics.isCompact_empMeasureClusterSet`,
  `PaperLib.Dynamics.nonempty_empMeasureClusterSet`,
  `PaperLib.Dynamics.empMeasureClusterSet_subset_invariantProbMeasures`,
  `PaperLib.Dynamics.empMeasureClusterSet_eq_singleton_of_tendsto`.
* `PaperLib.Dynamics.supEmpiricalTargetSet`, `PaperLib.Dynamics.interEmpiricalTargetSet`,
  `PaperLib.Dynamics.saturatedSet`,
  `PaperLib.Dynamics.empiricalOpenTimeSet`, `PaperLib.Dynamics.supEmpiricalTargetSet_closure`,
  `PaperLib.Dynamics.isOpen_empiricalOpenTimeSet`,
  `PaperLib.Dynamics.interEmpiricalTargetSet_subset_empiricalOpenTimeSet`.
* `PaperLib.Dynamics.weakStarBall`, `PaperLib.Dynamics.weakStarClosedBall`,
  `PaperLib.Dynamics.weakStarSetBall`,
  `PaperLib.Dynamics.empDistCloseSet`, `PaperLib.Dynamics.IsWeakStarMetric`,
  `PaperLib.Dynamics.isWeakStarMetric_weakStarSeqDist`,
  `PaperLib.Dynamics.mem_empDistCloseSet_iff_sSup_sInf_le_of_continuous`,
  `PaperLib.Dynamics.mem_empDistCloseSet_iff_sSup_sInf_le`.
* `PaperLib.Dynamics.denseEmpiricalMeasures`,
  `PaperLib.Dynamics.dense_interEmpiricalTargetSet_weakStarBall_iff`,
  `PaperLib.Dynamics.mem_denseEmpiricalMeasures_iff_dense_empDistCloseSet`,
  `PaperLib.Dynamics.isClosed_denseEmpiricalMeasures`, `PaperLib.Dynamics.observableMeasures`,
  `PaperLib.Dynamics.mem_observableMeasures_iff_measure_empDistCloseSet_pos`,
  `PaperLib.Dynamics.isClosed_observableMeasures`,
  `PaperLib.Dynamics.observableMeasures_subset_invariantProbMeasures`.
* `PaperLib.Dynamics.measureCenter`, `PaperLib.Dynamics.measure_support_subset_measureCenter`,
  `PaperLib.Dynamics.isClosed_measureCenter`, `PaperLib.Dynamics.nonempty_measureCenter`,
  `PaperLib.Dynamics.mapsTo_measureCenter`, `PaperLib.Dynamics.HasApproxProductProperty`.
-/

public section

open Filter MeasureTheory Set Topology Dynamics
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Empirical Measure Sequence -/

section EmpMeasureSeq

variable {X : Type*} [MeasurableSpace X]

/-- The `(n + 1)`-step empirical probability measure
$\frac{1}{n + 1} \sum_{k = 0}^{n} \delta_{T^k x}$ along the orbit of `x` under `T`,
bundled as a `MeasureTheory.ProbabilityMeasure X`. -/
@[expose] noncomputable def empMeasureSeq (T : X → X) (x : X) (n : ℕ) : ProbabilityMeasure X :=
  (MeasureTheory.empiricalMeasure T x n).toProbabilityMeasure

lemma empMeasureSeq_def (T : X → X) (x : X) (n : ℕ) :
    empMeasureSeq T x n = (MeasureTheory.empiricalMeasure T x n).toProbabilityMeasure := rfl

@[simp, grind =] lemma coe_empMeasureSeq (T : X → X) (x : X) (n : ℕ) :
    (empMeasureSeq T x n : Measure X) = MeasureTheory.empiricalMeasure T x n := rfl

/-- Bochner integral of any Banach-space-valued function against `empMeasureSeq T x n` equals the
`(n + 1)`-step Birkhoff average `birkhoffAverage ℝ T g (n + 1) x` when singletons are
measurable. -/
theorem integral_empMeasureSeq_eq_birkhoffAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSingletonClass X]
    (T : X → X) (x : X) (n : ℕ) (g : X → E) :
    ∫ y, g y ∂(empMeasureSeq T x n : Measure X) = birkhoffAverage ℝ T g (n + 1) x := by
  rw [coe_empMeasureSeq, MeasureTheory.integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring NNReal ℝ]

/-- `PaperLib.Dynamics.empMeasureSeq T x n` coincides with `MeasureTheory.occupationProbMeasure`
along the
forward orbit `t ↦ T^[t] x` when singletons are measurable. -/
theorem empMeasureSeq_eq_occupationProbMeasure [MeasurableSingletonClass X]
    (T : X → X) (x : X) (n : ℕ) :
    empMeasureSeq T x n = occupationProbMeasure (fun t ↦ T^[t] x) n := by
  apply ProbabilityMeasure.toMeasure_injective; ext s hs
  have hsm : StronglyMeasurable (s.indicator (1 : X → ℝ)) := stronglyMeasurable_const.indicator hs
  have hreal : (empMeasureSeq T x n : Measure X).real s =
      (occupationProbMeasure (fun t ↦ T^[t] x) n : Measure X).real s := calc
    (empMeasureSeq T x n : Measure X).real s
        = ∫ y, s.indicator 1 y ∂(empMeasureSeq T x n : Measure X) :=
          (integral_indicator_one hs).symm
    _ = birkhoffAverage ℝ T (s.indicator 1) (n + 1) x :=
          integral_empMeasureSeq_eq_birkhoffAverage T x n _
    _ = ∫ y, s.indicator 1 y ∂(occupationMeasure (fun t ↦ T^[t] x) (n + 1)) := by
          rw [integral_occupationMeasure_of_stronglyMeasurable _ _ hsm, birkhoffAverage,
            birkhoffSum]
    _ = (occupationProbMeasure (fun t ↦ T^[t] x) n : Measure X).real s := by
          rw [coe_occupationProbMeasure, integral_indicator_one hs]
  have hm₁ : (empMeasureSeq T x n : Measure X) s ≠ ⊤ := measure_ne_top _ _
  have hm₂ : (occupationProbMeasure (fun t ↦ T^[t] x) n : Measure X) s ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hm₁, ← ENNReal.ofReal_toReal hm₂, ← measureReal_def,
    ← measureReal_def, hreal]

/-- For continuous `T` on a space with measurable open sets and singletons,
`x ↦ empMeasureSeq T x n` is weak-$*$ continuous for each `n : ℕ`. -/
@[fun_prop]
theorem continuous_empMeasureSeq [TopologicalSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {T : X → X} (hT : Continuous T) (n : ℕ) :
    Continuous (fun x ↦ empMeasureSeq T x n) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]; intro f
  have heq : (fun x ↦ ∫ y, f y ∂(empMeasureSeq T x n : Measure X)) =
      fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (T^[k] x) := by
    ext x; rw [integral_empMeasureSeq_eq_birkhoffAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [heq]; fun_prop

end EmpMeasureSeq

/-! ### 2. Empirical Cluster Set and Target Sets -/

section ClusterAndTargetSets

variable {X : Type*} [MeasurableSpace X]

/-- The empirical hitting-time set
$U(N_0, V) = \bigcup_{n \ge N_0} \{x \in X \mid \mathrm{empMeasureSeq}\,T\,x\,n \in V\}$. -/
@[expose] def empiricalOpenTimeSet (T : X → X) (N₀ : ℕ) (V : Set (ProbabilityMeasure X)) : Set X :=
  ⋃ n ≥ N₀, {x : X | empMeasureSeq T x n ∈ V}

lemma empiricalOpenTimeSet_def (T : X → X) (N₀ : ℕ) (V : Set (ProbabilityMeasure X)) :
    empiricalOpenTimeSet T N₀ V = ⋃ n ≥ N₀, {x : X | empMeasureSeq T x n ∈ V} := rfl

@[grind =] lemma mem_empiricalOpenTimeSet_iff {T : X → X} {N₀ : ℕ}
    {V : Set (ProbabilityMeasure X)} {x : X} :
    x ∈ empiricalOpenTimeSet T N₀ V ↔ ∃ n ≥ N₀, empMeasureSeq T x n ∈ V := by
  simp [empiricalOpenTimeSet]

section Topological
variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The empirical measure cluster set $V_T(x)$ of `x : X` under `T : X → X`. -/
@[expose] def empMeasureClusterSet (T : X → X) (x : X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | MapClusterPt μ atTop (empMeasureSeq T x)}

lemma empMeasureClusterSet_def (T : X → X) (x : X) : empMeasureClusterSet T x =
    {μ : ProbabilityMeasure X | MapClusterPt μ atTop (empMeasureSeq T x)} := rfl

@[simp, grind =] lemma mem_empMeasureClusterSet_iff {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} :
    μ ∈ empMeasureClusterSet T x ↔ MapClusterPt μ atTop (empMeasureSeq T x) := Iff.rfl

/-- `PaperLib.Dynamics.empMeasureClusterSet T x` is weak-$*$ closed. -/
theorem isClosed_empMeasureClusterSet (T : X → X) (x : X) :
    IsClosed (empMeasureClusterSet T x) := isClosed_setOfPred_clusterPt

/-- The upper empirical target set $G^K = \{x \in X \mid K \subseteq V_T(x)\}$. -/
@[expose] def supEmpiricalTargetSet (T : X → X) (K : Set (ProbabilityMeasure X)) : Set X :=
  {x : X | K ⊆ empMeasureClusterSet T x}

lemma supEmpiricalTargetSet_def (T : X → X) (K : Set (ProbabilityMeasure X)) :
    supEmpiricalTargetSet T K = {x : X | K ⊆ empMeasureClusterSet T x} := rfl

@[simp, grind =] lemma mem_supEmpiricalTargetSet_iff {T : X → X}
    {K : Set (ProbabilityMeasure X)} {x : X} :
    x ∈ supEmpiricalTargetSet T K ↔ K ⊆ empMeasureClusterSet T x := Iff.rfl

@[simp] lemma supEmpiricalTargetSet_empty (T : X → X) :
    supEmpiricalTargetSet T ∅ = Set.univ := by ext x; simp

lemma supEmpiricalTargetSet_anti {T : X → X} {K₁ K₂ : Set (ProbabilityMeasure X)}
    (hK : K₁ ⊆ K₂) : supEmpiricalTargetSet T K₂ ⊆ supEmpiricalTargetSet T K₁ :=
  fun _ hx ↦ hK.trans hx

/-- Taking the weak-$*$ closure of `K` does not change `PaperLib.Dynamics.supEmpiricalTargetSet`. -/
@[simp] theorem supEmpiricalTargetSet_closure (T : X → X) (K : Set (ProbabilityMeasure X)) :
    supEmpiricalTargetSet T (closure K) = supEmpiricalTargetSet T K := by
  ext x; simp only [mem_supEmpiricalTargetSet_iff]
  exact (isClosed_empMeasureClusterSet T x).closure_subset_iff

/-- The hitting empirical target set
${}^K G = \{x \in X \mid (V_T(x) \cap K).\mathrm{Nonempty}\}$. -/
@[expose] def interEmpiricalTargetSet (T : X → X) (K : Set (ProbabilityMeasure X)) : Set X :=
  {x : X | (empMeasureClusterSet T x ∩ K).Nonempty}

lemma interEmpiricalTargetSet_def (T : X → X) (K : Set (ProbabilityMeasure X)) :
    interEmpiricalTargetSet T K = {x : X | (empMeasureClusterSet T x ∩ K).Nonempty} := rfl

@[simp, grind =] lemma mem_interEmpiricalTargetSet_iff {T : X → X}
    {K : Set (ProbabilityMeasure X)} {x : X} :
    x ∈ interEmpiricalTargetSet T K ↔ (empMeasureClusterSet T x ∩ K).Nonempty := Iff.rfl

@[simp] lemma interEmpiricalTargetSet_empty (T : X → X) :
    interEmpiricalTargetSet T ∅ = ∅ := by ext x; simp

lemma interEmpiricalTargetSet_mono {T : X → X} {K₁ K₂ : Set (ProbabilityMeasure X)}
    (hK : K₁ ⊆ K₂) : interEmpiricalTargetSet T K₁ ⊆ interEmpiricalTargetSet T K₂ :=
  fun _ hx ↦ hx.mono (Set.inter_subset_inter_right _ hK)

/-- The saturated set $G_K = \{x \in X \mid V_T(x) = K\}$. -/
@[expose] def saturatedSet (T : X → X) (K : Set (ProbabilityMeasure X)) : Set X :=
  {x : X | empMeasureClusterSet T x = K}

lemma saturatedSet_def (T : X → X) (K : Set (ProbabilityMeasure X)) :
    saturatedSet T K = {x : X | empMeasureClusterSet T x = K} := rfl

@[simp, grind =] lemma mem_saturatedSet_iff {T : X → X} {K : Set (ProbabilityMeasure X)}
    {x : X} : x ∈ saturatedSet T K ↔ empMeasureClusterSet T x = K := Iff.rfl

lemma saturatedSet_subset_supEmpiricalTargetSet (T : X → X) (K : Set (ProbabilityMeasure X)) :
    saturatedSet T K ⊆ supEmpiricalTargetSet T K := fun _ hx ↦ hx.symm.subset

lemma saturatedSet_subset_interEmpiricalTargetSet (T : X → X)
    {K : Set (ProbabilityMeasure X)} (hK : K.Nonempty) :
    saturatedSet T K ⊆ interEmpiricalTargetSet T K := fun _ hx ↦ by
  rwa [mem_interEmpiricalTargetSet_iff, hx, Set.inter_self]

/-- For continuous `T` and weak-$*$ open `V`, `PaperLib.Dynamics.empiricalOpenTimeSet T N₀ V` is
open in
`X`. -/
theorem isOpen_empiricalOpenTimeSet [MeasurableSingletonClass X] {T : X → X} (hT : Continuous T)
    (N₀ : ℕ) {V : Set (ProbabilityMeasure X)} (hV : IsOpen V) :
    IsOpen (empiricalOpenTimeSet T N₀ V) :=
  isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ hV.preimage (continuous_empMeasureSeq hT n)

/-- For weak-$*$ open `V`, any point whose cluster set intersects `V` belongs to
`PaperLib.Dynamics.empiricalOpenTimeSet T N₀ V` for every `N₀`. -/
theorem interEmpiricalTargetSet_subset_empiricalOpenTimeSet (T : X → X) (N₀ : ℕ)
    {V : Set (ProbabilityMeasure X)} (hV : IsOpen V) :
    interEmpiricalTargetSet T V ⊆ empiricalOpenTimeSet T N₀ V := by
  rintro x ⟨μ, hμ_cl, hμV⟩
  obtain ⟨n, hn_ge, hnV⟩ :=
    (frequently_atTop.mp ((mapClusterPt_iff_frequently.mp hμ_cl) V (hV.mem_nhds hμV))) N₀
  exact mem_empiricalOpenTimeSet_iff.mpr ⟨n, hn_ge, hnV⟩
end Topological

section Borel
variable [TopologicalSpace X] [BorelSpace X]

/-- On a compact Hausdorff Borel space, `PaperLib.Dynamics.empMeasureClusterSet T x` is weak-$*$
compact. -/
theorem isCompact_empMeasureClusterSet [CompactSpace X] [T2Space X] (T : X → X) (x : X) :
    IsCompact (empMeasureClusterSet T x) :=
  isCompact_probabilityMeasure_univ.of_isClosed_subset (isClosed_empMeasureClusterSet T x)
    (Set.subset_univ _)

/-- On a compact Hausdorff Borel space, `PaperLib.Dynamics.empMeasureClusterSet T x` is nonempty. -/
theorem nonempty_empMeasureClusterSet [CompactSpace X] [T2Space X] (T : X → X) (x : X) :
    (empMeasureClusterSet T x).Nonempty := by
  obtain ⟨μ, -, hμ⟩ := isCompact_probabilityMeasure_univ.exists_mapClusterPt
    (u := empMeasureSeq T x) (f := atTop) (by simp)
  exact ⟨μ, hμ⟩

/-- For continuous `T` on a Borel space with `HasOuterApproxClosed` and measurable singletons,
every cluster point of `empMeasureSeq T x` is `T`-invariant. -/
theorem empMeasureClusterSet_subset_invariantProbMeasures [HasOuterApproxClosed X]
    [MeasurableSingletonClass X] {T : X → X} (hT : Continuous T) (x : X) :
    empMeasureClusterSet T x ⊆ invariantProbMeasures T := by
  intro μ hμ; rw [mem_invariantProbMeasures_iff_forall_integral_eq hT]; intro g
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ (g := g) ?_
  have hbd : Bornology.IsBounded (Set.range (g <| T^[·] x)) :=
    g.isBounded_range.subset (Set.range_comp_subset_range _ _)
  refine ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage (f := T) (g := g) (x := x) ℝ hbd)).congr
    fun n ↦ ?_
  rw [integral_empMeasureSeq_eq_birkhoffAverage, integral_empMeasureSeq_eq_birkhoffAverage,
    birkhoffAverage_comp_apply]

/-- When `empMeasureSeq T x` converges weakly to `μ`, `empMeasureClusterSet T x` collapses to
`{μ}`. -/
theorem empMeasureClusterSet_eq_singleton_of_tendsto [HasOuterApproxClosed X]
    {T : X → X} {x : X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto (empMeasureSeq T x) atTop (𝓝 μ)) : empMeasureClusterSet T x = {μ} := by
  ext ν; simp only [mem_empMeasureClusterSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hν ↦ eq_of_nhds_neBot (hν.clusterPt.mono hlim), fun h ↦ h ▸ hlim.mapClusterPt⟩
end Borel
end ClusterAndTargetSets

/-! ### 3. Weak-* Balls, Weak-* Metrics, and Empirical Distance-Close Sets -/
section WeakStarMetricAndBalls
variable {X : Type*} [MeasurableSpace X]

/-- Open `r`-ball around `μ` with respect to `d`. -/
@[expose] def weakStarBall (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (μ : ProbabilityMeasure X) (r : ℝ) : Set (ProbabilityMeasure X) :=
  {ν : ProbabilityMeasure X | d μ ν < r}

lemma weakStarBall_def (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (μ : ProbabilityMeasure X) (r : ℝ) :
    weakStarBall d μ r = {ν : ProbabilityMeasure X | d μ ν < r} := rfl

@[simp, grind =] lemma mem_weakStarBall_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} {μ ν : ProbabilityMeasure X} {r : ℝ} :
    ν ∈ weakStarBall d μ r ↔ d μ ν < r := Iff.rfl

/-- Closed `r`-ball around `μ` with respect to `d`. -/
@[expose] def weakStarClosedBall (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (μ : ProbabilityMeasure X) (r : ℝ) : Set (ProbabilityMeasure X) :=
  {ν : ProbabilityMeasure X | d μ ν ≤ r}

lemma weakStarClosedBall_def (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (μ : ProbabilityMeasure X) (r : ℝ) :
    weakStarClosedBall d μ r = {ν : ProbabilityMeasure X | d μ ν ≤ r} := rfl

@[simp, grind =] lemma mem_weakStarClosedBall_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} {μ ν : ProbabilityMeasure X} {r : ℝ} :
    ν ∈ weakStarClosedBall d μ r ↔ d μ ν ≤ r := Iff.rfl

/-- Open `r`-neighborhood `{μ | ∃ ν ∈ K, d μ ν < r}` of a set `K` of probability measures. -/
@[expose] def weakStarSetBall (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (K : Set (ProbabilityMeasure X)) (r : ℝ) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | ∃ ν ∈ K, d μ ν < r}

lemma weakStarSetBall_def (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (K : Set (ProbabilityMeasure X)) (r : ℝ) :
    weakStarSetBall d K r = {μ : ProbabilityMeasure X | ∃ ν ∈ K, d μ ν < r} := rfl

@[grind =] lemma mem_weakStarSetBall_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} {K : Set (ProbabilityMeasure X)}
    {μ : ProbabilityMeasure X} {r : ℝ} : μ ∈ weakStarSetBall d K r ↔ ∃ ν ∈ K, d μ ν < r := Iff.rfl

section Topological
variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The empirical distance-close set
$G^K_\varepsilon(d) =
\{x \in X \mid \forall \mu \in K, \exists \nu \in V_T(x), d(\mu, \nu) \le \varepsilon\}$. -/
@[expose] def empDistCloseSet (T : X → X) (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (K : Set (ProbabilityMeasure X)) (ε : ℝ) : Set X :=
  {x : X | ∀ μ ∈ K, ∃ ν ∈ empMeasureClusterSet T x, d μ ν ≤ ε}

lemma empDistCloseSet_def (T : X → X) (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ)
    (K : Set (ProbabilityMeasure X)) (ε : ℝ) : empDistCloseSet T d K ε =
      {x : X | ∀ μ ∈ K, ∃ ν ∈ empMeasureClusterSet T x, d μ ν ≤ ε} := rfl

@[grind =] lemma mem_empDistCloseSet_iff {T : X → X}
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} {K : Set (ProbabilityMeasure X)}
    {ε : ℝ} {x : X} : x ∈ empDistCloseSet T d K ε ↔
      ∀ μ ∈ K, ∃ ν ∈ empMeasureClusterSet T x, d μ ν ≤ ε := Iff.rfl

lemma empDistCloseSet_mono_eps {T : X → X}
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ}
    {K : Set (ProbabilityMeasure X)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    empDistCloseSet T d K ε₁ ⊆ empDistCloseSet T d K ε₂ := fun _ hx μ hμ ↦
  let ⟨ν, hν, hle⟩ := hx μ hμ; ⟨ν, hν, hle.trans hε⟩

lemma empDistCloseSet_anti_set {T : X → X}
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ}
    {K₁ K₂ : Set (ProbabilityMeasure X)} (hK : K₁ ⊆ K₂) (ε : ℝ) :
    empDistCloseSet T d K₂ ε ⊆ empDistCloseSet T d K₁ ε := fun _ hx μ hμ ↦ hx μ (hK hμ)

lemma interEmpiricalTargetSet_weakStarBall_subset_empDistCloseSet {T : X → X}
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (μ : ProbabilityMeasure X) (r : ℝ) :
    interEmpiricalTargetSet T (weakStarBall d μ r) ⊆ empDistCloseSet T d {μ} r := by
  rintro x ⟨ν, hν_cl, hν_ball⟩ ρ hρ
  rw [Set.mem_singleton_iff.mp hρ]; exact ⟨ν, hν_cl, (mem_weakStarBall_iff.mp hν_ball).le⟩

lemma empDistCloseSet_subset_interEmpiricalTargetSet_weakStarBall {T : X → X}
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (μ : ProbabilityMeasure X)
    {ε r : ℝ} (hεr : ε < r) :
    empDistCloseSet T d {μ} ε ⊆ interEmpiricalTargetSet T (weakStarBall d μ r) := by
  intro x hx; obtain ⟨ν, hν_cl, hν_le⟩ := hx μ (Set.mem_singleton μ)
  exact ⟨ν, hν_cl, mem_weakStarBall_iff.mpr (hν_le.trans_lt hεr)⟩

/-- Predicate asserting that `d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ` is a metric on
`ProbabilityMeasure X` generating the weak-$*$ topology. -/
@[expose] def IsWeakStarMetric (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ) : Prop :=
  (∀ μ ν, 0 ≤ d μ ν) ∧ (∀ μ ν, d μ ν = 0 ↔ μ = ν) ∧ (∀ μ ν, d μ ν = d ν μ) ∧
  (∀ μ ν ρ, d μ ρ ≤ d μ ν + d ν ρ) ∧
  (∀ (μ : ProbabilityMeasure X) (U : Set (ProbabilityMeasure X)),
    U ∈ 𝓝 μ ↔ ∃ r > 0, weakStarBall d μ r ⊆ U)

lemma isWeakStarMetric_def (d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ) :
    IsWeakStarMetric d = ((∀ μ ν, 0 ≤ d μ ν) ∧ (∀ μ ν, d μ ν = 0 ↔ μ = ν) ∧
      (∀ μ ν, d μ ν = d ν μ) ∧ (∀ μ ν ρ, d μ ρ ≤ d μ ν + d ν ρ) ∧
      (∀ (μ : ProbabilityMeasure X) (U : Set (ProbabilityMeasure X)),
        U ∈ 𝓝 μ ↔ ∃ r > 0, weakStarBall d μ r ⊆ U)) := rfl

@[grind =] lemma isWeakStarMetric_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} : IsWeakStarMetric d ↔
      (∀ μ ν, 0 ≤ d μ ν) ∧ (∀ μ ν, d μ ν = 0 ↔ μ = ν) ∧ (∀ μ ν, d μ ν = d ν μ) ∧
      (∀ μ ν ρ, d μ ρ ≤ d μ ν + d ν ρ) ∧
      (∀ (μ : ProbabilityMeasure X) (U : Set (ProbabilityMeasure X)),
        U ∈ 𝓝 μ ↔ ∃ r > 0, weakStarBall d μ r ⊆ U) := Iff.rfl

namespace IsWeakStarMetric
variable {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
include hd
lemma nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ d μ ν := hd.1 μ ν

lemma eq_zero_iff (μ ν : ProbabilityMeasure X) : d μ ν = 0 ↔ μ = ν := hd.2.1 μ ν

lemma self (μ : ProbabilityMeasure X) : d μ μ = 0 := (hd.eq_zero_iff μ μ).mpr rfl

lemma comm (μ ν : ProbabilityMeasure X) : d μ ν = d ν μ := hd.2.2.1 μ ν

lemma triangle (μ ν ρ : ProbabilityMeasure X) : d μ ρ ≤ d μ ν + d ν ρ := hd.2.2.2.1 μ ν ρ

lemma mem_nhds_iff (μ : ProbabilityMeasure X) (U : Set (ProbabilityMeasure X)) :
    U ∈ 𝓝 μ ↔ ∃ r > 0, weakStarBall d μ r ⊆ U := hd.2.2.2.2 μ U

lemma pos_of_ne {μ ν : ProbabilityMeasure X} (hne : μ ≠ ν) : 0 < d μ ν :=
  lt_of_le_of_ne (hd.nonneg μ ν) (Ne.symm (mt (hd.eq_zero_iff μ ν).mp hne))

lemma weakStarBall_mem_nhds (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 < r) :
    weakStarBall d μ r ∈ 𝓝 μ := (hd.mem_nhds_iff μ _).mpr ⟨r, hr, Subset.rfl⟩

/-- An open ball in a weak-$*$ metric `d` is weak-$*$ open. -/
theorem isOpen_weakStarBall (μ : ProbabilityMeasure X) (r : ℝ) : IsOpen (weakStarBall d μ r) := by
  rw [isOpen_iff_mem_nhds]; intro ν hν
  refine Filter.mem_of_superset
    (hd.weakStarBall_mem_nhds ν (sub_pos.mpr (mem_weakStarBall_iff.mp hν))) fun ρ hρ ↦ ?_
  rw [mem_weakStarBall_iff] at hρ ⊢; linarith [hd.triangle μ ν ρ]

/-- An open `r`-neighborhood `weakStarSetBall d K r` is weak-$*$ open. -/
theorem isOpen_weakStarSetBall (K : Set (ProbabilityMeasure X)) (r : ℝ) :
    IsOpen (weakStarSetBall d K r) := by
  have heq : weakStarSetBall d K r = ⋃ ν ∈ K, weakStarBall d ν r := by
    ext μ; simp only [mem_weakStarSetBall_iff, Set.mem_iUnion, mem_weakStarBall_iff, exists_prop]
    exact ⟨fun ⟨ν, hνK, hlt⟩ ↦ ⟨ν, hνK, hd.comm ν μ ▸ hlt⟩,
      fun ⟨ν, hνK, hlt⟩ ↦ ⟨ν, hνK, hd.comm μ ν ▸ hlt⟩⟩
  rw [heq]; exact isOpen_iUnion fun ν ↦ isOpen_iUnion fun _ ↦ hd.isOpen_weakStarBall ν r

/-- Filter convergence in the weak-$*$ topology characterized by `d`. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {u : α → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} :
    Tendsto u l (𝓝 μ) ↔ Tendsto (fun a ↦ d (u a) μ) l (𝓝 0) := by
  refine ⟨fun hu ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun hu ↦ tendsto_nhds.mpr fun U hU hμU ↦ ?_⟩
  · filter_upwards [hu (hd.weakStarBall_mem_nhds μ hε)] with a ha
    change d μ (u a) < ε at ha; rw [hd.comm] at ha
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  · obtain ⟨r, hr, hsub⟩ := (hd.mem_nhds_iff μ U).mp (hU.mem_nhds hμU)
    filter_upwards [Metric.tendsto_nhds.mp hu r hr] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _), hd.comm] at ha
    exact hsub (mem_weakStarBall_iff.mpr ha)

/-- A weak-$*$ metric `d` is jointly continuous on `ProbabilityMeasure X × ProbabilityMeasure X`.
-/
theorem continuous :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦ d p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨μ₀, ν₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
  refine Filter.mem_of_superset (prod_mem_nhds (hd.weakStarBall_mem_nhds μ₀ (half_pos hε))
    (hd.weakStarBall_mem_nhds ν₀ (half_pos hε))) ?_
  rintro ⟨μ, ν⟩ ⟨hμ, hν⟩; rw [mem_weakStarBall_iff] at hμ hν
  change dist (d μ ν) (d μ₀ ν₀) < ε; rw [Real.dist_eq, abs_lt]
  have ht1 := hd.triangle μ μ₀ ν; have ht2 := hd.triangle μ₀ ν₀ ν
  have ht3 := hd.triangle μ₀ μ ν₀; have ht4 := hd.triangle μ ν ν₀
  rw [hd.comm μ μ₀] at ht1; rw [hd.comm ν ν₀] at ht4; constructor <;> linarith

/-- A closed ball `weakStarClosedBall d μ r` is weak-$*$ closed. -/
theorem isClosed_weakStarClosedBall (μ : ProbabilityMeasure X) (r : ℝ) :
    IsClosed (weakStarClosedBall d μ r) :=
  isClosed_le (hd.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
end IsWeakStarMetric
/-- Construct `PaperLib.Dynamics.IsWeakStarMetric d` from metric axioms and the filter convergence
characterization `Tendsto id l (𝓝 μ) ↔ Tendsto (fun ν ↦ d ν μ) l (𝓝 0)`. -/
theorem isWeakStarMetric_of_tendsto_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ}
    (hnonneg : ∀ μ ν, 0 ≤ d μ ν) (heq0 : ∀ μ ν, d μ ν = 0 ↔ μ = ν)
    (hcomm : ∀ μ ν, d μ ν = d ν μ) (htri : ∀ μ ν ρ, d μ ρ ≤ d μ ν + d ν ρ)
    (htend : ∀ (l : Filter (ProbabilityMeasure X)) (μ : ProbabilityMeasure X),
      Tendsto id l (𝓝 μ) ↔ Tendsto (fun ν ↦ d ν μ) l (𝓝 0)) : IsWeakStarMetric d := by
  refine ⟨hnonneg, heq0, hcomm, htri, fun μ U ↦ ⟨fun hU ↦ ?_, fun ⟨r, hr, hsub⟩ ↦ ?_⟩⟩
  · have hid := (htend (Filter.comap (fun ν ↦ d ν μ) (𝓝 0)) μ).mpr tendsto_comap
    obtain ⟨s, hs, hpre⟩ := hid hU; obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r, hr, fun ν hν ↦ hpre (hrs ?_)⟩; rw [mem_weakStarBall_iff, hcomm] at hν
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg ν μ)]
  · have hmem : {ν : ProbabilityMeasure X | d ν μ < r} ∈ 𝓝 μ :=
      ((htend (𝓝 μ) μ).mp tendsto_id) (Iio_mem_nhds hr)
    refine Filter.mem_of_superset hmem fun ν hν ↦ hsub ?_
    simpa [mem_weakStarBall_iff, hcomm] using hν

/-- Distance-close membership characterization via `sSup`/`sInf` for any jointly continuous `d`
when `K` and `empMeasureClusterSet T x` are nonempty, `empMeasureClusterSet T x` is compact, and
the infimal distances are bounded above on `K`. -/
theorem mem_empDistCloseSet_iff_sSup_sInf_le_of_continuous
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ}
    (hd_cont : Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦ d p.1 p.2))
    {T : X → X} {K : Set (ProbabilityMeasure X)} (hK : K.Nonempty)
    {x : X} (hx_ne : (empMeasureClusterSet T x).Nonempty)
    (hx_cpt : IsCompact (empMeasureClusterSet T x))
    (hK_bdd : BddAbove ((fun μ ↦ sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x)) '' K))
    {ε : ℝ} : x ∈ empDistCloseSet T d K ε ↔
      sSup ((fun μ ↦ sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x)) '' K) ≤ ε := by
  have hcont_r : ∀ μ, Continuous (fun ν : ProbabilityMeasure X ↦ d μ ν) := fun μ ↦
    hd_cont.comp (continuous_const.prodMk continuous_id)
  have hbdd : ∀ μ, BddBelow ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x) := fun μ ↦
    hx_cpt.bddBelow_image (hcont_r μ).continuousOn
  rw [mem_empDistCloseSet_iff]
  refine ⟨fun hx ↦ csSup_le (hK.image _) ?_, fun hsup μ hμ ↦ ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩; obtain ⟨ν, hν, hle⟩ := hx μ hμ
    exact (csInf_le (hbdd μ) ⟨ν, hν, rfl⟩).trans hle
  · have hinf_le := (le_csSup hK_bdd ⟨μ, hμ, rfl⟩).trans hsup
    obtain ⟨ν₀, hν₀, hmin⟩ := hx_cpt.exists_isMinOn hx_ne (hcont_r μ).continuousOn
    have hinf_eq : sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x) = d μ ν₀ :=
      le_antisymm (csInf_le (hbdd μ) ⟨ν₀, hν₀, rfl⟩)
        (le_csInf (hx_ne.image _) (by rintro _ ⟨ν, hν, rfl⟩; exact hmin hν))
    exact ⟨ν₀, hν₀, hinf_eq ▸ hinf_le⟩
end Topological

/-- On a nonempty compact metric Borel space, Walters' theorem
`Dynamics.exists_seq_norm_eq_one_separating_probabilityMeasure` produces a unit-norm sequence
`γ : ℕ → C(X, ℝ)` whose `Dynamics.weakStarSeqDist γ` is a weak-$*$ metric. -/
theorem isWeakStarMetric_weakStarSeqDist [MetricSpace X] [CompactSpace X] [Nonempty X]
    [BorelSpace X] :
    ∃ γ : ℕ → C(X, ℝ), (∀ i, ‖γ i‖ = 1) ∧ IsWeakStarMetric (weakStarSeqDist γ) := by
  obtain ⟨γ, hγ, -, hnonneg, heq0, hcomm, htri, htend⟩ :=
    exists_seq_norm_eq_one_separating_probabilityMeasure (X := X)
  exact ⟨γ, hγ, isWeakStarMetric_of_tendsto_iff hnonneg heq0 hcomm htri htend⟩

/-- On a compact Hausdorff Borel space, `x ∈ empDistCloseSet T d K ε` holds if and only if
`sSup ((fun μ ↦ sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x)) '' K) ≤ ε` whenever
`K.Nonempty` and `IsWeakStarMetric d`. -/
theorem mem_empDistCloseSet_iff_sSup_sInf_le [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {T : X → X} {K : Set (ProbabilityMeasure X)} (hK : K.Nonempty) {x : X} {ε : ℝ} :
    x ∈ empDistCloseSet T d K ε ↔
      sSup ((fun μ ↦ sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x)) '' K) ≤ ε := by
  have hx_ne := nonempty_empMeasureClusterSet T x
  obtain ⟨M, hM⟩ :=
    (isCompact_probabilityMeasure_univ.prod isCompact_probabilityMeasure_univ).bddAbove_image
      hd.continuous.continuousOn
  have hK_bdd : BddAbove
      ((fun μ ↦ sInf ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x)) '' K) := by
    refine ⟨M, ?_⟩; rintro _ ⟨μ, -, rfl⟩; obtain ⟨ν₀, hν₀⟩ := hx_ne
    have hlow : BddBelow ((fun ν ↦ d μ ν) '' empMeasureClusterSet T x) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact hd.nonneg μ ν⟩
    exact (csInf_le hlow ⟨ν₀, hν₀, rfl⟩).trans
      (hM ⟨(μ, ν₀), Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _), rfl⟩)
  exact mem_empDistCloseSet_iff_sSup_sInf_le_of_continuous hd.continuous hK hx_ne
    (isCompact_empMeasureClusterSet T x) hK_bdd
end WeakStarMetricAndBalls

/-! ### 4. Dense Empirical Measures and Observable Measures -/
section DenseAndObservable
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

section OpensMeasurable
variable [OpensMeasurableSpace X]

/-- The set $\mathcal{M}^*_{\mathrm{dense}}(T)$ of `T`-invariant probability measures `μ` such
that for every weak-$*$ open neighborhood `V` of `μ`, `interEmpiricalTargetSet T V` is dense
in `X`. -/
@[expose] def denseEmpiricalMeasures (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ ∈ invariantProbMeasures T |
    ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V → Dense (interEmpiricalTargetSet T V)}

lemma denseEmpiricalMeasures_def (T : X → X) :
    denseEmpiricalMeasures T = {μ ∈ invariantProbMeasures T |
      ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
        Dense (interEmpiricalTargetSet T V)} := rfl

@[grind =] lemma mem_denseEmpiricalMeasures_iff {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ denseEmpiricalMeasures T ↔ μ ∈ invariantProbMeasures T ∧
      ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
        Dense (interEmpiricalTargetSet T V) := Iff.rfl

lemma denseEmpiricalMeasures_subset_invariantProbMeasures (T : X → X) :
    denseEmpiricalMeasures T ⊆ invariantProbMeasures T := fun _ hμ ↦ hμ.1

/-- Weak-$*$ open-neighborhood density of `interEmpiricalTargetSet` at `μ` is equivalent to
density for all `weakStarBall d μ ε` (`ε > 0`) under any weak-$*$ metric `d`. -/
theorem dense_interEmpiricalTargetSet_weakStarBall_iff
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    (T : X → X) (μ : ProbabilityMeasure X) :
    (∀ ε > 0, Dense (interEmpiricalTargetSet T (weakStarBall d μ ε))) ↔
      ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
        Dense (interEmpiricalTargetSet T V) := by
  refine ⟨fun h V hV hμV ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨r, hr, hsub⟩ := (hd.mem_nhds_iff μ V).mp (hV.mem_nhds hμV)
    exact (h r hr).mono (interEmpiricalTargetSet_mono hsub)
  · exact h (weakStarBall d μ ε) (hd.isOpen_weakStarBall μ ε)
      (mem_weakStarBall_iff.mpr (by simpa [hd.self] using hε))

/-- Characterization of `PaperLib.Dynamics.denseEmpiricalMeasures` via density of `empDistCloseSet`
for
any weak-$*$ metric `d`. -/
theorem mem_denseEmpiricalMeasures_iff_dense_empDistCloseSet
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ denseEmpiricalMeasures T ↔
      μ ∈ invariantProbMeasures T ∧ ∀ ε > 0, Dense (empDistCloseSet T d {μ} ε) := by
  rw [mem_denseEmpiricalMeasures_iff]; refine and_congr_right fun _ ↦ ?_
  rw [← dense_interEmpiricalTargetSet_weakStarBall_iff hd]
  exact ⟨fun h ε hε ↦
      (h ε hε).mono (interEmpiricalTargetSet_weakStarBall_subset_empDistCloseSet μ ε),
    fun h ε hε ↦ (h (ε / 2) (half_pos hε)).mono
      (empDistCloseSet_subset_interEmpiricalTargetSet_weakStarBall μ (half_lt_self hε))⟩

/-- The set $\mathcal{O}_T(m)$ of `m`-observable (physical-like / SRB-like) probability measures
for `T`. -/
@[expose] def observableMeasures (T : X → X) (m : Measure X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X |
    ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V → 0 < m (interEmpiricalTargetSet T V)}

lemma observableMeasures_def (T : X → X) (m : Measure X) :
    observableMeasures T m = {μ : ProbabilityMeasure X |
      ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
        0 < m (interEmpiricalTargetSet T V)} := rfl

@[grind =] lemma mem_observableMeasures_iff {T : X → X} {m : Measure X}
    {μ : ProbabilityMeasure X} : μ ∈ observableMeasures T m ↔
      ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
        0 < m (interEmpiricalTargetSet T V) := Iff.rfl

/-- Characterization of `PaperLib.Dynamics.observableMeasures` via positivity of
`m (empDistCloseSet T d {μ} ε)` for any weak-$*$ metric `d`. -/
theorem mem_observableMeasures_iff_measure_empDistCloseSet_pos
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {T : X → X} {m : Measure X} {μ : ProbabilityMeasure X} :
    μ ∈ observableMeasures T m ↔ ∀ ε > 0, 0 < m (empDistCloseSet T d {μ} ε) := by
  rw [mem_observableMeasures_iff]; refine ⟨fun h ε hε ↦ ?_, fun h V hV hμV ↦ ?_⟩
  · have hpos := h (weakStarBall d μ ε) (hd.isOpen_weakStarBall μ ε)
      (mem_weakStarBall_iff.mpr (by simpa [hd.self] using hε))
    exact hpos.trans_le
      (measure_mono (interEmpiricalTargetSet_weakStarBall_subset_empDistCloseSet μ ε))
  · obtain ⟨r, hr, hsub⟩ := (hd.mem_nhds_iff μ V).mp (hV.mem_nhds hμV)
    exact (h (r / 2) (half_pos hr)).trans_le (measure_mono
      ((empDistCloseSet_subset_interEmpiricalTargetSet_weakStarBall μ (half_lt_self hr)).trans
        (interEmpiricalTargetSet_mono hsub)))

/-- `PaperLib.Dynamics.observableMeasures T m` is always weak-$*$ closed. -/
theorem isClosed_observableMeasures (T : X → X) (m : Measure X) :
    IsClosed (observableMeasures T m) := by
  rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun μ hμ V hV hμV ↦ ?_) subset_closure
  obtain ⟨ν, _, hν_obs⟩ := mem_closure_iff.mp hμ V hV hμV; exact hν_obs V hV (by assumption)
end OpensMeasurable

section Borel
variable [HasOuterApproxClosed X] [BorelSpace X]

/-- For continuous `T` on a Borel space with `HasOuterApproxClosed`,
`PaperLib.Dynamics.denseEmpiricalMeasures T` is weak-$*$ closed. -/
theorem isClosed_denseEmpiricalMeasures {T : X → X} (hT : Continuous T) :
    IsClosed (denseEmpiricalMeasures T) := by
  rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun μ hμ ↦ ?_) subset_closure
  refine ⟨(isClosed_invariantProbMeasures hT).closure_subset_iff.mpr
      (denseEmpiricalMeasures_subset_invariantProbMeasures T) hμ, fun V hV hμV ↦ ?_⟩
  obtain ⟨ν, hνV, hν_dense⟩ := mem_closure_iff.mp hμ V hV hμV; exact hν_dense.2 V hV hνV

/-- For continuous `T` on a Borel space with `HasOuterApproxClosed` and measurable singletons,
every `m`-observable probability measure is `T`-invariant. -/
theorem observableMeasures_subset_invariantProbMeasures [MeasurableSingletonClass X]
    {T : X → X} (hT : Continuous T) (m : Measure X) :
    observableMeasures T m ⊆ invariantProbMeasures T := by
  intro μ hμ; refine (isClosed_invariantProbMeasures hT).closure_subset_iff.mpr Subset.rfl ?_
  rw [mem_closure_iff]; intro V hV hμV; have hpos := hμ V hV hμV
  have hne : (interEmpiricalTargetSet T V).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
  obtain ⟨x, ν, hν_cl, hνV⟩ := hne
  exact ⟨ν, hνV, empMeasureClusterSet_subset_invariantProbMeasures hT x hν_cl⟩
end Borel
end DenseAndObservable

/-! ### 5. Measure Center -/
section MeasureCenter
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The measure center $C_T(X) = \overline{\bigcup_{\mu \in \mathcal{M}(X, T)} \mathrm{supp}(\mu)}$
of a dynamical system `(X, T)`. -/
@[expose] def measureCenter (T : X → X) : Set X :=
  closure (⋃ μ ∈ invariantProbMeasures T, (μ : Measure X).support)

lemma measureCenter_def (T : X → X) :
    measureCenter T = closure (⋃ μ ∈ invariantProbMeasures T, (μ : Measure X).support) := rfl

@[simp, grind =] lemma mem_measureCenter_iff {T : X → X} {x : X} :
    x ∈ measureCenter T ↔
      x ∈ closure (⋃ μ ∈ invariantProbMeasures T, (μ : Measure X).support) := Iff.rfl

/-- The support of every `T`-invariant probability measure is contained in
`PaperLib.Dynamics.measureCenter T`. -/
theorem measure_support_subset_measureCenter {T : X → X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ invariantProbMeasures T) : (μ : Measure X).support ⊆ measureCenter T :=
  Subset.trans
    (Set.subset_biUnion_of_mem (u := fun ν : ProbabilityMeasure X ↦ (ν : Measure X).support) hμ)
    subset_closure

/-- `PaperLib.Dynamics.measureCenter T` is closed. -/
theorem isClosed_measureCenter (T : X → X) : IsClosed (measureCenter T) := isClosed_closure

/-- On a compact space, `PaperLib.Dynamics.measureCenter T` is compact. -/
theorem isCompact_measureCenter [CompactSpace X] (T : X → X) : IsCompact (measureCenter T) :=
  (isClosed_measureCenter T).isCompact

/-- On a hereditarily Lindelöf space, `x ∈ measureCenter T` if and only if every open
neighborhood of `x` has positive measure for some `T`-invariant probability measure. -/
theorem mem_measureCenter_iff_forall_isOpen [HereditarilyLindelofSpace X]
    {T : X → X} {x : X} :
    x ∈ measureCenter T ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ μ ∈ invariantProbMeasures T, 0 < (μ : Measure X) U := by
  rw [mem_measureCenter_iff, mem_closure_iff]
  refine ⟨fun h U hU hxU ↦ ?_, fun h U hU hxU ↦ ?_⟩
  · obtain ⟨y, hyU, hyS⟩ := h U hU hxU; simp only [Set.mem_iUnion, exists_prop] at hyS
    obtain ⟨μ, hμ, hy_supp⟩ := hyS
    exact ⟨μ, hμ, (Measure.mem_support_iff_forall y).mp hy_supp U (hU.mem_nhds hyU)⟩
  · obtain ⟨μ, hμ, hpos⟩ := h U hU hxU
    obtain ⟨y, hyU, hy_supp⟩ := Measure.nonempty_inter_support_of_pos hpos
    exact ⟨y, hyU, Set.mem_biUnion hμ hy_supp⟩

/-- On a nonempty compact Hausdorff Borel space, the measure center of any continuous map is
nonempty. -/
theorem nonempty_measureCenter [CompactSpace X] [T2Space X] [Nonempty X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) : (measureCenter T).Nonempty := by
  obtain ⟨μ, hμ_mp, _, hμ_prob⟩ := MeasureTheory.exists_measurePreserving_probabilityMeasure hT
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : μ Set.univ = 0 := by
      simpa [hemp] using Measure.measure_compl_support_of_regular (μ := μ)
    exact zero_ne_one (h0.symm.trans hμ_prob.measure_univ)
  obtain ⟨x, hx⟩ := hsupp_ne
  exact ⟨x, measure_support_subset_measureCenter (T := T) (μ := ⟨μ, hμ_prob⟩) hμ_mp hx⟩

/-- For any continuous map `T : X → X` on a topological measurable space with measurable open
sets, `PaperLib.Dynamics.measureCenter T` is forward `T`-invariant. -/
theorem mapsTo_measureCenter [OpensMeasurableSpace X] {T : X → X} (hT : Continuous T) :
    Set.MapsTo T (measureCenter T) (measureCenter T) := by
  have hS : Set.MapsTo T (⋃ μ ∈ invariantProbMeasures T, (μ : Measure X).support)
      (⋃ μ ∈ invariantProbMeasures T, (μ : Measure X).support) := by
    rintro x hx; simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨μ, hμ, hx_supp⟩ := hx; refine ⟨μ, hμ, ?_⟩
    rw [Measure.support_eq_forall_isOpen]; intro U hTxU hU
    have hpos : 0 < (μ : Measure X) (T ⁻¹' U) :=
      (Measure.mem_support_iff_forall x).mp hx_supp (T ⁻¹' U) ((hU.preimage hT).mem_nhds hTxU)
    rwa [hμ.measure_preimage hU.nullMeasurableSet] at hpos
  exact hS.closure hT
end MeasureCenter

/-! ### 6. Approximate Product Property -/
section ApproxProductProperty
variable {X : Type*} [PseudoMetricSpace X]

/-- A dynamical system `(X, T)` on a pseudometric space satisfies the approximate product property
($ApPP$) if for all `ε > 0`, `δ₁ > 0`, `δ₂ > 0`, there exists `N ≥ 1` such that for any `n ≥ N`
and any sequence `y : ℕ → X`, there exist `h : ℕ → ℕ` and `x : X` with `h 0 = 0`,
`n ≤ h (i + 1) - h i ≤ n * (1 + δ₂)`, and at most `δ₁ * n` indices `j < n` satisfying
`ε ≤ dist (T^[h i + j] x) (T^[j] (y i))` for every `i : ℕ`. -/
@[expose] def HasApproxProductProperty (T : X → X) : Prop :=
  ∀ ε > 0, ∀ δ₁ > 0, ∀ δ₂ > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ y : ℕ → X,
    ∃ (h : ℕ → ℕ) (x : X), h 0 = 0 ∧
      (∀ i : ℕ, h i + n ≤ h (i + 1) ∧ ((h (i + 1) : ℝ) - (h i : ℝ)) ≤ (n : ℝ) * (1 + δ₂)) ∧
      (∀ i : ℕ, ({j : ℕ | j < n ∧ ε ≤ dist (T^[h i + j] x) (T^[j] (y i))}.ncard : ℝ) ≤
        δ₁ * (n : ℝ))

lemma hasApproxProductProperty_def (T : X → X) : HasApproxProductProperty T =
    (∀ ε > 0, ∀ δ₁ > 0, ∀ δ₂ > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ y : ℕ → X,
      ∃ (h : ℕ → ℕ) (x : X), h 0 = 0 ∧
        (∀ i : ℕ, h i + n ≤ h (i + 1) ∧ ((h (i + 1) : ℝ) - (h i : ℝ)) ≤ (n : ℝ) * (1 + δ₂)) ∧
        (∀ i : ℕ, ({j : ℕ | j < n ∧ ε ≤ dist (T^[h i + j] x) (T^[j] (y i))}.ncard : ℝ) ≤
          δ₁ * (n : ℝ))) := rfl

@[grind =] lemma hasApproxProductProperty_iff {T : X → X} : HasApproxProductProperty T ↔
    ∀ ε > 0, ∀ δ₁ > 0, ∀ δ₂ > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ y : ℕ → X,
      ∃ (h : ℕ → ℕ) (x : X), h 0 = 0 ∧
        (∀ i : ℕ, h i + n ≤ h (i + 1) ∧ ((h (i + 1) : ℝ) - (h i : ℝ)) ≤ (n : ℝ) * (1 + δ₂)) ∧
        (∀ i : ℕ, ({j : ℕ | j < n ∧ ε ≤ dist (T^[h i + j] x) (T^[j] (y i))}.ncard : ℝ) ≤
          δ₁ * (n : ℝ)) := Iff.rfl
end ApproxProductProperty

/-! ### 7. `[Nontrivial]` Concrete Witnesses on `Bool` -/
section Witnesses
private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolUniformMeasure : IsProbabilityMeasure boolUniformMeasure :=
  ⟨by
    simp only [boolUniformMeasure, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private noncomputable def boolUniformProb : ProbabilityMeasure Bool :=
  ⟨boolUniformMeasure, isProbabilityMeasure_boolUniformMeasure⟩

private noncomputable def boolDiracProb (b : Bool) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩

private lemma boolDiracProb_ne (b₁ b₂ : Bool) (h : b₁ ≠ b₂) :
    boolDiracProb b₁ ≠ boolDiracProb b₂ := fun heq ↦ by
  have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {b₁}) heq
  simp [boolDiracProb, Measure.dirac_apply', h] at hval

private lemma boolUniformProb_ne_dirac (b : Bool) : boolUniformProb ≠ boolDiracProb b :=
  fun heq ↦ by
    have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {b}) heq
    have h1 : (boolUniformProb : Measure Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
      cases b <;> simp [boolUniformProb, boolUniformMeasure, Measure.dirac_apply']
    have h2 : (boolDiracProb b : Measure Bool) {b} = 1 := by
      simp [boolDiracProb, Measure.dirac_apply']
    rw [h1, h2] at hval; have hmul := congrArg (· * 2) hval
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul; norm_num at hmul

private lemma empMeasureClusterSet_id_bool (b : Bool) :
    empMeasureClusterSet (id : Bool → Bool) b = {boolDiracProb b} := by
  have heq : ∀ n : ℕ, empMeasureSeq (id : Bool → Bool) b n = boolDiracProb b := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective; ext s hs
    simp only [empMeasureSeq_eq_occupationProbMeasure, coe_occupationProbMeasure,
      occupationMeasure_apply _ _ hs, Function.iterate_id, id_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, boolDiracProb, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ hs, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top (n + 1)), one_mul]
  exact empMeasureClusterSet_eq_singleton_of_tendsto (tendsto_const_nhds.congr fun n ↦ (heq n).symm)

private lemma empMeasureClusterSet_bool_not (b : Bool) :
    empMeasureClusterSet Bool.not b = {boolUniformProb} := by
  refine empMeasureClusterSet_eq_singleton_of_tendsto ?_
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hint : ∫ z, f z ∂(boolUniformProb : Measure Bool) = (f b + f (!b)) / 2 := by
    change ∫ z, f z ∂boolUniformMeasure = _
    simp only [boolUniformMeasure, integral_smul_measure,
      integral_add_measure (BoundedContinuousFunction.integrable _ f)
        (BoundedContinuousFunction.integrable _ f),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    cases b <;> simp <;> ring
  have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range M, f (Bool.not^[j] b) =
      ((M : ℝ) * (f b + f (!b)) + if M % 2 = 0 then 0 else f b - f (!b)) / 2 := fun M ↦ by
    induction M using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih _ =>
      have hm1 : (m + 2) % 2 = m % 2 := by omega
      have hpair : Bool.not^[m + 1] b = !(Bool.not^[m] b) := Function.iterate_succ_apply' ..
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hpair, hm1]
      cases Bool.not^[m] b <;> cases b <;> simp <;> ring
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds
        (x := (1 : ℝ))))).mul_const (|f b - f (!b)| / 2))) (fun _ ↦ norm_nonneg _) fun n ↦ ?_))
  rw [integral_empMeasureSeq_eq_birkhoffAverage, hint, birkhoffAverage, birkhoffSum, smul_eq_mul,
    hsum]
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : ((n + 1 : ℕ) : ℝ)⁻¹ * ((((n + 1 : ℕ) : ℝ) * (f b + f (!b)) +
      if (n + 1) % 2 = 0 then 0 else f b - f (!b)) / 2) - (f b + f (!b)) / 2 =
      ((n + 1 : ℝ)⁻¹) * (if (n + 1) % 2 = 0 then 0 else (f b - f (!b)) / 2) := by
    push_cast; split_ifs <;> field_simp [hn_ne] <;> ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs <;> [simp only [abs_zero]; simp only [abs_div, abs_two, le_rfl]]; positivity

private lemma interEmpiricalTargetSet_bool_not {V : Set (ProbabilityMeasure Bool)}
    (hV : boolUniformProb ∈ V) : interEmpiricalTargetSet Bool.not V = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    ⟨boolUniformProb, by rw [empMeasureClusterSet_bool_not]; exact Set.mem_singleton _, hV⟩

private lemma boolUniformProb_mem_invariant_not :
    boolUniformProb ∈ invariantProbMeasures Bool.not := by
  rw [mem_invariantProbMeasures_iff_map_eq (measurable_of_countable _)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map (ν := boolUniformProb)]
  change boolUniformMeasure.map Bool.not = boolUniformMeasure
  rw [boolUniformMeasure, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _),
    Bool.not_false, Bool.not_true, add_comm]
  exact (measurable_of_countable _).aemeasurable

/-- `[Nontrivial]` concrete witness for `PaperLib.Dynamics.empMeasureClusterSet` on `Bool`. -/
private theorem empMeasureClusterSet_bool_witness :
    Nontrivial Bool ∧
      empMeasureClusterSet (id : Bool → Bool) false =
        {⟨Measure.dirac false, Measure.dirac.isProbabilityMeasure⟩} ∧
      empMeasureClusterSet (id : Bool → Bool) true =
        {⟨Measure.dirac true, Measure.dirac.isProbabilityMeasure⟩} ∧
      empMeasureClusterSet (id : Bool → Bool) false ≠
        empMeasureClusterSet (id : Bool → Bool) true ∧
      ∃ μ : ProbabilityMeasure Bool,
        (μ : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
        (∀ b : Bool, empMeasureClusterSet Bool.not b = {μ}) ∧
        empMeasureClusterSet Bool.not false ≠ empMeasureClusterSet (id : Bool → Bool) false := by
  refine ⟨inferInstance, empMeasureClusterSet_id_bool false, empMeasureClusterSet_id_bool true,
    ?_, boolUniformProb, rfl, empMeasureClusterSet_bool_not, ?_⟩
  · intro h; have hm : boolDiracProb false ∈ ({boolDiracProb true} : Set _) := by
      rw [← empMeasureClusterSet_id_bool true, ← h, empMeasureClusterSet_id_bool false]; rfl
    exact boolDiracProb_ne false true (by decide) (Set.mem_singleton_iff.mp hm)
  · intro h; have hm : boolUniformProb ∈ ({boolDiracProb false} : Set _) := by
      rw [← empMeasureClusterSet_id_bool false, ← h, empMeasureClusterSet_bool_not false]; rfl
    exact boolUniformProb_ne_dirac false (Set.mem_singleton_iff.mp hm)

/-- `[Nontrivial]` concrete witness for `PaperLib.Dynamics.denseEmpiricalMeasures` on `Bool`. -/
private theorem denseEmpiricalMeasures_bool_witness :
    Nontrivial Bool ∧ denseEmpiricalMeasures (id : Bool → Bool) = ∅ ∧
      ∃ μ : ProbabilityMeasure Bool,
        (μ : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
        denseEmpiricalMeasures Bool.not = {μ} := by
  refine ⟨inferInstance, ?_, boolUniformProb, rfl, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_denseEmpiricalMeasures_iff] at hμ
    have hne : ∀ b : Bool, μ ∈ ({boolDiracProb b}ᶜ : Set _) → False := fun b hb ↦ by
      obtain ⟨_, hx_eq, ν, hν_cl, hν_mem⟩ :=
        (hμ.2 ({boolDiracProb b}ᶜ) isClosed_singleton.isOpen_compl hb).inter_open_nonempty
          {b} (isOpen_discrete _) (Set.singleton_nonempty b)
      rw [Set.mem_singleton_iff.mp hx_eq, empMeasureClusterSet_id_bool b,
        Set.mem_singleton_iff] at hν_cl; exact hν_mem hν_cl
    by_cases hf : μ = boolDiracProb false
    · exact hne true (by simp [hf, boolDiracProb_ne false true (by decide)])
    · exact hne false hf
  · ext μ; simp only [mem_denseEmpiricalMeasures_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
    · by_contra hne
      obtain ⟨x, ν, hν_cl, hν_mem⟩ :=
        (h ({boolUniformProb}ᶜ) isClosed_singleton.isOpen_compl hne).nonempty
      rw [empMeasureClusterSet_bool_not x, Set.mem_singleton_iff] at hν_cl; exact hν_mem hν_cl
    · rintro rfl; refine ⟨boolUniformProb_mem_invariant_not, fun V _ hμV ↦ ?_⟩
      rw [interEmpiricalTargetSet_bool_not hμV]; exact dense_univ

/-- `[Nontrivial]` concrete witness for `PaperLib.Dynamics.observableMeasures` on `Bool` with the
uniform
measure. -/
private theorem observableMeasures_bool_witness :
    Nontrivial Bool ∧
      let m : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
      ∃ μ : ProbabilityMeasure Bool, (μ : Measure Bool) = m ∧
        observableMeasures (id : Bool → Bool) m =
          {⟨Measure.dirac false, Measure.dirac.isProbabilityMeasure⟩,
           ⟨Measure.dirac true, Measure.dirac.isProbabilityMeasure⟩} ∧
        μ ∉ observableMeasures (id : Bool → Bool) m ∧
        observableMeasures Bool.not m = {μ} := by
  have hemp_id : interEmpiricalTargetSet (id : Bool → Bool)
      ({boolDiracProb false, boolDiracProb true}ᶜ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro b ⟨ν, hν_cl, hν_mem⟩
    rw [empMeasureClusterSet_id_bool b, Set.mem_singleton_iff] at hν_cl
    rw [hν_cl] at hν_mem; clear hν_cl; cases b <;> simp at hν_mem
  have hcl : IsClosed ({boolDiracProb false, boolDiracProb true} :
      Set (ProbabilityMeasure Bool)) := isClosed_singleton.union isClosed_singleton
  refine ⟨inferInstance, boolUniformProb, rfl, ?_, ?_, ?_⟩
  · ext μ; simp only [mem_observableMeasures_iff]; refine ⟨fun h ↦ ?_, fun h V _ hμV ↦ ?_⟩
    · by_contra hnot
      have hpos := h ({boolDiracProb false, boolDiracProb true}ᶜ) hcl.isOpen_compl hnot
      rw [hemp_id, measure_empty] at hpos; exact lt_irrefl 0 hpos
    · have hobs : ∀ b : Bool, μ = boolDiracProb b →
          0 < boolUniformMeasure (interEmpiricalTargetSet (id : Bool → Bool) V) := by
        rintro b rfl
        have hsub : ({b} : Set Bool) ⊆ interEmpiricalTargetSet (id : Bool → Bool) V :=
          fun _ hx ↦ ⟨boolDiracProb b, by
            rw [Set.mem_singleton_iff.mp hx, empMeasureClusterSet_id_bool]
            exact Set.mem_singleton _, hμV⟩
        have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {b} := by
          cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']
        exact hpos.trans_le (measure_mono hsub)
      rcases Set.mem_insert_iff.mp h with h | h <;>
        [exact hobs false h; exact hobs true (Set.mem_singleton_iff.mp h)]
  · intro hmem
    have hnot : boolUniformProb ∉ ({boolDiracProb false, boolDiracProb true} : Set _) := by
      simp [boolUniformProb_ne_dirac false, boolUniformProb_ne_dirac true]
    have hpos := hmem ({boolDiracProb false, boolDiracProb true}ᶜ) hcl.isOpen_compl hnot
    rw [hemp_id, measure_empty] at hpos; exact lt_irrefl 0 hpos
  · ext μ; simp only [mem_observableMeasures_iff, Set.mem_singleton_iff]; refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hne
      have hpos := h ({boolUniformProb}ᶜ) isClosed_singleton.isOpen_compl hne
      have hemp : interEmpiricalTargetSet Bool.not ({boolUniformProb}ᶜ) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro b ⟨ν, hν_cl, hν_mem⟩
        rw [empMeasureClusterSet_bool_not b, Set.mem_singleton_iff] at hν_cl; exact hν_mem hν_cl
      rw [hemp, measure_empty] at hpos; exact lt_irrefl 0 hpos
    · rintro rfl V _ hμV
      have hm_eq : (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) =
          boolUniformMeasure := rfl
      rw [interEmpiricalTargetSet_bool_not hμV, hm_eq,
        isProbabilityMeasure_boolUniformMeasure.measure_univ]; exact zero_lt_one

/-- `[Nontrivial]` concrete witness for `PaperLib.Dynamics.measureCenter` on `Bool`. -/
private theorem measureCenter_bool_witness :
    Nontrivial Bool ∧ measureCenter (id : Bool → Bool) = Set.univ ∧
      measureCenter Bool.not = Set.univ ∧ measureCenter (fun _ : Bool ↦ false) = {false} ∧
      measureCenter (fun _ : Bool ↦ false) ≠ Set.univ := by
  have hid : measureCenter (id : Bool → Bool) = Set.univ := Set.eq_univ_of_forall fun b ↦
    measure_support_subset_measureCenter (MeasurePreserving.id (boolDiracProb b : Measure Bool))
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        simp [boolDiracProb, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)])
  have hnot : measureCenter Bool.not = Set.univ := Set.eq_univ_of_forall fun b ↦
    measure_support_subset_measureCenter boolUniformProb_mem_invariant_not
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        change 0 < boolUniformMeasure U
        have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {b} := by
          cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']
        exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU))))
  have hconst : measureCenter (fun _ : Bool ↦ false) = {false} := by
    refine Subset.antisymm (isClosed_singleton.closure_subset_iff.mpr (Set.iUnion₂_subset
        fun μ hμ ↦ Measure.support_subset_of_isClosed isClosed_singleton ?_)) ?_
    · rw [mem_ae_iff]
      have hpre : ((fun _ : Bool ↦ false) ⁻¹' ({false}ᶜ : Set Bool)) = ∅ := by ext b; simp
      rw [← hμ.map_eq, Measure.map_apply (measurable_of_countable _)
        (measurableSet_singleton false).compl, hpre, measure_empty]
    · have hmp : boolDiracProb false ∈ invariantProbMeasures (fun _ : Bool ↦ false) := by
        refine ⟨measurable_of_countable _, ?_⟩; ext s hs
        rw [Measure.map_apply (measurable_of_countable _) hs]
        simp only [boolDiracProb, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs]
        by_cases hf : false ∈ s <;> simp [hf]
      exact Set.singleton_subset_iff.mpr (measure_support_subset_measureCenter hmp
        ((Measure.mem_support_iff_forall false).mpr fun U hU ↦ by
          simp [boolDiracProb, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]))
  refine ⟨inferInstance, hid, hnot, hconst, fun h ↦ ?_⟩
  have hmem : true ∈ ({false} : Set Bool) := by rw [← hconst, h]; exact Set.mem_univ _
  simp at hmem

/-- `[Nontrivial]` concrete witness for `PaperLib.Dynamics.HasApproxProductProperty` on `Bool`
equipped
with `Dynamics.boolDiscreteMetricSpace`. -/
private theorem hasApproxProductProperty_bool_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧ HasApproxProductProperty Bool.not ∧
      ¬ HasApproxProductProperty (id : Bool → Bool) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace; refine ⟨inferInstance, ?_, ?_⟩
  · intro ε hε δ₁ hδ₁ δ₂ hδ₂; obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ₂
    refine ⟨N₀ + 1, by omega, fun n hn y ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_le_nδ₂ : (1 : ℝ) ≤ (n : ℝ) * δ₂ := by
      have hdiv : (1 : ℝ) / (n : ℝ) ≤ δ₂ :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans hN₀.le
      rw [div_le_iff₀ hn_pos] at hdiv; linarith
    let h : ℕ → ℕ := Nat.rec 0 fun i hi ↦
      if Bool.not^[hi + n] (y 0) = y (i + 1) then hi + n else hi + n + 1
    have horbit : ∀ i : ℕ, Bool.not^[h i] (y 0) = y i := fun i ↦ by
      induction i with
      | zero => simp [h]
      | succ k _ =>
        change Bool.not^[if Bool.not^[h k + n] (y 0) = y (k + 1) then h k + n else h k + n + 1]
          (y 0) = y (k + 1)
        split_ifs with heq
        · exact heq
        · rw [Function.iterate_succ_apply']
          cases hx : Bool.not^[h k + n] (y 0) <;> cases hy : y (k + 1) <;> simp_all
    refine ⟨h, y 0, rfl, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · change h i + n ≤ if Bool.not^[h i + n] (y 0) = y (i + 1) then h i + n else h i + n + 1
      split_ifs <;> omega
    · have hle : h (i + 1) ≤ h i + n + 1 := by
        change (if Bool.not^[h i + n] (y 0) = y (i + 1) then h i + n else h i + n + 1) ≤
          h i + n + 1
        split_ifs <;> omega
      have hle_r : (h (i + 1) : ℝ) ≤ ((h i + n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      push_cast at hle_r; linarith
    · have hemp : {j : ℕ | j < n ∧ ε ≤ dist (Bool.not^[h i + j] (y 0)) (Bool.not^[j] (y i))} =
          ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro j ⟨_, hj_dist⟩
        have heq : Bool.not^[h i + j] (y 0) = Bool.not^[j] (y i) := by
          rw [add_comm, Function.iterate_add_apply, horbit i]
        rw [heq, dist_self] at hj_dist; linarith
      rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  · intro hap
    obtain ⟨N, hN1, hspec⟩ := hap (1 / 2) (by norm_num) (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    let y : ℕ → Bool := fun i ↦ if i = 0 then false else true
    obtain ⟨h, x, -, -, hcard⟩ := hspec N le_rfl y
    have hdist_one : dist false true = (1 : ℝ) ∧ dist true false = (1 : ℝ) := by
      change (if false = true then (0 : ℝ) else 1) = 1 ∧
        (if true = false then (0 : ℝ) else 1) = 1
      simp
    have hfail : ∀ i : ℕ, (y i ≠ x) → False := fun i hne ↦ by
      have hc := hcard i
      have hset : {j : ℕ | j < N ∧ (1 / 2 : ℝ) ≤ dist ((id : Bool → Bool)^[h i + j] x)
          ((id : Bool → Bool)^[j] (y i))} = Set.Iio N := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_Iio, Function.iterate_id, id_eq]
        refine ⟨And.left, fun hj ↦ ⟨hj, ?_⟩⟩
        cases hx : x <;> cases hy : y i
        · exact absurd (hx.trans hy.symm) hne.symm
        · rw [hdist_one.1]; norm_num
        · rw [hdist_one.2]; norm_num
        · exact absurd (hx.trans hy.symm) hne.symm
      rw [hset, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at hc
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1; linarith
    cases hx : x <;> [exact hfail 1 (by simp [y, hx]); exact hfail 0 (by simp [y, hx])]
end Witnesses
end PaperLib.Dynamics
