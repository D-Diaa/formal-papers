module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cantor–Bendixson Condensation and Continuous Cumulative Measure Subset Extraction

This module develops the Cantor–Bendixson condensation set and the continuous cumulative measure
subset extraction machinery on pseudo-metric and second-countable metric spaces for metric outer
measures (`MeasureTheory.OuterMeasure.IsMetric`) and $d$-dimensional Hausdorff measure
(`MeasureTheory.Measure.hausdorffMeasure` for $d > 0$):

1. **Cantor–Bendixson Condensation Set**: the condensation set `MeasureTheory.condensationSet`
   ($\mathrm{cond}(F)$), countability of $F \setminus \mathrm{cond}(F)$ in second-countable spaces,
   preperfection, perfection, and compactness of $\mathrm{cond}(F)$, and outer measure preservation
   $m(\mathrm{cond}(F)) = m(F)$ for atomless outer measures.
2. **Continuous Cumulative Measure Subset Extraction**: cumulative sublevel sets
   `MeasureTheory.cumulativeSublevel` ($F_\theta = \{x \in F : \psi(x) \le \theta\}$), right- and
   left-continuity of $\theta \mapsto (m(F_\theta)).\mathrm{toReal}$ for metric outer measures,
   extraction of compact perfect subsets $E \subseteq F$ with prescribed measure
   $m(E) = t \in [0, m(F)]$, and specialization to $d$-dimensional Hausdorff measure $\mu_H[d]$
   for $d > 0$.

## Main declarations

- `MeasureTheory.condensationSet`, `MeasureTheory.countable_diff_condensationSet`,
  `MeasureTheory.perfect_condensationSet`, `MeasureTheory.outerMeasure_condensationSet_eq`:
  Cantor–Bendixson condensation set, countable complement, perfection, and atomless outer measure
  preservation.
- `MeasureTheory.cumulativeSublevel`,
  `MeasureTheory.continuousWithinAt_Ici_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuousWithinAt_Iic_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuousAt_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuous_toReal_outerMeasure_cumulativeSublevel`: cumulative sublevel sets and
  continuity of cumulative outer measure functions.
- `MeasureTheory.exists_cumulativeSublevel_outerMeasure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_measure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_measure_eq_of_pos`,
  `MeasureTheory.exists_isCompact_perfect_subset_hausdorffMeasure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_hausdorffMeasure_eq_of_pos`: compact perfect
  subset extraction for prescribed metric outer measure and $d$-dimensional Hausdorff measure
  values.

## Source correspondence

- `\label{subsec:condensation_perfect_subset_measure}`: module overview of Cantor–Bendixson
  condensation and cumulative measure subset extraction.
- `\label{def:condensation_and_cumulative_sublevel}`: `MeasureTheory.condensationSet`,
  `MeasureTheory.condensationSet_def`, `MeasureTheory.mem_condensationSet_iff`,
  `MeasureTheory.zero_mem_condensationSet_Icc`, `MeasureTheory.two_notMem_condensationSet_Icc`,
  `MeasureTheory.exists_mem_condensationSet_real`,
  `MeasureTheory.exists_notMem_condensationSet_real`, `MeasureTheory.cumulativeSublevel`,
  `MeasureTheory.cumulativeSublevel_def`, `MeasureTheory.mem_cumulativeSublevel_iff`,
  `MeasureTheory.zero_mem_cumulativeSublevel_Icc`,
  `MeasureTheory.one_notMem_cumulativeSublevel_Icc`,
  `MeasureTheory.exists_mem_cumulativeSublevel_real`,
  `MeasureTheory.exists_notMem_cumulativeSublevel_real`.
- `\label{thm:cantor_bendixson_condensation}`:
  `MeasureTheory.condensationSet_subset`, `MeasureTheory.condensationSet_mono`,
  `MeasureTheory.condensationSet_empty`, `MeasureTheory.isOpen_setOf_exists_ball_inter_countable`,
  `MeasureTheory.isClosed_condensationSet`, `MeasureTheory.isCompact_condensationSet`,
  `MeasureTheory.countable_diff_condensationSet`, `MeasureTheory.preperfect_condensationSet`,
  `MeasureTheory.perfect_condensationSet`, `MeasureTheory.outerMeasure_condensationSet_eq`.
- `\label{thm:cumulative_measure_subset_extraction}`:
  `MeasureTheory.cumulativeSublevel_subset`, `MeasureTheory.cumulativeSublevel_mono`,
  `MeasureTheory.iInter_cumulativeSublevel_add_one_div_succ`,
  `MeasureTheory.cumulativeSublevel_eq_iUnion_sub_one_div_succ_union_fiber`,
  `MeasureTheory.monotone_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.isClosed_cumulativeSublevel`, `MeasureTheory.isCompact_cumulativeSublevel`,
  `MeasureTheory.continuousWithinAt_Ici_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuousWithinAt_Iic_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuousAt_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.continuous_toReal_outerMeasure_cumulativeSublevel`,
  `MeasureTheory.exists_cumulativeSublevel_outerMeasure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_measure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_measure_eq_of_pos`,
  `MeasureTheory.exists_isCompact_perfect_subset_hausdorffMeasure_eq`,
  `MeasureTheory.exists_isCompact_perfect_subset_hausdorffMeasure_eq_of_pos`,
  `MeasureTheory.exists_isCompact_perfect_subset_Icc_hausdorffMeasure_one`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

section CondensationSet

/-- The *Cantor–Bendixson condensation set* of a subset $F \subseteq X$ in a pseudo-metric space,
consisting of all points $x \in F$ every open ball neighborhood of which intersects $F$ in an
uncountable set. -/
def condensationSet {X : Type*} [PseudoMetricSpace X] (F : Set X) : Set X :=
  {x : X | x ∈ F ∧ ∀ r > 0, ¬ (Metric.ball x r ∩ F).Countable}

/-- Definitional formula for `MeasureTheory.condensationSet`. -/
lemma condensationSet_def {X : Type*} [PseudoMetricSpace X] (F : Set X) :
    condensationSet F = {x : X | x ∈ F ∧ ∀ r > 0, ¬ (Metric.ball x r ∩ F).Countable} :=
  rfl

/-- A point $x \in X$ belongs to the condensation set $\mathrm{cond}(F)$ if and only if $x \in F$
and every open ball centered at $x$ of positive radius intersects $F$ in an uncountable set. -/
@[simp, grind =]
theorem mem_condensationSet_iff {X : Type*} [PseudoMetricSpace X] {F : Set X} {x : X} :
    x ∈ condensationSet F ↔ x ∈ F ∧ ∀ r > 0, ¬ (Metric.ball x r ∩ F).Countable :=
  Iff.rfl

/-- The condensation set $\mathrm{cond}(F)$ is a subset of $F$. -/
theorem condensationSet_subset {X : Type*} [PseudoMetricSpace X] (F : Set X) :
    condensationSet F ⊆ F :=
  fun _ hx ↦ hx.1

/-- The condensation set operator $F \mapsto \mathrm{cond}(F)$ is monotone with respect to set
inclusion. -/
theorem condensationSet_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hAB : A ⊆ B) :
    condensationSet A ⊆ condensationSet B :=
  fun x hx ↦ ⟨hAB hx.1, fun r hr hcnt ↦ hx.2 r hr
    (hcnt.mono (Set.inter_subset_inter_right (Metric.ball x r) hAB))⟩

/-- The condensation set of the empty set is empty. -/
@[simp, grind =]
theorem condensationSet_empty (X : Type*) [PseudoMetricSpace X] :
    condensationSet (∅ : Set X) = ∅ := by
  ext x
  simp

/-- For any subset $F \subseteq X$, the set of points admitting an open ball neighborhood whose
intersection with $F$ is countable is an open subset of $X$. -/
theorem isOpen_setOf_exists_ball_inter_countable {X : Type*} [PseudoMetricSpace X] (F : Set X) :
    IsOpen {x : X | ∃ r > 0, (Metric.ball x r ∩ F).Countable} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, hr, hcnt⟩
  refine ⟨r / 2, half_pos hr, fun y hy ↦ ⟨r / 2, half_pos hr, hcnt.mono fun z ⟨hzy, hzF⟩ ↦ ?_⟩⟩
  refine ⟨?_, hzF⟩
  rw [Metric.mem_ball] at hy hzy ⊢
  calc
    dist z x ≤ dist z y + dist y x := dist_triangle z y x
    _ < r / 2 + r / 2 := add_lt_add hzy hy
    _ = r := add_halves r

/-- If $F \subseteq X$ is closed in a pseudo-metric space, then its condensation set
$\mathrm{cond}(F)$ is closed. -/
theorem isClosed_condensationSet {X : Type*} [PseudoMetricSpace X] {F : Set X} (hF : IsClosed F) :
    IsClosed (condensationSet F) := by
  have heq : condensationSet F = F \ {x : X | ∃ r > 0, (Metric.ball x r ∩ F).Countable} := by
    ext x
    simp [condensationSet]
  rw [heq]
  exact hF.sdiff (isOpen_setOf_exists_ball_inter_countable F)

/-- If $F \subseteq X$ is compact in a metric space, then its condensation set $\mathrm{cond}(F)$
is compact. -/
theorem isCompact_condensationSet {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) : IsCompact (condensationSet F) :=
  hF.of_isClosed_subset (isClosed_condensationSet hF.isClosed) (condensationSet_subset F)

/-- In a second-countable pseudo-metric space, the complement $F \setminus \mathrm{cond}(F)$ is
countable. -/
theorem countable_diff_condensationSet {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] (F : Set X) :
    (F \ condensationSet F).Countable := by
  obtain ⟨b, bct, _, bbasis⟩ := TopologicalSpace.exists_countable_basis X
  let v : Set (Set X) := {U : Set X | U ∈ b ∧ (U ∩ F).Countable}
  have hv_cnt : (⋃ U ∈ v, U ∩ F).Countable :=
    (bct.mono fun _ (hU : _ ∈ v) ↦ hU.1).biUnion fun _ (hU : _ ∈ v) ↦ hU.2
  refine hv_cnt.mono fun x ⟨hxF, hx_not⟩ ↦ ?_
  rw [mem_condensationSet_iff, not_and_or] at hx_not
  rcases hx_not with hnot | hnot
  · exact (hnot hxF).elim
  · push Not at hnot
    rcases hnot with ⟨r, hr, hcnt⟩
    rcases (bbasis.mem_nhds_iff).mp (Metric.ball_mem_nhds x hr) with ⟨U, hUb, hxU, hU_sub⟩
    exact mem_biUnion ⟨hUb, hcnt.mono (Set.inter_subset_inter_left F hU_sub)⟩ ⟨hxU, hxF⟩

/-- In a second-countable metric space, the condensation set $\mathrm{cond}(F)$ is preperfect
(dense-in-itself). -/
theorem preperfect_condensationSet {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (F : Set X) : Preperfect (condensationSet F) := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
  by_contra! hsub
  have hsingle : (Metric.ball x r ∩ condensationSet F).Countable :=
    (Set.countable_singleton x).mono fun y ⟨hy_ball, hy_cond⟩ ↦ hsub y ⟨hball hy_ball, hy_cond⟩
  have hcover : Metric.ball x r ∩ F ⊆
      (Metric.ball x r ∩ condensationSet F) ∪ (F \ condensationSet F) := fun y ⟨hy_ball, hyF⟩ ↦ by
    by_cases hyc : y ∈ condensationSet F
    · exact Or.inl ⟨hy_ball, hyc⟩
    · exact Or.inr ⟨hyF, hyc⟩
  exact hx.2 r hr ((hsingle.union (countable_diff_condensationSet F)).mono hcover)

/-- In a second-countable metric space, if $F$ is closed then $\mathrm{cond}(F)$ is perfect. -/
theorem perfect_condensationSet {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {F : Set X} (hF : IsClosed F) : Perfect (condensationSet F) :=
  ⟨isClosed_condensationSet hF, preperfect_condensationSet F⟩

/-- In a second-countable pseudo-metric space, any outer measure vanishing on singletons assigns
the same measure to $\mathrm{cond}(F)$ and to $F$. -/
theorem outerMeasure_condensationSet_eq {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] (m : OuterMeasure X) (hm : ∀ x : X, m {x} = 0) (F : Set X) :
    m (condensationSet F) = m F := by
  refine le_antisymm (m.mono (condensationSet_subset F)) ?_
  have hdiff : m (F \ condensationSet F) = 0 :=
    (measure_null_iff_singleton (countable_diff_condensationSet F)).mpr fun x _ ↦ hm x
  have hcov : F ⊆ condensationSet F ∪ (F \ condensationSet F) := fun x hx ↦ by
    by_cases hxc : x ∈ condensationSet F
    · exact Or.inl hxc
    · exact Or.inr ⟨hx, hxc⟩
  calc
    m F ≤ m (condensationSet F ∪ (F \ condensationSet F)) := m.mono hcov
    _ ≤ m (condensationSet F) + m (F \ condensationSet F) := measure_union_le _ _
    _ = m (condensationSet F) := by rw [hdiff, add_zero]

/-- On $\mathbb{R}$, $0$ belongs to the condensation set of $[0, 1]$. -/
lemma zero_mem_condensationSet_Icc :
    (0 : ℝ) ∈ condensationSet (Set.Icc (0 : ℝ) 1) := by
  refine ⟨left_mem_Icc.mpr zero_le_one, fun r hr hcnt ↦ ?_⟩
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hsub : Set.Icc 0 δ ⊆ Metric.ball (0 : ℝ) r ∩ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, hx.1, hx.2.trans ((min_le_right _ _).trans (by norm_num))⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hvol : volume (Set.Icc 0 δ) = 0 := (hcnt.mono hsub).measure_zero volume
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- On $\mathbb{R}$, $2$ does not belong to the condensation set of $[0, 1] \cup \{2\}$. -/
lemma two_notMem_condensationSet_Icc :
    (2 : ℝ) ∉ condensationSet (Set.Icc (0 : ℝ) 1 ∪ {2}) := by
  rw [mem_condensationSet_iff]
  intro ⟨_, hball⟩
  refine hball (1 / 2) (by norm_num) ?_
  refine (Set.countable_singleton (2 : ℝ)).mono fun x ⟨hx_ball, hx_set⟩ ↦ ?_
  rcases hx_set with hxI | hx2
  · rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    have hlt := (abs_lt.mp hx_ball).1
    linarith [hxI.2]
  · exact hx2

/-- Positive non-vacuity witness for `MeasureTheory.condensationSet` on $\mathbb{R}$. -/
lemma exists_mem_condensationSet_real :
    ∃ x : ℝ, x ∈ condensationSet (Set.Icc (0 : ℝ) 1) :=
  ⟨0, zero_mem_condensationSet_Icc⟩

/-- Negative non-tautology witness for `MeasureTheory.condensationSet` on $\mathbb{R}$ inside a
containing set. -/
lemma exists_notMem_condensationSet_real :
    ∃ x ∈ (Set.Icc (0 : ℝ) 1 ∪ {(2 : ℝ)}),
      x ∉ condensationSet (Set.Icc (0 : ℝ) 1 ∪ {(2 : ℝ)}) :=
  ⟨2, Or.inr rfl, two_notMem_condensationSet_Icc⟩

end CondensationSet

section CumulativeMeasureSubsetExtraction

variable {X : Type*}

/-- The *cumulative sublevel set* $F_\theta := \{x \in F : \psi(x) \le \theta\}$ of a real-valued
function $\psi : X \to \mathbb{R}$ on $F \subseteq X$. -/
def cumulativeSublevel (F : Set X) (ψ : X → ℝ) (θ : ℝ) : Set X :=
  {x : X | x ∈ F ∧ ψ x ≤ θ}

/-- Definitional formula for `MeasureTheory.cumulativeSublevel`. -/
lemma cumulativeSublevel_def (F : Set X) (ψ : X → ℝ) (θ : ℝ) :
    cumulativeSublevel F ψ θ = {x : X | x ∈ F ∧ ψ x ≤ θ} :=
  rfl

/-- A point $x \in X$ belongs to the cumulative sublevel set $F_\theta$ if and only if $x \in F$ and
$\psi(x) \le \theta$. -/
@[simp, grind =]
theorem mem_cumulativeSublevel_iff {F : Set X} {ψ : X → ℝ} {θ : ℝ} {x : X} :
    x ∈ cumulativeSublevel F ψ θ ↔ x ∈ F ∧ ψ x ≤ θ :=
  Iff.rfl

/-- Every cumulative sublevel set $F_\theta$ is a subset of $F$. -/
theorem cumulativeSublevel_subset (F : Set X) (ψ : X → ℝ) (θ : ℝ) :
    cumulativeSublevel F ψ θ ⊆ F :=
  fun _ hx ↦ hx.1

/-- The cumulative sublevel sets $F_\theta$ are monotone in the threshold $\theta$. -/
theorem cumulativeSublevel_mono (F : Set X) (ψ : X → ℝ) :
    Monotone (cumulativeSublevel F ψ) :=
  fun _ _ hθ _ hx ↦ ⟨hx.1, hx.2.trans hθ⟩

/-- The cumulative sublevel set $F_\theta$ is the countable intersection of the sublevel sets
$F_{\theta + 1/(n+1)}$ over $n \in \mathbb{N}$. -/
theorem iInter_cumulativeSublevel_add_one_div_succ (F : Set X) (ψ : X → ℝ) (θ : ℝ) :
    (⋂ n : ℕ, cumulativeSublevel F ψ (θ + 1 / (n + 1 : ℝ))) = cumulativeSublevel F ψ θ := by
  ext x
  simp only [mem_iInter, mem_cumulativeSublevel_iff]
  refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hxF, hxθ⟩ n ↦ ⟨hxF, ?_⟩⟩
  · have htend : Tendsto (fun n : ℕ ↦ θ + 1 / (n + 1 : ℝ)) atTop (𝓝 (θ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (h n).2)
  · have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    linarith

/-- The cumulative sublevel set $F_\theta$ decomposes as the union of the increasing countable union
$\bigcup_{n \in \mathbb{N}} F_{\theta - 1/(n+1)}$ and the fiber $F \cap \psi^{-1}(\{\theta\})$. -/
theorem cumulativeSublevel_eq_iUnion_sub_one_div_succ_union_fiber (F : Set X) (ψ : X → ℝ)
    (θ : ℝ) :
    cumulativeSublevel F ψ θ =
      (⋃ n : ℕ, cumulativeSublevel F ψ (θ - 1 / (n + 1 : ℝ))) ∪ (F ∩ ψ ⁻¹' {θ}) := by
  ext x
  simp only [mem_cumulativeSublevel_iff, mem_union, mem_iUnion, mem_inter_iff, mem_preimage,
    mem_singleton_iff]
  refine ⟨fun ⟨hxF, hxθ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hxθ.eq_or_lt with h_eq | h_lt
    · exact Or.inr ⟨hxF, h_eq⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h_lt)
      exact Or.inl ⟨n, hxF, by linarith⟩
  · rcases h with ⟨n, hxF, hle⟩ | ⟨hxF, rfl⟩
    · have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
      exact ⟨hxF, by linarith⟩
    · exact ⟨hxF, le_rfl⟩

/-- For any outer measure $m$ on $X$ and any subset $F \subseteq X$ with $m(F) < \infty$, the
real-valued cumulative measure function $\theta \mapsto (m(F_\theta)).\mathrm{toReal}$ is monotone
on $\mathbb{R}$. -/
theorem monotone_toReal_outerMeasure_cumulativeSublevel (m : OuterMeasure X) {F : Set X}
    (hmF : m F < ⊤) (ψ : X → ℝ) :
    Monotone (fun θ : ℝ ↦ (m (cumulativeSublevel F ψ θ)).toReal) :=
  fun _ b hab ↦ ENNReal.toReal_mono
    ((m.mono (cumulativeSublevel_subset F ψ b)).trans_lt hmF).ne
    (m.mono (cumulativeSublevel_mono F ψ hab))

/-- On $\mathbb{R}$, $0$ belongs to the cumulative sublevel set of $\mathrm{id}$ on $[0, 1]$ at
threshold $1/2$. -/
lemma zero_mem_cumulativeSublevel_Icc :
    (0 : ℝ) ∈ cumulativeSublevel (Set.Icc (0 : ℝ) 1) id (1 / 2) :=
  ⟨left_mem_Icc.mpr zero_le_one, by norm_num⟩

/-- On $\mathbb{R}$, $1$ does not belong to the cumulative sublevel set of $\mathrm{id}$ on $[0, 1]$
at threshold $1/2$. -/
lemma one_notMem_cumulativeSublevel_Icc :
    (1 : ℝ) ∉ cumulativeSublevel (Set.Icc (0 : ℝ) 1) id (1 / 2) := by
  rw [mem_cumulativeSublevel_iff]
  intro ⟨_, hle⟩
  norm_num [id] at hle

/-- Positive non-vacuity witness for `MeasureTheory.cumulativeSublevel` on $\mathbb{R}$. -/
lemma exists_mem_cumulativeSublevel_real :
    ∃ x : ℝ, x ∈ cumulativeSublevel (Set.Icc (0 : ℝ) 1) id (1 / 2) :=
  ⟨0, zero_mem_cumulativeSublevel_Icc⟩

/-- Negative non-tautology witness for `MeasureTheory.cumulativeSublevel` on $\mathbb{R}$. -/
lemma exists_notMem_cumulativeSublevel_real :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, x ∉ cumulativeSublevel (Set.Icc (0 : ℝ) 1) id (1 / 2) :=
  ⟨1, right_mem_Icc.mpr zero_le_one, one_notMem_cumulativeSublevel_Icc⟩

/-- If $F \subseteq X$ is closed in a topological space and $\psi : X \to \mathbb{R}$ is
continuous on $F$, then every cumulative sublevel set $F_\theta$ is closed. -/
theorem isClosed_cumulativeSublevel [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    {ψ : X → ℝ} (hψ : ContinuousOn ψ F) (θ : ℝ) : IsClosed (cumulativeSublevel F ψ θ) := by
  change IsClosed (F ∩ ψ ⁻¹' Set.Iic θ)
  exact hψ.preimage_isClosed_of_isClosed hF isClosed_Iic

section MetricCumulativeMeasure

variable [MetricSpace X]

/-- If $F \subseteq X$ is compact in a metric space and $\psi : X \to \mathbb{R}$ is continuous on
$F$, then every cumulative sublevel set $F_\theta$ is compact. -/
theorem isCompact_cumulativeSublevel {F : Set X} (hF : IsCompact F) {ψ : X → ℝ}
    (hψ : ContinuousOn ψ F) (θ : ℝ) : IsCompact (cumulativeSublevel F ψ θ) :=
  hF.of_isClosed_subset (isClosed_cumulativeSublevel hF.isClosed hψ θ)
    (cumulativeSublevel_subset F ψ θ)

/-- Right-continuity of the cumulative measure function $\theta \mapsto
(m(F_\theta)).\mathrm{toReal}$ at any $\theta \in \mathbb{R}$ when $m$ is a metric outer measure,
$F \subseteq X$ is compact with $m(F) < \infty$, and $\psi : X \to \mathbb{R}$ is continuous on
$F$. -/
theorem continuousWithinAt_Ici_toReal_outerMeasure_cumulativeSublevel (m : OuterMeasure X)
    (hm_metric : m.IsMetric) {F : Set X} (hF : IsCompact F) (hmF : m F < ⊤)
    {ψ : X → ℝ} (hψ : ContinuousOn ψ F) (θ : ℝ) :
    ContinuousWithinAt (fun t : ℝ ↦ (m (cumulativeSublevel F ψ t)).toReal) (Set.Ici θ) θ := by
  borelize X
  let μ : Measure X := m.toMeasure hm_metric.borel_le_caratheodory
  have hμ_eq : ∀ t : ℝ, μ (cumulativeSublevel F ψ t) = m (cumulativeSublevel F ψ t) :=
    fun t ↦ toMeasure_apply m hm_metric.borel_le_caratheodory
      (isClosed_cumulativeSublevel hF.isClosed hψ t).measurableSet
  have hlt_top : ∀ t : ℝ, m (cumulativeSublevel F ψ t) < ⊤ :=
    fun t ↦ (m.mono (cumulativeSublevel_subset F ψ t)).trans_lt hmF
  have hmono_real := monotone_toReal_outerMeasure_cumulativeSublevel m hmF ψ
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let A : ℕ → Set X := fun n ↦ cumulativeSublevel F ψ (θ + 1 / (n + 1 : ℝ))
  have hA_anti : Antitone A := fun i j hij ↦ by
    refine cumulativeSublevel_mono F ψ ?_
    have hle : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hA_meas : ∀ n, NullMeasurableSet (A n) μ :=
    fun n ↦ (isClosed_cumulativeSublevel hF.isClosed hψ _).measurableSet.nullMeasurableSet
  have hA_fin : ∃ n, μ (A n) ≠ ⊤ := ⟨0, by rw [hμ_eq]; exact (hlt_top _).ne⟩
  have hA_tend : Tendsto (⇑μ ∘ A) atTop (𝓝 (μ (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
  have hA_fun : (⇑μ ∘ A) = (fun n ↦ m (A n)) := funext fun n ↦ hμ_eq _
  rw [iInter_cumulativeSublevel_add_one_div_succ, hμ_eq, hA_fun] at hA_tend
  have hreal_tend : Tendsto (fun n ↦ (m (A n)).toReal) atTop
      (𝓝 (m (cumulativeSublevel F ψ θ)).toReal) :=
    (ENNReal.tendsto_toReal (hlt_top θ).ne).comp hA_tend
  rcases Filter.eventually_atTop.mp (hreal_tend.eventually (Metric.ball_mem_nhds _ hε)) with
    ⟨n, hn⟩
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun t (ht : θ ≤ t) hdist ↦ ?_⟩
  have ht_lt : t < θ + 1 / (n + 1 : ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
    linarith
  have h1 := hmono_real ht
  have h2 := hmono_real ht_lt.le
  have hn_dist := hn n le_rfl
  rw [Real.dist_eq] at hn_dist ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hn_dist
  linarith

/-- Left-continuity of the cumulative measure function $\theta \mapsto
(m(F_\theta)).\mathrm{toReal}$ at $\theta \in \mathbb{R}$ when $m$ is a metric outer measure
vanishing on singletons, $F \subseteq X$ is compact with $m(F) < \infty$, $\psi : X \to \mathbb{R}$
is continuous on $F$, and the fiber $F \cap \psi^{-1}(\{\theta\})$ is countable. -/
theorem continuousWithinAt_Iic_toReal_outerMeasure_cumulativeSublevel (m : OuterMeasure X)
    (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0) {F : Set X} (hF : IsCompact F)
    (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F) {θ : ℝ}
    (hfiber : (F ∩ ψ ⁻¹' {θ}).Countable) :
    ContinuousWithinAt (fun t : ℝ ↦ (m (cumulativeSublevel F ψ t)).toReal) (Set.Iic θ) θ := by
  borelize X
  let μ : Measure X := m.toMeasure hm_metric.borel_le_caratheodory
  have hμ_eq : ∀ t : ℝ, μ (cumulativeSublevel F ψ t) = m (cumulativeSublevel F ψ t) :=
    fun t ↦ toMeasure_apply m hm_metric.borel_le_caratheodory
      (isClosed_cumulativeSublevel hF.isClosed hψ t).measurableSet
  have hlt_top : m (cumulativeSublevel F ψ θ) < ⊤ :=
    (m.mono (cumulativeSublevel_subset F ψ θ)).trans_lt hmF
  have hmono_real := monotone_toReal_outerMeasure_cumulativeSublevel m hmF ψ
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let B : ℕ → Set X := fun n ↦ cumulativeSublevel F ψ (θ - 1 / (n + 1 : ℝ))
  have hB_mono : Monotone B := fun i j hij ↦ by
    refine cumulativeSublevel_mono F ψ ?_
    have hle : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hB_tend : Tendsto (⇑μ ∘ B) atTop (𝓝 (μ (⋃ n, B n))) := tendsto_measure_iUnion_atTop hB_mono
  have hfiber_zero : m (F ∩ ψ ⁻¹' {θ}) = 0 :=
    (measure_null_iff_singleton hfiber).mpr fun x _ ↦ hm_sing x
  have hμ_iUnion : μ (⋃ n, B n) = m (cumulativeSublevel F ψ θ) := by
    have hmeas_union : MeasurableSet (⋃ n, B n) :=
      MeasurableSet.iUnion fun n ↦ (isClosed_cumulativeSublevel hF.isClosed hψ _).measurableSet
    rw [toMeasure_apply m hm_metric.borel_le_caratheodory hmeas_union]
    refine le_antisymm (m.mono (iUnion_subset fun n ↦ cumulativeSublevel_mono F ψ ?_)) ?_
    · have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
      linarith
    · calc
        m (cumulativeSublevel F ψ θ) = m ((⋃ n, B n) ∪ (F ∩ ψ ⁻¹' {θ})) := by
          rw [← cumulativeSublevel_eq_iUnion_sub_one_div_succ_union_fiber]
        _ ≤ m (⋃ n, B n) + m (F ∩ ψ ⁻¹' {θ}) := measure_union_le _ _
        _ = m (⋃ n, B n) := by rw [hfiber_zero, add_zero]
  have hB_fun : (⇑μ ∘ B) = (fun n ↦ m (B n)) := funext fun n ↦ hμ_eq _
  rw [hμ_iUnion, hB_fun] at hB_tend
  have hreal_tend : Tendsto (fun n ↦ (m (B n)).toReal) atTop
      (𝓝 (m (cumulativeSublevel F ψ θ)).toReal) :=
    (ENNReal.tendsto_toReal hlt_top.ne).comp hB_tend
  rcases Filter.eventually_atTop.mp (hreal_tend.eventually (Metric.ball_mem_nhds _ hε)) with
    ⟨n, hn⟩
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun t (ht : t ≤ θ) hdist ↦ ?_⟩
  have ht_gt : θ - 1 / (n + 1 : ℝ) < t := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht)] at hdist
    linarith
  have h1 := hmono_real ht_gt.le
  have h2 := hmono_real ht
  have hn_dist := hn n le_rfl
  rw [Real.dist_eq] at hn_dist ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr h2)]
  rw [abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))] at hn_dist
  linarith

/-- Continuity at $\theta \in \mathbb{R}$ of the cumulative measure function
$t \mapsto (m(F_t)).\mathrm{toReal}$ when $m$ is a metric outer measure vanishing on singletons,
$F \subseteq X$ is compact with $m(F) < \infty$, $\psi : X \to \mathbb{R}$ is continuous on $F$,
and the fiber $F \cap \psi^{-1}(\{\theta\})$ is countable. -/
theorem continuousAt_toReal_outerMeasure_cumulativeSublevel (m : OuterMeasure X)
    (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0) {F : Set X} (hF : IsCompact F)
    (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F) {θ : ℝ}
    (hfiber : (F ∩ ψ ⁻¹' {θ}).Countable) :
    ContinuousAt (fun t : ℝ ↦ (m (cumulativeSublevel F ψ t)).toReal) θ :=
  continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iic_toReal_outerMeasure_cumulativeSublevel m hm_metric hm_sing hF hmF hψ
      hfiber,
     continuousWithinAt_Ici_toReal_outerMeasure_cumulativeSublevel m hm_metric hF hmF hψ θ⟩

/-- Continuity of the cumulative measure function $\theta \mapsto (m(F_\theta)).\mathrm{toReal}$
on $\mathbb{R}$ when $m$ is a metric outer measure vanishing on singletons, $F \subseteq X$ is
compact with $m(F) < \infty$, and $\psi : X \to \mathbb{R}$ is continuous on $F$ with countable
fibers on $F$. -/
theorem continuous_toReal_outerMeasure_cumulativeSublevel (m : OuterMeasure X)
    (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0) {F : Set X} (hF : IsCompact F)
    (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) :
    Continuous (fun θ : ℝ ↦ (m (cumulativeSublevel F ψ θ)).toReal) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    continuousAt_toReal_outerMeasure_cumulativeSublevel m hm_metric hm_sing hF hmF hψ (hfiber θ)

/-- By the Intermediate Value Theorem, if $m$ is a metric outer measure on a metric space $X$
vanishing on singletons, $F \subseteq X$ is compact with $m(F) < \infty$, and $\psi : X \to
\mathbb{R}$ is continuous on $F$ with countable fibers on $F$, then for every $t \le m(F)$ there
exists $\theta \in \mathbb{R}$ such that $m(F_\theta) = t$. -/
theorem exists_cumulativeSublevel_outerMeasure_eq (m : OuterMeasure X)
    (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0) {F : Set X} (hF : IsCompact F)
    (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) {t : ℝ≥0∞} (ht : t ≤ m F) :
    ∃ θ : ℝ, m (cumulativeSublevel F ψ θ) = t := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (ht.trans_eq measure_empty)
    refine ⟨0, ?_⟩
    have hemp : cumulativeSublevel (∅ : Set X) ψ 0 = ∅ := by
      ext x
      simp [cumulativeSublevel]
    rw [hemp, measure_empty, ht0]
  · have himg_compact : IsCompact (ψ '' F) := hF.image_of_continuousOn hψ
    rcases himg_compact.bddBelow with ⟨a, ha⟩
    rcases himg_compact.bddAbove with ⟨b, hb⟩
    have ha_lt_b : a - 1 ≤ b := by
      rcases hF_ne with ⟨x₀, hx₀⟩
      linarith [ha (Set.mem_image_of_mem ψ hx₀), hb (Set.mem_image_of_mem ψ hx₀)]
    have h_low : cumulativeSublevel F ψ (a - 1) = ∅ := by
      ext x
      simp only [mem_cumulativeSublevel_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxF
      linarith [ha (Set.mem_image_of_mem ψ hxF)]
    have h_high : cumulativeSublevel F ψ b = F := by
      ext x
      simp only [mem_cumulativeSublevel_iff, and_iff_left_iff_imp]
      exact fun hxF ↦ hb (Set.mem_image_of_mem ψ hxF)
    let g : ℝ → ℝ := fun θ ↦ (m (cumulativeSublevel F ψ θ)).toReal
    have hg_cont : ContinuousOn g (Set.Icc (a - 1) b) :=
      (continuous_toReal_outerMeasure_cumulativeSublevel m hm_metric hm_sing hF hmF hψ
        hfiber).continuousOn
    have hg_low : g (a - 1) = 0 := by simp [g, h_low]
    have hg_high : g b = (m F).toReal := by simp [g, h_high]
    have ht_top : t ≠ ⊤ := (ht.trans_lt hmF).ne
    have ht_mem : t.toReal ∈ Set.Icc (g (a - 1)) (g b) := by
      rw [hg_low, hg_high]
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hmF.ne ht⟩
    rcases intermediate_value_Icc ha_lt_b hg_cont ht_mem with ⟨θ, _, hgθ⟩
    have hθ_top : m (cumulativeSublevel F ψ θ) ≠ ⊤ :=
      ((m.mono (cumulativeSublevel_subset F ψ θ)).trans_lt hmF).ne
    exact ⟨θ, (ENNReal.toReal_eq_toReal_iff' hθ_top ht_top).mp hgθ⟩

/-- **Continuous Cumulative Measure Subset Extraction**: if $(X, d)$ is a second-countable metric
space, $m$ is a metric outer measure vanishing on singletons, $F \subseteq X$ is compact with
$m(F) < \infty$, and $\psi : X \to \mathbb{R}$ is continuous on $F$ with countable fibers on $F$,
then for every $t \le m(F)$ there exists a compact perfect subset $E \subseteq F$ with $m(E) = t$.
-/
theorem exists_isCompact_perfect_subset_measure_eq [SecondCountableTopology X]
    (m : OuterMeasure X) (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0)
    {F : Set X} (hF : IsCompact F) (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) {t : ℝ≥0∞} (ht : t ≤ m F) :
    ∃ E ⊆ F, IsCompact E ∧ Perfect E ∧ m E = t := by
  rcases exists_cumulativeSublevel_outerMeasure_eq m hm_metric hm_sing hF hmF hψ hfiber ht with
    ⟨θ, hθ⟩
  let Fθ := cumulativeSublevel F ψ θ
  have hFθ_compact : IsCompact Fθ := isCompact_cumulativeSublevel hF hψ θ
  refine ⟨condensationSet Fθ, (condensationSet_subset Fθ).trans (cumulativeSublevel_subset F ψ θ),
    isCompact_condensationSet hFθ_compact, perfect_condensationSet hFθ_compact.isClosed, ?_⟩
  rw [outerMeasure_condensationSet_eq m hm_sing Fθ, hθ]

/-- If $(X, d)$ is a second-countable metric space, $m$ is a metric outer measure vanishing on
singletons, $F \subseteq X$ is compact with $m(F) < \infty$, and $\psi : X \to \mathbb{R}$ is
continuous on $F$ with countable fibers on $F$, then for every $0 < t \le m(F)$ there exists a
nonempty compact perfect subset $E \subseteq F$ with $m(E) = t$. -/
theorem exists_isCompact_perfect_subset_measure_eq_of_pos [SecondCountableTopology X]
    (m : OuterMeasure X) (hm_metric : m.IsMetric) (hm_sing : ∀ x : X, m {x} = 0)
    {F : Set X} (hF : IsCompact F) (hmF : m F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) {t : ℝ≥0∞} (ht_pos : 0 < t) (ht : t ≤ m F) :
    ∃ E ⊆ F, E.Nonempty ∧ IsCompact E ∧ Perfect E ∧ m E = t := by
  rcases exists_isCompact_perfect_subset_measure_eq m hm_metric hm_sing hF hmF hψ hfiber ht with
    ⟨E, hEF, hE_comp, hE_perf, hmE⟩
  refine ⟨E, hEF, Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_, hE_comp, hE_perf, hmE⟩
  rw [hemp, measure_empty] at hmE
  exact ht_pos.ne hmE

/-- **Hausdorff-Measure Compact Perfect Subset Extraction**: for any real dimension $d > 0$ on a
second-countable Borel metric space $X$, if $F \subseteq X$ is compact with $\mu_H[d](F) < \infty$
and $\psi : X \to \mathbb{R}$ is continuous on $F$ with countable fibers on $F$, then for every
$t \le \mu_H[d](F)$ there exists a compact perfect subset $E \subseteq F$ with $\mu_H[d](E) = t$.
-/
theorem exists_isCompact_perfect_subset_hausdorffMeasure_eq [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} (hd : 0 < d) {F : Set X} (hF : IsCompact F)
    (hmF : μH[d] F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) {t : ℝ≥0∞} (ht : t ≤ μH[d] F) :
    ∃ E ⊆ F, IsCompact E ∧ Perfect E ∧ μH[d] E = t := by
  have hm_metric : ((μH[d] : Measure X).toOuterMeasure).IsMetric := by
    have heq : (μH[d] : Measure X).toOuterMeasure = OuterMeasure.mkMetric (fun r ↦ r ^ d) :=
      Measure.mkMetric_toOuterMeasure _
    rw [heq]
    exact OuterMeasure.mkMetric'_isMetric _
  have hm_sing : ∀ x : X, (μH[d] : Measure X).toOuterMeasure {x} = 0 := by
    have : NullSingletonClass (μH[d] : Measure X) := Measure.nullSingletonClass_hausdorff X hd
    intro x
    exact measure_singleton x
  exact exists_isCompact_perfect_subset_measure_eq (μH[d] : Measure X).toOuterMeasure hm_metric
    hm_sing hF hmF hψ hfiber ht

/-- For any real dimension $d > 0$ on a second-countable Borel metric space $X$, if $F \subseteq X$
is compact with $\mu_H[d](F) < \infty$ and $\psi : X \to \mathbb{R}$ is continuous on $F$ with
countable fibers on $F$, then for every $0 < t \le \mu_H[d](F)$ there exists a nonempty compact
perfect subset $E \subseteq F$ with $\mu_H[d](E) = t$. -/
theorem exists_isCompact_perfect_subset_hausdorffMeasure_eq_of_pos [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} (hd : 0 < d) {F : Set X} (hF : IsCompact F)
    (hmF : μH[d] F < ⊤) {ψ : X → ℝ} (hψ : ContinuousOn ψ F)
    (hfiber : ∀ y : ℝ, (F ∩ ψ ⁻¹' {y}).Countable) {t : ℝ≥0∞} (ht_pos : 0 < t)
    (ht : t ≤ μH[d] F) :
    ∃ E ⊆ F, E.Nonempty ∧ IsCompact E ∧ Perfect E ∧ μH[d] E = t := by
  rcases exists_isCompact_perfect_subset_hausdorffMeasure_eq hd hF hmF hψ hfiber ht with
    ⟨E, hEF, hE_comp, hE_perf, hmE⟩
  refine ⟨E, hEF, Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_, hE_comp, hE_perf, hmE⟩
  rw [hemp, measure_empty] at hmE
  exact ht_pos.ne hmE

/-- Concrete non-vacuity witness on $\mathbb{R}$: $[0, 1]$ contains a nonempty compact perfect
subset of $1$-dimensional Hausdorff measure $1/2$. -/
lemma exists_isCompact_perfect_subset_Icc_hausdorffMeasure_one :
    ∃ E ⊆ Set.Icc (0 : ℝ) 1, E.Nonempty ∧ IsCompact E ∧ Perfect E ∧ μH[1] E = 1 / 2 := by
  have hmF : (μH[1] : Measure ℝ) (Set.Icc 0 1) = 1 := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine exists_isCompact_perfect_subset_hausdorffMeasure_eq_of_pos zero_lt_one isCompact_Icc
    (by rw [hmF]; exact ENNReal.one_lt_top) continuousOn_id (fun y ↦ ?_) (by norm_num)
    (by rw [hmF]; norm_num)
  exact (Set.countable_singleton y).mono inter_subset_right

end MetricCumulativeMeasure

end CumulativeMeasureSubsetExtraction

end MeasureTheory
