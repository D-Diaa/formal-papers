module

public import PaperLib.Topology.BMetricSpace.InducedTopology
public import PaperLib.Topology.FixedPoint.Nadler

import Mathlib.Tactic

/-!
# Point-to-Set Distance, Hausdorff–Pompeiu $b$-Metrics, and Dyadic Cauchy Criteria

Building on `PaperLib.Topology.BMetricSpace.InducedTopology` and
`PaperLib.Topology.FixedPoint.Nadler`, this module develops the closed-bounded hyperspace
$\mathcal{B}(X)$ of a $b$-metric space together with the Miculescu–Mihail dyadic Cauchy criterion:

1. **Point-to-set distance and closure characterization**: `BMetric.ptSetDist`, relaxed $b$-triangle
   inequality, topological closure characterization
   `BMetric.IsBMetric.mem_closure_inducedTopology_iff_ptSetDist_eq_zero`, and metric bridges.
2. **Hausdorff–Pompeiu $b$-metric (`BMetric.hausdorffPompeiuDist`)**: proof that
   `(\mathcal{B}(X), h)` is a $b$-metric space with the same constant $s$
   (`BMetric.IsBMetric.isBMetric_hausdorffPompeiuDist`) and agreement with `Metric.hausdorffDist`
   on metric spaces.
3. **Dyadic chain inequality and unconditional geometric-ratio Cauchy criterion**:
   `BMetric.IsBMetric.dist_le_pow_mul_sum_range` ($k \le 2^n$) and
   `BMetric.IsBMetric.isCauchySeq_of_ratio_lt_one` for every $\gamma \in [0, 1)$.

## Main declarations

- `BMetric.ClosedBoundedSubsets.singleton`, `BMetric.isClosedBoundedSet_dist_iff`,
  `BMetric.isClosedBoundedMap_dist_iff`.
- `BMetric.ptSetDist`, `BMetric.IsBMetric.ptSetDist_le_mul_add`,
  `BMetric.IsBMetric.mem_closure_inducedTopology_iff_ptSetDist_eq_zero`,
  `BMetric.IsClosedBoundedSet.mem_iff_ptSetDist_eq_zero`.
- `BMetric.hausdorffPompeiuDist`, `BMetric.IsBMetric.isBMetric_hausdorffPompeiuDist`,
  `BMetric.hausdorffPompeiuDist_dist_eq`.
- `BMetric.IsBMetric.dist_le_pow_mul_sum_range`, `BMetric.IsBMetric.dist_succ_le_pow_mul`,
  `BMetric.IsBMetric.isCauchySeq_of_ratio_lt_one`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BMetric

/-! ### Bounded, Closed, and Closed-Bounded Subsets $\mathcal{B}(X)$ -/

section Subsets

variable {X : Type*}

/-- Every subset of a $d$-bounded set is $d$-bounded. -/
theorem IsBoundedSet.subset {d : X → X → ℝ} {A B : Set X} (hB : IsBoundedSet d B) (hAB : A ⊆ B) :
    IsBoundedSet d A := by
  rcases hB with ⟨M, hM0, hM⟩
  exact ⟨M, hM0, fun x hx y hy ↦ hM x (hAB hx) y (hAB hy)⟩

/-- Every singleton in a $b$-metric space is bounded. -/
theorem IsBMetric.isBoundedSet_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) :
    IsBoundedSet d ({x} : Set X) := by
  refine ⟨0, le_rfl, ?_⟩
  intro a ha b hb
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
  exact (hd.self x).le

/-- On a metric space, `BMetric.IsBoundedSet dist` agrees with `Bornology.IsBounded`. -/
theorem isBoundedSet_dist_iff [MetricSpace X] {A : Set X} :
    IsBoundedSet (dist : X → X → ℝ) A ↔ Bornology.IsBounded A := by
  rw [Metric.isBounded_iff, isBoundedSet_iff]
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, fun x hx y hy ↦ hM x hx y hy⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x hx y hy ↦ (hC hx hy).trans (le_max_left C 0)⟩

/-- Sequential characterization of `BMetric.IsClosedSet`. -/
theorem IsBMetric.isClosedSet_iff_seq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {A : Set X} :
    IsClosedSet d A ↔ ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → ConvergesTo d x l → l ∈ A :=
  hd.isClosed_inducedTopology_iff_seq

/-- Every singleton in a $b$-metric space is closed. -/
theorem IsBMetric.isClosedSet_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) :
    IsClosedSet d ({x} : Set X) := by
  rw [hd.isClosedSet_iff_seq]
  intro seq l hmem hconv
  have hconst : ConvergesTo d seq x := by
    have heq : seq = fun _ ↦ x := funext fun n ↦ mem_singleton_iff.mp (hmem n)
    rw [heq]
    exact hd.convergesTo_const x
  exact mem_singleton_iff.mpr (hd.convergesTo_unique hconv hconst)

/-- On a metric space, `BMetric.IsClosedSet dist` agrees with `IsClosed`. -/
theorem isClosedSet_dist_iff [MetricSpace X] {A : Set X} :
    IsClosedSet (dist : X → X → ℝ) A ↔ IsClosed A := by
  rw [isClosedSet_iff, inducedTopology_dist_eq]

/-- Every singleton $\{x\}$ in a $b$-metric space belongs to $\mathcal{B}(X)$. -/
theorem IsBMetric.isClosedBoundedSet_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (x : X) : IsClosedBoundedSet d ({x} : Set X) :=
  ⟨singleton_nonempty x, hd.isClosedSet_singleton x, hd.isBoundedSet_singleton x⟩

/-- On a metric space, `BMetric.IsClosedBoundedSet dist` agrees with `Metric.IsClosedBounded`. -/
theorem isClosedBoundedSet_dist_iff [MetricSpace X] {A : Set X} :
    IsClosedBoundedSet (dist : X → X → ℝ) A ↔ Metric.IsClosedBounded A := by
  rw [isClosedBoundedSet_iff, Metric.isClosedBounded_iff, isClosedSet_dist_iff,
    isBoundedSet_dist_iff]

/-- Positive witness on $\mathbb{R}$: the singleton $\{0\}$ belongs to $\mathcal{B}(\mathbb{R})$
with respect to $d(x, y) = (x - y)^2$. -/
theorem isClosedBoundedSet_singleton_sqDist : IsClosedBoundedSet sqDist ({0} : Set ℝ) :=
  isBMetric_two_sqDist.isClosedBoundedSet_singleton 0

/-- Negative witness on $\mathbb{R}$: the whole line $\mathbb{R}$ is not bounded with respect to
$d(x, y) = (x - y)^2$, so $\mathbb{R} \notin \mathcal{B}(\mathbb{R})$. -/
theorem not_isClosedBoundedSet_univ_sqDist : ¬ IsClosedBoundedSet sqDist (univ : Set ℝ) := by
  intro h
  rcases h.isBoundedSet with ⟨M, hM0, hM⟩
  have hle : sqDist (M + 2) 0 ≤ M := hM (M + 2) trivial 0 trivial
  simp only [sqDist_apply, sub_zero] at hle
  nlinarith

/-- Every singleton-valued map $x \mapsto \{f(x)\}$ on a $b$-metric space maps into
$\mathcal{B}(X)$. -/
theorem IsBMetric.isClosedBoundedMap_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (f : X → X) : IsClosedBoundedMap d (fun x ↦ ({f x} : Set X)) :=
  fun x ↦ hd.isClosedBoundedSet_singleton (f x)

/-- On a metric space, `BMetric.IsClosedBoundedMap dist` agrees with
`Metric.IsClosedBoundedValued`. -/
theorem isClosedBoundedMap_dist_iff [MetricSpace X] {T : X → Set X} :
    IsClosedBoundedMap (dist : X → X → ℝ) T ↔ Metric.IsClosedBoundedValued T := by
  simp only [isClosedBoundedMap_iff, Metric.isClosedBoundedValued_iff, isClosedBoundedSet_dist_iff]

namespace ClosedBoundedSubsets

/-- The singleton $\{x\}$ as an element of `ClosedBoundedSubsets d` in a $b$-metric space. -/
def singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) : ClosedBoundedSubsets d :=
  ⟨{x}, hd.isClosedBoundedSet_singleton x⟩

/-- Definitional unfolding of `ClosedBoundedSubsets.singleton`. -/
lemma singleton_def {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) :
    singleton hd x = ⟨{x}, hd.isClosedBoundedSet_singleton x⟩ := rfl

/-- Carrier set of `ClosedBoundedSubsets.singleton`. -/
@[simp, grind =]
lemma coe_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) :
    ((singleton hd x : ClosedBoundedSubsets d) : Set X) = {x} := rfl

end ClosedBoundedSubsets

end Subsets

/-! ### Point-to-Set Distance $d(x, A)$ and Semi-Metrizability Closure Characterization -/

section PtSetDist

variable {X : Type*}

/-- Point-to-set distance $d(x, A) = \inf_{a \in A} d(x, a)$ in $(X, d)$. -/
noncomputable def ptSetDist (d : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  sInf ((fun a ↦ d x a) '' A)

/-- Definitional unfolding of `BMetric.ptSetDist`. -/
lemma ptSetDist_def (d : X → X → ℝ) (x : X) (A : Set X) :
    ptSetDist d x A = sInf ((fun a ↦ d x a) '' A) := rfl

/-- The distance image $\{d(x, a) \mid a \in A\}$ is bounded below by $0$ in any $b$-metric
space. -/
theorem IsBMetric.bddBelow_image_dist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X)
    (A : Set X) : BddBelow ((fun a ↦ d x a) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  exact hd.nonneg x a

/-- Point-to-set distance $d(x, A)$ is nonnegative for every nonempty $A \subseteq X$ in a
$b$-metric space. -/
theorem IsBMetric.ptSetDist_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X)
    {A : Set X} (hA : A.Nonempty) : 0 ≤ ptSetDist d x A := by
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨a, _, rfl⟩
  exact hd.nonneg x a

/-- For every $a \in A$, $d(x, A) \le d(x, a)$. -/
theorem IsBMetric.ptSetDist_le_of_mem {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X)
    {A : Set X} {a : X} (ha : a ∈ A) : ptSetDist d x A ≤ d x a :=
  csInf_le (hd.bddBelow_image_dist x A) ⟨a, ha, rfl⟩

/-- Greatest-lower-bound characterization of $d(x, A)$ for nonempty $A \subseteq X$. -/
theorem IsBMetric.le_ptSetDist_iff {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {x : X}
    {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ ptSetDist d x A ↔ ∀ a ∈ A, r ≤ d x a := by
  rw [ptSetDist_def, le_csInf_iff (hd.bddBelow_image_dist x A) (hA.image _)]
  simp

/-- $\varepsilon$-approximation for point-to-set distance: if $A$ is nonempty and $d(x, A) < r$,
then there exists $a \in A$ such that $d(x, a) < r$. -/
theorem IsBMetric.exists_dist_lt_of_ptSetDist_lt {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} (hr : ptSetDist d x A < r) :
    ∃ a ∈ A, d x a < r := by
  rw [ptSetDist_def, csInf_lt_iff (hd.bddBelow_image_dist x A) (hA.image _)] at hr
  rcases hr with ⟨_, ⟨a, ha, rfl⟩, hlt⟩
  exact ⟨a, ha, hlt⟩

/-- Distance to a singleton equals pairwise distance: $d(x, \{y\}) = d(x, y)$. -/
@[simp]
theorem ptSetDist_singleton (d : X → X → ℝ) (x y : X) :
    ptSetDist d x ({y} : Set X) = d x y := by
  simp [ptSetDist_def]

/-- Relaxed $b$-triangle inequality for point-to-set distance: for every nonempty $A \subseteq X$
and $x, y \in X$, $d(x, A) \le s (d(x, y) + d(y, A))$. -/
theorem IsBMetric.ptSetDist_le_mul_add {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X)
    {A : Set X} (hA : A.Nonempty) :
    ptSetDist d x A ≤ s * (d x y + ptSetDist d y A) := by
  have hle : ptSetDist d x A / s - d x y ≤ ptSetDist d y A := by
    rw [hd.le_ptSetDist_iff hA]
    intro a ha
    have hxa : ptSetDist d x A ≤ s * (d x y + d y a) :=
      (hd.ptSetDist_le_of_mem x ha).trans (hd.triangle x a y)
    have hdiv : ptSetDist d x A / s ≤ d x y + d y a := (div_le_iff₀ hd.pos).mpr (by linarith)
    linarith
  have hmul : (ptSetDist d x A / s - d x y) * s ≤ ptSetDist d y A * s :=
    mul_le_mul_of_nonneg_right hle hd.s_nonneg
  have hsne : s ≠ 0 := hd.pos.ne'
  have hrew : (ptSetDist d x A / s - d x y) * s = ptSetDist d x A - s * d x y := by
    field_simp [hsne]
  linarith

/-- Semi-metrizability closure characterization: for any nonempty subset $A \subseteq X$ of a
$b$-metric space, $x$ belongs to the closure of $A$ in `inducedTopology d` if and only if
$d(x, A) = 0$. -/
theorem IsBMetric.mem_closure_inducedTopology_iff_ptSetDist_eq_zero {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {A : Set X} (hA : A.Nonempty) {x : X} :
    x ∈ @closure X (inducedTopology d) A ↔ ptSetDist d x A = 0 := by
  rw [@mem_closure_iff_nhds X (inducedTopology d) x A]
  constructor
  · intro hcl
    refine le_antisymm ?_ (hd.ptSetDist_nonneg x hA)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases hcl (bBall d x ε) (hd.bBall_mem_nhds_inducedTopology x hε) with ⟨a, haball, haA⟩
    have hlt : d x a < ε := haball
    linarith [hd.ptSetDist_le_of_mem x haA]
  · intro hzero U hU
    rcases (@mem_nhds_iff X (inducedTopology d) x U).mp hU with ⟨V, hVU, hVopen, hxV⟩
    rcases hVopen x hxV with ⟨r, hr, hball⟩
    have hlt : ptSetDist d x A < r := by linarith
    rcases hd.exists_dist_lt_of_ptSetDist_lt hA hlt with ⟨a, haA, hxa⟩
    exact ⟨a, hVU (hball hxa), haA⟩

/-- Zero-distance membership criterion for nonempty closed subsets of a $b$-metric space:
$x \in A \iff d(x, A) = 0$. -/
theorem IsBMetric.mem_iff_ptSetDist_eq_zero {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A : Set X} (hA : A.Nonempty) (hclosed : IsClosedSet d A) {x : X} :
    x ∈ A ↔ ptSetDist d x A = 0 := by
  rw [← hd.mem_closure_inducedTopology_iff_ptSetDist_eq_zero hA,
    @IsClosed.closure_eq X (inducedTopology d) A hclosed]

/-- For $A \in \mathcal{B}(X)$ in a $b$-metric space, $x \in A \iff d(x, A) = 0$. -/
theorem IsClosedBoundedSet.mem_iff_ptSetDist_eq_zero {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A : Set X} (hA : IsClosedBoundedSet d A) {x : X} :
    x ∈ A ↔ ptSetDist d x A = 0 :=
  hd.mem_iff_ptSetDist_eq_zero hA.nonempty hA.isClosedSet

/-- On a metric space, `BMetric.ptSetDist dist x A` coincides with `Metric.infDist x A` for every
nonempty subset $A \subseteq X$. -/
theorem ptSetDist_dist_eq_infDist [MetricSpace X] (x : X) {A : Set X} (hA : A.Nonempty) :
    ptSetDist (dist : X → X → ℝ) x A = Metric.infDist x A :=
  (Metric.infDist_eq_sInf_image hA).symm

end PtSetDist

/-! ### Hausdorff–Pompeiu Distance $h(A, B)$ on $\mathcal{B}(X)$ -/

section HausdorffPompeiu

variable {X : Type*}

/-- The Hausdorff–Pompeiu distance
$h(A, B) = \max\bigl\{\sup_{a \in A} d(a, B),\; \sup_{b \in B} d(b, A)\bigr\}$ in $(X, d)$. -/
noncomputable def hausdorffPompeiuDist (d : X → X → ℝ) (A B : Set X) : ℝ :=
  max (sSup ((fun a ↦ ptSetDist d a B) '' A)) (sSup ((fun b ↦ ptSetDist d b A) '' B))

/-- Definitional unfolding of `BMetric.hausdorffPompeiuDist`. -/
lemma hausdorffPompeiuDist_def (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuDist d A B =
      max (sSup ((fun a ↦ ptSetDist d a B) '' A)) (sSup ((fun b ↦ ptSetDist d b A) '' B)) := rfl

/-- Symmetry of the Hausdorff–Pompeiu distance. -/
theorem hausdorffPompeiuDist_symm (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuDist d A B = hausdorffPompeiuDist d B A :=
  max_comm _ _

/-- If $A$ is $d$-bounded and $B$ is nonempty in a $b$-metric space, then $\{d(a, B) \mid a \in A\}$
is bounded above in $\mathbb{R}$. -/
theorem IsBMetric.bddAbove_image_ptSetDist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B : Set X} (hA : IsBoundedSet d A) (hB : B.Nonempty) :
    BddAbove ((fun a ↦ ptSetDist d a B) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · rcases hB with ⟨b₀, hb₀⟩
    rcases hA with ⟨M, _, hM⟩
    refine ⟨s * (M + d a₀ b₀), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    calc
      ptSetDist d a B ≤ d a b₀ := hd.ptSetDist_le_of_mem a hb₀
      _ ≤ s * (d a a₀ + d a₀ b₀) := hd.triangle a b₀ a₀
      _ ≤ s * (M + d a₀ b₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hM a ha a₀ ha₀]) hd.s_nonneg

/-- Point-to-set Hausdorff bound: if $A$ is $d$-bounded, $B$ is nonempty, and $a \in A$, then
$d(a, B) \le h(A, B)$. -/
theorem IsBMetric.ptSetDist_le_hausdorffPompeiuDist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B : Set X} (hA : IsBoundedSet d A) (hB : B.Nonempty) {a : X} (ha : a ∈ A) :
    ptSetDist d a B ≤ hausdorffPompeiuDist d A B :=
  (le_csSup (hd.bddAbove_image_ptSetDist hA hB) ⟨a, ha, rfl⟩).trans (le_max_left _ _)

/-- Symmetric point-to-set Hausdorff bound: if $A$ is nonempty, $B$ is $d$-bounded, and $b \in B$,
then $d(b, A) \le h(A, B)$. -/
theorem IsBMetric.ptSetDist_le_hausdorffPompeiuDist_right {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {A B : Set X} (hA : A.Nonempty) (hB : IsBoundedSet d B) {b : X}
    (hb : b ∈ B) : ptSetDist d b A ≤ hausdorffPompeiuDist d A B := by
  rw [hausdorffPompeiuDist_symm]
  exact hd.ptSetDist_le_hausdorffPompeiuDist hB hA hb

/-- Upper-bound characterization of $h(A, B)$ for nonempty $d$-bounded subsets
$A, B \subseteq X$. -/
theorem IsBMetric.hausdorffPompeiuDist_le_iff {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet d A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet d B) {r : ℝ} :
    hausdorffPompeiuDist d A B ≤ r ↔
      (∀ a ∈ A, ptSetDist d a B ≤ r) ∧ ∀ b ∈ B, ptSetDist d b A ≤ r := by
  rw [hausdorffPompeiuDist_def, max_le_iff,
    csSup_le_iff (hd.bddAbove_image_ptSetDist hAbdd hBne) (hAne.image _),
    csSup_le_iff (hd.bddAbove_image_ptSetDist hBbdd hAne) (hBne.image _)]
  simp

/-- Nonnegativity of $h(A, B)$ on nonempty $d$-bounded subsets. -/
theorem IsBMetric.hausdorffPompeiuDist_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet d A) (hBne : B.Nonempty) :
    0 ≤ hausdorffPompeiuDist d A B := by
  rcases hAne with ⟨a, ha⟩
  exact (hd.ptSetDist_nonneg a hBne).trans (hd.ptSetDist_le_hausdorffPompeiuDist hAbdd hBne ha)

/-- Self-distance vanishes for nonempty $d$-bounded subsets: $h(A, A) = 0$. -/
theorem IsBMetric.hausdorffPompeiuDist_self {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet d A) :
    hausdorffPompeiuDist d A A = 0 := by
  refine le_antisymm ?_ (hd.hausdorffPompeiuDist_nonneg hAne hAbdd hAne)
  rw [hd.hausdorffPompeiuDist_le_iff hAne hAbdd hAne hAbdd]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;>
    exact (hd.ptSetDist_le_of_mem a ha).trans_eq (hd.self a)

/-- Relaxed $b$-triangle inequality for the Hausdorff–Pompeiu distance on nonempty $d$-bounded
subsets: $h(A, B) \le s (h(A, C) + h(C, B))$. -/
theorem IsBMetric.hausdorffPompeiuDist_triangle {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B C : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet d A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet d B)
    (hCne : C.Nonempty) (hCbdd : IsBoundedSet d C) :
    hausdorffPompeiuDist d A B ≤
      s * (hausdorffPompeiuDist d A C + hausdorffPompeiuDist d C B) := by
  rw [hd.hausdorffPompeiuDist_le_iff hAne hAbdd hBne hBbdd]
  have dir : ∀ {U V W : Set X}, IsBoundedSet d U → V.Nonempty →
      W.Nonempty → IsBoundedSet d W → ∀ u ∈ U,
      ptSetDist d u V ≤ s * (hausdorffPompeiuDist d U W + hausdorffPompeiuDist d W V) := by
    intro U V W hUbdd hVne hWne hWbdd u hu
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / s := div_pos hε hd.pos
    have hlt : ptSetDist d u W < hausdorffPompeiuDist d U W + ε / s :=
      lt_of_le_of_lt (hd.ptSetDist_le_hausdorffPompeiuDist hUbdd hWne hu) (by linarith)
    rcases hd.exists_dist_lt_of_ptSetDist_lt hWne hlt with ⟨w, hwW, huw⟩
    have hwV : ptSetDist d w V ≤ hausdorffPompeiuDist d W V :=
      hd.ptSetDist_le_hausdorffPompeiuDist hWbdd hVne hwW
    have htri : ptSetDist d u V ≤ s * (d u w + ptSetDist d w V) :=
      hd.ptSetDist_le_mul_add u w hVne
    have hmul : s * (d u w + ptSetDist d w V) ≤
        s * (hausdorffPompeiuDist d U W + ε / s + hausdorffPompeiuDist d W V) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.s_nonneg
    have hsne : s ≠ 0 := hd.pos.ne'
    have heq : s * (hausdorffPompeiuDist d U W + ε / s + hausdorffPompeiuDist d W V) =
        s * (hausdorffPompeiuDist d U W + hausdorffPompeiuDist d W V) + ε := by
      field_simp [hsne]
      ring
    linarith
  refine ⟨dir hAbdd hBne hCne hCbdd, fun b hb ↦ ?_⟩
  rw [hausdorffPompeiuDist_symm d A C, hausdorffPompeiuDist_symm d C B, add_comm]
  exact dir hBbdd hAne hCne hCbdd b hb

/-- On $\mathcal{B}(X)$, $h(A, B) = 0$ if and only if $A = B$. -/
theorem IsBMetric.hausdorffPompeiuDist_eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A B : Set X} (hA : IsClosedBoundedSet d A) (hB : IsClosedBoundedSet d B) :
    hausdorffPompeiuDist d A B = 0 ↔ A = B := by
  constructor
  · intro h0
    have hle : hausdorffPompeiuDist d A B ≤ 0 := h0.le
    rw [hd.hausdorffPompeiuDist_le_iff hA.nonempty hA.isBoundedSet hB.nonempty hB.isBoundedSet]
      at hle
    refine Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · rw [hB.mem_iff_ptSetDist_eq_zero hd]
      exact le_antisymm (hle.1 a ha) (hd.ptSetDist_nonneg a hB.nonempty)
    · rw [hA.mem_iff_ptSetDist_eq_zero hd]
      exact le_antisymm (hle.2 b hb) (hd.ptSetDist_nonneg b hA.nonempty)
  · rintro rfl
    exact hd.hausdorffPompeiuDist_self hA.nonempty hA.isBoundedSet

/-- The hyperspace $(\mathcal{B}(X), h)$ of nonempty closed bounded subsets of a $b$-metric space
is itself a $b$-metric space with the same constant $s$. -/
theorem IsBMetric.isBMetric_hausdorffPompeiuDist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    IsBMetric s (fun A B : ClosedBoundedSubsets d ↦ hausdorffPompeiuDist d A B) := by
  refine ⟨hd.one_le, fun A B ↦ hd.hausdorffPompeiuDist_nonneg A.nonempty A.isBoundedSet B.nonempty,
    fun A B ↦ ?_, fun A B ↦ hausdorffPompeiuDist_symm d A B, fun A B C ↦
      hd.hausdorffPompeiuDist_triangle A.nonempty A.isBoundedSet B.nonempty B.isBoundedSet
        C.nonempty C.isBoundedSet⟩
  rw [hd.hausdorffPompeiuDist_eq_zero_iff A.isClosedBoundedSet B.isClosedBoundedSet,
    SetLike.coe_set_eq]

/-- Hausdorff–Pompeiu distance between singletons equals the underlying distance:
$h(\{x\}, \{y\}) = d(x, y)$. -/
theorem IsBMetric.hausdorffPompeiuDist_singleton {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (x y : X) :
    hausdorffPompeiuDist d ({x} : Set X) ({y} : Set X) = d x y := by
  simp [hausdorffPompeiuDist_def, hd.symm y x]

/-- On a metric space, `BMetric.hausdorffPompeiuDist dist A B` agrees with
`Metric.hausdorffDist A B` for all closed-bounded sets $A, B \in CB(X)$. -/
theorem hausdorffPompeiuDist_dist_eq [MetricSpace X] {A B : Set X}
    (hA : Metric.IsClosedBounded A) (hB : Metric.IsClosedBounded B) :
    hausdorffPompeiuDist (dist : X → X → ℝ) A B = Metric.hausdorffDist A B := by
  let A' : Metric.ClosedBoundeds X := ⟨A, hA⟩
  let B' : Metric.ClosedBoundeds X := ⟨B, hB⟩
  have hminimax := Metric.ClosedBoundeds.dist_eq_max_sSup_infDist A' B'
  rw [Metric.ClosedBoundeds.dist_eq] at hminimax
  symm
  refine hminimax.trans ?_
  rw [hausdorffPompeiuDist_def]
  have h1 : ((fun x ↦ Metric.infDist x B) '' A) = ((fun x ↦ ptSetDist dist x B) '' A) :=
    image_congr fun x _ ↦ (ptSetDist_dist_eq_infDist x hB.nonempty).symm
  have h2 : ((fun y ↦ Metric.infDist y A) '' B) = ((fun y ↦ ptSetDist dist y A) '' B) :=
    image_congr fun y _ ↦ (ptSetDist_dist_eq_infDist y hA.nonempty).symm
  simp only [A', B', Metric.ClosedBoundeds.coe_mk, h1, h2]

end HausdorffPompeiu


/-! ### Dyadic Chain Inequality and Unconditional Ratio Cauchy Criterion -/

section DyadicCauchy

variable {X : Type*}

/-- Dyadic chain inequality: in any $b$-metric space with constant $s$, for all $n \in \mathbb{N}$,
every $k \le 2^n$, and every sequence $(x_i)_{i \in \mathbb{N}}$,
$d(x_0, x_k) \le s^n \sum_{i=0}^{k-1} d(x_i, x_{i+1})$. -/
theorem IsBMetric.dist_le_pow_mul_sum_range {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    ∀ (n : ℕ) {k : ℕ}, k ≤ 2 ^ n → ∀ x : ℕ → X,
      d (x 0) (x k) ≤ s ^ n * ∑ i ∈ Finset.range k, d (x i) (x (i + 1))
  | 0, k, hk, x => by
      interval_cases k
      · simp [hd.self (x 0)]
      · simp
  | n + 1, k, hk, x => by
      by_cases hle : k ≤ 2 ^ n
      · have ih := hd.dist_le_pow_mul_sum_range n hle x
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, d (x i) (x (i + 1)) :=
          Finset.sum_nonneg fun i _ ↦ hd.nonneg (x i) (x (i + 1))
        have hpow : s ^ n ≤ s ^ (n + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hd.s_nonneg n) hd.one_le
        exact ih.trans (mul_le_mul_of_nonneg_right hpow hsum_nn)
      · push Not at hle
        let r : ℕ := k - 2 ^ n
        have hk_eq : k = 2 ^ n + r := (Nat.add_sub_of_le hle.le).symm
        have hr_le : r ≤ 2 ^ n := by
          have htwo : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        rw [hk_eq, Finset.sum_range_add]
        have ih1 := hd.dist_le_pow_mul_sum_range n le_rfl x
        have ih2 := hd.dist_le_pow_mul_sum_range n hr_le (fun j ↦ x (2 ^ n + j))
        simp only [Nat.add_zero] at ih2
        have ih2' : d (x (2 ^ n)) (x (2 ^ n + r)) ≤
            s ^ n * ∑ j ∈ Finset.range r, d (x (2 ^ n + j)) (x (2 ^ n + j + 1)) := by
          simpa [Nat.add_assoc] using ih2
        calc
          d (x 0) (x (2 ^ n + r))
            ≤ s * (d (x 0) (x (2 ^ n)) + d (x (2 ^ n)) (x (2 ^ n + r))) :=
              hd.triangle (x 0) (x (2 ^ n + r)) (x (2 ^ n))
          _ ≤ s * (s ^ n * (∑ i ∈ Finset.range (2 ^ n), d (x i) (x (i + 1))) +
                s ^ n * ∑ j ∈ Finset.range r, d (x (2 ^ n + j)) (x (2 ^ n + j + 1))) :=
              mul_le_mul_of_nonneg_left (add_le_add ih1 ih2') hd.s_nonneg
          _ = s ^ (n + 1) * ((∑ i ∈ Finset.range (2 ^ n), d (x i) (x (i + 1))) +
                ∑ j ∈ Finset.range r, d (x (2 ^ n + j)) (x (2 ^ n + j + 1))) := by
              ring

/-- Geometric adjacent-step bound by induction: if $0 \le \gamma$ and
$d(x_{n+2}, x_{n+1}) \le \gamma d(x_{n+1}, x_n)$ for all $n \in \mathbb{N}$ in a $b$-metric space,
then $d(x_n, x_{n+1}) \le \gamma^n d(x_0, x_1)$ for all $n \in \mathbb{N}$. -/
theorem IsBMetric.dist_succ_le_pow_mul {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {x : ℕ → X}
    (hratio : ∀ n : ℕ, d (x (n + 2)) (x (n + 1)) ≤ γ * d (x (n + 1)) (x n)) :
    ∀ n : ℕ, d (x n) (x (n + 1)) ≤ γ ^ n * d (x 0) (x 1)
  | 0 => by simp
  | n + 1 => by
      have ih := hd.dist_succ_le_pow_mul hγ0 hratio n
      have hstep := hratio n
      rw [hd.symm (x (n + 2)) (x (n + 1)), hd.symm (x (n + 1)) (x n)] at hstep
      calc
        d (x (n + 1)) (x (n + 2)) ≤ γ * d (x n) (x (n + 1)) := hstep
        _ ≤ γ * (γ ^ n * d (x 0) (x 1)) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (n + 1) * d (x 0) (x 1) := by ring

private lemma geom_sum_le_inv_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, γ ^ i) ≤ 1 / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [le_div_iff₀ hpos]
  have hid : (∑ i ∈ Finset.range r, γ ^ i) * (1 - γ) = 1 - γ ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
  rw [hid]
  linarith [pow_nonneg hγ0 r]

private lemma dist_block_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, d (x (n + 2)) (x (n + 1)) ≤ γ * d (x (n + 1)) (x n))
    (q : ℕ) (j : ℕ) {r : ℕ} (hr : r ≤ 2 ^ q) :
    d (x j) (x (j + r)) ≤ (s ^ q * d (x 0) (x 1) / (1 - γ)) * γ ^ j := by
  have hchain := hd.dist_le_pow_mul_sum_range q hr (fun i ↦ x (j + i))
  simp only [Nat.add_zero] at hchain
  have hchain' : d (x j) (x (j + r)) ≤
      s ^ q * ∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1)) := by
    simpa [Nat.add_assoc] using hchain
  have hstep_sum : (∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1))) ≤
      (d (x 0) (x 1) / (1 - γ)) * γ ^ j := by
    calc
      (∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1)))
        ≤ ∑ i ∈ Finset.range r, γ ^ (j + i) * d (x 0) (x 1) :=
          Finset.sum_le_sum fun i _ ↦ hd.dist_succ_le_pow_mul hγ0 hratio (j + i)
      _ = (d (x 0) (x 1) * γ ^ j) * ∑ i ∈ Finset.range r, γ ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add]
          ring
      _ ≤ (d (x 0) (x 1) * γ ^ j) * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hγ0 hγ1 r)
            (mul_nonneg (hd.nonneg _ _) (pow_nonneg hγ0 j))
      _ = (d (x 0) (x 1) / (1 - γ)) * γ ^ j := by ring
  calc
    d (x j) (x (j + r))
      ≤ s ^ q * ((d (x 0) (x 1) / (1 - γ)) * γ ^ j) :=
        hchain'.trans (mul_le_mul_of_nonneg_left hstep_sum (pow_nonneg hd.s_nonneg q))
    _ = (s ^ q * d (x 0) (x 1) / (1 - γ)) * γ ^ j := by ring

private lemma dist_multiblock_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, d (x (n + 2)) (x (n + 1)) ≤ γ * d (x (n + 1)) (x n))
    {q : ℕ} (hq : s * γ ^ (2 ^ q) ≤ 1 / 2) :
    ∀ (u m : ℕ) {r : ℕ}, r ≤ 2 ^ q →
      d (x m) (x (m + u * 2 ^ q + r)) ≤
        2 * s * (s ^ q * d (x 0) (x 1) / (1 - γ)) * γ ^ m
  | 0, m, r, hr => by
      let C := s ^ q * d (x 0) (x 1) / (1 - γ)
      have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) (hd.nonneg _ _))
        (sub_pos.mpr hγ1).le
      have h1 := dist_block_le hd hγ0 hγ1 hratio q m hr
      simp only [Nat.zero_mul, Nat.add_zero]
      have h2s : 1 ≤ 2 * s := by linarith [hd.one_le]
      calc
        d (x m) (x (m + r)) ≤ C * γ ^ m := h1
        _ = 1 * (C * γ ^ m) := (one_mul _).symm
        _ ≤ (2 * s) * (C * γ ^ m) :=
          mul_le_mul_of_nonneg_right h2s (mul_nonneg hC (pow_nonneg hγ0 m))
        _ = 2 * s * C * γ ^ m := by ring
  | u + 1, m, r, hr => by
      let B := 2 ^ q
      let C := s ^ q * d (x 0) (x 1) / (1 - γ)
      have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) (hd.nonneg _ _))
        (sub_pos.mpr hγ1).le
      have idx_eq : m + (u + 1) * B + r = (m + B) + u * B + r := by ring
      rw [show 2 ^ q = B from rfl, idx_eq]
      have hfirst : d (x m) (x (m + B)) ≤ C * γ ^ m :=
        dist_block_le hd hγ0 hγ1 hratio q m le_rfl
      have ih : d (x (m + B)) (x ((m + B) + u * B + r)) ≤ 2 * s * C * γ ^ (m + B) :=
        dist_multiblock_le hd hγ0 hγ1 hratio hq u (m + B) hr
      have htail : 2 * s * C * γ ^ (m + B) ≤ C * γ ^ m := by
        calc
          2 * s * C * γ ^ (m + B) = (2 * C * γ ^ m) * (s * γ ^ B) := by
            rw [pow_add]
            ring
          _ ≤ (2 * C * γ ^ m) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          _ = C * γ ^ m := by ring
      calc
        d (x m) (x ((m + B) + u * B + r))
          ≤ s * (d (x m) (x (m + B)) + d (x (m + B)) (x ((m + B) + u * B + r))) :=
            hd.triangle (x m) (x ((m + B) + u * B + r)) (x (m + B))
        _ ≤ s * (C * γ ^ m + C * γ ^ m) :=
            mul_le_mul_of_nonneg_left (add_le_add hfirst (ih.trans htail)) hd.s_nonneg
        _ = 2 * s * C * γ ^ m := by ring

/-- Unconditional geometric-ratio Cauchy criterion in $b$-metric spaces: for *every* contraction
ratio $\gamma \in [0, 1)$ (even when $s \gamma \ge 1$), any sequence $(x_n)_{n \in \mathbb{N}}$
satisfying $d(x_{n+2}, x_{n+1}) \le \gamma d(x_{n+1}, x_n)$ for all $n \in \mathbb{N}$ is Cauchy. -/
theorem IsBMetric.isCauchySeq_of_ratio_lt_one {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, d (x (n + 2)) (x (n + 1)) ≤ γ * d (x (n + 1)) (x n)) :
    IsCauchySeq d x := by
  rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd.pos) hγ1 with ⟨q, hq⟩
  have hpow_le : γ ^ (2 ^ q) ≤ γ ^ q :=
    pow_le_pow_of_le_one hγ0 hγ1.le (Nat.lt_two_pow_self (n := q)).le
  have hsq : s * γ ^ (2 ^ q) ≤ 1 / 2 := by
    have hlt : γ ^ (2 ^ q) < (1 / 2) / s := lt_of_le_of_lt hpow_le hq
    have hmul := (lt_div_iff₀ hd.pos).mp hlt
    linarith
  let C := s ^ q * d (x 0) (x 1) / (1 - γ)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) (hd.nonneg _ _))
    (sub_pos.mpr hγ1).le
  have hpair : ∀ {m n : ℕ}, m ≤ n → d (x m) (x n) ≤ 2 * s * C * γ ^ m := by
    intro m n hmn
    let k := n - m
    have hB_pos : 0 < 2 ^ q := Nat.pos_of_ne_zero (by positivity)
    let u := k / 2 ^ q
    let r := k % 2 ^ q
    have hr_le : r ≤ 2 ^ q := (Nat.mod_lt k hB_pos).le
    have hn_eq : n = m + u * 2 ^ q + r := by
      have hk : u * 2 ^ q + r = k := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k (2 ^ q)
      omega
    rw [hn_eq]
    exact dist_multiblock_le hd hγ0 hγ1 hratio hsq u m hr_le
  intro ε hε
  let K := 2 * s * C + 1
  have hK_pos : 0 < K := by
    have hsc : 0 ≤ 2 * s * C := mul_nonneg (mul_nonneg (by norm_num) hd.s_nonneg) hC
    linarith
  rcases exists_pow_lt_of_lt_one (div_pos hε hK_pos) hγ1 with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail_bound : ∀ {a b : ℕ}, N ≤ a → a ≤ b → d (x a) (x b) < ε := by
    intro a b ha hab
    have h1 := hpair hab
    have hpow : γ ^ a ≤ γ ^ N := pow_le_pow_of_le_one hγ0 hγ1.le ha
    have h2 : 2 * s * C * γ ^ a ≤ K * γ ^ N := by
      calc
        2 * s * C * γ ^ a ≤ K * γ ^ a :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 a)
        _ ≤ K * γ ^ N := mul_le_mul_of_nonneg_left hpow hK_pos.le
    have h3 : K * γ ^ N < ε := by
      have hmul := (lt_div_iff₀ hK_pos).mp hN
      linarith
    linarith
  rcases le_total m n with hmn | hnm
  · exact htail_bound hm hmn
  · rw [hd.symm (x m) (x n)]
    exact htail_bound hn hnm

end DyadicCauchy

end BMetric
