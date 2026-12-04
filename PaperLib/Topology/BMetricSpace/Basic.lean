module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Bakhtin–Czerwik $b$-Metric Spaces, Sequential Convergence, and Completeness

This module develops the foundational theory of Bakhtin–Czerwik $b$-metric spaces $(X, d)$ with
relaxed triangle constant $s \ge 1$, sequential convergence, Cauchy sequences, completeness, open
$b$-balls, the ball-generated topology, and the closed-bounded hyperspace carrier $\mathcal{B}(X)$:

1. **$b$-Metrics and metric comparison**: `BMetric.IsBMetric`, monotonicity in $s$, equivalence at
   $s = 1$ with ordinary metrics, and the squared Euclidean distance `BMetric.sqDist` on `ℝ`
   ($s = 2$, failing $s = 1$).
2. **Sequential convergence, Cauchy sequences, and completeness**: `BMetric.ConvergesTo`,
   `BMetric.IsCauchySeq`, `BMetric.IsComplete`, uniqueness of limits, Cauchyness of convergent
   sequences, metric-space equivalences, completeness of `(ℝ, sqDist)`, and an incomplete witness
   on `(0, ∞)`.
3. **Open $b$-balls, induced topology, and closed-bounded carrier**: `BMetric.bBall`,
   `BMetric.inducedTopology`, `BMetric.IsBoundedSet`, `BMetric.IsClosedSet`,
   `BMetric.IsClosedBoundedSet`, `BMetric.IsClosedBoundedMap`, and `BMetric.ClosedBoundedSubsets`.

## Main declarations

- `BMetric.IsBMetric`, `BMetric.isBMetric_dist`, `BMetric.isBMetric_one_iff`, `BMetric.sqDist`,
  `BMetric.isBMetric_two_sqDist`, `BMetric.not_isBMetric_one_sqDist`.
- `BMetric.ConvergesTo`, `BMetric.IsCauchySeq`, `BMetric.IsComplete`,
  `BMetric.IsBMetric.convergesTo_unique`, `BMetric.IsBMetric.isCauchySeq_of_convergesTo`,
  `BMetric.isComplete_sqDist`, `BMetric.not_isComplete_posReal`.
- `BMetric.bBall`, `BMetric.inducedTopology`, `BMetric.IsBoundedSet`, `BMetric.IsClosedSet`,
  `BMetric.IsClosedBoundedSet`, `BMetric.IsClosedBoundedMap`, `BMetric.ClosedBoundedSubsets`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BMetric

/-! ### $b$-Metrics and Metric Comparison -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *$b$-metric* with constant $s$ if $s \ge 1$,
$d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d$ is symmetric, and
$d(x, y) \le s (d(x, z) + d(z, y))$ for all $x, y, z \in X$. -/
def IsBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ s * (d x z + d z y)

/-- Definitional unfolding of `BMetric.IsBMetric`. -/
lemma isBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsBMetric s d =
      (1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ s * (d x z + d z y)) := rfl

/-- Unfolding characterization of `BMetric.IsBMetric`. -/
@[grind =]
lemma isBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ s * (d x z + d z y) := Iff.rfl

/-- The constant $s$ of a $b$-metric satisfies $1 \le s$. -/
lemma IsBMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 1 ≤ s := hd.1

/-- The constant $s$ of a $b$-metric is strictly positive. -/
lemma IsBMetric.pos {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 0 < s :=
  zero_lt_one.trans_le hd.one_le

/-- The constant $s$ of a $b$-metric is nonnegative. -/
lemma IsBMetric.s_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 0 ≤ s := hd.pos.le

/-- Every $b$-metric takes nonnegative values. -/
lemma IsBMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) : 0 ≤ d x y :=
  hd.2.1 x y

/-- A $b$-metric vanishes if and only if its arguments are equal. -/
lemma IsBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any $b$-metric space. -/
lemma IsBMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- Distinct points in a $b$-metric space have strictly positive distance. -/
lemma IsBMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {x y : X} (hxy : x ≠ y) :
    0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- Symmetry of a $b$-metric. -/
lemma IsBMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) : d x y = d y x :=
  hd.2.2.2.1 x y

/-- Relaxed triangle inequality of a $b$-metric with constant $s$. -/
lemma IsBMetric.triangle {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y z : X) :
    d x y ≤ s * (d x z + d z y) :=
  hd.2.2.2.2 x y z

/-- Monotonicity in the $b$-metric constant: if $d$ is a $b$-metric with constant $s$ and
$s \le s'$, then $d$ is also a $b$-metric with constant $s'$. -/
theorem IsBMetric.mono_const {s s' : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (hss' : s ≤ s') :
    IsBMetric s' d := by
  refine ⟨hd.one_le.trans hss', hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm, fun x y z ↦ ?_⟩
  calc
    d x y ≤ s * (d x z + d z y) := hd.triangle x y z
    _ ≤ s' * (d x z + d z y) :=
      mul_le_mul_of_nonneg_right hss' (add_nonneg (hd.nonneg x z) (hd.nonneg z y))

/-- Every metric space $(X, \mathrm{dist})$ is a $b$-metric space with constant $s = 1$. -/
theorem isBMetric_dist [MetricSpace X] : IsBMetric 1 (dist : X → X → ℝ) := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ ?_⟩
  simpa using dist_triangle x z y

/-- A function $d : X \times X \to \mathbb{R}$ is a $b$-metric with constant $s = 1$ if and only if
it satisfies the ordinary metric axioms. -/
theorem isBMetric_one_iff {d : X → X → ℝ} :
    IsBMetric 1 d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y := by
  simp [IsBMetric]

/-- On any nontrivial carrier, the identically zero function is not a $b$-metric for any constant
$s \in \mathbb{R}$. -/
theorem not_isBMetric_const_zero [Nontrivial X] (s : ℝ) :
    ¬ IsBMetric s (fun _ _ : X ↦ (0 : ℝ)) := by
  intro hd
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (hd.eq_zero_iff.mp rfl)

end Definition

/-- The squared Euclidean distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$, a canonical $b$-metric
with constant $s = 2$ that fails the ordinary metric triangle inequality. -/
def sqDist (x y : ℝ) : ℝ := (x - y) ^ 2

/-- Definitional unfolding of `BMetric.sqDist`. -/
lemma sqDist_def (x y : ℝ) : sqDist x y = (x - y) ^ 2 := rfl

/-- Pointwise formula for `BMetric.sqDist`. -/
@[simp, grind =]
lemma sqDist_apply (x y : ℝ) : sqDist x y = (x - y) ^ 2 := rfl

/-- The squared distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$ is a $b$-metric with constant
$s = 2$. -/
theorem isBMetric_two_sqDist : IsBMetric 2 sqDist := by
  refine ⟨by norm_num, fun x y ↦ sq_nonneg (x - y), fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [sub_eq_zero]
  · simp only [sqDist_apply]
    ring
  · simp only [sqDist_apply]
    have hnonneg : 0 ≤ ((x - z) - (z - y)) ^ 2 := sq_nonneg _
    linarith

/-- The squared distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$ is not a $b$-metric with $s = 1$,
witnessing that the class of $b$-metric spaces strictly contains the class of metric spaces. -/
theorem not_isBMetric_one_sqDist : ¬ IsBMetric 1 sqDist := by
  intro hd
  have htri := hd.triangle 0 2 1
  norm_num [sqDist_apply] at htri

/-- Positive witness: there exists a $b$-metric with constant $s = 2$ on the nontrivial carrier
$\mathbb{R}$. -/
theorem exists_isBMetric_real : ∃ d : ℝ → ℝ → ℝ, IsBMetric 2 d :=
  ⟨sqDist, isBMetric_two_sqDist⟩

/-- Separating witness: there exists a $b$-metric with constant $s = 2$ on $\mathbb{R}$ that is not
a $b$-metric with constant $s = 1$. -/
theorem exists_not_isBMetric_one_real :
    ∃ d : ℝ → ℝ → ℝ, IsBMetric 2 d ∧ ¬ IsBMetric 1 d :=
  ⟨sqDist, isBMetric_two_sqDist, not_isBMetric_one_sqDist⟩

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Sequences

variable {X : Type*}

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, d)$ *converges* to $l \in X$ if
$\lim_{n \to \infty} d(x_n, l) = 0$. -/
def ConvergesTo (d : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ d (x n) l) atTop (nhds 0)

/-- Definitional unfolding of `BMetric.ConvergesTo`. -/
lemma convergesTo_def (d : X → X → ℝ) (x : ℕ → X) (l : X) :
    ConvergesTo d x l = Tendsto (fun n ↦ d (x n) l) atTop (nhds 0) := rfl

/-- Unfolding characterization of `BMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {d : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo d x l ↔ Tendsto (fun n ↦ d (x n) l) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of convergence in a $b$-metric space. -/
theorem IsBMetric.convergesTo_iff_eps {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} {l : X} :
    ConvergesTo d x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (x n) l < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)] at hdist
    exact hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)]
    exact hN n hn

/-- Every constant sequence converges to its constant value in a $b$-metric space. -/
theorem IsBMetric.convergesTo_const {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (c : X) :
    ConvergesTo d (fun _ ↦ c) c := by
  rw [convergesTo_iff]
  simp [hd.self c]

/-- Limits of convergent sequences in a $b$-metric space are unique. -/
theorem IsBMetric.convergesTo_unique {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesTo d x l₁) (hl₂ : ConvergesTo d x l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hpos : 0 < d l₁ l₂ := hd.pos_of_ne hne
  have hε : 0 < d l₁ l₂ / (3 * s) := div_pos hpos (mul_pos (by norm_num) hd.pos)
  rcases (hd.convergesTo_iff_eps.mp hl₁) _ hε with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hl₂) _ hε with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : d (x N) l₁ < d l₁ l₂ / (3 * s) := hN₁ N (le_max_left _ _)
  have h2 : d (x N) l₂ < d l₁ l₂ / (3 * s) := hN₂ N (le_max_right _ _)
  have htri : d l₁ l₂ ≤ s * (d l₁ (x N) + d (x N) l₂) := hd.triangle l₁ l₂ (x N)
  rw [hd.symm l₁ (x N)] at htri
  have hmul : s * (d (x N) l₁ + d (x N) l₂) < s * (2 * (d l₁ l₂ / (3 * s))) := by
    refine mul_lt_mul_of_pos_left ?_ hd.pos
    linarith
  have hsne : s ≠ 0 := hd.pos.ne'
  have heq : s * (2 * (d l₁ l₂ / (3 * s))) = (2 / 3 : ℝ) * d l₁ l₂ := by
    field_simp [hsne]
  linarith

/-- Shifting a sequence by $k$ steps preserves convergence in $(X, d)$. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ConvergesTo d x l) (k : ℕ) : ConvergesTo d (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- Every subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$ of a
convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {d : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ConvergesTo d x l) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ConvergesTo d (x ∘ φ) l :=
  hx.comp hφ

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, d)$ is *Cauchy* if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(x_m, x_n) < \varepsilon$ for all $m, n \ge N$. -/
def IsCauchySeq (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε

/-- Definitional unfolding of `BMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (d : X → X → ℝ) (x : ℕ → X) :
    IsCauchySeq d x = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε) := rfl

/-- Unfolding characterization of `BMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {d : X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq d x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε := Iff.rfl

/-- Every constant sequence in a $b$-metric space is Cauchy. -/
theorem IsBMetric.isCauchySeq_const {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (c : X) :
    IsCauchySeq d (fun _ ↦ c) := by
  intro ε hε
  exact ⟨0, fun _ _ _ _ ↦ by simpa [hd.self c] using hε⟩

/-- Every convergent sequence in a $b$-metric space is Cauchy. -/
theorem IsBMetric.isCauchySeq_of_convergesTo {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} {l : X} (hx : ConvergesTo d x l) : IsCauchySeq d x := by
  intro ε hε
  have hδ : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  rcases (hd.convergesTo_iff_eps.mp hx) _ hδ with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' : d (x m) l < ε / (2 * s) := hN m hm
  have hn' : d (x n) l < ε / (2 * s) := hN n hn
  have htri : d (x m) (x n) ≤ s * (d (x m) l + d l (x n)) := hd.triangle (x m) (x n) l
  rw [hd.symm l (x n)] at htri
  have hmul : s * (d (x m) l + d (x n) l) < s * (2 * (ε / (2 * s))) := by
    refine mul_lt_mul_of_pos_left ?_ hd.pos
    linarith
  have hsne : s ≠ 0 := hd.pos.ne'
  have heq : s * (2 * (ε / (2 * s))) = ε := by
    field_simp [hsne]
  linarith

/-- Adjacent distances $d(x_n, x_{n+1})$ tend to $0$ along any Cauchy sequence in a $b$-metric
space. -/
theorem IsBMetric.tendsto_succ_of_isCauchySeq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} (hx : IsCauchySeq d x) :
    Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (Nat.le_succ_of_le hn)

/-- A $b$-metric space $(X, d)$ is *complete* if every Cauchy sequence in $(X, d)$ converges to
some limit in $X$. -/
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l

/-- Definitional unfolding of `BMetric.IsComplete`. -/
lemma isComplete_def (d : X → X → ℝ) :
    IsComplete d = (∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l) := rfl

/-- Unfolding characterization of `BMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l := Iff.rfl

/-- On a metric space, `BMetric.ConvergesTo dist x l` agrees with standard topological convergence
`Tendsto x atTop (nhds l)`. -/
theorem convergesTo_dist_iff [MetricSpace X] {x : ℕ → X} {l : X} :
    ConvergesTo (dist : X → X → ℝ) x l ↔ Tendsto x atTop (nhds l) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- On a metric space, `BMetric.IsCauchySeq dist x` agrees with `CauchySeq x`. -/
theorem isCauchySeq_dist_iff [MetricSpace X] {x : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) x ↔ CauchySeq x := by
  rw [Metric.cauchySeq_iff, isCauchySeq_iff]

/-- On a metric space, `BMetric.IsComplete dist` agrees with `CompleteSpace X`. -/
theorem isComplete_dist_iff [MetricSpace X] :
    IsComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    rcases h x (isCauchySeq_dist_iff.mpr hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_iff.mp hl⟩
  · intro h x hx
    have : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_dist_iff.mp hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_iff.mpr hl⟩

end Sequences

/-- The $b$-metric space $(\mathbb{R}, (x - y)^2)$ is complete. -/
theorem isComplete_sqDist : IsComplete sqDist := by
  intro x hx
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hx (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq : (x m - x n) ^ 2 < ε ^ 2 := hN m hm n hn
    rw [Real.dist_eq]
    simpa [abs_of_pos hε] using sq_lt_sq.mp hsq
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  rw [convergesTo_iff]
  have hsub : Tendsto (fun n ↦ x n - l) atTop (nhds 0) := by
    simpa using hl.sub_const l
  simpa [sqDist_apply] using hsub.pow 2

/-- Negative Cauchy witness on $\mathbb{R}$: the sequence $x_n = n$ is not Cauchy in
$(\mathbb{R}, (x - y)^2)$. -/
theorem not_isCauchySeq_natCast_sqDist : ¬ IsCauchySeq sqDist (fun n : ℕ ↦ (n : ℝ)) := by
  intro hx
  rcases hx 1 zero_lt_one with ⟨N, hN⟩
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  norm_num [sqDist_apply] at hlt

/-- Negative completeness witness on a nontrivial carrier: $(0, \infty)$ equipped with the
restricted Euclidean distance is not complete. -/
theorem not_isComplete_posReal :
    ¬ IsComplete (fun x y : {r : ℝ // 0 < r} ↦ |(x : ℝ) - (y : ℝ)|) := by
  intro hcomp
  let x : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hcauchy : IsCauchySeq (fun a b : {r : ℝ // 0 < r} ↦ |(a : ℝ) - (b : ℝ)|) x := by
    intro ε hε
    rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hbound : 1 / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hmul := (div_lt_iff₀ hε).mp (by linarith : 2 / ε < (N : ℝ) + 1)
      linarith
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
    have habs : |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)| ≤
        1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      calc
        |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)|
          ≤ |1 / ((m : ℝ) + 1)| + |1 / ((n : ℝ) + 1)| := abs_sub _ _
        _ = 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [abs_of_pos (one_div_pos.mpr hm_pos), abs_of_pos (one_div_pos.mpr hn_pos)]
    linarith
  rcases hcomp x hcauchy with ⟨⟨l, hl_pos⟩, hl⟩
  rw [convergesTo_iff, Metric.tendsto_atTop] at hl
  rcases hl (l / 2) (half_pos hl_pos) with ⟨N, hN⟩
  rcases exists_nat_gt (2 / l) with ⟨M, hM⟩
  let K := max N M
  have hK1 := hN K (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_abs] at hK1
  have hK_gt : 2 / l < (K : ℝ) + 1 := by
    have hMK : (M : ℝ) ≤ K := by exact_mod_cast le_max_right N M
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsmall : 1 / ((K : ℝ) + 1) < l / 2 := by
    rw [div_lt_iff₀ hK_pos]
    have hmul := (div_lt_iff₀ hl_pos).mp hK_gt
    linarith
  have hge : l / 2 < |1 / ((K : ℝ) + 1) - l| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  linarith

/-! ### Open $b$-Balls, Induced Topology, and Closed-Bounded Hyperspace Carrier -/

section CoreHyperspaceDefs

variable {X : Type*}

/-- The open ball $B_d(x, r) = \{y \in X \mid d(x, y) < r\}$ in $(X, d)$. -/
def bBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | d x y < r}

/-- Definitional unfolding of `BMetric.bBall`. -/
lemma bBall_def (d : X → X → ℝ) (x : X) (r : ℝ) : bBall d x r = {y | d x y < r} := rfl

/-- Membership criterion for `BMetric.bBall`. -/
@[simp, grind =]
lemma mem_bBall_iff {d : X → X → ℝ} {x y : X} {r : ℝ} : y ∈ bBall d x r ↔ d x y < r := Iff.rfl

/-- Every center lies in its open $b$-ball of strictly positive radius. -/
lemma IsBMetric.mem_bBall_self {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) {r : ℝ}
    (hr : 0 < r) : x ∈ bBall d x r := by
  simpa [hd.self x] using hr

/-- Monotonicity of open $b$-balls with respect to the radius. -/
lemma bBall_subset_bBall {d : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    bBall d x r₁ ⊆ bBall d x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr

/-- The topology $\tau_d$ on $X$ induced by $(X, d)$: a subset $U \subseteq X$ is open if and only
if every $x \in U$ admits some $r > 0$ such that $B_d(x, r) \subseteq U$. -/
@[instance_reducible]
def inducedTopology (d : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, bBall d x r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hxU, hxV⟩
    rcases hU x hxU with ⟨r₁, hr₁, hsub₁⟩
    rcases hV x hxV with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, subset_inter
      ((bBall_subset_bBall (min_le_left _ _)).trans hsub₁)
      ((bBall_subset_bBall (min_le_right _ _)).trans hsub₂)⟩
  isOpen_sUnion := by
    intro S hS x ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

/-- Openness criterion in `BMetric.inducedTopology`. -/
lemma isOpen_inducedTopology_iff {d : X → X → ℝ} {U : Set X} :
    @IsOpen X (inducedTopology d) U ↔ ∀ x ∈ U, ∃ r > 0, bBall d x r ⊆ U := Iff.rfl

/-- A subset $A \subseteq X$ is *bounded* with respect to $d$ if its pairwise distances are
uniformly bounded above by some nonnegative constant $M \ge 0$. -/
def IsBoundedSet (d : X → X → ℝ) (A : Set X) : Prop :=
  ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M

/-- Definitional unfolding of `BMetric.IsBoundedSet`. -/
lemma isBoundedSet_def (d : X → X → ℝ) (A : Set X) :
    IsBoundedSet d A = (∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M) := rfl

/-- Unfolding characterization of `BMetric.IsBoundedSet`. -/
@[grind =]
lemma isBoundedSet_iff {d : X → X → ℝ} {A : Set X} :
    IsBoundedSet d A ↔ ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M := Iff.rfl

/-- A subset $A \subseteq X$ is *closed* in $(X, d)$ if it is closed in
`BMetric.inducedTopology d`. -/
def IsClosedSet (d : X → X → ℝ) (A : Set X) : Prop :=
  @IsClosed X (inducedTopology d) A

/-- Definitional unfolding of `BMetric.IsClosedSet`. -/
lemma isClosedSet_def (d : X → X → ℝ) (A : Set X) :
    IsClosedSet d A = @IsClosed X (inducedTopology d) A := rfl

/-- Unfolding characterization of `BMetric.IsClosedSet`. -/
@[grind =]
lemma isClosedSet_iff {d : X → X → ℝ} {A : Set X} :
    IsClosedSet d A ↔ @IsClosed X (inducedTopology d) A := Iff.rfl

/-- A subset $A \subseteq X$ belongs to the hyperspace $\mathcal{B}(X)$ (`IsClosedBoundedSet d A`)
if it is nonempty, closed in `inducedTopology d`, and bounded with respect to $d$. -/
def IsClosedBoundedSet (d : X → X → ℝ) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosedSet d A ∧ IsBoundedSet d A

/-- Definitional unfolding of `BMetric.IsClosedBoundedSet`. -/
lemma isClosedBoundedSet_def (d : X → X → ℝ) (A : Set X) :
    IsClosedBoundedSet d A = (A.Nonempty ∧ IsClosedSet d A ∧ IsBoundedSet d A) := rfl

/-- Unfolding characterization of `BMetric.IsClosedBoundedSet`. -/
@[grind =]
lemma isClosedBoundedSet_iff {d : X → X → ℝ} {A : Set X} :
    IsClosedBoundedSet d A ↔ A.Nonempty ∧ IsClosedSet d A ∧ IsBoundedSet d A := Iff.rfl

/-- Every set in $\mathcal{B}(X)$ is nonempty. -/
lemma IsClosedBoundedSet.nonempty {d : X → X → ℝ} {A : Set X} (hA : IsClosedBoundedSet d A) :
    A.Nonempty := hA.1

/-- Every set in $\mathcal{B}(X)$ is closed in `inducedTopology d`. -/
lemma IsClosedBoundedSet.isClosedSet {d : X → X → ℝ} {A : Set X} (hA : IsClosedBoundedSet d A) :
    IsClosedSet d A := hA.2.1

/-- Every set in $\mathcal{B}(X)$ is $d$-bounded. -/
lemma IsClosedBoundedSet.isBoundedSet {d : X → X → ℝ} {A : Set X} (hA : IsClosedBoundedSet d A) :
    IsBoundedSet d A := hA.2.2

/-- A set-valued mapping $T : X \to \mathcal{P}(X)$ maps into $\mathcal{B}(X)$
(`IsClosedBoundedMap d T`) if $T(x)$ is nonempty, closed, and bounded for every $x \in X$. -/
def IsClosedBoundedMap (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ x, IsClosedBoundedSet d (T x)

/-- Definitional unfolding of `BMetric.IsClosedBoundedMap`. -/
lemma isClosedBoundedMap_def (d : X → X → ℝ) (T : X → Set X) :
    IsClosedBoundedMap d T = (∀ x, IsClosedBoundedSet d (T x)) := rfl

/-- Unfolding characterization of `BMetric.IsClosedBoundedMap`. -/
@[simp, grind =]
lemma isClosedBoundedMap_iff {d : X → X → ℝ} {T : X → Set X} :
    IsClosedBoundedMap d T ↔ ∀ x, IsClosedBoundedSet d (T x) := Iff.rfl

/-- Every value $T(x)$ of a closed-bounded-valued mapping is nonempty. -/
lemma IsClosedBoundedMap.nonempty {d : X → X → ℝ} {T : X → Set X} (hT : IsClosedBoundedMap d T)
    (x : X) : (T x).Nonempty := (hT x).nonempty

/-- Every value $T(x)$ of a closed-bounded-valued mapping is closed. -/
lemma IsClosedBoundedMap.isClosedSet {d : X → X → ℝ} {T : X → Set X} (hT : IsClosedBoundedMap d T)
    (x : X) : IsClosedSet d (T x) := (hT x).isClosedSet

/-- Every value $T(x)$ of a closed-bounded-valued mapping is bounded. -/
lemma IsClosedBoundedMap.isBoundedSet {d : X → X → ℝ} {T : X → Set X} (hT : IsClosedBoundedMap d T)
    (x : X) : IsBoundedSet d (T x) := (hT x).isBoundedSet

/-- The bundled hyperspace $\mathcal{B}(X)$ of nonempty closed bounded subsets of $(X, d)$. -/
@[ext]
structure ClosedBoundedSubsets {X : Type*} (d : X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty, closed in `inducedTopology d`, and $d$-bounded. -/
  isClosedBoundedSet' : IsClosedBoundedSet d carrier

namespace ClosedBoundedSubsets

/-- `ClosedBoundedSubsets d` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (d : X → X → ℝ) : SetLike (ClosedBoundedSubsets d) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Coercing a constructed `ClosedBoundedSubsets` recovers its underlying carrier set. -/
@[simp, norm_cast]
lemma coe_mk {d : X → X → ℝ} (A : Set X) (hA : IsClosedBoundedSet d A) :
    ((mk A hA : ClosedBoundedSubsets d) : Set X) = A := rfl

/-- The underlying set of a member of `ClosedBoundedSubsets d` satisfies `IsClosedBoundedSet d`. -/
lemma isClosedBoundedSet {d : X → X → ℝ} (A : ClosedBoundedSubsets d) :
    IsClosedBoundedSet d (A : Set X) := A.isClosedBoundedSet'

/-- Every member of `ClosedBoundedSubsets d` is nonempty. -/
lemma nonempty {d : X → X → ℝ} (A : ClosedBoundedSubsets d) : (A : Set X).Nonempty :=
  A.isClosedBoundedSet'.nonempty

/-- Every member of `ClosedBoundedSubsets d` is closed. -/
lemma isClosedSet {d : X → X → ℝ} (A : ClosedBoundedSubsets d) : IsClosedSet d (A : Set X) :=
  A.isClosedBoundedSet'.isClosedSet

/-- Every member of `ClosedBoundedSubsets d` is bounded. -/
lemma isBoundedSet {d : X → X → ℝ} (A : ClosedBoundedSubsets d) : IsBoundedSet d (A : Set X) :=
  A.isClosedBoundedSet'.isBoundedSet

end ClosedBoundedSubsets

end CoreHyperspaceDefs

end BMetric
