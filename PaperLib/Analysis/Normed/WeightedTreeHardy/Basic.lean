/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Discrete Weighted Hardy Spaces on Rooted Trees: Geometry and Carrier

This module develops the geometric sphere setup on locally finite rooted trees and the carrier and
complex vector-space structure of discrete weighted Hardy spaces $\mathbb{T}_{\sigma,p}$
($0 \le p \le \infty$) on a locally finite rooted tree $(T, o)$. All results are proved
unconditionally under standard Lean axioms:

1. **Rooted tree level spheres and cardinalities**: `PaperLib.SimpleGraph.levelSphere`
   $D_n = \{x \in V \mid \mathrm{edist}_T(o, x) = n\}$ (defined via
   `SimpleGraph.finite_metricSphere`) and `PaperLib.SimpleGraph.levelSphereCard` $c_n = |D_n|$ on
   locally finite graphs, together with bridges to `SimpleGraph.metricSphere` and
   `SimpleGraph.IsTree.levelFinset`, open-ball finiteness `PaperLib.SimpleGraph.finite_dist_lt`,
   and nonemptiness / positivity of $c_n$ on infinite locally finite trees.
2. **Positive vertex weights**: `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight` for strictly
   positive real functions $\sigma : V \to \mathbb{R}$ ($\sigma(x) > 0$ for all $x \in V$), closed
   under constant $1$, pointwise inversion, and pointwise division.
3. **Level $p$-means and membership predicates**: `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean`
   $M_{\sigma,p}(n, f) = \left(\frac{1}{c_n} \sum_{|x|=n} \sigma(x)^p \|f(x)\|^p\right)^{1/p}$,
   `PaperLib.SimpleGraph.WeightedTreeHardy.MemWeightedTreeHardy`, and
   `PaperLib.SimpleGraph.WeightedTreeHardy.hardyNorm` $\|f\|_{\sigma,p}$, together with weight
   reduction to $\sigma \equiv 1$ and vector-space closure for all $p \in [0, \infty]$ (including
   Minkowski's inequality for $1 \le p < \infty$ and $p$-subadditivity for $0 < p \le 1$).
4. **Weighted and unweighted tree Hardy spaces**: the bundled structure
   `PaperLib.SimpleGraph.WeightedTreeHardy` ($\mathbb{T}_{\sigma,p}$) and unweighted specialization
   `PaperLib.SimpleGraph.WeightedTreeHardy.TreeHardy` ($\mathbb{T}_p = \mathbb{T}_{1,p}$),
   equipped with `FunLike`, `AddCommGroup`, and `Module ℂ` instances.

## Main definitions

* `PaperLib.SimpleGraph.levelSphere`: finite level sphere $D_n$ around a root $o$.
* `PaperLib.SimpleGraph.levelSphereCard`: level sphere cardinality $c_n = |D_n|$.
* `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight`: strictly positive vertex weight predicate.
* `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean`: level $p$-mean $M_{\sigma,p}(n, f)$.
* `PaperLib.SimpleGraph.WeightedTreeHardy.MemWeightedTreeHardy`: membership predicate for
  $\mathbb{T}_{\sigma,p}$ ($0 \le p \le \infty$).
* `PaperLib.SimpleGraph.WeightedTreeHardy.hardyNorm`: Hardy functional $\|f\|_{\sigma,p}$.
* `PaperLib.SimpleGraph.WeightedTreeHardy`: bundled discrete weighted Hardy space
  $\mathbb{T}_{\sigma,p}$.
* `PaperLib.SimpleGraph.WeightedTreeHardy.TreeHardy`: unweighted specialization
  $\mathbb{T}_p = \mathbb{T}_{1,p}$.

## Main results

* `PaperLib.SimpleGraph.coe_levelSphere_eq_metricSphere`,
  `PaperLib.SimpleGraph.mem_levelSphere_edist`, `PaperLib.SimpleGraph.mem_levelSphere`,
  `PaperLib.SimpleGraph.levelSphere_eq_levelFinset`, `PaperLib.SimpleGraph.levelSphere_zero`,
  `PaperLib.SimpleGraph.levelSphereCard_zero`, `PaperLib.SimpleGraph.finite_dist_lt`,
  `PaperLib.SimpleGraph.levelSphere_nonempty`, `PaperLib.SimpleGraph.levelSphereCard_pos`:
  level-sphere bridges, open-ball finiteness, and sphere positivity on infinite trees.
* `PaperLib.SimpleGraph.WeightedTreeHardy.isWeight_one`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight.inv`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight.div`: closure of positive weights.
* `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_nonneg`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_rpow`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_zero`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_neg`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_smul`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_eq_one_mul`: algebraic and scaling laws for
  level $p$-means.
* `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_add_le_of_one_le`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean_rpow_add_le_of_le_one`: Minkowski's
  inequality ($1 \le p$) and $p$-subadditivity ($0 < p \le 1$) for level means.
* `PaperLib.SimpleGraph.WeightedTreeHardy.memWeightedTreeHardy_iff_one_mul`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.hardyNorm_eq_one_mul`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.memWeightedTreeHardy_zero`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.memWeightedTreeHardy_neg`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.memWeightedTreeHardy_smul`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.memWeightedTreeHardy_add`: weight reduction and complex
  vector-space closure for $\mathbb{T}_{\sigma,p}$.
* `PaperLib.SimpleGraph.WeightedTreeHardy.instFunLike`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.instAddCommGroup`,
  `PaperLib.SimpleGraph.WeightedTreeHardy.instModuleComplex`: function-like, additive group, and
  $\mathbb{C}$-module instances on $\mathbb{T}_{\sigma,p}$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 3 and Ch.
  17, ISBN 0-07-100276-6.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 and Ch.
  8, doi:10.1007/978-3-662-70107-2.

## Tags

rooted tree, level sphere, weighted Hardy space, level mean, Minkowski inequality
-/

public section

open Finset Function Set SimpleGraph
open scoped ENNReal NNReal

namespace PaperLib.SimpleGraph

/-! ### Rooted tree spheres and level cardinalities -/

/-- The finite level sphere $D_n = \{x \in V \mid \mathrm{edist}_T(o, x) = n\}$ of a locally finite
graph $T$ rooted at $o$, realized as a `Finset V` from `SimpleGraph.finite_metricSphere`. When $T$
is connected (in particular a tree), this coincides with
$\{x \in V \mid \mathrm{dist}_T(o, x) = n\}$ (`SimpleGraph.IsTree.levelFinset`). -/
noncomputable def levelSphere {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ) :
    Finset V :=
  (T.finite_metricSphere o n).toFinset

/-- Coercion of `PaperLib.SimpleGraph.levelSphere T o n` to `Set V` equals `T.metricSphere o n`. -/
@[simp, norm_cast]
theorem coe_levelSphere_eq_metricSphere {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (n : ℕ) : (levelSphere T o n : Set V) = T.metricSphere o n :=
  (T.finite_metricSphere o n).coe_toFinset

/-- Characterization of membership in `PaperLib.SimpleGraph.levelSphere T o n` via extended graph
distance `T.edist o x = n`. -/
@[simp, grind =]
theorem mem_levelSphere_edist {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ)
    {x : V} : x ∈ levelSphere T o n ↔ T.edist o x = n := by
  rw [← Finset.mem_coe, coe_levelSphere_eq_metricSphere, T.mem_metricSphere_iff]

/-- On a tree $T$, membership in `PaperLib.SimpleGraph.levelSphere T o n` is equivalent to
`T.dist o x = n`. -/
theorem mem_levelSphere {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (n : ℕ) {x : V} : x ∈ levelSphere T o n ↔ T.dist o x = n := by
  rw [mem_levelSphere_edist, ← (hT.connected o x).coe_dist_eq_edist]
  exact Nat.cast_inj

/-- On a locally finite tree $T$, `levelSphere T o n` agrees with `hT.levelFinset o n`. -/
theorem levelSphere_eq_levelFinset {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) (n : ℕ) : levelSphere T o n = hT.levelFinset o n := by
  ext x
  rw [mem_levelSphere hT o n, hT.mem_levelFinset_iff]

/-- The cardinality $c_n = |D_n|$ of the $n$-th level sphere of $T$ around $o$. -/
noncomputable def levelSphereCard {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (n : ℕ) : ℕ :=
  (levelSphere T o n).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.levelSphereCard` as
`(levelSphere T o n).card`. -/
theorem levelSphereCard_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ) :
    levelSphereCard T o n = (levelSphere T o n).card := by rfl

/-- The $0$-th level sphere around $o$ is the singleton $\{o\}$. -/
@[simp]
theorem levelSphere_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) :
    levelSphere T o 0 = {o} := by
  rw [← Finset.coe_inj, coe_levelSphere_eq_metricSphere, T.metricSphere_zero o,
    Finset.coe_singleton]

/-- The $0$-th level sphere around $o$ has cardinality $c_0 = 1$. -/
@[simp]
theorem levelSphereCard_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) :
    levelSphereCard T o 0 = 1 := by
  rw [levelSphereCard_def, levelSphere_zero, Finset.card_singleton]

/-- Open balls $\{x \in V \mid \mathrm{dist}_T(o, x) < M\}$ in a locally finite tree are finite. -/
theorem finite_dist_lt {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (M : ℕ) : {x : V | T.dist o x < M}.Finite :=
  (hT.finite_vertexLength_le o M).subset fun _ hx ↦ Nat.le_of_lt hx

private theorem exists_dist_eq_of_add {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (n : ℕ) : ∀ k : ℕ, (∃ x : V, T.dist o x = n + k) → ∃ z : V, T.dist o z = n
  | 0, ⟨x, hx⟩ => ⟨x, hx⟩
  | k + 1, ⟨x, hx⟩ => by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist o x
    have hrev : p.reverse.length = n + (k + 1) := by simp [hp, hx]
    cases hwalk : p.reverse with
    | nil => simp only [hwalk, Walk.length_nil] at hrev; omega
    | @cons _ y _ hadj q =>
      have hq_eq : q.length = n + k := by
        simp only [hwalk, Walk.length_cons] at hrev
        omega
      have hqlen : q.reverse.length = n + k := by simp [hq_eq]
      have hdist_le : T.dist o y ≤ n + k := by
        simpa only [hqlen] using T.dist_le q.reverse
      have hdist_eq : T.dist o y = n + k := by
        refine le_antisymm hdist_le (not_lt.mp fun hlt ↦ ?_)
        have htri : T.dist o x ≤ T.dist o y + T.dist y x := hT.connected.dist_triangle
        have hadj_d : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        omega
      exact exists_dist_eq_of_add hT o n k ⟨y, hdist_eq⟩

/-- Every level sphere $D_n$ of an infinite locally finite tree is nonempty. -/
theorem levelSphere_nonempty {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) (n : ℕ) : (levelSphere T o n).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hlt : (Set.univ : Set V) ⊆ {x : V | T.dist o x < n} := by
    intro x _
    by_contra hge
    have hge' : n ≤ T.dist o x := Nat.le_of_not_lt hge
    obtain ⟨z, hz⟩ := exists_dist_eq_of_add hT o n (T.dist o x - n)
      ⟨x, (Nat.add_sub_of_le hge').symm⟩
    have hmem : z ∈ levelSphere T o n := (mem_levelSphere hT o n).mpr hz
    simp only [h_empty, Finset.notMem_empty] at hmem
  exact Set.infinite_univ ((finite_dist_lt hT o n).subset hlt)

/-- On an infinite locally finite tree, $c_n = |D_n| \ge 1$ for every $n \in \mathbb{N}$. -/
theorem levelSphereCard_pos {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) (n : ℕ) : 0 < levelSphereCard T o n :=
  Finset.card_pos.mpr (levelSphere_nonempty hT o n)

namespace WeightedTreeHardy

/-! ### Positive weight functions -/

/-- A weight function on $V$ is a strictly positive real-valued function $\sigma : V \to \mathbb{R}$
($\sigma(x) > 0$ for all $x \in V$). -/
def IsWeight {V : Type*} (σ : V → ℝ) : Prop :=
  ∀ x : V, 0 < σ x

/-- Definitional equality for `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight`. -/
theorem isWeight_def {V : Type*} (σ : V → ℝ) : IsWeight σ = (∀ x : V, 0 < σ x) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.WeightedTreeHardy.IsWeight` as strict
positivity. -/
theorem isWeight_iff {V : Type*} {σ : V → ℝ} : IsWeight σ ↔ ∀ x : V, 0 < σ x := Iff.rfl

/-- Strict positivity $\sigma(x) > 0$ at any vertex $x$ for a weight `hσ : IsWeight σ`. -/
theorem IsWeight.pos {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : 0 < σ x := hσ x

/-- Nonnegativity $\sigma(x) \ge 0$ at any vertex $x$ for a weight `hσ : IsWeight σ`. -/
theorem IsWeight.nonneg {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : 0 ≤ σ x :=
  (hσ x).le

/-- Nonvanishing $\sigma(x) \ne 0$ at any vertex $x$ for a weight `hσ : IsWeight σ`. -/
theorem IsWeight.ne_zero {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : σ x ≠ 0 :=
  (hσ x).ne'

/-- The constant weight $\sigma \equiv 1$ on $V$. -/
theorem isWeight_one {V : Type*} : IsWeight (1 : V → ℝ) := fun _ ↦ zero_lt_one

/-- Pointwise reciprocal of a positive weight is a positive weight. -/
theorem IsWeight.inv {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) :
    IsWeight (fun x ↦ (σ x)⁻¹) := fun x ↦ inv_pos.mpr (hσ x)

/-- Pointwise ratio of two positive weights is a positive weight. -/
theorem IsWeight.div {V : Type*} {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂) :
    IsWeight (fun x ↦ σ₁ x / σ₂ x) := fun x ↦ div_pos (hσ₁ x) (hσ₂ x)

/-! ### Level $p$-means and membership predicates -/

private lemma sum_weight_mul_norm_rpow_nonneg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    0 ≤ ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The level $p$-mean $M_{\sigma,p}(n, f) =
\left(\frac{1}{c_n} \sum_{|x|=n} \sigma(x)^p \|f(x)\|^p\right)^{1/p}$ on level $n \in \mathbb{N}$
of a locally finite rooted graph $(T, o)$. -/
noncomputable def levelMean {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) : ℝ :=
  ((1 / (levelSphereCard T o n : ℝ)) *
    ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.SimpleGraph.WeightedTreeHardy.levelMean`. -/
theorem levelMean_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f =
      ((1 / (levelSphereCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p) ^ (1 / p) := by
  rfl

/-- Nonnegativity $0 \le M_{\sigma,p}(n, f)$ of the level $p$-mean for positive weight $\sigma$. -/
theorem levelMean_nonneg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    0 ≤ levelMean T o σ p n f := by
  rw [levelMean_def]
  exact Real.rpow_nonneg
    (mul_nonneg (by positivity) (sum_weight_mul_norm_rpow_nonneg T o hσ p n f)) _

/-- For $p > 0$, $M_{\sigma,p}(n, f)^p = \frac{1}{c_n} \sum_{x \in D_n} \sigma(x)^p \|f(x)\|^p$. -/
theorem levelMean_rpow {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f ^ p =
      (1 / (levelSphereCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p := by
  rw [levelMean_def, ← Real.rpow_mul]
  · rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  · exact mul_nonneg (by positivity) (sum_weight_mul_norm_rpow_nonneg T o hσ p n f)

/-- For $p > 0$, the level $p$-mean of the zero function vanishes: $M_{\sigma,p}(n, 0) = 0$. -/
@[simp]
theorem levelMean_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    levelMean T o σ p n 0 = 0 := by
  rw [levelMean_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Invariance of the level $p$-mean under negation: $M_{\sigma,p}(n, -f) = M_{\sigma,p}(n, f)$. -/
@[simp]
theorem levelMean_neg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n (-f) = levelMean T o σ p n f := by
  simp only [levelMean_def, Pi.neg_apply, norm_neg]

/-- Positive homogeneity of the level $p$-mean for $p > 0$:
$M_{\sigma,p}(n, c \cdot f) = \|c\| M_{\sigma,p}(n, f)$. -/
theorem levelMean_smul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 0 < p) (n : ℕ) (c : ℂ) (f : V → ℂ) :
    levelMean T o σ p n (c • f) = ‖c‖ * levelMean T o σ p n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [levelMean_zero T o σ hp n]
  · have hsum_nonneg :
        0 ≤ (1 / (levelSphereCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p :=
      mul_nonneg (by positivity) (sum_weight_mul_norm_rpow_nonneg T o hσ p n f)
    calc
      levelMean T o σ p n (c • f)
        = (‖c‖ ^ p * ((1 / (levelSphereCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p)) ^ (1 / p) := by
          rw [levelMean_def]
          congr 1
          have hterm : ∀ x : V, σ x ^ p * ‖c * f x‖ ^ p = ‖c‖ ^ p * (σ x ^ p * ‖f x‖ ^ p) := by
            intro x
            rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
            ring
          simp_rw [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum]
          ring
      _ = (‖c‖ ^ p) ^ (1 / p) * levelMean T o σ p n f := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _) hsum_nonneg, levelMean_def]
      _ = ‖c‖ * levelMean T o σ p n f := by
          rw [← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Weight reduction on level means: $M_{\sigma,p}(n, f) = M_{1,p}(n, \sigma f)$. -/
theorem levelMean_eq_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f = levelMean T o 1 p n (fun x ↦ (σ x : ℂ) * f x) := by
  rw [levelMean_def, levelMean_def]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.one_apply, Real.one_rpow, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hσ.nonneg x), Real.mul_rpow (hσ.nonneg x) (norm_nonneg (f x))]

/-- Membership predicate for the discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ on $(T, o)$.
For $p = 0$, this is finite support (matching `Memℓp`); for $p = \infty$, boundedness of
$x \mapsto \sigma(x) \|f(x)\|$; and for $0 < p < \infty$, boundedness of
$n \mapsto M_{\sigma,p}(n, f)$. -/
def MemWeightedTreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) : Prop :=
  if p = 0 then {x : V | f x ≠ 0}.Finite
  else if p = ∞ then BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖)
  else BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f)

/-- Definitional unfolding of `PaperLib.SimpleGraph.WeightedTreeHardy.MemWeightedTreeHardy`. -/
theorem memWeightedTreeHardy_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ p f =
      (if p = 0 then {x : V | f x ≠ 0}.Finite
       else if p = ∞ then BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖)
       else BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f)) := by rfl

/-- At $p = 0$, membership in $\mathbb{T}_{\sigma,0}$ is equivalent to finite support. -/
@[simp]
theorem memWeightedTreeHardy_zero_iff {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ 0 f ↔ {x : V | f x ≠ 0}.Finite := by
  simp [MemWeightedTreeHardy]

/-- At $p = \infty$, membership in $\mathbb{T}_{\sigma,\infty}$ is equivalent to boundedness of
$x \mapsto \sigma(x) \|f(x)\|$. -/
@[simp]
theorem memWeightedTreeHardy_top_iff {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ ∞ f ↔ BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖) := by
  simp [MemWeightedTreeHardy]

/-- For $0 < p < \infty$, membership in $\mathbb{T}_{\sigma,p}$ is equivalent to boundedness of
$n \mapsto M_{\sigma,p}(n, f)$. -/
theorem memWeightedTreeHardy_iff_bddAbove {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (σ : V → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ p f ↔
      BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f) := by
  simp [MemWeightedTreeHardy, hp0, hp_top]

/-- The Hardy norm/quasi-norm $\|f\|_{\sigma,p}$ of a complex-valued function $f : V \to \mathbb{C}$
on $(T, o)$. -/
noncomputable def hardyNorm {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) : ℝ :=
  by
    classical
    exact if p = 0 then
      if hf : {x : V | f x ≠ 0}.Finite then (hf.toFinset.card : ℝ) else 0
    else if p = ∞ then ⨆ x : V, σ x * ‖f x‖
    else ⨆ n : ℕ, levelMean T o σ p.toReal n f

/-- Definitional unfolding of `PaperLib.SimpleGraph.WeightedTreeHardy.hardyNorm`. -/
theorem hardyNorm_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) :
    hardyNorm T o σ p f =
      by
        classical
        exact if p = 0 then
          if hf : {x : V | f x ≠ 0}.Finite then (hf.toFinset.card : ℝ) else 0
        else if p = ∞ then ⨆ x : V, σ x * ‖f x‖
        else ⨆ n : ℕ, levelMean T o σ p.toReal n f := by
  rfl

/-- At $p = 0$, if $f$ has finite support then $\|f\|_{\sigma,0}$ equals its support cardinality. -/
theorem hardyNorm_zero_of_finite {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} (hf : {x : V | f x ≠ 0}.Finite) :
    hardyNorm T o σ 0 f = (hf.toFinset.card : ℝ) := by
  classical
  simp [hardyNorm, hf]

/-- At $p = 0$, if $f$ does not have finite support then the totalized functional
`hardyNorm T o σ 0 f` equals `0`. -/
theorem hardyNorm_zero_of_not_finite {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} (hf : ¬ {x : V | f x ≠ 0}.Finite) :
    hardyNorm T o σ 0 f = 0 := by
  classical
  simp [hardyNorm, hf]

/-- At $p = \infty$, $\|f\|_{\sigma,\infty} = \sup_{x \in V} \sigma(x) \|f(x)\|$. -/
theorem hardyNorm_top {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (f : V → ℂ) :
    hardyNorm T o σ ∞ f = ⨆ x : V, σ x * ‖f x‖ := by
  simp [hardyNorm]

/-- For $0 < p < \infty$, $\|f\|_{\sigma,p} = \sup_{n \in \mathbb{N}} M_{\sigma,p}(n, f)$. -/
theorem hardyNorm_of_ne_zero_of_ne_top {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : V → ℂ) :
    hardyNorm T o σ p f = ⨆ n : ℕ, levelMean T o σ p.toReal n f := by
  simp [hardyNorm, hp0, hp_top]

/-- Weight reduction on membership: $f \in \mathbb{T}_{\sigma,p}$ iff
$\sigma f \in \mathbb{T}_p$. -/
theorem memWeightedTreeHardy_iff_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ p f ↔
      MemWeightedTreeHardy T o 1 p (fun x ↦ (σ x : ℂ) * f x) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Complex.ofReal_eq_zero.not.mpr (hσ.ne_zero _)]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [memWeightedTreeHardy_top_iff, Pi.one_apply, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ.nonneg _)]
  · simp only [memWeightedTreeHardy_iff_bddAbove T o _ hp0 hp_top,
      levelMean_eq_one_mul T o hσ _ f]

/-- Weight reduction on norms: $\|f\|_{\sigma,p} = \|\sigma f\|_{1,p}$ for $0 < p \le \infty$. -/
theorem hardyNorm_eq_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) (f : V → ℂ) :
    hardyNorm T o σ p f = hardyNorm T o 1 p (fun x ↦ (σ x : ℂ) * f x) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [hardyNorm_top, Pi.one_apply, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ.nonneg _)]
  · simp only [hardyNorm_of_ne_zero_of_ne_top T o _ hp.ne' hp_top,
      levelMean_eq_one_mul T o hσ _ f]

/-! ### Closure of `MemWeightedTreeHardy` under vector-space operations -/

/-- The zero function belongs to $\mathbb{T}_{\sigma,p}$ for every $p \in [0, \infty]$. -/
theorem memWeightedTreeHardy_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) :
    MemWeightedTreeHardy T o σ p 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff]
    exact ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top]
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    exact ⟨0, by rintro _ ⟨n, rfl⟩; simp [levelMean_zero T o σ hpr n]⟩

/-- Membership in $\mathbb{T}_{\sigma,p}$ is closed under negation. -/
theorem memWeightedTreeHardy_neg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) {f : V → ℂ} (hf : MemWeightedTreeHardy T o σ p f) :
    MemWeightedTreeHardy T o σ p (-f) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hf
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simpa [memWeightedTreeHardy_top_iff] using hf
  · simpa [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] using hf

/-- Membership in $\mathbb{T}_{\sigma,p}$ is closed under complex scalar multiplication. -/
theorem memWeightedTreeHardy_smul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) (c : ℂ) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ p f) :
    MemWeightedTreeHardy T o σ p (c • f) := by
  -- Case 1: p = 0 (finite support)
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memWeightedTreeHardy_zero_iff] at hf ⊢
    exact hf.subset fun x hx hfx ↦ hx (by simp [hfx])
  -- Case 2: p = ∞ (uniform weighted bound)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff] at hf ⊢
    obtain ⟨M, hM⟩ := hf
    refine ⟨‖c‖ * max M 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      σ x * ‖(c • f) x‖ = ‖c‖ * (σ x * ‖f x‖) := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
        ring
      _ ≤ ‖c‖ * max M 0 := by
        gcongr
        exact (hM ⟨x, rfl⟩).trans (le_max_left M 0)
  -- Case 3: 0 < p < ∞ (level p-mean bound)
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] at hf ⊢
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    obtain ⟨M, hM⟩ := hf
    refine ⟨‖c‖ * max M 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [levelMean_smul T o hσ hpr n c f]
    gcongr
    exact (hM ⟨n, rfl⟩).trans (le_max_left M 0)

/-- Minkowski's inequality for level $p$-means when $1 \le p$:
$M_{\sigma,p}(n, f + g) \le M_{\sigma,p}(n, f) + M_{\sigma,p}(n, g)$. -/
theorem levelMean_add_le_of_one_le {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f g : V → ℂ) :
    levelMean T o σ p n (f + g) ≤ levelMean T o σ p n f + levelMean T o σ p n g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc_nonneg : 0 ≤ (1 / (levelSphereCard T o n : ℝ)) ^ (1 / p) := by positivity
  have hfactor : ∀ h : V → ℂ, levelMean T o σ p n h =
      (1 / (levelSphereCard T o n : ℝ)) ^ (1 / p) *
        (∑ x ∈ levelSphere T o n, (σ x * ‖h x‖) ^ p) ^ (1 / p) := by
    intro h
    rw [levelMean_def, Real.mul_rpow (by positivity) (sum_weight_mul_norm_rpow_nonneg T o hσ p n h)]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.mul_rpow (hσ.nonneg x) (norm_nonneg (h x))]
  rw [hfactor (f + g), hfactor f, hfactor g, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  have hfg_nn : ∀ x ∈ levelSphere T o n, 0 ≤ (σ x * ‖(f + g) x‖) ^ p :=
    fun x _ ↦ Real.rpow_nonneg (mul_nonneg (hσ.nonneg x) (norm_nonneg _)) _
  calc
    (∑ x ∈ levelSphere T o n, (σ x * ‖(f + g) x‖) ^ p) ^ (1 / p)
      ≤ (∑ x ∈ levelSphere T o n, (σ x * ‖f x‖ + σ x * ‖g x‖) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg hfg_nn) ?_ (by positivity)
        refine Finset.sum_le_sum fun x _ ↦
          Real.rpow_le_rpow (mul_nonneg (hσ.nonneg x) (norm_nonneg _)) ?_ hp0.le
        calc
          σ x * ‖(f + g) x‖ ≤ σ x * (‖f x‖ + ‖g x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (hσ.nonneg x)
          _ = σ x * ‖f x‖ + σ x * ‖g x‖ := mul_add _ _ _
    _ ≤ (∑ x ∈ levelSphere T o n, (σ x * ‖f x‖) ^ p) ^ (1 / p) +
          (∑ x ∈ levelSphere T o n, (σ x * ‖g x‖) ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (levelSphere T o n) hp
          (fun x _ ↦ mul_nonneg (hσ.nonneg x) (norm_nonneg (f x)))
          (fun x _ ↦ mul_nonneg (hσ.nonneg x) (norm_nonneg (g x)))

/-- Subadditivity of $M_{\sigma,p}(n, \cdot)^p$ for $0 < p \le 1$:
$M_{\sigma,p}(n, f + g)^p \le M_{\sigma,p}(n, f)^p + M_{\sigma,p}(n, g)^p$. -/
theorem levelMean_rpow_add_le_of_le_one {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    (f g : V → ℂ) :
    levelMean T o σ p n (f + g) ^ p ≤
      levelMean T o σ p n f ^ p + levelMean T o σ p n g ^ p := by
  rw [levelMean_rpow T o hσ hp0 n (f + g), levelMean_rpow T o hσ hp0 n f,
    levelMean_rpow T o hσ hp0 n g, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc
    σ x ^ p * ‖(f + g) x‖ ^ p ≤ σ x ^ p * (‖f x‖ + ‖g x‖) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hp0.le)
        (Real.rpow_nonneg (hσ.nonneg x) _)
    _ ≤ σ x ^ p * (‖f x‖ ^ p + ‖g x‖ ^ p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_add_le_add_rpow (norm_nonneg (f x)) (norm_nonneg (g x)) hp0.le hp1)
        (Real.rpow_nonneg (hσ.nonneg x) _)
    _ = σ x ^ p * ‖f x‖ ^ p + σ x ^ p * ‖g x‖ ^ p := mul_add _ _ _

/-- Membership in $\mathbb{T}_{\sigma,p}$ is closed under pointwise addition for all
$p \in [0, \infty]$. -/
theorem memWeightedTreeHardy_add {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) {f g : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ p f) (hg : MemWeightedTreeHardy T o σ p g) :
    MemWeightedTreeHardy T o σ p (f + g) := by
  -- Case 1: p = 0 (finite support union)
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memWeightedTreeHardy_zero_iff] at hf hg ⊢
    refine (hf.union hg).subset fun x hx ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hx (by simp [hnot.1, hnot.2])
  -- Case 2: p = ∞ (uniform weighted triangle inequality)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff] at hf hg ⊢
    obtain ⟨Mf, hMf⟩ := hf
    obtain ⟨Mg, hMg⟩ := hg
    refine ⟨Mf + Mg, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      σ x * ‖(f + g) x‖ ≤ σ x * ‖f x‖ + σ x * ‖g x‖ := by
        simpa only [mul_add, Pi.add_apply] using
          mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (hσ.nonneg x)
      _ ≤ Mf + Mg := add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)
  -- Case 3: 0 < p < ∞ (Minkowski for 1 ≤ p, rpow-subadditivity for 0 < p < 1)
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] at hf hg ⊢
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    obtain ⟨Mf, hMf⟩ := hf
    obtain ⟨Mg, hMg⟩ := hg
    rcases le_or_gt 1 p.toReal with hp1 | hp1
    · refine ⟨Mf + Mg, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (levelMean_add_le_of_one_le T o hσ hp1 n f g).trans
        (add_le_add (hMf ⟨n, rfl⟩) (hMg ⟨n, rfl⟩))
    · refine ⟨(max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal) ^ (1 / p.toReal), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hfn : levelMean T o σ p.toReal n f ≤ max Mf 0 :=
        (hMf ⟨n, rfl⟩).trans (le_max_left _ _)
      have hgn : levelMean T o σ p.toReal n g ≤ max Mg 0 :=
        (hMg ⟨n, rfl⟩).trans (le_max_left _ _)
      have hrpow : levelMean T o σ p.toReal n (f + g) ^ p.toReal ≤
          max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal :=
        (levelMean_rpow_add_le_of_le_one T o hσ hpr hp1.le n f g).trans
          (add_le_add
            (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n f) hfn hpr.le)
            (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n g) hgn hpr.le))
      have hlhs_nn : 0 ≤ levelMean T o σ p.toReal n (f + g) ^ p.toReal :=
        Real.rpow_nonneg (levelMean_nonneg T o hσ _ n (f + g)) _
      calc
        levelMean T o σ p.toReal n (f + g)
          = (levelMean T o σ p.toReal n (f + g) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (levelMean_nonneg T o hσ _ n (f + g)),
              mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ ≤ (max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow hlhs_nn hrpow (by positivity)

end WeightedTreeHardy

/-! ### The discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ -/

/-- The discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ on a locally finite rooted tree
$(T, o)$ with positive weight $\sigma$ and exponent $p \in [0, \infty]$. -/
@[ext]
structure WeightedTreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree)
    (o : V) (σ : V → ℝ) (hσ : WeightedTreeHardy.IsWeight σ) (p : ℝ≥0∞) : Type _ where
  /-- Underlying complex-valued function on vertices. -/
  toFun : V → ℂ
  /-- Membership proof in $\mathbb{T}_{\sigma,p}$. -/
  mem_hardy' : WeightedTreeHardy.MemWeightedTreeHardy T o σ p toFun

namespace WeightedTreeHardy

/-- Unweighted discrete Hardy space $\mathbb{T}_p = \mathbb{T}_{1,p}$ on $(T, o)$. -/
abbrev TreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (p : ℝ≥0∞) :=
  WeightedTreeHardy T hT o 1 isWeight_one p

section AlgebraAPI

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞}

/-- Coercion of elements of `PaperLib.SimpleGraph.WeightedTreeHardy` to vertex functions
`V → ℂ`. -/
instance instFunLike : FunLike (WeightedTreeHardy T hT o σ hσ p) V ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Function coercion of `WeightedTreeHardy.mk f hf` equals `f`. -/
@[simp]
theorem coe_mk (f : V → ℂ) (hf : MemWeightedTreeHardy T o σ p f) :
    ⇑(WeightedTreeHardy.mk (hT := hT) (hσ := hσ) f hf) = f := by rfl

/-- Any element of `PaperLib.SimpleGraph.WeightedTreeHardy` satisfies `MemWeightedTreeHardy`. -/
theorem mem_hardy (f : WeightedTreeHardy T hT o σ hσ p) :
    MemWeightedTreeHardy T o σ p f := f.mem_hardy'

/-- Zero element of `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instZero : Zero (WeightedTreeHardy T hT o σ hσ p) where
  zero := ⟨0, memWeightedTreeHardy_zero T o σ p⟩

/-- Pointwise addition on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instAdd : Add (WeightedTreeHardy T hT o σ hσ p) where
  add f g := ⟨f + g, memWeightedTreeHardy_add T o hσ p f.mem_hardy' g.mem_hardy'⟩

/-- Pointwise negation on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instNeg : Neg (WeightedTreeHardy T hT o σ hσ p) where
  neg f := ⟨-f, memWeightedTreeHardy_neg T o σ p f.mem_hardy'⟩

/-- Pointwise subtraction on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instSub : Sub (WeightedTreeHardy T hT o σ hσ p) where
  sub f g := ⟨f - g, by
    rw [sub_eq_add_neg]
    exact memWeightedTreeHardy_add T o hσ p f.mem_hardy'
      (memWeightedTreeHardy_neg T o σ p g.mem_hardy')⟩

/-- Pointwise complex scalar multiplication on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instSMulComplex : SMul ℂ (WeightedTreeHardy T hT o σ hσ p) where
  smul c f := ⟨c • f, memWeightedTreeHardy_smul T o hσ p c f.mem_hardy'⟩

/-- Pointwise natural-number scalar multiplication on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instSMulNat : SMul ℕ (WeightedTreeHardy T hT o σ hσ p) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : V → ℂ) = (n : ℂ) • ⇑f := by ext x; simp
    rw [h]
    exact memWeightedTreeHardy_smul T o hσ p (n : ℂ) f.mem_hardy'⟩

/-- Pointwise integer scalar multiplication on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instSMulInt : SMul ℤ (WeightedTreeHardy T hT o σ hσ p) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : V → ℂ) = (n : ℂ) • ⇑f := by ext x; simp
    rw [h]
    exact memWeightedTreeHardy_smul T o hσ p (n : ℂ) f.mem_hardy'⟩

/-- Function coercion of `0 : WeightedTreeHardy T hT o σ hσ p` is `0`. -/
theorem coe_zero : ⇑(0 : WeightedTreeHardy T hT o σ hσ p) = 0 := by rfl

/-- Pointwise evaluation of `0 : WeightedTreeHardy T hT o σ hσ p`. -/
@[simp]
theorem zero_apply (x : V) : (0 : WeightedTreeHardy T hT o σ hσ p) x = 0 := by rfl

/-- Function coercion of `f + g` is `⇑f + ⇑g`. -/
theorem coe_add (f g : WeightedTreeHardy T hT o σ hσ p) : ⇑(f + g) = ⇑f + ⇑g := by rfl

/-- Pointwise evaluation of `f + g`. -/
@[simp]
theorem add_apply (f g : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (f + g) x = f x + g x := by rfl

/-- Function coercion of `-f` is `-⇑f`. -/
theorem coe_neg (f : WeightedTreeHardy T hT o σ hσ p) : ⇑(-f) = -⇑f := by rfl

/-- Pointwise evaluation of `-f`. -/
@[simp]
theorem neg_apply (f : WeightedTreeHardy T hT o σ hσ p) (x : V) : (-f) x = -f x := by rfl

/-- Function coercion of `f - g` is `⇑f - ⇑g`. -/
theorem coe_sub (f g : WeightedTreeHardy T hT o σ hσ p) : ⇑(f - g) = ⇑f - ⇑g := by rfl

/-- Pointwise evaluation of `f - g`. -/
@[simp]
theorem sub_apply (f g : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (f - g) x = f x - g x := by rfl

/-- Function coercion of `c • f` is `c • ⇑f`. -/
theorem coe_smul (c : ℂ) (f : WeightedTreeHardy T hT o σ hσ p) :
    ⇑(c • f) = c • ⇑f := by rfl

/-- Pointwise evaluation of `c • f`. -/
@[simp]
theorem smul_apply (c : ℂ) (f : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (c • f) x = c * f x := by rfl

/-- Additive commutative group structure on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instAddCommGroup : AddCommGroup (WeightedTreeHardy T hT o σ hσ p) :=
  DFunLike.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector-space structure on `PaperLib.SimpleGraph.WeightedTreeHardy`. -/
instance instModuleComplex : Module ℂ (WeightedTreeHardy T hT o σ hσ p) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, by rfl⟩, fun _ _ ↦ by rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ by rfl

end AlgebraAPI

/-! ### Non-degenerate witness on the binary homogeneous tree -/

example (p : ℝ≥0∞) :
    let T := _root_.SimpleGraph.homogeneousTree 2
    let hT := _root_.SimpleGraph.isTree_homogeneousTree 2
    let o := _root_.SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)
    let σ : _root_.SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2) → ℝ :=
      fun v ↦ (v.1.length + 1 : ℝ)
    have hσ : IsWeight σ := isWeight_iff.mpr fun v ↦ by positivity
    let f : _root_.SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2) → ℂ :=
      fun v ↦ if v = o then 1 else 0
    have hf : MemWeightedTreeHardy T o σ p f := by
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [memWeightedTreeHardy_zero_iff]
        exact (Set.finite_singleton o).subset fun x hx ↦
          Set.mem_singleton_iff.mpr (by_contra fun hne ↦ hx (by simp [f, hne]))
      rcases eq_or_ne p ∞ with rfl | hp_top
      · rw [memWeightedTreeHardy_top_iff]
        refine ⟨σ o, ?_⟩
        rintro _ ⟨x, rfl⟩
        by_cases hx : x = o
        · subst hx; simp [f]
        · simpa [f, hx] using hσ.nonneg o
      · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top]
        refine ⟨levelMean T o σ p.toReal 0 f, ?_⟩
        rintro _ ⟨n, rfl⟩
        rcases eq_or_ne n 0 with rfl | hn
        · exact le_rfl
        · have hzero : levelMean T o σ p.toReal n f = 0 := by
            have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
            rw [levelMean_def]
            have hsum : ∑ x ∈ levelSphere T o n, σ x ^ p.toReal * ‖f x‖ ^ p.toReal = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hne : x ≠ o := by
                intro hxo
                subst hxo
                have hx0 : T.dist o o = n := (mem_levelSphere hT o n).mp hx
                simp at hx0
                exact hn hx0.symm
              simp [f, hne, Real.zero_rpow hpr.ne']
            rw [hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
          dsimp only
          rw [hzero]
          exact levelMean_nonneg T o hσ p.toReal 0 f
    let F : WeightedTreeHardy T hT o σ hσ p := ⟨f, hf⟩
    F ≠ 0 ∧ 0 < levelSphereCard T o 1 := by
  classical
  intro T hT o σ hσ f hf F
  have : Infinite (_root_.SimpleGraph.SphericallySymmetricVertex fun _ ↦ 2) :=
    _root_.SimpleGraph.infinite_sphericallySymmetricVertex_of_pos fun _ ↦ by norm_num
  refine ⟨?_, levelSphereCard_pos hT o 1⟩
  intro hF0
  have h1 : F o = (0 : WeightedTreeHardy T hT o σ hσ p) o := congrArg (fun g ↦ g o) hF0
  simp [F, f] at h1

end WeightedTreeHardy

end PaperLib.SimpleGraph
