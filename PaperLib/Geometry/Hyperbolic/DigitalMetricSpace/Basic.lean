/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Digital Images and Digital Metric Spaces

Foundational properties for digital metric spaces `(X, d, κ)` built on digital images
`SimpleGraph.DigitalImage` and integer lattices `ℤ^n` (`Fin n → ℤ`) equipped with canonical
`ℓ_p` metrics (`1 ≤ p ≤ ∞`) induced from `PiLp p (fun _ : Fin n ↦ ℝ)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Metric.DigitalMetricSpace`,
  `PaperLib.Metric.DigitalMetricSpace.ofDigitalImage`: a metric space equipped with a symmetric
  irreflexive graph adjacency, and its construction from any `SimpleGraph.DigitalImage n`.
- `PaperLib.Metric.toPiLpReal`: canonical injective additive embedding of `ℤ^n` into
  `PiLp p (fun _ : Fin n ↦ ℝ)`.
- `PaperLib.Metric.lpLatticeMetric`, `PaperLib.Metric.euclideanLatticeMetric`: canonical `ℓ_p` and
  Euclidean (`ℓ_2`) metrics on `ℤ^n` induced from `PiLp`.

## Main results

- `PaperLib.Metric.DigitalMetricSpace.ofDigitalImage_adj`,
  `PaperLib.Metric.toPiLpReal_zero`, `PaperLib.Metric.toPiLpReal_neg`,
  `PaperLib.Metric.toPiLpReal_add`, `PaperLib.Metric.toPiLpReal_sub`,
  `PaperLib.Metric.toPiLpReal_injective`, `PaperLib.Metric.dist_lpLatticeMetric`,
  `PaperLib.Metric.dist_euclideanLatticeMetric_one`: adjacency agreement, linearity and
  injectivity of `toPiLpReal`, and 1D Euclidean lattice distance formula.
- `PaperLib.Metric.abs_sub_le_lpLattice_dist`,
  `PaperLib.Metric.lpLattice_one_le_dist_of_ne`,
  `PaperLib.Metric.lpLattice_eq_of_dist_lt_one`,
  `PaperLib.Metric.lpLattice_dist_eq_sub_zero`: coordinatewise distance bounds, uniform
  discreteness (`1 ≤ dist x y` for `x ≠ y`), and translation invariance.
- `PaperLib.Metric.lpLattice_discreteTopology`, `PaperLib.Metric.lpLattice_isClosed`,
  `PaperLib.Metric.lpLattice_completeSpace_univ`, `PaperLib.Metric.lpLattice_completeSpace`,
  `PaperLib.Metric.exists_min_pos_lpLattice_dist`: discreteness, closedness of all subsets,
  completeness of `ℤ^n` and arbitrary subsets `X ⊆ ℤ^n`, and attainment of the minimum positive
  `ℓ_p` distance on subsets with at least two distinct points.
- `PaperLib.Combinatorics.Grid.cuAdjGraph_one_one_adj_iff`: 1D `c₁`-adjacency characterization
  `|x 0 - y 0| = 1`.

## References

* [R. Engelking, *General Topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6, Ch.
  4, ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ, Ch.
  2 & 7, ISBN 0-13-181629-2.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1,
  doi:10.1007/978-3-662-70107-2.

## Tags

digital metric space, digital image, integer lattice, Lp metric, uniform discreteness
-/

public section

namespace PaperLib

namespace Metric

open scoped ENNReal

/-- A digital metric space `(X, d, κ)` consists of a metric space `(X, d)` together with a
symmetric irreflexive adjacency relation `κ : SimpleGraph X`. -/
@[ext]
structure DigitalMetricSpace (X : Type*) [MetricSpace X] where
  /-- The symmetric irreflexive adjacency relation on `X`. -/
  adj : SimpleGraph X

instance instInhabitedDigitalMetricSpace (X : Type*) [MetricSpace X] :
    Inhabited (DigitalMetricSpace X) :=
  ⟨⟨⊥⟩⟩

/-- Construct a `PaperLib.Metric.DigitalMetricSpace` from a `SimpleGraph.DigitalImage n` and a
metric on `Fin n → ℤ`. -/
@[expose]
def DigitalMetricSpace.ofDigitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    (m : MetricSpace (Fin n → ℤ)) :
    @DigitalMetricSpace I.carrier (@Subtype.metricSpace _ _ m) :=
  ⟨I.adj⟩

/-- Adjacency of `PaperLib.Metric.DigitalMetricSpace.ofDigitalImage I m` agrees with `I.adj`. -/
@[simp]
lemma DigitalMetricSpace.ofDigitalImage_adj {n : ℕ} (I : SimpleGraph.DigitalImage n)
    (m : MetricSpace (Fin n → ℤ)) :
    (DigitalMetricSpace.ofDigitalImage I m).adj = I.adj :=
  rfl

/-- Canonical embedding of `ℤ^n` into `PiLp p (fun _ : Fin n ↦ ℝ)`. -/
@[expose]
def toPiLpReal (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) : PiLp p (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ (x i : ℝ))

/-- Definitional unfolding of `PaperLib.Metric.toPiLpReal`. -/
lemma toPiLpReal_def (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) :
    toPiLpReal n p x = WithLp.toLp p (fun i ↦ (x i : ℝ)) :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.Metric.toPiLpReal`. -/
@[simp]
lemma toPiLpReal_ofLp_apply (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) (i : Fin n) :
    (toPiLpReal n p x).ofLp i = (x i : ℝ) :=
  rfl

/-- `PaperLib.Metric.toPiLpReal` sends `0` to `0`. -/
@[simp]
lemma toPiLpReal_zero (n : ℕ) (p : ℝ≥0∞) : toPiLpReal n p 0 = 0 := by
  ext i
  simp

/-- `PaperLib.Metric.toPiLpReal` preserves negation. -/
@[simp]
lemma toPiLpReal_neg (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) :
    toPiLpReal n p (-x) = -toPiLpReal n p x := by
  ext i
  simp

/-- `PaperLib.Metric.toPiLpReal` preserves addition. -/
@[simp]
lemma toPiLpReal_add (n : ℕ) (p : ℝ≥0∞) (x y : Fin n → ℤ) :
    toPiLpReal n p (x + y) = toPiLpReal n p x + toPiLpReal n p y := by
  ext i
  simp

/-- `PaperLib.Metric.toPiLpReal` preserves subtraction. -/
@[simp]
lemma toPiLpReal_sub (n : ℕ) (p : ℝ≥0∞) (x y : Fin n → ℤ) :
    toPiLpReal n p (x - y) = toPiLpReal n p x - toPiLpReal n p y := by
  ext i
  simp

/-- The canonical embedding `PaperLib.Metric.toPiLpReal n p` from `Fin n → ℤ` into
`PiLp p (fun _ : Fin n ↦ ℝ)` is injective. -/
lemma toPiLpReal_injective (n : ℕ) (p : ℝ≥0∞) : Function.Injective (toPiLpReal n p) := by
  intro x y h
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := congr_fun (congr_arg WithLp.ofLp h) i
  exact Int.cast_injective hi

/-- The canonical `ℓ_p` metric space structure on `ℤ^n` induced from
`PiLp p (fun _ : Fin n ↦ ℝ)` for `1 ≤ p ≤ ∞`. -/
@[expose, instance_reducible]
noncomputable def lpLatticeMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MetricSpace (Fin n → ℤ) :=
  MetricSpace.induced (toPiLpReal n p) (toPiLpReal_injective n p) inferInstance

/-- The canonical Euclidean (`ℓ_2`) metric space structure on `ℤ^n`. -/
noncomputable abbrev euclideanLatticeMetric (n : ℕ) : MetricSpace (Fin n → ℤ) :=
  @lpLatticeMetric n 2 ⟨by norm_num⟩

/-- Distance under `PaperLib.Metric.lpLatticeMetric n p` agrees with `PiLp` distance. -/
@[simp]
lemma dist_lpLatticeMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Fin n → ℤ) :
    @dist _ (lpLatticeMetric n p).toDist x y = dist (toPiLpReal n p x) (toPiLpReal n p y) :=
  rfl

/-- In dimension `1`, the Euclidean lattice distance equals `|x 0 - y 0|`. -/
lemma dist_euclideanLatticeMetric_one (x y : Fin 1 → ℤ) :
    @dist _ (euclideanLatticeMetric 1).toDist x y = |(x 0 : ℝ) - (y 0 : ℝ)| := by
  rw [dist_lpLatticeMetric, PiLp.dist_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.dist_eq,
    toPiLpReal_ofLp_apply, sq_abs, Finset.sum_singleton]
  exact Real.sqrt_sq_eq_abs _

/-- Coordinate difference bound by `ℓ_p` distance on `ℤ^n` for `1 ≤ p ≤ ∞`. -/
lemma abs_sub_le_lpLattice_dist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : Fin n → ℤ) (i : Fin n) :
    |(x i : ℝ) - (y i : ℝ)| ≤ @dist _ (lpLatticeMetric n p).toDist x y := by
  rw [dist_lpLatticeMetric]
  have h1 : ‖(toPiLpReal n p x - toPiLpReal n p y) i‖ ≤
      ‖toPiLpReal n p x - toPiLpReal n p y‖ :=
    PiLp.norm_apply_le (toPiLpReal n p x - toPiLpReal n p y) i
  simpa [dist_eq_norm, Real.norm_eq_abs] using h1

/-- Distinct points of `ℤ^n` have `ℓ_p` distance at least `1` for every `1 ≤ p ≤ ∞`. -/
lemma lpLattice_one_le_dist_of_ne {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : Fin n → ℤ} (hxy : x ≠ y) :
    (1 : ℝ) ≤ @dist _ (lpLatticeMetric n p).toDist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have h1 : (1 : ℤ) ≤ |x i - y i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h2 : (1 : ℝ) ≤ |(x i : ℝ) - (y i : ℝ)| := by exact_mod_cast h1
  exact h2.trans (abs_sub_le_lpLattice_dist x y i)

/-- Any two points of `ℤ^n` at `ℓ_p` distance strictly less than `1` are equal. -/
lemma lpLattice_eq_of_dist_lt_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : Fin n → ℤ} (hd : @dist _ (lpLatticeMetric n p).toDist x y < 1) :
    x = y := by
  by_contra hne
  linarith [lpLattice_one_le_dist_of_ne (p := p) hne]

/-- The `ℓ_p` metric topology on `ℤ^n` (`1 ≤ p ≤ ∞`) is discrete. -/
lemma lpLattice_discreteTopology {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @DiscreteTopology (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace := by
  refine (@discreteTopology_iff_isOpen_singleton (Fin n → ℤ)
    (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace).mpr fun x ↦ ?_
  have hball : @_root_.Metric.ball (Fin n → ℤ) (lpLatticeMetric n p).toPseudoMetricSpace x 1 =
      {x} := by
    ext y
    simp only [@_root_.Metric.mem_ball _ (lpLatticeMetric n p).toPseudoMetricSpace,
      Set.mem_singleton_iff]
    exact ⟨fun hd ↦ lpLattice_eq_of_dist_lt_one (p := p) hd, fun h ↦ by
      rw [h, @dist_self _ (lpLatticeMetric n p).toPseudoMetricSpace]
      exact zero_lt_one⟩
  rw [← hball]
  exact @_root_.Metric.isOpen_ball (Fin n → ℤ) (lpLatticeMetric n p).toPseudoMetricSpace x 1

/-- Every subset `S ⊆ ℤ^n` is closed under any `ℓ_p` metric (`1 ≤ p ≤ ∞`) since the metric space
is uniformly discrete. -/
lemma lpLattice_isClosed {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (Fin n → ℤ)) :
    @IsClosed (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace S :=
  @isClosed_discrete (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace
    (lpLattice_discreteTopology p) S

/-- The ambient lattice `ℤ^n` is complete under any `ℓ_p` metric (`1 ≤ p ≤ ∞`). -/
lemma lpLattice_completeSpace_univ {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @CompleteSpace (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace := by
  refine @_root_.Metric.complete_of_cauchySeq_tendsto (Fin n → ℤ)
    (lpLatticeMetric n p).toPseudoMetricSpace fun u hu ↦ ?_
  rcases (@_root_.Metric.cauchySeq_iff (Fin n → ℤ) _
    (lpLatticeMetric n p).toPseudoMetricSpace).mp hu 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨u N, (@_root_.Metric.tendsto_atTop (Fin n → ℤ) ℕ
    (lpLatticeMetric n p).toPseudoMetricSpace _ _ _).mpr fun ε hε ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  rw [lpLattice_eq_of_dist_lt_one (p := p) (hN k hk N le_rfl),
    @dist_self _ (lpLatticeMetric n p).toPseudoMetricSpace]
  exact hε

/-- Every subset `X ⊆ ℤ^n` is complete under the `ℓ_p` metric (`1 ≤ p ≤ ∞`). -/
lemma lpLattice_completeSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (Fin n → ℤ)) :
    @CompleteSpace X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toUniformSpace :=
  @IsClosed.completeSpace_coe _ (lpLatticeMetric n p).toUniformSpace
    (lpLattice_completeSpace_univ p) X (lpLattice_isClosed p X)

/-- Translation invariance of the `ℓ_p` distance on `ℤ^n`. -/
lemma lpLattice_dist_eq_sub_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : Fin n → ℤ) :
    @dist _ (lpLatticeMetric n p).toDist x y =
      @dist _ (lpLatticeMetric n p).toDist (x - y) 0 := by
  rw [dist_lpLatticeMetric, dist_lpLatticeMetric, toPiLpReal_sub, toPiLpReal_zero,
    dist_eq_norm, dist_eq_norm, sub_zero]

private lemma mem_box_of_lpLattice_dist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : Fin n → ℤ} {R : ℝ}
    (hdR : @dist _ (lpLatticeMetric n p).toDist x y ≤ R) :
    x - y ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌈R⌉₊ : ℤ)) (⌈R⌉₊ : ℤ) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have habs_real : |(x i : ℝ) - (y i : ℝ)| ≤ R := (abs_sub_le_lpLattice_dist x y i).trans hdR
  have habs_cast : ((|x i - y i| : ℤ) : ℝ) ≤ (⌈R⌉₊ : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub]
    exact habs_real.trans (Nat.le_ceil R)
  exact_mod_cast habs_cast

/-- If `X ⊆ ℤ^n` has at least two distinct points and `d` is any `ℓ_p` metric (`1 ≤ p ≤ ∞`),
then the set of distances between distinct points of `X` attains a positive minimum. -/
theorem exists_min_pos_lpLattice_dist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    ∃ u₀ v₀ : X, u₀ ≠ v₀ ∧
      0 < @dist X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist u₀ v₀ ∧
      ∀ x y : X, x ≠ y →
        @dist X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist u₀ v₀ ≤
          @dist X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist x y := by
  let m : MetricSpace X := @Subtype.metricSpace _ _ (lpLatticeMetric n p)
  rcases hX with ⟨a, b, hab⟩
  -- Step 1: Restrict to distinct pairs with distance at most `R := dist a b`, whose
  -- difference vectors lie in the finite integer box `[-⌈R⌉₊, ⌈R⌉₊]^n`.
  set R : ℝ := @dist _ m.toDist a b
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌈R⌉₊ : ℤ)) (⌈R⌉₊ : ℤ)
  let candDists : Finset ℝ := box.image fun z ↦ @dist _ (lpLatticeMetric n p).toDist z 0
  let S : Set ℝ :=
    {d : ℝ | ∃ x y : X, x ≠ y ∧ @dist _ m.toDist x y ≤ R ∧ @dist _ m.toDist x y = d}
  have hS_sub : S ⊆ (candDists : Set ℝ) := by
    rintro d ⟨x, y, _, hdR, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨x.1 - y.1, mem_box_of_lpLattice_dist_le hdR, (lpLattice_dist_eq_sub_zero x.1 y.1).symm⟩
  -- Step 2: By finiteness and nonemptiness, `S` attains a minimum at some distinct `(u₀, v₀)`.
  have hS_fin : S.Finite := candDists.finite_toSet.subset hS_sub
  have hS_ne : S.Nonempty := ⟨R, a, b, hab, le_rfl, rfl⟩
  have hmem : hS_fin.toFinset.min' (hS_fin.toFinset_nonempty.mpr hS_ne) ∈ S := by
    rw [← Set.Finite.mem_toFinset]
    exact Finset.min'_mem _ _
  rcases hmem with ⟨u₀, v₀, huv, _, hmin_eq⟩
  -- Step 3: Positivity follows from `1 ≤ dist u₀ v₀` and global minimality by splitting at `R`.
  refine ⟨u₀, v₀, huv, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ @dist _ m.toDist u₀ v₀ :=
      lpLattice_one_le_dist_of_ne (p := p) (Subtype.coe_ne_coe.mpr huv)
    exact lt_of_lt_of_le zero_lt_one h1
  · intro x y hxy
    by_cases hle : @dist _ m.toDist x y ≤ R
    · have hmem' : @dist _ m.toDist x y ∈ hS_fin.toFinset :=
        hS_fin.mem_toFinset.mpr ⟨x, y, hxy, hle, rfl⟩
      rw [hmin_eq]
      exact Finset.min'_le _ _ hmem'
    · push Not at hle
      have hu₀_le : @dist _ m.toDist u₀ v₀ ≤ R := by
        have hmem_a : R ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨a, b, hab, le_rfl, rfl⟩
        rw [hmin_eq]
        exact Finset.min'_le _ _ hmem_a
      exact hu₀_le.trans hle.le

end Metric

namespace Combinatorics.Grid

section

open _root_.Combinatorics.Grid (cuAdjGraph cuAdjGraph_one_eq_intLatticeGraph)

/-- In dimension `1`, `c₁`-adjacency holds if and only if `|x 0 - y 0| = 1`. -/
lemma cuAdjGraph_one_one_adj_iff (x y : Fin 1 → ℤ) :
    (cuAdjGraph 1 1).Adj x y ↔ |x 0 - y 0| = 1 := by
  rw [cuAdjGraph_one_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one]

end

end Combinatorics.Grid

end PaperLib
