module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import PaperLib.Geometry.MetricMagnitude.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous Metric Spaces, Metric Joins, and Distance Generating Functions

This module develops the metric-magnitude theory of homogeneous metric spaces, metric joins of
spaces of diameter at most $2$, equidistant finite metric spaces $X_r^n$, and the normalized
distance generating function $N_X(q) = |X|^{-1} \sum_{x' \in X} q^{d(x, x')}$:

1. **Homogeneous metric spaces (`Metric.IsHomogeneous`)**: transitivity of self-isometries
   `X ≃ᵢ X`, invariance of radial distance sums `Metric.IsHomogeneous.sum_eq`, isometric
   functoriality `Metric.graphIsoIsometryEquiv` and `Metric.IsHomogeneous.of_isVertexTransitive`
   for connected vertex-transitive simple graphs (`Metric.isVertexTransitive_completeGraph`,
   `Metric.isVertexTransitive_cycleGraph`, `Metric.isVertexTransitive_mulCayley`), and the
   non-homogeneous three-point witness `Metric.not_isHomogeneous_zero_one_three`.
2. **Metric join of diameter-at-most-two spaces (`Metric.MetricJoin`)**: disjoint-union wrapper
   avoiding diamonds with `Sum`, explicit `Metric.metricSpaceMetricJoin` and `[Fact ...]` instance
   `Metric.instMetricSpaceMetricJoin`, `@[simp, grind =]` distance evaluations across all four
   summand combinations, diameter-two permanence `Metric.MetricJoin.dist_le_two`, and isometric
   inclusions `Metric.MetricJoin.isometry_inl`, `Metric.MetricJoin.isometry_inr`.
3. **Equidistant metric spaces (`Metric.EquidistantSpace`)**: the $n$-point space $X_r^n$ with
   pairwise distance $r > 0$, homogeneity `Metric.isHomogeneous_equidistantSpace`, diameter bound
   `Metric.dist_le_two_equidistantSpace`, and the explicit isometric equivalence
   `Metric.metricJoinEquidistantTwoIsoCompleteBipartite` identifying
   $X_2^m * X_2^n \simeq_i K_{m, n}$.
4. **Normalized distance generating function, Lagrange's identity, Speyer's formula, and the
   homogeneous join magnitude formula**: `Metric.avgDistGenFun`, first and second derivatives on
   $(0, \infty)$ and at $q = 1$, `Metric.lagrange_identity`, `Metric.avgDistGenFun_lagrange_eq`,
   strict positivity `Metric.avgDistGenFun_lagrange_pos` for $|X| > 1$, Speyer's real-scale
   weighting and magnitude formulas (`Metric.isWeightingVector_homogeneous`,
   `Metric.metricMagnitude_of_isHomogeneous`,
   `Metric.hasSmallScaleMagnitudeLimit_one_of_isHomogeneous`), and the homogeneous join weighting
   and magnitude formulas (`Metric.metricJoinWeighting`, `Metric.isWeightingVector_metricJoin`,
   `Metric.metricMagnitude_metricJoin_eq`).

## Main declarations

* `Metric.IsHomogeneous`, `Metric.isHomogeneous_def`, `Metric.isHomogeneous_iff`,
  `Metric.IsHomogeneous.of_isometryEquiv`, `Metric.IsHomogeneous.iff_of_isometryEquiv`,
  `Metric.IsHomogeneous.sum_eq`.
* `Metric.graphIsoIsometryEquiv`, `Metric.IsHomogeneous.of_isVertexTransitive`,
  `Metric.isVertexTransitive_completeGraph`, `Metric.isVertexTransitive_cycleGraph`,
  `Metric.connected_cycleGraph`, `Metric.isVertexTransitive_mulCayley`,
  `Metric.isHomogeneous_completeGraph`, `Metric.isHomogeneous_cycleGraph`,
  `Metric.isHomogeneous_mulCayley`, `Metric.not_isHomogeneous_zero_one_three`.
* `Metric.MetricJoin`, `Metric.MetricJoin.inl`, `Metric.MetricJoin.inr`,
  `Metric.MetricJoin.toSumEquiv`, `Metric.card_metricJoin`, `Metric.metricSpaceMetricJoin`,
  `Metric.instMetricSpaceMetricJoin`, `Metric.MetricJoin.dist_inl_inl`,
  `Metric.MetricJoin.dist_inr_inr`, `Metric.MetricJoin.dist_inl_inr`,
  `Metric.MetricJoin.dist_inr_inl`, `Metric.MetricJoin.dist_le_two`,
  `Metric.MetricJoin.isometry_inl`, `Metric.MetricJoin.isometry_inr`.
* `Metric.EquidistantSpace`, `Metric.card_equidistantSpace`, `Metric.metricSpaceEquidistantSpace`,
  `Metric.instMetricSpaceEquidistantSpace`, `Metric.dist_equidistantSpace`,
  `Metric.isHomogeneous_equidistantSpace`, `Metric.dist_le_two_equidistantSpace`,
  `Metric.connected_completeBipartiteGraph`,
  `Metric.metricJoinEquidistantTwoIsoCompleteBipartite`.
* `Metric.avgDistGenFun`, `Metric.avgDistGenFun_def`, `Metric.avgDistGenFun_eq_of_isHomogeneous`,
  `Metric.avgDistGenFun_one`, `Metric.avgDistGenFun_pos`, `Metric.avgDistGenFun_equidistantSpace`,
  `Metric.hasDerivAt_avgDistGenFun`, `Metric.deriv_avgDistGenFun`,
  `Metric.hasDerivAt_deriv_avgDistGenFun`, `Metric.deriv_avgDistGenFun_one`,
  `Metric.deriv_deriv_avgDistGenFun_one`.
* `Metric.lagrange_identity`, `Metric.lagrange_identity_offDiag`,
  `Metric.avgDistGenFun_lagrange_eq`, `Metric.avgDistGenFun_lagrange_pos`,
  `Metric.avgDistGenFun_lagrange_eq_zero_of_subsingleton`.
* `Metric.isWeightingVector_homogeneous`, `Metric.avgDistGenFun_ne_zero_of_isUnit`,
  `Metric.metricMagnitude_of_isHomogeneous`, `Metric.magnitude_similarityMatrix_of_isHomogeneous`,
  `Metric.hasSmallScaleMagnitudeLimit_one_of_isHomogeneous`,
  `Metric.smallScaleMagnitudeLimit_eq_one_of_isHomogeneous`.
* `Metric.metricJoinWeighting`, `Metric.isWeightingVector_metricJoin`,
  `Metric.avgDistGenFun_mul_sub_sq_ne_zero_of_isUnit`, `Metric.metricMagnitude_metricJoin_eq`,
  `Metric.magnitude_similarityMatrix_metricJoin_eq`.
-/

@[expose] public section

open PaperLib

open Filter Set
open scoped Topology

namespace Metric

/-! ### 1. Homogeneous metric spaces and vertex-transitive graph bridges -/

section Homogeneous

/-- A pseudo-metric space `X` is *homogeneous* if its group of self-isometries `X ≃ᵢ X` acts
transitively on `X`. -/
def IsHomogeneous (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ f : X ≃ᵢ X, f x = y

/-- Definitional equality for `Metric.IsHomogeneous`. -/
theorem isHomogeneous_def (X : Type*) [PseudoMetricSpace X] :
    IsHomogeneous X = ∀ x y : X, ∃ f : X ≃ᵢ X, f x = y := rfl

/-- Logical characterization of `Metric.IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {X : Type*} [PseudoMetricSpace X] :
    IsHomogeneous X ↔ ∀ x y : X, ∃ f : X ≃ᵢ X, f x = y := Iff.rfl

/-- Every subsingleton pseudo-metric space is homogeneous via the identity isometry. -/
theorem isHomogeneous_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    IsHomogeneous X :=
  fun _ _ ↦ ⟨IsometryEquiv.refl X, Subsingleton.elim _ _⟩

/-- Homogeneity transports forward along an isometric equivalence `e : X ≃ᵢ Y`. -/
theorem IsHomogeneous.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : IsHomogeneous X) (e : X ≃ᵢ Y) : IsHomogeneous Y := by
  rw [isHomogeneous_iff]
  intro y₁ y₂
  obtain ⟨f, hf⟩ := isHomogeneous_iff.mp hX (e.symm y₁) (e.symm y₂)
  exact ⟨e.symm.trans (f.trans e), by simp [hf]⟩

/-- Isometric equivalences preserve `Metric.IsHomogeneous`. -/
theorem IsHomogeneous.iff_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsHomogeneous X ↔ IsHomogeneous Y :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

/-- On a finite homogeneous pseudo-metric space `X`, the sum `∑ x' : X, φ (dist x x')` is
independent of the basepoint `x : X`. -/
theorem IsHomogeneous.sum_eq {X β : Type*} [PseudoMetricSpace X] [Fintype X] [AddCommMonoid β]
    (hX : IsHomogeneous X) (φ : ℝ → β) (x y : X) :
    ∑ x' : X, φ (dist x x') = ∑ x' : X, φ (dist y x') := by
  obtain ⟨f, rfl⟩ := isHomogeneous_iff.mp hX x y
  rw [← f.toEquiv.sum_comp (fun y' ↦ φ (dist (f x) y'))]
  exact Finset.sum_congr rfl fun x' _ ↦ by simp [f.dist_eq]

/-- Any graph isomorphism `φ : G ≃g H` between connected simple graphs induces an isometric
equivalence `G.WithGraphDist ≃ᵢ H.WithGraphDist` with respect to shortest-walk distance. -/
noncomputable def graphIsoIsometryEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fact G.Connected] [Fact H.Connected] (φ : G ≃g H) :
    G.WithGraphDist ≃ᵢ H.WithGraphDist where
  toEquiv :=
    { toFun := fun x ↦ .ofVert (φ x.toVert)
      invFun := fun y ↦ .ofVert (φ.symm y.toVert)
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp [SimpleGraph.realDist_def, φ.dist_eq]

/-- Underlying vertex action of `Metric.graphIsoIsometryEquiv`. -/
@[simp, grind =]
theorem graphIsoIsometryEquiv_toVert {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fact G.Connected] [Fact H.Connected] (φ : G ≃g H) (x : G.WithGraphDist) :
    (graphIsoIsometryEquiv φ x).toVert = φ x.toVert := rfl

/-- Underlying vertex action of `(Metric.graphIsoIsometryEquiv φ).symm`. -/
@[simp, grind =]
theorem graphIsoIsometryEquiv_symm_toVert {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fact G.Connected] [Fact H.Connected] (φ : G ≃g H) (y : H.WithGraphDist) :
    ((graphIsoIsometryEquiv φ).symm y).toVert = φ.symm y.toVert := rfl

/-- Every connected vertex-transitive simple graph `G` defines a homogeneous edge-path metric space
`G.WithGraphDist`. -/
theorem IsHomogeneous.of_isVertexTransitive {V : Type*} {G : SimpleGraph V} [Fact G.Connected]
    (hvt : G.IsVertexTransitive) : IsHomogeneous G.WithGraphDist := by
  rw [isHomogeneous_iff]
  intro x y
  obtain ⟨φ, hφ⟩ := SimpleGraph.isVertexTransitive_iff.mp hvt x.toVert y.toVert
  exact ⟨graphIsoIsometryEquiv φ, SimpleGraph.WithGraphDist.ext hφ⟩

/-- Every complete graph `⊤ : SimpleGraph V` is vertex-transitive. -/
theorem isVertexTransitive_completeGraph (V : Type*) :
    (⊤ : SimpleGraph V).IsVertexTransitive := by
  classical
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  refine ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := ?_ }, Equiv.swap_apply_left u v⟩
  intro a b; simp [(Equiv.swap u v).injective.eq_iff]

/-- Every cycle graph `SimpleGraph.cycleGraph n` is vertex-transitive (for all `n : ℕ`, and in
particular for `3 ≤ n`). -/
theorem isVertexTransitive_cycleGraph (n : ℕ) :
    (SimpleGraph.cycleGraph n).IsVertexTransitive := by
  cases n with
  | zero => rw [SimpleGraph.isVertexTransitive_iff]; intro u; exact u.elim0
  | succ m =>
    rw [SimpleGraph.cycleGraph_eq_circulantGraph m]
    exact SimpleGraph.circulantGraph_isVertexTransitive {1}

/-- Every cycle graph `SimpleGraph.cycleGraph n` on `n ≥ 1` vertices (in particular for `3 ≤ n`)
is connected. -/
theorem connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact SimpleGraph.connected_cycleGraph_add_one

/-- Every multiplicative Cayley graph `SimpleGraph.mulCayley s` over a group `G` is
vertex-transitive via left translations `g ↦ (v * u⁻¹) * g`. -/
theorem isVertexTransitive_mulCayley {G : Type*} [Group G] (s : Set G) :
    (SimpleGraph.mulCayley s).IsVertexTransitive :=
  SimpleGraph.mulCayley_isVertexTransitive s

/-- Canonical `Fact` connectedness instance for a nonempty complete graph. -/
instance instFactConnectedCompleteGraph (V : Type*) [Nonempty V] :
    Fact (⊤ : SimpleGraph V).Connected := ⟨SimpleGraph.connected_top⟩

/-- Canonical `Fact` connectedness instance for `SimpleGraph.cycleGraph n` when `[NeZero n]`. -/
instance instFactConnectedCycleGraph (n : ℕ) [NeZero n] :
    Fact (SimpleGraph.cycleGraph n).Connected := ⟨connected_cycleGraph NeZero.one_le⟩

/-- Every nonempty complete graph `(⊤ : SimpleGraph V)` has homogeneous edge-path metric space. -/
theorem isHomogeneous_completeGraph (V : Type*) [Nonempty V] :
    IsHomogeneous (⊤ : SimpleGraph V).WithGraphDist :=
  IsHomogeneous.of_isVertexTransitive (isVertexTransitive_completeGraph V)

/-- Every cycle graph `SimpleGraph.cycleGraph n` with `[NeZero n]` (in particular for `3 ≤ n`)
has homogeneous edge-path metric space. -/
theorem isHomogeneous_cycleGraph (n : ℕ) [NeZero n] :
    IsHomogeneous (SimpleGraph.cycleGraph n).WithGraphDist :=
  IsHomogeneous.of_isVertexTransitive (isVertexTransitive_cycleGraph n)

/-- Every connected multiplicative Cayley graph `SimpleGraph.mulCayley s` has homogeneous edge-path
metric space. -/
theorem isHomogeneous_mulCayley {G : Type*} [Group G] (s : Set G)
    [Fact (SimpleGraph.mulCayley s).Connected] :
    IsHomogeneous (SimpleGraph.mulCayley s).WithGraphDist :=
  IsHomogeneous.of_isVertexTransitive (isVertexTransitive_mulCayley s)

/-- Negative witness: the three-point Euclidean subspace `{0, 1, 3} ⊂ ℝ` is not homogeneous
(its distance row-sums at `0` and `1` are `4` and `3`, respectively). -/
theorem not_isHomogeneous_zero_one_three :
    ¬ IsHomogeneous (↥({0, 1, 3} : Finset ℝ)) := by
  intro h
  let S : Finset ℝ := {0, 1, 3}
  let p0 : ↥S := ⟨0, by simp [S]⟩
  let p1 : ↥S := ⟨1, by simp [S]⟩
  have hsum : (∑ x' : ↥S, dist p0 x') = ∑ x' : ↥S, dist p1 x' := h.sum_eq id p0 p1
  have h0 : (∑ x' : ↥S, dist p0 x') = 4 := by
    rw [Finset.univ_eq_attach]
    simp only [Subtype.dist_eq, p0]
    rw [S.sum_attach (fun x ↦ dist (0 : ℝ) x)]
    simp only [S, Real.dist_eq]
    norm_num
  have h1 : (∑ x' : ↥S, dist p1 x') = 3 := by
    rw [Finset.univ_eq_attach]
    simp only [Subtype.dist_eq, p1]
    rw [S.sum_attach (fun x ↦ dist (1 : ℝ) x)]
    simp only [S, Real.dist_eq]
    norm_num
  linarith

end Homogeneous

/-! ### 2. Metric join of metric spaces of diameter at most `2` -/

section MetricJoin

/-- Disjoint union wrapper for the *metric join* $X * Y$ of two metric spaces of diameter at most
$2$, keeping intra-part distances in $X$ and $Y$ while setting all cross-part distances to $1$. -/
@[ext]
structure MetricJoin (X Y : Type*) where
  /-- Underlying point in the disjoint union `X ⊕ Y`. -/
  toSum : X ⊕ Y

namespace MetricJoin

variable {X Y : Type*}

/-- Left canonical inclusion `X → MetricJoin X Y`. -/
def inl (x : X) : MetricJoin X Y := ⟨Sum.inl x⟩

/-- Right canonical inclusion `Y → MetricJoin X Y`. -/
def inr (y : Y) : MetricJoin X Y := ⟨Sum.inr y⟩

/-- Underlying sum value of `MetricJoin.inl x`. -/
@[simp, grind =] theorem toSum_inl (x : X) : (inl x : MetricJoin X Y).toSum = Sum.inl x := rfl

/-- Underlying sum value of `MetricJoin.inr y`. -/
@[simp, grind =] theorem toSum_inr (y : Y) : (inr y : MetricJoin X Y).toSum = Sum.inr y := rfl

/-- Canonical bijection between `MetricJoin X Y` and `X ⊕ Y`. -/
def toSumEquiv (X Y : Type*) : MetricJoin X Y ≃ X ⊕ Y where
  toFun := MetricJoin.toSum
  invFun := MetricJoin.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `MetricJoin.toSumEquiv`. -/
@[simp, grind =] theorem toSumEquiv_apply (z : MetricJoin X Y) :
    toSumEquiv X Y z = z.toSum := rfl

/-- Inverse evaluation of `MetricJoin.toSumEquiv` on `Sum.inl x`. -/
@[simp, grind =] theorem toSumEquiv_symm_inl (x : X) :
    (toSumEquiv X Y).symm (Sum.inl x) = inl x := rfl

/-- Inverse evaluation of `MetricJoin.toSumEquiv` on `Sum.inr y`. -/
@[simp, grind =] theorem toSumEquiv_symm_inr (y : Y) :
    (toSumEquiv X Y).symm (Sum.inr y) = inr y := rfl

/-- `MetricJoin.inl` is injective. -/
@[simp] theorem inl_inj {x₁ x₂ : X} : (inl x₁ : MetricJoin X Y) = inl x₂ ↔ x₁ = x₂ := by
  simp [MetricJoin.ext_iff]

/-- `MetricJoin.inr` is injective. -/
@[simp] theorem inr_inj {y₁ y₂ : Y} : (inr y₁ : MetricJoin X Y) = inr y₂ ↔ y₁ = y₂ := by
  simp [MetricJoin.ext_iff]

/-- Left and right summands of `MetricJoin X Y` are disjoint. -/
@[simp] theorem inl_ne_inr (x : X) (y : Y) : (inl x : MetricJoin X Y) ≠ inr y := by
  simp [MetricJoin.ext_iff]

/-- Right and left summands of `MetricJoin X Y` are disjoint. -/
@[simp] theorem inr_ne_inl (y : Y) (x : X) : (inr y : MetricJoin X Y) ≠ inl x := by
  simp [MetricJoin.ext_iff]

/-- Decidable equality on `MetricJoin X Y` inherited from `X ⊕ Y`. -/
instance instDecidableEq [DecidableEq X] [DecidableEq Y] : DecidableEq (MetricJoin X Y) :=
  fun a b ↦ decidable_of_iff (a.toSum = b.toSum) MetricJoin.ext_iff.symm

/-- `Fintype` instance on `MetricJoin X Y` transported from `X ⊕ Y`. -/
instance instFintype [Fintype X] [Fintype Y] : Fintype (MetricJoin X Y) :=
  Fintype.ofEquiv (X ⊕ Y) (toSumEquiv X Y).symm

/-- `MetricJoin X Y` is nonempty whenever `X` is nonempty. -/
instance instNonemptyLeft [h : Nonempty X] : Nonempty (MetricJoin X Y) := h.map inl

/-- `MetricJoin X Y` is nonempty whenever `Y` is nonempty. -/
instance instNonemptyRight [h : Nonempty Y] : Nonempty (MetricJoin X Y) := h.map inr

/-- Decomposition of finite sums over `MetricJoin X Y` into sums over `X` and `Y`. -/
theorem sum_eq {β : Type*} [AddCommMonoid β] [Fintype X] [Fintype Y] (f : MetricJoin X Y → β) :
    ∑ z : MetricJoin X Y, f z = (∑ x : X, f (inl x)) + ∑ y : Y, f (inr y) := by
  rw [← (toSumEquiv X Y).symm.sum_comp f, Fintype.sum_sum_type]; rfl

end MetricJoin

/-- Cardinality of `MetricJoin X Y` is the sum of the cardinalities of `X` and `Y`. -/
@[simp, grind =]
theorem card_metricJoin (X Y : Type*) [Fintype X] [Fintype Y] :
    Fintype.card (MetricJoin X Y) = Fintype.card X + Fintype.card Y := by
  rw [Fintype.card_congr (MetricJoin.toSumEquiv X Y), Fintype.card_sum]

/-- Explicit `MetricSpace` structure on `MetricJoin X Y` when `X` and `Y` have diameter at most
`2`. -/
@[instance_reducible]
noncomputable def metricSpaceMetricJoin {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2) (hY : ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2) :
    MetricSpace (MetricJoin X Y) where
  dist a b :=
    match a.toSum, b.toSum with
    | Sum.inl x₁, Sum.inl x₂ => dist x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => dist y₁ y₂
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
  dist_self a := by rcases a with ⟨x | y⟩ <;> simp
  dist_comm a b := by rcases a with ⟨x₁ | y₁⟩ <;> rcases b with ⟨x₂ | y₂⟩ <;> simp [dist_comm]
  dist_triangle a b c := by
    rcases a with ⟨x₁ | y₁⟩ <;> rcases b with ⟨x₂ | y₂⟩ <;> rcases c with ⟨x₃ | y₃⟩
    · exact dist_triangle x₁ x₂ x₃
    · dsimp only; linarith [dist_nonneg (x := x₁) (y := x₂)]
    · dsimp only; linarith [hX x₁ x₃]
    · dsimp only; linarith [dist_nonneg (x := y₂) (y := y₃)]
    · dsimp only; linarith [dist_nonneg (x := x₂) (y := x₃)]
    · dsimp only; linarith [hY y₁ y₃]
    · dsimp only; linarith [dist_nonneg (x := y₁) (y := y₂)]
    · exact dist_triangle y₁ y₂ y₃
  eq_of_dist_eq_zero {a b} h := by
    rcases a with ⟨x₁ | y₁⟩ <;> rcases b with ⟨x₂ | y₂⟩
    · exact MetricJoin.ext (congrArg Sum.inl (eq_of_dist_eq_zero h))
    · dsimp only at h; norm_num at h
    · dsimp only at h; norm_num at h
    · exact MetricJoin.ext (congrArg Sum.inr (eq_of_dist_eq_zero h))

/-- Typeclass `MetricSpace` instance on `MetricJoin X Y` under `[Fact]` diameter-two bounds on
`X` and `Y`. -/
noncomputable instance instMetricSpaceMetricJoin {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [hX : Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [hY : Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)] :
    MetricSpace (MetricJoin X Y) :=
  metricSpaceMetricJoin hX.out hY.out

namespace MetricJoin

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [hX : Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [hY : Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]

/-- Distance between two left-part points in `MetricJoin X Y`. -/
@[simp, grind =] theorem dist_inl_inl (x₁ x₂ : X) :
    dist (inl x₁ : MetricJoin X Y) (inl x₂) = dist x₁ x₂ := rfl

/-- Distance between two right-part points in `MetricJoin X Y`. -/
@[simp, grind =] theorem dist_inr_inr (y₁ y₂ : Y) :
    dist (inr y₁ : MetricJoin X Y) (inr y₂) = dist y₁ y₂ := rfl

/-- Distance from a left-part point to a right-part point in `MetricJoin X Y` equals `1`. -/
@[simp, grind =] theorem dist_inl_inr (x : X) (y : Y) :
    dist (inl x : MetricJoin X Y) (inr y) = 1 := rfl

/-- Distance from a right-part point to a left-part point in `MetricJoin X Y` equals `1`. -/
@[simp, grind =] theorem dist_inr_inl (y : Y) (x : X) :
    dist (inr y : MetricJoin X Y) (inl x) = 1 := rfl

/-- Every pair of points in `MetricJoin X Y` has distance at most `2`. -/
theorem dist_le_two (z₁ z₂ : MetricJoin X Y) : dist z₁ z₂ ≤ 2 := by
  rcases z₁ with ⟨x₁ | y₁⟩ <;> rcases z₂ with ⟨x₂ | y₂⟩
  · exact hX.out x₁ x₂
  · change (1 : ℝ) ≤ 2; norm_num
  · change (1 : ℝ) ≤ 2; norm_num
  · exact hY.out y₁ y₂

/-- The left inclusion `MetricJoin.inl : X → MetricJoin X Y` is an isometry. -/
theorem isometry_inl : Isometry (inl : X → MetricJoin X Y) := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The right inclusion `MetricJoin.inr : Y → MetricJoin X Y` is an isometry. -/
theorem isometry_inr : Isometry (inr : Y → MetricJoin X Y) := Isometry.of_dist_eq fun _ _ ↦ rfl

end MetricJoin

end MetricJoin

/-! ### 3. Equidistant metric spaces $X_r^n$ and isometric bridge to $K_{m, n}$ -/

section EquidistantSpace

/-- The `n`-point equidistant space $X_r^n$ whose distinct points lie at pairwise distance `r`. -/
@[ext]
structure EquidistantSpace (n : ℕ) (r : ℝ) where
  /-- Underlying index in `Fin n`. -/
  val : Fin n

namespace EquidistantSpace

/-- Canonical bijection between `EquidistantSpace n r` and `Fin n`. -/
def valEquiv (n : ℕ) (r : ℝ) : EquidistantSpace n r ≃ Fin n where
  toFun := EquidistantSpace.val
  invFun := EquidistantSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `EquidistantSpace.valEquiv`. -/
@[simp, grind =] theorem valEquiv_apply {n : ℕ} {r : ℝ} (x : EquidistantSpace n r) :
    valEquiv n r x = x.val := rfl

/-- Inverse evaluation of `EquidistantSpace.valEquiv`. -/
@[simp, grind =] theorem valEquiv_symm_apply {n : ℕ} {r : ℝ} (i : Fin n) :
    (valEquiv n r).symm i = ⟨i⟩ := rfl

/-- Decidable equality on `EquidistantSpace n r`. -/
instance instDecidableEq (n : ℕ) (r : ℝ) : DecidableEq (EquidistantSpace n r) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) EquidistantSpace.ext_iff.symm

/-- `Fintype` instance on `EquidistantSpace n r` transported from `Fin n`. -/
instance instFintype (n : ℕ) (r : ℝ) : Fintype (EquidistantSpace n r) :=
  Fintype.ofEquiv (Fin n) (valEquiv n r).symm

/-- `EquidistantSpace n r` is nonempty whenever `[NeZero n]`. -/
instance instNonempty (n : ℕ) (r : ℝ) [NeZero n] : Nonempty (EquidistantSpace n r) := ⟨⟨0⟩⟩

/-- Explicit nonemptiness constructor for `EquidistantSpace n r` when `0 < n`. -/
theorem nonempty_of_pos {n : ℕ} (r : ℝ) (hn : 0 < n) : Nonempty (EquidistantSpace n r) :=
  ⟨⟨⟨0, hn⟩⟩⟩

end EquidistantSpace

/-- Cardinality of `EquidistantSpace n r` equals `n`. -/
@[simp, grind =]
theorem card_equidistantSpace (n : ℕ) (r : ℝ) :
    Fintype.card (EquidistantSpace n r) = n := by
  rw [Fintype.card_congr (EquidistantSpace.valEquiv n r), Fintype.card_fin]

/-- Explicit `MetricSpace` structure on `EquidistantSpace n r` for `0 < r`, with `dist x y = 0`
for `x = y` and `dist x y = r` for `x ≠ y`. -/
@[instance_reducible]
noncomputable def metricSpaceEquidistantSpace {n : ℕ} {r : ℝ} (hr : 0 < r) :
    MetricSpace (EquidistantSpace n r) where
  dist x y := if x = y then 0 else r
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith [hr.le]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp only [hxz, hxy, ↓reduceIte]; split_ifs <;> linarith [hr.le]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne; simp [hne, hr.ne'] at h

/-- Typeclass `MetricSpace` instance on `EquidistantSpace n r` under `[Fact (0 < r)]`. -/
noncomputable instance instMetricSpaceEquidistantSpace {n : ℕ} {r : ℝ} [hr : Fact (0 < r)] :
    MetricSpace (EquidistantSpace n r) :=
  metricSpaceEquidistantSpace hr.out

/-- Distance formula on `EquidistantSpace n r`. -/
@[simp, grind =]
theorem dist_equidistantSpace {n : ℕ} {r : ℝ} [Fact (0 < r)] (x y : EquidistantSpace n r) :
    dist x y = if x = y then 0 else r := rfl

/-- Every equidistant metric space `EquidistantSpace n r` is homogeneous via point swaps. -/
theorem isHomogeneous_equidistantSpace (n : ℕ) {r : ℝ} [Fact (0 < r)] :
    IsHomogeneous (EquidistantSpace n r) := by
  rw [isHomogeneous_iff]
  intro x y
  refine ⟨{ toEquiv := Equiv.swap x y, isometry_toFun := Isometry.of_dist_eq fun a b ↦ ?_ },
    Equiv.swap_apply_left x y⟩
  simp [dist_equidistantSpace, (Equiv.swap x y).injective.eq_iff]

/-- When `r ≤ 2`, `EquidistantSpace n r` has diameter at most `2`. -/
theorem dist_le_two_equidistantSpace {n : ℕ} {r : ℝ} [Fact (0 < r)] (hr2 : r ≤ 2)
    (x₁ x₂ : EquidistantSpace n r) : dist x₁ x₂ ≤ 2 := by
  rw [dist_equidistantSpace]
  split_ifs
  · norm_num
  · exact hr2

/-- Canonical `Fact (0 < (2 : ℝ))` instance enabling `EquidistantSpace n 2`. -/
instance instFactZeroLtTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

/-- Canonical `Fact ((2 : ℝ) ≤ 2)` instance. -/
instance instFactTwoLeTwo : Fact ((2 : ℝ) ≤ 2) := ⟨le_rfl⟩

/-- Canonical diameter-two `Fact` instance on `EquidistantSpace n r` when `[Fact (r ≤ 2)]`. -/
instance instFactDistLeTwoEquidistantSpace (n : ℕ) {r : ℝ} [Fact (0 < r)] [hr2 : Fact (r ≤ 2)] :
    Fact (∀ x₁ x₂ : EquidistantSpace n r, dist x₁ x₂ ≤ 2) :=
  ⟨dist_le_two_equidistantSpace hr2.out⟩

/-- Every complete bipartite graph `completeBipartiteGraph α β` with nonempty parts `α` and `β` is
connected. -/
theorem connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected where
  preconnected := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨b₀⟩ := ‹Nonempty β›
    rintro (a₁ | b₁) (a₂ | b₂)
    · exact (SimpleGraph.Adj.reachable
        (by simp : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₀))).trans
        (SimpleGraph.Adj.reachable (by simp))
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact (SimpleGraph.Adj.reachable
        (by simp : (completeBipartiteGraph α β).Adj (Sum.inr b₁) (Sum.inl a₀))).trans
        (SimpleGraph.Adj.reachable (by simp))

/-- Canonical `Fact` connectedness instance for `completeBipartiteGraph α β` with nonempty parts. -/
instance instFactConnectedCompleteBipartiteGraph (α β : Type*) [Nonempty α] [Nonempty β] :
    Fact (completeBipartiteGraph α β).Connected := ⟨connected_completeBipartiteGraph⟩

private lemma realDist_completeBipartiteGraph_inl_inl {α β : Type*} [DecidableEq α]
    [Nonempty α] [Nonempty β] (a₁ a₂ : α) :
    (completeBipartiteGraph α β).realDist (Sum.inl a₁) (Sum.inl a₂) =
      if a₁ = a₂ then 0 else 2 := by
  by_cases h : a₁ = a₂
  · subst h; simp
  · simp only [h, ↓reduceIte, SimpleGraph.realDist_def]
    obtain ⟨b₀⟩ := ‹Nonempty β›
    have hgt : 1 < (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) :=
      connected_completeBipartiteGraph.one_lt_dist_of_ne_of_not_adj (by simp [h]) (by simp)
    have h1 : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₀) := by simp
    have h2 : (completeBipartiteGraph α β).Adj (Sum.inr b₀) (Sum.inl a₂) := by simp
    have hle : (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
    have heq : (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) = 2 := by omega
    exact_mod_cast heq

private lemma realDist_completeBipartiteGraph_inr_inr {α β : Type*} [DecidableEq β]
    [Nonempty α] [Nonempty β] (b₁ b₂ : β) :
    (completeBipartiteGraph α β).realDist (Sum.inr b₁) (Sum.inr b₂) =
      if b₁ = b₂ then 0 else 2 := by
  by_cases h : b₁ = b₂
  · subst h; simp
  · simp only [h, ↓reduceIte, SimpleGraph.realDist_def]
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hgt : 1 < (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) :=
      connected_completeBipartiteGraph.one_lt_dist_of_ne_of_not_adj (by simp [h]) (by simp)
    have h1 : (completeBipartiteGraph α β).Adj (Sum.inr b₁) (Sum.inl a₀) := by simp
    have h2 : (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b₂) := by simp
    have hle : (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
    have heq : (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) = 2 := by omega
    exact_mod_cast heq

/-- Explicit isometric equivalence between the metric join
`MetricJoin (EquidistantSpace m 2) (EquidistantSpace n 2)` ($X_2^m * X_2^n$) and the complete
bipartite graph `(completeBipartiteGraph (Fin m) (Fin n)).WithGraphDist` ($K_{m, n}$)
when `m, n > 0` (`[NeZero m] [NeZero n]`). -/
noncomputable def metricJoinEquidistantTwoIsoCompleteBipartite (m n : ℕ)
    [NeZero m] [NeZero n] :
    MetricJoin (EquidistantSpace m 2) (EquidistantSpace n 2) ≃ᵢ
      (completeBipartiteGraph (Fin m) (Fin n)).WithGraphDist where
  toEquiv :=
    { toFun := fun z ↦
        match z.toSum with
        | Sum.inl x => .ofVert (Sum.inl x.val)
        | Sum.inr y => .ofVert (Sum.inr y.val)
      invFun := fun w ↦
        match w.toVert with
        | Sum.inl i => MetricJoin.inl ⟨i⟩
        | Sum.inr j => MetricJoin.inr ⟨j⟩
      left_inv := fun z ↦ by rcases z with ⟨x | y⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨i | j⟩ <;> rfl }
  isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    rcases z₁ with ⟨x₁ | y₁⟩ <;> rcases z₂ with ⟨x₂ | y₂⟩
    · change (completeBipartiteGraph (Fin m) (Fin n)).realDist
          (Sum.inl x₁.val) (Sum.inl x₂.val) =
        dist (MetricJoin.inl x₁ : MetricJoin (EquidistantSpace m 2) (EquidistantSpace n 2))
          (MetricJoin.inl x₂)
      rw [realDist_completeBipartiteGraph_inl_inl, MetricJoin.dist_inl_inl,
        dist_equidistantSpace]
      simp [EquidistantSpace.ext_iff]
    · change (completeBipartiteGraph (Fin m) (Fin n)).realDist
          (Sum.inl x₁.val) (Sum.inr y₂.val) = 1
      exact SimpleGraph.realDist_eq_one_iff_adj.mpr (by simp)
    · change (completeBipartiteGraph (Fin m) (Fin n)).realDist
          (Sum.inr y₁.val) (Sum.inl x₂.val) = 1
      exact SimpleGraph.realDist_eq_one_iff_adj.mpr (by simp)
    · change (completeBipartiteGraph (Fin m) (Fin n)).realDist
          (Sum.inr y₁.val) (Sum.inr y₂.val) =
        dist (MetricJoin.inr y₁ : MetricJoin (EquidistantSpace m 2) (EquidistantSpace n 2))
          (MetricJoin.inr y₂)
      rw [realDist_completeBipartiteGraph_inr_inr, MetricJoin.dist_inr_inr,
        dist_equidistantSpace]
      simp [EquidistantSpace.ext_iff]

/-- Left-part evaluation of `Metric.metricJoinEquidistantTwoIsoCompleteBipartite`. -/
@[simp, grind =]
theorem metricJoinEquidistantTwoIsoCompleteBipartite_inl (m n : ℕ) [NeZero m] [NeZero n]
    (x : EquidistantSpace m 2) :
    (metricJoinEquidistantTwoIsoCompleteBipartite m n (MetricJoin.inl x)).toVert =
      Sum.inl x.val := rfl

/-- Right-part evaluation of `Metric.metricJoinEquidistantTwoIsoCompleteBipartite`. -/
@[simp, grind =]
theorem metricJoinEquidistantTwoIsoCompleteBipartite_inr (m n : ℕ) [NeZero m] [NeZero n]
    (y : EquidistantSpace n 2) :
    (metricJoinEquidistantTwoIsoCompleteBipartite m n (MetricJoin.inr y)).toVert =
      Sum.inr y.val := rfl

end EquidistantSpace

/-! ### 4. Normalized distance generating function $N_X(q)$, derivatives, and Lagrange identity -/

section AvgDistGenFun

/-- Normalized distance generating function
$N_X(q) = |X|^{-1} \sum_{x' \in X} q^{d(x_0, x')}$ of a nonempty finite pseudo-metric space `X` at
scale `q : ℝ` (independent of the basepoint `x₀` when `X` is homogeneous). -/
noncomputable def avgDistGenFun (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (q : ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, q ^ dist (Classical.arbitrary X) x'

/-- Definitional unfolding of `Metric.avgDistGenFun`. -/
theorem avgDistGenFun_def (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] (q : ℝ) :
    avgDistGenFun X q =
      (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, q ^ dist (Classical.arbitrary X) x' := rfl

/-- On a finite nonempty homogeneous space `X`, `avgDistGenFun X q` equals
`(|X| : ℝ)⁻¹ * ∑ x' : X, q ^ dist x x'` for every choice of basepoint `x : X`. -/
theorem avgDistGenFun_eq_of_isHomogeneous {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] (hX : IsHomogeneous X) (x : X) (q : ℝ) :
    avgDistGenFun X q = (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, q ^ dist x x' := by
  rw [avgDistGenFun_def, hX.sum_eq (fun d ↦ q ^ d) (Classical.arbitrary X) x]

/-- At `q = 1`, `avgDistGenFun X 1 = 1` on any nonempty finite pseudo-metric space `X`. -/
@[simp, grind =]
theorem avgDistGenFun_one (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] :
    avgDistGenFun X 1 = 1 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgDistGenFun_def]; simp [hcard]

/-- For every positive scale `0 < q`, `0 < avgDistGenFun X q`. -/
theorem avgDistGenFun_pos (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] {q : ℝ}
    (hq : 0 < q) : 0 < avgDistGenFun X q := by
  rw [avgDistGenFun_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun x' _ ↦ Real.rpow_pos_of_pos hq _) Finset.univ_nonempty)

/-- Explicit formula for `avgDistGenFun` on the equidistant space `EquidistantSpace n r`:
$N_{X_r^n}(q) = (1 + (n - 1) q^r) / n$. -/
theorem avgDistGenFun_equidistantSpace (n : ℕ) [NeZero n] {r : ℝ} [Fact (0 < r)] (q : ℝ) :
    avgDistGenFun (EquidistantSpace n r) q = (1 + ((n : ℝ) - 1) * q ^ r) / (n : ℝ) := by
  let x₀ : EquidistantSpace n r := ⟨0⟩
  rw [avgDistGenFun_eq_of_isHomogeneous (isHomogeneous_equidistantSpace n) x₀ q,
    card_equidistantSpace, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  have herase : ∑ x' ∈ Finset.univ.erase x₀, q ^ dist x₀ x' = ((n : ℝ) - 1) * q ^ r := by
    have hcongr : ∑ x' ∈ Finset.univ.erase x₀, q ^ dist x₀ x' =
        ∑ _x' ∈ Finset.univ.erase x₀, q ^ r :=
      Finset.sum_congr rfl fun x' hx' ↦ by
        simp [dist_equidistantSpace, (Finset.ne_of_mem_erase hx').symm]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      card_equidistantSpace, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  rw [dist_self, Real.rpow_zero, herase, div_eq_inv_mul]

/-- First derivative of `avgDistGenFun X` at any positive scale `0 < q` on a finite nonempty
homogeneous pseudo-metric space `X`. -/
theorem hasDerivAt_avgDistGenFun {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (x : X) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (avgDistGenFun X)
      ((Fintype.card X : ℝ)⁻¹ * ∑ x' : X, dist x x' * q ^ (dist x x' - 1)) q := by
  have hfun : avgDistGenFun X = fun q' : ℝ ↦
      (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, q' ^ dist x x' :=
    funext (avgDistGenFun_eq_of_isHomogeneous hX x)
  rw [hfun]
  exact (HasDerivAt.fun_sum fun x' _ ↦ Real.hasDerivAt_rpow_const (Or.inl hq.ne')).const_mul
    (Fintype.card X : ℝ)⁻¹

/-- Evaluation of `deriv (avgDistGenFun X) q` for `0 < q` on a finite nonempty homogeneous
pseudo-metric space `X`. -/
theorem deriv_avgDistGenFun {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (x : X) {q : ℝ} (hq : 0 < q) :
    deriv (avgDistGenFun X) q =
      (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, dist x x' * q ^ (dist x x' - 1) :=
  (hasDerivAt_avgDistGenFun hX x hq).deriv

/-- Second derivative (`HasDerivAt (deriv (avgDistGenFun X))`) at any positive scale `0 < q` on a
finite nonempty homogeneous pseudo-metric space `X`. -/
theorem hasDerivAt_deriv_avgDistGenFun {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (x : X) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (deriv (avgDistGenFun X))
      ((Fintype.card X : ℝ)⁻¹ *
        ∑ x' : X, (dist x x' ^ 2 - dist x x') * q ^ (dist x x' - 2)) q := by
  let g : ℝ → ℝ := fun q' ↦ (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, dist x x' * q' ^ (dist x x' - 1)
  have hev : g =ᶠ[𝓝 q] deriv (avgDistGenFun X) := by
    filter_upwards [Ioi_mem_nhds hq] with q' hq'
    exact (deriv_avgDistGenFun hX x hq').symm
  have hg : HasDerivAt g
      ((Fintype.card X : ℝ)⁻¹ *
        ∑ x' : X, (dist x x' ^ 2 - dist x x') * q ^ (dist x x' - 2)) q := by
    refine (HasDerivAt.fun_sum fun x' _ ↦ ?_).const_mul (Fintype.card X : ℝ)⁻¹
    have hrpow : HasDerivAt (fun q' : ℝ ↦ q' ^ (dist x x' - 1))
        ((dist x x' - 1) * q ^ (dist x x' - 1 - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl hq.ne')
    convert hrpow.const_mul (dist x x') using 1
    have hexp : dist x x' - 2 = dist x x' - 1 - 1 := by ring
    rw [hexp]; ring
  exact hg.congr_of_eventuallyEq hev.symm

/-- First derivative at `q = 1`: $N_X'(1) = |X|^{-1} \sum_{x' \in X} d(x, x')$. -/
theorem deriv_avgDistGenFun_one {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (x : X) :
    deriv (avgDistGenFun X) 1 = (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, dist x x' := by
  rw [(hasDerivAt_avgDistGenFun hX x one_pos).deriv]; simp

/-- Second derivative at `q = 1`:
$N_X''(1) = |X|^{-1} \sum_{x' \in X} (d(x, x')^2 - d(x, x'))$. -/
theorem deriv_deriv_avgDistGenFun_one {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (x : X) :
    deriv (deriv (avgDistGenFun X)) 1 =
      (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, (dist x x' ^ 2 - dist x x') := by
  rw [(hasDerivAt_deriv_avgDistGenFun hX x one_pos).deriv]; simp

/-- **Lagrange's identity** for real vectors `u v : Fin n → ℝ`:
$(\sum_i u_i^2)(\sum_i v_i^2) - (\sum_i u_i v_i)^2 = \sum_{i < j} (u_i v_j - u_j v_i)^2$. -/
theorem lagrange_identity {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, u i * v i) ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (u i * v j - u j * v i) ^ 2 := by
  have hdouble :
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
        2 * ((∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) -
          (∑ i : Fin n, u i * v i) ^ 2) := by
    have hexp : ∀ i j : Fin n, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * ((u i * v i) * (u j * v j)) :=
      fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hsplit :
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (u i * v j - u j * v i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 := by
    simp_rw [Finset.sum_filter, two_mul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, asymm hij]
    · simp
    · simp only [asymm hji, hji, ↓reduceIte, zero_add]; ring
  linarith

/-- Off-diagonal ordered-pair form of `Metric.lagrange_identity` over `Finset.offDiag`. -/
theorem lagrange_identity_offDiag {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, u i * v i) ^ 2 =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2),
        (u p.1 * v p.2 - u p.2 * v p.1) ^ 2 := by
  rw [lagrange_identity]
  have hfilter : (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2) =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, Finset.mem_product,
      true_and, and_iff_right_iff_imp]
    exact ne_of_lt
  rw [hfilter, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _

/-- **Lagrange variance identity for $N_X$** (Roff--Yoshinaga Lemma 3.7): on any finite nonempty
homogeneous pseudo-metric space `X` enumerated by `e : Fin n ≃ X` (`0 < n`),
$N_X''(1) + N_X'(1) - N_X'(1)^2 = n^{-2} \sum_{i < j} (d(e_0, e_i) - d(e_0, e_j))^2$. -/
theorem avgDistGenFun_lagrange_eq {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    {n : ℕ} (hX : IsHomogeneous X) (e : Fin n ≃ X) (hn : 0 < n) :
    deriv (deriv (avgDistGenFun X)) 1 + deriv (avgDistGenFun X) 1 -
        (deriv (avgDistGenFun X) 1) ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          (dist (e ⟨0, hn⟩) (e i) - dist (e ⟨0, hn⟩) (e j)) ^ 2 := by
  let x₀ : X := e ⟨0, hn⟩
  let d : Fin n → ℝ := fun i ↦ dist x₀ (e i)
  have hcard : Fintype.card X = n := by
    rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd1 : deriv (avgDistGenFun X) 1 = (n : ℝ)⁻¹ * ∑ i : Fin n, d i := by
    rw [deriv_avgDistGenFun_one hX x₀, hcard, ← e.sum_comp (fun x' ↦ dist x₀ x')]
  have hd2 : deriv (deriv (avgDistGenFun X)) 1 = (n : ℝ)⁻¹ * ∑ i : Fin n, (d i ^ 2 - d i) := by
    rw [deriv_deriv_avgDistGenFun_one hX x₀, hcard,
      ← e.sum_comp (fun x' ↦ dist x₀ x' ^ 2 - dist x₀ x')]
  have hlag := lagrange_identity d (fun _ ↦ 1)
  have hones : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  simp only [hones, mul_one] at hlag
  rw [hd1, hd2, ← hlag]
  have hsum_sq : (∑ i : Fin n, (d i ^ 2 - d i)) + (∑ i : Fin n, d i) = ∑ i : Fin n, d i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_add_cancel (d i ^ 2) (d i)
  calc
    (n : ℝ)⁻¹ * (∑ i : Fin n, (d i ^ 2 - d i)) + (n : ℝ)⁻¹ * (∑ i : Fin n, d i) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, d i) ^ 2
      = (n : ℝ)⁻¹ * ((∑ i : Fin n, (d i ^ 2 - d i)) + ∑ i : Fin n, d i) -
          ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, d i) ^ 2 := by ring
    _ = ((n : ℝ) ^ 2)⁻¹ * ((∑ i : Fin n, d i ^ 2) * (n : ℝ) - (∑ i : Fin n, d i) ^ 2) := by
        rw [hsum_sq]; field_simp [hn_ne]

/-- Strict positivity of $N_X''(1) + N_X'(1) - N_X'(1)^2$ on any finite homogeneous metric space
`X` with `1 < Fintype.card X`. -/
theorem avgDistGenFun_lagrange_pos {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) (hcard : 1 < Fintype.card X) :
    0 < deriv (deriv (avgDistGenFun X)) 1 + deriv (avgDistGenFun X) 1 -
      (deriv (avgDistGenFun X) 1) ^ 2 := by
  set n := Fintype.card X
  have hn : 0 < n := Nat.zero_lt_of_lt hcard
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  rw [avgDistGenFun_lagrange_eq hX e hn]
  refine mul_pos (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hn))) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let j₁ : Fin n := ⟨1, hcard⟩
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by change (0 : ℕ) < 1; omega⟩, ?_⟩
  have hne : e i₀ ≠ e j₁ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val (e.injective h))
  rw [dist_self, zero_sub, neg_sq]
  exact sq_pos_of_pos (dist_pos.mpr hne)

/-- Sharpness of `1 < Fintype.card X` in `Metric.avgDistGenFun_lagrange_pos`: on any one-point
space (`[Subsingleton X]`), $N_X''(1) + N_X'(1) - N_X'(1)^2 = 0$. -/
theorem avgDistGenFun_lagrange_eq_zero_of_subsingleton (X : Type*) [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] [Subsingleton X] :
    deriv (deriv (avgDistGenFun X)) 1 + deriv (avgDistGenFun X) 1 -
      (deriv (avgDistGenFun X) 1) ^ 2 = 0 := by
  have hcard : Fintype.card X = 1 := Fintype.card_eq_one_iff_nonempty_unique.mpr
    ⟨uniqueOfSubsingleton (Classical.arbitrary X)⟩
  let e : Fin 1 ≃ X := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  rw [avgDistGenFun_lagrange_eq (isHomogeneous_of_subsingleton X) e Nat.one_pos]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [Subsingleton.elim (e i) (e j), sub_self, zero_pow two_ne_zero]

end AvgDistGenFun

/-! ### 5. Speyer's real-scale homogeneous magnitude formula and small-scale limit -/

section SpeyerAndJoin

private lemma mulVec_eq_zero_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit A) {v : α → ℝ} (hv : A.mulVec v = 0) :
    v = 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc
    v = (1 : Matrix α α ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (A⁻¹ * A).mulVec v := by rw [Matrix.nonsing_inv_mul A hdet]
    _ = A⁻¹.mulVec (A.mulVec v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- On a finite nonempty homogeneous pseudo-metric space `X` with `avgDistGenFun X q ≠ 0`
(in particular whenever `0 < q`), the constant vector `(|X| * N_X(q))⁻¹` is a weighting for
`MagnitudeHomology.similarityMatrix X q`. -/
theorem isWeightingVector_homogeneous {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) {q : ℝ} (hN : avgDistGenFun X q ≠ 0) :
    MagnitudeHomology.IsWeightingVector q
      (fun _ : X ↦ ((Fintype.card X : ℝ) * avgDistGenFun X q)⁻¹) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [MagnitudeHomology.isWeightingVector_iff_sum]
  intro x
  rw [← Finset.sum_mul]
  have hsum : ∑ y : X, q ^ dist x y = (Fintype.card X : ℝ) * avgDistGenFun X q := by
    rw [avgDistGenFun_eq_of_isHomogeneous hX x q, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsum, mul_inv_cancel₀ (mul_ne_zero hcard hN)]

/-- Whenever `MagnitudeHomology.similarityMatrix X q` is invertible on a finite nonempty
homogeneous pseudo-metric space `X`, `avgDistGenFun X q ≠ 0`. -/
theorem avgDistGenFun_ne_zero_of_isUnit {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] (hX : IsHomogeneous X) {q : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix X q)) :
    avgDistGenFun X q ≠ 0 := by
  intro h0
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (MagnitudeHomology.similarityMatrix X q).mulVec (1 : X → ℝ) = 0 := by
    ext x
    change ∑ y : X, q ^ dist x y * 1 = 0
    have hrow := avgDistGenFun_eq_of_isHomogeneous hX x q
    rw [h0] at hrow
    simp only [mul_one]
    have hsum0 : (Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹ * ∑ y : X, q ^ dist x y =
        (Fintype.card X : ℝ) * 0 := by rw [mul_assoc, ← hrow]
    simpa [mul_inv_cancel₀ hcard] using hsum0
  exact one_ne_zero (congrFun (mulVec_eq_zero_of_isUnit hu hmul) (Classical.arbitrary X))

/-- **Speyer's real-scale homogeneous magnitude formula**: when `X` is a finite nonempty
homogeneous pseudo-metric space and `Z_q` is invertible, `metricMagnitude X q = (N_X(q))⁻¹`. -/
theorem metricMagnitude_of_isHomogeneous {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] (hX : IsHomogeneous X) {q : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix X q)) :
    MagnitudeHomology.metricMagnitude X q = (avgDistGenFun X q)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : avgDistGenFun X q ≠ 0 := avgDistGenFun_ne_zero_of_isUnit hX hu
  rw [MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector hu
      (isWeightingVector_homogeneous hX hN),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

/-- Weighting-based Speyer formula via `Matrix.magnitude`: on any finite nonempty homogeneous
pseudo-metric space `X` with `avgDistGenFun X q ≠ 0` (even when `Z_q` is singular),
`(similarityMatrix X q).magnitude = (avgDistGenFun X q)⁻¹`. -/
theorem magnitude_similarityMatrix_of_isHomogeneous {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] (hX : IsHomogeneous X) {q : ℝ} (hN : avgDistGenFun X q ≠ 0) :
    (MagnitudeHomology.similarityMatrix X q).magnitude = (avgDistGenFun X q)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw := (isWeighting_similarityMatrix_iff q _).mpr (isWeightingVector_homogeneous hX hN)
  rw [(MagnitudeHomology.isSymm_similarityMatrix X q).magnitude_eq_sum hw, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Every finite nonempty homogeneous metric space `X` satisfies the one-point property at small
scales (`MagnitudeHomology.HasSmallScaleMagnitudeLimit X 1`). -/
theorem hasSmallScaleMagnitudeLimit_one_of_isHomogeneous {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] (hX : IsHomogeneous X) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit X 1 := by
  rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
  obtain ⟨t₀, ht₀, hu⟩ := MagnitudeHomology.exists_pos_isUnit_similarityMatrix_exp X
  have hev : (fun t : ℝ ↦ (avgDistGenFun X (Real.exp (-t)))⁻¹) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ MagnitudeHomology.metricMagnitude X (Real.exp (-t)) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (metricMagnitude_of_isHomogeneous hX (hu t ht.1 ht.2)).symm
  have hcont_exp : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) 0 :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  have hcont_N : ContinuousAt (avgDistGenFun X) (Real.exp (-0)) := by
    rw [neg_zero, Real.exp_zero]
    exact (hasDerivAt_avgDistGenFun hX (Classical.arbitrary X) one_pos).continuousAt
  have hlim : Tendsto (fun t : ℝ ↦ (avgDistGenFun X (Real.exp (-t)))⁻¹) (𝓝 0) (𝓝 1) := by
    have hcomp : ContinuousAt (fun t : ℝ ↦ avgDistGenFun X (Real.exp (-t))) 0 :=
      ContinuousAt.comp (g := avgDistGenFun X) hcont_N hcont_exp
    have hval : avgDistGenFun X (Real.exp (-0)) = 1 := by simp
    simpa [hval] using hcomp.tendsto.inv₀ (by rw [hval]; exact one_ne_zero)
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' hev

/-- Guarded small-scale magnitude limit value `smallScaleMagnitudeLimit X = 1` for any finite
nonempty homogeneous metric space `X`. -/
theorem smallScaleMagnitudeLimit_eq_one_of_isHomogeneous {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] (hX : IsHomogeneous X) :
    MagnitudeHomology.smallScaleMagnitudeLimit X = 1 :=
  (hasSmallScaleMagnitudeLimit_one_of_isHomogeneous hX).smallScaleMagnitudeLimit_eq

/-! ### 6. Real-scale magnitude formula for the join of two homogeneous spaces -/

/-- Explicit partwise-constant weighting candidate on `MetricJoin X Y` solving the reduced $2\times
2$ linear system $\begin{pmatrix} N_X(q) & q \\ q & N_Y(q) \end{pmatrix}
\begin{pmatrix} |X|\alpha \\ |Y|\beta \end{pmatrix} = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$. -/
noncomputable def metricJoinWeighting (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (q : ℝ) : MetricJoin X Y → ℝ :=
  fun z ↦
    match z.toSum with
    | Sum.inl _ =>
        (avgDistGenFun Y q - q) /
          ((Fintype.card X : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2))
    | Sum.inr _ =>
        (avgDistGenFun X q - q) /
          ((Fintype.card Y : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2))

/-- Definitional unfolding of `Metric.metricJoinWeighting`. -/
theorem metricJoinWeighting_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (q : ℝ) (z : MetricJoin X Y) :
    metricJoinWeighting X Y q z =
      match z.toSum with
      | Sum.inl _ =>
          (avgDistGenFun Y q - q) /
            ((Fintype.card X : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2))
      | Sum.inr _ =>
          (avgDistGenFun X q - q) /
            ((Fintype.card Y : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2)) := rfl

/-- Left-part value $\alpha$ of `Metric.metricJoinWeighting`. -/
@[simp, grind =]
theorem metricJoinWeighting_inl {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (q : ℝ) (x : X) :
    metricJoinWeighting X Y q (MetricJoin.inl x) =
      (avgDistGenFun Y q - q) /
        ((Fintype.card X : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2)) := rfl

/-- Right-part value $\beta$ of `Metric.metricJoinWeighting`. -/
@[simp, grind =]
theorem metricJoinWeighting_inr {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (q : ℝ) (y : Y) :
    metricJoinWeighting X Y q (MetricJoin.inr y) =
      (avgDistGenFun X q - q) /
        ((Fintype.card Y : ℝ) * (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2)) := rfl

private lemma sum_metricJoinWeighting {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (q : ℝ) :
    ∑ z : MetricJoin X Y, metricJoinWeighting X Y q z =
      (avgDistGenFun X q + avgDistGenFun Y q - 2 * q) /
        (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2) := by
  have hcardX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let D : ℝ := avgDistGenFun X q * avgDistGenFun Y q - q ^ 2
  rw [MetricJoin.sum_eq]
  simp only [metricJoinWeighting_inl, metricJoinWeighting_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change (Fintype.card X : ℝ) * ((avgDistGenFun Y q - q) / ((Fintype.card X : ℝ) * D)) +
      (Fintype.card Y : ℝ) * ((avgDistGenFun X q - q) / ((Fintype.card Y : ℝ) * D)) =
    (avgDistGenFun X q + avgDistGenFun Y q - 2 * q) / D
  rw [← mul_div_assoc, mul_div_mul_left _ _ hcardX, ← mul_div_assoc, mul_div_mul_left _ _ hcardY,
    ← add_div]
  ring_nf

private lemma mulVec_metricJoin_partwise {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) (q a b : ℝ) (z : MetricJoin X Y) :
    ((MagnitudeHomology.similarityMatrix (MetricJoin X Y) q).mulVec
      (fun w ↦ match w.toSum with | Sum.inl _ => a | Sum.inr _ => b)) z =
        match z.toSum with
        | Sum.inl _ =>
            (Fintype.card X : ℝ) * avgDistGenFun X q * a + (Fintype.card Y : ℝ) * q * b
        | Sum.inr _ =>
            (Fintype.card X : ℝ) * q * a + (Fintype.card Y : ℝ) * avgDistGenFun Y q * b := by
  have hcardX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases z with ⟨x | y⟩
  · change (∑ w : MetricJoin X Y,
        q ^ dist (MetricJoin.inl x : MetricJoin X Y) w *
          match w.toSum with | Sum.inl _ => a | Sum.inr _ => b) = _
    rw [MetricJoin.sum_eq]
    simp only [MetricJoin.toSum_inl, MetricJoin.toSum_inr, MetricJoin.dist_inl_inl,
      MetricJoin.dist_inl_inr, Real.rpow_one, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hsumX : ∑ x' : X, q ^ dist x x' = (Fintype.card X : ℝ) * avgDistGenFun X q := by
      rw [avgDistGenFun_eq_of_isHomogeneous hX x q, ← mul_assoc, mul_inv_cancel₀ hcardX, one_mul]
    rw [hsumX, mul_assoc]
  · change (∑ w : MetricJoin X Y,
        q ^ dist (MetricJoin.inr y : MetricJoin X Y) w *
          match w.toSum with | Sum.inl _ => a | Sum.inr _ => b) = _
    rw [MetricJoin.sum_eq]
    simp only [MetricJoin.toSum_inl, MetricJoin.toSum_inr, MetricJoin.dist_inr_inl,
      MetricJoin.dist_inr_inr, Real.rpow_one, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hsumY : ∑ y' : Y, q ^ dist y y' = (Fintype.card Y : ℝ) * avgDistGenFun Y q := by
      rw [avgDistGenFun_eq_of_isHomogeneous hY y q, ← mul_assoc, mul_inv_cancel₀ hcardY, one_mul]
    rw [hsumY, mul_assoc]

/-- When `X` and `Y` are finite nonempty homogeneous metric spaces of diameter at most `2` and
$N_X(q) N_Y(q) - q^2 \neq 0$, `Metric.metricJoinWeighting X Y q` is a weighting for
`MetricJoin X Y` at scale `q`. -/
theorem isWeightingVector_metricJoin {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) {q : ℝ}
    (hden : avgDistGenFun X q * avgDistGenFun Y q - q ^ 2 ≠ 0) :
    MagnitudeHomology.IsWeightingVector q (metricJoinWeighting X Y q) := by
  have hcardX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set D : ℝ := avgDistGenFun X q * avgDistGenFun Y q - q ^ 2
  rw [MagnitudeHomology.isWeightingVector_iff]
  ext z
  have hval := mulVec_metricJoin_partwise hX hY q
    ((avgDistGenFun Y q - q) / ((Fintype.card X : ℝ) * D))
    ((avgDistGenFun X q - q) / ((Fintype.card Y : ℝ) * D)) z
  change ((MagnitudeHomology.similarityMatrix (MetricJoin X Y) q).mulVec
    (metricJoinWeighting X Y q)) z = 1
  rw [show metricJoinWeighting X Y q =
      (fun w ↦ match w.toSum with
        | Sum.inl _ => (avgDistGenFun Y q - q) / ((Fintype.card X : ℝ) * D)
        | Sum.inr _ => (avgDistGenFun X q - q) / ((Fintype.card Y : ℝ) * D)) from rfl, hval]
  rcases z with ⟨x | y⟩ <;> dsimp only
  · have h1 : (Fintype.card X : ℝ) * avgDistGenFun X q *
        ((avgDistGenFun Y q - q) / ((Fintype.card X : ℝ) * D)) =
        avgDistGenFun X q * (avgDistGenFun Y q - q) / D := by
      field_simp [hcardX, hden]
    have h2 : (Fintype.card Y : ℝ) * q *
        ((avgDistGenFun X q - q) / ((Fintype.card Y : ℝ) * D)) =
        q * (avgDistGenFun X q - q) / D := by
      field_simp [hcardY, hden]
    rw [h1, h2, ← add_div]
    have hnum : avgDistGenFun X q * (avgDistGenFun Y q - q) + q * (avgDistGenFun X q - q) = D := by
      dsimp [D]; ring
    rw [hnum, div_self hden]
  · have h1 : (Fintype.card X : ℝ) * q *
        ((avgDistGenFun Y q - q) / ((Fintype.card X : ℝ) * D)) =
        q * (avgDistGenFun Y q - q) / D := by
      field_simp [hcardX, hden]
    have h2 : (Fintype.card Y : ℝ) * avgDistGenFun Y q *
        ((avgDistGenFun X q - q) / ((Fintype.card Y : ℝ) * D)) =
        avgDistGenFun Y q * (avgDistGenFun X q - q) / D := by
      field_simp [hcardY, hden]
    rw [h1, h2, ← add_div]
    have hnum : q * (avgDistGenFun Y q - q) + avgDistGenFun Y q * (avgDistGenFun X q - q) = D := by
      dsimp [D]; ring
    rw [hnum, div_self hden]

/-- Invertibility of `similarityMatrix (MetricJoin X Y) q` forces the $2\times 2$ block determinant
$N_X(q) N_Y(q) - q^2$ to be nonzero. -/
theorem avgDistGenFun_mul_sub_sq_ne_zero_of_isUnit {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) {q : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (MetricJoin X Y) q)) :
    avgDistGenFun X q * avgDistGenFun Y q - q ^ 2 ≠ 0 := by
  intro h0
  have hcardX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hboth : avgDistGenFun X q = 0 ∧ q = 0
  · rcases hboth with ⟨hNX0, rfl⟩
    let v : MetricJoin X Y → ℝ := fun w ↦ match w.toSum with | Sum.inl _ => 1 | Sum.inr _ => 0
    have hZv : (MagnitudeHomology.similarityMatrix (MetricJoin X Y) 0).mulVec v = 0 := by
      ext z
      rw [mulVec_metricJoin_partwise hX hY 0 1 0 z]
      rcases z with ⟨x | y⟩ <;> simp [hNX0]
    exact one_ne_zero
      (congrFun (mulVec_eq_zero_of_isUnit hu hZv) (MetricJoin.inl (Classical.arbitrary X)))
  · push Not at hboth
    let a : ℝ := q / (Fintype.card X : ℝ)
    let b : ℝ := -avgDistGenFun X q / (Fintype.card Y : ℝ)
    let v : MetricJoin X Y → ℝ := fun w ↦ match w.toSum with | Sum.inl _ => a | Sum.inr _ => b
    have hZv : (MagnitudeHomology.similarityMatrix (MetricJoin X Y) q).mulVec v = 0 := by
      ext z
      rw [mulVec_metricJoin_partwise hX hY q a b z]
      rcases z with ⟨x | y⟩ <;> dsimp only [a, b, Pi.zero_apply]
      · field_simp [hcardX, hcardY]; ring
      · field_simp [hcardX, hcardY]; linarith
    have hv0 : v = 0 := mulVec_eq_zero_of_isUnit hu hZv
    have hq0 : q = 0 := by
      simpa [v, a, hcardX] using congrFun hv0 (MetricJoin.inl (Classical.arbitrary X))
    have hNX0 : avgDistGenFun X q = 0 := by
      simpa [v, b, hcardY] using congrFun hv0 (MetricJoin.inr (Classical.arbitrary Y))
    exact hboth hNX0 hq0

/-- **Real-scale magnitude formula for the join of two homogeneous spaces** (Leinster Proposition
2.3.13 / Roff--Yoshinaga Theorem 3.3): when `X` and `Y` are finite nonempty homogeneous metric
spaces of diameter at most `2` and `Z_q` on `MetricJoin X Y` is invertible,
$\mathrm{Mag}(X * Y; q) = \frac{N_X(q) + N_Y(q) - 2 q}{N_X(q) N_Y(q) - q^2}$. -/
theorem metricMagnitude_metricJoin_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) {q : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (MetricJoin X Y) q)) :
    MagnitudeHomology.metricMagnitude (MetricJoin X Y) q =
      (avgDistGenFun X q + avgDistGenFun Y q - 2 * q) /
        (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2) := by
  have hden := avgDistGenFun_mul_sub_sq_ne_zero_of_isUnit hX hY hu
  rw [MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector hu
      (isWeightingVector_metricJoin hX hY hden),
    sum_metricJoinWeighting]

/-- Weighting-based join formula via `Matrix.magnitude`: whenever $N_X(q) N_Y(q) - q^2 \neq 0$
(even if `Z_q` is singular),
`(similarityMatrix (MetricJoin X Y) q).magnitude = (N_X(q) + N_Y(q) - 2q) / (N_X(q)N_Y(q) - q^2)`.
-/
theorem magnitude_similarityMatrix_metricJoin_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) {q : ℝ}
    (hden : avgDistGenFun X q * avgDistGenFun Y q - q ^ 2 ≠ 0) :
    (MagnitudeHomology.similarityMatrix (MetricJoin X Y) q).magnitude =
      (avgDistGenFun X q + avgDistGenFun Y q - 2 * q) /
        (avgDistGenFun X q * avgDistGenFun Y q - q ^ 2) := by
  have hw := (isWeighting_similarityMatrix_iff q _).mpr (isWeightingVector_metricJoin hX hY hden)
  rw [(MagnitudeHomology.isSymm_similarityMatrix (MetricJoin X Y) q).magnitude_eq_sum hw,
    sum_metricJoinWeighting]

end SpeyerAndJoin

end Metric
