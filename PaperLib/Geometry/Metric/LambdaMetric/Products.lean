module

public import PaperLib.Order.Betweenness.MedianAlgebra.Metric
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Germ.OrderedMonoid
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import TauCeti.GroupTheory.LambdaTree.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Products, Graph Metrics, and Ultrapowers of `Λ`-Metric and Median Metric Spaces

Constructions preserving `TauCeti.LambdaMetric` and median metric geometry:

1. **Connected graph `ℤ`-metrics**: `TauCeti.LambdaMetric.graphDist` turns the combinatorial
   path metric on a connected simple graph into a `Λ`-metric valued in `ℤ`.
2. **Ultrapowers of `Λ`-metric spaces**: `TauCeti.LambdaMetric.ultrapower` lifts any `Λ`-metric on
   `X` along an ultrafilter `φ` on `ι` to a `Filter.Germ (φ : Filter ι) Λ`-valued metric on
   `Filter.Germ (φ : Filter ι) X`.
3. **Finite `ℓ¹` products of `Λ`-metric spaces**: `TauCeti.LambdaMetric.prod` and
   `TauCeti.LambdaMetric.pi` form binary and finite indexed `ℓ¹` sums of `Λ`-metrics and preserve
   median interval additivity.
4. **Pointed `ℓ¹` products of real metric spaces**: `Metric.PointedL1Prod` forms the `ℓ¹` product
   of arbitrary families of pointed metric spaces `(X i, z i)`, carrying canonical `MetricSpace`,
   `CompleteSpace`, `MedianAlgebra`, and `MedianAlgebra.IsMedianMetricSpace` instances and an
   exact `IsometryEquiv` onto `lp (fun _ ↦ ℝ) 1` when `X i = ℝ` and `z i = 0`.
5. **Domain witnesses**: `Metric.PointedL1Prod (fun _ : ℕ ↦ ℝ) 0` is nonempty, nontrivial,
   complete, and median metric, while `TauCeti.LambdaMetric.prod (self ℤ) (self ℤ)` on `ℤ × ℤ`
   satisfies median additivity yet fails to be a `ℤ`-tree via the four-point diamond
   `{(0, 0), (1, 0), (0, 1), (1, 1)}`.

## Main declarations

* `TauCeti.LambdaMetric.graphDist`, `TauCeti.LambdaMetric.graphDist_def`,
  `TauCeti.LambdaMetric.graphDist_apply`, `TauCeti.LambdaMetric.graphDist_eq_one_iff_adj`
* `TauCeti.LambdaMetric.ultrapower`, `TauCeti.LambdaMetric.ultrapower_def`,
  `TauCeti.LambdaMetric.ultrapower_apply`, `TauCeti.LambdaMetric.ultrapower_const`
* `TauCeti.LambdaMetric.prod`, `TauCeti.LambdaMetric.prod_def`,
  `TauCeti.LambdaMetric.prod_apply`, `TauCeti.LambdaMetric.prod_dist_eq_add_of_median_eq`,
  `TauCeti.LambdaMetric.prod_dist_eq_add_median`
* `TauCeti.LambdaMetric.pi`, `TauCeti.LambdaMetric.pi_def`, `TauCeti.LambdaMetric.pi_apply`,
  `TauCeti.LambdaMetric.pi_dist_eq_add_of_median_eq`, `TauCeti.LambdaMetric.pi_dist_eq_add_median`
* `Metric.PointedL1Prod`, `Metric.pointedL1Prod_def`, `Metric.PointedL1Prod.instMetricSpace`,
  `Metric.PointedL1Prod.dist_eq`, `Metric.PointedL1Prod.instCompleteSpace`,
  `Metric.PointedL1Prod.instMedianAlgebra`, `Metric.PointedL1Prod.instIsMedianMetricSpace`,
  `Metric.PointedL1Prod.toLpEquiv`
* `TauCeti.LambdaMetric.not_isTree_prod_self_int`, `Metric.pointedL1Prod_nat_real_witness`
-/

public section

open Filter Set
open scoped ENNReal Topology

/-! ### Graph metrics, ultrapowers, and finite `ℓ¹` products of `Λ`-metrics -/

namespace TauCeti.LambdaMetric

open PaperLib

section GraphDist

/-- The path metric of a connected simple graph, viewed as a `ℤ`-valued `Λ`-metric. -/
@[expose]
noncomputable def graphDist {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    LambdaMetric ℤ V where
  toFun u v := (G.dist u v : ℤ)
  refl' u := by simp
  symm' u v := by simp [SimpleGraph.dist_comm]
  triangle' u v w := by exact_mod_cast hconn.dist_triangle
  eq_of_eq_zero' {u v} h := hconn.dist_eq_zero_iff.mp (Int.natCast_eq_zero.mp h)

/-- Definitional formula for `TauCeti.LambdaMetric.graphDist`. -/
theorem graphDist_def {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    ⇑(graphDist G hconn) = fun u v ↦ (G.dist u v : ℤ) :=
  rfl

/-- Evaluation of `TauCeti.LambdaMetric.graphDist` on a pair of vertices. -/
@[simp, grind =]
theorem graphDist_apply {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) (u v : V) :
    graphDist G hconn u v = (G.dist u v : ℤ) :=
  rfl

/-- Two vertices in a connected simple graph are at `graphDist` equal to `1` if and only if they
are adjacent. -/
theorem graphDist_eq_one_iff_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {u v : V} :
    graphDist G hconn u v = 1 ↔ G.Adj u v := by
  rw [graphDist_apply, Nat.cast_eq_one, SimpleGraph.dist_eq_one_iff_adj]

end GraphDist

section Ultrapower

/-- The ultraproduct `Λ`-metric on `Filter.Germ (φ : Filter ι) X` valued in the ultrapower ordered
abelian group `Filter.Germ (φ : Filter ι) Λ`. -/
@[expose]
noncomputable def ultrapower {ι : Type*} (φ : Ultrafilter ι) {Λ X : Type*}
    [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] (d : LambdaMetric Λ X) :
    LambdaMetric (Filter.Germ (φ : Filter ι) Λ) (Filter.Germ (φ : Filter ι) X) where
  toFun x y := Filter.Germ.map₂ (fun a b ↦ d a b) x y
  refl' x := Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun i ↦ d.refl (f i)
  symm' x y := Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun i ↦ d.symm (f i) (g i)
  triangle' x y z := Filter.Germ.inductionOn₃ x y z fun f g h ↦ by
    change ((fun i ↦ d (f i) (h i)) : Filter.Germ (φ : Filter ι) Λ) ≤
      ((fun i ↦ d (f i) (g i) + d (g i) (h i)) : Filter.Germ (φ : Filter ι) Λ)
    exact Filter.Germ.coe_le.mpr <| Filter.Eventually.of_forall fun i ↦ d.triangle (f i) (g i) (h i)
  eq_of_eq_zero' {x y} h := Filter.Germ.inductionOn₂ x y (fun f g hfg ↦
    Filter.Germ.coe_eq.mpr <| (Filter.Germ.coe_eq.mp hfg).mono fun i hi ↦ d.eq_of_eq_zero' hi) h

/-- Definitional formula for `TauCeti.LambdaMetric.ultrapower`. -/
theorem ultrapower_def {ι : Type*} (φ : Ultrafilter ι) {Λ X : Type*}
    [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] (d : LambdaMetric Λ X) :
    ⇑(ultrapower φ d) = Filter.Germ.map₂ (fun a b ↦ d a b) :=
  rfl

/-- Evaluation of `TauCeti.LambdaMetric.ultrapower` on function germs. -/
@[simp, grind =]
theorem ultrapower_apply {ι : Type*} (φ : Ultrafilter ι) {Λ X : Type*}
    [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] (d : LambdaMetric Λ X)
    (f g : ι → X) :
    ultrapower φ d (f : Filter.Germ (φ : Filter ι) X) (g : Filter.Germ (φ : Filter ι) X) =
      ((fun i ↦ d (f i) (g i)) : Filter.Germ (φ : Filter ι) Λ) :=
  rfl

/-- Evaluation of `TauCeti.LambdaMetric.ultrapower` on constant germs agrees with the diagonal
embedding of `Λ`. -/
@[simp]
theorem ultrapower_const {ι : Type*} (φ : Ultrafilter ι) {Λ X : Type*}
    [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] (d : LambdaMetric Λ X)
    (a b : X) :
    ultrapower φ d (↑a : Filter.Germ (φ : Filter ι) X) (↑b : Filter.Germ (φ : Filter ι) X) =
      ↑(d a b) :=
  rfl

end Ultrapower

section FiniteProducts

/-- The binary `ℓ¹` product `Λ`-metric `(x, y) ↦ d₁ x.1 y.1 + d₂ x.2 y.2` on `X₁ × X₂`. -/
@[expose]
def prod {Λ X₁ X₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    (d₁ : LambdaMetric Λ X₁) (d₂ : LambdaMetric Λ X₂) : LambdaMetric Λ (X₁ × X₂) where
  toFun x y := d₁ x.1 y.1 + d₂ x.2 y.2
  refl' x := by simp
  symm' x y := by rw [d₁.symm, d₂.symm]
  triangle' x y z := by
    calc
      d₁ x.1 z.1 + d₂ x.2 z.2 ≤ (d₁ x.1 y.1 + d₁ y.1 z.1) + (d₂ x.2 y.2 + d₂ y.2 z.2) :=
        add_le_add (d₁.triangle x.1 y.1 z.1) (d₂.triangle x.2 y.2 z.2)
      _ = (d₁ x.1 y.1 + d₂ x.2 y.2) + (d₁ y.1 z.1 + d₂ y.2 z.2) := add_add_add_comm ..
  eq_of_eq_zero' {x y} h := by
    have h0 := (add_eq_zero_iff_of_nonneg (d₁.nonneg x.1 y.1) (d₂.nonneg x.2 y.2)).mp h
    exact Prod.ext (d₁.eq_zero_iff.mp h0.1) (d₂.eq_zero_iff.mp h0.2)

/-- Definitional formula for `TauCeti.LambdaMetric.prod`. -/
theorem prod_def {Λ X₁ X₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    (d₁ : LambdaMetric Λ X₁) (d₂ : LambdaMetric Λ X₂) :
    ⇑(prod d₁ d₂) = fun x y ↦ d₁ x.1 y.1 + d₂ x.2 y.2 :=
  rfl

/-- Evaluation of `TauCeti.LambdaMetric.prod`. -/
@[simp, grind =]
theorem prod_apply {Λ X₁ X₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    (d₁ : LambdaMetric Λ X₁) (d₂ : LambdaMetric Λ X₂) (x y : X₁ × X₂) :
    prod d₁ d₂ x y = d₁ x.1 y.1 + d₂ x.2 y.2 :=
  rfl

/-- Median interval additivity passes to the binary `ℓ¹` product `TauCeti.LambdaMetric.prod`
when stated via `median a b c = c`. -/
theorem prod_dist_eq_add_of_median_eq {Λ X₁ X₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] [MedianAlgebra X₁] [MedianAlgebra X₂]
    {d₁ : LambdaMetric Λ X₁} {d₂ : LambdaMetric Λ X₂}
    (h₁ : ∀ a b c : X₁, median a b c = c → d₁ a b = d₁ a c + d₁ c b)
    (h₂ : ∀ a b c : X₂, median a b c = c → d₂ a b = d₂ a c + d₂ c b)
    {x y z : X₁ × X₂} (hmed : median x y z = z) :
    prod d₁ d₂ x y = prod d₁ d₂ x z + prod d₁ d₂ z y := by
  have h1 : median x.1 y.1 z.1 = z.1 := congrArg Prod.fst hmed
  have h2 : median x.2 y.2 z.2 = z.2 := congrArg Prod.snd hmed
  simp only [prod_apply, h₁ x.1 y.1 z.1 h1, h₂ x.2 y.2 z.2 h2]
  exact add_add_add_comm ..

/-- Median interval additivity passes to the binary `ℓ¹` product `TauCeti.LambdaMetric.prod`. -/
theorem prod_dist_eq_add_median {Λ X₁ X₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] [MedianAlgebra X₁] [MedianAlgebra X₂]
    {d₁ : LambdaMetric Λ X₁} {d₂ : LambdaMetric Λ X₂}
    (h₁ : ∀ a b c : X₁, d₁ a b = d₁ a (median a b c) + d₁ (median a b c) b)
    (h₂ : ∀ a b c : X₂, d₂ a b = d₂ a (median a b c) + d₂ (median a b c) b)
    (x y z : X₁ × X₂) :
    prod d₁ d₂ x y = prod d₁ d₂ x (median x y z) + prod d₁ d₂ (median x y z) y := by
  simp only [prod_apply, Prod.median_apply, h₁ x.1 y.1 z.1, h₂ x.2 y.2 z.2]
  exact add_add_add_comm ..

/-- The finite `ℓ¹` product `Λ`-metric `(x, y) ↦ ∑ i, d i (x i) (y i)` on `∀ i, X i`. -/
@[expose]
def pi {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    {ι : Type*} [Fintype ι] {X : ι → Type*} (d : ∀ i, LambdaMetric Λ (X i)) :
    LambdaMetric Λ (∀ i, X i) where
  toFun x y := ∑ i, d i (x i) (y i)
  refl' x := by simp
  symm' x y := Finset.sum_congr rfl fun i _ ↦ (d i).symm (x i) (y i)
  triangle' x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (d i).triangle (x i) (y i) (z i)
  eq_of_eq_zero' {x y} h := by
    have hall : ∀ i ∈ Finset.univ, d i (x i) (y i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (d i).nonneg (x i) (y i)).mp h
    exact funext fun i ↦ (d i).eq_zero_iff.mp (hall i (Finset.mem_univ i))

/-- Definitional formula for `TauCeti.LambdaMetric.pi`. -/
theorem pi_def {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    {ι : Type*} [Fintype ι] {X : ι → Type*} (d : ∀ i, LambdaMetric Λ (X i)) :
    ⇑(pi d) = fun x y ↦ ∑ i, d i (x i) (y i) :=
  rfl

/-- Evaluation of `TauCeti.LambdaMetric.pi`. -/
@[simp, grind =]
theorem pi_apply {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    {ι : Type*} [Fintype ι] {X : ι → Type*} (d : ∀ i, LambdaMetric Λ (X i))
    (x y : ∀ i, X i) :
    pi d x y = ∑ i, d i (x i) (y i) :=
  rfl

/-- Median interval additivity passes to the finite `ℓ¹` product `TauCeti.LambdaMetric.pi`
when stated via `median a b c = c`. -/
theorem pi_dist_eq_add_of_median_eq {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MedianAlgebra (X i)] {d : ∀ i, LambdaMetric Λ (X i)}
    (h : ∀ i (a b c : X i), median a b c = c → d i a b = d i a c + d i c b)
    {x y z : ∀ i, X i} (hmed : median x y z = z) :
    pi d x y = pi d x z + pi d z y := by
  simp only [pi_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ h i (x i) (y i) (z i) ?_
  simpa only [Pi.median_apply] using congrFun hmed i

/-- Median interval additivity passes to the finite `ℓ¹` product `TauCeti.LambdaMetric.pi`. -/
theorem pi_dist_eq_add_median {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MedianAlgebra (X i)] {d : ∀ i, LambdaMetric Λ (X i)}
    (h : ∀ i (a b c : X i), d i a b = d i a (median a b c) + d i (median a b c) b)
    (x y z : ∀ i, X i) :
    pi d x y = pi d x (median x y z) + pi d (median x y z) y := by
  simp only [pi_apply, Pi.median_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h i (x i) (y i) (z i)

end FiniteProducts

section LambdaProductWitnesses

/-- The `ℓ¹` product `ℤ`-metric `prod (self ℤ) (self ℤ)` on `ℤ × ℤ` satisfies median additivity
for the coordinatewise linear-order median algebra, yet is not a `ℤ`-tree because the four-point
diamond `{(0, 0), (1, 0), (0, 1), (1, 1)}` produces two distinct segments from `(0, 0)` to
`(1, 1)`. -/
theorem not_isTree_prod_self_int : ¬ (prod (self ℤ) (self ℤ)).IsTree := by
  intro hd
  set d := prod (self ℤ) (self ℤ)
  have h1 : d (0, 0) (1, 0) = 1 := by simp [d, prod_apply, self_apply]
  have h2 : d (1, 0) (1, 1) = 1 := by simp [d, prod_apply, self_apply]
  have h3 : d (0, 0) (1, 1) = 2 := by simp [d, prod_apply, self_apply]
  have h4 : d (0, 0) (0, 1) = 1 := by simp [d, prod_apply, self_apply]
  have h5 : d (0, 1) (1, 1) = 1 := by simp [d, prod_apply, self_apply]
  have hσ : d.IsSegment ({(0, 0), (1, 0), (1, 1)} : Set (ℤ × ℤ)) (0, 0) (1, 1) :=
    isSegment_triple h1 h2 h3
  have hτ : d.IsSegment ({(0, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)) (0, 0) (1, 1) :=
    isSegment_triple h4 h5 h3
  have heq := hd.isSegment_unique hσ hτ
  have hmem : ((1, 0) : ℤ × ℤ) ∈ ({(0, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)) := by
    rw [← heq]
    simp
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
  omega

/-- The `ℓ¹` product `ℤ`-metric `prod (self ℤ) (self ℤ)` on `ℤ × ℤ` satisfies median interval
additivity. -/
theorem prod_self_int_dist_eq_add_median (x y z : ℤ × ℤ) :
    let _ := @DistribLattice.toMedianAlgebra ℤ _
    prod (self ℤ) (self ℤ) x y =
      prod (self ℤ) (self ℤ) x (median x y z) + prod (self ℤ) (self ℤ) (median x y z) y := by
  let _ := @DistribLattice.toMedianAlgebra ℤ _
  have h1d (a b c : ℤ) :
      |a - b| = |a - ((a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a))| +
        |((a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a)) - b| := by
    rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
      rcases le_total b c with h3 | h3
    all_goals
      simp only [inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right,
        max_self, h1, h2, h3, sub_self, abs_zero]
      try rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      try rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      try rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      try rw [abs_of_nonpos (sub_nonpos.mpr h2)]
      try rw [abs_of_nonneg (sub_nonneg.mpr h3)]
      try rw [abs_of_nonpos (sub_nonpos.mpr h3)]
      omega
  refine prod_dist_eq_add_median (fun a b c ↦ ?_) (fun a b c ↦ ?_) x y z <;>
  · simp only [self_apply, DistribLattice.toMedianAlgebra_median]
    exact h1d a b c

end LambdaProductWitnesses

end TauCeti.LambdaMetric

/-! ### Pointed `ℓ¹` products of arbitrary families of metric spaces -/

namespace Metric

open PaperLib

/-- The pointed `ℓ¹` product of a family of metric spaces `(X i)` relative to a basepoint
`z : ∀ i, X i`, consisting of tuples `x` such that `∑' i, dist (x i) (z i)` converges. -/
@[expose]
def PointedL1Prod {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)] (z : ∀ i, X i) :
    Type _ :=
  {x : ∀ i, X i // Summable fun i ↦ dist (x i) (z i)}

/-- Definitional unfolding of `Metric.PointedL1Prod`. -/
theorem pointedL1Prod_def {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)]
    (z : ∀ i, X i) :
    PointedL1Prod X z = {x : ∀ i, X i // Summable fun i ↦ dist (x i) (z i)} :=
  rfl

namespace PointedL1Prod

section MetricStructure

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {z : ∀ i, X i}

/-- Interpret a point of `Metric.PointedL1Prod X z` as a dependent function `∀ i, X i`. -/
instance coeFun : CoeFun (PointedL1Prod X z) fun _ ↦ ∀ i, X i :=
  ⟨Subtype.val⟩

/-- Two elements of `Metric.PointedL1Prod X z` are equal if and only if they agree at every
coordinate. -/
@[ext]
theorem ext {x y : PointedL1Prod X z} (h : ∀ i, x i = y i) : x = y :=
  Subtype.ext (funext h)

/-- Evaluation of a constructed point `⟨x, hx⟩ : PointedL1Prod X z` at coordinate `i`. -/
@[simp]
theorem coe_mk (x : ∀ i, X i) (hx : Summable fun i ↦ dist (x i) (z i)) (i : ι) :
    ((⟨x, hx⟩ : PointedL1Prod X z) : ∀ i, X i) i = x i :=
  rfl

/-- Every element of `Metric.PointedL1Prod X z` has summable distances to the basepoint `z`. -/
theorem summable (x : PointedL1Prod X z) : Summable fun i ↦ dist (x i) (z i) :=
  x.2

variable (X z) in
/-- The canonical basepoint of `Metric.PointedL1Prod X z`, given by `z`. -/
@[expose]
def basepoint : PointedL1Prod X z :=
  ⟨z, by simp⟩

@[simp]
theorem basepoint_apply (i : ι) : basepoint X z i = z i :=
  rfl

instance : Inhabited (PointedL1Prod X z) :=
  ⟨basepoint X z⟩

/-- Pairwise coordinate distances are summable for any two points of `Metric.PointedL1Prod X z`. -/
theorem summable_dist (x y : PointedL1Prod X z) : Summable fun i ↦ dist (x i) (y i) :=
  Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
    (fun i ↦ dist_triangle_right (x i) (y i) (z i)) (x.2.add y.2)

/-- The `ℓ¹` metric on `Metric.PointedL1Prod X z`, given by `dist x y = ∑' i, dist (x i) (y i)`. -/
noncomputable instance instMetricSpace : MetricSpace (PointedL1Prod X z) where
  dist x y := ∑' i, dist (x i) (y i)
  dist_self x := by simp
  dist_comm x y := tsum_congr fun i ↦ dist_comm (x i) (y i)
  dist_triangle x y w := by
    calc
      ∑' i, dist (x i) (w i)
        ≤ ∑' i, (dist (x i) (y i) + dist (y i) (w i)) :=
          (summable_dist x w).tsum_le_tsum (fun i ↦ dist_triangle (x i) (y i) (w i))
            ((summable_dist x y).add (summable_dist y w))
      _ = (∑' i, dist (x i) (y i)) + ∑' i, dist (y i) (w i) :=
          (summable_dist x y).tsum_add (summable_dist y w)
  eq_of_dist_eq_zero {x y} h := by
    have hsum : HasSum (fun i ↦ dist (x i) (y i)) 0 := h ▸ (summable_dist x y).hasSum
    have hall := (hasSum_zero_iff_of_nonneg fun i ↦ dist_nonneg).mp hsum
    exact ext fun i ↦ dist_eq_zero.mp (congrFun hall i)

/-- Formula for `dist` on `Metric.PointedL1Prod X z`. -/
theorem dist_eq (x y : PointedL1Prod X z) : dist x y = ∑' i, dist (x i) (y i) :=
  rfl

/-- Each coordinate distance is bounded above by the `ℓ¹` distance. -/
theorem dist_apply_le_dist (x y : PointedL1Prod X z) (i : ι) : dist (x i) (y i) ≤ dist x y :=
  (summable_dist x y).le_tsum i fun _ _ ↦ dist_nonneg

/-- `Metric.PointedL1Prod X z` is complete whenever every factor `X i` is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (X i)] :
    CompleteSpace (PointedL1Prod X z) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have tendsto_sum (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
      Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcoord_cauchy (i : ι) : CauchySeq (fun n ↦ u n i) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ (dist_apply_le_dist (u m) (u n) i).trans_lt (hN m hm n hn)⟩
  choose y hy using fun i ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy i)
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  let C : ℝ := R + dist (u 0) (basepoint X z)
  have hy_sum_le (s : Finset ι) : ∑ i ∈ s, dist (y i) (z i) ≤ C := by
    have htend : Tendsto (fun n ↦ ∑ i ∈ s, dist (u n i) (z i)) atTop
        (𝓝 (∑ i ∈ s, dist (y i) (z i))) :=
      tendsto_sum s _ _ fun i _ ↦ (hy i).dist tendsto_const_nhds
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hfin : ∑ i ∈ s, dist (u n i) (z i) ≤ dist (u n) (basepoint X z) := by
      simpa only [dist_eq, basepoint_apply] using
        (u n).2.sum_le_tsum s fun _ _ ↦ dist_nonneg
    have htri : dist (u n) (basepoint X z) ≤ R + dist (u 0) (basepoint X z) := by
      have h0 : dist (u n) (u 0) ≤ R := (hR n 0).le
      have htri0 := dist_triangle (u n) (u 0) (basepoint X z)
      linarith
    exact hfin.trans htri
  have hy_summable : Summable fun i ↦ dist (y i) (z i) :=
    summable_of_sum_le (fun _ ↦ dist_nonneg) hy_sum_le
  let y' : PointedL1Prod X z := ⟨y, hy_summable⟩
  refine ⟨y', Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpart (s : Finset ι) : ∑ i ∈ s, dist (u n i) (y' i) ≤ ε / 2 := by
    have htend : Tendsto (fun m ↦ ∑ i ∈ s, dist (u n i) (u m i)) atTop
        (𝓝 (∑ i ∈ s, dist (u n i) (y' i))) :=
      tendsto_sum s _ _ fun i _ ↦ tendsto_const_nhds.dist (hy i)
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hfin : ∑ i ∈ s, dist (u n i) (u m i) ≤ dist (u n) (u m) :=
      (summable_dist (u n) (u m)).sum_le_tsum s fun _ _ ↦ dist_nonneg
    exact hfin.trans (hN n hn m hm).le
  have htsum : dist (u n) y' ≤ ε / 2 :=
    (summable_dist (u n) y').tsum_le_of_sum_le hpart
  linarith

end MetricStructure

section MedianStructure

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {z : ∀ i, X i}
  [∀ i, MedianAlgebra (X i)] [∀ i, MedianAlgebra.IsMedianMetricSpace (X i)]

/-- Coordinatewise `MedianAlgebra` structure on `Metric.PointedL1Prod X z`. -/
instance instMedianAlgebra : MedianAlgebra (PointedL1Prod X z) where
  median x y w := ⟨fun i ↦ median (x i) (y i) (w i), by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
      ((x.2.add y.2).add w.2)
    have hmed := MedianAlgebra.dist_median_le_sum (x i) (y i) (w i) (z i) (z i) (z i)
    rwa [MedianAlgebra.median_self_left] at hmed⟩
  median_comm_right x y w := ext fun i ↦ MedianAlgebra.median_comm_right (x i) (y i) (w i)
  median_comm_left x y w := ext fun i ↦ MedianAlgebra.median_comm_left (x i) (y i) (w i)
  median_self_left x y := ext fun i ↦ MedianAlgebra.median_self_left (x i) (y i)
  median_distrib x y w u v := ext fun i ↦ MedianAlgebra.median_distrib (x i) (y i) (w i) (u i) (v i)

/-- Coordinatewise evaluation of `median` on `Metric.PointedL1Prod X z`. -/
@[simp, grind =]
theorem median_apply (x y w : PointedL1Prod X z) (i : ι) :
    median x y w i = median (x i) (y i) (w i) :=
  rfl

/-- `Metric.PointedL1Prod X z` of median metric spaces is a median metric space. -/
instance instIsMedianMetricSpace : MedianAlgebra.IsMedianMetricSpace (PointedL1Prod X z) where
  dist_eq_add_median x y w := by
    simp only [dist_eq]
    rw [← (summable_dist x (median x y w)).tsum_add (summable_dist (median x y w) y)]
    simp only [median_apply]
    exact tsum_congr fun i ↦ MedianAlgebra.dist_eq_add_median_left (x i) (y i) (w i)

end MedianStructure

section LpEquivalence

/-- Canonical isometric equivalence between `Metric.PointedL1Prod (fun _ : ι ↦ ℝ) (fun _ ↦ 0)`
and `lp (fun _ : ι ↦ ℝ) 1`. -/
@[expose]
noncomputable def toLpEquiv (ι : Type*) :
    PointedL1Prod (fun _ : ι ↦ ℝ) (fun _ ↦ 0) ≃ᵢ lp (fun _ : ι ↦ ℝ) 1 where
  toFun x := ⟨x.1, (memℓp_gen_iff (by simp : (0 : ℝ) < ((1 : ℝ≥0∞).toReal))).mpr (by
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, Real.dist_eq] using x.2)⟩
  invFun f := ⟨f.1, by
    have h := (memℓp_gen_iff (by simp : (0 : ℝ) < ((1 : ℝ≥0∞).toReal))).mp f.2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, Real.dist_eq] using h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    have hpos : (0 : ℝ) < ((1 : ℝ≥0∞).toReal) := by simp
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow hpos]
    simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, lp.coeFn_sub,
      Pi.sub_apply, Real.norm_eq_abs, Real.dist_eq]
    rfl

/-- Definitional formula for `Metric.PointedL1Prod.toLpEquiv`. -/
theorem toLpEquiv_def (ι : Type*) (x : PointedL1Prod (fun _ : ι ↦ ℝ) (fun _ ↦ 0)) :
    (toLpEquiv ι x : ∀ _ : ι, ℝ) = x :=
  rfl

/-- Coordinate evaluation of `Metric.PointedL1Prod.toLpEquiv`. -/
@[simp, grind =]
theorem toLpEquiv_apply (ι : Type*) (x : PointedL1Prod (fun _ : ι ↦ ℝ) (fun _ ↦ 0)) (i : ι) :
    toLpEquiv ι x i = x i :=
  rfl

/-- Coordinate evaluation of `(Metric.PointedL1Prod.toLpEquiv ι).symm`. -/
@[simp, grind =]
theorem toLpEquiv_symm_apply (ι : Type*) (f : lp (fun _ : ι ↦ ℝ) 1) (i : ι) :
    (toLpEquiv ι).symm f i = f i :=
  rfl

end LpEquivalence

end PointedL1Prod

/-- Non-trivial domain witness: `PointedL1Prod (fun _ : ℕ ↦ ℝ) 0` is nonempty, nontrivial,
complete, and a median metric space. -/
theorem pointedL1Prod_nat_real_witness :
    Nonempty (PointedL1Prod (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ)) ∧
    Nontrivial (PointedL1Prod (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ)) ∧
    CompleteSpace (PointedL1Prod (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ)) ∧
    @MedianAlgebra.IsMedianMetricSpace (PointedL1Prod (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ))
      (@PointedL1Prod.instMedianAlgebra ℕ (fun _ ↦ ℝ) _ (0 : ℕ → ℝ)
        (fun _ ↦ @DistribLattice.toMedianAlgebra ℝ _)
        (fun _ ↦ MedianAlgebra.real_isMedianMetricSpace)) _ := by
  have hgeom : Summable fun n : ℕ ↦ dist ((1 / 2 : ℝ) ^ n) (0 : ℝ) := by
    have hnorm : (fun n : ℕ ↦ dist ((1 / 2 : ℝ) ^ n) (0 : ℝ)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [hnorm]
    exact summable_geometric_two
  let p : PointedL1Prod (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ) := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hgeom⟩
  have hne : p ≠ PointedL1Prod.basepoint (fun _ : ℕ ↦ ℝ) (0 : ℕ → ℝ) := by
    intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [p] at h0
  exact ⟨inferInstance, ⟨⟨p, PointedL1Prod.basepoint _ _, hne⟩⟩, inferInstance,
    @PointedL1Prod.instIsMedianMetricSpace ℕ (fun _ ↦ ℝ) _ (0 : ℕ → ℝ)
      (fun _ ↦ @DistribLattice.toMedianAlgebra ℝ _)
      (fun _ ↦ MedianAlgebra.real_isMedianMetricSpace)⟩

end Metric
