module

public import PaperLib.Optimization.FirstOrder.BlockCoordinate.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Defs.Filter

import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Cyclic Block-Coordinate Descent Stationarity

Convergence of cyclic block-coordinate descent (nonlinear Gauss–Seidel across `m` blocks) on
Cartesian products of closed convex sets in finite-dimensional normed spaces, following Bertsekas
(*Nonlinear Programming*, 2018, Prop. 3.7.1):

1. **Product feasible sets, cyclic sweep prefixes, and variational stationarity**:
   `Optimization.productBlockSet`, `Optimization.cyclicSweepPrefix`,
   `Optimization.IsCyclicBlockSeq`, and `Optimization.IsStationaryOn` (with unconstrained gradient
   equivalence `Optimization.isStationaryOn_univ_iff`), together with all-time feasibility and
   stagewise objective monotonicity along cyclic trajectories.
2. **Slice-convexity segment monotonicity and Nash-to-stationary bridge**:
   `Optimization.convexOn_segment_antitone_to_min` proves that every convex function on a convex set
   is automatically antitone along line segments toward any constrained minimizer, and
   `Optimization.isStationaryOn_of_isBlockCoordMinOn` lifts block-coordinate minimality on a product
   of convex sets to the joint first-order variational inequality via
   `PaperLib.Optimization.hasFDerivAt_blockInsert` and
   `PaperLib.Optimization.sum_blockEmbedCLM_sub`.
3. **Bertsekas cyclic block-coordinate stationarity theorem**:
   `Optimization.isBlockCoordMinOn_of_tendsto_subseq_isCyclicBlockSeq`,
   `Optimization.isBlockCoordMinOn_of_mapClusterPt_isCyclicBlockSeq`,
   `Optimization.isStationaryOn_of_tendsto_subseq_isCyclicBlockSeq`,
   `Optimization.isStationaryOn_of_mapClusterPt_isCyclicBlockSeq`, and the `ContDiff ℝ 1`,
   slice-`ConvexOn`, and Hilbert slice-`StrongConvexOn` specializations establish that under unique
   block minimizers and segment monotonicity toward each block minimizer, every cluster point of a
   cyclic block-coordinate descent sequence is both a block-coordinate minimum and a variational
   stationary point.
4. **Concrete witnesses and sharpness counterexamples**:
   a strictly convex coupled quadratic on `[0, 1] × [0, 1]` with infinite geometric convergence, a
   nonsmooth convex sharpness example on `[0, 1] × [0, 1]` with unique slice minimizers failing
   stationarity, and a smooth three-block cyclic counterexample with segment monotonicity failing
   uniqueness whose cluster point is neither block-coordinate minimal nor stationary.

## Main declarations

- `Optimization.productBlockSet`, `Optimization.productBlockSet_def`,
  `Optimization.mem_productBlockSet_iff`, `Optimization.blockSlice_productBlockSet`,
  `Optimization.blockInsert_mem_productBlockSet`, `Optimization.isClosed_productBlockSet`,
  `Optimization.convex_productBlockSet`.
- `Optimization.cyclicSweepPrefix`, `Optimization.cyclicSweepPrefix_def`,
  `Optimization.cyclicSweepPrefix_apply`, `Optimization.cyclicSweepPrefix_zero`,
  `Optimization.cyclicSweepPrefix_lt`, `Optimization.cyclicSweepPrefix_ge`,
  `Optimization.blockInsert_cyclicSweepPrefix`,
  `Optimization.blockInsert_cyclicSweepPrefix_last`,
  `Optimization.cyclicSweepPrefix_mem_productBlockSet`.
- `Optimization.IsCyclicBlockSeq`, `Optimization.isCyclicBlockSeq_def`,
  `Optimization.isCyclicBlockSeq_iff`, `Optimization.mem_of_isCyclicBlockSeq`,
  `Optimization.cost_insert_le_prefix_of_isCyclicBlockSeq`,
  `Optimization.cost_succ_le_insert_of_isCyclicBlockSeq`,
  `Optimization.cost_prefix_le_of_isCyclicBlockSeq`,
  `Optimization.cost_succ_le_of_isCyclicBlockSeq`, `Optimization.antitone_of_isCyclicBlockSeq`.
- `Optimization.IsStationaryOn`, `Optimization.isStationaryOn_def`,
  `Optimization.isStationaryOn_iff`, `Optimization.isStationaryOn_univ_iff`.
- `Optimization.convexOn_segment_antitone_to_min`,
  `Optimization.isStationaryOn_of_isBlockCoordMinOn`.
- `Optimization.isBlockCoordMinOn_of_tendsto_subseq_isCyclicBlockSeq`,
  `Optimization.isBlockCoordMinOn_of_mapClusterPt_isCyclicBlockSeq`,
  `Optimization.isStationaryOn_of_tendsto_subseq_isCyclicBlockSeq`,
  `Optimization.isStationaryOn_of_mapClusterPt_isCyclicBlockSeq`,
  `Optimization.isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_contDiff`,
  `Optimization.isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_convexOn`,
  `Optimization.isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_strongConvexOn`.
- `Optimization.strictConvex_quad2D_cyclic_witness`,
  `Optimization.nonsmooth_sharpness_2D_witness`,
  `Optimization.nonunique_nonstationary_3D_witness`.
-/

public section

open PaperLib.Optimization Filter Set WithLp
open scoped Topology BigOperators

namespace Optimization

/-! ### 1. Product Feasible Sets, Cyclic Sweep Prefixes, and Stationarity -/

section ProductBlockSet

variable {ι : Type*} {E : ι → Type*}

/-- Cartesian product feasible set `{x : PiLp 2 E | ∀ i, x i ∈ X i}` in `PiLp 2 E`. -/
def productBlockSet (X : ∀ i : ι, Set (E i)) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ X i}

/-- Definitional unfolding of `Optimization.productBlockSet`. -/
theorem productBlockSet_def (X : ∀ i : ι, Set (E i)) :
    productBlockSet X = {x : PiLp 2 E | ∀ i, x i ∈ X i} := by
  rfl

/-- Membership characterization for `Optimization.productBlockSet`. -/
theorem mem_productBlockSet_iff {X : ∀ i : ι, Set (E i)} {x : PiLp 2 E} :
    x ∈ productBlockSet X ↔ ∀ i, x i ∈ X i := Iff.rfl

/-- Every coordinate block slice of `productBlockSet X` through a feasible point `x` equals `X i`.
-/
theorem blockSlice_productBlockSet {X : ∀ j : ι, Set (E j)} {x : PiLp 2 E}
    (hx : x ∈ productBlockSet X) (i : ι) :
    blockSlice (productBlockSet X) x i = X i :=
  blockSlice_pi_eq (productBlockSet_def X) hx i

/-- Inserting `u ∈ X i` into block `i` of `x ∈ productBlockSet X` remains in `productBlockSet X`.
-/
theorem blockInsert_mem_productBlockSet {X : ∀ j : ι, Set (E j)} {x : PiLp 2 E}
    (hx : x ∈ productBlockSet X) {i : ι} {u : E i} (hu : u ∈ X i) :
    blockInsert x i u ∈ productBlockSet X := by
  rw [← mem_blockSlice_iff, blockSlice_productBlockSet hx i]
  exact hu

/-- Closedness of every factor set `X i` implies closedness of `productBlockSet X` in `PiLp 2 E`.
-/
theorem isClosed_productBlockSet [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)}
    (hX : ∀ i, IsClosed (X i)) : IsClosed (productBlockSet X) := by
  have heq : productBlockSet X = ⋂ i : ι, (fun x : PiLp 2 E ↦ x i) ⁻¹' X i := by
    ext x
    simp [mem_productBlockSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ (hX i).preimage (PiLp.continuous_apply 2 E i)

/-- Convexity of every factor set `X i` implies convexity of `productBlockSet X` in `PiLp 2 E`. -/
theorem convex_productBlockSet [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (productBlockSet X) := by
  intro x hx y hy a b ha hb hab i
  exact (hX i) (hx i) (hy i) ha hb hab

end ProductBlockSet

section CyclicSweep

variable {m : ℕ} {E : Fin m → Type*}

/-- Intermediate cyclic sweep vector combining coordinates `j < i` from `xNext` with coordinates
`i ≤ j` from `x`. -/
def cyclicSweepPrefix (x xNext : PiLp 2 E) (i : Fin m) : PiLp 2 E :=
  WithLp.toLp 2 fun j ↦ if j < i then xNext j else x j

/-- Definitional unfolding of `Optimization.cyclicSweepPrefix`. -/
theorem cyclicSweepPrefix_def (x xNext : PiLp 2 E) (i : Fin m) :
    cyclicSweepPrefix x xNext i = WithLp.toLp 2 fun j ↦ if j < i then xNext j else x j := by
  rfl

/-- Coordinatewise evaluation of `Optimization.cyclicSweepPrefix`. -/
theorem cyclicSweepPrefix_apply (x xNext : PiLp 2 E) (i j : Fin m) :
    cyclicSweepPrefix x xNext i j = if j < i then xNext j else x j := by
  rfl

/-- At block index `0`, `cyclicSweepPrefix x xNext 0` returns `x`. -/
@[simp, grind =]
theorem cyclicSweepPrefix_zero [NeZero m] (x xNext : PiLp 2 E) :
    cyclicSweepPrefix x xNext 0 = x := by
  ext j
  rw [cyclicSweepPrefix_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h (Fin.not_lt_zero j)

/-- For coordinates `j < i`, `cyclicSweepPrefix x xNext i j` returns `xNext j`. -/
@[simp, grind =]
theorem cyclicSweepPrefix_lt {x xNext : PiLp 2 E} {i j : Fin m} (h : j < i) :
    cyclicSweepPrefix x xNext i j = xNext j := by
  rw [cyclicSweepPrefix_apply, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- For coordinates `i ≤ j`, `cyclicSweepPrefix x xNext i j` returns `x j`. -/
@[simp, grind =]
theorem cyclicSweepPrefix_ge {x xNext : PiLp 2 E} {i j : Fin m} (h : i ≤ j) :
    cyclicSweepPrefix x xNext i j = x j := by
  rw [cyclicSweepPrefix_apply, ite_eq_right_iff]
  exact fun hlt ↦ absurd hlt (not_lt_of_ge h)

/-- Inserting `xNext i` into block `i` of `cyclicSweepPrefix x xNext i` advances the prefix to
`i + 1` when `(i : ℕ) + 1 < m`. -/
@[simp]
theorem blockInsert_cyclicSweepPrefix {x xNext : PiLp 2 E} {i : Fin m} (hi : (i : ℕ) + 1 < m) :
    blockInsert (cyclicSweepPrefix x xNext i) i (xNext i) =
      cyclicSweepPrefix x xNext ⟨(i : ℕ) + 1, hi⟩ := by
  ext j
  by_cases hji : j = i
  · subst hji
    rw [blockInsert_same, cyclicSweepPrefix_lt (Nat.lt_succ_self _)]
  · rw [blockInsert_ne hji]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [cyclicSweepPrefix_lt hlt, cyclicSweepPrefix_lt (hlt.trans (Nat.lt_succ_self _))]
    · have hle : (⟨(i : ℕ) + 1, hi⟩ : Fin m) ≤ j := Nat.succ_le_of_lt hgt
      rw [cyclicSweepPrefix_ge hgt.le, cyclicSweepPrefix_ge hle]

/-- Updating the final coordinate `(i : ℕ) + 1 = m` of `cyclicSweepPrefix x xNext i` to `xNext i`
yields `xNext`. -/
theorem blockInsert_cyclicSweepPrefix_last {x xNext : PiLp 2 E} {i : Fin m}
    (hi : (i : ℕ) + 1 = m) :
    blockInsert (cyclicSweepPrefix x xNext i) i (xNext i) = xNext := by
  ext j
  by_cases hji : j = i
  · subst hji
    rw [blockInsert_same]
  · rw [blockInsert_ne hji]
    have hne_val : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
    have hj_lt : (j : ℕ) < m := j.isLt
    have hlt : j < i := Fin.lt_def.mpr (by omega)
    rw [cyclicSweepPrefix_lt hlt]

/-- Whenever `x` and `xNext` lie in `productBlockSet X`, every `cyclicSweepPrefix x xNext i` also
lies in `productBlockSet X`. -/
@[simp]
theorem cyclicSweepPrefix_mem_productBlockSet {X : ∀ j : Fin m, Set (E j)}
    {x xNext : PiLp 2 E} (hx : x ∈ productBlockSet X) (hxNext : xNext ∈ productBlockSet X)
    (i : Fin m) :
    cyclicSweepPrefix x xNext i ∈ productBlockSet X := by
  intro j
  by_cases hji : j < i
  · rw [cyclicSweepPrefix_lt hji]
    exact hxNext j
  · rw [cyclicSweepPrefix_ge (not_lt.mp hji)]
    exact hx j

private def cyclicSweepStage (x xNext : PiLp 2 E) (k : ℕ) : PiLp 2 E :=
  WithLp.toLp 2 fun j : Fin m ↦ if (j : ℕ) < k then xNext j else x j

private lemma cyclicSweepStage_zero (x xNext : PiLp 2 E) :
    cyclicSweepStage x xNext 0 = x := by
  ext j
  simp [cyclicSweepStage]

private lemma cyclicSweepStage_self (x xNext : PiLp 2 E) :
    cyclicSweepStage x xNext m = xNext := by
  ext j
  have hj : (j : ℕ) < m := j.isLt
  change (if (j : ℕ) < m then xNext j else x j) = xNext j
  rw [ite_eq_left_iff]
  exact fun h ↦ absurd hj h

private lemma cyclicSweepStage_eq_prefix (x xNext : PiLp 2 E) {k : ℕ} (hk : k < m) :
    cyclicSweepStage x xNext k = cyclicSweepPrefix x xNext ⟨k, hk⟩ := by
  ext j
  rfl

private lemma cyclicSweepStage_succ (x xNext : PiLp 2 E) {k : ℕ} (hk : k < m) :
    cyclicSweepStage x xNext (k + 1) =
      blockInsert (cyclicSweepPrefix x xNext ⟨k, hk⟩) ⟨k, hk⟩ (xNext ⟨k, hk⟩) := by
  ext j
  by_cases hjk : (j : ℕ) = k
  · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
    subst hj
    change (if (⟨k, hk⟩ : Fin m).val < k + 1 then xNext ⟨k, hk⟩ else x ⟨k, hk⟩) =
      blockInsert (cyclicSweepPrefix x xNext ⟨k, hk⟩) ⟨k, hk⟩ (xNext ⟨k, hk⟩) ⟨k, hk⟩
    rw [blockInsert_same, ite_eq_left_iff]
    exact fun h ↦ absurd (Nat.lt_succ_self _) h
  · have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Fin.val h)
    rw [blockInsert_ne hjne]
    change (if (j : ℕ) < k + 1 then xNext j else x j) = cyclicSweepPrefix x xNext ⟨k, hk⟩ j
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hlt' : j < ⟨k, hk⟩ := hlt
      rw [cyclicSweepPrefix_lt hlt', ite_eq_left_iff]
      exact fun hnot ↦ absurd (hlt.trans (Nat.lt_succ_self k)) hnot
    · have hle' : (⟨k, hk⟩ : Fin m) ≤ j := hgt.le
      rw [cyclicSweepPrefix_ge hle', ite_eq_right_iff]
      exact fun hlt' ↦ absurd hlt' (by omega)

/-- Exact cyclic block-coordinate descent trajectory across `m` coordinate blocks over
`productBlockSet X`: `x 0 ∈ productBlockSet X` and at each sweep `k`, every coordinate `i : Fin m`
is updated in cyclic order `0, 1, ..., m - 1` to a minimizer over `X i` given the already updated
coordinates `j < i` of `x (k + 1)` and remaining coordinates `i ≤ j` of `x k`. -/
def IsCyclicBlockSeq (f : PiLp 2 E → ℝ) (X : ∀ i : Fin m, Set (E i))
    (x : ℕ → PiLp 2 E) : Prop :=
  x 0 ∈ productBlockSet X ∧
    ∀ k : ℕ, ∀ i : Fin m, x (k + 1) i ∈ X i ∧
      IsMinOn (fun u ↦ f (blockInsert (cyclicSweepPrefix (x k) (x (k + 1)) i) i u))
        (X i) (x (k + 1) i)

/-- Definitional unfolding of `Optimization.IsCyclicBlockSeq`. -/
theorem isCyclicBlockSeq_def (f : PiLp 2 E → ℝ) (X : ∀ i : Fin m, Set (E i))
    (x : ℕ → PiLp 2 E) :
    IsCyclicBlockSeq f X x =
      (x 0 ∈ productBlockSet X ∧
        ∀ k : ℕ, ∀ i : Fin m, x (k + 1) i ∈ X i ∧
          IsMinOn (fun u ↦ f (blockInsert (cyclicSweepPrefix (x k) (x (k + 1)) i) i u))
            (X i) (x (k + 1) i)) :=
  propext Iff.rfl

@[simp, grind =]
theorem isCyclicBlockSeq_iff {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} :
    IsCyclicBlockSeq f X x ↔
      x 0 ∈ productBlockSet X ∧
        ∀ k : ℕ, ∀ i : Fin m, x (k + 1) i ∈ X i ∧
          IsMinOn (fun u ↦ f (blockInsert (cyclicSweepPrefix (x k) (x (k + 1)) i) i u))
            (X i) (x (k + 1) i) :=
  Iff.rfl

/-- Feasibility invariance along any cyclic block-coordinate trajectory. -/
theorem mem_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) :
    ∀ k : ℕ, x k ∈ productBlockSet X
  | 0 => hx.1
  | k + 1 => fun i ↦ (hx.2 k i).1

private lemma cost_stage_antitone_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ}
    {X : ∀ i : Fin m, Set (E i)} {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) (k : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ m →
      f (cyclicSweepStage (x k) (x (k + 1)) b) ≤
        f (cyclicSweepStage (x k) (x (k + 1)) a) := by
  intro a b hab hb
  induction b with
  | zero =>
      obtain rfl := Nat.le_zero.mp hab
      exact le_rfl
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hbm : b < m := Nat.lt_of_succ_le hb
        have hstep : f (cyclicSweepStage (x k) (x (k + 1)) (b + 1)) ≤
            f (cyclicSweepStage (x k) (x (k + 1)) b) := by
          rw [cyclicSweepStage_succ (x k) (x (k + 1)) hbm,
            cyclicSweepStage_eq_prefix (x k) (x (k + 1)) hbm]
          have hself : cyclicSweepPrefix (x k) (x (k + 1)) ⟨b, hbm⟩ ⟨b, hbm⟩ =
              x k ⟨b, hbm⟩ := cyclicSweepPrefix_ge le_rfl
          have hmem : x k ⟨b, hbm⟩ ∈ X ⟨b, hbm⟩ := mem_of_isCyclicBlockSeq hx k ⟨b, hbm⟩
          have hmin := isMinOn_iff.mp (hx.2 k ⟨b, hbm⟩).2 (x k ⟨b, hbm⟩) hmem
          rw [← hself, blockInsert_self] at hmin
          exact hmin
        exact hstep.trans (ih (Nat.lt_succ_iff.mp hlt) hbm.le)

/-- Single-block cost decrease at coordinate `i` during sweep `k` of a cyclic trajectory. -/
theorem cost_insert_le_prefix_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ}
    {X : ∀ i : Fin m, Set (E i)} {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x)
    (k : ℕ) (i : Fin m) :
    f (blockInsert (cyclicSweepPrefix (x k) (x (k + 1)) i) i (x (k + 1) i)) ≤
      f (cyclicSweepPrefix (x k) (x (k + 1)) i) := by
  rw [← cyclicSweepStage_succ (x k) (x (k + 1)) i.isLt,
    ← cyclicSweepStage_eq_prefix (x k) (x (k + 1)) i.isLt]
  exact cost_stage_antitone_of_isCyclicBlockSeq hx k (Nat.le_succ i) i.isLt

/-- Cost decrease from stage `i + 1` of sweep `k` to the completed iterate `x (k + 1)`. -/
theorem cost_succ_le_insert_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ}
    {X : ∀ i : Fin m, Set (E i)} {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x)
    (k : ℕ) (i : Fin m) :
    f (x (k + 1)) ≤
      f (blockInsert (cyclicSweepPrefix (x k) (x (k + 1)) i) i (x (k + 1) i)) := by
  conv_lhs => rw [← cyclicSweepStage_self (x k) (x (k + 1))]
  rw [← cyclicSweepStage_succ (x k) (x (k + 1)) i.isLt]
  exact cost_stage_antitone_of_isCyclicBlockSeq hx k i.isLt le_rfl

/-- Cost decrease from `x k` to intermediate cyclic sweep prefix
`cyclicSweepPrefix (x k) (x (k + 1)) i`. -/
theorem cost_prefix_le_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ}
    {X : ∀ i : Fin m, Set (E i)} {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x)
    (k : ℕ) (i : Fin m) :
    f (cyclicSweepPrefix (x k) (x (k + 1)) i) ≤ f (x k) := by
  conv_rhs => rw [← cyclicSweepStage_zero (x k) (x (k + 1))]
  rw [← cyclicSweepStage_eq_prefix (x k) (x (k + 1)) i.isLt]
  exact cost_stage_antitone_of_isCyclicBlockSeq hx k (Nat.zero_le _) i.isLt.le

/-- Full cyclic sweep objective decrease `f (x (k + 1)) ≤ f (x k)`. -/
theorem cost_succ_le_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ}
    {X : ∀ i : Fin m, Set (E i)} {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  conv_lhs => rw [← cyclicSweepStage_self (x k) (x (k + 1))]
  conv_rhs => rw [← cyclicSweepStage_zero (x k) (x (k + 1))]
  exact cost_stage_antitone_of_isCyclicBlockSeq hx k (Nat.zero_le m) le_rfl

/-- The objective sequence `k ↦ f (x k)` is antitone along any cyclic block-coordinate trajectory.
-/
theorem antitone_of_isCyclicBlockSeq {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le (cost_succ_le_of_isCyclicBlockSeq hx)

end CyclicSweep

section Stationarity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- First-order variational inequality stationarity of `x` for `f` over `S`: `x ∈ S` and
`0 ≤ fderiv ℝ f x (y - x)` for all `y ∈ S`. -/
def IsStationaryOn (f : H → ℝ) (S : Set H) (x : H) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x)

/-- Definitional unfolding of `Optimization.IsStationaryOn`. -/
theorem isStationaryOn_def (f : H → ℝ) (S : Set H) (x : H) :
    IsStationaryOn f S x = (x ∈ S ∧ ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x)) :=
  propext Iff.rfl

@[simp, grind =]
theorem isStationaryOn_iff {f : H → ℝ} {S : Set H} {x : H} :
    IsStationaryOn f S x ↔ x ∈ S ∧ ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x) :=
  Iff.rfl

/-- On `Set.univ`, `IsStationaryOn f Set.univ x` holds if and only if `fderiv ℝ f x = 0`. -/
theorem isStationaryOn_univ_iff {f : H → ℝ} {x : H} :
    IsStationaryOn f Set.univ x ↔ fderiv ℝ f x = 0 := by
  rw [isStationaryOn_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hf ↦ ⟨mem_univ x, fun y _ ↦ by simp [hf]⟩⟩
  ext v
  have hpos : 0 ≤ fderiv ℝ f x v := by
    simpa [add_sub_cancel_left] using h (x + v) (mem_univ _)
  have hneg : 0 ≤ fderiv ℝ f x (-v) := by
    simpa [sub_sub_cancel_left] using h (x - v) (mem_univ _)
  rw [map_neg] at hneg
  exact le_antisymm (neg_nonneg.mp hneg) hpos

end Stationarity

/-! ### 2. Slice-Convexity Monotonicity and Block-Coordinate Stationarity Bridge -/

section ConvexSegmentAndStationarity

/-- If `φ : V → ℝ` is convex on a convex set `s` and `b ∈ s` minimizes `φ` on `s`, then
`t ↦ φ ((1 - t) • a + t • b)` is antitone on `Set.Icc 0 1` for every `a ∈ s`. -/
theorem convexOn_segment_antitone_to_min {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} {φ : V → ℝ} (hφ : ConvexOn ℝ s φ) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hmin : IsMinOn φ s b) :
    AntitoneOn (fun t : ℝ ↦ φ ((1 - t) • a + t • b)) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le ht₁.2 with rfl | ht₁_lt
  · obtain rfl : t₂ = 1 := le_antisymm ht₂.2 hle
    exact le_rfl
  · have hden_pos : 0 < 1 - t₁ := sub_pos.mpr ht₁_lt
    let θ : ℝ := (t₂ - t₁) / (1 - t₁)
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle) hden_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right ht₂.2 t₁)
    have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
    let x₁ : V := (1 - t₁) • a + t₁ • b
    have hx₁_mem : x₁ ∈ s := hφ.1 ha hb (sub_nonneg.mpr ht₁.2) ht₁.1 (sub_add_cancel 1 t₁)
    have hcomb : (1 - t₂) • a + t₂ • b = (1 - θ) • x₁ + θ • b := by
      have hcoef_a : (1 - θ) * (1 - t₁) = 1 - t₂ := by
        dsimp only [θ]
        field_simp
        ring
      have hcoef_b : (1 - θ) * t₁ + θ = t₂ := by
        dsimp only [θ]
        field_simp
        ring
      dsimp only [x₁]
      rw [smul_add, smul_smul, smul_smul, hcoef_a, add_assoc, ← add_smul, hcoef_b]
    dsimp only
    rw [hcomb]
    have hconv := hφ.2 hx₁_mem hb h1θ_nn hθ_nn (sub_add_cancel 1 θ)
    change φ ((1 - θ) • x₁ + θ • b) ≤ (1 - θ) * φ x₁ + θ * φ b at hconv
    have hmin_le : φ b ≤ φ x₁ := hmin hx₁_mem
    nlinarith

/-- On a finite product of convex sets `X i`, every block-coordinate minimum `xBar` at which `f` is
Fréchet differentiable satisfies the joint variational inequality
`IsStationaryOn f (productBlockSet X) xBar`. -/
theorem isStationaryOn_of_isBlockCoordMinOn {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : PiLp 2 E → ℝ} {X : ∀ i, Set (E i)} {xBar : PiLp 2 E}
    (hX_conv : ∀ i, Convex ℝ (X i)) (hf_diff : DifferentiableAt ℝ f xBar)
    (hmin : IsBlockCoordMinOn f (productBlockSet X) xBar) :
    IsStationaryOn f (productBlockSet X) xBar := by
  rw [isBlockCoordMinOn_iff] at hmin
  refine ⟨hmin.1, fun y hy ↦ ?_⟩
  have hterm : ∀ i : ι, 0 ≤ fderiv ℝ f xBar (blockEmbedCLM E i (y i - xBar i)) := by
    intro i
    have hmin_i : IsMinOn (fun u ↦ f (blockInsert xBar i u)) (X i) (xBar i) := by
      simpa [blockSlice_productBlockSet hmin.1 i] using hmin.2 i
    have hf0 : HasFDerivAt f (fderiv ℝ f xBar) (blockInsert xBar i (xBar i)) := by
      rw [blockInsert_self]
      exact hf_diff.hasFDerivAt
    have hf_i : HasFDerivAt (fun u ↦ f (blockInsert xBar i u))
        ((fderiv ℝ f xBar).comp (blockEmbedCLM E i)) (xBar i) :=
      hf0.comp (xBar i) (hasFDerivAt_blockInsert xBar i (xBar i))
    have htan : y i - xBar i ∈ posTangentConeAt (X i) (xBar i) :=
      sub_mem_posTangentConeAt_of_segment_subset ((hX_conv i).segment_subset (hmin.1 i) (hy i))
    exact hmin_i.isLocalMinOn.hasFDerivWithinAt_nonneg hf_i.hasFDerivWithinAt htan
  have hsum : 0 ≤ ∑ i : ι, fderiv ℝ f xBar (blockEmbedCLM E i (y i - xBar i)) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  rwa [← map_sum, sum_blockEmbedCLM_sub] at hsum

end ConvexSegmentAndStationarity

/-! ### 3. Bertsekas Cyclic Block-Coordinate Descent Stationarity Theorem -/

section BertsekasProp371

private lemma tendsto_blockInsert {m : ℕ} {E : Fin m → Type*} [∀ i, TopologicalSpace (E i)]
    {α : Type*} {F : Filter α} {z : α → PiLp 2 E} {i : Fin m} {u : α → E i}
    {xBar : PiLp 2 E} {uBar : E i}
    (hz : Tendsto z F (𝓝 xBar)) (hu : Tendsto u F (𝓝 uBar)) :
    Tendsto (fun t ↦ blockInsert (z t) i (u t)) F (𝓝 (blockInsert xBar i uBar)) := by
  have hz_coord : ∀ j : Fin m, Tendsto (fun t ↦ z t j) F (𝓝 (xBar j)) :=
    fun j ↦ (PiLp.continuous_apply 2 E j).continuousAt.tendsto.comp hz
  have hcoord : ∀ j : Fin m,
      Tendsto (fun t ↦ blockInsert (z t) i (u t) j) F (𝓝 (blockInsert xBar i uBar j)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simpa using hu
    · simpa [hji] using hz_coord j
  exact (PiLp.continuous_toLp 2 E).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord)

private lemma tendsto_obj_of_tendsto_subseq {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} {xBar : PiLp 2 E} {φ : ℕ → ℕ}
    (hf_cont : Continuous f) (hx : IsCyclicBlockSeq f X x)
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by
  have hsub : Tendsto (fun r ↦ f (x (φ r))) atTop (𝓝 (f xBar)) :=
    hf_cont.continuousAt.tendsto.comp hlim
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_of_isCyclicBlockSeq hx
  have hge : ∀ k : ℕ, f xBar ≤ f (x k) := fun k ↦
    le_of_tendsto hsub (eventually_atTop.mpr ⟨k, fun r hr ↦ hanti (hr.trans (hφ.id_le r))⟩)
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (hge k),
    fun b hb ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := (hsub.eventually (Iio_mem_nhds hb)).exists
  exact eventually_atTop.mpr ⟨φ r₀, fun k hk ↦ (hanti hk).trans_lt hr₀⟩

private lemma isMinOn_slice_of_tendsto_prefix {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} {xBar : PiLp 2 E} {φ : ℕ → ℕ} {i : Fin m}
    (hf_cont : Continuous f) (hx : IsCyclicBlockSeq f X x)
    (hobj : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)))
    (hφ : StrictMono φ)
    (hz : Tendsto (fun r ↦ cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i) atTop (𝓝 xBar)) :
    IsMinOn (fun v ↦ f (blockInsert xBar i v)) (X i) (xBar i) := by
  rw [isMinOn_iff]
  intro v hv
  have hineq : ∀ r : ℕ,
      f (x (φ r + 1)) ≤ f (blockInsert (cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i) i v) :=
    fun r ↦ (cost_succ_le_insert_of_isCyclicBlockSeq hx (φ r) i).trans
      ((hx.2 (φ r) i).2 hv)
  have hsucc : Tendsto (fun r ↦ φ r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ Nat.le_succ (φ r)) hφ.tendsto_atTop
  have hlhs : Tendsto (fun r ↦ f (x (φ r + 1))) atTop (𝓝 (f xBar)) := hobj.comp hsucc
  have hrhs : Tendsto
      (fun r ↦ f (blockInsert (cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i) i v))
      atTop (𝓝 (f (blockInsert xBar i v))) :=
    (hf_cont.comp (continuous_blockInsert_left i v)).continuousAt.tendsto.comp hz
  have hle : f xBar ≤ f (blockInsert xBar i v) :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
  simpa using hle

private lemma tendsto_next_coord_of_tendsto_prefix {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {f : PiLp 2 E → ℝ} {X : ∀ i : Fin m, Set (E i)}
    {x : ℕ → PiLp 2 E} {xBar : PiLp 2 E} {φ : ℕ → ℕ} {i : Fin m}
    (hX_closed : ∀ j, IsClosed (X j)) (hX_conv : ∀ j, Convex ℝ (X j))
    (hf_cont : Continuous f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ j : Fin m,
      ∃! u ∈ X j, IsMinOn (fun v ↦ f (blockInsert z j v)) (X j) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ j : Fin m, ∀ u ∈ X j,
      IsMinOn (fun v ↦ f (blockInsert z j v)) (X j) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z j ((1 - t) • z j + t • u))) (Set.Icc (0 : ℝ) 1))
    (hx : IsCyclicBlockSeq f X x) (hxBar : xBar ∈ productBlockSet X)
    (hobj : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)))
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar))
    (hz : Tendsto (fun r ↦ cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i) atTop (𝓝 xBar)) :
    Tendsto (fun r ↦ x (φ r + 1) i) atTop (𝓝 (xBar i)) := by
  let z : ℕ → PiLp 2 E := fun r ↦ cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i
  have hzi : ∀ r, z r i = x (φ r) i := fun r ↦ cyclicSweepPrefix_ge le_rfl
  have hzi_lim : Tendsto (fun r ↦ z r i) atTop (𝓝 (xBar i)) := by
    have heq : (fun r ↦ z r i) = fun r ↦ (x ∘ φ) r i := funext hzi
    rw [heq]
    exact (PiLp.continuous_apply 2 E i).continuousAt.tendsto.comp hlim
  suffices hdiff : Tendsto (fun r ↦ x (φ r + 1) i - z r i) atTop (𝓝 0) by
    have heq : (fun r ↦ x (φ r + 1) i) = fun r ↦ (x (φ r + 1) i - z r i) + z r i := by
      ext1 r
      abel
    rw [heq]
    simpa using hdiff.add hzi_lim
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hfreq_norm : ∃ᶠ r in atTop, ε₀ ≤ ‖x (φ r + 1) i - z r i‖ :=
    hfreq.mono fun r hr ↦ by simpa [dist_zero_right] using hr
  obtain ⟨ψ, hψ, hge_norm⟩ := extraction_of_frequently_atTop hfreq_norm
  let d : ℕ → E i := fun t ↦ x (φ (ψ t) + 1) i - z (ψ t) i
  let s : ℕ → E i := fun t ↦ (ε₀ / ‖d t‖) • d t
  have hs_mem : ∀ t, s t ∈ Metric.closedBall (0 : E i) ε₀ := by
    intro t
    have hd_pos : 0 < ‖d t‖ := hε₀.trans_le (hge_norm t)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg hε₀.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
  obtain ⟨sBar, _, η, hη, hs_lim⟩ := (isCompact_closedBall (0 : E i) ε₀).tendsto_subseq hs_mem
  have hs_norm : ∀ t, ‖s (η t)‖ = ε₀ := by
    intro t
    have hd_pos : 0 < ‖d (η t)‖ := hε₀.trans_le (hge_norm (η t))
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε₀.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
  have hsBar_norm : ‖sBar‖ = ε₀ :=
    tendsto_nhds_unique hs_lim.norm (by simp [hs_norm])
  have hsBar_ne : sBar ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsBar_norm
    linarith
  let z' : ℕ → PiLp 2 E := fun t ↦ z (ψ (η t))
  let v' : ℕ → E i := fun t ↦ x (φ (ψ (η t)) + 1) i
  let θ : ℕ → ℝ := fun t ↦ ε₀ / ‖d (η t)‖
  let u' : ℕ → E i := fun t ↦ z' t i + s (η t)
  have hθ_mem : ∀ t, θ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    have hd_pos : 0 < ‖d (η t)‖ := hε₀.trans_le (hge_norm (η t))
    exact ⟨div_nonneg hε₀.le hd_pos.le, (div_le_one hd_pos).mpr (hge_norm (η t))⟩
  have hu'_eq : ∀ t, u' t = (1 - θ t) • z' t i + θ t • v' t := fun t ↦ by
    dsimp only [u', θ, s, d, z', v']
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hz'_mem : ∀ t, z' t ∈ productBlockSet X := fun t ↦
    cyclicSweepPrefix_mem_productBlockSet (mem_of_isCyclicBlockSeq hx _)
      (mem_of_isCyclicBlockSeq hx _) i
  have hu'_mem : ∀ t, u' t ∈ X i := fun t ↦ by
    rw [hu'_eq t]
    exact (hX_conv i) (hz'_mem t i) (hx.2 (φ (ψ (η t))) i).1
      (sub_nonneg.mpr (hθ_mem t).2) (hθ_mem t).1 (sub_add_cancel 1 (θ t))
  have hsBar_mem : xBar i + sBar ∈ X i :=
    (hX_closed i).mem_of_tendsto
      ((hzi_lim.comp (hψ.comp hη).tendsto_atTop).add hs_lim)
      (Eventually.of_forall hu'_mem)
  have hsand : ∀ t, f (x (φ (ψ (η t)) + 1)) ≤ f (blockInsert (z' t) i (u' t)) ∧
      f (blockInsert (z' t) i (u' t)) ≤ f (x (φ (ψ (η t)))) := fun t ↦ by
    have hanti := h_mono (z' t) (hz'_mem t) i (v' t) (hx.2 (φ (ψ (η t))) i).1 (hx.2 _ i).2
    have h1 := hanti (hθ_mem t) ⟨zero_le_one, le_rfl⟩ (hθ_mem t).2
    have h0 := hanti ⟨le_rfl, zero_le_one⟩ (hθ_mem t) (hθ_mem t).1
    have hv'_eq : (1 - (1 : ℝ)) • z' t i + (1 : ℝ) • v' t = v' t := by simp
    have hz0_eq : (1 - (0 : ℝ)) • z' t i + (0 : ℝ) • v' t = z' t i := by simp
    dsimp only at h1 h0
    rw [hv'_eq, ← hu'_eq t] at h1
    rw [← hu'_eq t, hz0_eq, blockInsert_self] at h0
    refine ⟨(cost_succ_le_insert_of_isCyclicBlockSeq hx _ i).trans h1,
      h0.trans (cost_prefix_le_of_isCyclicBlockSeq hx _ i)⟩
  have hcomp_idx : StrictMono (fun t ↦ φ (ψ (η t))) := hφ.comp (hψ.comp hη)
  have hsucc_idx : Tendsto (fun t ↦ φ (ψ (η t)) + 1) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_succ _) hcomp_idx.tendsto_atTop
  have hlhs_lim : Tendsto (fun t ↦ f (x (φ (ψ (η t)) + 1))) atTop (𝓝 (f xBar)) :=
    hobj.comp hsucc_idx
  have hrhs_lim : Tendsto (fun t ↦ f (x (φ (ψ (η t))))) atTop (𝓝 (f xBar)) :=
    hobj.comp hcomp_idx.tendsto_atTop
  have hu'_lim : Tendsto u' atTop (𝓝 (xBar i + sBar)) :=
    (hzi_lim.comp (hψ.comp hη).tendsto_atTop).add hs_lim
  have hmid_lim : Tendsto (fun t ↦ f (blockInsert (z' t) i (u' t))) atTop
      (𝓝 (f (blockInsert xBar i (xBar i + sBar)))) :=
    hf_cont.continuousAt.tendsto.comp
      (tendsto_blockInsert (hz.comp (hψ.comp hη).tendsto_atTop) hu'_lim)
  have hval_eq : f (blockInsert xBar i (xBar i + sBar)) = f xBar :=
    le_antisymm
      (le_of_tendsto_of_tendsto hmid_lim hrhs_lim (Eventually.of_forall fun t ↦ (hsand t).2))
      (le_of_tendsto_of_tendsto hlhs_lim hmid_lim (Eventually.of_forall fun t ↦ (hsand t).1))
  have hmin_xBar : IsMinOn (fun v ↦ f (blockInsert xBar i v)) (X i) (xBar i) :=
    isMinOn_slice_of_tendsto_prefix hf_cont hx hobj hφ hz
  have hmin_shift : IsMinOn (fun v ↦ f (blockInsert xBar i v)) (X i) (xBar i + sBar) := by
    rw [isMinOn_iff]
    intro v hv
    simpa [hval_eq] using hmin_xBar hv
  have heq_min : xBar i + sBar = xBar i :=
    (h_uniq_min xBar hxBar i).unique ⟨hsBar_mem, hmin_shift⟩ ⟨hxBar i, hmin_xBar⟩
  exact hsBar_ne (add_eq_left.mp heq_min)

/-- **Bertsekas Cyclic Block-Coordinate Minimality Theorem (Subsequence Form)**: on a finite
product of closed convex subsets `X i` of finite-dimensional real normed spaces `E i`, if `f` is
continuous, every feasible block subproblem admits a unique minimizer, and `f` is antitone along
segments toward each block minimizer, then every cluster limit `xBar` of a convergent subsequence
`x ∘ φ` of a cyclic block-coordinate sequence is a block-coordinate minimum on
`productBlockSet X`. -/
theorem isBlockCoordMinOn_of_tendsto_subseq_isCyclicBlockSeq {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_cont : Continuous f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ i : Fin m, ∀ u ∈ X i,
      IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z i ((1 - t) • z i + t • u))) (Set.Icc (0 : ℝ) 1))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    IsBlockCoordMinOn f (productBlockSet X) xBar := by
  have hxBar_mem : xBar ∈ productBlockSet X :=
    (isClosed_productBlockSet hX_closed).mem_of_tendsto hlim
      (Eventually.of_forall fun r ↦ mem_of_isCyclicBlockSeq hx (φ r))
  have hobj : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    tendsto_obj_of_tendsto_subseq hf_cont hx hφ hlim
  have hcoord_lim : ∀ k : ℕ, ∀ j : Fin m, (j : ℕ) < k →
      Tendsto (fun r ↦ x (φ r + 1) j) atTop (𝓝 (xBar j)) := by
    intro k
    induction k with
    | zero =>
        intro j hj
        exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ih j hlt
        · have hprefix : Tendsto (fun r ↦ cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) j)
              atTop (𝓝 xBar) := by
            refine (PiLp.continuous_toLp 2 E).continuousAt.tendsto.comp
              (tendsto_pi_nhds.mpr fun l ↦ ?_)
            by_cases hlj : l < j
            · have hlk : (l : ℕ) < k := heq ▸ hlj
              simpa [cyclicSweepPrefix_apply, hlj] using ih l hlk
            · have hlim_l : Tendsto (fun r ↦ x (φ r) l) atTop (𝓝 (xBar l)) :=
                (PiLp.continuous_apply 2 E l).continuousAt.tendsto.comp hlim
              simpa [cyclicSweepPrefix_apply, hlj] using hlim_l
          exact tendsto_next_coord_of_tendsto_prefix hX_closed hX_conv hf_cont h_uniq_min h_mono
            hx hxBar_mem hobj hφ hlim hprefix
  rw [isBlockCoordMinOn_iff]
  refine ⟨hxBar_mem, fun i ↦ ?_⟩
  rw [blockSlice_productBlockSet hxBar_mem i]
  have hprefix_i : Tendsto (fun r ↦ cyclicSweepPrefix (x (φ r)) (x (φ r + 1)) i)
      atTop (𝓝 xBar) := by
    refine (PiLp.continuous_toLp 2 E).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun l ↦ ?_)
    by_cases hli : l < i
    · simpa [cyclicSweepPrefix_apply, hli] using hcoord_lim m l l.isLt
    · have hlim_l : Tendsto (fun r ↦ x (φ r) l) atTop (𝓝 (xBar l)) :=
        (PiLp.continuous_apply 2 E l).continuousAt.tendsto.comp hlim
      simpa [cyclicSweepPrefix_apply, hli] using hlim_l
  exact isMinOn_slice_of_tendsto_prefix hf_cont hx hobj hφ hprefix_i

/-- **Bertsekas Cyclic Block-Coordinate Minimality Theorem (Cluster Point Form)**: every cluster
point `xBar` of a cyclic block-coordinate trajectory under unique block minimizers and segment
monotonicity is a block-coordinate minimum on `productBlockSet X`. -/
theorem isBlockCoordMinOn_of_mapClusterPt_isCyclicBlockSeq {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_cont : Continuous f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ i : Fin m, ∀ u ∈ X i,
      IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z i ((1 - t) • z i + t • u))) (Set.Icc (0 : ℝ) 1))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E}
    (hxBar : MapClusterPt xBar atTop x) :
    IsBlockCoordMinOn f (productBlockSet X) xBar := by
  obtain ⟨φ, hφ, hlim⟩ := hxBar.tendsto_subseq
  exact isBlockCoordMinOn_of_tendsto_subseq_isCyclicBlockSeq hX_closed hX_conv hf_cont h_uniq_min
    h_mono hx hφ hlim

/-- **Bertsekas Cyclic Block-Coordinate Stationarity Theorem (Subsequence Form)**: under Fréchet
differentiability, unique block minimizers, and segment monotonicity on closed convex
finite-dimensional blocks, every convergent subsequence limit `xBar` of a cyclic block-coordinate
sequence is both a block-coordinate minimum and a variational stationary point on
`productBlockSet X`. -/
theorem isStationaryOn_of_tendsto_subseq_isCyclicBlockSeq {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_diff : Differentiable ℝ f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ i : Fin m, ∀ u ∈ X i,
      IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z i ((1 - t) • z i + t • u))) (Set.Icc (0 : ℝ) 1))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    IsBlockCoordMinOn f (productBlockSet X) xBar ∧ IsStationaryOn f (productBlockSet X) xBar := by
  have hbm := isBlockCoordMinOn_of_tendsto_subseq_isCyclicBlockSeq hX_closed hX_conv
    hf_diff.continuous h_uniq_min h_mono hx hφ hlim
  exact ⟨hbm, isStationaryOn_of_isBlockCoordMinOn hX_conv (hf_diff xBar) hbm⟩

/-- **Bertsekas Cyclic Block-Coordinate Stationarity Theorem**: on a finite product of closed
convex subsets `X i` of finite-dimensional real normed spaces `E i`, if `f` is Fréchet
differentiable, every feasible block subproblem has a unique minimizer, and `f` is antitone along
segments toward each block minimizer, then every cluster point `xBar` of a cyclic block-coordinate
descent sequence `x` is both a block-coordinate minimum and a variational stationary point on
`productBlockSet X`. -/
theorem isStationaryOn_of_mapClusterPt_isCyclicBlockSeq {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_diff : Differentiable ℝ f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ i : Fin m, ∀ u ∈ X i,
      IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z i ((1 - t) • z i + t • u))) (Set.Icc (0 : ℝ) 1))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E}
    (hxBar : MapClusterPt xBar atTop x) :
    IsBlockCoordMinOn f (productBlockSet X) xBar ∧ IsStationaryOn f (productBlockSet X) xBar := by
  obtain ⟨φ, hφ, hlim⟩ := hxBar.tendsto_subseq
  exact isStationaryOn_of_tendsto_subseq_isCyclicBlockSeq hX_closed hX_conv hf_diff h_uniq_min
    h_mono hx hφ hlim

/-- `C¹` specialization of the Bertsekas cyclic block-coordinate stationarity theorem. -/
theorem isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_contDiff {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ 1 f)
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    (h_mono : ∀ z ∈ productBlockSet X, ∀ i : Fin m, ∀ u ∈ X i,
      IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u →
        AntitoneOn (fun t : ℝ ↦ f (blockInsert z i ((1 - t) • z i + t • u))) (Set.Icc (0 : ℝ) 1))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E}
    (hxBar : MapClusterPt xBar atTop x) :
    IsBlockCoordMinOn f (productBlockSet X) xBar ∧ IsStationaryOn f (productBlockSet X) xBar :=
  isStationaryOn_of_mapClusterPt_isCyclicBlockSeq hX_closed hX_conv
    (hf.differentiable one_ne_zero) h_uniq_min h_mono hx hxBar

/-- Slice-convex specialization of the Bertsekas cyclic block-coordinate stationarity theorem,
discharging segment monotonicity automatically via
`Optimization.convexOn_segment_antitone_to_min`. -/
theorem isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_convexOn {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i : Fin m, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_diff : Differentiable ℝ f)
    (h_slice_conv : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ConvexOn ℝ (X i) (fun v ↦ f (blockInsert z i v)))
    (h_uniq_min : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u)
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E}
    (hxBar : MapClusterPt xBar atTop x) :
    IsBlockCoordMinOn f (productBlockSet X) xBar ∧ IsStationaryOn f (productBlockSet X) xBar :=
  isStationaryOn_of_mapClusterPt_isCyclicBlockSeq hX_closed hX_conv hf_diff h_uniq_min
    (fun z hz i _u hu hmin ↦
      convexOn_segment_antitone_to_min (h_slice_conv z hz i) (hz i) hu hmin)
    hx hxBar

/-- Hilbert-space strongly convex slice specialization of the Bertsekas cyclic block-coordinate
stationarity theorem: slice `μ`-strong convexity (`0 < μ`) on closed convex blocks automatically
provides both unique block minimizers and segment monotonicity. -/
theorem isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_strongConvexOn {m : ℕ}
    {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {X : ∀ i : Fin m, Set (E i)}
    (hX_closed : ∀ i, IsClosed (X i)) (hX_conv : ∀ i, Convex ℝ (X i))
    {f : PiLp 2 E → ℝ} (hf_diff : Differentiable ℝ f) {μ : ℝ} (hμ : 0 < μ)
    (h_slice_sc : ∀ z ∈ productBlockSet X, ∀ i : Fin m,
      StrongConvexOn (X i) μ (fun v ↦ f (blockInsert z i v)))
    {x : ℕ → PiLp 2 E} (hx : IsCyclicBlockSeq f X x) {xBar : PiLp 2 E}
    (hxBar : MapClusterPt xBar atTop x) :
    IsBlockCoordMinOn f (productBlockSet X) xBar ∧ IsStationaryOn f (productBlockSet X) xBar := by
  refine isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_convexOn hX_closed hX_conv hf_diff
    (fun z hz i ↦ strongConvexOn_zero.mp ((h_slice_sc z hz i).mono hμ.le))
    (fun z hz i ↦ ?_) hx hxBar
  exact existsUnique_isMinOn_of_strongConvexOn_closed (hX_closed i) ⟨z i, hz i⟩ hμ
    (h_slice_sc z hz i)
    (hf_diff.continuous.comp (continuous_blockInsert z i)).continuousOn.lowerSemicontinuousOn

end BertsekasProp371

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma tendsto_half_pow_add_two :
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)

private lemma convexOn_Icc_linear {a b c d : ℝ} :
    ConvexOn ℝ (Icc a b) (fun v : ℝ ↦ c * v + d) := by
  refine ⟨convex_Icc a b, fun u₁ _ u₂ _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have heq : c * (s * u₁ + t * u₂) + d = s * (c * u₁ + d) + t * (c * u₂ + d) := by
    calc
      c * (s * u₁ + t * u₂) + d = c * (s * u₁ + t * u₂) + (s + t) * d := by rw [hst, one_mul]
      _ = s * (c * u₁ + d) + t * (c * u₂ + d) := by ring
  exact heq.le

private lemma convexOn_Icc_abs_sub (a b c : ℝ) :
    ConvexOn ℝ (Icc a b) (fun v : ℝ ↦ |v - c|) := by
  refine ⟨convex_Icc a b, fun u₁ _ u₂ _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : s * u₁ + t * u₂ - c = s * (u₁ - c) + t * (u₂ - c) := by
    calc
      s * u₁ + t * u₂ - c = s * u₁ + t * u₂ - (s + t) * c := by rw [hst, one_mul]
      _ = s * (u₁ - c) + t * (u₂ - c) := by ring
  rw [hlin]
  calc
    |s * (u₁ - c) + t * (u₂ - c)| ≤ |s * (u₁ - c)| + |t * (u₂ - c)| := abs_add_le _ _
    _ = s * |u₁ - c| + t * |u₂ - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

private lemma fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- **Positive geometric convergence witness on `Fin 2 → ℝ`**: on `[0, 1] × [0, 1]` with the
coupled `2`-strongly slice-convex quadratic `f x = (x 0 + x 1 - 1) ^ 2 + (x 0 - 1 / 2) ^ 2`, the
cyclic trajectory starting from `(0, 0)` takes non-constant iterates
`(1/2 + 2^(-(k+2)), 1/2 - 2^(-(k+2)))` with strict descent `f (x (k + 1)) < f (x k)` at every
step, converging to the stationary block-coordinate and global minimizer `(1/2, 1/2)`. -/
theorem strictConvex_quad2D_cyclic_witness :
    let E : Fin 2 → Type := fun _ ↦ ℝ
    let X : ∀ i : Fin 2, Set (E i) := fun _ ↦ Icc (0 : ℝ) 1
    let f : PiLp 2 E → ℝ := fun x ↦ (x 0 + x 1 - 1) ^ 2 + (x 0 - 1 / 2) ^ 2
    let x : ℕ → PiLp 2 E := fun
      | 0 => WithLp.toLp 2 ![0, 0]
      | k + 1 => WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ (k + 2), 1 / 2 - (1 / 2 : ℝ) ^ (k + 2)]
    let xBar : PiLp 2 E := WithLp.toLp 2 ![1 / 2, 1 / 2]
    (∀ i, IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      ContDiff ℝ 1 f ∧
      (∀ z ∈ productBlockSet X, ∀ i : Fin 2,
        StrongConvexOn (X i) 2 (fun v ↦ f (blockInsert z i v))) ∧
      IsCyclicBlockSeq f X x ∧
      (∀ k, f (x (k + 1)) < f (x k)) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      MapClusterPt xBar atTop x ∧
      IsBlockCoordMinOn f (productBlockSet X) xBar ∧
      IsStationaryOn f (productBlockSet X) xBar ∧
      IsMinOn f (productBlockSet X) xBar := by
  intro E X f x xBar
  have hX_prop : ∀ i, IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun _ ↦ ⟨isClosed_Icc, convex_Icc 0 1⟩
  have hf_diff : Differentiable ℝ f := by
    have h0 : Differentiable ℝ (fun x : PiLp 2 E ↦ x 0) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 0).toContinuousLinearMap.differentiable
    have h1 : Differentiable ℝ (fun x : PiLp 2 E ↦ x 1) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 1).toContinuousLinearMap.differentiable
    exact (((h0.add h1).sub_const 1).pow 2).add ((h0.sub_const (1 / 2)).pow 2)
  have hf_cd : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x 0) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 0).toContinuousLinearMap.contDiff
    have h1 : ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x 1) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 1).toContinuousLinearMap.contDiff
    exact (((h0.add h1).sub contDiff_const).pow 2).add ((h0.sub contDiff_const).pow 2)
  have h_sc : ∀ z ∈ productBlockSet X, ∀ i : Fin 2,
      StrongConvexOn (X i) 2 (fun v ↦ f (blockInsert z i v)) := by
    intro z _ i
    rw [strongConvexOn_iff_convex]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have heq : (fun v : ℝ ↦ f (blockInsert z 0 v) - 2 / 2 * ‖v‖ ^ 2) =
          fun v ↦ v ^ 2 + ((2 * z 1 - 3) * v + ((z 1 - 1) ^ 2 + 1 / 4)) := by
        ext v
        have hne : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, Real.norm_eq_abs, sq_abs]
        ring
      rw [heq]
      have hsq : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun v : ℝ ↦ v ^ 2) := by
        refine ⟨convex_Icc 0 1, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hrem : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 =
            a * b * (u₁ - u₂) ^ 2 := by
          calc
            a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2
              = (a + b) * (a * u₁ ^ 2 + b * u₂ ^ 2) - (a * u₁ + b * u₂) ^ 2 := by
                  rw [hab, one_mul]
            _ = a * b * (u₁ - u₂) ^ 2 := by ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (u₁ - u₂)]
      exact hsq.add convexOn_Icc_linear
    · have heq : (fun v : ℝ ↦ f (blockInsert z 1 v) - 2 / 2 * ‖v‖ ^ 2) =
          fun v ↦ 2 * (z 0 - 1) * v + ((z 0 - 1) ^ 2 + (z 0 - 1 / 2) ^ 2) := by
        ext v
        have hne : (0 : Fin 2) ≠ 1 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, Real.norm_eq_abs, sq_abs]
        ring
      rw [heq]
      exact convexOn_Icc_linear
  have hx_mem_Icc : ∀ k : ℕ, (1 / 2 + (1 / 2 : ℝ) ^ (k + 2) ∈ Icc (0 : ℝ) 1) ∧
      (1 / 2 - (1 / 2 : ℝ) ^ (k + 2) ∈ Icc (0 : ℝ) 1) := fun k ↦ by
    have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      have h1 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by ring
      have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcyc : IsCyclicBlockSeq f X x := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [x, X], fun k i ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨(hx_mem_Icc k).1, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hx_eq : x (k + 1) 0 = 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) := rfl
      have hpref0 : cyclicSweepPrefix (x k) (x (k + 1)) 0 1 = x k 1 :=
        cyclicSweepPrefix_ge (by decide)
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne, hpref0,
        hx_eq]
      rcases k with _ | k
      · have hx01 : x 0 1 = 0 := rfl
        rw [hx01]
        nlinarith [sq_nonneg (v - 3 / 4)]
      · have hxk1 : x (k + 1) 1 = 1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := rfl
        rw [hxk1]
        have hpow : (1 / 2 : ℝ) ^ (k + 1 + 2) = (1 / 2 : ℝ) ^ (k + 2) / 2 := by ring
        rw [hpow]
        nlinarith [sq_nonneg (v - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2) / 2))]
    · refine ⟨(hx_mem_Icc k).2, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have hne : (0 : Fin 2) ≠ 1 := by decide
      have hx_eq : x (k + 1) 1 = 1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := rfl
      have hpref1 : cyclicSweepPrefix (x k) (x (k + 1)) 1 0 = x (k + 1) 0 :=
        cyclicSweepPrefix_lt (by decide)
      have hxk10 : x (k + 1) 0 = 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) := rfl
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne, hpref1,
        hx_eq, hxk10]
      nlinarith [sq_nonneg (v - (1 / 2 - (1 / 2 : ℝ) ^ (k + 2)))]
  have hdesc : ∀ k : ℕ, f (x (k + 1)) < f (x k) := fun k ↦ by
    rcases k with _ | k
    · dsimp only [f, x]
      norm_num
    · have hval₁ : f (x (k + 1)) = (1 / 2 : ℝ) ^ (2 * (k + 2)) := by
        dsimp only [f, x]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hval₂ : f (x (k + 2)) = (1 / 2 : ℝ) ^ (2 * (k + 3)) := by
        dsimp only [f, x]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hval₁, hval₂]
      have hpow_sq : (1 / 2 : ℝ) ^ (2 * (k + 3)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 2)) := by
        ring
      have hpos : 0 < (1 / 2 : ℝ) ^ (2 * (k + 2)) := by positivity
      rw [hpow_sq]
      linarith
  have hlim : Tendsto x atTop (𝓝 xBar) := by
    refine (PiLp.continuous_toLp 2 E).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have h0 : Tendsto (fun k : ℕ ↦ 1 / 2 + (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.add tendsto_half_pow_add_two
    have h1 : Tendsto (fun k : ℕ ↦ 1 / 2 - (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub tendsto_half_pow_add_two
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine (tendsto_add_atTop_iff_nat 1).mp ?_
      simpa [x, xBar] using h0
    · refine (tendsto_add_atTop_iff_nat 1).mp ?_
      simpa [x, xBar] using h1
  have hcluster : MapClusterPt xBar atTop x := hlim.mapClusterPt
  obtain ⟨hbm, hstat⟩ := isStationaryOn_of_mapClusterPt_isCyclicBlockSeq_strongConvexOn
    (fun i ↦ (hX_prop i).1) (fun i ↦ (hX_prop i).2) hf_diff (by norm_num : (0 : ℝ) < 2) h_sc
    hcyc hcluster
  have hmin : IsMinOn f (productBlockSet X) xBar := isMinOn_iff.mpr fun y _ ↦ by
    dsimp only [f, xBar]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y 0 + y 1 - 1), sq_nonneg (y 0 - 1 / 2)]
  exact ⟨hX_prop, hf_cd, h_sc, hcyc, hdesc, hlim, hcluster, hbm, hstat, hmin⟩

/-- **Nonsmooth differentiability sharpness witness on `Fin 2 → ℝ`**: on `[0, 1] × [0, 1]` with
`f x = |x 0 - x 1| - (x 0 + x 1) / 2`, every slice is convex with a unique minimizer, and the
constant sequence at `(0, 0)` is cyclic with `(0, 0)` block-coordinate minimal, yet `f` fails
Fréchet differentiability at `(0, 0)` and `(t, t)` strictly improves `f` for every `t ∈ (0, 1]`. -/
theorem nonsmooth_sharpness_2D_witness :
    let E : Fin 2 → Type := fun _ ↦ ℝ
    let X : ∀ i : Fin 2, Set (E i) := fun _ ↦ Icc (0 : ℝ) 1
    let f : PiLp 2 E → ℝ := fun x ↦ |x 0 - x 1| - (x 0 + x 1) / 2
    let xBar : PiLp 2 E := WithLp.toLp 2 ![0, 0]
    (∀ z ∈ productBlockSet X, ∀ i : Fin 2,
        ConvexOn ℝ (X i) (fun v ↦ f (blockInsert z i v))) ∧
      (∀ z ∈ productBlockSet X, ∀ i : Fin 2,
        ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u) ∧
      IsCyclicBlockSeq f X (fun _ ↦ xBar) ∧
      MapClusterPt xBar atTop (fun _ : ℕ ↦ xBar) ∧
      IsBlockCoordMinOn f (productBlockSet X) xBar ∧
      ¬ DifferentiableAt ℝ f xBar ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        WithLp.toLp 2 ![t, t] ∈ productBlockSet X ∧
          f (WithLp.toLp 2 ![t, t]) = -t ∧
          f (WithLp.toLp 2 ![t, t]) < f xBar) ∧
      ¬ IsLocalMinOn f (productBlockSet X) xBar := by
  intro E X f xBar
  have hconv : ∀ z ∈ productBlockSet X, ∀ i : Fin 2,
      ConvexOn ℝ (X i) (fun v ↦ f (blockInsert z i v)) := by
    intro z _ i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have heq : (fun v : ℝ ↦ f (blockInsert z 0 v)) =
          fun v ↦ |v - z 1| + ((-1 / 2) * v + (-z 1 / 2)) := by
        ext v
        have hne : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne]
        ring
      rw [heq]
      exact (convexOn_Icc_abs_sub 0 1 (z 1)).add convexOn_Icc_linear
    · have heq : (fun v : ℝ ↦ f (blockInsert z 1 v)) =
          fun v ↦ |v - z 0| + ((-1 / 2) * v + (-z 0 / 2)) := by
        ext v
        have hne : (0 : Fin 2) ≠ 1 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, abs_sub_comm]
        ring
      rw [heq]
      exact (convexOn_Icc_abs_sub 0 1 (z 0)).add convexOn_Icc_linear
  have huniq : ∀ z ∈ productBlockSet X, ∀ i : Fin 2,
      ∃! u ∈ X i, IsMinOn (fun v ↦ f (blockInsert z i v)) (X i) u := by
    intro z hz i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨z 1, ⟨hz 1, isMinOn_iff.mpr fun v _ ↦ ?_⟩, fun u ⟨_, hu⟩ ↦ ?_⟩
      · have hne : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne,
          sub_self, abs_zero]
        rcases le_total v (z 1) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      · have hle := isMinOn_iff.mp hu (z 1) (hz 1)
        have hne : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [f] at hle
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne,
          sub_self, abs_zero] at hle
        rcases le_total u (z 1) with h1 | h1
        · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hle; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hle; linarith
    · refine ⟨z 0, ⟨hz 0, isMinOn_iff.mpr fun v _ ↦ ?_⟩, fun u ⟨_, hu⟩ ↦ ?_⟩
      · have hne : (0 : Fin 2) ≠ 1 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne,
          sub_self, abs_zero]
        rcases le_total (z 0) v with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      · have hle := isMinOn_iff.mp hu (z 0) (hz 0)
        have hne : (0 : Fin 2) ≠ 1 := by decide
        dsimp only [f] at hle
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne,
          sub_self, abs_zero] at hle
        rcases le_total (z 0) u with h1 | h1
        · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hle; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hle; linarith
  have hxBar_mem : xBar ∈ productBlockSet X := fun i ↦ by fin_cases i <;> simp [xBar, X]
  have hpref_self : ∀ i : Fin 2, cyclicSweepPrefix xBar xBar i = xBar := fun i ↦ by
    ext j
    by_cases hji : j < i
    · exact cyclicSweepPrefix_lt hji
    · exact cyclicSweepPrefix_ge (not_lt.mp hji)
  have hcyc : IsCyclicBlockSeq f X (fun _ ↦ xBar) := by
    refine ⟨hxBar_mem, fun _ i ↦ ⟨hxBar_mem i, ?_⟩⟩
    rw [hpref_self i]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact isMinOn_iff.mpr fun v hv ↦ by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne]
        have hx0 : xBar 0 = 0 := rfl
        have hx1 : xBar 1 = 0 := rfl
        rw [hx0, hx1, sub_zero, abs_zero, sub_zero, add_zero, abs_of_nonneg hv.1]
        linarith [hv.1]
    · exact isMinOn_iff.mpr fun v hv ↦ by
        have hne : (0 : Fin 2) ≠ 1 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne hne, blockInsert_same, blockInsert_ne hne]
        have hx0 : xBar 0 = 0 := rfl
        have hx1 : xBar 1 = 0 := rfl
        rw [hx0, hx1, sub_zero, abs_zero, zero_sub v, abs_neg, abs_of_nonneg hv.1]
        linarith [hv.1]
  have hcluster : MapClusterPt xBar atTop (fun _ : ℕ ↦ xBar) := tendsto_const_nhds.mapClusterPt
  have hbm : IsBlockCoordMinOn f (productBlockSet X) xBar := by
    refine ⟨hxBar_mem, fun i ↦ ?_⟩
    rw [blockSlice_productBlockSet hxBar_mem i]
    have hmin := (hcyc.2 0 i).2
    rw [hpref_self i] at hmin
    exact hmin
  have hnot_diff : ¬ DifferentiableAt ℝ f xBar := by
    intro hdiff
    have hx0 : xBar 0 = 0 := rfl
    have hdiff' : DifferentiableAt ℝ f (blockInsert xBar 0 (xBar 0)) := by
      rw [blockInsert_self]
      exact hdiff
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ f (blockInsert xBar 0 t)) 0 := by
      rw [← hx0]
      exact hdiff'.comp (xBar 0) (hasFDerivAt_blockInsert xBar 0 (xBar 0)).differentiableAt
    have hslice : (fun t : ℝ ↦ f (blockInsert xBar 0 t)) = fun t ↦ |t| - t / 2 := by
      ext t
      have hne : (1 : Fin 2) ≠ 0 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne hne]
      have hx1 : xBar 1 = 0 := rfl
      rw [hx1, sub_zero, add_zero]
    rw [hslice] at hcomp
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hadd := hcomp.add (differentiableAt_id.div_const 2)
      simpa using hadd
    exact not_differentiableAt_abs_zero habs
  have hdiag : ∀ t ∈ Ioc (0 : ℝ) 1, WithLp.toLp 2 ![t, t] ∈ productBlockSet X ∧
      f (WithLp.toLp 2 ![t, t]) = -t ∧ f (WithLp.toLp 2 ![t, t]) < f xBar := by
    intro t ht
    refine ⟨fun i ↦ by fin_cases i <;> exact ⟨ht.1.le, ht.2⟩, ?_, ?_⟩
    · dsimp only [f]
      simp [sub_self, abs_zero]
    · dsimp only [f, xBar]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
        add_zero, zero_div, zero_sub]
      linarith [ht.1]
  have hnot_loc : ¬ IsLocalMinOn f (productBlockSet X) xBar := by
    intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε, hball⟩ := hloc
    set t : ℝ := min (ε / 4) 1
    have ht_pos : 0 < t := lt_min (by positivity) zero_lt_one
    have ht_le : t ≤ 1 := min_le_right _ _
    have hdist : dist (WithLp.toLp 2 ![t, t]) xBar < ε := by
      rw [dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ![t, t] - xBar‖ ^ 2 = 2 * t ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, xBar, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
        ring
      have hnorm_le : ‖WithLp.toLp 2 ![t, t] - xBar‖ ≤ 2 * t := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [hsq]
        nlinarith [sq_nonneg t]
      have ht_bound : 2 * t ≤ ε / 2 := by linarith [min_le_left (ε / 4) 1]
      linarith
    obtain ⟨hmem, _, hlt⟩ := hdiag t ⟨ht_pos, ht_le⟩
    exact not_le_of_gt hlt (hball hdist hmem)
  exact ⟨hconv, huniq, hcyc, hcluster, hbm, hnot_diff, hdiag, hnot_loc⟩

/-- **Uniqueness sharpness witness on `Fin 3 → ℝ` (Powell-type 3-block cycling)**: on `[-1, 1]^3`
with the smooth quadratic `f x = -(x 0 * x 1 + x 1 * x 2 + x 2 * x 0)`, every coordinate slice is
affine (so `ConvexOn` and segment monotonicity hold), yet the alternating cyclic sequence
`x (2k) = ![1, -1, 1]`, `x (2k + 1) = ![-1, 1, -1]` satisfies `IsCyclicBlockSeq` and visits the
cluster point `xBar = ![1, -1, 1]` infinitely often while failing both `IsBlockCoordMinOn` and
`IsStationaryOn` there. -/
theorem nonunique_nonstationary_3D_witness :
    let E : Fin 3 → Type := fun _ ↦ ℝ
    let X : ∀ i : Fin 3, Set (E i) := fun _ ↦ Icc (-1 : ℝ) 1
    let f : PiLp 2 E → ℝ := fun x ↦ -(x 0 * x 1 + x 1 * x 2 + x 2 * x 0)
    let p₀ : PiLp 2 E := WithLp.toLp 2 ![1, -1, 1]
    let p₁ : PiLp 2 E := WithLp.toLp 2 ![-1, 1, -1]
    let x : ℕ → PiLp 2 E := fun k ↦ if Even k then p₀ else p₁
    (∀ i, IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      ContDiff ℝ 1 f ∧
      (∀ z ∈ productBlockSet X, ∀ i : Fin 3,
        ConvexOn ℝ (X i) (fun v ↦ f (blockInsert z i v))) ∧
      IsCyclicBlockSeq f X x ∧
      MapClusterPt p₀ atTop x ∧
      ¬ IsBlockCoordMinOn f (productBlockSet X) p₀ ∧
      ¬ IsStationaryOn f (productBlockSet X) p₀ := by
  intro E X f p₀ p₁ x
  have hX_prop : ∀ i, IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun _ ↦ ⟨isClosed_Icc, convex_Icc (-1) 1⟩
  have hf_diff : Differentiable ℝ f := by
    have h0 : Differentiable ℝ (fun x : PiLp 2 E ↦ x 0) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 0).toContinuousLinearMap.differentiable
    have h1 : Differentiable ℝ (fun x : PiLp 2 E ↦ x 1) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 1).toContinuousLinearMap.differentiable
    have h2 : Differentiable ℝ (fun x : PiLp 2 E ↦ x 2) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 2).toContinuousLinearMap.differentiable
    exact (((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)).neg
  have hf_cd : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x 0) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 0).toContinuousLinearMap.contDiff
    have h1 : ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x 1) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 1).toContinuousLinearMap.contDiff
    have h2 : ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x 2) :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) 2).toContinuousLinearMap.contDiff
    exact (((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)).neg
  have h_conv : ∀ z ∈ productBlockSet X, ∀ i : Fin 3,
      ConvexOn ℝ (X i) (fun v ↦ f (blockInsert z i v)) := by
    intro z _ i
    rcases fin_three_eq i with rfl | rfl | rfl
    · have heq : (fun v : ℝ ↦ f (blockInsert z 0 v)) =
          fun v ↦ -(z 1 + z 2) * v + (-z 1 * z 2) := by
        ext v
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne h10, blockInsert_ne h20]
        ring
      rw [heq]
      exact convexOn_Icc_linear
    · have heq : (fun v : ℝ ↦ f (blockInsert z 1 v)) =
          fun v ↦ -(z 0 + z 2) * v + (-z 2 * z 0) := by
        ext v
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne h01, blockInsert_ne h21]
        ring
      rw [heq]
      exact convexOn_Icc_linear
    · have heq : (fun v : ℝ ↦ f (blockInsert z 2 v)) =
          fun v ↦ -(z 0 + z 1) * v + (-z 0 * z 1) := by
        ext v
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        dsimp only [f]
        rw [blockInsert_same, blockInsert_ne h02, blockInsert_ne h12]
        ring
      rw [heq]
      exact convexOn_Icc_linear
  have hp₀_mem : p₀ ∈ productBlockSet X := fun i ↦ by fin_cases i <;> norm_num [p₀, X]
  have hp₁_mem : p₁ ∈ productBlockSet X := fun i ↦ by fin_cases i <;> norm_num [p₁, X]
  have hstep_even : ∀ i : Fin 3, p₁ i ∈ X i ∧
      IsMinOn (fun u ↦ f (blockInsert (cyclicSweepPrefix p₀ p₁ i) i u)) (X i) (p₁ i) := by
    intro i
    rcases fin_three_eq i with rfl | rfl | rfl
    · refine ⟨hp₁_mem 0, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h10, blockInsert_ne h20,
        blockInsert_same, blockInsert_ne h10, blockInsert_ne h20,
        cyclicSweepPrefix_ge (by decide), cyclicSweepPrefix_ge (by decide)]
      dsimp only [p₀, p₁]; norm_num
    · refine ⟨hp₁_mem 1, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h01, blockInsert_ne h21,
        blockInsert_same, blockInsert_ne h01, blockInsert_ne h21,
        cyclicSweepPrefix_lt (by decide), cyclicSweepPrefix_ge (by decide)]
      dsimp only [p₀, p₁]; norm_num
    · refine ⟨hp₁_mem 2, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h02, blockInsert_ne h12,
        blockInsert_same, blockInsert_ne h02, blockInsert_ne h12,
        cyclicSweepPrefix_lt (by decide), cyclicSweepPrefix_lt (by decide)]
      dsimp only [p₀, p₁]; norm_num
  have hstep_odd : ∀ i : Fin 3, p₀ i ∈ X i ∧
      IsMinOn (fun u ↦ f (blockInsert (cyclicSweepPrefix p₁ p₀ i) i u)) (X i) (p₀ i) := by
    intro i
    rcases fin_three_eq i with rfl | rfl | rfl
    · refine ⟨hp₀_mem 0, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h10, blockInsert_ne h20,
        blockInsert_same, blockInsert_ne h10, blockInsert_ne h20,
        cyclicSweepPrefix_ge (by decide), cyclicSweepPrefix_ge (by decide)]
      dsimp only [p₀, p₁]; norm_num
    · refine ⟨hp₀_mem 1, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h01, blockInsert_ne h21,
        blockInsert_same, blockInsert_ne h01, blockInsert_ne h21,
        cyclicSweepPrefix_lt (by decide), cyclicSweepPrefix_ge (by decide)]
      dsimp only [p₀, p₁]; norm_num
    · refine ⟨hp₀_mem 2, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h02, blockInsert_ne h12,
        blockInsert_same, blockInsert_ne h02, blockInsert_ne h12,
        cyclicSweepPrefix_lt (by decide), cyclicSweepPrefix_lt (by decide)]
      dsimp only [p₀, p₁]; norm_num
  have hcyc : IsCyclicBlockSeq f X x := by
    refine ⟨by simpa [x] using hp₀_mem, fun k i ↦ ?_⟩
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hxk : x k = p₀ := ite_eq_left_iff.mpr fun h ↦ absurd hk h
      have hxk1 : x (k + 1) = p₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hk1
      rw [hxk, hxk1]
      exact hstep_even i
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hxk : x k = p₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hk
      have hxk1 : x (k + 1) = p₀ := ite_eq_left_iff.mpr fun h ↦ absurd hk1 h
      rw [hxk, hxk1]
      exact hstep_odd i
  have hcluster : MapClusterPt p₀ atTop x := by
    have heven : Tendsto (fun k : ℕ ↦ x (2 * k)) atTop (𝓝 p₀) := by
      have heq : (fun k : ℕ ↦ x (2 * k)) = fun _ ↦ p₀ :=
        funext fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h
      rw [heq]
      exact tendsto_const_nhds
    exact MapClusterPt.of_comp (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k zero_lt_two)
      tendsto_id) heven.mapClusterPt
  have hnot_bm : ¬ IsBlockCoordMinOn f (productBlockSet X) p₀ := by
    intro hbm
    have hmin1 := (isBlockCoordMinOn_iff.mp hbm).2 1
    rw [blockSlice_productBlockSet hp₀_mem 1] at hmin1
    have hle := isMinOn_iff.mp hmin1 1 (by norm_num [X])
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    dsimp only [f] at hle
    rw [blockInsert_same, blockInsert_ne h01, blockInsert_ne h21,
      blockInsert_same, blockInsert_ne h01, blockInsert_ne h21] at hle
    dsimp only [p₀] at hle
    norm_num at hle
  have hnot_stat : ¬ IsStationaryOn f (productBlockSet X) p₀ := by
    intro hstat
    let q : PiLp 2 E := WithLp.toLp 2 ![1, 1, 1]
    have hq_mem : q ∈ productBlockSet X := fun i ↦ by fin_cases i <;> norm_num [q, X]
    have hge := (isStationaryOn_iff.mp hstat).2 q hq_mem
    have hf0 : HasFDerivAt f (fderiv ℝ f p₀) (blockInsert p₀ 1 (p₀ 1)) := by
      rw [blockInsert_self]
      exact (hf_diff p₀).hasFDerivAt
    have hcomp : HasFDerivAt (fun v : ℝ ↦ f (blockInsert p₀ 1 v))
        ((fderiv ℝ f p₀).comp (blockEmbedCLM E 1)) (p₀ 1) :=
      hf0.comp (p₀ 1) (hasFDerivAt_blockInsert p₀ 1 (p₀ 1))
    have hslice_eq : (fun v : ℝ ↦ f (blockInsert p₀ 1 v)) = fun v ↦ (-2 : ℝ) * v - 1 := by
      ext v
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      dsimp only [f]
      rw [blockInsert_same, blockInsert_ne h01, blockInsert_ne h21]
      dsimp only [p₀]
      norm_num
      ring
    have hderiv_1d : HasDerivAt (fun v : ℝ ↦ f (blockInsert p₀ 1 v)) (-2) (p₀ 1) := by
      rw [hslice_eq]
      simpa using ((hasDerivAt_id (p₀ 1)).const_mul (-2 : ℝ)).sub_const 1
    have hfderiv_e1 : fderiv ℝ f p₀ (blockEmbedCLM E 1 1) = -2 := by
      simpa using hcomp.hasDerivAt.unique hderiv_1d
    have hsub_eq : q - p₀ = (2 : ℝ) • blockEmbedCLM E 1 1 := by
      ext j
      rcases fin_three_eq j with rfl | rfl | rfl
      · have h01 : (0 : Fin 3) ≠ 1 := by decide
        simp [q, p₀, blockEmbedCLM_ne h01]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, blockEmbedCLM_same, smul_eq_mul,
          q, p₀, Fin.isValue, Matrix.cons_val_one]
        norm_num
      · have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp [q, p₀, blockEmbedCLM_ne h21]
    rw [hsub_eq, map_smul, smul_eq_mul, hfderiv_e1] at hge
    norm_num at hge
  exact ⟨hX_prop, hf_cd, h_conv, hcyc, hcluster, hnot_bm, hnot_stat⟩

end Witnesses

end Optimization
