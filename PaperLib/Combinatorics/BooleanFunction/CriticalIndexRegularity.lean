/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Basic.Real.Sign
public import PaperLib.Combinatorics.BooleanFunction.MultilinearInvariance
public import PaperLib.Computability.QueryComplexity.DecisionTree

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical-Index Decision-Tree Regularity Lemma for Multilinear Polynomials

This module formalizes the Diakonikolas–Servedio–Tan–Wan critical-index decision-tree regularity
lemma for degree-$d$ multilinear real polynomials on the Boolean hypercube, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.BooleanFunction.RestrictionTree`,
  `PaperLib.BooleanFunction.RestrictionTree.depth`,
  `PaperLib.BooleanFunction.RestrictionTree.toDTree`,
  `PaperLib.BooleanFunction.RestrictionTree.routedAssign`,
  `PaperLib.BooleanFunction.applyPartialAssign`,
  `PaperLib.BooleanFunction.restrictCoord`,
  `PaperLib.BooleanFunction.RestrictionTree.leafExpect`,
  `PaperLib.BooleanFunction.RestrictionTree.IsNonRedundant`: coordinate restriction decision trees,
  embedding into `QueryComplexity.DTree`, partial assignments, single-coordinate restrictions,
  recursive leaf expectations, and non-redundancy.
- `PaperLib.BooleanFunction.IsConstDominated`: `Λ * √Var(p) ≤ |𝔼[p]|`.
- `PaperLib.BooleanFunction.dstwStageTree`,
  `PaperLib.BooleanFunction.dstwRegularityTree`: greedy high-influence stage tree and iterated
  multistage regularity tree.

## Main results

- `PaperLib.BooleanFunction.RestrictionTree.leafExpect_eq_expect`,
  `PaperLib.BooleanFunction.totalDegree_restrictCoord_le`,
  `PaperLib.BooleanFunction.influence_restrictCoord_self`,
  `PaperLib.BooleanFunction.expect_cubeVariance_restrictCoord`,
  `PaperLib.BooleanFunction.expect_totalInfluence_restrictCoord`: leaf-expectation identity and
  averaged variance / total-influence drop under single-coordinate restriction.
- `PaperLib.BooleanFunction.dstwStageTree_depth_le`,
  `PaperLib.BooleanFunction.dstwStageTree_nonRedundant`,
  `PaperLib.BooleanFunction.dstwStageTree_badVar_expect_le`,
  `PaperLib.BooleanFunction.dstwStageTree_failure_prob_le`: single-stage potential telescope and
  Markov + Chebyshev + Paley–Zygmund failure-probability contraction.
- `PaperLib.BooleanFunction.dstwRegularityTree_depth_le`,
  `PaperLib.BooleanFunction.dstwRegularityTree_nonRedundant`,
  `PaperLib.BooleanFunction.dstw_critical_index_regularity`,
  `PaperLib.BooleanFunction.dstw_critical_index_regularity_sign_almost_const`: Diakonikolas–
  Servedio–Tan–Wan critical-index regularity lemma (general and exponential sign-almost-constant
  form).

## References

- I. Diakonikolas, R. A. Servedio, L.-Y. Tan, and A. Wan, *A regularity lemma, and low-weight
  approximators, for linear threshold functions*, Proceedings of the 25th Annual IEEE Conference on
  Computational Complexity (CCC 2010), pp. 211–222, `doi:10.1109/CCC.2010.28`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapter 5 &
  Chapter 9, `ISBN 978-1-107-03832-5`.
-/

public section

namespace PaperLib.BooleanFunction

open Cslib.BitString Finset Real
open scoped BigOperators

/-! ### Restriction Decision Trees, Partial Assignments, and Single-Coordinate Restriction -/

section RestrictionTrees

/-- Binary decision tree querying coordinates in `ι` and branching on `false` (`left`) vs `true`
(`right`) to partition the Boolean cube into subcubes. -/
inductive RestrictionTree (ι : Type*) where
  /-- Leaf terminating the restriction along the current path. -/
  | leaf : RestrictionTree ι
  /-- Internal node querying coordinate `i`, taking `left` on `false` and `right` on `true`. -/
  | branch (i : ι) (left right : RestrictionTree ι) : RestrictionTree ι
  deriving DecidableEq

namespace RestrictionTree

variable {ι : Type*}

/-- Worst-case depth (longest root-to-leaf path length) of a `RestrictionTree`. -/
def depth : RestrictionTree ι → ℕ
  | .leaf => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- Definitional unfolding of `RestrictionTree.depth`. -/
lemma depth_def (t : RestrictionTree ι) :
    t.depth = match t with
      | .leaf => 0
      | .branch _ l r => 1 + max l.depth r.depth := by
  cases t <;> rfl

/-- A leaf has depth `0`. -/
@[simp, grind =] lemma depth_leaf : (.leaf : RestrictionTree ι).depth = 0 := by rfl

/-- A branch has depth `1 + max l.depth r.depth`. -/
@[simp, grind =] lemma depth_branch (i : ι) (l r : RestrictionTree ι) :
    (RestrictionTree.branch i l r).depth = 1 + max l.depth r.depth := by rfl

/-- Auxiliary embedding into `QueryComplexity.DTree` accumulating the partial assignment `ρ`. -/
def toDTreeAux [DecidableEq ι] (ρ : ι → Option Bool) :
    RestrictionTree ι → QueryComplexity.DTree ι Bool (ι → Option Bool)
  | .leaf => .leaf ρ
  | .branch i l r => .node i fun b ↦
      if b then r.toDTreeAux (Function.update ρ i (some true))
      else l.toDTreeAux (Function.update ρ i (some false))

/-- Convert a `RestrictionTree ι` to a deterministic query tree `QueryComplexity.DTree` returning
the partial assignment reached at each leaf. -/
def toDTree [DecidableEq ι] (t : RestrictionTree ι) :
    QueryComplexity.DTree ι Bool (ι → Option Bool) :=
  t.toDTreeAux (fun _ ↦ none)

private lemma toDTreeAux_depth [DecidableEq ι] (ρ : ι → Option Bool) (t : RestrictionTree ι) :
    (t.toDTreeAux ρ).depth = t.depth := by
  induction t generalizing ρ with
  | leaf => rfl
  | branch i l r ihl ihr =>
    simp only [toDTreeAux, QueryComplexity.DTree.depth_node, depth_branch]
    have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hbool]
    simp only [Finset.sup_insert, Finset.sup_singleton, Bool.false_eq_true, ↓reduceIte, ihl, ihr]

/-- `t.toDTree.depth = t.depth`. -/
@[simp] lemma toDTree_depth [DecidableEq ι] (t : RestrictionTree ι) :
    t.toDTree.depth = t.depth :=
  toDTreeAux_depth (fun _ ↦ none) t

/-- Auxiliary routed partial assignment along input `x : ι → Bool` starting from `ρ`. -/
def routedAssignAux [DecidableEq ι] (ρ : ι → Option Bool) :
    RestrictionTree ι → (ι → Bool) → (ι → Option Bool)
  | .leaf, _ => ρ
  | .branch i l r, x =>
      if x i then r.routedAssignAux (Function.update ρ i (some true)) x
      else l.routedAssignAux (Function.update ρ i (some false)) x

/-- `routedAssignAux` on a leaf returns `ρ`. -/
@[simp, grind =] lemma routedAssignAux_leaf [DecidableEq ι] (ρ : ι → Option Bool) (x : ι → Bool) :
    (RestrictionTree.leaf : RestrictionTree ι).routedAssignAux ρ x = ρ := by rfl

/-- `routedAssignAux` on a branch updates `ρ` at the queried coordinate and recurses. -/
@[simp, grind =] lemma routedAssignAux_branch [DecidableEq ι] (ρ : ι → Option Bool) (i : ι)
    (l r : RestrictionTree ι) (x : ι → Bool) :
    (RestrictionTree.branch i l r).routedAssignAux ρ x =
      if x i then r.routedAssignAux (Function.update ρ i (some true)) x
      else l.routedAssignAux (Function.update ρ i (some false)) x := by rfl

/-- Partial assignment `ι → Option Bool` traced by `x : ι → Bool` from root to leaf of `t`. -/
def routedAssign [DecidableEq ι] (t : RestrictionTree ι) (x : ι → Bool) : ι → Option Bool :=
  t.routedAssignAux (fun _ ↦ none) x

/-- Definitional unfolding of `RestrictionTree.routedAssign`. -/
@[grind =] lemma routedAssign_def [DecidableEq ι] (t : RestrictionTree ι) (x : ι → Bool) :
    t.routedAssign x = t.routedAssignAux (fun _ ↦ none) x := by rfl

/-- `routedAssign` on a leaf is the everywhere-`none` partial assignment. -/
@[simp, grind =] lemma routedAssign_leaf [DecidableEq ι] (x : ι → Bool) :
    (RestrictionTree.leaf : RestrictionTree ι).routedAssign x = fun _ ↦ none := by rfl

/-- `routedAssign` on a branch routes along `x i`. -/
@[simp, grind =] lemma routedAssign_branch [DecidableEq ι] (i : ι) (l r : RestrictionTree ι)
    (x : ι → Bool) :
    (RestrictionTree.branch i l r).routedAssign x =
      if x i then r.routedAssignAux (Function.update (fun _ ↦ none) i (some true)) x
      else l.routedAssignAux (Function.update (fun _ ↦ none) i (some false)) x := by rfl

private lemma toDTreeAux_eval [DecidableEq ι] (ρ : ι → Option Bool) (t : RestrictionTree ι)
    (x : ι → Bool) : (t.toDTreeAux ρ).eval x = t.routedAssignAux ρ x := by
  induction t generalizing ρ with
  | leaf => rfl
  | branch i l r ihl ihr =>
    simp only [toDTreeAux, QueryComplexity.DTree.eval_node, routedAssignAux]
    cases x i <;> simp [ihl, ihr]

/-- `t.toDTree.eval x = t.routedAssign x`. -/
@[simp] lemma toDTree_eval [DecidableEq ι] (t : RestrictionTree ι) (x : ι → Bool) :
    t.toDTree.eval x = t.routedAssign x :=
  toDTreeAux_eval (fun _ ↦ none) t x

/-- Predicate asserting that coordinate `i` is never queried in `t`. -/
def NotQueried (i : ι) : RestrictionTree ι → Prop
  | .leaf => True
  | .branch j l r => i ≠ j ∧ l.NotQueried i ∧ r.NotQueried i

/-- Every coordinate is unqueried in a leaf tree. -/
@[simp] lemma notQueried_leaf (i : ι) : (RestrictionTree.leaf : RestrictionTree ι).NotQueried i :=
  trivial

/-- Recursive characterization of `NotQueried` at a branch node. -/
@[grind =] lemma notQueried_branch (i j : ι) (l r : RestrictionTree ι) :
    (RestrictionTree.branch j l r).NotQueried i ↔ i ≠ j ∧ l.NotQueried i ∧ r.NotQueried i :=
  Iff.rfl

/-- Predicate asserting that no coordinate is queried more than once on any root-to-leaf path. -/
def IsNonRedundant : RestrictionTree ι → Prop
  | .leaf => True
  | .branch i l r => l.NotQueried i ∧ r.NotQueried i ∧ l.IsNonRedundant ∧ r.IsNonRedundant

/-- A leaf restriction tree is trivially non-redundant. -/
@[simp] lemma isNonRedundant_leaf : (RestrictionTree.leaf : RestrictionTree ι).IsNonRedundant :=
  trivial

/-- Recursive characterization of `IsNonRedundant` at a branch node. -/
@[grind =] lemma isNonRedundant_branch (i : ι) (l r : RestrictionTree ι) :
    (RestrictionTree.branch i l r).IsNonRedundant ↔
      l.NotQueried i ∧ r.NotQueried i ∧ l.IsNonRedundant ∧ r.IsNonRedundant :=
  Iff.rfl

private lemma routedAssignAux_update_of_notQueried [DecidableEq ι] {i : ι}
    {t : RestrictionTree ι} (ht : t.NotQueried i) (ρ : ι → Option Bool) (x : ι → Bool)
    (b : Bool) : t.routedAssignAux ρ (Function.update x i b) = t.routedAssignAux ρ x := by
  induction t generalizing ρ with
  | leaf => rfl
  | branch j l r ihl ihr =>
    rcases ht with ⟨hij, hnl, hnr⟩
    simp only [routedAssignAux, Function.update_of_ne hij.symm]
    cases x j
    · exact ihl hnl (Function.update ρ j (some false))
    · exact ihr hnr (Function.update ρ j (some true))

end RestrictionTree

/-- Apply a partial assignment `ρ : ι → Option Bool` to a full assignment `x : ι → Bool`, keeping
fixed coordinates from `ρ` and free coordinates from `x`. -/
def applyPartialAssign {ι : Type*} (ρ : ι → Option Bool) (x : ι → Bool) : ι → Bool :=
  fun j ↦ (ρ j).getD (x j)

/-- Definitional unfolding of `PaperLib.BooleanFunction.applyPartialAssign`. -/
lemma applyPartialAssign_def {ι : Type*} (ρ : ι → Option Bool) (x : ι → Bool) (j : ι) :
    applyPartialAssign ρ x j = (ρ j).getD (x j) := by rfl

/-- Single-coordinate restriction `p_b(x) = p(Function.update x i b)`. -/
def restrictCoord {ι : Type*} [DecidableEq ι] (p : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    (ι → Bool) → ℝ :=
  fun x ↦ p (Function.update x i b)

/-- Definitional unfolding of `PaperLib.BooleanFunction.restrictCoord`. -/
lemma restrictCoord_def {ι : Type*} [DecidableEq ι] (p : (ι → Bool) → ℝ) (i : ι) (b : Bool)
    (x : ι → Bool) : restrictCoord p i b x = p (Function.update x i b) := by rfl

private lemma applyPartialAssign_update_eq_of_none {ι : Type*} [DecidableEq ι]
    {ρ : ι → Option Bool} {i : ι} (hρi : ρ i = none) (b : Bool) (x : ι → Bool) :
    applyPartialAssign ρ (Function.update x i b) =
      applyPartialAssign (Function.update ρ i (some b)) x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [applyPartialAssign, hρi]
  · simp [applyPartialAssign, hj]

namespace RestrictionTree

variable {ι : Type*} [DecidableEq ι]

/-- Recursive leaf expectation `𝔼_{ρ ∼ t} [F(p ↾ ρ)]` of a functional `F` over the leaves of
`t`. -/
noncomputable def leafExpect :
    RestrictionTree ι → ((ι → Bool) → ℝ) → (((ι → Bool) → ℝ) → ℝ) → ℝ
  | .leaf, p, F => F p
  | .branch i l r, p, F =>
      (l.leafExpect (restrictCoord p i false) F +
        r.leafExpect (restrictCoord p i true) F) / 2

/-- Leaf expectation on `.leaf` evaluates `F p`. -/
@[simp, grind =] lemma leafExpect_leaf (p : (ι → Bool) → ℝ) (F : ((ι → Bool) → ℝ) → ℝ) :
    (RestrictionTree.leaf : RestrictionTree ι).leafExpect p F = F p := by rfl

/-- Leaf expectation on `.branch i l r` averages the two child leaf expectations. -/
@[simp, grind =] lemma leafExpect_branch (i : ι) (l r : RestrictionTree ι)
    (p : (ι → Bool) → ℝ) (F : ((ι → Bool) → ℝ) → ℝ) :
    (RestrictionTree.branch i l r).leafExpect p F =
      (l.leafExpect (restrictCoord p i false) F +
        r.leafExpect (restrictCoord p i true) F) / 2 := by rfl

lemma leafExpect_nonneg (t : RestrictionTree ι) (p : (ι → Bool) → ℝ)
    {F : ((ι → Bool) → ℝ) → ℝ} (hF : ∀ q, 0 ≤ F q) : 0 ≤ t.leafExpect p F := by
  induction t generalizing p with
  | leaf => exact hF p
  | branch i l r ihl ihr => exact div_nonneg (add_nonneg (ihl _) (ihr _)) (by norm_num)

lemma leafExpect_mono (t : RestrictionTree ι) (p : (ι → Bool) → ℝ)
    {F G : ((ι → Bool) → ℝ) → ℝ} (hFG : ∀ q, F q ≤ G q) :
    t.leafExpect p F ≤ t.leafExpect p G := by
  induction t generalizing p with
  | leaf => exact hFG p
  | branch i l r ihl ihr =>
    exact div_le_div_of_nonneg_right (add_le_add (ihl _) (ihr _)) (by norm_num)

lemma leafExpect_add (t : RestrictionTree ι) (p : (ι → Bool) → ℝ)
    (F G : ((ι → Bool) → ℝ) → ℝ) :
    t.leafExpect p (fun q ↦ F q + G q) = t.leafExpect p F + t.leafExpect p G := by
  induction t generalizing p with
  | leaf => rfl
  | branch i l r ihl ihr => simp only [leafExpect, ihl, ihr]; ring

lemma leafExpect_const_mul (t : RestrictionTree ι) (p : (ι → Bool) → ℝ) (c : ℝ)
    (F : ((ι → Bool) → ℝ) → ℝ) :
    t.leafExpect p (fun q ↦ c * F q) = c * t.leafExpect p F := by
  induction t generalizing p with
  | leaf => rfl
  | branch i l r ihl ihr => simp only [leafExpect, ihl, ihr]; ring

section FintypeExpect

variable [Fintype ι]

/-- Leaf-expectation identity for `RestrictionTree.leafExpect` starting from a compatible partial
assignment `ρ` that does not pre-assign any coordinate queried by `t`. -/
private lemma leafExpect_eq_expect_aux {t : RestrictionTree ι} (ht : t.IsNonRedundant)
    (ρ : ι → Option Bool) (hρ : ∀ j, ρ j ≠ none → t.NotQueried j)
    (p : (ι → Bool) → ℝ) (F : ((ι → Bool) → ℝ) → ℝ) :
    t.leafExpect (fun y ↦ p (applyPartialAssign ρ y)) F =
      𝔼 x : ι → Bool, F (fun y ↦ p (applyPartialAssign (t.routedAssignAux ρ x) y)) := by
  induction t generalizing ρ with
  | leaf => simp [leafExpect, routedAssignAux]
  | branch i l r ihl ihr =>
    rcases ht with ⟨hnl, hnr, hrl, hrr⟩
    have hρi : ρ i = none := by
      by_contra hne
      exact (hρ i hne).1 rfl
    let rf := Function.update ρ i (some false)
    let rt := Function.update ρ i (some true)
    have hrf_compat : ∀ j, rf j ≠ none → l.NotQueried j := fun j hj ↦ by
      by_cases hji : j = i
      · exact hji ▸ hnl
      · exact (hρ j (by simpa [rf, hji] using hj)).2.1
    have hrt_compat : ∀ j, rt j ≠ none → r.NotQueried j := fun j hj ↦ by
      by_cases hji : j = i
      · exact hji ▸ hnr
      · exact (hρ j (by simpa [rt, hji] using hj)).2.2
    have hsplit : (𝔼 x : ι → Bool, F (fun y ↦ p (applyPartialAssign
          ((RestrictionTree.branch i l r).routedAssignAux ρ x) y))) =
        ((𝔼 s : ι → Bool, F (fun y ↦ p (applyPartialAssign (l.routedAssignAux rf s) y))) +
          (𝔼 s : ι → Bool, F (fun y ↦ p (applyPartialAssign (r.routedAssignAux rt s) y)))) /
          2 := by
      rw [← Fintype.expect_expect_update _ i]
      simp only [Fintype.expect_bool, routedAssignAux, Function.update_self, Bool.false_eq_true,
        ↓reduceIte, routedAssignAux_update_of_notQueried hnl,
        routedAssignAux_update_of_notQueried hnr, rf, rt]
      rw [← Finset.expect_div, Finset.expect_add_distrib]
    have hrf : restrictCoord (fun y ↦ p (applyPartialAssign ρ y)) i false =
        fun y ↦ p (applyPartialAssign rf y) := by
      ext y; exact congrArg p (applyPartialAssign_update_eq_of_none hρi false y)
    have hrt : restrictCoord (fun y ↦ p (applyPartialAssign ρ y)) i true =
        fun y ↦ p (applyPartialAssign rt y) := by
      ext y; exact congrArg p (applyPartialAssign_update_eq_of_none hρi true y)
    rw [leafExpect, hrf, hrt, ihl hrl rf hrf_compat, ihr hrr rt hrt_compat, hsplit]

/-- **Leaf Expectation Identity**: for every non-redundant restriction tree `t`,
`t.leafExpect p F = 𝔼 x, F (fun y ↦ p (applyPartialAssign (t.routedAssign x) y))`. -/
theorem leafExpect_eq_expect {t : RestrictionTree ι} (ht : t.IsNonRedundant)
    (p : (ι → Bool) → ℝ) (F : ((ι → Bool) → ℝ) → ℝ) :
    t.leafExpect p F =
      𝔼 x : ι → Bool, F (fun y ↦ p (applyPartialAssign (t.routedAssign x) y)) := by
  have hp : p = fun y ↦ p (applyPartialAssign (fun _ ↦ none) y) := by
    ext y; congr 1
  conv_lhs => rw [hp]
  simpa [routedAssign] using
    leafExpect_eq_expect_aux ht (fun _ ↦ none) (fun _ h ↦ absurd rfl h) p F

lemma leafExpect_expect_pointwise (t : RestrictionTree ι) (p : (ι → Bool) → ℝ) (g : ℝ → ℝ) :
    t.leafExpect p (fun q ↦ 𝔼 y : ι → Bool, g (q y)) = 𝔼 x : ι → Bool, g (p x) := by
  induction t generalizing p with
  | leaf => rfl
  | branch i l r ihl ihr =>
    rw [leafExpect, ihl, ihr, ← Fintype.expect_expect_update (fun x ↦ g (p x)) i]
    simp_rw [Fintype.expect_bool, restrictCoord_def]
    rw [← Finset.expect_div, Finset.expect_add_distrib]

end FintypeExpect

end RestrictionTree

/-- `p` is `Λ`-constant-dominated if `Λ * √Var(p) ≤ |𝔼[p]|`. -/
def IsConstDominated {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ) (p : (ι → Bool) → ℝ) : Prop :=
  Λ * Real.sqrt (cubeVariance p) ≤ |𝔼 x : ι → Bool, p x|

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsConstDominated`. -/
lemma isConstDominated_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ)
    (p : (ι → Bool) → ℝ) :
    IsConstDominated Λ p = (Λ * Real.sqrt (cubeVariance p) ≤ |𝔼 x : ι → Bool, p x|) := by rfl

/-- Characterization of `PaperLib.BooleanFunction.IsConstDominated`. -/
@[simp, grind =] lemma isConstDominated_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ)
    (p : (ι → Bool) → ℝ) :
    IsConstDominated Λ p ↔ Λ * Real.sqrt (cubeVariance p) ≤ |𝔼 x : ι → Bool, p x| := by
  exact Iff.rfl

end RestrictionTrees

/-! ### Fourier Formulas and Averaged Variance / Influence Drop Under Restriction -/

section RestrictionFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma fourierCoeff_restrictCoord_mem (p : (ι → Bool) → ℝ) {i : ι} (b : Bool)
    {S : Finset ι} (hi : i ∈ S) : fourierCoeff (restrictCoord p i b) S = 0 := by
  rw [fourierCoeff, ← Fintype.expect_expect_update _ i]
  refine Finset.expect_eq_zero fun s _ ↦ ?_
  rw [Fintype.expect_bool]
  have hupdate : ∀ a : Bool, restrictCoord p i b (Function.update s i a) = restrictCoord p i b s :=
    fun a ↦ by simp [restrictCoord_def]
  have hchi : ∀ a : Bool, chi ℝ S (Function.update s i a) =
      signVal a * chi ℝ (S.erase i) s := fun a ↦ by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← Finset.mul_prod_erase S _ hi]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  simp only [hupdate, hchi, signVal_false, signVal_true, one_mul, neg_one_mul]
  ring

private lemma fourierCoeff_restrictCoord_notMem (p : (ι → Bool) → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) :
    fourierCoeff (restrictCoord p i false) S =
      fourierCoeff p S + fourierCoeff p (insert i S) ∧
    fourierCoeff (restrictCoord p i true) S =
      fourierCoeff p S - fourierCoeff p (insert i S) := by
  have hchi : ∀ (a : Bool) (s : ι → Bool), chi ℝ S (Function.update s i a) = chi ℝ S s :=
    fun a s ↦ by
      simp only [chi_eq_prod_signVal]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
  have hsum : fourierCoeff p S =
      (fourierCoeff (restrictCoord p i false) S + fourierCoeff (restrictCoord p i true) S) / 2 := by
    rw [fourierCoeff, ← Fintype.expect_expect_update _ i]
    simp_rw [Fintype.expect_bool, hchi, ← restrictCoord_def]
    rw [← Finset.expect_div, Finset.expect_add_distrib]; rfl
  have hdiff : fourierCoeff p (insert i S) =
      (fourierCoeff (restrictCoord p i false) S - fourierCoeff (restrictCoord p i true) S) / 2 := by
    have hchi' : ∀ (a : Bool) (s : ι → Bool),
        chi ℝ (insert i S) (Function.update s i a) = signVal a * chi ℝ S s := fun a s ↦ by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, Finset.prod_insert hi, Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
    rw [fourierCoeff, ← Fintype.expect_expect_update _ i]
    simp_rw [Fintype.expect_bool, hchi', signVal_false, signVal_true, one_mul, neg_one_mul,
      ← restrictCoord_def, mul_neg, ← sub_eq_add_neg]
    rw [← Finset.expect_div, Finset.expect_sub_distrib]; rfl
  constructor <;> linarith

private lemma fourierCoeff_restrictCoord_sq_avg (p : (ι → Bool) → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) :
    (fourierCoeff (restrictCoord p i false) S ^ 2 +
        fourierCoeff (restrictCoord p i true) S ^ 2) / 2 =
      fourierCoeff p S ^ 2 + fourierCoeff p (insert i S) ^ 2 := by
  obtain ⟨h0, h1⟩ := fourierCoeff_restrictCoord_notMem p hi
  rw [h0, h1]
  ring

/-- Single-coordinate restriction never increases multilinear degree:
`totalDegree (restrictCoord p i b) ≤ totalDegree p`. -/
theorem totalDegree_restrictCoord_le {κ : Type*} [Finite κ] [DecidableEq κ]
    (p : (κ → Bool) → ℝ) (i : κ) (b : Bool) :
    totalDegree (restrictCoord p i b) ≤ totalDegree p := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [totalDegree_le_iff_fourierCoeff_eq_zero]
  intro S hS
  by_cases hi : i ∈ S
  · exact fourierCoeff_restrictCoord_mem p b hi
  · have hdegS : fourierCoeff p S = 0 :=
      totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl S hS
    have hdegIns : fourierCoeff p (insert i S) = 0 := by
      refine totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl (insert i S) ?_
      rw [Finset.card_insert_of_notMem hi]
      exact lt_trans hS (Nat.lt_succ_self _)
    obtain ⟨h0, h1⟩ := fourierCoeff_restrictCoord_notMem p hi
    cases b <;> simp [h0, h1, hdegS, hdegIns]

/-- Restricting coordinate `i` annihilates its influence: `influence i (restrictCoord p i b) = 0`.
-/
theorem influence_restrictCoord_self (p : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    influence i (restrictCoord p i b) = 0 := by
  rw [influence_eq_sum_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [fourierCoeff_restrictCoord_mem p b (Finset.mem_filter.mp hS).2, sq, mul_zero]

private lemma influence_eq_zero_restrictCoord {p : (ι → Bool) → ℝ} {i : ι}
    (hi : influence i p = 0) (j : ι) (b : Bool) :
    influence i (restrictCoord p j b) = 0 := by
  have hzero : ∀ T : Finset ι, i ∈ T → fourierCoeff p T = 0 := by
    intro T hTi
    rw [influence_eq_sum_fourierCoeff_sq] at hi
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi T
      (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTi⟩))
  rw [influence_eq_sum_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSi : i ∈ S := (Finset.mem_filter.mp hS).2
  by_cases hj : j ∈ S
  · rw [fourierCoeff_restrictCoord_mem p b hj, sq, mul_zero]
  · obtain ⟨h0, h1⟩ := fourierCoeff_restrictCoord_notMem p hj
    have hS0 : fourierCoeff p S = 0 := hzero S hSi
    have hIns0 : fourierCoeff p (insert j S) = 0 :=
      hzero (insert j S) (Finset.mem_insert_of_mem hSi)
    cases b <;> simp [h0, h1, hS0, hIns0]

/-- **Averaged Variance Drop Under Single-Coordinate Restriction**:
`(Var(p_false) + Var(p_true)) / 2 = Var(p) - p̂({i})^2`. -/
theorem expect_cubeVariance_restrictCoord (p : (ι → Bool) → ℝ) (i : ι) :
    (cubeVariance (restrictCoord p i false) + cubeVariance (restrictCoord p i true)) / 2 =
      cubeVariance p - fourierCoeff p {i} ^ 2 := by
  rw [cubeVariance_eq_sum_fourierCoeff_sq, cubeVariance_eq_sum_fourierCoeff_sq,
    cubeVariance_eq_sum_fourierCoeff_sq]
  let A : Finset (Finset ι) := Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅ ∧ i ∉ S)
  have hsubA : A ⊆ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
  have hrestrict : ∀ b : Bool,
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅),
        fourierCoeff (restrictCoord p i b) S ^ 2 =
      ∑ S ∈ A, fourierCoeff (restrictCoord p i b) S ^ 2 := by
    intro b
    symm
    refine Finset.sum_subset hsubA fun S hS hSn ↦ ?_
    have hSne : S ≠ ∅ := (Finset.mem_filter.mp hS).2
    have hi : i ∈ S := by
      by_contra hni
      exact hSn (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hni⟩)
    rw [fourierCoeff_restrictCoord_mem p b hi, zero_pow two_ne_zero]
  rw [hrestrict false, hrestrict true, ← Finset.sum_add_distrib, Finset.sum_div]
  have havg : ∑ S ∈ A, (fourierCoeff (restrictCoord p i false) S ^ 2 +
      fourierCoeff (restrictCoord p i true) S ^ 2) / 2 =
      ∑ S ∈ A, (fourierCoeff p S ^ 2 + fourierCoeff p (insert i S) ^ 2) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact fourierCoeff_restrictCoord_sq_avg p (Finset.mem_filter.mp hS).2.2
  rw [havg, Finset.sum_add_distrib]
  let B : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι ↦ i ∈ T ∧ T ≠ {i})
  have hbij : ∑ S ∈ A, fourierCoeff p (insert i S) ^ 2 = ∑ T ∈ B, fourierCoeff p T ^ 2 := by
    refine Finset.sum_bij (fun S _ ↦ insert i S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      obtain ⟨hSne, hni⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_self i S, fun heq ↦ hSne ?_⟩
      ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
      have hjmem : j ∈ ({i} : Finset ι) := heq ▸ Finset.mem_insert_of_mem hj
      exact hni ((Finset.mem_singleton.mp hjmem) ▸ hj)
    · intro S₁ hS₁ S₂ hS₂ heq
      ext j; by_cases hj : j = i
      · subst hj; simp [(Finset.mem_filter.mp hS₁).2.2, (Finset.mem_filter.mp hS₂).2.2]
      · simpa [Finset.mem_insert, hj] using congrArg (fun T : Finset ι ↦ j ∈ T) heq
    · intro T hT
      obtain ⟨hiT, hne⟩ := (Finset.mem_filter.mp hT).2
      refine ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.notMem_erase i T⟩,
        Finset.insert_erase hiT⟩
      intro heq; exact hne (by rw [← Finset.insert_erase hiT, heq]; rfl)
  rw [hbij]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun S hSA hSB ↦
    (Finset.mem_filter.mp hSA).2.2 (Finset.mem_filter.mp hSB).2.1
  rw [← Finset.sum_union hdisj]
  have hpart : insert ({i} : Finset ι) (A ∪ B) =
      Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅) := by
    ext S
    simp only [A, B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact Finset.singleton_ne_empty i
      · exact h1
      · exact Finset.ne_empty_of_mem h1
    · intro hSne
      by_cases hiS : i ∈ S
      · by_cases hsi : S = {i}
        · exact Or.inl hsi
        · exact Or.inr (Or.inr ⟨hiS, hsi⟩)
      · exact Or.inr (Or.inl ⟨hSne, hiS⟩)
  have hnotmem : ({i} : Finset ι) ∉ A ∪ B := by
    simp [A, B]
  have hsum_ins := Finset.sum_insert (f := fun S : Finset ι ↦ fourierCoeff p S ^ 2) hnotmem
  rw [hpart] at hsum_ins
  linarith

/-- **Averaged Total-Influence Drop Under Single-Coordinate Restriction**:
`(I(p_false) + I(p_true)) / 2 = I(p) - Inf_i(p)`. -/
theorem expect_totalInfluence_restrictCoord (p : (ι → Bool) → ℝ) (i : ι) :
    (totalInfluence (restrictCoord p i false) + totalInfluence (restrictCoord p i true)) / 2 =
      totalInfluence p - influence i p := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    influence_eq_sum_fourierCoeff_sq]
  let A : Finset (Finset ι) := Finset.univ.filter (fun S : Finset ι ↦ i ∉ S)
  let B : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι ↦ i ∈ T)
  have hrestrict : ∀ b : Bool,
      ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff (restrictCoord p i b) S ^ 2 =
      ∑ S ∈ A, (S.card : ℝ) * fourierCoeff (restrictCoord p i b) S ^ 2 := by
    intro b
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
    have hi : i ∈ S := by
      by_contra hni
      exact hSn (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hni⟩)
    rw [fourierCoeff_restrictCoord_mem p b hi, zero_pow two_ne_zero, mul_zero]
  rw [hrestrict false, hrestrict true, ← Finset.sum_add_distrib, Finset.sum_div]
  have havg : ∑ S ∈ A, ((S.card : ℝ) * fourierCoeff (restrictCoord p i false) S ^ 2 +
      (S.card : ℝ) * fourierCoeff (restrictCoord p i true) S ^ 2) / 2 =
      ∑ S ∈ A, ((S.card : ℝ) * fourierCoeff p S ^ 2 +
        (S.card : ℝ) * fourierCoeff p (insert i S) ^ 2) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hsq := fourierCoeff_restrictCoord_sq_avg p (Finset.mem_filter.mp hS).2
    calc
      ((S.card : ℝ) * fourierCoeff (restrictCoord p i false) S ^ 2 +
          (S.card : ℝ) * fourierCoeff (restrictCoord p i true) S ^ 2) / 2
          = (S.card : ℝ) * ((fourierCoeff (restrictCoord p i false) S ^ 2 +
              fourierCoeff (restrictCoord p i true) S ^ 2) / 2) := by ring
      _ = (S.card : ℝ) * (fourierCoeff p S ^ 2 + fourierCoeff p (insert i S) ^ 2) := by
          rw [hsq]
      _ = (S.card : ℝ) * fourierCoeff p S ^ 2 + (S.card : ℝ) * fourierCoeff p (insert i S) ^ 2 := by
          ring
  rw [havg, Finset.sum_add_distrib]
  have hbij : ∑ S ∈ A, (S.card : ℝ) * fourierCoeff p (insert i S) ^ 2 =
      ∑ T ∈ B, (((T.card : ℝ) - 1) * fourierCoeff p T ^ 2) := by
    refine Finset.sum_bij (fun S _ ↦ insert i S) ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi2 : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi1, hi2]
      · have := congrArg (fun T : Finset ι ↦ j ∈ T) heq
        simpa [Finset.mem_insert, hj] using this
    · intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      exact ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩,
        Finset.insert_erase hiT⟩
    · intro S hS
      have hni : i ∉ S := (Finset.mem_filter.mp hS).2
      rw [Finset.card_insert_of_notMem hni]
      push_cast
      ring
  rw [hbij]
  have hsplitB : ∑ T ∈ B, (((T.card : ℝ) - 1) * fourierCoeff p T ^ 2) =
      ∑ T ∈ B, (T.card : ℝ) * fourierCoeff p T ^ 2 - ∑ T ∈ B, fourierCoeff p T ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hsplitB]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    exact (Finset.mem_filter.mp hSA).2 (Finset.mem_filter.mp hSB).2
  have hunion : A ∪ B = Finset.univ := by
    ext S
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' (i ∈ S)
  have hsum_full : ∑ S ∈ A, (S.card : ℝ) * fourierCoeff p S ^ 2 +
      ∑ T ∈ B, (T.card : ℝ) * fourierCoeff p T ^ 2 =
      ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  linarith

end RestrictionFormulas

/-! ### Single-Stage High-Influence Tree and Failure-Probability Contraction -/

section StageTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Greedy stage tree `dstwStageTree τ T p` of budget `T`: terminates at a leaf if `T = 0` or `p`
is `τ`-regular, and otherwise branches on a coordinate `i` with `Inf_i(p) > τ * Var(p)`. -/
noncomputable def dstwStageTree (τ : ℝ) : ℕ → ((ι → Bool) → ℝ) → RestrictionTree ι
  | 0, _ => .leaf
  | T + 1, p =>
      @dite _ (IsTauRegular τ p) (Classical.propDecidable _)
        (fun _ ↦ .leaf)
        (fun h ↦
          let i : ι := Classical.choose (not_forall.mp (mt (isTauRegular_iff τ p).mpr h))
          .branch i
            (dstwStageTree τ T (restrictCoord p i false))
            (dstwStageTree τ T (restrictCoord p i true)))

/-- `(dstwStageTree τ T p).depth ≤ T`. -/
theorem dstwStageTree_depth_le (τ : ℝ) (T : ℕ) (p : (ι → Bool) → ℝ) :
    (dstwStageTree τ T p).depth ≤ T := by
  classical
  induction T generalizing p with
  | zero => simp [dstwStageTree]
  | succ T ih =>
    rw [dstwStageTree]
    split_ifs with h
    · simp
    · simp only [RestrictionTree.depth_branch]
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ (max_le (ih _) (ih _))

private lemma dstwStageTree_notQueried {τ : ℝ} (hτ : 0 < τ) (T : ℕ) {p : (ι → Bool) → ℝ}
    {i : ι} (hi : influence i p = 0) : (dstwStageTree τ T p).NotQueried i := by
  classical
  induction T generalizing p with
  | zero => simp [dstwStageTree]
  | succ T ih =>
    rw [dstwStageTree]
    split_ifs with h
    · simp
    · simp only [RestrictionTree.NotQueried]
      let j : ι := Classical.choose (not_forall.mp (mt (isTauRegular_iff τ p).mpr h))
      have hj : τ * cubeVariance p < influence j p :=
        not_le.mp (Classical.choose_spec (not_forall.mp (mt (isTauRegular_iff τ p).mpr h)))
      have hij : i ≠ j := by
        intro heq
        rw [← heq, hi] at hj
        linarith [mul_nonneg hτ.le (cubeVariance_nonneg p)]
      exact ⟨hij, ih (influence_eq_zero_restrictCoord hi j false),
        ih (influence_eq_zero_restrictCoord hi j true)⟩

/-- For `τ > 0`, `dstwStageTree τ T p` is non-redundant. -/
theorem dstwStageTree_nonRedundant {τ : ℝ} (hτ : 0 < τ) (T : ℕ) (p : (ι → Bool) → ℝ) :
    (dstwStageTree τ T p).IsNonRedundant := by
  classical
  induction T generalizing p with
  | zero => simp [dstwStageTree]
  | succ T ih =>
    rw [dstwStageTree]
    split_ifs with h
    · simp
    · simp only [RestrictionTree.IsNonRedundant]
      let j : ι := Classical.choose (not_forall.mp (mt (isTauRegular_iff τ p).mpr h))
      exact ⟨dstwStageTree_notQueried hτ T (influence_restrictCoord_self p j false),
        dstwStageTree_notQueried hτ T (influence_restrictCoord_self p j true), ih _, ih _⟩

private lemma leafExpect_badVar_le (τ : ℝ) (T : ℕ) (p : (ι → Bool) → ℝ) :
    (dstwStageTree τ T p).leafExpect p
        (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0 (cubeVariance q)) ≤
      cubeVariance p := by
  classical
  induction T generalizing p with
  | zero =>
    rw [dstwStageTree, RestrictionTree.leafExpect]
    split_ifs
    · exact cubeVariance_nonneg p
    · exact le_rfl
  | succ T ih =>
    rw [dstwStageTree]
    split_ifs with h
    · simp only [RestrictionTree.leafExpect, h, ↓reduceIte]
      exact cubeVariance_nonneg p
    · rw [RestrictionTree.leafExpect]
      let j : ι := Classical.choose (not_forall.mp (mt (isTauRegular_iff τ p).mpr h))
      have hl := ih (restrictCoord p j false)
      have hr := ih (restrictCoord p j true)
      have hdrop := expect_cubeVariance_restrictCoord p j
      linarith [sq_nonneg (fourierCoeff p {j})]

/-- **Single-Stage Bad-Leaf Variance Potential Bound**: for `τ > 0` and budget `T`, writing
`Φ_T(p) = 𝔼_{q ∼ dstwStageTree τ T p} [1_{¬ IsTauRegular τ q} * Var(q)]`, we have
`T * Φ_T(p) ≤ totalInfluence p / τ`. -/
theorem dstwStageTree_badVar_expect_le {τ : ℝ} (hτ : 0 < τ) (T : ℕ) (p : (ι → Bool) → ℝ) :
    (T : ℝ) * (dstwStageTree τ T p).leafExpect p
        (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0 (cubeVariance q)) ≤
      totalInfluence p / τ := by
  classical
  induction T generalizing p with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg (totalInfluence_nonneg p) hτ.le
  | succ T ih =>
    rw [dstwStageTree]
    split_ifs with h
    · simp only [RestrictionTree.leafExpect, h, ↓reduceIte, mul_zero]
      exact div_nonneg (totalInfluence_nonneg p) hτ.le
    · rw [RestrictionTree.leafExpect]
      let j : ι := Classical.choose (not_forall.mp (mt (isTauRegular_iff τ p).mpr h))
      have hj : τ * cubeVariance p < influence j p :=
        not_le.mp (Classical.choose_spec (not_forall.mp (mt (isTauRegular_iff τ p).mpr h)))
      let Φ : ((ι → Bool) → ℝ) → ℝ := fun q ↦
        @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0 (cubeVariance q)
      let f0 := (dstwStageTree τ T (restrictCoord p j false)).leafExpect (restrictCoord p j false) Φ
      let f1 := (dstwStageTree τ T (restrictCoord p j true)).leafExpect (restrictCoord p j true) Φ
      have hT_bd : (T : ℝ) * (f0 + f1) / 2 ≤ (totalInfluence p - influence j p) / τ := by
        have hsum := add_le_add (ih (restrictCoord p j false)) (ih (restrictCoord p j true))
        calc
          (T : ℝ) * (f0 + f1) / 2 = ((T : ℝ) * f0 + (T : ℝ) * f1) / 2 := by ring
          _ ≤ (totalInfluence (restrictCoord p j false) / τ +
                totalInfluence (restrictCoord p j true) / τ) / 2 :=
              div_le_div_of_nonneg_right hsum (by norm_num)
          _ = ((totalInfluence (restrictCoord p j false) +
                totalInfluence (restrictCoord p j true)) / 2) / τ := by ring
          _ = (totalInfluence p - influence j p) / τ := by rw [expect_totalInfluence_restrictCoord]
      have hvar_bd : cubeVariance p ≤ influence j p / τ := (le_div_iff₀ hτ).mpr (by linarith)
      have hstep : f0 + f1 ≤ 2 * cubeVariance p := by
        have hb := leafExpect_badVar_le τ (T + 1) p
        rw [dstwStageTree] at hb
        simp only [h, ↓reduceDIte, RestrictionTree.leafExpect] at hb
        linarith
      have h1 : (f0 + f1) / 2 ≤ influence j p / τ := by linarith
      push_cast
      calc
        ((T : ℝ) + 1) * ((f0 + f1) / 2) = (T : ℝ) * (f0 + f1) / 2 + (f0 + f1) / 2 := by ring
        _ ≤ (totalInfluence p - influence j p) / τ + influence j p / τ := add_le_add hT_bd h1
        _ = totalInfluence p / τ := by ring

/-- Total influence of a degree-`≤ d` polynomial is bounded by `d * Var(p)`. -/
private lemma totalInfluence_le_mul_cubeVariance {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp_deg : totalDegree p ≤ d) : totalInfluence p ≤ (d : ℝ) * cubeVariance p := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, cubeVariance_eq_sum_fourierCoeff_sq]
  have hcoeff0 := totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg
  have hsum1 : ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅),
        (S.card : ℝ) * fourierCoeff p S ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
    have hE : S = ∅ := by simpa using hSn
    simp [hE]
  rw [hsum1, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  by_cases hS : d < S.card
  · rw [hcoeff0 S hS, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hS)) (sq_nonneg _)

/-- **Single-Stage Failure-Probability Contraction**: if `totalDegree p ≤ d`, `τ > 0`, `Λ ≥ 1`,
`η = (64 * Λ^2 * 9^d)⁻¹`, and `T ≥ 16 * 9^d * d / (τ * η)`, then the leaf failure probability
`Pr[¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q]` under `dstwStageTree τ T p` is at most
`1 - (4 * 9^d)⁻¹`. -/
theorem dstwStageTree_failure_prob_le {d : ℕ} {τ Λ : ℝ} (hτ : 0 < τ) (hΛ : 1 ≤ Λ)
    {T : ℕ} (hT : 16 * (9 : ℝ) ^ d * (d : ℝ) / (τ * (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹) ≤ (T : ℝ))
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) :
    (dstwStageTree τ T p).leafExpect p
        (fun q ↦ @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
          (Classical.propDecidable _) 1 0) ≤
      1 - (4 * (9 : ℝ) ^ d)⁻¹ := by
  classical
  let t := dstwStageTree τ T p
  let η : ℝ := (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹
  have hη_pos : 0 < η := by positivity
  by_cases hV : cubeVariance p = 0
  · have hreg : IsTauRegular τ p := IsTauRegular.of_cubeVariance_eq_zero hV
    have hle0 : t.leafExpect p
        (fun q ↦ @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
          (Classical.propDecidable _) 1 0) = 0 := by
      cases T <;>
        simp only [t, dstwStageTree, hreg, ↓reduceDIte, RestrictionTree.leafExpect,
          not_true_eq_false, false_and, ↓reduceIte]
    rw [hle0]
    have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hinv : (4 * (9 : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · have hVpos : 0 < cubeVariance p := lt_of_le_of_ne (cubeVariance_nonneg p) (Ne.symm hV)
    let V : ℝ := cubeVariance p
    have hV_pos : 0 < V := hVpos
    have hV_ne : V ≠ 0 := hVpos.ne'
    let bad1 : ((ι → Bool) → ℝ) → ℝ := fun q ↦
      if ¬ IsTauRegular τ q ∧ η * V < cubeVariance q then 1 else 0
    let bad2 : ((ι → Bool) → ℝ) → ℝ := fun q ↦
      if ¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q ∧ cubeVariance q ≤ η * V then 1 else 0
    have hsplit_pt : ∀ q,
        (@ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
          (Classical.propDecidable _) 1 0) ≤ bad1 q + bad2 q := by
      intro q
      dsimp only [bad1, bad2]
      split_ifs with h1 h2 h3 h4 h5
      all_goals norm_num
      rcases lt_or_ge (η * V) (cubeVariance q) with hlt | hle
      · exact h2 ⟨h1.1, hlt⟩
      · exact h4 ⟨h1.1, h1.2, hle⟩
    have hbd1 : t.leafExpect p bad1 ≤ (16 * (9 : ℝ) ^ d)⁻¹ := by
      have hmark : ∀ q, bad1 q ≤ (η * V)⁻¹ *
          (@ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0 (cubeVariance q)) := by
        intro q
        dsimp [bad1]
        split_ifs with hq hr
        · exfalso; exact hq.1 hr
        · rw [inv_mul_eq_div, one_le_div (mul_pos hη_pos hV_pos)]; exact hq.2.le
        · exact mul_nonneg (inv_nonneg.mpr (mul_pos hη_pos hV_pos).le) le_rfl
        · exact mul_nonneg (inv_nonneg.mpr (mul_pos hη_pos hV_pos).le) (cubeVariance_nonneg q)
      have hmono := t.leafExpect_mono p hmark
      rw [t.leafExpect_const_mul] at hmono
      have hpot := dstwStageTree_badVar_expect_le hτ T p
      have htot := totalInfluence_le_mul_cubeVariance hp_deg
      have hTpos : 0 < (T : ℝ) := by
        by_cases hd0 : d = 0
        · exfalso
          have hV0 : V = 0 := by
            dsimp only [V]; rw [cubeVariance_eq_sum_fourierCoeff_sq]
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            have hgt0 : 0 < S.card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hS).2)
            rw [totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg S (hd0 ▸ hgt0),
              zero_pow two_ne_zero]
          exact hV hV0
        · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          exact lt_of_lt_of_le (by positivity) hT
      have hpot_div : t.leafExpect p
          (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0 (cubeVariance q)) ≤
          (d : ℝ) * V / (τ * (T : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hτ hTpos)]
        calc
          t.leafExpect p (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0
                (cubeVariance q)) * (τ * (T : ℝ))
              = τ * ((T : ℝ) * t.leafExpect p
                  (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0
                    (cubeVariance q))) := by ring
          _ ≤ τ * (totalInfluence p / τ) := mul_le_mul_of_nonneg_left hpot hτ.le
          _ = totalInfluence p := by field_simp [hτ.ne']
          _ ≤ (d : ℝ) * V := htot
      have hηV : 0 < η * V := mul_pos hη_pos hV_pos
      calc
        t.leafExpect p bad1
            ≤ (η * V)⁻¹ * t.leafExpect p
                (fun q ↦ @ite ℝ (IsTauRegular τ q) (Classical.propDecidable _) 0
                  (cubeVariance q)) := hmono
        _ ≤ (η * V)⁻¹ * ((d : ℝ) * V / (τ * (T : ℝ))) :=
              mul_le_mul_of_nonneg_left hpot_div (inv_nonneg.mpr hηV.le)
        _ = (d : ℝ) / (τ * η * (T : ℝ)) := by
              field_simp [hη_pos.ne', hV_ne, hτ.ne', hTpos.ne']
        _ ≤ (16 * (9 : ℝ) ^ d)⁻¹ := by
              have hτT : 16 * (9 : ℝ) ^ d * (d : ℝ) ≤ τ * η * (T : ℝ) := by
                have := mul_le_mul_of_nonneg_left hT (mul_pos hτ hη_pos).le
                rwa [mul_div_cancel₀ _ (mul_pos hτ hη_pos).ne'] at this
              rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
              linarith
    have hbd2 : t.leafExpect p bad2 ≤ (4 * (9 : ℝ) ^ d)⁻¹ + (1 - 9 / (16 * (9 : ℝ) ^ d)) := by
      have hcheb : ∀ q, bad2 q ≤ 16 * η + 𝔼 y : ι → Bool,
          (if |q y| < Real.sqrt V / 2 then (1 : ℝ) else 0) := by
        intro q
        dsimp [bad2]
        split_ifs with hq
        · have hvar_q : cubeVariance q ≤ η * V := hq.2.2
          have hmean_lt : |𝔼 y : ι → Bool, q y| < Real.sqrt V / 4 := by
            have hnotdom : |𝔼 y : ι → Bool, q y| < Λ * Real.sqrt (cubeVariance q) :=
              not_le.mp hq.2.1
            have hsqrt_le : Real.sqrt (cubeVariance q) ≤ Real.sqrt (η * V) :=
              Real.sqrt_le_sqrt hvar_q
            have hΛ_bd : Λ * Real.sqrt (η * V) ≤ Real.sqrt V / 8 := by
              have hηV : η * V = (1 / (8 * Λ * (3 : ℝ) ^ d)) ^ 2 * V := by
                dsimp [η]
                have h9 : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 := by
                  rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
                rw [h9]; ring
              rw [hηV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
              have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
              have hΛne : Λ ≠ 0 := by positivity
              have hdiv : Λ * (1 / (8 * Λ * (3 : ℝ) ^ d) * Real.sqrt V) =
                  Real.sqrt V / (8 * (3 : ℝ) ^ d) := by field_simp [hΛne]
              rw [hdiv]
              exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by linarith)
            have hσpos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
            linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ Λ)]
          have hpt : ∀ y : ι → Bool,
              (1 : ℝ) ≤ (16 / V) * (q y - 𝔼 z : ι → Bool, q z) ^ 2 +
                (if |q y| < Real.sqrt V / 2 then (1 : ℝ) else 0) := by
            intro y
            by_cases hy : |q y| < Real.sqrt V / 2
            · simp only [hy, ↓reduceIte]
              have hnn : 0 ≤ (16 / V) * (q y - 𝔼 z : ι → Bool, q z) ^ 2 := by positivity
              linarith
            · simp only [hy, ↓reduceIte]
              have hyge : Real.sqrt V / 2 ≤ |q y| := not_lt.mp hy
              have hdev : Real.sqrt V / 4 ≤ |q y - 𝔼 z : ι → Bool, q z| := by
                linarith [abs_sub_abs_le_abs_sub (q y) (𝔼 z : ι → Bool, q z)]
              have hsq : V / 16 ≤ (q y - 𝔼 z : ι → Bool, q z) ^ 2 := by
                have h1 : (Real.sqrt V / 4) ^ 2 ≤ (q y - 𝔼 z : ι → Bool, q z) ^ 2 := by
                  rw [← sq_abs (q y - 𝔼 z : ι → Bool, q z)]
                  exact pow_le_pow_left₀ (by positivity) hdev 2
                have h2 : (Real.sqrt V / 4) ^ 2 = V / 16 := by
                  rw [div_pow, Real.sq_sqrt hV_pos.le]; norm_num
                linarith
              have h16 : 1 ≤ (16 / V) * (q y - 𝔼 z : ι → Bool, q z) ^ 2 := by
                calc
                  (1 : ℝ) = (16 / V) * (V / 16) := by field_simp [hV_ne]
                  _ ≤ (16 / V) * (q y - 𝔼 z : ι → Bool, q z) ^ 2 :=
                        mul_le_mul_of_nonneg_left hsq (by positivity)
              linarith
          have hexp_pt : (1 : ℝ) ≤ (16 / V) * cubeVariance q +
              𝔼 y : ι → Bool, (if |q y| < Real.sqrt V / 2 then (1 : ℝ) else 0) := by
            have h1 := Finset.expect_le_expect (s := Finset.univ) fun y _ ↦ hpt y
            rw [Fintype.expect_const, Finset.expect_add_distrib, ← mul_expect] at h1
            simpa only [cubeVariance_def] using h1
          have h16η : (16 / V) * cubeVariance q ≤ 16 * η := by
            calc
              (16 / V) * cubeVariance q ≤ (16 / V) * (η * V) :=
                mul_le_mul_of_nonneg_left hvar_q (by positivity)
              _ = 16 * η := by field_simp [hV_ne]
          linarith
        · have hnn_e : 0 ≤ 𝔼 y : ι → Bool, (if |q y| < Real.sqrt V / 2 then (1 : ℝ) else 0) :=
            Finset.expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          linarith [show 0 ≤ 16 * η by positivity]
      have hmono := t.leafExpect_mono p hcheb
      have hconst1 : (fun _ : (ι → Bool) → ℝ ↦ 16 * η) = fun _ ↦ (16 * η) * 1 :=
        funext fun _ ↦ (mul_one _).symm
      rw [t.leafExpect_add, hconst1, t.leafExpect_const_mul,
        t.leafExpect_expect_pointwise p (fun s : ℝ ↦ if |s| < Real.sqrt V / 2 then (1 : ℝ) else 0)]
        at hmono
      have hone : t.leafExpect p (fun _ ↦ (1 : ℝ)) ≤ 1 := by
        simpa [Fintype.expect_const] using (t.leafExpect_expect_pointwise p (fun _ ↦ (1 : ℝ))).le
      have h16η_le : 16 * η ≤ (4 * (9 : ℝ) ^ d)⁻¹ := by
        dsimp [η]
        have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
        calc
          16 * (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹ = (4 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹ := by
            rw [show (64 * Λ ^ 2 * (9 : ℝ) ^ d) = 16 * (4 * Λ ^ 2 * (9 : ℝ) ^ d) by ring,
              mul_inv, mul_comm (16 : ℝ)⁻¹, ← mul_assoc]; ring
          _ ≤ (4 * (9 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity)
                (by nlinarith [show (0 : ℝ) < (9 : ℝ) ^ d by positivity])
      have hanti : 𝔼 x : ι → Bool, (if |p x| < Real.sqrt V / 2 then (1 : ℝ) else 0) ≤
          1 - 9 / (16 * (9 : ℝ) ^ d) := by
        have hm_le : V ≤ 𝔼 x : ι → Bool, p x ^ 2 := cubeVariance_le_expect_sq p
        have hm_pos : 0 < 𝔼 x : ι → Bool, p x ^ 2 := lt_of_lt_of_le hV_pos hm_le
        have hbb := bonami_beckner_anticonc_lower
          (totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg) hm_pos
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hsqrt_le : Real.sqrt V / 2 ≤ (1 / 2 : ℝ) * Real.sqrt (𝔼 z : ι → Bool, p z ^ 2) := by
          linarith [Real.sqrt_le_sqrt hm_le]
        have hcompl : 𝔼 x : ι → Bool, (if |p x| < Real.sqrt V / 2 then (1 : ℝ) else 0) +
            (dens {x : ι → Bool | (1 / 2 : ℝ) * Real.sqrt (𝔼 z : ι → Bool, p z ^ 2) < |p x|} : ℝ) ≤
            1 := by
          rw [← Fintype.expect_boole, ← Finset.expect_add_distrib]
          calc
            𝔼 x : ι → Bool, ((if |p x| < Real.sqrt V / 2 then (1 : ℝ) else 0) +
                (if (1 / 2 : ℝ) * Real.sqrt (𝔼 z : ι → Bool, p z ^ 2) < |p x| then 1 else 0))
                ≤ 𝔼 _x : ι → Bool, (1 : ℝ) := Finset.expect_le_expect fun x _ ↦ by
                  split_ifs with hx1 hx2
                  · exfalso; linarith
                  · norm_num
                  · norm_num
                  · norm_num
            _ = 1 := Fintype.expect_const (1 : ℝ)
        have hnum : (1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (9 : ℝ) ^ d = 9 / (16 * (9 : ℝ) ^ d) := by ring
        rw [hnum] at hbb
        linarith
      calc
        t.leafExpect p bad2
            ≤ 16 * η * t.leafExpect p (fun _ ↦ (1 : ℝ)) +
                𝔼 x : ι → Bool, (if |p x| < Real.sqrt V / 2 then (1 : ℝ) else 0) := hmono
        _ ≤ 16 * η * 1 + (1 - 9 / (16 * (9 : ℝ) ^ d)) :=
              add_le_add (mul_le_mul_of_nonneg_left hone (by positivity)) hanti
        _ ≤ (4 * (9 : ℝ) ^ d)⁻¹ + (1 - 9 / (16 * (9 : ℝ) ^ d)) := by linarith
    have hcomb := (t.leafExpect_mono p hsplit_pt).trans (le_of_eq (t.leafExpect_add p bad1 bad2))
    have harith : (16 * (9 : ℝ) ^ d)⁻¹ + ((4 * (9 : ℝ) ^ d)⁻¹ + (1 - 9 / (16 * (9 : ℝ) ^ d))) =
        1 - (4 * (9 : ℝ) ^ d)⁻¹ := by
      have h9ne : (9 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [h9ne]; ring
    linarith [hcomb, hbd1, hbd2]

end StageTree

/-! ### Multi-Stage Composition and the Critical-Index Regularity Lemma -/

section RegularityLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Graft `dstwStageTree τ T q` onto every leaf `q` of `t` that is neither `τ`-regular nor
`Λ`-constant-dominated. -/
noncomputable def graftBadLeaves (τ Λ : ℝ) (T : ℕ) (p : (ι → Bool) → ℝ) :
    RestrictionTree ι → RestrictionTree ι
  | .leaf => @ite _ (IsTauRegular τ p ∨ IsConstDominated Λ p) (Classical.propDecidable _)
      .leaf (dstwStageTree τ T p)
  | .branch i l r => .branch i
      (graftBadLeaves τ Λ T (restrictCoord p i false) l)
      (graftBadLeaves τ Λ T (restrictCoord p i true) r)

private lemma graftBadLeaves_depth_le (τ Λ : ℝ) (T : ℕ) (p : (ι → Bool) → ℝ)
    (t : RestrictionTree ι) : (graftBadLeaves τ Λ T p t).depth ≤ t.depth + T := by
  classical
  induction t generalizing p with
  | leaf =>
    rw [graftBadLeaves, RestrictionTree.depth_leaf, zero_add]
    split_ifs
    · simp
    · exact dstwStageTree_depth_le τ T p
  | branch i l r ihl ihr =>
    rw [graftBadLeaves, RestrictionTree.depth_branch, RestrictionTree.depth_branch]
    have hl := ihl (restrictCoord p i false)
    have hr := ihr (restrictCoord p i true)
    omega

private lemma graftBadLeaves_notQueried {τ : ℝ} (hτ : 0 < τ) (Λ : ℝ) (T : ℕ)
    {p : (ι → Bool) → ℝ} {t : RestrictionTree ι} {i : ι}
    (ht : t.NotQueried i) (hi : influence i p = 0) :
    (graftBadLeaves τ Λ T p t).NotQueried i := by
  classical
  induction t generalizing p with
  | leaf =>
    rw [graftBadLeaves]
    split_ifs
    · simp [RestrictionTree.NotQueried]
    · exact dstwStageTree_notQueried hτ T hi
  | branch j l r ihl ihr =>
    rcases ht with ⟨hij, hnl, hnr⟩
    exact ⟨hij, ihl hnl (influence_eq_zero_restrictCoord hi j false),
      ihr hnr (influence_eq_zero_restrictCoord hi j true)⟩

private lemma graftBadLeaves_nonRedundant {τ : ℝ} (hτ : 0 < τ) (Λ : ℝ) (T : ℕ)
    (p : (ι → Bool) → ℝ) {t : RestrictionTree ι} (ht : t.IsNonRedundant) :
    (graftBadLeaves τ Λ T p t).IsNonRedundant := by
  classical
  induction t generalizing p with
  | leaf =>
    rw [graftBadLeaves]
    split_ifs
    · simp [RestrictionTree.IsNonRedundant]
    · exact dstwStageTree_nonRedundant hτ T p
  | branch i l r ihl ihr =>
    rcases ht with ⟨hnl, hnr, hrl, hrr⟩
    exact ⟨graftBadLeaves_notQueried hτ Λ T hnl (influence_restrictCoord_self p i false),
      graftBadLeaves_notQueried hτ Λ T hnr (influence_restrictCoord_self p i true),
      ihl _ hrl, ihr _ hrr⟩

private lemma dens_mono_of_subset {κ : Type*} [Fintype κ] {p q : κ → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (hpq : ∀ x, p x → q x) :
    (dens (@Finset.filter _ p dp Finset.univ) : ℝ) ≤
      (dens (@Finset.filter _ q dq Finset.univ) : ℝ) := by
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  split_ifs with h1 h2
  · rfl
  · exact absurd (hpq x h1) h2
  · norm_num
  · rfl

private lemma totalDegree_applyPartialAssign_le {κ : Type*} [Finite κ]
    (p : (κ → Bool) → ℝ) (ρ : κ → Option Bool) :
    totalDegree (fun y ↦ p (applyPartialAssign ρ y)) ≤ totalDegree p := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hfin : ∀ (s : Finset κ) (ρ₀ : κ → Option Bool), (∀ j ∉ s, ρ₀ j = none) →
      totalDegree (fun y ↦ p (applyPartialAssign ρ₀ y)) ≤ totalDegree p := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro ρ₀ hnone
      have hpeq : (fun y ↦ p (applyPartialAssign ρ₀ y)) = p := by
        ext y; congr 1; ext j; simp [applyPartialAssign, hnone j (Finset.notMem_empty j)]
      rw [hpeq]
    | @insert j s hj ih =>
      intro ρ₀ hnone
      let ρ' : κ → Option Bool := fun k ↦ if k = j then none else ρ₀ k
      have hρ' : ∀ k ∉ s, ρ' k = none := fun k hk ↦ by
        by_cases hkj : k = j
        · simp [ρ', hkj]
        · simp [ρ', hkj, hnone k (by simp [hk, hkj])]
      cases hjval : ρ₀ j with
      | none =>
        have hρeq : ρ₀ = ρ' := by ext k; by_cases hkj : k = j <;> simp [ρ', hkj, hjval]
        exact hρeq ▸ ih ρ' hρ'
      | some b =>
        have hreq : (fun y ↦ p (applyPartialAssign ρ₀ y)) =
            restrictCoord (fun y ↦ p (applyPartialAssign ρ' y)) j b := by
          ext y; rw [restrictCoord_def]; congr 1; ext k
          by_cases hkj : k = j
          · subst hkj; simp [applyPartialAssign, ρ', hjval]
          · simp [applyPartialAssign, ρ', hkj]
        rw [hreq]
        exact (totalDegree_restrictCoord_le _ j b).trans (ih ρ' hρ')
  exact hfin Finset.univ ρ (fun j hj ↦ absurd (Finset.mem_univ j) hj)

private lemma graftBadLeaves_badProb_le {d : ℕ} {τ Λ : ℝ} (hτ : 0 < τ) (hΛ : 1 ≤ Λ)
    {T : ℕ} (hT : 16 * (9 : ℝ) ^ d * (d : ℝ) / (τ * (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹) ≤ (T : ℝ))
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (t : RestrictionTree ι) :
    (graftBadLeaves τ Λ T p t).leafExpect p
        (fun q ↦ @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
          (Classical.propDecidable _) 1 0) ≤
      (1 - (4 * (9 : ℝ) ^ d)⁻¹) *
        t.leafExpect p
          (fun q ↦ @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
            (Classical.propDecidable _) 1 0) := by
  classical
  let ind : ((ι → Bool) → ℝ) → ℝ := fun q ↦
    @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q) (Classical.propDecidable _) 1 0
  induction t generalizing p with
  | leaf =>
    rw [graftBadLeaves, RestrictionTree.leafExpect]
    by_cases hgood : IsTauRegular τ p ∨ IsConstDominated Λ p
    · have hnot : ¬ (¬ IsTauRegular τ p ∧ ¬ IsConstDominated Λ p) := by
        rintro ⟨h1, h2⟩; exact hgood.elim h1 h2
      simp only [hgood, hnot, ↓reduceIte, RestrictionTree.leafExpect, mul_zero, le_rfl]
    · have hbad : ¬ IsTauRegular τ p ∧ ¬ IsConstDominated Λ p :=
        ⟨fun h1 ↦ hgood (Or.inl h1), fun h2 ↦ hgood (Or.inr h2)⟩
      simp only [hbad.1, hbad.2, or_self, not_false_eq_true, and_self, ↓reduceIte, mul_one]
      exact dstwStageTree_failure_prob_le hτ hΛ hT hp_deg
  | branch i l r ihl ihr =>
    rw [graftBadLeaves, RestrictionTree.leafExpect, RestrictionTree.leafExpect]
    have hl := ihl ((totalDegree_restrictCoord_le p i false).trans hp_deg)
    have hr := ihr ((totalDegree_restrictCoord_le p i true).trans hp_deg)
    let c : ℝ := 1 - (4 * (9 : ℝ) ^ d)⁻¹
    let a0 := (graftBadLeaves τ Λ T (restrictCoord p i false) l).leafExpect
      (restrictCoord p i false) ind
    let a1 := (graftBadLeaves τ Λ T (restrictCoord p i true) r).leafExpect
      (restrictCoord p i true) ind
    let b0 := l.leafExpect (restrictCoord p i false) ind
    let b1 := r.leafExpect (restrictCoord p i true) ind
    change (a0 + a1) / 2 ≤ c * ((b0 + b1) / 2)
    linarith [div_le_div_of_nonneg_right (add_le_add hl hr) (by norm_num : (0 : ℝ) ≤ 2)]

/-- Iterate `L` stages of `graftBadLeaves` starting from `.leaf`. -/
noncomputable def dstwRegularityTree (L T : ℕ) (τ Λ : ℝ) (p : (ι → Bool) → ℝ) :
    RestrictionTree ι :=
  match L with
  | 0 => .leaf
  | L' + 1 => graftBadLeaves τ Λ T p (dstwRegularityTree L' T τ Λ p)

/-- `(dstwRegularityTree L T τ Λ p).depth ≤ L * T`. -/
theorem dstwRegularityTree_depth_le (L T : ℕ) (τ Λ : ℝ) (p : (ι → Bool) → ℝ) :
    (dstwRegularityTree L T τ Λ p).depth ≤ L * T := by
  induction L with
  | zero => simp [dstwRegularityTree]
  | succ L ih =>
    rw [dstwRegularityTree]
    simpa [Nat.add_mul] using
      (graftBadLeaves_depth_le τ Λ T p (dstwRegularityTree L T τ Λ p)).trans
        (Nat.add_le_add_right ih T)

/-- For `τ > 0`, `dstwRegularityTree L T τ Λ p` is non-redundant. -/
theorem dstwRegularityTree_nonRedundant {τ : ℝ} (hτ : 0 < τ) (L T : ℕ) (Λ : ℝ)
    (p : (ι → Bool) → ℝ) : (dstwRegularityTree L T τ Λ p).IsNonRedundant := by
  induction L with
  | zero => simp [dstwRegularityTree]
  | succ L ih => rw [dstwRegularityTree]; exact graftBadLeaves_nonRedundant hτ Λ T p ih

/-- **Diakonikolas–Servedio–Tan–Wan Critical-Index Decision-Tree Regularity Lemma**:
for every `d : ℕ`, `τ > 0`, `Λ ≥ 1`, and `δ > 0`, there is an explicit depth bound `D`
independent of `|ι|` such that every degree-`≤ d` polynomial `p : (ι → Bool) → ℝ` admits a
non-redundant restriction tree `t` of depth at most `D` whose leaves are with probability at least
`1 - δ` either `τ`-regular or `Λ`-constant-dominated. -/
theorem dstw_critical_index_regularity (d : ℕ) {τ Λ δ : ℝ} (hτ : 0 < τ) (hΛ : 1 ≤ Λ)
    (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ),
      totalDegree p ≤ d →
        ∃ t : RestrictionTree ι, t.depth ≤ D ∧ t.IsNonRedundant ∧
          1 - δ ≤ (dens (@Finset.filter _ (fun x : ι → Bool ↦
            let q := fun y ↦ p (applyPartialAssign (t.routedAssign x) y)
            IsTauRegular τ q ∨ IsConstDominated Λ q) (Classical.decPred _) Finset.univ) : ℝ) := by
  classical
  let η : ℝ := (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹
  let T : ℕ := Nat.ceil (16 * (9 : ℝ) ^ d * (d : ℝ) / (τ * η))
  let L : ℕ := Nat.ceil (4 * (9 : ℝ) ^ d * Real.log (1 / δ))
  refine ⟨L * T, fun {ι} _ _ p hp_deg ↦ ?_⟩
  let t := dstwRegularityTree L T τ Λ p
  have ht_depth : t.depth ≤ L * T := dstwRegularityTree_depth_le L T τ Λ p
  have ht_nr : t.IsNonRedundant := dstwRegularityTree_nonRedundant hτ L T Λ p
  have hT_le : 16 * (9 : ℝ) ^ d * (d : ℝ) / (τ * (64 * Λ ^ 2 * (9 : ℝ) ^ d)⁻¹) ≤ (T : ℝ) :=
    Nat.le_ceil _
  have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h1sub : 0 ≤ 1 - (4 * (9 : ℝ) ^ d)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ 4 * (9 : ℝ) ^ d by linarith)]
  have hbad_pow : ∀ k : ℕ, (dstwRegularityTree k T τ Λ p).leafExpect p
      (fun q ↦ @ite ℝ (¬ IsTauRegular τ q ∧ ¬ IsConstDominated Λ q)
        (Classical.propDecidable _) 1 0) ≤ (1 - (4 * (9 : ℝ) ^ d)⁻¹) ^ k := by
    intro k
    induction k with
    | zero => rw [dstwRegularityTree, RestrictionTree.leafExpect, pow_zero]; split_ifs <;> norm_num
    | succ k ih =>
      rw [dstwRegularityTree, pow_succ']
      exact (graftBadLeaves_badProb_le hτ hΛ hT_le hp_deg _).trans
        (mul_le_mul_of_nonneg_left ih h1sub)
  have hbad_exp : (1 - (4 * (9 : ℝ) ^ d)⁻¹) ^ L ≤ δ := by
    have hstep : 1 - (4 * (9 : ℝ) ^ d)⁻¹ ≤ Real.exp (-(4 * (9 : ℝ) ^ d)⁻¹) := by
      linarith [Real.add_one_le_exp (-(4 * (9 : ℝ) ^ d)⁻¹)]
    have hpow := pow_le_pow_left₀ h1sub hstep L
    rw [← Real.exp_nat_mul] at hpow
    have hL : 4 * (9 : ℝ) ^ d * (-Real.log δ) ≤ (L : ℝ) := by
      have h1 : 4 * (9 : ℝ) ^ d * Real.log (1 / δ) ≤ (L : ℝ) := Nat.le_ceil _
      rwa [one_div, Real.log_inv] at h1
    have hexp_arg : (L : ℝ) * -(4 * (9 : ℝ) ^ d)⁻¹ ≤ Real.log δ := by
      have hpos9 : (0 : ℝ) < 4 * (9 : ℝ) ^ d := by positivity
      calc
        (L : ℝ) * -(4 * (9 : ℝ) ^ d)⁻¹ = -((L : ℝ) / (4 * (9 : ℝ) ^ d)) := by ring
        _ ≤ -(-Real.log δ) := by rw [neg_le_neg_iff, le_div_iff₀ hpos9]; linarith
        _ = Real.log δ := neg_neg _
    exact hpow.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hδ))
  have h1 := (hbad_pow L).trans hbad_exp
  rw [t.leafExpect_eq_expect ht_nr] at h1
  have hgood : (1 : ℝ) ≤ (dens (@Finset.filter _ (fun x : ι → Bool ↦
      let q := fun y ↦ p (applyPartialAssign (t.routedAssign x) y)
      IsTauRegular τ q ∨ IsConstDominated Λ q) (Classical.decPred _) Finset.univ) : ℝ) +
      𝔼 x : ι → Bool, @ite ℝ (¬ IsTauRegular τ (fun y ↦ p (applyPartialAssign (t.routedAssign x) y))
        ∧ ¬ IsConstDominated Λ (fun y ↦ p (applyPartialAssign (t.routedAssign x) y)))
        (Classical.propDecidable _) 1 0 := by
    rw [← Fintype.expect_boole, ← Finset.expect_add_distrib,
      ← Fintype.expect_const (1 : ℝ) (ι := ι → Bool)]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    split_ifs with h1 h2 h3
    · norm_num
    · norm_num
    · norm_num
    · exact absurd ⟨fun a ↦ h1 (Or.inl a), fun b ↦ h1 (Or.inr b)⟩ h3
  exact ⟨t, ht_depth, ht_nr, by linarith⟩

/-- **Exponential Constant-Domination & Sign-Almost-Constancy Corollary**:
choosing `Λ = max 1 (max (√(2 e ln(2 / ε))^d) (exp m))`, with probability at least `1 - δ` each
leaf polynomial `q` is either `τ`-regular or satisfies both `Var(q) ≤ exp(-2 m) * (𝔼[q])^2` and
`Pr_y[sign(q(y)) ≠ sign(𝔼[q])] ≤ ε`. -/
theorem dstw_critical_index_regularity_sign_almost_const (d : ℕ) {τ δ ε m : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ),
      totalDegree p ≤ d →
        ∃ t : RestrictionTree ι, t.depth ≤ D ∧ t.IsNonRedundant ∧
          1 - δ ≤ (dens (@Finset.filter _ (fun x : ι → Bool ↦
            let q := fun y ↦ p (applyPartialAssign (t.routedAssign x) y)
            IsTauRegular τ q ∨
              (cubeVariance q ≤ Real.exp (-(2 * m)) * (𝔼 y : ι → Bool, q y) ^ 2 ∧
                (dens (@Finset.filter _ (fun y : ι → Bool ↦
                  Real.sign (q y) ≠ Real.sign (𝔼 z : ι → Bool, q z))
                  (Classical.decPred _) Finset.univ) : ℝ) ≤ ε))
            (Classical.decPred _) Finset.univ) : ℝ) := by
  classical
  let Λ : ℝ := max 1 (max (Real.sqrt (2 * Real.exp 1 * Real.log (2 / ε)) ^ d) (Real.exp m))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  obtain ⟨D, hD⟩ := dstw_critical_index_regularity d hτ hΛ hδ
  refine ⟨D, fun {ι} _ _ p hp_deg ↦ ?_⟩
  obtain ⟨t, ht_depth, ht_nr, hprob⟩ := hD p hp_deg
  refine ⟨t, ht_depth, ht_nr, hprob.trans (dens_mono_of_subset fun x hx ↦ ?_)⟩
  let q : (ι → Bool) → ℝ := fun y ↦ p (applyPartialAssign (t.routedAssign x) y)
  rcases hx with hreg | hdom
  · exact Or.inl hreg
  · refine Or.inr ⟨?_, ?_⟩
    · have hexpm : Real.exp m ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hdom_m : Real.exp m * Real.sqrt (cubeVariance q) ≤ |𝔼 y : ι → Bool, q y| :=
        (mul_le_mul_of_nonneg_right hexpm (Real.sqrt_nonneg _)).trans hdom
      have hsq := pow_le_pow_left₀ (by positivity) hdom_m 2
      rw [mul_pow, Real.sq_sqrt (cubeVariance_nonneg _), sq_abs, ← Real.exp_nat_mul] at hsq
      calc
        cubeVariance q ≤ (𝔼 y : ι → Bool, q y) ^ 2 / Real.exp ((2 : ℕ) * m) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
        _ = Real.exp (-(2 * m)) * (𝔼 y : ι → Bool, q y) ^ 2 := by
            rw [show ((2 : ℕ) : ℝ) * m = 2 * m by norm_num, Real.exp_neg, div_eq_inv_mul, mul_comm]
    · by_cases hVq : cubeVariance q = 0
      · have hqconst : ∀ y : ι → Bool, q y = 𝔼 z : ι → Bool, q z := by
          have h0 : 𝔼 y : ι → Bool, (q y - 𝔼 z : ι → Bool, q z) ^ 2 = 0 := by
            rwa [← cubeVariance_def]
          rw [Fintype.expect_eq_sum_div_card] at h0
          have hcard : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
            ((div_eq_zero_iff.mp h0).resolve_right hcard.ne')
          intro y; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall y (Finset.mem_univ y)))
        have hemp : @Finset.filter _ (fun y : ι → Bool ↦
            Real.sign (q y) ≠ Real.sign (𝔼 z : ι → Bool, q z))
            (Classical.decPred _) Finset.univ = ∅ := by
          ext y; simp [hqconst y]
        rw [hemp]; simp [hε.le]
      · have hVq_pos : 0 < cubeVariance q := lt_of_le_of_ne (cubeVariance_nonneg q) (Ne.symm hVq)
        have hq_deg : totalDegree q ≤ d := (totalDegree_applyPartialAssign_le p _).trans hp_deg
        have hd_ge : 1 ≤ d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          have hV0 : cubeVariance q = 0 := by
            rw [cubeVariance_eq_sum_fourierCoeff_sq]
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            have hgt0 : 0 < S.card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hS).2)
            rw [totalDegree_le_iff_fourierCoeff_eq_zero.mp hq_deg S (hd_eq ▸ hgt0),
              zero_pow two_ne_zero]
          exact hVq hV0
        have hmean_ne : 𝔼 z : ι → Bool, q z ≠ 0 := by
          intro hm0
          have hle : Λ * Real.sqrt (cubeVariance q) ≤ 0 := by
            simpa [IsConstDominated, q, hm0] using hdom
          linarith [mul_pos (lt_of_lt_of_le zero_lt_one hΛ) (Real.sqrt_pos.mpr hVq_pos)]
        let tval : ℝ := Real.sqrt (2 * Real.exp 1 * Real.log (2 / ε)) ^ d
        have hsub_set : ∀ y : ι → Bool,
            Real.sign (q y) ≠ Real.sign (𝔼 z : ι → Bool, q z) →
              tval * Real.sqrt (cubeVariance q) ≤ |q y - 𝔼 z : ι → Bool, q z| := by
          intro y hy
          have hdist : |𝔼 z : ι → Bool, q z| ≤ |q y - 𝔼 z : ι → Bool, q z| := by
            rcases lt_trichotomy (𝔼 z : ι → Bool, q z) 0 with hneg | h0 | hpos
            · have hqy : 0 ≤ q y := by
                by_contra hlt
                exact hy ((Real.sign_of_neg (not_le.mp hlt)).trans (Real.sign_of_neg hneg).symm)
              rw [abs_of_neg hneg, abs_of_nonneg (by linarith)]; linarith
            · exact absurd h0 hmean_ne
            · have hqy : q y ≤ 0 := by
                by_contra hlt
                exact hy ((Real.sign_of_pos (not_le.mp hlt)).trans (Real.sign_of_pos hpos).symm)
              rw [abs_of_pos hpos, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have hΛt : tval ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
          exact le_trans (mul_le_mul_of_nonneg_right hΛt (Real.sqrt_nonneg _)) (hdom.trans hdist)
        have hdens_le := dens_mono_of_subset
          (dp := Classical.decPred _) (dq := inferInstance) hsub_set
        by_cases hε_small : ε ≤ 2 / Real.exp 1
        · have h2e : Real.exp 1 ≤ 2 / ε :=
            (le_div_iff₀ hε).mpr (by have := (le_div_iff₀ (Real.exp_pos 1)).mp hε_small; linarith)
          have hlog_ge : 1 ≤ Real.log (2 / ε) := by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2e
          have ht_ge : Real.sqrt (2 * Real.exp 1) ^ d ≤ tval := by
            have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * Real.exp 1)
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by simpa using hmul)) d
          have htail := bonami_beckner_tail_bound
            (totalDegree_le_iff_fourierCoeff_eq_zero.mp hq_deg) hVq_pos ht_ge
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          have hrpow : tval ^ (2 / (d : ℝ)) = 2 * Real.exp 1 * Real.log (2 / ε) := by
            dsimp only [tval]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
              mul_div_cancel₀ _ hd_pos.ne', Real.rpow_two, Real.sq_sqrt (by positivity)]
          have hexp_le : Real.exp (-((d : ℝ) / (2 * Real.exp 1) * tval ^ (2 / (d : ℝ)))) ≤ ε := by
            rw [hrpow]
            have harg : (d : ℝ) / (2 * Real.exp 1) * (2 * Real.exp 1 * Real.log (2 / ε)) =
                (d : ℝ) * Real.log (2 / ε) := by field_simp [Real.exp_ne_zero]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
            have hle1 : Real.log (2 / ε) ≤ (d : ℝ) * Real.log (2 / ε) := by
              simpa using mul_le_mul_of_nonneg_right hd1 (by linarith : 0 ≤ Real.log (2 / ε))
            have hexp1 : Real.exp (-((d : ℝ) * Real.log (2 / ε))) ≤ Real.exp (-Real.log (2 / ε)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hexp2 : Real.exp (-Real.log (2 / ε)) = ε / 2 := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            rw [harg]; linarith
          exact hdens_le.trans (htail.trans hexp_le)
        · have hε_big : 2 / Real.exp 1 < ε := not_le.mp hε_small
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have hlog4 : 1 < Real.log ((2 : ℝ) ^ 2) := by
              rw [← Real.log_exp 1]
              exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
            rw [Real.log_pow] at hlog4; norm_num at hlog4; linarith
          have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / ε) :=
            hlog2.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith)))
          have ht2_ge : Real.exp 1 ≤ tval ^ 2 := by
            have hbase : Real.exp 1 ≤ 2 * Real.exp 1 * Real.log (2 / ε) := by
              linarith [mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * Real.exp 1)]
            have hpow : Real.exp 1 ≤ (2 * Real.exp 1 * Real.log (2 / ε)) ^ d :=
              (le_self_pow₀ (Real.one_le_exp (by norm_num)) (Nat.pos_iff_ne_zero.mp hd_ge)).trans
                (pow_le_pow_left₀ (Real.exp_pos 1).le hbase d)
            calc
              Real.exp 1 ≤ (2 * Real.exp 1 * Real.log (2 / ε)) ^ d := hpow
              _ = (Real.sqrt (2 * Real.exp 1 * Real.log (2 / ε)) ^ 2) ^ d := by
                  rw [Real.sq_sqrt (by positivity)]
              _ = tval ^ 2 := by dsimp [tval]; rw [← pow_mul, mul_comm 2 d, pow_mul]
          have ht_pos : 0 < tval := by
            by_contra hle
            have ht0 : tval = 0 := le_antisymm (not_lt.mp hle) (pow_nonneg (Real.sqrt_nonneg _) d)
            have : 0 < tval ^ 2 := lt_of_lt_of_le (Real.exp_pos 1) ht2_ge
            simp [ht0] at this
          have hsub_sq := dens_mono_of_subset
            (dp := inferInstance) (dq := inferInstance) fun y (hy :
              tval * Real.sqrt (cubeVariance q) ≤ |q y - 𝔼 z : ι → Bool, q z|) ↦ by
            have hsq := pow_le_pow_left₀ (by positivity) hy 2
            rwa [mul_pow, Real.sq_sqrt hVq_pos.le, sq_abs] at hsq
          have hmark := Fintype.mul_dens_filter_le_expect
            (f := fun y : ι → Bool ↦ (q y - 𝔼 z : ι → Bool, q z) ^ 2)
            (fun _ ↦ sq_nonneg _) (tval ^ 2 * cubeVariance q)
          rw [← cubeVariance_def] at hmark
          have hdiv_le : (dens {y : ι → Bool |
              tval ^ 2 * cubeVariance q ≤ (q y - 𝔼 z : ι → Bool, q z) ^ 2} : ℝ) ≤ 1 / tval ^ 2 := by
            rw [le_div_iff₀ (pow_pos ht_pos 2)]
            have h1 := mul_le_mul_of_nonneg_right hmark (inv_nonneg.mpr hVq_pos.le)
            calc
              _ = (tval ^ 2 * cubeVariance q * (dens {y : ι → Bool |
                    tval ^ 2 * cubeVariance q ≤ (q y - 𝔼 z : ι → Bool, q z) ^ 2} : ℝ)) *
                    (cubeVariance q)⁻¹ := by field_simp [hVq_pos.ne']
              _ ≤ cubeVariance q * (cubeVariance q)⁻¹ := h1
              _ = 1 := mul_inv_cancel₀ hVq_pos.ne'
          have hinv_le : 1 / tval ^ 2 ≤ ε := by
            have h1 := one_div_le_one_div_of_le (Real.exp_pos 1) ht2_ge
            have h2 : 1 / Real.exp 1 ≤ 2 / Real.exp 1 :=
              div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos 1).le
            linarith
          exact hdens_le.trans (hsub_sq.trans (hdiv_le.trans hinv_le))

end RegularityLemma

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Active nontrivial witness for `dstw_critical_index_regularity`: on `Fin 2 → Bool`,
`p x = signVal (x 0) + signVal (x 1)` satisfies `totalDegree p ≤ 1`, providing a concrete
depth-bounded non-redundant regularity tree witness for any `τ, δ > 0`, `Λ ≥ 1`. -/
private theorem exists_dstw_critical_index_regularity_witness :
    let p : (Fin 2 → Bool) → ℝ := fun x ↦ signVal (x 0) + signVal (x 1)
    totalDegree p ≤ 1 ∧
      ∀ {τ Λ δ : ℝ}, 0 < τ → 1 ≤ Λ → 0 < δ →
        ∃ (D : ℕ) (t : RestrictionTree (Fin 2)), t.depth ≤ D ∧ t.IsNonRedundant ∧
          1 - δ ≤ (dens (@Finset.filter _ (fun x : Fin 2 → Bool ↦
            let q := fun y ↦ p (applyPartialAssign (t.routedAssign x) y)
            IsTauRegular τ q ∨ IsConstDominated Λ q) (Classical.decPred _) Finset.univ) : ℝ) := by
  intro p
  have hp_deg : totalDegree p ≤ 1 := by
    rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    have hsum : p = fun x ↦ (1 : ℝ) * chi ℝ {0} x + (1 : ℝ) * chi ℝ {1} x := by
      funext x; simp [p, chi_singleton]
    have hS0 : S ≠ {0} := by intro h; rw [h, card_singleton] at hS; omega
    have hS1 : S ≠ {1} := by intro h; rw [h, card_singleton] at hS; omega
    rw [hsum, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_chi, fourierCoeff_chi]
    simp [hS0.symm, hS1.symm]
  refine ⟨hp_deg, fun hτ hΛ hδ ↦ ?_⟩
  obtain ⟨D, hD⟩ := dstw_critical_index_regularity 1 hτ hΛ hδ
  exact ⟨D, hD p hp_deg⟩

end Witnesses

end PaperLib.BooleanFunction
