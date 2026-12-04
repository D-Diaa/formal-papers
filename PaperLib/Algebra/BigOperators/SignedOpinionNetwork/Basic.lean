/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Opinion Networks and Bounded-Confidence Opinion Dynamics

This module develops the foundational structures, operators, and single-step bounds for
signed opinion networks and discrete-time bounded-confidence opinion dynamics on a vertex type `V`,
proved unconditionally under standard Lean axioms:

1. **Signed opinion networks and signed adjacency entries**:
   `PaperLib.OpinionDynamics.SignedOpinionNetwork V` pairs two disjoint simple graphs `attractive`
   and `repulsive` on `V`. Its signed adjacency entry
   `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry` takes values `A_{ij} ∈ {-1, 0, 1}`,
   equal to `1` on the diagonal `i = j` and on attractive edges, `-1` on repulsive edges, and `0`
   otherwise. Canonical constructors `PaperLib.OpinionDynamics.SignedOpinionNetwork.ofGraphs`,
   `PaperLib.OpinionDynamics.SignedOpinionNetwork.completeRepulsive`, and
   `PaperLib.OpinionDynamics.SignedOpinionNetwork.ofSimpleGraph` realize graph-difference,
   complete purely repulsive, and purely attractive networks.
2. **Hegselmann--Krause bounded-confidence updates**:
   `PaperLib.OpinionDynamics.hkStep` and `PaperLib.OpinionDynamics.hkStepAlt` formalize the
   direct-average and incremental Hegselmann--Krause bounded-confidence update rules for a
   row-weighted interaction matrix `A : V → V → ℝ` and confidence radius `c : ℝ`, together with
   their algebraic equivalence whenever the active weight denominator is nonzero.
3. **Distance-scaled repulsive influence and update trajectories**:
   `PaperLib.OpinionDynamics.scaledForce` formalizes the distance-scaled signed influence `M_{ij}`
   with tie-breaking on a linear order `V`, bounded by `|M_{ij}| ≤ c` whenever `|x j - x i| ≤ c`.
   `PaperLib.OpinionDynamics.repulsiveDenom`, `PaperLib.OpinionDynamics.naiveRepulsiveStep`,
   `PaperLib.OpinionDynamics.naiveRepulsiveTrajectory`, `PaperLib.OpinionDynamics.repulsiveStep`,
   and `PaperLib.OpinionDynamics.repulsiveTrajectory` define the active weight denominator, naive
   and distance-scaled single-step updates, and discrete-time trajectories, establishing the
   reduction to `PaperLib.OpinionDynamics.hkStepAlt` in the absence of repulsive edges
   (`G.repulsive = ⊥`) and the single-step displacement bound `|repulsiveStep G c x i - x i| ≤ c`.

## Main definitions

- `PaperLib.OpinionDynamics.SignedOpinionNetwork`: signed opinion network with disjoint attractive
  and repulsive `SimpleGraph V` layers, with canonical constructors
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.ofGraphs`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.completeRepulsive`, and
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.ofSimpleGraph`.
- `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry`: signed adjacency entry
  `A_{ij} ∈ {-1, 0, 1}`.
- `PaperLib.OpinionDynamics.hkStep`, `PaperLib.OpinionDynamics.hkStepAlt`: direct-average and
  incremental Hegselmann--Krause bounded-confidence update rules.
- `PaperLib.OpinionDynamics.scaledForce`: distance-scaled signed repulsive influence `M_{ij}`.
- `PaperLib.OpinionDynamics.repulsiveDenom`, `PaperLib.OpinionDynamics.naiveRepulsiveStep`,
  `PaperLib.OpinionDynamics.naiveRepulsiveTrajectory`, `PaperLib.OpinionDynamics.repulsiveStep`,
  `PaperLib.OpinionDynamics.repulsiveTrajectory`: active weight denominator, single-step signed
  bounded-confidence updates, and discrete-time trajectories.

## Main results

- `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_symm`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_cases`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_eq_one_iff`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_eq_neg_one_iff`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_eq_zero_iff`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_nonneg_iff`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.adjEntry_lt_zero_iff`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.abs_adjEntry`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.abs_adjEntry_le_one`,
  `PaperLib.OpinionDynamics.SignedOpinionNetwork.ofGraphs_adjEntry_eq_sub`: sign, symmetry,
  absolute-value, and constructor characterizations of signed adjacency entries.
- `PaperLib.OpinionDynamics.hkStep_eq_hkStepAlt`,
  `PaperLib.OpinionDynamics.hkStep_eq_hkStepAlt_of_pos`: algebraic equivalence of the
  direct-average and incremental Hegselmann--Krause updates.
- `PaperLib.OpinionDynamics.abs_scaledForce_le`: uniform confidence bound
  `|scaledForce G c x i j| ≤ c` whenever `|x j - x i| ≤ c`.
- `PaperLib.OpinionDynamics.one_le_repulsiveDenom`, `PaperLib.OpinionDynamics.repulsiveDenom_pos`,
  `PaperLib.OpinionDynamics.repulsiveTrajectory_eq_const_of_fixed`,
  `PaperLib.OpinionDynamics.repulsiveStep_eq_self_of_forall`,
  `PaperLib.OpinionDynamics.repulsiveStep_eq_hkStepAlt_of_repulsive_eq_bot`,
  `PaperLib.OpinionDynamics.abs_repulsiveStep_sub_le`: denominator positivity, fixed-point
  invariance, Hegselmann--Krause reduction, and single-step displacement bound.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th edition, Graduate Texts in Mathematics
  173, Springer, Ch. 1, doi:10.1007/978-3-662-70107-2.
* R. Hegselmann and U. Krause, *Opinion dynamics and bounded confidence: models, analysis and
  simulation*, Journal of Artificial Societies and Social Simulation 5(3) (2002), art. 2,
  Section 2.
* F. Harary, *On the notion of balance of a signed graph*, Michigan Mathematical Journal 2(2)
  (1953), 143--146.
* A. V. Proskurnikov and R. Tempo, *A tutorial on modeling and analysis of dynamic social
  networks. Part I*, Annual Reviews in Control 43 (2017), 65--79.

## Tags

signed graph, opinion dynamics, Hegselmann-Krause, bounded confidence, repulsive influence
-/

public section

namespace PaperLib.OpinionDynamics

/-! ### Signed opinion networks and signed adjacency entries -/

/-- A signed opinion network on vertex type `V`, consisting of disjoint simple graphs of attractive
and repulsive social links between agents. -/
@[ext]
structure SignedOpinionNetwork (V : Type*) where
  /-- The simple graph of attractive edges. -/
  attractive : SimpleGraph V
  /-- The simple graph of repulsive edges. -/
  repulsive : SimpleGraph V
  /-- Attractive and repulsive edge sets are disjoint. -/
  disjoint : Disjoint attractive repulsive

namespace SignedOpinionNetwork

instance instInhabited (V : Type*) : Inhabited (SignedOpinionNetwork V) :=
  ⟨⟨⊥, ⊥, disjoint_bot_left⟩⟩

section Basic

variable {V : Type*}

/-- An attractive edge cannot simultaneously be a repulsive edge. -/
theorem not_repulsive_adj_of_attractive_adj (G : SignedOpinionNetwork V) {i j : V}
    (h : G.attractive.Adj i j) : ¬G.repulsive.Adj i j :=
  SimpleGraph.disjoint_left.mp G.disjoint i j h

/-- A repulsive edge cannot simultaneously be an attractive edge. -/
theorem not_attractive_adj_of_repulsive_adj (G : SignedOpinionNetwork V) {i j : V}
    (h : G.repulsive.Adj i j) : ¬G.attractive.Adj i j :=
  fun ha ↦ G.not_repulsive_adj_of_attractive_adj ha h

/-- Signed adjacency entry $A_{ij} \in \{-1, 0, 1\}$ of a signed opinion network `G`, taking value
`1` on the diagonal `i = j` and on attractive edges, `-1` on repulsive edges, and `0` otherwise. -/
noncomputable def adjEntry (G : SignedOpinionNetwork V) (i j : V) : ℤ :=
  @ite _ (i = j ∨ G.attractive.Adj i j) (Classical.propDecidable _) 1
    (@ite _ (G.repulsive.Adj i j) (Classical.propDecidable _) (-1) 0)

/-- Definitional expansion of `SignedOpinionNetwork.adjEntry`. -/
theorem adjEntry_def (G : SignedOpinionNetwork V) (i j : V) :
    G.adjEntry i j =
      @ite _ (i = j ∨ G.attractive.Adj i j) (Classical.propDecidable _) 1
        (@ite _ (G.repulsive.Adj i j) (Classical.propDecidable _) (-1) 0) := by
  unfold adjEntry
  rfl

@[simp, grind =]
theorem adjEntry_self (G : SignedOpinionNetwork V) (i : V) : G.adjEntry i i = 1 := by
  simp [adjEntry_def]

/-- If `i` and `j` are linked by an attractive edge, their signed adjacency entry is `1`. -/
theorem adjEntry_of_attractive_adj {G : SignedOpinionNetwork V} {i j : V}
    (h : G.attractive.Adj i j) : G.adjEntry i j = 1 := by
  simp [adjEntry_def, h]

/-- If `i` and `j` are linked by a repulsive edge, their signed adjacency entry is `-1`. -/
theorem adjEntry_of_repulsive_adj {G : SignedOpinionNetwork V} {i j : V}
    (h : G.repulsive.Adj i j) : G.adjEntry i j = -1 := by
  have hne : i ≠ j := G.repulsive.ne_of_adj h
  have hna : ¬G.attractive.Adj i j := G.not_attractive_adj_of_repulsive_adj h
  simp [adjEntry_def, hne, hna, h]

/-- Signed adjacency entries are symmetric: $A_{ij} = A_{ji}$. -/
theorem adjEntry_symm (G : SignedOpinionNetwork V) (i j : V) :
    G.adjEntry i j = G.adjEntry j i := by
  rw [adjEntry_def, adjEntry_def]
  have h1 : (i = j ∨ G.attractive.Adj i j) ↔ (j = i ∨ G.attractive.Adj j i) :=
    or_congr eq_comm (G.attractive.adj_comm i j)
  have h2 : G.repulsive.Adj i j ↔ G.repulsive.Adj j i := G.repulsive.adj_comm i j
  by_cases ha : i = j ∨ G.attractive.Adj i j
  · have ha' : j = i ∨ G.attractive.Adj j i := h1.mp ha
    simp [ha, ha']
  · have ha' : ¬(j = i ∨ G.attractive.Adj j i) := mt h1.mpr ha
    by_cases hr : G.repulsive.Adj i j
    · have hr' : G.repulsive.Adj j i := h2.mp hr
      simp [ha, ha', hr, hr']
    · have hr' : ¬G.repulsive.Adj j i := mt h2.mpr hr
      simp [ha, ha', hr, hr']

/-- Every signed adjacency entry takes one of the three values `1`, `-1`, or `0`. -/
theorem adjEntry_cases (G : SignedOpinionNetwork V) (i j : V) :
    G.adjEntry i j = 1 ∨ G.adjEntry i j = -1 ∨ G.adjEntry i j = 0 := by
  rw [adjEntry_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

@[simp, grind =]
theorem adjEntry_eq_one_iff {G : SignedOpinionNetwork V} {i j : V} :
    G.adjEntry i j = 1 ↔ i = j ∨ G.attractive.Adj i j := by
  rw [adjEntry_def]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

@[simp, grind =]
theorem adjEntry_eq_neg_one_iff {G : SignedOpinionNetwork V} {i j : V} :
    G.adjEntry i j = -1 ↔ G.repulsive.Adj i j := by
  rw [adjEntry_def]
  split_ifs with h1 h2
  · refine iff_of_false (by decide) ?_
    rcases h1 with rfl | ha
    · exact G.repulsive.loopless.irrefl _
    · exact G.not_repulsive_adj_of_attractive_adj ha
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

/-- A signed adjacency entry vanishes if and only if the vertices are distinct and share neither an
attractive nor a repulsive edge. -/
@[grind =]
theorem adjEntry_eq_zero_iff {G : SignedOpinionNetwork V} {i j : V} :
    G.adjEntry i j = 0 ↔ i ≠ j ∧ ¬G.attractive.Adj i j ∧ ¬G.repulsive.Adj i j := by
  rw [adjEntry_def]
  split_ifs with h1 h2
  · refine iff_of_false (by decide) ?_
    rintro ⟨hne, hna, _⟩
    exact h1.elim hne hna
  · exact iff_of_false (by decide) fun ⟨_, _, hnr⟩ ↦ hnr h2
  · push Not at h1
    exact iff_of_true rfl ⟨h1.1, h1.2, h2⟩

/-- A signed adjacency entry is nonnegative if and only if the pair is not a repulsive edge. -/
theorem adjEntry_nonneg_iff {G : SignedOpinionNetwork V} {i j : V} :
    0 ≤ G.adjEntry i j ↔ ¬G.repulsive.Adj i j := by
  rcases G.adjEntry_cases i j with h | h | h
  · refine ⟨fun _ hr ↦ ?_, fun _ ↦ by omega⟩
    have := G.adjEntry_eq_neg_one_iff.mpr hr
    omega
  · have hr := G.adjEntry_eq_neg_one_iff.mp h
    exact ⟨by omega, fun hnr ↦ (hnr hr).elim⟩
  · have ⟨_, _, hnr⟩ := G.adjEntry_eq_zero_iff.mp h
    exact ⟨fun _ ↦ hnr, fun _ ↦ by omega⟩

/-- A signed adjacency entry is negative if and only if the pair is a repulsive edge. -/
theorem adjEntry_lt_zero_iff {G : SignedOpinionNetwork V} {i j : V} :
    G.adjEntry i j < 0 ↔ G.repulsive.Adj i j := by
  rw [← not_le, adjEntry_nonneg_iff, not_not]

/-- The absolute value of `G.adjEntry i j` is the indicator of `i = j` or an edge of either sign. -/
theorem abs_adjEntry (G : SignedOpinionNetwork V) (i j : V) :
    |G.adjEntry i j| =
      @ite _ (i = j ∨ G.attractive.Adj i j ∨ G.repulsive.Adj i j)
        (Classical.propDecidable _) 1 0 := by
  rw [adjEntry_def]
  split_ifs with h1 h2 h3 h4 <;>
    first
    | rfl
    | (exfalso; tauto)

/-- Every signed adjacency entry has absolute value at most `1`. -/
theorem abs_adjEntry_le_one (G : SignedOpinionNetwork V) (i j : V) :
    |G.adjEntry i j| ≤ 1 := by
  rw [abs_adjEntry]
  split_ifs <;> decide

/-- Canonical signed opinion network built from two simple graphs `G₁` and `G₂` by subtracting
their adjacency matrices: edges strictly in `G₁` are attractive, edges strictly in `G₂` are
repulsive, and shared edges cancel. -/
@[expose]
def ofGraphs (G₁ G₂ : SimpleGraph V) : SignedOpinionNetwork V where
  attractive := G₁ \ G₂
  repulsive := G₂ \ G₁
  disjoint := disjoint_sdiff_self_right.mono_left sdiff_le

@[simp, grind =]
theorem ofGraphs_attractive (G₁ G₂ : SimpleGraph V) :
    (ofGraphs G₁ G₂).attractive = G₁ \ G₂ :=
  rfl

@[simp, grind =]
theorem ofGraphs_repulsive (G₁ G₂ : SimpleGraph V) :
    (ofGraphs G₁ G₂).repulsive = G₂ \ G₁ :=
  rfl

/-- Off the diagonal, the signed adjacency entry of `ofGraphs G₁ G₂` equals the difference of the
0-1 adjacency indicators of `G₁` and `G₂`. -/
theorem ofGraphs_adjEntry_eq_sub (G₁ G₂ : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    (ofGraphs G₁ G₂).adjEntry i j =
      @ite _ (G₁.Adj i j) (Classical.propDecidable _) 1 0 -
        @ite _ (G₂.Adj i j) (Classical.propDecidable _) 1 0 := by
  rw [adjEntry_def, ofGraphs_attractive, ofGraphs_repulsive, SimpleGraph.sdiff_adj,
    SimpleGraph.sdiff_adj]
  by_cases h1 : G₁.Adj i j <;> by_cases h2 : G₂.Adj i j <;> simp [hij, h1, h2]

/-- The complete purely repulsive signed opinion network on `V`, with no attractive edges and a
complete simple graph of repulsive edges. -/
@[expose]
def completeRepulsive (V : Type*) : SignedOpinionNetwork V where
  attractive := (⊥ : SimpleGraph V)
  repulsive := (⊤ : SimpleGraph V)
  disjoint := disjoint_bot_left

@[simp, grind =]
theorem completeRepulsive_attractive : (completeRepulsive V).attractive = ⊥ :=
  rfl

@[simp, grind =]
theorem completeRepulsive_repulsive : (completeRepulsive V).repulsive = ⊤ :=
  rfl

@[simp, grind =]
theorem adjEntry_completeRepulsive (i j : V) :
    (completeRepulsive V).adjEntry i j = @ite _ (i = j) (Classical.propDecidable _) 1 (-1) := by
  rw [adjEntry_def]
  by_cases h : i = j <;> simp [h]

/-- For distinct vertices `i ≠ j`, the complete repulsive network has `adjEntry i j = -1`. -/
theorem adjEntry_completeRepulsive_of_ne {i j : V} (h : i ≠ j) :
    (completeRepulsive V).adjEntry i j = -1 := by
  simp [h]

/-- Canonical purely attractive signed opinion network associated to a simple graph `G₁`, with
`G₁` as attractive graph and no repulsive edges. -/
@[expose]
def ofSimpleGraph (G₁ : SimpleGraph V) : SignedOpinionNetwork V where
  attractive := G₁
  repulsive := ⊥
  disjoint := disjoint_bot_right

@[simp, grind =]
theorem ofSimpleGraph_attractive (G₁ : SimpleGraph V) :
    (ofSimpleGraph G₁).attractive = G₁ :=
  rfl

@[simp, grind =]
theorem ofSimpleGraph_repulsive (G₁ : SimpleGraph V) :
    (ofSimpleGraph G₁).repulsive = ⊥ :=
  rfl

@[simp, grind =]
theorem adjEntry_ofSimpleGraph (G₁ : SimpleGraph V) (i j : V) :
    (ofSimpleGraph G₁).adjEntry i j =
      @ite _ (i = j ∨ G₁.Adj i j) (Classical.propDecidable _) 1 0 := by
  by_cases h : i = j ∨ G₁.Adj i j <;> simp [adjEntry_def, h]

end Basic

end SignedOpinionNetwork

/-! ### Hegselmann--Krause bounded-confidence update rules -/

section HK

variable {V : Type*} [Fintype V]

/-- Single-step Hegselmann--Krause bounded-confidence opinion update as a weighted average of
neighbors within confidence bound `c`. -/
noncomputable def hkStep (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (∑ j : V, if |x j - x i| < c then A i j * x j else 0) /
    (∑ j : V, if |x j - x i| < c then A i j else 0)

/-- Definitional expansion of `hkStep`. -/
theorem hkStep_def (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) (i : V) :
    hkStep A c x i =
      (∑ j : V, if |x j - x i| < c then A i j * x j else 0) /
        (∑ j : V, if |x j - x i| < c then A i j else 0) := by
  unfold hkStep
  rfl

/-- Incremental reformulation of the Hegselmann--Krause bounded-confidence update rule, adding the
weighted average opinion difference to `x i`. -/
noncomputable def hkStepAlt (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + (∑ j : V, if |x j - x i| < c then A i j * (x j - x i) else 0) /
    (∑ j : V, if |x j - x i| < c then A i j else 0)

/-- Definitional expansion of `hkStepAlt`. -/
theorem hkStepAlt_def (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) (i : V) :
    hkStepAlt A c x i =
      x i + (∑ j : V, if |x j - x i| < c then A i j * (x j - x i) else 0) /
        (∑ j : V, if |x j - x i| < c then A i j else 0) := by
  unfold hkStepAlt
  rfl

/-- Whenever the active weight denominator is nonzero, the direct-average and incremental
formulations of the Hegselmann--Krause update rule coincide. -/
theorem hkStep_eq_hkStepAlt (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) (i : V)
    (hden : (∑ j : V, if |x j - x i| < c then A i j else 0) ≠ 0) :
    hkStep A c x i = hkStepAlt A c x i := by
  rw [hkStep_def, hkStepAlt_def, add_div' _ _ _ hden]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

private lemma one_le_activeWeightSum (w : V → V → ℝ) {c : ℝ}
    (hc : 0 < c) (x : V → ℝ) (i : V) (hii : w i i = 1) (hnonneg : ∀ j : V, 0 ≤ w i j) :
    1 ≤ ∑ j : V, if |x j - x i| < c then w i j else 0 := by
  have hle : (if |x i - x i| < c then w i i else 0) ≤
      ∑ j : V, if |x j - x i| < c then w i j else 0 := by
    refine Finset.single_le_sum (f := fun j ↦ if |x j - x i| < c then w i j else 0)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    split_ifs
    · exact hnonneg j
    · exact le_rfl
  have hself : (if |x i - x i| < c then w i i else 0) = 1 := by
    simp [hc, hii]
  linarith

/-- For positive confidence bound `0 < c`, unit self-weight `A i i = 1`, and nonnegative row
weights `0 ≤ A i j`, the active weight denominator is strictly positive and `hkStep` equals
`hkStepAlt`. -/
theorem hkStep_eq_hkStepAlt_of_pos (A : V → V → ℝ) {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V)
    (hii : A i i = 1) (hnonneg : ∀ j : V, 0 ≤ A i j) :
    hkStep A c x i = hkStepAlt A c x i :=
  hkStep_eq_hkStepAlt A c x i
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_activeWeightSum A hc x i hii hnonneg)))

end HK

/-! ### Distance-scaled repulsive influence and opinion update dynamics -/

section ScaledForce

variable {V : Type*} [LinearOrder V]

/-- Distance-scaled signed influence $M_{ij}$ exerted by node `j` on node `i` at confidence bound
`c`: equal to `x j - x i` when $A_{ij} \ge 0$, equal to $\mathrm{sign}(x_j - x_i)|c - |x_j - x_i||$
on repulsive edges with $x_j \ne x_i$, and equal to $\mathrm{sign}(j - i) c$ on repulsive edges
with $x_j = x_i$. -/
noncomputable def scaledForce (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) : ℝ :=
  @ite _ (0 ≤ G.adjEntry i j) (Classical.propDecidable _) (x j - x i)
    (@ite _ (x i < x j) (Classical.propDecidable _) |(c - |x j - x i|)|
      (@ite _ (x j < x i) (Classical.propDecidable _) (-|(c - |x j - x i|)|)
        (@ite _ (i < j) (Classical.propDecidable _) c (-c))))

/-- Definitional expansion of `scaledForce`. -/
theorem scaledForce_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    scaledForce G c x i j =
      @ite _ (0 ≤ G.adjEntry i j) (Classical.propDecidable _) (x j - x i)
        (@ite _ (x i < x j) (Classical.propDecidable _) |(c - |x j - x i|)|
          (@ite _ (x j < x i) (Classical.propDecidable _) (-|(c - |x j - x i|)|)
            (@ite _ (i < j) (Classical.propDecidable _) c (-c)))) := by
  unfold scaledForce
  rfl

@[simp, grind =]
theorem scaledForce_self (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    scaledForce G c x i i = 0 := by
  simp [scaledForce_def]

/-- When $A_{ij} \ge 0$, the scaled influence reduces to the raw opinion difference `x j - x i`. -/
theorem scaledForce_eq_sub_of_nonneg {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V}
    (h : 0 ≤ G.adjEntry i j) :
    scaledForce G c x i j = x j - x i := by
  simp [scaledForce_def, h]

/-- On a repulsive edge with `x i < x j`, the scaled influence is `|(c - |x j - x i|)|`. -/
theorem scaledForce_eq_of_repulsive_lt {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V}
    (hr : G.repulsive.Adj i j) (hlt : x i < x j) :
    scaledForce G c x i j = |(c - |x j - x i|)| := by
  have hneg : ¬0 ≤ G.adjEntry i j := not_le_of_gt (G.adjEntry_lt_zero_iff.mpr hr)
  simp [scaledForce_def, hneg, hlt]

/-- On a repulsive edge with `x j < x i`, the scaled influence is `-|(c - |x j - x i|)|`. -/
theorem scaledForce_eq_of_repulsive_gt {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V}
    (hr : G.repulsive.Adj i j) (hgt : x j < x i) :
    scaledForce G c x i j = -|(c - |x j - x i|)| := by
  have hneg : ¬0 ≤ G.adjEntry i j := not_le_of_gt (G.adjEntry_lt_zero_iff.mpr hr)
  have hnotlt : ¬x i < x j := lt_asymm hgt
  simp [scaledForce_def, hneg, hnotlt, hgt]

/-- On a repulsive edge with tied opinions `x j = x i` and `i < j`, the scaled influence is `c`. -/
theorem scaledForce_eq_of_repulsive_eq_lt {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ}
    {i j : V} (hr : G.repulsive.Adj i j) (heq : x j = x i) (hij : i < j) :
    scaledForce G c x i j = c := by
  have hneg : ¬0 ≤ G.adjEntry i j := not_le_of_gt (G.adjEntry_lt_zero_iff.mpr hr)
  simp [scaledForce_def, hneg, heq, hij]

/-- On a repulsive edge with tied opinions `x j = x i` and `j < i`, the scaled influence is
`-c`. -/
theorem scaledForce_eq_of_repulsive_eq_gt {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ}
    {i j : V} (hr : G.repulsive.Adj i j) (heq : x j = x i) (hji : j < i) :
    scaledForce G c x i j = -c := by
  have hneg : ¬0 ≤ G.adjEntry i j := not_le_of_gt (G.adjEntry_lt_zero_iff.mpr hr)
  have hnotij : ¬i < j := lt_asymm hji
  simp [scaledForce_def, hneg, heq, hnotij]

/-- Whenever `|x j - x i| ≤ c`, the distance-scaled influence satisfies
`|scaledForce G c x i j| ≤ c` (in particular this holds for all active pairs `|x j - x i| < c`). -/
theorem abs_scaledForce_le {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V}
    (h : |x j - x i| ≤ c) :
    |scaledForce G c x i j| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans h
  have hsub : 0 ≤ c - |x j - x i| := sub_nonneg.mpr h
  have habs_nonneg : 0 ≤ |x j - x i| := abs_nonneg _
  rw [scaledForce_def]
  split_ifs
  · exact h
  · rw [abs_abs, abs_of_nonneg hsub]
    linarith
  · rw [abs_neg, abs_abs, abs_of_nonneg hsub]
    linarith
  · exact (abs_of_nonneg hc).le
  · rw [abs_neg]
    exact (abs_of_nonneg hc).le

end ScaledForce

section DenomAndNaive

variable {V : Type*} [Fintype V]

/-- Active neighbor weight denominator $\sum_{j \in V} |A_{ij}| \mathbf{1}_{|x_j - x_i| < c}$ at
node `i` for confidence bound `c`. -/
noncomputable def repulsiveDenom (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, if |x j - x i| < c then |(G.adjEntry i j : ℝ)| else 0

/-- Definitional expansion of `repulsiveDenom`. -/
theorem repulsiveDenom_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    repulsiveDenom G c x i = ∑ j : V, if |x j - x i| < c then |(G.adjEntry i j : ℝ)| else 0 := by
  unfold repulsiveDenom
  rfl

/-- For positive confidence bound `0 < c`, the self-loop entry `A_{ii} = 1` contributes at least `1`
to `repulsiveDenom G c x i`. -/
theorem one_le_repulsiveDenom (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c) (x : V → ℝ)
    (i : V) : 1 ≤ repulsiveDenom G c x i := by
  rw [repulsiveDenom_def]
  refine one_le_activeWeightSum (fun u v ↦ |(G.adjEntry u v : ℝ)|) hc x i ?_ (fun _ ↦ abs_nonneg _)
  simp

/-- For positive confidence bound `0 < c`, the active neighbor denominator `repulsiveDenom G c x i`
is strictly positive. -/
theorem repulsiveDenom_pos (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    0 < repulsiveDenom G c x i :=
  lt_of_lt_of_le zero_lt_one (one_le_repulsiveDenom G hc x i)

/-- Naive unscaled signed bounded-confidence update rule obtained by replacing the distance-scaled
influence $M_{ij}$ with the raw difference `x j - x i`. -/
noncomputable def naiveRepulsiveStep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    ℝ :=
  x i + (∑ j : V, if |x j - x i| < c then (G.adjEntry i j : ℝ) * (x j - x i) else 0) /
    repulsiveDenom G c x i

/-- Definitional expansion of `naiveRepulsiveStep`. -/
theorem naiveRepulsiveStep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    naiveRepulsiveStep G c x i =
      x i + (∑ j : V, if |x j - x i| < c then (G.adjEntry i j : ℝ) * (x j - x i) else 0) /
        repulsiveDenom G c x i := by
  unfold naiveRepulsiveStep
  rfl

/-- Discrete-time opinion trajectory generated by iterating `naiveRepulsiveStep G c` from initial
opinion profile `x₀`. -/
noncomputable def naiveRepulsiveTrajectory (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ)
    (t : ℕ) : V → ℝ :=
  (naiveRepulsiveStep G c)^[t] x₀

/-- Definitional expansion of `naiveRepulsiveTrajectory`. -/
theorem naiveRepulsiveTrajectory_def (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) (t : ℕ) :
    naiveRepulsiveTrajectory G c x₀ t = (naiveRepulsiveStep G c)^[t] x₀ := by
  unfold naiveRepulsiveTrajectory
  rfl

@[simp, grind =]
theorem naiveRepulsiveTrajectory_zero (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) :
    naiveRepulsiveTrajectory G c x₀ 0 = x₀ := by
  rw [naiveRepulsiveTrajectory_def, Function.iterate_zero, id_eq]

@[simp, grind =]
theorem naiveRepulsiveTrajectory_succ (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) (t : ℕ) :
    naiveRepulsiveTrajectory G c x₀ (t + 1) =
      naiveRepulsiveStep G c (naiveRepulsiveTrajectory G c x₀ t) :=
  Function.iterate_succ_apply' (naiveRepulsiveStep G c) t x₀

end DenomAndNaive

section RepulsiveUpdate

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Single-step distance-scaled repulsive bounded-confidence opinion update rule at node `i`. -/
noncomputable def repulsiveStep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + (∑ j : V, if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j else 0) /
    repulsiveDenom G c x i

/-- Definitional expansion of `repulsiveStep`. -/
theorem repulsiveStep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    repulsiveStep G c x i =
      x i + (∑ j : V,
        if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j else 0) /
        repulsiveDenom G c x i := by
  unfold repulsiveStep
  rfl

/-- Discrete-time opinion trajectory $t \mapsto x(t)$ generated by iterating `repulsiveStep G c`
from initial opinion vector `x₀`. -/
noncomputable def repulsiveTrajectory (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) (t : ℕ) :
    V → ℝ :=
  (repulsiveStep G c)^[t] x₀

/-- Definitional expansion of `repulsiveTrajectory`. -/
theorem repulsiveTrajectory_def (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) (t : ℕ) :
    repulsiveTrajectory G c x₀ t = (repulsiveStep G c)^[t] x₀ := by
  unfold repulsiveTrajectory
  rfl

@[simp, grind =]
theorem repulsiveTrajectory_zero (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) :
    repulsiveTrajectory G c x₀ 0 = x₀ := by
  rw [repulsiveTrajectory_def, Function.iterate_zero, id_eq]

@[simp, grind =]
theorem repulsiveTrajectory_succ (G : SignedOpinionNetwork V) (c : ℝ) (x₀ : V → ℝ) (t : ℕ) :
    repulsiveTrajectory G c x₀ (t + 1) =
      repulsiveStep G c (repulsiveTrajectory G c x₀ t) :=
  Function.iterate_succ_apply' (repulsiveStep G c) t x₀

/-- If `x` is a fixed point of `repulsiveStep G c`, then the trajectory from `x` is constant. -/
theorem repulsiveTrajectory_eq_const_of_fixed {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ}
    (hfix : repulsiveStep G c x = x) (t : ℕ) :
    repulsiveTrajectory G c x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [repulsiveTrajectory_succ, ih, hfix]

/-- If every vertex `j ≠ i` either has zero adjacency entry with `i` or lies at distance `≥ c`
from `x i`, then `repulsiveStep G c x i = x i`. -/
theorem repulsiveStep_eq_self_of_forall {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i : V}
    (h : ∀ j : V, j ≠ i → G.adjEntry i j = 0 ∨ c ≤ |x j - x i|) :
    repulsiveStep G c x i = x i := by
  rw [repulsiveStep_def]
  have hsum : (∑ j : V,
      if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · rcases h j hji with h0 | hle
      · simp [h0]
      · simp [not_lt.mpr hle]
  rw [hsum, zero_div, add_zero]

/-- When `G` has no repulsive edges (`G.repulsive = ⊥`), the distance-scaled repulsive update rule
reduces identically to the Hegselmann--Krause update rule `hkStepAlt`. -/
theorem repulsiveStep_eq_hkStepAlt_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) (c : ℝ) (x : V → ℝ) (i : V) :
    repulsiveStep G c x i = hkStepAlt (fun u v ↦ (G.adjEntry u v : ℝ)) c x i := by
  have hnonneg : ∀ j : V, 0 ≤ G.adjEntry i j := fun j ↦ by
    rw [G.adjEntry_nonneg_iff, hrep]
    simp
  rw [repulsiveStep_def, hkStepAlt_def, repulsiveDenom_def]
  congr 2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scaledForce_eq_sub_of_nonneg (hnonneg j)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : (0 : ℝ) ≤ (G.adjEntry i j : ℝ) := by exact_mod_cast hnonneg j
    rw [abs_of_nonneg hcast]

/-- No agent can move by more than the confidence bound `c` in a single timestep when `0 < c`. -/
theorem abs_repulsiveStep_sub_le (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c) (x : V → ℝ)
    (i : V) : |repulsiveStep G c x i - x i| ≤ c := by
  have hden : 0 < repulsiveDenom G c x i := repulsiveDenom_pos G hc x i
  rw [repulsiveStep_def, add_sub_cancel_left, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc
    |∑ j : V, if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j else 0|
      ≤ ∑ j : V,
          |if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : V, if |x j - x i| < c then |(G.adjEntry i j : ℝ)| * c else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_scaledForce_le h.le) (abs_nonneg _)
      · simp
    _ = c * repulsiveDenom G c x i := by
      rw [repulsiveDenom_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring

end RepulsiveUpdate

/-! ### Non-vacuity and sharpness examples -/

section Examples

example :
    ∃ G : SignedOpinionNetwork (Fin 3),
      G.adjEntry 0 1 = 1 ∧ G.adjEntry 1 2 = -1 ∧ G.adjEntry 0 2 = 0 := by
  let g1 : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  let g2 : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  refine ⟨SignedOpinionNetwork.ofGraphs g1 g2, ?_, ?_, ?_⟩
  · have h1 : g1.Adj 0 1 := by simp [g1]
    have h2 : ¬g2.Adj 0 1 := by simp [g2]
    exact SignedOpinionNetwork.adjEntry_of_attractive_adj ⟨h1, h2⟩
  · have h1 : ¬g1.Adj 1 2 := by simp [g1]
    have h2 : g2.Adj 1 2 := by simp [g2]
    exact SignedOpinionNetwork.adjEntry_of_repulsive_adj ⟨h2, h1⟩
  · refine SignedOpinionNetwork.adjEntry_eq_zero_iff.mpr ⟨by decide, ?_, ?_⟩
    · simp [g1]
    · simp [g2]

example :
    |scaledForce (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1 (fun _ ↦ 0) 0 1| = 1 := by
  have hr : (SignedOpinionNetwork.completeRepulsive (Fin 2)).repulsive.Adj 0 1 := by
    simp
  rw [scaledForce_eq_of_repulsive_eq_lt hr rfl (by decide), abs_one]

example :
    hkStep (fun _ _ ↦ 1) 0 (fun _ : Fin 2 ↦ 1) 0 ≠
      hkStepAlt (fun _ _ ↦ 1) 0 (fun _ : Fin 2 ↦ 1) 0 := by
  simp [hkStep_def, hkStepAlt_def]

end Examples

end PaperLib.OpinionDynamics
