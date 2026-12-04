module

public import PaperLib.Combinatorics.SimpleGraph.ContinuousGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Continuous Graph Invariants, Discrete Equivalences, and Open Conjectures

This module defines the core geometric optimization, colouring, and bramble/treewidth invariants
on continuous and metric multigraphs (`_root_.MetricGraph` and
`PaperLib.SimpleGraph.toMetricGraph`) under standard Lean axioms:

1. **Continuous $r$-independence (`PaperLib.MetricGraph.IsRIndependent`,
   `PaperLib.MetricGraph.rIndepNum`)**: point sets $I$ with pairwise
   `PaperLib.MetricGraph.pathEDist` at least `2 * r` ($\alpha_r(\Gamma)$), together with
   monotonicity, empty/singleton simp rules, and vertex-restricted equivalence with
   `SimpleGraph.IsIndepSet` at $r = 1$.
2. **Continuous $r$-covering (`PaperLib.MetricGraph.IsRCover`, `PaperLib.MetricGraph.IsRBallCover`,
   `PaperLib.MetricGraph.rCoverNum`)**: point sets $C$ whose closed $r$-balls cover all points of
   $\Gamma$ ($\beta_r(\Gamma)$), equivalence with ball-family covers, attainment of
   `PaperLib.MetricGraph.rCoverNum`, and vertex-restricted equivalence with
   `SimpleGraph.IsVertexCover` at $r = 1$ (on graphs without isolated vertices).
3. **Continuous $(r, c)$-colouring (`PaperLib.MetricGraph.IsRCColoring`,
   `PaperLib.MetricGraph.IsRCColorable`, `PaperLib.MetricGraph.rChromaticNum`)**: proper
   $c$-colourings of intersecting distinct $r$-balls in an $r$-cover ($\chi_r(\Gamma)$),
   equivalence with ball-indexed colourings, and vertex-restricted equivalence with
   `SimpleGraph.Colorable` at $r = 1 / 2$.
4. **Continuous and combinatorial $r$-brambles and treewidth (`PaperLib.MetricGraph.IsRBramble`,
   `PaperLib.MetricGraph.brambleOrder`, `PaperLib.MetricGraph.rBrambleNum`,
   `PaperLib.MetricGraph.continuousTreewidth`, `PaperLib.SimpleGraph.IsCombRBramble`,
   `PaperLib.SimpleGraph.combRBrambleNum`)**: families of continuous or combinatorial subtrees
   pairwise at distance at most $r$, hitting-set order, $r$-bramble number, and continuous
   treewidth ($\mathrm{bn}_1(\Gamma)$).
5. **Canonical open conjectures (`PaperLib.SimpleGraph.ContinuousCompleteChromaticConjecture`,
   `PaperLib.SimpleGraph.ContinuousPlanarThreeColorConjecture`,
   `PaperLib.SimpleGraph.ContinuousVertexCoverGapConjecture`)**: formal `Prop` statements in Lean
   for continuous graph colouring and vertex cover relaxation gaps.

## Main definitions

- `PaperLib.MetricGraph.IsRIndependent`, `PaperLib.MetricGraph.rIndepNum`
- `PaperLib.MetricGraph.IsRCover`, `PaperLib.MetricGraph.IsRBallCover`,
  `PaperLib.MetricGraph.rCoverNum`
- `PaperLib.MetricGraph.IsRCColoring`, `PaperLib.MetricGraph.IsRCColorable`,
  `PaperLib.MetricGraph.rChromaticNum`
- `PaperLib.MetricGraph.IsBrambleHittingSet`, `PaperLib.MetricGraph.brambleOrder`,
  `PaperLib.MetricGraph.IsRBramble`, `PaperLib.MetricGraph.rBrambleNum`,
  `PaperLib.MetricGraph.continuousTreewidth`
- `PaperLib.SimpleGraph.subgraphPoints`, `PaperLib.SimpleGraph.IsCombRBramble`,
  `PaperLib.SimpleGraph.combRBrambleNum`
- `PaperLib.SimpleGraph.ContinuousCompleteChromaticConjecture`,
  `PaperLib.SimpleGraph.ContinuousPlanarThreeColorConjecture`,
  `PaperLib.SimpleGraph.ContinuousVertexCoverGapConjecture`

## Main results

- `PaperLib.MetricGraph.isRIndependent_def`, `PaperLib.MetricGraph.isRIndependent_empty`,
  `PaperLib.MetricGraph.isRIndependent_singleton`, `PaperLib.MetricGraph.IsRIndependent.subset`,
  `PaperLib.MetricGraph.IsRIndependent.mono_radius`, `PaperLib.MetricGraph.rIndepNum_def`,
  `PaperLib.MetricGraph.IsRIndependent.le_rIndepNum`, `PaperLib.MetricGraph.rIndepNum_le_iff`,
  `PaperLib.MetricGraph.rIndepNum_eq_zero_iff`,
  `PaperLib.SimpleGraph.isRIndependent_one_image_vertex_iff`
- `PaperLib.MetricGraph.isRCover_def`, `PaperLib.MetricGraph.isRCover_univ`,
  `PaperLib.MetricGraph.IsRCover.subset`, `PaperLib.MetricGraph.IsRCover.mono_radius`,
  `PaperLib.MetricGraph.isRBallCover_def`, `PaperLib.MetricGraph.isRBallCover_image_closedBall`,
  `PaperLib.MetricGraph.exists_isRCover_of_isRBallCover`, `PaperLib.MetricGraph.rCoverNum_def`,
  `PaperLib.MetricGraph.IsRCover.rCoverNum_le`, `PaperLib.MetricGraph.le_rCoverNum_iff`,
  `PaperLib.MetricGraph.rCoverNum_exists`, `PaperLib.MetricGraph.rCoverNum_eq_ball_iInf`,
  `PaperLib.SimpleGraph.isRCover_one_image_vertex_iff`
- `PaperLib.MetricGraph.isRCColoring_def`,
  `PaperLib.MetricGraph.isRCColoring_of_pairwiseDisjoint_fibers`,
  `PaperLib.MetricGraph.isRCColorable_def`, `PaperLib.MetricGraph.isRCColorable_iff_ballColoring`,
  `PaperLib.MetricGraph.IsRCColorable.mono_colors`, `PaperLib.MetricGraph.rChromaticNum_def`,
  `PaperLib.MetricGraph.IsRCColorable.rChromaticNum_le`,
  `PaperLib.MetricGraph.le_rChromaticNum_iff`, `PaperLib.SimpleGraph.isRCColorable_half_vertex_iff`
- `PaperLib.MetricGraph.isBrambleHittingSet_def`, `PaperLib.MetricGraph.brambleOrder_def`,
  `PaperLib.MetricGraph.IsBrambleHittingSet.brambleOrder_le`,
  `PaperLib.MetricGraph.isRBramble_def`, `PaperLib.MetricGraph.rBrambleNum_def`,
  `PaperLib.MetricGraph.IsRBramble.brambleOrder_le_rBrambleNum`,
  `PaperLib.MetricGraph.continuousTreewidth_def`, `PaperLib.SimpleGraph.subgraphPoints_def`,
  `PaperLib.SimpleGraph.vertex_mem_subgraphPoints`, `PaperLib.SimpleGraph.isCombRBramble_def`,
  `PaperLib.SimpleGraph.combRBrambleNum_def`, `PaperLib.SimpleGraph.combRBrambleNum_le_card`
- `PaperLib.SimpleGraph.continuousCompleteChromaticConjecture_def`,
  `PaperLib.SimpleGraph.continuousPlanarThreeColorConjecture_def`,
  `PaperLib.SimpleGraph.continuousVertexCoverGapConjecture_def`

## References

- G. Berkolaiko and P. Kuchment, *Introduction to Quantum Graphs*, AMS, 2012,
  DOI `10.1090/surv/186`.
- A. Grigoriev and K. Faulkner, *Combinatorial properties of continuous graphs: A survey of
  challenges, solutions and open problems*, `arXiv:2501.14554`, 2025,
  DOI `10.48550/arxiv.2501.14554`.
- T. A. Hartmann, S. Lendl, and G. J. Woeginger, *Continuous facility location on graphs*,
  Math. Program. **192** (2021), 207–227, DOI `10.1007/s10107-021-01646-x`.
- B. A. Reed, *Tree Width and Tangles: A New Connectivity Measure and Some Applications*,
  Surveys in Combinatorics, Cambridge Univ. Press, 1997, pp. 87–162,
  DOI `10.1017/cbo9780511662119.006`.
- N. Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B **52**(2) (1991), 153–190, DOI `10.1016/0095-8956(91)90061-n`.
-/

public section

namespace PaperLib

open _root_.ENNReal _root_.Set

namespace MetricGraph

section IndependenceAndCover

variable {V BEdge Ray : Type*}

/-- A subset `I : Set G.Point` is `r`-independent if any two distinct points `p, q ∈ I` satisfy
`ENNReal.ofReal (2 * r) ≤ pathEDist G p q`. -/
def IsRIndependent (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (I : Set G.Point) : Prop :=
  I.Pairwise fun p q ↦ ENNReal.ofReal (2 * r) ≤ pathEDist G p q

/-- Definitional expansion of `PaperLib.MetricGraph.IsRIndependent`. -/
lemma isRIndependent_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (I : Set G.Point) :
    IsRIndependent G r I = I.Pairwise fun p q ↦ ENNReal.ofReal (2 * r) ≤ pathEDist G p q := by
  unfold IsRIndependent; rfl

/-- The empty set is `r`-independent. -/
@[simp]
lemma isRIndependent_empty (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    IsRIndependent G r ∅ := by
  rw [isRIndependent_def]
  exact Set.pairwise_empty _

/-- Every singleton is `r`-independent. -/
@[simp]
lemma isRIndependent_singleton (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (p : G.Point) :
    IsRIndependent G r {p} := by
  rw [isRIndependent_def]
  exact Set.pairwise_singleton _ _

/-- Downward closure of `PaperLib.MetricGraph.IsRIndependent` under subset inclusion. -/
theorem IsRIndependent.subset {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {I J : Set G.Point}
    (hJI : J ⊆ I) (hI : IsRIndependent G r I) : IsRIndependent G r J := by
  rw [isRIndependent_def] at hI ⊢
  exact hI.mono hJI

/-- Monotonicity of `PaperLib.MetricGraph.IsRIndependent` in the radius `r`. -/
theorem IsRIndependent.mono_radius {G : _root_.MetricGraph V BEdge Ray} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {I : Set G.Point} (hI : IsRIndependent G r₂ I) : IsRIndependent G r₁ I := by
  rw [isRIndependent_def] at hI ⊢
  exact fun _ hp _ hq hpq ↦
    (ENNReal.ofReal_le_ofReal (by linarith)).trans (hI hp hq hpq)

/-- The `r`-independence number $\alpha_r(\Gamma)$ of `G`, defined as the supremum of `I.encard`
over all `r`-independent subsets `I : Set G.Point`. -/
noncomputable def rIndepNum (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) : ℕ∞ :=
  ⨆ (I : Set G.Point) (_ : IsRIndependent G r I), I.encard

/-- Definitional expansion of `PaperLib.MetricGraph.rIndepNum`. -/
lemma rIndepNum_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rIndepNum G r = ⨆ (I : Set G.Point) (_ : IsRIndependent G r I), I.encard := by
  unfold rIndepNum; rfl

/-- The cardinality of any `r`-independent set bounds `rIndepNum G r` from below. -/
theorem IsRIndependent.le_rIndepNum {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {I : Set G.Point}
    (hI : IsRIndependent G r I) : I.encard ≤ rIndepNum G r := by
  rw [rIndepNum_def]
  exact le_iSup₂ (f := fun (J : Set G.Point) (_ : IsRIndependent G r J) ↦ J.encard) I hI

/-- Upper bound characterization for `PaperLib.MetricGraph.rIndepNum`. -/
theorem rIndepNum_le_iff {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {n : ℕ∞} :
    rIndepNum G r ≤ n ↔ ∀ I : Set G.Point, IsRIndependent G r I → I.encard ≤ n := by
  simp [rIndepNum_def]

/-- `rIndepNum G r = 0` if and only if `G.Point` is empty. -/
@[simp]
theorem rIndepNum_eq_zero_iff (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rIndepNum G r = 0 ↔ IsEmpty G.Point := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨p⟩ := not_isEmpty_iff.mp hne
    have h1 : (1 : ℕ∞) ≤ rIndepNum G r := by
      simpa using (isRIndependent_singleton G r p).le_rIndepNum
    rw [h] at h1
    exact absurd h1 (by decide)
  · intro h
    rw [← nonpos_iff_eq_zero, rIndepNum_le_iff]
    intro I _
    rw [Set.eq_empty_of_isEmpty I]
    simp

/-- A subset `C : Set G.Point` is an `r`-cover of `G` if every point `q : G.Point` belongs to
`closedBall G p r` for some `p ∈ C`. -/
def IsRCover (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (C : Set G.Point) : Prop :=
  ∀ q : G.Point, ∃ p ∈ C, q ∈ closedBall G p r

/-- Definitional expansion of `PaperLib.MetricGraph.IsRCover`. -/
lemma isRCover_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (C : Set G.Point) :
    IsRCover G r C = ∀ q : G.Point, ∃ p ∈ C, q ∈ closedBall G p r := by
  unfold IsRCover; rfl

/-- `Set.univ` is an `r`-cover whenever `0 ≤ r`. -/
lemma isRCover_univ (G : _root_.MetricGraph V BEdge Ray) {r : ℝ} (hr : 0 ≤ r) :
    IsRCover G r Set.univ := by
  rw [isRCover_def]
  exact fun q ↦ ⟨q, Set.mem_univ q, mem_closedBall_self G q hr⟩

/-- Upward closure of `PaperLib.MetricGraph.IsRCover` under subset inclusion. -/
theorem IsRCover.subset {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {C₁ C₂ : Set G.Point}
    (h12 : C₁ ⊆ C₂) (hC₁ : IsRCover G r C₁) : IsRCover G r C₂ := by
  rw [isRCover_def] at hC₁ ⊢
  exact fun q ↦ let ⟨p, hp, hqp⟩ := hC₁ q; ⟨p, h12 hp, hqp⟩

/-- Monotonicity of `PaperLib.MetricGraph.IsRCover` in the radius `r`. -/
theorem IsRCover.mono_radius {G : _root_.MetricGraph V BEdge Ray} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {C : Set G.Point} (hC : IsRCover G r₁ C) : IsRCover G r₂ C := by
  rw [isRCover_def] at hC ⊢
  exact fun q ↦ let ⟨p, hp, hqp⟩ := hC q; ⟨p, hp, closedBall_subset_closedBall G p hr hqp⟩

/-- A family of point sets `ℬ : Set (Set G.Point)` is an `r`-ball cover of `G` if every member of
`ℬ` is a closed ball `closedBall G p r` and the union of `ℬ` covers `G.Point`. -/
def IsRBallCover (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (ℬ : Set (Set G.Point)) : Prop :=
  (∀ B ∈ ℬ, ∃ p : G.Point, B = closedBall G p r) ∧ ∀ q : G.Point, ∃ B ∈ ℬ, q ∈ B

/-- Definitional expansion of `PaperLib.MetricGraph.IsRBallCover`. -/
lemma isRBallCover_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (ℬ : Set (Set G.Point)) :
    IsRBallCover G r ℬ =
      ((∀ B ∈ ℬ, ∃ p : G.Point, B = closedBall G p r) ∧ ∀ q : G.Point, ∃ B ∈ ℬ, q ∈ B) := by
  unfold IsRBallCover; rfl

/-- Equivalence between a center-set `r`-cover and its induced family of closed `r`-balls. -/
@[simp, grind =]
theorem isRBallCover_image_closedBall (G : _root_.MetricGraph V BEdge Ray) (r : ℝ)
    (C : Set G.Point) :
    IsRBallCover G r ((fun p ↦ closedBall G p r) '' C) ↔ IsRCover G r C := by
  rw [isRBallCover_def, isRCover_def]
  constructor
  · intro ⟨_, hcov⟩ q
    obtain ⟨B, ⟨p, hp, rfl⟩, hq⟩ := hcov q
    exact ⟨p, hp, hq⟩
  · intro hcov
    refine ⟨fun B ⟨p, _, hp⟩ ↦ ⟨p, hp.symm⟩, fun q ↦ ?_⟩
    obtain ⟨p, hp, hq⟩ := hcov q
    exact ⟨closedBall G p r, ⟨p, hp, rfl⟩, hq⟩

/-- Every `r`-ball cover `ℬ` yields a center-set `r`-cover `C` with `C.encard ≤ ℬ.encard`. -/
theorem exists_isRCover_of_isRBallCover {G : _root_.MetricGraph V BEdge Ray} {r : ℝ}
    {ℬ : Set (Set G.Point)} (hℬ : IsRBallCover G r ℬ) :
    ∃ C : Set G.Point, IsRCover G r C ∧ C.encard ≤ ℬ.encard := by
  classical
  rw [isRBallCover_def] at hℬ
  let center : ℬ → G.Point := fun B ↦ Classical.choose (hℬ.1 B.1 B.2)
  have hcenter : ∀ B : ℬ, B.1 = closedBall G (center B) r :=
    fun B ↦ Classical.choose_spec (hℬ.1 B.1 B.2)
  refine ⟨Set.range center, ?_, ?_⟩
  · rw [isRCover_def]
    intro q
    obtain ⟨B, hB, hqB⟩ := hℬ.2 q
    exact ⟨center ⟨B, hB⟩, ⟨⟨B, hB⟩, rfl⟩, by rwa [← hcenter ⟨B, hB⟩]⟩
  · rw [← Set.image_univ]
    exact (Set.encard_image_le center Set.univ).trans (by simp [Set.encard_univ])

/-- The `r`-cover number $\beta_r(\Gamma)$ of `G`, defined as the infimum of `C.encard` over all
`r`-covers `C : Set G.Point`. -/
noncomputable def rCoverNum (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) : ℕ∞ :=
  ⨅ (C : Set G.Point) (_ : IsRCover G r C), C.encard

/-- Definitional expansion of `PaperLib.MetricGraph.rCoverNum`. -/
lemma rCoverNum_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rCoverNum G r = ⨅ (C : Set G.Point) (_ : IsRCover G r C), C.encard := by
  unfold rCoverNum; rfl

/-- Every `r`-cover `C` bounds `rCoverNum G r` from above. -/
theorem IsRCover.rCoverNum_le {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {C : Set G.Point}
    (hC : IsRCover G r C) : rCoverNum G r ≤ C.encard := by
  rw [rCoverNum_def]
  exact iInf₂_le C hC

/-- Lower bound characterization for `PaperLib.MetricGraph.rCoverNum`. -/
theorem le_rCoverNum_iff {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {n : ℕ∞} :
    n ≤ rCoverNum G r ↔ ∀ C : Set G.Point, IsRCover G r C → n ≤ C.encard := by
  simp [rCoverNum_def]

/-- For `0 ≤ r`, there exists an `r`-cover attaining `rCoverNum G r`. -/
theorem rCoverNum_exists (G : _root_.MetricGraph V BEdge Ray) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : Set G.Point, C.encard = rCoverNum G r ∧ IsRCover G r C := by
  have hne : Nonempty {C : Set G.Point // IsRCover G r C} := ⟨⟨Set.univ, isRCover_univ G hr⟩⟩
  obtain ⟨C, hC⟩ := @ENat.exists_eq_iInf _ hne (·.val.encard)
  refine ⟨C.val, ?_, C.property⟩
  rw [rCoverNum_def]
  exact hC ▸ iInf_subtype

/-- `rCoverNum G r` coincides with the infimum of `ℬ.encard` over all `r`-ball covers `ℬ`. -/
theorem rCoverNum_eq_ball_iInf (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rCoverNum G r = ⨅ (ℬ : Set (Set G.Point)) (_ : IsRBallCover G r ℬ), ℬ.encard := by
  refine le_antisymm ?_ ?_
  · simp only [le_iInf_iff]
    intro ℬ hℬ
    obtain ⟨C, hC, hcard⟩ := exists_isRCover_of_isRBallCover hℬ
    exact hC.rCoverNum_le.trans hcard
  · simp only [rCoverNum_def, le_iInf_iff]
    intro C hC
    exact (iInf₂_le ((fun p ↦ closedBall G p r) '' C)
      ((isRBallCover_image_closedBall G r C).mpr hC)).trans (Set.encard_image_le _ C)

end IndependenceAndCover

section Coloring

variable {V BEdge Ray : Type*}

/-- A pair `(C, f)` is an `(r, c)`-colouring of `G` if `C` is an `r`-cover of `G` and any two
distinct intersecting balls `closedBall G p r` and `closedBall G q r` (`p, q ∈ C`) receive
distinct colours `f p ≠ f q`. -/
def IsRCColoring (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (c : ℕ)
    (C : Set G.Point) (f : G.Point → Fin c) : Prop :=
  IsRCover G r C ∧
    ∀ p ∈ C, ∀ q ∈ C, closedBall G p r ≠ closedBall G q r →
      (closedBall G p r ∩ closedBall G q r).Nonempty → f p ≠ f q

/-- Definitional expansion of `PaperLib.MetricGraph.IsRCColoring`. -/
lemma isRCColoring_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (c : ℕ)
    (C : Set G.Point) (f : G.Point → Fin c) :
    IsRCColoring G r c C f =
      (IsRCover G r C ∧ ∀ p ∈ C, ∀ q ∈ C, closedBall G p r ≠ closedBall G q r →
        (closedBall G p r ∩ closedBall G q r).Nonempty → f p ≠ f q) := by
  unfold IsRCColoring; rfl

/-- Sufficient condition for `PaperLib.MetricGraph.IsRCColoring`: any two distinct centers
`p ≠ q` in `C` with intersecting `r`-balls receive distinct colours. -/
theorem isRCColoring_of_pairwiseDisjoint_fibers {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {c : ℕ}
    {C : Set G.Point} {f : G.Point → Fin c} (hC : IsRCover G r C)
    (hdisj : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
      (closedBall G p r ∩ closedBall G q r).Nonempty → f p ≠ f q) :
    IsRCColoring G r c C f := by
  rw [isRCColoring_def]
  exact ⟨hC, fun p hp q hq hne hinter ↦
    hdisj p hp q hq (fun h ↦ hne (congrArg (closedBall G · r) h)) hinter⟩

/-- `G` is `(r, c)`-colourable if it admits an `(r, c)`-colouring `(C, f)`. -/
def IsRCColorable (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (c : ℕ) : Prop :=
  ∃ (C : Set G.Point) (f : G.Point → Fin c), IsRCColoring G r c C f

/-- Definitional expansion of `PaperLib.MetricGraph.IsRCColorable`. -/
lemma isRCColorable_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (c : ℕ) :
    IsRCColorable G r c = ∃ (C : Set G.Point) (f : G.Point → Fin c), IsRCColoring G r c C f := by
  unfold IsRCColorable; rfl

/-- Equivalence between `IsRCColorable G r c` and ball-indexed `(r, c)`-colourings. -/
theorem isRCColorable_iff_ballColoring (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (c : ℕ) :
    IsRCColorable G r c ↔
      ∃ (ℬ : Set (Set G.Point)) (g : ℬ → Fin c),
        IsRBallCover G r ℬ ∧ ∀ B₁ B₂ : ℬ, B₁.1 ≠ B₂.1 → (B₁.1 ∩ B₂.1).Nonempty → g B₁ ≠ g B₂ := by
  classical
  rw [isRCColorable_def]
  constructor
  · rintro ⟨C, f, hcol⟩
    rw [isRCColoring_def] at hcol
    obtain ⟨hcov, hprop⟩ := hcol
    let ℬ : Set (Set G.Point) := (fun p ↦ closedBall G p r) '' C
    let rep : ℬ → G.Point := fun B ↦ Classical.choose B.2
    have hrep_mem : ∀ B : ℬ, rep B ∈ C := fun B ↦ (Classical.choose_spec B.2).1
    have hrep_eq : ∀ B : ℬ, closedBall G (rep B) r = B.1 :=
      fun B ↦ (Classical.choose_spec B.2).2
    refine ⟨ℬ, fun B ↦ f (rep B), (isRBallCover_image_closedBall G r C).mpr hcov, ?_⟩
    intro B₁ B₂ hne hinter
    refine hprop (rep B₁) (hrep_mem B₁) (rep B₂) (hrep_mem B₂) ?_ ?_
    · rwa [hrep_eq B₁, hrep_eq B₂]
    · rwa [hrep_eq B₁, hrep_eq B₂]
  · rintro ⟨ℬ, g, hℬ, hg⟩
    rw [isRBallCover_def] at hℬ
    let center : ℬ → G.Point := fun B ↦ Classical.choose (hℬ.1 B.1 B.2)
    have hcenter : ∀ B : ℬ, B.1 = closedBall G (center B) r :=
      fun B ↦ Classical.choose_spec (hℬ.1 B.1 B.2)
    let C : Set G.Point := Set.range center
    have hcov : IsRCover G r C := by
      rw [isRCover_def]
      intro q
      obtain ⟨B, hB, hq⟩ := hℬ.2 q
      exact ⟨center ⟨B, hB⟩, ⟨⟨B, hB⟩, rfl⟩, by rwa [← hcenter ⟨B, hB⟩]⟩
    have hinj : Function.Injective center := fun B₁ B₂ heq ↦
      Subtype.ext ((hcenter B₁).trans ((congrArg (closedBall G · r) heq).trans (hcenter B₂).symm))
    let f : G.Point → Fin c := fun p ↦
      if hp : p ∈ C then g (Classical.choose hp)
      else ⟨0, by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · obtain ⟨B, hB, _⟩ := hℬ.2 p
          exact Fin.elim0 (g ⟨B, hB⟩)
        · exact hc⟩
    refine ⟨C, f, ?_⟩
    rw [isRCColoring_def]
    refine ⟨hcov, ?_⟩
    rintro p ⟨B₁, rfl⟩ q ⟨B₂, rfl⟩ hne hinter
    have hp₁ : center B₁ ∈ C := ⟨B₁, rfl⟩
    have hp₂ : center B₂ ∈ C := ⟨B₂, rfl⟩
    have hc₁ : Classical.choose hp₁ = B₁ := hinj (Classical.choose_spec hp₁)
    have hc₂ : Classical.choose hp₂ = B₂ := hinj (Classical.choose_spec hp₂)
    simp only [f, hp₁, ↓reduceDIte, hp₂, hc₁, hc₂]
    exact hg B₁ B₂ (by rwa [hcenter B₁, hcenter B₂]) (by rwa [hcenter B₁, hcenter B₂])

/-- Monotonicity of `PaperLib.MetricGraph.IsRCColorable` in the number of colours `c`. -/
theorem IsRCColorable.mono_colors {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) (h : IsRCColorable G r c₁) : IsRCColorable G r c₂ := by
  rw [isRCColorable_def] at h ⊢
  obtain ⟨C, f, hcol⟩ := h
  rw [isRCColoring_def] at hcol
  obtain ⟨hcov, hprop⟩ := hcol
  refine ⟨C, Fin.castLE hc ∘ f, ?_⟩
  rw [isRCColoring_def]
  exact ⟨hcov,
    fun p hp q hq hne hinter ↦ (Fin.castLE_injective hc).ne (hprop p hp q hq hne hinter)⟩

/-- The `r`-chromatic number $\chi_r(\Gamma)$ of `G`, defined as the infimum of `(c : ℕ∞)` over all
`c : ℕ` such that `IsRCColorable G r c`. -/
noncomputable def rChromaticNum (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : IsRCColorable G r c), (c : ℕ∞)

/-- Definitional expansion of `PaperLib.MetricGraph.rChromaticNum`. -/
lemma rChromaticNum_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rChromaticNum G r = ⨅ (c : ℕ) (_ : IsRCColorable G r c), (c : ℕ∞) := by
  unfold rChromaticNum; rfl

/-- Any `(r, c)`-colourability witness bounds `rChromaticNum G r` from above. -/
theorem IsRCColorable.rChromaticNum_le {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {c : ℕ}
    (hc : IsRCColorable G r c) : rChromaticNum G r ≤ c := by
  rw [rChromaticNum_def]
  exact iInf₂_le c hc

/-- Lower bound characterization for `PaperLib.MetricGraph.rChromaticNum`. -/
theorem le_rChromaticNum_iff {G : _root_.MetricGraph V BEdge Ray} {r : ℝ} {n : ℕ∞} :
    n ≤ rChromaticNum G r ↔ ∀ c : ℕ, IsRCColorable G r c → n ≤ c := by
  simp [rChromaticNum_def]

end Coloring

section BramblesAndTreewidth

variable {V BEdge Ray : Type*}

/-- A point set `H : Set G.Point` is a hitting set of a family `ℬ : Set (Set G.Point)` if `H`
intersects every member `T ∈ ℬ`. -/
def IsBrambleHittingSet {G : _root_.MetricGraph V BEdge Ray}
    (ℬ : Set (Set G.Point)) (H : Set G.Point) : Prop :=
  ∀ T ∈ ℬ, (H ∩ T).Nonempty

/-- Definitional expansion of `PaperLib.MetricGraph.IsBrambleHittingSet`. -/
lemma isBrambleHittingSet_def {G : _root_.MetricGraph V BEdge Ray}
    (ℬ : Set (Set G.Point)) (H : Set G.Point) :
    IsBrambleHittingSet ℬ H = ∀ T ∈ ℬ, (H ∩ T).Nonempty := by
  unfold IsBrambleHittingSet; rfl

/-- The order of a subtree family `ℬ`, defined as the infimum of `H.encard` over all hitting sets
`H` of `ℬ`. -/
noncomputable def brambleOrder {G : _root_.MetricGraph V BEdge Ray} (ℬ : Set (Set G.Point)) : ℕ∞ :=
  ⨅ (H : Set G.Point) (_ : IsBrambleHittingSet ℬ H), H.encard

/-- Definitional expansion of `PaperLib.MetricGraph.brambleOrder`. -/
lemma brambleOrder_def {G : _root_.MetricGraph V BEdge Ray} (ℬ : Set (Set G.Point)) :
    brambleOrder ℬ = ⨅ (H : Set G.Point) (_ : IsBrambleHittingSet ℬ H), H.encard := by
  unfold brambleOrder; rfl

/-- Every hitting set `H` of `ℬ` bounds `brambleOrder ℬ` from above. -/
theorem IsBrambleHittingSet.brambleOrder_le {G : _root_.MetricGraph V BEdge Ray}
    {ℬ : Set (Set G.Point)} {H : Set G.Point} (hH : IsBrambleHittingSet ℬ H) :
    brambleOrder ℬ ≤ H.encard := by
  rw [brambleOrder_def]
  exact iInf₂_le H hH

/-- A family `ℬ : Set (Set G.Point)` is a continuous `r`-bramble in `G` if every `T ∈ ℬ` is a
continuous subtree of `G` and any two `T₁, T₂ ∈ ℬ` contain points at distance at most `r`. -/
def IsRBramble (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (ℬ : Set (Set G.Point)) : Prop :=
  (∀ T ∈ ℬ, IsContinuousSubtree G T) ∧
    ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ, ∃ p ∈ T₁, ∃ q ∈ T₂, pathEDist G p q ≤ ENNReal.ofReal r

/-- Definitional expansion of `PaperLib.MetricGraph.IsRBramble`. -/
lemma isRBramble_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) (ℬ : Set (Set G.Point)) :
    IsRBramble G r ℬ =
      ((∀ T ∈ ℬ, IsContinuousSubtree G T) ∧
        ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ, ∃ p ∈ T₁, ∃ q ∈ T₂, pathEDist G p q ≤ ENNReal.ofReal r) := by
  unfold IsRBramble; rfl

/-- The `r`-bramble number $\mathrm{bn}_r(\Gamma)$ of `G`, defined as the supremum of
`brambleOrder ℬ` over all continuous `r`-brambles `ℬ` in `G`. -/
noncomputable def rBrambleNum (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) : ℕ∞ :=
  ⨆ (ℬ : Set (Set G.Point)) (_ : IsRBramble G r ℬ), brambleOrder ℬ

/-- Definitional expansion of `PaperLib.MetricGraph.rBrambleNum`. -/
lemma rBrambleNum_def (G : _root_.MetricGraph V BEdge Ray) (r : ℝ) :
    rBrambleNum G r = ⨆ (ℬ : Set (Set G.Point)) (_ : IsRBramble G r ℬ), brambleOrder ℬ := by
  unfold rBrambleNum; rfl

/-- The order of any continuous `r`-bramble bounds `rBrambleNum G r` from below. -/
theorem IsRBramble.brambleOrder_le_rBrambleNum {G : _root_.MetricGraph V BEdge Ray} {r : ℝ}
    {ℬ : Set (Set G.Point)} (hℬ : IsRBramble G r ℬ) : brambleOrder ℬ ≤ rBrambleNum G r := by
  rw [rBrambleNum_def]
  exact le_iSup₂ (f := fun (𝒞 : Set (Set G.Point)) (_ : IsRBramble G r 𝒞) ↦ brambleOrder 𝒞)
    ℬ hℬ

/-- The continuous treewidth of `G`, defined as its continuous `1`-bramble number
`rBrambleNum G 1`. -/
noncomputable def continuousTreewidth (G : _root_.MetricGraph V BEdge Ray) : ℕ∞ :=
  rBrambleNum G 1

/-- Definitional expansion of `PaperLib.MetricGraph.continuousTreewidth`. -/
lemma continuousTreewidth_def (G : _root_.MetricGraph V BEdge Ray) :
    continuousTreewidth G = rBrambleNum G 1 := by
  unfold continuousTreewidth; rfl

end BramblesAndTreewidth

end MetricGraph

namespace SimpleGraph

section DiscreteEquivalences

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- A vertex subset `S : Set V` has `1`-independent image `_root_.MetricGraph.Point.vertex '' S`
in `toMetricGraph G` if and only if `S` is an independent set of `G`. -/
@[simp, grind =]
theorem isRIndependent_one_image_vertex_iff (S : Set V) :
    MetricGraph.IsRIndependent (toMetricGraph G) 1 (_root_.MetricGraph.Point.vertex '' S) ↔
      G.IsIndepSet S := by
  rw [MetricGraph.isRIndependent_def]
  constructor
  · intro hI u hu v hv huv hadj
    have hdist :
        ENNReal.ofReal (2 * 1) ≤
          MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (.vertex v) :=
      hI ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (by simpa using huv)
    rw [pathEDist_toMetricGraph_vertex, mul_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast,
      G.edist_eq_one_iff_adj.mpr hadj] at hdist
    simp at hdist
  · rintro hS _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (congrArg _root_.MetricGraph.Point.vertex h)
    rw [pathEDist_toMetricGraph_vertex, mul_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    have h2 : (2 : ℕ∞) ≤ G.edist u v := by
      by_contra! hlt
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
      rw [← hd] at hlt
      have hd2 : d < 2 := Nat.cast_lt.mp hlt
      interval_cases d
      · exact huv' (G.edist_eq_zero_iff.mp hd.symm)
      · exact hS hu hv huv' (G.edist_eq_one_iff_adj.mp (by simpa using hd.symm))
    exact_mod_cast h2

/-- When `G` has no isolated vertices, a vertex subset `C : Set V` has `1`-cover image
`_root_.MetricGraph.Point.vertex '' C` in `toMetricGraph G` if and only if `C` is a vertex cover
of `G`. -/
theorem isRCover_one_image_vertex_iff (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) (C : Set V) :
    MetricGraph.IsRCover (toMetricGraph G) 1 (_root_.MetricGraph.Point.vertex '' C) ↔
      G.IsVertexCover C := by
  classical
  rw [MetricGraph.isRCover_def]
  constructor
  · intro hC u v hadj
    let mid : (toMetricGraph G).Point := toMetricGraphEdge G hadj (1 / 2)
    obtain ⟨_, ⟨w, hwC, rfl⟩, hmem⟩ := hC mid
    rw [MetricGraph.mem_closedBall_iff] at hmem
    by_cases hwu : G.Reachable w u
    · rw [pathEDist_toMetricGraph_vertex_edge G w hadj hwu
        ⟨by norm_num, by norm_num⟩] at hmem
      have hmin : min ((G.dist w u : ℝ) + 1 / 2) ((G.dist w v : ℝ) + (1 - 1 / 2)) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmem
      rcases min_le_iff.mp hmin with hle | hle
      · have hd0 : G.dist w u = 0 := by
          have : (G.dist w u : ℝ) < 1 := by linarith
          exact Nat.lt_one_iff.mp (by exact_mod_cast this)
        exact Or.inl ((hwu.dist_eq_zero_iff.mp hd0) ▸ hwC)
      · have hd0 : G.dist w v = 0 := by
          have : (G.dist w v : ℝ) < 1 := by linarith
          exact Nat.lt_one_iff.mp (by exact_mod_cast this)
        exact Or.inr (((hwu.trans hadj.reachable).dist_eq_zero_iff.mp hd0) ▸ hwC)
    · have hwu' : G.Reachable w u := by
        have htri : MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (.vertex u) ≤
            1 + ENNReal.ofReal (1 / 2) := by
          calc MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (.vertex u)
              ≤ MetricGraph.pathEDist (toMetricGraph G) (.vertex w) mid +
                  MetricGraph.pathEDist (toMetricGraph G) mid (.vertex u) :=
                MetricGraph.pathEDist_triangle (toMetricGraph G) _ mid _
            _ ≤ 1 + ENNReal.ofReal (1 / 2) := by
                refine add_le_add (by simpa using hmem) ?_
                have hle : |(0 : ℝ) - 1 / 2| ≤ 1 / 2 := by norm_num
                change
                  MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G hadj (1 / 2))
                    (.vertex u) ≤ ENNReal.ofReal (1 / 2)
                simpa [toMetricGraphEdge_zero G hadj] using
                  (pathEDist_toMetricGraphEdge_le G hadj (1 / 2) 0).trans
                    (ENNReal.ofReal_le_ofReal hle)
        rw [pathEDist_toMetricGraph_vertex] at htri
        have hlt_top : (G.edist w u : ℝ≥0∞) < ⊤ :=
          lt_of_le_of_lt htri (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
        exact G.reachable_of_edist_ne_top (by simpa using hlt_top.ne)
      exact False.elim (hwu hwu')
  · intro hC q
    rcases toMetricGraph_point_cases G q with ⟨v, rfl⟩ | ⟨u, v, hadj, t, ht, rfl⟩
    · obtain ⟨w, hadj⟩ := hnoiso v
      rcases hC hadj with hv | hw
      · exact ⟨.vertex v, ⟨v, hv, rfl⟩, by simp⟩
      · refine ⟨.vertex w, ⟨w, hw, rfl⟩, ?_⟩
        rw [MetricGraph.mem_closedBall_iff, pathEDist_toMetricGraph_vertex,
          G.edist_eq_one_iff_adj.mpr hadj.symm]
        simp
    · rcases hC hadj with hu | hv
      · refine ⟨.vertex u, ⟨u, hu, rfl⟩, ?_⟩
        rw [MetricGraph.mem_closedBall_iff]
        have hle : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1.le]; exact ht.2.le
        simpa [toMetricGraphEdge_zero G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 0 t).trans (ENNReal.ofReal_le_ofReal hle)
      · refine ⟨.vertex v, ⟨v, hv, rfl⟩, ?_⟩
        rw [MetricGraph.mem_closedBall_iff]
        have hle : |t - 1| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
          exact sub_le_self 1 ht.1.le
        simpa [toMetricGraphEdge_one G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 1 t).trans (ENNReal.ofReal_le_ofReal hle)

/-- `G` is `c`-colourable if and only if assigning colours to the vertex-centered `(1 / 2)`-balls
`Set.range _root_.MetricGraph.Point.vertex` defines a valid `(1 / 2, c)`-colouring of
`toMetricGraph G`. -/
theorem isRCColorable_half_vertex_iff (c : ℕ) :
    G.Colorable c ↔
      ∃ f : (toMetricGraph G).Point → Fin c,
        MetricGraph.IsRCColoring (toMetricGraph G) (1 / 2) c
          (Set.range _root_.MetricGraph.Point.vertex) f := by
  have hcov : MetricGraph.IsRCover (toMetricGraph G) (1 / 2)
      (Set.range _root_.MetricGraph.Point.vertex) := by
    rw [MetricGraph.isRCover_def]
    intro q
    rcases toMetricGraph_point_cases G q with ⟨v, rfl⟩ | ⟨u, v, hadj, t, ht, rfl⟩
    · exact ⟨.vertex v, ⟨v, rfl⟩, MetricGraph.mem_closedBall_self (toMetricGraph G) _ (by norm_num)⟩
    · rcases le_total t (1 / 2) with ht12 | ht12
      · refine ⟨.vertex u, ⟨u, rfl⟩, ?_⟩
        rw [MetricGraph.mem_closedBall_iff]
        have hle : |t - 0| ≤ 1 / 2 := by rw [sub_zero, abs_of_nonneg ht.1.le]; exact ht12
        simpa [toMetricGraphEdge_zero G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 0 t).trans (ENNReal.ofReal_le_ofReal hle)
      · refine ⟨.vertex v, ⟨v, rfl⟩, ?_⟩
        rw [MetricGraph.mem_closedBall_iff]
        have hle : |t - 1| ≤ 1 / 2 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]; linarith
        simpa [toMetricGraphEdge_one G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 1 t).trans (ENNReal.ofReal_le_ofReal hle)
  constructor
  · rintro ⟨col⟩
    refine ⟨fun p ↦ p.casesOn col (fun e _ ↦ col ((toMetricGraph G).src e))
      (fun r _ ↦ Empty.elim r),
      MetricGraph.isRCColoring_of_pairwiseDisjoint_fibers hcov ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv ⟨z, hzu, hzv⟩
    have huv' : u ≠ v := fun h ↦ huv (congrArg _root_.MetricGraph.Point.vertex h)
    rw [MetricGraph.mem_closedBall_iff] at hzu hzv
    have htri : MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (.vertex v) ≤ 1 := by
      calc MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (.vertex v)
          ≤ MetricGraph.pathEDist (toMetricGraph G) (.vertex u) z +
              MetricGraph.pathEDist (toMetricGraph G) z (.vertex v) :=
            MetricGraph.pathEDist_triangle (toMetricGraph G) _ z _
        _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
            rw [MetricGraph.pathEDist_comm (toMetricGraph G) z (.vertex v)]
            exact add_le_add hzu hzv
        _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [pathEDist_toMetricGraph_vertex] at htri
    have hlt2 : G.edist u v < 2 := lt_of_le_of_lt (by exact_mod_cast htri) (by norm_num)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt2.ne_top
    rw [← hd] at hlt2
    have hd2 : d < 2 := Nat.cast_lt.mp hlt2
    interval_cases d
    · exact False.elim (huv' (G.edist_eq_zero_iff.mp hd.symm))
    · exact col.valid (G.edist_eq_one_iff_adj.mp (by simpa using hd.symm))
  · rintro ⟨f, hcol⟩
    rw [MetricGraph.isRCColoring_def] at hcol
    obtain ⟨_, hprop⟩ := hcol
    refine ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ f (.vertex v)) fun {u v} hadj ↦ ?_⟩
    refine hprop (.vertex u) ⟨u, rfl⟩ (.vertex v) ⟨v, rfl⟩ ?_ ?_
    · intro heq
      have hu_mem :
          _root_.MetricGraph.Point.vertex u ∈
            MetricGraph.closedBall (toMetricGraph G) (.vertex v) (1 / 2) := by
        rw [← heq]
        exact MetricGraph.mem_closedBall_self (toMetricGraph G) _ (by norm_num)
      rw [MetricGraph.mem_closedBall_iff, pathEDist_toMetricGraph_vertex,
        G.edist_eq_one_iff_adj.mpr hadj.symm] at hu_mem
      have h1 : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
        (by simp at hu_mem)
      linarith
    · refine ⟨toMetricGraphEdge G hadj (1 / 2), ?_, ?_⟩
      · rw [MetricGraph.mem_closedBall_iff]
        have hle : |1 / 2 - (0 : ℝ)| ≤ 1 / 2 := by norm_num
        simpa [toMetricGraphEdge_zero G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 0 (1 / 2)).trans (ENNReal.ofReal_le_ofReal hle)
      · rw [MetricGraph.mem_closedBall_iff]
        have hle : |1 / 2 - (1 : ℝ)| ≤ 1 / 2 := by norm_num
        simpa [toMetricGraphEdge_one G hadj] using
          (pathEDist_toMetricGraphEdge_le G hadj 1 (1 / 2)).trans (ENNReal.ofReal_le_ofReal hle)

end DiscreteEquivalences

section CombinatorialBrambles

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- Point set in `toMetricGraph G` realized by a combinatorial subgraph `T : G.Subgraph`,
consisting of all vertices of `T` together with all closed unit edges of `T`. -/
noncomputable def subgraphPoints (T : G.Subgraph) : Set (toMetricGraph G).Point :=
  (_root_.MetricGraph.Point.vertex '' T.verts) ∪
    ⋃ (u : V) (v : V) (h : T.Adj u v), toMetricGraphEdge G h.adj_sub '' Set.Icc 0 1

/-- Definitional expansion of `PaperLib.SimpleGraph.subgraphPoints`. -/
lemma subgraphPoints_def (T : G.Subgraph) :
    subgraphPoints G T =
      (_root_.MetricGraph.Point.vertex '' T.verts) ∪
        ⋃ (u : V) (v : V) (h : T.Adj u v), toMetricGraphEdge G h.adj_sub '' Set.Icc 0 1 := by
  unfold subgraphPoints; rfl

/-- Every vertex of `T` lies in `subgraphPoints G T`. -/
@[simp]
lemma vertex_mem_subgraphPoints {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    _root_.MetricGraph.Point.vertex v ∈ subgraphPoints G T := by
  rw [subgraphPoints_def]
  exact Or.inl ⟨v, hv, rfl⟩

/-- A combinatorial `r`-bramble in `toMetricGraph G` is a family `ℬ : Set G.Subgraph` of tree
subgraphs of `G` whose realizations `subgraphPoints G T` are pairwise at distance at most `r`. -/
def IsCombRBramble (r : ℝ) (ℬ : Set G.Subgraph) : Prop :=
  (∀ T ∈ ℬ, T.coe.IsTree) ∧
    ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ,
      ∃ p ∈ subgraphPoints G T₁, ∃ q ∈ subgraphPoints G T₂,
        MetricGraph.pathEDist (toMetricGraph G) p q ≤ ENNReal.ofReal r

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCombRBramble`. -/
lemma isCombRBramble_def (r : ℝ) (ℬ : Set G.Subgraph) :
    IsCombRBramble G r ℬ =
      ((∀ T ∈ ℬ, T.coe.IsTree) ∧
        ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ,
          ∃ p ∈ subgraphPoints G T₁, ∃ q ∈ subgraphPoints G T₂,
            MetricGraph.pathEDist (toMetricGraph G) p q ≤ ENNReal.ofReal r) := by
  unfold IsCombRBramble; rfl

/-- The combinatorial `r`-bramble number of `toMetricGraph G`. -/
noncomputable def combRBrambleNum (r : ℝ) : ℕ∞ :=
  ⨆ (ℬ : Set G.Subgraph) (_ : IsCombRBramble G r ℬ),
    MetricGraph.brambleOrder (subgraphPoints G '' ℬ)

/-- Definitional expansion of `PaperLib.SimpleGraph.combRBrambleNum`. -/
lemma combRBrambleNum_def (r : ℝ) :
    combRBrambleNum G r =
      ⨆ (ℬ : Set G.Subgraph) (_ : IsCombRBramble G r ℬ),
        MetricGraph.brambleOrder (subgraphPoints G '' ℬ) := by
  unfold combRBrambleNum; rfl

/-- Every combinatorial `r`-bramble in `toMetricGraph G` is hit by the vertex set
`Set.range _root_.MetricGraph.Point.vertex`, so `combRBrambleNum G r ≤ ENat.card V`. -/
theorem combRBrambleNum_le_card (r : ℝ) : combRBrambleNum G r ≤ ENat.card V := by
  rw [combRBrambleNum_def, iSup₂_le_iff]
  intro ℬ hℬ
  rw [isCombRBramble_def] at hℬ
  have hhit : MetricGraph.IsBrambleHittingSet (subgraphPoints G '' ℬ)
      (Set.range _root_.MetricGraph.Point.vertex) := by
    rw [MetricGraph.isBrambleHittingSet_def]
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨⟨v, hv⟩⟩ := (hℬ.1 T hT).nonempty
    exact ⟨.vertex v, ⟨v, rfl⟩, vertex_mem_subgraphPoints G hv⟩
  refine hhit.brambleOrder_le.trans ?_
  rw [← Set.image_univ]
  exact (Set.encard_image_le _ Set.univ).trans (by simp [Set.encard_univ])

end CombinatorialBrambles

section OpenConjectures

/-- **Complete Continuous Chromatic Conjecture** (Grigoriev–Faulkner 2025, Section 3.3):
for every `n : ℕ`, the `(1 / 2)`-chromatic number of the continuous complete graph
`toMetricGraph (completeGraph (Fin n))` equals `⌈(n : ℝ) / 2⌉₊`. -/
def ContinuousCompleteChromaticConjecture : Prop :=
  ∀ n : ℕ, MetricGraph.rChromaticNum (toMetricGraph (_root_.SimpleGraph.completeGraph (Fin n)))
    (1 / 2) = ⌈(n : ℝ) / 2⌉₊

/-- Definitional expansion of `PaperLib.SimpleGraph.ContinuousCompleteChromaticConjecture`. -/
lemma continuousCompleteChromaticConjecture_def :
    ContinuousCompleteChromaticConjecture =
      (∀ n : ℕ,
        MetricGraph.rChromaticNum (toMetricGraph (_root_.SimpleGraph.completeGraph (Fin n)))
          (1 / 2) = ⌈(n : ℝ) / 2⌉₊) := by
  unfold ContinuousCompleteChromaticConjecture; rfl

universe u

/-- **Planar Continuous 3-Colourability Conjecture** (Grigoriev–Faulkner 2025, Section 3.3):
every finite topologically planar simple graph `G` admits a `(1 / 2, 3)`-colouring of its
continuous realization `toMetricGraph G`, i.e.,
  `MetricGraph.rChromaticNum (toMetricGraph G) (1 / 2) ≤ 3`. -/
def ContinuousPlanarThreeColorConjecture : Prop :=
  ∀ {V : Type u} [Finite V] (G : _root_.SimpleGraph V),
    _root_.SimpleGraph.IsTopologicallyPlanar G →
      MetricGraph.rChromaticNum (toMetricGraph G) (1 / 2) ≤ 3

/-- Definitional expansion of `PaperLib.SimpleGraph.ContinuousPlanarThreeColorConjecture`. -/
lemma continuousPlanarThreeColorConjecture_def :
    ContinuousPlanarThreeColorConjecture.{u} =
      (∀ {V : Type u} [Finite V] (G : _root_.SimpleGraph V),
        _root_.SimpleGraph.IsTopologicallyPlanar G →
          MetricGraph.rChromaticNum (toMetricGraph G) (1 / 2) ≤ 3) := by
  unfold ContinuousPlanarThreeColorConjecture; rfl

/-- **Continuous 1-Cover Relaxation Gap Conjecture**: for every finite simple graph `G` without
isolated vertices, the discrete vertex cover number is at most twice the continuous `1`-cover
number: `G.vertexCoverNum ≤ 2 * MetricGraph.rCoverNum (toMetricGraph G) 1`. -/
def ContinuousVertexCoverGapConjecture : Prop :=
  ∀ {V : Type u} [Finite V] (G : _root_.SimpleGraph V),
    (∀ v : V, ∃ w : V, G.Adj v w) →
      G.vertexCoverNum ≤ 2 * MetricGraph.rCoverNum (toMetricGraph G) 1

/-- Definitional expansion of `PaperLib.SimpleGraph.ContinuousVertexCoverGapConjecture`. -/
lemma continuousVertexCoverGapConjecture_def :
    ContinuousVertexCoverGapConjecture.{u} =
      (∀ {V : Type u} [Finite V] (G : _root_.SimpleGraph V),
        (∀ v : V, ∃ w : V, G.Adj v w) →
          G.vertexCoverNum ≤ 2 * MetricGraph.rCoverNum (toMetricGraph G) 1) := by
  unfold ContinuousVertexCoverGapConjecture; rfl

end OpenConjectures

end SimpleGraph

end PaperLib
