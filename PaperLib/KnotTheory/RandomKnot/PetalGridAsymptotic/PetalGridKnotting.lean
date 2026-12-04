/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Grid.Legendrian
public import PaperLib.KnotTheory.RandomKnot.PetalGridAsymptotic.PetalKnotProbability
public import Mathlib.Combinatorics.Derangements.Exponential
public import TauCeti.KnotTheory.Grid.Diagram.Components
public import TauCeti.KnotTheory.Grid.Diagram.Crossings
public import TauCeti.KnotTheory.Grid.Move.Unknot

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Grid.Move.Components
import TauCeti.KnotTheory.Grid.Move.Tau
import TauCeti.KnotTheory.Grid.Rotation
import TauCeti.KnotTheory.Grid.Stabilization.Basic
import TauCeti.KnotTheory.Grid.TorusLink.Basic
import TauCeti.KnotTheory.Grid.Unknot.Basic

/-!
# Random Planar Grid Diagrams, Petal Knotting Concentration, and Exponential Decay

This module develops the exact derangement combinatorics and asymptotic density of planar grid
diagrams on the canonical carrier `TauCeti.GridDiagram` (including the subfactorial enumeration
`gridDiagram_card_eq_numDerangements` and exact base counts `gridDiagram_card_zero`,
`gridDiagram_card_one`, `gridDiagram_card_two`, `gridDiagram_card_three`,
`gridDiagram_card_four`, and `gridDiagram_card_five`), crossing-count mirror invariance on top of
the canonical upstream `TauCeti.GridDiagram.writhe` / `crossings` API, explicit canonical knot
witnesses (`rightTrefoilGrid`, `figureEightGrid`, and stabilized trefoil diagrams `trefoilGridAt n`
at every grid index `n ≥ 5`), general-`n` nontriviality and Chebyshev concentration for random
petal band-sum chains, Cramér–Chernoff exponential decay of `chainVassilievC2 ≤ 0` for all
`n ≥ 2`, and Frisch–Wasserman–Delbrück / Kesten pattern exponential decay of unknotting
probabilities on uniform random grid chains.

All proofs rely solely on standard Lean axioms.
-/

namespace PaperLib.KnotTheory.RandomKnot

public section

/-! ### Section 1: Derangement Bijection and Enumeration of `TauCeti.GridDiagram` -/

/-- Canonical bijection between `n × n` grid diagrams and pairs `(σ, τ)` of a column-to-row
`X`-marking permutation `σ ∈ Sₙ` and a derangement `τ = G.componentPerm ∈ derangements (Fin n)`. -/
def gridDiagramEquivDerangements (n : ℕ) :
    TauCeti.GridDiagram n ≃ Equiv.Perm (Fin n) × derangements (Fin n) where
  toFun G :=
    (G.X.toPerm, ⟨G.componentPerm, fun c => G.componentPerm_apply_ne_self c⟩)
  invFun p :=
    { O := ⟨p.1 * p.2.1⟩
      X := ⟨p.1⟩
      disjoint := fun c h => by
        have h1 : p.1 (p.2.1 c) = p.1 c := h
        exact p.2.2 c (p.1.injective h1) }
  left_inv G := by
    apply TauCeti.GridDiagram.ext
    · apply TauCeti.GridState.ext
      intro c
      dsimp only
      rw [TauCeti.GridDiagram.componentPerm_def]
      simp
    · rfl
  right_inv p := by
    rcases p with ⟨σ, ⟨τ, hτ⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp only
      rw [TauCeti.GridDiagram.componentPerm_def]
      simp

@[simp]
theorem gridDiagramEquivDerangements_apply_fst {n : ℕ} (G : TauCeti.GridDiagram n) :
    (gridDiagramEquivDerangements n G).1 = G.X.toPerm := by rfl

@[simp]
theorem gridDiagramEquivDerangements_apply_snd_coe {n : ℕ} (G : TauCeti.GridDiagram n) :
    ((gridDiagramEquivDerangements n G).2 : Equiv.Perm (Fin n)) = G.componentPerm := by rfl

/-- A grid diagram represents a single-component knot if and only if its derangement coordinate
under `gridDiagramEquivDerangements` is a single cycle. -/
theorem gridDiagramEquivDerangements_isKnot_iff {n : ℕ} (G : TauCeti.GridDiagram n) :
    G.IsKnot ↔ ((gridDiagramEquivDerangements n G).2 : Equiv.Perm (Fin n)).IsCycle := by
  rw [gridDiagramEquivDerangements_apply_snd_coe,
    TauCeti.GridDiagram.isKnot_iff_componentPerm_isCycle]

/-- Scoped decidable equality on `TauCeti.GridDiagram n` via `gridDiagramEquivDerangements`. -/
scoped instance instDecidableEqGridDiagram (n : ℕ) : DecidableEq (TauCeti.GridDiagram n) :=
  (gridDiagramEquivDerangements n).decidableEq

/-- Scoped finite type instance on `TauCeti.GridDiagram n` via `gridDiagramEquivDerangements`. -/
scoped instance instFintypeGridDiagram (n : ℕ) : Fintype (TauCeti.GridDiagram n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × derangements (Fin n))
    (gridDiagramEquivDerangements n).symm

/-- Exact enumeration formula for `n × n` planar grid diagrams:
`|GridDiagram n| = n! * |derangements (Fin n)|`. -/
theorem gridDiagram_card (n : ℕ) :
    Fintype.card (TauCeti.GridDiagram n) = n.factorial * Fintype.card (derangements (Fin n)) := by
  rw [Fintype.card_congr (gridDiagramEquivDerangements n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin]

/-- Exact enumeration formula in terms of the subfactorial `numDerangements n`. -/
theorem gridDiagram_card_eq_numDerangements (n : ℕ) :
    Fintype.card (TauCeti.GridDiagram n) = n.factorial * numDerangements n := by
  rw [gridDiagram_card, card_derangements_fin_eq_numDerangements]

/-- There is exactly `1` empty `0 × 0` grid diagram. -/
theorem gridDiagram_card_zero : Fintype.card (TauCeti.GridDiagram 0) = 1 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- There are `0` grid diagrams of size `1`. -/
theorem gridDiagram_card_one : Fintype.card (TauCeti.GridDiagram 1) = 0 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- There are `2` grid diagrams of size `2`. -/
theorem gridDiagram_card_two : Fintype.card (TauCeti.GridDiagram 2) = 2 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- There are `12` grid diagrams of size `3`. -/
theorem gridDiagram_card_three : Fintype.card (TauCeti.GridDiagram 3) = 12 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- There are `216` grid diagrams of size `4`. -/
theorem gridDiagram_card_four : Fintype.card (TauCeti.GridDiagram 4) = 216 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- There are `5280` grid diagrams of size `5`. -/
theorem gridDiagram_card_five : Fintype.card (TauCeti.GridDiagram 5) = 5280 := by
  rw [gridDiagram_card_eq_numDerangements]; decide

/-- For every `n ≥ 2`, `numDerangements n` is strictly positive. -/
theorem numDerangements_pos {n : ℕ} (hn : 2 ≤ n) : 0 < numDerangements n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ m =>
      rw [numDerangements_add_two]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ ih)

/-- For every `n ≥ 2`, there is at least one `n × n` grid diagram. -/
theorem gridDiagram_card_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Fintype.card (TauCeti.GridDiagram n) := by
  rw [gridDiagram_card_eq_numDerangements]
  exact Nat.mul_pos (Nat.factorial_pos n) (numDerangements_pos hn)

/-- Asymptotic derangement density of planar grid diagrams among all `(n!)²` pairs of
permutations: `|GridDiagram n| / (n!)² → e⁻¹` as `n → ∞`. -/
theorem gridDiagram_card_div_sq_factorial_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (Fintype.card (TauCeti.GridDiagram n) : ℝ) / ((n.factorial : ℝ) ^ 2))
      Filter.atTop (nhds (Real.exp (-1))) := by
  have heq :
      (fun n : ℕ => (Fintype.card (TauCeti.GridDiagram n) : ℝ) / ((n.factorial : ℝ) ^ 2)) =
      (fun n : ℕ => (numDerangements n : ℝ) / (n.factorial : ℝ)) := by
    funext n
    rw [gridDiagram_card_eq_numDerangements, Nat.cast_mul, sq]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hf]
  rw [heq]
  exact numDerangements_tendsto_inv_e

/-! ### Section 2: Mirror Crossing Count, Canonical Grid Witnesses, and Stabilized Trefoils -/

/-- Mirror reflection of an `n × n` grid diagram by reversing the row ordering. -/
def gridMirror {n : ℕ} (G : TauCeti.GridDiagram n) : TauCeti.GridDiagram n :=
  G.relabelRows Fin.revPerm

theorem gridMirror_def {n : ℕ} (G : TauCeti.GridDiagram n) :
    gridMirror G = G.relabelRows Fin.revPerm := by rfl

private theorem gridMirror_O_transpose {n : ℕ} (G : TauCeti.GridDiagram n) (r : Fin n) :
    (gridMirror G).O.transpose r = G.O.transpose r.rev := by
  change ((G.relabelRows Fin.revPerm).O.toPerm.symm) r = G.O.toPerm.symm r.rev
  simp [TauCeti.GridDiagram.relabelRows, TauCeti.GridState.relabelRows]

private theorem gridMirror_X_transpose {n : ℕ} (G : TauCeti.GridDiagram n) (r : Fin n) :
    (gridMirror G).X.transpose r = G.X.transpose r.rev := by
  change ((G.relabelRows Fin.revPerm).X.toPerm.symm) r = G.X.toPerm.symm r.rev
  simp [TauCeti.GridDiagram.relabelRows, TauCeti.GridState.relabelRows]

private theorem rev_between_iff {n : ℕ} {a b r : Fin n} (hab : a ≠ b) :
    (min a.rev b.rev < r.rev ∧ r.rev < max a.rev b.rev) ↔ (min a b < r ∧ r < max a b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hlt' : b.rev < a.rev := Fin.rev_lt_rev.mpr hlt
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
      min_eq_right (le_of_lt hlt'), max_eq_left (le_of_lt hlt'),
      Fin.rev_lt_rev, Fin.rev_lt_rev, and_comm]
  · have hgt' : a.rev < b.rev := Fin.rev_lt_rev.mpr hgt
    rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
      min_eq_left (le_of_lt hgt'), max_eq_right (le_of_lt hgt'),
      Fin.rev_lt_rev, Fin.rev_lt_rev, and_comm]

private theorem mem_crossings_gridMirror {n : ℕ} (G : TauCeti.GridDiagram n)
    (p : Fin n × Fin n) :
    (p.1, p.2.rev) ∈ (gridMirror G).crossings ↔ p ∈ G.crossings := by
  rw [TauCeti.GridDiagram.mem_crossings, TauCeti.GridDiagram.mem_crossings,
    TauCeti.GridDiagram.isCrossing_iff_lt, TauCeti.GridDiagram.isCrossing_iff_lt]
  rcases p with ⟨c, r⟩
  simp only [gridMirror_O_transpose, gridMirror_X_transpose, Fin.rev_rev]
  change (min (G.O c).rev (G.X c).rev < r.rev ∧ r.rev < max (G.O c).rev (G.X c).rev) ∧ _ ↔ _
  rw [rev_between_iff (G.disjoint c)]

/-- Row-reversal mirror reflection preserves the planar crossing count `G.crossings.card`. -/
theorem card_crossings_gridMirror {n : ℕ} (G : TauCeti.GridDiagram n) :
    (gridMirror G).crossings.card = G.crossings.card := by
  refine Finset.card_bij (fun p _ => (p.1, p.2.rev))
    (fun p hp => (mem_crossings_gridMirror G (p.1, p.2.rev)).mp (by simpa using hp))
    (fun p _ q _ h => by
      rcases p with ⟨c₁, r₁⟩; rcases q with ⟨c₂, r₂⟩
      simp only [Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    (fun q hq => ⟨(q.1, q.2.rev), (mem_crossings_gridMirror G q).mpr hq, by simp⟩)

/-- Canonical `5 × 5` grid diagram of the right-handed trefoil, obtained by row-reversal mirror
reflection of `TauCeti.GridDiagram.torusLink 1 2`. -/
def rightTrefoilGrid : TauCeti.GridDiagram 5 :=
  gridMirror (TauCeti.GridDiagram.torusLink 1 2)

theorem isKnot_rightTrefoilGrid : rightTrefoilGrid.IsKnot :=
  (TauCeti.GridDiagram.isKnot_relabelRows (TauCeti.GridDiagram.torusLink 1 2) Fin.revPerm).mpr
    TauCeti.GridDiagram.isKnot_torusLink_one_two

private theorem torusLink_one_two_O_apply (c : Fin 5) :
    (TauCeti.GridDiagram.torusLink 1 2).O c = c :=
  TauCeti.GridDiagram.torusLink_O_apply 1 2 c

private theorem torusLink_one_two_X_val (c : Fin 5) :
    ((TauCeti.GridDiagram.torusLink 1 2).X c : ℕ) = (c.1 + 3) % 5 :=
  TauCeti.GridDiagram.torusLink_X_val 1 2 c

private theorem torusLink_one_two_O_transpose (r : Fin 5) :
    (TauCeti.GridDiagram.torusLink 1 2).O.transpose r = r := by
  change (TauCeti.GridDiagram.torusLink 1 2).O.toPerm.symm r = r
  exact (TauCeti.GridDiagram.torusLink 1 2).O.toPerm.symm_apply_eq.mpr
    (torusLink_one_two_O_apply r).symm

private theorem torusLink_one_two_X_transpose_val (r : Fin 5) :
    ((TauCeti.GridDiagram.torusLink 1 2).X.transpose r : ℕ) = (r.1 + 2) % 5 := by
  have h : (TauCeti.GridDiagram.torusLink 1 2).X ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ = r := by
    apply Fin.ext; rw [torusLink_one_two_X_val]; dsimp only; omega
  have h2 : (TauCeti.GridDiagram.torusLink 1 2).X.transpose r =
      ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := by
    change (TauCeti.GridDiagram.torusLink 1 2).X.toPerm.symm r = _
    exact (TauCeti.GridDiagram.torusLink 1 2).X.toPerm.symm_apply_eq.mpr h.symm
  rw [h2]

private theorem torusLink_one_two_crossings_eq :
    (TauCeti.GridDiagram.torusLink 1 2).crossings = {((1 : Fin 5), (3 : Fin 5)),
      ((2 : Fin 5), (1 : Fin 5)), ((3 : Fin 5), (2 : Fin 5))} := by
  ext ⟨c, r⟩
  rw [TauCeti.GridDiagram.mem_crossings, TauCeti.GridDiagram.isCrossing_iff_lt]
  have hO := torusLink_one_two_O_apply c
  have hX' : (TauCeti.GridDiagram.torusLink 1 2).X c = ⟨(c.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (torusLink_one_two_X_val c)
  have hOt := torusLink_one_two_O_transpose r
  have hXt' : (TauCeti.GridDiagram.torusLink 1 2).X.transpose r =
      ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (torusLink_one_two_X_transpose_val r)
  rw [hO, hX', hOt, hXt']
  fin_cases c <;> fin_cases r <;> decide

private theorem torusLink_one_two_crossingSign_neg (p : Fin 5 × Fin 5)
    (hp : p ∈ ({((1 : Fin 5), (3 : Fin 5)), ((2 : Fin 5), (1 : Fin 5)),
      ((3 : Fin 5), (2 : Fin 5))} : Finset (Fin 5 × Fin 5))) :
    (TauCeti.GridDiagram.torusLink 1 2).crossingSign p = -1 := by
  rw [TauCeti.GridDiagram.crossingSign_eq_neg_one_iff]
  have hO := torusLink_one_two_O_apply p.1
  have hX' : (TauCeti.GridDiagram.torusLink 1 2).X p.1 =
      ⟨(p.1.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext (torusLink_one_two_X_val p.1)
  have hOt := torusLink_one_two_O_transpose p.2
  have hXt' : (TauCeti.GridDiagram.torusLink 1 2).X.transpose p.2 =
      ⟨(p.2.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext (torusLink_one_two_X_transpose_val p.2)
  rw [hO, hX', hOt, hXt']
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

private theorem torusLink_one_two_writhe : (TauCeti.GridDiagram.torusLink 1 2).writhe = -3 := by
  rw [TauCeti.GridDiagram.writhe_def, torusLink_one_two_crossings_eq]
  have hsum :
      ∑ p ∈ ({((1 : Fin 5), (3 : Fin 5)), ((2 : Fin 5), (1 : Fin 5)),
        ((3 : Fin 5), (2 : Fin 5))} : Finset (Fin 5 × Fin 5)),
        ((TauCeti.GridDiagram.torusLink 1 2).crossingSign p : ℤ) =
      ∑ _p ∈ ({((1 : Fin 5), (3 : Fin 5)), ((2 : Fin 5), (1 : Fin 5)),
        ((3 : Fin 5), (2 : Fin 5))} : Finset (Fin 5 × Fin 5)), (-1 : ℤ) :=
    Finset.sum_congr rfl fun p hp => by rw [torusLink_one_two_crossingSign_neg p hp]; rfl
  rw [hsum]; decide

/-- The `5 × 5` right-handed trefoil grid diagram has exactly `3` planar crossings. -/
theorem card_crossings_rightTrefoilGrid : rightTrefoilGrid.crossings.card = 3 := by
  rw [rightTrefoilGrid, card_crossings_gridMirror, torusLink_one_two_crossings_eq]; decide

/-- The `5 × 5` right-handed trefoil grid diagram has canonical planar writhe `+3`. -/
theorem writhe_rightTrefoilGrid : rightTrefoilGrid.writhe = 3 := by
  rw [rightTrefoilGrid, gridMirror_def, TauCeti.GridDiagram.writhe_relabelRows_revPerm,
    torusLink_one_two_writhe]
  ring

private def fig8OPerm : Equiv.Perm (Fin 6) where
  toFun := ![(1 : Fin 6), 0, 2, 3, 5, 4]
  invFun := ![(1 : Fin 6), 0, 2, 3, 5, 4]
  left_inv := by decide
  right_inv := by decide

private def fig8XPerm : Equiv.Perm (Fin 6) where
  toFun := ![(5 : Fin 6), 3, 4, 1, 2, 0]
  invFun := ![(5 : Fin 6), 3, 4, 1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- Canonical self-transpose, self-rotate `6 × 6` grid diagram of the figure-eight knot `4₁`
with `4` alternating crossings (`2` positive, `2` negative) and writhe `0`. -/
def figureEightGrid : TauCeti.GridDiagram 6 where
  O := ⟨fig8OPerm⟩
  X := ⟨fig8XPerm⟩
  disjoint := by decide

theorem figureEightGrid_transpose : figureEightGrid.transpose = figureEightGrid := by
  apply TauCeti.GridDiagram.ext
  · apply TauCeti.GridState.ext; intro c
    change fig8OPerm.symm c = fig8OPerm c; fin_cases c <;> decide
  · apply TauCeti.GridState.ext; intro c
    change fig8XPerm.symm c = fig8XPerm c; fin_cases c <;> decide

theorem figureEightGrid_rotate : figureEightGrid.rotate = figureEightGrid := by
  apply TauCeti.GridDiagram.ext
  · apply TauCeti.GridState.ext; intro c
    change (fig8OPerm c.rev).rev = fig8OPerm c; fin_cases c <;> decide
  · apply TauCeti.GridState.ext; intro c
    change (fig8XPerm c.rev).rev = fig8XPerm c; fin_cases c <;> decide

private theorem figureEightGrid_componentPerm_eq :
    figureEightGrid.componentPerm = fig8XPerm⁻¹ * fig8OPerm :=
  TauCeti.GridDiagram.componentPerm_def figureEightGrid

/-- The `6 × 6` figure-eight grid diagram has a single knot component. -/
theorem isKnot_figureEightGrid : figureEightGrid.IsKnot := by
  rw [TauCeti.GridDiagram.isKnot_iff_componentPerm_isCycle, figureEightGrid_componentPerm_eq]
  have h0 : (fig8XPerm⁻¹ * fig8OPerm) 0 ≠ 0 := by decide
  rw [Equiv.Perm.isCycle_iff_sameCycle h0]
  intro y
  have hy : (fig8XPerm⁻¹ * fig8OPerm) y ≠ y := by fin_cases y <;> decide
  refine ⟨fun _ => hy, fun _ => ?_⟩
  fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩

private theorem figureEightGrid_crossings_eq :
    figureEightGrid.crossings = {((1 : Fin 6), (1 : Fin 6)), ((2 : Fin 6), (3 : Fin 6)),
      ((3 : Fin 6), (2 : Fin 6)), ((4 : Fin 6), (4 : Fin 6))} := by
  ext ⟨c, r⟩
  rw [TauCeti.GridDiagram.mem_crossings, TauCeti.GridDiagram.isCrossing_iff_lt]
  change (min (fig8OPerm c) (fig8XPerm c) < r ∧ r < max (fig8OPerm c) (fig8XPerm c)) ∧
    (min (fig8OPerm.symm r) (fig8XPerm.symm r) < c ∧
      c < max (fig8OPerm.symm r) (fig8XPerm.symm r)) ↔ _
  fin_cases c <;> fin_cases r <;> decide

/-- The `6 × 6` figure-eight grid diagram has exactly `4` planar crossings. -/
theorem card_crossings_figureEightGrid : figureEightGrid.crossings.card = 4 := by
  rw [figureEightGrid_crossings_eq]; decide

/-- The `6 × 6` figure-eight grid diagram has canonical planar writhe `0`. -/
theorem writhe_figureEightGrid : figureEightGrid.writhe = 0 := by
  rw [TauCeti.GridDiagram.writhe_def, figureEightGrid_crossings_eq]
  have h11 : figureEightGrid.crossingSign (1, 1) = 1 := by
    rw [TauCeti.GridDiagram.crossingSign_eq_one_iff]; decide
  have h23 : figureEightGrid.crossingSign (2, 3) = -1 := by
    rw [TauCeti.GridDiagram.crossingSign_eq_neg_one_iff]; decide
  have h32 : figureEightGrid.crossingSign (3, 2) = -1 := by
    rw [TauCeti.GridDiagram.crossingSign_eq_neg_one_iff]; decide
  have h44 : figureEightGrid.crossingSign (4, 4) = 1 := by
    rw [TauCeti.GridDiagram.crossingSign_eq_one_iff]; decide
  have hn1 : ((1 : Fin 6), (1 : Fin 6)) ∉
      ({((2 : Fin 6), (3 : Fin 6)), ((3 : Fin 6), (2 : Fin 6)),
        ((4 : Fin 6), (4 : Fin 6))} : Finset (Fin 6 × Fin 6)) := by decide
  have hn2 : ((2 : Fin 6), (3 : Fin 6)) ∉
      ({((3 : Fin 6), (2 : Fin 6)),
        ((4 : Fin 6), (4 : Fin 6))} : Finset (Fin 6 × Fin 6)) := by decide
  have hn3 : ((3 : Fin 6), (2 : Fin 6)) ∉
      ({((4 : Fin 6), (4 : Fin 6))} : Finset (Fin 6 × Fin 6)) := by decide
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton,
    h11, h23, h32, h44]
  decide

/-- Single canonical `X`-stabilization step increasing grid index from `k + 1` to `k + 2`
while preserving the grid link type. -/
def stabilizeGridStep {k : ℕ} (G : TauCeti.GridDiagram (k + 1)) :
    TauCeti.GridDiagram (k + 1 + 1) :=
  G.stabilizeX (0 : Fin (k + 1)).castSucc (G.X 0).castSucc 0

/-- Iterated canonical `X`-stabilization adding `r` rows and columns. -/
def stabilizeGridIter {k : ℕ} (G : TauCeti.GridDiagram (k + 1)) :
    (r : ℕ) → TauCeti.GridDiagram (k + r + 1)
  | 0 => G
  | r + 1 => stabilizeGridStep (stabilizeGridIter G r)

theorem toGridLink_stabilizeGridStep {k : ℕ} (G : TauCeti.GridDiagram (k + 1)) :
    (stabilizeGridStep G).toGridLink = G.toGridLink := by
  have hstab : TauCeti.GridDiagram.IsStabilization G (stabilizeGridStep G) :=
    (TauCeti.GridDiagram.isStabilization_iff G _).mpr
      (Or.inr (G.isXStabilization_stabilizeX_castSucc 0))
  exact hstab.toGridLink_eq.symm

theorem toGridLink_stabilizeGridIter {k : ℕ} (G : TauCeti.GridDiagram (k + 1)) (r : ℕ) :
    (stabilizeGridIter G r).toGridLink = G.toGridLink := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stabilizeGridIter, toGridLink_stabilizeGridStep, ih]

/-- Canonical stabilized trefoil grid diagram of any grid index `n ≥ 5`, obtained by iterated
`X`-stabilization of `TauCeti.GridDiagram.torusLink 1 2`. -/
def trefoilGridAt (n : ℕ) (hn : 5 ≤ n) : TauCeti.GridDiagram n :=
  (stabilizeGridIter (TauCeti.GridDiagram.torusLink 1 2) (n - 5)).cast (by omega)

theorem toGridLink_trefoilGridAt (n : ℕ) (hn : 5 ≤ n) :
    (trefoilGridAt n hn).toGridLink = (TauCeti.GridDiagram.torusLink 1 2).toGridLink := by
  rw [trefoilGridAt, TauCeti.GridDiagram.toGridLink_cast, toGridLink_stabilizeGridIter]

theorem isKnot_trefoilGridAt (n : ℕ) (hn : 5 ≤ n) : (trefoilGridAt n hn).IsKnot := by
  rw [← TauCeti.GridLink.isKnot_toGridLink, toGridLink_trefoilGridAt,
    TauCeti.GridLink.isKnot_toGridLink]
  exact TauCeti.GridDiagram.isKnot_torusLink_one_two

theorem toGridLink_trefoilGridAt_ne_unknot (n : ℕ) (hn : 5 ≤ n) :
    (trefoilGridAt n hn).toGridLink ≠ TauCeti.GridLink.unknot := by
  rw [toGridLink_trefoilGridAt]
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : (TauCeti.GridDiagram.torusLink 1 2).toGridLink.IsKnot :=
    (TauCeti.GridLink.isKnot_toGridLink (TauCeti.GridDiagram.torusLink 1 2)).mpr
      TauCeti.GridDiagram.isKnot_torusLink_one_two
  have htau1 : hK.tau (ZMod 2) = -1 := by
    have ht := TauCeti.GridLink.tau_toGridLink_torusLink (K := ZMod 2) (p := 1) (q := 2) hK
    simpa only [Nat.reduceMul, Nat.reduceDiv, Nat.cast_one] using ht
  have htau0 : hK.tau (ZMod 2) = 0 := by
    generalize (TauCeti.GridDiagram.torusLink 1 2).toGridLink = L at h hK htau1
    subst h
    exact TauCeti.GridLink.tau_unknot (K := ZMod 2)
  omega

/-! ### Section 3: General-`n` Petal Nontriviality, Multi-Value Support, and Chebyshev -/

/-- Iterated trivial-pair stabilization is injective on order-`n` petal permutation knots. -/
theorem stabilizePetalIter_injective (n k : ℕ) :
    Function.Injective (fun K : PetalPermutationKnot n => stabilizePetalIter K k) := by
  induction k with
  | zero =>
    intro K₁ K₂ h
    simpa only [stabilizePetalIter_zero] using h
  | succ k ih =>
    intro K₁ K₂ h
    simp only [stabilizePetalIter_succ] at h
    exact ih (stabilizePetal_injective (n + k) h)

/-- For every `n ≥ 2`, at least `10` order-`n` petal permutation knots satisfy `c₂ = 1`
(obtained by iterated stabilization of the `10` trefoil diagrams in `S₅`). -/
theorem petalC2_eq_one_card_ge_ten (n : ℕ) (hn : 2 ≤ n) :
    10 ≤ (Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K = 1).card := by
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq petalVassilievC2_card_one_n_eq_two.symm
  | succ k hk ih =>
    let S := Finset.univ.filter fun K : PetalPermutationKnot k => petalVassilievC2 K = 1
    let T := Finset.univ.filter fun K : PetalPermutationKnot (k + 1) => petalVassilievC2 K = 1
    have hsub : S.image stabilizePetal ⊆ T := by
      intro K hK
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T] at hK ⊢
      rcases hK with ⟨K₀, hK₀, rfl⟩
      rw [petalVassilievC2_stabilizePetal, hK₀]
    calc 10 ≤ S.card := ih
      _ = (S.image stabilizePetal).card :=
          (Finset.card_image_of_injective S (stabilizePetal_injective k)).symm
      _ ≤ T.card := Finset.card_le_card hsub

/-- General-`n` petal nontriviality lower bound: for every `n ≥ 2`, the uniform probability that
`petalVassilievC2 K ≠ 0` is at least `10 / (2n + 1)!`. -/
theorem petalNonzeroC2_prob_ge_ten_div (n : ℕ) (hn : 2 ≤ n) :
    (10 : ℝ) / ((2 * n + 1).factorial : ℝ) ≤
      ((Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K ≠ 0).card : ℝ) /
        (Fintype.card (PetalPermutationKnot n) : ℝ) := by
  rw [petalPermutationKnot_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub :
      (Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K = 1) ⊆
      (Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K ≠ 0) := by
    intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    omega
  exact_mod_cast le_trans (petalC2_eq_one_card_ge_ten n hn) (Finset.card_le_card hsub)

/-- General-`n` petal nontriviality bound `P(c₂ ≠ 0) ≥ 1 / (2n + 1)!` for all `n ≥ 2`. -/
theorem petalNonzeroC2_prob_ge_inv_factorial (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) / ((2 * n + 1).factorial : ℝ) ≤
      ((Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K ≠ 0).card : ℝ) /
        (Fintype.card (PetalPermutationKnot n) : ℝ) := by
  refine le_trans ?_ (petalNonzeroC2_prob_ge_ten_div n hn)
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

/-- For every `n ≥ 2`, the uniform probability that `petalVassilievC2 K ≠ 0` is strictly
positive. -/
theorem petalNonzeroC2_prob_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < ((Finset.univ.filter fun K : PetalPermutationKnot n => petalVassilievC2 K ≠ 0).card : ℝ) /
      (Fintype.card (PetalPermutationKnot n) : ℝ) :=
  lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (petalNonzeroC2_prob_ge_inv_factorial n hn)

/-- Exact `S₅` probability `P(c₂ = 1) = 1 / 12`. -/
theorem petalC2_eq_one_prob_two :
    ((Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1).card : ℝ) /
      (Fintype.card (PetalPermutationKnot 2) : ℝ) = 1 / 12 := by
  rw [petalVassilievC2_card_one_n_eq_two, petalPermutationKnot_card]
  norm_num [Nat.factorial]

/-- Exact `S₅` nontriviality probability `P(c₂ ≠ 0) = 1 / 12`. -/
theorem petalNonzeroC2_prob_two :
    ((Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K ≠ 0).card : ℝ) /
      (Fintype.card (PetalPermutationKnot 2) : ℝ) = 1 / 12 := by
  have heq :
      (Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K ≠ 0) =
      (Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases petalVassilievC2_mem_zero_one_of_n_eq_two K with h | h <;> omega
  rw [heq, petalC2_eq_one_prob_two]

private theorem exists_petal_with_c2 {m : ℕ} (K₀ : PetalPermutationKnot m) (n : ℕ) (hn : m ≤ n) :
    ∃ K : PetalPermutationKnot n, petalVassilievC2 K = petalVassilievC2 K₀ := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨K₀, rfl⟩
  | succ k _ ih =>
    rcases ih with ⟨K, hK⟩
    exact ⟨stabilizePetal K, by rw [petalVassilievC2_stabilizePetal, hK]⟩

/-- For every `n ≥ 3`, `petalVassilievC2` realizes at least the four distinct values
`-1, 0, 1, 5` (via stabilized figure-eight, unknot, trefoil, and `(3, 4)` torus petal knots). -/
theorem petalVassilievC2_realizes_four_values (n : ℕ) (hn : 3 ≤ n) :
    ∃ K₀ K₁ K₂ K₃ : PetalPermutationKnot n,
      petalVassilievC2 K₀ = -1 ∧ petalVassilievC2 K₁ = 0 ∧
      petalVassilievC2 K₂ = 1 ∧ petalVassilievC2 K₃ = 5 := by
  rcases exists_petal_with_c2 figureEightPetal n hn with ⟨K₀, h₀⟩
  rcases exists_petal_with_c2 trefoilPetal n (by omega) with ⟨K₂, h₂⟩
  rcases exists_petal_with_c2 torus34Petal n hn with ⟨K₃, h₃⟩
  refine ⟨K₀, unknotPetal n, K₂, K₃, ?_, petalVassilievC2_unknotPetal n, ?_, ?_⟩
  · rw [h₀, petalVassilievC2_figureEightPetal]
  · rw [h₂, petalVassilievC2_trefoilPetal]
  · rw [h₃, petalVassilievC2_torus34Petal]

/-- For every `n ≥ 3`, the image of `petalVassilievC2` on `PetalPermutationKnot n` has
cardinality at least `4`. -/
theorem petalVassilievC2_image_card_ge_four (n : ℕ) (hn : 3 ≤ n) :
    4 ≤ (Finset.univ.image (@petalVassilievC2 n)).card := by
  rcases petalVassilievC2_realizes_four_values n hn with ⟨K₀, K₁, K₂, K₃, h₀, h₁, h₂, h₃⟩
  have hsub : ({(-1 : ℤ), 0, 1, 5} : Finset ℤ) ⊆ Finset.univ.image (@petalVassilievC2 n) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨K₀, h₀⟩
    · exact ⟨K₁, h₁⟩
    · exact ⟨K₂, h₂⟩
    · exact ⟨K₃, h₃⟩
  calc 4 = ({(-1 : ℤ), 0, 1, 5} : Finset ℤ).card := by decide
    _ ≤ (Finset.univ.image (@petalVassilievC2 n)).card := Finset.card_le_card hsub

/-- Finite-space uniform Chebyshev inequality: for any real-valued random variable `X` on a
nonempty finite type `α` and any `t > 0`, `P(|X - μ| ≥ t) ≤ Var(X) / t²`. -/
theorem finite_chebyshev_le {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) {t : ℝ} (ht : 0 < t) :
    let μ : ℝ := (∑ a : α, X a) / (Fintype.card α : ℝ)
    let v : ℝ := (∑ a : α, (X a - μ) ^ 2) / (Fintype.card α : ℝ)
    ((Finset.univ.filter fun a : α => t ≤ |X a - μ|).card : ℝ) / (Fintype.card α : ℝ) ≤
      v / t ^ 2 := by
  classical
  intro μ v
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  set S := Finset.univ.filter fun a : α => t ≤ |X a - μ|
  have hsum : t ^ 2 * (S.card : ℝ) ≤ ∑ a : α, (X a - μ) ^ 2 := by
    calc t ^ 2 * (S.card : ℝ)
        = ∑ _a ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, (X a - μ) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          calc t ^ 2 ≤ |X a - μ| ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ht, abs_abs]; exact ha)
            _ = (X a - μ) ^ 2 := sq_abs _
      _ ≤ ∑ a : α, (X a - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [div_le_div_iff₀ hNpos ht2]
  have hv : v * (Fintype.card α : ℝ) = ∑ a : α, (X a - μ) ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hNpos)
  nlinarith

/-- General-`n` Chebyshev concentration bound for band-sum petal chains: for all `n ≥ 2` and
`m ≥ 1`, `P(chainVassilievC2 C = 0) ≤ Var_n(c₂) / (m * (E_n[c₂])²)`. -/
theorem petalBandSum_chebyshev_zeroC2_le (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C = 0).card : ℝ) /
      (Fintype.card (PetalBandSumChain n m) : ℝ) ≤
      uniformPetalVarC2 n / ((m : ℝ) * (uniformPetalMeanC2 n) ^ 2) := by
  classical
  have : Nonempty (PetalBandSumChain n m) := ⟨fun _ => unknotPetal n⟩
  have hμ1 : 0 < uniformPetalMeanC2 n := by
    rw [uniformPetalMeanC2_eq]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hμ_eq :
      uniformChainMeanC2 n m = (m : ℝ) * uniformPetalMeanC2 n := by
    rw [uniformChainMeanC2_eq, uniformPetalMeanC2_eq]
  have hμpos : 0 < uniformChainMeanC2 n m := by
    rw [hμ_eq]; exact mul_pos hmpos hμ1
  have hcheb := finite_chebyshev_le (α := PetalBandSumChain n m)
    (fun C => (chainVassilievC2 C : ℝ)) hμpos
  dsimp only at hcheb
  rw [← uniformChainMeanC2_def n m, ← uniformChainVarC2_def n m] at hcheb
  have hsub :
      (Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C = 0) ⊆
      (Finset.univ.filter fun C : PetalBandSumChain n m =>
        uniformChainMeanC2 n m ≤ |(chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m|) := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    rw [hC, Int.cast_zero, zero_sub, abs_neg, abs_of_pos hμpos]
  have hle :
      ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C = 0).card : ℝ) /
        (Fintype.card (PetalBandSumChain n m) : ℝ) ≤
      uniformChainVarC2 n m / (uniformChainMeanC2 n m) ^ 2 :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (Nat.cast_nonneg _)) hcheb
  refine le_trans hle (le_of_eq ?_)
  rw [uniformChainVarC2_eq, hμ_eq]
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hμne : uniformPetalMeanC2 n ≠ 0 := ne_of_gt hμ1
  field_simp [hmne, hμne]

/-- Concrete `S₅` Chebyshev concentration corollary: for all `m ≥ 1`,
`P_{S₅^m}(chainVassilievC2 C = 0) ≤ 11 / m`. -/
theorem petalBandSum_two_chebyshev_zeroC2_le (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun C : PetalBandSumChain 2 m => chainVassilievC2 C = 0).card : ℝ) /
      (Fintype.card (PetalBandSumChain 2 m) : ℝ) ≤ 11 / (m : ℝ) := by
  have h := petalBandSum_chebyshev_zeroC2_le 2 m (le_refl 2) hm
  rw [uniformPetalVarC2_two, uniformPetalMeanC2_eq] at h
  have hrhs : (11 / 144 : ℝ) / ((m : ℝ) * ((2 : ℕ) * ((2 : ℕ) - 1) / 24 : ℝ) ^ 2) =
      11 / (m : ℝ) := by
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmne]; norm_num
  rwa [hrhs] at h

/-- Strict superiority of exponential decay over the Chebyshev `O(1 / m)` bound on `S₅`:
`(11 / 12)^m < 11 / m` for every `m ≥ 1`. -/
theorem expDecay_lt_chebyshev_two (m : ℕ) (hm : 1 ≤ m) :
    (11 / 12 : ℝ) ^ m < 11 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbern : (1 : ℝ) + (m : ℝ) * (1 / 11 : ℝ) ≤ (1 + (1 / 11 : ℝ)) ^ m :=
    one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 11) m
  have hstep : (m : ℝ) / 11 < (12 / 11 : ℝ) ^ m := by
    have h12 : (1 + (1 / 11 : ℝ)) = 12 / 11 := by norm_num
    rw [h12] at hbern
    linarith
  have hpow : (11 / 12 : ℝ) ^ m = ((12 / 11 : ℝ) ^ m)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hpow, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hmpos]
  linarith

/-! ### Section 4: General-`n` Cramér–Chernoff and Random Grid-Chain Exponential Decay -/

private theorem exp_le_one_add_add_two_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : Real.exp u ≤ 1 / (1 - u) := by
    by_cases h0 : 0 ≤ u
    · exact Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
    · have ha : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
      rw [Real.exp_neg] at ha
      rw [le_div_iff₀ (by linarith)]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      have hmul := mul_le_mul_of_nonneg_left ha (le_of_lt hpos)
      rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
      linarith
  have h2 : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg u]
  exact le_trans h1 h2

/-- Elementary finite-space Cramér–Chernoff exponential decay: if `X : α → ℝ` on a nonempty finite
type `α` has strictly positive uniform mean, then there exists `ε ∈ (0, 1]` such that for every
`m : ℕ`, the uniform probability that `∑ r : Fin m, X (C r) ≤ 0` is at most `(1 - ε)^m`. -/
theorem finite_cramerChernoff_nonpos_expDecay {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) (hmean : 0 < (∑ a : α, X a) / (Fintype.card α : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ,
      ((Finset.univ.filter fun C : Fin m → α => ∑ r : Fin m, X (C r) ≤ 0).card : ℝ) /
        (Fintype.card (Fin m → α) : ℝ) ≤ (1 - ε) ^ m := by
  classical
  set N : ℝ := (Fintype.card α : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  set μ : ℝ := (∑ a : α, X a) / N
  set B : ℝ := 1 + ∑ a : α, |X a|
  have hBge : 1 ≤ B := by
    dsimp only [B]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ => abs_nonneg (X a)]
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hBge
  have habs_le : ∀ a : α, |X a| ≤ B := fun a => by
    have hle : |X a| ≤ ∑ b : α, |X b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg (X b)) (Finset.mem_univ a)
    dsimp only [B]; linarith
  set t : ℝ := min (1 / (2 * B)) (μ / (4 * B ^ 2))
  have htpos : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ 1 / (2 * B) := min_le_left _ _
  have ht2 : t ≤ μ / (4 * B ^ 2) := min_le_right _ _
  set M : ℝ := (∑ a : α, Real.exp (-t * X a)) / N
  have hMpos : 0 < M :=
    div_pos (Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty) hNpos
  have hMlt : M < 1 := by
    have hpt : ∀ a : α, Real.exp (-t * X a) ≤ 1 - t * X a + 2 * t ^ 2 * B ^ 2 := fun a => by
      have haB : |X a| ≤ B := habs_le a
      have hu : -t * X a ≤ 1 / 2 := by
        have h1 : -t * X a ≤ t * |X a| := by
          have hneg : -X a ≤ |X a| := neg_le_abs (X a)
          nlinarith
        have h2 : t * |X a| ≤ t * B := mul_le_mul_of_nonneg_left haB (le_of_lt htpos)
        have h3 : t * B ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right ht1 (le_of_lt hBpos)
          have hBne : B ≠ 0 := ne_of_gt hBpos
          have hcalc : 1 / (2 * B) * B = 1 / 2 := by field_simp [hBne]
          linarith
        linarith
      have hsq : (-t * X a) ^ 2 ≤ t ^ 2 * B ^ 2 := by
        have hxa : (X a) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (X a)]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hBpos]; exact haB)
        have : (-t * X a) ^ 2 = t ^ 2 * (X a) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hxa (sq_nonneg t)
      linarith [exp_le_one_add_add_two_sq hu]
    have hsum_le :
        ∑ a : α, Real.exp (-t * X a) ≤
          N - t * (∑ a : α, X a) + 2 * t ^ 2 * B ^ 2 * N := by
      calc ∑ a : α, Real.exp (-t * X a)
          ≤ ∑ a : α, (1 - t * X a + 2 * t ^ 2 * B ^ 2) := Finset.sum_le_sum fun a _ => hpt a
        _ = (∑ _a : α, (1 : ℝ)) - (∑ a : α, t * X a) + (∑ _a : α, 2 * t ^ 2 * B ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = N - t * (∑ a : α, X a) + 2 * t ^ 2 * B ^ 2 * N := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ← Finset.mul_sum, N]; ring
    have hMle : M ≤ 1 - t * μ + 2 * t ^ 2 * B ^ 2 := by
      dsimp only [M, μ]
      rw [div_le_iff₀ hNpos]
      have hmul : (1 - t * ((∑ a : α, X a) / N) + 2 * t ^ 2 * B ^ 2) * N =
          N - t * (∑ a : α, X a) + 2 * t ^ 2 * B ^ 2 * N := by
        field_simp [hNne]
      linarith
    have h2tB : 2 * t * B ^ 2 ≤ μ / 2 := by
      have := mul_le_mul_of_nonneg_right ht2 (show (0 : ℝ) ≤ 2 * B ^ 2 by positivity)
      have hBne : B ≠ 0 := ne_of_gt hBpos
      have hcalc : μ / (4 * B ^ 2) * (2 * B ^ 2) = μ / 2 := by field_simp [hBne]; norm_num
      linarith
    nlinarith
  refine ⟨1 - M, by linarith, by linarith, fun m => ?_⟩
  rw [show 1 - (1 - M) = M by ring]
  have hcard :
      ((Finset.univ.filter fun C : Fin m → α => ∑ r : Fin m, X (C r) ≤ 0).card : ℝ) ≤
        (∑ a : α, Real.exp (-t * X a)) ^ m := by
    calc ((Finset.univ.filter fun C : Fin m → α => ∑ r : Fin m, X (C r) ≤ 0).card : ℝ)
        = ∑ C : Fin m → α, if ∑ r : Fin m, X (C r) ≤ 0 then (1 : ℝ) else 0 := by
            simp [Finset.sum_boole]
      _ ≤ ∑ C : Fin m → α, ∏ r : Fin m, Real.exp (-t * X (C r)) := by
            refine Finset.sum_le_sum fun C _ => ?_
            rw [← Real.exp_sum, ← Finset.mul_sum]
            split_ifs with hC
            · exact Real.one_le_exp (by nlinarith)
            · exact le_of_lt (Real.exp_pos _)
      _ = ∏ _r : Fin m, ∑ a : α, Real.exp (-t * X a) :=
            (Fintype.prod_sum (fun (_ : Fin m) (a : α) => Real.exp (-t * X a))).symm
      _ = (∑ a : α, Real.exp (-t * X a)) ^ m := by
            simp [Finset.prod_const]
  rw [show (Fintype.card (Fin m → α) : ℝ) = N ^ m by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]]
  rw [show M ^ m = (∑ a : α, Real.exp (-t * X a)) ^ m / N ^ m by
    dsimp only [M]; rw [div_pow]]
  exact div_le_div_of_nonneg_right hcard (by positivity)

/-- General-`n` exponential decay of `chainVassilievC2 ≤ 0` on band-sum petal chains:
for every `n ≥ 2`, there exists `ε ∈ (0, 1]` such that `P(chainVassilievC2 C ≤ 0) ≤ (1 - ε)^m`
for all `m : ℕ`. -/
theorem petalBandSum_nonposC2_expDecay (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ,
      ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0).card : ℝ) /
        (Fintype.card (PetalBandSumChain n m) : ℝ) ≤ (1 - ε) ^ m := by
  have : Nonempty (PetalPermutationKnot n) := ⟨unknotPetal n⟩
  have hmean : 0 < (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ)) /
      (Fintype.card (PetalPermutationKnot n) : ℝ) := by
    rw [← uniformPetalMeanC2_def, uniformPetalMeanC2_eq]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rcases finite_cramerChernoff_nonpos_expDecay
    (fun K : PetalPermutationKnot n => (petalVassilievC2 K : ℝ)) hmean with
    ⟨ε, hε0, hε1, hbd⟩
  refine ⟨ε, hε0, hε1, fun m => ?_⟩
  have hfilt :
      (Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0) =
      (Finset.univ.filter fun C : Fin m → PetalPermutationKnot n =>
        ∑ r : Fin m, (petalVassilievC2 (C r) : ℝ) ≤ 0) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, chainVassilievC2_def]
    exact_mod_cast Iff.rfl
  simpa only [hfilt] using hbd m

/-- General-`n` exponential decay of unknotting probability on petal band-sum chains:
for every `n ≥ 2`, there exists `ε ∈ (0, 1]` such that for every `m : ℕ` and every unknot
predicate `IsUnknot` forced to satisfy `IsUnknot C → chainVassilievC2 C = 0`,
`P(IsUnknot) ≤ (1 - ε)^m`. -/
theorem petalBandSum_unknotProb_expDecay (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (m : ℕ) (IsUnknot : PetalBandSumChain n m → Prop) [DecidablePred IsUnknot],
        (∀ C, IsUnknot C → chainVassilievC2 C = 0) →
        ((Finset.univ.filter IsUnknot).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ) ≤ (1 - ε) ^ m := by
  rcases petalBandSum_nonposC2_expDecay n hn with ⟨ε, hε0, hε1, hbd⟩
  refine ⟨ε, hε0, hε1, fun m IsUnknot _ hU => ?_⟩
  have hsub :
      (Finset.univ.filter IsUnknot) ⊆
      (Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0) := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact le_of_eq (hU C hC)
  exact le_trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _))
    (hbd m)

/-- A random chain of `m` independent planar `n × n` grid diagrams. -/
abbrev RandomGridChain (n m : ℕ) := RandomCrossingChain (TauCeti.GridDiagram n) m

/-- Uniform single-site probability weight `1 / |GridDiagram n|` on `TauCeti.GridDiagram n`. -/
noncomputable def uniformGridWeight (n : ℕ) : TauCeti.GridDiagram n → ℝ :=
  fun _ => (1 : ℝ) / (Fintype.card (TauCeti.GridDiagram n) : ℝ)

theorem uniformGridWeight_def (n : ℕ) (G : TauCeti.GridDiagram n) :
    uniformGridWeight n G = (1 : ℝ) / (Fintype.card (TauCeti.GridDiagram n) : ℝ) := by rfl

theorem uniformGridWeight_nonneg (n : ℕ) (G : TauCeti.GridDiagram n) :
    0 ≤ uniformGridWeight n G := by
  rw [uniformGridWeight_def]; positivity

theorem sum_uniformGridWeight {n : ℕ} (hn : 2 ≤ n) :
    ∑ G : TauCeti.GridDiagram n, uniformGridWeight n G = 1 := by
  simp only [uniformGridWeight_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card (TauCeti.GridDiagram n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gridDiagram_card_pos hn))
  field_simp [hne]

/-- Under `uniformGridWeight n`, `randomKnotEventProb` equals the exact uniform counting fraction
`|{C : E C}| / |RandomGridChain n m|`. -/
theorem randomGridEventProb_eq_card_div {n m : ℕ}
    (E : RandomGridChain n m → Prop) [DecidablePred E] :
    randomKnotEventProb (uniformGridWeight n) E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card (RandomGridChain n m) : ℝ) := by
  rw [randomKnotEventProb_def]
  have hwt : ∀ C : RandomGridChain n m,
      randomKnotChainWeight (uniformGridWeight n) C =
        (1 : ℝ) / (Fintype.card (RandomGridChain n m) : ℝ) := fun C => by
    rw [randomKnotChainWeight_def]
    simp only [uniformGridWeight_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Nat.cast_pow, one_div, inv_pow]
  simp_rw [hwt]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Sharp unit-block exponential decay for uniform random grid chains of index `n ≥ 5`:
any event avoiding the stabilized trefoil grid diagram `trefoilGridAt n hn` has probability at
most `(1 - 1 / |GridDiagram n|)^m`. -/
theorem randomGridChain_avoidTrefoil_prob_le (n m : ℕ) (hn : 5 ≤ n)
    (IsUnknot : RandomGridChain n m → Prop) [DecidablePred IsUnknot]
    (havoid : ∀ C, IsUnknot C →
      ¬ randomKnotContainsBlock (fun _ : Fin 1 => trefoilGridAt n hn) C) :
    randomKnotEventProb (uniformGridWeight n) IsUnknot ≤
      (1 - 1 / (Fintype.card (TauCeti.GridDiagram n) : ℝ)) ^ m := by
  have h := randomKnotting_expDecay_unknotProb_unitBlock (uniformGridWeight n)
    (uniformGridWeight_nonneg n) (sum_uniformGridWeight (by omega))
    (trefoilGridAt n hn) m IsUnknot havoid
  simpa only [uniformGridWeight_def] using h

/-- Exponential decay of unknotting probability on uniform random grid chains of any grid index
`n ≥ 5`: for `ε = 1 / |GridDiagram n| ∈ (0, 1]`, any unknot predicate forcing every factor in
the chain to represent `GridLink.unknot` has probability at most `(1 - ε)^m`. -/
theorem randomGridChain_unknotProb_expDecay (n : ℕ) (hn : 5 ≤ n) :
    let ε : ℝ := 1 / (Fintype.card (TauCeti.GridDiagram n) : ℝ)
    0 < ε ∧ ε ≤ 1 ∧
      ∀ (m : ℕ) (IsUnknot : RandomGridChain n m → Prop) [DecidablePred IsUnknot],
        (∀ C, IsUnknot C → ∀ r : Fin m, (C r).toGridLink = TauCeti.GridLink.unknot) →
        randomKnotEventProb (uniformGridWeight n) IsUnknot ≤ (1 - ε) ^ m := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TauCeti.GridDiagram n) : ℝ) :=
    Nat.cast_pos.mpr (gridDiagram_card_pos (by omega))
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card (TauCeti.GridDiagram n) : ℝ) := by
    exact_mod_cast (gridDiagram_card_pos (by omega))
  refine ⟨by positivity,
    div_le_one_of_le₀ hcard_ge_one (le_of_lt hcard_pos), fun m IsUnknot _ hU => ?_⟩
  refine randomGridChain_avoidTrefoil_prob_le n m hn IsUnknot fun C hC hblk => ?_
  rw [randomKnotContainsBlock_iff] at hblk
  rcases hblk with ⟨k, hk, hmatch⟩
  have h0 := hmatch 0
  have hlink := hU C hC ⟨k + (0 : Fin 1).1, by omega⟩
  rw [h0] at hlink
  exact toGridLink_trefoilGridAt_ne_unknot n hn hlink

/-- General multi-site Kesten pattern exponential decay on uniform random grid chains of index
`n ≥ 2`: any event family avoiding a fixed local block `P : Fin L → TauCeti.GridDiagram n` of
length `L ≥ 1` decays strictly exponentially via `randomKnotting_expDecay_unknotProb`. -/
theorem randomGridChain_blockPattern_expDecay {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (P : Fin L → TauCeti.GridDiagram n)
    (IsUnknot : ∀ m : ℕ, RandomGridChain n m → Prop) [∀ m, DecidablePred (IsUnknot m)]
    (havoid : ∀ m (C : RandomGridChain n m), IsUnknot m C → ¬ randomKnotContainsBlock P C) :
    ∃ C > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ m : ℕ, randomKnotEventProb (uniformGridWeight n) (IsUnknot m) ≤ C * (1 - δ) ^ m := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TauCeti.GridDiagram n) : ℝ) :=
    Nat.cast_pos.mpr (gridDiagram_card_pos hn)
  have hε : 0 < randomKnotBlockProb (uniformGridWeight n) P := by
    rw [randomKnotBlockProb_def]
    exact Finset.prod_pos fun j _ => by rw [uniformGridWeight_def]; positivity
  exact randomKnotting_expDecay_unknotProb (uniformGridWeight n)
    (uniformGridWeight_nonneg n) (sum_uniformGridWeight hn) hL P hε IsUnknot havoid

end

end PaperLib.KnotTheory.RandomKnot
