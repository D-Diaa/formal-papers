/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.EdgeComponentGraph

import Mathlib.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Edge-Robber Placement Cops-and-Robber Games

This module develops the non-monotone and monotone $q$-placement $k$-cops-and-robber games
$\mathrm{CR}^k_q(H)$ and $\mathrm{mon\text{-}CR}^k_q(H)$ in which the robber occupies edges of a
multigraph $H$, following Adler and Fluck (2024), and establishes their exact equivalence with the
vertex-robber placement games on simple graphs via the self-loop closure $G^\circ$, formalized
over universe-polymorphic carrier types under standard Lean axioms:

1. **Edge capture and game winning predicates**: `SimpleGraph.PlacementCopRobber.IsCapturedBy`
   expresses that all endpoints of an edge $e$ belong to the cop set $X$.
   `SimpleGraph.PlacementCopRobber.EdgeCopWinFrom` / `SimpleGraph.PlacementCopRobber.IsEdgeCopWin`
   and `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom` /
   `SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin` formalize the non-monotone and monotone
   edge-robber placement games, together with forgetful inclusion, monotonicity in $k$ and $q$,
   empty-edge-set base cases, and immediate capture.
2. **Equivalence via self-loop closure $G^\circ$**:
   `SimpleGraph.PlacementCopRobber.mem_edgeComponent_loopClosure_selfLoop_iff` and companion
   lemmas relate edge components $\gamma^X_{s(r, r)}$ in `loopClosure G` to $X$-avoiding walks in
   `G`, yielding the exact game equivalences
   `SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin` and
   `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin`.

## Main declarations

* Edge capture and game definitions:
  `SimpleGraph.PlacementCopRobber.IsCapturedBy`,
  `SimpleGraph.PlacementCopRobber.isCapturedBy_def`,
  `SimpleGraph.PlacementCopRobber.isCapturedBy_iff`,
  `SimpleGraph.PlacementCopRobber.IsCapturedBy.mono`,
  `SimpleGraph.PlacementCopRobber.EdgeCopWinFrom`,
  `SimpleGraph.PlacementCopRobber.IsEdgeCopWin`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_def`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_iff`,
  `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom`,
  `SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin`,
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_def`,
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_iff`.
* Monotonicity, empty graphs, and capture:
  `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.edgeCopWinFrom`,
  `SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.isEdgeCopWin`,
  `SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.mono_cops`,
  `SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.mono_rem`,
  `SimpleGraph.PlacementCopRobber.IsEdgeCopWin.mono_cops`,
  `SimpleGraph.PlacementCopRobber.IsEdgeCopWin.mono_placements`,
  `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.mono_cops`,
  `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.mono_rem`,
  `SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.mono_cops`,
  `SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.mono_placements`,
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_of_edgeSet_eq_empty`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_of_edgeSet_eq_empty`,
  `SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.of_captured`,
  `SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.of_captured`.
* Self-loop closure edge components and vertex-robber equivalence:
  `SimpleGraph.PlacementCopRobber.mem_edgeComponent_loopClosure_selfLoop_iff`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_eq_selfLoop_of_inc_notMem`,
  `SimpleGraph.PlacementCopRobber.isCapturedBy_loopClosure_selfLoop_iff`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_loopClosure_selfLoop_of_mem`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin`,
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Non-Monotone and Monotone Edge-Robber Placement Games -/

/-- An edge $e$ of $H$ is captured by cop set $X$ if all vertices incident to $e$ lie in $X$. -/
def IsCapturedBy {V β : Type*} (H : Graph V β) (X : Set V) (e : β) : Prop :=
  ∀ v : V, H.Inc e v → v ∈ X

/-- Definitional equality for `IsCapturedBy`. -/
theorem isCapturedBy_def {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    IsCapturedBy H X e = ∀ v : V, H.Inc e v → v ∈ X := by
  rfl

/-- Logical equivalence for `IsCapturedBy`. -/
@[simp, grind =]
theorem isCapturedBy_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β} :
    IsCapturedBy H X e ↔ ∀ v : V, H.Inc e v → v ∈ X := by
  rfl

/-- Edge capture is monotone in the cop set `X`. -/
theorem IsCapturedBy.mono {V β : Type*} {H : Graph V β} {X₁ X₂ : Set V} {e : β}
    (hsub : X₁ ⊆ X₂) (h : IsCapturedBy H X₁ e) : IsCapturedBy H X₂ e :=
  fun v hv ↦ hsub (h v hv)

/-- Winning positions `(X, e, rem)` in the non-monotone edge-robber $k$-cops-and-robber game on
$H$. -/
inductive EdgeCopWinFrom {V β : Type*} (H : Graph V β) (k : ℕ) : Set V → β → ℕ → Prop
  /-- Cop removal step from `X` to a finite subset `X' ⊆ X` of cardinality at most `k` at zero
  placement cost. -/
  | drop {X X' : Set V} {e : β} {rem : ℕ}
      (hsub : X' ⊆ X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hwin : ∀ e' ∈ edgeComponent H X' e, ¬ IsCapturedBy H X' e' →
        EdgeCopWinFrom H k X' e' rem) :
      EdgeCopWinFrom H k X e rem
  /-- Cop placement step adding a cop at `v` (preserving finiteness and cardinality cap `k`) at
  unit placement cost. -/
  | place {X : Set V} (v : V) {e : β} {rem : ℕ}
      (hfin : (insert v X).Finite)
      (hcard : (insert v X).ncard ≤ k)
      (hwin : ∀ e' ∈ edgeComponent H X e, ¬ IsCapturedBy H (insert v X) e' →
        EdgeCopWinFrom H k (insert v X) e' rem) :
      EdgeCopWinFrom H k X e (rem + 1)

/-- Cop-player winning predicate for $\mathrm{CR}^k_q(H)$. -/
def IsEdgeCopWin {V β : Type*} (H : Graph V β) (k q : ℕ) : Prop :=
  ∀ e ∈ E(H), EdgeCopWinFrom H k ∅ e q

/-- Definitional equality for `IsEdgeCopWin`. -/
theorem isEdgeCopWin_def {V β : Type*} (H : Graph V β) (k q : ℕ) :
    IsEdgeCopWin H k q = ∀ e ∈ E(H), EdgeCopWinFrom H k ∅ e q := by
  rfl

/-- Logical equivalence for `IsEdgeCopWin`. -/
@[simp, grind =]
theorem isEdgeCopWin_iff {V β : Type*} {H : Graph V β} {k q : ℕ} :
    IsEdgeCopWin H k q ↔ ∀ e ∈ E(H), EdgeCopWinFrom H k ∅ e q := by
  rfl

/-- Winning positions `(X, e, rem)` in the monotone edge-robber $k$-cops-and-robber game on $H$. -/
inductive MonEdgeCopWinFrom {V β : Type*} (H : Graph V β) (k : ℕ) : Set V → β → ℕ → Prop
  /-- Monotone cop removal step from `X` to `X' ⊆ X`, requiring that the robber's edge
  component does not expand (`edgeComponent H X' e ⊆ edgeComponent H X e`). -/
  | drop {X X' : Set V} {e : β} {rem : ℕ}
      (hsub : X' ⊆ X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hmono : edgeComponent H X' e ⊆ edgeComponent H X e)
      (hwin : ∀ e' ∈ edgeComponent H X' e, ¬ IsCapturedBy H X' e' →
        MonEdgeCopWinFrom H k X' e' rem) :
      MonEdgeCopWinFrom H k X e rem
  /-- Cop placement step adding a cop at `v` (preserving finiteness and cardinality cap `k`) at
  unit placement cost. -/
  | place {X : Set V} (v : V) {e : β} {rem : ℕ}
      (hfin : (insert v X).Finite)
      (hcard : (insert v X).ncard ≤ k)
      (hwin : ∀ e' ∈ edgeComponent H X e, ¬ IsCapturedBy H (insert v X) e' →
        MonEdgeCopWinFrom H k (insert v X) e' rem) :
      MonEdgeCopWinFrom H k X e (rem + 1)

/-- Cop-player winning predicate for $\mathrm{mon\text{-}CR}^k_q(H)$. -/
def IsMonEdgeCopWin {V β : Type*} (H : Graph V β) (k q : ℕ) : Prop :=
  ∀ e ∈ E(H), MonEdgeCopWinFrom H k ∅ e q

/-- Definitional equality for `IsMonEdgeCopWin`. -/
theorem isMonEdgeCopWin_def {V β : Type*} (H : Graph V β) (k q : ℕ) :
    IsMonEdgeCopWin H k q = ∀ e ∈ E(H), MonEdgeCopWinFrom H k ∅ e q := by
  rfl

/-- Logical equivalence for `IsMonEdgeCopWin`. -/
@[simp, grind =]
theorem isMonEdgeCopWin_iff {V β : Type*} {H : Graph V β} {k q : ℕ} :
    IsMonEdgeCopWin H k q ↔ ∀ e ∈ E(H), MonEdgeCopWinFrom H k ∅ e q := by
  rfl

/-- Every monotone winning position is a non-monotone winning position. -/
theorem MonEdgeCopWinFrom.edgeCopWinFrom {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V}
    {e : β} {rem : ℕ} (h : MonEdgeCopWinFrom H k X e rem) : EdgeCopWinFrom H k X e rem := by
  induction h with
  | drop hsub hX' _ _ ih => exact .drop hsub hX' ih
  | place v hfin hcard _ ih => exact .place v hfin hcard ih

/-- Monotone edge cop-win implies non-monotone edge cop-win. -/
theorem IsMonEdgeCopWin.isEdgeCopWin {V β : Type*} {H : Graph V β} {k q : ℕ}
    (h : IsMonEdgeCopWin H k q) : IsEdgeCopWin H k q :=
  fun e he ↦ (h e he).edgeCopWinFrom

/-- Increasing the cop cap `k` preserves winning positions in the non-monotone edge game. -/
theorem EdgeCopWinFrom.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ : ℕ} {X : Set V} {e : β}
    {rem : ℕ} (hk : k₁ ≤ k₂) (h : EdgeCopWinFrom H k₁ X e rem) : EdgeCopWinFrom H k₂ X e rem := by
  induction h with
  | drop hsub hX' _ ih => exact .drop hsub ⟨hX'.1, hX'.2.trans hk⟩ ih
  | place v hfin hcard _ ih => exact .place v hfin (hcard.trans hk) ih

/-- Increasing the remaining placement budget `rem` preserves winning positions in the
non-monotone edge game. -/
theorem EdgeCopWinFrom.mono_rem {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) (h : EdgeCopWinFrom H k X e rem₁) :
    EdgeCopWinFrom H k X e rem₂ := by
  induction h generalizing rem₂ with
  | drop hsub hX' _ ih => exact .drop hsub hX' fun e' he' hnc ↦ ih e' he' hnc hrem
  | @place _ v _ rem hfin hcard _ ih =>
    obtain ⟨rem₂', rfl⟩ : ∃ m, rem₂ = m + 1 := ⟨rem₂ - 1, by omega⟩
    exact .place v hfin hcard fun e' he' hnc ↦ ih e' he' hnc (by omega)

/-- Increasing the cop cap `k` preserves `IsEdgeCopWin`. -/
theorem IsEdgeCopWin.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ q : ℕ}
    (h : IsEdgeCopWin H k₁ q) (hk : k₁ ≤ k₂) : IsEdgeCopWin H k₂ q :=
  fun e he ↦ (h e he).mono_cops hk

/-- Increasing the placement budget `q` preserves `IsEdgeCopWin`. -/
theorem IsEdgeCopWin.mono_placements {V β : Type*} {H : Graph V β} {k q₁ q₂ : ℕ}
    (h : IsEdgeCopWin H k q₁) (hq : q₁ ≤ q₂) : IsEdgeCopWin H k q₂ :=
  fun e he ↦ (h e he).mono_rem hq

/-- Increasing the cop cap `k` preserves winning positions in the monotone edge game. -/
theorem MonEdgeCopWinFrom.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ : ℕ} {X : Set V}
    {e : β} {rem : ℕ} (hk : k₁ ≤ k₂) (h : MonEdgeCopWinFrom H k₁ X e rem) :
    MonEdgeCopWinFrom H k₂ X e rem := by
  induction h with
  | drop hsub hX' hmono _ ih => exact .drop hsub ⟨hX'.1, hX'.2.trans hk⟩ hmono ih
  | place v hfin hcard _ ih => exact .place v hfin (hcard.trans hk) ih

/-- Increasing the remaining placement budget `rem` preserves winning positions in the monotone
edge game. -/
theorem MonEdgeCopWinFrom.mono_rem {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) (h : MonEdgeCopWinFrom H k X e rem₁) :
    MonEdgeCopWinFrom H k X e rem₂ := by
  induction h generalizing rem₂ with
  | drop hsub hX' hmono _ ih => exact .drop hsub hX' hmono fun e' he' hnc ↦ ih e' he' hnc hrem
  | @place _ v _ rem hfin hcard _ ih =>
    obtain ⟨rem₂', rfl⟩ : ∃ m, rem₂ = m + 1 := ⟨rem₂ - 1, by omega⟩
    exact .place v hfin hcard fun e' he' hnc ↦ ih e' he' hnc (by omega)

/-- Increasing the cop cap `k` preserves `IsMonEdgeCopWin`. -/
theorem IsMonEdgeCopWin.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ q : ℕ}
    (h : IsMonEdgeCopWin H k₁ q) (hk : k₁ ≤ k₂) : IsMonEdgeCopWin H k₂ q :=
  fun e he ↦ (h e he).mono_cops hk

/-- Increasing the placement budget `q` preserves `IsMonEdgeCopWin`. -/
theorem IsMonEdgeCopWin.mono_placements {V β : Type*} {H : Graph V β} {k q₁ q₂ : ℕ}
    (h : IsMonEdgeCopWin H k q₁) (hq : q₁ ≤ q₂) : IsMonEdgeCopWin H k q₂ :=
  fun e he ↦ (h e he).mono_rem hq

/-- Any edgeless graph is monotone `(k, q)`-edge-cop-win for all `k` and `q`. -/
theorem isMonEdgeCopWin_of_edgeSet_eq_empty {V β : Type*} {H : Graph V β} (hE : E(H) = ∅)
    (k q : ℕ) : IsMonEdgeCopWin H k q := by
  intro e he
  rw [hE] at he
  exact he.elim

/-- Any edgeless graph is non-monotone `(k, q)`-edge-cop-win for all `k` and `q`. -/
theorem isEdgeCopWin_of_edgeSet_eq_empty {V β : Type*} {H : Graph V β} (hE : E(H) = ∅)
    (k q : ℕ) : IsEdgeCopWin H k q :=
  (isMonEdgeCopWin_of_edgeSet_eq_empty hE k q).isEdgeCopWin

/-- If $e$ is already captured by a valid cop set $X$, the cop player wins immediately in the
monotone edge game. -/
theorem MonEdgeCopWinFrom.of_captured {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    (rem : ℕ) (hX : X.Finite ∧ X.ncard ≤ k) (hcap : IsCapturedBy H X e) :
    MonEdgeCopWinFrom H k X e rem := by
  refine .drop Subset.rfl hX Subset.rfl fun e' he' hnc ↦ ?_
  by_cases he : e ∈ E(H)
  · rw [edgeComponent_eq_singleton_of_captured he hcap, mem_singleton_iff] at he'
    subst he'
    exact (hnc hcap).elim
  · rw [edgeComponent_eq_empty_of_notMem he] at he'
    exact he'.elim

/-- If $e$ is already captured by a valid cop set $X$, the cop player wins immediately in the
non-monotone edge game. -/
theorem EdgeCopWinFrom.of_captured {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    (rem : ℕ) (hX : X.Finite ∧ X.ncard ≤ k) (hcap : IsCapturedBy H X e) :
    EdgeCopWinFrom H k X e rem :=
  (MonEdgeCopWinFrom.of_captured rem hX hcap).edgeCopWinFrom

/-! ### 2. Equivalence with the Vertex-Robber Game via Self-Loop Closure -/

private theorem loopClosure_walk_to_simple {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : (loopClosure G).Walk u v) :
    ∃ q : G.Walk u v, ∀ w ∈ q.support, w ∈ p.support := by
  induction p with
  | nil => exact ⟨.nil, fun w hw ↦ by simpa using hw⟩
  | @cons a b c f hlink _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases (loopClosure_isLink_iff.mp hlink).2 with rfl | hadj
    · refine ⟨q, fun w hw ↦ ?_⟩
      rw [Graph.Walk.support_cons]
      exact List.mem_cons_of_mem a (hq w hw)
    · refine ⟨.cons hadj q, fun w hw ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rw [Graph.Walk.support_cons, List.mem_cons]
      exact hw.imp id (hq w)

private theorem simple_walk_to_loopClosure {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    ∃ q : (loopClosure G).Walk u v, ∀ w ∈ q.support, w ∈ p.support := by
  refine ⟨p.toGraph.mapLe (ofSimpleGraph_le_loopClosure G), fun w hw ↦ ?_⟩
  simpa using hw

/-- Membership in the edge component of a self-loop `s(r, r)` in `loopClosure G` when `r ∉ X`. -/
theorem mem_edgeComponent_loopClosure_selfLoop_iff {V : Type*} {G : SimpleGraph V}
    {X : Set V} {r : V} (hr : r ∉ X) {e' : Sym2 V} :
    e' ∈ edgeComponent (loopClosure G) X s(r, r) ↔
      e' ∈ E(loopClosure G) ∧ ∃ r' : V, (loopClosure G).Inc e' r' ∧ r' ∉ X ∧
        ∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X := by
  rw [mem_edgeComponent_iff_exists_walk]
  constructor
  · rintro (⟨he, rfl⟩ | ⟨u, r', hu, hr'inc, _, hr'X, p, hp⟩)
    · exact ⟨he, r, (loopClosure_inc_iff.mpr ⟨Or.inl (Sym2.mk_isDiag_iff.mpr rfl),
        Sym2.mem_mk_left r r⟩), hr, .nil, by simp [hr]⟩
    · have hur : u = r := by simpa using (loopClosure_inc_iff.mp hu).2
      subst hur
      obtain ⟨q, hq⟩ := loopClosure_walk_to_simple p
      exact ⟨hr'inc.edge_mem, r', hr'inc, hr'X, q, fun w hw ↦ hp w (hq w hw)⟩
  · rintro ⟨_, r', hr'inc, hr'X, q, hq⟩
    obtain ⟨p, hp⟩ := simple_walk_to_loopClosure q
    refine Or.inr ⟨r, r', ?_, hr'inc, hr, hr'X, p, fun w hw ↦ hq w (hp w hw)⟩
    exact loopClosure_inc_iff.mpr ⟨Or.inl (Sym2.mk_isDiag_iff.mpr rfl), Sym2.mem_mk_left r r⟩

/-- If `e` is incident to `r ∉ X` in `loopClosure G`, then `γ^X_e = γ^X_{s(r, r)}`. -/
theorem edgeComponent_eq_selfLoop_of_inc_notMem {V : Type*} {G : SimpleGraph V}
    {X : Set V} {e : Sym2 V} {r : V} (hinc : (loopClosure G).Inc e r) (hr : r ∉ X) :
    edgeComponent (loopClosure G) X e = edgeComponent (loopClosure G) X s(r, r) := by
  apply edgeComponent_eq_of_mem
  rw [mem_edgeComponent_loopClosure_selfLoop_iff hr]
  exact ⟨hinc.edge_mem, r, hinc, hr, .nil, by simp [hr]⟩

/-- A self-loop `s(r, r)` in `loopClosure G` is captured by `X` if and only if `r ∈ X`. -/
@[grind =]
theorem isCapturedBy_loopClosure_selfLoop_iff {V : Type*} {G : SimpleGraph V}
    {X : Set V} {r : V} :
    IsCapturedBy (loopClosure G) X s(r, r) ↔ r ∈ X := by
  simp only [isCapturedBy_iff, loopClosure_inc_iff, Sym2.mk_isDiag_iff, true_or, true_and,
    Sym2.mem_iff, or_self, forall_eq]

/-- For `v ∈ X`, the edge component of `s(v, v)` in `loopClosure G` is `{s(v, v)}`. -/
theorem edgeComponent_loopClosure_selfLoop_of_mem {V : Type*} (G : SimpleGraph V)
    {X : Set V} {v : V} (hv : v ∈ X) :
    edgeComponent (loopClosure G) X s(v, v) = {s(v, v)} :=
  edgeComponent_eq_singleton_of_captured (by simp)
    (isCapturedBy_loopClosure_selfLoop_iff.mpr hv)

private theorem edgeCopWinFrom_of_vertexCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {r : V} {rem : ℕ} (h : G.VertexCopWinFrom k X r rem) :
    ∀ e ∈ edgeComponent (loopClosure G) X s(r, r),
      ¬ IsCapturedBy (loopClosure G) X e →
      EdgeCopWinFrom (loopClosure G) k X e rem := by
  induction h with
  | @drop X X' r rem hsub hX' _ ih =>
    intro e he hnc
    refine .drop hsub hX' fun e' he' hnc' ↦ ?_
    by_cases hrX : r ∈ X
    · have hcap_rr : ∀ v, (loopClosure G).Inc s(r, r) v → v ∈ X := by
        simpa [loopClosure_inc_iff] using hrX
      rw [edgeComponent_eq_singleton_of_captured (by simp) hcap_rr, mem_singleton_iff] at he
      subst he
      exact (hnc hcap_rr).elim
    · have hrX' : r ∉ X' := fun hx ↦ hrX (hsub hx)
      have he_eq : edgeComponent (loopClosure G) X' e =
          edgeComponent (loopClosure G) X' s(r, r) := by
        obtain ⟨_, r₀, hr₀inc, hr₀X, p₀, hp₀⟩ :=
          (mem_edgeComponent_loopClosure_selfLoop_iff hrX).mp he
        apply edgeComponent_eq_of_mem
        rw [mem_edgeComponent_loopClosure_selfLoop_iff hrX']
        exact ⟨hr₀inc.edge_mem, r₀, hr₀inc, fun hx ↦ hr₀X (hsub hx),
          p₀, fun w hw hx ↦ hp₀ w hw (hsub hx)⟩
      rw [he_eq] at he'
      obtain ⟨_, r₁, hr₁inc, hr₁X', p₁, hp₁⟩ :=
        (mem_edgeComponent_loopClosure_selfLoop_iff hrX').mp he'
      have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem hr₁inc hr₁X'
      exact ih r₁ hr₁X' ⟨p₁, hp₁⟩ e' (hcomp ▸ mem_edgeComponent_self hr₁inc.edge_mem) hnc'
  | @place X v r rem hfin hcard _ ih =>
    intro e he hnc
    by_cases hrX : r ∈ X
    · have hcap_rr : ∀ w, (loopClosure G).Inc s(r, r) w → w ∈ X := by
        simpa [loopClosure_inc_iff] using hrX
      rw [edgeComponent_eq_singleton_of_captured (by simp) hcap_rr, mem_singleton_iff] at he
      subst he
      exact (hnc hcap_rr).elim
    · have he_eq : edgeComponent (loopClosure G) X e =
          edgeComponent (loopClosure G) X s(r, r) := edgeComponent_eq_of_mem he
      refine .place v hfin hcard fun e' he' hnc' ↦ ?_
      rw [he_eq] at he'
      obtain ⟨r', hr'inc, hr'ins⟩ : ∃ w, (loopClosure G).Inc e' w ∧ w ∉ insert v X := by
        by_contra hall
        push Not at hall
        exact hnc' hall
      have hr'X : r' ∉ X := fun hx ↦ hr'ins (mem_insert_of_mem v hx)
      obtain ⟨_, r₁, hr₁inc, _, p₁, hp₁⟩ :=
        (mem_edgeComponent_loopClosure_selfLoop_iff hrX).mp he'
      have hp_final : ∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X := by
        by_cases heq : r₁ = r'
        · subst heq; exact ⟨p₁, hp₁⟩
        · have hadj : G.Adj r₁ r' := by
            have h1 := loopClosure_inc_iff.mp hr₁inc
            have h2 := loopClosure_inc_iff.mp hr'inc
            induction e' using Sym2.ind with
            | _ a b =>
              rcases h1.1 with hdiag | hedge
              · rw [Sym2.mk_isDiag_iff] at hdiag
                subst hdiag
                have ha : r₁ = a := by simpa using h1.2
                have hb : r' = a := by simpa using h2.2
                exact (heq (ha.trans hb.symm)).elim
              · rw [SimpleGraph.mem_edgeSet] at hedge
                rcases Sym2.mem_iff.mp h1.2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp h2.2 with rfl | rfl
                · exact (heq rfl).elim
                · exact hedge
                · exact hedge.symm
                · exact (heq rfl).elim
          refine ⟨p₁.append hadj.toWalk, fun w hw ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
          rcases hw with hw₁ | hw₂
          · exact hp₁ w hw₁
          · simp only [SimpleGraph.Adj.support_toWalk, List.tail_cons, List.mem_singleton] at hw₂
            subst hw₂
            exact hr'X
      have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem hr'inc hr'ins
      exact ih r' hr'ins hp_final e' (hcomp ▸ mem_edgeComponent_self hr'inc.edge_mem) hnc'

private theorem vertexCopWinFrom_of_edgeCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {e : Sym2 V} {rem : ℕ} (h : EdgeCopWinFrom (loopClosure G) k X e rem) :
    ∀ r : V, r ∉ X → s(r, r) ∈ edgeComponent (loopClosure G) X e →
      G.VertexCopWinFrom k X r rem := by
  induction h with
  | @drop X X' e rem hsub hX' _ ih =>
    intro r hrX hrr
    have heH := mem_edgeSet_of_mem_edgeComponent hrr
    have hrr' : s(r, r) ∈ edgeComponent (loopClosure G) X' e :=
      edgeComponent_mono_of_subset hsub heH hrr
    have he_eq : edgeComponent (loopClosure G) X' e =
        edgeComponent (loopClosure G) X' s(r, r) :=
      (edgeComponent_eq_of_mem hrr').symm
    refine .drop hsub hX' fun r' hr'X' ⟨p, hp⟩ ↦ ?_
    have hmem : s(r', r') ∈ edgeComponent (loopClosure G) X' e := by
      rw [he_eq, mem_edgeComponent_loopClosure_selfLoop_iff (fun hx ↦ hrX (hsub hx))]
      exact ⟨by simp, r', by simp, hr'X', p, hp⟩
    have hnc : ¬ IsCapturedBy (loopClosure G) X' s(r', r') := by
      rwa [isCapturedBy_loopClosure_selfLoop_iff]
    exact ih _ hmem hnc r' hr'X' (mem_edgeComponent_self (by simp))
  | @place X v e rem hfin hcard _ ih =>
    intro r hrX hrr
    have he_eq : edgeComponent (loopClosure G) X e =
        edgeComponent (loopClosure G) X s(r, r) :=
      (edgeComponent_eq_of_mem hrr).symm
    refine .place v hfin hcard fun r' hr'ins ⟨p, hp⟩ ↦ ?_
    have hr'X : r' ∉ X := fun hx ↦ hr'ins (mem_insert_of_mem v hx)
    have hmem : s(r', r') ∈ edgeComponent (loopClosure G) X e := by
      rw [he_eq, mem_edgeComponent_loopClosure_selfLoop_iff hrX]
      exact ⟨by simp, r', by simp, hr'X, p, hp⟩
    have hnc : ¬ IsCapturedBy (loopClosure G) (insert v X) s(r', r') := by
      rwa [isCapturedBy_loopClosure_selfLoop_iff]
    exact ih _ hmem hnc r' hr'ins (mem_edgeComponent_self (by simp))

private theorem monEdgeCopWinFrom_of_monVertexCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {r : V} {rem : ℕ} (h : G.MonVertexCopWinFrom k X r rem) :
    ∀ e ∈ edgeComponent (loopClosure G) X s(r, r),
      ¬ IsCapturedBy (loopClosure G) X e →
      MonEdgeCopWinFrom (loopClosure G) k X e rem := by
  induction h with
  | @drop X X' r rem hsub hX' hmono _ ih =>
    intro e he hnc
    by_cases hrX : r ∈ X
    · have hcap_rr : ∀ v, (loopClosure G).Inc s(r, r) v → v ∈ X := by
        simpa [loopClosure_inc_iff] using hrX
      rw [edgeComponent_eq_singleton_of_captured (by simp) hcap_rr, mem_singleton_iff] at he
      subst he
      exact (hnc hcap_rr).elim
    · have hrX' : r ∉ X' := fun hx ↦ hrX (hsub hx)
      have he_eqX : edgeComponent (loopClosure G) X e =
          edgeComponent (loopClosure G) X s(r, r) := edgeComponent_eq_of_mem he
      have he_eqX' : edgeComponent (loopClosure G) X' e =
          edgeComponent (loopClosure G) X' s(r, r) := by
        obtain ⟨_, r₀, hr₀inc, hr₀X, p₀, hp₀⟩ :=
          (mem_edgeComponent_loopClosure_selfLoop_iff hrX).mp he
        apply edgeComponent_eq_of_mem
        rw [mem_edgeComponent_loopClosure_selfLoop_iff hrX']
        exact ⟨hr₀inc.edge_mem, r₀, hr₀inc, fun hx ↦ hr₀X (hsub hx),
          p₀, fun w hw hx ↦ hp₀ w hw (hsub hx)⟩
      have hmono_edge : edgeComponent (loopClosure G) X' e ⊆
          edgeComponent (loopClosure G) X e := by
        rw [he_eqX', he_eqX]
        intro f hf
        obtain ⟨hfE, r₁, hr₁inc, hr₁X', p₁, hp₁⟩ :=
          (mem_edgeComponent_loopClosure_selfLoop_iff hrX').mp hf
        obtain ⟨q₁, hq₁⟩ := hmono r₁ hr₁X' ⟨p₁, hp₁⟩
        rw [mem_edgeComponent_loopClosure_selfLoop_iff hrX]
        exact ⟨hfE, r₁, hr₁inc, hq₁ r₁ q₁.end_mem_support, q₁, hq₁⟩
      refine .drop hsub hX' hmono_edge fun e' he' hnc' ↦ ?_
      rw [he_eqX'] at he'
      obtain ⟨_, r₁, hr₁inc, hr₁X', p₁, hp₁⟩ :=
        (mem_edgeComponent_loopClosure_selfLoop_iff hrX').mp he'
      have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem hr₁inc hr₁X'
      exact ih r₁ hr₁X' ⟨p₁, hp₁⟩ e' (hcomp ▸ mem_edgeComponent_self hr₁inc.edge_mem) hnc'
  | @place X v r rem hfin hcard _ ih =>
    intro e he hnc
    by_cases hrX : r ∈ X
    · have hcap_rr : ∀ w, (loopClosure G).Inc s(r, r) w → w ∈ X := by
        simpa [loopClosure_inc_iff] using hrX
      rw [edgeComponent_eq_singleton_of_captured (by simp) hcap_rr, mem_singleton_iff] at he
      subst he
      exact (hnc hcap_rr).elim
    · have he_eq : edgeComponent (loopClosure G) X e =
          edgeComponent (loopClosure G) X s(r, r) := edgeComponent_eq_of_mem he
      refine .place v hfin hcard fun e' he' hnc' ↦ ?_
      rw [he_eq] at he'
      obtain ⟨r', hr'inc, hr'ins⟩ : ∃ w, (loopClosure G).Inc e' w ∧ w ∉ insert v X := by
        by_contra hall
        push Not at hall
        exact hnc' hall
      have hr'X : r' ∉ X := fun hx ↦ hr'ins (mem_insert_of_mem v hx)
      obtain ⟨_, r₁, hr₁inc, _, p₁, hp₁⟩ :=
        (mem_edgeComponent_loopClosure_selfLoop_iff hrX).mp he'
      have hp_final : ∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X := by
        by_cases heq : r₁ = r'
        · subst heq; exact ⟨p₁, hp₁⟩
        · have hadj : G.Adj r₁ r' := by
            have h1 := loopClosure_inc_iff.mp hr₁inc
            have h2 := loopClosure_inc_iff.mp hr'inc
            induction e' using Sym2.ind with
            | _ a b =>
              rcases h1.1 with hdiag | hedge
              · rw [Sym2.mk_isDiag_iff] at hdiag
                subst hdiag
                have ha : r₁ = a := by simpa using h1.2
                have hb : r' = a := by simpa using h2.2
                exact (heq (ha.trans hb.symm)).elim
              · rw [SimpleGraph.mem_edgeSet] at hedge
                rcases Sym2.mem_iff.mp h1.2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp h2.2 with rfl | rfl
                · exact (heq rfl).elim
                · exact hedge
                · exact hedge.symm
                · exact (heq rfl).elim
          refine ⟨p₁.append hadj.toWalk, fun w hw ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
          rcases hw with hw₁ | hw₂
          · exact hp₁ w hw₁
          · simp only [SimpleGraph.Adj.support_toWalk, List.tail_cons, List.mem_singleton] at hw₂
            subst hw₂
            exact hr'X
      have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem hr'inc hr'ins
      exact ih r' hr'ins hp_final e' (hcomp ▸ mem_edgeComponent_self hr'inc.edge_mem) hnc'

private theorem monVertexCopWinFrom_of_monEdgeCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {e : Sym2 V} {rem : ℕ} (h : MonEdgeCopWinFrom (loopClosure G) k X e rem) :
    ∀ r : V, r ∉ X → s(r, r) ∈ edgeComponent (loopClosure G) X e →
      G.MonVertexCopWinFrom k X r rem := by
  induction h with
  | @drop X X' e rem hsub hX' hmono _ ih =>
    intro r hrX hrr
    have heH := mem_edgeSet_of_mem_edgeComponent hrr
    have hrr' : s(r, r) ∈ edgeComponent (loopClosure G) X' e :=
      edgeComponent_mono_of_subset hsub heH hrr
    have he_eqX : edgeComponent (loopClosure G) X e =
        edgeComponent (loopClosure G) X s(r, r) := (edgeComponent_eq_of_mem hrr).symm
    have he_eqX' : edgeComponent (loopClosure G) X' e =
        edgeComponent (loopClosure G) X' s(r, r) := (edgeComponent_eq_of_mem hrr').symm
    refine .drop hsub hX' (fun r' hr'X' ⟨p, hp⟩ ↦ ?_) (fun r' hr'X' ⟨p, hp⟩ ↦ ?_)
    · have hmem' : s(r', r') ∈ edgeComponent (loopClosure G) X' e := by
        rw [he_eqX', mem_edgeComponent_loopClosure_selfLoop_iff (fun hx ↦ hrX (hsub hx))]
        exact ⟨by simp, r', by simp, hr'X', p, hp⟩
      have hmemX := hmono hmem'
      rw [he_eqX, mem_edgeComponent_loopClosure_selfLoop_iff hrX] at hmemX
      obtain ⟨_, r₁, hr₁inc, _, q, hq⟩ := hmemX
      have hr₁ : r₁ = r' := by simpa using (loopClosure_inc_iff.mp hr₁inc).2
      subst hr₁
      exact ⟨q, hq⟩
    · have hmem : s(r', r') ∈ edgeComponent (loopClosure G) X' e := by
        rw [he_eqX', mem_edgeComponent_loopClosure_selfLoop_iff (fun hx ↦ hrX (hsub hx))]
        exact ⟨by simp, r', by simp, hr'X', p, hp⟩
      have hnc : ¬ IsCapturedBy (loopClosure G) X' s(r', r') := by
        rwa [isCapturedBy_loopClosure_selfLoop_iff]
      exact ih _ hmem hnc r' hr'X' (mem_edgeComponent_self (by simp))
  | @place X v e rem hfin hcard _ ih =>
    intro r hrX hrr
    have he_eq : edgeComponent (loopClosure G) X e =
        edgeComponent (loopClosure G) X s(r, r) := (edgeComponent_eq_of_mem hrr).symm
    refine .place v hfin hcard fun r' hr'ins ⟨p, hp⟩ ↦ ?_
    have hr'X : r' ∉ X := fun hx ↦ hr'ins (mem_insert_of_mem v hx)
    have hmem : s(r', r') ∈ edgeComponent (loopClosure G) X e := by
      rw [he_eq, mem_edgeComponent_loopClosure_selfLoop_iff hrX]
      exact ⟨by simp, r', by simp, hr'X, p, hp⟩
    have hnc : ¬ IsCapturedBy (loopClosure G) (insert v X) s(r', r') := by
      rwa [isCapturedBy_loopClosure_selfLoop_iff]
    exact ih _ hmem hnc r' hr'ins (mem_edgeComponent_self (by simp))

/-- Equivalence between $\mathrm{CR}^k_q(G^\circ)$ and the vertex-robber placement game on $G$. -/
theorem isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    IsEdgeCopWin (loopClosure G) k q ↔ G.IsVertexPlacementCopWin k q := by
  rw [isEdgeCopWin_iff, SimpleGraph.isVertexPlacementCopWin_iff]
  constructor
  · intro h r
    exact vertexCopWinFrom_of_edgeCopWinFrom (h s(r, r) (by simp)) r (notMem_empty r)
      (mem_edgeComponent_self (by simp))
  · intro h e he
    obtain ⟨u, v, huv⟩ := (loopClosure G).exists_isLink_of_mem_edgeSet he
    have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem huv.inc_left (notMem_empty u)
    have hnc : ¬ IsCapturedBy (loopClosure G) ∅ e := by
      rw [isCapturedBy_iff]
      intro hcap
      exact hcap u huv.inc_left
    exact edgeCopWinFrom_of_vertexCopWinFrom (h u) e (hcomp ▸ mem_edgeComponent_self he) hnc

/-- Equivalence between $\mathrm{mon\text{-}CR}^k_q(G^\circ)$ and the monotone vertex-robber
placement game on $G$. -/
theorem isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    IsMonEdgeCopWin (loopClosure G) k q ↔ G.IsMonVertexPlacementCopWin k q := by
  rw [isMonEdgeCopWin_iff, SimpleGraph.isMonVertexPlacementCopWin_iff]
  constructor
  · intro h r
    exact monVertexCopWinFrom_of_monEdgeCopWinFrom (h s(r, r) (by simp)) r (notMem_empty r)
      (mem_edgeComponent_self (by simp))
  · intro h e he
    obtain ⟨u, v, huv⟩ := (loopClosure G).exists_isLink_of_mem_edgeSet he
    have hcomp := edgeComponent_eq_selfLoop_of_inc_notMem huv.inc_left (notMem_empty u)
    have hnc : ¬ IsCapturedBy (loopClosure G) ∅ e := by
      rw [isCapturedBy_iff]
      intro hcap
      exact hcap u huv.inc_left
    exact monEdgeCopWinFrom_of_monVertexCopWinFrom (h u) e
      (hcomp ▸ mem_edgeComponent_self he) hnc

end SimpleGraph.PlacementCopRobber
