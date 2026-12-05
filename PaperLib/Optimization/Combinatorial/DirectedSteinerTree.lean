/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import PaperLib.Combinatorics.Digraph.RootedForest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Infix

/-!
# Directed Steiner Tree, Out-Arborescence Reduction, and Path-Based Flow LP Relaxation

Under standard Lean axioms, this module develops the combinatorial optimization foundations of the
Directed Steiner Tree (DST) problem and its standard path-based flow linear programming relaxation
`(FLP)` on finite directed graphs (`Digraph V`):

1. **Finite arc finsets, simple directed paths, and arc membership**:
   `PaperLib.Digraph.arcFinset`, simple directed vertex lists `PaperLib.Digraph.IsSimpleDirPath`,
   contiguous two-vertex arc incidence `PaperLib.Digraph.arcMemDirPath`, loop-erasure existence
   `PaperLib.Digraph.IsSimpleDirPath.exists_of_reflTransGen`, and the finite enumeration
   `PaperLib.Digraph.simpleDirPaths` on `[Fintype V]`.
2. **Directed Steiner Tree problem and out-arborescence reduction**:
   spanning Steiner subdigraphs `PaperLib.Digraph.IsSteinerSubgraph`, linear arc cost
   `PaperLib.Digraph.steinerCost`, optimal Steiner cost `PaperLib.Digraph.optSteinerCost` with
   unconditional finite attainment
   `PaperLib.Digraph.exists_isSteinerSubgraph_steinerCost_eq_optSteinerCost`, and the shortest-path
   parent-selection theorem `PaperLib.Digraph.IsSteinerSubgraph.exists_isOutForest_subdigraph`
   reducing any feasible Steiner subdigraph under nonnegative arc costs to a spanning out-forest
   (arborescence rooted at `r`) of no greater cost.
3. **Standard path-based flow LP relaxation `(FLP)` and cut lower bounds**:
   path-flow feasibility `PaperLib.Digraph.IsFlowLPFeasible`, LP objective
   `PaperLib.Digraph.flowLPCost`, optimal LP value `PaperLib.Digraph.optFlowLPCost`, integer-to-LP
   embedding `PaperLib.Digraph.IsSteinerSubgraph.exists_isFlowLPFeasible`, the relaxation lower
   bound `PaperLib.Digraph.optFlowLPCost_le_optSteinerCost`, and the `r`–`t` directed cut capacity
   inequality `PaperLib.Digraph.IsFlowLPFeasible.cut_capacity_ge_one`.

## Main definitions

- `PaperLib.Digraph.arcFinset`: the finite set of directed arcs `(u, v)` of a digraph on
  `[Fintype V]`.
- `PaperLib.Digraph.IsSimpleDirPath`, `PaperLib.Digraph.arcMemDirPath`,
  `PaperLib.Digraph.simpleDirPaths`: simple directed paths, contiguous arc incidence, and finite
  path enumeration.
- `PaperLib.Digraph.IsSteinerSubgraph`, `PaperLib.Digraph.steinerCost`,
  `PaperLib.Digraph.optSteinerCost`: Steiner subdigraphs, linear arc cost, and optimal DST cost.
- `PaperLib.Digraph.IsFlowLPFeasible`, `PaperLib.Digraph.flowLPCost`,
  `PaperLib.Digraph.optFlowLPCost`: path-based flow LP relaxation `(FLP)` and its optimal value.

## Main results

- `PaperLib.Digraph.IsSimpleDirPath.adj_of_arcMemDirPath`,
  `PaperLib.Digraph.IsSimpleDirPath.exists_of_reflTransGen`,
  `PaperLib.Digraph.mem_simpleDirPaths_iff`: loop-erasure existence and finite path membership.
- `PaperLib.Digraph.exists_isSteinerSubgraph_steinerCost_eq_optSteinerCost`,
  `PaperLib.Digraph.IsSteinerSubgraph.exists_isOutForest`,
  `PaperLib.Digraph.IsSteinerSubgraph.exists_isOutForest_subdigraph`: optimal DST attainment and
  out-arborescence reduction under nonnegative arc weights.
- `PaperLib.Digraph.IsSteinerSubgraph.exists_isFlowLPFeasible_eq`,
  `PaperLib.Digraph.IsSteinerSubgraph.exists_isFlowLPFeasible`,
  `PaperLib.Digraph.optFlowLPCost_le_optSteinerCost`,
  `PaperLib.Digraph.IsFlowLPFeasible.cut_capacity_ge_one`: flow LP relaxation lower bound and
  directed cut capacity inequality.

## References

- F. K. Hwang and D. S. Richards, *Steiner tree problems*, Networks **22** (1992), no. 1, 55–89,
  doi:10.1002/net.3230220105.
- F. K. Hwang, D. S. Richards, and P. Winter, *The Steiner Tree Problem*, Annals of Discrete
  Mathematics, vol. 53, North-Holland, Amsterdam, 1992, ISBN 0-444-89098-X.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics, vol. 21, Springer, Berlin, 2012, doi:10.1007/3-540-29297-7.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics, vol. 24, Springer-Verlag, Berlin, 2003.
-/

public section

open Finset Function Relation

namespace PaperLib.Digraph

/-! ### 1. Finite Arc Finsets, Simple Directed Paths, and Arc Membership -/

section ArcFinset
variable {V : Type*} [Fintype V]

/-- The finite set of directed arcs `(u, v)` of a digraph `D` on a finite vertex type `V`,
using `Classical.decPred` to avoid decidability diamonds. -/
@[expose] noncomputable def arcFinset (D : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p ↦ D.Adj p.1 p.2) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.Digraph.arcFinset`. -/
lemma arcFinset_def (D : Digraph V) :
    arcFinset D =
      @Finset.filter (V × V) (fun p ↦ D.Adj p.1 p.2) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `PaperLib.Digraph.arcFinset`. -/
@[simp, grind =] theorem mem_arcFinset_iff {D : Digraph V} {e : V × V} :
    e ∈ arcFinset D ↔ D.Adj e.1 e.2 := by simp [arcFinset_def]

/-- `PaperLib.Digraph.arcFinset` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem arcFinset_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    arcFinset D₁ ⊆ arcFinset D₂ := fun _ he ↦
  mem_arcFinset_iff.mpr (h (mem_arcFinset_iff.mp he))

/-- The cardinality of `arcFinset D` equals `D.arcCount`. -/
theorem card_arcFinset_eq_arcCount (D : Digraph V) : (arcFinset D).card = D.arcCount := by
  classical rw [_root_.Digraph.arcCount_eq_card_filter, arcFinset_def]

/-- The empty digraph `⊥` has empty arc finset. -/
@[simp] theorem arcFinset_bot : arcFinset (⊥ : Digraph V) = ∅ := by ext e; simp

end ArcFinset

section SimpleDirPaths
variable {V : Type*}

/-- A vertex list `P : List V` is a simple directed path from `r` to `t` in `G` if `P` has no
duplicate vertices, consecutive vertices are adjacent in `G`, `P` starts at `r`, and `P` ends at
`t`. -/
@[expose] def IsSimpleDirPath (G : Digraph V) (r t : V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some r ∧ P.getLast? = some t

/-- Definitional unfolding of `PaperLib.Digraph.IsSimpleDirPath`. -/
lemma isSimpleDirPath_def (G : Digraph V) (r t : V) (P : List V) :
    IsSimpleDirPath G r t P =
      (P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some r ∧ P.getLast? = some t) := rfl

/-- Characterization of `PaperLib.Digraph.IsSimpleDirPath`. -/
theorem isSimpleDirPath_iff {G : Digraph V} {r t : V} {P : List V} :
    IsSimpleDirPath G r t P ↔
      P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some r ∧ P.getLast? = some t := .rfl

/-- A simple directed path has no duplicate vertices. -/
theorem IsSimpleDirPath.nodup {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) : P.Nodup := hP.1

/-- Consecutive vertices of a simple directed path are adjacent in `G`. -/
theorem IsSimpleDirPath.isChain {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) : P.IsChain G.Adj := hP.2.1

/-- The first vertex of a simple directed path from `r` to `t` is `r`. -/
theorem IsSimpleDirPath.head?_eq {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) : P.head? = some r := hP.2.2.1

/-- The last vertex of a simple directed path from `r` to `t` is `t`. -/
theorem IsSimpleDirPath.getLast?_eq {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) : P.getLast? = some t := hP.2.2.2

/-- A simple directed path is nonempty. -/
theorem IsSimpleDirPath.ne_nil {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) : P ≠ [] := fun h ↦ by have hh := hP.head?_eq; simp [h] at hh

/-- Simple directed paths are preserved under spanning subdigraph inclusion. -/
theorem IsSimpleDirPath.mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {r t : V} {P : List V}
    (hP : IsSimpleDirPath G₁ r t P) : IsSimpleDirPath G₂ r t P :=
  ⟨hP.nodup, hP.isChain.imp fun _ _ h ↦ hle h, hP.head?_eq, hP.getLast?_eq⟩

/-- The singleton list `[r]` is a simple directed path from `r` to `r`. -/
theorem isSimpleDirPath_singleton (G : Digraph V) (r : V) : IsSimpleDirPath G r r [r] :=
  ⟨List.nodup_singleton r, List.isChain_singleton r, rfl, rfl⟩

/-- The directed arc `(u, v)` lies on the vertex list `P` if `[u, v]` is a contiguous infix of `P`.
-/
@[expose] def arcMemDirPath (u v : V) (P : List V) : Prop := [u, v] <:+: P

/-- Definitional unfolding of `PaperLib.Digraph.arcMemDirPath`. -/
lemma arcMemDirPath_def (u v : V) (P : List V) : arcMemDirPath u v P = ([u, v] <:+: P) := rfl

/-- Characterization of `PaperLib.Digraph.arcMemDirPath`. -/
@[simp, grind =] theorem arcMemDirPath_iff {u v : V} {P : List V} :
    arcMemDirPath u v P ↔ [u, v] <:+: P := .rfl

/-- Every directed arc `(u, v)` occurring on a simple directed path in `G` is an arc of `G`. -/
theorem IsSimpleDirPath.adj_of_arcMemDirPath {G : Digraph V} {r t u v : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) (huv : arcMemDirPath u v P) : G.Adj u v :=
  (List.isChain_cons_cons.mp (hP.isChain.infix (arcMemDirPath_iff.mp huv))).1

private lemma head?_append_singleton_of_head?_eq {L : List V} {r : V} (t : V)
    (hh : L.head? = some r) : (L ++ [t]).head? = some r := by
  cases L with | nil => simp at hh | cons _ _ => simp_all

private lemma isSimpleDirPath_append_of_notMem {G : Digraph V} {r w t : V} {P : List V}
    (hP : IsSimpleDirPath G r w P) (hwt : G.Adj w t) (ht : t ∉ P) :
    IsSimpleDirPath G r t (P ++ [t]) := by
  refine ⟨?_, ?_, head?_append_singleton_of_head?_eq t hP.head?_eq, by simp⟩
  · rw [List.nodup_append]
    exact ⟨hP.nodup, List.nodup_singleton t, fun x hx y hy ↦ by
      rw [List.mem_singleton.mp hy]; rintro rfl; exact ht hx⟩
  · rw [List.isChain_append]
    refine ⟨hP.isChain, List.isChain_singleton t, fun x hx y hy ↦ ?_⟩
    rw [hP.getLast?_eq, Option.mem_some_iff] at hx
    rw [List.head?_singleton, Option.mem_some_iff] at hy
    subst hx; subst hy; exact hwt

private lemma isSimpleDirPath_prefix_of_mem {G : Digraph V} {r t : V} {P : List V}
    (hP : IsSimpleDirPath G r t P) {z : V} (hz : z ∈ P) :
    ∃ Q : List V, IsSimpleDirPath G r z Q := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hz
  refine ⟨L₁ ++ [z], hP.nodup.sublist ((List.append_sublist_append_left L₁).mpr
    (List.singleton_sublist.mpr List.mem_cons_self)),
    hP.isChain.infix ⟨[], L₂, by simp⟩, ?_, by simp⟩
  cases L₁ with
  | nil =>
    have hh := hP.head?_eq
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; simp [hh]
  | cons a L₁' =>
    have hh := hP.head?_eq
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh; simp [hh]

/-- **Loop-erasure existence of simple directed paths**: if `t` is reachable from `r` in `G`, then
there exists a simple directed path `P` from `r` to `t` in `G`. -/
theorem IsSimpleDirPath.exists_of_reflTransGen {G : Digraph V} {r t : V}
    (h : Relation.ReflTransGen G.Adj r t) : ∃ P : List V, IsSimpleDirPath G r t P := by
  induction h with
  | refl => exact ⟨[r], isSimpleDirPath_singleton G r⟩
  | @tail w t _ hwt ih =>
    obtain ⟨P, hP⟩ := ih; classical
    by_cases ht : t ∈ P
    · exact isSimpleDirPath_prefix_of_mem hP ht
    · exact ⟨P ++ [t], isSimpleDirPath_append_of_notMem hP hwt ht⟩

/-- The finite set of all simple directed paths from `r` to `t` in a finite digraph `G`. -/
@[expose] noncomputable def simpleDirPaths [Fintype V] (G : Digraph V) (r t : V) :
    Finset (List V) := by
  classical
  exact ((Finset.univ : Finset (Fin (Fintype.card V + 1))).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k.1 ↦ (Finset.univ : Finset V)).image List.ofFn).filter
    (IsSimpleDirPath G r t)

/-- Membership in `simpleDirPaths G r t` characterizes `IsSimpleDirPath G r t P`. -/
@[simp] theorem mem_simpleDirPaths_iff [Fintype V] {G : Digraph V} {r t : V} {P : List V} :
    P ∈ simpleDirPaths G r t ↔ IsSimpleDirPath G r t P := by
  classical
  unfold simpleDirPaths
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hP
  rw [Finset.mem_biUnion]
  refine ⟨⟨P.length, Nat.lt_succ_of_le hP.nodup.length_le_card⟩, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  exact ⟨fun i : Fin P.length ↦ P[i.1], Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, by simp⟩

end SimpleDirPaths

/-! ### 2. Directed Steiner Tree (DST) Problem & WLOG Out-Arborescence Reduction -/

section SteinerTree
variable {V : Type*}

/-- A spanning subdigraph `T` of `G` is a Steiner subdigraph for root `r` and terminal set `K` if
`T ≤ G` and every terminal `t ∈ K` is reachable from `r` along directed arcs of `T`. -/
@[expose] def IsSteinerSubgraph (G : Digraph V) (r : V) (K : Finset V) (T : Digraph V) : Prop :=
  T ≤ G ∧ ∀ t ∈ K, Relation.ReflTransGen T.Adj r t

/-- Definitional unfolding of `PaperLib.Digraph.IsSteinerSubgraph`. -/
lemma isSteinerSubgraph_def (G : Digraph V) (r : V) (K : Finset V) (T : Digraph V) :
    IsSteinerSubgraph G r K T = (T ≤ G ∧ ∀ t ∈ K, Relation.ReflTransGen T.Adj r t) := rfl

/-- Characterization of `PaperLib.Digraph.IsSteinerSubgraph`. -/
theorem isSteinerSubgraph_iff {G : Digraph V} {r : V} {K : Finset V} {T : Digraph V} :
    IsSteinerSubgraph G r K T ↔ T ≤ G ∧ ∀ t ∈ K, Relation.ReflTransGen T.Adj r t := .rfl

/-- A Steiner subdigraph of `G` is a spanning subdigraph of `G`. -/
theorem IsSteinerSubgraph.le {G : Digraph V} {r : V} {K : Finset V} {T : Digraph V}
    (hT : IsSteinerSubgraph G r K T) : T ≤ G := hT.1

/-- Every terminal `t ∈ K` is reachable from `r` in a Steiner subdigraph `T`. -/
theorem IsSteinerSubgraph.reachable {G : Digraph V} {r : V} {K : Finset V} {T : Digraph V}
    (hT : IsSteinerSubgraph G r K T) {t : V} (ht : t ∈ K) :
    Relation.ReflTransGen T.Adj r t := hT.2 t ht

/-- Being a Steiner subdigraph is monotone in the ambient digraph `G`. -/
theorem IsSteinerSubgraph.mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {r : V} {K : Finset V}
    {T : Digraph V} (hT : IsSteinerSubgraph G₁ r K T) : IsSteinerSubgraph G₂ r K T :=
  ⟨hT.le.trans hle, fun _ ht ↦ hT.reachable ht⟩

private def hasWalkLen (T : Digraph V) (r v : V) (n : ℕ) : Prop :=
  ∃ p : TauCeti.ArrowWalk T.AdjHom r v, TauCeti.ArrowWalk.length (Q := T.AdjHom) p = n

private lemma exists_hasWalkLen {T : Digraph V} {r v : V} (hv : Relation.ReflTransGen T.Adj r v) :
    ∃ n : ℕ, hasWalkLen T r v n := by
  obtain ⟨p⟩ := _root_.Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hv
  exact ⟨TauCeti.ArrowWalk.length (Q := T.AdjHom) p, p, rfl⟩

private noncomputable def shortestWalkDist {T : Digraph V} {r v : V}
    (hv : Relation.ReflTransGen T.Adj r v) : ℕ :=
  @Nat.find (hasWalkLen T r v) (Classical.decPred _) (exists_hasWalkLen hv)

private lemma shortestWalkDist_spec {T : Digraph V} {r v : V}
    (hv : Relation.ReflTransGen T.Adj r v) : hasWalkLen T r v (shortestWalkDist hv) :=
  @Nat.find_spec (hasWalkLen T r v) (Classical.decPred _) (exists_hasWalkLen hv)

private lemma shortestWalkDist_le {T : Digraph V} {r v : V}
    (hv : Relation.ReflTransGen T.Adj r v) {n : ℕ} (hn : hasWalkLen T r v n) :
    shortestWalkDist hv ≤ n :=
  @Nat.find_min' (hasWalkLen T r v) (Classical.decPred _) (exists_hasWalkLen hv) n hn

private lemma exists_parent_shortestWalkDist {T : Digraph V} {r v : V}
    (hv : Relation.ReflTransGen T.Adj r v) (hvr : v ≠ r) :
    ∃ u : V, T.Adj u v ∧ ∃ hu : Relation.ReflTransGen T.Adj r u,
      shortestWalkDist hu + 1 = shortestWalkDist hv := by
  let _instQuiver : Quiver V := ⟨T.AdjHom⟩
  obtain ⟨p, hp⟩ := shortestWalkDist_spec hv
  cases p with
  | nil => exact (hvr rfl).elim
  | @cons u _ q e =>
    have hu : Relation.ReflTransGen T.Adj r u :=
      _root_.Digraph.nonempty_arrowWalk_iff_reflTransGen.mp (Nonempty.intro q)
    have hle₁ : shortestWalkDist hu ≤ TauCeti.ArrowWalk.length (Q := T.AdjHom) q :=
      shortestWalkDist_le hu ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := shortestWalkDist_spec hu
    have hle₂ : shortestWalkDist hv ≤ shortestWalkDist hu + 1 :=
      shortestWalkDist_le hv ⟨q'.cons e, by
        change TauCeti.ArrowWalk.length (Q := T.AdjHom) q' + 1 = _; omega⟩
    have hp_len :
        TauCeti.ArrowWalk.length (Q := T.AdjHom) (TauCeti.ArrowWalk.cons q e) =
          TauCeti.ArrowWalk.length (Q := T.AdjHom) q + 1 := rfl
    rw [hp_len] at hp
    exact ⟨u, e.down, hu, by omega⟩

section FiniteSteiner
variable [Fintype V]

/-- Total arc cost of a finite digraph `T` under arc weight function `c : V × V → ℝ`. -/
@[expose] noncomputable def steinerCost (c : V × V → ℝ) (T : Digraph V) : ℝ :=
  ∑ e ∈ arcFinset T, c e

/-- Definitional unfolding of `PaperLib.Digraph.steinerCost`. -/
lemma steinerCost_def (c : V × V → ℝ) (T : Digraph V) :
    steinerCost c T = ∑ e ∈ arcFinset T, c e := rfl

/-- The Steiner cost of `T` is nonnegative whenever all arcs of `T` have nonnegative weight. -/
theorem steinerCost_nonneg {c : V × V → ℝ} {T : Digraph V}
    (hc : ∀ u v, T.Adj u v → 0 ≤ c (u, v)) : 0 ≤ steinerCost c T :=
  Finset.sum_nonneg fun e he ↦ hc e.1 e.2 (mem_arcFinset_iff.mp he)

/-- Monotonicity of `steinerCost` under spanning subdigraph inclusion when weights are nonnegative
on the larger digraph. -/
@[gcongr] theorem steinerCost_mono {c : V × V → ℝ} {T₁ T₂ : Digraph V}
    (hc : ∀ u v, T₂.Adj u v → 0 ≤ c (u, v)) (hle : T₁ ≤ T₂) :
    steinerCost c T₁ ≤ steinerCost c T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (arcFinset_mono hle) fun e he _ ↦
    hc e.1 e.2 (mem_arcFinset_iff.mp he)

/-- Optimal Directed Steiner Tree cost on `G` with root `r`, terminals `K`, and arc weights `c`. -/
@[expose] noncomputable def optSteinerCost (G : Digraph V) (c : V × V → ℝ) (r : V)
    (K : Finset V) : ℝ :=
  sInf {cost : ℝ | ∃ T : Digraph V, IsSteinerSubgraph G r K T ∧ cost = steinerCost c T}

/-- Definitional unfolding of `PaperLib.Digraph.optSteinerCost`. -/
lemma optSteinerCost_def (G : Digraph V) (c : V × V → ℝ) (r : V) (K : Finset V) :
    optSteinerCost G c r K =
      sInf {cost : ℝ | ∃ T : Digraph V, IsSteinerSubgraph G r K T ∧ cost = steinerCost c T} := rfl

private noncomputable def steinerCostFinset (G : Digraph V) (c : V × V → ℝ)
    (r : V) (K : Finset V) : Finset ℝ := by
  classical exact (Finset.univ.filter (IsSteinerSubgraph G r K)).image (steinerCost c)

private lemma mem_steinerCostFinset_iff {G : Digraph V} {c : V × V → ℝ} {r : V}
    {K : Finset V} {cost : ℝ} :
    cost ∈ steinerCostFinset G c r K ↔
      ∃ T : Digraph V, IsSteinerSubgraph G r K T ∧ cost = steinerCost c T := by
  classical
  unfold steinerCostFinset; rw [Finset.mem_image]
  exact ⟨fun ⟨T, hT, h⟩ ↦ ⟨T, (Finset.mem_filter.mp hT).2, h.symm⟩,
    fun ⟨T, hT, h⟩ ↦ ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, h.symm⟩⟩

/-- Any feasible Steiner subdigraph `T` has cost at least `optSteinerCost G c r K`. -/
theorem optSteinerCost_le_of_isSteinerSubgraph {G : Digraph V} {c : V × V → ℝ} {r : V}
    {K : Finset V} {T : Digraph V} (hT : IsSteinerSubgraph G r K T) :
    optSteinerCost G c r K ≤ steinerCost c T := by
  let S := steinerCostFinset G c r K
  have hne : S.Nonempty := ⟨steinerCost c T, mem_steinerCostFinset_iff.mpr ⟨T, hT, rfl⟩⟩
  exact csInf_le ⟨S.min' hne, fun cost h ↦ S.min'_le cost (mem_steinerCostFinset_iff.mpr h)⟩
    ⟨T, hT, rfl⟩

/-- Whenever at least one feasible Steiner subdigraph exists on a finite digraph `G`, the infimum
`optSteinerCost G c r K` is attained by an optimal Steiner subdigraph. -/
theorem exists_isSteinerSubgraph_steinerCost_eq_optSteinerCost {G : Digraph V} {c : V × V → ℝ}
    {r : V} {K : Finset V} (hfeas : ∃ T : Digraph V, IsSteinerSubgraph G r K T) :
    ∃ T : Digraph V, IsSteinerSubgraph G r K T ∧ steinerCost c T = optSteinerCost G c r K := by
  obtain ⟨T₀, hT₀⟩ := hfeas
  let S := steinerCostFinset G c r K
  have hne : S.Nonempty := ⟨steinerCost c T₀, mem_steinerCostFinset_iff.mpr ⟨T₀, hT₀, rfl⟩⟩
  obtain ⟨T, hT, hcost⟩ := mem_steinerCostFinset_iff.mp (S.min'_mem hne)
  refine ⟨T, hT, le_antisymm ?_ (optSteinerCost_le_of_isSteinerSubgraph hT)⟩
  rw [← hcost]
  exact le_csInf ⟨steinerCost c T₀, T₀, hT₀, rfl⟩ fun cost' h ↦
    S.min'_le cost' (mem_steinerCostFinset_iff.mpr h)

/-- **WLOG Out-Arborescence Reduction**: under nonnegative arc weights `c`, any feasible Steiner
subdigraph `T` contains a spanning subdigraph `T' ≤ T` that is an out-forest (`T'.IsOutForest`,
hence a disjoint union of out-arborescences with `r` as a source) still reaching all terminals
`K` from `r` at cost `steinerCost c T' ≤ steinerCost c T`. -/
theorem IsSteinerSubgraph.exists_isOutForest_subdigraph {G : Digraph V} {c : V × V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 ≤ c (u, v)) {r : V} {K : Finset V} {T : Digraph V}
    (hT : IsSteinerSubgraph G r K T) :
    ∃ T' : Digraph V, IsSteinerSubgraph G r K T' ∧ T' ≤ T ∧ T'.IsOutForest ∧
      (∀ v, ¬ T'.Adj v r) ∧ steinerCost c T' ≤ steinerCost c T := by
  classical
  -- Step 1: Select a shortest-walk parent for every vertex reachable from `r` other than `r`.
  let parent (v : V) (hv : Relation.ReflTransGen T.Adj r v) (hvr : v ≠ r) : V :=
    (exists_parent_shortestWalkDist hv hvr).choose
  have hparent_adj : ∀ (v : V) (hv : Relation.ReflTransGen T.Adj r v) (hvr : v ≠ r),
      T.Adj (parent v hv hvr) v :=
    fun v hv hvr ↦ (exists_parent_shortestWalkDist hv hvr).choose_spec.1
  have hparent_dist : ∀ (v : V) (hv : Relation.ReflTransGen T.Adj r v) (hvr : v ≠ r),
      ∃ hu : Relation.ReflTransGen T.Adj r (parent v hv hvr),
        shortestWalkDist hu + 1 = shortestWalkDist hv :=
    fun v hv hvr ↦ (exists_parent_shortestWalkDist hv hvr).choose_spec.2
  let T' : Digraph V :=
    { Adj := fun u v ↦
        ∃ (hvr : v ≠ r) (hv : Relation.ReflTransGen T.Adj r v), parent v hv hvr = u }
  have hT'_le : T' ≤ T := by rintro u v ⟨hvr, hv, rfl⟩; exact hparent_adj v hv hvr
  -- Step 2: Shortest-walk distance increases strictly along arcs of `T'`, giving acyclicity.
  let distOrZero (v : V) : ℕ :=
    if hv : Relation.ReflTransGen T.Adj r v then shortestWalkDist hv else 0
  have hdist_eq : ∀ {w : V} (hw : Relation.ReflTransGen T.Adj r w),
      distOrZero w = shortestWalkDist hw := fun hw ↦ by dsimp only [distOrZero]; split_ifs; rfl
  have hdist_lt : ∀ {u v : V}, T'.Adj u v → distOrZero u < distOrZero v := by
    rintro u v ⟨hvr, hv, rfl⟩; obtain ⟨hu, hstep⟩ := hparent_dist v hv hvr
    rw [hdist_eq hu, hdist_eq hv]; omega
  have htrans_lt : ∀ {u v : V}, Relation.TransGen T'.Adj u v → distOrZero u < distOrZero v := by
    intro u v huv; induction huv with
    | single hadj => exact hdist_lt hadj | tail _ hadj ih => exact ih.trans (hdist_lt hadj)
  -- Step 3: Strong induction on shortest-walk distance shows `T'` still reaches every terminal.
  have hreach_T' : ∀ (n : ℕ) (v : V) (hv : Relation.ReflTransGen T.Adj r v),
      shortestWalkDist hv = n → Relation.ReflTransGen T'.Adj r v := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv hn; by_cases hvr : v = r
      · subst hvr; exact .refl
      · obtain ⟨hu, hstep⟩ := hparent_dist v hv hvr
        exact (ih (shortestWalkDist hu) (by omega) (parent v hv hvr) hu rfl).tail ⟨hvr, hv, rfl⟩
  exact ⟨T', ⟨hT'_le.trans hT.le, fun t ht ↦ hreach_T' _ t (hT.reachable ht) rfl⟩, hT'_le,
    ⟨fun v hvv ↦ Nat.lt_irrefl _ (htrans_lt hvv), by rintro _ _ v ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl⟩,
    by rintro v ⟨hrr, _, _⟩; exact hrr rfl,
    steinerCost_mono (fun u v huv ↦ hc u v (hT.le huv)) hT'_le⟩

end FiniteSteiner
end SteinerTree

/-! ### 3. Standard Path-Based Flow LP Relaxation `(FLP)` -/

section FlowLP

private lemma exists_arcMemDirPath_cut_of_mem_of_notMem {V : Type*} {r t : V} {S : Finset V}
    (hrS : r ∈ S) (htS : t ∉ S) :
    ∀ {P : List V}, P.head? = some r → P.getLast? = some t →
      ∃ u v : V, arcMemDirPath u v P ∧ u ∈ S ∧ v ∉ S
  | [], hh, _ => by simp at hh
  | [a], hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact (htS (hl ▸ hh ▸ hrS)).elim
  | a :: b :: L, hh, hl => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    by_cases hbS : b ∈ S
    · obtain ⟨u, v, huv, huS, hvS⟩ :=
        exists_arcMemDirPath_cut_of_mem_of_notMem hbS htS (P := b :: L) rfl hl
      obtain ⟨s, t', hst⟩ := arcMemDirPath_iff.mp huv
      exact ⟨u, v, arcMemDirPath_iff.mpr ⟨a :: s, t', by simpa using congrArg (a :: ·) hst⟩,
        huS, hvS⟩
    · exact ⟨a, b, arcMemDirPath_iff.mpr ⟨[], L, rfl⟩, hrS, hbS⟩

section FiniteFlowLP
variable {V : Type*} [Fintype V]

/-- Feasibility of a multicommodity arc-capacity vector `x` and path-flow assignment `f` in the
standard path-based flow LP relaxation `(FLP)` for Directed Steiner Tree with root `r` and
terminals `K`. -/
@[expose] def IsFlowLPFeasible (G : Digraph V) (r : V) (K : Finset V)
    (x : V × V → ℝ) (f : V → List V → ℝ) : Prop :=
  (∀ t ∈ K, ∑ P ∈ simpleDirPaths G r t, f t P = 1) ∧
  (∀ u v, G.Adj u v → ∀ t ∈ K,
    ∑ P ∈ @Finset.filter (List V) (arcMemDirPath u v) (Classical.decPred _)
      (simpleDirPaths G r t), f t P ≤ x (u, v)) ∧
  (∀ u v, G.Adj u v → 0 ≤ x (u, v)) ∧
  (∀ t ∈ K, ∀ P ∈ simpleDirPaths G r t, 0 ≤ f t P)

/-- Definitional unfolding of `PaperLib.Digraph.IsFlowLPFeasible`. -/
lemma isFlowLPFeasible_def (G : Digraph V) (r : V) (K : Finset V)
    (x : V × V → ℝ) (f : V → List V → ℝ) :
    IsFlowLPFeasible G r K x f =
      ((∀ t ∈ K, ∑ P ∈ simpleDirPaths G r t, f t P = 1) ∧
      (∀ u v, G.Adj u v → ∀ t ∈ K,
        ∑ P ∈ @Finset.filter (List V) (arcMemDirPath u v) (Classical.decPred _)
          (simpleDirPaths G r t), f t P ≤ x (u, v)) ∧
      (∀ u v, G.Adj u v → 0 ≤ x (u, v)) ∧
      (∀ t ∈ K, ∀ P ∈ simpleDirPaths G r t, 0 ≤ f t P)) := rfl

/-- Characterization of `PaperLib.Digraph.IsFlowLPFeasible`. -/
theorem isFlowLPFeasible_iff {G : Digraph V} {r : V} {K : Finset V}
    {x : V × V → ℝ} {f : V → List V → ℝ} :
    IsFlowLPFeasible G r K x f ↔
      (∀ t ∈ K, ∑ P ∈ simpleDirPaths G r t, f t P = 1) ∧
      (∀ u v, G.Adj u v → ∀ t ∈ K,
        ∑ P ∈ @Finset.filter (List V) (arcMemDirPath u v) (Classical.decPred _)
          (simpleDirPaths G r t), f t P ≤ x (u, v)) ∧
      (∀ u v, G.Adj u v → 0 ≤ x (u, v)) ∧
      (∀ t ∈ K, ∀ P ∈ simpleDirPaths G r t, 0 ≤ f t P) := .rfl

/-- Objective value `∑_{e ∈ A} c(e) x(e)` of a fractional arc vector `x` in `(FLP)`. -/
@[expose] noncomputable def flowLPCost (G : Digraph V) (c : V × V → ℝ) (x : V × V → ℝ) : ℝ :=
  ∑ e ∈ arcFinset G, c e * x e

/-- Definitional unfolding of `PaperLib.Digraph.flowLPCost`. -/
lemma flowLPCost_def (G : Digraph V) (c : V × V → ℝ) (x : V × V → ℝ) :
    flowLPCost G c x = ∑ e ∈ arcFinset G, c e * x e := rfl

/-- Optimal objective value of the path-based flow LP relaxation `(FLP)`. -/
@[expose] noncomputable def optFlowLPCost (G : Digraph V) (c : V × V → ℝ) (r : V)
    (K : Finset V) : ℝ :=
  sInf {cost : ℝ | ∃ x f, IsFlowLPFeasible G r K x f ∧ cost = flowLPCost G c x}

/-- Definitional unfolding of `PaperLib.Digraph.optFlowLPCost`. -/
lemma optFlowLPCost_def (G : Digraph V) (c : V × V → ℝ) (r : V) (K : Finset V) :
    optFlowLPCost G c r K =
      sInf {cost : ℝ | ∃ x f, IsFlowLPFeasible G r K x f ∧ cost = flowLPCost G c x} := rfl

/-- Any feasible solution `(x, f)` to `(FLP)` under nonnegative arc weights bounds
`optFlowLPCost G c r K` from above. -/
theorem optFlowLPCost_le_of_isFlowLPFeasible {G : Digraph V} {c : V × V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 ≤ c (u, v)) {r : V} {K : Finset V}
    {x : V × V → ℝ} {f : V → List V → ℝ} (hxf : IsFlowLPFeasible G r K x f) :
    optFlowLPCost G c r K ≤ flowLPCost G c x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, f, hxf, rfl⟩
  rintro cost ⟨x', f', hx'f', rfl⟩
  exact Finset.sum_nonneg fun e he ↦
    mul_nonneg (hc e.1 e.2 (mem_arcFinset_iff.mp he))
      (hx'f'.2.2.1 e.1 e.2 (mem_arcFinset_iff.mp he))

/-- **Integer-to-LP relaxation embedding**: every feasible Steiner subdigraph `T` induces a
feasible `(FLP)` solution `(x, f)` of cost at most `steinerCost c T`. -/
theorem IsSteinerSubgraph.exists_isFlowLPFeasible {G : Digraph V} {c : V × V → ℝ}
    {r : V} {K : Finset V} {T : Digraph V} (hT : IsSteinerSubgraph G r K T) :
    ∃ (x : V × V → ℝ) (f : V → List V → ℝ),
      IsFlowLPFeasible G r K x f ∧ flowLPCost G c x ≤ steinerCost c T := by
  classical
  let chosenPath {t : V} (ht : Relation.ReflTransGen T.Adj r t) : List V :=
    (IsSimpleDirPath.exists_of_reflTransGen ht).choose
  have hchosen_spec : ∀ {t : V} (ht : Relation.ReflTransGen T.Adj r t),
      IsSimpleDirPath T r t (chosenPath ht) :=
    fun ht ↦ (IsSimpleDirPath.exists_of_reflTransGen ht).choose_spec
  let x : V × V → ℝ := fun e ↦ if T.Adj e.1 e.2 then 1 else 0
  let f : V → List V → ℝ := fun t P ↦
    if ht : Relation.ReflTransGen T.Adj r t then
      if P = chosenPath ht then 1 else 0
    else 0
  refine ⟨x, f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t htK
    have ht : Relation.ReflTransGen T.Adj r t := hT.reachable htK
    have hmem : chosenPath ht ∈ simpleDirPaths G r t :=
      mem_simpleDirPaths_iff.mpr ((hchosen_spec ht).mono hT.le)
    have hfun : ∀ P ∈ simpleDirPaths G r t, f t P = if P = chosenPath ht then 1 else 0 :=
      fun P _ ↦ by dsimp only [f]; split_ifs with h1 <;> simp_all
    rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']; split_ifs; rfl
  · intro u v _ t htK
    have ht : Relation.ReflTransGen T.Adj r t := hT.reachable htK
    let S_uv := @Finset.filter (List V) (arcMemDirPath u v) (Classical.decPred _)
      (simpleDirPaths G r t)
    have hfun : ∀ P ∈ S_uv, f t P = if P = chosenPath ht then 1 else 0 :=
      fun P _ ↦ by dsimp only [f]; split_ifs with h1 <;> simp_all
    rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']
    split_ifs with hmem
    · have hadjT : T.Adj u v :=
        (hchosen_spec ht).adj_of_arcMemDirPath (Finset.mem_filter.mp hmem).2
      simp [x, hadjT]
    · dsimp only [x]; split_ifs <;> norm_num
  · intro u v _; dsimp only [x]; split_ifs <;> norm_num
  · intro t htK P _; have ht := hT.reachable htK; dsimp only [f]; split_ifs <;> norm_num
  · rw [flowLPCost_def, steinerCost_def]
    refine le_of_eq ?_
    rw [← Finset.sum_subset (arcFinset_mono hT.le)]
    · exact Finset.sum_congr rfl fun e he ↦ by simp [x, mem_arcFinset_iff.mp he]
    · intro e _ hnotT
      have hnot_adj : ¬ T.Adj e.1 e.2 := fun h ↦ hnotT (mem_arcFinset_iff.mpr h)
      simp [x, hnot_adj]

/-- **Flow LP relaxation lower bound**: under nonnegative arc weights `c` and feasibility of
`(G, r, K)`, the optimal value of `(FLP)` is at most the optimal Directed Steiner Tree cost. -/
theorem optFlowLPCost_le_optSteinerCost {G : Digraph V} {c : V × V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 ≤ c (u, v)) {r : V} {K : Finset V}
    (hfeas : ∃ T : Digraph V, IsSteinerSubgraph G r K T) :
    optFlowLPCost G c r K ≤ optSteinerCost G c r K := by
  obtain ⟨T, hT, hcostT⟩ := exists_isSteinerSubgraph_steinerCost_eq_optSteinerCost (c := c) hfeas
  obtain ⟨x, f, hxf, hcostx⟩ := hT.exists_isFlowLPFeasible
  exact (optFlowLPCost_le_of_isFlowLPFeasible hc hxf).trans (hcostx.trans (le_of_eq hcostT))

/-- **Directed cut capacity inequality**: for any terminal `t ∈ K` and any vertex cut `S` with
`r ∈ S` and `t ∉ S`, every simple `r`–`t` path crosses from `S` to `Sᶜ` at least once, so the
total fractional capacity `x(e)` across the cut `δ⁺(S)` is at least `1`. -/
theorem IsFlowLPFeasible.cut_capacity_ge_one {G : Digraph V} {r : V} {K : Finset V}
    {x : V × V → ℝ} {f : V → List V → ℝ} (hxf : IsFlowLPFeasible G r K x f)
    {t : V} (ht : t ∈ K) {S : Finset V} (hrS : r ∈ S) (htS : t ∉ S) :
    1 ≤ ∑ e ∈ @Finset.filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S) (Classical.decPred _)
      (arcFinset G), x e := by
  classical
  -- Step 1: Every simple `r`–`t` path crosses the `S`–`Sᶜ` cut on at least one arc of `G`.
  let E_cut := @Finset.filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S) (Classical.decPred _)
    (arcFinset G)
  let paths := simpleDirPaths G r t
  have hpt_le : ∀ P ∈ paths,
      f t P ≤
        ∑ _e ∈ @Finset.filter (V × V) (fun e ↦ arcMemDirPath e.1 e.2 P) (Classical.decPred _)
          E_cut, f t P := by
    intro P hP
    have hP_path : IsSimpleDirPath G r t P := mem_simpleDirPaths_iff.mp hP
    obtain ⟨u, v, huv, huS, hvS⟩ :=
      exists_arcMemDirPath_cut_of_mem_of_notMem hrS htS hP_path.head?_eq hP_path.getLast?_eq
    have he_mem :
        (u, v) ∈ @Finset.filter (V × V) (fun e ↦ arcMemDirPath e.1 e.2 P) (Classical.decPred _)
          E_cut := by
      rw [@Finset.mem_filter (V × V) (fun e ↦ arcMemDirPath e.1 e.2 P) (Classical.decPred _),
        @Finset.mem_filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S) (Classical.decPred _)]
      exact ⟨⟨mem_arcFinset_iff.mpr (hP_path.adj_of_arcMemDirPath huv), huS, hvS⟩, huv⟩
    exact Finset.single_le_sum (fun _ _ ↦ hxf.2.2.2 t ht P hP) he_mem
  -- Step 2: Double-count path flows over cut arcs and bound each arc sum by `x e`.
  calc
    (1 : ℝ) = ∑ P ∈ paths, f t P := (hxf.1 t ht).symm
    _ ≤ ∑ P ∈ paths,
          ∑ _e ∈ @Finset.filter (V × V) (fun e ↦ arcMemDirPath e.1 e.2 P) (Classical.decPred _)
            E_cut, f t P := Finset.sum_le_sum hpt_le
    _ = ∑ P ∈ paths, ∑ e ∈ E_cut,
          @ite ℝ (arcMemDirPath e.1 e.2 P) (Classical.dec _) (f t P) 0 :=
        Finset.sum_congr rfl fun P _ ↦ by rw [Finset.sum_filter]
    _ = ∑ e ∈ E_cut, ∑ P ∈ paths,
          @ite ℝ (arcMemDirPath e.1 e.2 P) (Classical.dec _) (f t P) 0 := Finset.sum_comm
    _ = ∑ e ∈ E_cut,
          ∑ P ∈ @Finset.filter (List V) (arcMemDirPath e.1 e.2) (Classical.decPred _) paths,
            f t P := Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.sum_filter]
    _ ≤ ∑ e ∈ E_cut, x e := Finset.sum_le_sum fun e he ↦ hxf.2.1 e.1 e.2
        (mem_arcFinset_iff.mp (@Finset.mem_of_mem_filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S)
          (Classical.decPred _) (arcFinset G) e he)) t ht

end FiniteFlowLP
end FlowLP

/-! ### 4. Non-Vacuity Witness on `Fin 3` -/

section Witness

private theorem exists_nontrivial_directedSteinerTree_flowLP_witness :
    ∃ (G : Digraph (Fin 3)) (c : Fin 3 × Fin 3 → ℝ) (r : Fin 3) (K : Finset (Fin 3))
      (T : Digraph (Fin 3)) (x : Fin 3 × Fin 3 → ℝ) (f : Fin 3 → List (Fin 3) → ℝ),
      (∀ u v, G.Adj u v → 0 ≤ c (u, v)) ∧
      IsSteinerSubgraph G r K T ∧
      T.IsOutForest ∧
      (∀ v, ¬ T.Adj v r) ∧
      IsFlowLPFeasible G r K x f ∧
      flowLPCost G c x = steinerCost c T ∧
      1 ≤ optFlowLPCost G c r K ∧
      optFlowLPCost G c r K ≤ optSteinerCost G c r K ∧
      optSteinerCost G c r K ≤ 2 := by
  classical
  let G : Digraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) }
  let T : Digraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
  have hT_forest : T.IsOutForest := by
    have heq : T = _root_.Digraph.orientedPath 3 := by
      ext u v; fin_cases u <;> fin_cases v <;> simp [T]
    rw [heq]
    exact _root_.Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr
      ⟨(_root_.Digraph.isRootedForest_orientedPath 3).isAcyclic,
        fun v ↦ (_root_.Digraph.isRootedForest_orientedPath 3).inDegree_le_one v⟩
  let c : Fin 3 × Fin 3 → ℝ := fun e ↦ if e = (0, 2) then 2 else 1
  let K : Finset (Fin 3) := {1, 2}
  have hc : ∀ u v, G.Adj u v → 0 ≤ c (u, v) := fun _ _ _ ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hT_le : T ≤ G := fun _ _ h ↦ h.elim (fun h1 ↦ .inl h1) fun h2 ↦ .inr (.inl h2)
  have hT_reach : ∀ t ∈ K, Relation.ReflTransGen T.Adj 0 t := by
    intro t ht; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Relation.ReflTransGen.single (.inl ⟨rfl, rfl⟩)
    · exact (Relation.ReflTransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)
  have hT : IsSteinerSubgraph G 0 K T := ⟨hT_le, hT_reach⟩
  have hno_in : ∀ v, ¬ T.Adj v 0 := fun v hv ↦ by fin_cases v <;> simp [T] at hv
  let x : Fin 3 × Fin 3 → ℝ := fun e ↦ if T.Adj e.1 e.2 then 1 else 0
  let f : Fin 3 → List (Fin 3) → ℝ := fun t P ↦
    if t = 1 then (if P = [0, 1] then 1 else 0)
    else if t = 2 then (if P = [0, 1, 2] then 1 else 0)
    else 0
  have hp01 : IsSimpleDirPath G 0 1 [0, 1] :=
    ⟨by simp, List.isChain_cons_cons.mpr ⟨.inl ⟨rfl, rfl⟩, List.isChain_singleton 1⟩, rfl, rfl⟩
  have hp012 : IsSimpleDirPath G 0 2 [0, 1, 2] :=
    ⟨by simp, List.isChain_cons_cons.mpr ⟨.inl ⟨rfl, rfl⟩,
      List.isChain_cons_cons.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), List.isChain_singleton 2⟩⟩, rfl, rfl⟩
  have hxf : IsFlowLPFeasible G 0 K x f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · have hfun : ∀ P ∈ simpleDirPaths G 0 1, f 1 P = if P = [0, 1] then 1 else 0 :=
          fun P _ ↦ by dsimp only [f]; split_ifs with h1 <;> simp_all
        rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']; split_ifs with h'
        · rfl
        · exact (h' (mem_simpleDirPaths_iff.mpr hp01)).elim
      · have hfun : ∀ P ∈ simpleDirPaths G 0 2, f 2 P = if P = [0, 1, 2] then 1 else 0 :=
          fun P _ ↦ by dsimp only [f]; split_ifs with h12 <;> simp_all
        rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']; split_ifs with h'
        · rfl
        · exact (h' (mem_simpleDirPaths_iff.mpr hp012)).elim
    · intro u v _ t ht; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · let S := @Finset.filter (List (Fin 3)) (arcMemDirPath u v) (Classical.decPred _)
          (simpleDirPaths G 0 1)
        have hfun : ∀ P ∈ S, f 1 P = if P = [0, 1] then 1 else 0 :=
          fun P _ ↦ by dsimp only [f]; split_ifs with h1 <;> simp_all
        rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']
        split_ifs with hmem
        · obtain ⟨s, t', hst⟩ := arcMemDirPath_iff.mp (Finset.mem_filter.mp hmem).2
          cases s with
          | nil =>
            simp only [List.nil_append] at hst; injection hst with h1 hst'; injection hst' with h2 _
            subst h1; subst h2; simp [x, T]
          | cons a s' => cases s' <;> simp at hst
        · dsimp only [x]; split_ifs <;> norm_num
      · let S := @Finset.filter (List (Fin 3)) (arcMemDirPath u v) (Classical.decPred _)
          (simpleDirPaths G 0 2)
        have hfun : ∀ P ∈ S, f 2 P = if P = [0, 1, 2] then 1 else 0 :=
          fun P _ ↦ by dsimp only [f]; split_ifs with h12 <;> simp_all
        rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']
        split_ifs with hmem
        · obtain ⟨s, t', hst⟩ := arcMemDirPath_iff.mp (Finset.mem_filter.mp hmem).2
          cases s with
          | nil =>
            simp only [List.nil_append] at hst; injection hst with h1 hst'; injection hst' with h2 _
            subst h1; subst h2; simp [x, T]
          | cons a s' =>
            cases s' with
            | nil =>
              simp only [List.singleton_append] at hst; injection hst with _ hst'
              injection hst' with h1 hst''; injection hst'' with h2 _
              subst h1; subst h2; simp [x, T]
            | cons b s'' => cases s'' <;> simp at hst
        · dsimp only [x]; split_ifs <;> norm_num
    · intro u v _; dsimp only [x]; split_ifs <;> norm_num
    · intro t _ P _; dsimp only [f]; split_ifs <;> norm_num
  have hT_arcs : arcFinset T = {(0, 1), (1, 2)} := by
    ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [T]
  have hG_arcs : arcFinset G = {(0, 1), (1, 2), (0, 2)} := by
    ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [G]
  have hcostT : steinerCost c T = 2 := by
    rw [steinerCost_def, hT_arcs,
      Finset.sum_pair (by decide : ((0 : Fin 3), (1 : Fin 3)) ≠ (1, 2))]
    simp [c]; norm_num
  have hcostx : flowLPCost G c x = steinerCost c T := by
    rw [flowLPCost_def, hG_arcs, hcostT,
      Finset.sum_insert (by decide : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(1, 2), (0, 2)} : Finset _)),
      Finset.sum_pair (by decide : ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 2))]
    simp [c, x, T]; norm_num
  have hopt_lb : 1 ≤ optFlowLPCost G c 0 K := by
    refine le_csInf ⟨flowLPCost G c x, x, f, hxf, rfl⟩ ?_
    rintro cost ⟨x', f', hx'f', rfl⟩
    have hcut := hx'f'.cut_capacity_ge_one (S := {0}) (t := 1) (by simp [K]) (by simp) (by decide)
    have hcut_arcs :
        @Finset.filter (Fin 3 × Fin 3) (fun e ↦ e.1 ∈ ({0} : Finset (Fin 3)) ∧
          e.2 ∉ ({0} : Finset (Fin 3))) (Classical.decPred _) (arcFinset G) = {(0, 1), (0, 2)} := by
      ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [G]
    rw [hcut_arcs, Finset.sum_pair (by decide : ((0 : Fin 3), (1 : Fin 3)) ≠ (0, 2))] at hcut
    rw [flowLPCost_def, hG_arcs,
      Finset.sum_insert (by decide : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(1, 2), (0, 2)} : Finset _)),
      Finset.sum_pair (by decide : ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 2))]
    simp only [c]
    have hx12 : 0 ≤ x' (1, 2) := hx'f'.2.2.1 1 2 (.inr (.inl ⟨rfl, rfl⟩))
    have hx02 : 0 ≤ x' (0, 2) := hx'f'.2.2.1 0 2 (.inr (.inr ⟨rfl, rfl⟩))
    norm_num at hcut ⊢; linarith
  exact ⟨G, c, 0, K, T, x, f, hc, hT, hT_forest, hno_in, hxf, hcostx, hopt_lb,
    optFlowLPCost_le_optSteinerCost hc ⟨T, hT⟩,
    hcostT ▸ optSteinerCost_le_of_isSteinerSubgraph hT⟩

end Witness

end PaperLib.Digraph

end
