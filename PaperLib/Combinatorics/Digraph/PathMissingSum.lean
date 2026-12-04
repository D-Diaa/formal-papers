/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Path-Missing Subsets and Alternating Sum on Directed Multigraphs

Develops directed paths and cycles on `DirectedMultigraph`, source-arc contraction
(`DirectedMultigraph.contractSourceArc`), path-missing arc subsets
(`DirectedMultigraph.IsPathMissing`, `DirectedMultigraph.pathMissingFinset`), their alternating sum
(`DirectedMultigraph.pathMissingAltSum`), useful arcs (`DirectedMultigraph.IsUsefulArc`),
deletion-contraction recurrences, and all four clauses of the Grinberg-Lewis-Katthan alternating
sum theorem with parity corollaries.

## Main declarations

- `DirectedMultigraph.DirectedWalk.edgesList`, `DirectedMultigraph.DirectedWalk.vertices`,
  `DirectedMultigraph.DirectedWalk.IsPath`, `DirectedMultigraph.DirectedWalk.IsCycle`
- `DirectedMultigraph.IsPathMissing`, `DirectedMultigraph.pathMissingFinset`,
  `DirectedMultigraph.pathMissingAltSum`, `DirectedMultigraph.IsUsefulArc`,
  `DirectedMultigraph.HasCycle`, `DirectedMultigraph.activeOutVertices`,
  `DirectedMultigraph.contractSourceArc`
- `DirectedMultigraph.pathMissingAltSum_eq_one_of_card_eq_one`,
  `DirectedMultigraph.pathMissingAltSum_eq_neg_deleteEdge_of_tgt_eq`,
  `DirectedMultigraph.pathMissingAltSum_eq_contractSourceArc_sub_deleteEdge`
- `DirectedMultigraph.pathMissingAltSum_eq_zero_of_not_isUsefulArc`,
  `DirectedMultigraph.pathMissingAltSum_eq_zero_of_hasCycle`,
  `DirectedMultigraph.pathMissingAltSum_eq_zero_of_isEmpty`,
  `DirectedMultigraph.pathMissingAltSum_eq_neg_one_pow`
- `DirectedMultigraph.even_card_pathMissingFinset_of_not_isUsefulArc`,
  `DirectedMultigraph.even_card_pathMissingFinset_of_hasCycle`,
  `DirectedMultigraph.even_card_pathMissingFinset_of_isEmpty`,
  `DirectedMultigraph.odd_card_pathMissingFinset`
- `DirectedMultigraph.witness_parallel_pathMissingAltSum`
-/

public section

open Finset Function

namespace DirectedMultigraph

/-! ### Walk Edges, Vertices, Paths, and Cycles -/

section WalkPathCycle
variable {V E : Type*}

/-- The list of edges traversed by a `DirectedWalk`, in order from source to target. -/
def DirectedWalk.edgesList {G : DirectedMultigraph V E} {T : Finset E} {u v : V} :
    G.DirectedWalk T u v → List E
  | .nil _ => []
  | .cons e _ _ _ p => e :: p.edgesList

@[simp] theorem DirectedWalk.edgesList_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).edgesList = [] := by rfl

@[simp] theorem DirectedWalk.edgesList_cons {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v)
    (p : G.DirectedWalk T v w) :
    (DirectedWalk.cons e he hs ht p).edgesList = e :: p.edgesList := by rfl

@[simp] theorem DirectedWalk.edgesList_append {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w) :
    (p.append q).edgesList = p.edgesList ++ q.edgesList := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ _ ih => simp [ih]

theorem DirectedWalk.mem_edgesList_mem {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    {p : G.DirectedWalk T u v} {e : E} (he : e ∈ p.edgesList) : e ∈ T := by
  induction p with
  | nil _ => simp at he
  | cons e' he' _ _ _ ih =>
    simp only [edgesList_cons, List.mem_cons] at he
    rcases he with rfl | he <;> [exact he'; exact ih he]

/-- The list of vertices visited by a `DirectedWalk`, in order from source to target. -/
def DirectedWalk.vertices {G : DirectedMultigraph V E} {T : Finset E} {u v : V} :
    G.DirectedWalk T u v → List V
  | .nil u => [u]
  | .cons (u := u) _ _ _ _ p => u :: p.vertices

@[simp] theorem DirectedWalk.vertices_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).vertices = [u] := by rfl

@[simp] theorem DirectedWalk.vertices_cons {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v)
    (p : G.DirectedWalk T v w) :
    (DirectedWalk.cons e he hs ht p).vertices = u :: p.vertices := by rfl

@[simp] theorem DirectedWalk.toArrowWalk_vertices {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) : p.toArrowWalk.vertices = p.vertices := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ _ ih =>
    rw [toArrowWalk_cons, TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, vertices_cons]

theorem DirectedWalk.map_toArrowWalk_arrows {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) :
    p.toArrowWalk.arrows.map (fun a ↦ a.2.2.1) = p.edgesList := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ _ ih =>
    rw [toArrowWalk_cons, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.map_append, List.map_singleton,
      List.singleton_append, ih, edgesList_cons]

theorem DirectedWalk.mem_edgesList_iff_mem_arrows {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) (e : E) :
    e ∈ p.edgesList ↔ ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩ ∈ p.toArrowWalk.arrows := by
  rw [← p.map_toArrowWalk_arrows, List.mem_map]
  exact ⟨fun ⟨⟨_, _, ⟨_, hs, ht⟩⟩, har, rfl⟩ ↦ hs ▸ ht ▸ har,
    fun har ↦ ⟨⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩, har, rfl⟩⟩

/-- A `DirectedWalk` is a simple directed path if its vertex list has no duplicates. -/
def DirectedWalk.IsPath {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : Prop := p.vertices.Nodup

theorem DirectedWalk.isPath_def {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : p.IsPath ↔ p.vertices.Nodup := by rfl

theorem DirectedWalk.isPath_iff_toArrowWalk {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : p.IsPath ↔ p.toArrowWalk.IsPath := by
  rw [isPath_def, TauCeti.ArrowWalk.isPath_def, p.toArrowWalk_vertices]

@[simp] theorem DirectedWalk.isPath_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).IsPath := by simp [isPath_def]

/-- A closed `DirectedWalk` is a directed cycle if it has positive length and no repeated interior
vertices. -/
def DirectedWalk.IsCycle {G : DirectedMultigraph V E} {T : Finset E} {v : V}
    (w : G.DirectedWalk T v v) : Prop := 0 < w.length ∧ w.vertices.tail.Nodup

theorem DirectedWalk.isCycle_def {G : DirectedMultigraph V E} {T : Finset E} {v : V}
    (w : G.DirectedWalk T v v) : w.IsCycle ↔ 0 < w.length ∧ w.vertices.tail.Nodup := by rfl

theorem DirectedWalk.isCycle_iff_toArrowWalk {G : DirectedMultigraph V E} {T : Finset E} {v : V}
    (w : G.DirectedWalk T v v) : w.IsCycle ↔ w.toArrowWalk.IsCycle := by
  rw [isCycle_def, TauCeti.ArrowWalk.isCycle_def, w.length_toArrowWalk, w.toArrowWalk_vertices]

private def arrowWalkToDirectedWalkIn {G : DirectedMultigraph V E} {T : Finset E} {u : V} :
    ∀ {v : V} (q : TauCeti.ArrowWalk G.Arrow u v),
      (∀ a ∈ q.arrows, a.2.2.1 ∈ T) → G.DirectedWalk T u v
  | _, @Quiver.Path.nil _ .(_) _, _ => DirectedWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ q a, hq =>
    (arrowWalkToDirectedWalkIn q fun b hb ↦ hq b
      (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ hb)).append
      (DirectedWalk.cons a.1 (hq ⟨_, _, a⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp))
        a.2.1 a.2.2 (DirectedWalk.nil _))

private theorem toArrowWalk_arrowWalkToDirectedWalkIn {G : DirectedMultigraph V E}
    {T : Finset E} {u : V} :
    ∀ {v : V} (q : TauCeti.ArrowWalk G.Arrow u v) (hq : ∀ a ∈ q.arrows, a.2.2.1 ∈ T),
      (arrowWalkToDirectedWalkIn q hq).toArrowWalk = q := by
  intro v q hq; let : Quiver V := ⟨G.Arrow⟩
  induction q with
  | nil => rfl
  | cons q a ih =>
    simp only [arrowWalkToDirectedWalkIn, DirectedWalk.toArrowWalk_append,
      ih fun b hb ↦ hq b (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ hb),
      DirectedWalk.toArrowWalk_cons, DirectedWalk.toArrowWalk_nil]
    change Quiver.Path.comp q
      (Quiver.Path.comp ((TauCeti.ArrowWalk.nil _).cons a) Quiver.Path.nil) = q.cons a
    rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons, Quiver.Path.comp_nil]

end WalkPathCycle

/-! ### Path-Missing Subsets, Useful Arcs, Cycles, and Contraction -/

section CoreDefs
variable {V E : Type*}

/-- A subset `B : Finset E` is path-missing from `s` to `t` in `D` if there is a directed path
from `s` to `t` avoiding all arcs in `B`. -/
def IsPathMissing [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E) (s t : V)
    (B : Finset E) : Prop := ∃ p : D.DirectedWalk (Finset.univ \ B) s t, p.IsPath

theorem isPathMissing_def [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E) (s t : V)
    (B : Finset E) :
    D.IsPathMissing s t B ↔ ∃ p : D.DirectedWalk (Finset.univ \ B) s t, p.IsPath := by rfl

theorem isPathMissing_iff_arrowWalk [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) (B : Finset E) :
    D.IsPathMissing s t B ↔
      ∃ p : TauCeti.ArrowWalk D.Arrow s t, p.IsPath ∧ ∀ a ∈ p.arrows, a.2.2.1 ∉ B := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.toArrowWalk, (p.isPath_iff_toArrowWalk).mp hp, fun a ha ↦
    (Finset.mem_sdiff.mp (DirectedWalk.mem_edgesList_mem
      (p.map_toArrowWalk_arrows ▸ List.mem_map_of_mem ha))).2⟩, fun ⟨p, hp, hB⟩ ↦ ?_⟩
  refine ⟨arrowWalkToDirectedWalkIn p fun a ha ↦ Finset.mem_sdiff.mpr ⟨mem_univ _, hB a ha⟩, ?_⟩
  rw [DirectedWalk.isPath_iff_toArrowWalk, toArrowWalk_arrowWalkToDirectedWalkIn]; exact hp

theorem isPathMissing_iff_reachesIn [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) (B : Finset E) : D.IsPathMissing s t B ↔ D.ReachesIn (Finset.univ \ B) s t := by
  refine ⟨fun ⟨p, _⟩ ↦ (D.reachesIn_iff_nonempty_directedWalk (Finset.univ \ B) s t).mpr ⟨p⟩,
    fun hr ↦ ?_⟩
  obtain ⟨w⟩ := (D.reachesIn_iff_nonempty_directedWalk (Finset.univ \ B) s t).mp hr
  obtain ⟨p, hp, hsub⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset w.toArrowWalk
  exact (isPathMissing_iff_arrowWalk D s t B).mpr ⟨p, hp, fun a ha ↦ (Finset.mem_sdiff.mp
    (DirectedWalk.mem_edgesList_mem (w.map_toArrowWalk_arrows ▸ List.mem_map_of_mem (hsub ha)))).2⟩

theorem isPathMissing_iff_avoid [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) (B : Finset E) :
    D.IsPathMissing s t B ↔
      ∃ p : D.DirectedWalk Finset.univ s t, p.IsPath ∧ ∀ e ∈ p.edgesList, e ∉ B := by
  rw [isPathMissing_iff_arrowWalk]
  refine ⟨fun ⟨p, hp, hB⟩ ↦ ⟨ArrowWalk.toDirectedWalk p, ?_, fun e he ↦ ?_⟩,
    fun ⟨p, hp, hB⟩ ↦ ⟨p.toArrowWalk, (p.isPath_iff_toArrowWalk).mp hp, fun a ha ↦
      hB a.2.2.1 (p.map_toArrowWalk_arrows ▸ List.mem_map_of_mem ha)⟩⟩
  · rw [DirectedWalk.isPath_iff_toArrowWalk, ArrowWalk.toArrowWalk_toDirectedWalk]; exact hp
  · rw [← (ArrowWalk.toDirectedWalk p).map_toArrowWalk_arrows,
      ArrowWalk.toArrowWalk_toDirectedWalk, List.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩; exact hB a ha

theorem IsPathMissing.mono [Fintype E] [DecidableEq E] {D : DirectedMultigraph V E} {s t : V}
    {B₁ B₂ : Finset E} (hsub : B₁ ⊆ B₂) (h : D.IsPathMissing s t B₂) :
    D.IsPathMissing s t B₁ := by
  rw [isPathMissing_iff_reachesIn, reachesIn_def] at h ⊢
  exact Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hs, ht⟩ ↦ ⟨e,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ (Finset.mem_sdiff.mp he).2 (hsub hm)⟩,
    hs, ht⟩) s t h

/-- The finset of all path-missing arc subsets from `s` to `t` in `D`. -/
noncomputable def pathMissingFinset [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) : Finset (Finset E) := by
  classical exact Finset.univ.filter (D.IsPathMissing s t)

theorem pathMissingFinset_def [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) :
    D.pathMissingFinset s t = @Finset.filter (Finset E) (D.IsPathMissing s t)
      (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_pathMissingFinset [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) (B : Finset E) :
    B ∈ D.pathMissingFinset s t ↔ D.IsPathMissing s t B := by
  classical simp [pathMissingFinset]

/-- The alternating sum `∑ B ∈ M, (-1)^|B|` over all path-missing subsets from `s` to `t`. -/
noncomputable def pathMissingAltSum [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) : ℤ := ∑ B ∈ D.pathMissingFinset s t, (-1 : ℤ) ^ B.card

theorem pathMissingAltSum_def [Fintype E] [DecidableEq E] (D : DirectedMultigraph V E)
    (s t : V) :
    D.pathMissingAltSum s t = ∑ B ∈ D.pathMissingFinset s t, (-1 : ℤ) ^ B.card := by rfl

/-- The cardinality of `D.pathMissingFinset s t` has the same parity as `D.pathMissingAltSum s t`.
-/
theorem even_card_pathMissingFinset_iff_even_pathMissingAltSum [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) (s t : V) :
    Even (D.pathMissingFinset s t).card ↔ Even (D.pathMissingAltSum s t) := by
  have hdiff : Even (D.pathMissingAltSum s t - ((D.pathMissingFinset s t).card : ℤ)) := by
    rw [pathMissingAltSum_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Finset.sum_sub_distrib]
    exact Finset.even_sum _ fun B _ ↦ by
      rcases Nat.even_or_odd' B.card with ⟨m, hm | hm⟩ <;> simp [hm, pow_add, pow_mul]
  rw [← Int.even_natCast]
  rcases hdiff with ⟨k, hk⟩
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + k, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m - k, by omega⟩⟩

/-- An arc `e` is useful for `s`-`t` paths if some simple directed path from `s` to `t`
traverses `e`. -/
def IsUsefulArc [Fintype E] (D : DirectedMultigraph V E) (s t : V) (e : E) : Prop :=
  ∃ p : D.DirectedWalk Finset.univ s t, p.IsPath ∧ e ∈ p.edgesList

theorem isUsefulArc_def [Fintype E] (D : DirectedMultigraph V E) (s t : V) (e : E) :
    D.IsUsefulArc s t e ↔ ∃ p : D.DirectedWalk Finset.univ s t, p.IsPath ∧ e ∈ p.edgesList := by
  rfl

theorem isUsefulArc_iff_arrowWalk [Fintype E] (D : DirectedMultigraph V E) (s t : V) (e : E) :
    D.IsUsefulArc s t e ↔ ∃ p : TauCeti.ArrowWalk D.Arrow s t, p.IsPath ∧
        ⟨D.src e, D.tgt e, ⟨e, rfl, rfl⟩⟩ ∈ p.arrows := by
  refine ⟨fun ⟨p, hp, he⟩ ↦ ⟨p.toArrowWalk, (p.isPath_iff_toArrowWalk).mp hp,
    (p.mem_edgesList_iff_mem_arrows e).mp he⟩, fun ⟨p, hp, he⟩ ↦
      ⟨ArrowWalk.toDirectedWalk p, ?_, ?_⟩⟩
  · rw [DirectedWalk.isPath_iff_toArrowWalk, ArrowWalk.toArrowWalk_toDirectedWalk]; exact hp
  · rw [DirectedWalk.mem_edgesList_iff_mem_arrows, ArrowWalk.toArrowWalk_toDirectedWalk]; exact he

theorem IsUsefulArc.reaches_src [Fintype E] {D : DirectedMultigraph V E} {s t : V} {e : E}
    (h : D.IsUsefulArc s t e) : D.Reaches s (D.src e) := by
  rcases (D.isUsefulArc_iff_arrowWalk s t e).mp h with ⟨p, _, he⟩
  obtain ⟨p₁, _, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  exact (D.reaches_iff_nonempty_arrowWalk s (D.src e)).mpr ⟨p₁⟩

theorem IsUsefulArc.reaches_tgt [Fintype E] {D : DirectedMultigraph V E} {s t : V} {e : E}
    (h : D.IsUsefulArc s t e) : D.Reaches (D.tgt e) t := by
  rcases (D.isUsefulArc_iff_arrowWalk s t e).mp h with ⟨p, _, he⟩
  obtain ⟨_, p₂, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  exact (D.reaches_iff_nonempty_arrowWalk (D.tgt e) t).mpr ⟨p₂⟩

theorem IsUsefulArc.tgt_ne_source [Fintype E] {D : DirectedMultigraph V E} {s t : V} {e : E}
    (h : D.IsUsefulArc s t e) : D.tgt e ≠ s := fun hts ↦ by
  rcases (D.isUsefulArc_iff_arrowWalk s t e).mp h with ⟨p, hp, he⟩
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows,
    List.nodup_cons] at hp
  exact hp.1 (List.mem_map.mpr ⟨⟨D.src e, D.tgt e, ⟨e, rfl, rfl⟩⟩, he, hts⟩)

/-- A directed multigraph has a cycle if some vertex admits a directed cycle. -/
def HasCycle [Fintype E] (D : DirectedMultigraph V E) : Prop :=
  ∃ v : V, ∃ w : D.DirectedWalk Finset.univ v v, w.IsCycle

theorem hasCycle_def [Fintype E] (D : DirectedMultigraph V E) :
    D.HasCycle ↔ ∃ v : V, ∃ w : D.DirectedWalk Finset.univ v v, w.IsCycle := by rfl

theorem hasCycle_iff_exists_arrowWalk_isCycle [Fintype E] (D : DirectedMultigraph V E) :
    D.HasCycle ↔ ∃ v : V, ∃ w : TauCeti.ArrowWalk D.Arrow v v, w.IsCycle := by
  refine ⟨fun ⟨v, w, hw⟩ ↦ ⟨v, w.toArrowWalk, (w.isCycle_iff_toArrowWalk).mp hw⟩,
    fun ⟨v, w, hw⟩ ↦ ⟨v, ArrowWalk.toDirectedWalk w, ?_⟩⟩
  rw [DirectedWalk.isCycle_iff_toArrowWalk, ArrowWalk.toArrowWalk_toDirectedWalk]; exact hw

theorem hasCycle_iff_exists_closed_walk [Fintype E] (D : DirectedMultigraph V E) :
    D.HasCycle ↔ ∃ v : V, ∃ w : D.DirectedWalk Finset.univ v v, 0 < w.length := by
  rw [hasCycle_iff_exists_arrowWalk_isCycle]
  refine ⟨fun ⟨v, w, hw⟩ ↦ ⟨v, ArrowWalk.toDirectedWalk w, ?_⟩, fun ⟨v, w, hw⟩ ↦ ?_⟩
  · rw [← DirectedWalk.length_toArrowWalk, ArrowWalk.toArrowWalk_toDirectedWalk]
    exact ((TauCeti.ArrowWalk.isCycle_def w).mp hw).1
  · obtain ⟨c, hc, -⟩ := TauCeti.ArrowWalk.exists_isCycle_arrows_subset w.toArrowWalk
      (by simpa [DirectedWalk.length_toArrowWalk] using hw)
    exact ⟨v, c, hc⟩

theorem hasCycle_iff_transGen [Fintype E] (D : DirectedMultigraph V E) :
    D.HasCycle ↔ ∃ v : V, Relation.TransGen D.toDigraph.Adj v v := by
  rw [hasCycle_iff_exists_closed_walk]
  refine ⟨fun ⟨v, w, hw⟩ ↦ ?_, fun ⟨v, h⟩ ↦ ?_⟩
  · cases w with
    | nil => simp at hw
    | @cons _ u _ e _ hs ht p =>
      exact ⟨v, Relation.TransGen.head' ((D.toDigraph_adj v u).mpr ⟨e, hs, ht⟩)
        ((D.reaches_def u v).mp ((D.reachesIn_univ_iff_reaches u v).mp
          ((D.reachesIn_iff_nonempty_directedWalk Finset.univ u v).mpr ⟨p⟩)))⟩
  · rcases Relation.TransGen.head'_iff.mp h with ⟨u, huv, huv'⟩
    rcases (D.toDigraph_adj v u).mp huv with ⟨e, hs, ht⟩
    obtain ⟨p⟩ := (D.reachesIn_iff_nonempty_directedWalk Finset.univ u v).mp
      ((D.reachesIn_univ_iff_reaches u v).mpr ((D.reaches_def u v).mpr huv'))
    exact ⟨v, DirectedWalk.cons e (Finset.mem_univ e) hs ht p, by simp⟩

theorem hasCycle_iff_not_isAcyclic [Fintype E] (D : DirectedMultigraph V E) :
    D.HasCycle ↔ ¬ D.toDigraph.IsAcyclic := by
  rw [hasCycle_iff_transGen, Digraph.isAcyclic_iff]; push Not; rfl

theorem HasCycle.of_isLoop [Fintype E] {D : DirectedMultigraph V E} {e : E} (he : D.IsLoop e) :
    D.HasCycle :=
  (D.hasCycle_iff_transGen).mpr
    ⟨D.src e, Relation.TransGen.single ((D.toDigraph_adj _ _).mpr ⟨e, rfl, he.symm⟩)⟩

theorem isUsefulArc_iff_reaches_of_not_hasCycle [Fintype E] {D : DirectedMultigraph V E}
    (hacyc : ¬ D.HasCycle) (s t : V) (e : E) :
    D.IsUsefulArc s t e ↔ D.Reaches s (D.src e) ∧ D.Reaches (D.tgt e) t := by
  refine ⟨fun h ↦ ⟨h.reaches_src, h.reaches_tgt⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨p₁⟩ := (D.reachesIn_iff_nonempty_directedWalk Finset.univ s (D.src e)).mp
    ((D.reachesIn_univ_iff_reaches s (D.src e)).mpr h1)
  obtain ⟨p₂⟩ := (D.reachesIn_iff_nonempty_directedWalk Finset.univ (D.tgt e) t).mp
    ((D.reachesIn_univ_iff_reaches (D.tgt e) t).mpr h2)
  let p := p₁.append (DirectedWalk.cons e (Finset.mem_univ e) rfl rfl p₂)
  refine ⟨p, ?_, by simp [p]⟩
  rw [DirectedWalk.isPath_iff_toArrowWalk, TauCeti.ArrowWalk.isPath_def]
  let : Quiver V := ⟨D.Arrow⟩
  let φ : @Prefunctor V ⟨D.Arrow⟩ V ⟨D.toDigraph.AdjHom⟩ :=
    @Prefunctor.mk V ⟨D.Arrow⟩ V ⟨D.toDigraph.AdjHom⟩ id
      (fun {x y} ar ↦ ⟨(D.toDigraph_adj x y).mpr ⟨ar.1, ar.2.1, ar.2.2⟩⟩)
  have hda : D.toDigraph.IsAcyclic := fun v hv ↦ hacyc ((D.hasCycle_iff_transGen).mpr ⟨v, hv⟩)
  have hpath := hda.isPath_arrowWalk
    (@Prefunctor.mapPath V ⟨D.Arrow⟩ V ⟨D.toDigraph.AdjHom⟩ φ s t p.toArrowWalk)
  rw [TauCeti.ArrowWalk.isPath_def] at hpath
  rwa [TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id φ rfl p.toArrowWalk] at hpath

/-- The finset of vertices of `D` with strictly positive out-degree. -/
def activeOutVertices [Fintype V] [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) :
    Finset V := Finset.univ.filter fun v ↦ 0 < D.outdeg v

theorem activeOutVertices_def [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) :
    D.activeOutVertices = Finset.univ.filter fun v ↦ 0 < D.outdeg v := by rfl

@[simp] theorem mem_activeOutVertices [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (v : V) :
    v ∈ D.activeOutVertices ↔ 0 < D.outdeg v := by simp [activeOutVertices]

theorem card_activeOutVertices_le [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) : D.activeOutVertices.card ≤ Fintype.card E := calc
  D.activeOutVertices.card = ∑ _v ∈ D.activeOutVertices, 1 := by simp
  _ ≤ ∑ v ∈ D.activeOutVertices, D.outdeg v :=
    Finset.sum_le_sum fun v hv ↦ (D.mem_activeOutVertices v).mp hv
  _ ≤ ∑ v : V, D.outdeg v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  _ = Fintype.card E := D.sum_outdeg_eq_card

/-- Contract an arc `a` by identifying its target `D.tgt a` with `s` and removing `a`. -/
def contractSourceArc [DecidableEq V] (D : DirectedMultigraph V E) (s : V) (a : E)
    (hu : D.tgt a ≠ s) : DirectedMultigraph {v : V // v ≠ D.tgt a} {e : E // e ≠ a} where
  src e := if h : D.src e.1 = D.tgt a then ⟨s, hu.symm⟩ else ⟨D.src e.1, h⟩
  tgt e := if h : D.tgt e.1 = D.tgt a then ⟨s, hu.symm⟩ else ⟨D.tgt e.1, h⟩

theorem contractSourceArc_def [DecidableEq V] (D : DirectedMultigraph V E) (s : V) (a : E)
    (hu : D.tgt a ≠ s) :
    D.contractSourceArc s a hu =
      { src := fun e ↦ if h : D.src e.1 = D.tgt a then ⟨s, hu.symm⟩ else ⟨D.src e.1, h⟩
        tgt := fun e ↦ if h : D.tgt e.1 = D.tgt a then ⟨s, hu.symm⟩ else ⟨D.tgt e.1, h⟩ } := by
  rfl

@[simp] theorem contractSourceArc_src_eq [DecidableEq V] (D : DirectedMultigraph V E) (s : V)
    (a : E) (hu : D.tgt a ≠ s) {e : {e : E // e ≠ a}} (h : D.src e.1 = D.tgt a) :
    (D.contractSourceArc s a hu).src e = ⟨s, hu.symm⟩ := by simp [contractSourceArc, h]

@[simp] theorem contractSourceArc_src_ne [DecidableEq V] (D : DirectedMultigraph V E) (s : V)
    (a : E) (hu : D.tgt a ≠ s) {e : {e : E // e ≠ a}} (h : D.src e.1 ≠ D.tgt a) :
    (D.contractSourceArc s a hu).src e = ⟨D.src e.1, h⟩ := by simp [contractSourceArc, h]

@[simp] theorem contractSourceArc_tgt_eq [DecidableEq V] (D : DirectedMultigraph V E) (s : V)
    (a : E) (hu : D.tgt a ≠ s) {e : {e : E // e ≠ a}} (h : D.tgt e.1 = D.tgt a) :
    (D.contractSourceArc s a hu).tgt e = ⟨s, hu.symm⟩ := by simp [contractSourceArc, h]

@[simp] theorem contractSourceArc_tgt_ne [DecidableEq V] (D : DirectedMultigraph V E) (s : V)
    (a : E) (hu : D.tgt a ≠ s) {e : {e : E // e ≠ a}} (h : D.tgt e.1 ≠ D.tgt a) :
    (D.contractSourceArc s a hu).tgt e = ⟨D.tgt e.1, h⟩ := by simp [contractSourceArc, h]

end CoreDefs

/-! ### Deletion-Contraction Recurrences -/

section DeletionContraction
variable {V E : Type*}

private def embedDel (a : E) : {e : E // e ≠ a} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_map_embedDel {a e : E} {B' : Finset {x : E // x ≠ a}} :
    e ∈ B'.map (embedDel a) ↔ ∃ h : e ≠ a, ⟨e, h⟩ ∈ B' := by
  simp only [embedDel, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨x, hx, hmem, hxe⟩ ↦ ⟨hxe ▸ hx, hxe ▸ hmem⟩, fun ⟨h, hmem⟩ ↦ ⟨e, h, hmem, rfl⟩⟩

private def contractProj [DecidableEq V] (D : DirectedMultigraph V E) (s : V) (a : E)
    (hu : D.tgt a ≠ s) (v : V) : {x : V // x ≠ D.tgt a} :=
  if h : v = D.tgt a then ⟨s, hu.symm⟩ else ⟨v, h⟩

private theorem sum_neg_one_pow_eq_zero_of_toggle {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (e : α) (htog : ∀ B ∈ S, insert e B ∈ S ∧ B.erase e ∈ S) :
    ∑ B ∈ S, (-1 : ℤ) ^ B.card = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (e ∈ ·)]
  have hbij : ∑ B ∈ S.filter (e ∈ ·), (-1 : ℤ) ^ B.card =
      - ∑ B ∈ S.filter (e ∉ ·), (-1 : ℤ) ^ B.card := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun B _ ↦ insert e B)
      (fun B hB ↦ Finset.mem_filter.mpr ⟨(htog B (Finset.mem_filter.mp hB).1).1,
        Finset.mem_insert_self _ _⟩)
      (fun B₁ h₁ B₂ h₂ heq ↦ by
        have hm := congrArg (·.erase e) heq
        rwa [Finset.erase_insert (Finset.mem_filter.mp h₁).2,
          Finset.erase_insert (Finset.mem_filter.mp h₂).2] at hm)
      (fun B hB ↦ ⟨B.erase e, Finset.mem_filter.mpr ⟨(htog B (Finset.mem_filter.mp hB).1).2,
          Finset.notMem_erase _ _⟩, Finset.insert_erase (Finset.mem_filter.mp hB).2⟩)
      (fun B hB ↦ by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hB).2, pow_succ,
          mul_neg_one])).symm
  rw [hbij, neg_add_cancel]

private theorem isPathMissing_insert_embedDel_iff [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) (s t : V) (a : E) (B' : Finset {e : E // e ≠ a}) :
    D.IsPathMissing s t (insert a (B'.map (embedDel a))) ↔
      (D.deleteEdge a).IsPathMissing s t B' := by
  rw [isPathMissing_iff_reachesIn, isPathMissing_iff_reachesIn, reachesIn_def, reachesIn_def]
  refine ⟨fun h ↦ h.recOn .refl fun _ ⟨e, he, hs, ht⟩ ih ↦ ?_,
    fun h ↦ h.recOn .refl fun _ ⟨e, he, hs, ht⟩ ih ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_insert] at he
    have hea : e ≠ a := fun h ↦ he.2 (Or.inl h)
    exact ih.tail ⟨⟨e, hea⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
      he.2 (Or.inr (mem_map_embedDel.mpr ⟨hea, hm⟩))⟩, hs, ht⟩
  · refine ih.tail ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, hs, ht⟩
    rcases Finset.mem_insert.mp hm with ha | hm
    · exact e.2 ha
    · exact (Finset.mem_sdiff.mp he).2 (mem_map_embedDel.mp hm).2

private theorem pathMissingAltSum_split [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) (s t : V) (a : E) :
    D.pathMissingAltSum s t =
      (∑ B ∈ (D.pathMissingFinset s t).filter (a ∉ ·), (-1 : ℤ) ^ B.card) -
        (D.deleteEdge a).pathMissingAltSum s t := by
  classical
  have hwith : ∑ B ∈ (D.pathMissingFinset s t).filter (a ∈ ·), (-1 : ℤ) ^ B.card =
      - (D.deleteEdge a).pathMissingAltSum s t := by
    rw [pathMissingAltSum_def, ← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun B' _ ↦ insert a (B'.map (embedDel a)))
      (fun B' hB' ↦ Finset.mem_filter.mpr ⟨(D.mem_pathMissingFinset s t _).mpr
        ((isPathMissing_insert_embedDel_iff D s t a B').mpr
          ((mem_pathMissingFinset _ _ _ _).mp hB')), Finset.mem_insert_self _ _⟩)
      (fun B₁ _ B₂ _ heq ↦ by
        have hm := congrArg (·.erase a) heq
        rw [Finset.erase_insert (by simp [embedDel]),
          Finset.erase_insert (by simp [embedDel])] at hm
        exact Finset.map_injective (embedDel a) hm)
      (fun B hB ↦ by
        rcases Finset.mem_filter.mp hB with ⟨hM, haB⟩
        let B' : Finset {e : E // e ≠ a} := (B.erase a).subtype (· ≠ a)
        have hmap : insert a (B'.map (embedDel a)) = B := by
          ext e; rw [Finset.mem_insert, mem_map_embedDel]
          by_cases hea : e = a <;> simp [B', hea, haB]
        exact ⟨B', (mem_pathMissingFinset _ _ _ _).mpr ((isPathMissing_insert_embedDel_iff D s t a
          B').mp (hmap ▸ (mem_pathMissingFinset _ _ _ _).mp hM)), hmap⟩)
      (fun B' _ ↦ by
        rw [Finset.card_insert_of_notMem (by simp [embedDel]), Finset.card_map, pow_succ,
          mul_neg_one])).symm
  rw [pathMissingAltSum_def, ← Finset.sum_filter_add_sum_filter_not _ (a ∈ ·), hwith, add_comm,
    sub_eq_add_neg]

private theorem sum_filter_notMem_eq_map [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) (s t : V) (a : E) (S : Finset (Finset {e : E // e ≠ a}))
    (hS : ∀ B', B' ∈ S ↔ D.IsPathMissing s t (B'.map (embedDel a))) :
    ∑ B ∈ (D.pathMissingFinset s t).filter (a ∉ ·), (-1 : ℤ) ^ B.card =
      ∑ B' ∈ S, (-1 : ℤ) ^ B'.card := by
  refine (Finset.sum_bij (fun B' _ ↦ B'.map (embedDel a))
    (fun B' hB' ↦ Finset.mem_filter.mpr
      ⟨(D.mem_pathMissingFinset s t _).mpr ((hS B').mp hB'), by simp [embedDel]⟩)
    (fun _ _ _ _ heq ↦ Finset.map_injective (embedDel a) heq)
    (fun B hB ↦ by
      rcases Finset.mem_filter.mp hB with ⟨hM, haB⟩
      let B' : Finset {e : E // e ≠ a} := B.subtype (· ≠ a)
      have hmap : B'.map (embedDel a) = B := by
        ext e; rw [mem_map_embedDel]
        exact ⟨fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h,
          fun h ↦ ⟨fun heq ↦ haB (heq ▸ h), Finset.mem_subtype.mpr h⟩⟩
      exact ⟨B', (hS B').mpr (hmap ▸ (D.mem_pathMissingFinset s t _).mp hM), hmap⟩)
    (fun B' _ ↦ by rw [Finset.card_map])).symm

/-- Base deletion identity when `a` goes directly from `s` to `t` and `a` is the unique arc. -/
theorem pathMissingAltSum_eq_one_of_card_eq_one [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) {a : E}
    (hsa : D.src a = s) (hta : D.tgt a = t) (hcard : Fintype.card E = 1) :
    D.pathMissingAltSum s t = 1 := by
  have : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hsingle : D.pathMissingFinset s t = {∅} := by
    ext B
    refine ⟨fun hB ↦ Finset.mem_singleton.mpr ?_, fun hB ↦ (Finset.mem_singleton.mp hB) ▸
      (D.mem_pathMissingFinset s t _).mpr ((D.isPathMissing_iff_reachesIn s t _).mpr
        (hsa ▸ hta ▸ ReachesIn.single (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp⟩)))⟩
    rw [mem_pathMissingFinset, isPathMissing_iff_arrowWalk] at hB
    rcases hB with ⟨p, _, hpB⟩; by_contra hne
    obtain ⟨e, heB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨ar, har⟩ := List.exists_mem_of_ne_nil p.arrows (TauCeti.ArrowWalk.arrows_ne_nil p hst)
    exact hpB ar har ((Subsingleton.elim ar.2.2.1 e).symm ▸ heB)
  rw [pathMissingAltSum_def, hsingle, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- Deletion identity when `a` goes directly from `s` to `t` and another arc exists. -/
theorem pathMissingAltSum_eq_neg_deleteEdge_of_tgt_eq [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} {a : E}
    (hsa : D.src a = s) (hta : D.tgt a = t) (hcard : 1 < Fintype.card E) :
    D.pathMissingAltSum s t = - (D.deleteEdge a).pathMissingAltSum s t := by
  obtain ⟨b, hab⟩ := Fintype.exists_ne_of_one_lt_card hcard a
  rw [pathMissingAltSum_split D s t a, sum_filter_notMem_eq_map D s t a Finset.univ (fun B' ↦ by
    simp only [Finset.mem_univ, true_iff, isPathMissing_iff_reachesIn]
    exact hsa ▸ hta ▸
      ReachesIn.single (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [embedDel]⟩)),
    sum_neg_one_pow_eq_zero_of_toggle Finset.univ ⟨b, hab⟩ (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩),
    zero_sub]

private theorem isPathMissing_embedDel_iff_contractSourceArc [Fintype E] [DecidableEq V]
    [DecidableEq E] (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) {a : E}
    (hsa : D.src a = s) (hu : D.tgt a ≠ s) (hut : D.tgt a ≠ t)
    (B' : Finset {e : E // e ≠ a}) :
    D.IsPathMissing s t (B'.map (embedDel a)) ↔
      (D.contractSourceArc s a hu).IsPathMissing ⟨s, hu.symm⟩ ⟨t, hut.symm⟩ B' := by
  let u := D.tgt a; let D'' := D.contractSourceArc s a hu
  let s' : {v : V // v ≠ u} := ⟨s, hu.symm⟩; let t' : {v : V // v ≠ u} := ⟨t, hut.symm⟩
  let proj := contractProj D s a hu
  have hproj_s : proj s = s' := by simp [proj, contractProj, hu.symm, s']
  have hproj_t : proj t = t' := by simp [proj, contractProj, hut.symm, t']
  rw [isPathMissing_iff_reachesIn, isPathMissing_iff_reachesIn, reachesIn_def, reachesIn_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · suffices ∀ x, Relation.ReflTransGen
        (fun x y ↦ ∃ e ∈ Finset.univ \ B'.map (embedDel a), D.src e = x ∧ D.tgt e = y) s x →
        Relation.ReflTransGen
          (fun x y ↦ ∃ e ∈ Finset.univ \ B', D''.src e = x ∧ D''.tgt e = y) s' (proj x) from
      have hr := this t h; by rwa [hproj_t] at hr
    intro x hx; induction hx with
    | refl => rw [hproj_s]
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he, hs, ht⟩
      by_cases hea : e = a
      · have hpc : proj c = s' := by rw [← ht, hea]; simp [proj, contractProj, s']
        rw [hpc]
      · exact ih.tail ⟨⟨e, hea⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
          (Finset.mem_sdiff.mp he).2 (mem_map_embedDel.mpr ⟨hea, hm⟩)⟩,
          by subst hs; rfl, by subst ht; rfl⟩
  · suffices ∀ y' : {v : V // v ≠ u}, Relation.ReflTransGen
        (fun x y ↦ ∃ e ∈ Finset.univ \ B', D''.src e = x ∧ D''.tgt e = y) s' y' →
        y' = s' ∨ Relation.ReflTransGen
          (fun x y ↦ ∃ e ∈ Finset.univ \ B'.map (embedDel a), D.src e = x ∧ D.tgt e = y) s y'.1 by
      rcases this t' h with heq | hr
      · exact absurd (congrArg Subtype.val heq).symm hst
      · exact hr
    intro y' hy'; induction hy' with
    | refl => exact Or.inl rfl
    | @tail x' y' _ hxy ih =>
      by_cases hys : y' = s'
      · exact Or.inl hys
      · refine Or.inr ?_; rcases hxy with ⟨e, he, hs, ht⟩
        have he_del : e.1 ∈ Finset.univ \ B'.map (embedDel a) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
            (Finset.mem_sdiff.mp he).2 (mem_map_embedDel.mp hm).2⟩
        have het : D.tgt e.1 = y'.1 := by
          by_cases htu : D.tgt e.1 = u
          · rw [contractSourceArc_tgt_eq D s a hu htu] at ht; exact absurd ht.symm hys
          · rw [contractSourceArc_tgt_ne D s a hu htu] at ht; exact congrArg Subtype.val ht
        by_cases hsu : D.src e.1 = u
        · exact (Relation.ReflTransGen.single ⟨a, by simp [embedDel], hsa, rfl⟩).tail
            ⟨e.1, he_del, hsu, het⟩
        · rw [contractSourceArc_src_ne D s a hu hsu] at hs
          rcases ih with rfl | ih
          · exact Relation.ReflTransGen.single ⟨e.1, he_del, congrArg Subtype.val hs, het⟩
          · exact ih.tail ⟨e.1, he_del, congrArg Subtype.val hs, het⟩

/-- Deletion-contraction identity for `pathMissingAltSum` when `D.src a = s`, `D.tgt a ≠ s`,
and `D.tgt a ≠ t`. -/
theorem pathMissingAltSum_eq_contractSourceArc_sub_deleteEdge [Fintype E] [DecidableEq V]
    [DecidableEq E] (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) {a : E}
    (hsa : D.src a = s) (hu : D.tgt a ≠ s) (hut : D.tgt a ≠ t) :
    D.pathMissingAltSum s t =
      (D.contractSourceArc s a hu).pathMissingAltSum ⟨s, hu.symm⟩ ⟨t, hut.symm⟩ -
        (D.deleteEdge a).pathMissingAltSum s t := by
  rw [pathMissingAltSum_split D s t a, sum_filter_notMem_eq_map D s t a
    ((D.contractSourceArc s a hu).pathMissingFinset ⟨s, hu.symm⟩ ⟨t, hut.symm⟩)
    (fun B' ↦ by
      rw [mem_pathMissingFinset]
      exact (isPathMissing_embedDel_iff_contractSourceArc D hst hsa hu hut B').symm),
    pathMissingAltSum_def]
  simp only [pathMissingAltSum_def]

end DeletionContraction

/-! ### Grinberg-Lewis-Katthan Alternating Sum Theorem -/

section MainTheorems
variable {V E : Type*}

/-- Clause (a): if `D` has a useless arc `e` for `s`-`t` paths, then `pathMissingAltSum D s t = 0`.
-/
theorem pathMissingAltSum_eq_zero_of_not_isUsefulArc [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} {e : E} (he : ¬ D.IsUsefulArc s t e) :
    D.pathMissingAltSum s t = 0 := by
  rw [pathMissingAltSum_def]
  refine sum_neg_one_pow_eq_zero_of_toggle (D.pathMissingFinset s t) e fun B hB ↦ ?_
  simp only [mem_pathMissingFinset] at hB ⊢
  refine ⟨?_, hB.mono (Finset.erase_subset e B)⟩
  rw [isPathMissing_iff_avoid] at hB ⊢
  rcases hB with ⟨p, hp, hpB⟩
  refine ⟨p, hp, fun e' he' hm ↦ ?_⟩
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exact he ⟨p, hp, he'⟩
  · exact hpB e' he' hm

/-- Parity corollary of Clause (a): if `D` has a useless arc, `(D.pathMissingFinset s t).card` is
even. -/
theorem even_card_pathMissingFinset_of_not_isUsefulArc [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} {e : E} (he : ¬ D.IsUsefulArc s t e) :
    Even (D.pathMissingFinset s t).card := by
  rw [even_card_pathMissingFinset_iff_even_pathMissingAltSum,
    pathMissingAltSum_eq_zero_of_not_isUsefulArc D he]
  exact Even.zero

/-- Clause (c): if `E` is empty and `s ≠ t`, then `pathMissingAltSum D s t = 0`. -/
theorem pathMissingAltSum_eq_zero_of_isEmpty [Fintype E] [DecidableEq E] [IsEmpty E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    D.pathMissingAltSum s t = 0 := by
  have hemp : D.pathMissingFinset s t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
    rw [mem_pathMissingFinset, isPathMissing_iff_arrowWalk] at hB
    rcases hB with ⟨p, _, _⟩
    obtain ⟨ar, _⟩ := List.exists_mem_of_ne_nil p.arrows (TauCeti.ArrowWalk.arrows_ne_nil p hst)
    exact IsEmpty.false ar.2.2.1
  rw [pathMissingAltSum_def, hemp, Finset.sum_empty]

/-- Parity corollary of Clause (c): if `E` is empty and `s ≠ t`, `(D.pathMissingFinset s t).card` is
even. -/
theorem even_card_pathMissingFinset_of_isEmpty [Fintype E] [DecidableEq E] [IsEmpty E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    Even (D.pathMissingFinset s t).card := by
  rw [even_card_pathMissingFinset_iff_even_pathMissingAltSum,
    pathMissingAltSum_eq_zero_of_isEmpty D hst]
  exact Even.zero

private theorem hasCycle_deleteEdge_of_forall_isUsefulArc [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} (huse : ∀ e : E, D.IsUsefulArc s t e)
    (hcyc : D.HasCycle) {a : E} (hsa : D.src a = s) : (D.deleteEdge a).HasCycle := by
  rw [hasCycle_iff_transGen] at hcyc ⊢; rcases hcyc with ⟨v, hv⟩
  have hns : ∀ {x y : V}, Relation.TransGen D.toDigraph.Adj x y → y ≠ s := fun hxy hys ↦ by
    rcases Relation.TransGen.tail'_iff.mp hxy with ⟨_, _, hadj⟩
    rcases (D.toDigraph_adj _ _).mp hadj with ⟨e, _, ht⟩
    exact (huse e).tgt_ne_source (ht.trans hys)
  suffices ∀ y, Relation.TransGen D.toDigraph.Adj v y →
      Relation.TransGen (D.deleteEdge a).toDigraph.Adj v y from ⟨v, this v hv⟩
  have hvs : v ≠ s := hns hv
  intro y hy; induction hy with
  | single hvy =>
    rcases (D.toDigraph_adj _ _).mp hvy with ⟨e, hs, ht⟩
    exact Relation.TransGen.single (((D.deleteEdge a).toDigraph_adj _ _).mpr
      ⟨⟨e, fun h ↦ hvs (hs.symm.trans (h ▸ hsa))⟩, hs, ht⟩)
  | @tail b c hvb hbc ih =>
    rcases (D.toDigraph_adj _ _).mp hbc with ⟨e, hs, ht⟩
    exact ih.tail (((D.deleteEdge a).toDigraph_adj _ _).mpr
      ⟨⟨e, fun h ↦ hns hvb (hs.symm.trans (h ▸ hsa))⟩, hs, ht⟩)

private theorem card_subtype_ne_lt {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {e : α // e ≠ a} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // x = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl, h1]

private theorem pathMissingAltSum_eq_zero_of_hasCycle_aux :
    ∀ (n : ℕ) {V' : Type u_1} {E' : Type u_2} [Fintype E'] [DecidableEq E']
      (G : DirectedMultigraph V' E') {s' t' : V'},
      Fintype.card E' = n → s' ≠ t' → G.HasCycle → G.pathMissingAltSum s' t' = 0 := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro V' E' _ _ G s' t' hcard hst' hcyc'; classical
  by_cases huse : ∀ e : E', G.IsUsefulArc s' t' e
  · by_cases hout : ∃ a : E', G.src a = s'
    · rcases hout with ⟨a, hsa⟩
      have hdel_cyc := hasCycle_deleteEdge_of_forall_isUsefulArc G huse hcyc' hsa
      have hcard_del : Fintype.card {e : E' // e ≠ a} < n := by
        rw [card_subtype_ne_lt, hcard]; have := Fintype.card_pos_iff.mpr ⟨a⟩; omega
      have hdel_zero := ih _ hcard_del (G.deleteEdge a) rfl hst' hdel_cyc
      by_cases htat : G.tgt a = t'
      · have hgt1 : 1 < Fintype.card E' := by
          rw [hasCycle_iff_transGen] at hdel_cyc; rcases hdel_cyc with ⟨v, hv⟩
          rcases Relation.TransGen.head'_iff.mp hv with ⟨u, huv, _⟩
          rcases ((G.deleteEdge a).toDigraph_adj v u).mp huv with ⟨b, _, _⟩
          exact Fintype.one_lt_card_iff.mpr ⟨a, b.1, b.2.symm⟩
        rw [pathMissingAltSum_eq_neg_deleteEdge_of_tgt_eq G hsa htat hgt1, hdel_zero, neg_zero]
      · have hu : G.tgt a ≠ s' := (huse a).tgt_ne_source
        have hcon_cyc : (G.contractSourceArc s' a hu).HasCycle := by
          rw [hasCycle_iff_transGen] at hdel_cyc ⊢; rcases hdel_cyc with ⟨v, hv⟩
          refine ⟨contractProj G s' a hu v, Relation.TransGen.lift (contractProj G s' a hu)
            (fun _ _ h ↦ ?_) _ _ hv⟩
          rcases ((G.deleteEdge a).toDigraph_adj _ _).mp h with ⟨e, hs, ht⟩
          exact ((G.contractSourceArc s' a hu).toDigraph_adj _ _).mpr ⟨e, hs ▸ rfl, ht ▸ rfl⟩
        have hcon_zero := ih _ hcard_del (G.contractSourceArc s' a hu) (s' := ⟨s', hu.symm⟩)
          (t' := ⟨t', Ne.symm htat⟩) rfl (fun h ↦ hst' (congrArg Subtype.val h)) hcon_cyc
        rw [pathMissingAltSum_eq_contractSourceArc_sub_deleteEdge G hst' hsa hu htat,
          hcon_zero, hdel_zero, sub_zero]
    · push Not at hout
      have hemp : G.pathMissingFinset s' t' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
        rw [mem_pathMissingFinset, isPathMissing_iff_reachesIn, reachesIn_def] at hB
        rcases Relation.ReflTransGen.cases_head hB with rfl | ⟨_, ⟨e, _, hs, _⟩, _⟩
        · exact hst' rfl
        · exact hout e hs
      rw [pathMissingAltSum_def, hemp, Finset.sum_empty]
  · push Not at huse; rcases huse with ⟨e, he⟩
    exact pathMissingAltSum_eq_zero_of_not_isUsefulArc G he

/-- Clause (b): if `D` has a directed cycle and `s ≠ t`, then `pathMissingAltSum D s t = 0`. -/
theorem pathMissingAltSum_eq_zero_of_hasCycle [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) (hcyc : D.HasCycle) :
    D.pathMissingAltSum s t = 0 :=
  pathMissingAltSum_eq_zero_of_hasCycle_aux (Fintype.card E) D rfl hst hcyc

/-- Parity corollary of Clause (b): if `D` has a directed cycle and `s ≠ t`,
`(D.pathMissingFinset s t).card` is even. -/
theorem even_card_pathMissingFinset_of_hasCycle [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) (hcyc : D.HasCycle) :
    Even (D.pathMissingFinset s t).card := by
  rw [even_card_pathMissingFinset_iff_even_pathMissingAltSum,
    pathMissingAltSum_eq_zero_of_hasCycle D hst hcyc]
  exact Even.zero

private theorem not_hasCycle_deleteEdge [Fintype E] [DecidableEq E] {D : DirectedMultigraph V E}
    (hacyc : ¬ D.HasCycle) (a : E) : ¬ (D.deleteEdge a).HasCycle := fun hcyc ↦ hacyc <| by
  rw [hasCycle_iff_transGen] at hcyc ⊢; rcases hcyc with ⟨v, hv⟩
  exact ⟨v, Relation.TransGen.lift id (fun _ _ h ↦ by
    rcases ((D.deleteEdge a).toDigraph_adj _ _).mp h with ⟨e, hs, ht⟩
    exact (D.toDigraph_adj _ _).mpr ⟨e.1, hs, ht⟩) _ _ hv⟩

private theorem reaches_contractSourceArc [DecidableEq V] {D : DirectedMultigraph V E}
    {s : V} {a : E} (hsa : D.src a = s) (hu : D.tgt a ≠ s) {x y : V} (h : D.Reaches x y) :
    (D.contractSourceArc s a hu).Reaches (contractProj D s a hu x) (contractProj D s a hu y) := by
  rw [reaches_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases (D.toDigraph_adj _ _).mp hbc with ⟨e, hs, ht⟩
    by_cases hea : e = a
    · have hbc' : contractProj D s a hu b = contractProj D s a hu c := by
        rw [← hs, ← ht, hea, hsa]; simp [contractProj, hu.symm]
      exact hbc' ▸ ih
    · exact ih.tail (((D.contractSourceArc s a hu).toDigraph_adj _ _).mpr
        ⟨⟨e, hea⟩, hs ▸ rfl, ht ▸ rfl⟩)

private theorem not_hasCycle_contractSourceArc [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : DirectedMultigraph V E} (hacyc : ¬ D.HasCycle) {s : V} {a : E} (hsa : D.src a = s)
    (hu : D.tgt a ≠ s) (huniq : ∀ e : E, D.tgt e = D.tgt a → e = a) :
    ¬ (D.contractSourceArc s a hu).HasCycle := fun hcyc ↦ hacyc <| by
  rw [hasCycle_iff_transGen] at hcyc ⊢; rcases hcyc with ⟨v', hv'⟩
  refine ⟨v'.1, Relation.TransGen.lift' Subtype.val (fun x' y' h ↦ ?_) _ _ hv'⟩
  rcases ((D.contractSourceArc s a hu).toDigraph_adj _ _).mp h with ⟨e, hs, ht⟩
  have hte : D.tgt e.1 ≠ D.tgt a := fun hm ↦ e.2 (huniq e.1 hm)
  rw [contractSourceArc_tgt_ne D s a hu hte] at ht
  have ht_eq : D.tgt e.1 = y'.1 := congrArg Subtype.val ht
  by_cases hse : D.src e.1 = D.tgt a
  · rw [contractSourceArc_src_eq D s a hu hse] at hs
    exact Relation.TransGen.head ((D.toDigraph_adj _ _).mpr ⟨a, hsa.trans (congrArg Subtype.val hs),
      rfl⟩) (Relation.TransGen.single ((D.toDigraph_adj _ _).mpr ⟨e.1, hse, ht_eq⟩))
  · rw [contractSourceArc_src_ne D s a hu hse] at hs
    exact Relation.TransGen.single ((D.toDigraph_adj _ _).mpr ⟨e.1, congrArg Subtype.val hs, ht_eq⟩)

private theorem reaches_deleteEdge_of_not_reaches_src {D : DirectedMultigraph V E}
    {a : E} {x y : V} (h : D.Reaches x y) (hnr : ¬ D.Reaches x (D.src a)) :
    (D.deleteEdge a).Reaches x y := by
  rw [reaches_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    rcases (D.toDigraph_adj _ _).mp hbc with ⟨e, hs, ht⟩
    exact ih.tail (((D.deleteEdge a).toDigraph_adj _ _).mpr
      ⟨⟨e, fun h ↦ hnr ((D.reaches_def _ _).mpr (by rwa [← h, hs]))⟩, hs, ht⟩)

private theorem reaches_deleteEdge_of_not_reaches_tgt {D : DirectedMultigraph V E}
    {a : E} {x y : V} (h : D.Reaches x y) (hnr : ¬ D.Reaches (D.tgt a) y) :
    (D.deleteEdge a).Reaches x y := by
  rw [reaches_def] at h ⊢
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head b c hbc hcy ih =>
    rcases (D.toDigraph_adj _ _).mp hbc with ⟨e, hs, ht⟩
    exact Relation.ReflTransGen.head (((D.deleteEdge a).toDigraph_adj _ _).mpr
      ⟨⟨e, fun h ↦ hnr ((D.reaches_def _ _).mpr (by rwa [← h, ht]))⟩, hs, ht⟩) ih

private theorem activeOutVertices_deleteEdge_eq [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {D : DirectedMultigraph V E} {a a' : E} (hne : a' ≠ a)
    (hsa' : D.src a' = D.src a) : (D.deleteEdge a).activeOutVertices = D.activeOutVertices := by
  ext v; simp only [mem_activeOutVertices, outdeg_def, Finset.card_pos]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.1, (D.mem_outEdges v e.1).mpr
    (((D.deleteEdge a).mem_outEdges v _).mp he)⟩, fun ⟨e, he⟩ ↦ ?_⟩
  have hsrc : D.src e = v := (D.mem_outEdges v e).mp he
  by_cases hea : e = a
  · exact ⟨⟨a', hne⟩, ((D.deleteEdge a).mem_outEdges v _).mpr (hsa'.trans (hea ▸ hsrc))⟩
  · exact ⟨⟨e, hea⟩, ((D.deleteEdge a).mem_outEdges v _).mpr hsrc⟩

private theorem card_activeOutVertices_contractSourceArc [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {D : DirectedMultigraph V E} {s : V} {a b : E} (hsa : D.src a = s)
    (hu : D.tgt a ≠ s) (hsb : D.src b = D.tgt a) (hba : b ≠ a) :
    (D.contractSourceArc s a hu).activeOutVertices.card + 1 = D.activeOutVertices.card := by
  let D'' := D.contractSourceArc s a hu
  have hu_mem : D.tgt a ∈ D.activeOutVertices := by
    rw [mem_activeOutVertices, outdeg_def, Finset.card_pos]
    exact ⟨b, (D.mem_outEdges _ b).mpr hsb⟩
  have hbij : D''.activeOutVertices.card = (D.activeOutVertices.erase (D.tgt a)).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ?_)
    · rw [mem_activeOutVertices, outdeg_def, Finset.card_pos] at hv
      rcases hv with ⟨e, he⟩; rw [D''.mem_outEdges] at he
      refine Finset.mem_erase.mpr ⟨v.2, (D.mem_activeOutVertices v.1).mpr ?_⟩
      rw [outdeg_def, Finset.card_pos]
      by_cases hvs : v.1 = s
      · exact ⟨a, (D.mem_outEdges _ a).mpr (hsa.trans hvs.symm)⟩
      · have hsu : D.src e.1 ≠ D.tgt a := fun h ↦ by
          rw [contractSourceArc_src_eq D s a hu h] at he; exact hvs (congrArg Subtype.val he).symm
        rw [contractSourceArc_src_ne D s a hu hsu] at he
        exact ⟨e.1, (D.mem_outEdges _ e.1).mpr (congrArg Subtype.val he)⟩
    · rcases Finset.mem_erase.mp hv with ⟨hvu, hv_act⟩
      rw [mem_activeOutVertices, outdeg_def, Finset.card_pos] at hv_act
      rcases hv_act with ⟨e, he⟩; rw [D.mem_outEdges] at he
      refine ⟨⟨v, hvu⟩, (D''.mem_activeOutVertices ⟨v, hvu⟩).mpr ?_, rfl⟩
      rw [outdeg_def, Finset.card_pos]
      by_cases hea : e = a
      · exact ⟨⟨b, hba⟩, (D''.mem_outEdges _ ⟨b, hba⟩).mpr
          (by rw [contractSourceArc_src_eq D s a hu hsb]
              exact Subtype.ext (he.symm.trans (hea ▸ hsa)).symm)⟩
      · exact ⟨⟨e, hea⟩, (D''.mem_outEdges _ ⟨e, hea⟩).mpr
          (by rw [contractSourceArc_src_ne D s a hu (he.symm ▸ hvu)]; exact Subtype.ext he)⟩
  rw [hbij, Finset.card_erase_add_one hu_mem]

private theorem exists_min_source_arc [Finite V] [Fintype E]
    {G : DirectedMultigraph V E} {s' t' : V} [Nonempty E] (hst' : s' ≠ t') (hacyc : ¬ G.HasCycle)
    (huse : ∀ e : E, G.IsUsefulArc s' t' e) :
    ∃ a : E, G.src a = s' ∧ G.tgt a ≠ s' ∧ (∀ e : E, G.tgt e = G.tgt a → G.src e = s') := by
  classical
  let := Fintype.ofFinite V
  have hda : G.toDigraph.IsAcyclic := fun v hv ↦ hacyc ((G.hasCycle_iff_transGen).mpr ⟨v, hv⟩)
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hda
  let S : Finset V := Finset.univ.filter fun v ↦ v ≠ s' ∧ 0 < G.indeg v
  have hSne : S.Nonempty := by
    obtain ⟨e₀⟩ := ‹Nonempty E›; rcases huse e₀ with ⟨p, _, _⟩
    cases p with
    | nil => exact absurd rfl hst'
    | @cons _ v₁ _ a₀ _ _ hta₀ _ =>
      exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta₀ ▸ (huse a₀).tgt_ne_source,
        by rw [indeg_def, Finset.card_pos]; exact ⟨a₀, (G.mem_inEdges v₁ a₀).mpr hta₀⟩⟩⟩
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image σ hSne
  obtain ⟨hu, hu_in⟩ := (Finset.mem_filter.mp huS).2
  have honly : ∀ e : E, G.tgt e = u → G.src e = s' := fun e hte ↦ by
    by_contra hne_s
    have hreach := (huse e).reaches_src; rw [reaches_def] at hreach
    rcases Relation.ReflTransGen.cases_tail hreach with hsw | ⟨_, _, hyw⟩
    · exact hne_s hsw
    · rcases (G.toDigraph_adj _ _).mp hyw with ⟨e₁, _, ht₁⟩
      have hlt := hσ ((G.toDigraph_adj (G.src e) u).mpr ⟨e, rfl, hte⟩)
      have hle := hu_min (G.src e) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_s,
        by rw [indeg_def, Finset.card_pos]; exact ⟨e₁, (G.mem_inEdges _ e₁).mpr ht₁⟩⟩)
      omega
  rw [indeg_def, Finset.card_pos] at hu_in; rcases hu_in with ⟨a, hta⟩; rw [G.mem_inEdges] at hta
  exact ⟨a, honly a hta, hta ▸ hu, fun e he ↦ honly e (he.trans hta)⟩

private theorem pathMissingAltSum_eq_neg_one_pow_aux :
    ∀ (n : ℕ) {V' : Type u_1} {E' : Type u_2} [Fintype V'] [Fintype E'] [DecidableEq V']
      [DecidableEq E'] (G : DirectedMultigraph V' E') {s' t' : V'},
      Fintype.card E' = n → Nonempty E' → s' ≠ t' → ¬ G.HasCycle →
      (∀ e : E', G.IsUsefulArc s' t' e) →
      G.pathMissingAltSum s' t' = (-1 : ℤ) ^ (Fintype.card E' - G.activeOutVertices.card) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro V' E' _ _ _ _ G s' t' hcard hne hst' hacyc huse
  have hda : G.toDigraph.IsAcyclic := fun v hv ↦ hacyc ((G.hasCycle_iff_transGen).mpr ⟨v, hv⟩)
  obtain ⟨a, hsa, hu, honly⟩ := exists_min_source_arc hst' hacyc huse
  have hcard_del : Fintype.card {e : E' // e ≠ a} < n := by
    rw [card_subtype_ne_lt, hcard]; have := Fintype.card_pos_iff.mpr ⟨a⟩; omega
  have hnr_tgt_src : ∀ e' : E', ¬ G.Reaches (G.tgt e') (G.src a) := fun e' hr ↦
    (huse e').tgt_ne_source (hda.eq_of_reflTransGen ((G.reaches_def _ _).mp (hsa ▸ hr))
      ((G.reaches_def _ _).mp (Reaches.trans (huse e').reaches_src (Reaches.single e'))))
  by_cases hut : G.tgt a = t'
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hne)) with h1 | hgt1
    · have : Subsingleton E' := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
      have hact : G.activeOutVertices = {s'} := by
        ext v; simp only [mem_activeOutVertices, Finset.mem_singleton, outdeg_def, Finset.card_pos]
        exact ⟨fun ⟨e, he⟩ ↦ ((G.mem_outEdges v e).mp he).symm.trans
          (congrArg G.src (Subsingleton.elim e a) |>.trans hsa),
          fun h ↦ ⟨a, (G.mem_outEdges v a).mpr (hsa.trans h.symm)⟩⟩
      rw [pathMissingAltSum_eq_one_of_card_eq_one G hst' hsa hut h1.symm, hact,
        Finset.card_singleton, h1.symm, Nat.sub_self, pow_zero]
    · obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card hgt1 a
      let G' := G.deleteEdge a; have hacyc' := not_hasCycle_deleteEdge hacyc a
      have huse' : ∀ e' : {e : E' // e ≠ a}, G'.IsUsefulArc s' t' e' := fun e' ↦ by
        rw [isUsefulArc_iff_reaches_of_not_hasCycle hacyc']
        have hnr1 : ¬ G.Reaches (G.tgt a) (G.src e'.1) := fun hr ↦
          (huse e'.1).tgt_ne_source (by
            have h1 := hda.eq_of_reflTransGen ((G.reaches_def _ _).mp (hut ▸ hr))
              ((G.reaches_def _ _).mp (Reaches.trans (Reaches.single e'.1) (huse e'.1).reaches_tgt))
            exact absurd (Relation.TransGen.head' ((G.toDigraph_adj _ _).mpr ⟨e'.1, h1.symm, rfl⟩)
              ((G.reaches_def _ _).mp (huse e'.1).reaches_tgt)) (hda t'))
        exact ⟨reaches_deleteEdge_of_not_reaches_tgt (huse e'.1).reaches_src hnr1,
          reaches_deleteEdge_of_not_reaches_src (huse e'.1).reaches_tgt (hnr_tgt_src e'.1)⟩
      have hout_eq : G'.activeOutVertices = G.activeOutVertices := by
        have hfirst : ∃ a₁ : {e : E' // e ≠ a}, G.src a₁.1 = s' := by
          by_cases hsb : G.src b = s'
          · exact ⟨⟨b, hba⟩, hsb⟩
          · rcases Relation.ReflTransGen.cases_head
              ((G'.reaches_def _ _).mp (huse' ⟨b, hba⟩).reaches_src) with h | ⟨_, hadj, _⟩
            · exact absurd h.symm hsb
            · rcases (G'.toDigraph_adj _ _).mp hadj with ⟨a₁, ha₁s, _⟩; exact ⟨a₁, ha₁s⟩
        rcases hfirst with ⟨a₁, ha₁s⟩
        exact activeOutVertices_deleteEdge_eq a₁.2 (ha₁s.trans hsa.symm)
      have hih := ih _ hcard_del G' rfl ⟨⟨b, hba⟩⟩ hst' hacyc' huse'
      have hle := G'.card_activeOutVertices_le; rw [hout_eq, card_subtype_ne_lt] at hle
      rw [pathMissingAltSum_eq_neg_deleteEdge_of_tgt_eq G hsa hut hgt1, hih, hout_eq,
        card_subtype_ne_lt, ← neg_one_mul, ← pow_succ']
      congr 1; omega
  · by_cases hpar : ∃ a' : E', a' ≠ a ∧ G.tgt a' = G.tgt a
    · rcases hpar with ⟨a', ha'a, ha'u⟩
      have hsa' : G.src a' = s' := honly a' ha'u
      let G' := G.deleteEdge a; let G'' := G.contractSourceArc s' a hu
      have hcon_cyc : G''.HasCycle := HasCycle.of_isLoop (e := ⟨a', ha'a⟩) (by
        change G''.src ⟨a', ha'a⟩ = G''.tgt ⟨a', ha'a⟩
        rw [contractSourceArc_src_ne G s' a hu (hsa'.symm ▸ hu.symm),
          contractSourceArc_tgt_eq G s' a hu ha'u]; exact Subtype.ext hsa')
      have hcon_zero := pathMissingAltSum_eq_zero_of_hasCycle G'' (s := ⟨s', hu.symm⟩)
        (t := ⟨t', Ne.symm hut⟩) (fun h ↦ hst' (congrArg Subtype.val h)) hcon_cyc
      have hacyc' := not_hasCycle_deleteEdge hacyc a
      have huse' : ∀ e' : {e : E' // e ≠ a}, G'.IsUsefulArc s' t' e' := fun e' ↦ by
        rw [isUsefulArc_iff_reaches_of_not_hasCycle hacyc']
        refine ⟨?_, reaches_deleteEdge_of_not_reaches_src
          (huse e'.1).reaches_tgt (hnr_tgt_src e'.1)⟩
        suffices ∀ z, G.Reaches s' z → G'.Reaches s' z from this _ (huse e'.1).reaches_src
        intro z hz; rw [reaches_def] at hz ⊢
        induction hz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hxy ihz =>
          rcases (G.toDigraph_adj _ _).mp hxy with ⟨e, hxs, hyt⟩
          by_cases hea : e = a
          · exact ihz.tail ((G'.toDigraph_adj _ _).mpr
              ⟨⟨a', ha'a⟩, by simp only [G', deleteEdge_src]; rw [hsa', ← hsa, ← hea, hxs],
                by simp only [G', deleteEdge_tgt]; rw [ha'u, ← hea, hyt]⟩)
          · exact ihz.tail ((G'.toDigraph_adj _ _).mpr ⟨⟨e, hea⟩, hxs, hyt⟩)
      have hout_eq := activeOutVertices_deleteEdge_eq ha'a (hsa'.trans hsa.symm)
      have hih := ih _ hcard_del G' rfl ⟨⟨a', ha'a⟩⟩ hst' hacyc' huse'
      have hle := G'.card_activeOutVertices_le; rw [hout_eq, card_subtype_ne_lt] at hle
      rw [pathMissingAltSum_eq_contractSourceArc_sub_deleteEdge G hst' hsa hu hut, hcon_zero,
        zero_sub, hih, hout_eq, card_subtype_ne_lt, ← neg_one_mul, ← pow_succ']
      congr 1; omega
    · push Not at hpar
      have huniq : ∀ e : E', G.tgt e = G.tgt a → e = a := fun e he ↦
        by_contra fun hea ↦ hpar e hea he
      obtain ⟨b, hsb⟩ : ∃ b : E', G.src b = G.tgt a := by
        rcases Relation.ReflTransGen.cases_head ((G.reaches_def _ _).mp (huse a).reaches_tgt) with
          heq | ⟨_, hadj, _⟩
        · exact absurd heq hut
        · rcases (G.toDigraph_adj _ _).mp hadj with ⟨b, hbs, _⟩; exact ⟨b, hbs⟩
      have hba : b ≠ a := fun h ↦ hu (hsb.symm.trans (h ▸ hsa))
      let G' := G.deleteEdge a; let G'' := G.contractSourceArc s' a hu
      have huseless : ¬ G'.IsUsefulArc s' t' ⟨b, hba⟩ := fun hb ↦ by
        rcases Relation.ReflTransGen.cases_tail ((G'.reaches_def _ _).mp (hsb ▸ hb.reaches_src))
          with heq | ⟨_, _, hadj⟩
        · exact hu heq
        · rcases (G'.toDigraph_adj _ _).mp hadj with ⟨e₁, _, ht₁⟩
          exact e₁.2 (huniq e₁.1 ht₁)
      have hdel_zero := pathMissingAltSum_eq_zero_of_not_isUsefulArc G' huseless
      have hacyc'' := not_hasCycle_contractSourceArc hacyc hsa hu huniq
      have huse'' : ∀ e' : {e : E' // e ≠ a},
          G''.IsUsefulArc ⟨s', hu.symm⟩ ⟨t', Ne.symm hut⟩ e' := fun e' ↦ by
        rw [isUsefulArc_iff_reaches_of_not_hasCycle hacyc'']
        have hps : contractProj G s' a hu s' = ⟨s', hu.symm⟩ := by simp [contractProj, hu.symm]
        have hpt : contractProj G s' a hu t' = ⟨t', Ne.symm hut⟩ := by
          simp [contractProj, Ne.symm hut]
        exact ⟨hps ▸ reaches_contractSourceArc hsa hu (huse e'.1).reaches_src,
          hpt ▸ reaches_contractSourceArc hsa hu (huse e'.1).reaches_tgt⟩
      have hact'' := card_activeOutVertices_contractSourceArc hsa hu hsb hba
      have hih := ih _ hcard_del G'' (s' := ⟨s', hu.symm⟩) (t' := ⟨t', Ne.symm hut⟩) rfl ⟨⟨b, hba⟩⟩
        (fun h ↦ hst' (congrArg Subtype.val h)) hacyc'' huse''
      rw [pathMissingAltSum_eq_contractSourceArc_sub_deleteEdge G hst' hsa hu hut, hdel_zero,
        sub_zero, hih, card_subtype_ne_lt, Nat.sub_sub, add_comm 1]
      exact congrArg (fun k ↦ (-1 : ℤ) ^ (Fintype.card E' - k)) hact''

/-- Clause (d): if `E` is nonempty, `D` is acyclic, `s ≠ t`, and every arc is useful for
`s`-`t` paths, then `pathMissingAltSum D s t = (-1) ^ (Fintype.card E - D.activeOutVertices.card)`.
-/
theorem pathMissingAltSum_eq_neg_one_pow [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} [Nonempty E] (hst : s ≠ t) (hacyc : ¬ D.HasCycle)
    (huse : ∀ e : E, D.IsUsefulArc s t e) :
    D.pathMissingAltSum s t = (-1 : ℤ) ^ (Fintype.card E - D.activeOutVertices.card) :=
  pathMissingAltSum_eq_neg_one_pow_aux (Fintype.card E) D rfl ‹Nonempty E› hst hacyc huse

/-- Parity corollary of Clause (d): under the hypotheses of Clause (d),
`(D.pathMissingFinset s t).card` is odd. -/
theorem odd_card_pathMissingFinset [Finite V] [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} [Nonempty E] (hst : s ≠ t) (hacyc : ¬ D.HasCycle)
    (huse : ∀ e : E, D.IsUsefulArc s t e) :
    Odd (D.pathMissingFinset s t).card := by
  classical
  let := Fintype.ofFinite V
  rw [← Nat.not_even_iff_odd, even_card_pathMissingFinset_iff_even_pathMissingAltSum,
    pathMissingAltSum_eq_neg_one_pow D hst hacyc huse]
  rcases neg_one_pow_eq_or ℤ (Fintype.card E - D.activeOutVertices.card) with h | h <;> rw [h]
  · exact Int.not_even_one
  · rintro ⟨k, hk⟩; omega

end MainTheorems

/-! ### Non-Vacuity Witnesses -/

section Witness

/-- Concrete witnesses on `Fin 2` and `Fin 3`: two parallel arcs `0 → 1` realize Clause (d)
with `pathMissingAltSum = -1` and odd `pathMissingFinset` cardinality, while adding a self-loop
at `1` gives a useless arc and a cycle with `pathMissingAltSum = 0` and even cardinality. -/
theorem witness_parallel_pathMissingAltSum :
    let D₁ : DirectedMultigraph (Fin 2) (Fin 2) := ⟨![0, 0], ![1, 1]⟩
    let D₂ : DirectedMultigraph (Fin 3) (Fin 2) := ⟨![0, 1], ![1, 1]⟩
    (¬ D₁.HasCycle ∧ (∀ e : Fin 2, D₁.IsUsefulArc 0 1 e) ∧
      D₁.pathMissingAltSum 0 1 = -1 ∧ Odd (D₁.pathMissingFinset 0 1).card) ∧
      (D₂.HasCycle ∧ ¬ D₂.IsUsefulArc 0 1 1 ∧
        D₂.pathMissingAltSum 0 1 = 0 ∧ Even (D₂.pathMissingFinset 0 1).card) := by
  intro D₁ D₂
  have h1_acyc : ¬ D₁.HasCycle := by
    rw [hasCycle_iff_transGen]; rintro ⟨v, hv⟩
    suffices ∀ {x y : Fin 2}, Relation.TransGen D₁.toDigraph.Adj x y → x = 0 ∧ y = 1 by
      have := this hv; omega
    intro x y h; induction h with
    | single hadj =>
      rcases (D₁.toDigraph_adj _ _).mp hadj with ⟨e, hs, ht⟩
      fin_cases e <;> exact ⟨hs.symm, ht.symm⟩
    | @tail b c _ hbc ih =>
      rcases (D₁.toDigraph_adj b c).mp hbc with ⟨e, hs, _⟩
      fin_cases e <;> exact absurd (ih.2.symm.trans hs.symm) (by decide)
  have h1_use : ∀ e : Fin 2, D₁.IsUsefulArc 0 1 e := fun e ↦
    ⟨DirectedWalk.cons e (Finset.mem_univ e) (by fin_cases e <;> rfl)
      (by fin_cases e <;> rfl) (DirectedWalk.nil 1), by simp [DirectedWalk.isPath_def], by simp⟩
  have h1_act : D₁.activeOutVertices = {0} := by
    ext v; simp only [mem_activeOutVertices, Finset.mem_singleton, outdeg_def, outEdges_def,
      Finset.card_pos, D₁]
    fin_cases v
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    · exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp at hx, fun h ↦ absurd h (by decide)⟩
  have h2_nuse : ¬ D₂.IsUsefulArc 0 1 1 := fun h ↦ by
    rcases (D₂.isUsefulArc_iff_arrowWalk 0 1 1).mp h with ⟨p, hp, har⟩
    exact TauCeti.ArrowWalk.IsPath.fst_ne_of_mem_arrows hp har rfl
  refine ⟨⟨h1_acyc, h1_use, ?_, odd_card_pathMissingFinset D₁ (by decide) h1_acyc h1_use⟩,
    ⟨HasCycle.of_isLoop (e := (1 : Fin 2)) rfl, h2_nuse,
      pathMissingAltSum_eq_zero_of_not_isUsefulArc D₂ h2_nuse,
      even_card_pathMissingFinset_of_not_isUsefulArc D₂ h2_nuse⟩⟩
  rw [pathMissingAltSum_eq_neg_one_pow D₁ (by decide) h1_acyc h1_use, h1_act]; simp

end Witness

end DirectedMultigraph
