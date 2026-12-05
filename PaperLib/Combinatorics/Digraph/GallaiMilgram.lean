/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge
public import PaperLib.Combinatorics.Digraph.QuasiKernel

/-!
# The Gallai–Milgram Theorem on Directed Multigraphs and Simple Digraphs

Formalizes simple directed paths (`DirectedMultigraph.DirPath`), digraph independence
(`DirectedMultigraph.IsIndepSet`), path covers (`DirectedMultigraph.IsPathCover`), path-cover
endpoints and end-minimality (`DirectedMultigraph.pathCoverEnds`,
`DirectedMultigraph.IsEndMinimalPathCover`), cross-cuts (`DirectedMultigraph.IsCrossCut`), and the
**Gallai–Milgram theorem** for finite loopless directed multigraphs and simple digraphs under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Function

namespace DirectedMultigraph

/-! ### 1. Simple Directed Paths (`DirPath`) -/

section DirPath

variable {V E : Type*}

/-- A simple directed path in `D`, bundling endpoints, `TauCeti.ArrowWalk`, and simplicity. -/
@[ext]
structure DirPath (D : DirectedMultigraph V E) where
  /-- Starting vertex of the path. -/
  startPt : V
  /-- Ending vertex of the path. -/
  endPt : V
  /-- Underlying directed walk along arrows of `D`. -/
  walk : TauCeti.ArrowWalk D.Arrow startPt endPt
  /-- Simplicity: no vertex is visited twice. -/
  isPath : walk.IsPath

/-- The list of vertices visited along `p`, in traversal order. -/
def DirPath.vertexList {D : DirectedMultigraph V E} (p : D.DirPath) : List V :=
  TauCeti.ArrowWalk.vertices p.walk

theorem DirPath.vertexList_def {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList = TauCeti.ArrowWalk.vertices p.walk := by rfl

@[simp] theorem DirPath.nodup_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList.Nodup := (TauCeti.ArrowWalk.isPath_def p.walk).mp p.isPath

@[simp] theorem DirPath.head?_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList.head? = some p.startPt :=
  @Quiver.Path.vertices_head? V ⟨D.Arrow⟩ p.startPt p.endPt p.walk

@[simp] theorem DirPath.getLast?_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList.getLast? = some p.endPt := TauCeti.ArrowWalk.vertices_getLast? p.walk

theorem DirPath.vertexList_ne_nil {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList ≠ [] := fun h ↦ by simpa [h] using p.head?_vertexList

theorem DirPath.startPt_mem_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.startPt ∈ p.vertexList := @Quiver.Path.start_mem_vertices V ⟨D.Arrow⟩ p.startPt p.endPt p.walk

theorem DirPath.endPt_mem_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.endPt ∈ p.vertexList := @Quiver.Path.end_mem_vertices V ⟨D.Arrow⟩ p.startPt p.endPt p.walk

theorem DirPath.isChain_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList.IsChain (fun u v ↦ Nonempty (D.Arrow u v)) :=
  TauCeti.ArrowWalk.isChain_vertices p.walk

/-- The finite set of vertices visited by `p`. -/
def DirPath.vertices [DecidableEq V] {D : DirectedMultigraph V E} (p : D.DirPath) : Finset V :=
  p.vertexList.toFinset

theorem DirPath.vertices_def [DecidableEq V] {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertices = p.vertexList.toFinset := by rfl

@[simp] theorem DirPath.mem_vertices [DecidableEq V] {D : DirectedMultigraph V E}
    {p : D.DirPath} {v : V} : v ∈ p.vertices ↔ v ∈ p.vertexList := by simp [vertices_def]

theorem DirPath.startPt_mem_vertices [DecidableEq V] {D : DirectedMultigraph V E}
    (p : D.DirPath) : p.startPt ∈ p.vertices := p.mem_vertices.mpr p.startPt_mem_vertexList

theorem DirPath.endPt_mem_vertices [DecidableEq V] {D : DirectedMultigraph V E}
    (p : D.DirPath) : p.endPt ∈ p.vertices := p.mem_vertices.mpr p.endPt_mem_vertexList

/-- The number of arcs in a simple directed path `p`. -/
def DirPath.length {D : DirectedMultigraph V E} (p : D.DirPath) : ℕ := p.walk.length

theorem DirPath.length_def {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.length = p.walk.length := by rfl

theorem DirPath.length_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertexList.length = p.length + 1 :=
  @Quiver.Path.vertices_length V ⟨D.Arrow⟩ p.startPt p.endPt p.walk

theorem DirPath.card_vertices [DecidableEq V] {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.vertices.card = p.length + 1 := by
  rw [vertices_def, List.toFinset_card_of_nodup p.nodup_vertexList, p.length_vertexList]

/-- The trivial length-`0` directed path `(v)` at a single vertex `v`. -/
def DirPath.singleton (D : DirectedMultigraph V E) (v : V) : D.DirPath where
  startPt := v; endPt := v; walk := TauCeti.ArrowWalk.nil v
  isPath := TauCeti.ArrowWalk.isPath_nil v

theorem DirPath.singleton_def (D : DirectedMultigraph V E) (v : V) : DirPath.singleton D v =
    ⟨v, v, TauCeti.ArrowWalk.nil v, TauCeti.ArrowWalk.isPath_nil v⟩ := by rfl

@[simp] theorem DirPath.singleton_startPt (D : DirectedMultigraph V E) (v : V) :
    (DirPath.singleton D v).startPt = v := by rfl

@[simp] theorem DirPath.singleton_endPt (D : DirectedMultigraph V E) (v : V) :
    (DirPath.singleton D v).endPt = v := by rfl

@[simp] theorem DirPath.singleton_vertexList (D : DirectedMultigraph V E) (v : V) :
    (DirPath.singleton D v).vertexList = [v] := by
  rw [vertexList_def, singleton_def]; exact TauCeti.ArrowWalk.vertices_nil v

@[simp] theorem DirPath.singleton_vertices [DecidableEq V] (D : DirectedMultigraph V E) (v : V) :
    (DirPath.singleton D v).vertices = {v} := by simp [vertices_def]

@[simp] theorem DirPath.singleton_length (D : DirectedMultigraph V E) (v : V) :
    (DirPath.singleton D v).length = 0 := by rfl

theorem DirPath.length_eq_zero_iff_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) :
    p.length = 0 ↔ p.vertexList = [p.endPt] := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.succ.inj (by simpa [h] using p.length_vertexList.symm)⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (p.length_vertexList.trans (by rw [h]))
  have hlast := p.getLast?_vertexList
  rw [ha, List.getLast?_singleton, Option.some.injEq] at hlast; rw [ha, hlast]

private theorem DirPath.snoc_isPath {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (TauCeti.ArrowWalk.cons p.walk ⟨e, hs, ht⟩).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.nodup_append]
  exact ⟨p.nodup_vertexList, List.nodup_singleton v, fun _ hx _ hy h ↦
    hv ((h.trans (List.mem_singleton.mp hy)) ▸ hx)⟩

/-- Extend `p` by appending an arc `e` from `p.endPt` to a fresh vertex `v ∉ p.vertexList`. -/
def DirPath.snoc {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) : D.DirPath where
  startPt := p.startPt; endPt := v
  walk := TauCeti.ArrowWalk.cons p.walk ⟨e, hs, ht⟩
  isPath := DirPath.snoc_isPath p e hs ht hv

theorem DirPath.snoc_def {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (p.snoc e hs ht hv).startPt = p.startPt ∧ (p.snoc e hs ht hv).endPt = v ∧
      (p.snoc e hs ht hv).vertexList = p.vertexList ++ [v] :=
  ⟨rfl, rfl, by
    simp [vertexList_def, snoc, List.concat_eq_append]⟩

@[simp] theorem DirPath.snoc_startPt {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (p.snoc e hs ht hv).startPt = p.startPt := by rfl

@[simp] theorem DirPath.snoc_endPt {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (p.snoc e hs ht hv).endPt = v := by rfl

@[simp] theorem DirPath.snoc_vertexList {D : DirectedMultigraph V E} (p : D.DirPath) {v : V}
    (e : E) (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (p.snoc e hs ht hv).vertexList = p.vertexList ++ [v] := (p.snoc_def e hs ht hv).2.2

@[simp] theorem DirPath.snoc_vertices [DecidableEq V] {D : DirectedMultigraph V E}
    (p : D.DirPath) {v : V} (e : E) (hs : D.src e = p.endPt) (ht : D.tgt e = v)
    (hv : v ∉ p.vertexList) : (p.snoc e hs ht hv).vertices = insert v p.vertices := by
  ext x; simp [Finset.mem_insert, or_comm]

@[simp] theorem DirPath.snoc_length {D : DirectedMultigraph V E} (p : D.DirPath) {v : V} (e : E)
    (hs : D.src e = p.endPt) (ht : D.tgt e = v) (hv : v ∉ p.vertexList) :
    (p.snoc e hs ht hv).length = p.length + 1 := by rfl

/-- Remove the final arc and final vertex from a positive-length simple directed path. -/
def DirPath.dropLast {D : DirectedMultigraph V E} : ∀ (p : D.DirPath), 0 < p.length → D.DirPath
  | ⟨_, _, @Quiver.Path.nil _ .(_) _, _⟩, hp => False.elim (Nat.lt_irrefl 0 hp)
  | ⟨s, _, @Quiver.Path.cons _ .(_) _ _ _ q _, hw⟩, _ =>
    ⟨s, _, q, TauCeti.ArrowWalk.IsPath.of_cons hw⟩

theorem DirPath.dropLast_def {D : DirectedMultigraph V E} {s b t : V}
    (q : TauCeti.ArrowWalk D.Arrow s b) (a : D.Arrow b t)
    (hw : (TauCeti.ArrowWalk.cons q a).IsPath)
    (hp : 0 < (⟨s, t, TauCeti.ArrowWalk.cons q a, hw⟩ : D.DirPath).length) :
    (⟨s, t, TauCeti.ArrowWalk.cons q a, hw⟩ : D.DirPath).dropLast hp =
      ⟨s, b, q, TauCeti.ArrowWalk.IsPath.of_cons hw⟩ := by rfl

@[simp] theorem DirPath.dropLast_startPt {D : DirectedMultigraph V E} (p : D.DirPath)
    (hp : 0 < p.length) : (p.dropLast hp).startPt = p.startPt := by
  rcases p with ⟨_, _, w, _⟩; let : Quiver V := ⟨D.Arrow⟩
  cases w <;> first | exact absurd hp (Nat.lt_irrefl 0) | rfl

@[simp] theorem DirPath.dropLast_length {D : DirectedMultigraph V E} (p : D.DirPath)
    (hp : 0 < p.length) : (p.dropLast hp).length = p.length - 1 := by
  rcases p with ⟨_, _, w, _⟩; let : Quiver V := ⟨D.Arrow⟩
  cases w <;> first | exact absurd hp (Nat.lt_irrefl 0) | rfl

theorem DirPath.endPt_notMem_dropLast_vertexList {D : DirectedMultigraph V E} (p : D.DirPath)
    (hp : 0 < p.length) : p.endPt ∉ (p.dropLast hp).vertexList := by
  rcases p with ⟨_, _, w, hw⟩; let : Quiver V := ⟨D.Arrow⟩
  cases w with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons _ _ => exact TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons hw

@[simp] theorem DirPath.mem_dropLast_vertexList {D : DirectedMultigraph V E} {p : D.DirPath}
    {hp : 0 < p.length} {v : V} :
    v ∈ (p.dropLast hp).vertexList ↔ v ∈ p.vertexList ∧ v ≠ p.endPt := by
  rcases p with ⟨_, t, w, hw⟩; let : Quiver V := ⟨D.Arrow⟩
  cases w with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons q a =>
    have hnot := TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons hw
    change v ∈ TauCeti.ArrowWalk.vertices q ↔
      v ∈ TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q a) ∧ v ≠ t
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    exact ⟨fun hv ↦ ⟨.inl hv, fun h ↦ hnot (h ▸ hv)⟩, fun ⟨hv, hne⟩ ↦ hv.resolve_right hne⟩

theorem DirPath.exists_edge_dropLast_endPt {D : DirectedMultigraph V E} (p : D.DirPath)
    (hp : 0 < p.length) :
    ∃ e : E, D.src e = (p.dropLast hp).endPt ∧ D.tgt e = p.endPt := by
  rcases p with ⟨_, _, w, _⟩; let : Quiver V := ⟨D.Arrow⟩
  cases w with | nil => exact absurd hp (Nat.lt_irrefl 0) | cons _ a => exact ⟨a.1, a.2.1, a.2.2⟩

end DirPath

/-! ### 2. Independent Sets, Path Covers, End-Minimality, and Cross-Cuts -/

section Definitions

variable {V E : Type*}

/-- A vertex set `S : Set V` is independent in `D` if no arc of `D` joins two vertices of `S`. -/
def IsIndepSet (D : DirectedMultigraph V E) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → ∀ e : E, ¬ (D.src e = u ∧ D.tgt e = v)

theorem isIndepSet_def (D : DirectedMultigraph V E) (S : Set V) :
    D.IsIndepSet S =
      (∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → ∀ e : E, ¬ (D.src e = u ∧ D.tgt e = v)) := by rfl

theorem isIndepSet_iff {D : DirectedMultigraph V E} {S : Set V} :
    D.IsIndepSet S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → ∀ e : E, ¬ (D.src e = u ∧ D.tgt e = v) := Iff.rfl

@[simp] theorem isIndepSet_empty (D : DirectedMultigraph V E) : D.IsIndepSet ∅ :=
  fun _ hu ↦ False.elim hu

theorem IsIndepSet.mono {D : DirectedMultigraph V E} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsIndepSet S₂) : D.IsIndepSet S₁ := fun _ hu _ hv e ↦ h (hsub hu) (hsub hv) e

theorem isIndepSet_induce_iff {D : DirectedMultigraph V E} {X : Set V} {S : Set X} :
    (D.induce X).IsIndepSet S ↔ D.IsIndepSet (Subtype.val '' S) := by
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e ⟨hs, ht⟩
    exact h hu hv ⟨e, hs ▸ u.2, ht ▸ v.2⟩ ⟨Subtype.ext hs, Subtype.ext ht⟩
  · rintro h _ hu _ hv ⟨e, _, _⟩ ⟨hs, ht⟩
    exact h ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩ e ⟨congrArg Subtype.val hs, congrArg Subtype.val ht⟩

@[simp] theorem isIndepSet_ofDigraph_iff (D : Digraph V) (S : Set V) :
    (ofDigraph D).IsIndepSet S ↔ D.IsIndepSet S :=
  ⟨fun h u hu v hv hadj ↦ h hu hv ⟨(u, v), hadj⟩ ⟨rfl, rfl⟩,
   fun h _ hu _ hv ⟨⟨_, _⟩, hadj⟩ ⟨hs, ht⟩ ↦ by
     dsimp only [ofDigraph_src, ofDigraph_tgt] at hs ht; subst hs ht; exact h hu hv hadj⟩

/-- `P : Finset D.DirPath` is a path cover of `D` if every `v : V` belongs to a unique `p ∈ P`. -/
def IsPathCover (D : DirectedMultigraph V E) (P : Finset D.DirPath) : Prop :=
  ∀ v : V, ∃! p ∈ P, v ∈ p.vertexList

theorem isPathCover_def (D : DirectedMultigraph V E) (P : Finset D.DirPath) :
    D.IsPathCover P = (∀ v : V, ∃! p ∈ P, v ∈ p.vertexList) := by rfl

theorem isPathCover_iff {D : DirectedMultigraph V E} {P : Finset D.DirPath} :
    D.IsPathCover P ↔ (∀ v : V, ∃ p ∈ P, v ∈ p.vertexList) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ v : V, v ∈ p.vertexList → v ∉ q.vertexList :=
  ⟨fun hP ↦ ⟨fun v ↦ (hP v).exists, fun _ hp _ hq hpq _ hvp hvq ↦
      hpq ((hP _).unique ⟨hp, hvp⟩ ⟨hq, hvq⟩)⟩,
   fun ⟨hcov, hdisj⟩ v ↦ let ⟨p, hp, hvp⟩ := hcov v; ⟨p, ⟨hp, hvp⟩, fun q ⟨hq, hvq⟩ ↦
      by_contra fun hne ↦ hdisj q hq p hp hne v hvq hvp⟩⟩

theorem isPathCover_iff_disjoint [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} :
    D.IsPathCover P ↔ (∀ v : V, ∃ p ∈ P, v ∈ p.vertices) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.vertices q.vertices := by
  rw [isPathCover_iff]; simp only [DirPath.mem_vertices, Finset.disjoint_left]

theorem IsPathCover.disjoint_vertexList {D : DirectedMultigraph V E} {P : Finset D.DirPath}
    (hP : D.IsPathCover P) {p q : D.DirPath} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    {v : V} (hvp : v ∈ p.vertexList) : v ∉ q.vertexList :=
  (isPathCover_iff.mp hP).2 p hp q hq hpq v hvp

theorem IsPathCover.endPt_injOn {D : DirectedMultigraph V E} {P : Finset D.DirPath}
    (hP : D.IsPathCover P) : Set.InjOn DirPath.endPt (P : Set D.DirPath) := fun p hp q hq hend ↦
  by_contra fun hne ↦
    hP.disjoint_vertexList hp hq hne p.endPt_mem_vertexList (hend ▸ q.endPt_mem_vertexList)

theorem isPathCover_image_singleton [Fintype V] (D : DirectedMultigraph V E) :
    D.IsPathCover (by classical exact Finset.univ.image (DirPath.singleton D)) := by
  classical
  intro v; refine ⟨DirPath.singleton D v, ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
    by simp⟩, fun p ⟨hp, hv⟩ ↦ ?_⟩
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; simp_all

/-- The finite set of ending vertices of the paths in `P`. -/
def pathCoverEnds [DecidableEq V] {D : DirectedMultigraph V E} (P : Finset D.DirPath) : Finset V :=
  P.image DirPath.endPt

theorem pathCoverEnds_def [DecidableEq V] {D : DirectedMultigraph V E} (P : Finset D.DirPath) :
    pathCoverEnds P = P.image DirPath.endPt := by rfl

@[simp] theorem mem_pathCoverEnds [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} {v : V} : v ∈ pathCoverEnds P ↔ ∃ p ∈ P, p.endPt = v := by
  simp [pathCoverEnds_def]

theorem IsPathCover.card_pathCoverEnds [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} (hP : D.IsPathCover P) : (pathCoverEnds P).card = P.card :=
  Finset.card_image_of_injOn hP.endPt_injOn

/-- A path cover `P` is end-minimal if no path cover `Q` has `pathCoverEnds Q ⊂ pathCoverEnds P`. -/
def IsEndMinimalPathCover [DecidableEq V] (D : DirectedMultigraph V E)
    (P : Finset D.DirPath) : Prop :=
  D.IsPathCover P ∧ ∀ Q : Finset D.DirPath, D.IsPathCover Q → ¬ (pathCoverEnds Q ⊂ pathCoverEnds P)

theorem isEndMinimalPathCover_def [DecidableEq V] (D : DirectedMultigraph V E)
    (P : Finset D.DirPath) :
    D.IsEndMinimalPathCover P = (D.IsPathCover P ∧
      ∀ Q : Finset D.DirPath, D.IsPathCover Q → ¬ (pathCoverEnds Q ⊂ pathCoverEnds P)) := by rfl

theorem isEndMinimalPathCover_iff [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} :
    D.IsEndMinimalPathCover P ↔ D.IsPathCover P ∧
      ∀ Q : Finset D.DirPath, D.IsPathCover Q → ¬ (pathCoverEnds Q ⊂ pathCoverEnds P) := Iff.rfl

theorem IsPathCover.isEndMinimal_of_card_le [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} (hP : D.IsPathCover P)
    (hmin : ∀ Q : Finset D.DirPath, D.IsPathCover Q → P.card ≤ Q.card) :
    D.IsEndMinimalPathCover P := ⟨hP, fun Q hQ hsub ↦ by
  have hlt := Finset.card_lt_card hsub; rw [hQ.card_pathCoverEnds, hP.card_pathCoverEnds] at hlt
  exact Nat.not_le_of_lt hlt (hmin Q hQ)⟩

/-- A finite set `S : Finset V` is a cross-cut of `P` if `S` meets each `p ∈ P` in a unique
vertex and every vertex of `S` belongs to some path of `P`. -/
def IsCrossCut {D : DirectedMultigraph V E} (P : Finset D.DirPath) (S : Finset V) : Prop :=
  (∀ p ∈ P, ∃! v ∈ S, v ∈ p.vertexList) ∧ ∀ v ∈ S, ∃ p ∈ P, v ∈ p.vertexList

theorem isCrossCut_def {D : DirectedMultigraph V E} (P : Finset D.DirPath) (S : Finset V) :
    IsCrossCut P S =
      ((∀ p ∈ P, ∃! v ∈ S, v ∈ p.vertexList) ∧ ∀ v ∈ S, ∃ p ∈ P, v ∈ p.vertexList) := by rfl

theorem isCrossCut_iff {D : DirectedMultigraph V E} {P : Finset D.DirPath} {S : Finset V} :
    IsCrossCut P S ↔
      (∀ p ∈ P, ∃! v ∈ S, v ∈ p.vertexList) ∧ ∀ v ∈ S, ∃ p ∈ P, v ∈ p.vertexList := Iff.rfl

theorem IsPathCover.card_eq_of_isCrossCut {D : DirectedMultigraph V E} {P : Finset D.DirPath}
    (hP : D.IsPathCover P) {S : Finset V} (hS : IsCrossCut P S) : S.card = P.card := by
  classical
  refine Finset.card_bij (fun v hv ↦ Classical.choose (hS.2 v hv))
    (fun v hv ↦ (Classical.choose_spec (hS.2 v hv)).1) (fun u hu v hv heq ↦ ?_) (fun p hp ↦ ?_)
  · have hpu := Classical.choose_spec (hS.2 u hu); have hpv := Classical.choose_spec (hS.2 v hv)
    exact (hS.1 _ hpu.1).unique ⟨hu, hpu.2⟩ ⟨hv, heq ▸ hpv.2⟩
  · obtain ⟨v, ⟨hvS, hvp⟩, -⟩ := hS.1 p hp
    exact ⟨v, hvS, (hP v).unique (Classical.choose_spec (hS.2 v hvS)) ⟨hp, hvp⟩⟩

theorem IsPathCover.isCrossCut_pathCoverEnds [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} (hP : D.IsPathCover P) : IsCrossCut P (pathCoverEnds P) :=
  ⟨fun p hp ↦ ⟨p.endPt, ⟨mem_pathCoverEnds.mpr ⟨p, hp, rfl⟩, p.endPt_mem_vertexList⟩,
    fun _ ⟨hw, hwp⟩ ↦ let ⟨q, hq, hqe⟩ := mem_pathCoverEnds.mp hw
      hqe ▸ congrArg DirPath.endPt ((hP q.endPt).unique ⟨hq, q.endPt_mem_vertexList⟩
        ⟨hp, hqe ▸ hwp⟩)⟩,
   fun _ hv ↦ let ⟨p, hp, hpe⟩ := mem_pathCoverEnds.mp hv
      ⟨p, hp, hpe ▸ p.endPt_mem_vertexList⟩⟩

end Definitions

/-! ### 3. Gallai–Milgram Theorem on `DirectedMultigraph` -/

section GallaiMilgramMultigraph

universe u v
variable {V : Type u} {E : Type v}

private abbrev induceIncl (D : DirectedMultigraph V E) (S : Set V) :
    @Prefunctor S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩ :=
  @Prefunctor.mk S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩ Subtype.val
    (fun a ↦ ⟨a.1.1, congrArg Subtype.val a.2.1, congrArg Subtype.val a.2.2⟩)

private lemma vertices_mapPath_induce {D : DirectedMultigraph V E} {S : Set V}
    (q : (D.induce S).DirPath) :
    TauCeti.ArrowWalk.vertices (@Prefunctor.mapPath S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩
      (induceIncl D S) _ _ q.walk) = List.map Subtype.val q.vertexList :=
  @Prefunctor.vertices_mapPath S V ⟨(D.induce S).Arrow⟩ ⟨D.Arrow⟩ (induceIncl D S) _ _ q.walk

private def dirPathOfInduce {D : DirectedMultigraph V E} {S : Set V}
    (q : (D.induce S).DirPath) : D.DirPath where
  startPt := q.startPt.1; endPt := q.endPt.1
  walk := @Prefunctor.mapPath S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩ (induceIncl D S) _ _ q.walk
  isPath := by
    rw [TauCeti.ArrowWalk.isPath_def]
    change (TauCeti.ArrowWalk.vertices (@Prefunctor.mapPath S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩
      (induceIncl D S) _ _ q.walk)).Nodup
    rw [vertices_mapPath_induce]
    exact q.nodup_vertexList.map Subtype.val_injective

private lemma mem_dirPathOfInduce_vertexList {D : DirectedMultigraph V E} {S : Set V}
    {q : (D.induce S).DirPath} {x : V} :
    x ∈ (dirPathOfInduce q).vertexList ↔ ∃ y ∈ q.vertexList, y.1 = x := by
  rw [DirPath.vertexList_def]
  change x ∈ TauCeti.ArrowWalk.vertices (@Prefunctor.mapPath S ⟨(D.induce S).Arrow⟩ V ⟨D.Arrow⟩
    (induceIncl D S) _ _ q.walk) ↔ _
  rw [vertices_mapPath_induce, List.mem_map]

private def walkToInduce {D : DirectedMultigraph V E} {S : Set V} {s : V} (hs : s ∈ S) :
    ∀ {t : V} (w : TauCeti.ArrowWalk D.Arrow s t) (ht : t ∈ S),
      (∀ x ∈ @Quiver.Path.vertices V ⟨D.Arrow⟩ s t w, x ∈ S) →
      { w' : TauCeti.ArrowWalk (D.induce S).Arrow ⟨s, hs⟩ ⟨t, ht⟩ //
        (TauCeti.ArrowWalk.vertices w').map Subtype.val =
          @Quiver.Path.vertices V ⟨D.Arrow⟩ s t w }
  | _, @Quiver.Path.nil _ .(_) _, _, _ => ⟨TauCeti.ArrowWalk.nil (⟨s, hs⟩ : S), rfl⟩
  | _, @Quiver.Path.cons _ .(_) _ b c q a, hc, hall =>
    have hq : ∀ x ∈ @Quiver.Path.vertices V ⟨D.Arrow⟩ s b q, x ∈ S := fun x hx ↦ hall x <| by
      change x ∈ TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q a)
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hx
    have hb : b ∈ S := hq b (@Quiver.Path.end_mem_vertices V ⟨D.Arrow⟩ s b q)
    let ⟨w', hw'⟩ := walkToInduce hs q hb hq
    ⟨TauCeti.ArrowWalk.cons w'
      ⟨⟨a.1, a.2.1.symm ▸ hb, a.2.2.symm ▸ hc⟩, Subtype.ext a.2.1, Subtype.ext a.2.2⟩, by
      change (TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons w' _)).map Subtype.val =
        TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q a)
      rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
        List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton, hw']⟩

private def dirPathToInduce {D : DirectedMultigraph V E} {S : Set V} (p : D.DirPath)
    (hp : ∀ x ∈ p.vertexList, x ∈ S) :
    { q : (D.induce S).DirPath //
      q.endPt.1 = p.endPt ∧ ∀ y : S, y ∈ q.vertexList ↔ y.1 ∈ p.vertexList } :=
  let res := walkToInduce (hp p.startPt p.startPt_mem_vertexList) p.walk
    (hp p.endPt p.endPt_mem_vertexList) (fun x hx ↦ hp x (by rwa [DirPath.vertexList_def]))
  ⟨⟨⟨p.startPt, hp _ p.startPt_mem_vertexList⟩, ⟨p.endPt, hp _ p.endPt_mem_vertexList⟩,
    res.1, by
      rw [TauCeti.ArrowWalk.isPath_def]
      have hnd : (List.map Subtype.val (TauCeti.ArrowWalk.vertices res.1)).Nodup := by
        rw [res.2]; exact p.nodup_vertexList
      exact List.Nodup.of_map Subtype.val hnd⟩, rfl, fun y ↦ by
    have hmap : List.map Subtype.val (TauCeti.ArrowWalk.vertices res.1) = p.vertexList := res.2
    rw [DirPath.vertexList_def]
    exact ⟨fun hy ↦ hmap ▸ List.mem_map.mpr ⟨y, hy, rfl⟩, fun hy ↦ by
      rw [← hmap, List.mem_map] at hy; obtain ⟨z, hz, hzy⟩ := hy; exact Subtype.ext hzy ▸ hz⟩⟩

private lemma pathCover_snoc_of_length_zero [DecidableEq V]
    {D : DirectedMultigraph V E} {P : Finset D.DirPath} (hP : D.IsPathCover P)
    {p₁ p₂ : D.DirPath} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂)
    (hlen : p₁.length = 0) {e : E} (hs : D.src e = p₂.endPt) (ht : D.tgt e = p₁.endPt) :
    ∃ Q : Finset D.DirPath, D.IsPathCover Q ∧ pathCoverEnds Q ⊂ pathCoverEnds P := by
  classical
  have hv₁ := hP.disjoint_vertexList hp₁ hp₂ hne p₁.endPt_mem_vertexList
  let p₂' := p₂.snoc e hs ht hv₁; let Q := insert p₂' ((P.erase p₁).erase p₂)
  have hQ_mem : ∀ {r}, r ∈ Q → r = p₂' ∨ (r ∈ P ∧ r ≠ p₁ ∧ r ≠ p₂) := fun hr ↦
    (Finset.mem_insert.mp hr).imp id fun h ↦
      let ⟨h₂, h₁⟩ := Finset.mem_erase.mp h; ⟨(Finset.mem_erase.mp h₁).2,
        (Finset.mem_erase.mp h₁).1, h₂⟩
  have hdisj : ∀ {s}, s ∈ P → s ≠ p₁ → s ≠ p₂ → ∀ u, u ∈ p₂'.vertexList → u ∉ s.vertexList :=
    fun hsP hs₁ hs₂ u hu hus ↦ by
      have hu' : u ∈ (p₂.snoc e hs ht hv₁).vertexList := hu
      rw [DirPath.snoc_vertexList, List.mem_append, List.mem_singleton] at hu'
      exact hu'.elim (fun h ↦ hP.disjoint_vertexList hp₂ hsP hs₂.symm h hus)
        (fun h ↦ hP.disjoint_vertexList hp₁ hsP hs₁.symm (h ▸ p₁.endPt_mem_vertexList) hus)
  refine ⟨Q, isPathCover_iff.mpr ⟨fun u ↦ ?_, fun r hr s hs' hrs u hur hus ↦ ?_⟩,
    Finset.ssubset_of_subset_of_ssubset (fun w hw ↦ ?_)
      (Finset.erase_ssubset (mem_pathCoverEnds.mpr ⟨p₂, hp₂, rfl⟩))⟩
  · by_cases huv₁ : u = p₁.endPt
    · exact ⟨p₂', Finset.mem_insert_self _ _, by simp [p₂', huv₁]⟩
    · by_cases hup₂ : u ∈ p₂.vertexList
      · exact ⟨p₂', Finset.mem_insert_self _ _, by simp [p₂', hup₂]⟩
      · obtain ⟨r, ⟨hrP, hur⟩, _⟩ := hP u
        have hr₁ : r ≠ p₁ :=
          fun h ↦ huv₁ (by simpa [h, p₁.length_eq_zero_iff_vertexList.mp hlen] using hur)
        exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hup₂ (h ▸ hur), Finset.mem_erase.mpr ⟨hr₁, hrP⟩⟩), hur⟩
  · rcases hQ_mem hr with rfl | ⟨hrP, hr₁, hr₂⟩ <;> rcases hQ_mem hs' with rfl | ⟨hsP, hs₁, hs₂⟩
    · exact absurd rfl hrs
    · exact hdisj hsP hs₁ hs₂ u hur hus
    · exact hdisj hrP hr₁ hr₂ u hus hur
    · exact hP.disjoint_vertexList hrP hsP hrs hur hus
  · obtain ⟨r, hrQ, rfl⟩ := mem_pathCoverEnds.mp hw
    rcases hQ_mem hrQ with rfl | ⟨hrP, _, hr₂⟩
    · exact Finset.mem_erase.mpr
        ⟨fun heq ↦ hne (hP.endPt_injOn hp₁ hp₂ heq), mem_pathCoverEnds.mpr ⟨p₁, hp₁, rfl⟩⟩
    · exact Finset.mem_erase.mpr
        ⟨fun heq ↦ hr₂ (hP.endPt_injOn hrP hp₂ heq), mem_pathCoverEnds.mpr ⟨r, hrP, rfl⟩⟩

private lemma induce_cover_unique {D : DirectedMultigraph V E} {v₁ : V}
    {Q' : Finset (D.induce ({v₁}ᶜ : Set V)).DirPath}
    (hQ' : (D.induce ({v₁}ᶜ : Set V)).IsPathCover Q') :
    (∀ s ∈ Q', v₁ ∉ (dirPathOfInduce s).vertexList) ∧
      ∀ {u : V}, u ≠ v₁ → ∃ s₀ ∈ Q', u ∈ (dirPathOfInduce s₀).vertexList ∧
        ∀ s ∈ Q', u ∈ (dirPathOfInduce s).vertexList → s = s₀ := by
  refine ⟨fun s _ hm ↦ let ⟨y, _, hy⟩ := mem_dirPathOfInduce_vertexList.mp hm; y.2 hy,
    fun {u} hu ↦ ?_⟩
  obtain ⟨s₀, ⟨hs₀, hus₀⟩, huniq⟩ := hQ' ⟨u, hu⟩
  exact ⟨s₀, hs₀, mem_dirPathOfInduce_vertexList.mpr ⟨⟨u, hu⟩, hus₀, rfl⟩, fun s hs hm ↦ by
    obtain ⟨y, hy, hyu⟩ := mem_dirPathOfInduce_vertexList.mp hm
    exact huniq s ⟨hs, (Subtype.ext hyu : y = ⟨u, hu⟩) ▸ hy⟩⟩

private lemma isPathCover_insert_induce {D : DirectedMultigraph V E} {v₁ : V}
    [DecidableEq D.DirPath] {Q' S' : Finset (D.induce ({v₁}ᶜ : Set V)).DirPath}
    (hQ' : (D.induce ({v₁}ᶜ : Set V)).IsPathCover Q') (hsub : S' ⊆ Q') (q₀ : D.DirPath)
    (hv₁ : v₁ ∈ q₀.vertexList)
    (hdisj : ∀ {u : V}, u ≠ v₁ → u ∈ q₀.vertexList →
      ∀ s ∈ S', u ∉ (dirPathOfInduce s).vertexList)
    (hrem : ∀ {u : V}, u ≠ v₁ →
      (∃ s ∈ S', u ∈ (dirPathOfInduce s).vertexList) ∨ u ∈ q₀.vertexList) :
    D.IsPathCover (insert q₀ (S'.image dirPathOfInduce)) := by
  obtain ⟨hnotv₁, hcov'⟩ := induce_cover_unique hQ'
  have hcross : ∀ s ∈ S', ∀ u ∈ q₀.vertexList, u ∉ (dirPathOfInduce s).vertexList :=
    fun s hs u huq hus ↦ by
      classical
      exact if huv₁ : u = v₁ then hnotv₁ s (hsub hs) (huv₁ ▸ hus)
        else hdisj huv₁ huq s hs hus
  refine isPathCover_iff.mpr ⟨fun u ↦ ?_, fun r hr t ht hrt u hur hut ↦ ?_⟩
  · by_cases huv₁ : u = v₁
    · exact ⟨q₀, Finset.mem_insert_self _ _, huv₁ ▸ hv₁⟩
    · exact (hrem huv₁).elim (fun ⟨s, hs, hus⟩ ↦
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩), hus⟩)
        (fun huq ↦ ⟨q₀, Finset.mem_insert_self _ _, huq⟩)
  · rcases Finset.mem_insert.mp hr with rfl | hr' <;> rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact absurd rfl hrt
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht'; exact hcross s hs u hur hut
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr'; exact hcross s hs u hut hur
    · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hr'
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨_, _, _, huniq⟩ := hcov' (u := u) (fun h ↦ hnotv₁ s₁ (hsub hs₁) (h ▸ hur))
      exact hrt (congrArg dirPathOfInduce ((huniq s₁ (hsub hs₁) hur).trans
        (huniq s₂ (hsub hs₂) hut).symm))

private lemma pathCoverEnds_insert_induce [DecidableEq V] {D : DirectedMultigraph V E}
    [DecidableEq D.DirPath] {S : Set V} (q₀ : D.DirPath) (S' : Finset (D.induce S).DirPath) :
    pathCoverEnds (insert q₀ (S'.image dirPathOfInduce)) =
      insert q₀.endPt (S'.image fun s ↦ s.endPt.1) := by
  rw [pathCoverEnds_def, Finset.image_insert, Finset.image_image]; rfl

private lemma pathCover_extend_induce [DecidableEq V]
    {D : DirectedMultigraph V E} {v₁ : V} {Q' : Finset (D.induce ({v₁}ᶜ : Set V)).DirPath}
    (hQ' : (D.induce ({v₁}ᶜ : Set V)).IsPathCover Q')
    {q : (D.induce ({v₁}ᶜ : Set V)).DirPath} (hq : q ∈ Q')
    {e : E} (hs : D.src e = q.endPt.1) (ht : D.tgt e = v₁) :
    ∃ Q : Finset D.DirPath, D.IsPathCover Q ∧
      pathCoverEnds Q = insert v₁ (((pathCoverEnds Q').image Subtype.val).erase q.endPt.1) := by
  classical
  obtain ⟨hnotv₁, hcov'⟩ := induce_cover_unique hQ'
  let q' := (dirPathOfInduce q).snoc e hs ht (hnotv₁ q hq)
  have hq'_list := (dirPathOfInduce q).snoc_vertexList e hs ht (hnotv₁ q hq)
  refine ⟨insert q' ((Q'.erase q).image dirPathOfInduce),
    isPathCover_insert_induce hQ' (Finset.erase_subset _ _) q'
      (hq'_list ▸ List.mem_append_right _ List.mem_cons_self)
      (fun {u} huv₁ huq' s hsQ hus ↦ ?_) (fun {u} huv₁ ↦ ?_), ?_⟩
  · rw [hq'_list, List.mem_append, List.mem_singleton] at huq'
    obtain ⟨_, _, _, huniq⟩ := hcov' huv₁
    exact (Finset.mem_erase.mp hsQ).1
      ((huniq s (Finset.mem_erase.mp hsQ).2 hus).trans (huniq q hq (huq'.resolve_right huv₁)).symm)
  · obtain ⟨s₀, hs₀, hus₀, -⟩ := hcov' huv₁
    exact if hs₀q : s₀ = q then .inr (by rw [hq'_list, List.mem_append]; exact .inl (hs₀q ▸ hus₀))
      else .inl ⟨s₀, Finset.mem_erase.mpr ⟨hs₀q, hs₀⟩, hus₀⟩
  · rw [pathCoverEnds_insert_induce, pathCoverEnds_def, Finset.image_image]
    have hq'_end : q'.endPt = v₁ := (dirPathOfInduce q).snoc_endPt e hs ht (hnotv₁ q hq)
    rw [hq'_end]; congr 1; ext w
    simp only [Finset.mem_image, Finset.mem_erase, Function.comp_apply]
    exact ⟨fun ⟨s, ⟨hne, hsQ⟩, hw⟩ ↦ ⟨fun h ↦ hne (hQ'.endPt_injOn hsQ hq (Subtype.ext (hw ▸ h))),
        s, hsQ, hw⟩,
      fun ⟨hwq, s, hsQ, hw⟩ ↦ ⟨s, ⟨fun h ↦ hwq (hw ▸ congrArg (fun t ↦ t.endPt.1) h), hsQ⟩, hw⟩⟩

private lemma pathCover_add_singleton_induce [DecidableEq V]
    {D : DirectedMultigraph V E} {v₁ : V} {Q' : Finset (D.induce ({v₁}ᶜ : Set V)).DirPath}
    (hQ' : (D.induce ({v₁}ᶜ : Set V)).IsPathCover Q') :
    ∃ Q : Finset D.DirPath, D.IsPathCover Q ∧
      pathCoverEnds Q = insert v₁ ((pathCoverEnds Q').image Subtype.val) := by
  classical
  refine ⟨insert (DirPath.singleton D v₁) (Q'.image dirPathOfInduce),
    isPathCover_insert_induce hQ' Subset.rfl (DirPath.singleton D v₁) (by simp)
      (fun huq hu _ _ _ ↦ huq (by simpa using hu))
      (fun hu ↦ .inl (let ⟨s₀, hs₀, hus₀, _⟩ := (induce_cover_unique hQ').2 hu; ⟨s₀, hs₀, hus₀⟩)),
    by rw [pathCoverEnds_insert_induce, pathCoverEnds_def, Finset.image_image]; rfl⟩

private lemma endMinimal_dropLast_bridge [DecidableEq V] {D : DirectedMultigraph V E}
    {P : Finset D.DirPath} (hP : D.IsEndMinimalPathCover P)
    {p₁ p₂ : D.DirPath} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hv_ne : p₂.endPt ≠ p₁.endPt)
    {e : E} (hs : D.src e = p₂.endPt) (ht : D.tgt e = p₁.endPt) (hp₁_pos : 0 < p₁.length) :
    ∃ P' : Finset (D.induce ({p₁.endPt}ᶜ : Set V)).DirPath,
      (D.induce ({p₁.endPt}ᶜ : Set V)).IsEndMinimalPathCover P' ∧
      ∀ S' : Finset ↥({p₁.endPt}ᶜ : Set V),
        IsCrossCut P' S' → (D.induce ({p₁.endPt}ᶜ : Set V)).IsIndepSet (S' : Set _) →
        ∃ S : Finset V, IsCrossCut P S ∧ D.IsIndepSet (S : Set V) := by
  classical
  let p₁' := p₁.dropLast hp₁_pos; let v := p₁'.endPt
  obtain ⟨red, hred_s, hred_t⟩ := p₁.exists_edge_dropLast_endPt hp₁_pos
  let S₀ : Set V := {p₁.endPt}ᶜ; let D' := D.induce S₀
  let res₁ := dirPathToInduce (S := S₀) p₁' fun x hx (heq : x = p₁.endPt) ↦
    p₁.endPt_notMem_dropLast_vertexList hp₁_pos (heq ▸ hx)
  let q₁ : D'.DirPath := res₁.1
  have hS₀_other : ∀ {p}, p ∈ P → p ≠ p₁ → ∀ x ∈ p.vertexList, x ∈ S₀ := fun hpP hne x hx h ↦
    hP.1.disjoint_vertexList hp₁ hpP hne.symm p₁.endPt_mem_vertexList (h ▸ hx)
  let lift : D.DirPath → D'.DirPath := fun p ↦
    if h : ∀ x ∈ p.vertexList, x ∈ S₀ then (dirPathToInduce p h).1 else q₁
  let P' : Finset D'.DirPath := P.image lift
  have hlift_p₁ : lift p₁ = q₁ := by
    dsimp only [lift]; split_ifs with h
    exacts [False.elim (h p₁.endPt p₁.endPt_mem_vertexList rfl), rfl]
  have hlift_ne : ∀ {p} (hp : p ∈ P) (hne : p ≠ p₁),
      lift p = (dirPathToInduce p (hS₀_other hp hne)).1 := fun hp hne ↦ by
    dsimp only [lift]; split_ifs with h <;> first | rfl | exact False.elim (h (hS₀_other hp hne))
  have hlift_mem : ∀ {p} (_ : p ∈ P) {x : ↥S₀},
      x ∈ (lift p).vertexList ↔ x.1 ∈ p.vertexList := fun {p} hpP {x} ↦ by
    by_cases h : p = p₁
    · subst h; rw [hlift_p₁]
      exact (res₁.2.2 x).trans (DirPath.mem_dropLast_vertexList.trans ⟨And.left, fun h ↦ ⟨h, x.2⟩⟩)
    · rw [hlift_ne hpP h]; exact (dirPathToInduce _ _).2.2 x
  have hlift_end_ne : ∀ {p} (hp : p ∈ P), p ≠ p₁ → (lift p).endPt.1 = p.endPt := fun hp hne ↦ by
    rw [hlift_ne hp hne]; exact (dirPathToInduce _ _).2.1
  have hP'_cov : D'.IsPathCover P' := isPathCover_iff.mpr ⟨fun x ↦ by
      obtain ⟨p, ⟨hpP, hxp⟩, -⟩ := hP.1 x.1
      exact ⟨lift p, Finset.mem_image_of_mem lift hpP, (hlift_mem hpP).mpr hxp⟩,
    fun r hr s hs hrs x hxr hxs ↦ by
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp hs
      exact hP.1.disjoint_vertexList hpP hqP (fun h ↦ hrs (congrArg lift h))
        ((hlift_mem hpP).mp hxr) ((hlift_mem hqP).mp hxs)⟩
  have hv_not_ends : v ∉ (pathCoverEnds P).erase p₁.endPt := fun hv ↦ by
    obtain ⟨hv_ne', hv_mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨p, hpP, hp_end⟩ := mem_pathCoverEnds.mp hv_mem
    have hvp₁ : v ∈ p₁.vertexList := (DirPath.mem_dropLast_vertexList.mp p₁'.endPt_mem_vertexList).1
    exact hv_ne' (hp_end.symm.trans (congrArg DirPath.endPt <| by_contra fun hne ↦
      hP.1.disjoint_vertexList hpP hp₁ hne (hp_end ▸ p.endPt_mem_vertexList) hvp₁))
  have hendsP'_eq :
      (pathCoverEnds P').image Subtype.val = insert v ((pathCoverEnds P).erase p₁.endPt) := by
    rw [pathCoverEnds_def, Finset.image_image]; ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, mem_pathCoverEnds,
      Function.comp_apply]
    refine ⟨fun ⟨q, hqP', hw⟩ ↦ ?_, ?_⟩
    · subst hw; obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hqP'
      by_cases h : p = p₁
      · subst h; rw [hlift_p₁]; exact .inl res₁.2.1
      · exact .inr ⟨fun heq ↦ h (hP.1.endPt_injOn hpP hp₁ ((hlift_end_ne hpP h).symm.trans heq)),
          p, hpP, (hlift_end_ne hpP h).symm⟩
    · rintro (rfl | ⟨hw_ne, p, hpP, rfl⟩)
      · exact ⟨q₁, Finset.mem_image.mpr ⟨p₁, hp₁, hlift_p₁⟩, res₁.2.1⟩
      · exact ⟨lift p, Finset.mem_image_of_mem lift hpP,
          hlift_end_ne hpP (fun heq ↦ hw_ne (congrArg DirPath.endPt heq))⟩
  have hP'_endMin : D'.IsEndMinimalPathCover P' := by
    refine ⟨hP'_cov, fun Q' hQ' hsub ↦ ?_⟩
    let EndsQ'V := (pathCoverEnds Q').image Subtype.val
    have hsubV : EndsQ'V ⊆ insert v ((pathCoverEnds P).erase p₁.endPt) := by
      rw [← hendsP'_eq]; exact Finset.image_subset_image hsub.subset
    by_cases hv_mem : v ∈ EndsQ'V
    · obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hv_mem
      obtain ⟨q, hqQ', rfl⟩ := mem_pathCoverEnds.mp hy
      obtain ⟨Q, hQcov, hQends⟩ := pathCover_extend_induce hQ' hqQ' (hred_s.trans hyval.symm) hred_t
      have hQ_sub : pathCoverEnds Q ⊆ pathCoverEnds P := by
        rw [hQends]; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact mem_pathCoverEnds.mpr ⟨p₁, hp₁, rfl⟩
        · obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw'
          exact (Finset.mem_insert.mp (hsubV hw_mem)).elim
            (fun h ↦ False.elim (hw_ne (h.trans hyval.symm))) (fun h ↦ (Finset.mem_erase.mp h).2)
      have hQ_card : (pathCoverEnds Q).card < (pathCoverEnds P).card := by
        have hlt := Finset.card_lt_card hsub
        rw [← Finset.card_image_of_injective _ Subtype.val_injective,
          ← Finset.card_image_of_injective _ Subtype.val_injective, hendsP'_eq,
          Finset.card_insert_of_notMem hv_not_ends,
          Finset.card_erase_add_one (mem_pathCoverEnds.mpr ⟨p₁, hp₁, rfl⟩)] at hlt
        refine lt_of_le_of_lt ?_ hlt
        calc (pathCoverEnds Q).card
            ≤ (EndsQ'V.erase q.endPt.1).card + 1 := by
              rw [hQends]; exact Finset.card_insert_le _ _
          _ = EndsQ'V.card := Finset.card_erase_add_one (Finset.mem_image.mpr
              ⟨q.endPt, mem_pathCoverEnds.mpr ⟨q, hqQ', rfl⟩, rfl⟩)
      exact hP.2 Q hQcov (Finset.ssubset_iff_subset_ne.mpr
        ⟨hQ_sub, fun heq ↦ Nat.ne_of_lt hQ_card (congrArg Finset.card heq)⟩)
    · have hsub_er : EndsQ'V ⊆ (pathCoverEnds P).erase p₁.endPt := fun w hw ↦
        (Finset.mem_insert.mp (hsubV hw)).resolve_left (fun heq ↦ hv_mem (heq ▸ hw))
      have finish : ∀ {Q : Finset D.DirPath}, D.IsPathCover Q →
          pathCoverEnds Q ⊆ insert p₁.endPt (EndsQ'V.erase p₂.endPt) → False :=
        fun hQ hQsub ↦ hP.2 _ hQ (Finset.ssubset_of_subset_of_ssubset (fun w hw ↦
          (Finset.mem_insert.mp (hQsub hw)).elim
            (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hv_ne.symm, mem_pathCoverEnds.mpr ⟨p₁, hp₁, rfl⟩⟩)
            (fun h ↦ let ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp h
              Finset.mem_erase.mpr ⟨hw_ne, (Finset.mem_erase.mp (hsub_er hw_mem)).2⟩))
          (Finset.erase_ssubset (mem_pathCoverEnds.mpr ⟨p₂, hp₂, rfl⟩)))
      by_cases hv₂_mem : p₂.endPt ∈ EndsQ'V
      · obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hv₂_mem
        obtain ⟨q, hqQ', rfl⟩ := mem_pathCoverEnds.mp hy
        obtain ⟨Q, hQcov, hQends⟩ := pathCover_extend_induce hQ' hqQ' (hs.trans hyval.symm) ht
        exact finish hQcov (by rw [hQends, hyval])
      · obtain ⟨Q, hQcov, hQends⟩ := pathCover_add_singleton_induce hQ'
        exact finish hQcov fun w hw ↦ by
          rw [hQends, Finset.mem_insert] at hw
          rcases hw with rfl | hw'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ hv₂_mem (h ▸ hw'), hw'⟩)
  refine ⟨P', hP'_endMin, fun S' hS'cross hS'ind ↦ ⟨S'.image Subtype.val, ⟨fun p hpP ↦ ?_,
    fun w hwS ↦ ?_⟩, by rw [Finset.coe_image]; exact isIndepSet_induce_iff.mp hS'ind⟩⟩
  · obtain ⟨u', ⟨hu'S', hu'q⟩, huniq⟩ := hS'cross.1 (lift p) (Finset.mem_image_of_mem lift hpP)
    exact ⟨u'.1, ⟨Finset.mem_image_of_mem Subtype.val hu'S', (hlift_mem hpP).mp hu'q⟩,
      fun w ⟨hwS, hwp⟩ ↦ let ⟨w', hw'S', hw'⟩ := Finset.mem_image.mp hwS
        hw' ▸ congrArg Subtype.val (huniq w' ⟨hw'S', (hlift_mem hpP).mpr (hw' ▸ hwp)⟩)⟩
  · obtain ⟨w', hw'S', rfl⟩ := Finset.mem_image.mp hwS
    obtain ⟨q, hqP', hw'q⟩ := hS'cross.2 w' hw'S'
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hqP'
    exact ⟨p, hpP, (hlift_mem hpP).mp hw'q⟩

private lemma exists_indep_crossCut_of_isEndMinimal_aux :
    ∀ (n : ℕ) {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
      {D : DirectedMultigraph V E}, D.IsLoopless → {P : Finset D.DirPath} →
      Fintype.card V = n → D.IsEndMinimalPathCover P →
      ∃ S : Finset V, IsCrossCut P S ∧ D.IsIndepSet (S : Set V) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro V E _ _ D hD P hcard hP; classical
    by_cases hind : D.IsIndepSet (pathCoverEnds P : Set V)
    · exact ⟨pathCoverEnds P, hP.1.isCrossCut_pathCoverEnds, hind⟩
    · simp only [isIndepSet_iff, Finset.mem_coe, mem_pathCoverEnds, not_forall,
        Classical.not_not] at hind
      rcases hind with ⟨_, ⟨p₂, hp₂, rfl⟩, _, ⟨p₁, hp₁, rfl⟩, e, hs, ht⟩
      have hv_ne : p₂.endPt ≠ p₁.endPt := fun heq ↦ hD e (hs.trans (heq.trans ht.symm))
      by_cases hp₁_len : p₁.length = 0
      · obtain ⟨Q, hQcov, hQss⟩ := pathCover_snoc_of_length_zero hP.1 hp₁ hp₂
          (fun heq ↦ hv_ne (congrArg DirPath.endPt heq.symm)) hp₁_len hs ht
        exact False.elim (hP.2 Q hQcov hQss)
      · obtain ⟨P', hP'_endMin, hbridge⟩ := endMinimal_dropLast_bridge hP hp₁ hp₂ hv_ne hs ht
          (Nat.pos_of_ne_zero hp₁_len)
        obtain ⟨S', hS'cross, hS'ind⟩ := ih _ (hcard ▸ Fintype.card_subtype_lt
            (p := fun x ↦ x ≠ p₁.endPt) (not_not.mpr rfl))
          (fun a ha ↦ hD a.1 (congrArg Subtype.val ha)) rfl hP'_endMin
        exact hbridge S' hS'cross hS'ind

/-- **Gallai–Milgram theorem (end-minimal form)**: in a finite loopless directed multigraph `D`,
every end-minimal path cover `P` admits an independent cross-cut `S`. -/
theorem exists_indep_crossCut_of_isEndMinimal [Finite V] [DecidableEq V]
    {D : DirectedMultigraph V E} (hD : D.IsLoopless) {P : Finset D.DirPath}
    (hP : D.IsEndMinimalPathCover P) :
    ∃ S : Finset V, IsCrossCut P S ∧ D.IsIndepSet (S : Set V) :=
  let _ := Fintype.ofFinite V
  exists_indep_crossCut_of_isEndMinimal_aux (Fintype.card V) hD rfl hP

/-- **Gallai–Milgram theorem (minimum-cardinality form)**: in a finite loopless directed
multigraph `D`, every minimum-cardinality path cover `P` admits an independent cross-cut `S`. -/
theorem exists_indep_crossCut_of_minCard [Finite V]
    {D : DirectedMultigraph V E} (hD : D.IsLoopless) {P : Finset D.DirPath}
    (hP : D.IsPathCover P) (hmin : ∀ Q : Finset D.DirPath, D.IsPathCover Q → P.card ≤ Q.card) :
    ∃ S : Finset V, IsCrossCut P S ∧ D.IsIndepSet (S : Set V) := by
  classical
  exact exists_indep_crossCut_of_isEndMinimal hD (hP.isEndMinimal_of_card_le hmin)

/-- **Gallai–Milgram theorem** for finite loopless directed multigraphs. -/
theorem gallai_milgram [Finite V] {D : DirectedMultigraph V E} (hD : D.IsLoopless) :
    ∃ (P : Finset D.DirPath) (S : Finset V),
      D.IsPathCover P ∧ IsCrossCut P S ∧ D.IsIndepSet (S : Set V) := by
  have := Fintype.ofFinite V; classical
  have hs_ne : {k | ∃ P : Finset D.DirPath, D.IsPathCover P ∧ P.card = k}.Nonempty :=
    ⟨_, _, isPathCover_image_singleton D, rfl⟩
  obtain ⟨P, hP, hPcard⟩ := Nat.find_spec hs_ne
  obtain ⟨S, hcross, hind⟩ := exists_indep_crossCut_of_minCard hD hP
    (fun Q hQ ↦ hPcard ▸ Nat.find_min' hs_ne ⟨Q, hQ, rfl⟩)
  exact ⟨P, S, hP, hcross, hind⟩

end GallaiMilgramMultigraph

end DirectedMultigraph

/-! ### 4. Gallai–Milgram Theorem on Simple `Digraph`s and Concrete Witnesses -/

namespace Digraph

section GallaiMilgramDigraph

variable {V : Type*}

/-- `P : Finset (List V)` is a path cover of `D` if each list is a nonempty duplicate-free
directed path along `D.Adj` and every `v : V` belongs to a unique list in `P`. -/
def IsPathCover (D : Digraph V) (P : Finset (List V)) : Prop :=
  (∀ L ∈ P, L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj) ∧ ∀ v : V, ∃! L ∈ P, v ∈ L

theorem isPathCover_def (D : Digraph V) (P : Finset (List V)) :
    D.IsPathCover P =
      ((∀ L ∈ P, L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj) ∧ ∀ v : V, ∃! L ∈ P, v ∈ L) := by rfl

theorem isPathCover_iff {D : Digraph V} {P : Finset (List V)} :
    D.IsPathCover P ↔
      (∀ L ∈ P, L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj) ∧ ∀ v : V, ∃! L ∈ P, v ∈ L := Iff.rfl

/-- `S : Finset V` is a cross-cut of `P` if `S` meets each list in `P` in a unique vertex and
every vertex of `S` belongs to some list in `P`. -/
def IsCrossCut (P : Finset (List V)) (S : Finset V) : Prop :=
  (∀ L ∈ P, ∃! v ∈ S, v ∈ L) ∧ ∀ v ∈ S, ∃ L ∈ P, v ∈ L

theorem isCrossCut_def (P : Finset (List V)) (S : Finset V) :
    IsCrossCut P S = ((∀ L ∈ P, ∃! v ∈ S, v ∈ L) ∧ ∀ v ∈ S, ∃ L ∈ P, v ∈ L) := by rfl

theorem isCrossCut_iff {P : Finset (List V)} {S : Finset V} :
    IsCrossCut P S ↔ (∀ L ∈ P, ∃! v ∈ S, v ∈ L) ∧ ∀ v ∈ S, ∃ L ∈ P, v ∈ L := Iff.rfl

private lemma isChain_adj_of_dirPath {D : Digraph V} (p : D.toDirectedMultigraph.DirPath) :
    p.vertexList.IsChain D.Adj :=
  p.isChain_vertexList.imp fun {u v} ⟨a⟩ ↦ ((DirectedMultigraph.ofDigraphArrowEquiv D u v) a).down

/-- **Gallai–Milgram theorem** for finite loopless simple digraphs. -/
theorem gallai_milgram [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ (P : Finset (List V)) (S : Finset V),
      D.IsPathCover P ∧ IsCrossCut P S ∧ D.IsIndepSet (S : Set V) := by
  classical
  obtain ⟨P₀, S, hP₀, hcross₀, hind₀⟩ :=
    DirectedMultigraph.gallai_milgram ((DirectedMultigraph.isLoopless_ofDigraph_iff D).mpr hD)
  refine ⟨P₀.image DirectedMultigraph.DirPath.vertexList, S, ⟨fun L hL ↦ ?_, fun v ↦ ?_⟩,
    ⟨fun L hL ↦ ?_, fun v hv ↦ ?_⟩,
    (DirectedMultigraph.isIndepSet_ofDigraph_iff D (S : Set V)).mp hind₀⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨p.vertexList_ne_nil, p.nodup_vertexList, isChain_adj_of_dirPath p⟩
  · obtain ⟨p, ⟨hp, hvp⟩, huniq⟩ := hP₀ v
    exact ⟨p.vertexList, ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hvp⟩, fun L ⟨hLP, hvL⟩ ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hLP
      exact congrArg DirectedMultigraph.DirPath.vertexList (huniq q ⟨hq, hvL⟩)⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL; exact hcross₀.1 p hp
  · obtain ⟨p, hp, hvp⟩ := hcross₀.2 v hv
    exact ⟨p.vertexList, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hvp⟩

/-- **Gallai–Milgram theorem** for finite digraphs with `Std.Irrefl D.Adj`. -/
theorem gallai_milgram_of_irrefl [Finite V] (D : Digraph V) (hD : Std.Irrefl D.Adj) :
    ∃ (P : Finset (List V)) (S : Finset V),
      D.IsPathCover P ∧ IsCrossCut P S ∧ D.IsIndepSet (S : Set V) :=
  gallai_milgram fun v ↦ hD.irrefl v

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Positive non-vacuity witness on `Fin 5`: a loopless acyclic `5`-vertex digraph with an explicit
`2`-path cover `{[0, 4, 3], [2, 1]}` and a `2`-element independent cross-cut `{4, 1}`. -/
theorem witness_gallai_milgram_five_vertex :
    let D : Digraph (Fin 5) :=
      { Adj := fun u v ↦
          (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨
          (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) }
    let P : Finset (List (Fin 5)) := {[0, 4, 3], [2, 1]}
    let S : Finset (Fin 5) := {4, 1}
    D.IsLoopless ∧ D.IsPathCover P ∧ IsCrossCut P S ∧ D.IsIndepSet (S : Set (Fin 5)) := by
  intro D P S
  have hcov : D.IsPathCover P := ⟨fun L hL ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl <;> exact ⟨by decide, by decide, by simp [D, List.isChain_cons_cons]⟩,
    fun v ↦ by
      have huniq : ∀ {L₀}, L₀ ∈ P → v ∈ L₀ → ∀ L, L ∈ P ∧ v ∈ L → L = L₀ := by
        intro L₀ hL₀ hv₀ L ⟨hL, hv⟩
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hL₀ hL
        rcases hL₀ with rfl | rfl <;> rcases hL with rfl | rfl <;>
          first | rfl | exact absurd (And.intro hv₀ hv) (by revert v; decide)
      fin_cases v <;> first
        | exact ⟨[0, 4, 3], ⟨by simp [P], by decide⟩, huniq (by simp [P]) (by decide)⟩
        | exact ⟨[2, 1], ⟨by simp [P], by decide⟩, huniq (by simp [P]) (by decide)⟩⟩
  refine ⟨by rw [isLoopless_iff]; intro v; fin_cases v <;> decide, hcov,
    ⟨fun L hL ↦ ?_, fun v hv ↦ ?_⟩,
    fun u hu v hv _ ↦ by fin_cases u <;> fin_cases v <;> simp_all [S, D]⟩
  · rcases Finset.mem_insert.mp hL with rfl | hL'
    · exact ⟨4, ⟨by simp [S], by decide⟩, fun v ⟨hv, h⟩ ↦ by fin_cases v <;> simp_all [S]⟩
    · rw [Finset.mem_singleton.mp hL']
      exact ⟨1, ⟨by simp [S], by decide⟩, fun v ⟨hv, h⟩ ↦ by fin_cases v <;> simp_all [S]⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨[0, 4, 3], by simp [P], by decide⟩
    · rw [Finset.mem_singleton.mp hv']; exact ⟨[2, 1], by simp [P], by decide⟩

/-- Sharpness witness showing looplessness cannot be omitted: `(⊤ : Digraph (Fin 1))` has a
self-loop and admits no path cover with an independent cross-cut. -/
theorem witness_self_loop_no_indep_crossCut :
    ¬ (⊤ : Digraph (Fin 1)).IsLoopless ∧
      ¬ ∃ (P : Finset (List (Fin 1))) (S : Finset (Fin 1)),
        (⊤ : Digraph (Fin 1)).IsPathCover P ∧ IsCrossCut P S ∧
          (⊤ : Digraph (Fin 1)).IsIndepSet (S : Set (Fin 1)) := by
  refine ⟨fun h ↦ h 0 trivial, fun ⟨P, S, hP, hcross, hind⟩ ↦ ?_⟩
  obtain ⟨L, ⟨hLP, -⟩, -⟩ := hP.2 0; obtain ⟨v, ⟨hvS, -⟩, -⟩ := hcross.1 L hLP
  exact hind hvS hvS trivial

end GallaiMilgramDigraph

end Digraph
