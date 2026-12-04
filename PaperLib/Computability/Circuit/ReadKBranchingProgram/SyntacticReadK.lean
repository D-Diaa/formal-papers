/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Circuit.BranchingProgram
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.Nondeterministic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Syntactic Read-`k` Branching Programs

Foundational syntax, path semantics, and translation theorems for syntactic read-`k` deterministic
and nondeterministic branching programs over arbitrary input coordinate types `ι` and alphabets
`α`, proved unconditionally under standard Lean axioms.

A branching program is *syntactically read-`k`* if every graph-theoretic path from its start
vertex (or source) to a terminal vertex (a sink or target) queries each input coordinate at most
`k` times, regardless of whether the path is consistent with any input assignment. This module
develops syntactic path theory on `Cslib.BranchingPrograms.NBP` and
`Cslib.BranchingPrograms.BranchingProgram`, connects syntactic paths to semantic acceptance and
evaluation, proves preservation of the syntactic read-`k` property under negation and under
`BranchingProgram.toNBP`, embeds layered `PaperLib.Computability.ROBP` programs as syntactic
read-`1` branching programs, and separates syntactic read-`1` from syntactic read-`2`.

## Main definitions

- `nbpTarget`, `nbpSource`, `nbpWiresAt`, `nbpWireCount`:
  target, source, local outgoing wires, and total wire count of a `Cslib.BranchingPrograms.NBP`.
- `NBPPath`, `NBPPath.append`, `NBPPath.length`, `NBPPath.queryCount`, `NBPPath.IsOn`,
  `NBPIsSyntacticReadK`:
  syntactic paths, query multiplicities, input activation, and syntactic read-`k` for NBPs.
- `bpNodesStepAt`, `bpStepAt`, `bpIsSink`, `BPPath`, `bpSinkOf`, `bpExecPath`,
  `BPIsSyntacticReadK`, `bpNot`:
  local node actions, syntactic paths, execution paths, complementation, and syntactic read-`k`
  for deterministic branching programs.
- `robpGraph`, `robpToBranchingProgram`:
  compilation of a layered `PaperLib.Computability.ROBP` into a ranked acyclic
  `BranchingProgram.Graph` and topologically ordered deterministic `BranchingProgram`.

## Main results

- `nbp_size_le_nbpWireCount`, `nbpWireCount_eq_sum_length`:
  contact size is bounded above by total wire count.
- `nbpPaths_pos_iff_exists_isOn`, `nbpAccepts_iff_exists_isOn`:
  exact equivalence between positive active path counts / NBP acceptance and existence of a
  switched-on syntactic `NBPPath`.
- `bpEval_eq_iff_exists_isOn`:
  exact equivalence between deterministic branching program evaluation and existence of a
  switched-on syntactic `BPPath` to a matching sink.
- `BPIsSyntacticReadK.bpNot`, `BPIsSyntacticReadK.toNBP`:
  output complementation and `BranchingProgram.toNBP` preserve syntactic read-`k`.
- `eval_robpToBranchingProgram`, `size_robpToBranchingProgram`,
  `isSyntacticReadOne_robpToBranchingProgram`, `isSyntacticReadOne_robp_toNBP`,
  `accepts_robp_toNBP_iff`:
  soundness, `(n + 1) * P.width` size bound, and syntactic read-`1` embedding of `ROBP`s.
- `exists_bp_syntacticReadTwo_not_readOne`, `exists_nbp_syntacticReadTwo_not_readOne`:
  strict separation between syntactic read-`1` and syntactic read-`2` programs.

## References

- A. Borodin, A. A. Razborov, and R. Smolensky, *On lower bounds for read-`k`-times branching
  programs*, Computational Complexity 3 (1993), 1–18, doi:10.1007/BF01200404, Zbl 0782.68055.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  Sections 1.3 and 15.1–15.2, ISBN 978-3-642-24507-7, doi:10.1007/978-3-642-24508-4,
  Zbl 1235.94005.
-/

public section

namespace PaperLib.Computability.Circuit.ReadKBranchingProgram

open Cslib.BranchingPrograms

universe u v w

/-! ### Nondeterministic Branching Programs: Vertices, Wires, and Syntactic Paths -/

section NBPBasics

variable {ι : Type u} {α : Type v}

/-- Every nondeterministic branching program has at least one vertex (the target). -/
theorem nbpVertexPos {V : ℕ} (P : NBP ι α V) : 0 < V := by
  cases P <;> exact Nat.succ_pos _

/-- The target vertex (index `0`) of a nondeterministic branching program. -/
@[expose] def nbpTarget {V : ℕ} (P : NBP ι α V) : Fin V :=
  ⟨0, nbpVertexPos P⟩

/-- The source vertex (last index `V - 1`) of a nondeterministic branching program. -/
@[expose] def nbpSource {V : ℕ} (P : NBP ι α V) : Fin V :=
  ⟨V - 1, Nat.sub_lt (nbpVertexPos P) Nat.one_pos⟩

/-- The target vertex always has underlying index `0`. -/
@[simp, grind =]
theorem nbpTarget_val {V : ℕ} (P : NBP ι α V) : (nbpTarget P).val = 0 := rfl

/-- The source vertex always has underlying index `V - 1`. -/
@[simp, grind =]
theorem nbpSource_val {V : ℕ} (P : NBP ι α V) : (nbpSource P).val = V - 1 := rfl

/-- The target vertex of the one-vertex target program is `0`. -/
@[simp, grind =]
theorem nbpTarget_target : nbpTarget (NBP.target : NBP ι α 1) = 0 := rfl

/-- The source vertex of the one-vertex target program is `0`. -/
@[simp, grind =]
theorem nbpSource_target : nbpSource (NBP.target : NBP ι α 1) = 0 := rfl

/-- Adjoining a node preserves the target vertex under `Fin.castSucc`. -/
@[simp, grind =]
theorem nbpTarget_node {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n)) :
    nbpTarget (P.node wires) = (nbpTarget P).castSucc :=
  Fin.ext rfl

/-- Adjoining a node makes `Fin.last n` the new source vertex. -/
@[simp, grind =]
theorem nbpSource_node {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n)) :
    nbpSource (P.node wires) = Fin.last n :=
  Fin.ext (by simp [nbpSource])

/-- The source-to-target active path count `P.pathCount x` equals `P.paths x (nbpSource P)`. -/
theorem nbp_pathCount_eq_paths_source [DecidableEq α] {V : ℕ} (P : NBP ι α V) (x : ι → α) :
    P.pathCount x = P.paths x (nbpSource P) := by
  cases P with
  | target => rfl
  | node P' wires =>
    rw [nbpSource_node, NBP.paths_node_last]
    rfl

/-- Outgoing wires at vertex `u : Fin V` of an NBP `P`, each pointing to a strictly earlier
vertex in `Fin u.val`. -/
@[expose] def nbpWiresAt : {V : ℕ} → NBP ι α V → (u : Fin V) → List (NBP.Wire ι α u.val)
  | _, .target, _ => []
  | _, .node P wires, u =>
    Fin.lastCases (motive := fun i : Fin (_ + 1) ↦ List (NBP.Wire ι α i.val))
      wires (nbpWiresAt P) u

/-- The one-vertex target program has no outgoing wires at its sole vertex. -/
@[simp, grind =]
theorem nbpWiresAt_target (u : Fin 1) :
    nbpWiresAt (NBP.target : NBP ι α 1) u = [] := rfl

/-- Earlier vertices keep the same outgoing wires when a new node is adjoined. -/
@[simp, grind =]
theorem nbpWiresAt_node_castSucc {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n))
    (u : Fin n) : nbpWiresAt (P.node wires) u.castSucc = nbpWiresAt P u := by
  simp [nbpWiresAt]

/-- The newly adjoined last node has outgoing wires `wires`. -/
@[simp, grind =]
theorem nbpWiresAt_node_last {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n)) :
    nbpWiresAt (P.node wires) (Fin.last n) = wires := by
  simp [nbpWiresAt]

/-- The target vertex of any NBP has no outgoing wires. -/
@[simp, grind =]
theorem nbpWiresAt_target_eq_nil {V : ℕ} (P : NBP ι α V) :
    nbpWiresAt P (nbpTarget P) = [] := by
  induction P with
  | target => rfl
  | node P' wires ih =>
    rw [nbpTarget_node, nbpWiresAt_node_castSucc]
    exact ih

/-- Total number of wires (contacts and rectifiers combined) in an NBP. -/
@[expose] def nbpWireCount : {V : ℕ} → NBP ι α V → ℕ
  | _, .target => 0
  | _, .node P wires => nbpWireCount P + wires.length

/-- The one-vertex target program has wire count `0`. -/
@[simp, grind =]
theorem nbpWireCount_target : nbpWireCount (NBP.target : NBP ι α 1) = 0 := rfl

/-- Adjoining a node adds the length of its wire list to the total wire count. -/
@[simp, grind =]
theorem nbpWireCount_node {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n)) :
    nbpWireCount (P.node wires) = nbpWireCount P + wires.length := rfl

/-- The contact size `P.size` of an NBP never exceeds its total wire count `nbpWireCount P`. -/
theorem nbp_size_le_nbpWireCount {V : ℕ} (P : NBP ι α V) : P.size ≤ nbpWireCount P := by
  induction P with
  | target => exact Nat.le_refl 0
  | node P' wires ih => exact Nat.add_le_add ih List.countP_le_length

/-- The total wire count equals the sum of outgoing wire counts across all vertices. -/
theorem nbpWireCount_eq_sum_length {V : ℕ} (P : NBP ι α V) :
    nbpWireCount P = ∑ u : Fin V, (nbpWiresAt P u).length := by
  induction P with
  | target => simp
  | node P' wires ih =>
    rw [nbpWireCount_node, ih, Fin.sum_univ_castSucc]
    simp

/-- A syntactic directed path from vertex `u` to vertex `v` in an NBP `P`, given by a sequence of
outgoing wires `w ∈ nbpWiresAt P ·`. -/
inductive NBPPath {V : ℕ} (P : NBP ι α V) : Fin V → Fin V → Type (max u v) where
  /-- Empty path at vertex `u`. -/
  | nil (u : Fin V) : NBPPath P u u
  /-- Step along a wire `w ∈ nbpWiresAt P u` followed by a path from `w.head` to `v`. -/
  | cons {u v : Fin V} (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u)
      (rest : NBPPath P ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ v) :
      NBPPath P u v

namespace NBPPath

variable {V : ℕ} {P : NBP ι α V}

/-- Concatenation of two syntactic NBP paths. -/
@[expose] def append {u v z : Fin V} : NBPPath P u v → NBPPath P v z → NBPPath P u z
  | .nil _, q => q
  | .cons w hw rest, q => .cons w hw (rest.append q)

/-- Concatenating an empty path on the left is the identity. -/
@[simp, grind =]
theorem nil_append {u v : Fin V} (q : NBPPath P u v) : (NBPPath.nil u).append q = q := rfl

/-- Concatenation distributes over `NBPPath.cons`. -/
@[simp, grind =]
theorem cons_append {u v z : Fin V} (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u)
    (rest : NBPPath P ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ v) (q : NBPPath P v z) :
    (NBPPath.cons w hw rest).append q = NBPPath.cons w hw (rest.append q) := rfl

/-- Concatenating an empty path on the right is the identity. -/
@[simp, grind =]
theorem append_nil {u v : Fin V} (p : NBPPath P u v) : p.append (NBPPath.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [ih]

/-- Associativity of syntactic NBP path concatenation. -/
theorem append_assoc {u v z t : Fin V} (p : NBPPath P u v) (q : NBPPath P v z)
    (r : NBPPath P z t) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [ih]

/-- Number of wires (edges) traversed by a syntactic NBP path. -/
@[expose] def length {u v : Fin V} : NBPPath P u v → ℕ
  | .nil _ => 0
  | .cons _ _ rest => rest.length + 1

/-- The empty NBP path has length `0`. -/
@[simp, grind =]
theorem length_nil (u : Fin V) : (NBPPath.nil (P := P) u).length = 0 := rfl

/-- Prepending a wire increments NBP path length by `1`. -/
@[simp, grind =]
theorem length_cons {u v : Fin V} (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u)
    (rest : NBPPath P ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ v) :
    (NBPPath.cons w hw rest).length = rest.length + 1 := rfl

/-- Length of a concatenated NBP path is the sum of the lengths. -/
@[simp, grind =]
theorem length_append {u v z : Fin V} (p : NBPPath P u v) (q : NBPPath P v z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp
  | cons _ _ _ ih => simp only [cons_append, length_cons, ih]; omega

/-- Number of contact wires along a syntactic NBP path that query coordinate `i : ι`. -/
@[expose] def queryCount [DecidableEq ι] {u v : Fin V} : NBPPath P u v → ι → ℕ
  | .nil _, _ => 0
  | .cons w _ rest, i => (if w.label.map Prod.fst = some i then 1 else 0) + rest.queryCount i

/-- An empty NBP path makes zero queries to every coordinate. -/
@[simp, grind =]
theorem queryCount_nil [DecidableEq ι] (u : Fin V) (i : ι) :
    (NBPPath.nil (P := P) u).queryCount i = 0 := rfl

/-- Query count along a `cons` step adds `1` iff the wire is a contact on coordinate `i`. -/
@[simp, grind =]
theorem queryCount_cons [DecidableEq ι] {u v : Fin V} (w : NBP.Wire ι α u.val)
    (hw : w ∈ nbpWiresAt P u) (rest : NBPPath P ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ v)
    (i : ι) :
    (NBPPath.cons w hw rest).queryCount i =
      (if w.label.map Prod.fst = some i then 1 else 0) + rest.queryCount i := rfl

/-- Query count is additive under NBP path concatenation. -/
@[simp, grind =]
theorem queryCount_append [DecidableEq ι] {u v z : Fin V} (p : NBPPath P u v) (q : NBPPath P v z)
    (i : ι) : (p.append q).queryCount i = p.queryCount i + q.queryCount i := by
  induction p with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih, Nat.add_assoc]

/-- Predicate expressing that input `x : ι → α` switches on every wire of a syntactic NBP path. -/
@[expose] def IsOn [DecidableEq α] {u v : Fin V} : NBPPath P u v → (ι → α) → Prop
  | .nil _, _ => True
  | .cons w _ rest, x => w.on x = true ∧ rest.IsOn x

/-- An empty NBP path is switched on by every input. -/
@[simp, grind =]
theorem isOn_nil [DecidableEq α] (u : Fin V) (x : ι → α) :
    (NBPPath.nil (P := P) u).IsOn x ↔ True := Iff.rfl

/-- A `cons` path is switched on iff its first wire and its tail are switched on. -/
@[simp, grind =]
theorem isOn_cons [DecidableEq α] {u v : Fin V} (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u)
    (rest : NBPPath P ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ v) (x : ι → α) :
    (NBPPath.cons w hw rest).IsOn x ↔ w.on x = true ∧ rest.IsOn x := Iff.rfl

/-- A concatenated NBP path is switched on iff both parts are switched on. -/
@[simp, grind =]
theorem isOn_append [DecidableEq α] {u v z : Fin V} (p : NBPPath P u v) (q : NBPPath P v z)
    (x : ι → α) : (p.append q).IsOn x ↔ p.IsOn x ∧ q.IsOn x := by
  induction p with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih, and_assoc]

end NBPPath

private def nbpPathCast {V : ℕ} {P : NBP ι α V} {u₁ u₂ v₁ v₂ : Fin V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : NBPPath P u₁ v₁) : NBPPath P u₂ v₂ :=
  hu ▸ hv ▸ p

private theorem nbpPathCast_isOn [DecidableEq α] {V : ℕ} {P : NBP ι α V} {u₁ u₂ v₁ v₂ : Fin V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : NBPPath P u₁ v₁) (x : ι → α) :
    (nbpPathCast hu hv p).IsOn x ↔ p.IsOn x := by
  subst hu; subst hv; rfl

private theorem nbpPathCast_queryCount [DecidableEq ι] {V : ℕ} {P : NBP ι α V}
    {u₁ u₂ v₁ v₂ : Fin V} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : NBPPath P u₁ v₁) (i : ι) :
    (nbpPathCast hu hv p).queryCount i = p.queryCount i := by
  subst hu; subst hv; rfl

private def nbpPathLiftNode {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n))
    {u v : Fin n} : NBPPath P u v → NBPPath (P.node wires) u.castSucc v.castSucc
  | .nil u => .nil u.castSucc
  | .cons w hw rest =>
    .cons w (by simpa [nbpWiresAt_node_castSucc] using hw) (nbpPathLiftNode P wires rest)

private theorem nbpPathLiftNode_isOn [DecidableEq α] {n : ℕ} (P : NBP ι α n)
    (wires : List (NBP.Wire ι α n)) {u v : Fin n} (p : NBPPath P u v) (x : ι → α) :
    (nbpPathLiftNode P wires p).IsOn x ↔ p.IsOn x := by
  induction p with
  | nil _ => simp [nbpPathLiftNode]
  | cons _ _ _ ih => simp [nbpPathLiftNode, ih]

private def nbpPathUnliftNode {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n)) :
    ∀ {u v : Fin (n + 1)} (_ : NBPPath (P.node wires) u v) (hu : u.val < n) (hv : v.val < n),
      NBPPath P ⟨u.val, hu⟩ ⟨v.val, hv⟩
  | _, _, .nil _, hu, _ => .nil ⟨_, hu⟩
  | ⟨k, _⟩, _, .cons w hw rest, hu, hv =>
    have hw' : w ∈ nbpWiresAt P ⟨k, hu⟩ := nbpWiresAt_node_castSucc P wires ⟨k, hu⟩ ▸ hw
    .cons w hw' (nbpPathUnliftNode P wires rest (Nat.lt_trans w.head.isLt hu) hv)

private theorem nbpPathUnliftNode_isOn [DecidableEq α] {n : ℕ} (P : NBP ι α n)
    (wires : List (NBP.Wire ι α n)) {u v : Fin (n + 1)} (p : NBPPath (P.node wires) u v)
    (hu : u.val < n) (hv : v.val < n) (x : ι → α) :
    (nbpPathUnliftNode P wires p hu hv).IsOn x ↔ p.IsOn x := by
  induction p with
  | nil _ => simp [nbpPathUnliftNode]
  | @cons u _ w _ _ ih =>
    cases u with
    | mk _ _ => simp [nbpPathUnliftNode, ih (Nat.lt_trans w.head.isLt hu) hv]

private theorem nbpPathUnliftNode_queryCount [DecidableEq ι] {n : ℕ} (P : NBP ι α n)
    (wires : List (NBP.Wire ι α n)) {u v : Fin (n + 1)} (p : NBPPath (P.node wires) u v)
    (hu : u.val < n) (hv : v.val < n) (i : ι) :
    (nbpPathUnliftNode P wires p hu hv).queryCount i = p.queryCount i := by
  induction p with
  | nil _ => rfl
  | @cons u _ w _ _ ih =>
    cases u with
    | mk _ _ => simp [nbpPathUnliftNode, ih (Nat.lt_trans w.head.isLt hu) hv]

private theorem list_sum_pos_iff (l : List ℕ) : 0 < l.sum ↔ ∃ m ∈ l, 0 < m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.mem_cons, exists_eq_or_imp]
    constructor
    · intro h
      by_cases ha : 0 < a
      · exact Or.inl ha
      · rw [Nat.eq_zero_of_not_pos ha, Nat.zero_add] at h
        exact Or.inr (ih.mp h)
    · rintro (ha | ⟨m, hm, hpos⟩)
      · exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (ih.mpr ⟨m, hm, hpos⟩) (Nat.le_add_left _ _)

/-- **Semantic bridge for NBP vertices**: `P.paths x u > 0` holds if and only if there exists a
syntactic path from `u` to `nbpTarget P` whose wires are all switched on by `x`. -/
theorem nbpPaths_pos_iff_exists_isOn [DecidableEq α] {V : ℕ} (P : NBP ι α V) (x : ι → α)
    (u : Fin V) :
    0 < P.paths x u ↔ ∃ p : NBPPath P u (nbpTarget P), p.IsOn x := by
  induction P with
  | target =>
    have hu : u = nbpTarget (NBP.target : NBP ι α 1) := Subsingleton.elim _ _
    subst hu
    exact ⟨fun _ ↦ ⟨NBPPath.nil _, trivial⟩, fun _ ↦ Nat.one_pos⟩
  | @node n P' wires ih =>
    induction u using Fin.lastCases with
    | cast v =>
      rw [NBP.paths_node_castSucc, ih v]
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨nbpPathCast rfl (nbpTarget_node P' wires).symm (nbpPathLiftNode P' wires p), ?_⟩
        rw [nbpPathCast_isOn, nbpPathLiftNode_isOn]
        exact hp
      · rintro ⟨p, hp⟩
        have ht : (nbpTarget (P'.node wires)).val < n := by simpa using nbpVertexPos P'
        have hteq : (⟨(nbpTarget (P'.node wires)).val, ht⟩ : Fin n) = nbpTarget P' := Fin.ext rfl
        refine ⟨nbpPathCast rfl hteq (nbpPathUnliftNode P' wires p v.isLt ht), ?_⟩
        rw [nbpPathCast_isOn, nbpPathUnliftNode_isOn]
        exact hp
    | last =>
      rw [NBP.paths_node_last, list_sum_pos_iff]
      constructor
      · rintro ⟨m, hm, hpos⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨w, hw_filt, rfl⟩
        rw [List.mem_filter] at hw_filt
        rcases hw_filt with ⟨hw, hwon⟩
        obtain ⟨p, hp⟩ := (ih w.head).mp hpos
        have hw' : w ∈ nbpWiresAt (P'.node wires) (Fin.last n) := by
          simpa [nbpWiresAt_node_last] using hw
        let rest := nbpPathCast (Fin.ext rfl) (nbpTarget_node P' wires).symm
          (nbpPathLiftNode P' wires p)
        refine ⟨NBPPath.cons w hw' rest, ?_⟩
        rw [NBPPath.isOn_cons]
        exact ⟨hwon, (nbpPathCast_isOn _ _ _ x).mpr ((nbpPathLiftNode_isOn P' wires p x).mpr hp)⟩
      · rintro ⟨p, hp⟩
        cases p with
        | nil => exact absurd (nbpVertexPos P') (Nat.not_lt_zero _)
        | cons w hw rest =>
          rw [NBPPath.isOn_cons] at hp
          rcases hp with ⟨hwon, hrest⟩
          have hw_mem : w ∈ wires := by simpa [nbpWiresAt_node_last] using hw
          have ht : (nbpTarget (P'.node wires)).val < n := by simpa using nbpVertexPos P'
          have hteq : (⟨(nbpTarget (P'.node wires)).val, ht⟩ : Fin n) = nbpTarget P' := Fin.ext rfl
          have hhead : (⟨w.head.val, w.head.isLt⟩ : Fin n) = w.head := Fin.ext rfl
          let q := nbpPathCast hhead hteq (nbpPathUnliftNode P' wires rest w.head.isLt ht)
          have hq : q.IsOn x :=
            (nbpPathCast_isOn _ _ _ x).mpr ((nbpPathUnliftNode_isOn P' wires rest _ _ x).mpr hrest)
          exact ⟨P'.paths x w.head,
            List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw_mem, hwon⟩, rfl⟩,
            (ih w.head).mpr ⟨q, hq⟩⟩

/-- **Semantic acceptance bridge for NBPs**: `P.Accepts x` holds if and only if there exists a
syntactic path from `nbpSource P` to `nbpTarget P` whose wires are all switched on by `x`. -/
theorem nbpAccepts_iff_exists_isOn [DecidableEq α] {V : ℕ} (P : NBP ι α V) (x : ι → α) :
    P.Accepts x ↔ ∃ p : NBPPath P (nbpSource P) (nbpTarget P), p.IsOn x := by
  rw [NBP.Accepts, nbp_pathCount_eq_paths_source, ← Nat.pos_iff_ne_zero]
  exact nbpPaths_pos_iff_exists_isOn P x (nbpSource P)

/-- An NBP `P` is *syntactically read-`k`* if every syntactic path from `nbpSource P` to
`nbpTarget P` queries every coordinate `i : ι` at most `k` times. -/
def NBPIsSyntacticReadK [DecidableEq ι] {V : ℕ} (P : NBP ι α V) (k : ℕ) : Prop :=
  ∀ (p : NBPPath P (nbpSource P) (nbpTarget P)) (i : ι), p.queryCount i ≤ k

/-- Definitional equality for `NBPIsSyntacticReadK`. -/
theorem nbpIsSyntacticReadK_def [DecidableEq ι] {V : ℕ} (P : NBP ι α V) (k : ℕ) :
    NBPIsSyntacticReadK P k =
      ∀ (p : NBPPath P (nbpSource P) (nbpTarget P)) (i : ι), p.queryCount i ≤ k := by
  unfold NBPIsSyntacticReadK
  rfl

/-- Characterization of `NBPIsSyntacticReadK`. -/
theorem nbpIsSyntacticReadK_iff [DecidableEq ι] {V : ℕ} (P : NBP ι α V) (k : ℕ) :
    NBPIsSyntacticReadK P k ↔
      ∀ (p : NBPPath P (nbpSource P) (nbpTarget P)) (i : ι), p.queryCount i ≤ k := Iff.rfl

/-- Monotonicity of `NBPIsSyntacticReadK` in the read budget `k`. -/
theorem NBPIsSyntacticReadK.mono [DecidableEq ι] {V : ℕ} {P : NBP ι α V} {k k' : ℕ}
    (h : NBPIsSyntacticReadK P k) (hkk' : k ≤ k') : NBPIsSyntacticReadK P k' :=
  fun p i ↦ Nat.le_trans (h p i) hkk'

/-- The one-vertex target NBP is syntactically read-`0`. -/
theorem nbpIsSyntacticReadK_target [DecidableEq ι] :
    NBPIsSyntacticReadK (NBP.target : NBP ι α 1) 0 := by
  intro p i
  cases p with
  | nil _ => exact Nat.le_refl 0
  | cons w _ _ => exact w.head.elim0

end NBPBasics

/-! ### Deterministic Branching Programs: Steps, Paths, Execution, and Read-`k` -/

section BPBasics

variable {ι : Type u} {α : Type v}

/-- Local action (`Step`) at vertex `u : Fin n` of a deterministic node sequence, with successors
in `Fin u.val`. -/
@[expose] def bpNodesStepAt :
    {n : ℕ} → BranchingProgram.Nodes ι α n → (u : Fin n) →
      BranchingProgram.Step ι α (Fin u.val)
  | _, .empty, u => u.elim0
  | _, .node P step, u =>
    Fin.lastCases (motive := fun i : Fin (_ + 1) ↦ BranchingProgram.Step ι α (Fin i.val))
      step (bpNodesStepAt P) u

/-- Earlier nodes keep the same action when a new node is appended. -/
@[simp, grind =]
theorem bpNodesStepAt_node_castSucc {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (step : BranchingProgram.Step ι α (Fin n)) (u : Fin n) :
    bpNodesStepAt (P.node step) u.castSucc = bpNodesStepAt P u := by
  simp [bpNodesStepAt]

/-- The newly appended last node has action `step`. -/
@[simp, grind =]
theorem bpNodesStepAt_node_last {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (step : BranchingProgram.Step ι α (Fin n)) :
    bpNodesStepAt (P.node step) (Fin.last n) = step := by
  simp [bpNodesStepAt]

/-- Local action at vertex `u` of `BranchingProgram.Nodes.ofFn f` equals `f u.val u.isLt`. -/
theorem bpNodesStepAt_ofFn :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k)) (u : Fin n),
      bpNodesStepAt (BranchingProgram.Nodes.ofFn f) u = f u.val u.isLt
  | 0, _, u => u.elim0
  | _ + 1, f, u => by
    induction u using Fin.lastCases with
    | last => simp [BranchingProgram.Nodes.ofFn]
    | cast v =>
      rw [BranchingProgram.Nodes.ofFn, bpNodesStepAt_node_castSucc]
      exact bpNodesStepAt_ofFn (fun k hk ↦ f k (Nat.lt_succ_of_lt hk)) v

private theorem nodes_eval_of_bpNodesStepAt_sink :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (x : ι → α) (u : Fin n) {b : Bool},
      bpNodesStepAt P u = .sink b → P.eval x u = b
  | 0, .empty, _, u, _, _ => u.elim0
  | _ + 1, .node P' step, x, u, b, h => by
    induction u using Fin.lastCases with
    | last =>
      rw [bpNodesStepAt_node_last] at h
      subst h
      exact BranchingProgram.Nodes.eval_node_last_sink P' b x
    | cast v =>
      rw [bpNodesStepAt_node_castSucc] at h
      rw [BranchingProgram.Nodes.eval_node_castSucc]
      exact nodes_eval_of_bpNodesStepAt_sink P' x v h

private theorem nodes_eval_of_bpNodesStepAt_branch :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (x : ι → α) (u : Fin n)
      {i : ι} {next : α → Fin u.val},
      bpNodesStepAt P u = .branch i next →
        P.eval x u = P.eval x ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩
  | 0, .empty, _, u, _, _, _ => u.elim0
  | _ + 1, .node P' step, x, u, i, next, h => by
    induction u using Fin.lastCases with
    | last =>
      rw [bpNodesStepAt_node_last] at h
      subst h
      rw [BranchingProgram.Nodes.eval_node_last_branch]
      exact (BranchingProgram.Nodes.eval_node_castSucc P' (.branch i next) x (next (x i))).symm
    | cast v =>
      rw [bpNodesStepAt_node_castSucc] at h
      rw [BranchingProgram.Nodes.eval_node_castSucc]
      have hcast :
          (⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt v.castSucc.isLt⟩ : Fin (_ + 1)) =
            (⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt v.isLt⟩ : Fin _).castSucc :=
        Fin.ext rfl
      rw [hcast, BranchingProgram.Nodes.eval_node_castSucc]
      exact nodes_eval_of_bpNodesStepAt_branch P' x v h

/-- Local action (`Step`) at vertex `u : Fin P.size` of a deterministic branching program `P`. -/
@[expose] def bpStepAt (P : BranchingProgram ι α) (u : Fin P.size) :
    BranchingProgram.Step ι α (Fin u.val) :=
  bpNodesStepAt P.nodes u

/-- Predicate asserting that vertex `u` is a sink of the deterministic branching program `P`. -/
def bpIsSink (P : BranchingProgram ι α) (u : Fin P.size) : Prop :=
  ∃ b : Bool, bpStepAt P u = .sink b

/-- Characterization of `bpIsSink`. -/
theorem bpIsSink_iff (P : BranchingProgram ι α) (u : Fin P.size) :
    bpIsSink P u ↔ ∃ b : Bool, bpStepAt P u = .sink b := Iff.rfl

/-- A syntactic directed path from vertex `u` to vertex `v` in a deterministic branching program
`P`, stepping along outgoing edges of query nodes for arbitrary alphabet letters `a : α`. -/
inductive BPPath (P : BranchingProgram ι α) : Fin P.size → Fin P.size → Type (max u v) where
  /-- Empty path at vertex `u`. -/
  | nil (u : Fin P.size) : BPPath P u u
  /-- Step from query node `u` along letter `a : α` to `next a`, followed by a path to `v`. -/
  | step {u v : Fin P.size} {i : ι} {next : α → Fin u.val}
      (hstep : bpStepAt P u = .branch i next) (a : α)
      (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v) :
      BPPath P u v

namespace BPPath

variable {P : BranchingProgram ι α}

/-- Concatenation of two syntactic deterministic branching program paths. -/
@[expose] def append {u v z : Fin P.size} : BPPath P u v → BPPath P v z → BPPath P u z
  | .nil _, q => q
  | .step hstep a rest, q => .step hstep a (rest.append q)

/-- Concatenating an empty path on the left is the identity. -/
@[simp, grind =]
theorem nil_append {u v : Fin P.size} (q : BPPath P u v) : (BPPath.nil u).append q = q := rfl

/-- Concatenation distributes over `BPPath.step`. -/
@[simp, grind =]
theorem step_append {u v z : Fin P.size} {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v) (q : BPPath P v z) :
    (BPPath.step hstep a rest).append q = BPPath.step hstep a (rest.append q) := rfl

/-- Concatenating an empty path on the right is the identity. -/
@[simp, grind =]
theorem append_nil {u v : Fin P.size} (p : BPPath P u v) : p.append (BPPath.nil v) = p := by
  induction p with
  | nil _ => rfl
  | step _ _ _ ih => simp [ih]

/-- Associativity of syntactic BP path concatenation. -/
theorem append_assoc {u v z t : Fin P.size} (p : BPPath P u v) (q : BPPath P v z)
    (r : BPPath P z t) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | step _ _ _ ih => simp [ih]

/-- Number of query steps in a syntactic BP path. -/
@[expose] def length {u v : Fin P.size} : BPPath P u v → ℕ
  | .nil _ => 0
  | .step _ _ rest => rest.length + 1

/-- An empty BP path has length `0`. -/
@[simp, grind =]
theorem length_nil (u : Fin P.size) : (BPPath.nil (P := P) u).length = 0 := rfl

/-- Prepending a query step increments BP path length by `1`. -/
@[simp, grind =]
theorem length_step {u v : Fin P.size} {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v) :
    (BPPath.step hstep a rest).length = rest.length + 1 := rfl

/-- Length is additive under BP path concatenation. -/
@[simp, grind =]
theorem length_append {u v z : Fin P.size} (p : BPPath P u v) (q : BPPath P v z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp
  | step _ _ _ ih => simp only [step_append, length_step, ih]; omega

/-- Number of steps along a syntactic BP path that query coordinate `j : ι`. -/
@[expose] def queryCount [DecidableEq ι] {u v : Fin P.size} : BPPath P u v → ι → ℕ
  | .nil _, _ => 0
  | @BPPath.step _ _ _ _ _ i _ _ _ rest, j => (if i = j then 1 else 0) + rest.queryCount j

/-- An empty BP path makes zero queries to every coordinate. -/
@[simp, grind =]
theorem queryCount_nil [DecidableEq ι] (u : Fin P.size) (j : ι) :
    (BPPath.nil (P := P) u).queryCount j = 0 := rfl

/-- Query count along a `step` adds `1` iff the queried coordinate equals `j`. -/
@[simp, grind =]
theorem queryCount_step [DecidableEq ι] {u v : Fin P.size} {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v) (j : ι) :
    (BPPath.step hstep a rest).queryCount j = (if i = j then 1 else 0) + rest.queryCount j := rfl

/-- Query count is additive under BP path concatenation. -/
@[simp, grind =]
theorem queryCount_append [DecidableEq ι] {u v z : Fin P.size} (p : BPPath P u v)
    (q : BPPath P v z) (j : ι) :
    (p.append q).queryCount j = p.queryCount j + q.queryCount j := by
  induction p with
  | nil _ => simp
  | step _ _ _ ih => simp [ih, Nat.add_assoc]

/-- Predicate expressing that input `x : ι → α` matches the edge label of every step in `p`. -/
@[expose] def IsOn {u v : Fin P.size} : BPPath P u v → (ι → α) → Prop
  | .nil _, _ => True
  | @BPPath.step _ _ _ _ _ i _ _ a rest, x => x i = a ∧ rest.IsOn x

/-- An empty BP path is switched on by every input. -/
@[simp, grind =]
theorem isOn_nil (u : Fin P.size) (x : ι → α) : (BPPath.nil (P := P) u).IsOn x ↔ True := Iff.rfl

/-- A `step` path is switched on by `x` iff `x i = a` and the tail is switched on. -/
@[simp, grind =]
theorem isOn_step {u v : Fin P.size} {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v) (x : ι → α) :
    (BPPath.step hstep a rest).IsOn x ↔ x i = a ∧ rest.IsOn x := Iff.rfl

/-- A concatenated BP path is switched on iff both parts are switched on. -/
@[simp, grind =]
theorem isOn_append {u v z : Fin P.size} (p : BPPath P u v) (q : BPPath P v z) (x : ι → α) :
    (p.append q).IsOn x ↔ p.IsOn x ∧ q.IsOn x := by
  induction p with
  | nil _ => simp
  | step _ _ _ ih => simp [ih, and_assoc]

end BPPath

private def bpPathCast {P : BranchingProgram ι α} {u₁ u₂ v₁ v₂ : Fin P.size}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : BPPath P u₁ v₁) : BPPath P u₂ v₂ :=
  hu ▸ hv ▸ p

private theorem bpPathCast_isOn {P : BranchingProgram ι α} {u₁ u₂ v₁ v₂ : Fin P.size}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : BPPath P u₁ v₁) (x : ι → α) :
    (bpPathCast hu hv p).IsOn x ↔ p.IsOn x := by
  subst hu; subst hv; rfl

/-- The unique sink reached by executing deterministic branching program `P` from vertex `u` on
input `x : ι → α`. -/
def bpSinkOf (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) : Fin P.size :=
  match bpStepAt P u with
  | .sink _ => u
  | .branch i next =>
    bpSinkOf P ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩ x
termination_by u.val
decreasing_by exact (next (x i)).isLt

/-- Executing from a sink stays at that sink. -/
theorem bpSinkOf_sink (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) {b : Bool}
    (h : bpStepAt P u = .sink b) : bpSinkOf P u x = u := by
  rw [bpSinkOf, h]

/-- Executing from a query node steps along `x i`. -/
theorem bpSinkOf_branch (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α)
    {i : ι} {next : α → Fin u.val} (h : bpStepAt P u = .branch i next) :
    bpSinkOf P u x =
      bpSinkOf P ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩ x := by
  rw [bpSinkOf, h]

/-- The vertex `bpSinkOf P u x` reached by execution is always a sink of `P`. -/
theorem bpIsSink_bpSinkOf (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) :
    bpIsSink P (bpSinkOf P u x) := by
  match h : bpStepAt P u with
  | .sink b =>
    rw [bpSinkOf_sink P u x h]
    exact ⟨b, h⟩
  | .branch i next =>
    rw [bpSinkOf_branch P u x h]
    exact bpIsSink_bpSinkOf P ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩ x
termination_by u.val
decreasing_by exact (next (x i)).isLt

/-- The canonical deterministic execution path from vertex `u` to `bpSinkOf P u x` on input `x`. -/
def bpExecPath (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) :
    BPPath P u (bpSinkOf P u x) :=
  match h : bpStepAt P u with
  | .sink _ => bpPathCast rfl (bpSinkOf_sink P u x h).symm (BPPath.nil u)
  | .branch i next =>
    let v : Fin P.size := ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩
    bpPathCast rfl (bpSinkOf_branch P u x h).symm (BPPath.step h (x i) (bpExecPath P v x))
termination_by u.val
decreasing_by exact (next (x i)).isLt

/-- The deterministic execution path `bpExecPath P u x` is switched on by `x`. -/
theorem bpExecPath_isOn (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) :
    (bpExecPath P u x).IsOn x := by
  unfold bpExecPath
  split
  · simp [bpPathCast_isOn]
  · rename_i i next _
    simp only [bpPathCast_isOn, BPPath.isOn_step, true_and]
    exact bpExecPath_isOn P ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩ x
termination_by u.val
decreasing_by exact Fin.isLt _

/-- **Sink uniqueness**: any syntactic path from `u` to a sink `v` switched on by `x` must end
at `bpSinkOf P u x`. -/
theorem bpPath_eq_sinkOf_of_isOn {P : BranchingProgram ι α} {u v : Fin P.size} {x : ι → α}
    (p : BPPath P u v) (hp : p.IsOn x) (hv : bpIsSink P v) :
    v = bpSinkOf P u x := by
  induction p with
  | nil u =>
    rcases hv with ⟨b, hb⟩
    exact (bpSinkOf_sink P u x hb).symm
  | step hstep a rest ih =>
    rcases hp with ⟨hxa, hrest⟩
    subst hxa
    rw [bpSinkOf_branch P _ x hstep]
    exact ih hrest hv

/-- The sink reached from `u` on `x` carries the output bit `P.nodes.eval x u`. -/
theorem bpStepAt_bpSinkOf_eval (P : BranchingProgram ι α) (u : Fin P.size) (x : ι → α) :
    bpStepAt P (bpSinkOf P u x) = .sink (P.nodes.eval x u) := by
  match h : bpStepAt P u with
  | .sink b =>
    rw [bpSinkOf_sink P u x h, nodes_eval_of_bpNodesStepAt_sink P.nodes x u h]
    exact h
  | .branch i next =>
    rw [bpSinkOf_branch P u x h, nodes_eval_of_bpNodesStepAt_branch P.nodes x u h]
    exact bpStepAt_bpSinkOf_eval P
      ⟨(next (x i)).val, Nat.lt_trans (next (x i)).isLt u.isLt⟩ x
termination_by u.val
decreasing_by exact (next (x i)).isLt

/-- The sink reached from `P.start` on `x` carries the program output `P.eval x`. -/
theorem bpStepAt_bpSinkOf_start (P : BranchingProgram ι α) (x : ι → α) :
    bpStepAt P (bpSinkOf P P.start x) = .sink (P.eval x) :=
  bpStepAt_bpSinkOf_eval P P.start x

/-- **Evaluation bridge for deterministic branching programs**: `P.eval x = b` holds if and only
if there exists a switched-on syntactic path from `P.start` to a sink returning `b`. -/
theorem bpEval_eq_iff_exists_isOn (P : BranchingProgram ι α) (x : ι → α) (b : Bool) :
    P.eval x = b ↔
      ∃ (v : Fin P.size) (p : BPPath P P.start v), p.IsOn x ∧ bpStepAt P v = .sink b := by
  constructor
  · intro hev
    refine ⟨bpSinkOf P P.start x, bpExecPath P P.start x, bpExecPath_isOn P P.start x, ?_⟩
    rw [bpStepAt_bpSinkOf_start, hev]
  · rintro ⟨v, p, hp, hv⟩
    have hveq : v = bpSinkOf P P.start x := bpPath_eq_sinkOf_of_isOn p hp ⟨b, hv⟩
    rw [hveq, bpStepAt_bpSinkOf_start] at hv
    cases hv
    rfl

/-- A deterministic branching program `P` is *syntactically read-`k`* if every syntactic path from
`P.start` to any sink queries every coordinate `i : ι` at most `k` times. -/
def BPIsSyntacticReadK [DecidableEq ι] (P : BranchingProgram ι α) (k : ℕ) : Prop :=
  ∀ (v : Fin P.size), bpIsSink P v → ∀ (p : BPPath P P.start v) (i : ι), p.queryCount i ≤ k

/-- Definitional equality for `BPIsSyntacticReadK`. -/
theorem bpIsSyntacticReadK_def [DecidableEq ι] (P : BranchingProgram ι α) (k : ℕ) :
    BPIsSyntacticReadK P k =
      ∀ (v : Fin P.size), bpIsSink P v → ∀ (p : BPPath P P.start v) (i : ι),
        p.queryCount i ≤ k := by
  unfold BPIsSyntacticReadK
  rfl

/-- Characterization of `BPIsSyntacticReadK`. -/
theorem bpIsSyntacticReadK_iff [DecidableEq ι] (P : BranchingProgram ι α) (k : ℕ) :
    BPIsSyntacticReadK P k ↔
      ∀ (v : Fin P.size), bpIsSink P v → ∀ (p : BPPath P P.start v) (i : ι),
        p.queryCount i ≤ k := Iff.rfl

/-- Monotonicity of `BPIsSyntacticReadK` in the read budget `k`. -/
theorem BPIsSyntacticReadK.mono [DecidableEq ι] {P : BranchingProgram ι α} {k k' : ℕ}
    (h : BPIsSyntacticReadK P k) (hkk' : k ≤ k') : BPIsSyntacticReadK P k' :=
  fun v hv p i ↦ Nat.le_trans (h v hv p i) hkk'

/-- A one-node constant deterministic branching program is syntactically read-`0`. -/
theorem bpIsSyntacticReadK_const [DecidableEq ι] (b : Bool) :
    BPIsSyntacticReadK (BranchingProgram.const ι α b) 0 := by
  intro v _ p i
  cases p with
  | nil _ => exact Nat.le_refl 0
  | step hstep _ _ =>
    have hs : bpStepAt (BranchingProgram.const ι α b) (BranchingProgram.const ι α b).start =
        .sink b := rfl
    rw [hs] at hstep
    cases hstep

/-! ### Negation (`bpNot`) and Translation to Nondeterministic Branching Programs -/

/-- Negate the Boolean value of a sink action while leaving query actions unchanged. -/
@[expose] def bpStepNot {Node : Type*} :
    BranchingProgram.Step ι α Node → BranchingProgram.Step ι α Node
  | .sink b => .sink (!b)
  | .branch i next => .branch i next

/-- Negate every sink value in a deterministic node sequence. -/
@[expose] def bpNodesNot :
    {n : ℕ} → BranchingProgram.Nodes ι α n → BranchingProgram.Nodes ι α n
  | _, .empty => .empty
  | _, .node P step => .node (bpNodesNot P) (bpStepNot step)

/-- Complement of a deterministic branching program, obtained by negating every sink output. -/
@[expose] def bpNot (P : BranchingProgram ι α) : BranchingProgram ι α where
  nodes := bpNodesNot P.nodes
  start := P.start

/-- Complementing a deterministic branching program preserves its size. -/
@[simp, grind =]
theorem size_bpNot (P : BranchingProgram ι α) : (bpNot P).size = P.size := rfl

private theorem eval_bpNodesNot (x : ι → α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (u : Fin n),
      (bpNodesNot P).eval x u = !(P.eval x u)
  | _, .empty, u => u.elim0
  | _, .node P' step, u => by
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [bpNodesNot, bpStepNot]
      | branch i next => simp [bpNodesNot, bpStepNot, eval_bpNodesNot x P']
    | cast v => simp [bpNodesNot, eval_bpNodesNot x P']

/-- Complementing a deterministic branching program negates its Boolean output on every input. -/
@[simp, grind =]
theorem eval_bpNot (P : BranchingProgram ι α) (x : ι → α) :
    (bpNot P).eval x = !(P.eval x) :=
  eval_bpNodesNot x P.nodes P.start

private theorem bpNodesStepAt_bpNodesNot :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (u : Fin n),
      bpNodesStepAt (bpNodesNot P) u = bpStepNot (bpNodesStepAt P u)
  | _, .empty, u => u.elim0
  | _, .node P' step, u => by
    induction u using Fin.lastCases with
    | last => simp [bpNodesNot]
    | cast v => simp [bpNodesNot, bpNodesStepAt_bpNodesNot P' v]

/-- Local actions of `bpNot P` are obtained by applying `bpStepNot` pointwise. -/
theorem bpStepAt_bpNot (P : BranchingProgram ι α) (u : Fin P.size) :
    bpStepAt (bpNot P) u = bpStepNot (bpStepAt P u) :=
  bpNodesStepAt_bpNodesNot P.nodes u

/-- `bpNot P` has the exact same sink vertices as `P`. -/
@[simp]
theorem bpIsSink_bpNot_iff (P : BranchingProgram ι α) (u : Fin P.size) :
    bpIsSink (bpNot P) u ↔ bpIsSink P u := by
  constructor
  · rintro ⟨b, hb⟩
    rw [bpStepAt_bpNot] at hb
    cases h : bpStepAt P u with
    | sink b' => exact ⟨b', h⟩
    | branch _ _ => rw [h] at hb; cases hb
  · rintro ⟨b, hb⟩
    exact ⟨!b, by rw [bpStepAt_bpNot, hb]; rfl⟩

private theorem bpStepNot_eq_branch_iff {Node : Type*} {s : BranchingProgram.Step ι α Node}
    {i : ι} {next : α → Node} :
    bpStepNot s = .branch i next ↔ s = .branch i next := by
  cases s <;> simp [bpStepNot]

private def bpPathOfNot {P : BranchingProgram ι α} {u v : Fin (bpNot P).size} :
    BPPath (bpNot P) u v → BPPath P u v
  | .nil u => BPPath.nil (P := P) u
  | .step hstep a rest =>
    BPPath.step (bpStepNot_eq_branch_iff.mp (bpStepAt_bpNot P _ ▸ hstep)) a (bpPathOfNot rest)

private theorem bpPathOfNot_queryCount [DecidableEq ι] {P : BranchingProgram ι α} :
    ∀ {u v : Fin (bpNot P).size} (p : BPPath (bpNot P) u v) (j : ι),
      (bpPathOfNot p).queryCount j = p.queryCount j
  | _, _, .nil _, _ => rfl
  | _, _, .step _ _ rest, j => congrArg (_ + ·) (bpPathOfNot_queryCount rest j)

private def bpPathToNot {P : BranchingProgram ι α} {u v : Fin P.size} :
    BPPath P u v → BPPath (bpNot P) u v
  | .nil u => BPPath.nil (P := bpNot P) u
  | .step hstep a rest =>
    BPPath.step (by rw [bpStepAt_bpNot, hstep]; rfl) a (bpPathToNot rest)

private theorem bpPathToNot_queryCount [DecidableEq ι] {P : BranchingProgram ι α} :
    ∀ {u v : Fin P.size} (p : BPPath P u v) (j : ι),
      (bpPathToNot p).queryCount j = p.queryCount j
  | _, _, .nil _, _ => rfl
  | _, _, .step _ _ rest, j => congrArg (_ + ·) (bpPathToNot_queryCount rest j)

/-- Complementing a syntactic read-`k` deterministic branching program preserves syntactic
read-`k`. -/
theorem BPIsSyntacticReadK.bpNot [DecidableEq ι] {P : BranchingProgram ι α} {k : ℕ}
    (h : BPIsSyntacticReadK P k) : BPIsSyntacticReadK (bpNot P) k := by
  intro v hv p i
  rw [← bpPathOfNot_queryCount p i]
  exact h v ((bpIsSink_bpNot_iff P v).mp hv) (bpPathOfNot p) i

/-- `bpNot P` is syntactically read-`k` if and only if `P` is syntactically read-`k`. -/
@[simp]
theorem bpIsSyntacticReadK_bpNot_iff [DecidableEq ι] (P : BranchingProgram ι α) (k : ℕ) :
    BPIsSyntacticReadK (bpNot P) k ↔ BPIsSyntacticReadK P k := by
  refine ⟨fun h v hv p i ↦ ?_, fun h ↦ h.bpNot⟩
  rw [← bpPathToNot_queryCount p i]
  exact h v ((bpIsSink_bpNot_iff P v).mpr hv) (bpPathToNot p) i

private theorem nbpWiresAt_nodes_toNBP [Fintype α] :
    ∀ {n : ℕ} (N : BranchingProgram.Nodes ι α n) (u : Fin n),
      nbpWiresAt N.toNBP u.succ = (bpNodesStepAt N u).wires
  | _, .empty, u => u.elim0
  | _, .node N' step, u => by
    induction u using Fin.lastCases with
    | last =>
      exact (nbpWiresAt_node_last N'.toNBP step.wires).trans
        (congrArg BranchingProgram.Step.wires (bpNodesStepAt_node_last N' step).symm)
    | cast v =>
      exact (nbpWiresAt_node_castSucc N'.toNBP step.wires v.succ).trans
        ((nbpWiresAt_nodes_toNBP N' v).trans
          (congrArg BranchingProgram.Step.wires (bpNodesStepAt_node_castSucc N' step v).symm))

private theorem exists_bpPath_of_nodesToNBP_path [Fintype α] [DecidableEq ι]
    (P : BranchingProgram ι α) (u : Fin P.size)
    (q : NBPPath P.nodes.toNBP u.succ (nbpTarget P.nodes.toNBP)) :
    ∃ (v : Fin P.size) (_ : bpIsSink P v) (r : BPPath P u v),
      ∀ j : ι, r.queryCount j = q.queryCount j := by
  cases q with
  | cons w hw rest =>
    rw [nbpWiresAt_nodes_toNBP] at hw
    match hstep : bpStepAt P u with
    | .sink false =>
      have hw' : w ∈ (BranchingProgram.Step.sink false : BranchingProgram.Step ι α _).wires :=
        hstep ▸ hw
      simp [BranchingProgram.Step.wires] at hw'
    | .sink true =>
      have hw' : w ∈ (BranchingProgram.Step.sink true : BranchingProgram.Step ι α _).wires :=
        hstep ▸ hw
      simp only [BranchingProgram.Step.wires, List.mem_singleton] at hw'
      subst hw'
      cases rest with
      | nil =>
        refine ⟨u, ⟨true, hstep⟩, BPPath.nil u, fun j ↦ ?_⟩
        simp [NBPPath.queryCount]
      | cons w2 _ _ => exact w2.head.elim0
    | .branch i next =>
      have hw' : w ∈ (BranchingProgram.Step.branch i next).wires := hstep ▸ hw
      simp only [BranchingProgram.Step.wires, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hw'
      rcases hw' with ⟨a, rfl⟩
      let u' : Fin P.size := ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩
      have hu'_eq :
          (⟨(next a).succ.val, Nat.lt_trans (next a).succ.isLt u.succ.isLt⟩ : Fin (P.size + 1)) =
            u'.succ := Fin.ext rfl
      let rest' := nbpPathCast hu'_eq rfl rest
      obtain ⟨v, hv, r', hr'⟩ := exists_bpPath_of_nodesToNBP_path P u' rest'
      refine ⟨v, hv, BPPath.step hstep a r', fun j ↦ ?_⟩
      simp only [BPPath.queryCount_step, hr' j, rest', nbpPathCast_queryCount,
        NBPPath.queryCount_cons, Option.map_some, Option.some.injEq]
termination_by u.val
decreasing_by exact (next a).isLt

/-- **Translation theorem**: if a deterministic branching program `P` is syntactically read-`k`,
then its canonical nondeterministic translation `P.toNBP` is also syntactically read-`k`. -/
theorem BPIsSyntacticReadK.toNBP [Fintype α] [DecidableEq ι] {P : BranchingProgram ι α} {k : ℕ}
    (h : BPIsSyntacticReadK P k) : NBPIsSyntacticReadK P.toNBP k := by
  intro p j
  cases p with
  | cons w hw rest =>
    have hw_mem : w ∈ ([⟨P.start.succ, none⟩] : List (NBP.Wire ι α (P.size + 1))) :=
      nbpWiresAt_node_last P.nodes.toNBP [⟨P.start.succ, none⟩] ▸ hw
    obtain rfl : w = ⟨P.start.succ, none⟩ := List.mem_singleton.mp hw_mem
    have hlt_u :
        (⟨P.start.succ.val, Nat.lt_trans P.start.succ.isLt (nbpSource P.toNBP).isLt⟩ :
          Fin (P.size + 2)).val < P.size + 1 := P.start.succ.isLt
    have hlt_t : (nbpTarget P.toNBP).val < P.size + 1 := Nat.succ_pos _
    let q' : NBPPath P.nodes.toNBP P.start.succ (nbpTarget P.nodes.toNBP) :=
      nbpPathCast (Fin.ext rfl) (Fin.ext rfl)
        (nbpPathUnliftNode P.nodes.toNBP [⟨P.start.succ, none⟩] rest hlt_u hlt_t)
    obtain ⟨v, hv, r, hr⟩ := exists_bpPath_of_nodesToNBP_path P P.start q'
    have hq' : q'.queryCount j = rest.queryCount j :=
      (nbpPathCast_queryCount (Fin.ext rfl) (Fin.ext rfl) _ j).trans
        (nbpPathUnliftNode_queryCount P.nodes.toNBP [⟨P.start.succ, none⟩] rest hlt_u hlt_t j)
    calc
      (NBPPath.cons _ hw rest).queryCount j = rest.queryCount j := by
        dsimp only [NBPPath.queryCount]
        simp
      _ = q'.queryCount j := hq'.symm
      _ = r.queryCount j := (hr j).symm
      _ ≤ k := h v hv r j

end BPBasics

/-! ### Bridge from Layered `PaperLib.Computability.ROBP` -/

section ROBPBridge

@[instance_reducible]
private noncomputable def graphRankOrder {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) : LinearOrder Node :=
  LinearOrder.lift' (fun v ↦ toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h ↦
    (Fintype.equivFin Node).injective (congrArg (fun p ↦ (ofLex p).snd) h)

private noncomputable def graphIndex {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) : Node ≃ Fin (Fintype.card Node) :=
  let _ : LinearOrder Node := graphRankOrder G
  (monoEquivOfFin Node rfl).symm.toEquiv

private theorem graphIndex_lt {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) {u v : Node} (h : G.rank u < G.rank v) :
    graphIndex G u < graphIndex G v := by
  let _ : LinearOrder Node := graphRankOrder G
  exact (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private noncomputable def graphStepAt {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) (k : ℕ) (hk : k < Fintype.card Node) :
    BranchingProgram.Step ι α (Fin k) :=
  match h : G.node ((graphIndex G).symm ⟨k, hk⟩) with
  | .sink b => .sink b
  | .branch i next => .branch i fun a ↦
    ⟨(graphIndex G (next a)).val, by
      have hlt := graphIndex_lt G (G.rank_lt _ i next a h)
      rw [Equiv.apply_symm_apply] at hlt
      exact hlt⟩

private noncomputable def compileGraph {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) : BranchingProgram ι α where
  nodes := BranchingProgram.Nodes.ofFn (graphStepAt G)
  start := graphIndex G G.start

private theorem eval_compileGraph_sink {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) {v : Node} {b : Bool}
    (h : G.node v = .sink b) :
    (compileGraph G).nodes.eval x (graphIndex G v) = b := by
  have hk : G.node ((graphIndex G).symm ⟨(graphIndex G v).val, (graphIndex G v).isLt⟩) =
      .sink b := by
    rw [Fin.eta, Equiv.symm_apply_apply, h]
  have hstep : graphStepAt G (graphIndex G v).val (graphIndex G v).isLt = .sink b := by
    unfold graphStepAt
    split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
    rfl
  exact BranchingProgram.Nodes.eval_ofFn_sink x (graphStepAt G) _ _ hstep

private theorem eval_compileGraph_branch {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) {v : Node} {i : ι} {next : α → Node}
    (h : G.node v = .branch i next) :
    (compileGraph G).nodes.eval x (graphIndex G v) =
      (compileGraph G).nodes.eval x (graphIndex G (next (x i))) := by
  have hk : G.node ((graphIndex G).symm ⟨(graphIndex G v).val, (graphIndex G v).isLt⟩) =
      .branch i next := by
    rw [Fin.eta, Equiv.symm_apply_apply, h]
  have hstep : ∃ hlt : ∀ a, (graphIndex G (next a)).val < (graphIndex G v).val,
      graphStepAt G (graphIndex G v).val (graphIndex G v).isLt =
        .branch i fun a ↦ ⟨(graphIndex G (next a)).val, hlt a⟩ := by
    unfold graphStepAt
    split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
    exact ⟨fun a ↦ graphIndex_lt G (G.rank_lt v i next a h), rfl⟩
  obtain ⟨_, hstep⟩ := hstep
  exact BranchingProgram.Nodes.eval_ofFn_branch x (graphStepAt G) _ _ hstep

variable {n : ℕ} {Alph : Type u} {Z : Type v}

/-- Ranked acyclic branching-program graph of a length-`n` `PaperLib.Computability.ROBP` and
terminal acceptance map `acc : Z → Bool`, on vertex set `Σ t : Fin (n + 1), P.V t`. -/
@[expose] def robpGraph (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) :
    BranchingProgram.Graph (Fin n) Alph (Σ t : Fin (n + 1), P.V t) where
  start := ⟨0, P.start⟩
  node := fun ⟨t, s⟩ ↦ Fin.lastCases
    (motive := fun t : Fin (n + 1) ↦
      P.V t → BranchingProgram.Step (Fin n) Alph (Σ t' : Fin (n + 1), P.V t'))
    (fun s ↦ .sink (acc (P.output s)))
    (fun i s ↦ .branch i fun a ↦ ⟨i.succ, P.step i s a⟩)
    t s
  rank p := n - p.fst.val
  rank_lt p i next a h := by
    rcases p with ⟨t, s⟩
    induction t using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last] at h
      cases h
    | cast j =>
      simp only [Fin.lastCases_castSucc] at h
      injection h with _ hnext
      subst hnext
      exact Nat.sub_lt_sub_left j.isLt (Nat.lt_succ_self _)

/-- Deterministic branching program obtained by topologically ordering `robpGraph P acc`. -/
noncomputable def robpToBranchingProgram
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) :
    BranchingProgram (Fin n) Alph :=
  compileGraph (robpGraph P acc)

private theorem eval_robpToBranchingProgram_aux
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) (x : Fin n → Alph) :
    ∀ (d m : ℕ) (hm : m ≤ n), n - m = d →
      (compileGraph (robpGraph P acc)).nodes.eval x
        (graphIndex (robpGraph P acc)
          ⟨⟨m, Nat.lt_succ_of_le hm⟩, P.evalPrefixOn hm x⟩) = acc (P.run x)
  | 0, m, hm, hd => by
    have hmn : m = n := by omega
    subst hmn
    have hnode :
        (robpGraph P acc).node ⟨Fin.last m, P.evalPrefixOn le_rfl x⟩ =
          .sink (acc (P.run x)) := by
      simp [robpGraph, PaperLib.Computability.ROBP.run_eq]
    exact eval_compileGraph_sink (robpGraph P acc) x hnode
  | d + 1, m, hm, hd => by
    have hlt : m < n := by omega
    have hm1 : m + 1 ≤ n := Nat.succ_le_of_lt hlt
    let i : Fin n := ⟨m, hlt⟩
    have hnode :
        (robpGraph P acc).node ⟨i.castSucc, P.evalPrefixOn hm x⟩ =
          .branch i fun a ↦ ⟨i.succ, P.step i (P.evalPrefixOn hm x) a⟩ := by
      simp [robpGraph]
    have hbr := eval_compileGraph_branch (robpGraph P acc) x hnode
    have hstart : (⟨⟨m, Nat.lt_succ_of_le hm⟩, P.evalPrefixOn hm x⟩ :
        Σ t : Fin (n + 1), P.V t) = ⟨i.castSucc, P.evalPrefixOn hm x⟩ := rfl
    have hnext : (⟨i.succ, P.step i (P.evalPrefixOn hm x) (x i)⟩ :
        Σ t : Fin (n + 1), P.V t) =
        ⟨⟨m + 1, Nat.lt_succ_of_le hm1⟩, P.evalPrefixOn hm1 x⟩ := by
      rw [PaperLib.Computability.ROBP.evalPrefixOn_succ P hm1 x]
      rfl
    rw [hstart, hbr, hnext]
    exact eval_robpToBranchingProgram_aux P acc x d (m + 1) hm1 (by omega)

/-- **Soundness of ROBP compilation**: `robpToBranchingProgram P acc` evaluates to
`acc (P.run x)` on every input `x : Fin n → Alph`. -/
@[simp, grind =]
theorem eval_robpToBranchingProgram
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) (x : Fin n → Alph) :
    (robpToBranchingProgram P acc).eval x = acc (P.run x) := by
  have h0 := eval_robpToBranchingProgram_aux P acc x n 0 (Nat.zero_le n) (Nat.sub_zero n)
  rw [PaperLib.Computability.ROBP.evalPrefixOn_zero] at h0
  exact h0

/-- **Size bound for ROBP compilation**: `robpToBranchingProgram P acc` has at most
`(n + 1) * P.width` nodes. -/
theorem size_robpToBranchingProgram
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) :
    (robpToBranchingProgram P acc).size ≤ (n + 1) * P.width := by
  change Fintype.card (Σ t : Fin (n + 1), P.V t) ≤ (n + 1) * P.width
  rw [Fintype.card_sigma]
  calc
    ∑ t : Fin (n + 1), Fintype.card (P.V t)
        ≤ ∑ _t : Fin (n + 1), P.width :=
          Finset.sum_le_sum fun t _ ↦ P.card_layer_le_width t
    _ = (n + 1) * P.width := by simp

private theorem robp_step_layer_info
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool)
    {u : Fin (robpToBranchingProgram P acc).size} {i : Fin n} {next : Alph → Fin u.val}
    (hstep : bpStepAt (robpToBranchingProgram P acc) u = .branch i next) (a : Alph) :
    i.val = ((graphIndex (robpGraph P acc)).symm u).fst.val ∧
      ((graphIndex (robpGraph P acc)).symm
        ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).fst.val =
        ((graphIndex (robpGraph P acc)).symm u).fst.val + 1 := by
  let G := robpGraph P acc
  have hgs : graphStepAt G u.val u.isLt = .branch i next :=
    (bpNodesStepAt_ofFn (graphStepAt G) u).symm.trans hstep
  have hp_eta : (graphIndex G).symm ⟨u.val, u.isLt⟩ = (graphIndex G).symm u := rfl
  rcases hpu : (graphIndex G).symm u with ⟨t, s⟩
  induction t using Fin.lastCases with
  | last =>
    have hnode : G.node ((graphIndex G).symm ⟨u.val, u.isLt⟩) =
        .sink (acc (P.output s)) := by
      rw [hp_eta, hpu]
      simp [G, robpGraph]
    unfold graphStepAt at hgs
    split at hgs
    · cases hgs
    · rename_i heq
      rw [hnode] at heq
      cases heq
  | cast j =>
    have hnode : G.node ((graphIndex G).symm ⟨u.val, u.isLt⟩) =
        .branch j (fun b ↦ ⟨j.succ, P.step j s b⟩) := by
      rw [hp_eta, hpu]
      simp [G, robpGraph]
    unfold graphStepAt at hgs
    split at hgs
    · rename_i heq
      rw [hnode] at heq
      cases heq
    · rename_i i' next' heq
      rw [hnode] at heq
      injection heq with hi' hnext'
      injection hgs with hi hnext
      subst hi; subst hnext; subst hi'; subst hnext'
      refine ⟨rfl, ?_⟩
      have hlt_step : (graphIndex G ⟨j.succ, P.step j s a⟩).val < u.val := by
        have h := graphIndex_lt G (G.rank_lt _ j _ a hnode)
        rw [Equiv.apply_symm_apply] at h
        exact h
      have hidx : (⟨(graphIndex G ⟨j.succ, P.step j s a⟩).val,
          Nat.lt_trans hlt_step u.isLt⟩ : Fin (Fintype.card (Σ t : Fin (n + 1), P.V t))) =
          graphIndex G ⟨j.succ, P.step j s a⟩ := Fin.ext rfl
      rw [hidx, Equiv.symm_apply_apply]
      rfl

private theorem robpPath_queryCount_eq_zero_of_lt_layer
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool)
    {u v : Fin (robpToBranchingProgram P acc).size}
    (p : BPPath (robpToBranchingProgram P acc) u v) {j : Fin n}
    (hj : j.val < ((graphIndex (robpGraph P acc)).symm u).fst.val) :
    p.queryCount j = 0 := by
  induction p with
  | nil _ => rfl
  | @step u v i next hstep a rest ih =>
    obtain ⟨hi, hnext⟩ := robp_step_layer_info P acc hstep a
    have hne : i ≠ j := fun h ↦ by
      have hv : i.val = j.val := congrArg Fin.val h
      omega
    have hj' : j.val < ((graphIndex (robpGraph P acc)).symm
        ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).fst.val := by omega
    rw [BPPath.queryCount_step, ite_eq_right (fun h ↦ absurd h hne), Nat.zero_add]
    exact ih hj'

private theorem robpPath_queryCount_le_one
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool)
    {u v : Fin (robpToBranchingProgram P acc).size}
    (p : BPPath (robpToBranchingProgram P acc) u v) (j : Fin n) :
    p.queryCount j ≤ 1 := by
  induction p with
  | nil _ => exact Nat.zero_le 1
  | @step u v i next hstep a rest ih =>
    obtain ⟨hi, hnext⟩ := robp_step_layer_info P acc hstep a
    by_cases hij : i = j
    · subst hij
      have hj' : i.val < ((graphIndex (robpGraph P acc)).symm
          ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).fst.val := by omega
      simp [robpPath_queryCount_eq_zero_of_lt_layer P acc rest hj']
    · rw [BPPath.queryCount_step, ite_eq_right (fun h ↦ absurd h hij), Nat.zero_add]
      exact ih

/-- **Syntactic read-once property of ROBP compilation**: `robpToBranchingProgram P acc` is
syntactically read-`1`. -/
theorem isSyntacticReadOne_robpToBranchingProgram
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) :
    BPIsSyntacticReadK (robpToBranchingProgram P acc) 1 :=
  fun _ _ p j ↦ robpPath_queryCount_le_one P acc p j

/-- **NBP corollary of ROBP compilation**: translating `robpToBranchingProgram P acc` to an NBP
yields a syntactic read-`1` NBP. -/
theorem isSyntacticReadOne_robp_toNBP [Fintype Alph]
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) :
    NBPIsSyntacticReadK (robpToBranchingProgram P acc).toNBP 1 :=
  (isSyntacticReadOne_robpToBranchingProgram P acc).toNBP

/-- **Acceptance corollary of ROBP compilation**: `(robpToBranchingProgram P acc).toNBP` accepts
`x` if and only if `acc (P.run x) = true`. -/
theorem accepts_robp_toNBP_iff [Fintype Alph] [DecidableEq Alph]
    (P : PaperLib.Computability.ROBP.{u, v, w} n Alph Z) (acc : Z → Bool) (x : Fin n → Alph) :
    (robpToBranchingProgram P acc).toNBP.Accepts x ↔ acc (P.run x) = true := by
  rw [NBP.Accepts, BranchingProgram.pathCount_toNBP, eval_robpToBranchingProgram]
  cases acc (P.run x) <;> simp

end ROBPBridge

/-! ### Hierarchy Sharpness and Non-Vacuity Examples -/

section SharpnessAndExamples

private def readTwoBP : BranchingProgram (Fin 1) Bool where
  nodes :=
    let n0 : BranchingProgram.Nodes (Fin 1) Bool 0 := .empty
    let n1 : BranchingProgram.Nodes (Fin 1) Bool 1 := .node n0 (.sink false)
    let n2 : BranchingProgram.Nodes (Fin 1) Bool 2 := .node n1 (.sink true)
    let n3 : BranchingProgram.Nodes (Fin 1) Bool 3 :=
      .node n2 (.branch 0 fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    .node n3 (.branch 0 fun _ ↦ ⟨2, by decide⟩)
  start := ⟨3, by decide⟩

private theorem readTwoBP_isSyntacticReadTwo : BPIsSyntacticReadK readTwoBP 2 := by
  intro v _ p j
  fin_cases j
  cases p with
  | nil => exact Nat.zero_le 2
  | @step _ _ i1 next1 h1 a1 rest1 =>
    have hs3 : bpStepAt readTwoBP readTwoBP.start =
        .branch 0 (fun _ ↦ ⟨2, by decide⟩) := rfl
    rw [hs3] at h1
    injection h1 with hi1 hnext1
    subst hi1; subst hnext1
    cases rest1 with
    | nil => simp
    | @step _ _ i2 next2 h2 a2 rest2 =>
      have hs2 : bpStepAt readTwoBP ⟨2, by decide⟩ =
          .branch 0 (fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) := rfl
      rw [hs2] at h2
      injection h2 with hi2 hnext2
      subst hi2; subst hnext2
      cases rest2 with
      | nil => simp
      | step h3 _ _ =>
        cases a2
        · have h3' : bpStepAt readTwoBP ⟨0, by decide⟩ = .branch _ _ := h3
          have hs0 : bpStepAt readTwoBP ⟨0, by decide⟩ = .sink false := rfl
          rw [hs0] at h3'
          cases h3'
        · have h3' : bpStepAt readTwoBP ⟨1, by decide⟩ = .branch _ _ := h3
          have hs1 : bpStepAt readTwoBP ⟨1, by decide⟩ = .sink true := rfl
          rw [hs1] at h3'
          cases h3'

private theorem readTwoBP_not_syntacticReadOne : ¬ BPIsSyntacticReadK readTwoBP 1 := by
  intro h
  have h1 : bpStepAt readTwoBP readTwoBP.start = .branch 0 (fun _ ↦ ⟨2, by decide⟩) := rfl
  have h2 : bpStepAt readTwoBP ⟨2, by decide⟩ =
      .branch 0 (fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) := rfl
  have h0 : bpStepAt readTwoBP ⟨0, by decide⟩ = .sink false := rfl
  let p : BPPath readTwoBP readTwoBP.start ⟨0, by decide⟩ :=
    BPPath.step h1 false (BPPath.step h2 false (BPPath.nil ⟨0, by decide⟩))
  have hle : p.queryCount 0 ≤ 1 := h ⟨0, by decide⟩ ⟨false, h0⟩ p 0
  have hcnt : p.queryCount 0 = 2 := by simp [p]
  omega

/-- **Strictness for deterministic syntactic read-`k` programs**: there exists a deterministic
branching program over one Boolean variable that is syntactically read-`2` but not syntactically
read-`1`. -/
theorem exists_bp_syntacticReadTwo_not_readOne :
    ∃ P : BranchingProgram (Fin 1) Bool,
      BPIsSyntacticReadK P 2 ∧ ¬ BPIsSyntacticReadK P 1 :=
  ⟨readTwoBP, readTwoBP_isSyntacticReadTwo, readTwoBP_not_syntacticReadOne⟩

private theorem nbpWiresAt_toNBP_succ {ι α : Type*} [Fintype α] (P : BranchingProgram ι α)
    (u : Fin P.size) :
    nbpWiresAt P.toNBP u.succ.castSucc = (bpStepAt P u).wires :=
  (nbpWiresAt_node_castSucc P.nodes.toNBP [⟨P.start.succ, none⟩] u.succ).trans
    (nbpWiresAt_nodes_toNBP P.nodes u)

private theorem readTwoBP_toNBP_not_syntacticReadOne :
    ¬ NBPIsSyntacticReadK readTwoBP.toNBP 1 := by
  intro h
  have hw5 : (⟨⟨4, by decide⟩, none⟩ : NBP.Wire (Fin 1) Bool 5) ∈
      nbpWiresAt readTwoBP.toNBP (nbpSource readTwoBP.toNBP) :=
    (nbpWiresAt_node_last readTwoBP.nodes.toNBP [⟨readTwoBP.start.succ, none⟩]) ▸
      List.mem_singleton.mpr rfl
  have hw4 : (⟨⟨3, by decide⟩, some (0, true)⟩ : NBP.Wire (Fin 1) Bool 4) ∈
      nbpWiresAt readTwoBP.toNBP (⟨3, by decide⟩ : Fin readTwoBP.size).succ.castSucc := by
    rw [nbpWiresAt_toNBP_succ readTwoBP ⟨3, by decide⟩]
    have hs3 : bpStepAt readTwoBP ⟨3, by decide⟩ = .branch 0 (fun _ ↦ ⟨2, by decide⟩) := rfl
    rw [hs3]
    simp [BranchingProgram.Step.wires]
  have hw3 : (⟨⟨2, by decide⟩, some (0, true)⟩ : NBP.Wire (Fin 1) Bool 3) ∈
      nbpWiresAt readTwoBP.toNBP (⟨2, by decide⟩ : Fin readTwoBP.size).succ.castSucc := by
    rw [nbpWiresAt_toNBP_succ readTwoBP ⟨2, by decide⟩]
    have hs2 : bpStepAt readTwoBP ⟨2, by decide⟩ =
        .branch 0 (fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) := rfl
    rw [hs2]
    simp [BranchingProgram.Step.wires]
  have hw2 : (⟨⟨0, by decide⟩, none⟩ : NBP.Wire (Fin 1) Bool 2) ∈
      nbpWiresAt readTwoBP.toNBP (⟨1, by decide⟩ : Fin readTwoBP.size).succ.castSucc := by
    rw [nbpWiresAt_toNBP_succ readTwoBP ⟨1, by decide⟩]
    have hs1 : bpStepAt readTwoBP ⟨1, by decide⟩ = .sink true := rfl
    rw [hs1]
    simp [BranchingProgram.Step.wires]
  let p : NBPPath readTwoBP.toNBP (nbpSource readTwoBP.toNBP) (nbpTarget readTwoBP.toNBP) :=
    NBPPath.cons ⟨⟨4, by decide⟩, none⟩ hw5
      (NBPPath.cons ⟨⟨3, by decide⟩, some (0, true)⟩ hw4
        (NBPPath.cons ⟨⟨2, by decide⟩, some (0, true)⟩ hw3
          (NBPPath.cons ⟨⟨0, by decide⟩, none⟩ hw2 (NBPPath.nil (nbpTarget readTwoBP.toNBP)))))
  have hle : p.queryCount 0 ≤ 1 := h p 0
  have hcnt : p.queryCount 0 = 2 := rfl
  omega

/-- **Strictness for nondeterministic syntactic read-`k` programs**: there exists an NBP over one
Boolean variable that is syntactically read-`2` but not syntactically read-`1`. -/
theorem exists_nbp_syntacticReadTwo_not_readOne :
    ∃ (V : ℕ) (P : NBP (Fin 1) Bool V),
      NBPIsSyntacticReadK P 2 ∧ ¬ NBPIsSyntacticReadK P 1 :=
  ⟨readTwoBP.size + 2, readTwoBP.toNBP, readTwoBP_isSyntacticReadTwo.toNBP,
    readTwoBP_toNBP_not_syntacticReadOne⟩

private def readOneAndNBP : NBP (Fin 2) Bool 3 :=
  let n0 : NBP (Fin 2) Bool 1 := .target
  let n1 : NBP (Fin 2) Bool 2 := .node n0 [⟨⟨0, by decide⟩, some (0, true)⟩]
  .node n1 [⟨⟨1, by decide⟩, some (1, true)⟩]

/-- Non-vacuity check: the parity ROBP compiles to a syntactic read-`1` deterministic branching
program evaluating to Boolean parity. -/
example (n : ℕ) :
    BPIsSyntacticReadK (robpToBranchingProgram (PaperLib.Computability.parityROBP n) id) 1 ∧
      ∀ x : Fin n → Bool,
        (robpToBranchingProgram (PaperLib.Computability.parityROBP n) id).eval x =
          (List.ofFn x).foldr bne false :=
  ⟨isSyntacticReadOne_robpToBranchingProgram _ id, fun x ↦ by
    rw [eval_robpToBranchingProgram]; exact PaperLib.Computability.parityROBP_run n x⟩

/-- Non-vacuity check: the parity ROBP also yields a syntactic read-`1` NBP accepting iff parity
is `true`. -/
example (n : ℕ) :
    NBPIsSyntacticReadK (robpToBranchingProgram (PaperLib.Computability.parityROBP n) id).toNBP 1 ∧
      ∀ x : Fin n → Bool,
        (robpToBranchingProgram (PaperLib.Computability.parityROBP n) id).toNBP.Accepts x ↔
          (List.ofFn x).foldr bne false = true :=
  ⟨isSyntacticReadOne_robp_toNBP _ id, fun x ↦ by
    rw [accepts_robp_toNBP_iff]; simp [PaperLib.Computability.parityROBP_run]⟩

/-- Non-vacuity check: `readOneAndNBP` is an explicit syntactic read-`1` NBP accepting `x` iff
`x 0 = true ∧ x 1 = true`. -/
example :
    NBPIsSyntacticReadK readOneAndNBP 1 ∧
      ∀ x : Fin 2 → Bool, readOneAndNBP.Accepts x ↔ x 0 = true ∧ x 1 = true := by
  refine ⟨?_, ?_⟩
  · intro p i
    cases p with
    | cons w2 hw2 rest2 =>
      have hw2_eq : nbpWiresAt readOneAndNBP (nbpSource readOneAndNBP) =
          [⟨⟨1, by decide⟩, some (1, true)⟩] := rfl
      rw [hw2_eq, List.mem_singleton] at hw2; subst hw2
      cases rest2 with
      | cons w1 hw1 rest1 =>
        have hw1_eq : nbpWiresAt readOneAndNBP (⟨1, by decide⟩ : Fin 3) =
            [⟨⟨0, by decide⟩, some (0, true)⟩] := rfl
        rw [hw1_eq, List.mem_singleton] at hw1; subst hw1
        cases rest1 with
        | nil => fin_cases i <;> dsimp only [NBPPath.queryCount] <;> decide
        | cons w0 _ _ => exact w0.head.elim0
  · intro x
    have hlast0 : Fin.lastCases (0 : ℕ) (fun _ : Fin 1 ↦ (1 : ℕ)) (1 : Fin 2) = 0 := rfl
    have hlast1 : Fin.lastCases (1 : ℕ) (fun _ : Fin 1 ↦ (1 : ℕ)) (1 : Fin 2) = 1 := rfl
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [readOneAndNBP, NBP.Accepts, NBP.pathCount, NBP.paths, NBP.Wire.on, hx0, hx1,
        hlast0, hlast1]

end SharpnessAndExamples

end PaperLib.Computability.Circuit.ReadKBranchingProgram
