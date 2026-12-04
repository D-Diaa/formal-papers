module

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Closed Vertex-Sequence Walk Algebra and Finite-Orbit Generators

This module formalizes the combinatorial homotopy algebra of closed vertex-sequence walks in simple
graphs (closed under cyclic rotations, reflections, adding/deleting repetitions and spurs, and
based walk sums), together with group-invariant walk sets, finite walk orbits, and finite-orbit
closed-walk generating sets.

## Main declarations

* `SimpleGraph.WalkStep`, `SimpleGraph.IsSeqWalk`, `SimpleGraph.IsClosedSeqWalk`,
  `SimpleGraph.closedSeqWalks`: vertex-sequence walks and closed walks of a simple graph,
  including support embedding `SimpleGraph.Walk.isClosedSeqWalk_support` and graph-isomorphism /
  isometric-action invariance.
* `SimpleGraph.rotateSeqWalk`, `SimpleGraph.sumSeqWalk`, `SimpleGraph.ClosedWalkGenerated`,
  `SimpleGraph.GeneratesClosedWalks`: elementary closed-walk operations and inductive generation,
  with closure properties under rotation, cyclic swap, reflection, repetitions, spurs, based walk
  sums, subgraph inclusion, transitivity, and isometric group actions.
* `SimpleGraph.IsInvariantWalkSet`, `SimpleGraph.HasFiniteWalkOrbits`,
  `SimpleGraph.HasFiniteOrbitClosedWalkGenerator`,
  `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_iff_exists_invariant`,
  `SimpleGraph.isInvariantWalkSet_singletons_perm_fin2`,
  `SimpleGraph.not_isInvariantWalkSet_singleton_perm_fin2`,
  `SimpleGraph.hasFiniteWalkOrbits_singletons_perm_fin2`,
  `SimpleGraph.not_hasFiniteWalkOrbits_univ_perm_fin2`: finite-orbit closed-walk generating sets
  under group actions and (under standard Lean axioms) separation witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Closed Vertex-Sequence Walk Algebra -/

section ClosedWalkAlgebra

variable {V W : Type*}

/-- Reflexive-symmetric step relation of vertex-sequence walks in $G$: two vertices $u, v \in V$
form a valid step when $u = v$ or $G$ has an edge between $u$ and $v$. -/
def WalkStep (G : SimpleGraph V) (u v : V) : Prop := u = v ∨ G.Adj u v

/-- Definitional unfolding of `SimpleGraph.WalkStep`. -/
@[simp, grind =] lemma walkStep_iff (G : SimpleGraph V) (u v : V) :
    G.WalkStep u v ↔ u = v ∨ G.Adj u v := Iff.rfl

/-- Reflexivity of `SimpleGraph.WalkStep`. -/
theorem WalkStep.refl (G : SimpleGraph V) (u : V) : G.WalkStep u u := Or.inl rfl

/-- Symmetry of `SimpleGraph.WalkStep`. -/
theorem WalkStep.symm {G : SimpleGraph V} {u v : V} (h : G.WalkStep u v) : G.WalkStep v u :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)

/-- Monotonicity of `SimpleGraph.WalkStep` with respect to subgraph inclusion. -/
theorem WalkStep.mono {H G : SimpleGraph V} (hle : H ≤ G) {u v : V} (h : H.WalkStep u v) :
    G.WalkStep u v := h.elim Or.inl (fun hadj ↦ Or.inr (hle hadj))

/-- Graph isomorphism invariance of `SimpleGraph.WalkStep`. -/
theorem Iso.walkStep_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {u v : V} :
    G'.WalkStep (e u) (e v) ↔ G.WalkStep u v := by
  simp only [SimpleGraph.walkStep_iff, e.injective.eq_iff, e.map_adj_iff]

/-- Isometric group-action invariance of `SimpleGraph.WalkStep`. -/
theorem walkStep_smul_iff {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {u v : V} :
    G.WalkStep (g • u) (g • v) ↔ G.WalkStep u v := (G.mulActionIso g).walkStep_iff

/-- Positive witness for `SimpleGraph.WalkStep` on `SimpleGraph.hasse ℤ`. -/
theorem walkStep_hasse_int_zero_one : (hasse ℤ).WalkStep 0 1 :=
  Or.inr (adj_hasse_int_iff.mpr (Or.inl rfl))

/-- Negative witness for `SimpleGraph.WalkStep` on $\overline{K}_2$. -/
theorem not_walkStep_bot_fin2_zero_one : ¬ (⊥ : SimpleGraph (Fin 2)).WalkStep 0 1 :=
  fun h ↦ h.elim Fin.zero_ne_one id

/-- A nonempty vertex list $L$ is a *vertex-sequence walk* in $G$ if consecutive entries satisfy
`SimpleGraph.WalkStep`. -/
def IsSeqWalk (G : SimpleGraph V) (L : List V) : Prop := L ≠ [] ∧ L.IsChain G.WalkStep

/-- Definitional unfolding of `SimpleGraph.IsSeqWalk`. -/
@[simp, grind =] lemma isSeqWalk_iff (G : SimpleGraph V) (L : List V) :
    G.IsSeqWalk L ↔ L ≠ [] ∧ L.IsChain G.WalkStep := Iff.rfl

/-- Every singleton $[v]$ is a vertex-sequence walk in $G$. -/
theorem isSeqWalk_singleton (G : SimpleGraph V) (v : V) : G.IsSeqWalk [v] :=
  ⟨List.cons_ne_nil v [], List.isChain_singleton v⟩

/-- Reversing a vertex-sequence walk preserves `SimpleGraph.IsSeqWalk`. -/
theorem IsSeqWalk.reverse {G : SimpleGraph V} {L : List V} (h : G.IsSeqWalk L) :
    G.IsSeqWalk L.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr h.1, List.isChain_reverse.mpr (h.2.imp fun _ _ hs ↦ hs.symm)⟩

/-- Positive witness for `SimpleGraph.IsSeqWalk` on `SimpleGraph.hasse ℤ`. -/
theorem isSeqWalk_hasse_int_pair : (hasse ℤ).IsSeqWalk [0, 1] :=
  ⟨List.cons_ne_nil 0 [1],
    List.isChain_cons_cons.mpr ⟨walkStep_hasse_int_zero_one, List.isChain_singleton 1⟩⟩

/-- Negative witness for `SimpleGraph.IsSeqWalk` on $\overline{K}_2$. -/
theorem not_isSeqWalk_bot_fin2_pair : ¬ (⊥ : SimpleGraph (Fin 2)).IsSeqWalk [0, 1] :=
  fun ⟨_, hc⟩ ↦ not_walkStep_bot_fin2_zero_one (List.isChain_cons_cons.mp hc).1

/-- A vertex list $L = [v_1, \dots, v_k]$ is a *closed vertex-sequence walk* in $G$ if
$L \ne []$, consecutive vertices satisfy `SimpleGraph.WalkStep`, and the first and last vertices
satisfy `SimpleGraph.WalkStep`. -/
def IsClosedSeqWalk (G : SimpleGraph V) (L : List V) : Prop :=
  ∃ hL : L ≠ [], L.IsChain G.WalkStep ∧ G.WalkStep (L.head hL) (L.getLast hL)

/-- The set $\mathcal{W}(G)$ of all closed vertex-sequence walks of $G$. -/
def closedSeqWalks (G : SimpleGraph V) : Set (List V) := {L | G.IsClosedSeqWalk L}

/-- Definitional unfolding of `SimpleGraph.IsClosedSeqWalk`. -/
@[simp, grind =] lemma isClosedSeqWalk_iff (G : SimpleGraph V) (L : List V) :
    G.IsClosedSeqWalk L ↔
      ∃ hL : L ≠ [], L.IsChain G.WalkStep ∧ G.WalkStep (L.head hL) (L.getLast hL) := Iff.rfl

/-- Definitional expansion of `SimpleGraph.closedSeqWalks`. -/
lemma closedSeqWalks_def (G : SimpleGraph V) :
    G.closedSeqWalks = {L | G.IsClosedSeqWalk L} := rfl

/-- Membership in `SimpleGraph.closedSeqWalks` unfolds to `SimpleGraph.IsClosedSeqWalk`. -/
@[simp, grind =] lemma mem_closedSeqWalks_iff (G : SimpleGraph V) (L : List V) :
    L ∈ G.closedSeqWalks ↔ G.IsClosedSeqWalk L := Iff.rfl

/-- Every closed vertex-sequence walk is a vertex-sequence walk (`SimpleGraph.IsSeqWalk`). -/
theorem IsClosedSeqWalk.isSeqWalk {G : SimpleGraph V} {L : List V} (h : G.IsClosedSeqWalk L) :
    G.IsSeqWalk L := let ⟨hL, hc, _⟩ := h; ⟨hL, hc⟩

/-- Every singleton $[v]$ is a closed vertex-sequence walk in $G$. -/
theorem isClosedSeqWalk_singleton (G : SimpleGraph V) (v : V) : G.IsClosedSeqWalk [v] :=
  ⟨List.cons_ne_nil v [], List.isChain_singleton v, Or.inl rfl⟩

/-- Every adjacent pair $[u, v]$ forms a closed vertex-sequence walk in $G$. -/
theorem isClosedSeqWalk_pair_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    G.IsClosedSeqWalk [u, v] :=
  ⟨List.cons_ne_nil u [v],
    List.isChain_cons_cons.mpr ⟨Or.inr hadj, List.isChain_singleton v⟩, Or.inr hadj⟩

/-- Monotonicity of `SimpleGraph.IsClosedSeqWalk` with respect to subgraph inclusion. -/
theorem IsClosedSeqWalk.mono {H G : SimpleGraph V} (hle : H ≤ G) {L : List V}
    (h : H.IsClosedSeqWalk L) : G.IsClosedSeqWalk L :=
  let ⟨hL, hc, hcl⟩ := h; ⟨hL, hc.imp fun _ _ hs ↦ hs.mono hle, hcl.mono hle⟩

/-- The vertex support `SimpleGraph.Walk.support` of any closed `SimpleGraph.Walk` at $u$
belongs to `SimpleGraph.closedSeqWalks`. -/
theorem Walk.isClosedSeqWalk_support {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    G.IsClosedSeqWalk p.support := by
  have hchain : ∀ {x y : V} (q : G.Walk x y), q.support.IsChain G.WalkStep := by
    intro x y q
    induction q with
    | nil => exact List.isChain_singleton _
    | @cons a b c hab rest ih =>
      rw [Walk.support_cons]
      cases rest
      · exact List.isChain_cons_cons.mpr ⟨Or.inr hab, List.isChain_singleton _⟩
      · exact List.isChain_cons_cons.mpr ⟨Or.inr hab, ih⟩
  refine ⟨p.support_ne_nil, hchain p, ?_⟩
  rw [Walk.head_support p, Walk.getLast_support p]
  exact WalkStep.refl G u

/-- Positive witness for `SimpleGraph.IsClosedSeqWalk` on `SimpleGraph.cycleGraph 3`. -/
theorem isClosedSeqWalk_cycleGraph_three : (cycleGraph 3).IsClosedSeqWalk [0, 1, 2] := by
  refine ⟨by decide, ?_, Or.inr (by change (cycleGraph 3).Adj 0 2; rw [cycleGraph_adj]; decide)⟩
  rw [List.isChain_cons_cons, List.isChain_cons_cons]
  exact ⟨Or.inr (by rw [cycleGraph_adj]; decide), Or.inr (by rw [cycleGraph_adj]; decide),
    List.isChain_singleton 2⟩

/-- Negative witness for `SimpleGraph.IsClosedSeqWalk`: $[0, 2]$ in `SimpleGraph.hasse ℤ`. -/
theorem not_isClosedSeqWalk_hasse_int_zero_two : ¬ (hasse ℤ).IsClosedSeqWalk [0, 2] := by
  rintro ⟨-, hc, -⟩
  rcases (List.isChain_cons_cons.mp hc).1 with h | h
  · omega
  · rw [adj_hasse_int_iff] at h; omega

/-- Cyclic rotation of a vertex list: sends `v :: rest` to `rest ++ [v]` and `[]` to `[]`. -/
def rotateSeqWalk : List V → List V
  | [] => []
  | v :: rest => rest ++ [v]

/-- `SimpleGraph.rotateSeqWalk` fixes the empty list. -/
@[simp] lemma rotateSeqWalk_nil : rotateSeqWalk ([] : List V) = [] := rfl

/-- `SimpleGraph.rotateSeqWalk` moves the head vertex to the end of the list. -/
@[simp] lemma rotateSeqWalk_cons (v : V) (rest : List V) :
    rotateSeqWalk (v :: rest) = rest ++ [v] := rfl

/-- Length is preserved under `SimpleGraph.rotateSeqWalk`. -/
@[simp] theorem length_rotateSeqWalk (L : List V) : (rotateSeqWalk L).length = L.length := by
  cases L <;> simp

/-- Iterating `SimpleGraph.rotateSeqWalk` preserves length. -/
@[simp] theorem length_rotateSeqWalk_iterate (n : ℕ) (L : List V) :
    ((rotateSeqWalk^[n]) L).length = L.length := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]

/-- Rotating `L₁ ++ L₂` by `L₁.length` steps yields `L₂ ++ L₁`. -/
lemma rotateSeqWalk_iterate_append (L₁ L₂ : List V) :
    (rotateSeqWalk^[L₁.length]) (L₁ ++ L₂) = L₂ ++ L₁ := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons v rest ih =>
    simp only [List.length_cons, List.cons_append, Function.iterate_succ_apply, rotateSeqWalk_cons]
    rw [List.append_assoc, ih (L₂ ++ [v]), List.append_assoc]; rfl

/-- Rotating any list `L` by `L.length` returns `L`. -/
@[simp] theorem rotateSeqWalk_iterate_length (L : List V) :
    (rotateSeqWalk^[L.length]) L = L := by
  simpa using rotateSeqWalk_iterate_append L []

/-- `SimpleGraph.rotateSeqWalk` commutes with `List.map`. -/
@[simp] lemma rotateSeqWalk_map {f : V → W} (L : List V) :
    rotateSeqWalk (L.map f) = (rotateSeqWalk L).map f := by
  cases L <;> simp

/-- Cyclic rotation preserves `SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.rotate {G : SimpleGraph V} {L : List V} (h : G.IsClosedSeqWalk L) :
    G.IsClosedSeqWalk (rotateSeqWalk L) := by
  obtain ⟨hL, hc, hcl⟩ := h
  rcases L with _ | ⟨v, _ | ⟨u, tail⟩⟩
  · exact (hL rfl).elim
  · exact isClosedSeqWalk_singleton G v
  · dsimp only [rotateSeqWalk]
    have hne : (u :: tail) ++ [v] ≠ [] := List.cons_ne_nil _ _
    obtain ⟨hvu, hrest⟩ := List.isChain_cons_cons.mp hc
    refine ⟨hne, List.isChain_append.mpr ⟨hrest, List.isChain_singleton v, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u tail), Option.mem_def,
        Option.some.injEq] at hx
      have hy' : v = y := by simpa using hy
      subst hx hy'; exact hcl.symm
    · have hh : ((u :: tail) ++ [v]).head hne = u := rfl
      have hl : ((u :: tail) ++ [v]).getLast hne = v := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl
      rw [hh, hl]; exact hvu.symm

/-- Cyclic swap `L₁ ++ L₂ ↦ L₂ ++ L₁` preserves `SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.append_comm {G : SimpleGraph V} {L₁ L₂ : List V}
    (h : G.IsClosedSeqWalk (L₁ ++ L₂)) : G.IsClosedSeqWalk (L₂ ++ L₁) := by
  rw [← rotateSeqWalk_iterate_append L₁ L₂]
  have hiter : ∀ k : ℕ, G.IsClosedSeqWalk ((rotateSeqWalk^[k]) (L₁ ++ L₂)) := fun k ↦ by
    induction k with
    | zero => exact h
    | succ k ihk => rw [Function.iterate_succ_apply']; exact ihk.rotate
  exact hiter L₁.length

/-- Reversing a closed walk preserves `SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.reverse {G : SimpleGraph V} {L : List V} (h : G.IsClosedSeqWalk L) :
    G.IsClosedSeqWalk L.reverse := by
  obtain ⟨hL, hc, hcl⟩ := h
  refine ⟨List.reverse_ne_nil_iff.mpr hL, List.isChain_reverse.mpr (hc.imp fun _ _ hs ↦ hs.symm),
    ?_⟩
  rw [List.head_reverse, List.getLast_reverse]; exact hcl.symm

private lemma head_mid_eq (A B : List V) {M₁ M₂ : List V} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhd : M₁.head hm₁ = M₂.head hm₂) :
    (A ++ M₁ ++ B).head (by simp [hm₁]) = (A ++ M₂ ++ B).head (by simp [hm₂]) := by
  cases A with
  | nil => simp only [List.nil_append]; rw [List.head_append_of_ne_nil hm₁,
      List.head_append_of_ne_nil hm₂, hhd]
  | cons _ _ => rfl

private lemma getLast_mid_eq (A B : List V) {M₁ M₂ : List V} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hlst : M₁.getLast hm₁ = M₂.getLast hm₂) :
    (A ++ M₁ ++ B).getLast (by simp [hm₁]) = (A ++ M₂ ++ B).getLast (by simp [hm₂]) := by
  cases B with
  | nil => simp only [List.append_nil]; rw [List.getLast_append_of_ne_nil _ hm₁,
      List.getLast_append_of_ne_nil _ hm₂, hlst]
  | cons b bs => rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs)]

private lemma IsClosedSeqWalk.mid_replace {G : SimpleGraph V} (A B : List V) {M₁ M₂ : List V}
    (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhd : M₁.head hm₁ = M₂.head hm₂) (hlst : M₁.getLast hm₁ = M₂.getLast hm₂)
    (hchain : M₁.IsChain G.WalkStep → M₂.IsChain G.WalkStep)
    (h : G.IsClosedSeqWalk (A ++ M₁ ++ B)) : G.IsClosedSeqWalk (A ++ M₂ ++ B) := by
  obtain ⟨_, hc₁, hcl₁⟩ := h
  obtain ⟨hcAM₁, hcB, hAB⟩ := List.isChain_append.mp hc₁
  obtain ⟨hcA, hcM₁, hAM⟩ := List.isChain_append.mp hcAM₁
  have hAM₁ : A ++ M₁ ≠ [] := by simp [hm₁]
  have hAM₂ : A ++ M₂ ≠ [] := by simp [hm₂]
  refine ⟨by simp [hm₂],
    List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨hcA, hchain hcM₁, ?_⟩, hcB, ?_⟩, ?_⟩
  · intro x hx y hy
    cases M₁ with | nil => exact (hm₁ rfl).elim | cons m₁ ms₁ =>
    cases M₂ with | nil => exact (hm₂ rfl).elim | cons m₂ ms₂ =>
    dsimp at hhd hy; exact hAM x hx y (by rwa [hhd])
  · intro x hx y hy
    have hlAM : (A ++ M₂).getLast hAM₂ = (A ++ M₁).getLast hAM₁ := by
      rw [List.getLast_append_of_ne_nil _ hm₂, List.getLast_append_of_ne_nil _ hm₁, hlst.symm]
    rw [List.getLast?_eq_some_getLast hAM₂, hlAM, ← List.getLast?_eq_some_getLast hAM₁] at hx
    exact hAB x hx y hy
  · rwa [← head_mid_eq A B hm₁ hm₂ hhd, ← getLast_mid_eq A B hm₁ hm₂ hlst]

/-- Adding or deleting an adjacent vertex repetition preserves `SimpleGraph.IsClosedSeqWalk`. -/
theorem isClosedSeqWalk_addRep_iff {G : SimpleGraph V} (A : List V) (v : V) (B : List V) :
    G.IsClosedSeqWalk (A ++ [v, v] ++ B) ↔ G.IsClosedSeqWalk (A ++ [v] ++ B) :=
  ⟨IsClosedSeqWalk.mid_replace A B (by simp) (by simp) rfl rfl (fun _ ↦ List.isChain_singleton v),
    IsClosedSeqWalk.mid_replace A B (by simp) (by simp) rfl rfl fun _ ↦
      List.isChain_cons_cons.mpr ⟨WalkStep.refl G v, List.isChain_singleton v⟩⟩

/-- Adding a spur $w$ adjacent to $v$ between repeated occurrences of $v$ preserves
`SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.addSpur {G : SimpleGraph V} {A B : List V} {v w : V}
    (hadj : G.Adj v w) (h : G.IsClosedSeqWalk (A ++ [v, v] ++ B)) :
    G.IsClosedSeqWalk (A ++ [v, w, v] ++ B) :=
  IsClosedSeqWalk.mid_replace A B (M₁ := [v, v]) (by simp) (by simp) rfl rfl (fun _ ↦
    List.isChain_cons_cons.mpr ⟨Or.inr hadj,
      List.isChain_cons_cons.mpr ⟨Or.inr hadj.symm, List.isChain_singleton v⟩⟩) h

/-- Deleting a spur $w$ between repeated occurrences of $v$ preserves
`SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.delSpur {G : SimpleGraph V} {A B : List V} {v w : V}
    (h : G.IsClosedSeqWalk (A ++ [v, w, v] ++ B)) :
    G.IsClosedSeqWalk (A ++ [v, v] ++ B) :=
  IsClosedSeqWalk.mid_replace A B (M₁ := [v, w, v]) (by simp) (by simp) rfl rfl (fun _ ↦
    List.isChain_cons_cons.mpr ⟨WalkStep.refl G v, List.isChain_singleton v⟩) h

/-- Based walk sum `sumSeqWalk W₁ W₂ := W₁ ++ W₂.tail`, gluing the last vertex of `W₁` to `W₂`. -/
def sumSeqWalk (W₁ W₂ : List V) : List V := W₁ ++ W₂.tail

/-- Definitional expansion of `SimpleGraph.sumSeqWalk`. -/
lemma sumSeqWalk_def (W₁ W₂ : List V) : sumSeqWalk W₁ W₂ = W₁ ++ W₂.tail := rfl

/-- Right-gluing the empty list in `SimpleGraph.sumSeqWalk` acts as the identity. -/
@[simp] lemma sumSeqWalk_nil (W₁ : List V) : sumSeqWalk W₁ [] = W₁ := List.append_nil W₁

/-- Unfolding of `SimpleGraph.sumSeqWalk` when the second walk is a `List.cons`. -/
@[simp] lemma sumSeqWalk_cons (W₁ : List V) (v : V) (rest : List V) :
    sumSeqWalk W₁ (v :: rest) = W₁ ++ rest := rfl

/-- `List.map` distributes over `SimpleGraph.sumSeqWalk`. -/
@[simp] lemma map_sumSeqWalk (f : V → W) (W₁ W₂ : List V) :
    (sumSeqWalk W₁ W₂).map f = sumSeqWalk (W₁.map f) (W₂.map f) := by
  simp [sumSeqWalk, List.map_tail]

/-- Summing two closed walks `W₁`, `W₂` starting and ending at a common base vertex preserves
`SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.sum {G : SimpleGraph V} {W₁ W₂ : List V}
    (h₁ : W₁ ≠ []) (h₂ : W₂ ≠ [])
    (hb₁ : W₁.head h₁ = W₁.getLast h₁) (hb₂ : W₂.head h₂ = W₂.getLast h₂)
    (hglue : W₁.getLast h₁ = W₂.head h₂)
    (hw₁ : G.IsClosedSeqWalk W₁) (hw₂ : G.IsClosedSeqWalk W₂) :
    G.IsClosedSeqWalk (sumSeqWalk W₁ W₂) := by
  rcases W₂ with _ | ⟨v, _ | ⟨u, tail⟩⟩
  · exact (h₂ rfl).elim
  · simpa [sumSeqWalk] using hw₁
  · obtain ⟨_, hc₁, _⟩ := hw₁
    obtain ⟨_, hc₂, _⟩ := hw₂
    dsimp only [sumSeqWalk, List.tail_cons]
    have hne : W₁ ++ (u :: tail) ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
    obtain ⟨hvu, hrest⟩ := List.isChain_cons_cons.mp hc₂
    refine ⟨hne, List.isChain_append.mpr ⟨hc₁, hrest, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast h₁, Option.mem_def, Option.some.injEq] at hx
      have hy' : u = y := by simpa using hy
      subst hx hy'; exact (hglue : W₁.getLast h₁ = v) ▸ hvu
    · have hh : (W₁ ++ (u :: tail)).head hne = W₁.head h₁ := List.head_append_of_ne_nil _
      have hl : (W₁ ++ (u :: tail)).getLast hne = (v :: u :: tail).getLast h₂ := by
        rw [List.getLast_append_of_ne_nil]; rfl
      rw [hh, hl, hb₁, hglue, ← hb₂]; exact WalkStep.refl G _

/-- Inductive closure of a set $\mathcal{W}$ of closed vertex-sequence walks in $G$ under cyclic
rotations, reflections, adding/deleting vertex repetitions, adding/deleting spurs, and based
walk sums. -/
inductive ClosedWalkGenerated (G : SimpleGraph V) (𝒲 : Set (List V)) : List V → Prop
  | base {L : List V} : L ∈ 𝒲 → G.IsClosedSeqWalk L → ClosedWalkGenerated G 𝒲 L
  | rotate {L : List V} : ClosedWalkGenerated G 𝒲 L → ClosedWalkGenerated G 𝒲 (rotateSeqWalk L)
  | reflect {L : List V} : ClosedWalkGenerated G 𝒲 L → ClosedWalkGenerated G 𝒲 L.reverse
  | addRep (A : List V) (v : V) (B : List V) :
      ClosedWalkGenerated G 𝒲 (A ++ [v] ++ B) → ClosedWalkGenerated G 𝒲 (A ++ [v, v] ++ B)
  | delRep (A : List V) (v : V) (B : List V) :
      ClosedWalkGenerated G 𝒲 (A ++ [v, v] ++ B) → ClosedWalkGenerated G 𝒲 (A ++ [v] ++ B)
  | addSpur (A : List V) {v w : V} (B : List V) : G.Adj v w →
      ClosedWalkGenerated G 𝒲 (A ++ [v, v] ++ B) → ClosedWalkGenerated G 𝒲 (A ++ [v, w, v] ++ B)
  | delSpur (A : List V) (v w : V) (B : List V) :
      ClosedWalkGenerated G 𝒲 (A ++ [v, w, v] ++ B) → ClosedWalkGenerated G 𝒲 (A ++ [v, v] ++ B)
  | sum {W₁ W₂ : List V} (h₁ : W₁ ≠ []) (h₂ : W₂ ≠ []) :
      W₁.head h₁ = W₁.getLast h₁ → W₂.head h₂ = W₂.getLast h₂ → W₁.getLast h₁ = W₂.head h₂ →
      ClosedWalkGenerated G 𝒲 W₁ → ClosedWalkGenerated G 𝒲 W₂ →
      ClosedWalkGenerated G 𝒲 (sumSeqWalk W₁ W₂)

/-- Predicate stating that a set $\mathcal{W}$ of walks generates every walk in $\mathcal{W}'$
inside $\mathcal{W}(G)$. -/
def GeneratesClosedWalks (G : SimpleGraph V) (𝒲 𝒲' : Set (List V)) : Prop :=
  ∀ ⦃L : List V⦄, L ∈ 𝒲' → G.ClosedWalkGenerated 𝒲 L

/-- Definitional unfolding of `SimpleGraph.GeneratesClosedWalks`. -/
@[simp, grind =] lemma generatesClosedWalks_iff (G : SimpleGraph V) (𝒲 𝒲' : Set (List V)) :
    G.GeneratesClosedWalks 𝒲 𝒲' ↔ ∀ ⦃L : List V⦄, L ∈ 𝒲' → G.ClosedWalkGenerated 𝒲 L := Iff.rfl

/-- Every walk generated via `SimpleGraph.ClosedWalkGenerated` belongs to
`SimpleGraph.closedSeqWalks`. -/
theorem ClosedWalkGenerated.isClosedSeqWalk {G : SimpleGraph V} {𝒲 : Set (List V)} {L : List V}
    (h : G.ClosedWalkGenerated 𝒲 L) : G.IsClosedSeqWalk L := by
  induction h with
  | base _ hcl => exact hcl
  | rotate _ ih => exact ih.rotate
  | reflect _ ih => exact ih.reverse
  | addRep A v B _ ih => exact (isClosedSeqWalk_addRep_iff A v B).mpr ih
  | delRep A v B _ ih => exact (isClosedSeqWalk_addRep_iff A v B).mp ih
  | addSpur _ _ hadj _ ih => exact ih.addSpur hadj
  | delSpur _ _ _ _ _ ih => exact ih.delSpur
  | sum h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ => exact ih₁.sum h₁ h₂ hb₁ hb₂ hglue ih₂

/-- Iterated rotation preserves `SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.rotate_iterate {G : SimpleGraph V} {𝒲 : Set (List V)} {L : List V}
    (h : G.ClosedWalkGenerated 𝒲 L) (n : ℕ) :
    G.ClosedWalkGenerated 𝒲 ((rotateSeqWalk^[n]) L) := by
  induction n generalizing L with
  | zero => exact h
  | succ n ih => exact ih h.rotate

/-- Cyclic swap `L₁ ++ L₂ ↦ L₂ ++ L₁` preserves `SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.append_comm {G : SimpleGraph V} {𝒲 : Set (List V)} {L₁ L₂ : List V}
    (h : G.ClosedWalkGenerated 𝒲 (L₁ ++ L₂)) : G.ClosedWalkGenerated 𝒲 (L₂ ++ L₁) := by
  rw [← rotateSeqWalk_iterate_append L₁ L₂]; exact h.rotate_iterate L₁.length

/-- Closing any generated closed walk `L` by appending its initial vertex preserves
`SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.append_head {G : SimpleGraph V} {𝒲 : Set (List V)} {L : List V}
    (hL : L ≠ []) (h : G.ClosedWalkGenerated 𝒲 L) :
    G.ClosedWalkGenerated 𝒲 (L ++ [L.head hL]) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons v rest => exact (ClosedWalkGenerated.addRep [] v rest h).rotate

/-- Unclosing a generated walk `L ++ [L.head hL]` back to `L` preserves
`SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.of_append_head {G : SimpleGraph V} {𝒲 : Set (List V)} {L : List V}
    (hL : L ≠ []) (h : G.ClosedWalkGenerated 𝒲 (L ++ [L.head hL])) :
    G.ClosedWalkGenerated 𝒲 L := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons v rest => exact ClosedWalkGenerated.delRep [] v rest h.append_comm

/-- Subgraph monotonicity of `SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.mono_graph {H G : SimpleGraph V} (hle : H ≤ G) {𝒲 : Set (List V)}
    {L : List V} (h : H.ClosedWalkGenerated 𝒲 L) : G.ClosedWalkGenerated 𝒲 L := by
  induction h with
  | base hm hcl => exact .base hm (hcl.mono hle)
  | rotate _ ih => exact ih.rotate
  | reflect _ ih => exact ih.reflect
  | addRep A v B _ ih => exact .addRep A v B ih
  | delRep A v B _ ih => exact .delRep A v B ih
  | addSpur A B hadj _ ih => exact .addSpur A B (hle hadj) ih
  | delSpur A v w B _ ih => exact .delSpur A v w B ih
  | sum h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ => exact .sum h₁ h₂ hb₁ hb₂ hglue ih₁ ih₂

/-- Transitivity of `SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.trans {G : SimpleGraph V} {𝒲₁ 𝒲₂ : Set (List V)}
    (hgen : G.GeneratesClosedWalks 𝒲₁ (𝒲₂ ∩ G.closedSeqWalks)) {L : List V}
    (h : G.ClosedWalkGenerated 𝒲₂ L) : G.ClosedWalkGenerated 𝒲₁ L := by
  induction h with
  | base hm hcl => exact hgen ⟨hm, hcl⟩
  | rotate _ ih => exact ih.rotate
  | reflect _ ih => exact ih.reflect
  | addRep A v B _ ih => exact .addRep A v B ih
  | delRep A v B _ ih => exact .delRep A v B ih
  | addSpur A B hadj _ ih => exact .addSpur A B hadj ih
  | delSpur A v w B _ ih => exact .delSpur A v w B ih
  | sum h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ => exact .sum h₁ h₂ hb₁ hb₂ hglue ih₁ ih₂

/-- Monotonicity of `SimpleGraph.ClosedWalkGenerated` in the generator set. -/
theorem ClosedWalkGenerated.mono {G : SimpleGraph V} {𝒲₁ 𝒲₂ : Set (List V)} (hsub : 𝒲₁ ⊆ 𝒲₂)
    {L : List V} (h : G.ClosedWalkGenerated 𝒲₁ L) : G.ClosedWalkGenerated 𝒲₂ L :=
  h.trans fun _ ⟨hm, hcl⟩ ↦ .base (hsub hm) hcl

/-- Transitivity of `SimpleGraph.GeneratesClosedWalks` across closed-walk subsets. -/
theorem GeneratesClosedWalks.trans {G : SimpleGraph V} {𝒲₁ 𝒲₂ 𝒲₃ : Set (List V)}
    (h₁₂ : G.GeneratesClosedWalks 𝒲₁ 𝒲₂) (h₂₃ : G.GeneratesClosedWalks 𝒲₂ 𝒲₃) :
    G.GeneratesClosedWalks 𝒲₁ 𝒲₃ :=
  fun _ hL ↦ (h₂₃ hL).trans fun _ ⟨hm, _⟩ ↦ h₁₂ hm

/-- Transport of `SimpleGraph.IsClosedSeqWalk` along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isClosedSeqWalk_map {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {L : List V} (h : G.IsClosedSeqWalk L) :
    G'.IsClosedSeqWalk (L.map e) := by
  obtain ⟨hL, hc, hstep⟩ := h
  refine ⟨List.map_eq_nil_iff.not.mpr hL,
    (List.isChain_map e).mpr (hc.imp fun _ _ hs ↦ e.walkStep_iff.mpr hs), ?_⟩
  rw [List.head_map, List.getLast_map]; exact e.walkStep_iff.mpr hstep

/-- Isometric group-action invariance of `SimpleGraph.IsClosedSeqWalk`. -/
theorem IsClosedSeqWalk.map_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {L : List V} (h : G.IsClosedSeqWalk L) :
    G.IsClosedSeqWalk (L.map (g • ·)) := (G.mulActionIso g).isClosedSeqWalk_map h

/-- Transport of `SimpleGraph.ClosedWalkGenerated` along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.closedWalkGenerated_map {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {𝒲 : Set (List V)} {L : List V} (h : G.ClosedWalkGenerated 𝒲 L) :
    G'.ClosedWalkGenerated ((List.map e) '' 𝒲) (L.map e) := by
  induction h with
  | @base L₀ hm hcl => exact .base ⟨L₀, hm, rfl⟩ (e.isClosedSeqWalk_map hcl)
  | rotate _ ih => rw [← rotateSeqWalk_map]; exact ih.rotate
  | reflect _ ih => rw [List.map_reverse]; exact ih.reflect
  | addRep A v B _ ih =>
    simpa using ClosedWalkGenerated.addRep (A.map e) (e v) (B.map e) (by simpa using ih)
  | delRep A v B _ ih =>
    simpa using ClosedWalkGenerated.delRep (A.map e) (e v) (B.map e) (by simpa using ih)
  | addSpur A B hadj _ ih =>
    simpa using ClosedWalkGenerated.addSpur (A.map e) (B.map e) (e.map_adj_iff.mpr hadj)
      (by simpa using ih)
  | delSpur A v w B _ ih =>
    simpa using ClosedWalkGenerated.delSpur (A.map e) (e v) (e w) (B.map e) (by simpa using ih)
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    rw [map_sumSeqWalk]
    refine .sum (List.map_eq_nil_iff.not.mpr h₁) (List.map_eq_nil_iff.not.mpr h₂) ?_ ?_ ?_ ih₁ ih₂
    all_goals simp [List.head_map, List.getLast_map, hb₁, hb₂, hglue]

/-- Isometric group-equivariance of `SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.map_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {𝒲 : Set (List V)} {L : List V}
    (h : G.ClosedWalkGenerated 𝒲 L) :
    G.ClosedWalkGenerated ((List.map (g • ·)) '' 𝒲) (L.map (g • ·)) :=
  (G.mulActionIso g).closedWalkGenerated_map h

/-- Every $2$-vertex edge walk $[u, v]$ ($u v \in E(G)$) is generated from $[u]$ via repetition,
spur insertion, rotation, and reflection. -/
theorem closedWalkGenerated_pair_of_adj {G : SimpleGraph V} {𝒲 : Set (List V)} {u v : V}
    (hu : [u] ∈ 𝒲) (hadj : G.Adj u v) : G.ClosedWalkGenerated 𝒲 [u, v] := by
  have h1 : G.ClosedWalkGenerated 𝒲 [u] := .base hu (isClosedSeqWalk_singleton G u)
  have h2 : G.ClosedWalkGenerated 𝒲 [u, u] := ClosedWalkGenerated.addRep [] u [] h1
  have h3 : G.ClosedWalkGenerated 𝒲 [u, v, u] := ClosedWalkGenerated.addSpur [] [] hadj h2
  exact (ClosedWalkGenerated.delRep [v] u [] h3.rotate).reflect

end ClosedWalkAlgebra

/-! ### 2. Invariant Finite-Orbit Closed-Walk Generators -/

section FiniteOrbitClosedWalks

variable {V : Type*}

/-- Setwise $\Gamma$-invariance of a family $\mathcal{S}$ of vertex-sequence walks under
`List.map (g • ·)`. -/
def IsInvariantWalkSet (Γ : Type*) [Group Γ] [MulAction Γ V] (𝒮 : Set (List V)) : Prop :=
  ∀ (g : Γ) ⦃L : List V⦄, L ∈ 𝒮 → L.map (g • ·) ∈ 𝒮

/-- Definitional unfolding of `SimpleGraph.IsInvariantWalkSet`. -/
@[simp, grind =] lemma isInvariantWalkSet_iff (Γ : Type*) [Group Γ] [MulAction Γ V]
    (𝒮 : Set (List V)) :
    IsInvariantWalkSet Γ 𝒮 ↔ ∀ (g : Γ) ⦃L : List V⦄, L ∈ 𝒮 → L.map (g • ·) ∈ 𝒮 := Iff.rfl

/-- A family $\mathcal{S}$ of vertex-sequence walks has *finitely many $\Gamma$-orbits* if there
exists a finite subset $\mathcal{W}_0 \subseteq \mathcal{S}$ whose $\Gamma$-translates exhaust
$\mathcal{S}$. -/
def HasFiniteWalkOrbits (Γ : Type*) [Group Γ] [MulAction Γ V] (𝒮 : Set (List V)) : Prop :=
  ∃ 𝒲₀ : Set (List V), 𝒲₀.Finite ∧ 𝒲₀ ⊆ 𝒮 ∧
    ∀ L ∈ 𝒮, ∃ g : Γ, ∃ L₀ ∈ 𝒲₀, L = L₀.map (g • ·)

/-- Definitional unfolding of `SimpleGraph.HasFiniteWalkOrbits`. -/
@[simp, grind =] lemma hasFiniteWalkOrbits_iff (Γ : Type*) [Group Γ] [MulAction Γ V]
    (𝒮 : Set (List V)) :
    HasFiniteWalkOrbits Γ 𝒮 ↔
      ∃ 𝒲₀ : Set (List V), 𝒲₀.Finite ∧ 𝒲₀ ⊆ 𝒮 ∧
        ∀ L ∈ 𝒮, ∃ g : Γ, ∃ L₀ ∈ 𝒲₀, L = L₀.map (g • ·) := Iff.rfl

/-- `SimpleGraph.closedSeqWalks` admits a *finite-orbit $\Gamma$-generating set* if $\Gamma$-
translates of a finite subset generate all closed walks of $G$. -/
def HasFiniteOrbitClosedWalkGenerator (G : SimpleGraph V) (Γ : Type*)
    [Group Γ] [MulAction Γ V] : Prop :=
  ∃ 𝒲₀ : Set (List V), 𝒲₀.Finite ∧ 𝒲₀ ⊆ G.closedSeqWalks ∧
    G.GeneratesClosedWalks {L | ∃ g : Γ, ∃ L₀ ∈ 𝒲₀, L = L₀.map (g • ·)} G.closedSeqWalks

/-- Definitional unfolding of `SimpleGraph.HasFiniteOrbitClosedWalkGenerator`. -/
@[simp, grind =] lemma hasFiniteOrbitClosedWalkGenerator_iff (G : SimpleGraph V) (Γ : Type*)
    [Group Γ] [MulAction Γ V] :
    G.HasFiniteOrbitClosedWalkGenerator Γ ↔
      ∃ 𝒲₀ : Set (List V), 𝒲₀.Finite ∧ 𝒲₀ ⊆ G.closedSeqWalks ∧
        G.GeneratesClosedWalks {L | ∃ g : Γ, ∃ L₀ ∈ 𝒲₀, L = L₀.map (g • ·)} G.closedSeqWalks :=
  Iff.rfl

/-- Equivalence between `SimpleGraph.HasFiniteOrbitClosedWalkGenerator` and a $\Gamma$-invariant
generating subset of `SimpleGraph.closedSeqWalks` with finitely many $\Gamma$-orbits. -/
theorem hasFiniteOrbitClosedWalkGenerator_iff_exists_invariant (G : SimpleGraph V) (Γ : Type*)
    [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ] :
    G.HasFiniteOrbitClosedWalkGenerator Γ ↔
      ∃ 𝒮 : Set (List V), 𝒮 ⊆ G.closedSeqWalks ∧ IsInvariantWalkSet Γ 𝒮 ∧
        HasFiniteWalkOrbits Γ 𝒮 ∧ G.GeneratesClosedWalks 𝒮 G.closedSeqWalks := by
  constructor
  · rintro ⟨𝒲₀, hfin, hsub, hgen⟩
    let 𝒮 : Set (List V) := {L | ∃ g : Γ, ∃ L₀ ∈ 𝒲₀, L = L₀.map (g • ·)}
    refine ⟨𝒮, ?_, ?_, ⟨𝒲₀, hfin, fun L₀ hL₀ ↦ ⟨1, L₀, hL₀, by simp [one_smul]⟩, fun _ h ↦ h⟩,
      hgen⟩
    · rintro L ⟨g, L₀, hL₀, rfl⟩; exact (hsub hL₀).map_smul g
    · rintro h L ⟨g, L₀, hL₀, rfl⟩
      exact ⟨h * g, L₀, hL₀, by simp [List.map_map, Function.comp_def, mul_smul]⟩
  · rintro ⟨𝒮, hsub, _, ⟨𝒲₀, hfin, hW₀𝒮, horb⟩, hgen⟩
    refine ⟨𝒲₀, hfin, hW₀𝒮.trans hsub, GeneratesClosedWalks.trans (𝒲₂ := 𝒮) ?_ hgen⟩
    intro L hL; obtain ⟨g, L₀, hL₀, rfl⟩ := horb L hL
    exact .base ⟨g, L₀, hL₀, rfl⟩ (hsub hL)

/-- Positive witness for `SimpleGraph.IsInvariantWalkSet`: `{[0], [1]}` is invariant under the
symmetric group `Equiv.Perm (Fin 2)` acting on `Fin 2`. -/
theorem isInvariantWalkSet_singletons_perm_fin2 :
    IsInvariantWalkSet (Equiv.Perm (Fin 2)) ({[0], [1]} : Set (List (Fin 2))) := by
  intro σ L hL
  rcases hL with rfl | rfl
  · change [σ 0] ∈ ({[0], [1]} : Set (List (Fin 2)))
    generalize σ 0 = x; fin_cases x <;> simp
  · change [σ 1] ∈ ({[0], [1]} : Set (List (Fin 2)))
    generalize σ 1 = x; fin_cases x <;> simp

/-- Negative witness for `SimpleGraph.IsInvariantWalkSet`: `{[0]}` is not invariant under
`Equiv.Perm (Fin 2)` acting on `Fin 2`. -/
theorem not_isInvariantWalkSet_singleton_perm_fin2 :
    ¬ IsInvariantWalkSet (Equiv.Perm (Fin 2)) ({[0]} : Set (List (Fin 2))) := by
  intro hinv
  have hmem := hinv (Equiv.swap (0 : Fin 2) 1) (Set.mem_singleton [0])
  simp [Equiv.Perm.smul_def] at hmem

/-- Positive witness for `SimpleGraph.HasFiniteWalkOrbits`: `{[0], [1]}` has finitely many
`Equiv.Perm (Fin 2)`-orbits (generated by `{[0]}`). -/
theorem hasFiniteWalkOrbits_singletons_perm_fin2 :
    HasFiniteWalkOrbits (Equiv.Perm (Fin 2)) ({[0], [1]} : Set (List (Fin 2))) := by
  refine ⟨{[0]}, Set.finite_singleton [0], Set.singleton_subset_iff.mpr (Or.inl rfl), ?_⟩
  rintro L (rfl | rfl)
  · exact ⟨1, [0], rfl, by simp⟩
  · exact ⟨Equiv.swap 0 1, [0], rfl, by simp [Equiv.Perm.smul_def]⟩

/-- Negative witness for `SimpleGraph.HasFiniteWalkOrbits`: the set of all walks `Set.univ` on
`Fin 2` has infinitely many `Equiv.Perm (Fin 2)`-orbits because group actions preserve list
length. -/
theorem not_hasFiniteWalkOrbits_univ_perm_fin2 :
    ¬ HasFiniteWalkOrbits (Equiv.Perm (Fin 2)) (Set.univ : Set (List (Fin 2))) := by
  rintro ⟨𝒲₀, hfin, -, horb⟩
  obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
  obtain ⟨g, L₀, hL₀, heq⟩ := horb (List.replicate (B + 1) (0 : Fin 2)) trivial
  have hlen := congrArg List.length heq
  simp only [List.length_replicate, List.length_map] at hlen
  have hle : L₀.length ≤ B := hB ⟨L₀, hL₀, rfl⟩
  omega

end FiniteOrbitClosedWalks

end SimpleGraph
