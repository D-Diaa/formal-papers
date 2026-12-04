/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.SeriesParallel
public import TauCeti.Combinatorics.Network.VertexSplitting

/-!
# Vertex Splitting of Series–Parallel Decompositions

Lifting an `sp`-tree decomposition `t` over `(V, Q)` to a well-formed `sp`-tree `t.split` and
full split tree `t.splitFull` over `(V × Bool, TauCeti.SplitHom Q)` by inserting entrance, exit,
and internal series-junction split arcs `(m, false) → (m, true)`.

## Main declarations

* `Combinatorics.Network.SPTree.split`: subtree-level vertex-splitting lift replacing leaves by
  `original` arcs and inserting split arcs at series junctions.
* `Combinatorics.Network.SPTree.splitFull`: full vertex-split `sp`-tree wrapping `t.split` with the
  entrance and exit terminal split arcs.
* `Combinatorics.Network.SPTree.IsWellFormed.split`,
  `Combinatorics.Network.SPTree.IsWellFormed.splitFull`,
  `Combinatorics.Network.SPTree.IsSPDecompFor.splitFull`: preservation of well-formedness and full
  series–parallel decompositions under vertex splitting.
* `Combinatorics.Network.SPTree.exists_pos_split_of_isPos`,
  `Combinatorics.Network.SPTree.exists_pos_splitFull_of_isPos`: subtree correspondence inside
  `t.split` and `t.splitFull`.
-/

namespace Combinatorics.Network

universe u v

namespace SPTree

section VertexSplitting

variable {V : Type u} {Q : V → V → Type v}

/-- Lift an `sp`-tree `t` over `(V, Q)` to `(V × Bool, TauCeti.SplitHom Q)` by replacing each
leaf `(u, v, e)` with `(u, true) → (v, false)` and inserting the split arc
`(m, false) → (m, true)` at every series junction `m = l.endNode`. -/
@[expose] public def split : SPTree V Q → SPTree (V × Bool) (TauCeti.SplitHom Q)
  | leaf u v e => leaf (u, true) (v, false) (TauCeti.SplitHom.original e)
  | series l r =>
      let m := l.endNode
      series
        (series l.split (leaf (m, false) (m, true) (TauCeti.SplitHom.split m)))
        r.split
  | parallel l r => parallel l.split r.split

@[simp] public theorem startNode_split (t : SPTree V Q) :
    t.split.startNode = (t.startNode, true) := by
  induction t with
  | leaf u v e => rfl
  | series l _ ihl _ => simp [split, ihl]
  | parallel l _ ihl _ => simp [split, ihl]

@[simp] public theorem endNode_split (t : SPTree V Q) :
    t.split.endNode = (t.endNode, false) := by
  induction t with
  | leaf u v e => rfl
  | series _ r _ ihr => simp [split, ihr]
  | parallel l _ ihl _ => simp [split, ihl]

/-- Full split `sp`-tree wrapping `t.split` with the entrance split arc at `t.startNode` and
the exit split arc at `t.endNode`. -/
@[expose] public def splitFull (t : SPTree V Q) : SPTree (V × Bool) (TauCeti.SplitHom Q) :=
  series
    (leaf (t.startNode, false) (t.startNode, true) (TauCeti.SplitHom.split t.startNode))
    (series t.split
      (leaf (t.endNode, false) (t.endNode, true) (TauCeti.SplitHom.split t.endNode)))

public theorem splitFull_def (t : SPTree V Q) :
    t.splitFull =
      series
        (leaf (t.startNode, false) (t.startNode, true) (TauCeti.SplitHom.split t.startNode))
        (series t.split
          (leaf (t.endNode, false) (t.endNode, true) (TauCeti.SplitHom.split t.endNode))) := rfl

@[simp] public theorem startNode_splitFull (t : SPTree V Q) :
    t.splitFull.startNode = (t.startNode, false) := rfl

@[simp] public theorem endNode_splitFull (t : SPTree V Q) :
    t.splitFull.endNode = (t.endNode, true) := rfl

@[simp] public theorem vertexSet_splitFull (t : SPTree V Q) :
    t.splitFull.vertexSet =
      {(t.startNode, false), (t.startNode, true)} ∪
        (t.split.vertexSet ∪ {(t.endNode, false), (t.endNode, true)}) := by
  simp [splitFull_def]

@[simp] public theorem arrowSet_splitFull (t : SPTree V Q) :
    t.splitFull.arrowSet =
      {⟨(t.startNode, false), (t.startNode, true), TauCeti.SplitHom.split t.startNode⟩} ∪
        (t.split.arrowSet ∪
          {⟨(t.endNode, false), (t.endNode, true), TauCeti.SplitHom.split t.endNode⟩}) := by
  simp [splitFull_def]

private lemma original_inj {V : Type u} {Q : V → V → Type v} {a b : V} {e₁ e₂ : Q a b}
    (h : TauCeti.SplitHom.original e₁ = TauCeti.SplitHom.original e₂) : e₁ = e₂ := by
  have hw : (TauCeti.SplitHom.original e₁).toWalk.arrows =
      (TauCeti.SplitHom.original e₂).toWalk.arrows := congrArg (fun x ↦ x.toWalk.arrows) h
  simp only [TauCeti.SplitHom.toWalk_original, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.cons.injEq, and_true] at hw
  exact eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp hw).2)).2

public theorem IsWellFormed.mem_vertexSet_split_iff {t : SPTree V Q} (ht : t.IsWellFormed)
    (p : V × Bool) :
    p ∈ t.split.vertexSet ↔
      p.1 ∈ t.innerVertices ∨ p = (t.startNode, true) ∨ p = (t.endNode, false) := by
  induction t generalizing p with
  | leaf u v e =>
    simp only [split, vertexSet_leaf, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_innerVertices_iff, startNode_leaf, endNode_leaf]
    tauto
  | series l r ihl ihr =>
    simp only [split, vertexSet_series, Set.mem_union, vertexSet_leaf, Set.mem_insert_iff,
      Set.mem_singleton_iff, ihl ht.left_of_series, ihr ht.right_of_series,
      ht.innerVertices_series, startNode_series, endNode_series]
    constructor
    · rintro ((h | h) | h)
      · rcases h with hl | h1 | h2
        · exact Or.inl (Or.inl (Or.inl hl))
        · exact Or.inr (Or.inl h1)
        · exact Or.inl (Or.inl (Or.inr (by simp [h2])))
      · rcases h with rfl | rfl <;> exact Or.inl (Or.inl (Or.inr rfl))
      · rcases h with hr | h1 | h2
        · exact Or.inl (Or.inr hr)
        · exact Or.inl (Or.inl (Or.inr (by simp [h1, ht.endNode_eq_startNode])))
        · exact Or.inr (Or.inr h2)
    · rintro (((hl | hm) | hr) | h1 | h2)
      · exact Or.inl (Or.inl (Or.inl hl))
      · have hmeq : p.1 = l.endNode := hm
        rcases p with ⟨x, b⟩
        cases b
        · exact Or.inl (Or.inr (Or.inl (Prod.ext hmeq rfl)))
        · exact Or.inl (Or.inr (Or.inr (Prod.ext hmeq rfl)))
      · exact Or.inr (Or.inl hr)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr h2))
  | parallel l r ihl ihr =>
    simp only [split, vertexSet_parallel, Set.mem_union, ihl ht.left_of_parallel,
      ihr ht.right_of_parallel, ht.innerVertices_parallel, startNode_parallel, endNode_parallel,
      ht.startNode_eq_parallel, ht.endNode_eq_parallel]
    tauto

public theorem IsWellFormed.mem_arrowSet_split_iff {t : SPTree V Q} (ht : t.IsWellFormed)
    (a : Σ x y : V × Bool, TauCeti.SplitHom Q x y) :
    a ∈ t.split.arrowSet ↔
      (∃ (u v : V) (e : Q u v), (⟨u, v, e⟩ : Σ x y, Q x y) ∈ t.arrowSet ∧
          a = ⟨(u, true), (v, false), TauCeti.SplitHom.original e⟩) ∨
        (∃ m ∈ t.innerVertices, a = ⟨(m, false), (m, true), TauCeti.SplitHom.split m⟩) := by
  induction t with
  | leaf u v e =>
    simp only [split, arrowSet_leaf, Set.mem_singleton_iff, vertexSet_leaf, mem_innerVertices_iff,
      startNode_leaf, endNode_leaf]
    constructor
    · intro ha; left; exact ⟨u, v, e, rfl, ha⟩
    · rintro (⟨u', v', e', heq, ha⟩ | ⟨m, ⟨hm, h1, h2⟩, _⟩)
      · have hu : u' = u := congrArg Sigma.fst heq
        have hv : v' = v := congrArg (fun x : Σ x y, Q x y ↦ x.2.1) heq
        subst hu hv
        cases heq
        exact ha
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
  | series l r ihl ihr =>
    simp only [split, arrowSet_series, arrowSet_leaf, Set.mem_union, Set.mem_singleton_iff,
      ihl ht.left_of_series, ihr ht.right_of_series, ht.innerVertices_series]
    constructor
    · rintro ((h | rfl) | h)
      · rcases h with ⟨u, v, e, ha, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨u, v, e, Or.inl ha, rfl⟩
        · exact Or.inr ⟨m, Or.inl (Or.inl hm), rfl⟩
      · exact Or.inr ⟨l.endNode, Or.inl (Or.inr rfl), rfl⟩
      · rcases h with ⟨u, v, e, ha, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨u, v, e, Or.inr ha, rfl⟩
        · exact Or.inr ⟨m, Or.inr hm, rfl⟩
    · rintro (⟨u, v, e, hl | hr, rfl⟩ | ⟨m, ((hm | rfl) | hm), rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨u, v, e, hl, rfl⟩))
      · exact Or.inr (Or.inl ⟨u, v, e, hr, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
  | parallel l r ihl ihr =>
    simp only [split, arrowSet_parallel, Set.mem_union, ihl ht.left_of_parallel,
      ihr ht.right_of_parallel, ht.innerVertices_parallel]
    constructor
    · rintro (h | h)
      · rcases h with ⟨u, v, e, ha, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨u, v, e, Or.inl ha, rfl⟩
        · exact Or.inr ⟨m, Or.inl hm, rfl⟩
      · rcases h with ⟨u, v, e, ha, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨u, v, e, Or.inr ha, rfl⟩
        · exact Or.inr ⟨m, Or.inr hm, rfl⟩
    · rintro (⟨u, v, e, hl | hr, rfl⟩ | ⟨m, hm | hm, rfl⟩)
      · exact Or.inl (Or.inl ⟨u, v, e, hl, rfl⟩)
      · exact Or.inr (Or.inl ⟨u, v, e, hr, rfl⟩)
      · exact Or.inl (Or.inr ⟨m, hm, rfl⟩)
      · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

public theorem IsWellFormed.split {t : SPTree V Q} (ht : t.IsWellFormed) :
    t.split.IsWellFormed := by
  induction t with
  | leaf u v e =>
    rw [SPTree.split, isWellFormed_leaf]
    exact fun h ↦ Bool.noConfusion (Prod.ext_iff.mp h).2
  | series l r ihl ihr =>
    have hl := ht.left_of_series
    have hr := ht.right_of_series
    have hwf_l := ihl hl
    have hwf_r := ihr hr
    have hmid : (series l.split
        (leaf (l.endNode, false) (l.endNode, true)
          (TauCeti.SplitHom.split l.endNode))).IsWellFormed := by
      refine ⟨hwf_l, by simp [isWellFormed_leaf], by simp, ?_, ?_⟩
      · ext p
        simp only [Set.mem_inter_iff, hl.mem_vertexSet_split_iff, vertexSet_leaf,
          Set.mem_insert_iff, Set.mem_singleton_iff, endNode_split]
        constructor
        · rintro ⟨_, rfl | rfl⟩
          · rfl
          · exfalso
            rename_i hp
            rcases hp with hinner | hst | hen
            · exact ((mem_innerVertices_iff l l.endNode).mp hinner).2.2 rfl
            · exact hl.startNode_ne_endNode (Prod.ext_iff.mp hst).1.symm
            · exact Bool.noConfusion (Prod.ext_iff.mp hen).2
        · intro hp
          rw [hp]
          exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
      · rw [Set.disjoint_left]
        intro a ha hm
        rw [hl.mem_arrowSet_split_iff] at ha
        simp only [arrowSet_leaf, Set.mem_singleton_iff] at hm
        subst hm
        rcases ha with ⟨u, v, e, _, heq⟩ | ⟨m, hm, heq⟩
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
        · have hml : m = l.endNode := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1.symm
          exact ((mem_innerVertices_iff l m).mp hm).2.2 hml
    refine ⟨hmid, hwf_r, by simp [ht.endNode_eq_startNode], ?_, ?_⟩
    · ext p
      simp only [Set.mem_inter_iff, vertexSet_series, vertexSet_leaf, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, hl.mem_vertexSet_split_iff,
        hr.mem_vertexSet_split_iff, endNode_series, endNode_leaf]
      constructor
      · rintro ⟨hp1 | (rfl | rfl), hp2⟩
        · have hp1v : p.1 ∈ l.vertexSet := by
            rcases hp1 with h1 | rfl | rfl
            · exact (mem_innerVertices_iff l p.1).mp h1 |>.1
            · exact hl.startNode_mem
            · exact hl.endNode_mem
          have hp2v : p.1 ∈ r.vertexSet := by
            rcases hp2 with h2 | rfl | rfl
            · exact (mem_innerVertices_iff r p.1).mp h2 |>.1
            · exact hr.startNode_mem
            · exact hr.endNode_mem
          have hinter : p.1 ∈ l.vertexSet ∩ r.vertexSet := ⟨hp1v, hp2v⟩
          rw [ht.inter_vertexSet_series, Set.mem_singleton_iff] at hinter
          rcases hp2 with h2 | h2s | h2e
          · exact absurd (hinter.trans ht.endNode_eq_startNode)
              ((mem_innerVertices_iff r p.1).mp h2).2.1
          · rw [h2s, ht.endNode_eq_startNode]
          · exact absurd (hinter.symm.trans (Prod.ext_iff.mp h2e).1)
              (ht.endNode_eq_startNode ▸ hr.startNode_ne_endNode)
        · rcases hp2 with h2 | h2s | h2e
          · exact absurd ht.endNode_eq_startNode ((mem_innerVertices_iff r l.endNode).mp h2).2.1
          · exact absurd (Prod.ext_iff.mp h2s).2 Bool.false_ne_true
          · exact absurd ((Prod.ext_iff.mp h2e).1.symm.trans ht.endNode_eq_startNode)
              hr.startNode_ne_endNode.symm
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl (by simp [ht.endNode_eq_startNode]))⟩
    · rw [Set.disjoint_left]
      intro a ha1 ha2
      rw [arrowSet_series, arrowSet_leaf, Set.mem_union, Set.mem_singleton_iff,
        hl.mem_arrowSet_split_iff] at ha1
      rw [hr.mem_arrowSet_split_iff] at ha2
      rcases ha1 with (⟨u1, v1, e1, h1, rfl⟩ | ⟨m1, hm1, rfl⟩) | rfl
      · rcases ha2 with ⟨u2, v2, e2, h2, heq⟩ | ⟨m2, hm2, heq⟩
        · have hu : u1 = u2 := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1
          have hv : v1 = v2 :=
            (Prod.ext_iff.mp (congrArg (fun x : Σ x y, TauCeti.SplitHom Q x y ↦ x.2.1) heq)).1
          subst hu hv
          have horig : TauCeti.SplitHom.original e1 = TauCeti.SplitHom.original e2 :=
            eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)).2
          have heq_e := original_inj horig
          subst heq_e
          exact Set.disjoint_left.mp ht.disjoint_arrowSet_series h1 h2
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
      · rcases ha2 with ⟨u2, v2, e2, _, heq⟩ | ⟨m2, hm2, heq⟩
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
        · have hm : m1 = m2 := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1
          subst hm
          exact Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_series hm1
            ((mem_innerVertices_iff r m1).mp hm2).1
      · rcases ha2 with ⟨u2, v2, e2, _, heq⟩ | ⟨m2, hm2, heq⟩
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
        · have hm : l.endNode = m2 := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1
          exact ((mem_innerVertices_iff r m2).mp hm2).2.1
            (hm.symm.trans ht.endNode_eq_startNode)
  | parallel l r ihl ihr =>
    have hl := ht.left_of_parallel
    have hr := ht.right_of_parallel
    refine ⟨ihl hl, ihr hr, by simp [ht.startNode_eq_parallel], by simp [ht.endNode_eq_parallel],
      ?_, ?_⟩
    · ext p
      simp only [Set.mem_inter_iff, hl.mem_vertexSet_split_iff, hr.mem_vertexSet_split_iff,
        startNode_split, endNode_split, Set.mem_insert_iff, Set.mem_singleton_iff,
        ht.startNode_eq_parallel, ht.endNode_eq_parallel]
      constructor
      · rintro ⟨hp1, hp2⟩
        rcases hp1 with h1 | rfl | rfl
        · rcases hp2 with h2 | hp2s | hp2e
          · exfalso
            exact Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_parallel h1
              ((mem_innerVertices_iff r p.1).mp h2).1
          · exact Or.inl hp2s
          · exact Or.inr hp2e
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · rw [Set.disjoint_left]
      intro a ha1 ha2
      rw [hl.mem_arrowSet_split_iff] at ha1
      rw [hr.mem_arrowSet_split_iff] at ha2
      rcases ha1 with ⟨u1, v1, e1, h1, rfl⟩ | ⟨m1, hm1, rfl⟩
      · rcases ha2 with ⟨u2, v2, e2, h2, heq⟩ | ⟨m2, hm2, heq⟩
        · have hu : u1 = u2 := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1
          have hv : v1 = v2 :=
            (Prod.ext_iff.mp (congrArg (fun x : Σ x y, TauCeti.SplitHom Q x y ↦ x.2.1) heq)).1
          subst hu hv
          have horig : TauCeti.SplitHom.original e1 = TauCeti.SplitHom.original e2 :=
            eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)).2
          have heq_e := original_inj horig
          subst heq_e
          exact Set.disjoint_left.mp ht.disjoint_arrowSet_parallel h1 h2
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
      · rcases ha2 with ⟨u2, v2, e2, _, heq⟩ | ⟨m2, hm2, heq⟩
        · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
        · have hm : m1 = m2 := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1
          subst hm
          exact Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_parallel hm1
            ((mem_innerVertices_iff r m1).mp hm2).1

public theorem IsWellFormed.splitFull {t : SPTree V Q} (ht : t.IsWellFormed) :
    t.splitFull.IsWellFormed := by
  have hwf_s := ht.split
  have hwf_right : (series t.split
      (leaf (t.endNode, false) (t.endNode, true)
        (TauCeti.SplitHom.split t.endNode))).IsWellFormed := by
    refine ⟨hwf_s, by simp [isWellFormed_leaf], by simp, ?_, ?_⟩
    · ext p
      simp only [Set.mem_inter_iff, ht.mem_vertexSet_split_iff, vertexSet_leaf,
        Set.mem_insert_iff, Set.mem_singleton_iff, endNode_split]
      constructor
      · rintro ⟨hp1, rfl | rfl⟩
        · rfl
        · exfalso
          rcases hp1 with h1 | h1s | h1e
          · exact ((mem_innerVertices_iff t t.endNode).mp h1).2.2 rfl
          · exact ht.startNode_ne_endNode (Prod.ext_iff.mp h1s).1.symm
          · exact Bool.noConfusion (Prod.ext_iff.mp h1e).2
      · intro hp; rw [hp]; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    · rw [Set.disjoint_left]
      intro a ha1 ha2
      rw [ht.mem_arrowSet_split_iff] at ha1
      simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha2
      subst ha2
      rcases ha1 with ⟨u, v, e, _, heq⟩ | ⟨m, hm, heq⟩
      · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
      · have hm_eq : m = t.endNode := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1.symm
        exact ((mem_innerVertices_iff t m).mp hm).2.2 hm_eq
  refine ⟨by simp [isWellFormed_leaf], hwf_right, by simp, ?_, ?_⟩
  · ext p
    simp only [Set.mem_inter_iff, vertexSet_leaf, vertexSet_series, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, ht.mem_vertexSet_split_iff, endNode_leaf]
    constructor
    · rintro ⟨rfl | rfl, hp2⟩
      · exfalso
        rcases hp2 with (h2 | h2s | h2e) | (h2a | h2b)
        · exact ((mem_innerVertices_iff t t.startNode).mp h2).2.1 rfl
        · exact Bool.noConfusion (Prod.ext_iff.mp h2s).2
        · exact ht.startNode_ne_endNode (Prod.ext_iff.mp h2e).1
        · exact ht.startNode_ne_endNode (Prod.ext_iff.mp h2a).1
        · exact Bool.noConfusion (Prod.ext_iff.mp h2b).2
      · rfl
    · intro hp; rw [hp]; exact ⟨Or.inr rfl, Or.inl (Or.inr (Or.inl rfl))⟩
  · rw [Set.disjoint_left]
    intro a ha1 ha2
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha1
    subst ha1
    rw [arrowSet_series, arrowSet_leaf, Set.mem_union, Set.mem_singleton_iff,
      ht.mem_arrowSet_split_iff] at ha2
    rcases ha2 with (⟨u, v, e, _, heq⟩ | ⟨m, hm, heq⟩) | heq
    · exact Bool.noConfusion (Prod.ext_iff.mp (congrArg Sigma.fst heq)).2
    · have hm_eq : m = t.startNode := (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1.symm
      exact ((mem_innerVertices_iff t m).mp hm).2.1 hm_eq
    · exact ht.startNode_ne_endNode (Prod.ext_iff.mp (congrArg Sigma.fst heq)).1

public theorem IsSPDecompFor.splitFull {T : SPTree V Q} {u₀ v₀ : V}
    (hT : T.IsSPDecompFor u₀ v₀) :
    T.splitFull.IsSPDecompFor (u₀, false) (v₀, true) := by
  rcases hT with ⟨ht, rfl, rfl, hv, ha⟩
  have hinner : ∀ x : V, x ∈ T.innerVertices ↔ x ≠ T.startNode ∧ x ≠ T.endNode := fun x ↦ by
    simp [mem_innerVertices_iff, hv]
  refine ⟨ht.splitFull, rfl, rfl, ?_, ?_⟩
  · ext ⟨x, b⟩
    simp only [vertexSet_splitFull, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      ht.mem_vertexSet_split_iff, Set.mem_univ, iff_true]
    by_cases hx1 : x = T.startNode
    · subst hx1; cases b
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · by_cases hx2 : x = T.endNode
      · subst hx2; cases b
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inl ((hinner x).mpr ⟨hx1, hx2⟩)))
  · ext ⟨⟨x, bx⟩, ⟨y, by_⟩, e⟩
    simp only [arrowSet_splitFull, Set.mem_union, Set.mem_singleton_iff,
      ht.mem_arrowSet_split_iff, Set.mem_univ, iff_true]
    cases bx <;> cases by_
    · exact PEmpty.elim e
    · have hxy : x = y := e.2
      subst hxy
      by_cases hx1 : x = T.startNode
      · subst hx1
        have he_sub : e = TauCeti.SplitHom.split T.startNode := Subsingleton.elim _ _
        subst he_sub; exact Or.inl rfl
      · by_cases hx2 : x = T.endNode
        · subst hx2
          have he_sub : e = TauCeti.SplitHom.split T.endNode := Subsingleton.elim _ _
          subst he_sub; exact Or.inr (Or.inr rfl)
        · refine Or.inr (Or.inl (Or.inr ⟨x, (hinner x).mpr ⟨hx1, hx2⟩, ?_⟩))
          have he_sub : e = TauCeti.SplitHom.split x := Subsingleton.elim _ _
          subst he_sub; rfl
    · obtain ⟨e', rfl⟩ := TauCeti.SplitHom.exists_original e
      exact Or.inr (Or.inl (Or.inl ⟨x, y, e', ha ▸ Set.mem_univ _, rfl⟩))
    · exact PEmpty.elim e

theorem exists_pos_splitFull_of_isPos {t : SPTree V Q} {p : List Bool} (hp : t.IsPos p) :
    ∃ p', t.splitFull.IsPos p' ∧ (t.splitFull.node p').startNode = ((t.node p).startNode, true) ∧
      (t.splitFull.node p').endNode = ((t.node p).endNode, false) := by
  have helper : ∀ (u : SPTree V Q) (q : List Bool), u.IsPos q →
      ∃ q', u.split.IsPos q' ∧ u.split.node q' = (u.node q).split := by
    intro u q hq
    induction q generalizing u with
    | nil => exact ⟨[], isPos_nil _, by simp⟩
    | cons b q ih =>
      cases u with
      | leaf _ _ _ => simp at hq
      | series l r =>
        cases b
        · obtain ⟨q', hq', hnode⟩ := ih l hq
          refine ⟨false :: false :: q', ?_, ?_⟩
          · simp [split, hq']
          · simp [split, hq', hnode, node_series_false l r q hq]
        · obtain ⟨q', hq', hnode⟩ := ih r hq
          refine ⟨true :: q', ?_, ?_⟩
          · simp [split, hq']
          · simp [split, hq', hnode, node_series_true l r q hq]
      | parallel l r =>
        cases b
        · obtain ⟨q', hq', hnode⟩ := ih l hq
          refine ⟨false :: q', ?_, ?_⟩
          · simp [split, hq']
          · simp [split, hq', hnode, node_parallel_false l r q hq]
        · obtain ⟨q', hq', hnode⟩ := ih r hq
          refine ⟨true :: q', ?_, ?_⟩
          · simp [split, hq']
          · simp [split, hq', hnode, node_parallel_true l r q hq]
  obtain ⟨p', hp', hnode⟩ := helper t p hp
  refine ⟨true :: false :: p', ?_, ?_, ?_⟩
  · simp [splitFull_def, hp']
  · simp [splitFull_def, hp', hnode]
  · simp [splitFull_def, hp', hnode]

end VertexSplitting

end SPTree

end Combinatorics.Network
