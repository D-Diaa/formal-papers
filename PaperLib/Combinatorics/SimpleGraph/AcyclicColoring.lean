/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.StarColoring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Acyclic Graph Colorings and Two-Colored Tree Structure

This module introduces two-colored induced subgraphs and acyclic vertex colorings of simple
graphs (Grünbaum 1973; Coleman and Cai 1986; Gebremedhin, Manne, and Pothen 2005), together with
structural characterizations of finite star trees via leaf counts and unique hubs and the
structural bridge from star colorings (`SimpleGraph.IsStarColoring`) to acyclic colorings.

## Main declarations

* `SimpleGraph.bicoloredSet`: the vertex set `{v | φ v = c₁ ∨ φ v = c₂}` of two color classes.
* `SimpleGraph.bicoloredInduce`: the subgraph of `G` induced by two color classes.
* `SimpleGraph.IsAcyclicColoring`: a proper vertex coloring whose every two-colored induced
  subgraph is acyclic (a forest).
* `SimpleGraph.isAcyclicColoring_iff_forall_cycle_not_bicolored`: equivalence between acyclic
  colorings and proper colorings with no two-colored cycle (every cycle uses at least three
  distinct colors).
* `SimpleGraph.IsAcyclicColoring.isTree_component`: every connected component of a two-colored
  induced subgraph under an acyclic coloring is a tree.
* `SimpleGraph.IsStar.existsUnique_center_of_three_le`: a star graph on at least three vertices
  has a unique center (hub), which has degree at least two while every other vertex has degree one.
* `SimpleGraph.IsTree.isStar_iff_card_leaves_ge`: a finite tree on `n ≥ 2` vertices is a star
  graph if and only if it has at least `n - 1` leaves (vertices of degree one).
* `SimpleGraph.isStarColoring_iff_forall_four_path_not_bicolored`: characterization of star
  colorings via forbidding bicolored four-vertex paths.
* `SimpleGraph.IsStarColoring.isAcyclicColoring`: every star coloring is an acyclic coloring.
* `SimpleGraph.isStarColoring_iff_bicolored_components_isStar`: a proper coloring is a star
  coloring iff every connected component of every two-colored induced subgraph is a star.
* `SimpleGraph.IsStarColoring.comp_injective` and
  `SimpleGraph.isAcyclicColoring_and_not_isStarColoring_pathGraph_four_mod_two`: injective color
  relabeling and separating witness on `pathGraph 4`.
-/

public section

namespace SimpleGraph

variable {V W α β : Type*}

section Bicolored

/-- The set of vertices whose color under `φ` is either `c₁` or `c₂`. -/
def bicoloredSet (φ : V → α) (c₁ c₂ : α) : Set V :=
  {v : V | φ v = c₁ ∨ φ v = c₂}

lemma bicoloredSet_def (φ : V → α) (c₁ c₂ : α) :
    bicoloredSet φ c₁ c₂ = {v : V | φ v = c₁ ∨ φ v = c₂} := by rfl

@[simp, grind =]
lemma mem_bicoloredSet_iff {φ : V → α} {c₁ c₂ : α} {v : V} :
    v ∈ bicoloredSet φ c₁ c₂ ↔ φ v = c₁ ∨ φ v = c₂ := by rfl

theorem bicoloredSet_comm (φ : V → α) (c₁ c₂ : α) :
    bicoloredSet φ c₁ c₂ = bicoloredSet φ c₂ c₁ := by
  ext v
  simp [or_comm]

/-- The subgraph of `G` induced on vertices receiving color `c₁` or `c₂` under `φ`. -/
def bicoloredInduce (G : SimpleGraph V) (φ : V → α) (c₁ c₂ : α) :
    SimpleGraph (bicoloredSet φ c₁ c₂) :=
  G.induce (bicoloredSet φ c₁ c₂)

lemma bicoloredInduce_def (G : SimpleGraph V) (φ : V → α) (c₁ c₂ : α) :
    G.bicoloredInduce φ c₁ c₂ = G.induce (bicoloredSet φ c₁ c₂) := by rfl

@[simp, grind =]
lemma bicoloredInduce_adj {G : SimpleGraph V} {φ : V → α} {c₁ c₂ : α}
    {u v : bicoloredSet φ c₁ c₂} :
    (G.bicoloredInduce φ c₁ c₂).Adj u v ↔ G.Adj u.1 v.1 := by rfl

/-- The canonical graph embedding of `G.bicoloredInduce φ c₁ c₂` into `G`. -/
def bicoloredInduceEmb (G : SimpleGraph V) (φ : V → α) (c₁ c₂ : α) :
    G.bicoloredInduce φ c₁ c₂ ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma bicoloredInduceEmb_apply {G : SimpleGraph V} {φ : V → α} {c₁ c₂ : α}
    (u : bicoloredSet φ c₁ c₂) :
    G.bicoloredInduceEmb φ c₁ c₂ u = u.1 := by rfl

end Bicolored

section AcyclicColoring

/-- A vertex coloring `φ : V → α` of a simple graph `G` is an *acyclic coloring* if adjacent
vertices receive distinct colors and every two-colored induced subgraph is acyclic (a forest). -/
def IsAcyclicColoring (G : SimpleGraph V) (φ : V → α) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧ ∀ c₁ c₂ : α, (G.bicoloredInduce φ c₁ c₂).IsAcyclic

lemma isAcyclicColoring_def (G : SimpleGraph V) (φ : V → α) :
    G.IsAcyclicColoring φ =
      ((∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧
        ∀ c₁ c₂ : α, (G.bicoloredInduce φ c₁ c₂).IsAcyclic) := by rfl

@[simp, grind =]
lemma isAcyclicColoring_iff (G : SimpleGraph V) (φ : V → α) :
    G.IsAcyclicColoring φ ↔
      (∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧
        ∀ c₁ c₂ : α, (G.bicoloredInduce φ c₁ c₂).IsAcyclic := by rfl

/-- An acyclic coloring assigns distinct colors to adjacent vertices. -/
theorem IsAcyclicColoring.adj_ne {G : SimpleGraph V} {φ : V → α}
    (h : G.IsAcyclicColoring φ) ⦃u v : V⦄ (hadj : G.Adj u v) : φ u ≠ φ v :=
  h.1 hadj

/-- Every two-colored induced subgraph of an acyclic coloring is acyclic. -/
theorem IsAcyclicColoring.isAcyclic_bicoloredInduce {G : SimpleGraph V} {φ : V → α}
    (h : G.IsAcyclicColoring φ) (c₁ c₂ : α) : (G.bicoloredInduce φ c₁ c₂).IsAcyclic :=
  h.2 c₁ c₂

/-- Lift a walk whose vertices all lie in `s` into the induced subgraph `G.induce s`. -/
private def liftWalkInduce {G : SimpleGraph V} {s : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s),
      (G.induce s).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, @Walk.cons _ _ _ v' _ h p, hp =>
      @Walk.cons _ (G.induce s) ⟨u, hp u (Walk.start_mem_support _)⟩
        ⟨v', hp v' (List.mem_cons_of_mem u p.start_mem_support)⟩ _
        h (liftWalkInduce p (fun w hw ↦ hp w (List.mem_cons_of_mem u hw)))

private lemma liftWalkInduce_map {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (liftWalkInduce p hp).map (Embedding.induce (G := G) s).toHom = p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change Walk.cons h ((liftWalkInduce p _).map (Embedding.induce (G := G) s).toHom) =
      Walk.cons h p
    exact congrArg (Walk.cons h) (ih _)

private lemma liftWalkInduce_isCycle {G : SimpleGraph V} {s : Set V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) (hs : ∀ w ∈ p.support, w ∈ s) :
    (liftWalkInduce p hs).IsCycle := by
  let q := liftWalkInduce p hs
  have hmap : q.map (Embedding.induce (G := G) s).toHom = p := liftWalkInduce_map p hs
  have hsupp : q.support.map (Embedding.induce (G := G) s).toHom = p.support := by
    rw [← Walk.support_map]
    exact congrArg Walk.support hmap
  have hne : q ≠ .nil := by
    intro hq
    apply hp.ne_nil
    rw [← hmap, hq]
    rfl
  have hnd : q.support.tail.Nodup := by
    have htail : q.support.tail.map (Embedding.induce (G := G) s).toHom = p.support.tail := by
      rw [← hsupp, List.map_tail]
    exact List.Nodup.of_map _ (htail ▸ hp.support_nodup)
  have htrail : q.IsTrail := by
    rw [Walk.isTrail_def]
    have hedges : q.edges.map (Sym2.map (Embedding.induce (G := G) s).toHom) = p.edges := by
      rw [← Walk.edges_map]
      exact congrArg Walk.edges hmap
    exact List.Nodup.of_map _ (hedges ▸ hp.edges_nodup)
  exact ⟨⟨htrail, hne⟩, hnd⟩

/-- An acyclic coloring is equivalently a proper vertex coloring in which no cycle of `G` uses at
most two colors. -/
theorem isAcyclicColoring_iff_forall_cycle_not_bicolored {G : SimpleGraph V} {φ : V → α} :
    G.IsAcyclicColoring φ ↔
      (∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧
        ∀ (c₁ c₂ : α) ⦃v : V⦄ (p : G.Walk v v), p.IsCycle →
          ∃ w ∈ p.support, φ w ≠ c₁ ∧ φ w ≠ c₂ := by
  constructor
  · intro h
    refine ⟨h.1, fun c₁ c₂ v p hp ↦ ?_⟩
    by_contra hbi
    push Not at hbi
    have hs : ∀ w ∈ p.support, w ∈ bicoloredSet φ c₁ c₂ := fun w hw ↦ by
      rw [mem_bicoloredSet_iff]
      by_cases h1 : φ w = c₁
      · exact Or.inl h1
      · exact Or.inr (hbi w hw h1)
    exact h.2 c₁ c₂ (liftWalkInduce p hs) (liftWalkInduce_isCycle hp hs)
  · rintro ⟨hprop, hcyc⟩
    refine ⟨hprop, fun c₁ c₂ v q hq ↦ ?_⟩
    let emb := G.bicoloredInduceEmb φ c₁ c₂
    have hmap_cyc : (q.map emb.toHom).IsCycle := Walk.IsCycle.map emb.injective hq
    obtain ⟨w, hw, hw1, hw2⟩ := hcyc c₁ c₂ _ hmap_cyc
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := hw
    rcases hx with h1 | h2
    · exact hw1 h1
    · exact hw2 h2

/-- Under an acyclic coloring, every cycle contains vertices of at least three distinct colors. -/
theorem IsAcyclicColoring.exists_three_colors_of_isCycle {G : SimpleGraph V} {φ : V → α}
    (h : G.IsAcyclicColoring φ) ⦃v : V⦄ {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ u ∈ p.support, ∃ w ∈ p.support, ∃ x ∈ p.support,
      φ u ≠ φ w ∧ φ w ≠ φ x ∧ φ u ≠ φ x := by
  cases p with
  | nil => exact False.elim (hp.ne_nil rfl)
  | cons hadj p' =>
    have hv : v ∈ (Walk.cons hadj p').support := Walk.start_mem_support _
    have hsnd : _ ∈ (Walk.cons hadj p').support :=
      List.mem_cons_of_mem v p'.start_mem_support
    have hne1 : φ v ≠ φ _ := h.1 hadj
    obtain ⟨x, hx, hx1, hx2⟩ :=
      (isAcyclicColoring_iff_forall_cycle_not_bicolored.mp h).2 (φ v) (φ _) _ hp
    exact ⟨v, hv, _, hsnd, x, hx, hne1, Ne.symm hx2, Ne.symm hx1⟩

/-- Every connected component of an acyclic graph induces a tree on its support. -/
theorem IsAcyclic.isTree_induce_component {G : SimpleGraph V} (hG : G.IsAcyclic)
    (C : G.ConnectedComponent) : (G.induce C.supp).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    refine @Connected.mk _ (G.induce C.supp) (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_) ⟨⟨v₀, hv₀⟩⟩
    have hreach : G.Reachable u v := by
      rw [ConnectedComponent.mem_supp_iff] at hu hv
      exact ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨p⟩ := hreach
    refine ⟨liftWalkInduce p fun w hw ↦ ?_⟩
    rw [ConnectedComponent.mem_supp_iff] at hu ⊢
    have hrw : G.Reachable u w := (p.takeUntil w hw).reachable
    exact (ConnectedComponent.sound hrw).symm.trans hu
  · intro ⟨v, hv⟩ q hq
    exact hG (q.map (Embedding.induce (G := G) C.supp).toHom)
      (Walk.IsCycle.map (Embedding.induce (G := G) C.supp).injective hq)

/-- Every connected component of a two-colored induced subgraph under an acyclic coloring is a
tree. -/
theorem IsAcyclicColoring.isTree_component {G : SimpleGraph V} {φ : V → α}
    (h : G.IsAcyclicColoring φ) (c₁ c₂ : α)
    (C : (G.bicoloredInduce φ c₁ c₂).ConnectedComponent) :
    ((G.bicoloredInduce φ c₁ c₂).induce C.supp).IsTree :=
  (h.2 c₁ c₂).isTree_induce_component C

/-- Acyclic colorings are preserved when passing to a subgraph. -/
theorem IsAcyclicColoring.mono {G H : SimpleGraph V} {φ : V → α}
    (hGH : G ≤ H) (hH : H.IsAcyclicColoring φ) : G.IsAcyclicColoring φ := by
  refine ⟨fun u v hadj ↦ hH.1 (hGH hadj), fun c₁ c₂ v q hq ↦ ?_⟩
  have hle : G.bicoloredInduce φ c₁ c₂ ≤ H.bicoloredInduce φ c₁ c₂ :=
    fun _ _ hadj ↦ hGH hadj
  exact hH.2 c₁ c₂ (q.mapLe hle) (Walk.IsCycle.mapLe hle hq)

/-- Post-composing an acyclic coloring with an injective color map yields an acyclic coloring. -/
theorem IsAcyclicColoring.comp_injective {G : SimpleGraph V} {φ : V → α} {f : α → β}
    (h : G.IsAcyclicColoring φ) (hf : Function.Injective f) :
    G.IsAcyclicColoring (f ∘ φ) := by
  rw [isAcyclicColoring_iff_forall_cycle_not_bicolored] at h ⊢
  refine ⟨fun u v hadj hfeq ↦ h.1 hadj (hf hfeq), fun d₁ d₂ v p hp ↦ ?_⟩
  by_cases he1 : ∃ c₁, f c₁ = d₁
  · obtain ⟨c₁, rfl⟩ := he1
    by_cases he2 : ∃ c₂, f c₂ = d₂
    · obtain ⟨c₂, rfl⟩ := he2
      obtain ⟨w, hw, hw1, hw2⟩ := h.2 c₁ c₂ p hp
      exact ⟨w, hw, fun heq ↦ hw1 (hf heq), fun heq ↦ hw2 (hf heq)⟩
    · obtain ⟨u, hu, w, hw, _, _, hne1, _, _⟩ :=
        (isAcyclicColoring_iff_forall_cycle_not_bicolored.mpr h).exists_three_colors_of_isCycle hp
      by_cases hu1 : φ u = c₁
      · exact ⟨w, hw, fun heq ↦ hne1 (hu1.trans (hf heq).symm),
          fun heq ↦ he2 ⟨φ w, heq⟩⟩
      · exact ⟨u, hu, fun heq ↦ hu1 (hf heq), fun heq ↦ he2 ⟨φ u, heq⟩⟩
  · by_cases he2 : ∃ c₂, f c₂ = d₂
    · obtain ⟨c₂, rfl⟩ := he2
      obtain ⟨u, hu, w, hw, _, _, hne1, _, _⟩ :=
        (isAcyclicColoring_iff_forall_cycle_not_bicolored.mpr h).exists_three_colors_of_isCycle hp
      by_cases hu2 : φ u = c₂
      · exact ⟨w, hw, fun heq ↦ he1 ⟨φ w, heq⟩,
          fun heq ↦ hne1 (hu2.trans (hf heq).symm)⟩
      · exact ⟨u, hu, fun heq ↦ he1 ⟨φ u, heq⟩, fun heq ↦ hu2 (hf heq)⟩
    · exact ⟨v, p.start_mem_support, fun heq ↦ he1 ⟨φ v, heq⟩, fun heq ↦ he2 ⟨φ v, heq⟩⟩

/-- Transport of acyclic colorings along a graph isomorphism. -/
theorem Iso.isAcyclicColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (φ : W → α) :
    G.IsAcyclicColoring (φ ∘ e) ↔ H.IsAcyclicColoring φ := by
  rw [isAcyclicColoring_iff_forall_cycle_not_bicolored,
    isAcyclicColoring_iff_forall_cycle_not_bicolored]
  constructor
  · rintro ⟨hprop, hcyc⟩
    refine ⟨fun u v hadj ↦ ?_, fun c₁ c₂ v p hp ↦ ?_⟩
    · have h' : G.Adj (e.symm u) (e.symm v) := by simpa using e.symm.map_adj_iff.mpr hadj
      simpa using hprop h'
    · let q := p.map e.symm.toHom
      have hq : q.IsCycle := Walk.IsCycle.map e.symm.injective hp
      obtain ⟨w, hw, hw1, hw2⟩ := hcyc c₁ c₂ q hq
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x, hx, by simpa using hw1, by simpa using hw2⟩
  · rintro ⟨hprop, hcyc⟩
    refine ⟨fun u v hadj ↦ hprop (e.map_adj_iff.mpr hadj), fun c₁ c₂ v p hp ↦ ?_⟩
    let q := p.map e.toHom
    have hq : q.IsCycle := Walk.IsCycle.map e.injective hp
    obtain ⟨w, hw, hw1, hw2⟩ := hcyc c₁ c₂ q hq
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hx, hw1, hw2⟩

end AcyclicColoring

section StarLeaves

/-- A star graph on at least three vertices has a unique center vertex, which is adjacent to every
other vertex. -/
theorem IsStar.existsUnique_center_of_three_le {G : SimpleGraph V} (hG : G.IsStar)
    (h3 : ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w) :
    ∃! c : V, ∀ v : V, v ≠ c → G.Adj c v := by
  obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp hG
  refine ⟨c, fun v hv ↦ (hc c v).mpr ⟨hv.symm, Or.inl rfl⟩, fun c' hc' ↦ ?_⟩
  by_contra hne
  obtain ⟨u, v, w, huv, hvw, huw⟩ := h3
  have hex : ∃ x : V, x ≠ c ∧ x ≠ c' := by
    by_cases huc : u = c
    · subst huc
      by_cases hvc' : v = c'
      · subst hvc'; exact ⟨w, huw.symm, hvw.symm⟩
      · exact ⟨v, huv.symm, hvc'⟩
    · by_cases huc' : u = c'
      · subst huc'
        by_cases hvc : v = c
        · subst hvc; exact ⟨w, hvw.symm, huw.symm⟩
        · exact ⟨v, hvc, huv.symm⟩
      · exact ⟨u, huc, huc'⟩
  obtain ⟨x, hxc, hxc'⟩ := hex
  have hadj : G.Adj c' x := hc' x hxc'
  have hdisj := ((hc c' x).mp hadj).2
  rcases hdisj with h1 | h2
  · exact hne h1
  · exact hxc h2

/-- Every non-center vertex of a finite star graph has degree one. -/
theorem IsStar.degree_eq_one_of_ne_center [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c v : V} (hc : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x = c ∨ y = c)) (hv : v ≠ c) :
    G.degree v = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨c, (hc v c).mpr ⟨hv, Or.inr rfl⟩, fun w hw ↦ ?_⟩
  rcases ((hc v w).mp hw).2 with rfl | rfl
  · exact False.elim (hv rfl)
  · rfl

/-- The center vertex of a finite star graph has degree `Fintype.card V - 1`. -/
theorem IsStar.degree_center [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V} (hc : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x = c ∨ y = c)) :
    G.degree c = Fintype.card V - 1 := by
  classical
  have hnf : G.neighborFinset c = Finset.univ.erase c := by
    ext v
    simp [mem_neighborFinset, hc, ne_comm]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ]

/-- **Leaf-count characterization of finite star trees.** A finite tree `T` on `n ≥ 2` vertices is
a star graph if and only if at least `n - 1` vertices have degree one. -/
theorem IsTree.isStar_iff_card_leaves_ge [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V) :
    T.IsStar ↔ Fintype.card V - 1 ≤ (Finset.univ.filter fun v : V ↦ T.degree v = 1).card := by
  classical
  constructor
  · intro hS
    obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp hS
    have hsub : Finset.univ.erase c ⊆ Finset.univ.filter fun v : V ↦ T.degree v = 1 := by
      intro v hv
      rw [Finset.mem_erase] at hv
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ v, IsStar.degree_eq_one_of_ne_center hc hv.1⟩
    calc Fintype.card V - 1
        = (Finset.univ.erase c).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      _ ≤ (Finset.univ.filter fun v : V ↦ T.degree v = 1).card := Finset.card_le_card hsub
  · intro hleaves
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let L := Finset.univ.filter fun v : V ↦ T.degree v = 1
    let N := Finset.univ.filter fun v : V ↦ T.degree v ≠ 1
    have hL : Fintype.card V - 1 ≤ L.card := hleaves
    have hdisj : Disjoint L N := by
      rw [Finset.disjoint_left]
      intro v hvL hvN
      exact (Finset.mem_filter.mp hvN).2 (Finset.mem_filter.mp hvL).2
    have hunion : L ∪ N = Finset.univ := by
      ext v
      simp [L, N, em]
    have hcard_eq : L.card + N.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    by_cases hN : N.card = 0
    · -- Every vertex has degree 1, so `n = ∑ deg = 2(n - 1)`, forcing `n = 2`.
      have hall1 : ∀ v : V, T.degree v = 1 := fun v ↦ by
        by_contra hne
        have hmem : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        exact absurd (Finset.card_pos.mpr ⟨v, hmem⟩) (by omega)
      have hsum : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have he := hT.card_edgeFinset
        omega
      have hsum1 : ∑ v : V, T.degree v = Fintype.card V := by
        simp [hall1]
      have hn2 : Fintype.card V = 2 := by omega
      obtain ⟨c⟩ := hT.connected.nonempty
      rw [isStar_iff_exists_center_adj_iff]
      refine ⟨c, fun u v ↦ ?_⟩
      obtain ⟨w, hcw, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (hall1 c)
      have hpair : ∀ x : V, x = c ∨ x = w := fun x ↦ by
        have hsub : ({c, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hcard2 : ({c, w} : Finset V).card = 2 := Finset.card_pair hcw.ne
        have heq : ({c, w} : Finset V) = Finset.univ :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hn2, hcard2])
        have hx : x ∈ ({c, w} : Finset V) := heq ▸ Finset.mem_univ x
        simpa using hx
      constructor
      · intro hadj
        refine ⟨hadj.ne, ?_⟩
        rcases hpair u with rfl | rfl
        · exact Or.inl rfl
        · rcases hpair v with rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (hadj.ne rfl)
      · rintro ⟨hne, rfl | rfl⟩
        · rcases hpair v with rfl | rfl
          · exact False.elim (hne rfl)
          · exact hcw
        · rcases hpair u with rfl | rfl
          · exact False.elim (hne rfl)
          · exact hcw.symm
    · -- `N.card = 1`: there is a unique non-leaf vertex `c`, which must be adjacent to all leaves.
      have hN1 : N.card = 1 := by omega
      obtain ⟨c, hNc⟩ := Finset.card_eq_one.mp hN1
      have hother1 : ∀ v : V, v ≠ c → T.degree v = 1 := fun v hvc ↦ by
        by_contra hne
        have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        rw [hNc, Finset.mem_singleton] at hvN
        exact hvc hvN
      -- No two leaves can be adjacent, as that would trap the path from `u` to `c`.
      have hno_leaf_edge : ∀ u v : V, u ≠ c → v ≠ c → ¬T.Adj u v := by
        intro u v huc hvc hadj
        obtain ⟨p, hp⟩ := hT.connected.exists_isPath u c
        cases p with
        | nil => exact huc rfl
        | cons h1 q =>
          rename_i w
          have hu1 := degree_eq_one_iff_existsUnique_adj.mp (hother1 u huc)
          have hwv : w = v := hu1.unique h1 hadj
          subst hwv
          cases q with
          | nil => exact hvc rfl
          | cons h2 r =>
            rename_i z
            have hv1 := degree_eq_one_iff_existsUnique_adj.mp (hother1 w hvc)
            have hzu : z = u := hv1.unique h2 hadj.symm
            subst hzu
            have hnd := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (List.mem_cons_of_mem w r.start_mem_support)
      have hadj_c : ∀ v : V, v ≠ c → T.Adj c v := fun v hvc ↦ by
        obtain ⟨w, hvw, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (hother1 v hvc)
        by_cases hwc : w = c
        · exact hwc ▸ hvw.symm
        · exact False.elim (hno_leaf_edge v w hvc hwc hvw)
      exact ⟨hT, c, hadj_c⟩

end StarLeaves

section StarToAcyclicBridge

/-- Under a star coloring, no path on four distinct vertices is bicolored. -/
theorem isStarColoring_iff_forall_four_path_not_bicolored {G : SimpleGraph V} {φ : V → α} :
    G.IsStarColoring φ ↔
      (∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧
        ∀ (c₁ c₂ : α) ⦃q i j p : V⦄, q ≠ i → q ≠ j → q ≠ p → i ≠ j → i ≠ p → j ≠ p →
          G.Adj q i → G.Adj i j → G.Adj j p →
          ¬(q ∈ bicoloredSet φ c₁ c₂ ∧ i ∈ bicoloredSet φ c₁ c₂ ∧
            j ∈ bicoloredSet φ c₁ c₂ ∧ p ∈ bicoloredSet φ c₁ c₂) := by
  constructor
  · intro h
    refine ⟨fun _ _ hadj ↦ h.1 hadj,
      fun c₁ c₂ q i j p _ hqj _ _ hip _ a1 a2 a3 ⟨hq, hi, hj, hp⟩ ↦ ?_⟩
    rw [mem_bicoloredSet_iff] at hq hi hj hp
    have hc1 : φ q ≠ φ i := h.1 a1
    have hc2 : φ i ≠ φ j := h.1 a2
    have hc3 : φ j ≠ φ p := h.1 a3
    have hnot : ¬(φ q = φ j ∧ φ i = φ p) := h.2 hqj hip a1 a2 a3
    rcases hq with hq | hq <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      rcases hp with hp | hp <;> simp_all
  · rintro ⟨hprop, hbi⟩
    refine ⟨hprop, fun q i j p hqj hip a1 a2 a3 ⟨h1, h2⟩ ↦ ?_⟩
    have hqp : q ≠ p := by
      rintro rfl
      exact hprop a1 (h2.symm)
    exact hbi (φ q) (φ i) a1.ne hqj hqp a2.ne hip a3.ne a1 a2 a3
      ⟨Or.inl rfl, Or.inr rfl, Or.inl h1.symm, Or.inr h2.symm⟩

/-- Every star coloring is an acyclic coloring: any bicolored cycle under a proper coloring has
even length at least four and therefore contains a bicolored four-vertex path. -/
theorem IsStarColoring.isAcyclicColoring {G : SimpleGraph V} {φ : V → α}
    (h : G.IsStarColoring φ) : G.IsAcyclicColoring φ := by
  rw [isAcyclicColoring_iff_forall_cycle_not_bicolored]
  refine ⟨fun _ _ hadj ↦ h.1 hadj, fun c₁ c₂ v p hp ↦ ?_⟩
  by_contra hbi
  push Not at hbi
  have hmem : ∀ w ∈ p.support, w ∈ bicoloredSet φ c₁ c₂ := fun w hw ↦ by
    rw [mem_bicoloredSet_iff]
    by_cases h1 : φ w = c₁
    · exact Or.inl h1
    · exact Or.inr (hbi w hw h1)
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hlen4 : 4 ≤ p.length := by
    by_contra hlt
    have hlen_eq : p.length = 3 := by omega
    have a01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    have a12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
    have a23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
    have h30 : p.getVert 3 = p.getVert 0 := by
      rw [← hlen_eq, Walk.getVert_length, Walk.getVert_zero]
    rw [h30] at a23
    have hc01 : φ (p.getVert 0) ≠ φ (p.getVert 1) := h.1 a01
    have hc12 : φ (p.getVert 1) ≠ φ (p.getVert 2) := h.1 a12
    have hc20 : φ (p.getVert 2) ≠ φ (p.getVert 0) := h.1 a23
    have m0 := mem_bicoloredSet_iff.mp (hmem _ (p.getVert_mem_support 0))
    have m1 := mem_bicoloredSet_iff.mp (hmem _ (p.getVert_mem_support 1))
    have m2 := mem_bicoloredSet_iff.mp (hmem _ (p.getVert_mem_support 2))
    rcases m0 with h0 | h0 <;> rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> simp_all
  let v0 := p.getVert 0
  let v1 := p.getVert 1
  let v2 := p.getVert 2
  let v3 := p.getVert 3
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hlen_tail : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support]
    omega
  have hget_tail : ∀ (k : ℕ) (hk : k < p.length),
      p.support.tail[k]'(by omega) = p.getVert (k + 1) :=
    fun k hk ↦ by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hget_zero : p.getVert 0 = p.getVert p.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  have hne_tail : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j →
      p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heq
    have h1 : p.support.tail.get ⟨i, by omega⟩ = p.support.tail.get ⟨j, by omega⟩ := by
      simp only [List.get_eq_getElem]
      rw [hget_tail i hi, hget_tail j hj, heq]
    have hfin := List.nodup_iff_injective_get.mp hnd h1
    exact hij (congrArg Fin.val hfin)
  have h01 : v0 ≠ v1 := by
    change p.getVert 0 ≠ p.getVert 1
    rw [hget_zero]
    have hplen : p.length = (p.length - 1) + 1 := by omega
    rw [hplen]
    exact hne_tail (p.length - 1) 0 (by omega) (by omega) (by omega)
  have h02 : v0 ≠ v2 := by
    change p.getVert 0 ≠ p.getVert 2
    rw [hget_zero]
    have hplen : p.length = (p.length - 1) + 1 := by omega
    rw [hplen]
    exact hne_tail (p.length - 1) 1 (by omega) (by omega) (by omega)
  have h03 : v0 ≠ v3 := by
    change p.getVert 0 ≠ p.getVert 3
    rw [hget_zero]
    have hplen : p.length = (p.length - 1) + 1 := by omega
    rw [hplen]
    exact hne_tail (p.length - 1) 2 (by omega) (by omega) (by omega)
  have h12 : v1 ≠ v2 := hne_tail 0 1 (by omega) (by omega) (by omega)
  have h13 : v1 ≠ v3 := hne_tail 0 2 (by omega) (by omega) (by omega)
  have h23 : v2 ≠ v3 := hne_tail 1 2 (by omega) (by omega) (by omega)
  exact (isStarColoring_iff_forall_four_path_not_bicolored.mp h).2 c₁ c₂
    h01 h02 h03 h12 h13 h23
    (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))
    (p.adj_getVert_succ (by omega))
    ⟨hmem _ (p.getVert_mem_support 0), hmem _ (p.getVert_mem_support 1),
     hmem _ (p.getVert_mem_support 2), hmem _ (p.getVert_mem_support 3)⟩

/-- **Structural characterization of star colorings.** A proper coloring `φ` of `G` is a star
coloring if and only if every connected component of every two-colored induced subgraph
`G.bicoloredInduce φ c₁ c₂` is a star graph (`SimpleGraph.IsStar`). -/
theorem isStarColoring_iff_bicolored_components_isStar {G : SimpleGraph V} {φ : V → α} :
    G.IsStarColoring φ ↔
      (∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v) ∧
        ∀ (c₁ c₂ : α) (C : (G.bicoloredInduce φ c₁ c₂).ConnectedComponent),
          ((G.bicoloredInduce φ c₁ c₂).induce C.supp).IsStar := by
  constructor
  · intro h
    refine ⟨fun _ _ hadj ↦ h.1 hadj, fun c₁ c₂ C ↦ ?_⟩
    let B := G.bicoloredInduce φ c₁ c₂
    let H := B.induce C.supp
    have hT : H.IsTree := h.isAcyclicColoring.isTree_component c₁ c₂ C
    have hno4 : ∀ ⦃q i j p : C.supp⦄, q ≠ i → q ≠ j → q ≠ p → i ≠ j → i ≠ p → j ≠ p →
        H.Adj q i → H.Adj i j → H.Adj j p → False := by
      intro q i j p hqi hqj hqp hij hip hjp a1 a2 a3
      have hne : ∀ {x y : C.supp}, x ≠ y → x.1.1 ≠ y.1.1 :=
        fun hxy heq ↦ hxy (Subtype.ext (Subtype.ext heq))
      exact (isStarColoring_iff_forall_four_path_not_bicolored.mp h).2 c₁ c₂
        (hne hqi) (hne hqj) (hne hqp) (hne hij) (hne hip) (hne hjp)
        (bicoloredInduce_adj.mp a1) (bicoloredInduce_adj.mp a2) (bicoloredInduce_adj.mp a3)
        ⟨q.1.2, i.1.2, j.1.2, p.1.2⟩
    refine ⟨hT, ?_⟩
    obtain ⟨v₀⟩ := hT.connected.nonempty
    by_cases hall : ∀ v : C.supp, v ≠ v₀ → H.Adj v₀ v
    · exact ⟨v₀, hall⟩
    · push Not at hall
      obtain ⟨v₁, hv₁ne, hv₁nadj⟩ := hall
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath v₀ v₁
      cases p with
      | nil => exact False.elim (hv₁ne rfl)
      | cons ha1 q =>
        rename_i b
        cases q with
        | nil => exact False.elim (hv₁nadj ha1)
        | cons ha2 r =>
          rename_i d
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          have hv0d : v₀ ≠ d := by
            intro hEq
            subst hEq
            exact hnd.1 (List.mem_cons_of_mem b r.start_mem_support)
          refine ⟨b, fun x hxb ↦ ?_⟩
          by_contra hnbx
          obtain ⟨s, hs⟩ := hT.connected.exists_isPath b x
          cases s with
          | nil => exact hxb rfl
          | cons hb1 t =>
            rename_i y
            cases t with
            | nil => exact hnbx hb1
            | cons hb2 u =>
              rename_i z
              have hnds := hs.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnds
              have hby : b ≠ y := hb1.ne
              have hyz : y ≠ z := hb2.ne
              have hbz : b ≠ z := by
                intro hEq
                subst hEq
                exact hnds.1 (List.mem_cons_of_mem y u.start_mem_support)
              have hw : ∃ w : C.supp, H.Adj w b ∧ w ≠ y := by
                by_cases hvy : v₀ = y
                · exact ⟨d, ha2.symm, fun hdy ↦ hv0d (hvy.trans hdy.symm)⟩
                · exact ⟨v₀, ha1, hvy⟩
              obtain ⟨w, hwb, hwy⟩ := hw
              have hwz : w ≠ z := by
                intro hEq
                subst hEq
                let cyc : H.Walk w w := Walk.cons hwb (Walk.cons hb1 (Walk.cons hb2 .nil))
                have hcyc : cyc.IsCycle := by
                  refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
                  · rw [Walk.isTrail_def]
                    simp [cyc, hwb.ne, hwb.ne.symm, hby, hwy, hwy.symm]
                  · simp [cyc, hby, hwb.ne.symm, hwy.symm]
                exact hT.isAcyclic cyc hcyc
              exact hno4 hwb.ne hwy hwz hby hbz hyz hwb hb1 hb2
  · rintro ⟨hprop, hcomp⟩
    rw [isStarColoring_iff_forall_four_path_not_bicolored]
    refine ⟨hprop, fun c₁ c₂ q i j p hqi hqj hqp hij hip hjp a1 a2 a3 ⟨hq, hi, hj, hp⟩ ↦ ?_⟩
    let B := G.bicoloredInduce φ c₁ c₂
    let q' : bicoloredSet φ c₁ c₂ := ⟨q, hq⟩
    let i' : bicoloredSet φ c₁ c₂ := ⟨i, hi⟩
    let j' : bicoloredSet φ c₁ c₂ := ⟨j, hj⟩
    let p' : bicoloredSet φ c₁ c₂ := ⟨p, hp⟩
    have b1 : B.Adj q' i' := bicoloredInduce_adj.mpr a1
    have b2 : B.Adj i' j' := bicoloredInduce_adj.mpr a2
    have b3 : B.Adj j' p' := bicoloredInduce_adj.mpr a3
    let C : B.ConnectedComponent := B.connectedComponentMk q'
    have hqC : q' ∈ C.supp := rfl
    have hiC : i' ∈ C.supp := (C.mem_supp_congr_adj b1).mp hqC
    have hjC : j' ∈ C.supp := (C.mem_supp_congr_adj b2).mp hiC
    have hpC : p' ∈ C.supp := (C.mem_supp_congr_adj b3).mp hjC
    obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp (hcomp c₁ c₂ C)
    have h1 := ((hc ⟨q', hqC⟩ ⟨i', hiC⟩).mp b1).2
    have h3 := ((hc ⟨j', hjC⟩ ⟨p', hpC⟩).mp b3).2
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
    · exact hqj (congrArg (fun x : C.supp ↦ x.1.1) (h1.trans h3.symm))
    · exact hqp (congrArg (fun x : C.supp ↦ x.1.1) (h1.trans h3.symm))
    · exact hij (congrArg (fun x : C.supp ↦ x.1.1) (h1.trans h3.symm))
    · exact hip (congrArg (fun x : C.supp ↦ x.1.1) (h1.trans h3.symm))

/-- Post-composing a star coloring with an injective color map yields a star coloring. -/
theorem IsStarColoring.comp_injective {G : SimpleGraph V} {φ : V → α} {f : α → β}
    (h : G.IsStarColoring φ) (hf : Function.Injective f) :
    G.IsStarColoring (f ∘ φ) :=
  ⟨fun _ _ hadj heq ↦ h.1 hadj (hf heq),
   fun _ _ _ _ huw hvx a1 a2 a3 ⟨h1, h2⟩ ↦ h.2 huw hvx a1 a2 a3 ⟨hf h1, hf h2⟩⟩

/-- Separating witness: the alternating 2-coloring of `pathGraph 4` is an acyclic coloring
(since `pathGraph 4` is itself a tree), yet is not a star coloring. -/
theorem isAcyclicColoring_and_not_isStarColoring_pathGraph_four_mod_two :
    (pathGraph 4).IsAcyclicColoring (fun i : Fin 4 ↦ i.val % 2) ∧
      ¬(pathGraph 4).IsStarColoring (fun i : Fin 4 ↦ i.val % 2) := by
  refine ⟨?_, ?_⟩
  · rw [isAcyclicColoring_iff_forall_cycle_not_bicolored]
    refine ⟨fun u v hadj ↦ by rw [pathGraph_adj] at hadj; omega, fun _ _ v p hp ↦ ?_⟩
    exact False.elim ((isTree_pathGraph.mpr (by decide)).isAcyclic p hp)
  · intro hstar
    exact hstar.2 (u := (0 : Fin 4)) (v := (1 : Fin 4)) (w := (2 : Fin 4)) (x := (3 : Fin 4))
      (by decide) (by decide)
      (by simp [pathGraph_adj]) (by simp [pathGraph_adj]) (by simp [pathGraph_adj])
      ⟨by decide, by decide⟩

end StarToAcyclicBridge

end SimpleGraph
