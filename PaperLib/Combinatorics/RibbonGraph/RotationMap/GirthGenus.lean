module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Surgeries
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Two-Core Pruning, Facial Cycle Extraction, and Girth–Genus Lower Bounds

This module develops the combinatorial girth–genus lower bound machinery on finite simple graphs
via `SimpleGraph.IsGraphRotation`, `SimpleGraph.graphGenus`, `SimpleGraph.RotationFace`, and
`SimpleGraph.cyclesOfLengthLe`:

1. **Monotonicity of simple cycles and edge counts**: injective graph homomorphisms `f : G₁ →g G₂`
   map `SimpleCycle G₁` injectively and length-preservingly into `SimpleCycle G₂`
   (`SimpleGraph.SimpleCycle.map`), yielding `#(G₁.cyclesOfLengthLe n) ≤ #(G₂.cyclesOfLengthLe n)`
   and `#G₁.edgeFinset ≤ #G₂.edgeFinset` (with specializations to embeddings, spanning subgraphs,
   induced subgraphs, and connected components).
2. **Iterative degree-`≤ 1` pruning ($2$-core extraction)**: every finite connected graph $H$ with
   `|V| ≤ |E(H)|` contains a nonempty induced connected subgraph `K := H.induce (S : Set V)` with
   minimum degree at least `2` (`2 ≤ K.minDegree`), exact excess preservation
   `|E(K)| - |S| = |E(H)| - |V|`, edge count `|E(K)| ≤ |E(H)|`, and genus `K.graphGenus ≤
   H.graphGenus` (`SimpleGraph.exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset`).
3. **Facial cycle extraction and the $2$-to-$1$ short-face bound**: on any rotation system of a
   graph with minimum degree at least `2`, every face `f` bounds at least one simple cycle of
   length at most `rotationFaceDegree G ρ f` whose edges come from `rotationFaceDarts G ρ f`
   (`SimpleGraph.exists_simpleCycle_length_le_rotationFaceDegree`). Since each graph edge lies in
   at most two darts, at most `2 * #(G.cyclesOfLengthLe n)` faces have degree `≤ n`, yielding the
   threshold face-count bound
   `|F| ≤ 2 * #(G.cyclesOfLengthLe ⌊T⌋₊) + 2 * |E| / T` for any real `T > 0`.
4. **Euler excess–girth genus lower bounds and witnesses**: combining $2$-core pruning with Euler's
   formula yields cleared integer, natural-threshold, real-threshold, and ambient-graph genus lower
   bounds (`SimpleGraph.euler_excess_girth_bound_int`, `SimpleGraph.euler_excess_girth_bound_real`,
   `SimpleGraph.euler_excess_girth_bound_threshold`,
   `SimpleGraph.euler_excess_girth_bound_threshold_of_hom_injective`), together with an independent
   girth–genus proof of `1 ≤ graphGenus K_{3,3}`, an iterative $2$-core witness on `K_4` with a
   length-`2` pendant path, and a sharpness counterexample on `pathGraph 4` showing that
   `|V| ≤ |E(H)|` cannot be dropped.

## Main declarations

* `SimpleGraph.SimpleCycle.map`, `SimpleGraph.SimpleCycle.map_injective`,
  `SimpleGraph.card_cyclesOfLengthLe_le_of_hom_injective`,
  `SimpleGraph.card_cyclesOfLengthLe_le_of_embedding`, `SimpleGraph.card_cyclesOfLengthLe_mono`,
  `SimpleGraph.card_cyclesOfLengthLe_induce_le`,
  `SimpleGraph.ConnectedComponent.card_cyclesOfLengthLe_toSimpleGraph_le`,
  `SimpleGraph.card_edgeFinset_le_of_hom_injective`,
  `SimpleGraph.CliqueFree.cyclesOfLengthLe_three_eq_empty`.
* `SimpleGraph.card_edgeFinset_induce_compl_singleton_add_one_of_degree_eq_one`,
  `SimpleGraph.exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset`,
  `SimpleGraph.exists_connected_induce_minDegree_ge_two_of_card_lt_edgeFinset`.
* `SimpleGraph.exists_simpleCycle_length_le_rotationFaceDegree`,
  `SimpleGraph.card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe`,
  `SimpleGraph.card_filter_rotationFaceDegree_lt_two_mul_cyclesOfLengthLe`,
  `SimpleGraph.mul_card_filter_le_rotationFaceDegree_le_two_mul_card_edges`,
  `SimpleGraph.add_one_mul_card_rotationFace_le`,
  `SimpleGraph.card_rotationFace_le_two_mul_cyclesOfLengthLe_add_div`,
  `SimpleGraph.card_rotationFace_le_two_mul_cyclesOfLengthLe_floor_add_div`.
* `SimpleGraph.graphGenus_le_of_hom_injective`,
  `SimpleGraph.euler_excess_girth_bound_of_two_le_degree`,
  `SimpleGraph.euler_excess_girth_bound_int`, `SimpleGraph.euler_excess_girth_bound_int_of_pos`,
  `SimpleGraph.euler_excess_girth_bound_real`, `SimpleGraph.euler_excess_girth_bound_threshold`,
  `SimpleGraph.euler_excess_girth_bound_threshold_of_hom_injective`,
  `SimpleGraph.ConnectedComponent.euler_excess_girth_bound_threshold`.
* `SimpleGraph.one_le_graphGenus_completeBipartiteGraph_fin_three`,
  `SimpleGraph.k4PlusTailTwo`, `SimpleGraph.twoCore_witness_k4PlusTailTwo`,
  `SimpleGraph.exists_twoCore_k4PlusTailTwo`,
  `SimpleGraph.not_twoCore_and_not_girth_genus_bound_pathGraph_four`.

## Proof notes

None.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 1. Monotonicity of Cycle Counts and Edge Counts under Injective Homomorphisms -/

section CycleMonotonicity

namespace SimpleCycle

variable {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}

/-- Pushforward of an unoriented simple cycle along an injective graph homomorphism `f : G₁ →g G₂`.
-/
def map (f : G₁ →g G₂) (hf : Function.Injective f) (γ : SimpleCycle G₁) : SimpleCycle G₂ :=
  ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩, by
    obtain ⟨u, c, hc, hmem⟩ := γ.isSimpleCycleEdgeSet
    refine ⟨f u, c.map f, hc.map hf, fun e' ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨e, he, heq⟩ ↦ ⟨e, (hmem e).mp he, heq⟩,
      fun ⟨e, he, heq⟩ ↦ ⟨e, (hmem e).mpr he, heq⟩⟩⟩

lemma map_def (f : G₁ →g G₂) (hf : Function.Injective f) (γ : SimpleCycle G₁) :
    γ.map f hf = ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩, (γ.map f hf).2⟩ := rfl

@[simp, grind =]
lemma edges_map (f : G₁ →g G₂) (hf : Function.Injective f) (γ : SimpleCycle G₁) :
    (γ.map f hf).edges = γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩ := rfl

@[grind =]
lemma mem_edges_map_iff (f : G₁ →g G₂) (hf : Function.Injective f) (γ : SimpleCycle G₁)
    (e' : Sym2 W) :
    e' ∈ (γ.map f hf).edges ↔ ∃ e ∈ γ.edges, Sym2.map f e = e' := by
  simp

@[simp, grind =]
lemma length_map (f : G₁ →g G₂) (hf : Function.Injective f) (γ : SimpleCycle G₁) :
    (γ.map f hf).length = γ.length := by
  rw [length_def, edges_map, Finset.card_map, length_def]

@[simp, grind =]
lemma map_ofWalk (f : G₁ →g G₂) (hf : Function.Injective f) {u : V} (c : G₁.Walk u u)
    (hc : c.IsCycle) :
    (ofWalk c hc).map f hf = ofWalk (c.map f) (hc.map hf) := by
  ext e'
  simp

/-- Pushing unoriented simple cycles forward along an injective graph homomorphism is injective. -/
theorem map_injective (f : G₁ →g G₂) (hf : Function.Injective f) :
    Function.Injective (SimpleCycle.map f hf) := by
  intro γ₁ γ₂ h
  ext e
  have h1 := congrArg (fun γ : SimpleCycle G₂ ↦ γ.edges) h
  simp only [edges_map] at h1
  have h2 := Finset.map_injective ⟨Sym2.map f, Sym2.map.injective hf⟩ h1
  rw [h2]

end SimpleCycle

/-- The total number of unoriented simple cycles is monotone under injective graph homomorphisms.
-/
theorem card_allSimpleCycles_le_of_hom_injective {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ →g G₂) (hf : Function.Injective f) :
    G₁.allSimpleCycles.card ≤ G₂.allSimpleCycles.card :=
  Finset.card_le_card_of_injOn (SimpleCycle.map f hf)
    (fun _ _ ↦ mem_allSimpleCycles G₂ _)
    (fun _ _ _ _ h ↦ SimpleCycle.map_injective f hf h)

/-- The number of unoriented simple cycles of length at most `n` is monotone under injective graph
homomorphisms. -/
theorem card_cyclesOfLengthLe_le_of_hom_injective {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ →g G₂) (hf : Function.Injective f)
    (n : ℕ) :
    (G₁.cyclesOfLengthLe n).card ≤ (G₂.cyclesOfLengthLe n).card :=
  Finset.card_le_card_of_injOn (SimpleCycle.map f hf)
    (fun γ hγ ↦ by
      simp only [Finset.mem_coe, mem_cyclesOfLengthLe_iff, SimpleCycle.length_map]
      exact (mem_cyclesOfLengthLe_iff G₁ n γ).mp hγ)
    (fun _ _ _ _ h ↦ SimpleCycle.map_injective f hf h)

/-- The number of unoriented simple cycles of length at most `n` is monotone under graph
embeddings. -/
theorem card_cyclesOfLengthLe_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ ↪g G₂) (n : ℕ) :
    (G₁.cyclesOfLengthLe n).card ≤ (G₂.cyclesOfLengthLe n).card :=
  card_cyclesOfLengthLe_le_of_hom_injective f.toHom f.injective n

/-- The number of unoriented simple cycles of length at most `n` is monotone under spanning
subgraph inclusion `G₁ ≤ G₂`. -/
theorem card_cyclesOfLengthLe_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (n : ℕ) :
    (G₁.cyclesOfLengthLe n).card ≤ (G₂.cyclesOfLengthLe n).card :=
  card_cyclesOfLengthLe_le_of_hom_injective (Hom.ofLE hle) Function.injective_id n

/-- Induced subgraphs have at most as many unoriented simple cycles of length at most `n` as the
ambient graph. -/
theorem card_cyclesOfLengthLe_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] (n : ℕ) :
    ((G.induce S).cyclesOfLengthLe n).card ≤ (G.cyclesOfLengthLe n).card :=
  card_cyclesOfLengthLe_le_of_embedding (Embedding.induce S) n

/-- Each connected component `c` of a finite graph `G` has at most as many simple cycles of length
at most `n` as `G`. -/
theorem ConnectedComponent.card_cyclesOfLengthLe_toSimpleGraph_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.ConnectedComponent) [Fintype c.supp] (n : ℕ) :
    (c.toSimpleGraph.cyclesOfLengthLe n).card ≤ (G.cyclesOfLengthLe n).card :=
  card_cyclesOfLengthLe_le_of_hom_injective c.toSimpleGraph_hom Subtype.val_injective n

/-- The edge count is monotone under injective graph homomorphisms. -/
theorem card_edgeFinset_le_of_hom_injective {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (f : G₁ →g G₂) (hf : Function.Injective f) :
    G₁.edgeFinset.card ≤ G₂.edgeFinset.card :=
  Finset.card_le_card_of_injOn (Sym2.map f)
    (fun _ he ↦ mem_edgeFinset.mpr (f.map_mem_edgeSet (mem_edgeFinset.mp he)))
    (fun _ _ _ _ h ↦ Sym2.map.injective hf h)

/-- Each connected component `c` of `G` has at most as many edges as `G`. -/
theorem ConnectedComponent.card_edgeFinset_toSimpleGraph_le {V : Type*}
    {G : SimpleGraph V} (c : G.ConnectedComponent) [Fintype c.toSimpleGraph.edgeSet]
    [Fintype G.edgeSet] :
    c.toSimpleGraph.edgeFinset.card ≤ G.edgeFinset.card :=
  card_edgeFinset_le_of_hom_injective c.toSimpleGraph_hom Subtype.val_injective

/-- A triangle-free finite simple graph has no simple cycles of length at most `3`. -/
theorem CliqueFree.cyclesOfLengthLe_three_eq_empty {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hcf : H.CliqueFree 3) :
    H.cyclesOfLengthLe 3 = ∅ := by
  classical
  ext γ
  simp only [mem_cyclesOfLengthLe_iff, Finset.notMem_empty, iff_false]
  intro hle
  have h3 : γ.length = 3 := Nat.le_antisymm hle γ.three_le_length
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at h3
  cases c with
  | nil => simp at h3
  | @cons _ v _ huv q =>
    cases q with
    | nil => simp at h3
    | @cons _ w _ hvw r =>
      cases r with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at h3; omega
      | @cons _ z _ hwz s =>
        cases s with
        | nil =>
          have hne_uw : u ≠ w := by
            intro heq
            have hnodup := hc.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, not_or] at hnodup
            exact hnodup.2.1.1 heq.symm
          have hcliq : H.IsNClique 3 ({u, v, w} : Finset V) := by
            rw [isNClique_iff]
            refine ⟨?_, ?_⟩
            · rw [Finset.coe_insert, Finset.coe_pair, isClique_insert, isClique_pair]
              refine ⟨fun _ ↦ hvw, ?_⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
              exact ⟨fun _ ↦ huv, fun _ ↦ hwz.symm⟩
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hvw.ne]
              · simp [huv.ne, hne_uw]
          exact hcf {u, v, w} hcliq
        | cons _ _ => simp only [Walk.length_cons] at h3; omega

end CycleMonotonicity

/-! ### 2. Iterative Degree-`≤ 1` Pruning ($2$-Core Extraction) -/

section TwoCoreExtraction

private lemma three_le_card_of_connected_of_card_le_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (hle : Fintype.card V ≤ H.edgeFinset.card) :
    3 ≤ Fintype.card V := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have htop : H.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono le_top)
  rw [card_edgeFinset_top_eq_card_choose_two] at htop
  by_contra! hlt
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h | h
  · rw [h, show Nat.choose 1 2 = 0 by decide] at htop; omega
  · rw [h, show Nat.choose 2 2 = 1 by decide] at htop; omega

/-- Removing a vertex of degree `1` from a finite simple graph removes exactly one edge. -/
theorem card_edgeFinset_induce_compl_singleton_add_one_of_degree_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {v : V} (hv : H.degree v = 1) :
    (H.induce ({v}ᶜ : Set V)).edgeFinset.card + 1 = H.edgeFinset.card := by
  classical
  obtain ⟨u, huv, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let s_in : Finset (Sym2 V) := H.edgeFinset.filter fun e ↦ v ∈ e
  let s_out : Finset (Sym2 V) := H.edgeFinset.filter fun e ↦ v ∉ e
  have hsplit : s_in.card + s_out.card = H.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (fun e ↦ v ∈ e)
  have hin : s_in = {s(v, u)} := by
    ext e
    simp only [s_in, Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
    refine ⟨fun ⟨he, hve⟩ ↦ ?_, fun h ↦ h ▸ ⟨huv, Sym2.mem_mk_left v u⟩⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact congrArg (fun x ↦ s(v, x)) (huniq w he)
  have hout : (H.induce ({v}ᶜ : Set V)).edgeFinset.card = s_out.card := by
    let emb : ({v}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      simp only [s_out, Finset.mem_filter, mem_edgeFinset, Sym2.map_mk, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨he, fun h ↦ by
        rcases Sym2.mem_iff.mp h with h' | h'
        · exact a.2 h'.symm
        · exact b.2 h'.symm⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective emb.injective heq
    · intro e he
      simp only [s_out, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ ({v}ᶜ : Set V) := fun h ↦ he.2 (h ▸ Sym2.mem_mk_left _ _)
      have hb : b ∈ ({v}ᶜ : Set V) := fun h ↦ he.2 (h ▸ Sym2.mem_mk_right _ _)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr he.1, rfl⟩
  rw [hin, Finset.card_singleton, add_comm] at hsplit
  omega

private lemma exists_connected_induce_minDegree_ge_two_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = n → H.Connected → Fintype.card V ≤ H.edgeFinset.card →
      ∃ S : Finset V, S.Nonempty ∧
        (H.induce (S : Set V)).Connected ∧
        (∀ v : ↥(S : Set V), 2 ≤ (H.induce (S : Set V)).degree v) ∧
        (H.induce (S : Set V)).edgeFinset.card + Fintype.card V =
          H.edgeFinset.card + S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ H _ hcard hconn hle
    by_cases hdeg2 : ∀ v : V, 2 ≤ H.degree v
    · have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
      let iso : H.induce ((Finset.univ : Finset V) : Set V) ≃g H :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      refine ⟨Finset.univ, hne, iso.connected_iff.mpr hconn, fun v ↦ ?_, ?_⟩
      · rw [← iso.degree_eq v]
        exact hdeg2 v.1
      · rw [iso.card_edgeFinset_eq, Finset.card_univ]
    · push Not at hdeg2
      obtain ⟨v, hv⟩ := hdeg2
      have h3 : 3 ≤ Fintype.card V :=
        three_le_card_of_connected_of_card_le_edgeFinset H hconn hle
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hv_pos : 0 < H.degree v := hconn.preconnected.degree_pos_of_nontrivial v
      have hv1 : H.degree v = 1 := by omega
      classical
      let V' := ↥({v}ᶜ : Set V)
      let H' : SimpleGraph V' := H.induce ({v}ᶜ : Set V)
      have hcard' : Fintype.card V' = Fintype.card V - 1 := by
        dsimp only [V']
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x ↦ ¬ x = v) fun _ ↦ by simp),
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hconn' : H'.Connected := hconn.induce_compl_singleton_of_degree_eq_one hv1
      have hedge' : H'.edgeFinset.card + 1 = H.edgeFinset.card :=
        card_edgeFinset_induce_compl_singleton_add_one_of_degree_eq_one H hv1
      have hle' : Fintype.card V' ≤ H'.edgeFinset.card := by omega
      obtain ⟨S', hSne', hKconn', hKdeg', hKid'⟩ :=
        ih (Fintype.card V') (by omega) V' H' rfl hconn' hle'
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let S : Finset V := S'.map emb
      let iso : H.induce (S : Set V) ≃g H'.induce (S' : Set V') :=
        { toFun := fun x ↦
            ⟨⟨x.1, by
                obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp x.2)
                exact hyx ▸ y.2⟩,
             by
                refine Finset.mem_coe.mpr ?_
                obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp x.2)
                convert hy using 1
                exact Subtype.ext hyx.symm⟩
          invFun := fun y ↦
            ⟨y.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb (Finset.mem_coe.mp y.2))⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := by simp [H'] }
      have hSne : S.Nonempty := ⟨emb hSne'.choose, Finset.mem_map_of_mem emb hSne'.choose_spec⟩
      refine ⟨S, hSne, iso.connected_iff.mpr hKconn', fun x ↦ ?_, ?_⟩
      · convert hKdeg' (iso x) using 1
        exact (iso.degree_eq x).symm
      · have hEeq : (H.induce (S : Set V)).edgeFinset.card =
            (H'.induce (S' : Set V')).edgeFinset.card := by
          convert iso.card_edgeFinset_eq
        rw [hEeq, Finset.card_map]
        omega

/-- **Connected $2$-Core Extraction**: every finite connected simple graph `H` with
`Fintype.card V ≤ H.edgeFinset.card` contains a nonempty vertex subset `S : Finset V` whose
induced subgraph `K := H.induce (S : Set V)` is connected, has minimum degree at least `2` (and
at least one dart), preserves exact edge-minus-vertex excess
`|E(K)| - |S| = |E(H)| - |V|`, satisfies `|E(K)| ≤ |E(H)|`, and satisfies
`K.graphGenus ≤ H.graphGenus`. -/
theorem exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (hle : Fintype.card V ≤ H.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      (H.induce (S : Set V)).Connected ∧
      (∀ v : ↥(S : Set V), 2 ≤ (H.induce (S : Set V)).degree v) ∧
      2 ≤ (H.induce (S : Set V)).minDegree ∧
      Nonempty (H.induce (S : Set V)).Dart ∧
      (H.induce (S : Set V)).edgeFinset.card + Fintype.card V =
        H.edgeFinset.card + S.card ∧
      ((H.induce (S : Set V)).edgeFinset.card : ℤ) - (S.card : ℤ) =
        (H.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) ∧
      (H.induce (S : Set V)).edgeFinset.card ≤ H.edgeFinset.card ∧
      (H.induce (S : Set V)).graphGenus ≤ H.graphGenus := by
  obtain ⟨S, hSne, hKconn, hKdeg, hKid⟩ :=
    exists_connected_induce_minDegree_ge_two_aux (Fintype.card V) V H rfl hconn hle
  let K := H.induce (S : Set V)
  have _ : Nonempty ↥(S : Set V) := ⟨⟨hSne.choose, Finset.mem_coe.mpr hSne.choose_spec⟩⟩
  have hmin : 2 ≤ K.minDegree := K.le_minDegree_of_forall_le_degree 2 hKdeg
  have hdart : Nonempty K.Dart := by
    classical
    obtain ⟨v₀, hv₀⟩ := hSne
    let u₀ : ↥(S : Set V) := ⟨v₀, Finset.mem_coe.mpr hv₀⟩
    have hdeg : 2 ≤ K.degree u₀ := hKdeg u₀
    have hcard_pos : 0 < (K.neighborFinset u₀).card := by
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨⟨(u₀, w₀), (mem_neighborFinset K u₀ w₀).mp hw₀⟩⟩
  have hS_le : S.card ≤ Fintype.card V := S.card_le_univ
  exact ⟨S, hSne, hKconn, hKdeg, hmin, hdart, hKid, by omega, by omega, graphGenus_induce_le H _⟩

/-- Strict-excess variant of `exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset`,
also deducing `S.card < (H.induce (S : Set V)).edgeFinset.card`. -/
theorem exists_connected_induce_minDegree_ge_two_of_card_lt_edgeFinset
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (hlt : Fintype.card V < H.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      (H.induce (S : Set V)).Connected ∧
      (∀ v : ↥(S : Set V), 2 ≤ (H.induce (S : Set V)).degree v) ∧
      2 ≤ (H.induce (S : Set V)).minDegree ∧
      Nonempty (H.induce (S : Set V)).Dart ∧
      S.card < (H.induce (S : Set V)).edgeFinset.card ∧
      (H.induce (S : Set V)).edgeFinset.card + Fintype.card V =
        H.edgeFinset.card + S.card ∧
      ((H.induce (S : Set V)).edgeFinset.card : ℤ) - (S.card : ℤ) =
        (H.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) ∧
      (H.induce (S : Set V)).edgeFinset.card ≤ H.edgeFinset.card ∧
      (H.induce (S : Set V)).graphGenus ≤ H.graphGenus := by
  obtain ⟨S, hSne, hKconn, hKdeg, hKmin, hKdart, hKid, hKint, hKEle, hKgen⟩ :=
    exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset hconn hlt.le
  exact ⟨S, hSne, hKconn, hKdeg, hKmin, hKdart, by omega, hKid, hKint, hKEle, hKgen⟩

end TwoCoreExtraction

/-! ### 3. Facial Cycle Extraction and the $2$-to-$1$ Short-Face Bound -/

section FacialCycleAndShortFaceBound

private def facialWalkRight {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (d₀ : G.Dart) (i : ℕ) :
    (k : ℕ) →
      G.Walk (((rotationFacePerm G ρ ^ i) d₀).fst)
        (((rotationFacePerm G ρ ^ (i + k)) d₀).fst)
  | 0 => Walk.nil
  | k + 1 =>
    (facialWalkRight hρ d₀ i k).concat
      (show G.Adj (((rotationFacePerm G ρ ^ (i + k)) d₀).fst)
          (((rotationFacePerm G ρ ^ (i + k + 1)) d₀).fst) by
        have hstep :
            ((rotationFacePerm G ρ ^ (i + k + 1)) d₀).fst =
              ((rotationFacePerm G ρ ^ (i + k)) d₀).snd := by
          rw [pow_succ', Perm.mul_apply, rotationFacePerm_fst hρ]
        rw [hstep]
        exact ((rotationFacePerm G ρ ^ (i + k)) d₀).adj)

private lemma facialWalkRight_length {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (d₀ : G.Dart) (i k : ℕ) :
    (facialWalkRight hρ d₀ i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [facialWalkRight, ih]

private lemma facialWalkRight_support {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (d₀ : G.Dart) (i k : ℕ) :
    (facialWalkRight hρ d₀ i k).support =
      (List.range (k + 1)).map fun j ↦ ((rotationFacePerm G ρ ^ (i + j)) d₀).fst := by
  induction k with
  | zero => simp [facialWalkRight]
  | succ k ih =>
    conv_rhs =>
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, List.range_succ, List.map_append,
        List.map_singleton]
    rw [facialWalkRight, Walk.support_concat, ih]

private lemma mem_edges_facialWalkRight {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (d₀ : G.Dart) (i k : ℕ) {e : Sym2 V}
    (he : e ∈ (facialWalkRight hρ d₀ i k).edges) :
    ∃ j < k,
      let d := (rotationFacePerm G ρ ^ (i + j)) d₀
      s(d.fst, d.snd) = e := by
  induction k with
  | zero => simp [facialWalkRight] at he
  | succ k ih =>
    rw [facialWalkRight, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he' | rfl
    · obtain ⟨j, hj, hdj⟩ := ih he'
      exact ⟨j, by omega, hdj⟩
    · refine ⟨k, Nat.lt_succ_self k, ?_⟩
      have hstep :
          ((rotationFacePerm G ρ ^ (i + (k + 1))) d₀).fst =
            ((rotationFacePerm G ρ ^ (i + k)) d₀).snd := by
        change ((rotationFacePerm G ρ ^ (i + k + 1)) d₀).fst =
          ((rotationFacePerm G ρ ^ (i + k)) d₀).snd
        rw [pow_succ', Perm.mul_apply, rotationFacePerm_fst hρ]
      rw [hstep]

/-- **Facial Cycle Extraction**: on any finite simple graph with minimum degree at least `2` and
rotation system `ρ`, every face `f` bounds at least one unoriented simple cycle `γ : SimpleCycle G`
of length at most `rotationFaceDegree G ρ f`, all of whose edges belong to darts of `f`. -/
theorem exists_simpleCycle_length_le_rotationFaceDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (f : RotationFace G ρ) :
    ∃ γ : SimpleCycle G,
      γ.length ≤ rotationFaceDegree G ρ f ∧
      ∀ e ∈ γ.edges, ∃ d ∈ rotationFaceDarts G ρ f, s(d.fst, d.snd) = e := by
  classical
  obtain ⟨d₀, hd₀⟩ := rotationFaceOf_surjective G ρ f
  let m := rotationFaceDegree G ρ f
  let d : ℕ → G.Dart := fun i ↦ (rotationFacePerm G ρ ^ i) d₀
  let v : ℕ → V := fun i ↦ (d i).fst
  have hm3 : 3 ≤ m := three_le_rotationFaceDegree hρ hmin f
  have hd_step : ∀ i, d (i + 1) = rotationFacePerm G ρ (d i) := fun i ↦ by
    simp [d, pow_succ', Perm.mul_apply]
  have hv_snd : ∀ i, (d i).snd = v (i + 1) := fun i ↦ by
    dsimp [v]; rw [hd_step i, rotationFacePerm_fst hρ]
  have hadj : ∀ i, G.Adj (v i) (v (i + 1)) := fun i ↦ by
    have h := hv_snd i
    dsimp [v] at h ⊢
    rw [← h]
    exact (d i).adj
  have hne2 : ∀ i, v i ≠ v (i + 2) := fun i ↦ by
    dsimp [v]
    rw [hd_step (i + 1), rotationFacePerm_fst hρ, hd_step i]
    exact (rotationFacePerm_snd_ne_fst hρ (hmin (d i).snd)).symm
  have hm_period : (rotationFacePerm G ρ ^ m) d₀ = d₀ := by
    rw [Perm.coe_pow]
    have hdeg : Function.minimalPeriod (rotationFacePerm G ρ) d₀ = m := by
      rw [← rotationFaceDegree_eq_minimalPeriod, hd₀]
    rw [← hdeg]
    exact Function.iterate_minimalPeriod
  have hv_per : v 0 = v m := by simp [v, d, hm_period]
  let P : ℕ → Prop := fun ℓ ↦ 1 ≤ ℓ ∧ ∃ i : ℕ, v i = v (i + ℓ)
  have hexP : ∃ ℓ, P ℓ := ⟨m, by omega, ⟨0, by simpa using hv_per⟩⟩
  let ℓ₀ := Nat.find hexP
  obtain ⟨hℓ₀_pos, i₀, hvi₀⟩ := Nat.find_spec hexP
  have hℓ₀_le : ℓ₀ ≤ m := Nat.find_le ⟨by omega, ⟨0, by simpa using hv_per⟩⟩
  have hℓ₀_ne1 : ℓ₀ ≠ 1 := fun h1 ↦
    G.ne_of_adj (hadj i₀) (by rw [← h1]; exact hvi₀)
  have hℓ₀_ne2 : ℓ₀ ≠ 2 := fun h2 ↦
    hne2 i₀ (by rw [← h2]; exact hvi₀)
  have hℓ₀_ge3 : 3 ≤ ℓ₀ := by omega
  let w : G.Walk (v i₀) (v i₀) :=
    (facialWalkRight hρ d₀ i₀ ℓ₀).copy rfl hvi₀.symm
  have hw_len : w.length = ℓ₀ := by simp [w, facialWalkRight_length]
  have hw_supp_tail : w.support.tail.Nodup := by
    have hsupp : w.support = (List.range (ℓ₀ + 1)).map fun j ↦ v (i₀ + j) := by
      simpa [w, v, d] using facialWalkRight_support hρ d₀ i₀ ℓ₀
    have htail : w.support.tail = (List.range ℓ₀).map fun j ↦ v (i₀ + (j + 1)) := by
      rw [hsupp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      rfl
    rw [htail, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hbad : P (b - a) := ⟨by omega, ⟨i₀ + (a + 1), by
        rw [show i₀ + (a + 1) + (b - a) = i₀ + (b + 1) by omega]
        exact hab⟩⟩
      exact Nat.find_min hexP (show b - a < ℓ₀ by omega) hbad
    · have hbad : P (a - b) := ⟨by omega, ⟨i₀ + (b + 1), by
        rw [show i₀ + (b + 1) + (a - b) = i₀ + (a + 1) by omega]
        exact hab.symm⟩⟩
      exact Nat.find_min hexP (show a - b < ℓ₀ by omega) hbad
  have hw_cyc : w.IsCycle := by
    cases hw : w with
    | nil => simp [hw] at hw_len; omega
    | @cons _ x _ hadj_x q =>
      rw [hw, Walk.support_cons, List.tail_cons] at hw_supp_tail
      have hq_path : q.IsPath := Walk.IsPath.mk' hw_supp_tail
      have hq_len : 2 ≤ q.length := by
        have hl : (Walk.cons hadj_x q).length = ℓ₀ := hw ▸ hw_len
        simp only [Walk.length_cons] at hl
        omega
      refine (Walk.cons_isCycle_iff q hadj_x).mpr ⟨hq_path, fun hmem ↦ ?_⟩
      rw [Sym2.eq_swap] at hmem
      have hlen1 := hq_path.length_eq_one_of_mem_edges hmem
      omega
  refine ⟨SimpleCycle.ofWalk w hw_cyc, ?_, ?_⟩
  · rw [SimpleCycle.length_ofWalk, hw_len]
    exact hℓ₀_le
  · intro e he
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    simp only [w, Walk.edges_copy] at he
    obtain ⟨j, _, hdj⟩ := mem_edges_facialWalkRight hρ d₀ i₀ ℓ₀ he
    refine ⟨(rotationFacePerm G ρ ^ (i₀ + j)) d₀, ?_, hdj⟩
    rw [mem_rotationFaceDarts_iff, ← hd₀, rotationFaceOf_eq_iff]
    exact ⟨-((i₀ + j : ℕ) : ℤ), by rw [zpow_neg, zpow_natCast]; simp⟩

/-- **$2$-to-$1$ Short-Face Multiplicity Bound**: on any finite simple graph with minimum degree at
least `2` and rotation system `ρ`, at most `2 * #(G.cyclesOfLengthLe n)` faces have degree at most
`n`. -/
theorem card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 2 ≤ G.degree v) (n : ℕ) :
    (Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ n).card ≤
      2 * (G.cyclesOfLengthLe n).card := by
  classical
  let F_short := Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ n
  let ψ : RotationFace G ρ → SimpleCycle G := fun f ↦
    (exists_simpleCycle_length_le_rotationFaceDegree hρ hmin f).choose
  have hψ_len : ∀ f : RotationFace G ρ, (ψ f).length ≤ rotationFaceDegree G ρ f := fun f ↦
    (exists_simpleCycle_length_le_rotationFaceDegree hρ hmin f).choose_spec.1
  have hψ_edges : ∀ f : RotationFace G ρ,
      ∀ e ∈ (ψ f).edges, ∃ d ∈ rotationFaceDarts G ρ f, s(d.fst, d.snd) = e := fun f ↦
    (exists_simpleCycle_length_le_rotationFaceDegree hρ hmin f).choose_spec.2
  have hmaps : ∀ f ∈ F_short, ψ f ∈ G.cyclesOfLengthLe n := fun f hf ↦ by
    rw [mem_cyclesOfLengthLe_iff]
    exact (hψ_len f).trans (Finset.mem_filter.mp hf).2
  have hfib : ∀ γ ∈ G.cyclesOfLengthLe n, (F_short.filter fun f ↦ ψ f = γ).card ≤ 2 := by
    intro γ _
    have hne : γ.edges.Nonempty := Finset.card_pos.mp (by
      rw [← SimpleCycle.length_def]; exact lt_of_lt_of_le (by decide) γ.three_le_length)
    obtain ⟨e₀, he₀⟩ := hne
    have he₀G : e₀ ∈ G.edgeSet := γ.edges_subset_edgeSet he₀
    induction e₀ using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := he₀G
    let d₁ : G.Dart := ⟨(u, v), hadj⟩
    let d₂ : G.Dart := ⟨(v, u), hadj.symm⟩
    have hsub : (F_short.filter fun f ↦ ψ f = γ) ⊆
        {rotationFaceOf G ρ d₁, rotationFaceOf G ρ d₂} := by
      intro f hf
      have hfeq : ψ f = γ := (Finset.mem_filter.mp hf).2
      obtain ⟨d, hd, hde⟩ := hψ_edges f s(u, v) (hfeq ▸ he₀)
      rw [mem_rotationFaceDarts_iff] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.eq_iff.mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← hd]; exact congrArg (rotationFaceOf G ρ) (Dart.ext _ _ (Prod.ext h1 h2))
      · right; rw [← hd]; exact congrArg (rotationFaceOf G ρ) (Dart.ext _ _ (Prod.ext h1 h2))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc F_short.card
      = ∑ γ ∈ G.cyclesOfLengthLe n, (F_short.filter fun f ↦ ψ f = γ).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _γ ∈ G.cyclesOfLengthLe n, 2 := Finset.sum_le_sum hfib
    _ = 2 * (G.cyclesOfLengthLe n).card := by simp [mul_comm]

/-- Strict-threshold variant of `card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe`. -/
theorem card_filter_rotationFaceDegree_lt_two_mul_cyclesOfLengthLe {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 2 ≤ G.degree v) (n : ℕ) :
    (Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f < n).card ≤
      2 * (G.cyclesOfLengthLe (n - 1)).card := by
  cases n with
  | zero => simp
  | succ m =>
    have hfilter :
        (Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f < m + 1) =
          Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ m := by
      ext f; simp
    rw [hfilter, Nat.add_sub_cancel]
    exact card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe hρ hmin m

/-- Long-face handshaking bound: `r` times the number of faces of degree at least `r` is at most
`2 * |E(G)|`. -/
theorem mul_card_filter_le_rotationFaceDegree_le_two_mul_card_edges {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (r : ℕ) :
    r * (Finset.univ.filter fun f : RotationFace G ρ ↦ r ≤ rotationFaceDegree G ρ f).card ≤
      2 * G.edgeFinset.card := by
  let F_long := Finset.univ.filter fun f : RotationFace G ρ ↦ r ≤ rotationFaceDegree G ρ f
  calc r * F_long.card
      = ∑ _f ∈ F_long, r := by simp [mul_comm]
    _ ≤ ∑ f ∈ F_long, rotationFaceDegree G ρ f :=
        Finset.sum_le_sum fun f hf ↦ (Finset.mem_filter.mp hf).2
    _ ≤ ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * G.edgeFinset.card := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ

/-- Cleared integer face-count bound on rotation systems of minimum degree at least `2`:
`(s + 1) * |F| ≤ 2 * (s + 1) * #(G.cyclesOfLengthLe s) + 2 * |E(G)|`. -/
theorem add_one_mul_card_rotationFace_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (s : ℕ) :
    (s + 1) * Fintype.card (RotationFace G ρ) ≤
      2 * (s + 1) * (G.cyclesOfLengthLe s).card + 2 * G.edgeFinset.card := by
  let F_short := Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ s
  let F_long := Finset.univ.filter fun f : RotationFace G ρ ↦ s + 1 ≤ rotationFaceDegree G ρ f
  have hpart : Fintype.card (RotationFace G ρ) = F_short.card + F_long.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (RotationFace G ρ)))
      (fun f ↦ rotationFaceDegree G ρ f ≤ s)
    rw [Finset.card_univ] at h
    have hlong : (Finset.univ.filter fun f : RotationFace G ρ ↦ ¬ rotationFaceDegree G ρ f ≤ s) =
        F_long := by
      ext f; simp [F_long]
    rw [hlong] at h
    exact h.symm
  have hshort := card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe hρ hmin s
  have hlong := mul_card_filter_le_rotationFaceDegree_le_two_mul_card_edges G ρ (s + 1)
  have hmul1 : (s + 1) * F_short.card ≤ (s + 1) * (2 * (G.cyclesOfLengthLe s).card) :=
    Nat.mul_le_mul_left (s + 1) hshort
  calc (s + 1) * Fintype.card (RotationFace G ρ)
      = (s + 1) * F_short.card + (s + 1) * F_long.card := by rw [hpart, Nat.mul_add]
    _ ≤ (s + 1) * (2 * (G.cyclesOfLengthLe s).card) + 2 * G.edgeFinset.card :=
        Nat.add_le_add hmul1 hlong
    _ = 2 * (s + 1) * (G.cyclesOfLengthLe s).card + 2 * G.edgeFinset.card := by ring

/-- Positive-threshold integer face-count bound: for `1 ≤ s`,
`s * |F| ≤ 2 * s * #(G.cyclesOfLengthLe (s - 1)) + 2 * |E(G)|`. -/
theorem mul_card_rotationFace_le_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {s : ℕ} (hs : 1 ≤ s) :
    s * Fintype.card (RotationFace G ρ) ≤
      2 * s * (G.cyclesOfLengthLe (s - 1)).card + 2 * G.edgeFinset.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simpa using add_one_mul_card_rotationFace_le hρ hmin m

/-- Real division face-count bound for natural threshold `s`:
`|F| ≤ 2 * #(G.cyclesOfLengthLe s) + 2 * |E(G)| / (s + 1)`. -/
theorem card_rotationFace_le_two_mul_cyclesOfLengthLe_add_div {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 2 ≤ G.degree v) (s : ℕ) :
    (Fintype.card (RotationFace G ρ) : ℝ) ≤
      2 * ((G.cyclesOfLengthLe s).card : ℝ) +
        2 * (G.edgeFinset.card : ℝ) / ((s + 1 : ℕ) : ℝ) := by
  have hnat : ((s + 1 : ℕ) : ℝ) * (Fintype.card (RotationFace G ρ) : ℝ) ≤
      2 * ((s + 1 : ℕ) : ℝ) * ((G.cyclesOfLengthLe s).card : ℝ) +
        2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast add_one_mul_card_rotationFace_le hρ hmin s
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ hspos]
  nlinarith

/-- Real threshold face-count bound: for every `T : ℝ` with `0 < T`,
`|F| ≤ 2 * #(G.cyclesOfLengthLe ⌊T⌋₊) + 2 * |E(G)| / T`. -/
theorem card_rotationFace_le_two_mul_cyclesOfLengthLe_floor_add_div {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 2 ≤ G.degree v) {T : ℝ} (hT : 0 < T) :
    (Fintype.card (RotationFace G ρ) : ℝ) ≤
      2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) + 2 * (G.edgeFinset.card : ℝ) / T := by
  let F_short := Finset.univ.filter fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ ⌊T⌋₊
  let F_long := Finset.univ.filter fun f : RotationFace G ρ ↦
    T ≤ (rotationFaceDegree G ρ f : ℝ)
  have hcov : (Finset.univ : Finset (RotationFace G ρ)) ⊆ F_short ∪ F_long := by
    intro f _
    rw [Finset.mem_union]
    by_cases hle : (rotationFaceDegree G ρ f : ℝ) ≤ T
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, Nat.le_floor hle⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (not_le.mp hle).le⟩
  have hcard_univ : Fintype.card (RotationFace G ρ) ≤ F_short.card + F_long.card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card hcov).trans (Finset.card_union_le F_short F_long)
  have hshort : (F_short.card : ℝ) ≤ 2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) := by
    exact_mod_cast card_filter_rotationFaceDegree_le_two_mul_cyclesOfLengthLe hρ hmin ⌊T⌋₊
  have hlong_mul : T * (F_long.card : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hsum1 : T * (F_long.card : ℝ) = ∑ _f ∈ F_long, T := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum2 : ∑ _f ∈ F_long, T ≤ ∑ f ∈ F_long, (rotationFaceDegree G ρ f : ℝ) :=
      Finset.sum_le_sum fun f hf ↦ (Finset.mem_filter.mp hf).2
    have hsum3 : ∑ f ∈ F_long, (rotationFaceDegree G ρ f : ℝ) ≤
        ∑ f : RotationFace G ρ, (rotationFaceDegree G ρ f : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hsum4 : ∑ f : RotationFace G ρ, (rotationFaceDegree G ρ f : ℝ) =
        2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
    linarith
  have hlong : (F_long.card : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / T :=
    (le_div_iff₀' hT).mpr hlong_mul
  have hcardR : (Fintype.card (RotationFace G ρ) : ℝ) ≤ (F_short.card : ℝ) + (F_long.card : ℝ) := by
    exact_mod_cast hcard_univ
  linarith

end FacialCycleAndShortFaceBound

/-! ### 4. Euler Excess–Girth Genus Lower Bounds -/

section ExcessGirthGenus

/-- An injective graph homomorphism `H →g G` implies `H.graphGenus ≤ G.graphGenus`. -/
theorem graphGenus_le_of_hom_injective {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) :
    H.graphGenus ≤ G.graphGenus :=
  (IsMinor.of_injective_of_adj hf fun _ _ h ↦ f.map_adj h).graphGenus_le

private lemma nonempty_dart_of_connected_of_two_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    Nonempty G.Dart := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg := hmin v₀
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  exact ⟨⟨(v₀, w₀), (mem_neighborFinset G v₀ w₀).mp hw₀⟩⟩

/-- **Minimum-degree-`≥ 2` Euler excess–girth genus lower bound** (real threshold form): if `G` is
finite, connected, and has minimum degree at least `2`, then for every `T : ℝ` with `0 < T`,
`|E(G)| - |V| + 2 - 2 * #(G.cyclesOfLengthLe ⌊T⌋₊) - 2 * |E(G)| / T ≤ 2 * G.graphGenus`. -/
theorem euler_excess_girth_bound_threshold_of_two_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {T : ℝ} (hT : 0 < T) :
    (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
        2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) -
        2 * (G.edgeFinset.card : ℝ) / T ≤
      2 * (G.graphGenus : ℝ) := by
  classical
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  have hd : Nonempty G.Dart := nonempty_dart_of_connected_of_two_le_degree hconn hmin
  have heuler : (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) +
      (Fintype.card (RotationFace G ρ) : ℝ) = 2 - 2 * (rotationGenus G ρ : ℝ) := by
    exact_mod_cast euler_formula_of_isGraphRotation hconn hd hρ
  have hface := card_rotationFace_le_two_mul_cyclesOfLengthLe_floor_add_div hρ hmin hT
  rw [hgen] at heuler
  convert (by linarith :
    (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
      2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) -
      2 * (G.edgeFinset.card : ℝ) / T ≤ 2 * (G.graphGenus : ℝ))

/-- **Minimum-degree-`≥ 2` Euler excess–girth genus lower bound** (cleared integer form): under
`G.Connected` and `∀ v, 2 ≤ G.degree v`, for every `s : ℕ`,
`(s + 1) * (|E(G)| - |V| + 2 - 2 * #(G.cyclesOfLengthLe s)) - 2 * |E(G)| ≤ 2 * (s + 1) * g(G)`.
-/
theorem euler_excess_girth_bound_of_two_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (s : ℕ) :
    ((s : ℤ) + 1) * ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 2 -
        2 * ((G.cyclesOfLengthLe s).card : ℤ)) - 2 * (G.edgeFinset.card : ℤ) ≤
      2 * ((s : ℤ) + 1) * (G.graphGenus : ℤ) := by
  classical
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  have hd : Nonempty G.Dart := nonempty_dart_of_connected_of_two_le_degree hconn hmin
  have heuler := euler_formula_of_isGraphRotation hconn hd hρ
  have hface : ((s : ℤ) + 1) * (Fintype.card (RotationFace G ρ) : ℤ) ≤
      2 * ((s : ℤ) + 1) * ((G.cyclesOfLengthLe s).card : ℤ) + 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast add_one_mul_card_rotationFace_le hρ hmin s
  rw [hgen] at heuler
  have hs0 : (0 : ℤ) ≤ (s : ℤ) + 1 := by omega
  convert (by nlinarith :
    ((s : ℤ) + 1) * ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 2 -
      2 * ((G.cyclesOfLengthLe s).card : ℤ)) - 2 * (G.edgeFinset.card : ℤ) ≤
      2 * ((s : ℤ) + 1) * (G.graphGenus : ℤ))

/-- **Euler Excess–Girth Genus Lower Bound (cleared integer form)**: for any finite connected
simple graph `H` with `Fintype.card V ≤ H.edgeFinset.card` and any `s : ℕ`,
`(s + 1) * (|E(H)| - |V| + 2 - 2 * #(H.cyclesOfLengthLe s)) - 2 * |E(H)| ≤ 2 * (s + 1) * g(H)`.
-/
theorem euler_excess_girth_bound_int {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hle : Fintype.card V ≤ H.edgeFinset.card) (s : ℕ) :
    ((s : ℤ) + 1) * ((H.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 2 -
        2 * ((H.cyclesOfLengthLe s).card : ℤ)) - 2 * (H.edgeFinset.card : ℤ) ≤
      2 * ((s : ℤ) + 1) * (H.graphGenus : ℤ) := by
  obtain ⟨S, _, hKconn, hKdeg, _, _, _, hKexcess, hKEle, hKgen⟩ :=
    exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset hconn hle
  let K := H.induce (S : Set V)
  have hcore := euler_excess_girth_bound_of_two_le_degree hKconn hKdeg s
  have hS_card : Fintype.card ↥(S : Set V) = S.card := by convert Fintype.card_coe S
  have hcyc : (K.cyclesOfLengthLe s).card ≤ (H.cyclesOfLengthLe s).card :=
    card_cyclesOfLengthLe_induce_le H (S : Set V) s
  have hs0 : (0 : ℤ) ≤ (s : ℤ) + 1 := by omega
  have hgenZ : (K.graphGenus : ℤ) ≤ (H.graphGenus : ℤ) := Int.ofNat_le.mpr hKgen
  have hKEleZ : (K.edgeFinset.card : ℤ) ≤ (H.edgeFinset.card : ℤ) := Int.ofNat_le.mpr hKEle
  have hcycZ : ((K.cyclesOfLengthLe s).card : ℤ) ≤ ((H.cyclesOfLengthLe s).card : ℤ) :=
    Int.ofNat_le.mpr hcyc
  have hKex' : (K.edgeFinset.card : ℤ) - (Fintype.card ↥(S : Set V) : ℤ) =
      (H.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
    rw [hS_card]; exact hKexcess
  nlinarith

/-- Positive-threshold cleared integer Euler excess–girth genus lower bound (`1 ≤ s`):
`s * (|E(H)| - |V| + 2 - 2 * #(H.cyclesOfLengthLe (s - 1))) - 2 * |E(H)| ≤ 2 * s * g(H)`. -/
theorem euler_excess_girth_bound_int_of_pos {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hle : Fintype.card V ≤ H.edgeFinset.card) {s : ℕ} (hs : 1 ≤ s) :
    (s : ℤ) * ((H.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 2 -
        2 * ((H.cyclesOfLengthLe (s - 1)).card : ℤ)) - 2 * (H.edgeFinset.card : ℤ) ≤
      2 * (s : ℤ) * (H.graphGenus : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simpa using euler_excess_girth_bound_int hconn hle m

/-- **Euler Excess–Girth Genus Lower Bound (real form, natural threshold `s`)**: for any finite
connected simple graph `H` with `Fintype.card V ≤ H.edgeFinset.card` and any `s : ℕ`,
`|E(H)| - |V| + 2 - 2 * #(H.cyclesOfLengthLe s) - 2 * |E(H)| / (s + 1) ≤ 2 * H.graphGenus`. -/
theorem euler_excess_girth_bound_real {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hle : Fintype.card V ≤ H.edgeFinset.card) (s : ℕ) :
    (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
        2 * ((H.cyclesOfLengthLe s).card : ℝ) -
        2 * (H.edgeFinset.card : ℝ) / ((s + 1 : ℕ) : ℝ) ≤
      2 * (H.graphGenus : ℝ) := by
  have hint : (((s : ℤ) + 1) : ℝ) * ((H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
      2 * ((H.cyclesOfLengthLe s).card : ℝ)) - 2 * (H.edgeFinset.card : ℝ) ≤
      2 * (((s : ℤ) + 1) : ℝ) * (H.graphGenus : ℝ) := by
    exact_mod_cast euler_excess_girth_bound_int hconn hle s
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hcast : (((s : ℤ) + 1) : ℝ) = ((s + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at hint
  rw [sub_le_iff_le_add]
  have hmul : ((s + 1 : ℕ) : ℝ) * ((H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
      2 * ((H.cyclesOfLengthLe s).card : ℝ)) ≤
      ((s + 1 : ℕ) : ℝ) * (2 * (H.graphGenus : ℝ) +
        2 * (H.edgeFinset.card : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
    rw [mul_add, mul_div_cancel₀ _ hspos.ne']
    linarith
  exact le_of_mul_le_mul_left hmul hspos

/-- **Euler Excess–Girth Genus Lower Bound (real threshold `T > 0`)**: for any finite connected
simple graph `H` with `Fintype.card V ≤ H.edgeFinset.card` and every `T : ℝ` with `0 < T`,
`|E(H)| - |V| + 2 - 2 * #(H.cyclesOfLengthLe ⌊T⌋₊) - 2 * |E(H)| / T ≤ 2 * H.graphGenus`. -/
theorem euler_excess_girth_bound_threshold {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hle : Fintype.card V ≤ H.edgeFinset.card) {T : ℝ} (hT : 0 < T) :
    (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
        2 * ((H.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) -
        2 * (H.edgeFinset.card : ℝ) / T ≤
      2 * (H.graphGenus : ℝ) := by
  obtain ⟨S, _, hKconn, hKdeg, _, _, _, hKexcess, hKEle, hKgen⟩ :=
    exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset hconn hle
  let K := H.induce (S : Set V)
  have hcore := euler_excess_girth_bound_threshold_of_two_le_degree hKconn hKdeg hT
  have hS_card : Fintype.card ↥(S : Set V) = S.card := by convert Fintype.card_coe S
  have hcycR : ((K.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) ≤
      ((H.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) := by
    exact_mod_cast card_cyclesOfLengthLe_induce_le H (S : Set V) ⌊T⌋₊
  have hKEleR : (K.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by exact_mod_cast hKEle
  have hKdiv : 2 * (K.edgeFinset.card : ℝ) / T ≤ 2 * (H.edgeFinset.card : ℝ) / T :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  have hKgenR : (K.graphGenus : ℝ) ≤ (H.graphGenus : ℝ) := by exact_mod_cast hKgen
  have hKexR : (K.edgeFinset.card : ℝ) - (Fintype.card ↥(S : Set V) : ℝ) =
      (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) := by
    rw [hS_card]
    exact_mod_cast hKexcess
  linarith

/-- **Component-in-Ambient-Graph Excess–Girth Genus Lower Bound**: if `f : H →g G` is an injective
graph homomorphism from a finite connected graph `H` with `Fintype.card V ≤ H.edgeFinset.card` into
a finite graph `G`, then for every `T : ℝ` with `0 < T`,
`|E(H)| - |V| + 2 - 2 * #(G.cyclesOfLengthLe ⌊T⌋₊) - 2 * |E(G)| / T ≤ 2 * G.graphGenus`. -/
theorem euler_excess_girth_bound_threshold_of_hom_injective {V W : Type*} [Fintype V]
    [Fintype W] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : SimpleGraph W} [DecidableRel G.Adj] (f : H →g G) (hf : Function.Injective f)
    (hconn : H.Connected) (hle : Fintype.card V ≤ H.edgeFinset.card) {T : ℝ} (hT : 0 < T) :
    (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 2 -
        2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) -
        2 * (G.edgeFinset.card : ℝ) / T ≤
      2 * (G.graphGenus : ℝ) := by
  have hH := euler_excess_girth_bound_threshold hconn hle hT
  have hcyc : ((H.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) ≤
      ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) := by
    exact_mod_cast card_cyclesOfLengthLe_le_of_hom_injective f hf ⌊T⌋₊
  have hE : (H.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast card_edgeFinset_le_of_hom_injective f hf
  have hEdiv : 2 * (H.edgeFinset.card : ℝ) / T ≤ 2 * (G.edgeFinset.card : ℝ) / T :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  have hgen : (H.graphGenus : ℝ) ≤ (G.graphGenus : ℝ) := by
    exact_mod_cast graphGenus_le_of_hom_injective f hf
  linarith

/-- **Connected-Component Excess–Girth Genus Lower Bound**: specialization of
`euler_excess_girth_bound_threshold_of_hom_injective` to any connected component `c` of `G` with
`Fintype.card c.supp ≤ c.toSimpleGraph.edgeFinset.card`. -/
theorem ConnectedComponent.euler_excess_girth_bound_threshold {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c.supp] [DecidableRel c.toSimpleGraph.Adj]
    (hle : Fintype.card c.supp ≤ c.toSimpleGraph.edgeFinset.card)
    {T : ℝ} (hT : 0 < T) :
    (c.toSimpleGraph.edgeFinset.card : ℝ) - (Fintype.card c.supp : ℝ) + 2 -
        2 * ((G.cyclesOfLengthLe ⌊T⌋₊).card : ℝ) -
        2 * (G.edgeFinset.card : ℝ) / T ≤
      2 * (G.graphGenus : ℝ) :=
  euler_excess_girth_bound_threshold_of_hom_injective c.toSimpleGraph_hom Subtype.val_injective
    c.connected_toSimpleGraph hle hT

end ExcessGirthGenus

/-! ### 5. Concrete Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Independent girth–genus non-planarity witness: applying `euler_excess_girth_bound_real` at
`s = 3` to the triangle-free connected graph $K_{3,3}$ (`6` vertices, `9` edges) proves
`1 ≤ graphGenus K_{3,3}`. -/
theorem one_le_graphGenus_completeBipartiteGraph_fin_three :
    1 ≤ (completeBipartiteGraph (Fin 3) (Fin 3)).graphGenus := by
  classical
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hconn : K.Connected := ⟨by
    rintro (i | j) (i' | j')
    · exact (Adj.reachable (by simp [K] : K.Adj (Sum.inl i) (Sum.inr 0))).trans
        (Adj.reachable (by simp [K] : K.Adj (Sum.inr 0) (Sum.inl i')))
    · exact Adj.reachable (by simp [K] : K.Adj (Sum.inl i) (Sum.inr j'))
    · exact Adj.reachable (by simp [K] : K.Adj (Sum.inr j) (Sum.inl i'))
    · exact (Adj.reachable (by simp [K] : K.Adj (Sum.inr j) (Sum.inl 0))).trans
        (Adj.reachable (by simp [K] : K.Adj (Sum.inl 0) (Sum.inr j')))⟩
  have hV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hE : K.edgeFinset.card = 9 := by
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hdegL : ∀ i : Fin 3, K.degree (Sum.inl i) = 3 := fun i ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    have hdegR : ∀ j : Fin 3, K.degree (Sum.inr j) = 3 := fun j ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
    rw [Fintype.sum_sum_type] at hsum
    simp only [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  have hcf : K.CliqueFree 3 :=
    (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)).cliqueFree (by decide)
  have hcyc : K.cyclesOfLengthLe 3 = ∅ := hcf.cyclesOfLengthLe_three_eq_empty
  have hbound := euler_excess_girth_bound_real hconn (by omega) 3
  rw [hV, hE, hcyc, Finset.card_empty] at hbound
  norm_num at hbound
  have hgR : (0 : ℝ) < (K.graphGenus : ℝ) := by linarith
  exact Nat.cast_pos.mp hgR

/-- Benchmark $6$-vertex graph consisting of $K_4$ on `{0, 1, 2, 3}` with a length-`2` pendant
path `0 — 4 — 5` attached at `0`. -/
def k4PlusTailTwo : SimpleGraph (Fin 6) where
  Adj i j :=
    (i ≠ j ∧ i.val < 4 ∧ j.val < 4) ∨
      (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨hne, hi, hj⟩ | h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hne, _, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all⟩

instance instDecidableRelK4PlusTailTwoAdj : DecidableRel k4PlusTailTwo.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    ((i ≠ j ∧ i.val < 4 ∧ j.val < 4) ∨
      (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)))

/-- Iterative $2$-core witness on `k4PlusTailTwo`: vertex `5` has degree `1` and vertex `4` has
degree `2`, so $1$-step pendant pruning stops at `{0, 1, 2, 3, 4}`, whereas iterative $2$-core
extraction isolates the unique $4$-vertex `K_4` core `S = {0, 1, 2, 3}` with `|S| = 4`, `6` edges,
excess `2 = 8 - 6`, and genus `0`. -/
theorem twoCore_witness_k4PlusTailTwo :
    k4PlusTailTwo.Connected ∧
      Fintype.card (Fin 6) < k4PlusTailTwo.edgeFinset.card ∧
      k4PlusTailTwo.degree 5 = 1 ∧
      k4PlusTailTwo.degree 4 = 2 ∧
      ∀ S : Finset (Fin 6), S.Nonempty →
        (∀ u : ↥(S : Set (Fin 6)), 2 ≤ (k4PlusTailTwo.induce (S : Set (Fin 6))).degree u) →
        (k4PlusTailTwo.induce (S : Set (Fin 6))).edgeFinset.card + Fintype.card (Fin 6) =
          k4PlusTailTwo.edgeFinset.card + S.card →
        S = {0, 1, 2, 3} ∧ S.card = 4 ∧
          (k4PlusTailTwo.induce (S : Set (Fin 6))).edgeFinset.card = 6 ∧
          (k4PlusTailTwo.induce (S : Set (Fin 6))).graphGenus = 0 := by
  have h0 : ∀ v : Fin 6, k4PlusTailTwo.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : k4PlusTailTwo.Adj 0 4)).trans
        (Adj.reachable (by decide : k4PlusTailTwo.Adj 4 5))
  have hconn : k4PlusTailTwo.Connected := ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hE : k4PlusTailTwo.edgeFinset.card = 8 := by decide
  have hd5 : k4PlusTailTwo.degree 5 = 1 := by decide
  have hd4 : k4PlusTailTwo.degree 4 = 2 := by decide
  refine ⟨hconn, by rw [Fintype.card_fin, hE]; decide, hd5, hd4, fun S _ hdeg hcardEq ↦ ?_⟩
  have h5 : (5 : Fin 6) ∉ S := by
    intro h5
    have hd := hdeg ⟨5, Finset.mem_coe.mpr h5⟩
    have hle : (k4PlusTailTwo.induce (S : Set (Fin 6))).degree ⟨5, Finset.mem_coe.mpr h5⟩ ≤
        k4PlusTailTwo.degree 5 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ Finset.mem_coe.mpr
          ((mem_neighborFinset k4PlusTailTwo 5 w.1).mpr
            ((mem_neighborFinset (k4PlusTailTwo.induce (S : Set (Fin 6)))
              ⟨5, Finset.mem_coe.mpr h5⟩ w).mp (Finset.mem_coe.mp hw))))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    omega
  have h4 : (4 : Fin 6) ∉ S := by
    intro h4
    have hd := hdeg ⟨4, Finset.mem_coe.mpr h4⟩
    rw [← card_neighborFinset_eq_degree] at hd
    have hle1 : ((k4PlusTailTwo.induce (S : Set (Fin 6))).neighborFinset
        ⟨4, Finset.mem_coe.mpr h4⟩).card ≤ 1 := by
      by_cases h0S : (0 : Fin 6) ∈ S
      · have hsub' : (k4PlusTailTwo.induce (S : Set (Fin 6))).neighborFinset
            ⟨4, Finset.mem_coe.mpr h4⟩ ⊆
            ({⟨0, Finset.mem_coe.mpr h0S⟩} : Finset ↥(S : Set (Fin 6))) := by
          intro w hw
          refine Finset.mem_singleton.mpr (Subtype.ext ?_)
          have hadj := (mem_neighborFinset (k4PlusTailTwo.induce (S : Set (Fin 6))) _ _).mp hw
          rcases hadj with ⟨_, h4lt, _⟩ | ⟨h40, _⟩ | ⟨_, hw0⟩ | ⟨_, hw5⟩ | ⟨h45, _⟩
          · simp at h4lt
          · simp at h40
          · exact hw0
          · exact (h5 (hw5 ▸ w.2)).elim
          · simp at h45
        exact (Finset.card_le_card hsub').trans (by simp)
      · have hempty : (k4PlusTailTwo.induce (S : Set (Fin 6))).neighborFinset
            ⟨4, Finset.mem_coe.mpr h4⟩ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hadj := (mem_neighborFinset (k4PlusTailTwo.induce (S : Set (Fin 6))) _ _).mp hw
          rcases hadj with ⟨_, h4lt, _⟩ | ⟨h40, _⟩ | ⟨_, hw0⟩ | ⟨_, hw5⟩ | ⟨h45, _⟩
          · simp at h4lt
          · simp at h40
          · exact h0S (hw0 ▸ w.2)
          · exact h5 (hw5 ▸ w.2)
          · simp at h45
        simp [hempty]
    omega
  have hS_sub : S ⊆ {0, 1, 2, 3} := by
    intro x hx
    fin_cases x <;> first | exact absurd hx h4 | exact absurd hx h5 | decide
  have hS_le4 : S.card ≤ 4 :=
    (Finset.card_le_card hS_sub).trans (by decide : ({0, 1, 2, 3} : Finset (Fin 6)).card ≤ 4)
  have hcardS : Fintype.card ↥(S : Set (Fin 6)) = S.card := by convert Fintype.card_coe S
  have hK_le : (k4PlusTailTwo.induce (S : Set (Fin 6))).edgeFinset.card ≤
      Nat.choose S.card 2 := by
    have h1 := Finset.card_le_card
      (edgeFinset_mono (le_top : k4PlusTailTwo.induce (S : Set (Fin 6)) ≤ ⊤))
    rw [card_edgeFinset_top_eq_card_choose_two, hcardS] at h1
    exact h1
  rw [Fintype.card_fin, hE] at hcardEq
  have hchoose : S.card + 2 ≤ Nat.choose S.card 2 := by omega
  have hS_eq4 : S.card = 4 := by
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with
        h | h | h | h | h <;> rw [h] at hchoose
    · simp at hchoose
    · simp at hchoose
    · simp at hchoose
    · simp at hchoose
    · exact h
  have hS_eq : S = {0, 1, 2, 3} :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_eq4]; decide)
  have hK_E : (k4PlusTailTwo.induce (S : Set (Fin 6))).edgeFinset.card = 6 := by omega
  have hK_gen : (k4PlusTailTwo.induce (S : Set (Fin 6))).graphGenus = 0 := by
    have hle_top : (k4PlusTailTwo.induce (S : Set (Fin 6))).graphGenus ≤
        (⊤ : SimpleGraph ↥(S : Set (Fin 6))).graphGenus :=
      graphGenus_le_of_le le_top
    let iso4 : (⊤ : SimpleGraph ↥(S : Set (Fin 6))) ≃g (⊤ : SimpleGraph (Fin 4)) :=
      { toEquiv := Fintype.equivFinOfCardEq (by rw [hcardS, hS_eq4])
        map_rel_iff' := by simp }
    rw [iso4.graphGenus_eq, graphGenus_top_fin_four] at hle_top
    exact Nat.eq_zero_of_le_zero hle_top
  exact ⟨hS_eq, hS_eq4, hK_E, hK_gen⟩

/-- Instantiating `exists_connected_induce_minDegree_ge_two_of_card_lt_edgeFinset` on
`k4PlusTailTwo` recovers the unique `4`-vertex $K_4$ core `S = {0, 1, 2, 3}` with `6` edges,
minimum degree at least `2`, and genus `0`. -/
theorem exists_twoCore_k4PlusTailTwo :
    ∃ S : Finset (Fin 6), S = {0, 1, 2, 3} ∧
      (k4PlusTailTwo.induce (S : Set (Fin 6))).Connected ∧
      2 ≤ (k4PlusTailTwo.induce (S : Set (Fin 6))).minDegree ∧
      (k4PlusTailTwo.induce (S : Set (Fin 6))).edgeFinset.card = 6 ∧
      (k4PlusTailTwo.induce (S : Set (Fin 6))).graphGenus = 0 := by
  obtain ⟨hconn, hlt, _, _, huniq⟩ := twoCore_witness_k4PlusTailTwo
  obtain ⟨S, hSne, hKconn, hKdeg, hKmin, _, _, hKid, _, _, _⟩ :=
    exists_connected_induce_minDegree_ge_two_of_card_lt_edgeFinset hconn hlt
  obtain ⟨hS, _, hKE, hKgen⟩ := huniq S hSne hKdeg hKid
  exact ⟨S, hS, hKconn, hKmin, hKE, hKgen⟩

/-- Sharpness counterexample showing that `Fintype.card V ≤ H.edgeFinset.card` is indispensable in
both `exists_connected_induce_minDegree_ge_two_of_card_le_edgeFinset` and
`euler_excess_girth_bound_real`: the connected tree `pathGraph 4` has `|V| = 4`, `|E| = 3`,
`graphGenus = 0`, no nonempty induced subgraph of minimum degree `≥ 2`, and violates the
`s = 6` excess–girth genus inequality. -/
theorem not_twoCore_and_not_girth_genus_bound_pathGraph_four :
    (pathGraph 4).Connected ∧
      Fintype.card (Fin 4) = 4 ∧
      (pathGraph 4).edgeFinset.card = 3 ∧
      (pathGraph 4).graphGenus = 0 ∧
      (¬ ∃ S : Finset (Fin 4), S.Nonempty ∧
          ∀ u : ↥(S : Set (Fin 4)), 2 ≤ ((pathGraph 4).induce (S : Set (Fin 4))).degree u) ∧
      ¬ ((pathGraph 4).edgeFinset.card : ℝ) - (Fintype.card (Fin 4) : ℝ) + 2 -
          2 * (((pathGraph 4).cyclesOfLengthLe 6).card : ℝ) -
          2 * ((pathGraph 4).edgeFinset.card : ℝ) / ((6 + 1 : ℕ) : ℝ) ≤
        2 * ((pathGraph 4).graphGenus : ℝ) := by
  classical
  have h0 : ∀ v : Fin 4, (pathGraph 4).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by decide : (pathGraph 4).Adj 1 2))
    · exact ((Adj.reachable (by decide : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by decide : (pathGraph 4).Adj 1 2))).trans
        (Adj.reachable (by decide : (pathGraph 4).Adj 2 3))
  have hconn : (pathGraph 4).Connected := ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hE : (pathGraph 4).edgeFinset.card = 3 := by decide
  have hgen : (pathGraph 4).graphGenus = 0 :=
    Nat.eq_zero_of_le_zero ((graphGenus_le_of_le le_top).trans graphGenus_top_fin_four.le)
  have hAcyc : (pathGraph 4).IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq Fin.val fun v u w hvu hvw hu hw ↦ by
      rw [pathGraph_adj] at hvu hvw
      have h1 : u.val + 1 = v.val := by omega
      have h2 : w.val + 1 = v.val := by omega
      exact Fin.ext (by omega)
  have hnoCore : ¬ ∃ S : Finset (Fin 4), S.Nonempty ∧
      ∀ u : ↥(S : Set (Fin 4)), 2 ≤ ((pathGraph 4).induce (S : Set (Fin 4))).degree u := by
    rintro ⟨S, hSne, hdeg⟩
    have hne : Nonempty ↥(S : Set (Fin 4)) := ⟨⟨hSne.choose, Finset.mem_coe.mpr hSne.choose_spec⟩⟩
    have hAcycS : ((pathGraph 4).induce (S : Set (Fin 4))).IsAcyclic :=
      hAcyc.embedding (Embedding.induce (S : Set (Fin 4)))
    obtain ⟨u, hu⟩ := hAcycS.exists_degree_le_one
    have hu2 := hdeg u
    omega
  have hcyc : (pathGraph 4).cyclesOfLengthLe 6 = ∅ := hAcyc.cyclesOfLengthLe_eq_empty 6
  refine ⟨hconn, Fintype.card_fin 4, hE, hgen, hnoCore, ?_⟩
  rw [Fintype.card_fin, hE, hgen, hcyc, Finset.card_empty]
  norm_num

end Witnesses

end SimpleGraph
