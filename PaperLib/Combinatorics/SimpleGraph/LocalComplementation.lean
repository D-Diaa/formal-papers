module

public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Kotzig–Bouchet Local Complementation, Edge Pivoting, and Clique–Star Orbits

This module develops the foundational combinatorics and algebra of Kotzig–Bouchet local
complementation, free-monoid word actions, local equivalence, connectivity invariants, edge
pivoting, and complete-to-star orbits on simple graphs over arbitrary vertex types:

1. **Kotzig–Bouchet local complementation and word actions**
   (`PaperLib.SimpleGraph.localComplement`, `PaperLib.SimpleGraph.localComplementEquiv`,
   `PaperLib.SimpleGraph.localComplementWord`, `PaperLib.SimpleGraph.GraphWordEquiv`,
   `PaperLib.SimpleGraph.IsLocallyEquivalent`, `PaperLib.SimpleGraph.localEquivalenceSetoid`):
   decidability-free adjacency formulation, piecewise neighborhood toggle rules, preservation of
   the pivot neighborhood, involutivity, word reversal cancellation, graph isomorphism equivariance
   (`PaperLib.SimpleGraph.Iso.localComplement`, `PaperLib.SimpleGraph.Iso.localComplementWord`),
   and word/local equivalence relations.
2. **Isolation, reachability, connectedness, and independent-neighborhood cliques**: exact
   invariance of `SimpleGraph.IsIsolated`, `SimpleGraph.Reachable`, `SimpleGraph.Preconnected`,
   and `SimpleGraph.Connected` under single and iterated local complementation, together with the
   bridge turning any independent subset of `G.neighborSet a` into a clique (and a connected
   induced subgraph when nonempty) in `localComplement G a`
   (`PaperLib.SimpleGraph.isClique_localComplement_of_isIndepSet`,
   `PaperLib.SimpleGraph.connected_induce_localComplement_of_isIndepSet`).
3. **Edge pivoting and the Sabidussi–Bouchet six-step braid identity**
   (`PaperLib.SimpleGraph.edgePivot`): explicit adjacency characterization of
   `edgePivot G a b = localComplementWord G [a, b, a]` across an edge `G.Adj a b`, symmetry
   `edgePivot G a b = edgePivot G b a` (`PaperLib.SimpleGraph.edgePivot_comm`), involutivity
   `edgePivot (edgePivot G a b) a b = G` (`PaperLib.SimpleGraph.edgePivot_edgePivot`), and the
   six-step alternating identity `localComplementWord G [a, b, a, b, a, b] = G`
   (`PaperLib.SimpleGraph.localComplementWord_alternating_six`).
4. **Clique–star orbit structure**: transition identities between `⊤` and `SimpleGraph.starGraph`
   (`PaperLib.SimpleGraph.localComplement_top_eq_starGraph`,
   `PaperLib.SimpleGraph.localComplement_starGraph_self`,
   `PaperLib.SimpleGraph.localComplement_starGraph_of_ne`,
   `PaperLib.SimpleGraph.localComplementWord_starGraph_pair`), injectivity of `starGraph` and
   distinctness from `⊤` when `3 ≤ Fintype.card V` (`PaperLib.SimpleGraph.starGraph_injective`,
   `PaperLib.SimpleGraph.top_ne_starGraph`), and the exact finiteness-free orbit theorem
   `PaperLib.SimpleGraph.isLocallyEquivalent_top_iff`.
5. **Concrete finite benchmarks and sharpness witnesses** on `Fin 3` and `Fin 2`:
   `PaperLib.SimpleGraph.localComplement_pathGraph_three_center`,
   `PaperLib.SimpleGraph.not_isLocallyEquivalent_top_edge_fin3`,
   `PaperLib.SimpleGraph.starGraph_fin2_eq_top`, and
   `PaperLib.SimpleGraph.starGraph_zero_eq_starGraph_one_fin2`.

## Main declarations

- `PaperLib.SimpleGraph.localComplement`, `PaperLib.SimpleGraph.localComplementEquiv`,
  `PaperLib.SimpleGraph.localComplement_localComplement`,
  `PaperLib.SimpleGraph.localComplementWord`,
  `PaperLib.SimpleGraph.localComplementWord_reverse_cancel`: single-vertex and iterated local
  complementation and their involution laws.
- `PaperLib.SimpleGraph.Iso.localComplement`, `PaperLib.SimpleGraph.Iso.localComplementWord`:
  equivariance of single and iterated local complementation under graph isomorphisms.
- `PaperLib.SimpleGraph.GraphWordEquiv`, `PaperLib.SimpleGraph.IsLocallyEquivalent`,
  `PaperLib.SimpleGraph.equivalence_isLocallyEquivalent`,
  `PaperLib.SimpleGraph.localEquivalenceSetoid`: word equivalence and local equivalence on
  `SimpleGraph V`.
- `PaperLib.SimpleGraph.isIsolated_localComplement_iff`,
  `PaperLib.SimpleGraph.Adj.reachable_localComplement`,
  `PaperLib.SimpleGraph.reachable_localComplement_iff`,
  `PaperLib.SimpleGraph.connected_localComplement_iff`,
  `PaperLib.SimpleGraph.isClique_localComplement_of_isIndepSet`,
  `PaperLib.SimpleGraph.connected_induce_localComplement_of_isIndepSet`: connectivity invariants
  and the independent-neighborhood clique bridge.
- `PaperLib.SimpleGraph.edgePivot`, `PaperLib.SimpleGraph.edgePivot_adj_of_adj`,
  `PaperLib.SimpleGraph.edgePivot_comm`, `PaperLib.SimpleGraph.edgePivot_edgePivot`,
  `PaperLib.SimpleGraph.localComplementWord_alternating_six`: edge pivoting along `G.Adj a b`,
  three-letter braid symmetry, involutivity, and six-step cancellation.
- `PaperLib.SimpleGraph.localComplement_top_eq_starGraph`,
  `PaperLib.SimpleGraph.localComplement_starGraph_self`,
  `PaperLib.SimpleGraph.localComplement_starGraph_of_ne`,
  `PaperLib.SimpleGraph.starGraph_injective`, `PaperLib.SimpleGraph.top_ne_starGraph`,
  `PaperLib.SimpleGraph.isLocallyEquivalent_top_iff`: clique–star orbit calculus and exact
  characterization of the local-equivalence class of `⊤`.
- `PaperLib.SimpleGraph.localComplement_pathGraph_three_center`,
  `PaperLib.SimpleGraph.not_isLocallyEquivalent_top_edge_fin3`,
  `PaperLib.SimpleGraph.starGraph_fin2_eq_top`,
  `PaperLib.SimpleGraph.starGraph_zero_eq_starGraph_one_fin2`: finite benchmarks and sharpness of
  `3 ≤ Fintype.card V`.
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Kotzig–Bouchet local complementation, word actions, and local equivalence -/

section LocalComplement

variable {V W : Type*}

/-- The **Kotzig–Bouchet local complement** `localComplement G a` of a simple graph `G` at a pivot
vertex `a`: distinct vertices `x` and `y` have their adjacency toggled when both are adjacent to
`a` in `G`, and retain their `G`-adjacency otherwise. Formulated without decidability assumptions
on `V` or `G.Adj`. -/
@[expose]
def localComplement (G : SimpleGraph V) (a : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬(G.Adj a x ∧ G.Adj a y))
  symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, by rw [G.adj_comm, and_comm]; exact hiff⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.localComplement`. -/
theorem localComplement_def (G : SimpleGraph V) (a : V) :
    localComplement G a =
      { Adj := fun x y ↦ x ≠ y ∧ (G.Adj x y ↔ ¬(G.Adj a x ∧ G.Adj a y))
        symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, by rw [G.adj_comm, and_comm]; exact hiff⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Decidability of adjacency in `localComplement G a` when `V` has decidable equality and `G.Adj`
is decidable. -/
instance instDecidableRelLocalComplementAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) : DecidableRel (localComplement G a).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (G.Adj x y ↔ ¬(G.Adj a x ∧ G.Adj a y))) Iff.rfl

/-- Characterization of adjacency in `localComplement G a`. -/
@[simp, grind =]
theorem localComplement_adj {G : SimpleGraph V} {a x y : V} :
    (localComplement G a).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ ¬(G.Adj a x ∧ G.Adj a y)) :=
  Iff.rfl

/-- Between two distinct neighbors `x` and `y` of `a`, local complementation at `a` complements
adjacency. -/
theorem localComplement_adj_of_adj_of_adj {G : SimpleGraph V} {a x y : V} (hne : x ≠ y)
    (hx : G.Adj a x) (hy : G.Adj a y) :
    (localComplement G a).Adj x y ↔ ¬G.Adj x y := by
  simp [hne, hx, hy]

/-- If `x` is not adjacent to `a` in `G`, local complementation at `a` leaves adjacency between `x`
and `y` unchanged. -/
theorem localComplement_adj_of_not_adj_left {G : SimpleGraph V} {a x y : V} (hx : ¬G.Adj a x) :
    (localComplement G a).Adj x y ↔ G.Adj x y := by
  simp only [localComplement_adj, hx, false_and, not_false_eq_true, iff_true, and_iff_right_iff_imp]
  exact G.ne_of_adj

/-- If `y` is not adjacent to `a` in `G`, local complementation at `a` leaves adjacency between `x`
and `y` unchanged. -/
theorem localComplement_adj_of_not_adj_right {G : SimpleGraph V} {a x y : V} (hy : ¬G.Adj a y) :
    (localComplement G a).Adj x y ↔ G.Adj x y := by
  simp only [localComplement_adj, hy, and_false, not_false_eq_true, iff_true, and_iff_right_iff_imp]
  exact G.ne_of_adj

/-- Local complementation at `a` preserves all edges incident to `a` on the left. -/
@[simp high]
theorem localComplement_adj_self_left {G : SimpleGraph V} {a x : V} :
    (localComplement G a).Adj a x ↔ G.Adj a x :=
  localComplement_adj_of_not_adj_left (G.loopless.irrefl a)

/-- Local complementation at `a` preserves all edges incident to `a` on the right. -/
@[simp high]
theorem localComplement_adj_self_right {G : SimpleGraph V} {a x : V} :
    (localComplement G a).Adj x a ↔ G.Adj x a :=
  localComplement_adj_of_not_adj_right (G.loopless.irrefl a)

/-- Local complementation at `a` preserves the open neighborhood `G.neighborSet a`. -/
@[simp]
theorem neighborSet_localComplement_self (G : SimpleGraph V) (a : V) :
    (localComplement G a).neighborSet a = G.neighborSet a := by
  ext x
  simp

/-- Local complementation fixes the edgeless graph `⊥`. -/
@[simp high]
theorem localComplement_bot (a : V) : localComplement (⊥ : SimpleGraph V) a = ⊥ := by
  ext x y
  simp

/-- Local complementation at an isolated vertex `a` fixes `G`. -/
@[simp]
theorem localComplement_of_isIsolated {G : SimpleGraph V} {a : V} (ha : G.IsIsolated a) :
    localComplement G a = G := by
  ext x y
  exact localComplement_adj_of_not_adj_left (ha x)

/-- **Involutivity of local complementation**: applying `localComplement` twice at the same vertex
restores the original graph. -/
@[simp]
theorem localComplement_localComplement (G : SimpleGraph V) (a : V) :
    localComplement (localComplement G a) a = G := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases ha : G.Adj a x ∧ G.Adj a y <;>
      simp [localComplement_adj, hxy, ha]

/-- Single-vertex local complementation at `a` as a self-inverse permutation of `SimpleGraph V`. -/
@[expose]
def localComplementEquiv (a : V) : SimpleGraph V ≃ SimpleGraph V where
  toFun G := localComplement G a
  invFun G := localComplement G a
  left_inv G := localComplement_localComplement G a
  right_inv G := localComplement_localComplement G a

/-- Forward evaluation of `PaperLib.SimpleGraph.localComplementEquiv`. -/
@[simp]
theorem localComplementEquiv_apply (a : V) (G : SimpleGraph V) :
    localComplementEquiv a G = localComplement G a := rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.localComplementEquiv`. -/
@[simp]
theorem localComplementEquiv_symm_apply (a : V) (G : SimpleGraph V) :
    (localComplementEquiv a).symm G = localComplement G a := rfl

/-- `PaperLib.SimpleGraph.localComplementEquiv a` is equal to its own inverse. -/
theorem localComplementEquiv_symm (a : V) :
    (localComplementEquiv a).symm = localComplementEquiv a := rfl

/-- **Iterated local complementation** along a word `w : List V`, applied from left to right via
`w.foldl localComplement G`. -/
@[expose]
def localComplementWord (G : SimpleGraph V) (w : List V) : SimpleGraph V :=
  w.foldl localComplement G

/-- Definitional unfolding of `PaperLib.SimpleGraph.localComplementWord`. -/
theorem localComplementWord_def (G : SimpleGraph V) (w : List V) :
    localComplementWord G w = w.foldl localComplement G := rfl

/-- Decidability of adjacency in `localComplementWord G w` when `V` has decidable equality and
`G.Adj` is decidable. -/
instance instDecidableRelLocalComplementWordAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : List V) : DecidableRel (localComplementWord G w).Adj := by
  induction w generalizing G with
  | nil => exact ‹DecidableRel G.Adj›
  | cons a w ih => exact ih (localComplement G a)

/-- Iterated local complementation along the empty word acts as the identity. -/
@[simp]
theorem localComplementWord_nil (G : SimpleGraph V) : localComplementWord G [] = G := rfl

/-- Iterated local complementation along `a :: w` complements at `a` first and then acts by `w`. -/
@[simp]
theorem localComplementWord_cons (G : SimpleGraph V) (a : V) (w : List V) :
    localComplementWord G (a :: w) = localComplementWord (localComplement G a) w := rfl

/-- Iterated local complementation along a singleton word `[a]` equals `localComplement G a`. -/
theorem localComplementWord_singleton (G : SimpleGraph V) (a : V) :
    localComplementWord G [a] = localComplement G a := rfl

/-- Iterated local complementation converts word concatenation `u ++ v` into sequential
composition. -/
@[simp]
theorem localComplementWord_append (G : SimpleGraph V) (u v : List V) :
    localComplementWord G (u ++ v) = localComplementWord (localComplementWord G u) v := by
  simp [localComplementWord_def]

/-- Iterated local complementation along `w ++ [a]` applies `localComplement · a` after `w`. -/
theorem localComplementWord_concat (G : SimpleGraph V) (w : List V) (a : V) :
    localComplementWord G (w ++ [a]) = localComplement (localComplementWord G w) a := by
  simp

/-- Two consecutive local complementations at the same vertex cancel: `G * [a, a] = G`. -/
theorem localComplementWord_pair (G : SimpleGraph V) (a : V) :
    localComplementWord G [a, a] = G := by
  simp

/-- Deleting or inserting an adjacent duplicate pair `[a, a]` inside a word leaves the resulting
graph unchanged. -/
theorem localComplementWord_append_pair_append (G : SimpleGraph V) (u v : List V) (a : V) :
    localComplementWord G (u ++ [a, a] ++ v) = localComplementWord G (u ++ v) := by
  simp

/-- **Word reversal cancellation**: applying `w.reverse` after `w` restores `G`. -/
@[simp]
theorem localComplementWord_reverse_cancel (G : SimpleGraph V) (w : List V) :
    localComplementWord (localComplementWord G w) w.reverse = G := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih => simp [ih (localComplement G a)]

/-- **Isomorphism equivariance of local complementation**: a graph isomorphism `e : G ≃g H` induces
a graph isomorphism `localComplement G a ≃g localComplement H (e a)` with the same underlying
vertex equivalence. -/
@[expose]
def Iso.localComplement {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (a : V) :
    localComplement G a ≃g localComplement H (e a) where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [localComplement_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_adj_iff]

/-- Underlying forward map of `PaperLib.SimpleGraph.Iso.localComplement`. -/
@[simp]
theorem Iso.localComplement_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (a x : V) :
    Iso.localComplement e a x = e x := rfl

/-- Underlying inverse map of `PaperLib.SimpleGraph.Iso.localComplement`. -/
@[simp]
theorem Iso.localComplement_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a : V) (y : W) :
    (Iso.localComplement e a).symm y = e.symm y := rfl

/-- **Isomorphism equivariance of iterated local complementation**: a graph isomorphism `e : G ≃g H`
induces a graph isomorphism `localComplementWord G w ≃g localComplementWord H (w.map e)` with the
same underlying vertex equivalence. -/
@[expose]
def Iso.localComplementWord {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (w : List V) :
    localComplementWord G w ≃g localComplementWord H (w.map e) where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    induction w generalizing G H with
    | nil => exact e.map_adj_iff
    | cons a w ih => exact ih (Iso.localComplement e a)

/-- Underlying forward map of `PaperLib.SimpleGraph.Iso.localComplementWord`. -/
@[simp]
theorem Iso.localComplementWord_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : List V) (x : V) :
    Iso.localComplementWord e w x = e x := rfl

/-- Underlying inverse map of `PaperLib.SimpleGraph.Iso.localComplementWord`. -/
@[simp]
theorem Iso.localComplementWord_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : List V) (y : W) :
    (Iso.localComplementWord e w).symm y = e.symm y := rfl

/-- **Graph-relative word equivalence**: two words `w` and `w'` over `V` are `G`-word equivalent if
they produce the same graph under iterated local complementation on `G`. -/
@[expose]
def GraphWordEquiv (G : SimpleGraph V) (w w' : List V) : Prop :=
  localComplementWord G w = localComplementWord G w'

/-- Definitional unfolding of `PaperLib.SimpleGraph.GraphWordEquiv`. -/
theorem graphWordEquiv_def (G : SimpleGraph V) (w w' : List V) :
    GraphWordEquiv G w w' = (localComplementWord G w = localComplementWord G w') := rfl

/-- Characterization of `PaperLib.SimpleGraph.GraphWordEquiv`. -/
@[simp, grind =]
theorem graphWordEquiv_iff {G : SimpleGraph V} {w w' : List V} :
    GraphWordEquiv G w w' ↔ localComplementWord G w = localComplementWord G w' := Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.GraphWordEquiv`. -/
@[refl]
protected theorem GraphWordEquiv.refl (G : SimpleGraph V) (w : List V) : GraphWordEquiv G w w :=
  rfl

/-- Symmetry of `PaperLib.SimpleGraph.GraphWordEquiv`. -/
@[symm]
protected theorem GraphWordEquiv.symm {G : SimpleGraph V} {w w' : List V}
    (h : GraphWordEquiv G w w') : GraphWordEquiv G w' w :=
  Eq.symm h

/-- Transitivity of `PaperLib.SimpleGraph.GraphWordEquiv`. -/
@[trans]
protected theorem GraphWordEquiv.trans {G : SimpleGraph V} {w₁ w₂ w₃ : List V}
    (h₁₂ : GraphWordEquiv G w₁ w₂) (h₂₃ : GraphWordEquiv G w₂ w₃) : GraphWordEquiv G w₁ w₃ :=
  Eq.trans h₁₂ h₂₃

/-- Compositional concatenation congruence for `PaperLib.SimpleGraph.GraphWordEquiv`. -/
theorem GraphWordEquiv.append {G : SimpleGraph V} {u₁ u₂ v₁ v₂ : List V}
    (hu : GraphWordEquiv G u₁ u₂) (hv : GraphWordEquiv (localComplementWord G u₁) v₁ v₂) :
    GraphWordEquiv G (u₁ ++ v₁) (u₂ ++ v₂) := by
  simp only [graphWordEquiv_iff, localComplementWord_append] at hu hv ⊢
  rw [hv, hu]

/-- Right-concatenation congruence for `PaperLib.SimpleGraph.GraphWordEquiv`. -/
theorem GraphWordEquiv.append_right {G : SimpleGraph V} {w₁ w₂ : List V}
    (h : GraphWordEquiv G w₁ w₂) (u : List V) :
    GraphWordEquiv G (w₁ ++ u) (w₂ ++ u) :=
  h.append (.refl _ u)

/-- Left-concatenation congruence for `PaperLib.SimpleGraph.GraphWordEquiv`. -/
theorem GraphWordEquiv.append_left {G : SimpleGraph V} {u w₁ w₂ : List V}
    (h : GraphWordEquiv (localComplementWord G u) w₁ w₂) :
    GraphWordEquiv G (u ++ w₁) (u ++ w₂) :=
  (GraphWordEquiv.refl G u).append h

/-- `PaperLib.SimpleGraph.GraphWordEquiv G` is an equivalence relation on `List V`. -/
theorem equivalence_graphWordEquiv (G : SimpleGraph V) : Equivalence (GraphWordEquiv G) :=
  ⟨GraphWordEquiv.refl G, GraphWordEquiv.symm, GraphWordEquiv.trans⟩

/-- **Local equivalence** of simple graphs: `G` and `H` are locally equivalent if `H` is obtained
from `G` by a finite sequence of local complementations. -/
@[expose]
def IsLocallyEquivalent (G H : SimpleGraph V) : Prop :=
  ∃ w : List V, localComplementWord G w = H

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLocallyEquivalent`. -/
theorem isLocallyEquivalent_def (G H : SimpleGraph V) :
    IsLocallyEquivalent G H = ∃ w : List V, localComplementWord G w = H := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsLocallyEquivalent`. -/
@[grind =]
theorem isLocallyEquivalent_iff {G H : SimpleGraph V} :
    IsLocallyEquivalent G H ↔ ∃ w : List V, localComplementWord G w = H := Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.IsLocallyEquivalent`. -/
@[refl]
protected theorem IsLocallyEquivalent.refl (G : SimpleGraph V) : IsLocallyEquivalent G G :=
  ⟨[], rfl⟩

/-- Any graph `G` is locally equivalent to its single-vertex local complement
`localComplement G a`. -/
theorem IsLocallyEquivalent.of_localComplement (G : SimpleGraph V) (a : V) :
    IsLocallyEquivalent G (localComplement G a) :=
  ⟨[a], rfl⟩

/-- Symmetry of `PaperLib.SimpleGraph.IsLocallyEquivalent`, witnessed by reversing the transforming
word. -/
@[symm]
protected theorem IsLocallyEquivalent.symm {G H : SimpleGraph V} (h : IsLocallyEquivalent G H) :
    IsLocallyEquivalent H G := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.reverse, localComplementWord_reverse_cancel G w⟩

/-- Transitivity of `PaperLib.SimpleGraph.IsLocallyEquivalent`, witnessed by concatenating the
transforming words. -/
@[trans]
protected theorem IsLocallyEquivalent.trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁₂ : IsLocallyEquivalent G₁ G₂) (h₂₃ : IsLocallyEquivalent G₂ G₃) :
    IsLocallyEquivalent G₁ G₃ := by
  obtain ⟨w₁, rfl⟩ := h₁₂
  obtain ⟨w₂, rfl⟩ := h₂₃
  exact ⟨w₁ ++ w₂, localComplementWord_append G₁ w₁ w₂⟩

/-- `PaperLib.SimpleGraph.IsLocallyEquivalent` is an equivalence relation on `SimpleGraph V`. -/
theorem equivalence_isLocallyEquivalent : Equivalence (@IsLocallyEquivalent V) :=
  ⟨IsLocallyEquivalent.refl, IsLocallyEquivalent.symm, IsLocallyEquivalent.trans⟩

/-- The `Setoid` on `SimpleGraph V` induced by Kotzig–Bouchet local equivalence. -/
@[expose, instance_reducible]
def localEquivalenceSetoid (V : Type*) : Setoid (SimpleGraph V) :=
  ⟨IsLocallyEquivalent, equivalence_isLocallyEquivalent⟩

/-- Relation characterization for `PaperLib.SimpleGraph.localEquivalenceSetoid`. -/
@[simp]
theorem localEquivalenceSetoid_r {G H : SimpleGraph V} :
    (localEquivalenceSetoid V).r G H ↔ IsLocallyEquivalent G H := Iff.rfl

end LocalComplement

/-! ### 2. Isolation, reachability, connectedness, and independent-neighborhood cliques -/

section Connectivity

variable {V : Type*}

private lemma IsIsolated.localComplement_aux {G : SimpleGraph V} {v : V} (hv : G.IsIsolated v)
    (a : V) : (localComplement G a).IsIsolated v := by
  intro w
  rw [localComplement_adj_of_not_adj_left (fun hav ↦ hv a hav.symm)]
  exact hv w

/-- Vertex isolation is invariant under single-vertex local complementation. -/
@[simp]
theorem isIsolated_localComplement_iff {G : SimpleGraph V} {a v : V} :
    (localComplement G a).IsIsolated v ↔ G.IsIsolated v :=
  ⟨fun hv ↦ localComplement_localComplement G a ▸ IsIsolated.localComplement_aux hv a,
    fun hv ↦ IsIsolated.localComplement_aux hv a⟩

/-- Vertex isolation is invariant under iterated local complementation along any word. -/
@[simp]
theorem isIsolated_localComplementWord_iff {G : SimpleGraph V} {w : List V} {v : V} :
    (localComplementWord G w).IsIsolated v ↔ G.IsIsolated v := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Locally equivalent simple graphs have identical isolated vertices. -/
theorem IsLocallyEquivalent.isIsolated_iff {G H : SimpleGraph V} (h : IsLocallyEquivalent G H)
    {v : V} : G.IsIsolated v ↔ H.IsIsolated v := by
  obtain ⟨w, rfl⟩ := h
  exact isIsolated_localComplementWord_iff.symm

/-- Every edge `G.Adj x y` remains connected by a walk of length at most `2` in
`localComplement G a`: either `(localComplement G a).Adj x y` holds directly, or `x — a — y` is a
two-edge walk through the pivot `a`. -/
theorem Adj.reachable_localComplement {G : SimpleGraph V} {a x y : V} (hxy : G.Adj x y) :
    (localComplement G a).Reachable x y := by
  by_cases ha : G.Adj a x ∧ G.Adj a y
  · have hxa : (localComplement G a).Adj x a := localComplement_adj_self_right.mpr ha.1.symm
    have hay : (localComplement G a).Adj a y := localComplement_adj_self_left.mpr ha.2
    exact hxa.reachable.trans hay.reachable
  · exact (localComplement_adj.mpr ⟨hxy.ne, iff_of_true hxy ha⟩).reachable

/-- Reachability transfers forward under single-vertex local complementation. -/
theorem Reachable.localComplement {G : SimpleGraph V} {a x y : V} (h : G.Reachable x y) :
    (localComplement G a).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (Adj.reachable_localComplement hadj).trans ih

/-- Pairwise reachability is invariant under single-vertex local complementation. -/
@[simp]
theorem reachable_localComplement_iff {G : SimpleGraph V} {a x y : V} :
    (localComplement G a).Reachable x y ↔ G.Reachable x y :=
  ⟨fun h ↦ localComplement_localComplement G a ▸ Reachable.localComplement h,
    Reachable.localComplement⟩

/-- Pairwise reachability is invariant under iterated local complementation along any word. -/
@[simp]
theorem reachable_localComplementWord_iff {G : SimpleGraph V} {w : List V} {x y : V} :
    (localComplementWord G w).Reachable x y ↔ G.Reachable x y := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Locally equivalent simple graphs have the exact same pairwise reachability relation. -/
theorem IsLocallyEquivalent.reachable_iff {G H : SimpleGraph V} (h : IsLocallyEquivalent G H)
    {x y : V} : G.Reachable x y ↔ H.Reachable x y := by
  obtain ⟨w, rfl⟩ := h
  exact reachable_localComplementWord_iff.symm

/-- Preconnectedness is invariant under single-vertex local complementation. -/
@[simp]
theorem preconnected_localComplement_iff {G : SimpleGraph V} {a : V} :
    (localComplement G a).Preconnected ↔ G.Preconnected :=
  forall₂_congr fun _ _ ↦ reachable_localComplement_iff

/-- Preconnectedness is invariant under iterated local complementation along any word. -/
@[simp]
theorem preconnected_localComplementWord_iff {G : SimpleGraph V} {w : List V} :
    (localComplementWord G w).Preconnected ↔ G.Preconnected := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Preconnectedness is invariant under local equivalence. -/
theorem IsLocallyEquivalent.preconnected_iff {G H : SimpleGraph V} (h : IsLocallyEquivalent G H) :
    G.Preconnected ↔ H.Preconnected := by
  obtain ⟨w, rfl⟩ := h
  exact preconnected_localComplementWord_iff.symm

/-- Connectedness is invariant under single-vertex local complementation. -/
@[simp]
theorem connected_localComplement_iff {G : SimpleGraph V} {a : V} :
    (localComplement G a).Connected ↔ G.Connected := by
  simp only [connected_iff, preconnected_localComplement_iff]

/-- Connectedness is invariant under iterated local complementation along any word. -/
@[simp]
theorem connected_localComplementWord_iff {G : SimpleGraph V} {w : List V} :
    (localComplementWord G w).Connected ↔ G.Connected := by
  simp only [connected_iff, preconnected_localComplementWord_iff]

/-- Connectedness is invariant under local equivalence. -/
theorem IsLocallyEquivalent.connected_iff {G H : SimpleGraph V} (h : IsLocallyEquivalent G H) :
    G.Connected ↔ H.Connected := by
  obtain ⟨w, rfl⟩ := h
  exact connected_localComplementWord_iff.symm

/-- **Independent-neighborhood clique bridge**: any `G`-independent subset `S` contained in the open
neighborhood `G.neighborSet a` becomes a clique in `localComplement G a`. -/
theorem isClique_localComplement_of_isIndepSet {G : SimpleGraph V} {a : V} {S : Set V}
    (hN : ∀ x ∈ S, G.Adj a x) (hI : G.IsIndepSet S) :
    (localComplement G a).IsClique S :=
  fun x hx y hy hne ↦ (localComplement_adj_of_adj_of_adj hne (hN x hx) (hN y hy)).mpr (hI hx hy hne)

/-- If `S ⊆ G.neighborSet a` is `G`-independent, then the subgraph of `localComplement G a` induced
on `S` is the complete graph `⊤`. -/
theorem induce_localComplement_eq_top_of_isIndepSet {G : SimpleGraph V} {a : V} {S : Set V}
    (hN : ∀ x ∈ S, G.Adj a x) (hI : G.IsIndepSet S) :
    (localComplement G a).induce S = ⊤ :=
  induce_eq_top.mpr (isClique_localComplement_of_isIndepSet hN hI)

/-- If `S` is a nonempty `G`-independent subset of `G.neighborSet a`, then the subgraph induced on
`S` in `localComplement G a` is connected. -/
theorem connected_induce_localComplement_of_isIndepSet {G : SimpleGraph V} {a : V} {S : Set V}
    (hS : S.Nonempty) (hN : ∀ x ∈ S, G.Adj a x) (hI : G.IsIndepSet S) :
    ((localComplement G a).induce S).Connected := by
  have : Nonempty S := hS.to_subtype
  rw [induce_localComplement_eq_top_of_isIndepSet hN hI]
  exact connected_top

end Connectivity

/-! ### 3. Edge pivoting and the Sabidussi–Bouchet six-step braid identity -/

section EdgePivot

variable {V : Type*}

/-- **Edge pivoting** of a simple graph `G` at ordered vertex pair `(a, b)`, defined as the
three-step iterated local complementation `localComplementWord G [a, b, a]`. -/
@[expose]
def edgePivot (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  localComplementWord G [a, b, a]

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgePivot`. -/
theorem edgePivot_def (G : SimpleGraph V) (a b : V) :
    edgePivot G a b = localComplementWord G [a, b, a] := rfl

/-- Explicit unfolding of `PaperLib.SimpleGraph.edgePivot` as three single-vertex local
complementations. -/
theorem edgePivot_eq_localComplement (G : SimpleGraph V) (a b : V) :
    edgePivot G a b = localComplement (localComplement (localComplement G a) b) a := rfl

/-- Decidability of adjacency in `edgePivot G a b` when `V` has decidable equality and `G.Adj` is
decidable. -/
instance instDecidableRelEdgePivotAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : DecidableRel (edgePivot G a b).Adj :=
  inferInstanceAs (DecidableRel (localComplementWord G [a, b, a]).Adj)

private lemma localComplement_adj_right_of_adj {G : SimpleGraph V} {a b u : V} (hab : G.Adj a b)
    (hub : u ≠ b) :
    (localComplement G a).Adj b u ↔ (G.Adj b u ↔ ¬G.Adj a u) := by
  simp [localComplement_adj, hub.symm, hab]

private lemma localComplement_two_adj_left_of_adj {G : SimpleGraph V} {a b u : V} (hab : G.Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) :
    (localComplement (localComplement G a) b).Adj a u ↔ G.Adj b u := by
  have hba₁ : (localComplement G a).Adj b a := localComplement_adj_self_right.mpr hab.symm
  rw [localComplement_adj, and_iff_right hua.symm, localComplement_adj_self_left,
    and_iff_right hba₁, localComplement_adj_right_of_adj hab hub]
  by_cases hau : G.Adj a u <;> by_cases hbu : G.Adj b u <;> simp [hau, hbu]

/-- Edge pivoting across an edge `G.Adj a b` preserves adjacency between `a` and `b`. -/
theorem edgePivot_adj_self {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (edgePivot G a b).Adj a b := by
  rw [edgePivot_eq_localComplement, localComplement_adj_self_left, localComplement_adj_self_right,
    localComplement_adj_self_left]
  exact hab

/-- Symmetric form of `PaperLib.SimpleGraph.edgePivot_adj_self`: `(edgePivot G a b).Adj b a` when
`G.Adj a b`. -/
theorem edgePivot_adj_self_symm {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (edgePivot G a b).Adj b a :=
  (edgePivot_adj_self hab).symm

/-- On `V \ {a, b}`, edge pivoting across `G.Adj a b` replaces the neighborhood of `a` with the
`G`-neighborhood of `b`. -/
theorem edgePivot_adj_left_of_ne {G : SimpleGraph V} {a b u : V} (hab : G.Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) :
    (edgePivot G a b).Adj a u ↔ G.Adj b u := by
  rw [edgePivot_eq_localComplement, localComplement_adj_self_left]
  exact localComplement_two_adj_left_of_adj hab hua hub

/-- On `V \ {a, b}`, edge pivoting across `G.Adj a b` replaces the neighborhood of `b` with the
`G`-neighborhood of `a`. -/
theorem edgePivot_adj_right_of_ne {G : SimpleGraph V} {a b u : V} (hab : G.Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) :
    (edgePivot G a b).Adj b u ↔ G.Adj a u := by
  have hab₂ : (localComplement (localComplement G a) b).Adj a b := by
    rw [localComplement_adj_self_right, localComplement_adj_self_left]
    exact hab
  rw [edgePivot_eq_localComplement, localComplement_adj, and_iff_right hub.symm,
    localComplement_adj_self_left, and_iff_right hab₂,
    localComplement_two_adj_left_of_adj hab hua hub,
    localComplement_adj_right_of_adj hab hub]
  by_cases hau : G.Adj a u <;> by_cases hbu : G.Adj b u <;> simp [hau, hbu]

/-- **Tripartite toggle formula for edge pivoting**: for `x, y ∈ V \ {a, b}` and `G.Adj a b`,
adjacency between distinct `x` and `y` in `edgePivot G a b` is complemented if and only if
`G.Adj a x ∧ G.Adj b y` and `G.Adj b x ∧ G.Adj a y` have opposite truth values (i.e., `x` and `y`
lie in distinct classes of the tripartite neighborhood partition of `(N_G(a) ∪ N_G(b)) \ {a, b}`).
-/
theorem edgePivot_adj_of_ne {G : SimpleGraph V} {a b x y : V} (hab : G.Adj a b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    (edgePivot G a b).Adj x y ↔
      x ≠ y ∧ (G.Adj x y ↔ ((G.Adj a x ∧ G.Adj b y) ↔ (G.Adj b x ∧ G.Adj a y))) := by
  by_cases hxy : x = y
  · rw [hxy]
    simp
  · rw [edgePivot_eq_localComplement, localComplement_adj, and_iff_right hxy,
      localComplement_two_adj_left_of_adj hab hxa hxb,
      localComplement_two_adj_left_of_adj hab hya hyb,
      localComplement_adj, and_iff_right hxy,
      localComplement_adj_right_of_adj hab hxb,
      localComplement_adj_right_of_adj hab hyb,
      localComplement_adj, and_iff_right hxy]
    by_cases hax : G.Adj a x <;> by_cases hbx : G.Adj b x <;>
      by_cases hay : G.Adj a y <;> by_cases hby : G.Adj b y <;>
      by_cases hg : G.Adj x y <;> simp [hxy, hax, hbx, hay, hby, hg]

/-- Complete explicit adjacency characterization of `edgePivot G a b` across an edge `G.Adj a b`
for arbitrary vertices `x, y : V`. -/
theorem edgePivot_adj_of_adj {G : SimpleGraph V} {a b x y : V} (hab : G.Adj a b) :
    (edgePivot G a b).Adj x y ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
      (x = a ∧ y ≠ a ∧ y ≠ b ∧ G.Adj b y) ∨
      (x = b ∧ y ≠ a ∧ y ≠ b ∧ G.Adj a y) ∨
      (y = a ∧ x ≠ a ∧ x ≠ b ∧ G.Adj b x) ∨
      (y = b ∧ x ≠ a ∧ x ≠ b ∧ G.Adj a x) ∨
      (x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧
        (G.Adj x y ↔ ((G.Adj a x ∧ G.Adj b y) ↔ (G.Adj b x ∧ G.Adj a y)))) := by
  have hab_ne : a ≠ b := hab.ne
  have hba_ne : b ≠ a := hab.ne.symm
  by_cases hxa : x = a
  · rw [hxa]
    by_cases hya : y = a
    · rw [hya]; simp [hab_ne]
    · by_cases hyb : y = b
      · rw [hyb]; simp [edgePivot_adj_self hab, hab_ne]
      · rw [edgePivot_adj_left_of_ne hab hya hyb]
        simp [hab_ne, hya, hyb]
  · by_cases hxb : x = b
    · rw [hxb]
      by_cases hya : y = a
      · rw [hya]; simp [edgePivot_adj_self_symm hab, hba_ne]
      · by_cases hyb : y = b
        · rw [hyb]; simp [hba_ne]
        · rw [edgePivot_adj_right_of_ne hab hya hyb]
          simp [hba_ne, hya, hyb]
    · by_cases hya : y = a
      · rw [hya, adj_comm, edgePivot_adj_left_of_ne hab hxa hxb]
        simp [hab_ne, hxa, hxb]
      · by_cases hyb : y = b
        · rw [hyb, adj_comm, edgePivot_adj_right_of_ne hab hxa hxb]
          simp [hba_ne, hxa, hxb]
        · rw [edgePivot_adj_of_ne hab hxa hxb hya hyb]
          simp [hxa, hxb, hya, hyb]

/-- **Symmetry of edge pivoting**: when `G.Adj a b`, pivoting on `(a, b)` coincides with pivoting
on `(b, a)`. -/
theorem edgePivot_comm {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    edgePivot G a b = edgePivot G b a := by
  have hba : G.Adj b a := hab.symm
  ext x y
  by_cases hxa : x = a
  · rw [hxa]
    by_cases hya : y = a
    · rw [hya]; simp
    · by_cases hyb : y = b
      · rw [hyb]; simp [edgePivot_adj_self hab, edgePivot_adj_self_symm hba]
      · rw [edgePivot_adj_left_of_ne hab hya hyb, edgePivot_adj_right_of_ne hba hyb hya]
  · by_cases hxb : x = b
    · rw [hxb]
      by_cases hya : y = a
      · rw [hya]; simp [edgePivot_adj_self_symm hab, edgePivot_adj_self hba]
      · by_cases hyb : y = b
        · rw [hyb]; simp
        · rw [edgePivot_adj_right_of_ne hab hya hyb, edgePivot_adj_left_of_ne hba hyb hya]
    · by_cases hya : y = a
      · rw [hya, (edgePivot G a b).adj_comm, edgePivot_adj_left_of_ne hab hxa hxb,
          (edgePivot G b a).adj_comm, edgePivot_adj_right_of_ne hba hxb hxa]
      · by_cases hyb : y = b
        · rw [hyb, (edgePivot G a b).adj_comm, edgePivot_adj_right_of_ne hab hxa hxb,
            (edgePivot G b a).adj_comm, edgePivot_adj_left_of_ne hba hxb hxa]
        · rw [edgePivot_adj_of_ne hab hxa hxb hya hyb,
            edgePivot_adj_of_ne hba hxb hxa hyb hya]
          exact and_congr_right' (iff_congr Iff.rfl ⟨Iff.symm, Iff.symm⟩)

/-- **Three-letter braid relation** for local complementation across an edge `G.Adj a b`:
`localComplementWord G [a, b, a] = localComplementWord G [b, a, b]`. -/
theorem localComplementWord_braid {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    localComplementWord G [a, b, a] = localComplementWord G [b, a, b] :=
  edgePivot_comm hab

private lemma iff_iff_cancel {P Q R : Prop} (hQR : Q ↔ R) :
    ((P ↔ Q) ↔ R) ↔ P := by
  rw [← hQR]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- **Involutivity of edge pivoting**: pivoting twice across an edge `G.Adj a b` restores `G`. -/
theorem edgePivot_edgePivot {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    edgePivot (edgePivot G a b) a b = G := by
  have hab' : (edgePivot G a b).Adj a b := edgePivot_adj_self hab
  ext x y
  by_cases hxa : x = a
  · rw [hxa]
    by_cases hya : y = a
    · rw [hya]; simp
    · by_cases hyb : y = b
      · rw [hyb]; simp [edgePivot_adj_self hab', hab]
      · rw [edgePivot_adj_left_of_ne hab' hya hyb, edgePivot_adj_right_of_ne hab hya hyb]
  · by_cases hxb : x = b
    · rw [hxb]
      by_cases hya : y = a
      · rw [hya]; simp [edgePivot_adj_self_symm hab', hab.symm]
      · by_cases hyb : y = b
        · rw [hyb]; simp
        · rw [edgePivot_adj_right_of_ne hab' hya hyb, edgePivot_adj_left_of_ne hab hya hyb]
    · by_cases hya : y = a
      · rw [hya, adj_comm, edgePivot_adj_left_of_ne hab' hxa hxb,
          edgePivot_adj_right_of_ne hab hxa hxb, G.adj_comm]
      · by_cases hyb : y = b
        · rw [hyb, adj_comm, edgePivot_adj_right_of_ne hab' hxa hxb,
            edgePivot_adj_left_of_ne hab hxa hxb, G.adj_comm]
        · by_cases hxy : x = y
          · rw [hxy]; simp
          · rw [edgePivot_adj_of_ne hab' hxa hxb hya hyb, and_iff_right hxy,
              edgePivot_adj_of_ne hab hxa hxb hya hyb, and_iff_right hxy,
              edgePivot_adj_left_of_ne hab hxa hxb, edgePivot_adj_right_of_ne hab hya hyb,
              edgePivot_adj_right_of_ne hab hxa hxb, edgePivot_adj_left_of_ne hab hya hyb]
            exact iff_iff_cancel ⟨Iff.symm, Iff.symm⟩

/-- **Sabidussi–Bouchet six-step braid identity**: alternating local complementation six times
across the endpoints of an edge `G.Adj a b` acts as the identity on `G`. -/
theorem localComplementWord_alternating_six {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    localComplementWord G [a, b, a, b, a, b] = G := by
  change localComplementWord G ([a, b, a] ++ [b, a, b]) = G
  rw [localComplementWord_append]
  change edgePivot (edgePivot G a b) b a = G
  rw [edgePivot_comm (edgePivot_adj_self hab).symm, edgePivot_edgePivot hab]

end EdgePivot

/-! ### 4. Clique–star orbit structure -/

section CliqueStarOrbit

variable {V : Type*}

/-- Local complementation of the complete graph `⊤` at `a` produces `SimpleGraph.starGraph a`. -/
@[simp]
theorem localComplement_top_eq_starGraph (a : V) :
    localComplement (⊤ : SimpleGraph V) a = starGraph a := by
  ext x y
  simp only [localComplement_adj, top_adj, starGraph_adj]
  grind

/-- Local complementation of `SimpleGraph.starGraph a` at its center `a` restores `⊤`. -/
@[simp]
theorem localComplement_starGraph_self (a : V) :
    localComplement (starGraph a) a = (⊤ : SimpleGraph V) := by
  rw [← localComplement_top_eq_starGraph a, localComplement_localComplement]

/-- Local complementation of `SimpleGraph.starGraph a` at any non-center vertex `b ≠ a` fixes
`starGraph a`, because `b` has at most the single neighbor `a`. -/
theorem localComplement_starGraph_of_ne {a b : V} (hba : b ≠ a) :
    localComplement (starGraph a) b = starGraph a := by
  have hnot : ∀ {x y : V}, x ≠ y → ¬((starGraph a).Adj b x ∧ (starGraph a).Adj b y) := by
    rintro x y hxy ⟨⟨_, hbx⟩, ⟨_, hby⟩⟩
    exact hxy ((hbx.resolve_left hba).trans (hby.resolve_left hba).symm)
  ext x y
  exact ⟨fun h ↦ (localComplement_adj.mp h).2.mpr (hnot (localComplement_adj.mp h).1),
    fun h ↦ localComplement_adj.mpr ⟨h.ne, iff_of_true h (hnot h.ne)⟩⟩

/-- Two-step local complementation `[a, b]` shifts the center of a star graph from `a` to `b`. -/
theorem localComplementWord_starGraph_pair (a b : V) :
    localComplementWord (starGraph a) [a, b] = starGraph b := by
  simp

/-- When `V` is finite with `3 ≤ Fintype.card V`, distinct center vertices define distinct star
graphs. -/
theorem starGraph_injective [Fintype V] (hn : 3 ≤ Fintype.card V) :
    Function.Injective (starGraph : V → SimpleGraph V) := by
  classical
  intro a b hab_eq
  by_contra hab
  have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
    have ha_mem : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
    have hb_mem : b ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem, Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hadj_a : (starGraph a).Adj a c := by simp [hca.symm]
  have hadj_b : (starGraph b).Adj a c := hab_eq ▸ hadj_a
  rw [starGraph_adj] at hadj_b
  exact hadj_b.2.elim hab hcb

/-- When `3 ≤ Fintype.card V`, `starGraph a = starGraph b` if and only if `a = b`. -/
theorem starGraph_eq_starGraph_iff [Fintype V] (hn : 3 ≤ Fintype.card V) {a b : V} :
    starGraph a = starGraph b ↔ a = b :=
  (starGraph_injective hn).eq_iff

/-- When `3 ≤ Fintype.card V`, the complete graph `⊤` is distinct from every star graph
`starGraph a`. -/
theorem top_ne_starGraph [Fintype V] (hn : 3 ≤ Fintype.card V) (a : V) :
    (⊤ : SimpleGraph V) ≠ starGraph a := by
  classical
  intro h
  have hcard : 1 < ((Finset.univ : Finset V).erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
  have hya : y ≠ a := (Finset.mem_erase.mp hy).1
  have htop : (⊤ : SimpleGraph V).Adj x y := (top_adj x y).mpr hxy
  have hstar : (starGraph a).Adj x y := h ▸ htop
  rw [starGraph_adj] at hstar
  exact hstar.2.elim hxa hya

/-- Symmetric form of `PaperLib.SimpleGraph.top_ne_starGraph`: `starGraph a ≠ ⊤` when
`3 ≤ Fintype.card V`. -/
theorem starGraph_ne_top [Fintype V] (hn : 3 ≤ Fintype.card V) (a : V) :
    starGraph a ≠ (⊤ : SimpleGraph V) :=
  (top_ne_starGraph hn a).symm

private lemma localComplement_mem_top_star_orbit {G : SimpleGraph V}
    (hG : G = ⊤ ∨ ∃ a : V, G = starGraph a) (b : V) :
    localComplement G b = ⊤ ∨ ∃ a : V, localComplement G b = starGraph a := by
  rcases hG with rfl | ⟨a, rfl⟩
  · exact Or.inr ⟨b, localComplement_top_eq_starGraph b⟩
  · by_cases hba : b = a
    · subst hba
      exact Or.inl (localComplement_starGraph_self b)
    · exact Or.inr ⟨a, localComplement_starGraph_of_ne hba⟩

private lemma localComplementWord_mem_top_star_orbit {G : SimpleGraph V}
    (hG : G = ⊤ ∨ ∃ a : V, G = starGraph a) (w : List V) :
    localComplementWord G w = ⊤ ∨ ∃ a : V, localComplementWord G w = starGraph a := by
  induction w generalizing G with
  | nil => exact hG
  | cons b w ih => exact ih (localComplement_mem_top_star_orbit hG b)

/-- **Exact clique–star orbit theorem**: on an arbitrary (possibly empty or infinite) vertex type
`V`, a simple graph `H` is locally equivalent to the complete graph `⊤` if and only if `H = ⊤` or
`H = starGraph a` for some `a : V`. -/
theorem isLocallyEquivalent_top_iff {H : SimpleGraph V} :
    IsLocallyEquivalent (⊤ : SimpleGraph V) H ↔ H = ⊤ ∨ ∃ a : V, H = starGraph a := by
  constructor
  · rintro ⟨w, rfl⟩
    exact localComplementWord_mem_top_star_orbit (Or.inl rfl) w
  · rintro (rfl | ⟨a, rfl⟩)
    · exact .refl ⊤
    · exact ⟨[a], by simp⟩

end CliqueStarOrbit

/-! ### 5. Concrete finite benchmarks and hypothesis-sharpness witnesses -/

section Benchmarks

/-- On `Fin 3`, complementing the 3-vertex path `pathGraph 3` at its midpoint `1` produces the
complete graph `⊤`. -/
theorem localComplement_pathGraph_three_center :
    localComplement (pathGraph 3) 1 = (⊤ : SimpleGraph (Fin 3)) := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

/-- On `Fin 3`, the complete graph `⊤` is not locally equivalent to the single-edge graph
`SimpleGraph.edge 0 1` (since vertex `2` is isolated in `edge 0 1` and non-isolated in `⊤`),
witnessing non-universality of local equivalence on 3 vertices. -/
theorem not_isLocallyEquivalent_top_edge_fin3 :
    ¬IsLocallyEquivalent (⊤ : SimpleGraph (Fin 3)) (_root_.SimpleGraph.edge (0 : Fin 3) 1) := by
  intro h
  have hiso : (_root_.SimpleGraph.edge (0 : Fin 3) 1).IsIsolated 2 := by
    intro w hw
    rw [edge_adj] at hw
    rcases hw with ⟨⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩, _⟩
  have htop_iso : (⊤ : SimpleGraph (Fin 3)).IsIsolated 2 := h.isIsolated_iff.mpr hiso
  exact htop_iso 0 (by decide)

/-- On `Fin 2`, `starGraph 0` coincides with the complete graph `⊤`, showing that the cardinality
hypothesis `3 ≤ Fintype.card V` in `PaperLib.SimpleGraph.top_ne_starGraph` is sharp. -/
theorem starGraph_fin2_eq_top :
    starGraph (0 : Fin 2) = (⊤ : SimpleGraph (Fin 2)) := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

/-- On `Fin 2`, `starGraph 0` and `starGraph 1` coincide, showing that the cardinality hypothesis
`3 ≤ Fintype.card V` in `PaperLib.SimpleGraph.starGraph_injective` is sharp. -/
theorem starGraph_zero_eq_starGraph_one_fin2 :
    starGraph (0 : Fin 2) = starGraph (1 : Fin 2) := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

end Benchmarks

end PaperLib.SimpleGraph
