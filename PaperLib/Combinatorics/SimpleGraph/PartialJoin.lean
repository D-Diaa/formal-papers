module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Partial Graph Joins over a Designated Vertex Subset

This module defines the partial join `SimpleGraph.joinOver` of two simple undirected graphs
`G₁ : SimpleGraph V` and `G₂ : SimpleGraph W` over a subset `A : Set V`, interpolating between
disjoint unions (`A = ∅`) and complete joins `SimpleGraph.join` (`A = Set.univ`).

## Main declarations

- `SimpleGraph.joinOver`, `SimpleGraph.joinOver_def`, `SimpleGraph.joinOver_adj`: partial graph
  join over `A : Set V` on `V ⊕ W`.
- `SimpleGraph.joinOver_univ_eq_join`: identification of `G₁.joinOver Set.univ G₂` with
  `G₁.join G₂`.
- `SimpleGraph.Embedding.joinOverInl`, `SimpleGraph.Embedding.joinOverInr`: canonical induced
  embeddings of both factors into `G₁.joinOver A G₂`.
- `SimpleGraph.Iso.joinOverCongr`: isomorphism congruence for partial joins.
- `SimpleGraph.Connected.joinOver`, `SimpleGraph.cliqueFree_three_joinOver_iff`: connectivity and
  triangle-freeness criteria for partial joins.
- `SimpleGraph.connected_and_cliqueFree_three_cycleGraph_four_joinOver`: concrete benchmark on
  `C₄ ∨_{0,2} K₁`.

## Formalization notes

None.
-/

public section

open Function

namespace SimpleGraph

section PartialJoin

variable {V V' W W' : Type*} {G₁ : SimpleGraph V} {G₁' : SimpleGraph V'}
  {G₂ : SimpleGraph W} {G₂' : SimpleGraph W'}

/-- The *partial graph join* `G₁.joinOver A G₂` on `V ⊕ W`, preserving internal adjacencies of
`G₁` and `G₂` and joining every vertex in `A ⊆ V` to every vertex in `W`, while leaving
`V \ A` non-adjacent to `W`. -/
@[expose]
def joinOver (G₁ : SimpleGraph V) (A : Set V) (G₂ : SimpleGraph W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G₁.Adj u v
    | .inr u, .inr v => G₂.Adj u v
    | .inl u, .inr _ => u ∈ A
    | .inr _, .inl v => v ∈ A
  symm.symm
    | .inl _, .inl _ => G₁.adj_symm
    | .inr _, .inr _ => G₂.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
  loopless.irrefl
    | .inl u => G₁.loopless.irrefl u
    | .inr w => G₂.loopless.irrefl w

/-- Definitional expansion of adjacency in `SimpleGraph.joinOver`. -/
theorem joinOver_def (G₁ : SimpleGraph V) (A : Set V) (G₂ : SimpleGraph W) :
    (G₁.joinOver A G₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G₁.Adj u v
      | .inr u, .inr v => G₂.Adj u v
      | .inl u, .inr _ => u ∈ A
      | .inr _, .inl v => v ∈ A :=
  rfl

@[simp, grind =]
theorem joinOver_adj_inl {A : Set V} {u v : V} :
    (G₁.joinOver A G₂).Adj (.inl u) (.inl v) ↔ G₁.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inr {A : Set V} {u v : W} :
    (G₁.joinOver A G₂).Adj (.inr u) (.inr v) ↔ G₂.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inl_inr {A : Set V} {u : V} {w : W} :
    (G₁.joinOver A G₂).Adj (.inl u) (.inr w) ↔ u ∈ A :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inr_inl {A : Set V} {w : W} {u : V} :
    (G₁.joinOver A G₂).Adj (.inr w) (.inl u) ↔ u ∈ A :=
  Iff.rfl

/-- Full case-split characterization of adjacency in `G₁.joinOver A G₂`. -/
@[grind =]
theorem joinOver_adj {A : Set V} {x y : V ⊕ W} :
    (G₁.joinOver A G₂).Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ G₁.Adj u v) ∨
      (∃ u v : W, x = .inr u ∧ y = .inr v ∧ G₂.Adj u v) ∨
      (∃ u : V, ∃ w : W, x = .inl u ∧ y = .inr w ∧ u ∈ A) ∨
      (∃ w : W, ∃ u : V, x = .inr w ∧ y = .inl u ∧ u ∈ A) := by
  cases x <;> cases y <;> simp

/-- Decidability of adjacency in `G₁.joinOver A G₂`. -/
instance instDecidableRelJoinOverAdj (G₁ : SimpleGraph V) (A : Set V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidablePred (· ∈ A)] :
    DecidableRel (G₁.joinOver A G₂).Adj
  | .inl u, .inl v => ‹DecidableRel G₁.Adj› u v
  | .inr u, .inr v => ‹DecidableRel G₂.Adj› u v
  | .inl u, .inr _ => ‹DecidablePred (· ∈ A)› u
  | .inr _, .inl v => ‹DecidablePred (· ∈ A)› v

/-- Joining over `Set.univ` coincides with the complete join `SimpleGraph.join`. -/
@[simp]
theorem joinOver_univ_eq_join (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    G₁.joinOver Set.univ G₂ = G₁.join G₂ := by
  ext (u | w) (v | z) <;> simp

/-- Canonical induced graph embedding of `G₁` into `G₁.joinOver A G₂`. -/
@[expose]
def Embedding.joinOverInl (A : Set V) : G₁ ↪g G₁.joinOver A G₂ :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

@[simp]
theorem Embedding.joinOverInl_apply {A : Set V} (u : V) :
    (Embedding.joinOverInl A : G₁ ↪g G₁.joinOver A G₂) u = .inl u :=
  rfl

/-- Canonical induced graph embedding of `G₂` into `G₁.joinOver A G₂`. -/
@[expose]
def Embedding.joinOverInr (A : Set V) : G₂ ↪g G₁.joinOver A G₂ :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

@[simp]
theorem Embedding.joinOverInr_apply {A : Set V} (w : W) :
    (Embedding.joinOverInr A : G₂ ↪g G₁.joinOver A G₂) w = .inr w :=
  rfl

/-- Isomorphisms on both factors matching the join subset induce an isomorphism of partial joins.
-/
@[expose]
def Iso.joinOverCongr {A : Set V} {A' : Set V'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') :
    G₁.joinOver A G₂ ≃g G₁'.joinOver A' G₂' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro (u | w) (v | z)
    · simp [e₁.map_adj_iff]
    · simp [hA]
    · simp [hA]
    · simp [e₂.map_adj_iff]

@[simp]
theorem Iso.joinOverCongr_apply_inl {A : Set V} {A' : Set V'} (e₁ : G₁ ≃g G₁')
    (e₂ : G₂ ≃g G₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (u : V) :
    Iso.joinOverCongr e₁ e₂ hA (.inl u) = .inl (e₁ u) :=
  rfl

@[simp]
theorem Iso.joinOverCongr_apply_inr {A : Set V} {A' : Set V'} (e₁ : G₁ ≃g G₁')
    (e₂ : G₂ ≃g G₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (w : W) :
    Iso.joinOverCongr e₁ e₂ hA (.inr w) = .inr (e₂ w) :=
  rfl

@[simp]
theorem Iso.joinOverCongr_symm_apply_inl {A : Set V} {A' : Set V'} (e₁ : G₁ ≃g G₁')
    (e₂ : G₂ ≃g G₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (u' : V') :
    (Iso.joinOverCongr e₁ e₂ hA).symm (.inl u') = .inl (e₁.symm u') :=
  rfl

@[simp]
theorem Iso.joinOverCongr_symm_apply_inr {A : Set V} {A' : Set V'} (e₁ : G₁ ≃g G₁')
    (e₂ : G₂ ≃g G₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (w' : W') :
    (Iso.joinOverCongr e₁ e₂ hA).symm (.inr w') = .inr (e₂.symm w') :=
  rfl

/-- If `G₁` is connected and `A` is nonempty, then `G₁.joinOver A G₂` is connected for any `G₂`.
-/
theorem Connected.joinOver {A : Set V} (hG₁ : G₁.Connected) (hA : A.Nonempty) :
    (G₁.joinOver A G₂).Connected := by
  obtain ⟨a, ha⟩ := hA
  have hinl : ∀ u : V, (G₁.joinOver A G₂).Reachable (.inl u) (.inl a) :=
    fun u ↦ (hG₁ u a).map (Embedding.joinOverInl (G₂ := G₂) A).toHom
  have hinr : ∀ w : W, (G₁.joinOver A G₂).Reachable (.inr w) (.inl a) :=
    fun w ↦ Adj.reachable ((joinOver_adj_inr_inl (G₁ := G₁) (G₂ := G₂)).mpr ha)
  have hall : ∀ x : V ⊕ W, (G₁.joinOver A G₂).Reachable x (.inl a)
    | .inl u => hinl u
    | .inr w => hinr w
  exact {
    nonempty := ⟨.inl a⟩
    preconnected := fun x y ↦ (hall x).trans (hall y).symm
  }

/-- A partial join `G₁.joinOver A G₂` is triangle-free (`CliqueFree 3`) if and only if both
factors are triangle-free, no two vertices in `A` are adjacent in `G₁` when `W` is nonempty, and
`G₂` has no edges when `A` is nonempty. -/
theorem cliqueFree_three_joinOver_iff (G₁ : SimpleGraph V) (A : Set V)
    (G₂ : SimpleGraph W) :
    (G₁.joinOver A G₂).CliqueFree 3 ↔
      G₁.CliqueFree 3 ∧ G₂.CliqueFree 3 ∧
        (Nonempty W → ∀ u ∈ A, ∀ v ∈ A, ¬ G₁.Adj u v) ∧
        (A.Nonempty → ∀ w₁ w₂ : W, ¬ G₂.Adj w₁ w₂) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h.comap ⟨(Embedding.joinOverInl (G₂ := G₂) A).toCopy⟩
    · exact h.comap ⟨(Embedding.joinOverInr (G₁ := G₁) A).toCopy⟩
    · rintro ⟨w⟩ u hu v hv huv
      exact h {.inl u, .inl v, .inr w} <| by
        refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp [hu, hv, huv]
    · rintro ⟨u, hu⟩ w₁ w₂ hw
      exact h {.inl u, .inr w₁, .inr w₂} <| by
        refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp [hu, hw]
  · rintro ⟨h₁, h₂, hA, hW⟩ t ht
    rw [is3Clique_iff] at ht
    rcases ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂ <;> rcases z with u₃ | w₃
    · exact h₁ {u₁, u₂, u₃} (is3Clique_triple_iff.mpr ⟨by simp_all, by simp_all, by simp_all⟩)
    · exact hA ⟨w₃⟩ u₁ (by simp_all) u₂ (by simp_all) (by simp_all)
    · exact hA ⟨w₂⟩ u₁ (by simp_all) u₃ (by simp_all) (by simp_all)
    · exact hW ⟨u₁, by simp_all⟩ w₂ w₃ (by simp_all)
    · exact hA ⟨w₁⟩ u₂ (by simp_all) u₃ (by simp_all) (by simp_all)
    · exact hW ⟨u₂, by simp_all⟩ w₁ w₃ (by simp_all)
    · exact hW ⟨u₃, by simp_all⟩ w₁ w₂ (by simp_all)
    · exact h₂ {w₁, w₂, w₃} (is3Clique_triple_iff.mpr ⟨by simp_all, by simp_all, by simp_all⟩)

end PartialJoin

/-- The 4-cycle joined over `{0, 2}` to a single isolated vertex is connected and triangle-free.
-/
theorem connected_and_cliqueFree_three_cycleGraph_four_joinOver :
    ((cycleGraph 4).joinOver ({0, 2} : Set (Fin 4)) (⊥ : SimpleGraph (Fin 1))).Connected ∧
      ((cycleGraph 4).joinOver ({0, 2} : Set (Fin 4))
        (⊥ : SimpleGraph (Fin 1))).CliqueFree 3 := by
  refine ⟨Connected.joinOver connected_cycleGraph_add_one ⟨0, by simp⟩, ?_⟩
  rw [cliqueFree_three_joinOver_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [is3Clique_iff] at ht
    rcases ht with ⟨a, b, c, hab, hbc, hca, rfl⟩
    have htri : ∀ x y z : Fin 4,
        ¬ ((cycleGraph 4).Adj x y ∧ (cycleGraph 4).Adj x z ∧ (cycleGraph 4).Adj y z) := by
      decide
    exact htri a b c ⟨hab, hbc, hca⟩
  · intro t ht
    have hle := ht.card_eq
    have hcard : t.card ≤ 1 := (Finset.card_le_univ t).trans (by simp)
    omega
  · rintro _ u hu v hv huv
    have h02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.ne rfl
    · exact h02 huv
    · exact h02 huv.symm
    · exact huv.ne rfl
  · intro _ w₁ w₂ hw
    exact hw

end SimpleGraph
