module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Ring

/-!
# Graph Join Triangle Counts and Triangle Blowups

Foundational constructions and exact counting formulas for graph joins and triangle blowups on
canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.join`,
`SimpleGraph.triangleCount`, `SimpleGraph.copyCount`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.SimpleGraph.triangleCount_join` and
  `PaperLib.SimpleGraph.copyCount_top_fin_three_eq_triangleCount`: exact triangle count of
  `G₁.join G₂` and identification of `G.copyCount (⊤ : SimpleGraph (Fin 3))` with
  `G.triangleCount`.
* `PaperLib.SimpleGraph.triangleBlowup`, `PaperLib.SimpleGraph.card_edgeFinset_triangleBlowup`,
  and `PaperLib.SimpleGraph.triangleCount_triangleBlowup`: the triangle blowup of a finite simple
  graph together with its adjacency, decidability, edge-count, and triangle-count formulas.

## References

* Béla Bollobás, *Graph Theory: An Introductory Course*, Springer, 1979
  (DOI: `10.1007/978-1-4612-9967-7`).
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998
  (DOI: `10.1007/978-1-4612-0619-4`).
* Hamed Hatami, Jan Hladký, Daniel Král’, Serguei Norine, and Alexander Razborov,
  "On the number of pentagons in triangle-free graphs",
  *Journal of Combinatorial Theory, Series A* 120(3), 2013, 722–732
  (DOI: `10.1016/j.jcta.2012.12.008`).
* James B. Shearer, "A note on the independence number of triangle-free graphs",
  *Discrete Mathematics* 46(1), 1983, 83–87
  (DOI: `10.1016/0012-365x(83)90273-x`).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Private combinatorial helpers -/

section Helpers

private def sumIsLeft {α β : Type*} : α ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

private def sumIsRight {α β : Type*} : α ⊕ β → Bool
  | .inl _ => false
  | .inr _ => true

@[simp]
private lemma sumIsLeft_inl {α β : Type*} (a : α) : sumIsLeft (Sum.inl a : α ⊕ β) = true :=
  rfl

@[simp]
private lemma sumIsLeft_inr {α β : Type*} (b : β) : sumIsLeft (Sum.inr b : α ⊕ β) = false :=
  rfl

@[simp]
private lemma sumIsRight_inl {α β : Type*} (a : α) : sumIsRight (Sum.inl a : α ⊕ β) = false :=
  rfl

@[simp]
private lemma sumIsRight_inr {α β : Type*} (b : β) : sumIsRight (Sum.inr b : α ⊕ β) = true :=
  rfl

private lemma sym2_toFinset_mk {α : Type*} [DecidableEq α] (a b : α) :
    (s(a, b) : Sym2 α).toFinset = {a, b} := by
  ext x; simp [Sym2.mem_iff]

private lemma sym2_eq_of_toFinset_eq {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α}
    (h : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  rw [sym2_toFinset_mk, sym2_toFinset_mk] at h
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
    simpa using (h ▸ Finset.mem_insert_self a₁ {b₁} : a₁ ∈ ({a₂, b₂} : Finset α))
  have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
    simpa using (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁) :
      b₁ ∈ ({a₂, b₂} : Finset α))
  have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := by
    simpa using (h.symm ▸ Finset.mem_insert_self a₂ {b₂} : a₂ ∈ ({a₁, b₁} : Finset α))
  have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := by
    simpa using (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂) :
      b₂ ∈ ({a₁, b₁} : Finset α))
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · rcases hb₂ with rfl | rfl <;> rfl
  · rfl
  · exact Sym2.eq_swap
  · rcases ha₂ with rfl | rfl <;> rfl

private lemma card_toFinset_of_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    #e.toFinset = 2 := by
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeFinset] at he
  rw [sym2_toFinset_mk, Finset.card_pair he.ne]

private def joinTriangleMap {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁.cliqueFinset 3 ⊕ G₂.cliqueFinset 3) ⊕
      ((G₁.edgeFinset × V₂) ⊕ (V₁ × G₂.edgeFinset)) → Finset (V₁ ⊕ V₂)
  | .inl (.inl t) => t.1.map Function.Embedding.inl
  | .inl (.inr t) => t.1.map Function.Embedding.inr
  | .inr (.inl (e, w)) => insert (Sum.inr w) (e.1.toFinset.map Function.Embedding.inl)
  | .inr (.inr (u, e)) => insert (Sum.inl u) (e.1.toFinset.map Function.Embedding.inr)

private lemma joinTriangleMap_mem {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (x : (G₁.cliqueFinset 3 ⊕ G₂.cliqueFinset 3) ⊕
      ((G₁.edgeFinset × V₂) ⊕ (V₁ × G₂.edgeFinset))) :
    joinTriangleMap x ∈ (G₁.join G₂).cliqueFinset 3 := by
  rw [mem_cliqueFinset_iff]
  rcases x with (⟨t, ht⟩ | ⟨t, ht⟩) | (⟨⟨e, he⟩, w⟩ | ⟨u, ⟨e, he⟩⟩)
  · rw [mem_cliqueFinset_iff] at ht
    refine ⟨fun a ha b hb hab ↦ ?_, by simp [joinTriangleMap, ht.card_eq]⟩
    rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
    exact SimpleGraph.join_adj_inl.mpr (ht.1 hu hv (Sum.inl_injective.ne_iff.mp hab))
  · rw [mem_cliqueFinset_iff] at ht
    refine ⟨fun a ha b hb hab ↦ ?_, by simp [joinTriangleMap, ht.card_eq]⟩
    rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
    exact SimpleGraph.join_adj_inr.mpr (ht.1 hu hv (Sum.inr_injective.ne_iff.mp hab))
  · induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset] at he
    have hset : insert (Sum.inr w) ((s(a, b) : Sym2 V₁).toFinset.map Function.Embedding.inl) =
        ({Sum.inr w, Sum.inl a, Sum.inl b} : Finset (V₁ ⊕ V₂)) := by
      rw [sym2_toFinset_mk, Finset.map_insert, Finset.map_singleton]; simp
    simp only [joinTriangleMap, hset]
    refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩
    · exact SimpleGraph.join_adj_inr_inl w a
    · exact SimpleGraph.join_adj_inr_inl w b
    · exact SimpleGraph.join_adj_inl.mpr he
  · induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset] at he
    have hset : insert (Sum.inl u) ((s(a, b) : Sym2 V₂).toFinset.map Function.Embedding.inr) =
        ({Sum.inl u, Sum.inr a, Sum.inr b} : Finset (V₁ ⊕ V₂)) := by
      rw [sym2_toFinset_mk, Finset.map_insert, Finset.map_singleton]; simp
    simp only [joinTriangleMap, hset]
    refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩
    · exact SimpleGraph.join_adj_inl_inr u a
    · exact SimpleGraph.join_adj_inl_inr u b
    · exact SimpleGraph.join_adj_inr.mpr he

private lemma joinTriangleMap_filter_isLeft {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (x : (G₁.cliqueFinset 3 ⊕ G₂.cliqueFinset 3) ⊕
      ((G₁.edgeFinset × V₂) ⊕ (V₁ × G₂.edgeFinset))) :
    #((joinTriangleMap x).filter (fun z ↦ sumIsLeft z)) = match x with
      | .inl (.inl _) => 3
      | .inl (.inr _) => 0
      | .inr (.inl _) => 2
      | .inr (.inr _) => 1 := by
  rcases x with (⟨t, ht⟩ | ⟨t, ht⟩) | (⟨⟨e, he⟩, w⟩ | ⟨u, ⟨e, he⟩⟩)
  · rw [mem_cliqueFinset_iff] at ht
    have hf : (t.map (Function.Embedding.inl : V₁ ↪ V₁ ⊕ V₂)).filter (fun z ↦ sumIsLeft z) =
        t.map Function.Embedding.inl := by
      ext z; cases z <;> simp
    simp [joinTriangleMap, hf, ht.card_eq]
  · have hf :
        (t.map (Function.Embedding.inr : V₂ ↪ V₁ ⊕ V₂)).filter (fun z ↦ sumIsLeft z) = ∅ := by
      ext z; cases z <;> simp
    simp [joinTriangleMap, hf]
  · have hf :
        (insert (Sum.inr w) (e.toFinset.map (Function.Embedding.inl : V₁ ↪ V₁ ⊕ V₂))).filter
          (fun z ↦ sumIsLeft z) = e.toFinset.map Function.Embedding.inl := by
      ext z; cases z <;> simp
    simp [joinTriangleMap, hf, card_toFinset_of_mem_edgeFinset he]
  · have hf :
        (insert (Sum.inl u) (e.toFinset.map (Function.Embedding.inr : V₂ ↪ V₁ ⊕ V₂))).filter
          (fun z ↦ sumIsLeft z) = {Sum.inl u} := by
      ext z; cases z <;> simp
    simp [joinTriangleMap, hf]

private lemma joinTriangleMap_injective {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    Function.Injective (joinTriangleMap (G₁ := G₁) (G₂ := G₂)) := by
  intro x₁ x₂ h
  have hc := congrArg (fun s : Finset (V₁ ⊕ V₂) ↦ #(s.filter (fun z ↦ sumIsLeft z))) h
  rw [joinTriangleMap_filter_isLeft, joinTriangleMap_filter_isLeft] at hc
  rcases x₁ with (t₁ | t₁) | (⟨e₁, w₁⟩ | ⟨u₁, e₁⟩) <;>
    rcases x₂ with (t₂ | t₂) | (⟨e₂, w₂⟩ | ⟨u₂, e₂⟩) <;>
    simp only [Nat.reduceEqDiff, zero_ne_one, one_ne_zero] at hc
  · simp only [joinTriangleMap] at h
    exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Finset.map_injective _ h))
  · simp only [joinTriangleMap] at h
    exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Finset.map_injective _ h))
  · have hr := congrArg (fun s : Finset (V₁ ⊕ V₂) ↦ s.filter (fun z ↦ sumIsRight z)) h
    have hr1 : (joinTriangleMap (G₁ := G₁) (G₂ := G₂) (.inr (.inl (e₁, w₁)))).filter
        (fun z ↦ sumIsRight z) = {Sum.inr w₁} := by
      ext z; cases z <;> simp [joinTriangleMap]
    have hr2 : (joinTriangleMap (G₁ := G₁) (G₂ := G₂) (.inr (.inl (e₂, w₂)))).filter
        (fun z ↦ sumIsRight z) = {Sum.inr w₂} := by
      ext z; cases z <;> simp [joinTriangleMap]
    rw [hr1, hr2, Finset.singleton_inj, Sum.inr.injEq] at hr
    subst hr
    have her := congrArg (fun s : Finset (V₁ ⊕ V₂) ↦ s.erase (Sum.inr w₁)) h
    have hn1 : Sum.inr w₁ ∉ e₁.1.toFinset.map Function.Embedding.inl := by simp
    have hn2 : Sum.inr w₁ ∉ e₂.1.toFinset.map Function.Embedding.inl := by simp
    simp only [joinTriangleMap, Finset.erase_insert hn1, Finset.erase_insert hn2] at her
    have heq := Finset.map_injective _ her
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Subtype.ext (sym2_eq_of_toFinset_eq heq)) rfl)
  · have hl := congrArg (fun s : Finset (V₁ ⊕ V₂) ↦ s.filter (fun z ↦ sumIsLeft z)) h
    have hl1 : (joinTriangleMap (G₁ := G₁) (G₂ := G₂) (.inr (.inr (u₁, e₁)))).filter
        (fun z ↦ sumIsLeft z) = {Sum.inl u₁} := by
      ext z; cases z <;> simp [joinTriangleMap]
    have hl2 : (joinTriangleMap (G₁ := G₁) (G₂ := G₂) (.inr (.inr (u₂, e₂)))).filter
        (fun z ↦ sumIsLeft z) = {Sum.inl u₂} := by
      ext z; cases z <;> simp [joinTriangleMap]
    rw [hl1, hl2, Finset.singleton_inj, Sum.inl.injEq] at hl
    subst hl
    have her := congrArg (fun s : Finset (V₁ ⊕ V₂) ↦ s.erase (Sum.inl u₁)) h
    have hn1 : Sum.inl u₁ ∉ e₁.1.toFinset.map Function.Embedding.inr := by simp
    have hn2 : Sum.inl u₁ ∉ e₂.1.toFinset.map Function.Embedding.inr := by simp
    simp only [joinTriangleMap, Finset.erase_insert hn1, Finset.erase_insert hn2] at her
    have heq := Finset.map_injective _ her
    exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (Subtype.ext (sym2_eq_of_toFinset_eq heq)))

private lemma joinTriangleMap_surjective {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {s : Finset (V₁ ⊕ V₂)}
    (hs : s ∈ (G₁.join G₂).cliqueFinset 3) :
    ∃ x, joinTriangleMap (G₁ := G₁) (G₂ := G₂) x = s := by
  rw [mem_cliqueFinset_iff] at hs
  let sL : Finset V₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let sR : Finset V₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  have hmapL : sL.map Function.Embedding.inl = s.filter (fun z ↦ sumIsLeft z) := by
    ext z; cases z <;> simp [sL]
  have hmapR : sR.map Function.Embedding.inr = s.filter (fun z ↦ sumIsRight z) := by
    ext z; cases z <;> simp [sR]
  have hsplit : sL.map Function.Embedding.inl ∪ sR.map Function.Embedding.inr = s := by
    rw [hmapL, hmapR]; ext z; cases z <;> simp
  have hdisj : Disjoint (sL.map Function.Embedding.inl) (sR.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
    cases h
  have hcard : #sL + #sR = 3 := by
    have := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hs.card_eq] at this
    exact this
  have hcases : (#sL = 3 ∧ #sR = 0) ∨ (#sL = 2 ∧ #sR = 1) ∨
      (#sL = 1 ∧ #sR = 2) ∨ (#sL = 0 ∧ #sR = 3) := by omega
  rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩
  · have hsR : sR = ∅ := Finset.card_eq_zero.mp hR
    have hs_eq : sL.map Function.Embedding.inl = s := by simpa [hsR] using hsplit
    have ht : sL ∈ G₁.cliqueFinset 3 := by
      rw [mem_cliqueFinset_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, hL⟩
      have ha' : Sum.inl a ∈ s := Finset.mem_preimage.mp ha
      have hb' : Sum.inl b ∈ s := Finset.mem_preimage.mp hb
      exact SimpleGraph.join_adj_inl.mp (hs.1 ha' hb' (Sum.inl_injective.ne hab))
    exact ⟨.inl (.inl ⟨sL, ht⟩), hs_eq⟩
  · obtain ⟨a, b, hab, hsL⟩ := Finset.card_eq_two.mp hL
    obtain ⟨w, hsR⟩ := Finset.card_eq_one.mp hR
    have ha' : Sum.inl a ∈ s := Finset.mem_preimage.mp (hsL ▸ Finset.mem_insert_self a {b})
    have hb' : Sum.inl b ∈ s :=
      Finset.mem_preimage.mp (hsL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hadj : G₁.Adj a b := SimpleGraph.join_adj_inl.mp (hs.1 ha' hb' (Sum.inl_injective.ne hab))
    refine ⟨.inr (.inl (⟨s(a, b), mem_edgeFinset.mpr hadj⟩, w)), ?_⟩
    simp only [joinTriangleMap, sym2_toFinset_mk]
    rw [← hsplit, hsL, hsR]; ext z; simp; tauto
  · obtain ⟨u, hsL⟩ := Finset.card_eq_one.mp hL
    obtain ⟨a, b, hab, hsR⟩ := Finset.card_eq_two.mp hR
    have ha' : Sum.inr a ∈ s := Finset.mem_preimage.mp (hsR ▸ Finset.mem_insert_self a {b})
    have hb' : Sum.inr b ∈ s :=
      Finset.mem_preimage.mp (hsR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hadj : G₂.Adj a b := SimpleGraph.join_adj_inr.mp (hs.1 ha' hb' (Sum.inr_injective.ne hab))
    refine ⟨.inr (.inr (u, ⟨s(a, b), mem_edgeFinset.mpr hadj⟩)), ?_⟩
    simp only [joinTriangleMap, sym2_toFinset_mk]
    rw [← hsplit, hsL, hsR]; ext z; simp; tauto
  · have hsL : sL = ∅ := Finset.card_eq_zero.mp hL
    have hs_eq : sR.map Function.Embedding.inr = s := by simpa [hsL] using hsplit
    have ht : sR ∈ G₂.cliqueFinset 3 := by
      rw [mem_cliqueFinset_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, hR⟩
      have ha' : Sum.inr a ∈ s := Finset.mem_preimage.mp ha
      have hb' : Sum.inr b ∈ s := Finset.mem_preimage.mp hb
      exact SimpleGraph.join_adj_inr.mp (hs.1 ha' hb' (Sum.inr_injective.ne hab))
    exact ⟨.inl (.inr ⟨sR, ht⟩), hs_eq⟩

end Helpers

/-! ### Graph join triangle counts and `copyCount` bridge -/

section JoinCounts

/-- Exact triangle count of the join of two finite simple graphs. -/
theorem triangleCount_join {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁.join G₂).triangleCount =
      G₁.triangleCount + G₂.triangleCount +
        #G₁.edgeFinset * Fintype.card V₂ + Fintype.card V₁ * #G₂.edgeFinset := by
  rw [triangleCount_def]
  have hbij : #((G₁.join G₂).cliqueFinset 3) =
      #(Finset.univ : Finset ((G₁.cliqueFinset 3 ⊕ G₂.cliqueFinset 3) ⊕
        ((G₁.edgeFinset × V₂) ⊕ (V₁ × G₂.edgeFinset)))) := by
    symm
    refine Finset.card_bij (fun x _ ↦ joinTriangleMap x) ?_ ?_ ?_
    · intro x _; exact joinTriangleMap_mem x
    · intro x₁ _ x₂ _ h; exact joinTriangleMap_injective h
    · intro s hs; rcases joinTriangleMap_surjective hs with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_univ x, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, ← triangleCount_def, ← triangleCount_def]
  ring

/-- The number of unlabelled copies of `K_3` in `G` equals `G.triangleCount`. -/
theorem copyCount_top_fin_three_eq_triangleCount {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph (Fin 3)) = G.triangleCount := by
  rw [copyCount_top_eq_card_cliqueFinset, triangleCount_def]

end JoinCounts

/-! ### Triangle blowup $F^\triangle$ -/

section TriangleBlowup

/-- The triangle blowup `F^△` of a finite simple graph `F`, obtained by introducing one new
vertex for each edge `e ∈ F.edgeFinset` and joining it to both endpoints of `e`. -/
@[expose] def triangleBlowup {U : Type*} [Fintype U] (F : SimpleGraph U)
    [DecidableRel F.Adj] : SimpleGraph (U ⊕ F.edgeFinset) where
  Adj x y := match x, y with
    | .inl u, .inl v => F.Adj u v
    | .inl u, .inr e => u ∈ e.1
    | .inr e, .inl v => v ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y ↦ by
    cases x <;> cases y <;> simp [adj_comm]⟩
  loopless := ⟨fun x ↦ by
    cases x <;> simp⟩

/-- Unfolding lemma for `PaperLib.SimpleGraph.triangleBlowup`. -/
theorem triangleBlowup_def {U : Type*} [Fintype U] (F : SimpleGraph U)
    [DecidableRel F.Adj] :
    (triangleBlowup F).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => F.Adj u v
      | .inl u, .inr e => u ∈ e.1
      | .inr e, .inl v => v ∈ e.1
      | .inr _, .inr _ => False :=
  rfl

/-- Left-left adjacency in `triangleBlowup F`. -/
@[simp, grind =]
theorem triangleBlowup_adj_inl_inl {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] {u v : U} :
    (triangleBlowup F).Adj (Sum.inl u) (Sum.inl v) ↔ F.Adj u v :=
  Iff.rfl

/-- Left-right adjacency in `triangleBlowup F`. -/
@[simp, grind =]
theorem triangleBlowup_adj_inl_inr {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] (u : U) (e : F.edgeFinset) :
    (triangleBlowup F).Adj (Sum.inl u) (Sum.inr e) ↔ u ∈ e.1 :=
  Iff.rfl

/-- Right-left adjacency in `triangleBlowup F`. -/
@[simp, grind =]
theorem triangleBlowup_adj_inr_inl {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] (e : F.edgeFinset) (v : U) :
    (triangleBlowup F).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ e.1 :=
  Iff.rfl

/-- No two edge-vertices are adjacent in `triangleBlowup F`. -/
@[simp]
theorem not_triangleBlowup_adj_inr_inr {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] (e₁ e₂ : F.edgeFinset) :
    ¬ (triangleBlowup F).Adj (Sum.inr e₁) (Sum.inr e₂) :=
  not_false

/-- Decidability of adjacency in `triangleBlowup F`. -/
instance instDecidableRelTriangleBlowupAdj {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] : DecidableRel (triangleBlowup F).Adj :=
  fun x y ↦ by
    cases x <;> cases y <;>
      simp only [triangleBlowup_adj_inl_inl, triangleBlowup_adj_inl_inr,
        triangleBlowup_adj_inr_inl, not_triangleBlowup_adj_inr_inr] <;>
      infer_instance

/-- The triangle blowup `F^△` has `3 * #F.edgeFinset` edges. -/
theorem card_edgeFinset_triangleBlowup {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] :
    #(triangleBlowup F).edgeFinset = 3 * #F.edgeFinset := by
  let blowupEdgeMap : F.edgeFinset ⊕ (Σ e : F.edgeFinset, e.1.toFinset) →
      Sym2 (U ⊕ F.edgeFinset)
    | .inl e => e.1.map Sum.inl
    | .inr ⟨e, u⟩ => s(Sum.inl u.1, Sum.inr e)
  have hbij : #(triangleBlowup F).edgeFinset =
      #(Finset.univ : Finset (F.edgeFinset ⊕ (Σ e : F.edgeFinset, e.1.toFinset))) := by
    symm
    refine Finset.card_bij (fun x _ ↦ blowupEdgeMap x) ?_ ?_ ?_
    · intro x _
      rcases x with ⟨e, he⟩ | ⟨⟨e, he⟩, ⟨u, hu⟩⟩
      · induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he ⊢
        simp only [blowupEdgeMap, Sym2.map_mk, mem_edgeSet, triangleBlowup_adj_inl_inl]
        exact he
      · rw [mem_edgeFinset, mem_edgeSet, triangleBlowup_adj_inl_inr]
        exact Sym2.mem_toFinset.mp hu
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨e₁, he₁⟩ | ⟨⟨e₁, he₁⟩, ⟨u₁, hu₁⟩⟩ <;>
        rcases x₂ with ⟨e₂, he₂⟩ | ⟨⟨e₂, he₂⟩, ⟨u₂, hu₂⟩⟩
      · induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [blowupEdgeMap, Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
      · induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        simp only [blowupEdgeMap, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
      · induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [blowupEdgeMap, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · simp only [blowupEdgeMap, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq] at h
        rcases h with ⟨hu, he⟩ | ⟨h1, _⟩
        · subst hu; cases he; rfl
        · cases h1
    · intro s hs
      induction s using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset] at hs
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          rw [mem_edgeSet, triangleBlowup_adj_inl_inl] at hs
          exact ⟨.inl ⟨s(u, v), mem_edgeFinset.mpr hs⟩, Finset.mem_univ _, rfl⟩
        | inr e =>
          rw [mem_edgeSet, triangleBlowup_adj_inl_inr] at hs
          exact ⟨.inr ⟨e, ⟨u, Sym2.mem_toFinset.mpr hs⟩⟩, Finset.mem_univ _, rfl⟩
      | inr e =>
        cases y with
        | inl v =>
          rw [mem_edgeSet, triangleBlowup_adj_inr_inl] at hs
          refine ⟨.inr ⟨e, ⟨v, Sym2.mem_toFinset.mpr hs⟩⟩, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_swap
        | inr e' =>
          rw [mem_edgeSet] at hs
          exact absurd hs (not_triangleBlowup_adj_inr_inr e e')
  rw [hbij, Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
  have hsum : (∑ i : F.edgeFinset, Fintype.card i.1.toFinset) = 2 * #F.edgeFinset := by
    have : ∀ i : F.edgeFinset, Fintype.card i.1.toFinset = 2 := fun i ↦ by
      rw [Fintype.card_coe]
      exact card_toFinset_of_mem_edgeFinset i.2
    rw [Finset.sum_congr rfl (fun i _ ↦ this i), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [hsum]
  ring

/-- The triangle blowup `F^△` has `#F.edgeFinset + F.triangleCount` triangles. -/
theorem triangleCount_triangleBlowup {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] :
    (triangleBlowup F).triangleCount = #F.edgeFinset + F.triangleCount := by
  let blowupTriMap : F.edgeFinset ⊕ F.cliqueFinset 3 → Finset (U ⊕ F.edgeFinset)
    | .inl e => insert (Sum.inr e) (e.1.toFinset.map Function.Embedding.inl)
    | .inr t => t.1.map Function.Embedding.inl
  rw [triangleCount_def]
  have hbij : #((triangleBlowup F).cliqueFinset 3) =
      #(Finset.univ : Finset (F.edgeFinset ⊕ F.cliqueFinset 3)) := by
    symm
    refine Finset.card_bij (fun x _ ↦ blowupTriMap x) ?_ ?_ ?_
    · intro x _
      rw [mem_cliqueFinset_iff]
      rcases x with ⟨e, he⟩ | ⟨t, ht⟩
      · induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he
        have hset : insert (Sum.inr ⟨s(a, b), mem_edgeFinset.mpr he⟩)
            ((s(a, b) : Sym2 U).toFinset.map Function.Embedding.inl) =
            ({Sum.inr ⟨s(a, b), mem_edgeFinset.mpr he⟩, Sum.inl a, Sum.inl b} :
              Finset (U ⊕ F.edgeFinset)) := by
          rw [sym2_toFinset_mk, Finset.map_insert, Finset.map_singleton]; simp
        simp only [blowupTriMap, hset]
        refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩
        · rw [triangleBlowup_adj_inr_inl]; simp
        · rw [triangleBlowup_adj_inr_inl]; simp
        · rw [triangleBlowup_adj_inl_inl]; exact he
      · rw [mem_cliqueFinset_iff] at ht
        refine ⟨fun x hx y hy hxy ↦ ?_, by simp [blowupTriMap, ht.card_eq]⟩
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact triangleBlowup_adj_inl_inl.mpr (ht.1 ha hb (Sum.inl_injective.ne_iff.mp hxy))
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨e₁, he₁⟩ | ⟨t₁, ht₁⟩ <;>
        rcases x₂ with ⟨e₂, he₂⟩ | ⟨t₂, ht₂⟩
      · have hr1 : (blowupTriMap (.inl ⟨e₁, he₁⟩)).filter (fun z ↦ sumIsRight z) =
            {Sum.inr ⟨e₁, he₁⟩} := by
          ext z; cases z <;> simp [blowupTriMap]
        have hr2 : (blowupTriMap (.inl ⟨e₂, he₂⟩)).filter (fun z ↦ sumIsRight z) =
            {Sum.inr ⟨e₂, he₂⟩} := by
          ext z; cases z <;> simp [blowupTriMap]
        have hr :=
          congrArg (fun s : Finset (U ⊕ F.edgeFinset) ↦ s.filter (fun z ↦ sumIsRight z)) h
        rw [hr1, hr2, Finset.singleton_inj, Sum.inr.injEq] at hr
        exact congrArg Sum.inl hr
      · have hr :=
          congrArg (fun s : Finset (U ⊕ F.edgeFinset) ↦ s.filter (fun z ↦ sumIsRight z)) h
        have hr1 : (blowupTriMap (.inl ⟨e₁, he₁⟩)).filter (fun z ↦ sumIsRight z) =
            {Sum.inr ⟨e₁, he₁⟩} := by
          ext z; cases z <;> simp [blowupTriMap]
        have hr2 : (blowupTriMap (.inr ⟨t₂, ht₂⟩)).filter (fun z ↦ sumIsRight z) = ∅ := by
          ext z; cases z <;> simp [blowupTriMap]
        rw [hr1, hr2] at hr
        exact absurd hr (Finset.singleton_ne_empty _)
      · have hr :=
          congrArg (fun s : Finset (U ⊕ F.edgeFinset) ↦ s.filter (fun z ↦ sumIsRight z)) h
        have hr1 : (blowupTriMap (.inr ⟨t₁, ht₁⟩)).filter (fun z ↦ sumIsRight z) = ∅ := by
          ext z; cases z <;> simp [blowupTriMap]
        have hr2 : (blowupTriMap (.inl ⟨e₂, he₂⟩)).filter (fun z ↦ sumIsRight z) =
            {Sum.inr ⟨e₂, he₂⟩} := by
          ext z; cases z <;> simp [blowupTriMap]
        rw [hr1, hr2] at hr
        exact absurd hr.symm (Finset.singleton_ne_empty _)
      · simp only [blowupTriMap] at h
        exact congrArg Sum.inr (Subtype.ext (Finset.map_injective _ h))
    · intro s hs
      rw [mem_cliqueFinset_iff] at hs
      let sL : Finset U := s.preimage Sum.inl Sum.inl_injective.injOn
      let sR : Finset F.edgeFinset := s.preimage Sum.inr Sum.inr_injective.injOn
      have hmapL : sL.map Function.Embedding.inl = s.filter (fun z ↦ sumIsLeft z) := by
        ext z; cases z <;> simp [sL]
      have hmapR : sR.map Function.Embedding.inr = s.filter (fun z ↦ sumIsRight z) := by
        ext z; cases z <;> simp [sR]
      have hsplit : sL.map Function.Embedding.inl ∪ sR.map Function.Embedding.inr = s := by
        rw [hmapL, hmapR]; ext z; cases z <;> simp
      have hdisj : Disjoint (sL.map Function.Embedding.inl) (sR.map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
        cases h
      have hcard : #sL + #sR = 3 := by
        have := congrArg Finset.card hsplit
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          hs.card_eq] at this
        exact this
      have hsR_le : #sR ≤ 1 := by
        by_contra! hgt
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
        have he₁' : Sum.inr e₁ ∈ s := Finset.mem_preimage.mp he₁
        have he₂' : Sum.inr e₂ ∈ s := Finset.mem_preimage.mp he₂
        exact not_triangleBlowup_adj_inr_inr e₁ e₂ (hs.1 he₁' he₂' (Sum.inr_injective.ne hne))
      have hcases : (#sL = 3 ∧ #sR = 0) ∨ (#sL = 2 ∧ #sR = 1) := by omega
      rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hsR : sR = ∅ := Finset.card_eq_zero.mp hR
        have hs_eq : sL.map Function.Embedding.inl = s := by simpa [hsR] using hsplit
        have ht : sL ∈ F.cliqueFinset 3 := by
          rw [mem_cliqueFinset_iff]
          refine ⟨fun a ha b hb hab ↦ ?_, hL⟩
          have ha' : Sum.inl a ∈ s := Finset.mem_preimage.mp ha
          have hb' : Sum.inl b ∈ s := Finset.mem_preimage.mp hb
          exact triangleBlowup_adj_inl_inl.mp (hs.1 ha' hb' (Sum.inl_injective.ne hab))
        exact ⟨.inr ⟨sL, ht⟩, Finset.mem_univ _, hs_eq⟩
      · obtain ⟨a, b, hab, hsL⟩ := Finset.card_eq_two.mp hL
        obtain ⟨e, hsR⟩ := Finset.card_eq_one.mp hR
        have ha' : Sum.inl a ∈ s := Finset.mem_preimage.mp (hsL ▸ Finset.mem_insert_self a {b})
        have hb' : Sum.inl b ∈ s :=
          Finset.mem_preimage.mp (hsL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have he' : Sum.inr e ∈ s :=
          Finset.mem_preimage.mp (hsR ▸ Finset.mem_singleton_self e)
        have ha_mem : a ∈ e.1 :=
          (triangleBlowup_adj_inl_inr a e).mp (hs.1 ha' he' (by simp))
        have hb_mem : b ∈ e.1 :=
          (triangleBlowup_adj_inl_inr b e).mp (hs.1 hb' he' (by simp))
        have he_toFinset : e.1.toFinset = {a, b} := by
          rcases e with ⟨e₀, he₀⟩
          induction e₀ using Sym2.ind with | _ u v =>
          rw [sym2_toFinset_mk]
          simp only [Sym2.mem_iff] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Finset.pair_comm _ _
          · exact absurd rfl hab
        refine ⟨.inl e, Finset.mem_univ _, ?_⟩
        simp only [blowupTriMap, he_toFinset]
        rw [← hsplit, hsL, hsR]; ext z; simp [or_assoc, or_comm]
  rw [hbij, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    ← triangleCount_def]

end TriangleBlowup

/-! ### Non-vacuity witness -/

section Witnesses

/-- The triangle blowup of `P_3` (`pathGraph 3`) has `5` vertices, `6` edges,
and `2` triangles. -/
private theorem triangleBlowup_pathGraph_three_witness :
    Fintype.card (Fin 3 ⊕ (pathGraph 3).edgeFinset) = 5 ∧
      #(triangleBlowup (pathGraph 3)).edgeFinset = 6 ∧
      (triangleBlowup (pathGraph 3)).triangleCount = 2 := by
  have he : #(pathGraph 3).edgeFinset = 2 := by decide
  have ht : (pathGraph 3).triangleCount = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, he]
  · rw [card_edgeFinset_triangleBlowup, he]
  · rw [triangleCount_triangleBlowup, he, ht]

end Witnesses

end PaperLib.SimpleGraph
