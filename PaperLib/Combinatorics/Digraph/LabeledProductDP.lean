module

public import PaperLib.Combinatorics.Digraph.LabeledProduct

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Fiber Counting and DAG Dynamic Programming on the Labeled Direct Product

This module establishes alphabet-fiber cardinality identities and quadratic/linear size bounds for
the labeled direct product $G_1 \otimes G_2$, Bellman dynamic-programming recurrences for longest
walks on finite acyclic labeled direct products, and the walk-repetition dichotomy for undirected
vertex-labeled simple graphs, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.LabeledDigraph.labelFiber`, `edgeFiber`: vertex fibers $V^a$ and arc fibers $E^{a, b}$.
* `PaperLib.LabeledDigraph.longestWalkFrom`, `longestWalkTo`: maximum edge-lengths $\ell^+(q)$ and
  $\ell^-(q)$ of finite walks starting and ending at $q$ in a finite acyclic labeled digraph.

## Main results

* `PaperLib.LabeledDigraph.card_productVertex_eq_sum_labelFiber`,
  `PaperLib.LabeledDigraph.arcCount_directProduct_eq_sum_edgeFiber`: exact alphabet-fiber sum
  formulas for $|V(G_1 \otimes G_2)|$ and $|E(G_1 \otimes G_2)|$.
* `PaperLib.LabeledDigraph.IsAcyclic.longestWalkFrom_eq_sup`,
  `PaperLib.LabeledDigraph.IsAcyclic.longestWalkTo_eq_sup`,
  `PaperLib.LabeledDigraph.occursIn_iff_exists_longestWalkFrom_directProduct_pathDigraph`,
  `PaperLib.LabeledDigraph.longestCommonLength_eq_of_isAcyclic`,
  `PaperLib.LabeledDigraph.matchingStat_eq_of_isAcyclic`,
  `PaperLib.LabeledDigraph.longestRepeatedLength_eq_of_isAcyclic`: dynamic-programming recurrences
  and extremal formulas on acyclic labeled direct products.
* `PaperLib.LabeledSimpleGraph.exists_isRepeatedString_two_le_iff_infRepeated`,
  `PaperLib.LabeledSimpleGraph.exists_isRepeatedString_length_two_iff`: undirected walk-repetition
  dichotomy.

## References

* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  ISBN 978-1-4398-1304-1.
* N. Rizzo, A. I. Tomescu, and A. Policriti, *The labeled direct product optimally solves string
  problems on graphs*, Algorithmica 84 (2022), 1484–1509, doi:10.1007/s00453-022-00989-x.

## Tags

directed graph, direct product, dynamic programming, directed acyclic graph, longest repeated
substring, longest common substring, matching statistics
-/

public section

namespace PaperLib

open Finset Function Relation

namespace LabeledDigraph

section FiberCounting

variable {V V₁ V₂ α : Type*}

/-- Finite set `V^a` of `a`-labeled vertices of a finite labeled digraph `G`. -/
noncomputable def labelFiber [Fintype V] (G : LabeledDigraph V α) (a : α) : Finset V := by
  classical exact Finset.univ.filter fun v : V ↦ G.label v = a

/-- Membership in `labelFiber`. -/
@[simp] theorem mem_labelFiber_iff [Fintype V] {G : LabeledDigraph V α} {a : α} {v : V} :
    v ∈ G.labelFiber a ↔ G.label v = a := by
  unfold labelFiber; classical simp

/-- Finite set `E^{a, b}` of arcs `(u, v)` of `G` with `G.label u = a` and `G.label v = b`. -/
noncomputable def edgeFiber [Fintype V] (G : LabeledDigraph V α) (a b : α) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ G.label e.1 = a ∧ G.label e.2 = b

/-- Membership in `edgeFiber`. -/
theorem mem_edgeFiber_iff [Fintype V] {G : LabeledDigraph V α} {a b : α} {e : V × V} :
    e ∈ G.edgeFiber a b ↔ G.Adj e.1 e.2 ∧ G.label e.1 = a ∧ G.label e.2 = b := by
  unfold edgeFiber; classical simp

private lemma card_productVertex_eq_filter [Fintype V₁] [Fintype V₂]
    (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) [DecidableEq α] :
    Fintype.card (ProductVertex G₁ G₂) =
      (Finset.univ.filter fun q : V₁ × V₂ ↦ G₁.label q.1 = G₂.label q.2).card := by
  rw [Fintype.card_congr (productVertexEquivSubtype G₁ G₂)]
  exact Fintype.card_subtype fun q : V₁ × V₂ ↦ G₁.label q.1 = G₂.label q.2

private lemma edgePairMap_injective {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α} :
    Injective (fun p : ProductVertex G₁ G₂ × ProductVertex G₁ G₂ ↦
      ((p.1.fst, p.2.fst), (p.1.snd, p.2.snd))) := fun a b h ↦ by
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h1 with ⟨h11, h21⟩
  rcases Prod.mk.inj h2 with ⟨h12, h22⟩
  exact Prod.ext (ProductVertex.ext h11 h12) (ProductVertex.ext h21 h22)

/-- Exact alphabet-fiber sum formula for the vertex count of `G₁ ⊗ G₂`. -/
theorem card_productVertex_eq_sum_labelFiber [Fintype V₁] [Fintype V₂] [Fintype α]
    (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    Fintype.card (ProductVertex G₁ G₂) =
      ∑ a : α, #(G₁.labelFiber a) * #(G₂.labelFiber a) := by
  classical
  rw [card_productVertex_eq_filter]
  simp_rw [← Finset.card_product]
  rw [← Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun q h₁ h₂ ↦
    hne ((mem_labelFiber_iff.mp (Finset.mem_product.mp h₁).1).symm.trans
      (mem_labelFiber_iff.mp (Finset.mem_product.mp h₂).1))]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
    mem_labelFiber_iff]
  exact ⟨fun h ↦ ⟨G₁.label u, rfl, h.symm⟩, fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂.symm⟩

/-- Exact alphabet-pair fiber sum formula for the arc count of `G₁ ⊗ G₂`. -/
theorem arcCount_directProduct_eq_sum_edgeFiber [Fintype V₁] [Fintype V₂] [Fintype α]
    (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    (G₁.directProduct G₂).arcCount =
      ∑ a : α, ∑ b : α, #(G₁.edgeFiber a b) * #(G₂.edgeFiber a b) := by
  classical
  rw [(G₁.directProduct G₂).arcCount_eq_card_filter, ← Fintype.sum_prod_type']
  simp_rw [← Finset.card_product]
  rw [← Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
    have he₁ := mem_edgeFiber_iff.mp (Finset.mem_product.mp h₁).1
    have he₂ := mem_edgeFiber_iff.mp (Finset.mem_product.mp h₂).1
    exact hne (Prod.ext (he₁.2.1.symm.trans he₂.2.1) (he₁.2.2.symm.trans he₂.2.2))]
  refine Finset.card_bij (fun p _ ↦ ((p.1.fst, p.2.fst), (p.1.snd, p.2.snd)))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ edgePairMap_injective h) fun e he ↦ ?_
  · rcases (Finset.mem_filter.mp hp).2 with ⟨hadj₁, hadj₂⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      mem_edgeFiber_iff, Prod.exists]
    exact ⟨G₁.label p.1.fst, G₁.label p.2.fst, ⟨hadj₁, rfl, rfl⟩,
      ⟨hadj₂, p.1.label_eq.symm, p.2.label_eq.symm⟩⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      mem_edgeFiber_iff, Prod.exists] at he
    rcases he with ⟨_, _, ⟨hadj₁, hu₁, hu₂⟩, ⟨hadj₂, hv₁, hv₂⟩⟩
    let q₁ : ProductVertex G₁ G₂ := ⟨e.1.1, e.2.1, hu₁.trans hv₁.symm⟩
    let q₂ : ProductVertex G₁ G₂ := ⟨e.1.2, e.2.2, hu₂.trans hv₂.symm⟩
    exact ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₁, hadj₂⟩, rfl⟩

/-- Worst-case vertex bound `|V(G₁ ⊗ G₂)| ≤ |V₁| * |V₂|`. -/
theorem card_productVertex_le_mul [Fintype V₁] [Fintype V₂]
    (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    Fintype.card (ProductVertex G₁ G₂) ≤ Fintype.card V₁ * Fintype.card V₂ := by
  classical
  rw [card_productVertex_eq_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_prod])

/-- Worst-case arc bound `|E(G₁ ⊗ G₂)| ≤ |E₁| * |E₂|`. -/
theorem arcCount_directProduct_le_mul [Fintype V₁] [Fintype V₂]
    (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    (G₁.directProduct G₂).arcCount ≤ G₁.arcCount * G₂.arcCount := by
  classical
  rw [(G₁.directProduct G₂).arcCount_eq_card_filter, G₁.arcCount_eq_card_filter,
    G₂.arcCount_eq_card_filter, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.fst, p.2.fst), (p.1.snd, p.2.snd)))
    (fun p hp ↦ ?_) fun _ _ _ _ h ↦ edgePairMap_injective h
  have hadj := (directProduct_adj p.1 p.2).mp (Finset.mem_filter.mp hp).2
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2⟩⟩

/-- Quadratic bound `|V'| + |E'| ≤ 5 * |E₁| * |E₂|` when neither graph has isolated vertices. -/
theorem card_add_arcCount_directProduct_le [Fintype V₁] [Fintype V₂]
    {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (h₁ : G₁.HasNoIsolatedVertices) (h₂ : G₂.HasNoIsolatedVertices) :
    Fintype.card (ProductVertex G₁ G₂) + (G₁.directProduct G₂).arcCount ≤
      5 * G₁.arcCount * G₂.arcCount := by
  have hv : Fintype.card (ProductVertex G₁ G₂) ≤ 4 * G₁.arcCount * G₂.arcCount :=
    (card_productVertex_le_mul G₁ G₂).trans ((Nat.mul_le_mul (card_le_two_mul_arcCount h₁)
      (card_le_two_mul_arcCount h₂)).trans_eq (by ring))
  exact (Nat.add_le_add hv (arcCount_directProduct_le_mul G₁ G₂)).trans_eq (by ring)

/-- Linear vertex bound when every label occurs on at most `c` pairs in `V₁ × V₂`. -/
theorem card_productVertex_le_of_labelFiber_mul_le [Fintype V₁] [Fintype V₂]
    {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α} {c : ℕ}
    (hc : ∀ a : α, #(G₁.labelFiber a) * #(G₂.labelFiber a) ≤ c) :
    Fintype.card (ProductVertex G₁ G₂) ≤ c * Fintype.card V₁ := by
  classical
  rw [card_productVertex_eq_filter]
  let A : Finset α := Finset.univ.image G₁.label
  let P : Finset (V₁ × V₂) := Finset.univ.filter fun q : V₁ × V₂ ↦ G₁.label q.1 = G₂.label q.2
  have hsub : P ⊆ A.biUnion fun a ↦ G₁.labelFiber a ×ˢ G₂.labelFiber a := by
    intro ⟨u, v⟩ h
    have heq := (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨G₁.label u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
      Finset.mem_product.mpr ⟨mem_labelFiber_iff.mpr rfl, mem_labelFiber_iff.mpr heq.symm⟩⟩
  calc P.card ≤ #(A.biUnion fun a ↦ G₁.labelFiber a ×ˢ G₂.labelFiber a) := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, #(G₁.labelFiber a ×ˢ G₂.labelFiber a) := Finset.card_biUnion_le
    _ = ∑ a ∈ A, #(G₁.labelFiber a) * #(G₂.labelFiber a) := by simp [Finset.card_product]
    _ ≤ ∑ _a ∈ A, c := Finset.sum_le_sum fun a _ ↦ hc a
    _ = #A * c := by simp
    _ ≤ Fintype.card V₁ * c :=
        Nat.mul_le_mul_right c (Finset.card_image_le.trans_eq Finset.card_univ)
    _ = c * Fintype.card V₁ := Nat.mul_comm _ _

end FiberCounting

section DagDynamicProgramming

variable {V V₁ V₂ α : Type*}

/-- Maximum edge-length `ℓ^+(q)` of a finite walk starting at `q` in `G` (`0` at sinks). -/
@[expose] noncomputable def longestWalkFrom (G : LabeledDigraph V α) (q : V) : ℕ :=
  sSup {k : ℕ | ∃ p, G.IsWalkFrom q p ∧ p.length = k + 1}

/-- Maximum edge-length `ℓ^-(q)` of a finite walk ending at `q` in `G` (`0` at sources). -/
@[expose] noncomputable def longestWalkTo (G : LabeledDigraph V α) (q : V) : ℕ :=
  sSup {k : ℕ | ∃ p, G.IsWalkTo q p ∧ p.length = k + 1}

private lemma bddAbove_walkFrom [Finite V] {G : LabeledDigraph V α} (hG : G.IsAcyclic) (q : V) :
    BddAbove {k : ℕ | ∃ p, G.IsWalkFrom q p ∧ p.length = k + 1} := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, fun k ⟨p, hp, hlen⟩ ↦ ?_⟩
  have := hG.length_le_card_of_isWalk hp.1; omega

private lemma bddAbove_walkTo [Finite V] {G : LabeledDigraph V α} (hG : G.IsAcyclic) (q : V) :
    BddAbove {k : ℕ | ∃ p, G.IsWalkTo q p ∧ p.length = k + 1} := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, fun k ⟨p, hp, hlen⟩ ↦ ?_⟩
  have := hG.length_le_card_of_isWalk hp.1; omega

/-- Every walk starting at `q` in a finite acyclic digraph has length `≤ ℓ^+(q) + 1`. -/
theorem IsAcyclic.length_le_longestWalkFrom_add_one [Finite V] {G : LabeledDigraph V α}
    (hG : G.IsAcyclic) {q : V} {p : List V} (hp : G.IsWalkFrom q p) :
    p.length ≤ G.longestWalkFrom q + 1 := by
  have hk : p.length - 1 ≤ G.longestWalkFrom q :=
    le_csSup (bddAbove_walkFrom hG q) ⟨p, hp, by have := hp.1.length_pos; omega⟩
  have := hp.1.length_pos; omega

/-- Every walk ending at `q` in a finite acyclic digraph has length `≤ ℓ^-(q) + 1`. -/
theorem IsAcyclic.length_le_longestWalkTo_add_one [Finite V] {G : LabeledDigraph V α}
    (hG : G.IsAcyclic) {q : V} {p : List V} (hp : G.IsWalkTo q p) :
    p.length ≤ G.longestWalkTo q + 1 := by
  have hk : p.length - 1 ≤ G.longestWalkTo q :=
    le_csSup (bddAbove_walkTo hG q) ⟨p, hp, by have := hp.1.length_pos; omega⟩
  have := hp.1.length_pos; omega

/-- In a finite acyclic digraph, some walk from `q` attains vertex-length `ℓ^+(q) + 1`. -/
theorem IsAcyclic.exists_isWalkFrom_longestWalkFrom [Finite V] {G : LabeledDigraph V α}
    (hG : G.IsAcyclic) (q : V) :
    ∃ p, G.IsWalkFrom q p ∧ p.length = G.longestWalkFrom q + 1 := by
  have hne : {k : ℕ | ∃ p, G.IsWalkFrom q p ∧ p.length = k + 1}.Nonempty :=
    ⟨0, [q], ⟨isWalk_singleton G q, rfl⟩, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_walkFrom hG q)

/-- In a finite acyclic digraph, some walk ending at `q` attains vertex-length `ℓ^-(q) + 1`. -/
theorem IsAcyclic.exists_isWalkTo_longestWalkTo [Finite V] {G : LabeledDigraph V α}
    (hG : G.IsAcyclic) (q : V) :
    ∃ p, G.IsWalkTo q p ∧ p.length = G.longestWalkTo q + 1 := by
  have hne : {k : ℕ | ∃ p, G.IsWalkTo q p ∧ p.length = k + 1}.Nonempty :=
    ⟨0, [q], ⟨isWalk_singleton G q, rfl⟩, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_walkTo hG q)

/-- Dynamic-programming recurrence for `ℓ^+(q)` on a finite acyclic digraph. -/
theorem IsAcyclic.longestWalkFrom_eq_sup [Fintype V] {G : LabeledDigraph V α}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (q : V) :
    G.longestWalkFrom q =
      ((Finset.univ.filter fun q' : V ↦ G.Adj q q').sup fun q' ↦ G.longestWalkFrom q' + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hlen⟩ := hG.exists_isWalkFrom_longestWalkFrom q
    rcases p with _ | ⟨u, _ | ⟨q', rs⟩⟩
    · exact absurd rfl hp.1.ne_nil
    · simp at hlen; omega
    · have hu : u = q := by simpa using hp.2
      subst u
      have hstep := isWalk_cons_cons_iff.mp hp.1
      have hle := hG.length_le_longestWalkFrom_add_one ⟨hstep.2, rfl⟩
      have hsup : G.longestWalkFrom q' + 1 ≤
          ((Finset.univ.filter fun w : V ↦ G.Adj q w).sup fun w ↦ G.longestWalkFrom w + 1) :=
        Finset.le_sup (f := fun w ↦ G.longestWalkFrom w + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hstep.1⟩)
      simp at hlen hle; omega
  · refine Finset.sup_le fun q' hq' ↦ ?_
    have hadj := (Finset.mem_filter.mp hq').2
    obtain ⟨p, hp, hlen⟩ := hG.exists_isWalkFrom_longestWalkFrom q'
    rcases p with _ | ⟨u, rs⟩
    · exact absurd rfl hp.1.ne_nil
    have hu : u = q' := by simpa using hp.2
    subst u
    have hcons : G.IsWalkFrom q (q :: q' :: rs) := ⟨isWalk_cons_cons_iff.mpr ⟨hadj, hp.1⟩, rfl⟩
    have hle := hG.length_le_longestWalkFrom_add_one hcons
    simp at hlen hle; omega

/-- Dynamic-programming recurrence for `ℓ^-(q)` on a finite acyclic digraph. -/
theorem IsAcyclic.longestWalkTo_eq_sup [Fintype V] {G : LabeledDigraph V α}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (q : V) :
    G.longestWalkTo q =
      ((Finset.univ.filter fun q' : V ↦ G.Adj q' q).sup fun q' ↦ G.longestWalkTo q' + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hlen⟩ := hG.exists_isWalkTo_longestWalkTo q
    by_cases h1 : p.length ≤ 1
    · omega
    · have hdl_ne : p.dropLast ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
      have hsplit : p = p.dropLast ++ [q] := by
        have hlt := hp.2
        rw [List.getLast?_eq_some_getLast hp.1.ne_nil, Option.some.injEq] at hlt
        conv_lhs => rw [← List.dropLast_append_getLast hp.1.ne_nil, hlt]
      have hch := List.isChain_append.mp (hsplit ▸ hp.1.isChain)
      let q' := p.dropLast.getLast hdl_ne
      have hadj : G.Adj q' q := hch.2.2 q' (List.getLast?_eq_some_getLast hdl_ne) q rfl
      have hto : G.IsWalkTo q' p.dropLast :=
        ⟨⟨hdl_ne, hch.1⟩, List.getLast?_eq_some_getLast hdl_ne⟩
      have hle := hG.length_le_longestWalkTo_add_one hto
      have hsup : G.longestWalkTo q' + 1 ≤
          ((Finset.univ.filter fun w : V ↦ G.Adj w q).sup fun w ↦ G.longestWalkTo w + 1) :=
        Finset.le_sup (f := fun w ↦ G.longestWalkTo w + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hadj⟩)
      rw [List.length_dropLast] at hle; omega
  · refine Finset.sup_le fun q' hq' ↦ ?_
    have hadj := (Finset.mem_filter.mp hq').2
    obtain ⟨p, hp, hlen⟩ := hG.exists_isWalkTo_longestWalkTo q'
    have hlt : p.getLast hp.1.ne_nil = q' := by
      have := hp.2; rwa [List.getLast?_eq_some_getLast hp.1.ne_nil, Option.some.injEq] at this
    have happ : G.IsWalkTo q (p ++ [q]) :=
      ⟨hp.1.append (isWalk_singleton G q) (by simpa [hlt] using hadj), by simp⟩
    have hle := hG.length_le_longestWalkTo_add_one happ
    rw [List.length_append, List.length_singleton] at hle; omega

/-- Pattern matching (`SMLG`) via `G ⊗ pathDigraph S`: a nonempty string `S` occurs in `G` iff
some vertex `q` of `G ⊗ pathDigraph S` satisfies `ℓ^+(q) = S.length - 1`. -/
theorem occursIn_iff_exists_longestWalkFrom_directProduct_pathDigraph [Finite V]
    {G : LabeledDigraph V α} {S : List α} (hS : S ≠ []) :
    G.OccursIn S ↔ ∃ q : ProductVertex G (pathDigraph S),
      (G.directProduct (pathDigraph S)).longestWalkFrom q = S.length - 1 := by
  have hacyc : (G.directProduct (pathDigraph S)).IsAcyclic :=
    isAcyclic_directProduct_right G (isAcyclic_pathDigraph S)
  have hpos : 0 < S.length := List.length_pos_iff.mpr hS
  constructor
  · rintro ⟨p, hp, hsp⟩
    have hpair_sp : G.spell p = (pathDigraph S).spell (List.finRange S.length) :=
      hsp.trans (spell_finRange_pathDigraph S).symm
    let w := pairWalk p (List.finRange S.length) hpair_sp
    have hw : (G.directProduct (pathDigraph S)).IsWalk w :=
      isWalk_pairWalk hp (isWalk_finRange_pathDigraph hS) hpair_sp
    have hwlen : w.length = S.length := by
      rw [length_pairWalk, ← G.length_spell p, hsp]
    refine ⟨w.head hw.ne_nil, le_antisymm ?_ ?_⟩
    · obtain ⟨w', hw', hlen'⟩ := hacyc.exists_isWalkFrom_longestWalkFrom (w.head hw.ne_nil)
      have h2 := isWalk_sndWalk hw'.1
      have h2le : (sndWalk w').length ≤ S.length := by
        simpa using (isAcyclic_pathDigraph S).length_le_card_of_isWalk h2
      rw [length_sndWalk] at h2le; omega
    · have hle := hacyc.length_le_longestWalkFrom_add_one
        ⟨hw, List.head?_eq_some_head hw.ne_nil⟩
      omega
  · rintro ⟨q, hq⟩
    obtain ⟨w, hw, hlen⟩ := hacyc.exists_isWalkFrom_longestWalkFrom q
    have hwlen : w.length = S.length := by omega
    have hsnd : sndWalk w = List.finRange S.length :=
      eq_finRange_of_isWalk_pathDigraph (isWalk_sndWalk hw.1) (by simp [hwlen])
    refine ⟨fstWalk w, isWalk_fstWalk hw.1, ?_⟩
    rw [spell_fstWalk, ← spell_sndWalk, hsnd, spell_finRange_pathDigraph]

/-- When `G₁ ⊗ G₂` is acyclic, `longestCommonLength G₁ G₂ = sup_{q ∈ V'} (ℓ^+(q) + 1)`. -/
theorem longestCommonLength_eq_of_isAcyclic [Fintype V₁] [Fintype V₂]
    {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (hacyc : (G₁.directProduct G₂).IsAcyclic) :
    longestCommonLength G₁ G₂ =
      ((Finset.univ.sup fun q : ProductVertex G₁ G₂ ↦
        (G₁.directProduct G₂).longestWalkFrom q + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine longestCommonLength_le fun S hS ↦ ?_
    obtain ⟨w, hw, rfl⟩ := occursIn_directProduct_iff.mpr hS
    rw [length_spell]
    exact_mod_cast (hacyc.length_le_longestWalkFrom_add_one
      ⟨hw, List.head?_eq_some_head hw.ne_nil⟩).trans
      (Finset.le_sup (f := fun q ↦ (G₁.directProduct G₂).longestWalkFrom q + 1)
        (Finset.mem_univ (w.head hw.ne_nil)))
  · by_cases hne : (Finset.univ : Finset (ProductVertex G₁ G₂)).Nonempty
    · obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun q ↦ (G₁.directProduct G₂).longestWalkFrom q + 1)
      rw [hq]
      obtain ⟨w, hw, hlen⟩ := hacyc.exists_isWalkFrom_longestWalkFrom q
      have hcomm : IsCommonString G₁ G₂ ((G₁.directProduct G₂).spell w) :=
        occursIn_directProduct_iff.mp ⟨w, hw.1, rfl⟩
      simpa [length_spell, hlen] using le_longestCommonLength hcomm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le

/-- When `G₁ ⊗ G₂` is acyclic, `matchingStat G₁ G₂ u = sup_{q.fst = u} (ℓ^+(q) + 1)`. -/
theorem matchingStat_eq_of_isAcyclic [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (hacyc : (G₁.directProduct G₂).IsAcyclic) (u : V₁) :
    matchingStat G₁ G₂ u =
      (((Finset.univ.filter fun q : ProductVertex G₁ G₂ ↦ q.fst = u).sup fun q ↦
        (G₁.directProduct G₂).longestWalkFrom q + 1 : ℕ) : ℕ∞) := by
  let F : Finset (ProductVertex G₁ G₂) := Finset.univ.filter fun q ↦ q.fst = u
  refine le_antisymm ?_ ?_
  · refine matchingStat_le fun S h₁ h₂ ↦ ?_
    obtain ⟨q, hqu, w, hw, rfl⟩ := occursFrom_and_occursIn_iff_directProduct.mp ⟨h₁, h₂⟩
    rw [length_spell]
    exact_mod_cast (hacyc.length_le_longestWalkFrom_add_one hw).trans
      (Finset.le_sup (f := fun q ↦ (G₁.directProduct G₂).longestWalkFrom q + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqu⟩))
  · change ((F.sup _ : ℕ) : ℕ∞) ≤ _
    by_cases hne : F.Nonempty
    · obtain ⟨q, hqF, hq⟩ := Finset.exists_mem_eq_sup F hne
        (fun q ↦ (G₁.directProduct G₂).longestWalkFrom q + 1)
      rw [hq]
      obtain ⟨w, hw, hlen⟩ := hacyc.exists_isWalkFrom_longestWalkFrom q
      have ⟨h₁, h₂⟩ := occursFrom_and_occursIn_iff_directProduct.mpr
        ⟨q, (Finset.mem_filter.mp hqF).2, w, hw, rfl⟩
      simpa [length_spell, hlen] using le_matchingStat h₁ h₂
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le

/-- On a finite acyclic digraph `G`, `longestRepeatedLength G` equals the maximum of
`ℓ^-(q) + ℓ^+(q) + 1` over all off-diagonal vertices `q` of `G ⊗ G` with `q.fst ≠ q.snd`. -/
theorem longestRepeatedLength_eq_of_isAcyclic [Fintype V] [DecidableEq V]
    {G : LabeledDigraph V α} (hG : G.IsAcyclic) :
    G.longestRepeatedLength =
      (((Finset.univ.filter fun q : ProductVertex G G ↦ q.fst ≠ q.snd).sup fun q ↦
        (G.directProduct G).longestWalkTo q + (G.directProduct G).longestWalkFrom q +
          1 : ℕ) : ℕ∞) := by
  have hP : (G.directProduct G).IsAcyclic := isAcyclic_self_directProduct_iff.mpr hG
  let D : Finset (ProductVertex G G) := Finset.univ.filter fun q ↦ q.fst ≠ q.snd
  let score : ProductVertex G G → ℕ := fun q ↦
    (G.directProduct G).longestWalkTo q + (G.directProduct G).longestWalkFrom q + 1
  refine le_antisymm ?_ ?_
  · refine longestRepeatedLength_le fun S hS ↦ ?_
    obtain ⟨w, hw, ⟨q, hqw, hqne⟩, rfl⟩ := isRepeatedString_iff_directProduct.mp hS
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqw
    have hpre : (G.directProduct G).IsWalkTo w[i] (w.take (i + 1)) := by
      refine ⟨hw.take (by omega), ?_⟩
      rw [List.getLast?_take, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.some_or]
    have hsuf : (G.directProduct G).IsWalkFrom w[i] (w.drop i) :=
      ⟨hw.drop hi, by rw [List.head?_drop, List.getElem?_eq_getElem hi]⟩
    have h1 := hP.length_le_longestWalkTo_add_one hpre
    have h2 := hP.length_le_longestWalkFrom_add_one hsuf
    rw [List.length_take, Nat.min_eq_left (by omega)] at h1
    rw [List.length_drop] at h2
    have hle : w.length ≤ score w[i] := by dsimp [score]; omega
    have hsup : score w[i] ≤ D.sup score :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqne⟩)
    rw [length_spell]; exact_mod_cast hle.trans hsup
  · change ((D.sup score : ℕ) : ℕ∞) ≤ _
    by_cases hne : D.Nonempty
    · obtain ⟨q, hqD, hq⟩ := Finset.exists_mem_eq_sup D hne score
      rw [hq]
      obtain ⟨p₁, hp₁, hlen₁⟩ := hP.exists_isWalkTo_longestWalkTo q
      obtain ⟨p₂, hp₂, hlen₂⟩ := hP.exists_isWalkFrom_longestWalkFrom q
      have hjoin : p₁.getLast hp₁.1.ne_nil = p₂.head hp₂.1.ne_nil := by
        have h1 := hp₁.2; rw [List.getLast?_eq_some_getLast hp₁.1.ne_nil, Option.some.injEq] at h1
        have h2 := hp₂.2; rw [List.head?_eq_some_head hp₂.1.ne_nil, Option.some.injEq] at h2
        exact h1.trans h2.symm
      have hw : (G.directProduct G).IsWalk (p₁ ++ p₂.tail) := hp₁.1.append_tail hp₂.1 hjoin
      have hqm : q ∈ p₁ ++ p₂.tail := by
        have h1 := hp₁.2; rw [List.getLast?_eq_some_getLast hp₁.1.ne_nil, Option.some.injEq] at h1
        exact List.mem_append_left _ (h1 ▸ List.getLast_mem hp₁.1.ne_nil)
      have hrep : G.IsRepeatedString ((G.directProduct G).spell (p₁ ++ p₂.tail)) :=
        isRepeatedString_iff_directProduct.mpr ⟨p₁ ++ p₂.tail, hw,
          ⟨q, hqm, (Finset.mem_filter.mp hqD).2⟩, rfl⟩
      have hlen : (p₁ ++ p₂.tail).length = score q := by
        rw [List.length_append, List.length_tail]; dsimp [score]; omega
      have hle := le_longestRepeatedLength hrep
      rwa [length_spell, hlen] at hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le

end DagDynamicProgramming

end LabeledDigraph

namespace LabeledSimpleGraph

variable {V α : Type*} (G : LabeledSimpleGraph V α)

/-- A vertex-labeled undirected simple graph has a repeated walk string of length at least `2` iff
it has an infinite repeated walk string. -/
theorem exists_isRepeatedString_two_le_iff_infRepeated :
    (∃ S : List α, G.toLabeledDigraph.IsRepeatedString S ∧ 2 ≤ S.length) ↔
      ∃ w : ℕ → α, G.toLabeledDigraph.IsInfRepeatedString w := by
  let D := G.toLabeledDigraph
  constructor
  · rintro ⟨_, ⟨p, q, hp, hq, hne, rfl, hsq⟩, hlen⟩
    rw [LabeledDigraph.length_spell] at hlen
    have hplen : p.length = q.length := by
      simpa using (congrArg List.length hsq).symm
    obtain ⟨i, hi, hne_i⟩ : ∃ i, ∃ h : i < p.length, p[i]'h ≠ q[i]'(hplen ▸ h) := by
      by_contra hall; push Not at hall
      exact hne (List.ext_getElem hplen fun i h1 _ ↦ hall i h1)
    have twoCycle : ∀ {a b : V}, G.Adj a b → D.IsClosedWalk [a, b] := fun {_ b} hab ↦
      ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩,
        G.toLabeledDigraph_adj_symm hab⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hp01 : G.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
        List.isChain_iff_getElem.mp hp.isChain 0 (by omega)
      have hq01 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) :=
        List.isChain_iff_getElem.mp hq.isChain 0 (by omega)
      have hl0 : G.label (p[0]'(by omega)) = G.label (q[0]'(by omega)) := by
        have h := congrArg (fun l ↦ l[0]?) hsq.symm
        simp only [LabeledDigraph.getElem?_spell, List.getElem?_eq_getElem (show 0 < p.length by
          omega), List.getElem?_eq_getElem (show 0 < q.length by omega), Option.map_some,
          Option.some.injEq] at h
        exact h
      have hl1 : G.label (p[1]'(by omega)) = G.label (q[1]'(by omega)) := by
        have h := congrArg (fun l ↦ l[1]?) hsq.symm
        simp only [LabeledDigraph.getElem?_spell, List.getElem?_eq_getElem (show 1 < p.length by
          omega), List.getElem?_eq_getElem (show 1 < q.length by omega), Option.map_some,
          Option.some.injEq] at h
        exact h
      let w₁ := LabeledDigraph.periodicSeq [] [p[0]'(by omega), p[1]'(by omega)] (by simp)
      let w₂ := LabeledDigraph.periodicSeq [] [q[0]'(by omega), q[1]'(by omega)] (by simp)
      have hw₁ := LabeledDigraph.isInfWalk_periodicSeq (twoCycle hp01) List.isChain_nil
        (fun h ↦ (h rfl).elim)
      have hw₂ := LabeledDigraph.isInfWalk_periodicSeq (twoCycle hq01) List.isChain_nil
        (fun h ↦ (h rfl).elim)
      refine ⟨D.infSpell w₁, w₁, w₂, hw₁, hw₂,
        fun heq ↦ hne_i (by simpa [w₁, w₂] using congrFun heq 0),
        rfl, ?_⟩
      rw [LabeledDigraph.infSpell_periodicSeq, LabeledDigraph.infSpell_periodicSeq]
      congr 1; simp [D, hl0, hl1]
    · have hp1 : G.Adj (p[i - 1]'(by omega)) (p[i]'hi) := by
        simpa [show i - 1 + 1 = i by omega] using
          List.isChain_iff_getElem.mp hp.isChain (i - 1) (by omega)
      have hq1 : G.Adj (q[i - 1]'(by omega)) (q[i]'(hplen ▸ hi)) := by
        simpa [show i - 1 + 1 = i by omega] using
          List.isChain_iff_getElem.mp hq.isChain (i - 1) (by omega)
      have hlm : G.label (p[i - 1]'(by omega)) = G.label (q[i - 1]'(by omega)) := by
        have h := congrArg (fun l ↦ l[i - 1]?) hsq.symm
        simp only [LabeledDigraph.getElem?_spell, List.getElem?_eq_getElem
          (show i - 1 < p.length by omega), List.getElem?_eq_getElem
          (show i - 1 < q.length by omega), Option.map_some, Option.some.injEq] at h
        exact h
      have hli : G.label (p[i]'hi) = G.label (q[i]'(hplen ▸ hi)) := by
        have h := congrArg (fun l ↦ l[i]?) hsq.symm
        simp only [LabeledDigraph.getElem?_spell, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hplen ▸ hi), Option.map_some, Option.some.injEq] at h
        exact h
      let w₁ := LabeledDigraph.periodicSeq [] [p[i - 1]'(by omega), p[i]'hi] (by simp)
      let w₂ := LabeledDigraph.periodicSeq [] [q[i - 1]'(by omega), q[i]'(hplen ▸ hi)] (by simp)
      have hw₁ := LabeledDigraph.isInfWalk_periodicSeq (twoCycle hp1) List.isChain_nil
        (fun h ↦ (h rfl).elim)
      have hw₂ := LabeledDigraph.isInfWalk_periodicSeq (twoCycle hq1) List.isChain_nil
        (fun h ↦ (h rfl).elim)
      refine ⟨D.infSpell w₁, w₁, w₂, hw₁, hw₂,
        fun heq ↦ hne_i (by simpa [w₁, w₂] using congrFun heq 1),
        rfl, ?_⟩
      rw [LabeledDigraph.infSpell_periodicSeq, LabeledDigraph.infSpell_periodicSeq]
      congr 1; simp [D, hlm, hli]
  · rintro ⟨w, hw⟩
    obtain ⟨S, hS, hlt⟩ := (LabeledDigraph.HasUnboundedRepeatedStrings.of_isInfRepeatedString hw) 1
    exact ⟨S, hS, by omega⟩

/-- An undirected labeled simple graph has a repeated walk string of length `2` iff it has two
distinct oriented edges with matching endpoint labels. -/
theorem exists_isRepeatedString_length_two_iff :
    (∃ S : List α, G.toLabeledDigraph.IsRepeatedString S ∧ S.length = 2) ↔
      ∃ e₁ e₂ : V × V, e₁ ≠ e₂ ∧ G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
        G.label e₁.1 = G.label e₂.1 ∧ G.label e₁.2 = G.label e₂.2 := by
  constructor
  · rintro ⟨_, ⟨p, q, hp, hq, hne, rfl, hsq⟩, hlen⟩
    have hqlen : q.length = 2 := by
      have := congrArg List.length hsq; simp at this hlen; omega
    rcases p with _ | ⟨u₁, _ | ⟨v₁, _ | _⟩⟩ <;> simp at hlen
    rcases q with _ | ⟨u₂, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hqlen
    simp only [LabeledDigraph.spell_cons, LabeledDigraph.spell_nil, List.cons.injEq,
      and_true] at hsq
    refine ⟨(u₁, v₁), (u₂, v₂), fun h ↦ hne ?_, LabeledDigraph.isWalk_pair_iff.mp hp,
      LabeledDigraph.isWalk_pair_iff.mp hq, hsq.1.symm, hsq.2.symm⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hne, h₁, h₂, hlu, hlv⟩
    refine ⟨[G.label u₁, G.label v₁], ⟨[u₁, v₁], [u₂, v₂],
      LabeledDigraph.isWalk_pair_iff.mpr h₁, LabeledDigraph.isWalk_pair_iff.mpr h₂,
      fun h ↦ hne ?_, rfl, by simp [hlu, hlv]⟩, by simp⟩
    rcases List.cons.inj h with ⟨rfl, h'⟩
    rcases List.cons.inj h' with ⟨rfl, _⟩; rfl

end LabeledSimpleGraph

-- Private non-degenerate witness verifying fiber counting and DAG DP on a 3-vertex fork.
private example : ∃ G : LabeledDigraph (Fin 3) Bool,
    G.IsAcyclic ∧ Fintype.card (LabeledDigraph.ProductVertex G G) = 5 ∧
    G.longestRepeatedLength = 2 := by
  let G : LabeledDigraph (Fin 3) Bool :=
    ⟨⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩, fun u ↦ decide (u ≠ 0)⟩
  have hacyc : G.IsAcyclic := fun v hv ↦ by
    rcases TransGen.head'_iff.mp hv with ⟨w, ⟨rfl, rfl | rfl⟩, hw⟩ <;>
      rcases ReflTransGen.cases_head hw with h | ⟨_, ⟨h, _⟩, _⟩ <;>
      exact absurd h (by decide)
  refine ⟨G, hacyc, ?_, ?_⟩
  · rw [LabeledDigraph.card_productVertex_eq_sum_labelFiber]
    have hf : #(G.labelFiber false) = 1 := by
      have : G.labelFiber false = {0} := by
        ext ⟨n, hn⟩; rcases n with _ | _ | _ | _ <;> simp [G] at hn ⊢
      simp [this]
    have ht : #(G.labelFiber true) = 2 := by
      have : G.labelFiber true = {1, 2} := by
        ext ⟨n, hn⟩; rcases n with _ | _ | _ | _ <;> try (simp [G]; done)
        omega
      simp [this]
    simp [hf, ht]
  · refine le_antisymm ?_
      (LabeledDigraph.le_longestRepeatedLength (S := [false, true])
        ⟨[0, 1], [0, 2], LabeledDigraph.isWalk_pair_iff.mpr ⟨rfl, .inl rfl⟩,
          LabeledDigraph.isWalk_pair_iff.mpr ⟨rfl, .inr rfl⟩, by decide, rfl, rfl⟩)
    refine LabeledDigraph.longestRepeatedLength_le ?_
    rintro _ ⟨p, _, hp, _, _, rfl, _⟩
    rw [LabeledDigraph.length_spell]
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · exact absurd rfl hp.ne_nil
    · exact (by decide : (1 : ℕ∞) ≤ 2)
    · exact le_rfl
    · have h1 := LabeledDigraph.isWalk_cons_cons_iff.mp hp
      have h2 := (LabeledDigraph.isWalk_cons_cons_iff.mp h1.2).1
      rcases h1.1 with ⟨rfl, rfl | rfl⟩ <;> exact absurd h2.1 (by decide)

end PaperLib
