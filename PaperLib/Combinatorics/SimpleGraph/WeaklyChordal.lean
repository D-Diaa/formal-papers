/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split

/-!
# Weakly Chordal (Weakly Triangulated) Graphs

This module develops the structural theory of *weakly chordal* (or *weakly triangulated*) simple
graphs, introduced by Hayward (1985), on canonical `SimpleGraph` carriers over arbitrary vertex
types `V : Type*` under standard Lean axioms. A simple graph `G` is weakly chordal if neither `G`
nor its complement `Gᶜ` contains an induced cycle `cycleGraph k` of length `k ≥ 5` (equivalently,
`G` has neither holes nor antiholes of length at least `5`).

## Main definitions

* `SimpleGraph.IsWeaklyChordal`: predicate asserting that neither `G` nor `Gᶜ` contains an induced
  `k`-cycle for any `k ≥ 5`.
* `SimpleGraph.instDecidableIsWeaklyChordal`: constructive decidability of `IsWeaklyChordal` on
  finite vertex types with decidable equality and decidable adjacency.

## Main results

* **Finite-bound characterization & small graphs**:
  `SimpleGraph.isWeaklyChordal_iff`, `SimpleGraph.isWeaklyChordal_iff_isEmpty_embedding`,
  `SimpleGraph.isWeaklyChordal_iff_forall_Icc_card`,
  `SimpleGraph.isWeaklyChordal_of_card_le_four`, `SimpleGraph.isWeaklyChordal_of_ncard_le_four`,
  `SimpleGraph.isWeaklyChordal_of_subsingleton`.
* **Self-complementarity, hereditary closure, sums & joins**:
  `SimpleGraph.isWeaklyChordal_compl`, `SimpleGraph.Embedding.isWeaklyChordal`,
  `SimpleGraph.IsWeaklyChordal.induce`, `SimpleGraph.Iso.isWeaklyChordal_iff`,
  `SimpleGraph.IsModularPartition.isWeaklyChordal_modularQuotient`,
  `SimpleGraph.not_hasInducedCycle_top_of_four_le`, `SimpleGraph.isWeaklyChordal_bot`,
  `SimpleGraph.isWeaklyChordal_top`, `SimpleGraph.hasInducedCycle_sum_iff`,
  `SimpleGraph.hasInducedCycle_join_iff`, `SimpleGraph.isWeaklyChordal_sum_iff`,
  `SimpleGraph.isWeaklyChordal_join_iff`.
* **Classical subclasses, cycle classification & strict separations**:
  `SimpleGraph.IsChordal.isWeaklyChordal`, `SimpleGraph.IsChordal.isWeaklyChordal_of_compl`,
  `SimpleGraph.IsAcyclic.isWeaklyChordal`, `SimpleGraph.IsSplit.isWeaklyChordal`,
  `SimpleGraph.IsCograph.isWeaklyChordal`, `SimpleGraph.isWeaklyChordal_cycleGraph_iff`,
  `SimpleGraph.isWeaklyChordal_compl_cycleGraph_iff`,
  `SimpleGraph.exists_isWeaklyChordal_not_isChordal`,
  `SimpleGraph.exists_isWeaklyChordal_not_chordal_cochordal_cograph`.

## References

* R. B. Hayward, *Weakly triangulated graphs*, J. Combin. Theory Ser. B **39** (1985), no. 3,
  200–208. `doi:10.1016/0095-8956(85)90050-4`
* J. Spinrad and R. Sritharan, *Algorithms for weakly triangulated graphs*, Discrete Appl. Math.
  **59** (1995), no. 2, 181–191. `doi:10.1016/0166-218x(93)e0161-q`
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  2007. `doi:10.1007/978-1-84628-970-5`
* R. Balakrishnan and K. Ranganathan, *A Textbook of Graph Theory*, Springer, 2000.
  `doi:10.1007/978-1-4419-8505-7`

## Tags

weakly chordal graph, weakly triangulated graph, induced cycle, chordal graph, cograph, split graph
-/

public section

namespace SimpleGraph

/-! ### 1. Definition, Finite-Bound Characterization, and Decidability -/

section Definitions

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is **weakly chordal** (or **weakly triangulated**) if for every `k ≥ 5`,
neither `G` nor its complement `Gᶜ` contains an induced `k`-cycle. -/
@[expose] def IsWeaklyChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃k : ℕ⦄, 5 ≤ k → ¬ G.HasInducedCycle k ∧ ¬ Gᶜ.HasInducedCycle k

/-- Definitional expansion of `SimpleGraph.IsWeaklyChordal`. -/
lemma isWeaklyChordal_def (G : SimpleGraph V) :
    G.IsWeaklyChordal = ∀ ⦃k : ℕ⦄, 5 ≤ k → ¬ G.HasInducedCycle k ∧ ¬ Gᶜ.HasInducedCycle k :=
  propext Iff.rfl

-- `@[simp]` omitted on `isWeaklyChordal_iff` so `@[simp]` lemmas on `⊥`, `⊤`, `ᶜ`, `⊕g`, and
-- `join` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsWeaklyChordal`. -/
@[grind =]
theorem isWeaklyChordal_iff :
    G.IsWeaklyChordal ↔ ∀ ⦃k : ℕ⦄, 5 ≤ k → ¬ G.HasInducedCycle k ∧ ¬ Gᶜ.HasInducedCycle k :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsWeaklyChordal` via emptiness of graph embeddings from
`cycleGraph k` into `G` and `Gᶜ` for all `k ≥ 5`. -/
theorem isWeaklyChordal_iff_isEmpty_embedding :
    G.IsWeaklyChordal ↔
      ∀ ⦃k : ℕ⦄, 5 ≤ k → IsEmpty (cycleGraph k ↪g G) ∧ IsEmpty (cycleGraph k ↪g Gᶜ) := by
  simp only [isWeaklyChordal_iff, hasInducedCycle_iff, not_nonempty_iff]

/-- A weakly chordal graph contains no induced `k`-cycle for `k ≥ 5`. -/
theorem IsWeaklyChordal.not_hasInducedCycle (hG : G.IsWeaklyChordal) {k : ℕ} (hk : 5 ≤ k) :
    ¬ G.HasInducedCycle k := (hG hk).1

/-- The complement of a weakly chordal graph contains no induced `k`-cycle for `k ≥ 5`. -/
theorem IsWeaklyChordal.not_hasInducedCycle_compl (hG : G.IsWeaklyChordal) {k : ℕ} (hk : 5 ≤ k) :
    ¬ Gᶜ.HasInducedCycle k := (hG hk).2

/-- No `cycleGraph k` with `k ≥ 5` embeds as an induced subgraph into a weakly chordal graph. -/
theorem IsWeaklyChordal.isEmpty_cycleGraph_embedding (hG : G.IsWeaklyChordal) {k : ℕ}
    (hk : 5 ≤ k) : IsEmpty (cycleGraph k ↪g G) :=
  (isWeaklyChordal_iff_isEmpty_embedding.mp hG hk).1

/-- No `cycleGraph k` with `k ≥ 5` embeds as an induced subgraph into the complement of a weakly
chordal graph. -/
theorem IsWeaklyChordal.isEmpty_cycleGraph_embedding_compl (hG : G.IsWeaklyChordal) {k : ℕ}
    (hk : 5 ≤ k) : IsEmpty (cycleGraph k ↪g Gᶜ) :=
  (isWeaklyChordal_iff_isEmpty_embedding.mp hG hk).2

/-- On a finite vertex type `V`, `G` is weakly chordal if and only if neither `G` nor `Gᶜ` has an
induced `k`-cycle for any `k` in the bounded interval `Finset.Icc 5 (Fintype.card V)`. -/
theorem isWeaklyChordal_iff_forall_Icc_card [Fintype V] :
    G.IsWeaklyChordal ↔
      ∀ k ∈ Finset.Icc 5 (Fintype.card V), ¬ G.HasInducedCycle k ∧ ¬ Gᶜ.HasInducedCycle k := by
  rw [isWeaklyChordal_iff]
  refine ⟨fun h k hk ↦ h (Finset.mem_Icc.mp hk).1, fun h k hk ↦ ?_⟩
  by_cases hle : k ≤ Fintype.card V
  · exact h k (Finset.mem_Icc.mpr ⟨hk, hle⟩)
  · exact ⟨fun hc ↦ hle hc.card_le, fun hc ↦ hle hc.card_le⟩

private lemma cycleGraph_adj_iff_val {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k)) := by
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [cycleGraph_adj']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hij | hji
    · rcases le_or_gt j i with hle | hlt
      · rw [Fin.sub_val_of_le hle] at hij; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at hij; omega
    · rcases le_or_gt i j with hle | hlt
      · rw [Fin.sub_val_of_le hle] at hji; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at hji; omega
  · rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · right; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega

private lemma hasInducedCycle_iff_exists_fn (H : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    H.HasInducedCycle k ↔
      ∃ f : Fin k → V, (∀ i j : Fin k, f i = f j → i = j) ∧
        ∀ i j : Fin k, H.Adj (f i) (f j) ↔
          (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
            (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k)) :=
  ⟨fun ⟨e⟩ ↦ ⟨e, fun _ _ h ↦ e.injective h,
    fun i j ↦ e.map_adj_iff.trans (cycleGraph_adj_iff_val hk i j)⟩,
    fun ⟨f, hinj, hadj⟩ ↦ ⟨⟨⟨f, fun _ _ h ↦ hinj _ _ h⟩,
      (hadj _ _).trans (cycleGraph_adj_iff_val hk _ _).symm⟩⟩⟩

/-- Constructive decidability of `SimpleGraph.IsWeaklyChordal` on finite vertex types with
decidable equality and decidable adjacency. -/
instance instDecidableIsWeaklyChordal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable G.IsWeaklyChordal :=
  let decCycle (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k) :
      Decidable (H.HasInducedCycle k) :=
    decidable_of_iff'
      (∃ f : Fin k → V, (∀ i j : Fin k, f i = f j → i = j) ∧
        ∀ i j : Fin k, H.Adj (f i) (f j) ↔
          (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
            (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k)))
      (by exact hasInducedCycle_iff_exists_fn H hk)
  let _ : DecidableRel Gᶜ.Adj := fun u v ↦
    decidable_of_iff' (u ≠ v ∧ ¬ G.Adj u v) (compl_adj G u v)
  let _ : Decidable (∀ k ∈ Finset.Icc 5 (Fintype.card V),
      ¬ G.HasInducedCycle k ∧ ¬ Gᶜ.HasInducedCycle k) :=
    @Finset.decidableDforallFinset _ (Finset.Icc 5 (Fintype.card V)) _ fun k hk ↦
      have hk3 : 3 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      let _ := decCycle G hk3
      let _ := decCycle Gᶜ hk3
      inferInstance
  decidable_of_iff' _ isWeaklyChordal_iff_forall_Icc_card

/-- Every simple graph on at most `4` vertices (`Fintype.card V ≤ 4`) is weakly chordal. -/
theorem isWeaklyChordal_of_card_le_four [Fintype V] (h : Fintype.card V ≤ 4) :
    G.IsWeaklyChordal := by
  rw [isWeaklyChordal_iff_forall_Icc_card]
  intro k hk
  have := Finset.mem_Icc.mp hk
  omega

/-- Every simple graph on a finite vertex type with `Nat.card V ≤ 4` is weakly chordal. -/
theorem isWeaklyChordal_of_ncard_le_four [Finite V] (h : Nat.card V ≤ 4) :
    G.IsWeaklyChordal := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h
  exact isWeaklyChordal_of_card_le_four h

/-- Every simple graph on a subsingleton vertex type is weakly chordal. -/
theorem isWeaklyChordal_of_subsingleton [Subsingleton V] : G.IsWeaklyChordal := by
  let _ : Fintype V := Fintype.ofFinite V
  exact isWeaklyChordal_of_card_le_four
    ((Fintype.card_le_one_iff_subsingleton.mpr ‹_›).trans (by omega))

end Definitions

/-! ### 2. Self-Complementarity, Hereditary Closure, Sums, and Joins -/

section Closure

variable {V W I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Complementation preserves weak chordality. -/
theorem IsWeaklyChordal.compl (hG : G.IsWeaklyChordal) : Gᶜ.IsWeaklyChordal := by
  rw [isWeaklyChordal_iff, compl_compl]
  exact fun _ hk ↦ (hG hk).symm

/-- A simple graph's complement `Gᶜ` is weakly chordal if and only if `G` is weakly chordal. -/
@[simp]
theorem isWeaklyChordal_compl : Gᶜ.IsWeaklyChordal ↔ G.IsWeaklyChordal :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsWeaklyChordal.compl⟩

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves weak chordality. -/
theorem Embedding.isWeaklyChordal (f : G ↪g H) (hH : H.IsWeaklyChordal) : G.IsWeaklyChordal :=
  isWeaklyChordal_iff.mpr fun _ hk ↦
    ⟨fun hc ↦ (hH.not_hasInducedCycle hk) (hc.of_embedding f),
      fun hc ↦ (hH.not_hasInducedCycle_compl hk) (hc.of_embedding (Embedding.complEquiv f))⟩

/-- Hereditary closure: every induced subgraph `G.induce S` of a weakly chordal graph is weakly
chordal. -/
theorem IsWeaklyChordal.induce (hG : G.IsWeaklyChordal) (S : Set V) :
    (G.induce S).IsWeaklyChordal :=
  (Embedding.induce S).isWeaklyChordal hG

/-- Graph isomorphisms preserve and reflect weak chordality. -/
theorem Iso.isWeaklyChordal_iff (e : G ≃g H) : G.IsWeaklyChordal ↔ H.IsWeaklyChordal :=
  ⟨e.symm.toEmbedding.isWeaklyChordal, e.toEmbedding.isWeaklyChordal⟩

/-- Every modular quotient `G.modularQuotient P` of a weakly chordal graph `G` by a modular
partition `P` is weakly chordal. -/
theorem IsModularPartition.isWeaklyChordal_modularQuotient {P : I → Set V}
    (hP : G.IsModularPartition P) (hG : G.IsWeaklyChordal) :
    (G.modularQuotient P).IsWeaklyChordal := by
  obtain ⟨emb⟩ := hP.nonempty_quotient_embedding
  exact emb.isWeaklyChordal hG

/-- For every `k ≥ 4`, the complete graph `⊤` contains no induced `k`-cycle. -/
theorem not_hasInducedCycle_top_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬ (⊤ : SimpleGraph V).HasInducedCycle k := by
  rintro ⟨f⟩
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨2, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hadj : (cycleGraph k).Adj u v :=
    f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne huv))
  have hval := (cycleGraph_adj_iff_val (by omega) u v).mp hadj
  simp only [u, v] at hval
  omega

/-- The empty graph `⊥` on any vertex type is weakly chordal. -/
@[simp]
theorem isWeaklyChordal_bot : (⊥ : SimpleGraph V).IsWeaklyChordal :=
  isWeaklyChordal_iff.mpr fun _ hk ↦
    ⟨not_hasInducedCycle_bot_of_two_le (by omega),
      compl_bot (α := SimpleGraph V) ▸ not_hasInducedCycle_top_of_four_le (by omega)⟩

/-- The complete graph `⊤` on any vertex type is weakly chordal. -/
@[simp]
theorem isWeaklyChordal_top : (⊤ : SimpleGraph V).IsWeaklyChordal := by
  rw [← isWeaklyChordal_compl, compl_top]
  exact isWeaklyChordal_bot

private lemma hasInducedCycle_of_embedding_range {K : SimpleGraph W} {k : ℕ}
    (ι : G ↪g K) (e : cycleGraph k ↪g K) (hrange : ∀ i : Fin k, ∃ v : V, e i = ι v) :
    G.HasInducedCycle k := by
  choose g hg using hrange
  refine ⟨{
    toFun := g
    inj' := fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])
    map_rel_iff' := fun {i j} ↦ by
      change G.Adj (g i) (g j) ↔ (cycleGraph k).Adj i j
      rw [← ι.map_adj_iff, ← hg i, ← hg j, e.map_adj_iff]
  }⟩

private lemma exists_inl_of_reachable_sum {u : V} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inl u) z) : ∃ v : V, z = .inl v := by
  rcases z with v | w
  · exact ⟨v, rfl⟩
  · exact (not_reachable_sum_inl_inr u w hr).elim

private lemma exists_inr_of_reachable_sum {w : W} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inr w) z) : ∃ w' : W, z = .inr w' := by
  rcases z with v | w'
  · exact (not_reachable_sum_inl_inr v w hr.symm).elim
  · exact ⟨w', rfl⟩

/-- For `k ≥ 1`, a disjoint sum `G ⊕g H` contains an induced `k`-cycle if and only if `G` or `H`
contains an induced `k`-cycle. -/
theorem hasInducedCycle_sum_iff {k : ℕ} (hk : 1 ≤ k) :
    (G ⊕g H).HasInducedCycle k ↔ G.HasInducedCycle k ∨ H.HasInducedCycle k := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h.elim (fun hG ↦ hG.of_embedding Embedding.sumInl)
    (fun hH ↦ hH.of_embedding Embedding.sumInr)⟩
  let i₀ : Fin k := ⟨0, hk⟩
  rcases h0 : e i₀ with u₀ | w₀
  · exact .inl (hasInducedCycle_of_embedding_range Embedding.sumInl e fun i ↦
      exists_inl_of_reachable_sum (h0 ▸ (preconnected_cycleGraph i₀ i).map e.toHom))
  · exact .inr (hasInducedCycle_of_embedding_range Embedding.sumInr e fun i ↦
      exists_inr_of_reachable_sum (h0 ▸ (preconnected_cycleGraph i₀ i).map e.toHom))

private lemma val_eq_of_cycleGraph_adj {k : ℕ} (hk : 3 ≤ k) {v u : Fin k}
    (h : (cycleGraph k).Adj v u) :
    u.val = (if v.val = 0 then k - 1 else v.val - 1) ∨
      u.val = (if v.val + 1 = k then 0 else v.val + 1) := by
  have hv := v.isLt
  have hu := u.isLt
  have hval := (cycleGraph_adj_iff_val hk v u).mp h
  split_ifs <;> omega

private lemma not_adj_three_cycleGraph {k : ℕ} (hk : 3 ≤ k) {v x y z : Fin k}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (cycleGraph k).Adj v x) (hy : (cycleGraph k).Adj v y)
    (hz : (cycleGraph k).Adj v z) : False := by
  rcases val_eq_of_cycleGraph_adj hk hx with hx' | hx' <;>
    rcases val_eq_of_cycleGraph_adj hk hy with hy' | hy' <;>
    rcases val_eq_of_cycleGraph_adj hk hz with hz' | hz' <;>
    first
    | exact hxy (Fin.ext (hx'.trans hy'.symm))
    | exact hxz (Fin.ext (hx'.trans hz'.symm))
    | exact hyz (Fin.ext (hy'.trans hz'.symm))

private lemma exists_three_of_three_le_card {α : Type*} {s : Finset α}
    (hs : 3 ≤ s.card) : ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have herase : 1 < (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp herase
  exact ⟨x, hx, y, Finset.mem_of_mem_erase hy, z, Finset.mem_of_mem_erase hz,
    (Finset.ne_of_mem_erase hy).symm, (Finset.ne_of_mem_erase hz).symm, hyz⟩

private lemma not_inl_and_inr_join_embedding {k : ℕ} (hk : 5 ≤ k) (e : cycleGraph k ↪g G.join H)
    {i₀ j₀ : Fin k} {u₀ : V} {w₀ : W} (hi₀ : e i₀ = .inl u₀) (hj₀ : e j₀ = .inr w₀) : False := by
  let L : Finset (Fin k) := Finset.univ.filter fun i ↦ (e i).isLeft
  let R : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬ (e i).isLeft
  have hsum : L.card + R.card = k := by
    simpa [L, R] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i : Fin k ↦ (e i).isLeft)
  rcases (by omega : 3 ≤ L.card ∨ 3 ≤ R.card) with hL | hR
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_three_of_three_le_card hL
    have adj_j0 : ∀ t ∈ L, (cycleGraph k).Adj j₀ t := fun t ht ↦ by
      have htL : (e t).isLeft := (Finset.mem_filter.mp ht).2
      rcases het : e t with a | b
      · exact e.map_adj_iff.mp (hj₀ ▸ het ▸ join_adj_inr_inl w₀ a)
      · rw [het] at htL; cases htL
    exact not_adj_three_cycleGraph (by omega) hxy hxz hyz (adj_j0 x hx) (adj_j0 y hy) (adj_j0 z hz)
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_three_of_three_le_card hR
    have adj_i0 : ∀ t ∈ R, (cycleGraph k).Adj i₀ t := fun t ht ↦ by
      have htR : ¬ (e t).isLeft := (Finset.mem_filter.mp ht).2
      rcases het : e t with a | b
      · rw [het] at htR; exact (htR rfl).elim
      · exact e.map_adj_iff.mp (hi₀ ▸ het ▸ join_adj_inl_inr u₀ b)
    exact not_adj_three_cycleGraph (by omega) hxy hxz hyz (adj_i0 x hx) (adj_i0 y hy) (adj_i0 z hz)

/-- For `k ≥ 5`, a complete join `G.join H` contains an induced `k`-cycle if and only if `G` or `H`
contains an induced `k`-cycle. -/
theorem hasInducedCycle_join_iff {k : ℕ} (hk : 5 ≤ k) :
    (G.join H).HasInducedCycle k ↔ G.HasInducedCycle k ∨ H.HasInducedCycle k := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h.elim (fun hG ↦ hG.of_embedding Embedding.joinInl)
    (fun hH ↦ hH.of_embedding Embedding.joinInr)⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  rcases h0 : e i₀ with u₀ | w₀
  · refine .inl (hasInducedCycle_of_embedding_range Embedding.joinInl e fun i ↦ ?_)
    rcases hi : e i with v | w
    · exact ⟨v, rfl⟩
    · exact (not_inl_and_inr_join_embedding hk e h0 hi).elim
  · refine .inr (hasInducedCycle_of_embedding_range Embedding.joinInr e fun i ↦ ?_)
    rcases hi : e i with v | w
    · exact (not_inl_and_inr_join_embedding hk e hi h0).elim
    · exact ⟨w, rfl⟩

/-- The disjoint sum `G ⊕g H` of two weakly chordal graphs is weakly chordal. -/
theorem IsWeaklyChordal.sum (hG : G.IsWeaklyChordal) (hH : H.IsWeaklyChordal) :
    (G ⊕g H).IsWeaklyChordal := by
  rw [isWeaklyChordal_iff]
  intro k hk
  refine ⟨?_, ?_⟩
  · rw [hasInducedCycle_sum_iff (by omega)]
    exact not_or.mpr ⟨hG.not_hasInducedCycle hk, hH.not_hasInducedCycle hk⟩
  · rw [compl_sum_eq_join_compl, hasInducedCycle_join_iff hk]
    exact not_or.mpr ⟨hG.not_hasInducedCycle_compl hk, hH.not_hasInducedCycle_compl hk⟩

/-- A disjoint sum `G ⊕g H` is weakly chordal if and only if both `G` and `H` are weakly
chordal. -/
@[simp]
theorem isWeaklyChordal_sum_iff :
    (G ⊕g H).IsWeaklyChordal ↔ G.IsWeaklyChordal ∧ H.IsWeaklyChordal :=
  ⟨fun h ↦ ⟨Embedding.sumInl.isWeaklyChordal h, Embedding.sumInr.isWeaklyChordal h⟩,
    fun ⟨hG, hH⟩ ↦ hG.sum hH⟩

/-- The complete join `G.join H` of two weakly chordal graphs is weakly chordal. -/
theorem IsWeaklyChordal.join (hG : G.IsWeaklyChordal) (hH : H.IsWeaklyChordal) :
    (G.join H).IsWeaklyChordal := by
  rw [← isWeaklyChordal_compl, compl_join_eq_sum_compl]
  exact hG.compl.sum hH.compl

/-- A complete join `G.join H` is weakly chordal if and only if both `G` and `H` are weakly
chordal. -/
@[simp]
theorem isWeaklyChordal_join_iff :
    (G.join H).IsWeaklyChordal ↔ G.IsWeaklyChordal ∧ H.IsWeaklyChordal := by
  rw [← isWeaklyChordal_compl, compl_join_eq_sum_compl, isWeaklyChordal_sum_iff,
    isWeaklyChordal_compl, isWeaklyChordal_compl]

end Closure

/-! ### 3. Classical Subclasses, Cycle Classification, and Strict Separations -/

section SubclassesAndCycles

variable {V : Type*} {G : SimpleGraph V}

private lemma cycleGraph_adj_of_lt {k m : ℕ} (hk : 3 ≤ k) (hm : m + 1 ≤ k) {a b : Fin k}
    (ha : a.val < m) (hb : b.val < m) :
    (cycleGraph k).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  rw [cycleGraph_adj_iff_val hk a b]
  omega

/-- For every `k ≥ 4`, the cycle graph `cycleGraph k` is not chordal. -/
theorem not_isChordal_cycleGraph_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬ (cycleGraph k).IsChordal :=
  fun h ↦ (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp h k hk).false Embedding.refl

private def cycleGraphFourEmbeddingComplCycleGraph {k : ℕ} (hk : 6 ≤ k) :
    cycleGraph 4 ↪g (cycleGraph k)ᶜ :=
  let gVal : Fin 4 → ℕ := fun i ↦
    if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else 4
  let g : Fin 4 → Fin k := fun i ↦ ⟨gVal i, by fin_cases i <;> simp [gVal] <;> omega⟩
  have hg_lt : ∀ i : Fin 4, (g i).val < 5 := fun i ↦ by fin_cases i <;> simp [g, gVal]
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [g, gVal] at hv ⊢
  { toFun := g
    inj' := hg_inj
    map_rel_iff' := fun {i j} ↦ by
      change (cycleGraph k)ᶜ.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
      rw [compl_adj, hg_inj.ne_iff,
        cycleGraph_adj_of_lt (by omega) (m := 5) (by omega) (hg_lt i) (hg_lt j)]
      fin_cases i <;> fin_cases j <;> simp only [g, gVal] <;> decide }

/-- For every `k ≥ 5`, the anticycle `(cycleGraph k)ᶜ` is not chordal. -/
theorem not_isChordal_compl_cycleGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ (cycleGraph k)ᶜ.IsChordal := by
  obtain rfl | hk6 : k = 5 ∨ 6 ≤ k := by omega
  · exact not_isChordal_compl_cycleGraph_five
  · exact fun h ↦ not_isChordal_cycleGraph_four
      ((cycleGraphFourEmbeddingComplCycleGraph hk6).isChordal h)

/-- Every chordal graph is weakly chordal (Hayward, 1985). -/
theorem IsChordal.isWeaklyChordal (hG : G.IsChordal) : G.IsWeaklyChordal := by
  rw [isWeaklyChordal_iff_isEmpty_embedding]
  intro k hk
  refine ⟨isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG k (by omega), ⟨fun f ↦ ?_⟩⟩
  have e : (cycleGraph k)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
  exact not_isChordal_compl_cycleGraph_of_five_le hk (e.isChordal hG)

/-- Every co-chordal graph (`Gᶜ.IsChordal`) is weakly chordal. -/
theorem IsChordal.isWeaklyChordal_of_compl (hGc : Gᶜ.IsChordal) : G.IsWeaklyChordal :=
  isWeaklyChordal_compl.mp hGc.isWeaklyChordal

/-- Every acyclic simple graph (forest) is weakly chordal. -/
theorem IsAcyclic.isWeaklyChordal (hG : G.IsAcyclic) : G.IsWeaklyChordal :=
  hG.isChordal.isWeaklyChordal

/-- Every split graph is weakly chordal. -/
theorem IsSplit.isWeaklyChordal (hG : G.IsSplit) : G.IsWeaklyChordal :=
  hG.isChordal.isWeaklyChordal

private def pathGraphFourEmbeddingCycleGraph {k : ℕ} (hk : 5 ≤ k) :
    pathGraph 4 ↪g cycleGraph k :=
  let g : Fin 4 → Fin k := fun i ↦ ⟨i.val, by omega⟩
  have hg_inj : Function.Injective g := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
  { toFun := g
    inj' := hg_inj
    map_rel_iff' := fun {i j} ↦ by
      change (cycleGraph k).Adj (g i) (g j) ↔ (pathGraph 4).Adj i j
      rw [cycleGraph_adj_of_lt (by omega) (m := 4) (by omega) (show (g i).val < 4 from i.isLt)
        (show (g j).val < 4 from j.isLt), pathGraph_adj] }

/-- For every `k ≥ 5`, the cycle graph `cycleGraph k` is not a cograph (`P₄`-free). -/
theorem not_isCograph_cycleGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ (cycleGraph k).IsCograph :=
  fun h ↦ h.false (pathGraphFourEmbeddingCycleGraph hk)

/-- Every cograph (`P₄`-free graph) is weakly chordal. -/
theorem IsCograph.isWeaklyChordal (hG : G.IsCograph) : G.IsWeaklyChordal := by
  rw [isWeaklyChordal_iff_isEmpty_embedding]
  intro k hk
  exact ⟨⟨fun f ↦ not_isCograph_cycleGraph_of_five_le hk (f.isCograph hG)⟩,
    ⟨fun f ↦ not_isCograph_cycleGraph_of_five_le hk (f.isCograph hG.compl)⟩⟩

/-- For every `k ≥ 5`, `cycleGraph k` is not weakly chordal. -/
theorem not_isWeaklyChordal_cycleGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ (cycleGraph k).IsWeaklyChordal :=
  fun h ↦ h.not_hasInducedCycle hk (.self k)

/-- For every `k ≥ 5`, the anticycle `(cycleGraph k)ᶜ` is not weakly chordal. -/
theorem not_isWeaklyChordal_compl_cycleGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ (cycleGraph k)ᶜ.IsWeaklyChordal := by
  rw [isWeaklyChordal_compl]
  exact not_isWeaklyChordal_cycleGraph_of_five_le hk

/-- Complete classification of weakly chordal cycle graphs: `cycleGraph n` is weakly chordal if
and only if `n ≤ 4`. -/
theorem isWeaklyChordal_cycleGraph_iff {n : ℕ} :
    (cycleGraph n).IsWeaklyChordal ↔ n ≤ 4 :=
  ⟨fun h ↦ by_contra fun hn ↦ not_isWeaklyChordal_cycleGraph_of_five_le (by omega) h,
    fun hn ↦ isWeaklyChordal_of_card_le_four (by simpa only [Fintype.card_fin] using hn)⟩

/-- Complete classification of weakly chordal anticycles: `(cycleGraph n)ᶜ` is weakly chordal if
and only if `n ≤ 4`. -/
theorem isWeaklyChordal_compl_cycleGraph_iff {n : ℕ} :
    (cycleGraph n)ᶜ.IsWeaklyChordal ↔ n ≤ 4 :=
  isWeaklyChordal_compl.trans isWeaklyChordal_cycleGraph_iff

/-- The `4`-cycle `cycleGraph 4` is weakly chordal. -/
theorem isWeaklyChordal_cycleGraph_four : (cycleGraph 4).IsWeaklyChordal :=
  isWeaklyChordal_cycleGraph_iff.mpr le_rfl

/-- Strict separation witness: `cycleGraph 4` is weakly chordal yet not chordal. -/
theorem exists_isWeaklyChordal_not_isChordal :
    ∃ G : SimpleGraph (Fin 4), G.IsWeaklyChordal ∧ ¬ G.IsChordal :=
  ⟨cycleGraph 4, isWeaklyChordal_cycleGraph_four, not_isChordal_cycleGraph_four⟩

/-- Joint strict separation witness: `(pathGraph 4 ⊕g cycleGraph 4) ⊕g twoK2Graph` is weakly
chordal while being neither chordal, nor co-chordal, nor a cograph. -/
theorem exists_isWeaklyChordal_not_chordal_cochordal_cograph :
    ∃ G : SimpleGraph ((Fin 4 ⊕ Fin 4) ⊕ (Fin 2 ⊕ Fin 2)),
      G.IsWeaklyChordal ∧ ¬ G.IsChordal ∧ ¬ Gᶜ.IsChordal ∧ ¬ G.IsCograph := by
  refine ⟨(pathGraph 4 ⊕g cycleGraph 4) ⊕g twoK2Graph, ?_, ?_, ?_, ?_⟩
  · exact (isSplit_pathGraph_four.isWeaklyChordal.sum isWeaklyChordal_cycleGraph_four).sum
      isChordal_twoK2Graph.isWeaklyChordal
  · exact fun h ↦ not_isChordal_cycleGraph_four
      ((Embedding.sumInl.comp Embedding.sumInr).isChordal h)
  · exact fun h ↦ not_isChordal_compl_twoK2Graph
      ((Embedding.complEquiv Embedding.sumInr).isChordal h)
  · exact fun h ↦ not_isCograph_pathGraph_four
      ((Embedding.sumInl.comp Embedding.sumInl).isCograph h)

end SubclassesAndCycles

end SimpleGraph
