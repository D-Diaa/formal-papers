/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Triangle Count and Degree-Count Distribution

Reusable finite-graph counting invariants on `SimpleGraph` under standard Lean axioms:

- **Triangle counts (`SimpleGraph.triangleCount`)**: additivity under disjoint graph union
  `G ⊕g H`, vanishing on graphs with fewer than `3` vertices, and exact evaluations on
  `⊤ : SimpleGraph (Fin 2)` and `cycleGraph n`.
- **Degree-count distribution (`SimpleGraph.degreeCount`)**: range-bounded fiberwise summation
  (`sum_fun_mul_degreeCount`) yielding vertex-count, handshaking, and binomial-degree moments
  (`sum_range_degreeCount`, `sum_range_mul_degreeCount`, `sum_choose_two_mul_degreeCount`),
  additivity under `G ⊕g H`, evaluations on `cycleGraph n`, and local degree criteria.

## Main results

- `PaperLib.SimpleGraph.triangleCount_sum`,
  `PaperLib.SimpleGraph.triangleCount_eq_zero_of_card_lt_three`,
  `PaperLib.SimpleGraph.triangleCount_top_fin_two`,
  `PaperLib.SimpleGraph.triangleCount_cycleGraph_three`,
  `PaperLib.SimpleGraph.triangleCount_cycleGraph_of_four_le`.
- `PaperLib.SimpleGraph.sum_fun_mul_degreeCount`,
  `PaperLib.SimpleGraph.sum_range_degreeCount`,
  `PaperLib.SimpleGraph.sum_range_mul_degreeCount`,
  `PaperLib.SimpleGraph.sum_choose_two_mul_degreeCount`,
  `PaperLib.SimpleGraph.degreeCount_sum`,
  `PaperLib.SimpleGraph.degree_cycleGraph_of_three_le`,
  `PaperLib.SimpleGraph.degreeCount_cycleGraph_two`,
  `PaperLib.SimpleGraph.degreeCount_cycleGraph_of_ne_two`,
  `PaperLib.SimpleGraph.degree_eq_one_of_forall_adj`,
  `PaperLib.SimpleGraph.degree_eq_two_of_forall_adj`,
  `PaperLib.SimpleGraph.degree_eq_three_of_forall_adj`,
  `PaperLib.SimpleGraph.degreeCount_zero_of_connected`,
  `PaperLib.SimpleGraph.degreeCount_eq_one_of_unique`,
  `PaperLib.SimpleGraph.degreeCount_eq_two_of_pair`,
  `PaperLib.SimpleGraph.degreeCount_two_of_le_three`.

## References

- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, New York,
  1998, doi:10.1007/978-1-4612-0619-4.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  London, 2007, doi:10.1007/978-1-84628-970-5.
- A. W. Goodman, *On sets of acquaintances and strangers at any party*, Amer. Math. Monthly 66
  (1959), 778–783, doi:10.1080/00029890.1959.11989408.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

section TriangleCount

variable {V W : Type*}

private lemma triangleCount_eq_card_isNClique {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    K.triangleCount = Fintype.card {s : Finset U // K.IsNClique 3 s} := by
  rw [triangleCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨s, hs⟩ ↦ ⟨s, mem_cliqueFinset_iff.mp hs⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨s, mem_cliqueFinset_iff.mpr hs⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma isNClique_three_of_sum_inl (G : SimpleGraph V) (H : SimpleGraph W)
    {s : Finset (V ⊕ W)} (hs : (G ⊕g H).IsNClique 3 s) (h : ∃ v : V, Sum.inl v ∈ s) :
    G.IsNClique 3 (s.preimage Sum.inl Sum.inl_injective.injOn) := by
  classical
  refine ⟨fun a ha b hb hab ↦ (sum_adj_inl (G := G) (H := H)).mp
    (hs.isClique (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
      fun h' ↦ hab (Sum.inl_injective h')), ?_⟩
  obtain ⟨v₀, hv₀⟩ := h
  have hsub : s.filter (· ∈ Set.range Sum.inl) = s := Finset.filter_true_of_mem fun
    | Sum.inl u, _ => ⟨u, rfl⟩
    | Sum.inr w, hx => absurd (hs.isClique hv₀ hx (by simp)) (not_adj_sum_inl_inr v₀ w)
  rw [Finset.card_preimage, hsub, hs.card_eq]

private lemma isNClique_three_of_sum_inr (G : SimpleGraph V) (H : SimpleGraph W)
    {s : Finset (V ⊕ W)} (hs : (G ⊕g H).IsNClique 3 s) (h : ¬ ∃ v : V, Sum.inl v ∈ s) :
    H.IsNClique 3 (s.preimage Sum.inr Sum.inr_injective.injOn) := by
  classical
  refine ⟨fun a ha b hb hab ↦ (sum_adj_inr (G := G) (H := H)).mp
    (hs.isClique (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
      fun h' ↦ hab (Sum.inr_injective h')), ?_⟩
  have hsub : s.filter (· ∈ Set.range Sum.inr) = s := Finset.filter_true_of_mem fun
    | Sum.inl v, hx => absurd ⟨v, hx⟩ h
    | Sum.inr w, _ => ⟨w, rfl⟩
  rw [Finset.card_preimage, hsub, hs.card_eq]

private noncomputable def triangleSumEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    {s : Finset (V ⊕ W) // (G ⊕g H).IsNClique 3 s} ≃
      {s₁ : Finset V // G.IsNClique 3 s₁} ⊕ {s₂ : Finset W // H.IsNClique 3 s₂} := by
  classical
  exact
    { toFun := fun ⟨s, hs⟩ ↦
        if h : ∃ v : V, Sum.inl v ∈ s then
          Sum.inl ⟨s.preimage Sum.inl Sum.inl_injective.injOn,
            isNClique_three_of_sum_inl G H hs h⟩
        else
          Sum.inr ⟨s.preimage Sum.inr Sum.inr_injective.injOn,
            isNClique_three_of_sum_inr G H hs h⟩
      invFun := fun
        | Sum.inl ⟨s₁, hs₁⟩ =>
          ⟨s₁.map ⟨Sum.inl, Sum.inl_injective⟩, ⟨fun x hx y hy hxy ↦ by
            rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact (sum_adj_inl (G := G) (H := H)).mpr
              (hs₁.isClique ha hb fun h' ↦ hxy (congrArg Sum.inl h')), by
            simpa using hs₁.card_eq⟩⟩
        | Sum.inr ⟨s₂, hs₂⟩ =>
          ⟨s₂.map ⟨Sum.inr, Sum.inr_injective⟩, ⟨fun x hx y hy hxy ↦ by
            rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact (sum_adj_inr (G := G) (H := H)).mpr
              (hs₂.isClique ha hb fun h' ↦ hxy (congrArg Sum.inr h')), by
            simpa using hs₂.card_eq⟩⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| by
        dsimp only
        split_ifs with h
        · obtain ⟨v₀, hv₀⟩ := h
          ext x
          rcases x with v | w
          · simp
          · simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk,
              reduceCtorEq, and_false, exists_false, false_iff]
            exact fun hw ↦ not_adj_sum_inl_inr v₀ w (hs.isClique hv₀ hw (by simp))
        · ext x
          rcases x with v | w
          · simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk,
              reduceCtorEq, and_false, exists_false, false_iff]
            exact fun hv ↦ h ⟨v, hv⟩
          · simp
      right_inv := fun p ↦ by
        rcases p with ⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩
        · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by have := hs₁.card_eq; omega : 0 < s₁.card)
          let eInl : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩
          have hex : ∃ v : V, Sum.inl v ∈ s₁.map eInl :=
            ⟨v₀, Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩⟩
          dsimp only
          split_ifs with h
          · congr 1; apply Subtype.ext; ext v; simp
          · exact absurd hex h
        · let eInr : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
          have hnex : ¬ ∃ v : V, Sum.inl v ∈ s₂.map eInr := by
            rintro ⟨v, hv⟩; rcases Finset.mem_map.mp hv with ⟨w, _, h⟩; cases h
          dsimp only
          split_ifs with h
          · exact absurd h hnex
          · congr 1; apply Subtype.ext; ext w; simp }

/-- Triangle count is additive under disjoint graph union `G ⊕g H`. -/
theorem triangleCount_sum [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).triangleCount = G.triangleCount + H.triangleCount := by
  rw [triangleCount_eq_card_isNClique (G ⊕g H), triangleCount_eq_card_isNClique G,
    triangleCount_eq_card_isNClique H, Fintype.card_congr (triangleSumEquiv G H), Fintype.card_sum]

/-- Any finite graph with fewer than `3` vertices has zero triangles. -/
lemma triangleCount_eq_zero_of_card_lt_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Fintype.card V < 3) : G.triangleCount = 0 := by
  rw [triangleCount_eq_zero_iff]
  intro s hs
  have := s.card_le_univ
  have := hs.card_eq
  omega

/-- The complete graph on `Fin 2` has zero triangles. -/
theorem triangleCount_top_fin_two : (⊤ : SimpleGraph (Fin 2)).triangleCount = 0 :=
  triangleCount_eq_zero_of_card_lt_three _ (by simp)

/-- The `3`-cycle `cycleGraph 3` has `1` triangle. -/
theorem triangleCount_cycleGraph_three : (cycleGraph 3).triangleCount = 1 := by
  rw [triangleCount_def]; decide

/-- Every cycle graph `cycleGraph n` on `4 ≤ n` vertices is triangle-free (`triangleCount = 0`). -/
theorem triangleCount_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).triangleCount = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [triangleCount_eq_zero_iff]
  intro s hs
  classical
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  have hadj {x y : Fin n} (h : (cycleGraph n).Adj x y) :
      y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0) ∨
      x.val = y.val + 1 ∨ (y.val = n - 1 ∧ x.val = 0) := by
    have h1n : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have step {p q : Fin n} (hpq : q = p + 1) :
        q.val = p.val + 1 ∨ (p.val = n - 1 ∧ q.val = 0) := by
      have hv : q.val = (p.val + 1) % n := by rw [hpq, Fin.val_add, h1n]
      have hp := p.isLt
      by_cases hlast : p.val + 1 = n
      · exact .inr ⟨by omega, by rwa [hlast, Nat.mod_self] at hv⟩
      · exact .inl (by rwa [Nat.mod_eq_of_lt (by omega)] at hv)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h' | h'
    · exact (step h').elim .inl (.inr ∘ .inl)
    · exact (step h').elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr)
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rcases hadj hab with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;>
    rcases hadj hac with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;>
    rcases hadj hbc with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega

end TriangleCount

section DegreeCount

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Fiberwise summation over vertex degrees converts any degree-weighted sum
`∑ v, φ (G.degree v)` into a range-bounded sum `∑ i ∈ Finset.range |V|, φ i * G.degreeCount i`. -/
theorem sum_fun_mul_degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℕ → ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), φ i * G.degreeCount i = ∑ v : V, φ (G.degree v) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := Finset.range (Fintype.card V))
    (g := fun v : V ↦ G.degree v) (f := fun v : V ↦ φ (G.degree v))
    (fun v _ ↦ Finset.mem_range.mpr (G.degree_lt_card_verts v))
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degreeCount_def, Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The degree counts sum to `|V(G)|`. -/
theorem sum_range_degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.range (Fintype.card V), G.degreeCount i = Fintype.card V := by
  simpa using sum_fun_mul_degreeCount G (fun _ ↦ 1)

/-- The weighted degree-count sum `∑ i * g_i(G)` equals `2 * |E(G)|`. -/
theorem sum_range_mul_degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.range (Fintype.card V), i * G.degreeCount i = 2 * G.edgeFinset.card := by
  rw [sum_fun_mul_degreeCount, G.sum_degrees_eq_twice_card_edges]

/-- The binomial degree-count sum `∑ (i.choose 2) * g_i(G)` equals `∑ v, (G.degree v).choose 2`. -/
theorem sum_choose_two_mul_degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.range (Fintype.card V), i.choose 2 * G.degreeCount i =
      ∑ v : V, (G.degree v).choose 2 :=
  sum_fun_mul_degreeCount G (fun i ↦ i.choose 2)

private lemma degree_sum_inl (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij' (fun (x : V ⊕ W) _ ↦ match x with | .inl u => u | .inr _ => v)
    (fun u _ ↦ Sum.inl u) ?_ ?_ ?_ ?_
  · rintro (u | w) hu
    · exact (mem_neighborFinset ..).mpr
        ((sum_adj_inl (G := G) (H := H)).mp ((mem_neighborFinset ..).mp hu))
    · exact absurd ((mem_neighborFinset ..).mp hu) (not_adj_sum_inl_inr (G := G) (H := H) v w)
  · intro u hu
    exact (mem_neighborFinset ..).mpr
      ((sum_adj_inl (G := G) (H := H)).mpr ((mem_neighborFinset ..).mp hu))
  · rintro (u | w) hu
    · rfl
    · exact absurd ((mem_neighborFinset ..).mp hu) (not_adj_sum_inl_inr (G := G) (H := H) v w)
  · intro _ _; rfl

private lemma degree_sum_inr (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij' (fun (x : V ⊕ W) _ ↦ match x with | .inr u => u | .inl _ => w)
    (fun u _ ↦ Sum.inr u) ?_ ?_ ?_ ?_
  · rintro (v | u) hu
    · exact absurd ((mem_neighborFinset ..).mp hu).symm
        (not_adj_sum_inl_inr (G := G) (H := H) v w)
    · exact (mem_neighborFinset ..).mpr
        ((sum_adj_inr (G := G) (H := H)).mp ((mem_neighborFinset ..).mp hu))
  · intro u hu
    exact (mem_neighborFinset ..).mpr
      ((sum_adj_inr (G := G) (H := H)).mpr ((mem_neighborFinset ..).mp hu))
  · rintro (v | u) hu
    · exact absurd ((mem_neighborFinset ..).mp hu).symm
        (not_adj_sum_inl_inr (G := G) (H := H) v w)
    · rfl
  · intro _ _; rfl

/-- Degree counts are additive under disjoint graph union `G ⊕g H`. -/
@[simp]
theorem degreeCount_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (i : ℕ) :
    (G ⊕g H).degreeCount i = G.degreeCount i + H.degreeCount i := by
  rw [degreeCount_def, degreeCount_def, degreeCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [degree_sum_inl]
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [degree_sum_inr]

/-- Every vertex of `cycleGraph n` (`3 ≤ n`) has degree `2`. -/
lemma degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- In `cycleGraph n` (`3 ≤ n`), the number of vertices of degree `2` is `n`. -/
@[simp]
theorem degreeCount_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).degreeCount 2 = n := by
  rw [degreeCount_def]
  have hfilt : (Finset.univ.filter fun v : Fin n ↦ (cycleGraph n).degree v = 2) = Finset.univ :=
    Finset.filter_true_of_mem fun v _ ↦ degree_cycleGraph_of_three_le hn v
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- In `cycleGraph n` (`3 ≤ n`), there are no vertices of degree `i ≠ 2`. -/
theorem degreeCount_cycleGraph_of_ne_two {n i : ℕ} (hn : 3 ≤ n) (hi : i ≠ 2) :
    (cycleGraph n).degreeCount i = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  rw [degree_cycleGraph_of_three_le hn v]
  exact hi.symm

/-- If `a` is the unique neighbor of `v`, then `G.degree v = 1`. -/
lemma degree_eq_one_of_forall_adj (G : SimpleGraph V) [DecidableRel G.Adj] {v a : V}
    (ha : G.Adj v a) (honly : ∀ w, G.Adj v w → w = a) : G.degree v = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : G.neighborFinset v = {a} := by
    ext w; rw [mem_neighborFinset, Finset.mem_singleton]; exact ⟨honly w, fun h ↦ h ▸ ha⟩
  rw [hset, Finset.card_singleton]

/-- If `a ≠ b` are the only neighbors of `v`, then `G.degree v = 2`. -/
lemma degree_eq_two_of_forall_adj (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b)
    (honly : ∀ w, G.Adj v w → w = a ∨ w = b) : G.degree v = 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : G.neighborFinset v = {a, b} := by
    ext w; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly w, fun h ↦ h.elim (· ▸ ha) (· ▸ hb)⟩
  rw [hset, Finset.card_pair hab]

/-- If pairwise distinct `a, b, c` are the only neighbors of `v`, then `G.degree v = 3`. -/
lemma degree_eq_three_of_forall_adj (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (honly : ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c) : G.degree v = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : G.neighborFinset v = {a, b, c} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly w, fun h ↦ h.elim (· ▸ ha) fun h' ↦ h'.elim (· ▸ hb) (· ▸ hc)⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

/-- A connected graph on at least `2` vertices has `0` isolated vertices (`degreeCount 0 = 0`). -/
theorem degreeCount_zero_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) : G.degreeCount 0 = 0 :=
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  hConn.degreeCount_zero_eq_zero_of_nontrivial

/-- If `v₀` is the unique vertex of degree `i`, then `G.degreeCount i = 1`. -/
lemma degreeCount_eq_one_of_unique (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (v₀ : V)
    (h0 : G.degree v₀ = i) (huniq : ∀ v, G.degree v = i → v = v₀) : G.degreeCount i = 1 := by
  rw [degreeCount_def, Finset.card_eq_one]
  refine ⟨v₀, Finset.ext fun v ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨huniq v, fun h ↦ h ▸ h0⟩

/-- If `v₁ ≠ v₂` are the only vertices of degree `i`, then `G.degreeCount i = 2`. -/
lemma degreeCount_eq_two_of_pair (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (v₁ v₂ : V)
    (hne : v₁ ≠ v₂) (h1 : G.degree v₁ = i) (h2 : G.degree v₂ = i)
    (huniq : ∀ v, G.degree v = i → v = v₁ ∨ v = v₂) : G.degreeCount i = 2 := by
  classical
  rw [degreeCount_def]
  have hset : (Finset.univ.filter fun v : V ↦ G.degree v = i) = {v₁, v₂} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨huniq v, fun h ↦ h.elim (· ▸ h1) (· ▸ h2)⟩
  rw [hset, Finset.card_pair hne]

/-- In a graph on `4 ≤ |V|` vertices with maximum degree at most `3` and no isolated vertices,
`g₁ + g₂ + g₃ = |V|`. -/
theorem degreeCount_two_of_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : 4 ≤ Fintype.card V) (hmax : ∀ v, G.degree v ≤ 3) (h0 : G.degreeCount 0 = 0) :
    G.degreeCount 1 + G.degreeCount 2 + G.degreeCount 3 = Fintype.card V := by
  have hsum := sum_range_degreeCount G
  have hsplit : ∑ i ∈ Finset.range (Fintype.card V), G.degreeCount i =
      ∑ i ∈ Finset.range 4, G.degreeCount i +
        ∑ i ∈ Finset.Ico 4 (Fintype.card V), G.degreeCount i :=
    (Finset.sum_range_add_sum_Ico G.degreeCount hN).symm
  have hz : ∑ i ∈ Finset.Ico 4 (Fintype.card V), G.degreeCount i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; have := hmax v; have := (Finset.mem_Ico.mp hi).1; omega
  rw [hsplit, hz, add_zero] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hsum
  omega

end DegreeCount

end PaperLib.SimpleGraph
