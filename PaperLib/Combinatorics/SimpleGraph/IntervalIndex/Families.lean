/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Interval Index of Canonical Graph Families

Collinear and non-collinear triple counts and interval indices for canonical graph families: path
graphs `pathGraph n`, complete graphs `⊤`, complete bipartite graphs `completeBipartiteGraph A B`,
and even cycle graphs `cycleGraph (2 * m)`.

## Main declarations

- **Path graphs**:
  `PaperLib.SimpleGraph.pathGraph_isCollinearTriple`,
  `PaperLib.SimpleGraph.pathGraph_noncollinearCount`,
  `PaperLib.SimpleGraph.pathGraph_collinearCount`,
  `PaperLib.SimpleGraph.pathGraph_intervalIndex`,
  `PaperLib.SimpleGraph.six_mul_pathGraph_intervalIndex`,
  `PaperLib.SimpleGraph.pathGraph_intervalIndex_eq_div`.
- **Complete and complete bipartite graphs**:
  `PaperLib.SimpleGraph.top_not_isCollinearTriple`, `PaperLib.SimpleGraph.top_collinearCount`,
  `PaperLib.SimpleGraph.top_noncollinearCount`, `PaperLib.SimpleGraph.top_intervalIndex`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_isCollinearTriple_iff`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_noncollinearCount`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_collinearCount`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_intervalIndex`.
- **Cycle graphs**:
  `PaperLib.SimpleGraph.connected_cycleGraph_iff`,
  `PaperLib.SimpleGraph.cycleGraph_even_isCollinearTriple_iff`,
  `PaperLib.SimpleGraph.cycleGraph_even_noncollinearCount`,
  `PaperLib.SimpleGraph.cycleGraph_even_intervalIndex`,
  `PaperLib.SimpleGraph.cycleGraph_four_noncollinearCount`,
  `PaperLib.SimpleGraph.cycleGraph_four_collinearCount`,
  `PaperLib.SimpleGraph.cycleGraph_four_intervalIndex`.

## References

* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, Berlin, 1989,
  `doi:10.1007/978-3-642-74341-2`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* M. Farber and R. E. Jamison, "Convexity in Graphs and Hypergraphs",
  *SIAM Journal on Algebraic Discrete Methods* (1986), `doi:10.1137/0607049`.
* M. Mulder, "The structure of median graphs", *Discrete Mathematics* (1978),
  `doi:10.1016/0012-365x(78)90199-1`.
* F. Harary and J. Nieminen, "Convexity in graphs", *Journal of Differential Geometry* (1981),
  `doi:10.4310/jdg/1214436096`.

## Tags

simple graph, interval index, collinear triple, path graph, complete graph,
complete bipartite graph, cycle graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PathGraph

private lemma exists_lt_lt_of_ncard_eq_three {α : Type*} [LinearOrder α] {t : Set α}
    (hfin : t.Finite) (ht : t.ncard = 3) :
    ∃ x y z : α, x < y ∧ y < z ∧ t = {x, y, z} := by
  obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
  rw [Set.ncard_coe_finset] at ht
  let e := s.orderEmbOfFin ht
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  ext w
  simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hmem : w ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hw
    obtain ⟨i, rfl⟩ := hmem
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s ht _

/-- Every 3-element subset of `Fin n` is a collinear triple in `pathGraph n`. -/
theorem pathGraph_isCollinearTriple {n : ℕ} {t : Set (Fin n)} (ht : t.ncard = 3) :
    IsCollinearTriple (pathGraph n) t := by
  obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_lt_lt_of_ncard_eq_three (Set.toFinite t) ht
  refine ⟨x, y, z, rfl, ?_⟩
  rw [isGeodesicBetween_iff_dist]
  refine ⟨hxy.ne, hyz.ne, (hxy.trans hyz).ne, preconnected_pathGraph n x y,
    preconnected_pathGraph n y z, ?_⟩
  rw [dist_pathGraph, dist_pathGraph, dist_pathGraph]
  have : x.val < y.val := hxy
  have : y.val < z.val := hyz
  omega

/-- The path graph `pathGraph n` has no non-collinear triples. -/
theorem pathGraph_noncollinearCount (n : ℕ) :
    noncollinearCount (pathGraph n) = 0 := by
  rw [noncollinearCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_noncollinearTriples] at ht
  have hncard : (t : Set (Fin n)).ncard = 3 := by
    rw [Set.ncard_coe_finset, ht.1]
  exact ht.2 (pathGraph_isCollinearTriple hncard)

/-- Every 3-element subset of `pathGraph n` is collinear, so its collinear count is `n.choose 3`. -/
theorem pathGraph_collinearCount (n : ℕ) :
    collinearCount (pathGraph n) = n.choose 3 := by
  have h := collinearCount_add_noncollinearCount (pathGraph n)
  rw [pathGraph_noncollinearCount, Fintype.card_fin] at h
  omega

/-- The interval index of `pathGraph n` equals `n.choose 2 + n.choose 3`. -/
theorem pathGraph_intervalIndex (n : ℕ) :
    intervalIndex (pathGraph n) = n.choose 2 + n.choose 3 := by
  by_cases hn : n = 0
  · subst hn
    rw [intervalIndex_def]
    have hempty : ((Finset.univ : Finset (Sym2 (Fin 0))).filter (fun p ↦ ¬ p.IsDiag)) = ∅ := by
      ext p
      induction p using Sym2.ind with
      | _ u _ => exact u.elim0
    rw [hempty, Finset.sum_empty]
    rfl
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
    rw [Connected.intervalIndex_eq_choose_add_collinearCount hconn, Fintype.card_fin,
      pathGraph_collinearCount]

private lemma six_mul_choose_two_add_choose_three (n : ℕ) :
    6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2, Nat.choose_one_right]
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self k).two_dvd
    cases k with
    | zero => rfl
    | succ m =>
      have h2' : 2 * (m + 1).choose 2 = (m + 1) * m := by
        simpa using h2
      have hlin :
          6 * ((m + 1) + (m + 1).choose 2 + ((m + 1).choose 2 + (m + 1).choose 3)) + (m + 2) =
            (6 * ((m + 1).choose 2 + (m + 1).choose 3) + (m + 1)) +
              3 * (2 * (m + 1).choose 2) + 6 * (m + 1) + 1 := by
        ring
      rw [hlin, ih, h2']
      ring

/-- Polynomial form `6 * Int(P_n) = n^3 - n` of the interval index of a path graph. -/
theorem six_mul_pathGraph_intervalIndex (n : ℕ) :
    6 * intervalIndex (pathGraph n) = n ^ 3 - n := by
  rw [pathGraph_intervalIndex]
  have h := six_mul_choose_two_add_choose_three n
  omega

/-- Division form `Int(P_n) = (n^3 - n) / 6` of the interval index of a path graph. -/
theorem pathGraph_intervalIndex_eq_div (n : ℕ) :
    intervalIndex (pathGraph n) = (n ^ 3 - n) / 6 := by
  rw [← six_mul_pathGraph_intervalIndex, Nat.mul_div_cancel_left _ (by decide)]

end PathGraph

section CompleteAndBipartite

/-- No triple of vertices is collinear in a complete graph `⊤ : SimpleGraph V`. -/
theorem top_not_isCollinearTriple {V : Type*} (s : Set V) :
    ¬ IsCollinearTriple (⊤ : SimpleGraph V) s := by
  rintro ⟨x, y, z, -, h⟩
  exact h.not_adj h.2.2.1

/-- A complete graph has zero collinear triples. -/
theorem top_collinearCount {V : Type*} [Fintype V] :
    collinearCount (⊤ : SimpleGraph V) = 0 := by
  rw [collinearCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  exact top_not_isCollinearTriple _ (mem_collinearTriples.mp ht).2

/-- Every 3-element subset of a complete graph is non-collinear. -/
theorem top_noncollinearCount {V : Type*} [Fintype V] :
    noncollinearCount (⊤ : SimpleGraph V) = (Fintype.card V).choose 3 := by
  have h := collinearCount_add_noncollinearCount (⊤ : SimpleGraph V)
  rw [top_collinearCount] at h
  omega

/-- The interval index of a complete graph equals `|V|.choose 2`. -/
theorem top_intervalIndex {V : Type*} [Fintype V] [DecidableEq V] :
    intervalIndex (⊤ : SimpleGraph V) = (Fintype.card V).choose 2 := by
  rcases isEmpty_or_nonempty V with hE | hN
  · rw [intervalIndex_def]
    have hempty : ((Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag)) = ∅ := by
      ext p
      induction p using Sym2.ind with
      | _ u _ => exact (hE.false u).elim
    rw [hempty, Finset.sum_empty, Fintype.card_eq_zero]
    rfl
  · have hconn : (⊤ : SimpleGraph V).Connected := connected_top
    rw [Connected.intervalIndex_eq_choose_add_collinearCount hconn, top_collinearCount, add_zero]

/-- A 3-element vertex set in a complete bipartite graph is collinear if and only if it meets both
parts. -/
theorem completeBipartiteGraph_isCollinearTriple_iff {A B : Type*}
    {t : Set (A ⊕ B)} (ht : t.ncard = 3) :
    IsCollinearTriple (completeBipartiteGraph A B) t ↔
      (∃ a, Sum.inl a ∈ t) ∧ (∃ b, Sum.inr b ∈ t) := by
  rcases isEmpty_or_nonempty A with hEA | hNA
  · have hbot : completeBipartiteGraph A B = ⊥ := by
      ext u v
      rcases u with a | b <;> rcases v with a' | b'
      · exact (hEA.false a).elim
      · exact (hEA.false a).elim
      · exact (hEA.false a').elim
      · simp
    constructor
    · rintro ⟨x, y, z, -, hbet⟩
      rw [hbot, isGeodesicBetween_def] at hbet
      exact (hbet.2.2.1 (reachable_bot.mp hbet.2.2.2.1)).elim
    · rintro ⟨⟨a, -⟩, -⟩
      exact (hEA.false a).elim
  rcases isEmpty_or_nonempty B with hEB | hNB
  · have hbot : completeBipartiteGraph A B = ⊥ := by
      ext u v
      rcases u with a | b <;> rcases v with a' | b'
      · simp
      · exact (hEB.false b').elim
      · exact (hEB.false b).elim
      · exact (hEB.false b).elim
    constructor
    · rintro ⟨x, y, z, -, hbet⟩
      rw [hbot, isGeodesicBetween_def] at hbet
      exact (hbet.2.2.1 (reachable_bot.mp hbet.2.2.2.1)).elim
    · rintro ⟨-, ⟨b, -⟩⟩
      exact (hEB.false b).elim
  classical
  have hfin : t.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
  rw [Set.ncard_coe_finset] at ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht
  have hconn := connected_completeBipartiteGraph (α := A) (β := B)
  have hcoe : (({u, v, w} : Finset (A ⊕ B)) : Set (A ⊕ B)) = {u, v, w} := by simp
  rw [hcoe, isCollinearTriple_triple_iff_between huv hvw huw]
  simp only [isGeodesicBetween_iff_dist, huv, huv.symm, hvw, hvw.symm, huw,
    hconn _ _, ne_eq, not_false_eq_true, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;> rcases w with a₃ | b₃
  · have h12 : a₁ ≠ a₂ := by simpa using huv
    have h23 : a₂ ≠ a₃ := by simpa using hvw
    have h13 : a₁ ≠ a₃ := by simpa using huw
    rw [dist_completeBipartiteGraph_inl_inl_of_ne h12,
      dist_completeBipartiteGraph_inl_inl_of_ne h23,
      dist_completeBipartiteGraph_inl_inl_of_ne h13,
      dist_completeBipartiteGraph_inl_inl_of_ne h12.symm,
      dist_completeBipartiteGraph_inl_inl_of_ne h23.symm]
    simp
  · have h12 : a₁ ≠ a₂ := by simpa using huv
    rw [dist_completeBipartiteGraph_inl_inl_of_ne h12, dist_completeBipartiteGraph_inl_inr a₁ b₃,
      dist_completeBipartiteGraph_inr_inl b₃ a₂]
    exact ⟨fun _ ↦ ⟨⟨a₁, Or.inl rfl⟩, ⟨b₃, Or.inr (Or.inr rfl)⟩⟩, fun _ ↦ Or.inr (Or.inr rfl)⟩
  · have h13 : a₁ ≠ a₃ := by simpa using huw
    rw [dist_completeBipartiteGraph_inl_inr a₁ b₂, dist_completeBipartiteGraph_inr_inl b₂ a₃,
      dist_completeBipartiteGraph_inl_inl_of_ne h13]
    exact ⟨fun _ ↦ ⟨⟨a₁, Or.inl rfl⟩, ⟨b₂, Or.inr (Or.inl rfl)⟩⟩, fun _ ↦ Or.inl rfl⟩
  · have h23 : b₂ ≠ b₃ := by simpa using hvw
    rw [dist_completeBipartiteGraph_inr_inl b₂ a₁, dist_completeBipartiteGraph_inl_inr a₁ b₃,
      dist_completeBipartiteGraph_inr_inr_of_ne h23]
    exact ⟨fun _ ↦ ⟨⟨a₁, Or.inl rfl⟩, ⟨b₂, Or.inr (Or.inl rfl)⟩⟩, fun _ ↦ Or.inr (Or.inl rfl)⟩
  · have h23 : a₂ ≠ a₃ := by simpa using hvw
    rw [dist_completeBipartiteGraph_inl_inr a₂ b₁, dist_completeBipartiteGraph_inr_inl b₁ a₃,
      dist_completeBipartiteGraph_inl_inl_of_ne h23]
    exact ⟨fun _ ↦ ⟨⟨a₂, Or.inr (Or.inl rfl)⟩, ⟨b₁, Or.inl rfl⟩⟩, fun _ ↦ Or.inr (Or.inl rfl)⟩
  · have h13 : b₁ ≠ b₃ := by simpa using huw
    rw [dist_completeBipartiteGraph_inr_inl b₁ a₂, dist_completeBipartiteGraph_inl_inr a₂ b₃,
      dist_completeBipartiteGraph_inr_inr_of_ne h13]
    exact ⟨fun _ ↦ ⟨⟨a₂, Or.inr (Or.inl rfl)⟩, ⟨b₁, Or.inl rfl⟩⟩, fun _ ↦ Or.inl rfl⟩
  · have h12 : b₁ ≠ b₂ := by simpa using huv
    rw [dist_completeBipartiteGraph_inr_inr_of_ne h12, dist_completeBipartiteGraph_inr_inl b₁ a₃,
      dist_completeBipartiteGraph_inl_inr a₃ b₂]
    exact ⟨fun _ ↦ ⟨⟨a₃, Or.inr (Or.inr rfl)⟩, ⟨b₁, Or.inl rfl⟩⟩, fun _ ↦ Or.inr (Or.inr rfl)⟩
  · have h12 : b₁ ≠ b₂ := by simpa using huv
    have h23 : b₂ ≠ b₃ := by simpa using hvw
    have h13 : b₁ ≠ b₃ := by simpa using huw
    rw [dist_completeBipartiteGraph_inr_inr_of_ne h12,
      dist_completeBipartiteGraph_inr_inr_of_ne h23,
      dist_completeBipartiteGraph_inr_inr_of_ne h13,
      dist_completeBipartiteGraph_inr_inr_of_ne h12.symm,
      dist_completeBipartiteGraph_inr_inr_of_ne h23.symm]
    simp

/-- The number of non-collinear triples in `completeBipartiteGraph A B` equals
`|A|.choose 3 + |B|.choose 3`. -/
theorem completeBipartiteGraph_noncollinearCount {A B : Type*} [Fintype A] [Fintype B] :
    noncollinearCount (completeBipartiteGraph A B) =
      (Fintype.card A).choose 3 + (Fintype.card B).choose 3 := by
  classical
  rcases isEmpty_or_nonempty A with hEA | hNA
  · have hbot : completeBipartiteGraph A B = ⊥ := by
      ext u v
      rcases u with a | b <;> rcases v with a' | b'
      · exact (hEA.false a).elim
      · exact (hEA.false a).elim
      · exact (hEA.false a').elim
      · simp
    have hcol : collinearCount (completeBipartiteGraph A B) = 0 := by
      rw [collinearCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rcases (mem_collinearTriples.mp ht).2 with ⟨x, y, z, -, hbet⟩
      rw [hbot, isGeodesicBetween_def] at hbet
      exact hbet.2.2.1 (reachable_bot.mp hbet.2.2.2.1)
    have hsum := collinearCount_add_noncollinearCount (completeBipartiteGraph A B)
    rw [hcol, zero_add, Fintype.card_sum, Fintype.card_eq_zero (α := A), zero_add] at hsum
    simpa [Fintype.card_eq_zero (α := A)] using hsum
  · rcases isEmpty_or_nonempty B with hEB | hNB
    · have hbot : completeBipartiteGraph A B = ⊥ := by
        ext u v
        rcases u with a | b <;> rcases v with a' | b'
        · simp
        · exact (hEB.false b').elim
        · exact (hEB.false b).elim
        · exact (hEB.false b).elim
      have hcol : collinearCount (completeBipartiteGraph A B) = 0 := by
        rw [collinearCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rcases (mem_collinearTriples.mp ht).2 with ⟨x, y, z, -, hbet⟩
        rw [hbot, isGeodesicBetween_def] at hbet
        exact hbet.2.2.1 (reachable_bot.mp hbet.2.2.2.1)
      have hsum := collinearCount_add_noncollinearCount (completeBipartiteGraph A B)
      rw [hcol, zero_add, Fintype.card_sum, Fintype.card_eq_zero (α := B), add_zero] at hsum
      simpa [Fintype.card_eq_zero (α := B)] using hsum
    · let fL : Finset A → Finset (A ⊕ B) := Finset.map ⟨Sum.inl, Sum.inl_injective⟩
      let fR : Finset B → Finset (A ⊕ B) := Finset.map ⟨Sum.inr, Sum.inr_injective⟩
      let sL := ((Finset.univ : Finset A).powersetCard 3).image fL
      let sR := ((Finset.univ : Finset B).powersetCard 3).image fR
      have heq : noncollinearTriples (completeBipartiteGraph A B) = sL ∪ sR := by
        ext t
        rw [mem_noncollinearTriples, Finset.mem_union]
        constructor
        · rintro ⟨hcard, hncol⟩
          have hncard : (t : Set (A ⊕ B)).ncard = 3 := by
            rw [Set.ncard_coe_finset, hcard]
          rw [completeBipartiteGraph_isCollinearTriple_iff hncard, not_and_or] at hncol
          rcases hncol with hnoL | hnoR
          · right
            refine Finset.mem_image.mpr ⟨t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h), ?_, ?_⟩
            · rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              have hinj : fR (t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)) = t := by
                ext x
                rcases x with a | b
                · simp only [fR, Finset.mem_map, Function.Embedding.coeFn_mk,
                    reduceCtorEq, and_false, exists_false, false_iff]
                  intro hmem
                  exact hnoL ⟨a, hmem⟩
                · simp [fR]
              have hmapcard := congrArg Finset.card hinj
              simpa [fR, hcard] using hmapcard
            · ext x
              rcases x with a | b
              · simp only [fR, Finset.mem_map, Function.Embedding.coeFn_mk,
                  reduceCtorEq, and_false, exists_false, false_iff]
                intro hmem
                exact hnoL ⟨a, hmem⟩
              · simp [fR]
          · left
            refine Finset.mem_image.mpr ⟨t.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h), ?_, ?_⟩
            · rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              have hinj : fL (t.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)) = t := by
                ext x
                rcases x with a | b
                · simp [fL]
                · simp only [fL, Finset.mem_map, Function.Embedding.coeFn_mk,
                    reduceCtorEq, and_false, exists_false, false_iff]
                  intro hmem
                  exact hnoR ⟨b, hmem⟩
              have hmapcard := congrArg Finset.card hinj
              simpa [fL, hcard] using hmapcard
            · ext x
              rcases x with a | b
              · simp [fL]
              · simp only [fL, Finset.mem_map, Function.Embedding.coeFn_mk,
                  reduceCtorEq, and_false, exists_false, false_iff]
                intro hmem
                exact hnoR ⟨b, hmem⟩
        · rintro (ht | ht)
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
            have hscard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
            have htcard : (fL s).card = 3 := by simpa [fL] using hscard
            refine ⟨htcard, ?_⟩
            rw [completeBipartiteGraph_isCollinearTriple_iff (by rw [Set.ncard_coe_finset, htcard])]
            rintro ⟨-, b, hb⟩
            simp [fL] at hb
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
            have hscard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
            have htcard : (fR s).card = 3 := by simpa [fR] using hscard
            refine ⟨htcard, ?_⟩
            rw [completeBipartiteGraph_isCollinearTriple_iff (by rw [Set.ncard_coe_finset, htcard])]
            rintro ⟨⟨a, ha⟩, -⟩
            simp [fR] at ha
      have hdisj : Disjoint sL sR := by
        rw [Finset.disjoint_left]
        intro t htL htR
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp htL
        obtain ⟨s₂, _, hEq⟩ := Finset.mem_image.mp htR
        have hpos : 0 < s₁.card := by
          rw [(Finset.mem_powersetCard.mp hs₁).2]
          decide
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        have hmem : Sum.inl a ∈ fR s₂ := by
          rw [hEq]
          exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
        simp [fR] at hmem
      rw [noncollinearCount_def, heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Finset.map_injective _),
        Finset.card_image_of_injective _ (Finset.map_injective _),
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ]

/-- Exact interval index of a complete bipartite graph with nonempty parts. -/
theorem completeBipartiteGraph_intervalIndex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] :
    intervalIndex (completeBipartiteGraph A B) =
      (Fintype.card A + Fintype.card B).choose 2 +
        (Fintype.card A + Fintype.card B).choose 3 -
        ((Fintype.card A).choose 3 + (Fintype.card B).choose 3) := by
  have hconn := connected_completeBipartiteGraph (α := A) (β := B)
  rw [Connected.intervalIndex_eq_choose_sub_noncollinearCount hconn,
    completeBipartiteGraph_noncollinearCount, Fintype.card_sum]

end CompleteAndBipartite

section CycleGraph

/-- The cycle graph `cycleGraph n` is connected if and only if `n ≠ 0`. -/
theorem connected_cycleGraph_iff {n : ℕ} : (cycleGraph n).Connected ↔ n ≠ 0 :=
  ⟨fun h ↦ (Fin.pos_iff_nonempty.mpr h.nonempty).ne',
    fun hn ↦ connected_cycleGraph (by omega)⟩

private lemma cycleGraph_even_dist_of_lt {m : ℕ} {a b : Fin (2 * m)} (hab : a < b) :
    (cycleGraph (2 * m)).dist a b = min (b.val - a.val) (2 * m - (b.val - a.val)) := by
  rw [dist_cycleGraph, cycleDist_def]
  have h1 : (b - a).val = b.val - a.val := Fin.sub_val_of_le hab.le
  have h2 : (a - b).val = 2 * m - (b.val - a.val) := by
    have hlt : (a - b).val = 2 * m - b.val + a.val := by
      have h := Fin.coe_sub_iff_lt.mpr hab
      omega
    omega
  rw [h1, h2]

/-- Characterization of collinearity for an ordered triple `x < y < z` in an even cycle
`cycleGraph (2 * m)`: the triple is collinear if and only if at least one of the three cyclic
gaps has length at least `m`. -/
theorem cycleGraph_even_isCollinearTriple_iff {m : ℕ} {x y z : Fin (2 * m)}
    (hxy : x < y) (hyz : y < z) :
    IsCollinearTriple (cycleGraph (2 * m)) {x, y, z} ↔
      m ≤ y.val - x.val ∨ m ≤ z.val - y.val ∨ z.val - x.val ≤ m := by
  have hxz : x < z := hxy.trans hyz
  rw [isCollinearTriple_triple_iff_between hxy.ne hyz.ne hxz.ne]
  simp only [isGeodesicBetween_iff_dist, hxy.ne, hxy.ne.symm, hyz.ne, hyz.ne.symm,
    hxz.ne, preconnected_cycleGraph _ _, ne_eq, not_false_eq_true, true_and]
  rw [dist_comm (u := y) (v := x), dist_comm (u := z) (v := y),
    cycleGraph_even_dist_of_lt hxy, cycleGraph_even_dist_of_lt hyz,
    cycleGraph_even_dist_of_lt hxz]
  have : x.val < y.val := hxy
  have : y.val < z.val := hyz
  have : z.val < 2 * m := z.isLt
  omega

private def evenCycleNoncollinearMap (m : ℕ) (p : Finset (Fin m) × Bool)
    (hp : p.1.card = 3) : Finset (Fin (2 * m)) :=
  let e := p.1.orderEmbOfFin hp
  let i := (e 0).val
  let j := (e 1).val
  let k := (e 2).val
  have hi : i < m := (e 0).isLt
  have hj : j < m := (e 1).isLt
  have hk : k < m := (e 2).isLt
  if p.2 then
    {⟨j, by omega⟩, ⟨i + m, by omega⟩, ⟨k + m, by omega⟩}
  else
    {⟨i, by omega⟩, ⟨k, by omega⟩, ⟨j + m, by omega⟩}

private lemma orderEmbOfFin_three_values {m : ℕ} {a b c : Fin m}
    (hab : a < b) (hbc : b < c) :
    let s : Finset (Fin m) := {a, b, c}
    have hs : s.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
        Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
    s.orderEmbOfFin hs 0 = a ∧ s.orderEmbOfFin hs 1 = b ∧ s.orderEmbOfFin hs 2 = c := by
  intro s hs
  have h01 : (s.orderEmbOfFin hs 0).val < (s.orderEmbOfFin hs 1).val :=
    (s.orderEmbOfFin hs).strictMono (by decide)
  have h12 : (s.orderEmbOfFin hs 1).val < (s.orderEmbOfFin hs 2).val :=
    (s.orderEmbOfFin hs).strictMono (by decide)
  have h0m : s.orderEmbOfFin hs 0 ∈ s := Finset.orderEmbOfFin_mem s hs 0
  have h1m : s.orderEmbOfFin hs 1 ∈ s := Finset.orderEmbOfFin_mem s hs 1
  have h2m : s.orderEmbOfFin hs 2 ∈ s := Finset.orderEmbOfFin_mem s hs 2
  have habv : a.val < b.val := hab
  have hbcv : b.val < c.val := hbc
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at h0m h1m h2m
  rcases h0m with h0 | h0 | h0 <;> rcases h1m with h1 | h1 | h1 <;>
    rcases h2m with h2 | h2 | h2 <;>
    first
    | exact ⟨h0, h1, h2⟩
    | (rw [h0, h1] at h01; rw [h1, h2] at h12; omega)

private lemma evenCycleNoncollinearMap_mem {m : ℕ} {p : Finset (Fin m) × Bool}
    (hp : p.1.card = 3) :
    evenCycleNoncollinearMap m p hp ∈ noncollinearTriples (cycleGraph (2 * m)) := by
  let e := p.1.orderEmbOfFin hp
  have hij : (e 0).val < (e 1).val := e.strictMono (by decide)
  have hjk : (e 1).val < (e 2).val := e.strictMono (by decide)
  have : (e 0).val < m := (e 0).isLt
  have : (e 1).val < m := (e 1).isLt
  have : (e 2).val < m := (e 2).isLt
  rw [mem_noncollinearTriples]
  cases hb : p.2
  · simp only [evenCycleNoncollinearMap, hb, Bool.false_eq_true, ↓reduceIte]
    let x : Fin (2 * m) := ⟨(e 0).val, by omega⟩
    let y : Fin (2 * m) := ⟨(e 2).val, by omega⟩
    let z : Fin (2 * m) := ⟨(e 1).val + m, by omega⟩
    have hxy : x < y := by change (e 0).val < (e 2).val; omega
    have hyz : y < z := by change (e 2).val < (e 1).val + m; omega
    refine ⟨?_, ?_⟩
    · change ({x, y, z} : Finset (Fin (2 * m))).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]),
        Finset.card_insert_of_notMem (by simp [hyz.ne]), Finset.card_singleton]
    · change ¬ IsCollinearTriple (cycleGraph (2 * m))
        (({x, y, z} : Finset (Fin (2 * m))) : Set (Fin (2 * m)))
      have hcoe : (({x, y, z} : Finset (Fin (2 * m))) : Set (Fin (2 * m))) = {x, y, z} := by simp
      rw [hcoe, cycleGraph_even_isCollinearTriple_iff hxy hyz]
      dsimp [x, y, z]
      omega
  · simp only [evenCycleNoncollinearMap, hb, ↓reduceIte]
    let x : Fin (2 * m) := ⟨(e 1).val, by omega⟩
    let y : Fin (2 * m) := ⟨(e 0).val + m, by omega⟩
    let z : Fin (2 * m) := ⟨(e 2).val + m, by omega⟩
    have hxy : x < y := by change (e 1).val < (e 0).val + m; omega
    have hyz : y < z := by change (e 0).val + m < (e 2).val + m; omega
    refine ⟨?_, ?_⟩
    · change ({x, y, z} : Finset (Fin (2 * m))).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]),
        Finset.card_insert_of_notMem (by simp [hyz.ne]), Finset.card_singleton]
    · change ¬ IsCollinearTriple (cycleGraph (2 * m))
        (({x, y, z} : Finset (Fin (2 * m))) : Set (Fin (2 * m)))
      have hcoe : (({x, y, z} : Finset (Fin (2 * m))) : Set (Fin (2 * m))) = {x, y, z} := by simp
      rw [hcoe, cycleGraph_even_isCollinearTriple_iff hxy hyz]
      dsimp [x, y, z]
      omega

private lemma evenCycleNoncollinearMap_filter_lt_card {m : ℕ} {p : Finset (Fin m) × Bool}
    (hp : p.1.card = 3) :
    ((evenCycleNoncollinearMap m p hp).filter (fun u : Fin (2 * m) ↦ u.val < m)).card =
      if p.2 then 1 else 2 := by
  let e := p.1.orderEmbOfFin hp
  have hij : (e 0).val < (e 1).val := e.strictMono (by decide)
  have hjk : (e 1).val < (e 2).val := e.strictMono (by decide)
  have hi : (e 0).val < m := (e 0).isLt
  have hj : (e 1).val < m := (e 1).isLt
  have hk : (e 2).val < m := (e 2).isLt
  cases hb : p.2
  · simp only [evenCycleNoncollinearMap, hb, Bool.false_eq_true, ↓reduceIte]
    have hfilt :
        ({(⟨(e 0).val, by omega⟩ : Fin (2 * m)), ⟨(e 2).val, by omega⟩,
            ⟨(e 1).val + m, by omega⟩} : Finset (Fin (2 * m))).filter (fun u ↦ u.val < m) =
          {⟨(e 0).val, by omega⟩, ⟨(e 2).val, by omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hu⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · dsimp at hu
          omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr (Or.inl rfl), hk⟩
    rw [hfilt, Finset.card_pair]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · simp only [evenCycleNoncollinearMap, hb, ↓reduceIte]
    have hfilt :
        ({(⟨(e 1).val, by omega⟩ : Fin (2 * m)), ⟨(e 0).val + m, by omega⟩,
            ⟨(e 2).val + m, by omega⟩} : Finset (Fin (2 * m))).filter (fun u ↦ u.val < m) =
          {⟨(e 1).val, by omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hu⟩
        · rfl
        · dsimp at hu
          omega
        · dsimp at hu
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, hj⟩
    rw [hfilt, Finset.card_singleton]

private lemma evenCycleNoncollinearMap_image_mod {m : ℕ} (hm : 0 < m)
    {p : Finset (Fin m) × Bool} (hp : p.1.card = 3) :
    (evenCycleNoncollinearMap m p hp).image (fun u : Fin (2 * m) ↦
      (⟨u.val % m, Nat.mod_lt _ hm⟩ : Fin m)) = p.1 := by
  let e := p.1.orderEmbOfFin hp
  have hi : (e 0).val < m := (e 0).isLt
  have hj : (e 1).val < m := (e 1).isLt
  have hk : (e 2).val < m := (e 2).isLt
  have hs : p.1 = {e 0, e 1, e 2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨r, rfl⟩ := hmem
      fin_cases r <;> simp
    · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem p.1 hp _
  rw [hs]
  cases hb : p.2
  · simp only [evenCycleNoncollinearMap, hb, Bool.false_eq_true, ↓reduceIte,
      Finset.image_insert, Finset.image_singleton]
    have h0 : (⟨(e 0).val % m, Nat.mod_lt _ hm⟩ : Fin m) = e 0 :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hi)
    have h1 : (⟨((e 1).val + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = e 1 :=
      Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj])
    have h2 : (⟨(e 2).val % m, Nat.mod_lt _ hm⟩ : Fin m) = e 2 :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hk)
    rw [h0, h1, h2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp only [evenCycleNoncollinearMap, hb, ↓reduceIte, Finset.image_insert,
      Finset.image_singleton]
    have h0 : (⟨((e 0).val + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = e 0 :=
      Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    have h1 : (⟨(e 1).val % m, Nat.mod_lt _ hm⟩ : Fin m) = e 1 :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hj)
    have h2 : (⟨((e 2).val + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = e 2 :=
      Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk])
    rw [h0, h1, h2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The number of non-collinear triples in the even cycle `cycleGraph (2 * m)` equals
`2 * m.choose 3`. -/
theorem cycleGraph_even_noncollinearCount (m : ℕ) :
    noncollinearCount (cycleGraph (2 * m)) = 2 * m.choose 3 := by
  by_cases hm : m = 0
  · subst hm
    rw [noncollinearCount_def]
    have hempty : noncollinearTriples (cycleGraph 0) = ∅ := by
      ext t
      simp only [mem_noncollinearTriples, Finset.notMem_empty, iff_false, not_and]
      intro hcard
      have hle : t.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ t
      simp only [Fintype.card_fin, Nat.le_zero] at hle
      omega
    rw [hempty, Finset.card_empty]
    rfl
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [noncollinearCount_def]
    let dom : Finset (Finset (Fin m) × Bool) :=
      ((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ (Finset.univ : Finset Bool)
    have hbij : dom.card = (noncollinearTriples (cycleGraph (2 * m))).card := by
      refine Finset.card_bij
        (fun p hp ↦ evenCycleNoncollinearMap m p (Finset.mem_powersetCard.mp
          (Finset.mem_product.mp hp).1).2)
        (fun p hp ↦ evenCycleNoncollinearMap_mem _)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun t ht ↦ ?_)
      · have hfilt := congrArg (fun s : Finset (Fin (2 * m)) ↦
          (s.filter (fun u ↦ u.val < m)).card) heq
        rw [evenCycleNoncollinearMap_filter_lt_card, evenCycleNoncollinearMap_filter_lt_card]
          at hfilt
        have hb : p₁.2 = p₂.2 := by
          cases h1 : p₁.2 <;> cases h2 : p₂.2 <;> simp [h1, h2] at hfilt ⊢
        have himg := congrArg (fun s : Finset (Fin (2 * m)) ↦
          s.image (fun u ↦ (⟨u.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))) heq
        rw [evenCycleNoncollinearMap_image_mod hm_pos, evenCycleNoncollinearMap_image_mod hm_pos]
          at himg
        exact Prod.ext himg hb
      · rw [mem_noncollinearTriples] at ht
        let e := t.orderEmbOfFin ht.1
        let x := e 0
        let y := e 1
        let z := e 2
        have hxy : x < y := e.strictMono (by decide)
        have hyz : y < z := e.strictMono (by decide)
        have ht_eq : t = {x, y, z} := by
          ext u
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            have hmem : u ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]
              exact hu
            obtain ⟨r, rfl⟩ := hmem
            fin_cases r <;> simp [x, y, z]
          · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem t ht.1 _
        have hcoe : (t : Set (Fin (2 * m))) = {x, y, z} := by rw [ht_eq]; simp
        have hgaps : y.val - x.val < m ∧ z.val - y.val < m ∧ m < z.val - x.val := by
          have hnc := ht.2
          rw [hcoe, cycleGraph_even_isCollinearTriple_iff hxy hyz] at hnc
          omega
        have : x.val < y.val := hxy
        have : y.val < z.val := hyz
        have : z.val < 2 * m := z.isLt
        by_cases hy : y.val < m
        · let a : Fin m := ⟨x.val, by omega⟩
          let b : Fin m := ⟨z.val - m, by omega⟩
          let c : Fin m := ⟨y.val, hy⟩
          have hab : a < b := by change x.val < z.val - m; omega
          have hbc : b < c := by change z.val - m < y.val; omega
          let S : Finset (Fin m) := {a, b, c}
          have hScard : S.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
              Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
          refine ⟨(S, false), Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, Finset.mem_univ _⟩, ?_⟩
          have hord := orderEmbOfFin_three_values hab hbc
          ext u
          simp only [evenCycleNoncollinearMap, Bool.false_eq_true, ↓reduceIte, ht_eq,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have h0 : ((S.orderEmbOfFin hScard) 0).val = x.val := by
            rw [hord.1]
          have h1 : ((S.orderEmbOfFin hScard) 1).val = z.val - m := by
            rw [hord.2.1]
          have h2 : ((S.orderEmbOfFin hScard) 2).val = y.val := by
            rw [hord.2.2]
          rw [h0, h1, h2]
          have hz_eq : z.val - m + m = z.val := by omega
          rw [hz_eq]
        · let a : Fin m := ⟨y.val - m, by omega⟩
          let b : Fin m := ⟨x.val, by omega⟩
          let c : Fin m := ⟨z.val - m, by omega⟩
          have hab : a < b := by change y.val - m < x.val; omega
          have hbc : b < c := by change x.val < z.val - m; omega
          let S : Finset (Fin m) := {a, b, c}
          have hScard : S.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
              Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
          refine ⟨(S, true), Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, Finset.mem_univ _⟩, ?_⟩
          have hord := orderEmbOfFin_three_values hab hbc
          ext u
          simp only [evenCycleNoncollinearMap, ↓reduceIte, ht_eq,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have h0 : ((S.orderEmbOfFin hScard) 0).val = y.val - m := by
            rw [hord.1]
          have h1 : ((S.orderEmbOfFin hScard) 1).val = x.val := by
            rw [hord.2.1]
          have h2 : ((S.orderEmbOfFin hScard) 2).val = z.val - m := by
            rw [hord.2.2]
          rw [h0, h1, h2]
          have hy_eq : y.val - m + m = y.val := by omega
          have hz_eq : z.val - m + m = z.val := by omega
          rw [hy_eq, hz_eq]
    rw [← hbij]
    simp [dom, Finset.card_product, Finset.card_powersetCard, mul_comm]

/-- Exact interval index of the even cycle `cycleGraph (2 * m)` for `0 < m`. -/
theorem cycleGraph_even_intervalIndex {m : ℕ} (hm : 0 < m) :
    intervalIndex (cycleGraph (2 * m)) =
      (2 * m).choose 2 + (2 * m).choose 3 - 2 * m.choose 3 := by
  have hconn : (cycleGraph (2 * m)).Connected := connected_cycleGraph (by omega)
  rw [Connected.intervalIndex_eq_choose_sub_noncollinearCount hconn, Fintype.card_fin,
    cycleGraph_even_noncollinearCount]

/-- The 4-cycle `cycleGraph 4` has zero non-collinear triples. -/
theorem cycleGraph_four_noncollinearCount :
    noncollinearCount (cycleGraph 4) = 0 := by
  simpa using cycleGraph_even_noncollinearCount 2

/-- The interval index of the 4-cycle `cycleGraph 4` equals `10`. -/
theorem cycleGraph_four_intervalIndex :
    intervalIndex (cycleGraph 4) = 10 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, cycleGraph_even_intervalIndex (by decide)]
  decide

end CycleGraph

end PaperLib.SimpleGraph
