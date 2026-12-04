/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Edge-Degree Multiplicities: Incidence Identities and Tree LP Dual Gap Decomposition

Reusable extensions (under standard Lean axioms) on top of the canonical ordered endpoint degree
pairs `PaperLib.SimpleGraph.edgeOrderedDegrees` and edge-degree multiplicities
`PaperLib.SimpleGraph.edgeDegreeCount`
(from `PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree`) and degree counts
`SimpleGraph.degreeCount` (from `PaperLib.Combinatorics.TopologicalIndex.VertexFunction`):

1. **Additional `edgeOrderedDegrees` and `edgeDegreeCount` API**: ordered inequality
   `edgeOrderedDegrees_fst_le_snd`, diagonal characterization `edgeOrderedDegrees_fst_eq_snd_iff`,
   pair characterizations `edgeOrderedDegrees_eq_pair_iff` / `edgeOrderedDegrees_eq_pair_iff_of_le`,
   edge-endpoint degree bounds `one_le_edgeOrderedDegrees_of_mem_edgeFinset` and
   `edgeOrderedDegrees_le_maxDegree`, isomorphism invariance `Iso.edgeOrderedDegrees_eq`, and
   edge-count bound `edgeDegreeCount_le_card_edgeFinset`.
2. **Degree-pair incidence and reciprocal identities**:
   `sum_edgeDegreeCount_incidence` (`m_{i,i}` weighted by `2`, off-diagonal `m_{j,i}` and
   `m_{i,j}` weighted by `1`, summing to `i * G.degreeCount i`), real-valued
   `sum_edgeDegreeCount_incidence_real`, `sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount`, and
   `Connected.sum_reciprocal_edgeDegreeCount_eq_card` (`= |V|` when connected and nontrivial).
3. **Tree LP constraints and dual gap decomposition**: for any finite tree `T` on `n ≥ 2` vertices
   with `T.maxDegree ≤ B`, `IsTree.sum_edgeDegreeCount_eq_card_sub_one` (`= n - 1`),
   `IsTree.sum_reciprocal_edgeDegreeCount_eq_card` (`= n`), and for any symmetric kernel
   `w : ℕ → ℕ → ℝ` and dual multipliers `y₁, y₂ : ℝ`, the dual gap decomposition
   `IsTree.edgeDegreeSum_eq_dual_decomp`, universal LP bound `IsTree.edgeDegreeSum_le_dual_bound`,
   and strict complementary slackness characterization `IsTree.edgeDegreeSum_eq_dual_bound_iff`.
4. **Concrete `[Nontrivial]` witnesses**: explicit `edgeDegreeCount` evaluations on `pathGraph 3`,
   `starGraph (none : Option (Fin 3))`, and `pathGraph 4`.

## Main declarations

- `SimpleGraph.edgeOrderedDegrees_fst_le_snd`, `SimpleGraph.edgeOrderedDegrees_fst_eq_snd_iff`,
  `SimpleGraph.edgeOrderedDegrees_eq_pair_iff`, `SimpleGraph.edgeOrderedDegrees_eq_pair_iff_of_le`,
  `SimpleGraph.one_le_edgeOrderedDegrees_of_mem_edgeFinset`,
  `SimpleGraph.edgeOrderedDegrees_le_maxDegree`, `SimpleGraph.Iso.edgeOrderedDegrees_eq`,
  `SimpleGraph.edgeDegreeCount_le_card_edgeFinset`.
- `SimpleGraph.sum_edgeDegreeCount_incidence`, `SimpleGraph.sum_edgeDegreeCount_incidence_real`,
  `SimpleGraph.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount`,
  `SimpleGraph.Connected.sum_reciprocal_edgeDegreeCount_eq_card`.
- `SimpleGraph.IsTree.sum_edgeDegreeCount_eq_card_sub_one`,
  `SimpleGraph.IsTree.sum_edgeDegreeCount_eq_card_sub_one_real`,
  `SimpleGraph.IsTree.sum_reciprocal_edgeDegreeCount_eq_card`,
  `SimpleGraph.IsTree.edgeDegreeSum_eq_dual_decomp`,
  `SimpleGraph.IsTree.edgeDegreeSum_le_dual_bound`,
  `SimpleGraph.IsTree.edgeDegreeSum_eq_dual_bound_iff`.
- `SimpleGraph.edgeDegreeCount_pathGraph_three`,
  `SimpleGraph.edgeDegreeCount_starGraph_three`,
  `SimpleGraph.edgeDegreeCount_pathGraph_four`.
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Additional Ordered Degree-Pair and Multiplicity API -/

section OrderedDegreePairAPI

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first coordinate of `edgeOrderedDegrees G e` is at most the second coordinate. -/
theorem edgeOrderedDegrees_fst_le_snd (e : Sym2 V) :
    (edgeOrderedDegrees G e).1 ≤ (edgeOrderedDegrees G e).2 := by
  induction e using Sym2.ind with | _ u v =>
    simp only [edgeOrderedDegrees_mk]
    exact min_le_max

/-- The two coordinates of `edgeOrderedDegrees G s(u, v)` are equal iff
`G.degree u = G.degree v`. -/
theorem edgeOrderedDegrees_fst_eq_snd_iff {u v : V} :
    (edgeOrderedDegrees G s(u, v)).1 = (edgeOrderedDegrees G s(u, v)).2 ↔
      G.degree u = G.degree v := by
  simp only [edgeOrderedDegrees_mk]
  omega

/-- Endpoint-degree characterization of `edgeOrderedDegrees G s(u, v) = (i, j)`. -/
theorem edgeOrderedDegrees_eq_pair_iff {u v : V} {i j : ℕ} :
    edgeOrderedDegrees G s(u, v) = (i, j) ↔
      i ≤ j ∧ ((G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i)) := by
  rw [edgeOrderedDegrees_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hmin, hmax⟩
    refine ⟨hmin ▸ hmax ▸ min_le_max, ?_⟩
    rcases le_total (G.degree u) (G.degree v) with huv | hvu
    · exact Or.inl ⟨(min_eq_left huv).symm.trans hmin, (max_eq_right huv).symm.trans hmax⟩
    · exact Or.inr ⟨(max_eq_left hvu).symm.trans hmax, (min_eq_right hvu).symm.trans hmin⟩
  · rintro ⟨hij, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> simp [hu, hv, hij]

/-- Endpoint-degree characterization of `edgeOrderedDegrees G s(u, v) = (i, j)` under `i ≤ j`. -/
theorem edgeOrderedDegrees_eq_pair_iff_of_le {u v : V} {i j : ℕ} (hij : i ≤ j) :
    edgeOrderedDegrees G s(u, v) = (i, j) ↔
      (G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i) := by
  rw [edgeOrderedDegrees_eq_pair_iff, and_iff_right hij]

/-- For an edge `e ∈ G.edgeFinset`, both coordinates of `edgeOrderedDegrees G e` are at least
`1`. -/
theorem one_le_edgeOrderedDegrees_of_mem_edgeFinset {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    1 ≤ (edgeOrderedDegrees G e).1 ∧ 1 ≤ (edgeOrderedDegrees G e).2 := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 1 ≤ G.degree u :=
      Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩)
    have hv : 1 ≤ G.degree v :=
      Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩)
    simp [edgeOrderedDegrees_mk, hu, hv]

/-- Both coordinates of `edgeOrderedDegrees G e` are at most `G.maxDegree`. -/
theorem edgeOrderedDegrees_le_maxDegree (e : Sym2 V) :
    (edgeOrderedDegrees G e).1 ≤ G.maxDegree ∧ (edgeOrderedDegrees G e).2 ≤ G.maxDegree := by
  induction e using Sym2.ind with | _ u v =>
    simp [edgeOrderedDegrees_mk, G.degree_le_maxDegree u, G.degree_le_maxDegree v]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.edgeOrderedDegrees`. -/
theorem Iso.edgeOrderedDegrees_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (a : Sym2 V) :
    edgeOrderedDegrees G₁ a = edgeOrderedDegrees H (a.map e) := by
  induction a using Sym2.ind with | _ u v => simp [e.degree_eq]

/-- Total number of degree-`{i, j}` edges is bounded by `#G.edgeFinset`. -/
theorem edgeDegreeCount_le_card_edgeFinset (i j : ℕ) :
    edgeDegreeCount G i j ≤ #G.edgeFinset := by
  rw [edgeDegreeCount_def]
  exact Finset.card_filter_le _ _

end OrderedDegreePairAPI

/-! ### 2. Incidence and Reciprocal Identities for Edge-Degree Multiplicities -/

section EdgeDegreeIdentities

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma dart_edge_fiber_eq_pair [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> cases h
    · rfl
    · exact Sym2.eq_swap

private lemma dart_fst_fiber_card [DecidableEq V] (u : V) :
    #(Finset.univ.filter fun d : G.Dart ↦ d.fst = u) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd)
    (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr <| by
      have hf : d.fst = u := (Finset.mem_filter.mp hd).2; simpa [hf] using d.adj)
    (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
      have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
      have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
      rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
      change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hsnd
      subst hf₁ hf₂ hsnd; rfl)
    (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

private lemma dart_count_deg_pair (r s : ℕ) :
    #(Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = r ∧ G.degree d.snd = s) =
      if r = s then 2 * edgeDegreeCount G r r
      else if r < s then edgeDegreeCount G r s else edgeDegreeCount G s r := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun d : G.Dart ↦ d.edge)
    (s := Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = r ∧ G.degree d.snd = s)
    (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)
  rw [hfib]
  have hfiber : ∀ e ∈ G.edgeFinset,
      #(Finset.filter (fun d : G.Dart ↦ d.edge = e)
        (Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = r ∧ G.degree d.snd = s)) =
        if edgeOrderedDegrees G e = (min r s, max r s) then (if r = s then 2 else 1) else 0 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hset : Finset.filter (fun d : G.Dart ↦ d.edge = s(u, v))
          (Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = r ∧ G.degree d.snd = s) =
          ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
            (fun d : G.Dart ↦ G.degree d.fst = r ∧ G.degree d.snd = s) := by
        ext d
        have hd := Finset.ext_iff.mp (G.dart_edge_fiber_eq_pair huv) d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        tauto
      rw [hset]
      by_cases hrs : r = s
      · subst hrs
        simp only [min_self, max_self, ↓reduceIte,
          G.edgeOrderedDegrees_eq_pair_iff_of_le (le_refl r)]
        by_cases huv_deg : G.degree u = r ∧ G.degree v = r
        · have hleft : ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
              (fun d ↦ G.degree d.fst = r ∧ G.degree d.snd = r) =
              {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              and_iff_left_iff_imp]
            rintro (rfl | rfl) <;> [exact huv_deg; exact ⟨huv_deg.2, huv_deg.1⟩]
          rw [hleft, Finset.card_pair hne, ite_eq_left (Or.inl huv_deg)]
        · have hnot : ¬((G.degree u = r ∧ G.degree v = r) ∨
              (G.degree u = r ∧ G.degree v = r)) := by tauto
          have hempty : ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
              (fun d ↦ G.degree d.fst = r ∧ G.degree d.snd = r) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro d hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl <;> tauto
          rw [hempty, Finset.card_empty, ite_eq_right hnot]
      · simp only [hrs, ↓reduceIte,
          G.edgeOrderedDegrees_eq_pair_iff_of_le (min_le_max : min r s ≤ max r s)]
        by_cases huv1 : G.degree u = r ∧ G.degree v = s
        · have hpair : edgeOrderedDegrees G s(u, v) = (min r s, max r s) := by
            rw [G.edgeOrderedDegrees_eq_pair_iff_of_le min_le_max]
            rcases le_total r s with h | h
            · simp [min_eq_left h, max_eq_right h, huv1]
            · simp [min_eq_right h, max_eq_left h, huv1]
          have hpair_cond : (G.degree u = min r s ∧ G.degree v = max r s) ∨
              (G.degree u = max r s ∧ G.degree v = min r s) :=
            (G.edgeOrderedDegrees_eq_pair_iff_of_le min_le_max).mp hpair
          have hvu_not : ¬(G.degree v = r ∧ G.degree u = s) := fun hvu ↦
            hrs (huv1.1.symm.trans hvu.2)
          have hsgl : ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
              (fun d ↦ G.degree d.fst = r ∧ G.degree d.snd = s) = {⟨(u, v), huv⟩} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hd⟩
              · rfl
              · exact absurd hd hvu_not
            · rintro rfl; exact ⟨Or.inl rfl, huv1⟩
          rw [hsgl, Finset.card_singleton, ite_eq_left hpair_cond]
        · by_cases hvu1 : G.degree v = r ∧ G.degree u = s
          · have hpair : edgeOrderedDegrees G s(u, v) = (min r s, max r s) := by
              rw [G.edgeOrderedDegrees_eq_pair_iff_of_le min_le_max]
              rcases le_total r s with h | h
              · simp [min_eq_left h, max_eq_right h, hvu1]
              · simp [min_eq_right h, max_eq_left h, hvu1]
            have hpair_cond : (G.degree u = min r s ∧ G.degree v = max r s) ∨
                (G.degree u = max r s ∧ G.degree v = min r s) :=
              (G.edgeOrderedDegrees_eq_pair_iff_of_le min_le_max).mp hpair
            have hsgl : ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
                (fun d ↦ G.degree d.fst = r ∧ G.degree d.snd = s) = {⟨(v, u), huv.symm⟩} := by
              ext d
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hd⟩
                · exact absurd hd huv1
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hvu1⟩
            rw [hsgl, Finset.card_singleton, ite_eq_left hpair_cond]
          · have hnot : ¬((G.degree u = min r s ∧ G.degree v = max r s) ∨
                (G.degree u = max r s ∧ G.degree v = min r s)) := by
              rcases le_total r s with h | h <;> simp [h, huv1] <;> tauto
            have hempty : ({⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} : Finset G.Dart).filter
                (fun d ↦ G.degree d.fst = r ∧ G.degree d.snd = s) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro d hd
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl <;> tauto
            rw [hempty, Finset.card_empty, ite_eq_right hnot]
  rw [Finset.sum_congr rfl hfiber]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, min_self, max_self, Finset.sum_ite, Finset.sum_const,
      smul_eq_mul, zero_mul, add_zero, mul_comm, edgeDegreeCount_def]
    congr 2
    exact Finset.filter_congr fun e _ ↦ edgeOrderedDegrees_eq_iff G le_rfl
  · simp only [hrs, ↓reduceIte, Finset.sum_ite, Finset.sum_const,
      smul_eq_mul, mul_zero, add_zero, mul_one]
    rcases lt_trichotomy r s with hlt | heq | hgt
    · rw [ite_eq_left hlt, min_eq_left hlt.le, max_eq_right hlt.le, edgeDegreeCount_def]
      congr 1
      exact Finset.filter_congr fun e _ ↦ edgeOrderedDegrees_eq_iff G hlt.le
    · exact absurd heq hrs
    · rw [ite_eq_right (not_lt.mpr hgt.le), min_eq_right hgt.le,
        max_eq_left hgt.le, edgeDegreeCount_def]
      congr 1
      exact Finset.filter_congr fun e _ ↦ edgeOrderedDegrees_eq_iff G hgt.le

/-- **Degree-count incidence identity**: for any `i` with `1 ≤ i` and `G.maxDegree ≤ B`,
`(∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i) + 2 * edgeDegreeCount G i i +
  (∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j) = i * G.degreeCount i`. -/
theorem sum_edgeDegreeCount_incidence {B i : ℕ} (hB : G.maxDegree ≤ B) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i) + 2 * edgeDegreeCount G i i +
        (∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j) =
      i * G.degreeCount i := by
  classical
  have hmaps : ∀ d ∈ (Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i),
      G.degree d.snd ∈ Finset.Icc 1 B := fun d _ ↦ by
    have hd1 : 1 ≤ G.degree d.snd :=
      Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj d.snd).mpr ⟨d.fst, d.adj.symm⟩)
    exact Finset.mem_Icc.mpr ⟨hd1, (G.degree_le_maxDegree d.snd).trans hB⟩
  have hdart_lhs :
      #(Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i) =
        ∑ j ∈ Finset.Icc 1 B,
          (if i = j then 2 * edgeDegreeCount G i i
           else if i < j then edgeDegreeCount G i j else edgeDegreeCount G j i) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← G.dart_count_deg_pair i j]
    congr 1
    ext d
    simp [Finset.mem_filter]
  have hdart_rhs :
      #(Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i) = i * G.degreeCount i := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun d : G.Dart ↦ d.fst)
      (s := Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i)
      (t := Finset.univ.filter fun u : V ↦ G.degree u = i)
      (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
    rw [hfib]
    have hcard_u : ∀ u ∈ Finset.univ.filter (fun u : V ↦ G.degree u = i),
        #(Finset.filter (fun d : G.Dart ↦ d.fst = u)
          (Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i)) = i := by
      intro u hu
      have hdu : G.degree u = i := (Finset.mem_filter.mp hu).2
      have hset : Finset.filter (fun d : G.Dart ↦ d.fst = u)
          (Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i) =
          Finset.univ.filter fun d : G.Dart ↦ d.fst = u := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hdu, h⟩⟩
      rw [hset, G.dart_fst_fiber_card u, hdu]
    rw [Finset.sum_congr rfl hcard_u, Finset.sum_const, smul_eq_mul, mul_comm, degreeCount_def]
  rw [← hdart_rhs, hdart_lhs]
  by_cases hiB : i ≤ B
  · have hsplit : Finset.Icc 1 B =
        Finset.Ico 1 i ∪ ({i} ∪ Finset.Ioc i B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdisj1 : Disjoint (Finset.Ico 1 i) ({i} ∪ Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hj ⊢
      omega
    have hdisj2 : Disjoint ({i} : Finset ℕ) (Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      ite_eq_left rfl]
    have hs1 : ∑ j ∈ Finset.Ico 1 i,
        (if i = j then 2 * edgeDegreeCount G i i
         else if i < j then edgeDegreeCount G i j else edgeDegreeCount G j i) =
        ∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := (Finset.mem_Ico.mp hj).2
        rw [ite_eq_right hlt.ne', ite_eq_right (not_lt.mpr hlt.le)]
    have hs2 : ∑ j ∈ Finset.Ioc i B,
        (if i = j then 2 * edgeDegreeCount G i i
         else if i < j then edgeDegreeCount G i j else edgeDegreeCount G j i) =
        ∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := (Finset.mem_Ioc.mp hj).1
        rw [ite_eq_right hlt.ne, ite_eq_left hlt]
    rw [hs1, hs2, Nat.add_assoc]
  · have hBi : B < i := by omega
    have hIoc : Finset.Ioc i B = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0_diag : edgeDegreeCount G i i = 0 :=
      edgeDegreeCount_eq_zero_of_maxDegree_lt_right G i (hB.trans_lt hBi)
    have h0_left : ∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        edgeDegreeCount_eq_zero_of_maxDegree_lt_right G j (hB.trans_lt hBi)
    have h0_sum : ∑ j ∈ Finset.Icc 1 B,
        (if i = j then 2 * edgeDegreeCount G i i
         else if i < j then edgeDegreeCount G i j else edgeDegreeCount G j i) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjB := (Finset.mem_Icc.mp hj).2
        have hjlt : j < i := hjB.trans_lt hBi
        rw [ite_eq_right hjlt.ne', ite_eq_right (not_lt.mpr hjlt.le),
          edgeDegreeCount_eq_zero_of_maxDegree_lt_right G j (hB.trans_lt hBi)]
    rw [h0_sum, hIoc, Finset.sum_empty, h0_diag, mul_zero, add_zero, h0_left, add_zero]

/-- Symmetric `ℝ`-valued form of `sum_edgeDegreeCount_incidence`:
`∑ j ∈ Finset.Icc 1 B, (if j < i then (edgeDegreeCount G j i : ℝ)
  else if j = i then 2 * (edgeDegreeCount G i i : ℝ) else (edgeDegreeCount G i j : ℝ)) =
    (i : ℝ) * (G.degreeCount i : ℝ)`. -/
theorem sum_edgeDegreeCount_incidence_real {B i : ℕ} (hB : G.maxDegree ≤ B) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Icc 1 B,
        if j < i then (edgeDegreeCount G j i : ℝ)
        else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
        else (edgeDegreeCount G i j : ℝ)) =
      (i : ℝ) * (G.degreeCount i : ℝ) := by
  by_cases hiB : i ≤ B
  · have hnat := congrArg (Nat.cast (R := ℝ)) (G.sum_edgeDegreeCount_incidence hB hi)
    push_cast at hnat
    have hsplit : Finset.Icc 1 B = Finset.Ico 1 i ∪ ({i} ∪ Finset.Ioc i B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdisj1 : Disjoint (Finset.Ico 1 i) ({i} ∪ Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hj ⊢
      omega
    have hdisj2 : Disjoint ({i} : Finset ℕ) (Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hs1 : ∑ j ∈ Finset.Ico 1 i,
        (if j < i then (edgeDegreeCount G j i : ℝ)
         else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
         else (edgeDegreeCount G i j : ℝ)) =
        ∑ j ∈ Finset.Ico 1 i, (edgeDegreeCount G j i : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Ico.mp hj).2
    have hmid : (if i < i then (edgeDegreeCount G i i : ℝ)
        else if i = i then 2 * (edgeDegreeCount G i i : ℝ)
        else (edgeDegreeCount G i i : ℝ)) = 2 * (edgeDegreeCount G i i : ℝ) := by simp
    have hs2 : ∑ j ∈ Finset.Ioc i B,
        (if j < i then (edgeDegreeCount G j i : ℝ)
         else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
         else (edgeDegreeCount G i j : ℝ)) =
        ∑ j ∈ Finset.Ioc i B, (edgeDegreeCount G i j : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := (Finset.mem_Ioc.mp hj).1
        rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne']
    rw [hs1, hmid, hs2]
    linarith
  · have hBi : B < i := by omega
    have hdc0 : G.degreeCount i = 0 := G.degreeCount_eq_zero_of_maxDegree_lt (hB.trans_lt hBi)
    rw [hdc0, Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < i := (Finset.mem_Icc.mp hj).2.trans_lt hBi
      rw [ite_eq_left hjlt,
        edgeDegreeCount_eq_zero_of_maxDegree_lt_right G j (hB.trans_lt hBi), Nat.cast_zero]

/-- **Reciprocal degree-pair identity**: for any finite simple graph `G` with `G.maxDegree ≤ B`,
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (1/(i : ℝ) + 1/(j : ℝ)) * (edgeDegreeCount G i j)`
equals `∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ)`. Every positive degree `r` contributes
`n_r(G)` regardless of isolated vertices. -/
theorem sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) =
      ∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ) := by
  have h1 :
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (1 / (i : ℝ)) * (edgeDegreeCount G i j : ℝ) +
        ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) =
        ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [← h1]
  have hswap :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ)) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j,
        (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) := by
    have hL :
        (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ)) =
        ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B,
          if i ≤ j then (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiB : i ≤ B := (Finset.mem_Icc.mp hi).2
      have hsplit : Finset.Icc 1 B = Finset.Ico 1 i ∪ Finset.Icc i B := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 1 i) (Finset.Icc i B) := by
        rw [Finset.disjoint_left]
        intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_Ico.mp hj).2),
        zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Finset.mem_Icc.mp hj).1).symm
    have hR :
        (∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j,
          (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 B,
          if i ≤ j then (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
      have hsplit : Finset.Icc 1 B = Finset.Icc 1 j ∪ Finset.Ioc j B := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Ioc j B) := by
        rw [Finset.disjoint_left]
        intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le.mpr (Finset.mem_Ioc.mp hi).1),
        add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left (Finset.mem_Icc.mp hi).2).symm
    rw [hL, hR, Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrB : r ≤ B := (Finset.mem_Icc.mp hr).2
  have hhr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_combine :
      (∑ j ∈ Finset.Icc r B, (1 / (r : ℝ)) * (edgeDegreeCount G r j : ℝ)) +
        (∑ i ∈ Finset.Icc 1 r, (1 / (r : ℝ)) * (edgeDegreeCount G i r : ℝ)) =
      (1 / (r : ℝ)) *
        ((∑ j ∈ Finset.Ico 1 r, (edgeDegreeCount G j r : ℝ)) +
          2 * (edgeDegreeCount G r r : ℝ) +
          (∑ j ∈ Finset.Ioc r B, (edgeDegreeCount G r j : ℝ))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    have hsplitR : Finset.Icc r B = insert r (Finset.Ioc r B) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hsplitL : Finset.Icc 1 r = insert r (Finset.Ico 1 r) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplitR, Finset.sum_insert (by simp), hsplitL, Finset.sum_insert (by simp)]
    ring
  rw [hsum_combine]
  have hinc := congrArg (Nat.cast (R := ℝ)) (G.sum_edgeDegreeCount_incidence hB hr1)
  push_cast at hinc
  rw [hinc]
  field_simp [hhr]

/-- **Connected reciprocal degree-pair identity**: for a connected nontrivial finite simple graph
`G` with `G.maxDegree ≤ B`,
`∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, (1/(i : ℝ) + 1/(j : ℝ)) * (edgeDegreeCount G i j)` equals
`(Fintype.card V : ℝ)`. -/
theorem Connected.sum_reciprocal_edgeDegreeCount_eq_card [Nontrivial V]
    (hconn : G.Connected) {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) =
      (Fintype.card V : ℝ) := by
  rw [G.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount hB]
  exact_mod_cast G.sum_Icc_degreeCount_eq_card hconn hB

end EdgeDegreeIdentities

/-! ### 3. Tree LP Constraints and Dual Gap Decomposition -/

section TreeDualGap

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- In any finite tree `T` with `T.maxDegree ≤ B`, the ordered edge-degree multiplicities sum to
`Fintype.card V - 1`. -/
theorem IsTree.sum_edgeDegreeCount_eq_card_sub_one (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, edgeDegreeCount T i j = Fintype.card V - 1 := by
  rw [sum_Icc_edgeDegreeCount_eq_card_edgeFinset T hB]
  have := hT.card_edgeFinset
  omega

/-- Real-valued edge-count constraint on any tree `T` on at least `1` vertex with
`T.maxDegree ≤ B`: `∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, edgeDegreeCount T i j = |V| - 1`. -/
theorem IsTree.sum_edgeDegreeCount_eq_card_sub_one_real [Nonempty V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have h := congrArg (Nat.cast (R := ℝ)) (hT.sum_edgeDegreeCount_eq_card_sub_one hB)
  push_cast [Nat.cast_sub h1] at h
  exact h

/-- In any finite tree `T` on at least `2` vertices with `T.maxDegree ≤ B`, the reciprocal
edge-degree constraint equals `Fintype.card V`. -/
theorem IsTree.sum_reciprocal_edgeDegreeCount_eq_card [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ) =
      (Fintype.card V : ℝ) :=
  Connected.sum_reciprocal_edgeDegreeCount_eq_card T hT.connected hB

/-- **General dual gap decomposition**: for any finite tree `T` on at least `2`
vertices with `T.maxDegree ≤ B`, any symmetric weight `w : ℕ → ℕ → ℝ`, and any dual multipliers
`y₁ y₂ : ℝ`, letting `G i j = y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j`, we have
`T.edgeDegreeSum w hw = (y₁ + y₂) * Fintype.card V - y₁ -
  ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G i j * (edgeDegreeCount T i j : ℝ)`. -/
theorem IsTree.edgeDegreeSum_eq_dual_decomp [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) (y₁ y₂ : ℝ) :
    T.edgeDegreeSum w hw =
      (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ -
        ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) := by
  have hsum_w := edgeDegreeSum_eq_sum_Icc_edgeDegreeCount T hB w hw
  have hsum_1 := hT.sum_edgeDegreeCount_eq_card_sub_one_real hB
  have hsum_r := hT.sum_reciprocal_edgeDegreeCount_eq_card hB
  have hdecomp :
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) =
        y₁ * ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) +
          y₂ * ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
            (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ) -
          ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) * w i j := by
    have hsplit : ∀ i j : ℕ,
        (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) =
          (y₁ * (edgeDegreeCount T i j : ℝ) +
            y₂ * ((1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ))) -
            (edgeDegreeCount T i j : ℝ) * w i j := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hdecomp, hsum_1, hsum_r, ← hsum_w]
  ring

/-- **Dual LP upper bound on trees**: if `y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ ≥ w i j` for all
`1 ≤ i ≤ j ≤ B`, then `T.edgeDegreeSum w hw ≤ (y₁ + y₂) * Fintype.card V - y₁`. -/
theorem IsTree.edgeDegreeSum_le_dual_bound [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) {y₁ y₂ : ℝ}
    (hgap : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → w i j ≤ y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂) :
    T.edgeDegreeSum w hw ≤ (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ := by
  rw [hT.edgeDegreeSum_eq_dual_decomp hB w hw y₁ y₂]
  have hpen : 0 ≤ ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
      (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
    exact mul_nonneg (sub_nonneg.mpr (hgap i j hi1 hij hjB)) (Nat.cast_nonneg _)
  linarith

/-- **Strict complementary slackness characterization**: if non-basic pairs `(i, j) ∉ basis` have
strictly positive gap `w i j < y₁ + (1 / i + 1 / j) * y₂` while all pairs have nonnegative gap,
then `T.edgeDegreeSum w hw = (y₁ + y₂) * Fintype.card V - y₁` holds iff every edge of `T` has
ordered degree pair in `basis` (and all basic pairs have zero gap when
`edgeDegreeCount T i j > 0`). -/
theorem IsTree.edgeDegreeSum_eq_dual_bound_iff [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) {y₁ y₂ : ℝ}
    (basis : Set (ℕ × ℕ))
    (hbasic : ∀ p ∈ basis, 1 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ B →
      w p.1 p.2 = y₁ + (1 / (p.1 : ℝ) + 1 / (p.2 : ℝ)) * y₂)
    (hstrict : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → (i, j) ∉ basis →
      w i j < y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂) :
    T.edgeDegreeSum w hw = (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ ↔
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → (i, j) ∉ basis → edgeDegreeCount T i j = 0 := by
  have hnonneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B →
      0 ≤ y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j := fun i j hi hij hjB ↦ by
    by_cases hmem : (i, j) ∈ basis
    · rw [hbasic (i, j) hmem hi hij hjB, sub_self]
    · exact sub_nonneg.mpr (hstrict i j hi hij hjB hmem).le
  rw [hT.edgeDegreeSum_eq_dual_decomp hB w hw y₁ y₂, sub_eq_self]
  constructor
  · intro hzero i j hi hij hjB hmem
    have hsum0 : ∀ i₀ ∈ Finset.Icc 1 B,
        (∑ j₀ ∈ Finset.Icc i₀ B,
          (y₁ + (1 / (i₀ : ℝ) + 1 / (j₀ : ℝ)) * y₂ - w i₀ j₀) *
            (edgeDegreeCount T i₀ j₀ : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i₀ hi₀ ↦ Finset.sum_nonneg fun j₀ hj₀ ↦
        mul_nonneg (hnonneg i₀ j₀ (Finset.mem_Icc.mp hi₀).1 (Finset.mem_Icc.mp hj₀).1
          (Finset.mem_Icc.mp hj₀).2) (Nat.cast_nonneg _)).mp hzero
    have hsumj : ∀ j₀ ∈ Finset.Icc i B,
        (y₁ + (1 / (i : ℝ) + 1 / (j₀ : ℝ)) * y₂ - w i j₀) *
          (edgeDegreeCount T i j₀ : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j₀ hj₀ ↦
        mul_nonneg (hnonneg i j₀ hi (Finset.mem_Icc.mp hj₀).1 (Finset.mem_Icc.mp hj₀).2)
          (Nat.cast_nonneg _)).mp (hsum0 i (Finset.mem_Icc.mpr ⟨hi, hij.trans hjB⟩))
    have hterm := hsumj j (Finset.mem_Icc.mpr ⟨hij, hjB⟩)
    rcases mul_eq_zero.mp hterm with hgap0 | hm0
    · exact absurd hgap0 (sub_pos.mpr (hstrict i j hi hij hjB hmem)).ne'
    · exact Nat.cast_eq_zero.mp hm0
  · intro hzero
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hij := (Finset.mem_Icc.mp hj).1
    have hjB := (Finset.mem_Icc.mp hj).2
    by_cases hmem : (i, j) ∈ basis
    · rw [hbasic (i, j) hmem hi1 hij hjB, sub_self, zero_mul]
    · rw [hzero i j hi1 hij hjB hmem, Nat.cast_zero, mul_zero]

end TreeDualGap

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete edge-degree count witness on the 3-vertex path `P₃`: `m_{1,2}(P₃) = m_{2,1}(P₃) = 2`
and all other counts vanish. -/
theorem edgeDegreeCount_pathGraph_three {i j : ℕ} (hij : i ≤ j) :
    edgeDegreeCount (pathGraph 3) i j = if i = 1 ∧ j = 2 then 2 else 0 := by
  have he : (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  have hpair01 : edgeOrderedDegrees (pathGraph 3) s((0 : Fin 3), 1) = (1, 2) := by
    simp [edgeOrderedDegrees_mk, hd0, hd1]
  have hpair12 : edgeOrderedDegrees (pathGraph 3) s((1 : Fin 3), 2) = (1, 2) := by
    simp [edgeOrderedDegrees_mk, hd1, hd2]
  have hne : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  rw [edgeDegreeCount_def, he]
  have hfilt :
      ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
          (fun e ↦ e.map (fun v ↦ (pathGraph 3).degree v) = s(i, j)) =
        ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
          (fun e ↦ edgeOrderedDegrees (pathGraph 3) e = (i, j)) :=
    Finset.filter_congr fun e _ ↦ (edgeOrderedDegrees_eq_iff (pathGraph 3) hij).symm
  rw [hfilt]
  split_ifs with h12
  · rcases h12 with ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_pair hne
    · intro e hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> [exact hpair01; exact hpair12]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e hmem heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hpair01] at heq; exact h12 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
    · rw [hpair12] at heq; exact h12 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩

/-- Concrete edge-degree count witness on the 3-leaf star `K_{1,3}` (`starGraph none` on
`Option (Fin 3)`): for `i ≤ j`, `m_{1,3}(K_{1,3}) = 3` and all other counts vanish. -/
theorem edgeDegreeCount_starGraph_three {i j : ℕ} (hij : i ≤ j) :
    edgeDegreeCount (starGraph (none : Option (Fin 3))) i j =
      if i = 1 ∧ j = 3 then 3 else 0 := by
  have he : (starGraph (none : Option (Fin 3))).edgeFinset =
      {s(none, some 0), s(none, some 1), s(none, some 2)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      rcases u with _ | a <;> rcases v with _ | b
      · simp
      · fin_cases b <;> simp
      · fin_cases a <;> simp
      · simp
  have hd_none : (starGraph (none : Option (Fin 3))).degree none = 3 := by
    rw [degree_starGraph_center]; simp
  have hd_some : ∀ k : Fin 3, (starGraph (none : Option (Fin 3))).degree (some k) = 1 :=
    fun k ↦ degree_starGraph_of_ne_center (Option.some_ne_none k)
  have hpair : ∀ k : Fin 3,
      edgeOrderedDegrees (starGraph (none : Option (Fin 3))) s(none, some k) = (1, 3) :=
    fun k ↦ by simp [edgeOrderedDegrees_mk, hd_none, hd_some k]
  rw [edgeDegreeCount_def, he]
  have hfilt :
      ({s(none, some (0 : Fin 3)), s(none, some 1), s(none, some 2)} :
          Finset (Sym2 (Option (Fin 3)))).filter
          (fun e ↦ e.map (fun v ↦ (starGraph (none : Option (Fin 3))).degree v) = s(i, j)) =
        ({s(none, some (0 : Fin 3)), s(none, some 1), s(none, some 2)} :
          Finset (Sym2 (Option (Fin 3)))).filter
          (fun e ↦ edgeOrderedDegrees (starGraph (none : Option (Fin 3))) e = (i, j)) :=
    Finset.filter_congr fun e _ ↦
      (edgeOrderedDegrees_eq_iff (starGraph (none : Option (Fin 3))) hij).symm
  rw [hfilt]
  split_ifs with h13
  · rcases h13 with ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem]
    · decide
    · intro e hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact hpair _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e hmem heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> rw [hpair _] at heq <;>
      exact h13 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩

/-- Concrete multi-pair witness on `pathGraph 4`: `m_{1,2}(P₄) = 2` and `m_{2,2}(P₄) = 1`. -/
theorem edgeDegreeCount_pathGraph_four :
    edgeDegreeCount (pathGraph 4) 1 2 = 2 ∧
      edgeDegreeCount (pathGraph 4) 2 2 = 1 := by
  rw [edgeDegreeCount_def, edgeDegreeCount_def]
  decide

end Witnesses

end SimpleGraph
