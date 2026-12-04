module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Jin's Theorem on 3-Coloring Dense Triangle-Free Graphs

This module completes the proof of Brandt's dichotomy and Jin's (1995) theorem on the chromatic
number of dense triangle-free graphs on canonical `Mathlib` `SimpleGraph` carriers, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Helly property (`PaperLib.SimpleGraph.exists_common_neighbor_of_isIndepSet_of_forall_three`)**:
   in any finite maximal triangle-free graph with `|V| < 3 * deg v` for every vertex `v`, if every
   `3`-element independent set has a common neighbor, then every nonempty independent set has a
   common neighbor.
2. **Pach's `3`-coloring theorem**
   (`PaperLib.SimpleGraph.colorable_three_of_forall_isIndepSet_exists_common_neighbor`):
   every finite triangle-free graph in which every nonempty independent set has a common neighbor
   is `3`-colorable.
3. **Brandt's dichotomy (`PaperLib.SimpleGraph.colorable_three_or_nonempty_hom_grotzschGraph`)**:
   every finite maximal triangle-free graph with `|V| < 3 * deg v` for every vertex `v` is either
   `3`-colorable or admits a homomorphism from `SimpleGraph.grotzschGraph`.
4. **Jin's theorem (1995)**: every finite triangle-free graph `G` with minimum degree strictly
   greater than `10 * |V| / 29` (equivalently `10 * |V| < 29 * G.minDegree`, or
   `10 * |V| < 29 * G.degree v` for every vertex `v`) is `3`-colorable (`G.Colorable 3`, hence
   `G.chromaticNumber ≤ 3`). The result holds unconditionally for all finite vertex cardinalities
   (subsuming the `n ≥ 11` hypothesis in standard statements) and is sharp at `|V| = 29`,
   `G.minDegree = 10`, as witnessed by `PaperLib.SimpleGraph.weightedGrotzschGraph`.

## Main results

* `PaperLib.SimpleGraph.exists_common_neighbor_of_isIndepSet_of_forall_three`: Helly property for
  dense maximal triangle-free graphs.
* `PaperLib.SimpleGraph.colorable_three_of_forall_isIndepSet_exists_common_neighbor`: Pach's
  `3`-coloring theorem.
* `PaperLib.SimpleGraph.colorable_three_or_nonempty_hom_grotzschGraph`: Brandt's dichotomy theorem.
* `PaperLib.SimpleGraph.colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_degree`:
  Jin's theorem in per-vertex integer degree form.
* `PaperLib.SimpleGraph.colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree`:
  Jin's theorem in integer minimum-degree form.
* `chromaticNumber_le_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree`
  (in `PaperLib.SimpleGraph`): Jin's theorem giving `G.chromaticNumber ≤ 3` in integer form.
* `PaperLib.SimpleGraph.colorable_three_of_cliqueFree_three_of_minDegree_gt_ten_div_twentyNine`:
  Jin's theorem in real minimum-degree form `(10 : ℝ) * |V| / 29 < G.minDegree → G.Colorable 3`.
* `PaperLib.SimpleGraph.chromaticNumber_le_three_of_cliqueFree_three_of_minDegree_gt`:
  Jin's theorem giving `G.chromaticNumber ≤ 3` from `(10 : ℝ) * |V| / 29 < G.minDegree`.
* `PaperLib.SimpleGraph.twentyNine_mul_minDegree_le_ten_mul_card_of_not_colorable_three`:
  contrapositive minimum-degree bound for non-`3`-colorable triangle-free graphs.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* G. Jin, *Triangle-free four-chromatic graphs*, Discrete Math. **145** (1995), 151–170,
  `doi:10.1016/0012-365x(94)00063-o`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* S. Brandt, *On the Structure of Dense Triangle-Free Graphs*, Combin. Probab. Comput. **8**
  (1999), 237–245, `doi:10.1017/s0963548399003831`.
* S. Jukna, *Extremal Combinatorics*, Springer, Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.

## Tags

Jin theorem, Brandt dichotomy, Pach theorem, triangle-free graph, 3-colorable graph, Grötzsch graph
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 0. Internal Triangle-Free & 12-Vertex Counting Helpers -/

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply htf {u, v, w}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

private lemma degree_eq_sum_ind {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ x : V, if G.Adj v x then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset]

private lemma adj_ind_add_le_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {u v x : V} (huv : G.Adj u v) :
    (if G.Adj u x then (1 : ℕ) else 0) + (if G.Adj v x then 1 else 0) ≤ 1 := by
  split_ifs with h1 h2
  · exact (not_adj_of_cliqueFree_three htf h1.symm h2.symm huv).elim
  · omega
  · omega
  · omega

private lemma card_four_bound_nat
    (v₁ v₂ v₃ v₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ)
    (h12 : v₁ + x₂ ≤ 1) (h13 : v₁ + x₃ ≤ 1) (h14 : v₁ + x₄ ≤ 1)
    (h21 : v₂ + x₁ ≤ 1) (h23 : v₂ + x₃ ≤ 1) (h24 : v₂ + x₄ ≤ 1)
    (h31 : v₃ + x₁ ≤ 1) (h32 : v₃ + x₂ ≤ 1) (h34 : v₃ + x₄ ≤ 1)
    (h41 : v₄ + x₁ ≤ 1) (h42 : v₄ + x₂ ≤ 1) (h43 : v₄ + x₃ ≤ 1)
    (hy1v : y₁ + v₁ ≤ 1) (hy1x : y₁ + x₁ ≤ 1)
    (hy2v : y₂ + v₂ ≤ 1) (hy2x : y₂ + x₂ ≤ 1)
    (hy3v : y₃ + v₃ ≤ 1) (hy3x : y₃ + x₃ ≤ 1)
    (hy4v : y₄ + v₄ ≤ 1) (hy4x : y₄ + x₄ ≤ 1)
    (h14y : y₁ + y₄ ≤ 1) (h23y : y₂ + y₃ ≤ 1) :
    v₁ + v₂ + v₃ + v₄ + x₁ + x₂ + x₃ + x₄ + y₁ + y₂ + y₃ + y₄ ≤ 4 := by
  by_cases ha : 2 ≤ v₁ + v₂ + v₃ + v₄
  · have hx1 : x₁ = 0 := by
      by_contra h; have := Nat.pos_of_ne_zero h; linarith only [ha, h12, h21, h31, h41, this]
    have hx2 : x₂ = 0 := by
      by_contra h; have := Nat.pos_of_ne_zero h; linarith only [ha, h21, h12, h32, h42, this]
    have hx3 : x₃ = 0 := by
      by_contra h; have := Nat.pos_of_ne_zero h; linarith only [ha, h31, h13, h23, h43, this]
    have hx4 : x₄ = 0 := by
      by_contra h; have := Nat.pos_of_ne_zero h; linarith only [ha, h41, h14, h24, h34, this]
    linarith only [hy1v, hy2v, hy3v, hy4v, hx1, hx2, hx3, hx4]
  · by_cases hb : 2 ≤ x₁ + x₂ + x₃ + x₄
    · have hv1 : v₁ = 0 := by
        by_contra h; have := Nat.pos_of_ne_zero h; linarith only [hb, h21, h12, h13, h14, this]
      have hv2 : v₂ = 0 := by
        by_contra h; have := Nat.pos_of_ne_zero h; linarith only [hb, h12, h21, h23, h24, this]
      have hv3 : v₃ = 0 := by
        by_contra h; have := Nat.pos_of_ne_zero h; linarith only [hb, h13, h31, h32, h34, this]
      have hv4 : v₄ = 0 := by
        by_contra h; have := Nat.pos_of_ne_zero h; linarith only [hb, h14, h41, h42, h43, this]
      linarith only [hy1x, hy2x, hy3x, hy4x, hv1, hv2, hv3, hv4]
    · have ha' : v₁ + v₂ + v₃ + v₄ ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge ha)
      have hb' : x₁ + x₂ + x₃ + x₄ ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hb)
      linarith only [ha', hb', h14y, h23y]

private lemma card_four_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ v₃ v₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : V}
    (hv1x2 : G.Adj v₁ x₂) (hv1x3 : G.Adj v₁ x₃) (hv1x4 : G.Adj v₁ x₄)
    (hv2x1 : G.Adj v₂ x₁) (hv2x3 : G.Adj v₂ x₃) (hv2x4 : G.Adj v₂ x₄)
    (hv3x1 : G.Adj v₃ x₁) (hv3x2 : G.Adj v₃ x₂) (hv3x4 : G.Adj v₃ x₄)
    (hv4x1 : G.Adj v₄ x₁) (hv4x2 : G.Adj v₄ x₂) (hv4x3 : G.Adj v₄ x₃)
    (hy1v1 : G.Adj y₁ v₁) (hy1x1 : G.Adj y₁ x₁)
    (hy2v2 : G.Adj y₂ v₂) (hy2x2 : G.Adj y₂ x₂)
    (hy3v3 : G.Adj y₃ v₃) (hy3x3 : G.Adj y₃ x₃)
    (hy4v4 : G.Adj y₄ v₄) (hy4x4 : G.Adj y₄ x₄)
    (hy1y4 : G.Adj y₁ y₄) (hy2y3 : G.Adj y₂ y₃) : False := by
  have hlow : 4 * Fintype.card V <
      G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree v₄ +
      G.degree x₁ + G.degree x₂ + G.degree x₃ + G.degree x₄ +
      G.degree y₁ + G.degree y₂ + G.degree y₃ + G.degree y₄ := by
    have d1 := hdeg v₁; have d2 := hdeg v₂; have d3 := hdeg v₃; have d4 := hdeg v₄
    have d5 := hdeg x₁; have d6 := hdeg x₂; have d7 := hdeg x₃; have d8 := hdeg x₄
    have d9 := hdeg y₁; have d10 := hdeg y₂; have d11 := hdeg y₃; have d12 := hdeg y₄
    linarith
  have hsum : G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree v₄ +
      G.degree x₁ + G.degree x₂ + G.degree x₃ + G.degree x₄ +
      G.degree y₁ + G.degree y₂ + G.degree y₃ + G.degree y₄ =
      ∑ z : V, ((if G.Adj v₁ z then 1 else 0) + (if G.Adj v₂ z then 1 else 0) +
        (if G.Adj v₃ z then 1 else 0) + (if G.Adj v₄ z then 1 else 0) +
        (if G.Adj x₁ z then 1 else 0) + (if G.Adj x₂ z then 1 else 0) +
        (if G.Adj x₃ z then 1 else 0) + (if G.Adj x₄ z then 1 else 0) +
        (if G.Adj y₁ z then 1 else 0) + (if G.Adj y₂ z then 1 else 0) +
        (if G.Adj y₃ z then 1 else 0) + (if G.Adj y₄ z then 1 else 0)) := by
    simp only [degree_eq_sum_ind, Finset.sum_add_distrib]
  have hhigh : G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree v₄ +
      G.degree x₁ + G.degree x₂ + G.degree x₃ + G.degree x₄ +
      G.degree y₁ + G.degree y₂ + G.degree y₃ + G.degree y₄ ≤ 4 * Fintype.card V := by
    rw [hsum]
    calc ∑ z : V, ((if G.Adj v₁ z then 1 else 0) + (if G.Adj v₂ z then 1 else 0) +
            (if G.Adj v₃ z then 1 else 0) + (if G.Adj v₄ z then 1 else 0) +
            (if G.Adj x₁ z then 1 else 0) + (if G.Adj x₂ z then 1 else 0) +
            (if G.Adj x₃ z then 1 else 0) + (if G.Adj x₄ z then 1 else 0) +
            (if G.Adj y₁ z then 1 else 0) + (if G.Adj y₂ z then 1 else 0) +
            (if G.Adj y₃ z then 1 else 0) + (if G.Adj y₄ z then 1 else 0))
        ≤ ∑ _z : V, 4 := Finset.sum_le_sum fun z _ ↦
          card_four_bound_nat _ _ _ _ _ _ _ _ _ _ _ _
            (adj_ind_add_le_one htf (x := z) hv1x2) (adj_ind_add_le_one htf (x := z) hv1x3)
            (adj_ind_add_le_one htf (x := z) hv1x4) (adj_ind_add_le_one htf (x := z) hv2x1)
            (adj_ind_add_le_one htf (x := z) hv2x3) (adj_ind_add_le_one htf (x := z) hv2x4)
            (adj_ind_add_le_one htf (x := z) hv3x1) (adj_ind_add_le_one htf (x := z) hv3x2)
            (adj_ind_add_le_one htf (x := z) hv3x4) (adj_ind_add_le_one htf (x := z) hv4x1)
            (adj_ind_add_le_one htf (x := z) hv4x2) (adj_ind_add_le_one htf (x := z) hv4x3)
            (adj_ind_add_le_one htf (x := z) hy1v1) (adj_ind_add_le_one htf (x := z) hy1x1)
            (adj_ind_add_le_one htf (x := z) hy2v2) (adj_ind_add_le_one htf (x := z) hy2x2)
            (adj_ind_add_le_one htf (x := z) hy3v3) (adj_ind_add_le_one htf (x := z) hy3x3)
            (adj_ind_add_le_one htf (x := z) hy4v4) (adj_ind_add_le_one htf (x := z) hy4x4)
            (adj_ind_add_le_one htf (x := z) hy1y4) (adj_ind_add_le_one htf (x := z) hy2y3)
      _ = 4 * Fintype.card V := by simp [mul_comm]
  exact not_le_of_gt hlow hhigh

/-! ### 1. Helly Property, Pach's 3-Coloring Theorem, and Brandt's Dichotomy -/

/-- **Helly property for dense maximal triangle-free graphs.** If `G` is a finite maximal
triangle-free graph with `|V| < 3 * deg v` for every vertex `v`, and every `3`-element
independent set has a common neighbor, then every nonempty independent set has a common
neighbor. -/
theorem exists_common_neighbor_of_isIndepSet_of_forall_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaximalTriangleFree G)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    (h3 : ∀ v₁ v₂ v₃ : V, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ¬ G.Adj v₁ v₂ → ¬ G.Adj v₁ v₃ → ¬ G.Adj v₂ v₃ →
      ∃ x : V, G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x)
    {I : Finset V} (hI : I.Nonempty) (hind : G.IsIndepSet (I : Set V)) :
    ∃ w : V, ∀ y ∈ I, G.Adj w y := by
  classical
  obtain ⟨hmtf_tf, hmtf_nb⟩ := isMaximalTriangleFree_iff.mp hmtf
  suffices h : ∀ k : ℕ, ∀ S : Finset V, S.card = k → S.Nonempty → G.IsIndepSet (S : Set V) →
      ∃ w : V, ∀ y ∈ S, G.Adj w y from h I.card I rfl hI hind
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hSne hSind
    by_cases hk4 : k < 4
    · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by
        have hpos : 0 < k := hcard ▸ Finset.card_pos.mpr hSne
        omega) with rfl | rfl | rfl
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have hpos : 0 < G.degree v := by
          have := hdeg v
          omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
        obtain ⟨w, hw⟩ := hpos
        exact ⟨w, fun y hy ↦ by
          rw [Finset.mem_singleton.mp hy]
          exact ((SimpleGraph.mem_neighborFinset G v w).mp hw).symm⟩
      · obtain ⟨v₁, v₂, h12, rfl⟩ := Finset.card_eq_two.mp hcard
        have hna : ¬ G.Adj v₁ v₂ := hSind (by simp) (by simp) h12
        obtain ⟨w, hw1, hw2⟩ := hmtf_nb v₁ v₂ h12 hna
        exact ⟨w, fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hw1.symm
          · rw [Finset.mem_singleton.mp hy]; exact hw2.symm⟩
      · obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
        have ha12 : ¬ G.Adj v₁ v₂ := hSind (by simp) (by simp) h12
        have ha13 : ¬ G.Adj v₁ v₃ := hSind (by simp) (by simp) h13
        have ha23 : ¬ G.Adj v₂ v₃ := hSind (by simp) (by simp) h23
        obtain ⟨w, hw1, hw2, hw3⟩ := h3 v₁ v₂ v₃ h12 h13 h23 ha12 ha13 ha23
        exact ⟨w, fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hw1.symm
          · exact hw2.symm
          · exact hw3.symm⟩
    · by_contra hno
      push Not at hno
      have : 3 < S.card := by omega
      obtain ⟨v₁, hv1⟩ := hSne
      let S₁ := S.erase v₁
      have hS1_card : 3 ≤ S₁.card := by dsimp [S₁]; rw [Finset.card_erase_of_mem hv1]; omega
      obtain ⟨v₂, hv2_S1⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
      let S₂ := S₁.erase v₂
      have hS2_card : 2 ≤ S₂.card := by dsimp [S₂]; rw [Finset.card_erase_of_mem hv2_S1]; omega
      obtain ⟨v₃, hv3_S2⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
      let S₃ := S₂.erase v₃
      have hS3_card : 1 ≤ S₃.card := by dsimp [S₃]; rw [Finset.card_erase_of_mem hv3_S2]; omega
      obtain ⟨v₄, hv4_S3⟩ := Finset.card_pos.mp (by omega : 0 < S₃.card)
      have hv2 : v₂ ∈ S := Finset.mem_of_mem_erase hv2_S1
      have hv3_S1 : v₃ ∈ S₁ := Finset.mem_of_mem_erase hv3_S2
      have hv3 : v₃ ∈ S := Finset.mem_of_mem_erase hv3_S1
      have hv4_S2 : v₄ ∈ S₂ := Finset.mem_of_mem_erase hv4_S3
      have hv4_S1 : v₄ ∈ S₁ := Finset.mem_of_mem_erase hv4_S2
      have hv4 : v₄ ∈ S := Finset.mem_of_mem_erase hv4_S1
      have h12 : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv2_S1).symm
      have h13 : v₁ ≠ v₃ := (Finset.ne_of_mem_erase hv3_S1).symm
      have h14 : v₁ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S1).symm
      have h23 : v₂ ≠ v₃ := (Finset.ne_of_mem_erase hv3_S2).symm
      have h24 : v₂ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S2).symm
      have h34 : v₃ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S3).symm
      have ha12 : ¬ G.Adj v₁ v₂ := hSind hv1 hv2 h12
      have ha13 : ¬ G.Adj v₁ v₃ := hSind hv1 hv3 h13
      have ha14 : ¬ G.Adj v₁ v₄ := hSind hv1 hv4 h14
      have ha23 : ¬ G.Adj v₂ v₃ := hSind hv2 hv3 h23
      have herase : ∀ v ∈ S, ∃ x : V, (∀ y ∈ S.erase v, G.Adj x y) ∧ ¬ G.Adj x v := by
        intro v hv
        have hc : (S.erase v).card = k - 1 := by rw [Finset.card_erase_of_mem hv, hcard]
        have hne_e : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
        have hind_e : G.IsIndepSet ((S.erase v : Finset V) : Set V) :=
          hSind.mono (Finset.coe_subset.mpr (Finset.erase_subset v S))
        obtain ⟨x, hx⟩ := ih (k - 1) (by omega) (S.erase v) hc hne_e hind_e
        refine ⟨x, hx, fun hxv ↦ ?_⟩
        obtain ⟨y, hy, hnay⟩ := hno x
        by_cases hyv : y = v
        · exact hnay (hyv ▸ hxv)
        · exact hnay (hx y (Finset.mem_erase.mpr ⟨hyv, hy⟩))
      obtain ⟨x₁, hx1, hnx1⟩ := herase v₁ hv1
      obtain ⟨x₂, hx2, hnx2⟩ := herase v₂ hv2
      obtain ⟨x₃, hx3, hnx3⟩ := herase v₃ hv3
      obtain ⟨x₄, hx4, hnx4⟩ := herase v₄ hv4
      have hv1x2 : G.Adj v₁ x₂ := (hx2 v₁ (Finset.mem_erase.mpr ⟨h12, hv1⟩)).symm
      have hv1x3 : G.Adj v₁ x₃ := (hx3 v₁ (Finset.mem_erase.mpr ⟨h13, hv1⟩)).symm
      have hv1x4 : G.Adj v₁ x₄ := (hx4 v₁ (Finset.mem_erase.mpr ⟨h14, hv1⟩)).symm
      have hv2x1 : G.Adj v₂ x₁ := (hx1 v₂ (Finset.mem_erase.mpr ⟨h12.symm, hv2⟩)).symm
      have hv2x3 : G.Adj v₂ x₃ := (hx3 v₂ (Finset.mem_erase.mpr ⟨h23, hv2⟩)).symm
      have hv2x4 : G.Adj v₂ x₄ := (hx4 v₂ (Finset.mem_erase.mpr ⟨h24, hv2⟩)).symm
      have hv3x1 : G.Adj v₃ x₁ := (hx1 v₃ (Finset.mem_erase.mpr ⟨h13.symm, hv3⟩)).symm
      have hv3x2 : G.Adj v₃ x₂ := (hx2 v₃ (Finset.mem_erase.mpr ⟨h23.symm, hv3⟩)).symm
      have hv3x4 : G.Adj v₃ x₄ := (hx4 v₃ (Finset.mem_erase.mpr ⟨h34, hv3⟩)).symm
      have hv4x1 : G.Adj v₄ x₁ := (hx1 v₄ (Finset.mem_erase.mpr ⟨h14.symm, hv4⟩)).symm
      have hv4x2 : G.Adj v₄ x₂ := (hx2 v₄ (Finset.mem_erase.mpr ⟨h24.symm, hv4⟩)).symm
      have hv4x3 : G.Adj v₄ x₃ := (hx3 v₄ (Finset.mem_erase.mpr ⟨h34.symm, hv4⟩)).symm
      have hne_v1x1 : v₁ ≠ x₁ := fun h ↦ ha12 (h ▸ hv2x1.symm)
      have hne_v2x2 : v₂ ≠ x₂ := fun h ↦ ha12 (h ▸ hv1x2)
      have hne_v3x3 : v₃ ≠ x₃ := fun h ↦ ha13 (h ▸ hv1x3)
      have hne_v4x4 : v₄ ≠ x₄ := fun h ↦ ha14 (h ▸ hv1x4)
      obtain ⟨y₁, hy1v1, hy1x1⟩ := hmtf_nb v₁ x₁ hne_v1x1 (fun h ↦ hnx1 h.symm)
      obtain ⟨y₂, hy2v2, hy2x2⟩ := hmtf_nb v₂ x₂ hne_v2x2 (fun h ↦ hnx2 h.symm)
      have hy1_na_v4 : ¬ G.Adj y₁ v₄ := not_adj_of_cliqueFree_three hmtf_tf hy1x1 hv4x1.symm
      have hy1_na_x4 : ¬ G.Adj y₁ x₄ := not_adj_of_cliqueFree_three hmtf_tf hy1v1 hv1x4
      have hy1_ne_v4 : y₁ ≠ v₄ := fun h ↦ ha14 (h ▸ hy1v1)
      have hy1_ne_x4 : y₁ ≠ x₄ := fun h ↦
        not_adj_of_cliqueFree_three hmtf_tf hv2x1 hv2x4 (h ▸ hy1x1)
      obtain ⟨y₄, hy4v4, hy4x4, hy4y1⟩ := h3 v₄ x₄ y₁ hne_v4x4 hy1_ne_v4.symm hy1_ne_x4.symm
        (fun h ↦ hnx4 h.symm) (fun h ↦ hy1_na_v4 h.symm) (fun h ↦ hy1_na_x4 h.symm)
      have hy2_na_v3 : ¬ G.Adj y₂ v₃ := not_adj_of_cliqueFree_three hmtf_tf hy2x2 hv3x2.symm
      have hy2_na_x3 : ¬ G.Adj y₂ x₃ := not_adj_of_cliqueFree_three hmtf_tf hy2v2 hv2x3
      have hy2_ne_v3 : y₂ ≠ v₃ := fun h ↦ ha23 (h ▸ hy2v2)
      have hy2_ne_x3 : y₂ ≠ x₃ := fun h ↦
        not_adj_of_cliqueFree_three hmtf_tf hv1x2 hv1x3 (h ▸ hy2x2)
      obtain ⟨y₃, hy3v3, hy3x3, hy3y2⟩ := h3 v₃ x₃ y₂ hne_v3x3 hy2_ne_v3.symm hy2_ne_x3.symm
        (fun h ↦ hnx3 h.symm) (fun h ↦ hy2_na_v3 h.symm) (fun h ↦ hy2_na_x3 h.symm)
      exact card_four_contradiction hmtf_tf hdeg
        hv1x2 hv1x3 hv1x4 hv2x1 hv2x3 hv2x4 hv3x1 hv3x2 hv3x4 hv4x1 hv4x2 hv4x3
        hy1v1.symm hy1x1.symm hy2v2.symm hy2x2.symm hy3v3.symm hy3x3.symm hy4v4.symm hy4x4.symm
        hy4y1 hy3y2

private lemma colorable_three_of_all_nonadj_twins {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (htwins : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v) :
    G.Colorable 3 := by
  by_cases hedge : ∃ a b : V, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    have hnb : ∀ z, ¬ G.Adj a z → G.Adj b z := fun z hza ↦ by
      by_cases heq : z = a
      · exact heq ▸ hab.symm
      · have hb : b ∈ G.neighborFinset z :=
          (htwins z a heq (fun h ↦ hza h.symm)) ▸ (SimpleGraph.mem_neighborFinset G a b).mpr hab
        exact ((SimpleGraph.mem_neighborFinset G z b).mp hb).symm
    refine ⟨Coloring.mk (fun z ↦ if G.Adj a z then 0 else 1) fun {z₁ z₂} hz ↦ ?_⟩
    split_ifs with h1 h2 h2
    · exact (not_adj_of_cliqueFree_three htf h1 h2 hz).elim
    · decide
    · decide
    · exact (not_adj_of_cliqueFree_three htf (hnb z₁ h1) (hnb z₂ h2) hz).elim
  · push Not at hedge
    exact ⟨Coloring.mk (fun _ ↦ 0) fun {z₁ z₂} hz ↦ (hedge z₁ z₂ hz).elim⟩

private lemma neighborFinset_eq_of_subset_of_pach {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hpach : ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      ∃ w : V, ∀ y ∈ I, G.Adj w y)
    {a b : V} (hsub : G.neighborFinset a ⊆ G.neighborFinset b) :
    G.neighborFinset a = G.neighborFinset b := by
  classical
  apply Finset.Subset.antisymm hsub
  intro y hy
  by_contra hya
  have hyb : G.Adj b y := (SimpleGraph.mem_neighborFinset G b y).mp hy
  have hnay : ¬ G.Adj a y := fun h ↦ hya ((SimpleGraph.mem_neighborFinset G a y).mpr h)
  have hind_ay : G.IsIndepSet (({a, y} : Finset V) : Set V) := by
    intro s hs t ht hst
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hst rfl).elim
    · exact hnay
    · exact fun h ↦ hnay h.symm
    · exact (hst rfl).elim
  obtain ⟨w, hw⟩ := hpach {a, y} (by simp) hind_ay
  have hwa : G.Adj a w := (hw a (by simp)).symm
  have hwy : G.Adj w y := hw y (by simp)
  have hwb : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp
    (hsub ((SimpleGraph.mem_neighborFinset G a w).mpr hwa))
  exact not_adj_of_cliqueFree_three htf hwb hyb hwy

/-- **Pach's `3`-coloring theorem.** Every finite triangle-free graph in which every nonempty
independent set has a common neighbor is `3`-colorable. -/
theorem colorable_three_of_forall_isIndepSet_exists_common_neighbor {V : Type*} [Finite V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3)
    (hpach : ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      ∃ w : V, ∀ y ∈ I, G.Adj w y) : G.Colorable 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases htwins : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v
  · exact colorable_three_of_all_nonadj_twins htf htwins
  · push Not at htwins
    let P : Finset (V × V) := Finset.univ.filter fun p ↦
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.neighborFinset p.1 ≠ G.neighborFinset p.2
    have hPne : P.Nonempty := by
      obtain ⟨u, v, huv, hna, hneq⟩ := htwins
      exact ⟨(u, v), by simp [P, huv, hna, hneq]⟩
    obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
      Finset.exists_max_image P (fun p ↦ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) hPne
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
    obtain ⟨huv_ne, huv_na, huv_nb⟩ := huv_mem
    have hsub_eq : ∀ a b : V, G.neighborFinset a ⊆ G.neighborFinset b →
        G.neighborFinset a = G.neighborFinset b :=
      fun _ _ hsub ↦ neighborFinset_eq_of_subset_of_pach htf hpach hsub
    have hA_ne : (G.neighborFinset u \ G.neighborFinset v).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact huv_nb (hsub_eq u v h)
    have hB_ne : (G.neighborFinset v \ G.neighborFinset u).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact huv_nb (hsub_eq v u h).symm
    have hAB : ∀ x ∈ G.neighborFinset u \ G.neighborFinset v,
        ∀ y ∈ G.neighborFinset v \ G.neighborFinset u, G.Adj x y := by
      intro x hx y hy
      by_contra hxy
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
      let I : Finset V := insert x (insert y (G.neighborFinset u ∩ G.neighborFinset v))
      have hI_ind : G.IsIndepSet (I : Set V) := by
        intro s hs t ht hst
        simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset] at hs ht
        rcases hs with rfl | rfl | ⟨hsu, hsv⟩ <;> rcases ht with rfl | rfl | ⟨htu, htv⟩
        · exact (hst rfl).elim
        · exact hxy
        · exact not_adj_of_cliqueFree_three htf hx.1 htu
        · exact fun h ↦ hxy h.symm
        · exact (hst rfl).elim
        · exact not_adj_of_cliqueFree_three htf hy.1 htv
        · exact not_adj_of_cliqueFree_three htf hsu hx.1
        · exact not_adj_of_cliqueFree_three htf hsv hy.1
        · exact not_adj_of_cliqueFree_three htf hsu htu
      obtain ⟨w, hw⟩ := hpach I (Finset.insert_nonempty x _) hI_ind
      have hwx : G.Adj w x := hw x (Finset.mem_insert_self x _)
      have hwy : G.Adj w y := hw y (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
      have huw_na : ¬ G.Adj u w := not_adj_of_cliqueFree_three htf hx.1.symm hwx.symm
      have huw_ne : u ≠ w := fun h ↦ hy.2 (h ▸ hwy)
      have huw_nb : G.neighborFinset u ≠ G.neighborFinset w := fun h ↦
        hy.2 ((SimpleGraph.mem_neighborFinset G u y).mp
          (h ▸ (SimpleGraph.mem_neighborFinset G w y).mpr hwy))
      have huw_P : (u, w) ∈ P := by simp [P, huw_ne, huw_na, huw_nb]
      have hle := huv_max (u, w) huw_P
      have hsub_uw : insert x (G.neighborFinset u ∩ G.neighborFinset v) ⊆
          G.neighborFinset u ∩ G.neighborFinset w := by
        intro t ht
        rcases Finset.mem_insert.mp ht with htx | ht
        · rw [htx]
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hx.1,
            (SimpleGraph.mem_neighborFinset G w x).mpr hwx⟩
        · have htu : t ∈ G.neighborFinset u := (Finset.mem_inter.mp ht).1
          have htw : G.Adj w t := hw t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
          exact Finset.mem_inter.mpr ⟨htu, (SimpleGraph.mem_neighborFinset G w t).mpr htw⟩
      have hx_not : x ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h ↦
        hx.2 ((SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_inter.mp h).2)
      have hlt : (G.neighborFinset u ∩ G.neighborFinset v).card <
          (G.neighborFinset u ∩ G.neighborFinset w).card := by
        calc (G.neighborFinset u ∩ G.neighborFinset v).card
            < (insert x (G.neighborFinset u ∩ G.neighborFinset v)).card := by
                rw [Finset.card_insert_of_notMem hx_not]; omega
          _ ≤ (G.neighborFinset u ∩ G.neighborFinset w).card := Finset.card_le_card hsub_uw
      dsimp only at hle
      omega
    obtain ⟨x, hx⟩ := hA_ne
    obtain ⟨y, hy⟩ := hB_ne
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
    have hrem : ∀ z : V, ¬ G.Adj x z → ¬ G.Adj y z → G.Adj u z := by
      intro z hxz hyz
      by_contra huz
      have hvz : ¬ G.Adj v z := fun h ↦
        hxz (hAB x (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hx.1,
          fun h2 ↦ hx.2 ((SimpleGraph.mem_neighborFinset G v x).mp h2)⟩)
          z (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v z).mpr h,
          fun h2 ↦ huz ((SimpleGraph.mem_neighborFinset G u z).mp h2)⟩))
      have hind1 : G.IsIndepSet (({u, y, z} : Finset V) : Set V) := by
        intro s hs t ht hst
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        all_goals first
          | exact (hst rfl).elim | exact hy.2 | exact fun h ↦ hy.2 h.symm
          | exact huz | exact fun h ↦ huz h.symm | exact hyz | exact fun h ↦ hyz h.symm
      obtain ⟨w₁, hw1⟩ := hpach {u, y, z} (by simp) hind1
      have hw1u : G.Adj u w₁ := (hw1 u (by simp)).symm
      have hw1y : G.Adj w₁ y := hw1 y (by simp)
      have hw1z : G.Adj w₁ z := hw1 z (by simp)
      have hw1v : ¬ G.Adj v w₁ := not_adj_of_cliqueFree_three htf hy.1.symm hw1y.symm
      have hind2 : G.IsIndepSet (({v, x, z} : Finset V) : Set V) := by
        intro s hs t ht hst
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        all_goals first
          | exact (hst rfl).elim | exact hx.2 | exact fun h ↦ hx.2 h.symm
          | exact hvz | exact fun h ↦ hvz h.symm | exact hxz | exact fun h ↦ hxz h.symm
      obtain ⟨w₂, hw2⟩ := hpach {v, x, z} (by simp) hind2
      have hw2v : G.Adj v w₂ := (hw2 v (by simp)).symm
      have hw2x : G.Adj w₂ x := hw2 x (by simp)
      have hw2z : G.Adj w₂ z := hw2 z (by simp)
      have hw2u : ¬ G.Adj u w₂ := not_adj_of_cliqueFree_three htf hx.1.symm hw2x.symm
      have hw12 : G.Adj w₁ w₂ :=
        hAB w₁ (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₁).mpr hw1u,
          fun h ↦ hw1v ((SimpleGraph.mem_neighborFinset G v w₁).mp h)⟩)
          w₂ (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v w₂).mpr hw2v,
          fun h ↦ hw2u ((SimpleGraph.mem_neighborFinset G u w₂).mp h)⟩)
      exact not_adj_of_cliqueFree_three htf hw1z.symm hw2z.symm hw12
    refine ⟨Coloring.mk (fun z ↦ if G.Adj x z then 0 else if G.Adj y z then 1 else 2) ?_⟩
    intro z₁ z₂ hz
    by_cases hx1 : G.Adj x z₁ <;> by_cases hx2 : G.Adj x z₂ <;>
      by_cases hy1 : G.Adj y z₁ <;> by_cases hy2 : G.Adj y z₂ <;>
      simp only [hx1, hx2, hy1, hy2, ↓reduceIte]
    all_goals first
      | decide
      | exact (not_adj_of_cliqueFree_three htf hx1 hx2 hz).elim
      | exact (not_adj_of_cliqueFree_three htf hy1 hy2 hz).elim
      | exact (not_adj_of_cliqueFree_three htf (hrem z₁ hx1 hy1) (hrem z₂ hx2 hy2) hz).elim

/-- **Brandt's dichotomy theorem.** Every finite maximal triangle-free graph `G` with
`|V| < 3 * deg v` for every vertex `v` is either `3`-colorable or admits a homomorphism from the
$11$-vertex Grötzsch graph `SimpleGraph.grotzschGraph`. -/
theorem colorable_three_or_nonempty_hom_grotzschGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaximalTriangleFree G)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v) :
    G.Colorable 3 ∨ Nonempty (grotzschGraph →g G) := by
  by_cases h3 : ∀ v₁ v₂ v₃ : V, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ¬ G.Adj v₁ v₂ → ¬ G.Adj v₁ v₃ → ¬ G.Adj v₂ v₃ →
      ∃ x : V, G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x
  · refine Or.inl (colorable_three_of_forall_isIndepSet_exists_common_neighbor
      (isMaximalTriangleFree_iff.mp hmtf).1 ?_)
    intro I hI hind
    exact exists_common_neighbor_of_isIndepSet_of_forall_three hmtf hdeg h3 hI hind
  · push Not at h3
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, ha12, ha13, ha23, hno⟩ := h3
    exact Or.inr (exists_hom_grotzschGraph_of_no_common_neighbor_three hmtf hdeg
      h12 h13 h23 ha12 ha13 ha23 fun x ⟨h1, h2, h3⟩ ↦ hno x h1 h2 h3)

/-! ### 2. Jin's Theorem (1995) and Sharpness -/

/-- **Jin's theorem (1995), per-vertex integer degree form.** Every finite triangle-free graph `G`
satisfying `10 * |V| < 29 * G.degree v` for every vertex `v` is `3`-colorable. -/
theorem colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 10 * Fintype.card V < 29 * G.degree v) : G.Colorable 3 := by
  classical
  obtain ⟨G', hle, hmtf⟩ := exists_maximal_cliqueFree_three_le htf
  have hdeg' : ∀ v : V, 10 * Fintype.card V < 29 * G'.degree v := fun v ↦ by
    have hle_deg : G.degree v ≤ G'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (SimpleGraph.mem_neighborFinset G' v w).mpr
          (hle ((SimpleGraph.mem_neighborFinset G v w).mp hw))
    have := hdeg v
    omega
  have hdeg3 : ∀ v : V, Fintype.card V < 3 * G'.degree v := fun v ↦ by
    have := hdeg' v
    omega
  rcases colorable_three_or_nonempty_hom_grotzschGraph hmtf hdeg3 with hcol | hhom
  · exact hcol.mono_left hle
  · obtain ⟨φ⟩ := hhom
    exact ((isEmpty_hom_grotzschGraph_of_ten_mul_card_lt_twentyNine_mul_degree
      (isMaximalTriangleFree_iff.mp hmtf).1 hdeg').false φ).elim

/-- **Jin's theorem (1995), integer minimum-degree form.** Every finite triangle-free graph `G`
satisfying `10 * |V| < 29 * G.minDegree` is `3`-colorable. -/
theorem colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : 10 * Fintype.card V < 29 * G.minDegree) : G.Colorable 3 :=
  colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_degree htf fun v ↦
    lt_of_lt_of_le hdeg (Nat.mul_le_mul_left 29 (G.minDegree_le_degree v))

/-- **Jin's theorem (1995), chromatic-number integer form.** Every finite triangle-free graph `G`
satisfying `10 * |V| < 29 * G.minDegree` has chromatic number at most `3`. -/
theorem chromaticNumber_le_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : 10 * Fintype.card V < 29 * G.minDegree) : G.chromaticNumber ≤ 3 :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree htf hdeg)

/-- **Jin's theorem (1995), real minimum-degree form.** Every finite triangle-free graph `G`
satisfying `(10 : ℝ) * |V| / 29 < G.minDegree` is `3`-colorable. -/
theorem colorable_three_of_cliqueFree_three_of_minDegree_gt_ten_div_twentyNine
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : (10 : ℝ) * Fintype.card V / 29 < G.minDegree) : G.Colorable 3 := by
  apply colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree htf
  have hreal : ((10 * Fintype.card V : ℕ) : ℝ) < ((29 * G.minDegree : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- **Jin's theorem (1995), chromatic-number real form.** Every finite triangle-free graph `G`
satisfying `(10 : ℝ) * |V| / 29 < G.minDegree` has chromatic number at most `3`. -/
theorem chromaticNumber_le_three_of_cliqueFree_three_of_minDegree_gt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : (10 : ℝ) * Fintype.card V / 29 < G.minDegree) : G.chromaticNumber ≤ 3 :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_three_of_cliqueFree_three_of_minDegree_gt_ten_div_twentyNine htf hdeg)

/-- **Contrapositive of Jin's theorem.** Every non-`3`-colorable finite triangle-free graph `G`
satisfies `29 * G.minDegree ≤ 10 * |V|`. -/
theorem twentyNine_mul_minDegree_le_ten_mul_card_of_not_colorable_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hnc : ¬ G.Colorable 3) :
    29 * G.minDegree ≤ 10 * Fintype.card V := by
  by_contra h
  push Not at h
  exact hnc (colorable_three_of_cliqueFree_three_of_ten_mul_lt_twentyNine_mul_minDegree htf h)

private theorem exists_sharp_jin_witness :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      11 ≤ Fintype.card V ∧ G.CliqueFree 3 ∧
        10 * Fintype.card V = 29 * G.minDegree ∧ ¬ G.Colorable 3 :=
  ⟨Fin 29, inferInstance, weightedGrotzschGraph, inferInstance,
    by decide, cliqueFree_three_weightedGrotzschGraph,
    by simp [minDegree_weightedGrotzschGraph],
    not_colorable_three_weightedGrotzschGraph⟩

end PaperLib.SimpleGraph
