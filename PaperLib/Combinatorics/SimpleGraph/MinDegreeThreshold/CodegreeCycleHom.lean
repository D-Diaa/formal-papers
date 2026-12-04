module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Second-Order Non-Edge Codegree Threshold for Five-Cycle Homomorphisms

Proves the Wang–Yang–Zhao second-order non-edge codegree `C_5`-homomorphism theorem
unconditionally under standard Lean axioms: if `G` is a finite `K_3`-free simple graph on vertex
type `V` such that every pair of distinct non-adjacent vertices has strictly more than `⌊|V| / 8⌋`
common neighbors, then `G` admits a graph homomorphism into `cycleGraph 5`.

## Main results

- `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_commonNeighbors_gt`: every finite
  triangle-free simple graph `G` in which every distinct non-adjacent pair has strictly more than
  `Fintype.card V / 8` common neighbors admits a homomorphism `G →g cycleGraph 5`.

## Implementation notes

1. If `G` is `2`-colorable, composing a `2`-coloring with an edge inclusion into `cycleGraph 5`
   yields `G →g cycleGraph 5`.
2. Otherwise `G` is non-bipartite and every distinct non-adjacent pair has a common neighbor, so a
   shortest odd closed walk in `G` has length `5` and gives an induced `C : cycleGraph 5 ↪g G`.
3. Partition `V` by neighborhood intersection with `C` into `A_i = N(C(i - 1)) ∩ N(C(i + 1))`,
   `B_i = {w | N(w) ∩ C = {C i}}`, and `D = {w | N(w) ∩ C = ∅}`; each `|A_i| > |V| / 8`.
4. Show `D = ∅`: up to cyclic rotation of `C`, `{k : Fin 5 | (N(x) ∩ A_k).Nonempty}` falls into
   eight canonical cases on `Fin 5`, each contradicting `|V|` via non-edge codegree lower bounds.
5. Show no `x ∈ B_i` has neighbors in both `A_{i + 2}` and `A_{i + 3}` (Andrásfai `Γ_3`
   obstruction), since eight pairwise disjoint common-neighborhood sets would exceed `|V|`.
6. Prove no edge joins `B_i⁻` to `B_{i + 1}⁺` and every edge between `B_i` and `B_{i + 2}` runs
   from `B_i⁻` to `B_{i + 2}⁺`, so `A_i ↦ i`, `B_i⁻ ↦ i - 1`, and `B_i \ B_i⁻ ↦ i + 1` is a
   homomorphism `G →g cycleGraph 5`.

## References

* J. Wang, W. Yang, and F. Zhao, *Triangle-free graphs with large minimum common degree* (2024),
  Theorem 1.2, arXiv:2408.05547.
* [R. Häggkvist, *Odd cycles of specified length in non-bipartite graphs*][haggkvist_1982] (1982),
  North-Holland Mathematics Studies 62, 89-99, doi:10.1016/S0304-0208(08)73552-7.
* [B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*][andrasfai_erdos_sos_1974] (1974), Discrete Mathematics
  8(3), 205-218, doi:10.1016/0012-365X(74)90133-2.
-/

public section

namespace PaperLib

open SimpleGraph

namespace SimpleGraph

open scoped Finset

section CycleFiveHelpers

private lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma add_lt_mul8 {a b x y : ℕ} (h1 : a < 8 * x) (h2 : b < 8 * y) :
    a + b < 8 * (x + y) := by
  rw [mul_add]; exact Nat.add_lt_add h1 h2

private lemma mul2_lt_mul8 {a x : ℕ} (h : a < 8 * x) : a + a < 8 * (2 * x) := by
  rw [two_mul, mul_add]; exact Nat.add_lt_add h h

private lemma absurd_eight_lt {N x1 x2 x3 x4 x5 x6 x7 x8 : ℕ}
    (h1 : N < 8 * x1) (h2 : N < 8 * x2) (h3 : N < 8 * x3) (h4 : N < 8 * x4)
    (h5 : N < 8 * x5) (h6 : N < 8 * x6) (h7 : N < 8 * x7) (h8 : N < 8 * x8)
    (hsum : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ N) : False := by
  have h := add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8
    (add_lt_mul8 (add_lt_mul8 h1 h2) h3) h4) h5) h6) h7) h8
  have hlt := lt_of_lt_of_le h (Nat.mul_le_mul_left 8 hsum)
  clear h h1 h2 h3 h4 h5 h6 h7 h8 hsum; omega

private lemma add_five_lt_eight {N x0 x1 x2 x3 x4 : ℕ}
    (h0 : N < 8 * x0) (h1 : N < 8 * x1) (h2 : N < 8 * x2) (h3 : N < 8 * x3) (h4 : N < 8 * x4) :
    5 * N < 8 * (x0 + x1 + x2 + x3 + x4) := by
  have h := add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8 h0 h1) h2) h3) h4
  have h5 : 5 * N = N + N + N + N + N := by clear h h0 h1 h2 h3 h4; omega
  rwa [h5]

private lemma absurd_five_sum_lt {N sA sAb sB sBb db : ℕ}
    (hD : 5 * N < 8 * (2 * sA + sB)) (hL : 5 * N < 8 * (sAb + sBb))
    (hA : 5 * N < 8 * (sA + sAb)) (hC : 5 * N < 8 * (sBb + 5 * db))
    (htot : sA + sAb + sB + sBb + db ≤ N) : False := by
  have h := add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (mul2_lt_mul8 hD)
    (mul2_lt_mul8 (mul2_lt_mul8 hL))) hA) hC
  have hle : 2 * (2 * sA + sB) + 2 * (2 * (sAb + sBb)) + (sA + sAb) + (sBb + 5 * db) ≤ 5 * N := by
    clear h hD hL hA hC; omega
  have hlt := lt_of_lt_of_le h (Nat.mul_le_mul_left 8 hle)
  clear h hle hD hL hA hC htot; omega

private lemma absurd_seventeen_lt {N y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℕ}
    (h1 : N < 8 * y1) (h2 : N < 8 * y2) (h3 : N < 8 * y3) (h4 : N < 8 * y4)
    (h5 : N < 8 * y5) (h6 : N < 8 * y6) (h7 : N < 8 * y7) (h8 : N < 8 * y8)
    (h9 : N < 8 * y9) (h10 : N < 8 * y10) (h11 : N < 8 * y11)
    (hle : 2 * y1 + 2 * y2 + y3 + y4 + y5 + 2 * y6 + y7 + 2 * y8 + 2 * y9 + y10 + 2 * y11 ≤
      2 * N) : False := by
  have h := add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8
    (add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8 (add_lt_mul8
      (mul2_lt_mul8 h1) (mul2_lt_mul8 h2)) h3) h4) h5) (mul2_lt_mul8 h6))
    h7) (mul2_lt_mul8 h8)) (mul2_lt_mul8 h9)) h10) (mul2_lt_mul8 h11)
  have hlt := lt_of_lt_of_le h (Nat.mul_le_mul_left 8 hle)
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hle; omega

private lemma cycleFive_adj_iff (i j : Fin 5) :
    (cycleGraph 5).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  simp only [cycleGraph_adj]

private lemma cycleFive_adj_iff_sub (i j : Fin 5) :
    (cycleGraph 5).Adj i j ↔ j - i = 1 ∨ j - i = 4 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleFive_adj_add_one (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  rw [cycleFive_adj_iff_sub, add_sub_cancel_left]; exact Or.inl rfl

private lemma cycleFive_adj_sub_one (i : Fin 5) : (cycleGraph 5).Adj i (i - 1) := by
  rw [cycleFive_adj_iff, sub_sub_cancel]; exact Or.inl rfl

private lemma cycleFive_not_adj_add_three (i : Fin 5) : ¬ (cycleGraph 5).Adj i (i + 3) := by
  rw [cycleFive_adj_iff_sub, add_sub_cancel_left]; decide

private lemma cycleFive_adj_cases {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    j = i + 1 ∨ j = i - 1 := by
  rw [cycleFive_adj_iff] at h
  rcases h with h1 | h2
  · right; exact eq_sub_of_add_eq (by rw [add_comm, ← h1, sub_add_cancel])
  · left; exact (eq_add_of_sub_eq h2).trans (add_comm 1 i)

private def cycleFiveShift (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := i + k
  invFun i := i - k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_fn_mk, cycleFive_adj_iff, add_sub_add_right_eq_sub]

private def cycleFiveReflect : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_fn_mk, cycleFive_adj_iff, neg_sub_neg, or_comm]

private lemma comp_shift_apply {V : Type*} {G : SimpleGraph V}
    (C : cycleGraph 5 ↪g G) (k i : Fin 5) :
    (C.comp (cycleFiveShift k).toEmbedding) i = C (i + k) := rfl

private lemma comp_reflect_apply {V : Type*} {G : SimpleGraph V}
    (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    (C.comp cycleFiveReflect.toEmbedding) i = C (-i) := rfl

private lemma fin5_pred_shift_canonical (p : Fin 5 → Bool) :
    ∃ k : Fin 5,
      let q : Fin 5 → Bool := fun j ↦ p (j + k)
      (q 0 = false ∧ q 1 = false ∧ q 2 = false ∧ q 3 = false ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = false ∧ q 2 = false ∧ q 3 = false ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = true ∧ q 2 = false ∧ q 3 = false ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = false ∧ q 2 = true ∧ q 3 = false ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = true ∧ q 2 = true ∧ q 3 = false ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = true ∧ q 2 = false ∧ q 3 = true ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = true ∧ q 2 = true ∧ q 3 = true ∧ q 4 = false) ∨
      (q 0 = true ∧ q 1 = true ∧ q 2 = true ∧ q 3 = true ∧ q 4 = true) := by
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;> cases h4 : p 4
  · exact ⟨0, Or.inl ⟨h0, h1, h2, h3, h4⟩⟩
  · exact ⟨4, Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩)⟩
  · exact ⟨3, Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩)⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩))⟩
  · exact ⟨2, Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩)⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩)))⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩))⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩))))⟩
  · exact ⟨1, Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩)⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩)))⟩
  · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩)))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩)))))⟩
  · exact ⟨1, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩))⟩
  · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩)))))⟩
  · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩))))⟩
  · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h0⟩))))))⟩
  · exact ⟨0, Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩)))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)))⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩)))))⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩)))))⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h4, h0, h1⟩))))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩))⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)))))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h0, h1, h2⟩))))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩))))⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h0, h1, h2, h3⟩))))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩))))))⟩
  · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4⟩))))))⟩

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) :
    ¬ G.Adj b c := by
  classical
  intro hbc
  refine hcf ({a, b, c} : Finset V) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [G.ne_of_adj hbc]
    · simp [G.ne_of_adj hab, G.ne_of_adj hac]

end CycleFiveHelpers

section Partition

private def cA {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (i : Fin 5) : Finset V :=
  G.neighborFinset (C (i - 1)) ∩ G.neighborFinset (C (i + 1))

private def cB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (i : Fin 5) : Finset V :=
  Finset.univ.filter fun w ↦ G.Adj w (C i) ∧ ∀ j : Fin 5, G.Adj w (C j) → j = i

private def cD {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) : Finset V :=
  Finset.univ.filter fun w ↦ ∀ j : Fin 5, ¬ G.Adj w (C j)

private lemma mem_cA {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : cycleGraph 5 ↪g G} {i : Fin 5} {w : V} :
    w ∈ cA G C i ↔ G.Adj w (C (i - 1)) ∧ G.Adj w (C (i + 1)) := by
  simp [cA, G.adj_comm]

private lemma mem_cB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : cycleGraph 5 ↪g G} {i : Fin 5} {w : V} :
    w ∈ cB G C i ↔ G.Adj w (C i) ∧ ∀ j : Fin 5, G.Adj w (C j) → j = i := by
  simp [cB]

private lemma mem_cD {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : cycleGraph 5 ↪g G} {w : V} :
    w ∈ cD G C ↔ ∀ j : Fin 5, ¬ G.Adj w (C j) := by
  simp [cD]

private lemma not_adj_of_mem_cA {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {C : cycleGraph 5 ↪g G} {i j : Fin 5} {w : V}
    (hw : w ∈ cA G C i) (h1 : j ≠ i - 1) (h2 : j ≠ i + 1) : ¬ G.Adj w (C j) := by
  obtain ⟨hm, hp⟩ := mem_cA.mp hw
  have hstep : (cycleGraph 5).Adj (i - 1) j ∨ (cycleGraph 5).Adj (i + 1) j := by
    revert h1 h2; fin_cases i <;> fin_cases j <;> decide
  rcases hstep with hadj | hadj
  · exact fun hwj ↦ not_adj_of_cliqueFree_three hcf hm hwj (C.map_rel_iff.mpr hadj)
  · exact fun hwj ↦ not_adj_of_cliqueFree_three hcf hp hwj (C.map_rel_iff.mpr hadj)

private lemma mem_cA_self {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : cycleGraph 5 ↪g G) (i : Fin 5) : C i ∈ cA G C i :=
  mem_cA.mpr ⟨C.map_rel_iff.mpr (cycleFive_adj_sub_one i),
    C.map_rel_iff.mpr (cycleFive_adj_add_one i)⟩

private lemma disjoint_cA_cA {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (C : cycleGraph 5 ↪g G) {i j : Fin 5}
    (hij : i ≠ j) : Disjoint (cA G C i) (cA G C j) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  obtain ⟨hm, hp⟩ := mem_cA.mp hwj
  have hcheck : ∀ d : Fin 5, d ≠ 0 →
      (d - 1 ≠ 4 ∧ d - 1 ≠ 1) ∨ (d + 1 ≠ 4 ∧ d + 1 ≠ 1) := by
    intro d hd
    rcases fin5_cases d with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hd
    · left; decide
    · right; decide
    · left; decide
    · right; decide
  have hne0 : j - i ≠ 0 := fun h ↦ hij (sub_eq_zero.mp h).symm
  have hne_sub : ∀ {a : Fin 5}, a - i ≠ 4 → a ≠ i - 1 := fun h1 h2 ↦
    h1 (by rw [h2, sub_sub_cancel_left]; decide)
  have hne_add : ∀ {a : Fin 5}, a - i ≠ 1 → a ≠ i + 1 := fun h1 h2 ↦
    h1 (by rw [h2, add_sub_cancel_left])
  rcases hcheck (j - i) hne0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← sub_right_comm] at h1 h2
    exact not_adj_of_mem_cA hcf hwi (hne_sub h1) (hne_add h2) hm
  · rw [← add_sub_right_comm] at h1 h2
    exact not_adj_of_mem_cA hcf hwi (hne_sub h1) (hne_add h2) hp

private lemma disjoint_cB_cB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (cB G C i) (cB G C j) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  exact hij ((mem_cB.mp hwi).2 j (mem_cB.mp hwj).1).symm

private lemma disjoint_cA_cB {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : cycleGraph 5 ↪g G) (i j : Fin 5) :
    Disjoint (cA G C i) (cB G C j) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  obtain ⟨hm, hp⟩ := mem_cA.mp hwi
  obtain ⟨_, huniq⟩ := mem_cB.mp hwj
  have h1 := huniq (i - 1) hm
  have h2 := huniq (i + 1) hp
  have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  exact hne (h1.trans h2.symm)

private lemma disjoint_cA_cD {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    Disjoint (cA G C i) (cD G C) := by
  rw [Finset.disjoint_left]
  intro w hwi hwd
  exact (mem_cD.mp hwd) (i - 1) (mem_cA.mp hwi).1

private lemma disjoint_cB_cD {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    Disjoint (cB G C i) (cD G C) := by
  rw [Finset.disjoint_left]
  intro w hwi hwd
  exact (mem_cD.mp hwd) i (mem_cB.mp hwi).1

private lemma mem_partition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (C : cycleGraph 5 ↪g G) (w : V) :
    (∃ i : Fin 5, w ∈ cA G C i) ∨ (∃ i : Fin 5, w ∈ cB G C i) ∨ w ∈ cD G C := by
  by_cases hd : ∀ j : Fin 5, ¬ G.Adj w (C j)
  · exact Or.inr (Or.inr (mem_cD.mpr hd))
  · push Not at hd
    obtain ⟨j, hj⟩ := hd
    by_cases hun : ∀ k : Fin 5, G.Adj w (C k) → k = j
    · exact Or.inr (Or.inl ⟨j, mem_cB.mpr ⟨hj, hun⟩⟩)
    · push Not at hun
      obtain ⟨k, hk, hkj⟩ := hun
      have hnadj : ¬ (cycleGraph 5).Adj j k := fun h ↦
        not_adj_of_cliqueFree_three hcf hj hk (C.map_rel_iff.mpr h)
      rw [cycleFive_adj_iff_sub] at hnadj
      rcases fin5_cases (k - j) with h | h | h | h | h
      · exact (hkj (sub_eq_zero.mp h)).elim
      · exact (hnadj (Or.inl h)).elim
      · refine Or.inl ⟨j + 1, mem_cA.mpr ⟨by rwa [add_sub_cancel_right], ?_⟩⟩
        have hk2 : k = j + 1 + 1 := by
          rw [add_assoc]; exact (eq_add_of_sub_eq h).trans (add_comm 2 j)
        rwa [← hk2]
      · refine Or.inl ⟨j - 1, mem_cA.mpr ⟨?_, by rwa [sub_add_cancel]⟩⟩
        have hk3 : k = j - 1 - 1 := by
          rw [sub_sub, show (1 : Fin 5) + 1 = 2 by rfl, sub_eq_add_neg,
            show -(2 : Fin 5) = 3 by rfl]
          exact (eq_add_of_sub_eq h).trans (add_comm 3 j)
        rwa [← hk3]
      · exact (hnadj (Or.inr h)).elim

private lemma card_partition_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (C : cycleGraph 5 ↪g G) :
    (∑ i : Fin 5, #(cA G C i)) + (∑ i : Fin 5, #(cB G C i)) + #(cD G C) = Fintype.card V := by
  let U_A : Finset V := Finset.univ.biUnion (cA G C)
  let U_B : Finset V := Finset.univ.biUnion (cB G C)
  have hA : #U_A = ∑ i : Fin 5, #(cA G C i) :=
    Finset.card_biUnion fun i _ j _ hij ↦ disjoint_cA_cA hcf C hij
  have hB : #U_B = ∑ i : Fin 5, #(cB G C i) :=
    Finset.card_biUnion fun i _ j _ hij ↦ disjoint_cB_cB C hij
  have hAB : Disjoint U_A U_B := by
    rw [Finset.disjoint_biUnion_left]
    intro i _
    refine Disjoint.symm ?_
    rw [Finset.disjoint_biUnion_left]
    exact fun j _ ↦ (disjoint_cA_cB C i j).symm
  have hABD : Disjoint (U_A ∪ U_B) (cD G C) := Finset.disjoint_union_left.mpr
    ⟨by rw [Finset.disjoint_biUnion_left]; exact fun i _ ↦ disjoint_cA_cD C i,
      by rw [Finset.disjoint_biUnion_left]; exact fun i _ ↦ disjoint_cB_cD C i⟩
  have huniv : U_A ∪ U_B ∪ cD G C = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, U_A, U_B]
    rcases mem_partition hcf C w with ⟨i, hi⟩ | ⟨i, hi⟩ | hd
    · exact Or.inl (Or.inl ⟨i, hi⟩)
    · exact Or.inl (Or.inr ⟨i, hi⟩)
    · exact Or.inr hd
  rw [← hA, ← hB, ← Finset.card_union_of_disjoint hAB,
    ← Finset.card_union_of_disjoint hABD, huniv, Finset.card_univ]

private lemma neighborFinset_cycle_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.neighborFinset (C i) = cA G C (i - 1) ∪ cA G C (i + 1) ∪ cB G C i := by
  ext w
  simp only [G.mem_neighborFinset, Finset.mem_union, G.adj_comm (C i) w]
  constructor
  · intro hw
    rcases mem_partition hcf C w with ⟨j, hj⟩ | ⟨j, hj⟩ | hd
    · have hji : j = i - 1 ∨ j = i + 1 := by
        by_contra hne
        push Not at hne
        have h1 : i ≠ j - 1 := fun h ↦ hne.2 (by rw [h, sub_add_cancel])
        have h2 : i ≠ j + 1 := fun h ↦ hne.1 (by rw [h, add_sub_cancel_right])
        exact not_adj_of_mem_cA hcf hj h1 h2 hw
      rcases hji with rfl | rfl
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
    · have hji : j = i := ((mem_cB.mp hj).2 i hw).symm
      subst hji
      exact Or.inr hj
    · exact absurd hw ((mem_cD.mp hd) i)
  · rintro ((h | h) | h)
    · have h1 := (mem_cA.mp h).2; rwa [sub_add_cancel] at h1
    · have h1 := (mem_cA.mp h).1; rwa [add_sub_cancel_right] at h1
    · exact (mem_cB.mp h).1

private abbrev CodegGt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    Fintype.card V / 8 < #(G.neighborFinset u ∩ G.neighborFinset v)

private lemma card_lt_eight_mul_common {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcodeg : CodegGt G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    Fintype.card V < 8 * #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have h := hcodeg u v hne hnadj; omega

private lemma card_lt_eight_mul_cA {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcodeg : CodegGt G) (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    Fintype.card V < 8 * #(cA G C i) := by
  have hsub : (i + 1) - (i - 1) = (2 : Fin 5) := by
    rw [add_sub_sub_cancel, show (1 : Fin 5) + 1 = 2 by rfl]
  have hne : C (i - 1) ≠ C (i + 1) := fun h ↦ by
    have heq := sub_eq_zero.mpr (C.injective h).symm
    rw [hsub] at heq; exact absurd heq (by decide)
  have hnadj : ¬ G.Adj (C (i - 1)) (C (i + 1)) := by
    rw [C.map_rel_iff, cycleFive_adj_iff_sub, hsub]; decide
  exact card_lt_eight_mul_common hcodeg hne hnadj

private lemma cA_comp_shift {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : cycleGraph 5 ↪g G) (k i : Fin 5) :
    cA G (C.comp (cycleFiveShift k).toEmbedding) i = cA G C (i + k) := by
  ext w
  simp only [mem_cA, comp_shift_apply, sub_add_eq_add_sub, add_right_comm]

private lemma cB_comp_shift {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (k i : Fin 5) :
    cB G (C.comp (cycleFiveShift k).toEmbedding) i = cB G C (i + k) := by
  ext w
  simp only [mem_cB, comp_shift_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj ↦ ?_⟩
    have h := h2 (j - k) (by rwa [sub_add_cancel])
    calc j = (j - k) + k := (sub_add_cancel j k).symm
      _ = i + k := by rw [h]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj ↦ add_right_cancel (h2 (j + k) hj)⟩

private lemma cD_comp_shift {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (k : Fin 5) :
    cD G (C.comp (cycleFiveShift k).toEmbedding) = cD G C := by
  ext w
  simp only [mem_cD, comp_shift_apply]
  exact ⟨fun h j ↦ by simpa [sub_add_cancel] using h (j - k), fun h j ↦ h (j + k)⟩

private lemma cA_comp_reflect {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    cA G (C.comp cycleFiveReflect.toEmbedding) i = cA G C (-i) := by
  ext w
  simp only [mem_cA, comp_reflect_apply]
  have h1 : -(i - 1) = -i + 1 := by rw [neg_sub, sub_eq_add_neg, add_comm]
  have h2 : -(i + 1) = -i - 1 := by rw [neg_add, sub_eq_add_neg]
  rw [h1, h2, and_comm]

private lemma cB_comp_reflect {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    cB G (C.comp cycleFiveReflect.toEmbedding) i = cB G C (-i) := by
  ext w
  simp only [mem_cB, comp_reflect_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj ↦ ?_⟩
    have h := h2 (-j) (by rwa [neg_neg])
    calc j = -(-j) := (neg_neg j).symm
      _ = -i := by rw [h]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj ↦ neg_inj.mp (h2 (-j) hj)⟩

private lemma card_inter_add_inter_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {x y : V} (hxy : G.Adj x y) (S : Finset V) :
    #(G.neighborFinset x ∩ S) + #(G.neighborFinset y ∩ S) ≤ #S := by
  have hdisj : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset y ∩ S) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    exact not_adj_of_cliqueFree_three hcf
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hwx).1)
      hxy ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hwy).1).symm
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right)

private lemma not_adj_cA_cA_of_nonadj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {C : cycleGraph 5 ↪g G} {i j : Fin 5}
    (hnadj : ¬ (cycleGraph 5).Adj i j) {u w : V}
    (hu : u ∈ cA G C i) (hw : w ∈ cA G C j) : ¬ G.Adj u w := by
  obtain ⟨hum, hup⟩ := mem_cA.mp hu
  obtain ⟨hwm, hwp⟩ := mem_cA.mp hw
  rw [cycleFive_adj_iff_sub] at hnadj
  rcases fin5_cases (j - i) with h | h | h | h | h
  · have hj : j = i := sub_eq_zero.mp h
    subst hj; exact not_adj_of_cliqueFree_three hcf hum.symm hwm.symm
  · exact (hnadj (Or.inl h)).elim
  · have heq : i + 1 = j - 1 := by
      have hj : j = i + 2 := (eq_add_of_sub_eq h).trans (add_comm 2 i)
      rw [hj, add_sub_assoc]; rfl
    rw [heq] at hup; exact not_adj_of_cliqueFree_three hcf hup.symm hwm.symm
  · have heq : i - 1 = j + 1 := by
      have hj : j = i + 3 := (eq_add_of_sub_eq h).trans (add_comm 3 i)
      rw [hj, add_assoc, show (3 : Fin 5) + 1 = -1 by decide, sub_eq_add_neg]
    rw [heq] at hum; exact not_adj_of_cliqueFree_three hcf hum.symm hwp.symm
  · exact (hnadj (Or.inr h)).elim

private lemma not_adj_cA_cB_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {C : cycleGraph 5 ↪g G} {i j : Fin 5}
    (hadj : (cycleGraph 5).Adj i j) {u w : V}
    (hu : u ∈ cA G C i) (hw : w ∈ cB G C j) : ¬ G.Adj u w := by
  obtain ⟨hum, hup⟩ := mem_cA.mp hu
  have hwj : G.Adj w (C j) := (mem_cB.mp hw).1
  rcases cycleFive_adj_cases hadj with rfl | rfl
  · exact not_adj_of_cliqueFree_three hcf hup.symm hwj.symm
  · exact not_adj_of_cliqueFree_three hcf hum.symm hwj.symm

private lemma not_adj_cB_same {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {C : cycleGraph 5 ↪g G} {i : Fin 5} {u w : V}
    (hu : u ∈ cB G C i) (hw : w ∈ cB G C i) : ¬ G.Adj u w :=
  not_adj_of_cliqueFree_three hcf (mem_cB.mp hu).1.symm (mem_cB.mp hw).1.symm

end Partition

section KeyBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bound_cA_adj_right {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x y : V} {k : Fin 5}
    (hxy : G.Adj x y) (hy : y ∈ cA G C k) :
    Fintype.card V <
      8 * (#(cA G C (k + 1) \ G.neighborFinset x) + #(cB G C (k + 2) \ G.neighborFinset x)) := by
  have hk2_ne : k ≠ k + 2 := fun h ↦ by
    have := sub_eq_zero.mpr h.symm
    rw [add_sub_cancel_left] at this; exact absurd this (by decide)
  have hne : C (k + 2) ≠ y := fun h ↦ by
    have := mem_cA_self C (k + 2)
    rw [h] at this
    exact Finset.disjoint_left.mp (disjoint_cA_cA hcf C hk2_ne) hy this
  have hnadj : ¬ G.Adj (C (k + 2)) y := fun h ↦
    not_adj_of_mem_cA hcf hy
      (fun h' ↦ absurd (sub_eq_zero.mpr h') (by rw [add_sub_sub_cancel]; decide))
      (fun h' ↦ absurd (sub_eq_zero.mpr h') (by rw [add_sub_add_left_eq_sub]; decide)) h.symm
  have hsub : G.neighborFinset (C (k + 2)) ∩ G.neighborFinset y ⊆
      (cA G C (k + 1) \ G.neighborFinset x) ∪ (cB G C (k + 2) \ G.neighborFinset x) := by
    intro w hw
    obtain ⟨hwC, hwy⟩ := Finset.mem_inter.mp hw
    have hwx : w ∉ G.neighborFinset x := fun h ↦
      not_adj_of_cliqueFree_three hcf hxy.symm ((G.mem_neighborFinset _ _).mp hwy)
        ((G.mem_neighborFinset _ _).mp h)
    rw [neighborFinset_cycle_eq hcf C (k + 2)] at hwC
    have hk1 : k + 2 - 1 = k + 1 := by rw [add_sub_assoc]; rfl
    have hk3 : k + 2 + 1 = k + 3 := by rw [add_assoc]; rfl
    rw [hk1, hk3] at hwC
    simp only [Finset.mem_union, Finset.mem_sdiff] at hwC ⊢
    rcases hwC with (h1 | h3) | hb
    · exact Or.inl ⟨h1, hwx⟩
    · exact absurd ((G.mem_neighborFinset _ _).mp hwy)
        (not_adj_cA_cA_of_nonadj hcf (cycleFive_not_adj_add_three k) hy h3)
    · exact Or.inr ⟨hb, hwx⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset (C (k + 2)) ∩ G.neighborFinset y) ≤
      #(cA G C (k + 1) \ G.neighborFinset x) + #(cB G C (k + 2) \ G.neighborFinset x) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma bound_cA_adj_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x y : V} {k : Fin 5}
    (hxy : G.Adj x y) (hy : y ∈ cA G C k) :
    Fintype.card V <
      8 * (#(cA G C (k - 1) \ G.neighborFinset x) + #(cB G C (k - 2) \ G.neighborFinset x)) := by
  have hy' : y ∈ cA G (C.comp cycleFiveReflect.toEmbedding) (-k) := by
    rwa [cA_comp_reflect, neg_neg]
  have h := bound_cA_adj_right hcf hcodeg (C.comp cycleFiveReflect.toEmbedding) hxy hy'
  rw [cA_comp_reflect, cB_comp_reflect] at h
  have h1 : -(-k + 1) = k - 1 := by rw [neg_add, neg_neg, sub_eq_add_neg]
  have h2 : -(-k + 2) = k - 2 := by rw [neg_add, neg_neg, sub_eq_add_neg]
  rwa [h1, h2] at h

private lemma bound_cA_consec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x y₁ y₂ : V} {k : Fin 5}
    (hx1 : G.Adj x y₁) (hx2 : G.Adj x y₂)
    (hy₁ : y₁ ∈ cA G C k) (hy₂ : y₂ ∈ cA G C (k + 1)) :
    Fintype.card V <
      8 * (#(cB G C (k + 3) \ G.neighborFinset x) + #(cD G C \ G.neighborFinset x)) := by
  have hk1_ne : k ≠ k + 1 := fun h ↦ by
    have := sub_eq_zero.mpr h.symm
    rw [add_sub_cancel_left] at this; exact absurd this (by decide)
  have hne : y₁ ≠ y₂ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp (disjoint_cA_cA hcf C hk1_ne) hy₁ hy₂
  have hnadj : ¬ G.Adj y₁ y₂ := not_adj_of_cliqueFree_three hcf hx1 hx2
  have hsub : G.neighborFinset y₁ ∩ G.neighborFinset y₂ ⊆
      (cB G C (k + 3) \ G.neighborFinset x) ∪ (cD G C \ G.neighborFinset x) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hw1' : G.Adj y₁ w := (G.mem_neighborFinset _ _).mp hw1
    have hw2' : G.Adj y₂ w := (G.mem_neighborFinset _ _).mp hw2
    have hwx : w ∉ G.neighborFinset x := fun h ↦
      not_adj_of_cliqueFree_three hcf hx1.symm hw1' ((G.mem_neighborFinset _ _).mp h)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    rcases mem_partition hcf C w with ⟨j, hj⟩ | ⟨j, hj⟩ | hd
    · exfalso
      rcases fin5_cases (j - k) with h | h | h | h | h
      · exact not_adj_cA_cA_of_nonadj hcf (by rw [cycleFive_adj_iff_sub, h]; decide) hy₁ hj hw1'
      · exact not_adj_cA_cA_of_nonadj hcf
          (by rw [cycleFive_adj_iff_sub, sub_add_eq_sub_sub, h]; decide) hy₂ hj hw2'
      · exact not_adj_cA_cA_of_nonadj hcf (by rw [cycleFive_adj_iff_sub, h]; decide) hy₁ hj hw1'
      · exact not_adj_cA_cA_of_nonadj hcf (by rw [cycleFive_adj_iff_sub, h]; decide) hy₁ hj hw1'
      · exact not_adj_cA_cA_of_nonadj hcf
          (by rw [cycleFive_adj_iff_sub, sub_add_eq_sub_sub, h]; decide) hy₂ hj hw2'
    · rcases fin5_cases (j - k) with h | h | h | h | h
      · exact absurd hw2' (not_adj_cA_cB_of_adj hcf
          (by rw [cycleFive_adj_iff_sub, sub_add_eq_sub_sub, h]; decide) hy₂ hj)
      · exact absurd hw1' (not_adj_cA_cB_of_adj hcf
          (by rw [cycleFive_adj_iff_sub, h]; decide) hy₁ hj)
      · exact absurd hw2' (not_adj_cA_cB_of_adj hcf
          (by rw [cycleFive_adj_iff_sub, sub_add_eq_sub_sub, h]; decide) hy₂ hj)
      · have hjk : j = k + 3 := (eq_add_of_sub_eq h).trans (add_comm 3 k)
        subst hjk; exact Or.inl ⟨hj, hwx⟩
      · exact absurd hw1' (not_adj_cA_cB_of_adj hcf
          (by rw [cycleFive_adj_iff_sub, h]; decide) hy₁ hj)
    · exact Or.inr ⟨hd, hwx⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset y₁ ∩ G.neighborFinset y₂) ≤
      #(cB G C (k + 3) \ G.neighborFinset x) + #(cD G C \ G.neighborFinset x) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma bound_cD_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x : V} (hx : x ∈ cD G C) (i : Fin 5) :
    Fintype.card V <
      8 * (#(cA G C (i - 1) ∩ G.neighborFinset x) + #(cA G C (i + 1) ∩ G.neighborFinset x) +
        #(cB G C i ∩ G.neighborFinset x)) := by
  have hne : x ≠ C i := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp (disjoint_cA_cD C i) (mem_cA_self C i) hx
  have hnadj : ¬ G.Adj x (C i) := (mem_cD.mp hx) i
  have hsub : G.neighborFinset x ∩ G.neighborFinset (C i) ⊆
      (cA G C (i - 1) ∩ G.neighborFinset x) ∪ (cA G C (i + 1) ∩ G.neighborFinset x) ∪
        (cB G C i ∩ G.neighborFinset x) := by
    intro w hw
    obtain ⟨hwx, hwC⟩ := Finset.mem_inter.mp hw
    rw [neighborFinset_cycle_eq hcf C i] at hwC
    simp only [Finset.mem_union, Finset.mem_inter] at hwC ⊢
    rcases hwC with (h1 | h2) | h3
    · exact Or.inl (Or.inl ⟨h1, hwx⟩)
    · exact Or.inl (Or.inr ⟨h2, hwx⟩)
    · exact Or.inr ⟨h3, hwx⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset x ∩ G.neighborFinset (C i)) ≤
      #(cA G C (i - 1) ∩ G.neighborFinset x) + #(cA G C (i + 1) ∩ G.neighborFinset x) +
        #(cB G C i ∩ G.neighborFinset x) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private lemma bound_cB_zero_adj_c1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x u : V} (hxu : G.Adj x u) (hu : u ∈ cB G C 0) :
    Fintype.card V <
      8 * (#(cA G C 0 \ G.neighborFinset x) + #(cA G C 2 \ G.neighborFinset x) +
        #(cB G C 1 \ G.neighborFinset x)) := by
  have hne : u ≠ C 1 := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp (disjoint_cA_cB C 1 0) (mem_cA_self C 1) hu
  have hnadj : ¬ G.Adj u (C 1) := fun h ↦ absurd ((mem_cB.mp hu).2 1 h) (by decide)
  have hsub : G.neighborFinset u ∩ G.neighborFinset (C 1) ⊆
      (cA G C 0 \ G.neighborFinset x) ∪ (cA G C 2 \ G.neighborFinset x) ∪
        (cB G C 1 \ G.neighborFinset x) := by
    intro w hw
    obtain ⟨hwu, hwC⟩ := Finset.mem_inter.mp hw
    have hwx : w ∉ G.neighborFinset x := fun h ↦
      not_adj_of_cliqueFree_three hcf hxu.symm ((G.mem_neighborFinset _ _).mp hwu)
        ((G.mem_neighborFinset _ _).mp h)
    rw [neighborFinset_cycle_eq hcf C 1] at hwC
    simp only [Finset.mem_union, Finset.mem_sdiff] at hwC ⊢
    rcases hwC with (h1 | h2) | h3
    · exact Or.inl (Or.inl ⟨h1, hwx⟩)
    · exact Or.inl (Or.inr ⟨h2, hwx⟩)
    · exact Or.inr ⟨h3, hwx⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset u ∩ G.neighborFinset (C 1)) ≤
      #(cA G C 0 \ G.neighborFinset x) + #(cA G C 2 \ G.neighborFinset x) +
        #(cB G C 1 \ G.neighborFinset x) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private lemma cD_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) : cD G C = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let p : Fin 5 → Bool := fun j ↦ decide (cA G C j ∩ G.neighborFinset x).Nonempty
  obtain ⟨k, hcan⟩ := fin5_pred_shift_canonical p
  let C' : cycleGraph 5 ↪g G := C.comp (cycleFiveShift k).toEmbedding
  have hx' : x ∈ cD G C' := by rwa [cD_comp_shift]
  set N := Fintype.card V
  let a : Fin 5 → ℕ := fun i ↦ #(cA G C' i ∩ G.neighborFinset x)
  let ab : Fin 5 → ℕ := fun i ↦ #(cA G C' i \ G.neighborFinset x)
  let b : Fin 5 → ℕ := fun i ↦ #(cB G C' i ∩ G.neighborFinset x)
  let bb : Fin 5 → ℕ := fun i ↦ #(cB G C' i \ G.neighborFinset x)
  let db : ℕ := #(cD G C' \ G.neighborFinset x)
  have hsum : (a 0 + ab 0) + (a 1 + ab 1) + (a 2 + ab 2) + (a 3 + ab 3) + (a 4 + ab 4) +
      (b 0 + bb 0) + (b 1 + bb 1) + (b 2 + bb 2) + (b 3 + bb 3) + (b 4 + bb 4) + db ≤ N := by
    have hpart := card_partition_sum hcf C'
    simp only [Fin.sum_univ_five] at hpart
    have ha : ∀ i : Fin 5, a i + ab i = #(cA G C' i) := fun i ↦
      Finset.card_inter_add_card_sdiff (cA G C' i) (G.neighborFinset x)
    have hb : ∀ i : Fin 5, b i + bb i = #(cB G C' i) := fun i ↦
      Finset.card_inter_add_card_sdiff (cB G C' i) (G.neighborFinset x)
    have hdle : db ≤ #(cD G C') := Finset.card_le_card Finset.sdiff_subset
    have hpart' : #(cA G C' 0) + #(cA G C' 1) + #(cA G C' 2) + #(cA G C' 3) + #(cA G C' 4) +
        (#(cB G C' 0) + #(cB G C' 1) + #(cB G C' 2) + #(cB G C' 3) + #(cB G C' 4)) +
        #(cD G C') = N := hpart
    rw [← hpart', ← ha 0, ← ha 1, ← ha 2, ← ha 3, ← ha 4,
      ← hb 0, ← hb 1, ← hb 2, ← hb 3, ← hb 4]
    omega
  have hA : ∀ i : Fin 5, N < 8 * (a i + ab i) := fun i ↦ by
    have h1 := card_lt_eight_mul_cA hcodeg C' i
    rwa [← Finset.card_inter_add_card_sdiff (cA G C' i) (G.neighborFinset x)] at h1
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2; have hA3 := hA 3; have hA4 := hA 4
  have hD0 : N < 8 * (a 4 + a 1 + b 0) := bound_cD_cycle hcf hcodeg C' hx' 0
  have hD1 : N < 8 * (a 0 + a 2 + b 1) := bound_cD_cycle hcf hcodeg C' hx' 1
  have hD2 : N < 8 * (a 1 + a 3 + b 2) := bound_cD_cycle hcf hcodeg C' hx' 2
  have hD3 : N < 8 * (a 2 + a 4 + b 3) := bound_cD_cycle hcf hcodeg C' hx' 3
  have hD4 : N < 8 * (a 3 + a 0 + b 4) := bound_cD_cycle hcf hcodeg C' hx' 4
  have hR : ∀ j : Fin 5, 0 < a j → N < 8 * (ab (j + 1) + bb (j + 2)) := fun j hj ↦ by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hj
    obtain ⟨hyA, hyx⟩ := Finset.mem_inter.mp hy
    exact bound_cA_adj_right hcf hcodeg C' ((G.mem_neighborFinset _ _).mp hyx) hyA
  have hL : ∀ j : Fin 5, 0 < a j → N < 8 * (ab (j - 1) + bb (j - 2)) := fun j hj ↦ by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hj
    obtain ⟨hyA, hyx⟩ := Finset.mem_inter.mp hy
    exact bound_cA_adj_left hcf hcodeg C' ((G.mem_neighborFinset _ _).mp hyx) hyA
  have hC : ∀ j : Fin 5, 0 < a j → 0 < a (j + 1) → N < 8 * (bb (j + 3) + db) := fun j h1 h2 ↦ by
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp h1
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp h2
    obtain ⟨hy₁A, hy₁x⟩ := Finset.mem_inter.mp hy₁
    obtain ⟨hy₂A, hy₂x⟩ := Finset.mem_inter.mp hy₂
    exact bound_cA_consec hcf hcodeg C' ((G.mem_neighborFinset _ _).mp hy₁x)
      ((G.mem_neighborFinset _ _).mp hy₂x) hy₁A hy₂A
  have hp_pos : ∀ j : Fin 5, p (j + k) = true → 0 < a j := fun j hj ↦ by
    have hne' : (cA G C (j + k) ∩ G.neighborFinset x).Nonempty := of_decide_eq_true hj
    rw [← cA_comp_shift C k j] at hne'
    exact Finset.card_pos.mpr hne'
  have hp_zero : ∀ j : Fin 5, p (j + k) = false → a j = 0 := fun j hj ↦ by
    have hne' : ¬ (cA G C (j + k) ∩ G.neighborFinset x).Nonempty := of_decide_eq_false hj
    rw [← cA_comp_shift C k j] at hne'
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne')
  rcases hcan with ⟨f0, f1, f2, f3, f4⟩ | ⟨t0, f1, f2, f3, f4⟩ | ⟨t0, t1, f2, f3, f4⟩ |
      ⟨t0, f1, t2, f3, f4⟩ | ⟨t0, t1, t2, f3, f4⟩ | ⟨t0, t1, f2, t3, f4⟩ |
      ⟨t0, t1, t2, t3, f4⟩ | ⟨t0, t1, t2, t3, t4⟩
  · have z0 := hp_zero 0 f0; have z1 := hp_zero 1 f1; have z2 := hp_zero 2 f2
    have z3 := hp_zero 3 f3; have z4 := hp_zero 4 f4
    simp only [z0, z1, z2, z3, z4] at hD0 hD1 hD2
    exact absurd_eight_lt hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4; omega)
  · have z1 := hp_zero 1 f1; have z2 := hp_zero 2 f2
    have z3 := hp_zero 3 f3; have z4 := hp_zero 4 f4
    simp only [z1, z2, z3, z4] at hD0 hD2 hD3
    exact absurd_eight_lt hA0 hA1 hA2 hA3 hA4 hD0 hD2 hD3
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4; omega)
  · have p0 := hp_pos 0 t0; have p1 := hp_pos 1 t1
    have z2 := hp_zero 2 f2; have z3 := hp_zero 3 f3; have z4 := hp_zero 4 f4
    have r0 : N < 8 * (ab 1 + bb 2) := hR 0 p0
    have l1 : N < 8 * (ab 0 + bb 4) := hL 1 p1
    simp only [z2, z3, z4] at hD2 hD3 hD4
    exact absurd_eight_lt hA2 hA3 hA4 hD2 hD3 hD4 r0 l1
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 r0 l1 p0 p1; omega)
  · have z1 := hp_zero 1 f1; have z3 := hp_zero 3 f3; have z4 := hp_zero 4 f4
    simp only [z1, z3, z4] at hD0 hD2 hD3 hD4
    have hb0_pos : 0 < b 0 := by
      clear hsum hA0 hA1 hA2 hA3 hA4 hD1 hD2 hD3 hD4; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hb0_pos
    obtain ⟨huB, hux⟩ := Finset.mem_inter.mp hu
    have hu1 : N < 8 * (ab 0 + ab 2 + bb 1) :=
      bound_cB_zero_adj_c1 hcf hcodeg C' ((G.mem_neighborFinset _ _).mp hux) huB
    exact absurd_eight_lt hA1 hA3 hA4 hD0 hD2 hD3 hD4 hu1
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 hu1 hb0_pos; omega)
  · have p0 := hp_pos 0 t0; have p1 := hp_pos 1 t1
    have z3 := hp_zero 3 f3; have z4 := hp_zero 4 f4
    have r0 : N < 8 * (ab 1 + bb 2) := hR 0 p0
    have l1 : N < 8 * (ab 0 + bb 4) := hL 1 p1
    have r1 : N < 8 * (ab 2 + bb 3) := hR 1 p1
    simp only [z3, z4] at hD2 hD3 hD4
    exact absurd_eight_lt hA3 hA4 hD2 hD3 hD4 r0 l1 r1
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 r0 l1 r1 p0 p1; omega)
  · have p0 := hp_pos 0 t0; have p1 := hp_pos 1 t1
    have z2 := hp_zero 2 f2; have z4 := hp_zero 4 f4
    have r0 : N < 8 * (ab 1 + bb 2) := hR 0 p0
    have l1 : N < 8 * (ab 0 + bb 4) := hL 1 p1
    simp only [z2, z4] at hD0 hD1 hD3
    exact absurd_eight_lt hA2 hA3 hA4 hD0 hD1 hD3 r0 l1
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 r0 l1 p0 p1; omega)
  · have p0 := hp_pos 0 t0; have p1 := hp_pos 1 t1
    have p2 := hp_pos 2 t2; have p3 := hp_pos 3 t3; have z4 := hp_zero 4 f4
    have l1 : N < 8 * (ab 0 + bb 4) := hL 1 p1
    have l2 : N < 8 * (ab 1 + bb 0) := hL 2 p2
    have l3 : N < 8 * (ab 2 + bb 1) := hL 3 p3
    have r2 : N < 8 * (ab 3 + bb 4) := hR 2 p2
    have c01 : N < 8 * (bb 3 + db) := hC 0 p0 p1
    rw [z4] at hD0 hD3 hA4
    exact absurd_seventeen_lt hD0 hD3 hD4 hA0 hA3 hA4 l1 l2 l3 r2 c01
      (by clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 l1 l2 l3 r2 c01 p0 p1 p2 p3; omega)
  · have p0 := hp_pos 0 t0; have p1 := hp_pos 1 t1; have p2 := hp_pos 2 t2
    have p3 := hp_pos 3 t3; have p4 := hp_pos 4 t4
    have l0 : N < 8 * (ab 4 + bb 3) := hL 0 p0
    have l1 : N < 8 * (ab 0 + bb 4) := hL 1 p1
    have l2 : N < 8 * (ab 1 + bb 0) := hL 2 p2
    have l3 : N < 8 * (ab 2 + bb 1) := hL 3 p3
    have l4 : N < 8 * (ab 3 + bb 2) := hL 4 p4
    have c01 : N < 8 * (bb 3 + db) := hC 0 p0 p1
    have c12 : N < 8 * (bb 4 + db) := hC 1 p1 p2
    have c23 : N < 8 * (bb 0 + db) := hC 2 p2 p3
    have c34 : N < 8 * (bb 1 + db) := hC 3 p3 p4
    have c40 : N < 8 * (bb 2 + db) := hC 4 p4 p0
    have hDsum := add_five_lt_eight hD0 hD1 hD2 hD3 hD4
    have hLsum := add_five_lt_eight l0 l1 l2 l3 l4
    have hAsum := add_five_lt_eight hA0 hA1 hA2 hA3 hA4
    have hCsum := add_five_lt_eight c01 c12 c23 c34 c40
    clear hA0 hA1 hA2 hA3 hA4 hD0 hD1 hD2 hD3 hD4 l0 l1 l2 l3 l4 c01 c12 c23 c34 c40
      p0 p1 p2 p3 p4
    set sA := a 0 + a 1 + a 2 + a 3 + a 4
    set sAb := ab 0 + ab 1 + ab 2 + ab 3 + ab 4
    set sB := b 0 + b 1 + b 2 + b 3 + b 4
    set sBb := bb 0 + bb 1 + bb 2 + bb 3 + bb 4
    have h1 : 5 * N < 8 * (2 * sA + sB) := by
      have heq : (a 4 + a 1 + b 0) + (a 0 + a 2 + b 1) + (a 1 + a 3 + b 2) +
          (a 2 + a 4 + b 3) + (a 3 + a 0 + b 4) = 2 * sA + sB := by
        clear hsum hDsum hLsum hAsum hCsum; omega
      rwa [heq] at hDsum
    have h2 : 5 * N < 8 * (sAb + sBb) := by
      have heq : (ab 4 + bb 3) + (ab 0 + bb 4) + (ab 1 + bb 0) + (ab 2 + bb 1) +
          (ab 3 + bb 2) = sAb + sBb := by
        clear hsum hDsum hLsum hAsum hCsum h1; omega
      rwa [heq] at hLsum
    have h3 : 5 * N < 8 * (sA + sAb) := by
      have heq : (a 0 + ab 0) + (a 1 + ab 1) + (a 2 + ab 2) + (a 3 + ab 3) +
          (a 4 + ab 4) = sA + sAb := by
        clear hsum hDsum hLsum hAsum hCsum h1 h2; omega
      rwa [heq] at hAsum
    have h4 : 5 * N < 8 * (sBb + 5 * db) := by
      have heq : (bb 3 + db) + (bb 4 + db) + (bb 0 + db) + (bb 1 + db) +
          (bb 2 + db) = sBb + 5 * db := by
        clear hsum hDsum hLsum hAsum hCsum h1 h2 h3; omega
      rwa [heq] at hCsum
    have htot : sA + sAb + sB + sBb + db ≤ N := by
      clear hDsum hLsum hAsum hCsum h1 h2 h3 h4; omega
    exact absurd_five_sum_lt h1 h2 h3 h4 htot

end KeyBounds

section BStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bound_cB_zero_c2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x : V} (hx : x ∈ cB G C 0) :
    Fintype.card V <
      8 * (#(G.neighborFinset x ∩ cA G C 3) + #(G.neighborFinset x ∩ cB G C 2)) := by
  have hne : x ≠ C 2 := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp (disjoint_cA_cB C 2 0) (mem_cA_self C 2) hx
  have hnadj : ¬ G.Adj x (C 2) := fun h ↦ absurd ((mem_cB.mp hx).2 2 h) (by decide)
  have hsub : G.neighborFinset x ∩ G.neighborFinset (C 2) ⊆
      (G.neighborFinset x ∩ cA G C 3) ∪ (G.neighborFinset x ∩ cB G C 2) := by
    intro w hw
    obtain ⟨hwx, hwC⟩ := Finset.mem_inter.mp hw
    rw [neighborFinset_cycle_eq hcf C 2] at hwC
    simp only [Finset.mem_union, Finset.mem_inter] at hwC ⊢
    rcases hwC with (h1 | h3) | hb
    · exact absurd ((G.mem_neighborFinset _ _).mp hwx).symm
        (not_adj_cA_cB_of_adj hcf (by decide) h1 hx)
    · exact Or.inl ⟨hwx, h3⟩
    · exact Or.inr ⟨hwx, hb⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset x ∩ G.neighborFinset (C 2)) ≤
      #(G.neighborFinset x ∩ cA G C 3) + #(G.neighborFinset x ∩ cB G C 2) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma bound_cB_zero_c3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x : V} (hx : x ∈ cB G C 0) :
    Fintype.card V <
      8 * (#(G.neighborFinset x ∩ cA G C 2) + #(G.neighborFinset x ∩ cB G C 3)) := by
  have hx' : x ∈ cB G (C.comp cycleFiveReflect.toEmbedding) 0 := by
    rwa [cB_comp_reflect, neg_zero]
  have h := bound_cB_zero_c2 hcf hcodeg (C.comp cycleFiveReflect.toEmbedding) hx'
  rw [cA_comp_reflect, cB_comp_reflect] at h
  exact h

private lemma bound_cB_zero_c4 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x : V} (hx : x ∈ cB G C 0) :
    Fintype.card V <
      8 * (#(G.neighborFinset x ∩ cA G C 3) + #(G.neighborFinset x ∩ cA G C 0) +
        #(G.neighborFinset x ∩ cB G C 4)) := by
  have hne : x ≠ C 4 := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp (disjoint_cA_cB C 4 0) (mem_cA_self C 4) hx
  have hnadj : ¬ G.Adj x (C 4) := fun h ↦ absurd ((mem_cB.mp hx).2 4 h) (by decide)
  have hsub : G.neighborFinset x ∩ G.neighborFinset (C 4) ⊆
      (G.neighborFinset x ∩ cA G C 3) ∪ (G.neighborFinset x ∩ cA G C 0) ∪
        (G.neighborFinset x ∩ cB G C 4) := by
    intro w hw
    obtain ⟨hwx, hwC⟩ := Finset.mem_inter.mp hw
    rw [neighborFinset_cycle_eq hcf C 4] at hwC
    simp only [Finset.mem_union, Finset.mem_inter] at hwC ⊢
    rcases hwC with (h3 | h0) | hb
    · exact Or.inl (Or.inl ⟨hwx, h3⟩)
    · exact Or.inl (Or.inr ⟨hwx, h0⟩)
    · exact Or.inr ⟨hwx, hb⟩
  have hlt := card_lt_eight_mul_common hcodeg hne hnadj
  have hle : #(G.neighborFinset x ∩ G.neighborFinset (C 4)) ≤
      #(G.neighborFinset x ∩ cA G C 3) + #(G.neighborFinset x ∩ cA G C 0) +
        #(G.neighborFinset x ∩ cB G C 4) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private lemma not_both_adj_cA_of_mem_cB_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x : V} (hx : x ∈ cB G C 0) :
    G.neighborFinset x ∩ cA G C 2 = ∅ ∨ G.neighborFinset x ∩ cA G C 3 = ∅ := by
  by_contra hboth
  push Not at hboth
  obtain ⟨y₂, hy₂⟩ := hboth.1
  obtain ⟨y₃, hy₃⟩ := hboth.2
  obtain ⟨hxy₂, hy₂A⟩ := Finset.mem_inter.mp hy₂
  obtain ⟨hxy₃, hy₃A⟩ := Finset.mem_inter.mp hy₃
  have hA0 := card_lt_eight_mul_cA hcodeg C 0
  have hA1 := card_lt_eight_mul_cA hcodeg C 1
  have hA4 := card_lt_eight_mul_cA hcodeg C 4
  have hx2 := bound_cB_zero_c2 hcf hcodeg C hx
  have hx3 := bound_cB_zero_c3 hcf hcodeg C hx
  have hr2 := bound_cA_adj_right hcf hcodeg C ((G.mem_neighborFinset _ _).mp hxy₂) hy₂A
  have hl3 := bound_cA_adj_left hcf hcodeg C ((G.mem_neighborFinset _ _).mp hxy₃) hy₃A
  have hc23 := bound_cA_consec hcf hcodeg C ((G.mem_neighborFinset _ _).mp hxy₂)
    ((G.mem_neighborFinset _ _).mp hxy₃) hy₂A hy₃A
  have hD0 : cD G C = ∅ := cD_eq_empty hcf hcodeg C
  have hpart := card_partition_sum hcf C
  simp only [Fin.sum_univ_five, hD0, Finset.card_empty, add_zero] at hpart
  have hDs : #(cD G C \ G.neighborFinset x) = 0 := by simp [hD0]
  have ha2 := Finset.card_inter_add_card_sdiff (cA G C 2) (G.neighborFinset x)
  have ha3 := Finset.card_inter_add_card_sdiff (cA G C 3) (G.neighborFinset x)
  have hsdiff : ∀ S : Finset V, #(S \ G.neighborFinset x) ≤ #S :=
    fun _ ↦ Finset.card_le_card Finset.sdiff_subset
  have hinter : ∀ S : Finset V, #(G.neighborFinset x ∩ S) ≤ #S :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hb0 := hsdiff (cB G C 0); have hb1 := hsdiff (cB G C 1); have hb4 := hsdiff (cB G C 4)
  have hb2 := hinter (cB G C 2); have hb3 := hinter (cB G C 3)
  rw [Finset.inter_comm (G.neighborFinset x) (cA G C 2)] at hx3
  rw [Finset.inter_comm (G.neighborFinset x) (cA G C 3)] at hx2
  change Fintype.card V < 8 * (#(cA G C 3 \ G.neighborFinset x) +
    #(cB G C 4 \ G.neighborFinset x)) at hr2
  change Fintype.card V < 8 * (#(cA G C 2 \ G.neighborFinset x) +
    #(cB G C 1 \ G.neighborFinset x)) at hl3
  change Fintype.card V < 8 * (#(cB G C 0 \ G.neighborFinset x) +
    #(cD G C \ G.neighborFinset x)) at hc23
  rw [hDs, add_zero] at hc23
  exact absurd_eight_lt hA0 hA1 hA4 hx2 hx3 hr2 hl3 hc23
    (by clear hA0 hA1 hA4 hx2 hx3 hr2 hl3 hc23; omega)

private lemma not_both_adj_cA_of_mem_cB {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {i : Fin 5} {x : V} (hx : x ∈ cB G C i) :
    G.neighborFinset x ∩ cA G C (i + 2) = ∅ ∨ G.neighborFinset x ∩ cA G C (i + 3) = ∅ := by
  have hx' : x ∈ cB G (C.comp (cycleFiveShift i).toEmbedding) 0 := by
    rwa [cB_comp_shift, zero_add]
  have h := not_both_adj_cA_of_mem_cB_zero hcf hcodeg (C.comp (cycleFiveShift i).toEmbedding) hx'
  rw [cA_comp_shift, cA_comp_shift] at h
  have h2 : (2 : Fin 5) + i = i + 2 := add_comm 2 i
  have h3 : (3 : Fin 5) + i = i + 3 := add_comm 3 i
  rwa [h2, h3] at h

private lemma not_adj_cB_zero_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x y : V}
    (hx : x ∈ cB G C 0) (hy : y ∈ cB G C 1) (hxy : G.Adj x y)
    (hx2 : G.neighborFinset x ∩ cA G C 2 = ∅)
    (hy4 : G.neighborFinset y ∩ cA G C 4 = ∅) : False := by
  have hA0 := card_lt_eight_mul_cA hcodeg C 0
  have hA1 := card_lt_eight_mul_cA hcodeg C 1
  have hA2 := card_lt_eight_mul_cA hcodeg C 2
  have hA4 := card_lt_eight_mul_cA hcodeg C 4
  have hx_c2 := bound_cB_zero_c2 hcf hcodeg C hx
  have hx_c3 := bound_cB_zero_c3 hcf hcodeg C hx
  rw [hx2, Finset.card_empty, zero_add] at hx_c3
  let C1 : cycleGraph 5 ↪g G := C.comp (cycleFiveShift 1).toEmbedding
  have hy' : y ∈ cB G C1 0 := by rwa [cB_comp_shift, zero_add]
  have hy_c3 := bound_cB_zero_c3 hcf hcodeg C1 hy'
  have hy_c2 := bound_cB_zero_c2 hcf hcodeg C1 hy'
  rw [cA_comp_shift, cB_comp_shift] at hy_c3 hy_c2
  change Fintype.card V < 8 * (#(G.neighborFinset y ∩ cA G C 3) +
    #(G.neighborFinset y ∩ cB G C 4)) at hy_c3
  change Fintype.card V < 8 * (#(G.neighborFinset y ∩ cA G C 4) +
    #(G.neighborFinset y ∩ cB G C 3)) at hy_c2
  rw [hy4, Finset.card_empty, zero_add] at hy_c2
  have hA3_disj := card_inter_add_inter_le hcf hxy (cA G C 3)
  have hB3_disj := card_inter_add_inter_le hcf hxy (cB G C 3)
  have hb2 : #(G.neighborFinset x ∩ cB G C 2) ≤ #(cB G C 2) :=
    Finset.card_le_card Finset.inter_subset_right
  have hb4 : #(G.neighborFinset y ∩ cB G C 4) ≤ #(cB G C 4) :=
    Finset.card_le_card Finset.inter_subset_right
  have hpart := card_partition_sum hcf C
  simp only [Fin.sum_univ_five] at hpart
  exact absurd_eight_lt hA0 hA1 hA2 hA4 hx_c2 hx_c3 hy_c3 hy_c2
    (by clear hA0 hA1 hA2 hA4 hx_c2 hx_c3 hy_c3 hy_c2; omega)

private lemma not_adj_cB_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {i : Fin 5} {x y : V}
    (hx : x ∈ cB G C i) (hy : y ∈ cB G C (i + 1)) (hxy : G.Adj x y)
    (hx2 : G.neighborFinset x ∩ cA G C (i + 2) = ∅)
    (hy4 : G.neighborFinset y ∩ cA G C (i + 4) = ∅) : False := by
  let Ci : cycleGraph 5 ↪g G := C.comp (cycleFiveShift i).toEmbedding
  have hx' : x ∈ cB G Ci 0 := by rwa [cB_comp_shift, zero_add]
  have hy' : y ∈ cB G Ci 1 := by rwa [cB_comp_shift, add_comm]
  have hx2' : G.neighborFinset x ∩ cA G Ci 2 = ∅ := by rwa [cA_comp_shift, add_comm]
  have hy4' : G.neighborFinset y ∩ cA G Ci 4 = ∅ := by rwa [cA_comp_shift, add_comm]
  exact not_adj_cB_zero_one hcf hcodeg Ci hx' hy' hxy hx2' hy4'

private lemma not_adj_cB_zero_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {x y : V}
    (hx : x ∈ cB G C 0) (hy : y ∈ cB G C 2) (hxy : G.Adj x y)
    (hx3 : G.neighborFinset x ∩ cA G C 3 = ∅) : False := by
  have hA1 := card_lt_eight_mul_cA hcodeg C 1
  have hA3 := card_lt_eight_mul_cA hcodeg C 3
  have hA4 := card_lt_eight_mul_cA hcodeg C 4
  have hx_c2 := bound_cB_zero_c2 hcf hcodeg C hx
  have hx_c3 := bound_cB_zero_c3 hcf hcodeg C hx
  have hx_c4 := bound_cB_zero_c4 hcf hcodeg C hx
  rw [hx3, Finset.card_empty, zero_add] at hx_c2 hx_c4
  let C2 : cycleGraph 5 ↪g G := C.comp (cycleFiveShift 2).toEmbedding
  have hy' : y ∈ cB G C2 0 := by rwa [cB_comp_shift, zero_add]
  have hy_c2 := bound_cB_zero_c2 hcf hcodeg C2 hy'
  have hy_c3 := bound_cB_zero_c3 hcf hcodeg C2 hy'
  have hy_c4 := bound_cB_zero_c4 hcf hcodeg C2 hy'
  rw [cA_comp_shift, cB_comp_shift] at hy_c2 hy_c3
  rw [cA_comp_shift, cA_comp_shift, cB_comp_shift] at hy_c4
  change Fintype.card V < 8 * (#(G.neighborFinset y ∩ cA G C 0) +
    #(G.neighborFinset y ∩ cB G C 4)) at hy_c2
  change Fintype.card V < 8 * (#(G.neighborFinset y ∩ cA G C 4) +
    #(G.neighborFinset y ∩ cB G C 0)) at hy_c3
  change Fintype.card V < 8 * (#(G.neighborFinset y ∩ cA G C 0) +
    #(G.neighborFinset y ∩ cA G C 2) + #(G.neighborFinset y ∩ cB G C 1)) at hy_c4
  have hA0_disj := card_inter_add_inter_le hcf hxy (cA G C 0)
  have hA2_disj := card_inter_add_inter_le hcf hxy (cA G C 2)
  have hB4_disj := card_inter_add_inter_le hcf hxy (cB G C 4)
  have hle : ∀ (u : V) (S : Finset V), #(G.neighborFinset u ∩ S) ≤ #S :=
    fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
  have ha0 := hle x (cA G C 0); have ha2 := hle x (cA G C 2); have ha4 := hle y (cA G C 4)
  have hb0 := hle y (cB G C 0); have hb1 := hle y (cB G C 1)
  have hb2 := hle x (cB G C 2); have hb3 := hle x (cB G C 3)
  have hpart := card_partition_sum hcf C
  simp only [Fin.sum_univ_five] at hpart
  rcases not_both_adj_cA_of_mem_cB hcf hcodeg C hy with hy4 | hy0
  · change G.neighborFinset y ∩ cA G C 4 = ∅ at hy4
    rw [hy4, Finset.card_empty, zero_add] at hy_c3
    exact absurd_eight_lt hA1 hA3 hA4 hx_c2 hx_c3 hx_c4 hy_c2 hy_c3
      (by clear hA1 hA3 hA4 hx_c2 hx_c3 hx_c4 hy_c2 hy_c3 hy_c4; omega)
  · change G.neighborFinset y ∩ cA G C 0 = ∅ at hy0
    rw [hy0, Finset.card_empty, zero_add] at hy_c2 hy_c4
    exact absurd_eight_lt hA1 hA3 hx_c2 hx_c3 hx_c4 hy_c2 hy_c3 hy_c4
      (by clear hA1 hA3 hA4 hx_c2 hx_c3 hx_c4 hy_c2 hy_c3 hy_c4; omega)

private lemma not_adj_cB_add_two_of_disjoint_add_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {i : Fin 5} {x y : V}
    (hx : x ∈ cB G C i) (hy : y ∈ cB G C (i + 2)) (hxy : G.Adj x y)
    (hx3 : G.neighborFinset x ∩ cA G C (i + 3) = ∅) : False := by
  let Ci : cycleGraph 5 ↪g G := C.comp (cycleFiveShift i).toEmbedding
  have hx' : x ∈ cB G Ci 0 := by rwa [cB_comp_shift, zero_add]
  have hy' : y ∈ cB G Ci 2 := by rwa [cB_comp_shift, add_comm]
  have hx3' : G.neighborFinset x ∩ cA G Ci 3 = ∅ := by rwa [cA_comp_shift, add_comm]
  exact not_adj_cB_zero_two hcf hcodeg Ci hx' hy' hxy hx3'

private lemma not_adj_cB_add_two_of_disjoint_target_add_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hcodeg : CodegGt G)
    (C : cycleGraph 5 ↪g G) {i : Fin 5} {x y : V}
    (hx : x ∈ cB G C i) (hy : y ∈ cB G C (i + 2)) (hxy : G.Adj x y)
    (hy2 : G.neighborFinset y ∩ cA G C (i + 4) = ∅) : False := by
  let Cr : cycleGraph 5 ↪g G := C.comp cycleFiveReflect.toEmbedding
  have hy' : y ∈ cB G Cr (-(i + 2)) := by rwa [cB_comp_reflect, neg_neg]
  have hx' : x ∈ cB G Cr (-(i + 2) + 2) := by
    rw [cB_comp_reflect, neg_add, neg_neg, add_assoc, add_neg_cancel, add_zero]
    exact hx
  have hy3' : G.neighborFinset y ∩ cA G Cr (-(i + 2) + 3) = ∅ := by
    rw [cA_comp_reflect, neg_add, neg_neg, add_assoc, show (2 : Fin 5) + -3 = 4 by decide]
    exact hy2
  exact not_adj_cB_add_two_of_disjoint_add_three hcf hcodeg Cr hy' hx' hxy.symm hy3'

end BStructure

section InducedFiveCycle

private lemma exists_walk_of_adj_seq {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) :
    ∀ m : ℕ, ∃ p : G.Walk (f 0) (f m), p.length = m
  | 0 => ⟨Walk.nil, rfl⟩
  | m + 1 => by
    obtain ⟨p, hp⟩ := exists_walk_of_adj_seq f hf m
    exact ⟨p.concat (hf m), by simp [hp]⟩

private lemma exists_cycleGraph_five_embedding_of_diam_two {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3)
    (hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (hnb : ¬ G.Colorable 2) :
    Nonempty (cycleGraph 5 ↪g G) := by
  classical
  have hnbip : ¬ G.IsBipartite := hnb
  rw [isBipartite_iff_forall_walk_even_length] at hnbip
  push Not at hnbip
  obtain ⟨u₀, p₀, hp₀⟩ := hnbip
  have hex : ∃ L : ℕ, Odd L ∧ ∃ (u : V) (p : G.Walk u u), p.length = L :=
    ⟨p₀.length, hp₀, u₀, p₀, rfl⟩
  set k : ℕ := Nat.find hex
  obtain ⟨hk_odd, u, p, hp_len⟩ := Nat.find_spec hex
  have hk_min : ∀ L : ℕ, Odd L → (∃ (v : V) (q : G.Walk v v), q.length = L) → k ≤ L :=
    fun L hLo hq ↦ Nat.find_min' hex ⟨hLo, hq⟩
  have hk_pos : 0 < k := by rcases hk_odd with ⟨m, hm⟩; omega
  let c : ℕ → V := fun n ↦ p.getVert (n % k)
  have hc_per : ∀ n, c (n + k) = c n := fun n ↦ by simp [c, Nat.add_mod_right]
  have hc_adj : ∀ n, G.Adj (c n) (c (n + 1)) := fun n ↦ by
    dsimp only [c]
    have hlt : n % k < p.length := hp_len.symm ▸ Nat.mod_lt n hk_pos
    by_cases hlast : n % k + 1 < k
    · have hmod : (n + 1) % k = n % k + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlast]
      rw [hmod]
      exact p.adj_getVert_succ hlt
    · have heq : n % k + 1 = k := by omega
      have hmod : (n + 1) % k = 0 := by rw [← Nat.mod_add_mod, heq, Nat.mod_self]
      rw [hmod]
      have hstep : G.Adj (p.getVert (n % k)) (p.getVert p.length) := by
        have h := p.adj_getVert_succ hlt
        rw [heq] at h
        rwa [hp_len]
      rw [Walk.getVert_length] at hstep
      rwa [Walk.getVert_zero]
  have hclosed : ∀ (L : ℕ) (f : ℕ → V), f L = f 0 → (∀ n, G.Adj (f n) (f (n + 1))) →
      ∃ (v : V) (q : G.Walk v v), q.length = L := by
    intro L f hfL hfadj
    obtain ⟨q, hq⟩ := exists_walk_of_adj_seq f hfadj L
    exact ⟨f 0, q.copy rfl hfL, by simpa using hq⟩
  have hk_ge_5 : 5 ≤ k := by
    by_contra hlt
    rcases hk_odd with ⟨m, hm⟩
    have h13 : k = 1 ∨ k = 3 := by omega
    rcases h13 with hk1 | hk3
    · have h0 : c 1 = c 0 := by simpa [hk1] using hc_per 0
      exact G.loopless.irrefl (c 0) (h0 ▸ hc_adj 0)
    · have h3 : c 3 = c 0 := by simpa [hk3] using hc_per 0
      exact not_adj_of_cliqueFree_three hcf (hc_adj 0) (h3 ▸ hc_adj 2).symm (hc_adj 1)
  have hk_eq : k = 5 := by
    by_contra hne
    rcases hk_odd with ⟨m, hm⟩
    have hk_ge_7 : 7 ≤ k := by omega
    have hne03 : c 0 ≠ c 3 := fun heq ↦ by
      have h3 : k ≤ 3 := hk_min 3 ⟨1, rfl⟩ (hclosed 3 c heq.symm hc_adj)
      omega
    have hnadj03 : ¬ G.Adj (c 0) (c 3) := fun hadj ↦ by
      let f : ℕ → V := fun n ↦ if n = 0 then c 0 else c (n + 2)
      have hfL : f (k - 2) = f 0 := by
        simp only [f, show k - 2 ≠ 0 by omega, ↓reduceIte,
          show k - 2 + 2 = 0 + k by omega, hc_per 0]
      have hfadj : ∀ n, G.Adj (f n) (f (n + 1)) := fun n ↦ by
        by_cases h0 : n = 0
        · subst h0; simpa [f] using hadj
        · simp only [f, h0, Nat.succ_ne_zero, ↓reduceIte,
            show n + 1 + 2 = n + 2 + 1 by omega]
          exact hc_adj (n + 2)
      have hle := hk_min (k - 2) ⟨m - 1, by omega⟩ (hclosed (k - 2) f hfL hfadj)
      omega
    obtain ⟨w, hw0, hw3⟩ := hdiam (c 0) (c 3) hne03 hnadj03
    let q : G.Walk (c 0) (c 0) :=
      Walk.cons (hc_adj 0) (Walk.cons (hc_adj 1) (Walk.cons (hc_adj 2)
        (Walk.cons hw3 (Walk.cons hw0.symm Walk.nil))))
    have h5 := hk_min 5 ⟨2, rfl⟩ ⟨c 0, q, rfl⟩
    omega
  have h01 := hc_adj 0; have h12 := hc_adj 1; have h23 := hc_adj 2; have h34 := hc_adj 3
  have h40 : G.Adj (c 4) (c 0) := by
    have h := hc_adj 4; rwa [show 4 + 1 = 0 + k by omega, hc_per 0] at h
  have hn02 := not_adj_of_cliqueFree_three hcf h01.symm h12
  have hn13 := not_adj_of_cliqueFree_three hcf h12.symm h23
  have hn24 := not_adj_of_cliqueFree_three hcf h23.symm h34
  have hn30 := not_adj_of_cliqueFree_three hcf h34.symm h40
  have hn41 := not_adj_of_cliqueFree_three hcf h40.symm h01
  have hne02 : c 0 ≠ c 2 := fun h ↦ hn30 (h ▸ h23.symm)
  have hne13 : c 1 ≠ c 3 := fun h ↦ hn41 (h ▸ h34.symm)
  have hne24 : c 2 ≠ c 4 := fun h ↦ hn02 (h ▸ h40.symm)
  have hne30 : c 3 ≠ c 0 := fun h ↦ hn13 (h ▸ h01.symm)
  have hne41 : c 4 ≠ c 1 := fun h ↦ hn24 (h ▸ h12.symm)
  have hinj : Function.Injective (fun i : Fin 5 ↦ c i.val) := by
    intro i j hij
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl | exact (h01.ne hij).elim | exact (h01.ne hij.symm).elim
      | exact (h12.ne hij).elim | exact (h12.ne hij.symm).elim
      | exact (h23.ne hij).elim | exact (h23.ne hij.symm).elim
      | exact (h34.ne hij).elim | exact (h34.ne hij.symm).elim
      | exact (h40.ne hij).elim | exact (h40.ne hij.symm).elim
      | exact (hne02 hij).elim | exact (hne02 hij.symm).elim
      | exact (hne13 hij).elim | exact (hne13 hij.symm).elim
      | exact (hne24 hij).elim | exact (hne24 hij.symm).elim
      | exact (hne30 hij).elim | exact (hne30 hij.symm).elim
      | exact (hne41 hij).elim | exact (hne41 hij.symm).elim
  refine ⟨⟨⟨fun i : Fin 5 ↦ c i.val, hinj⟩, fun {i j} ↦ ?_⟩⟩
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [cycleGraph_adj, Function.Embedding.coeFn_mk]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
    | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
    | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
    | exact iff_of_true h34 (by decide) | exact iff_of_true h34.symm (by decide)
    | exact iff_of_true h40 (by decide) | exact iff_of_true h40.symm (by decide)
    | exact iff_of_false hn02 (by decide) | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
    | exact iff_of_false hn13 (by decide) | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
    | exact iff_of_false hn24 (by decide) | exact iff_of_false (fun h ↦ hn24 h.symm) (by decide)
    | exact iff_of_false hn30 (by decide) | exact iff_of_false (fun h ↦ hn30 h.symm) (by decide)
    | exact iff_of_false hn41 (by decide) | exact iff_of_false (fun h ↦ hn41 h.symm) (by decide)

end InducedFiveCycle

section MainTheorems

private lemma cycleFive_adj_sub_one_of_nonadj_ne_add_two {i j : Fin 5}
    (hnadj : ¬ (cycleGraph 5).Adj i j) (hne2 : i ≠ j + 2) :
    (cycleGraph 5).Adj i (j - 1) := by
  rw [cycleFive_adj_iff_sub] at hnadj ⊢
  rcases fin5_cases (j - i) with h | h | h | h | h
  · rw [sub_right_comm, h]; decide
  · exact (hnadj (Or.inl h)).elim
  · rw [sub_right_comm, h]; decide
  · exfalso
    apply hne2
    have h1 : i - j = 2 := by rw [← neg_sub, h]; decide
    exact (eq_add_of_sub_eq h1).trans (add_comm 2 j)
  · exact (hnadj (Or.inr h)).elim

private lemma cycleFive_adj_add_one_of_nonadj_ne_add_three {i j : Fin 5}
    (hnadj : ¬ (cycleGraph 5).Adj i j) (hne3 : i ≠ j + 3) :
    (cycleGraph 5).Adj i (j + 1) := by
  rw [cycleFive_adj_iff_sub] at hnadj ⊢
  rcases fin5_cases (j - i) with h | h | h | h | h
  · rw [add_sub_right_comm, h]; decide
  · exact (hnadj (Or.inl h)).elim
  · exfalso
    apply hne3
    have h1 : i - j = 3 := by rw [← neg_sub, h]; decide
    exact (eq_add_of_sub_eq h1).trans (add_comm 3 j)
  · rw [add_sub_right_comm, h]; decide
  · exact (hnadj (Or.inr h)).elim

/-- **Wang–Yang–Zhao second-order non-edge codegree `C_5`-homomorphism theorem**
(proved unconditionally under standard Lean axioms): every finite triangle-free simple graph `G`
on `V` in which every pair of distinct non-adjacent vertices has strictly more than
`⌊Fintype.card V / 8⌋` common neighbors admits a graph homomorphism into `cycleGraph 5`. -/
theorem nonempty_hom_cycleGraph_five_of_commonNeighbors_gt {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hcodeg : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      Fintype.card V / 8 < #(G.neighborFinset u ∩ G.neighborFinset v)) :
    Nonempty (G →g cycleGraph 5) := by
  by_cases hc : G.Colorable 2
  · obtain ⟨col⟩ := hc
    let emb : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 5 :=
      { toFun := fun i ↦ if i = 0 then 0 else 1
        map_rel' := fun {a b} hab ↦ by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · decide
          · decide
          · exact absurd rfl hab }
    exact ⟨emb.comp col⟩
  · have hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w :=
      fun u v hne hnadj ↦ by
        have hpos : 0 < #(G.neighborFinset u ∩ G.neighborFinset v) :=
          lt_of_le_of_lt (Nat.zero_le _) (hcodeg u v hne hnadj)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
        exact ⟨w, (G.mem_neighborFinset _ _).mp hwu, (G.mem_neighborFinset _ _).mp hwv⟩
    obtain ⟨C⟩ := exists_cycleGraph_five_embedding_of_diam_two hcf hdiam hc
    have hD0 : cD G C = ∅ := cD_eq_empty hcf hcodeg C
    have hcov : ∀ w : V, (∃ i : Fin 5, w ∈ cA G C i) ∨ (∃ i : Fin 5, w ∈ cB G C i) := fun w ↦ by
      rcases mem_partition hcf C w with h | h | hd
      · exact Or.inl h
      · exact Or.inr h
      · rw [hD0] at hd; exact (Finset.notMem_empty w hd).elim
    classical
    let f : V → Fin 5 := fun w ↦
      if hA : ∃ i : Fin 5, w ∈ cA G C i then hA.choose
      else
        let hB : ∃ i : Fin 5, w ∈ cB G C i := (hcov w).resolve_left hA
        let i := hB.choose
        if G.neighborFinset w ∩ cA G C (i + 2) = ∅ then i - 1 else i + 1
    have hfA : ∀ {w : V} {i : Fin 5}, w ∈ cA G C i → f w = i := fun {w i} hw ↦ by
      have hA : ∃ j : Fin 5, w ∈ cA G C j := ⟨i, hw⟩
      simp only [f, hA, ↓reduceDIte]
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_cA_cA hcf C hne) hA.choose_spec hw
    have hfB : ∀ {w : V} {i : Fin 5}, w ∈ cB G C i →
        f w = if G.neighborFinset w ∩ cA G C (i + 2) = ∅ then i - 1 else i + 1 :=
      fun {w i} hw ↦ by
        have hnotA : ¬ ∃ j : Fin 5, w ∈ cA G C j := fun ⟨j, hj⟩ ↦
          Finset.disjoint_left.mp (disjoint_cA_cB C j i) hj hw
        have hB : ∃ j : Fin 5, w ∈ cB G C j := ⟨i, hw⟩
        have hch : hB.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_cB_cB C hne) hB.choose_spec hw
        simp only [f, hnotA, ↓reduceDIte, hch]
    refine ⟨{ toFun := f, map_rel' := ?_ }⟩
    intro u w huw
    rcases hcov u with ⟨i, hui⟩ | ⟨i, hui⟩ <;> rcases hcov w with ⟨j, hwj⟩ | ⟨j, hwj⟩
    · rw [hfA hui, hfA hwj]
      by_contra hnadj
      exact not_adj_cA_cA_of_nonadj hcf hnadj hui hwj huw
    · rw [hfA hui, hfB hwj]
      have hnot_adj : ¬ (cycleGraph 5).Adj i j := fun h ↦
        not_adj_cA_cB_of_adj hcf h hui hwj huw
      by_cases hneg : G.neighborFinset w ∩ cA G C (j + 2) = ∅
      · simp only [hneg, ↓reduceIte]
        have hne2 : i ≠ j + 2 := fun h ↦ by
          subst h
          have hmem : u ∈ G.neighborFinset w ∩ cA G C (j + 2) :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw.symm, hui⟩
          rw [hneg] at hmem; exact Finset.notMem_empty u hmem
        exact cycleFive_adj_sub_one_of_nonadj_ne_add_two hnot_adj hne2
      · simp only [hneg, ↓reduceIte]
        have hpos : G.neighborFinset w ∩ cA G C (j + 3) = ∅ :=
          (not_both_adj_cA_of_mem_cB hcf hcodeg C hwj).resolve_left hneg
        have hne3 : i ≠ j + 3 := fun h ↦ by
          subst h
          have hmem : u ∈ G.neighborFinset w ∩ cA G C (j + 3) :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw.symm, hui⟩
          rw [hpos] at hmem; exact Finset.notMem_empty u hmem
        exact cycleFive_adj_add_one_of_nonadj_ne_add_three hnot_adj hne3
    · rw [hfB hui, hfA hwj]
      have hnot_adj : ¬ (cycleGraph 5).Adj j i := fun h ↦
        not_adj_cA_cB_of_adj hcf h hwj hui huw.symm
      by_cases hneg : G.neighborFinset u ∩ cA G C (i + 2) = ∅
      · simp only [hneg, ↓reduceIte]
        have hne2 : j ≠ i + 2 := fun h ↦ by
          subst h
          have hmem : w ∈ G.neighborFinset u ∩ cA G C (i + 2) :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hwj⟩
          rw [hneg] at hmem; exact Finset.notMem_empty w hmem
        exact (cycleFive_adj_sub_one_of_nonadj_ne_add_two hnot_adj hne2).symm
      · simp only [hneg, ↓reduceIte]
        have hpos : G.neighborFinset u ∩ cA G C (i + 3) = ∅ :=
          (not_both_adj_cA_of_mem_cB hcf hcodeg C hui).resolve_left hneg
        have hne3 : j ≠ i + 3 := fun h ↦ by
          subst h
          have hmem : w ∈ G.neighborFinset u ∩ cA G C (i + 3) :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hwj⟩
          rw [hpos] at hmem; exact Finset.notMem_empty w hmem
        exact (cycleFive_adj_add_one_of_nonadj_ne_add_three hnot_adj hne3).symm
    · rw [hfB hui, hfB hwj]
      have hij : i ≠ j := fun h ↦ by subst h; exact not_adj_cB_same hcf hui hwj huw
      have hdiff : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
        rcases fin5_cases (j - i) with h | h | h | h | h
        · exact (hij (sub_eq_zero.mp h).symm).elim
        · exact Or.inl ((eq_add_of_sub_eq h).trans (add_comm 1 i))
        · exact Or.inr (Or.inr (Or.inl ((eq_add_of_sub_eq h).trans (add_comm 2 i))))
        · right; right; right
          have h1 : i - j = 2 := by rw [← neg_sub, h]; decide
          exact (eq_add_of_sub_eq h1).trans (add_comm 2 j)
        · right; left
          have h1 : i - j = 1 := by rw [← neg_sub, h]; decide
          exact (eq_add_of_sub_eq h1).trans (add_comm 1 j)
      rcases hdiff with rfl | rfl | rfl | rfl
      · by_cases hu_neg : G.neighborFinset u ∩ cA G C (i + 2) = ∅ <;>
          by_cases hw_neg : G.neighborFinset w ∩ cA G C (i + 1 + 2) = ∅
        · simp only [hu_neg, hw_neg, ↓reduceIte, add_sub_cancel_right]
          exact (cycleFive_adj_sub_one i).symm
        · exfalso
          have hw_pos : G.neighborFinset w ∩ cA G C (i + 1 + 3) = ∅ :=
            (not_both_adj_cA_of_mem_cB hcf hcodeg C hwj).resolve_left hw_neg
          have h4 : i + 1 + 3 = i + 4 := by rw [add_assoc]; rfl
          rw [h4] at hw_pos
          exact not_adj_cB_succ hcf hcodeg C hui hwj huw hu_neg hw_pos
        · simp only [hu_neg, hw_neg, ↓reduceIte, add_sub_cancel_right]
          exact (cycleFive_adj_add_one i).symm
        · simp only [hu_neg, hw_neg, ↓reduceIte]
          exact cycleFive_adj_add_one (i + 1)
      · by_cases hu_neg : G.neighborFinset u ∩ cA G C (j + 1 + 2) = ∅ <;>
          by_cases hw_neg : G.neighborFinset w ∩ cA G C (j + 2) = ∅
        · simp only [hu_neg, hw_neg, ↓reduceIte, add_sub_cancel_right]
          exact cycleFive_adj_sub_one j
        · simp only [hu_neg, hw_neg, ↓reduceIte, add_sub_cancel_right]
          exact cycleFive_adj_add_one j
        · exfalso
          have hu_pos : G.neighborFinset u ∩ cA G C (j + 1 + 3) = ∅ :=
            (not_both_adj_cA_of_mem_cB hcf hcodeg C hui).resolve_left hu_neg
          have h4 : j + 1 + 3 = j + 4 := by rw [add_assoc]; rfl
          rw [h4] at hu_pos
          exact not_adj_cB_succ hcf hcodeg C hwj hui huw.symm hw_neg hu_pos
        · simp only [hu_neg, hw_neg, ↓reduceIte]
          exact (cycleFive_adj_add_one (j + 1)).symm
      · have hu_not_pos : G.neighborFinset u ∩ cA G C (i + 3) ≠ ∅ := fun h ↦
          not_adj_cB_add_two_of_disjoint_add_three hcf hcodeg C hui hwj huw h
        have hu_neg : G.neighborFinset u ∩ cA G C (i + 2) = ∅ :=
          (not_both_adj_cA_of_mem_cB hcf hcodeg C hui).resolve_right hu_not_pos
        have hw_not_neg : G.neighborFinset w ∩ cA G C (i + 2 + 2) ≠ ∅ := fun h ↦ by
          have h4 : i + 2 + 2 = i + 4 := by rw [add_assoc]; rfl
          rw [h4] at h
          exact not_adj_cB_add_two_of_disjoint_target_add_two hcf hcodeg C hui hwj huw h
        simp only [hu_neg, hw_not_neg, ↓reduceIte]
        rw [cycleFive_adj_iff_sub, add_assoc, add_sub_sub_cancel]
        decide
      · have hw_not_pos : G.neighborFinset w ∩ cA G C (j + 3) ≠ ∅ := fun h ↦
          not_adj_cB_add_two_of_disjoint_add_three hcf hcodeg C hwj hui huw.symm h
        have hw_neg : G.neighborFinset w ∩ cA G C (j + 2) = ∅ :=
          (not_both_adj_cA_of_mem_cB hcf hcodeg C hwj).resolve_right hw_not_pos
        have hu_not_neg : G.neighborFinset u ∩ cA G C (j + 2 + 2) ≠ ∅ := fun h ↦ by
          have h4 : j + 2 + 2 = j + 4 := by rw [add_assoc]; rfl
          rw [h4] at h
          exact not_adj_cB_add_two_of_disjoint_target_add_two hcf hcodeg C hwj hui huw.symm h
        simp only [hu_not_neg, hw_neg, ↓reduceIte]
        rw [cycleFive_adj_iff_sub, add_assoc, sub_add_eq_sub_sub, sub_sub_cancel_left]
        decide

example : Nonempty (cycleGraph 5 →g cycleGraph 5) := by
  refine nonempty_hom_cycleGraph_five_of_commonNeighbors_gt (cycleGraph 5) ?_ ?_
  · intro s hs
    obtain ⟨hcl, hcard⟩ := hs
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hab' := hcl (by simp) (by simp) hab
    have hac' := hcl (by simp) (by simp) hac
    have hbc' := hcl (by simp) (by simp) hbc
    revert a b c
    decide
  · intro u v hne hnadj
    revert u v
    decide

end MainTheorems

end SimpleGraph

end PaperLib
