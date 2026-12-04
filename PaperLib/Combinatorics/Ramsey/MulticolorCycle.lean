/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Multicolor Cycle Ramsey Numbers: Small Values, Even-Cycle Bounds, and Odd-Cycle Doubling

This module develops unconditional results (under standard Lean axioms) for two-color and
multicolor cycle Ramsey numbers `SimpleGraph.edgeRamseyNumber` and
`SimpleGraph.edgeRamseyNumber₂` on `SimpleGraph.cycleGraph`:

1. **Single-color and exact small diagonal cycle Ramsey numbers**:
   - `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_unique` and
     `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_fin_one`: $R_1(C_n) = n$.
   - `PaperLib.SimpleGraph.edgeRamseyNumber_fin_two_const`: consistency between diagonal `Fin 2`
     multicolor graph Ramsey numbers and `SimpleGraph.edgeRamseyNumber₂`.
   - `PaperLib.SimpleGraph.edgeRamseyNumber₂_cycleGraph_three` and
     `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_three_fin_two`: $R(C_3, C_3) = 6$.
   - `PaperLib.SimpleGraph.card_edgeFinset_le_seven_of_free_cycleGraph_four`,
     `PaperLib.SimpleGraph.edgeRamseyNumber₂_cycleGraph_four`, and
     `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_four_fin_two`: every $6$-vertex $C_4$-free
     graph has at most $7$ edges, and $R(C_4, C_4) = 6$ (Chvátal–Harary 1972).
2. **Unconditional Bondy–Simonovits linear multicolor bound for even cycles**:
   - `PaperLib.SimpleGraph.half_mul_sub_one_le_of_not_isEdgeRamsey_cycleGraph_two_mul`: if $K_N$
     admits a $c$-edge-coloring avoiding $C_{2k}$ ($c \ge 1$, $k \ge 2$), then
     $N(N - 1)/2 \le 18 c k N^{1 + 1/k}$.
   - `PaperLib.SimpleGraph.bondy_simonovits_even_cycleRamsey`: for every $c \ge 1$, there exists
     $g(k) = o(k)$ as $k \to \infty$ such that $R_c(C_{2k}) \le 36 c k + g(k)$ for all $k \ge 2$.
3. **Recursive bipartite doubling lower bound and odd-cycle sharpness**:
   - `PaperLib.SimpleGraph.free_cycleGraph_of_isBipartite_of_odd`: bipartite graphs contain no odd
     cycle $C_n$ ($n \ge 3$).
   - `PaperLib.SimpleGraph.two_pow_mul_sub_one_lt_edgeRamseyNumber_cycleGraph`: for all $c \ge 1$
     and odd $n \ge 3$, $2^{c - 1}(n - 1) < R_c(C_n)$.
   - `PaperLib.SimpleGraph.not_odd_cycleRamsey_bound_linear_c` and
     `PaperLib.SimpleGraph.not_even_cycleRamsey_bound_for_odd`: for every $c \ge 4$, no
     $g(n) = o(n)$ can satisfy $R_c(C_n) \le c n + g(n)$ across odd $n \ge 3$ (or all $n \ge 3$),
     demonstrating sharpness of the even-parity hypothesis in the $c n + o(n)$ even-cycle bound.

## Main results

- `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_unique`,
  `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_fin_one`: single-color cycle Ramsey evaluations.
- `PaperLib.SimpleGraph.edgeRamseyNumber_fin_two_const`: diagonal `Fin 2` consistency with
  `SimpleGraph.edgeRamseyNumber₂`.
- `PaperLib.SimpleGraph.edgeRamseyNumber₂_cycleGraph_three`,
  `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_three_fin_two`: $R(C_3, C_3) = 6$.
- `PaperLib.SimpleGraph.card_edgeFinset_le_seven_of_free_cycleGraph_four`,
  `PaperLib.SimpleGraph.edgeRamseyNumber₂_cycleGraph_four`,
  `PaperLib.SimpleGraph.edgeRamseyNumber_cycleGraph_four_fin_two`: $6$-vertex $C_4$-free Turán
  bound and $R(C_4, C_4) = 6$.
- `PaperLib.SimpleGraph.half_mul_sub_one_le_of_not_isEdgeRamsey_cycleGraph_two_mul`,
  `PaperLib.SimpleGraph.bondy_simonovits_even_cycleRamsey`: unconditional Bondy–Simonovits
  multicolor even-cycle upper bound $R_c(C_{2k}) \le 36 c k + o(k)$.
- `PaperLib.SimpleGraph.free_cycleGraph_of_isBipartite_of_odd`,
  `PaperLib.SimpleGraph.two_pow_mul_sub_one_lt_edgeRamseyNumber_cycleGraph`,
  `PaperLib.SimpleGraph.not_odd_cycleRamsey_bound_linear_c`,
  `PaperLib.SimpleGraph.not_even_cycleRamsey_bound_for_odd`: odd-cycle exponential lower bound
  $2^{c - 1}(n - 1) < R_c(C_n)$ and refutation of $c n + o(n)$ for $c \ge 4$.

## References

- [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, doi:10.1007/978-3-662-70107-2.
- J. A. Bondy and M. Simonovits, *Cycles of even length in graphs*, J. Combin. Theory Ser. B **16**
  (1974), 97–105.
- V. Chvátal and F. Harary, *Generalized Ramsey theory for graphs, III: Small off-diagonal
  numbers*, Pacific J. Math. **41** (1972), 335–345.

## Tags

graph theory, Ramsey theory, cycle Ramsey number, Bondy–Simonovits theorem, bipartite doubling
-/

public section

open Finset Filter Asymptotics SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Single-Color and Exact Small Diagonal Cycle Ramsey Numbers -/

section SmallCycleRamsey

/-- Over a singleton color palette `[Unique κ]`, the multicolor Ramsey number of `cycleGraph n`
equals `n` for every `n : ℕ`. -/
@[simp]
theorem edgeRamseyNumber_cycleGraph_unique {κ : Type*} [Unique κ] (n : ℕ) :
    edgeRamseyNumber (fun _ : κ ↦ cycleGraph n) = n := by
  apply le_antisymm
  · rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    intro C
    refine ⟨default, ?_⟩
    have hlg : C.labelGraph default = ⊤ := by
      ext x y
      simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
      exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, Subsingleton.elim _ _⟩⟩
    rw [hlg]
    exact ⟨Copy.ofLE (cycleGraph n) ⊤ le_top⟩
  · by_contra! hlt
    obtain ⟨_, ⟨f⟩⟩ :=
      isEdgeRamsey_iff.mp (isEdgeRamsey_top_edgeRamseyNumber (fun _ : κ ↦ cycleGraph n)) default
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- Single-color cycle Ramsey number over `Fin 1`: for every `n : ℕ`,
`edgeRamseyNumber (fun _ : Fin 1 ↦ cycleGraph n) = n`. -/
theorem edgeRamseyNumber_cycleGraph_fin_one (n : ℕ) :
    edgeRamseyNumber (fun _ : Fin 1 ↦ cycleGraph n) = n :=
  edgeRamseyNumber_cycleGraph_unique (κ := Fin 1) n

/-- Diagonal `Fin 2` consistency: for any finite simple graph `H`, the `Fin 2` multicolor Ramsey
number of the constant family `fun _ : Fin 2 ↦ H` agrees with `edgeRamseyNumber₂ H H`. -/
theorem edgeRamseyNumber_fin_two_const {W : Type*} [Finite W] (H : SimpleGraph W) :
    edgeRamseyNumber (fun _ : Fin 2 ↦ H) = edgeRamseyNumber₂ H H := by
  apply le_antisymm
  · rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    exact fun C ↦ (isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_edgeRamseyNumber₂ H H) C).elim
      (⟨0, ·⟩) (⟨1, ·⟩)
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    obtain ⟨i, hi⟩ :=
      isEdgeRamsey_iff.mp (isEdgeRamsey_top_edgeRamseyNumber (fun _ : Fin 2 ↦ H)) C
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- Exact two-color triangle Ramsey number `R(C_3, C_3) = 6`. -/
@[simp, grind =]
theorem edgeRamseyNumber₂_cycleGraph_three :
    edgeRamseyNumber₂ (cycleGraph 3) (cycleGraph 3) = 6 := by
  rw [cycleGraph_three_eq_top, ← cliqueRamsey_def, cliqueRamsey_three_three]

/-- Exact `Fin 2` multicolor triangle Ramsey number `R_2(C_3) = 6`. -/
@[simp, grind =]
theorem edgeRamseyNumber_cycleGraph_three_fin_two :
    edgeRamseyNumber (fun _ : Fin 2 ↦ cycleGraph 3) = 6 := by
  rw [edgeRamseyNumber_fin_two_const, edgeRamseyNumber₂_cycleGraph_three]

private lemma lt_edgeRamseyNumber₂_of_free {V W₀ W₁ : Type*} [Fintype V] [Finite W₀] [Finite W₁]
    (G : SimpleGraph V) {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.Free Gᶜ) (h₁ : H₁.Free G) :
    Fintype.card V < edgeRamseyNumber₂ H₀ H₁ := by
  classical
  rw [← not_le, edgeRamseyNumber₂_le_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁ :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hR' G.toTopEdgeLabeling with hc₀ | hc₁
  · rw [G.toTopEdgeLabeling_labelGraph_compl] at hc₀
    exact h₀ hc₀
  · rw [G.toTopEdgeLabeling_labelGraph] at hc₁
    exact h₁ hc₁

private lemma free_cycleGraph_four_cycleGraph_five :
    (cycleGraph 4).Free (cycleGraph 5) := by
  rintro ⟨f⟩
  have hpair : ∀ u v : Fin 5, u ≠ v →
      ((cycleGraph 5).neighborFinset u ∩ (cycleGraph 5).neighborFinset v).card ≤ 1 := by decide
  have hmem1 : f 1 ∈ (cycleGraph 5).neighborFinset (f 0) ∩ (cycleGraph 5).neighborFinset (f 2) :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (f.toHom.map_adj (by decide)),
      (mem_neighborFinset _ _ _).mpr (f.toHom.map_adj (by decide))⟩
  have hmem3 : f 3 ∈ (cycleGraph 5).neighborFinset (f 0) ∩ (cycleGraph 5).neighborFinset (f 2) :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (f.toHom.map_adj (by decide)),
      (mem_neighborFinset _ _ _).mpr (f.toHom.map_adj (by decide))⟩
  have hgt : 1 < ((cycleGraph 5).neighborFinset (f 0) ∩ (cycleGraph 5).neighborFinset (f 2)).card :=
    one_lt_card.mpr ⟨f 1, hmem1, f 3, hmem3, f.injective.ne (by decide)⟩
  exact (lt_of_le_of_lt (hpair (f 0) (f 2) (f.injective.ne (by decide))) hgt).false

private def cycleGraphFiveComplIso : (cycleGraph 5)ᶜ ≃g cycleGraph 5 where
  toFun x := ⟨(2 * x.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun y := ⟨(3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> decide
  right_inv y := by fin_cases y <;> decide
  map_rel_iff' {a b} := by revert a b; decide

private lemma card_common_neighbors_le_one_of_free_cycleGraph_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 4).Free G) {u w : V} (huw : u ≠ w) :
    (G.neighborFinset u ∩ G.neighborFinset w).card ≤ 1 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
  obtain ⟨hux, hwx⟩ := mem_inter.mp hx
  obtain ⟨huy, hwy⟩ := mem_inter.mp hy
  rw [mem_neighborFinset] at hux hwx huy hwy
  let f : Fin 4 → V := ![u, x, w, y]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, hux.ne, hux.ne.symm, huw.symm,
      huy.ne, huy.ne.symm, hwx.ne, hwx.ne.symm, hxy.symm, hwy.ne, hwy.ne.symm]
  have hf_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd hij (by decide)
      | exact hux | exact hux.symm
      | exact huy | exact huy.symm
      | exact hwx | exact hwx.symm
      | exact hwy | exact hwy.symm
  exact hfree ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma sum_card_inter_neighborFinset_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (∑ x ∈ S, (S ∩ G.neighborFinset x).card) := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hdeg (x : S) : (S ∩ G.neighborFinset x.1).card = H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ ⟨y, (mem_inter.mp hy).1⟩)
      (fun y hy ↦ (mem_neighborFinset H x ⟨y, (mem_inter.mp hy).1⟩).mpr
        ((mem_neighborFinset G x.1 y).mp (mem_inter.mp hy).2))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y hy ↦ ⟨y.1, mem_inter.mpr ⟨y.2, (mem_neighborFinset G x.1 y.1).mpr
        ((mem_neighborFinset H x y).mp hy)⟩, rfl⟩)
  have hsum : ∑ x ∈ S, (S ∩ G.neighborFinset x).card = ∑ x : S, H.degree x := by
    rw [← Finset.sum_coe_sort S (fun x ↦ (S ∩ G.neighborFinset x).card)]
    exact Finset.sum_congr rfl fun x _ ↦ hdeg x
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma sum_degrees_le_fourteen_of_free_cycleGraph_four_of_three_le_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hfree : (cycleGraph 4).Free G)
    {u : V} (hu3 : 3 ≤ G.degree u) :
    ∑ v : V, G.degree v ≤ 14 := by
  classical
  -- Step 1: Partition `V \ {u}` into `N = N(u)` and `R = (V \ {u}) \ N`.
  set N : Finset V := G.neighborFinset u
  set R : Finset V := (Finset.univ.erase u) \ N
  set d : ℕ := N.card
  have hd_eq : G.degree u = d := (G.card_neighborFinset_eq_degree u).symm
  have hd_lt : d < 6 := by rw [← hd_eq, ← hcard]; exact G.degree_lt_card_verts u
  have huN : u ∉ N := G.notMem_neighborFinset_self u
  have huR : u ∉ R := fun h ↦ (mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisjNR : Disjoint N R := disjoint_sdiff_self_right
  have hunionNR : N ∪ R = Finset.univ.erase u := by
    ext v
    rw [mem_union, Finset.mem_sdiff, mem_erase]
    refine ⟨fun h ↦ ?_, fun ⟨hne, hvU⟩ ↦ ?_⟩
    · rcases h with hvN | ⟨hvE, _⟩
      · exact ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hvN)).symm, mem_univ v⟩
      · exact hvE
    · by_cases hvN : v ∈ N
      · exact Or.inl hvN
      · exact Or.inr ⟨⟨hne, hvU⟩, hvN⟩
  have hcardR : R.card = 5 - d := by
    have hc1 : (N ∪ R).card = d + R.card := card_union_of_disjoint hdisjNR
    have hc2 : (Finset.univ.erase u).card = 5 := by
      rw [card_erase_of_mem (mem_univ u), card_univ, hcard]
    rw [hunionNR, hc2] at hc1
    omega
  have huniv_part : (Finset.univ : Finset V) = insert u (N ∪ R) := by
    rw [hunionNR, insert_erase (mem_univ u)]
  -- Step 2: Express degrees of vertices in `N` and `R` along `{u} ⊔ N ⊔ R`.
  have hdeg_x : ∀ x ∈ N,
      G.degree x = 1 + (N ∩ G.neighborFinset x).card + (R ∩ G.neighborFinset x).card := by
    intro x hx
    have hux : u ∈ G.neighborFinset x :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hx).symm
    have hsplit : G.neighborFinset x =
        insert u ((N ∩ G.neighborFinset x) ∪ (R ∩ G.neighborFinset x)) := by
      ext z
      simp only [mem_insert, mem_union, mem_inter]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · by_cases hzu : z = u
        · exact Or.inl hzu
        · have hzNR : z ∈ N ∪ R := by rw [hunionNR]; exact mem_erase.mpr ⟨hzu, mem_univ z⟩
          rcases mem_union.mp hzNR with hzN | hzR
          · exact Or.inr (Or.inl ⟨hzN, hz⟩)
          · exact Or.inr (Or.inr ⟨hzR, hz⟩)
      · rcases hz with rfl | ⟨_, hzN⟩ | ⟨_, hzR⟩
        · exact hux
        · exact hzN
        · exact hzR
    have hu_not : u ∉ (N ∩ G.neighborFinset x) ∪ (R ∩ G.neighborFinset x) := by
      simp only [mem_union, mem_inter, not_or, not_and]
      exact ⟨fun h _ ↦ huN h, fun h _ ↦ huR h⟩
    have hd_sub : Disjoint (N ∩ G.neighborFinset x) (R ∩ G.neighborFinset x) :=
      hdisjNR.mono inter_subset_left inter_subset_left
    conv_lhs => rw [← card_neighborFinset_eq_degree, hsplit]
    rw [card_insert_of_notMem hu_not, card_union_of_disjoint hd_sub]
    omega
  have hdeg_r : ∀ r ∈ R,
      G.degree r = (N ∩ G.neighborFinset r).card + (R ∩ G.neighborFinset r).card := by
    intro r hr
    have hur : u ∉ G.neighborFinset r := fun h ↦
      (Finset.mem_sdiff.mp hr).2
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp h).symm)
    have hsplit : G.neighborFinset r =
        (N ∩ G.neighborFinset r) ∪ (R ∩ G.neighborFinset r) := by
      ext z
      simp only [mem_union, mem_inter]
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim And.right And.right⟩
      have hzu : z ≠ u := fun h ↦ hur (h ▸ hz)
      have hzNR : z ∈ N ∪ R := by rw [hunionNR]; exact mem_erase.mpr ⟨hzu, mem_univ z⟩
      exact (mem_union.mp hzNR).elim (fun h ↦ Or.inl ⟨h, hz⟩) (fun h ↦ Or.inr ⟨h, hz⟩)
    conv_lhs => rw [← card_neighborFinset_eq_degree, hsplit]
    rw [card_union_of_disjoint (hdisjNR.mono inter_subset_left inter_subset_left)]
  -- Step 3: Bound inner and cross adjacency sums using `C₄`-freeness and parity.
  have hNN_le : ∑ x ∈ N, (N ∩ G.neighborFinset x).card ≤ 2 * (d / 2) := by
    have hle_d : ∑ x ∈ N, (N ∩ G.neighborFinset x).card ≤ d := by
      calc ∑ x ∈ N, (N ∩ G.neighborFinset x).card
          ≤ ∑ _x ∈ N, 1 := Finset.sum_le_sum fun x hx ↦
            card_common_neighbors_le_one_of_free_cycleGraph_four hfree
              (G.ne_of_adj ((mem_neighborFinset _ _ _).mp hx))
        _ = d := by simp [d]
    obtain ⟨m, hm⟩ := sum_card_inter_neighborFinset_even G N
    omega
  have hcross_eq : ∑ x ∈ N, (R ∩ G.neighborFinset x).card =
      ∑ r ∈ R, (N ∩ G.neighborFinset r).card := by
    have h1 (A B : Finset V) :
        ∑ a ∈ A, (B ∩ G.neighborFinset a).card =
          ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [show B ∩ G.neighborFinset a = B.filter (G.Adj a) by
          ext b; simp [mem_inter, mem_neighborFinset], Finset.card_filter]
    rw [h1 N R, h1 R N, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      simp only [G.adj_comm]
  have hNR_le : ∑ r ∈ R, (N ∩ G.neighborFinset r).card ≤ 5 - d := by
    calc ∑ r ∈ R, (N ∩ G.neighborFinset r).card
        ≤ ∑ _r ∈ R, 1 := Finset.sum_le_sum fun r hr ↦
          card_common_neighbors_le_one_of_free_cycleGraph_four hfree
            (mem_erase.mp (Finset.mem_sdiff.mp hr).1).1.symm
      _ = 5 - d := by simp [hcardR]
  have hRR_le : ∑ r ∈ R, (R ∩ G.neighborFinset r).card ≤ (5 - d) * (5 - d - 1) := by
    calc ∑ r ∈ R, (R ∩ G.neighborFinset r).card
        ≤ ∑ _r ∈ R, (5 - d - 1) := Finset.sum_le_sum fun r hr ↦ by
          have hsub : R ∩ G.neighborFinset r ⊆ R.erase r := fun z hz ↦ by
            obtain ⟨hzR, hzr⟩ := mem_inter.mp hz
            exact mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hzr)).symm, hzR⟩
          calc (R ∩ G.neighborFinset r).card ≤ (R.erase r).card := card_le_card hsub
            _ = R.card - 1 := card_erase_of_mem hr
            _ = 5 - d - 1 := by rw [hcardR]
      _ = (5 - d) * (5 - d - 1) := by simp [hcardR]
  -- Step 4: Combine part bounds and dispatch `d ∈ {3, 4, 5}`.
  have hsum_split : ∑ v : V, G.degree v =
      d + (∑ x ∈ N, G.degree x) + (∑ r ∈ R, G.degree r) := by
    rw [huniv_part, sum_insert (by simp [mem_union, huN, huR]),
      sum_union hdisjNR, hd_eq, add_assoc]
  have hsum_N : ∑ x ∈ N, G.degree x ≤ d + 2 * (d / 2) + (5 - d) := by
    rw [Finset.sum_congr rfl hdeg_x, Finset.sum_add_distrib, Finset.sum_add_distrib, hcross_eq]
    have h1 : ∑ _x ∈ N, 1 = d := by simp [d]
    omega
  have hsum_R : ∑ r ∈ R, G.degree r ≤ (5 - d) + (5 - d) * (5 - d - 1) := by
    rw [Finset.sum_congr rfl hdeg_r, Finset.sum_add_distrib]
    omega
  rw [hd_eq] at hu3
  rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5) with hd | hd | hd
  · rw [hd] at hsum_split hsum_N hsum_R
    change ∑ x ∈ N, G.degree x ≤ 7 at hsum_N
    change ∑ r ∈ R, G.degree r ≤ 4 at hsum_R
    omega
  · rw [hd] at hsum_split hsum_N hsum_R
    change ∑ x ∈ N, G.degree x ≤ 9 at hsum_N
    change ∑ r ∈ R, G.degree r ≤ 1 at hsum_R
    omega
  · rw [hd] at hsum_split hsum_N hsum_R
    change ∑ x ∈ N, G.degree x ≤ 9 at hsum_N
    change ∑ r ∈ R, G.degree r ≤ 0 at hsum_R
    omega

/-- Every $6$-vertex simple graph avoiding `cycleGraph 4` has at most $7$ edges
($\mathrm{ex}(6; C_4) \le 7$). -/
theorem card_edgeFinset_le_seven_of_free_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hcard : Fintype.card V = 6)
    (hfree : (cycleGraph 4).Free G) :
    G.edgeFinset.card ≤ 7 := by
  have heq_inst : ∀ (i₁ i₂ : Fintype G.edgeSet),
      (@edgeFinset V G i₁).card = (@edgeFinset V G i₂).card := fun _ _ ↦
    congrArg Finset.card (by ext a; simp only [mem_edgeFinset])
  classical
  suffices hsum : ∑ v : V, G.degree v ≤ 14 by
    have h2 : 2 * G.edgeFinset.card = ∑ v : V, G.degree v := by
      convert G.sum_degrees_eq_twice_card_edges.symm using 2
      exact heq_inst _ _
    omega
  by_cases hmax : ∃ u : V, 3 ≤ G.degree u
  · obtain ⟨u, hu3⟩ := hmax
    exact sum_degrees_le_fourteen_of_free_cycleGraph_four_of_three_le_degree hcard hfree hu3
  · push Not at hmax
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by have := hmax v; omega
      _ = 12 := by simp [hcard]
      _ ≤ 14 := by decide

/-- Exact two-color $4$-cycle Ramsey number `R(C_4, C_4) = 6` (Chvátal–Harary 1972). -/
@[simp, grind =]
theorem edgeRamseyNumber₂_cycleGraph_four :
    edgeRamseyNumber₂ (cycleGraph 4) (cycleGraph 4) = 6 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    by_contra hno
    rw [not_or] at hno
    have h0 : (C.labelGraph 0).edgeFinset.card ≤ 7 :=
      card_edgeFinset_le_seven_of_free_cycleGraph_four (Fintype.card_fin 6) hno.1
    have h1 : (C.labelGraph 1).edgeFinset.card ≤ 7 :=
      card_edgeFinset_le_seven_of_free_cycleGraph_four (Fintype.card_fin 6) hno.2
    have hcov : (⊤ : SimpleGraph (Fin 6)).edgeFinset ⊆
        (C.labelGraph 0).edgeFinset ∪ (C.labelGraph 1).edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he
      rw [mem_union, mem_edgeFinset, mem_edgeFinset]
      induction e using Sym2.inductionOn with | hf x y =>
      change x ≠ y at he
      rcases (by have := (C.get x y he).isLt; omega :
          C.get x y he = 0 ∨ C.get x y he = 1) with hc0 | hc1
      · exact Or.inl ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨he, hc0⟩)
      · exact Or.inr ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨he, hc1⟩)
    have htop : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have hle := (card_le_card hcov).trans (card_union_le _ _)
    omega
  · have hcompl_free : (cycleGraph 4).Free (cycleGraph 5)ᶜ := fun h ↦
      free_cycleGraph_four_cycleGraph_five (h.trans cycleGraphFiveComplIso.isContained)
    have hlt := lt_edgeRamseyNumber₂_of_free (cycleGraph 5) hcompl_free
      free_cycleGraph_four_cycleGraph_five
    rw [Fintype.card_fin] at hlt
    omega

/-- Exact `Fin 2` multicolor $4$-cycle Ramsey number `R_2(C_4) = 6`. -/
@[simp, grind =]
theorem edgeRamseyNumber_cycleGraph_four_fin_two :
    edgeRamseyNumber (fun _ : Fin 2 ↦ cycleGraph 4) = 6 := by
  rw [edgeRamseyNumber_fin_two_const, edgeRamseyNumber₂_cycleGraph_four]

end SmallCycleRamsey

/-! ### 2. Unconditional Bondy–Simonovits Linear Multicolor Bound for Even Cycles -/

section BondySimonovitsMulticolor

/-- Edge-counting inequality from the Bondy–Simonovits even-cycle theorem: if $K_N$ ($N \in
\mathbb{N}$) admits a `Fin c`-edge-coloring avoiding `cycleGraph (2 * k)` ($c \ge 1$, $k \ge 2$),
then $(N (N - 1)) / 2 \le c \cdot 18 \cdot k \cdot N^{1 + 1 / k}$. -/
theorem half_mul_sub_one_le_of_not_isEdgeRamsey_cycleGraph_two_mul {c k N : ℕ}
    (hc : 1 ≤ c) (hk : 2 ≤ k)
    (hN : ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin c ↦ cycleGraph (2 * k))) :
    (N * (N - 1) : ℝ) / 2 ≤ (c : ℝ) * 18 * (k : ℝ) * (N : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  -- Step 1: Extract a `C_{2k}`-free `Fin c`-edge-coloring `C` covering all edges of `K_N`.
  rw [isEdgeRamsey_iff, not_forall] at hN
  obtain ⟨C, hC⟩ := hN
  rw [not_exists] at hC
  have hcov : (⊤ : SimpleGraph (Fin N)).edgeFinset ⊆
      Finset.univ.biUnion (fun i : Fin c ↦ (C.labelGraph i).edgeFinset) := by
    intro e he
    rw [mem_edgeFinset] at he
    rw [mem_biUnion]
    induction e using Sym2.inductionOn with | hf x y =>
    change x ≠ y at he
    exact ⟨C.get x y he, mem_univ _, mem_edgeFinset.mpr
      ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨he, rfl⟩)⟩
  -- Step 2: Express `|E(K_N)|` as `N * (N - 1) / 2` and bound each color class by Bondy–Simonovits.
  have hcard_top : ((⊤ : SimpleGraph (Fin N)).edgeFinset.card : ℝ) =
      (N * (N - 1) : ℝ) / 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have h2 : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have h2R : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    rcases N with _ | m
    · simp
    · push_cast at h2R ⊢
      linarith
  have hsum_nat : (⊤ : SimpleGraph (Fin N)).edgeFinset.card ≤
      ∑ i : Fin c, (C.labelGraph i).edgeFinset.card :=
    (card_le_card hcov).trans Finset.card_biUnion_le
  have hsum_real : ((⊤ : SimpleGraph (Fin N)).edgeFinset.card : ℝ) ≤
      ∑ i : Fin c, ((C.labelGraph i).edgeFinset.card : ℝ) := by exact_mod_cast hsum_nat
  rw [hcard_top] at hsum_real
  refine hsum_real.trans ?_
  calc ∑ i : Fin c, ((C.labelGraph i).edgeFinset.card : ℝ)
      ≤ ∑ _i : Fin c, (extremalNumber N (cycleGraph (2 * k)) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hex : (C.labelGraph i).edgeFinset.card ≤ extremalNumber N (cycleGraph (2 * k)) := by
            conv_rhs => rw [← Fintype.card_fin N]
            exact card_edgeFinset_le_extremalNumber (hC i)
          exact_mod_cast hex
    _ = (c : ℝ) * (extremalNumber N (cycleGraph (2 * k)) : ℝ) := by simp
    _ ≤ (c : ℝ) * (18 * (k : ℝ) * (N : ℝ) ^ (1 + 1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (extremalNumber_cycleGraph_two_mul_le hk N) hc_pos.le
    _ = (c : ℝ) * 18 * (k : ℝ) * (N : ℝ) ^ (1 + 1 / (k : ℝ)) := by ring

private lemma bondySimonovitsError_isLittleO {c : ℕ} (hc : 1 ≤ c) :
    (fun k : ℕ ↦ 36 * (c : ℝ) * (k : ℝ) * ((72 * (c : ℝ) * (k : ℝ)) ^ (2 / (k : ℝ)) - 1) + 2)
      =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  let M : ℝ := 72 * (c : ℝ)
  have hM_pos : 0 < M := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have htend_arg : Tendsto (fun k : ℕ ↦ Real.log (M * (k : ℝ)) * (2 / (k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlog := (Real.tendsto_pow_log_div_mul_add_atTop (1 / (2 * M)) 0 1
      (by positivity)).comp
      (Filter.Tendsto.const_mul_atTop hM_pos tendsto_natCast_atTop_atTop)
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hM_ne : M ≠ 0 := hM_pos.ne'
    dsimp only [Function.comp_apply]
    field_simp [hk_ne, hM_ne]
    ring
  have htend_rpow : Tendsto (fun k : ℕ ↦ (M * (k : ℝ)) ^ (2 / (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp htend_arg
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hMk_pos : 0 < M * (k : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_def_of_pos hMk_pos]
  have htend_quot : Tendsto
      (fun k : ℕ ↦ (36 * (c : ℝ) * (k : ℝ) * ((M * (k : ℝ)) ^ (2 / (k : ℝ)) - 1) + 2) /
        (k : ℝ)) Filter.atTop (nhds 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ 36 * (c : ℝ) * ((M * (k : ℝ)) ^ (2 / (k : ℝ)) - 1) +
        2 / (k : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 36 * (c : ℝ) * ((M * (k : ℝ)) ^ (2 / (k : ℝ)) - 1))
          Filter.atTop (nhds 0) := by
        simpa using (htend_rpow.sub_const (1 : ℝ)).const_mul (36 * (c : ℝ))
      have h2 : Tendsto (fun k : ℕ ↦ 2 / (k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact htend_quot
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk hk0
    exact absurd hk0 (by positivity)

/-- **Unconditional Bondy–Simonovits linear multicolor bound for even cycles**: for every $c \ge 1$,
there exists $g : \mathbb{N} \to \mathbb{R}$ with $g(k) = o(k)$ as $k \to \infty$ such that
$R_c(C_{2k}) \le 36 c k + g(k)$ for all $k \ge 2$. -/
theorem bondy_simonovits_even_cycleRamsey {c : ℕ} (hc : 1 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ k : ℕ, 2 ≤ k →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph (2 * k)) : ℝ) ≤
          36 * (c : ℝ) * (k : ℝ) + g k := by
  let M : ℝ := 72 * (c : ℝ)
  let g : ℕ → ℝ := fun k ↦
    36 * (c : ℝ) * (k : ℝ) * ((M * (k : ℝ)) ^ (2 / (k : ℝ)) - 1) + 2
  refine ⟨g, bondySimonovitsError_isLittleO hc, fun k hk ↦ ?_⟩
  set R : ℕ := edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph (2 * k))
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hMk1 : (1 : ℝ) ≤ M * (k : ℝ) := by dsimp only [M]; nlinarith
  -- Step 1: Handle `R ≤ 2` directly and otherwise apply the Bondy–Simonovits inequality at `R - 1`.
  by_cases hR2 : R ≤ 2
  · have hrpow1 : (1 : ℝ) ≤ (M * (k : ℝ)) ^ (2 / (k : ℝ)) :=
      Real.one_le_rpow hMk1 (by positivity)
    have hR_le : (R : ℝ) ≤ 2 := by exact_mod_cast hR2
    dsimp only [g]
    nlinarith
  · push Not at hR2
    set N : ℕ := R - 1
    have hN2 : 2 ≤ N := by omega
    have hRN : (R : ℝ) = (N : ℝ) + 1 := by
      have : R = N + 1 := by omega
      exact_mod_cast this
    have hnotR : ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey
        (fun _ : Fin c ↦ cycleGraph (2 * k)) := by
      rw [← edgeRamseyNumber_le_iff]
      change ¬ R ≤ N
      omega
    have hbs := half_mul_sub_one_le_of_not_isEdgeRamsey_cycleGraph_two_mul hc hk hnotR
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hrpow_split : (N : ℝ) ^ (1 + 1 / (k : ℝ)) = (N : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    rw [hrpow_split] at hbs
    -- Step 2: Bootstrap `N ≤ M k N^{1/k}` to `N ≤ (M k)^2` and bound `R = N + 1`.
    have hN_sub1 : (N : ℝ) - 1 ≤ 36 * (c : ℝ) * (k : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) := by
      nlinarith
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_le_M : (N : ℝ) ≤ (M * (k : ℝ)) * (N : ℝ) ^ (1 / (k : ℝ)) := by
      dsimp only [M]; nlinarith
    have hpow_k : (N : ℝ) ^ k ≤ (M * (k : ℝ)) ^ k * (N : ℝ) := by
      have hp := pow_le_pow_left₀ hN_pos.le hN_le_M k
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (k : ℝ))) k,
        ← Real.rpow_mul hN_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hp
      exact hp
    have hpow_sub : (N : ℝ) ^ (k - 1) ≤ ((M * (k : ℝ)) ^ 2) ^ (k - 1) := by
      have hN_pow : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hN_pow] at hpow_k
      have h1 : (N : ℝ) ^ (k - 1) ≤ (M * (k : ℝ)) ^ k :=
        le_of_mul_le_mul_right hpow_k hN_pos
      have h2 : (M * (k : ℝ)) ^ k ≤ (M * (k : ℝ)) ^ (2 * (k - 1)) :=
        pow_le_pow_right₀ hMk1 (by omega)
      rw [pow_mul] at h2
      exact h1.trans h2
    have hN_sq : (N : ℝ) ≤ (M * (k : ℝ)) ^ 2 :=
      le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity) hpow_sub
    have hrpow_le : (N : ℝ) ^ (1 / (k : ℝ)) ≤ (M * (k : ℝ)) ^ (2 / (k : ℝ)) := by
      calc (N : ℝ) ^ (1 / (k : ℝ))
          ≤ ((M * (k : ℝ)) ^ (2 : ℕ)) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow hN_pos.le hN_sq (by positivity)
        _ = (M * (k : ℝ)) ^ (2 / (k : ℝ)) := by
            rw [← Real.rpow_natCast (M * (k : ℝ)) 2, ← Real.rpow_mul (by positivity)]
            ring_nf
    dsimp only [g]
    rw [hRN]
    nlinarith

end BondySimonovitsMulticolor

/-! ### 3. Recursive Bipartite Doubling Lower Bound and Odd-Cycle Sharpness -/

section OddCycleSharpness

/-- Every bipartite simple graph is `cycleGraph n`-free for every odd integer `n ≥ 3`. -/
theorem free_cycleGraph_of_isBipartite_of_odd {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hbip : G.IsBipartite) (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).Free G := by
  intro hcopy
  obtain ⟨v, p, -, rfl⟩ := (cycleGraph_isContained_iff (by omega)).mp hcopy
  exact Nat.not_even_iff_odd.mpr hodd (isBipartite_iff_forall_walk_even_length.mp hbip v p)

private lemma cycleGraph_side_const_of_copy {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (side : V → Bool) (hsame : ∀ ⦃x y : V⦄, G.Adj x y → side x = side y)
    (f : Copy (cycleGraph n) G) (x : Fin n) :
    side (f x) = side (f ⟨0, by omega⟩) := by
  obtain ⟨t, ht⟩ := x
  induction t with
  | zero => rfl
  | succ t ih =>
    have : NeZero n := ⟨by omega⟩
    have ht0 : t < n := Nat.lt_of_succ_lt ht
    have hsucc : (⟨t, ht0⟩ : Fin n) + 1 = ⟨t + 1, ht⟩ :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt ht])
    have hadj : (cycleGraph n).Adj ⟨t + 1, ht⟩ ⟨t, ht0⟩ :=
      hsucc ▸ (TauCeti.cycleGraph_adj_add_one hn ⟨t, ht0⟩).symm
    exact (hsame (f.toHom.map_adj hadj)).trans (ih ht0)

private lemma not_isEdgeRamsey_double_cycleGraph_of_odd {c n M : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n)
    (hM : ¬ (⊤ : SimpleGraph (Fin M)).IsEdgeRamsey (fun _ : Fin c ↦ cycleGraph n)) :
    ¬ (⊤ : SimpleGraph (Fin (2 * M))).IsEdgeRamsey (fun _ : Fin (c + 1) ↦ cycleGraph n) := by
  rw [isEdgeRamsey_iff, not_forall] at hM
  obtain ⟨C, hC⟩ := hM
  rw [not_exists] at hC
  rw [isEdgeRamsey_iff]
  intro h2M
  -- Step 1: Double `K_M` into two halves using `C` inside each half and color `c` across.
  let side : Fin (2 * M) → Bool := fun u ↦ decide (u.val < M)
  let idx : Fin (2 * M) → Fin M := fun u ↦
    if h : u.val < M then ⟨u.val, h⟩ else ⟨u.val - M, by omega⟩
  have hidx_inj : ∀ {u v : Fin (2 * M)}, side u = side v → idx u = idx v → u = v := by
    intro u v hs hi
    have hiff : u.val < M ↔ v.val < M := decide_eq_decide.mp hs
    have hval := congrArg Fin.val hi
    by_cases hu : u.val < M <;> by_cases hv : v.val < M
    · simp only [idx, hu, hv, ↓reduceDIte] at hval
      exact Fin.ext hval
    · exact absurd (hiff.mp hu) hv
    · exact absurd (hiff.mpr hv) hu
    · simp only [idx, hu, hv, ↓reduceDIte] at hval
      exact Fin.ext (by omega)
  let C' : (⊤ : SimpleGraph (Fin (2 * M))).EdgeLabeling (Fin (c + 1)) :=
    EdgeLabeling.mk
      (fun u v huv ↦
        if hs : side u = side v then
          (C.get (idx u) (idx v) (fun h ↦ huv (hidx_inj hs h))).castSucc
        else
          Fin.last c)
      (fun u v huv ↦ by
        by_cases hs : side u = side v
        · rw [dite_eq_left hs, dite_eq_left hs.symm]
          exact congrArg Fin.castSucc (C.get_comm (idx u) (idx v) _)
        · rw [dite_eq_right hs, dite_eq_right (Ne.symm hs)])
  -- Step 2: Rule out a monochromatic `C_n` in the bipartite cross-color `Fin.last c`.
  obtain ⟨j, hj⟩ := h2M C'
  refine j.lastCases ?_ ?_ hj
  · intro hlast
    have hbip : (C'.labelGraph (Fin.last c)).IsBipartite := by
      refine ⟨Coloring.mk (fun u ↦ if side u then (0 : Fin 2) else 1) fun {u v} hadj hcol ↦ ?_⟩
      obtain ⟨huv, hget⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp hadj
      change C'.get u v huv = Fin.last c at hget
      rw [EdgeLabeling.get_mk] at hget
      have hs_eq : side u = side v := by
        cases hsu : side u <;> cases hsv : side v <;> simp_all
      simp only [hs_eq, ↓reduceDIte] at hget
      exact Fin.castSucc_ne_last _ hget
    exact free_cycleGraph_of_isBipartite_of_odd hbip hn hodd hlast
  -- Step 3: Any `i.castSucc`-copy lies in one half and pulls back to a `C_n` in `C.labelGraph i`.
  · intro i hi
    obtain ⟨f⟩ := hi
    have hedge_info : ∀ {u v : Fin (2 * M)}, (C'.labelGraph i.castSucc).Adj u v →
        side u = side v ∧ (C.labelGraph i).Adj (idx u) (idx v) := by
      intro u v hadj
      obtain ⟨huv, hget⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp hadj
      change C'.get u v huv = i.castSucc at hget
      rw [EdgeLabeling.get_mk] at hget
      by_cases hs : side u = side v
      · simp only [hs, ↓reduceDIte, Fin.castSucc_inj] at hget
        exact ⟨hs, (TopEdgeLabeling.labelGraph_adj (idx u) (idx v)).mpr
          ⟨fun h ↦ huv (hidx_inj hs h), hget⟩⟩
      · simp only [hs, ↓reduceDIte] at hget
        exact absurd hget.symm (Fin.castSucc_ne_last i)
    have hside_f : ∀ x : Fin n, side (f x) = side (f ⟨0, by omega⟩) :=
      cycleGraph_side_const_of_copy hn side (fun _ _ hadj ↦ (hedge_info hadj).1) f
    exact hC i ⟨⟨⟨fun x ↦ idx (f x), fun {x y} hxy ↦ (hedge_info (f.toHom.map_adj hxy)).2⟩,
      fun x y hxy ↦ f.injective (hidx_inj ((hside_f x).trans (hside_f y).symm) hxy)⟩⟩

/-- **Exponential bipartite-doubling lower bound for odd cycles**: for all $c \ge 1$ and every odd
integer $n \ge 3$, $2^{c - 1} (n - 1) < R_c(C_n)$. -/
theorem two_pow_mul_sub_one_lt_edgeRamseyNumber_cycleGraph {c n : ℕ}
    (hc : 1 ≤ c) (hn : 3 ≤ n) (hodd : Odd n) :
    2 ^ (c - 1) * (n - 1) < edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  induction d with
  | zero =>
    change 2 ^ 0 * (n - 1) < edgeRamseyNumber (fun _ : Fin 1 ↦ cycleGraph n)
    rw [edgeRamseyNumber_cycleGraph_fin_one n]
    omega
  | succ d ih =>
    have hd : ¬ (⊤ : SimpleGraph (Fin (2 ^ d * (n - 1)))).IsEdgeRamsey
        (fun _ : Fin (1 + d) ↦ cycleGraph n) := by
      rw [← edgeRamseyNumber_le_iff, not_le]
      simpa using ih (Nat.le_add_right 1 d)
    have hd1 : ¬ (⊤ : SimpleGraph (Fin (2 * (2 ^ d * (n - 1))))).IsEdgeRamsey
        (fun _ : Fin (1 + d + 1) ↦ cycleGraph n) :=
      not_isEdgeRamsey_double_cycleGraph_of_odd hn hodd hd
    have hlt : 2 * (2 ^ d * (n - 1)) <
        edgeRamseyNumber (fun _ : Fin (1 + (d + 1)) ↦ cycleGraph n) := by
      rw [show 1 + (d + 1) = 1 + d + 1 by omega, ← not_le, edgeRamseyNumber_le_iff]
      exact hd1
    simpa [show 1 + (d + 1) - 1 = d + 1 by omega, pow_succ', mul_assoc] using hlt

private lemma add_one_le_two_pow_sub_one {c : ℕ} (hc : 4 ≤ c) :
    c + 1 ≤ 2 ^ (c - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 4 + d - 1 = 3 + d by omega]
  induction d with
  | zero => decide
  | succ d ih =>
    have : 1 ≤ 2 ^ (3 + d) := Nat.one_le_two_pow
    have hexp : 2 ^ (3 + (d + 1)) = 2 * 2 ^ (3 + d) := by
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ']
    have hih := ih (by omega)
    omega

/-- **Odd-cycle refutation of the `(c + o(1)) n` upper bound (`c ≥ 4`)**: for every $c \ge 4$, no
function $g : \mathbb{N} \to \mathbb{R}$ with $g(n) = o(n)$ as $n \to \infty$ satisfies
$R_c(C_n) \le c n + g(n)$ for all odd $n \ge 3$. -/
theorem not_odd_cycleRamsey_bound_linear_c {c : ℕ} (hc : 4 ≤ c) :
    ¬ ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 3 ≤ n → Odd n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (n : ℝ) + g n := by
  rintro ⟨g, hg_o, hg_le⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hg_o.bound (by norm_num : (0 : ℝ) < 1 / 2))
  set m : ℕ := max N₀ (c + 1)
  set n : ℕ := 2 * m + 3
  have hn_ge_N₀ : N₀ ≤ n := le_trans (le_max_left N₀ (c + 1)) (by omega)
  have hm_ge_c : c + 1 ≤ m := le_max_right N₀ (c + 1)
  have hodd : Odd n := ⟨m + 1, by ring⟩
  have hgn : g n ≤ (1 / 2) * (n : ℝ) := by
    have hnorm := hN₀ n hn_ge_N₀
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hnorm
    exact (le_abs_self (g n)).trans hnorm
  have hlt_nat := two_pow_mul_sub_one_lt_edgeRamseyNumber_cycleGraph (c := c) (n := n)
    (by omega) (by omega) hodd
  have hc_pow : c + 1 ≤ 2 ^ (c - 1) := add_one_le_two_pow_sub_one hc
  have hmul_le : (c + 1) * (n - 1) < edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (n - 1) hc_pow) hlt_nat
  have hreal_lb : ((c : ℝ) + 1) * ((n : ℝ) - 1) <
      (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast : (((c + 1) * (n - 1) : ℕ) : ℝ) <
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) := by exact_mod_cast hmul_le
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
  have hub := hg_le n (by omega) hodd
  have hn_lb : 2 * (c : ℝ) + 5 ≤ (n : ℝ) := by
    have : 2 * c + 5 ≤ n := by omega
    exact_mod_cast this
  nlinarith

/-- **Refutation of the `(c + o(1)) n` upper bound across all cycles (`c ≥ 4`)**: dropping the
even-parity hypothesis from $R_c(C_n) \le c n + o(n)$ makes the statement false for every
$c \ge 4$. -/
theorem not_even_cycleRamsey_bound_for_odd {c : ℕ} (hc : 4 ≤ c) :
    ¬ ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 3 ≤ n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (n : ℝ) + g n := by
  rintro ⟨g, hg_o, hg_le⟩
  exact not_odd_cycleRamsey_bound_linear_c hc ⟨g, hg_o, fun n hn _ ↦ hg_le n hn⟩

end OddCycleSharpness

section Examples

example : edgeRamseyNumber₂ (cycleGraph 4) (cycleGraph 4) = 6 :=
  edgeRamseyNumber₂_cycleGraph_four

example : (cycleGraph 3).Free (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  free_cycleGraph_of_isBipartite_of_odd
    (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)) (by decide) (by decide)

end Examples

end PaperLib.SimpleGraph
