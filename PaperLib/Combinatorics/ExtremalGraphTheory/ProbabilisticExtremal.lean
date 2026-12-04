/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.Hamming

/-!
# Probabilistic Extremal Bounds: Hypergraphs, Dominating Partitions, and Binary Sequences

This module proves three probabilistic-method theorems in extremal combinatorics unconditionally
under standard Lean axioms:

1. **Independent sets in `3`-uniform hypergraphs**: optimizing
   `TauCeti.UniformHypergraph.exists_isStrongIndep_card_ge` at `q = √(n / (3 m))` shows that
   every `3`-uniform hypergraph on `n` vertices with `m ≥ n / 3` edges contains a strong
   independent set of size at least `2 n ^ (3 / 2) / (3 √3 √m)`.
2. **Dominating vertex partitions with internal neighbors**: every finite simple graph of minimum
   degree `δ > 10` admits a vertex bipartition `V = A ⊔ B` with `|A| ≤ 6 n ln δ / δ` such that
   every vertex in `B` has at least one neighbor in `A` and at least one neighbor in `B`.
3. **Infinite binary sequences with large adjacent-block Hamming distance**: for every `ε > 0`,
   there exist `l₀ : ℕ` and an infinite binary sequence `a : ℕ → Fin 2` such that for all
   `l > l₀` and all `i : ℕ`, the adjacent length-`l` blocks `a[i, i + l)` and `a[i + l, i + 2 l)`
   have Hamming distance at least `(1 / 2 - ε) l`.

## Main results

* `PaperLib.UniformHypergraph.exists_isStrongIndep_card_ge_three`: strong independent-set lower
  bound `2 n ^ (3 / 2) / (3 √3 √m)` for `3`-uniform hypergraphs with `m ≥ n / 3`.
* `PaperLib.SimpleGraph.exists_dominating_partition_with_internal_neighbor`: dominating bipartition
  `V = A ⊔ B` with `|A| ≤ 6 n ln δ / δ` and both `A`- and `B`-neighbors for every `v ∈ B`.
* `PaperLib.ProbabilityTheory.exists_binarySeq_adjacentBlock_hammingDist_ge`: infinite binary
  sequence with adjacent-block Hamming distance at least `(1 / 2 - ε) l` for all `l > l₀`.

## References

* N. Alon and J. H. Spencer, *The Probabilistic Method* (2016), 4th ed., John Wiley & Sons,
  Hoboken, NJ, ISBN 978-1-119-06195-3.
* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, doi:10.1007/978-3-662-70107-2.

## Tags

probabilistic method, uniform hypergraph, strong independent set, dominating partition,
binary sequence, Hamming distance
-/

public section

open Finset

namespace PaperLib

/-! ### 1. Independent Sets in `3`-Uniform Hypergraphs -/

namespace UniformHypergraph

/-- **Alon–Spencer independent-set bound for `3`-uniform hypergraphs**: if a `3`-uniform
hypergraph `H` on a finite vertex type `V` has `m = #H.edges ≥ |V| / 3`, then `H` contains a
strong independent set `I : Finset V` of size at least
`2 * |V| ^ (3 / 2) / (3 * √3 * √m)`. -/
theorem exists_isStrongIndep_card_ge_three {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph 3 V)
    (h_edges : (Fintype.card V : ℝ) / 3 ≤ (#H.edges : ℝ)) :
    ∃ I : Finset V, H.IsStrongIndep I ∧
      2 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) /
        (3 * Real.sqrt 3 * Real.sqrt (#H.edges : ℝ)) ≤ (#I : ℝ) := by
  -- Step 1: Set retention probability `q = √(n / (3 m))` in `[0, 1]` and apply alteration.
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#H.edges : ℝ)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  set q : ℝ := Real.sqrt (n / (3 * m))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    by_cases hm0 : m = 0
    · simp only [hm0, mul_zero, div_zero, zero_le_one]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      rw [div_le_one (by positivity)]
      linarith
  obtain ⟨I, hI_indep, hI_card⟩ :=
    TauCeti.UniformHypergraph.exists_isStrongIndep_card_ge H (by decide) hq0 hq1
  refine ⟨I, hI_indep, ?_⟩
  -- Step 2: Simplify `q * n - q ^ 3 * m` to `2 n ^ (3 / 2) / (3 √3 √m)`.
  have h_bound : 2 * n ^ ((3 : ℝ) / 2) / (3 * Real.sqrt 3 * Real.sqrt m) ≤ q * n - q ^ 3 * m := by
    by_cases hm0 : m = 0
    · simp [hm0, q]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      have hq2 : q ^ 2 = n / (3 * m) := Real.sq_sqrt (by positivity)
      have hmq3 : q ^ 3 * m = n * q / 3 := by
        have hq3 : q ^ 3 = q ^ 2 * q := by ring
        rw [hq3, hq2]
        field_simp
      have h_rhs : q * n - q ^ 3 * m = 2 / 3 * n * q := by rw [hmq3]; ring
      have hq_eq : q = Real.sqrt n / (Real.sqrt 3 * Real.sqrt m) := by
        dsimp [q]
        rw [Real.sqrt_div hn_nonneg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hn32 : n ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
        by_cases hn0 : n = 0
        · simp only [hn0, ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_self,
            not_false_eq_true, Real.zero_rpow, Real.sqrt_zero, mul_zero]
        · have hn_pos : 0 < n := lt_of_le_of_ne hn_nonneg (Ne.symm hn0)
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
      rw [h_rhs, hq_eq, hn32]
      exact le_of_eq (by ring)
  exact h_bound.trans hI_card

end UniformHypergraph

/-! ### 2. Dominating Vertex Partitions with Internal Neighbors -/

namespace SimpleGraph

private lemma bernoulliWeight_compl {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset V) :
    TauCeti.UniformHypergraph.bernoulliWeight (1 - p) (univ \ S) =
      TauCeti.UniformHypergraph.bernoulliWeight p S := by
  rw [TauCeti.UniformHypergraph.bernoulliWeight_def,
    TauCeti.UniformHypergraph.bernoulliWeight_def,
    Finset.sdiff_sdiff_eq_self (subset_univ S), sub_sub_cancel, mul_comm]

private lemma sum_bernoulliWeight_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (B : Finset V) :
    (∑ S : Finset V,
        if Disjoint B S then TauCeti.UniformHypergraph.bernoulliWeight p S else 0) =
      (1 - p) ^ #B := by
  rw [← sum_filter]
  have hbij :
      (∑ S ∈ univ.filter (fun S : Finset V ↦ Disjoint B S),
          TauCeti.UniformHypergraph.bernoulliWeight p S) =
        ∑ T ∈ univ.filter (fun T : Finset V ↦ B ⊆ T),
          TauCeti.UniformHypergraph.bernoulliWeight (1 - p) T := by
    refine sum_bij (fun S _ ↦ univ \ S) ?_ ?_ ?_ ?_
    · intro S hS
      refine mem_filter.mpr ⟨mem_univ _, fun b hb ↦ mem_sdiff.mpr ⟨mem_univ b, ?_⟩⟩
      exact disjoint_left.mp (mem_filter.mp hS).2 hb
    · intro S₁ _ S₂ _ hEq
      have h := congrArg (fun T : Finset V ↦ univ \ T) hEq
      simpa [Finset.sdiff_sdiff_eq_self (subset_univ S₁),
        Finset.sdiff_sdiff_eq_self (subset_univ S₂)] using h
    · intro T hT
      refine ⟨univ \ T, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (subset_univ T)⟩
      exact disjoint_left.mpr fun b hb hb_diff ↦ (mem_sdiff.mp hb_diff).2 ((mem_filter.mp hT).2 hb)
    · intro S _
      exact (bernoulliWeight_compl p S).symm
  rw [hbij, TauCeti.UniformHypergraph.sum_bernoulliWeight_superset]

private lemma sum_bernoulliWeight_subset_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) {A : Finset V} {x : V} (hxA : x ∉ A) :
    (∑ S : Finset V,
        if A ⊆ S ∧ x ∉ S then TauCeti.UniformHypergraph.bernoulliWeight p S else 0) =
      p ^ #A * (1 - p) := by
  have hsplit := sum_filter_add_sum_filter_not (univ.filter (fun S : Finset V ↦ A ⊆ S))
    (fun S ↦ x ∈ S) (TauCeti.UniformHypergraph.bernoulliWeight p)
  have hf1 : (univ.filter (fun S : Finset V ↦ A ⊆ S)).filter (fun S ↦ x ∈ S) =
      univ.filter (fun S : Finset V ↦ insert x A ⊆ S) := by
    ext S; simp [insert_subset_iff, and_comm]
  have hf2 : (univ.filter (fun S : Finset V ↦ A ⊆ S)).filter (fun S ↦ x ∉ S) =
      univ.filter (fun S : Finset V ↦ A ⊆ S ∧ x ∉ S) := by
    ext S; simp
  rw [hf1, hf2, TauCeti.UniformHypergraph.sum_bernoulliWeight_superset,
    TauCeti.UniformHypergraph.sum_bernoulliWeight_superset, card_insert_of_notMem hxA] at hsplit
  rw [← sum_filter]
  rw [pow_succ] at hsplit
  linarith

private lemma sum_weighted_finset {V : Type*} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) (F : Finset V → Finset V) (c : V → ℝ) :
    ∑ S : Finset V, w S * (∑ x ∈ F S, c x) =
      ∑ x : V, c x * (∑ S : Finset V, if x ∈ F S then w S else 0) := by
  have h1 : ∀ S : Finset V,
      w S * (∑ x ∈ F S, c x) = ∑ x : V, if x ∈ F S then w S * c x else 0 := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun x ↦ x ∈ F S) = F S := by
      ext x; simp only [Finset.subset_univ, Finset.filter_mem_eq_of_subset]
    rw [hf]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hx : x ∈ F S <;> simp only [hx, ↓reduceIte, mul_comm, mul_zero]

private lemma deg_mul_one_sub_pow_le {d : ℝ} {k : ℕ} (hd_pos : 0 < d) (hlog2 : 2 < Real.log d)
    (hp_le_one : 2 * Real.log d / d ≤ 1) (hdk : d ≤ (k : ℝ)) :
    (k : ℝ) * (1 - 2 * Real.log d / d) ^ (1 + k) ≤ 1 / d := by
  set p : ℝ := 2 * Real.log d / d
  have hp_pos : 0 < p := div_pos (by linarith) hd_pos
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hd_pos hdk
  have hpow1 : (1 - p) ^ (1 + k) ≤ (1 - p) ^ k := by
    rw [pow_add, pow_one]
    have hpow_nn : 0 ≤ (1 - p) ^ k := pow_nonneg h1p_nonneg _
    nlinarith
  have hpow2 : (1 - p) ^ k ≤ Real.exp (-((k : ℝ) * p)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ k
        ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ h1p_nonneg h1 _
      _ = Real.exp (-((k : ℝ) * p)) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have hkp_eq : (k : ℝ) * p = Real.log d + Real.log d + ((k : ℝ) - d) * (2 * Real.log d / d) := by
    dsimp [p]; field_simp; ring
  have hexp_kp : d * (k : ℝ) ≤ Real.exp ((k : ℝ) * p) := by
    rw [hkp_eq, Real.exp_add, Real.exp_add, Real.exp_log hd_pos]
    have h1 : 1 + ((k : ℝ) - d) * (2 * Real.log d / d) ≤
        Real.exp (((k : ℝ) - d) * (2 * Real.log d / d)) := by
      linarith [Real.add_one_le_exp (((k : ℝ) - d) * (2 * Real.log d / d))]
    have h2 : ((k : ℝ) - d) * (1 / d) ≤ ((k : ℝ) - d) * (2 * Real.log d / d) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_div_iff_of_pos_right hd_pos]
      linarith
    have h3 : d * d * (1 + ((k : ℝ) - d) * (1 / d)) = d * (k : ℝ) := by field_simp; ring
    calc d * (k : ℝ)
        = d * d * (1 + ((k : ℝ) - d) * (1 / d)) := h3.symm
      _ ≤ d * d * (1 + ((k : ℝ) - d) * (2 * Real.log d / d)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ d * d * Real.exp (((k : ℝ) - d) * (2 * Real.log d / d)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfinal : (k : ℝ) * Real.exp (-((k : ℝ) * p)) ≤ 1 / d := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hd_pos]
    nlinarith
  calc (k : ℝ) * (1 - p) ^ (1 + k)
      ≤ (k : ℝ) * (1 - p) ^ k := by gcongr
    _ ≤ (k : ℝ) * Real.exp (-((k : ℝ) * p)) := by gcongr
    _ ≤ 1 / d := hfinal

private def domU {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ v ∉ S ∧ Disjoint (G.neighborFinset v) S)

private def domW {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ v ∉ S ∧ G.neighborFinset v ⊆ S)

private def domY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter
    (fun v ↦ v ∉ S ∧ v ∉ domU G S ∧ v ∉ domW G S ∧ G.neighborFinset v \ S ⊆ domU G S)

private lemma dom_partition_neighbors_and_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    let A := S ∪ domU G S ∪ domW G S ∪ domY G S
    let B := Finset.univ \ A
    (∀ v ∈ B, (∃ u ∈ A, G.Adj v u) ∧ (∃ w ∈ B, G.Adj v w)) ∧
    ((domY G S).card : ℝ) ≤ ∑ u ∈ domU G S, (G.degree u : ℝ) ∧
    (A.card : ℝ) ≤
      (S.card : ℝ) + ((domU G S).card : ℝ) + ((domW G S).card : ℝ) + ((domY G S).card : ℝ) := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hvS : v ∉ S := fun h ↦
      hvA (by simp only [Finset.union_assoc, Finset.mem_union, h, true_or, A])
    have hvU : v ∉ domU G S := fun h ↦
      hvA (by simp only [Finset.union_assoc, Finset.mem_union, h, true_or, or_true, A])
    have hvW : v ∉ domW G S := fun h ↦
      hvA (by simp only [Finset.union_assoc, Finset.mem_union, h, true_or, or_true, A])
    have hvY : v ∉ domY G S := fun h ↦
      hvA (by simp only [Finset.union_assoc, Finset.mem_union, h, or_true, A])
    constructor
    · have hnd : ¬ Disjoint (G.neighborFinset v) S := fun hd ↦
        hvU (by simp only [domU, Finset.mem_filter, Finset.mem_univ, hvS, not_false_eq_true, hd,
          and_self])
      obtain ⟨u, huv, huS⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨u, by simp only [Finset.union_assoc, Finset.mem_union, huS, true_or, A],
        (G.mem_neighborFinset v u).mp huv⟩
    · have hnsub : ¬ G.neighborFinset v \ S ⊆ domU G S := fun hsub ↦
        hvY (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, hvU, hvW, hsub⟩)
      obtain ⟨z, hz_diff, hzU⟩ := Finset.not_subset.mp hnsub
      have hzv : z ∈ G.neighborFinset v := (Finset.mem_sdiff.mp hz_diff).1
      have hzS : z ∉ S := (Finset.mem_sdiff.mp hz_diff).2
      have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
      have hvz : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr hadj.symm
      have hzW : z ∉ domW G S := fun hW ↦ hvS ((Finset.mem_filter.mp hW).2.2 hvz)
      have hzY : z ∉ domY G S := fun hY ↦
        hvU ((Finset.mem_filter.mp hY).2.2.2.2 (Finset.mem_sdiff.mpr ⟨hvz, hvS⟩))
      have hzA : z ∉ A := by
        simp only [Finset.union_assoc, Finset.mem_union, hzS, hzU, hzW, hzY, or_self,
          not_false_eq_true, A]
      exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzA⟩, hadj⟩
  · have hsub : domY G S ⊆ (domU G S).biUnion (fun u ↦ G.neighborFinset u) := by
      intro v hv
      have hv_filt := Finset.mem_filter.mp hv
      have hvS : v ∉ S := hv_filt.2.1
      have hvW : v ∉ domW G S := hv_filt.2.2.2.1
      have hvsub : G.neighborFinset v \ S ⊆ domU G S := hv_filt.2.2.2.2
      have hnsub : ¬ G.neighborFinset v ⊆ S := fun h ↦
        hvW (by simp only [domW, Finset.mem_filter, Finset.mem_univ, hvS, not_false_eq_true, h,
          and_self])
      obtain ⟨u, huv, huS⟩ := Finset.not_subset.mp hnsub
      have huU : u ∈ domU G S := hvsub (Finset.mem_sdiff.mpr ⟨huv, huS⟩)
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp huv
      exact Finset.mem_biUnion.mpr ⟨u, huU, (G.mem_neighborFinset u v).mpr hadj.symm⟩
    calc ((domY G S).card : ℝ)
        ≤ (((domU G S).biUnion (fun u ↦ G.neighborFinset u)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ u ∈ domU G S, ((G.neighborFinset u).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ = ∑ u ∈ domU G S, (G.degree u : ℝ) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [G.card_neighborFinset_eq_degree]
  · have h1 : A.card ≤ S.card + (domU G S).card + (domW G S).card + (domY G S).card := by
      dsimp [A]
      calc (S ∪ domU G S ∪ domW G S ∪ domY G S).card
          ≤ (S ∪ domU G S ∪ domW G S).card + (domY G S).card := Finset.card_union_le _ _
        _ ≤ (S ∪ domU G S).card + (domW G S).card + (domY G S).card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ S.card + (domU G S).card + (domW G S).card + (domY G S).card := by
            gcongr; exact Finset.card_union_le _ _
    exact_mod_cast h1

private lemma dom_prob_params {d : ℝ} (hd11 : (11 : ℝ) ≤ d) :
    2 < Real.log d ∧ 2 * Real.log d / d ≤ 1 := by
  have hd_pos : 0 < d := by linarith
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog2 : 2 < Real.log d := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (by linarith)
  have hexp2_ge : 4 ≤ Real.exp 2 := by
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog_le : Real.log d ≤ d / 4 + 1 := by
    have h1 : Real.log (d / Real.exp 2) ≤ d / Real.exp 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hd_pos (Real.exp_pos 2))
    rw [Real.log_div hd_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
    have h2 : d / Real.exp 2 ≤ d / 4 := by
      rw [div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
      nlinarith
    linarith
  exact ⟨hlog2, by rw [div_le_one hd_pos]; linarith⟩

/-- **Dominating vertex partition with internal neighbors**: if a finite simple graph `G` has
minimum degree `δ > 10`, then its vertex set admits a partition into disjoint subsets `A` and `B`
with `|A| ≤ 6 n ln δ / δ` such that every vertex in `B` has at least one neighbor in `A` and at
least one neighbor in `B`. -/
theorem exists_dominating_partition_with_internal_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 10 < G.minDegree) :
    ∃ A B : Finset V,
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      (A.card : ℝ) ≤
        6 * (Fintype.card V : ℝ) * Real.log (G.minDegree : ℝ) / (G.minDegree : ℝ) ∧
      ∀ v ∈ B, (∃ u ∈ A, G.Adj v u) ∧ (∃ w ∈ B, G.Adj v w) := by
  -- Step 1: Set `p = 2 ln δ / δ ∈ (0, 1]` and equip `Finset V` with Bernoulli weights `w`.
  have hd_nat : 11 ≤ G.minDegree := by omega
  set d : ℝ := (G.minDegree : ℝ)
  have hd11 : (11 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd_nat
  have hd_pos : 0 < d := by linarith
  obtain ⟨hlog2, hp_le_one⟩ := dom_prob_params hd11
  set p : ℝ := 2 * Real.log d / d
  have hp_pos : 0 < p := div_pos (by linarith) hd_pos
  have hp_nonneg : 0 ≤ p := hp_pos.le
  let U := domU G
  let W := domW G
  let Y := domY G
  let A (S : Finset V) : Finset V := S ∪ U S ∪ W S ∪ Y S
  let B (S : Finset V) : Finset V := Finset.univ \ A S
  let w (S : Finset V) : ℝ := TauCeti.UniformHypergraph.bernoulliWeight p S
  have hw_nonneg : ∀ S : Finset V, 0 ≤ w S :=
    TauCeti.UniformHypergraph.bernoulliWeight_nonneg hp_nonneg hp_le_one
  have hw_sum : ∑ S : Finset V, w S = 1 :=
    TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one p
  -- Step 2: Bound the per-vertex probabilities of falling into `U(S)` and `W(S)`.
  have deg_bound : ∀ x : V, (G.degree x : ℝ) * (1 - p) ^ (1 + G.degree x) ≤ 1 / d := fun x ↦
    deg_mul_one_sub_pow_le hd_pos hlog2 hp_le_one
      (by dsimp [d]; exact_mod_cast G.minDegree_le_degree x)
  have prob_U_bound : ∀ x : V, (1 - p) ^ (1 + G.degree x) ≤ 1 / d := fun x ↦ by
    have h1k : (1 : ℝ) ≤ (G.degree x : ℝ) := by
      have := le_trans hd_nat (G.minDegree_le_degree x)
      exact_mod_cast (by omega : 1 ≤ G.degree x)
    calc (1 - p) ^ (1 + G.degree x)
        = 1 * (1 - p) ^ (1 + G.degree x) := (one_mul _).symm
      _ ≤ (G.degree x : ℝ) * (1 - p) ^ (1 + G.degree x) :=
          mul_le_mul_of_nonneg_right h1k (pow_nonneg (by linarith) _)
      _ ≤ 1 / d := deg_bound x
  have prob_W_bound : ∀ x : V, p ^ G.degree x * (1 - p) ≤ p := fun x ↦ by
    have h1 : 1 ≤ G.degree x := le_trans (by omega) (G.minDegree_le_degree x)
    have hpow : p ^ G.degree x ≤ p ^ 1 := pow_le_pow_of_le_one hp_nonneg hp_le_one h1
    rw [pow_one] at hpow
    nlinarith [pow_nonneg hp_nonneg (G.degree x)]
  have hU_prob : ∀ x : V, (∑ S : Finset V, if x ∈ U S then w S else 0) =
      (1 - p) ^ (1 + G.degree x) := fun x ↦ by
    have hev : ∀ S : Finset V, x ∈ U S ↔ Disjoint (insert x (G.neighborFinset x)) S := fun S ↦ by
      simp only [U, domU, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.disjoint_insert_left]
    simp_rw [hev, w, sum_bernoulliWeight_disjoint]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree, add_comm]
  -- Step 3: Bound the expected sizes of `S`, `U(S)`, `W(S)`, `Y(S)`, and hence `A(S)`.
  have hES : ∑ S : Finset V, w S * (S.card : ℝ) ≤ (Fintype.card V : ℝ) * p := by
    rw [TauCeti.UniformHypergraph.sum_bernoulliWeight_mul_card, mul_comm]
  have hEU : ∑ S : Finset V, w S * ((U S).card : ℝ) ≤ (Fintype.card V : ℝ) * (1 / d) := by
    have hcard : ∀ S : Finset V, ((U S).card : ℝ) = ∑ _x ∈ U S, (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, implies_true]
    simp_rw [hcard, sum_weighted_finset w U (fun _ ↦ 1), one_mul, hU_prob]
    calc ∑ x : V, (1 - p) ^ (1 + G.degree x)
        ≤ ∑ _x : V, (1 / d) := Finset.sum_le_sum fun x _ ↦ prob_U_bound x
      _ = (Fintype.card V : ℝ) * (1 / d) := by
          simp only [one_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hEW : ∑ S : Finset V, w S * ((W S).card : ℝ) ≤ (Fintype.card V : ℝ) * p := by
    have hcard : ∀ S : Finset V, ((W S).card : ℝ) = ∑ _x ∈ W S, (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, implies_true]
    simp_rw [hcard, sum_weighted_finset w W (fun _ ↦ 1), one_mul]
    have hterm : ∀ x : V, (∑ S : Finset V, if x ∈ W S then w S else 0) ≤ p := fun x ↦ by
      have hev : ∀ S : Finset V, x ∈ W S ↔ G.neighborFinset x ⊆ S ∧ x ∉ S := fun S ↦ by
        simp only [W, domW, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      simp_rw [hev, w]
      rw [sum_bernoulliWeight_subset_notMem p (G.notMem_neighborFinset_self x),
        G.card_neighborFinset_eq_degree]
      exact prob_W_bound x
    calc ∑ x : V, (∑ S : Finset V, if x ∈ W S then w S else 0)
        ≤ ∑ _x : V, p := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (Fintype.card V : ℝ) * p := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hEY : ∑ S : Finset V, w S * ((Y S).card : ℝ) ≤ (Fintype.card V : ℝ) * (1 / d) := by
    calc ∑ S : Finset V, w S * ((Y S).card : ℝ)
        ≤ ∑ S : Finset V, w S * (∑ x ∈ U S, (G.degree x : ℝ)) :=
            Finset.sum_le_sum fun S _ ↦
              mul_le_mul_of_nonneg_left (dom_partition_neighbors_and_card G S).2.1 (hw_nonneg S)
      _ = ∑ x : V, (G.degree x : ℝ) * (∑ S : Finset V, if x ∈ U S then w S else 0) :=
            sum_weighted_finset w U (fun x ↦ (G.degree x : ℝ))
      _ ≤ ∑ _x : V, (1 / d) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [hU_prob x]; exact deg_bound x
      _ = (Fintype.card V : ℝ) * (1 / d) := by
            simp only [one_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set M : ℝ := 6 * (Fintype.card V : ℝ) * Real.log d / d
  have hEA : ∑ S : Finset V, w S * ((A S).card : ℝ) ≤ M := by
    have h1d_le : 1 / d ≤ Real.log d / d := by rw [div_le_div_iff_of_pos_right hd_pos]; linarith
    calc ∑ S : Finset V, w S * ((A S).card : ℝ)
        ≤ ∑ S : Finset V,
            (w S * (S.card : ℝ) + w S * ((U S).card : ℝ) +
             w S * ((W S).card : ℝ) + w S * ((Y S).card : ℝ)) := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            have := mul_le_mul_of_nonneg_left
              (dom_partition_neighbors_and_card G S).2.2 (hw_nonneg S)
            linarith
      _ = (∑ S : Finset V, w S * (S.card : ℝ)) + (∑ S : Finset V, w S * ((U S).card : ℝ)) +
          (∑ S : Finset V, w S * ((W S).card : ℝ)) + (∑ S : Finset V, w S * ((Y S).card : ℝ)) := by
            simp only [Finset.sum_add_distrib]
      _ ≤ (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (1 / d) +
          (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (1 / d) := by gcongr
      _ ≤ (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (Real.log d / d) +
          (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (Real.log d / d) := by gcongr
      _ = M := by dsimp [M, p]; ring
  -- Step 4: Extract a realization `S` achieving `|A(S)| ≤ M`.
  have hexists : ∃ S : Finset V, ((A S).card : ℝ) ≤ M := by
    by_contra! hcontra
    have hpos : ∃ S₀ : Finset V, 0 < w S₀ := by
      by_contra! hall
      have hle : ∑ S : Finset V, w S ≤ 0 := Finset.sum_nonpos fun S _ ↦ hall S
      linarith [hw_sum]
    obtain ⟨S₀, hS₀⟩ := hpos
    have hlt : ∑ S : Finset V, w S * M < ∑ S : Finset V, w S * ((A S).card : ℝ) :=
      Finset.sum_lt_sum
        (fun S _ ↦ mul_le_mul_of_nonneg_left (hcontra S).le (hw_nonneg S))
        ⟨S₀, Finset.mem_univ S₀, mul_lt_mul_of_pos_left (hcontra S₀) hS₀⟩
    have heq : ∑ S : Finset V, w S * M = M := by rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith
  obtain ⟨S, hS⟩ := hexists
  exact ⟨A S, B S, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _),
    hS, (dom_partition_neighbors_and_card G S).1⟩

end SimpleGraph

/-! ### 3. Infinite Binary Sequences with Large Adjacent-Block Hamming Distance -/

namespace ProbabilityTheory

section BinarySequenceHamming

private lemma fin2_add_self (x : Fin 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma fin2_neg_eq (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma fin2_add_cancel (x y : Fin 2) : x + (x + y) = y := by
  rw [← add_assoc, fin2_add_self, zero_add]

private lemma pi_fin2_add_cancel {l : ℕ} (x y : Fin l → Fin 2) : x + (x + y) = y := by
  funext k; exact fin2_add_cancel (x k) (y k)

private lemma hammingDist_eq_zero_add {l : ℕ} (u v : Fin l → Fin 2) :
    hammingDist u v = hammingDist 0 (u + v) := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, hammingDist_zero_left]
  congr 1
  funext k
  simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, fin2_neg_eq]

private noncomputable def badZero (ε : ℝ) (l : ℕ) : Finset (Fin l → Fin 2) :=
  @Finset.filter _ (fun w ↦ (hammingDist 0 w : ℝ) < (1 / 2 - ε) * (l : ℝ))
    (Classical.decPred _) univ

private lemma exp_bound_lt_two (ε : ℝ) (hε : 0 < ε) :
    ∃ t > 0, (1 + Real.exp t) / Real.exp (t * (1 / 2 + ε)) < 2 := by
  set t := min 1 (2 * ε)
  have ht_pos : 0 < t := lt_min zero_lt_one (by linarith)
  have ht_le_one : t ≤ 1 := min_le_left 1 (2 * ε)
  have ht_le_eps : t ≤ 2 * ε := min_le_right 1 (2 * ε)
  use t, ht_pos
  have h1 : 1 - t / 2 ≤ Real.exp (-(t / 2)) := by linarith [Real.add_one_le_exp (-(t / 2))]
  have h2 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h3 : 1 + ε * t ≤ Real.exp (ε * t) := by linarith [Real.add_one_le_exp (ε * t)]
  have hp1 : Real.exp (t / 2) * (1 - t / 2) ≤ 1 := by
    calc Real.exp (t / 2) * (1 - t / 2)
        ≤ Real.exp (t / 2) * Real.exp (-(t / 2)) := by gcongr
      _ = Real.exp (t / 2 + -(t / 2)) := (Real.exp_add _ _).symm
      _ = 1 := by simp only [add_neg_cancel, Real.exp_zero]
  have hp2 : Real.exp (-(t / 2)) * (1 + t / 2) ≤ 1 := by
    calc Real.exp (-(t / 2)) * (1 + t / 2)
        ≤ Real.exp (-(t / 2)) * Real.exp (t / 2) := by gcongr
      _ = Real.exp (-(t / 2) + t / 2) := (Real.exp_add _ _).symm
      _ = 1 := by simp only [neg_add_cancel, Real.exp_zero]
  have hp3 : (1 + Real.exp t) * (1 - t ^ 2 / 4) ≤ 2 * Real.exp (t / 2) := by
    have heq : 1 + Real.exp t = Real.exp (t / 2) * (Real.exp (-(t / 2)) + Real.exp (t / 2)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      rw [Real.exp_zero]; ring
    rw [heq]
    have h_pos2 : 0 ≤ Real.exp (t / 2) * (1 - t / 2) :=
      mul_nonneg (Real.exp_nonneg _) (by linarith)
    nlinarith
  have h_gt_one : 1 < (1 - t ^ 2 / 4) * (1 + ε * t) := by
    have : t ^ 2 ≤ t := by nlinarith
    have : ε * t ^ 2 ≤ ε * t := by nlinarith
    nlinarith
  rw [div_lt_iff₀ (Real.exp_pos _)]
  have hexp_split : Real.exp (t * (1 / 2 + ε)) = Real.exp (t / 2) * Real.exp (ε * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp_split]
  have h_pos_lhs : 0 < 1 + Real.exp t := by positivity
  calc 1 + Real.exp t
      < (1 + Real.exp t) * ((1 - t ^ 2 / 4) * (1 + ε * t)) :=
        lt_mul_of_one_lt_right h_pos_lhs h_gt_one
    _ = (1 + Real.exp t) * (1 - t ^ 2 / 4) * (1 + ε * t) := by ring
    _ ≤ (2 * Real.exp (t / 2)) * (1 + ε * t) :=
        mul_le_mul_of_nonneg_right hp3 (by positivity)
    _ ≤ (2 * Real.exp (t / 2)) * Real.exp (ε * t) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * (Real.exp (t / 2) * Real.exp (ε * t)) := by ring

private lemma card_badZero_bound (ε : ℝ) (t : ℝ) (ht : 0 < t) (l : ℕ) :
    (#(badZero ε l) : ℝ) ≤ ((1 + Real.exp t) / Real.exp (t * (1 / 2 + ε))) ^ l := by
  let Z : (Fin l → Fin 2) → ℕ := fun w ↦ l - hammingNorm w
  have hZ_sum : ∀ w : Fin l → Fin 2, hammingDist 0 w + Z w = l := by
    intro w
    rw [hammingDist_zero_left]
    have hle : hammingNorm w ≤ l := by
      simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := w)
    exact Nat.add_sub_of_le hle
  have h_prod_sum : ∑ w : Fin l → Fin 2, (Real.exp t) ^ (Z w) = (1 + Real.exp t) ^ l := by
    have h_term : ∀ w : Fin l → Fin 2,
        (Real.exp t) ^ (Z w) = ∏ k : Fin l, (if w k = 0 then Real.exp t else 1) := by
      intro w
      rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, Fintype.card_fin, one_pow, mul_one]
    simp_rw [h_term]
    rw [← Fintype.prod_sum (fun (_k : Fin l) (b : Fin 2) ↦ if b = 0 then Real.exp t else 1)]
    simp only [Fin.isValue, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, add_comm, prod_const,
      card_univ, Fintype.card_fin]
  have h_le_each : ∀ w ∈ badZero ε l,
      (Real.exp (t * (1 / 2 + ε))) ^ l ≤ (Real.exp t) ^ (Z w) := by
    intro w hw
    simp only [badZero, mem_filter, mem_univ, true_and] at hw
    have hZw : (1 / 2 + ε) * (l : ℝ) ≤ (Z w : ℝ) := by
      have h1 : (hammingDist 0 w : ℝ) + (Z w : ℝ) = (l : ℝ) := by exact_mod_cast hZ_sum w
      linarith
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith
  have h_sum_le : (#(badZero ε l) : ℝ) * (Real.exp (t * (1 / 2 + ε))) ^ l ≤
      (1 + Real.exp t) ^ l := by
    calc (#(badZero ε l) : ℝ) * (Real.exp (t * (1 / 2 + ε))) ^ l
        = ∑ _w ∈ badZero ε l, (Real.exp (t * (1 / 2 + ε))) ^ l := by
          simp only [one_div, sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ badZero ε l, (Real.exp t) ^ (Z w) := sum_le_sum h_le_each
      _ ≤ ∑ w : Fin l → Fin 2, (Real.exp t) ^ (Z w) :=
          sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (1 + Real.exp t) ^ l := h_prod_sum
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact h_sum_le

private lemma exists_l0_beta (ε : ℝ) (hε : 0 < ε) :
    ∃ (l₀ : ℕ) (β : ℝ), 0 < β ∧
      ∀ M : ℕ, ∑ l ∈ Icc (l₀ + 1) M,
        (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ) ≤ 1 - β := by
  rcases exp_bound_lt_two ε hε with ⟨t, ht, hc_lt⟩
  set c := (1 + Real.exp t) / Real.exp (t * (1 / 2 + ε))
  have hc_pos : 0 < c := by positivity
  set β := (c + 2) / 4
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt_one : β < 1 := by dsimp [β]; linarith
  have h2β_gt_c : c < 2 * β := by dsimp [β]; linarith
  set r := c / (2 * β)
  have hr_pos : 0 < r := div_pos hc_pos (by linarith)
  have hr_lt_one : r < 1 := (div_lt_one (by linarith)).mpr h2β_gt_c
  have h_target_pos : 0 < (1 - β) * (1 - r) / β := by
    have : 0 < 1 - β := by linarith
    have : 0 < 1 - r := by linarith
    positivity
  rcases exists_pow_lt_of_lt_one h_target_pos hr_lt_one with ⟨l₀, hl₀⟩
  refine ⟨l₀, β, hβ_pos, fun M ↦ ?_⟩
  have h_term : ∀ l ∈ Icc (l₀ + 1) M,
      (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ) ≤ β * r ^ l := by
    intro l _
    have hB : (#(badZero ε l) : ℝ) ≤ c ^ l := card_badZero_bound ε t ht l
    calc (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ)
        ≤ c ^ l * β / (2 * β) ^ l := by gcongr
      _ = β * (c / (2 * β)) ^ l := by rw [div_pow c (2 * β) l, mul_comm, mul_div_assoc]
      _ = β * r ^ l := rfl
  calc ∑ l ∈ Icc (l₀ + 1) M, (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ)
      ≤ ∑ l ∈ Icc (l₀ + 1) M, β * r ^ l := sum_le_sum h_term
    _ = β * ∑ l ∈ Ico (l₀ + 1) (M + 1), r ^ l := by
        rw [← mul_sum]; rfl
    _ ≤ β * (r ^ (l₀ + 1) / (1 - r)) := by
        gcongr; exact geom_sum_Ico_le_of_lt_one (le_of_lt hr_pos) hr_lt_one
    _ ≤ β * (r ^ l₀ / (1 - r)) := by
        have : 0 ≤ 1 - r := by linarith
        have : r ^ (l₀ + 1) ≤ r ^ l₀ := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) (le_of_lt hr_lt_one)
        gcongr
    _ ≤ 1 - β := by
        have h1r : 0 < 1 - r := by linarith
        rw [← mul_div_assoc, div_le_iff₀ h1r]
        rw [lt_div_iff₀ hβ_pos] at hl₀
        linarith

private def uVec {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (hml : m + l ≤ N) (hlm : l ≤ m) :
    Fin l → Fin 2 :=
  fun k ↦ a ⟨m - l + k.val, by omega⟩

private def vVec {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (hml : m + l ≤ N) : Fin l → Fin 2 :=
  fun k ↦ a ⟨m + k.val, by omega⟩

private def replaceVec {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (w : Fin l → Fin 2) :
    Fin N → Fin 2 :=
  fun j ↦ if h : m ≤ j.val ∧ j.val < m + l then w ⟨j.val - m, by omega⟩ else a j

private lemma replaceVec_lt {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (w : Fin l → Fin 2)
    (j : Fin N) (hj : j.val < m) : replaceVec a m l w j = a j := by
  simp only [replaceVec, Nat.not_le.mpr hj, false_and, ↓reduceDIte]

private lemma uVec_replace {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (hml : m + l ≤ N) (hlm : l ≤ m)
    (w : Fin l → Fin 2) :
    uVec (replaceVec a m l w) m l hml hlm = uVec a m l hml hlm := by
  funext k
  exact replaceVec_lt a m l w ⟨m - l + k.val, by omega⟩ (by dsimp; omega)

private lemma vVec_replace {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (hml : m + l ≤ N)
    (w : Fin l → Fin 2) :
    vVec (replaceVec a m l w) m l hml = w := by
  funext k
  have hcond : m ≤ m + k.val ∧ m + k.val < m + l := ⟨by omega, by omega⟩
  simp only [vVec, replaceVec, hcond, and_self, ↓reduceDIte, add_tsub_cancel_left, Fin.eta]

private lemma replaceVec_vVec {N : ℕ} (a : Fin N → Fin 2) (m l : ℕ) (hml : m + l ≤ N)
    (w : Fin l → Fin 2) :
    replaceVec (replaceVec a m l w) m l (vVec a m l hml) = a := by
  funext j
  by_cases h : m ≤ j.val ∧ j.val < m + l
  · simp only [replaceVec, h, and_self, ↓reduceDIte, vVec, Nat.add_sub_of_le h.1, Fin.eta]
  · simp only [replaceVec, h, ↓reduceDIte]

private def swapBlocks {N : ℕ} (m l : ℕ) (hml : m + l ≤ N) (hlm : l ≤ m)
    (p : (Fin N → Fin 2) × (Fin l → Fin 2)) : (Fin N → Fin 2) × (Fin l → Fin 2) :=
  (replaceVec p.1 m l (uVec p.1 m l hml hlm + p.2),
   uVec p.1 m l hml hlm + vVec p.1 m l hml)

private lemma swapBlocks_involutive {N : ℕ} (m l : ℕ) (hml : m + l ≤ N) (hlm : l ≤ m) :
    Function.Involutive (swapBlocks m l hml hlm) := by
  intro ⟨a, w⟩
  dsimp [swapBlocks]
  rw [uVec_replace, vVec_replace, pi_fin2_add_cancel, pi_fin2_add_cancel, replaceVec_vVec]

private def GoodUpTo {N : ℕ} (ε : ℝ) (l₀ n : ℕ) (a : Fin N → Fin 2) : Prop :=
  ∀ l > l₀, ∀ i, i + 2 * l ≤ n → (hiN : i + 2 * l ≤ N) →
    (1 / 2 - ε) * (l : ℝ) ≤
      (hammingDist (fun k : Fin l ↦ a ⟨i + k.val, by omega⟩)
        (fun k : Fin l ↦ a ⟨i + l + k.val, by omega⟩) : ℝ)

private lemma goodUpTo_replace {N : ℕ} (ε : ℝ) (l₀ m l : ℕ)
    (a : Fin N → Fin 2) (w : Fin l → Fin 2) :
    GoodUpTo ε l₀ m (replaceVec a m l w) ↔ GoodUpTo ε l₀ m a := by
  unfold GoodUpTo
  refine forall_congr' fun l' ↦ imp_congr_right fun _ ↦ forall_congr' fun i' ↦
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  have hu : (fun k : Fin l' ↦ replaceVec a m l w ⟨i' + k.val, by omega⟩) =
      (fun k : Fin l' ↦ a ⟨i' + k.val, by omega⟩) := by
    funext k; exact replaceVec_lt a m l w ⟨i' + k.val, by omega⟩ (by dsimp; omega)
  have hv : (fun k : Fin l' ↦ replaceVec a m l w ⟨i' + l' + k.val, by omega⟩) =
      (fun k : Fin l' ↦ a ⟨i' + l' + k.val, by omega⟩) := by
    funext k; exact replaceVec_lt a m l w ⟨i' + l' + k.val, by omega⟩ (by dsimp; omega)
  rw [hu, hv]

private noncomputable def goodSet {N : ℕ} (ε : ℝ) (l₀ n : ℕ) : Finset (Fin N → Fin 2) :=
  @Finset.filter _ (GoodUpTo ε l₀ n) (Classical.decPred _) univ

private lemma card_bad_slice_le {N : ℕ} (ε : ℝ) (l₀ m l : ℕ) (hml : m + l ≤ N) (hlm : l ≤ m) :
    #(@Finset.filter _ (fun a ↦
        (hammingDist (uVec a m l hml hlm) (vVec a m l hml) : ℝ) < (1 / 2 - ε) * (l : ℝ))
      (Classical.decPred _) (goodSet (N := N) ε l₀ m)) * 2 ^ l ≤
      #(goodSet (N := N) ε l₀ m) * #(badZero ε l) := by
  have h_card_univ : #(univ : Finset (Fin l → Fin 2)) = 2 ^ l := by
    simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const]
  rw [← h_card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (swapBlocks m l hml hlm) (fun p hp ↦ ?_) ?_
  · simp only [Finset.mem_coe, mem_product, mem_filter, mem_univ, true_and, goodSet, badZero,
      swapBlocks] at hp ⊢
    refine ⟨(goodUpTo_replace ε l₀ m l p.1 _).mpr hp.1.1, ?_⟩
    rw [← hammingDist_eq_zero_add]
    exact hp.1.2
  · exact (swapBlocks_involutive m l hml hlm).injective.injOn

private lemma card_goodSet_step {N : ℕ} (ε : ℝ) (l₀ n : ℕ) (hn1 : n + 1 ≤ N) :
    (#(goodSet (N := N) ε l₀ n) : ℝ) ≤
      (#(goodSet (N := N) ε l₀ (n + 1)) : ℝ) +
        ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
          (#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * (#(badZero ε l) : ℝ) / (2 ^ l : ℝ) := by
  classical
  let slice (l : ℕ) : Finset (Fin N → Fin 2) :=
    if hl : 2 * l ≤ n + 1 then
      @Finset.filter _ (fun a ↦
          (hammingDist (uVec a (n + 1 - l) l (by omega) (by omega))
            (vVec a (n + 1 - l) l (by omega)) : ℝ) < (1 / 2 - ε) * (l : ℝ))
        (Classical.decPred _) (goodSet (N := N) ε l₀ (n + 1 - l))
    else ∅
  have h_sub : goodSet (N := N) ε l₀ n ⊆
      goodSet (N := N) ε l₀ (n + 1) ∪ (Icc (l₀ + 1) ((n + 1) / 2)).biUnion slice := by
    intro a ha
    rw [mem_union]
    by_cases ha1 : a ∈ goodSet (N := N) ε l₀ (n + 1)
    · exact Or.inl ha1
    · right
      simp only [goodSet, mem_filter, mem_univ, true_and, GoodUpTo] at ha ha1
      push Not at ha1
      rcases ha1 with ⟨l, hl₀, i, hi1, hiN, hbad⟩
      have hi_eq : i + 2 * l = n + 1 := by
        by_contra hne
        have hi_le : i + 2 * l ≤ n := by omega
        exact not_le_of_gt hbad (ha l hl₀ i hi_le hiN)
      have hl_le : 2 * l ≤ n + 1 := by omega
      rw [mem_biUnion]
      refine ⟨l, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [slice]
      simp only [hl_le, ↓reduceDIte, mem_filter, goodSet, mem_univ, true_and]
      refine ⟨fun l' hl' i' hi' hiN' ↦ ha l' hl' i' (by omega) hiN', ?_⟩
      have hu : uVec a (n + 1 - l) l (by omega) (by omega) =
          fun k : Fin l ↦ a ⟨i + k.val, by omega⟩ := by
        funext k; exact congr_arg a (Fin.ext (by dsimp; omega))
      have hv : vVec a (n + 1 - l) l (by omega) =
          fun k : Fin l ↦ a ⟨i + l + k.val, by omega⟩ := by
        funext k; exact congr_arg a (Fin.ext (by dsimp; omega))
      rw [hu, hv]
      exact hbad
  have h_card_nat : #(goodSet (N := N) ε l₀ n) ≤
      #(goodSet (N := N) ε l₀ (n + 1)) + ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2), #(slice l) := by
    calc #(goodSet (N := N) ε l₀ n)
        ≤ #(goodSet (N := N) ε l₀ (n + 1) ∪ (Icc (l₀ + 1) ((n + 1) / 2)).biUnion slice) :=
          card_le_card h_sub
      _ ≤ #(goodSet (N := N) ε l₀ (n + 1)) + #((Icc (l₀ + 1) ((n + 1) / 2)).biUnion slice) :=
          card_union_le _ _
      _ ≤ #(goodSet (N := N) ε l₀ (n + 1)) + ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2), #(slice l) := by
          gcongr; exact card_biUnion_le
  have h_card_real : (#(goodSet (N := N) ε l₀ n) : ℝ) ≤
      (#(goodSet (N := N) ε l₀ (n + 1)) : ℝ) +
        ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2), (#(slice l) : ℝ) := by
    exact_mod_cast h_card_nat
  refine h_card_real.trans (add_le_add_right (sum_le_sum fun l hl ↦ ?_) _)
  have hl_le : 2 * l ≤ n + 1 := by rw [mem_Icc] at hl; omega
  dsimp [slice]
  simp only [hl_le, ↓reduceDIte]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast card_bad_slice_le (N := N) ε l₀ (n + 1 - l) l (by omega) (by omega)

private lemma card_goodSet_inductive {N : ℕ} (ε : ℝ) (l₀ : ℕ) (β : ℝ) (hβ0 : 0 < β)
    (h_sum : ∀ M : ℕ, ∑ l ∈ Icc (l₀ + 1) M,
      (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ) ≤ 1 - β)
    (n : ℕ) (hn : n ≤ N) :
    ∀ k ≤ n, (#(goodSet (N := N) ε l₀ k) : ℝ) * β ^ (n - k) ≤
      (#(goodSet (N := N) ε l₀ n) : ℝ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [tsub_self, pow_zero, mul_one, le_rfl]
  | succ n ih =>
    have ih' := ih (by omega)
    have h_step_term : ∀ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
        (#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * (#(badZero ε l) : ℝ) / (2 ^ l : ℝ) ≤
          (#(goodSet (N := N) ε l₀ n) : ℝ) *
            ((#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ)) := by
      intro l hl
      rw [mem_Icc] at hl
      have hl1 : 1 ≤ l := by omega
      have h_ih := ih' (n + 1 - l) (by omega)
      have h_sub : n - (n + 1 - l) = l - 1 := by omega
      rw [h_sub] at h_ih
      have h_pow : (2 * β) ^ l = (2 ^ l : ℝ) * (β ^ (l - 1) * β) := by
        rw [mul_pow, ← pow_succ, Nat.sub_add_cancel hl1]
      rw [h_pow, div_le_iff₀ (by positivity)]
      calc (#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * (#(badZero ε l) : ℝ)
          = ((#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * β ^ (l - 1)) *
              ((#(badZero ε l) : ℝ) * β / (β ^ (l - 1) * β)) := by
            have : β ^ (l - 1) * β ≠ 0 := by positivity
            field_simp
        _ ≤ (#(goodSet (N := N) ε l₀ n) : ℝ) *
              ((#(badZero ε l) : ℝ) * β / (β ^ (l - 1) * β)) := by gcongr
        _ = (#(goodSet (N := N) ε l₀ n) : ℝ) *
              ((#(badZero ε l) : ℝ) * β / ((2 ^ l : ℝ) * (β ^ (l - 1) * β))) * 2 ^ l := by
            have : (2 ^ l : ℝ) ≠ 0 := by positivity
            have : β ^ (l - 1) * β ≠ 0 := by positivity
            field_simp
    have h_sum_step : ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
        (#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * (#(badZero ε l) : ℝ) / (2 ^ l : ℝ) ≤
          (#(goodSet (N := N) ε l₀ n) : ℝ) * (1 - β) := by
      calc ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
            (#(goodSet (N := N) ε l₀ (n + 1 - l)) : ℝ) * (#(badZero ε l) : ℝ) / (2 ^ l : ℝ)
          ≤ ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
              (#(goodSet (N := N) ε l₀ n) : ℝ) *
                ((#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ)) :=
            sum_le_sum h_step_term
        _ = (#(goodSet (N := N) ε l₀ n) : ℝ) *
              ∑ l ∈ Icc (l₀ + 1) ((n + 1) / 2),
                (#(badZero ε l) : ℝ) * β / ((2 * β) ^ l : ℝ) := by rw [← mul_sum]
        _ ≤ (#(goodSet (N := N) ε l₀ n) : ℝ) * (1 - β) := by
            gcongr; exact h_sum ((n + 1) / 2)
    have h_next : (#(goodSet (N := N) ε l₀ n) : ℝ) * β ≤
        (#(goodSet (N := N) ε l₀ (n + 1)) : ℝ) := by
      have h_st := card_goodSet_step (N := N) ε l₀ n hn
      linarith
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [tsub_self, pow_zero, mul_one, le_rfl]
    · have h_sub : n + 1 - k = (n - k) + 1 := by omega
      rw [h_sub, pow_succ, ← mul_assoc]
      calc (#(goodSet (N := N) ε l₀ k) : ℝ) * β ^ (n - k) * β
          ≤ (#(goodSet (N := N) ε l₀ n) : ℝ) * β := by gcongr; exact ih' k (by omega)
        _ ≤ (#(goodSet (N := N) ε l₀ (n + 1)) : ℝ) := h_next

/-- **Infinite binary sequence with large adjacent-block Hamming distance**: for every `ε > 0`,
there exist `l₀ : ℕ` and an infinite binary sequence `a : ℕ → Fin 2` such that for every `l > l₀`
and every `i : ℕ`, the adjacent length-`l` blocks `k ↦ a (i + k)` and `k ↦ a (i + l + k)` have
Hamming distance at least `(1 / 2 - ε) * l`. -/
theorem exists_binarySeq_adjacentBlock_hammingDist_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (l₀ : ℕ) (a : ℕ → Fin 2), ∀ l > l₀, ∀ i : ℕ,
      (1 / 2 - ε) * (l : ℝ) ≤
        (hammingDist (fun k : Fin l ↦ a (i + k)) (fun k : Fin l ↦ a (i + l + k)) : ℝ) := by
  classical
  -- Step 1: Choose threshold `l₀` and growth ratio `β ∈ (0, 1)` from the Hamming ball bound.
  rcases exists_l0_beta ε hε with ⟨l₀, β, hβ0, h_sum⟩
  use l₀
  -- Step 2: Define nested closed sets `T N` of sequences avoiding bad adjacent blocks in `[0, N)`.
  let T (N : ℕ) : Set (ℕ → Fin 2) :=
    {a : ℕ → Fin 2 | ∀ l > l₀, ∀ i, i + 2 * l ≤ N →
      (1 / 2 - ε) * (l : ℝ) ≤
        (hammingDist (fun k : Fin l ↦ a (i + k)) (fun k : Fin l ↦ a (i + l + k)) : ℝ)}
  have hT_closed : ∀ N, IsClosed (T N) := by
    intro N
    simp only [T, Set.ofPred_forall]
    refine isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦
      isClosed_iInter fun _ ↦ ?_
    refine isClosed_le continuous_const ?_
    fun_prop
  have hT_mono : ∀ N, T (N + 1) ⊆ T N := fun N a ha l hl i hi ↦ ha l hl i (by omega)
  -- Step 3: Show each `T N` is nonempty via the inductive cardinality bound, then apply
  -- compactness.
  have hT_nonempty : ∀ N, (T N).Nonempty := by
    intro N
    have h_ind := card_goodSet_inductive (N := N) ε l₀ β hβ0 h_sum N le_rfl 0 (Nat.zero_le N)
    have h_G0 : goodSet (N := N) ε l₀ 0 = univ := by
      rw [goodSet, filter_eq_self]
      intro a _ l hl i hi
      omega
    have h_pos_real : 0 < (#(goodSet (N := N) ε l₀ N) : ℝ) := by
      rw [h_G0, Nat.sub_zero] at h_ind
      have : 0 < (#(univ : Finset (Fin N → Fin 2)) : ℝ) * β ^ N := by
        simp only [card_univ, Fintype.card_pi, Fintype.card_fin]
        positivity
      linarith
    have h_pos_nat : 0 < #(goodSet (N := N) ε l₀ N) := by exact_mod_cast h_pos_real
    rcases Finset.card_pos.mp h_pos_nat with ⟨a₀, ha₀⟩
    simp only [goodSet, mem_filter, mem_univ, true_and, GoodUpTo] at ha₀
    refine ⟨fun j ↦ if hj : j < N then a₀ ⟨j, hj⟩ else 0, fun l hl i hi ↦ ?_⟩
    have hu : (fun k : Fin l ↦ (if hj : i + k.val < N then a₀ ⟨i + k.val, hj⟩ else 0)) =
        (fun k : Fin l ↦ a₀ ⟨i + k.val, by omega⟩) := by
      funext k; exact dite_eq_left (by omega)
    have hv : (fun k : Fin l ↦ (if hj : i + l + k.val < N then a₀ ⟨i + l + k.val, hj⟩ else 0)) =
        (fun k : Fin l ↦ a₀ ⟨i + l + k.val, by omega⟩) := by
      funext k; exact dite_eq_left (by omega)
    dsimp only
    rw [hu, hv]
    exact ha₀ l hl i hi hi
  have h_inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hT_mono hT_nonempty (hT_closed 0).isCompact hT_closed
  rcases h_inter with ⟨a, ha⟩
  exact ⟨a, fun l hl i ↦ (Set.mem_iInter.mp ha (i + 2 * l)) l hl i le_rfl⟩

end BinarySequenceHamming

end ProbabilityTheory

end PaperLib
