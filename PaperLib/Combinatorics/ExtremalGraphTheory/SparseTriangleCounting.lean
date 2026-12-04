module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr

import PaperLib.Combinatorics.ExtremalGraphTheory.RandomColoring
import PaperLib.Combinatorics.HypergraphRegularity.KlrCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Triangle Counting and Upper-Uniformity Concentration

This module proves the canonical `Ω(p^3 n^3)` probabilistic KŁR triangle counting theorem for
sparse Erdős–Rényi random graphs `G(3n, p)` in `namespace PaperLib.SimpleGraph`:

1. **Upper-uniformity of `G(3n, p)`** (`prob_not_isUpperUniform_le`): exponential tail bound for
   `(η₀ / 3, 2, p)`-upper-uniformity of `G(3n, p)`.
2. **Dense-regime tripartite triangle counting**
   (`card_cliqueFinset_three_ge_of_dense_isSparseRegular`): deterministic `Ω(p^3 n^3)` triangle
   lower bound for `(ε, p)`-sparse-regular `d`-dense tripartite graphs whenever `4 * ε / d ≤ p`.
3. **Random subgraph triangle expectation and regularity preservation**
   (`sum_bernoulliWeight_card_cliqueFinset_three`, `prob_subsample_not_sparseRegular_le`): exact
   expected triangle count and exponential preservation of sparse regularity under `q`-subsampling
   inside an upper-uniform host graph.
4. **Canonical `Ω(p^3 n^3)` probabilistic KŁR triangle counting**
   (`probabilistic_sparse_klr_triangle_count`): combining the dense regime with a random
   `k`-coloring reduction to the KŁR theorem via conditional stochastic dominance.
-/

public section

open Finset SimpleGraph PaperLib.Finset

namespace PaperLib.SimpleGraph

/-! ### Section 1: Upper-Uniformity Concentration in `G(3n, p)` -/

section UpperUniformity

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s₁ ∪ s₂, w x ≤ ∑ x ∈ s₁, w x + ∑ x ∈ s₂, w x := by
  have hun := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, w x := sum_nonneg fun x _ ↦ hw x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion f, w x ≤ ∑ i ∈ s, ∑ x ∈ f i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := f a) (s₂ := t.biUnion f) (f := w)
    have hinter : 0 ≤ ∑ x ∈ f a ∩ t.biUnion f, w x := sum_nonneg fun x _ ↦ hw x
    linarith

private lemma sum_indicator_eq_sum_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    ∑ x ∈ s, Set.indicator {x | P x} f x = ∑ x ∈ s.filter P, f x := by
  rw [sum_filter]; exact sum_congr rfl fun x _ ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- **Upper-uniformity of `G(3n, p)`**: for `1 ≤ n`, `0 < η₀`, and
`96 * log 2 / η₀ ^ 2 * n ^ (-(1 / 2)) ≤ p ≤ 1`, the Erdős–Rényi graph `G(3 * n, p)` fails
`(η₀ / 3, 2, p)`-upper-uniformity with probability at most `exp (-(η₀ ^ 2 / 16) * p * n ^ 2)`. -/
theorem prob_not_isUpperUniform_le {n : ℕ} (hn : 1 ≤ n) {η₀ p : ℝ} (hη₀ : 0 < η₀)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpC : 96 * Real.log 2 / η₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p) :
    ∑ E ∈ (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset.powerset,
        Set.indicator {E | ¬ (edgeSampleGraph E).IsUpperUniform (η₀ / 3) 2 p}
          (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset) E ≤
      Real.exp (-(η₀ ^ 2 / 16) * p * (n : ℝ) ^ 2) := by
  classical
  rw [sum_indicator_eq_sum_filter]
  let ground := (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset
  let pairs :=
    ((univ : Finset (Fin (3 * n))).powerset ×ˢ (univ : Finset (Fin (3 * n))).powerset).filter
      fun AB ↦ Disjoint AB.1 AB.2 ∧ η₀ * (n : ℝ) ≤ (#AB.1 : ℝ) ∧ η₀ * (n : ℝ) ≤ (#AB.2 : ℝ)
  let badAB : Finset (Fin (3 * n)) × Finset (Fin (3 * n)) →
      Finset (Finset (Sym2 (Fin (3 * n)))) := fun AB ↦
    ground.powerset.filter fun E ↦
      (1 / 4 : ℝ) * (p * (#(pairEdges AB.1 AB.2) : ℝ)) +
        (1 / 4 : ℝ) * (p * (#(pairEdges AB.1 AB.2) : ℝ)) ≤
        (1 / 4 : ℝ) * (#(pairEdges AB.1 AB.2 ∩ E) : ℝ)
  have hcov : ground.powerset.filter
      (fun E ↦ ¬ (edgeSampleGraph E).IsUpperUniform (η₀ / 3) 2 p) ⊆ pairs.biUnion badAB := by
    intro E hE
    rcases mem_filter.mp hE with ⟨hEp, hnot⟩
    rw [isUpperUniform_iff] at hnot; push Not at hnot
    rcases hnot with ⟨A, B, hd, hA, hB, hdens⟩
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hA hB
    have hA' : η₀ * (n : ℝ) ≤ (#A : ℝ) := by linarith
    have hB' : η₀ * (n : ℝ) ≤ (#B : ℝ) := by linarith
    have hABp : (A, B) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_powerset.mpr (subset_univ _)⟩, hd, hA', hB'⟩
    have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA'
    have hBpos : (0 : ℝ) < (#B : ℝ) := lt_of_lt_of_le (by positivity) hB'
    have hEeq : (edgeSampleGraph E).edgeFinset = E := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeSampleGraph_adj]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_edgeFinset.mp ((mem_powerset.mp hEp) h)⟩⟩
    have hinter : #((edgeSampleGraph E).interedges A B) = #(pairEdges A B ∩ E) := by
      rw [← card_edgeFinset_inter_pairEdges _ hd, hEeq, inter_comm]
    rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, lt_div_iff₀ (mul_pos hApos hBpos)] at hdens
    rw [hinter] at hdens
    refine mem_biUnion.mpr ⟨(A, B), hABp, mem_filter.mpr ⟨hEp, ?_⟩⟩
    rw [card_pairEdges_of_disjoint hd, Nat.cast_mul]; linarith
  have hsum_le : ∑ E ∈ ground.powerset.filter
        (fun E ↦ ¬ (edgeSampleGraph E).IsUpperUniform (η₀ / 3) 2 p),
        Finset.bernoulliWeight p ground E ≤
      ∑ AB ∈ pairs, ∑ E ∈ badAB AB, Finset.bernoulliWeight p ground E :=
    (sum_le_sum_of_subset_of_nonneg hcov fun E _ _ ↦
      Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E).trans
      (sum_biUnion_le_of_nonneg pairs badAB fun E ↦
        Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
  have heach : ∀ AB ∈ pairs, ∑ E ∈ badAB AB, Finset.bernoulliWeight p ground E ≤
      Real.exp (-(η₀ ^ 2 / 8) * p * (n : ℝ) ^ 2) := fun AB hAB ↦ by
    rcases mem_filter.mp hAB with ⟨_, hd, hA, hB⟩
    have hch := bernoulliWeight_chernoff_tail (pairEdges_subset_top_edgeFinset hd) hp₀.le hp₁
      (s := (1 / 4 : ℝ)) (t := (1 / 4 : ℝ) * (p * (#(pairEdges AB.1 AB.2) : ℝ))) (by norm_num)
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hcard : η₀ ^ 2 * (n : ℝ) ^ 2 ≤ (#(pairEdges AB.1 AB.2) : ℝ) := by
      rw [card_pairEdges_of_disjoint hd, Nat.cast_mul]
      nlinarith [mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hcard hp₀.le]
  have hpairs_le : (#pairs : ℝ) ≤ (2 : ℝ) ^ (6 * n) := by
    have h1 : #pairs ≤ 2 ^ (3 * n) * 2 ^ (3 * n) := (card_filter_le _ _).trans_eq
      (by simp only [card_product, card_powerset, card_univ, Fintype.card_fin])
    exact_mod_cast h1.trans_eq (by rw [← pow_add, show 3 * n + 3 * n = 6 * n by omega])
  have hlog : (6 * n : ℝ) * Real.log 2 ≤ (η₀ ^ 2 / 16) * p * (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnr : (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (by positivity),
        show -(1 / 2 : ℝ) + (2 : ℕ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.rpow_add_one (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hn1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right hpC (sq_nonneg (n : ℝ))
    have heq : (η₀ ^ 2 / 16) * (96 * Real.log 2 / η₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) =
        6 * Real.log 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) := by
      field_simp [hη₀.ne']; ring
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ η₀ ^ 2 / 16 by positivity),
      mul_le_mul_of_nonneg_left hnr (show 0 ≤ 6 * Real.log 2 by positivity)]
  calc ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ (edgeSampleGraph E).IsUpperUniform (η₀ / 3) 2 p),
          Finset.bernoulliWeight p ground E
      ≤ (#pairs : ℝ) * Real.exp (-(η₀ ^ 2 / 8) * p * (n : ℝ) ^ 2) :=
        hsum_le.trans ((sum_le_sum heach).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    _ ≤ (2 : ℝ) ^ (6 * n) * Real.exp (-(η₀ ^ 2 / 8) * p * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hpairs_le (Real.exp_nonneg _)
    _ = Real.exp ((6 * n : ℝ) * Real.log 2 - (η₀ ^ 2 / 8) * p * (n : ℝ) ^ 2) := by
        rw [show (2 : ℝ) ^ (6 * n) = Real.exp ((6 * n : ℝ) * Real.log 2) by
          rw [show (6 * n : ℝ) = ((6 * n : ℕ) : ℝ) by push_cast; rfl,
            Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(η₀ ^ 2 / 16) * p * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)

end UpperUniformity

/-! ### Section 2: Deterministic Dense-Regime Tripartite Triangle Counting -/

section DenseCounting

/-- **Dense-regime tripartite triangle counting**: if `H` has pairwise disjoint `n`-sets
`(V 0, V 1, V 2)` whose pairs are `(ε, p)`-sparse-regular of sparse density at least `d` with
`ε ≤ min (d / 8) (1 / 8)` and `4 * ε / d ≤ p`, then `H` contains at least
`(3 / 4) * (7 * d / 8) ^ 3 * p ^ 3 * n ^ 3` triangles. -/
theorem card_cliqueFinset_three_ge_of_dense_isSparseRegular {n : ℕ} {d ε p : ℝ} (hn : 1 ≤ n)
    (hd₀ : 0 < d) (hε₀ : 0 < ε) (hεd : ε ≤ d / 8) (hε1 : ε ≤ 1 / 8) (hp₀ : 0 < p)
    (hp_dense : 4 * ε / d ≤ p) {V : Fin 3 → Finset (Fin (3 * n))}
    (hVdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hVcard : ∀ i, #(V i) = n)
    (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj]
    (hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) :
    (3 / 4 : ℝ) * (7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 3 ≤ (#(H.cliqueFinset 3) : ℝ) := by classical
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbad : ∀ i : Fin 3, i ≠ 0 →
      (#((V 0).filter fun v ↦ (#(H.neighborFinset v ∩ V i) : ℝ) < (d - ε) * p * (n : ℝ)) : ℝ) <
        ε * (n : ℝ) := fun i hi ↦ by
    set B := (V 0).filter fun v ↦ (#(H.neighborFinset v ∩ V i) : ℝ) < (d - ε) * p * (n : ℝ)
    by_contra! hge
    have hBne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hge))
    have habs := (isSparseRegular_iff.mp (hreg 0 i hi.symm).1) B (filter_subset _ _) (V i)
      Subset.rfl (by rwa [hVcard 0]) (by rw [hVcard i]; nlinarith)
    have hdens : d - ε ≤ H.sparseDensity p B (V i) := by
      linarith [(abs_sub_le_iff.mp habs).2, (hreg 0 i hi.symm).2]
    have hinter_eq : #(H.interedges B (V i)) = ∑ v ∈ B, #(H.neighborFinset v ∩ V i) := by
      rw [show H.interedges B (V i) = B.biUnion fun v ↦ (H.neighborFinset v ∩ V i).image (v, ·) by
        ext ⟨u, w⟩; simp only [H.mem_interedges_iff, mem_biUnion, mem_image, mem_inter,
          mem_neighborFinset, Prod.mk.injEq]
        exact ⟨fun ⟨hu, hw, ha⟩ ↦ ⟨u, hu, w, ⟨ha, hw⟩, rfl, rfl⟩,
          fun ⟨_, hu, _, ⟨ha, hw⟩, rfl, rfl⟩ ↦ ⟨hu, hw, ha⟩⟩, card_biUnion]
      · exact sum_congr rfl fun v _ ↦ card_image_of_injOn fun _ _ _ _ h ↦ congrArg Prod.snd h
      · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]; intro _ h₁ h₂
        rcases mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
        exact huv (congrArg Prod.fst hEq).symm
    have hsum_lt : (#(H.interedges B (V i)) : ℝ) < (#B : ℝ) * ((d - ε) * p * (n : ℝ)) := by
      rw [hinter_eq, Nat.cast_sum]
      exact (sum_lt_sum_of_nonempty hBne fun v hv ↦ (mem_filter.mp hv).2).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    rw [sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, hVcard i, div_div, le_div_iff₀ (by positivity)] at hdens
    nlinarith
  let B₁ := (V 0).filter fun v ↦ (#(H.neighborFinset v ∩ V 1) : ℝ) < (d - ε) * p * (n : ℝ)
  let B₂ := (V 0).filter fun v ↦ (#(H.neighborFinset v ∩ V 2) : ℝ) < (d - ε) * p * (n : ℝ)
  let G₀ := V 0 \ (B₁ ∪ B₂)
  have hG₀ : (3 / 4 : ℝ) * (n : ℝ) ≤ (#G₀ : ℝ) := by
    have hnat : #(V 0) ≤ #G₀ + #B₁ + #B₂ := by
      have h1 : V 0 ⊆ G₀ ∪ (B₁ ∪ B₂) := fun v hv ↦ by
        by_cases h : v ∈ B₁ ∪ B₂
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := card_union_le B₁ B₂; omega
    have hr : (n : ℝ) ≤ (#G₀ : ℝ) + (#B₁ : ℝ) + (#B₂ : ℝ) := by
      rw [hVcard 0] at hnat; exact_mod_cast hnat
    have hB1 : (#B₁ : ℝ) < ε * (n : ℝ) := hbad 1 (by decide)
    have hB2 : (#B₂ : ℝ) < ε * (n : ℝ) := hbad 2 (by decide)
    nlinarith
  have htri_each : ∀ v ∈ G₀, (7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 2 ≤
      (#(H.interedges (H.neighborFinset v ∩ V 1) (H.neighborFinset v ∩ V 2)) : ℝ) := fun v hv ↦ by
    have hv0 := (mem_sdiff.mp hv).1; have hnot := (mem_sdiff.mp hv).2
    have hN₁ : (d - ε) * p * (n : ℝ) ≤ (#(H.neighborFinset v ∩ V 1) : ℝ) := by
      by_contra! hlt; exact hnot (mem_union_left _ (mem_filter.mpr ⟨hv0, hlt⟩))
    have hN₂ : (d - ε) * p * (n : ℝ) ≤ (#(H.neighborFinset v ∩ V 2) : ℝ) := by
      by_contra! hlt; exact hnot (mem_union_right _ (mem_filter.mpr ⟨hv0, hlt⟩))
    have hεN : ε * (n : ℝ) ≤ (d - ε) * p * (n : ℝ) := by
      have hdp : 4 * ε ≤ p * d := (div_le_iff₀ hd₀).mp hp_dense
      have hεp : ε ≤ (d - ε) * p := by nlinarith
      nlinarith
    have habs := (isSparseRegular_iff.mp (hreg 1 2 (by decide)).1)
      (H.neighborFinset v ∩ V 1) inter_subset_right (H.neighborFinset v ∩ V 2) inter_subset_right
      (by rw [hVcard 1]; linarith) (by rw [hVcard 2]; linarith)
    have hdens : d - ε ≤
        H.sparseDensity p (H.neighborFinset v ∩ V 1) (H.neighborFinset v ∩ V 2) := by
      linarith [(abs_sub_le_iff.mp habs).2, (hreg 1 2 (by decide)).2]
    have hde : 0 < d - ε := by linarith
    have hN₁pos : (0 : ℝ) < (#(H.neighborFinset v ∩ V 1) : ℝ) := lt_of_lt_of_le (by positivity) hN₁
    have hN₂pos : (0 : ℝ) < (#(H.neighborFinset v ∩ V 2) : ℝ) := lt_of_lt_of_le (by positivity) hN₂
    rw [sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, div_div, le_div_iff₀ (by positivity)] at hdens
    have hprod : ((7 * d / 8) * p * (n : ℝ)) ^ 2 ≤
        (#(H.neighborFinset v ∩ V 1) : ℝ) * (#(H.neighborFinset v ∩ V 2) : ℝ) := by
      have h1 : (7 * d / 8) * p * (n : ℝ) ≤ (#(H.neighborFinset v ∩ V 1) : ℝ) := by nlinarith
      have h2 : (7 * d / 8) * p * (n : ℝ) ≤ (#(H.neighborFinset v ∩ V 2) : ℝ) := by nlinarith
      nlinarith [mul_le_mul h1 h2 (by positivity) hN₁pos.le]
    nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ (7 * d / 8) * p by positivity)]
  have hinj : ∑ v ∈ G₀, #(H.interedges (H.neighborFinset v ∩ V 1) (H.neighborFinset v ∩ V 2)) ≤
      #(H.cliqueFinset 3) := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin (3 * n)))) ?_ ?_
    · rintro ⟨v, u, w⟩ hx
      rcases mem_sigma.mp hx with ⟨hv, huw⟩
      rcases H.mem_interedges_iff.mp huw with ⟨hu, hw, huw_adj⟩
      have hv0 : v ∈ V 0 := (mem_sdiff.mp hv).1
      rcases mem_inter.mp hu with ⟨hvu, hu1⟩; rcases mem_inter.mp hw with ⟨hvw, hw2⟩
      rw [mem_neighborFinset] at hvu hvw
      have hne01 : v ≠ u := fun h ↦
        Finset.disjoint_left.mp (hVdisj (by decide : (0 : Fin 3) ≠ 1)) hv0 (h ▸ hu1)
      have hne02 : v ≠ w := fun h ↦
        Finset.disjoint_left.mp (hVdisj (by decide : (0 : Fin 3) ≠ 2)) hv0 (h ▸ hw2)
      have hne12 : u ≠ w := fun h ↦
        Finset.disjoint_left.mp (hVdisj (by decide : (1 : Fin 3) ≠ 2)) hu1 (h ▸ hw2)
      refine mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_, by
        rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]⟩
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hvu
      · exact hvw
      · exact hvu.symm
      · exact absurd rfl hab
      · exact huw_adj
      · exact hvw.symm
      · exact huw_adj.symm
      · exact absurd rfl hab
    · rintro ⟨v₁, u₁, w₁⟩ h₁ ⟨v₂, u₂, w₂⟩ h₂ hEq
      have hmem : ∀ {x : Σ _ : Fin (3 * n), Fin (3 * n) × Fin (3 * n)},
          x ∈ G₀.sigma
            (fun v ↦ H.interedges (H.neighborFinset v ∩ V 1) (H.neighborFinset v ∩ V 2)) →
          x.1 ∈ V 0 ∧ x.2.1 ∈ V 1 ∧ x.2.2 ∈ V 2 := fun {x} hx ↦
        ⟨(mem_sdiff.mp (mem_sigma.mp hx).1).1,
          (mem_inter.mp (H.mem_interedges_iff.mp (mem_sigma.mp hx).2).1).2,
          (mem_inter.mp (H.mem_interedges_iff.mp (mem_sigma.mp hx).2).2.1).2⟩
      obtain ⟨hv₁, hu₁, hw₁⟩ := hmem (mem_coe.mp h₁)
      obtain ⟨hv₂, hu₂, hw₂⟩ := hmem (mem_coe.mp h₂)
      dsimp only at hEq
      have hv_eq : v₁ = v₂ := by
        have hm : v₁ ∈ ({v₂, u₂, w₂} : Finset (Fin (3 * n))) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd hu₂ (Finset.disjoint_left.mp (hVdisj (by decide : (0 : Fin 3) ≠ 1)) hv₁)
        · exact absurd hw₂ (Finset.disjoint_left.mp (hVdisj (by decide : (0 : Fin 3) ≠ 2)) hv₁)
      have hu_eq : u₁ = u₂ := by
        have hm : u₁ ∈ ({v₂, u₂, w₂} : Finset (Fin (3 * n))) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd hv₂ (Finset.disjoint_left.mp (hVdisj (by decide : (1 : Fin 3) ≠ 0)) hu₁)
        · rfl
        · exact absurd hw₂ (Finset.disjoint_left.mp (hVdisj (by decide : (1 : Fin 3) ≠ 2)) hu₁)
      have hw_eq : w₁ = w₂ := by
        have hm : w₁ ∈ ({v₂, u₂, w₂} : Finset (Fin (3 * n))) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd hv₂ (Finset.disjoint_left.mp (hVdisj (by decide : (2 : Fin 3) ≠ 0)) hw₁)
        · exact absurd hu₂ (Finset.disjoint_left.mp (hVdisj (by decide : (2 : Fin 3) ≠ 1)) hw₁)
        · rfl
      subst hv_eq hu_eq hw_eq; rfl
  have hr : (∑ v ∈ G₀,
      (#(H.interedges (H.neighborFinset v ∩ V 1) (H.neighborFinset v ∩ V 2)) : ℝ)) ≤
      (#(H.cliqueFinset 3) : ℝ) := by exact_mod_cast hinj
  have hsum_ge : (#G₀ : ℝ) * ((7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 2) ≤ (#(H.cliqueFinset 3) : ℝ) :=
    ((sum_le_sum htri_each).trans' (by rw [sum_const, nsmul_eq_mul])).trans hr
  nlinarith [mul_le_mul_of_nonneg_right hG₀
    (show 0 ≤ (7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 2 by positivity)]

end DenseCounting

/-! ### Section 3: Random Subgraph Triangle Expectation and Regularity Preservation -/

section SubsampleTools

/-- **Expected triangle count under `q`-subsampling**: for `H ≤ edgeSampleGraph E` (`E ⊆ E(K_V)`),
the expected number of triangles in `H ⊓ edgeSampleGraph Ec` when `Ec ⊆ E` is sampled with
probability `q` equals `q ^ 3 * #(H.cliqueFinset 3)`. -/
theorem sum_bernoulliWeight_card_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (H : SimpleGraph V) [DecidableRel H.Adj] (hHE : H ≤ edgeSampleGraph E)
    (q : ℝ) :
    ∑ Ec ∈ E.powerset, Finset.bernoulliWeight q E Ec *
        (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ) =
      q ^ 3 * (#(H.cliqueFinset 3) : ℝ) := by
  have hH_sub_E : H.edgeFinset ⊆ E := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => exact (edgeSampleGraph_adj.mp (hHE (mem_edgeFinset.mp he))).1
  let triEdges : Finset V → Finset (Sym2 V) := fun s ↦ s.offDiag.image fun p ↦ s(p.1, p.2)
  have htri_card : ∀ s : Finset V, s ∈ H.cliqueFinset 3 → #(triEdges s) = 3 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (mem_cliqueFinset_iff.mp hs).2
    have hte : triEdges {a, b, c} = {s(a, b), s(a, c), s(b, c)} := by
      ext e; simp only [triEdges, mem_image, mem_offDiag, mem_insert, mem_singleton, Prod.exists]
      constructor
      · rintro ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | simp [Sym2.eq_swap]
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, b, ⟨by simp, by simp, hab⟩, rfl⟩
        · exact ⟨a, c, ⟨by simp, by simp, hac⟩, rfl⟩
        · exact ⟨b, c, ⟨by simp, by simp, hbc⟩, rfl⟩
    rw [hte, card_insert_of_notMem, card_pair]
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hab rfl; exact hac rfl]
    · simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]; constructor
      · exact ⟨fun h ↦ hbc h.2, fun h ↦ hac h.1⟩
      · exact ⟨fun h ↦ hab h.1, fun h ↦ hac h.1⟩
  have htri_sub : ∀ s ∈ H.cliqueFinset 3, triEdges s ⊆ E := fun s hs e he ↦ by
    rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rcases mem_offDiag.mp huv with ⟨hu, hv, hne⟩
    exact hH_sub_E (mem_edgeFinset.mpr ((mem_cliqueFinset_iff.mp hs).1 hu hv hne))
  have hmem_inf : ∀ Ec ∈ E.powerset, ∀ s : Finset V,
      s ∈ (H ⊓ edgeSampleGraph Ec).cliqueFinset 3 ↔ s ∈ H.cliqueFinset 3 ∧ triEdges s ⊆ Ec := by
    intro Ec hEc s; simp only [mem_cliqueFinset_iff]
    constructor
    · rintro ⟨hcl, hcard⟩
      refine ⟨⟨fun u hu v hv huv ↦ (hcl hu hv huv).1, hcard⟩, fun e he ↦ ?_⟩
      rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rcases mem_offDiag.mp huv with ⟨hu, hv, hne⟩
      exact (edgeSampleGraph_adj.mp (hcl hu hv hne).2).1
    · rintro ⟨⟨hcl, hcard⟩, hsub⟩
      refine ⟨fun u hu v hv huv ↦ ⟨hcl hu hv huv, edgeSampleGraph_adj.mpr ⟨hsub ?_,
        H.ne_of_adj (hcl hu hv huv)⟩⟩, hcard⟩
      exact mem_image.mpr ⟨(u, v), mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
  have hcard_eq : ∀ Ec ∈ E.powerset,
      (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ) =
        ∑ s ∈ H.cliqueFinset 3, if triEdges s ⊆ Ec then (1 : ℝ) else 0 := fun Ec hEc ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by ext s; simp [hmem_inf Ec hEc s])
  calc ∑ Ec ∈ E.powerset, Finset.bernoulliWeight q E Ec *
          (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ)
      = ∑ Ec ∈ E.powerset, ∑ s ∈ H.cliqueFinset 3,
          if triEdges s ⊆ Ec then Finset.bernoulliWeight q E Ec else 0 := by
        refine sum_congr rfl fun Ec hEc ↦ ?_
        rw [hcard_eq Ec hEc, mul_sum]
        exact sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    _ = ∑ s ∈ H.cliqueFinset 3,
          ∑ Ec ∈ E.powerset.filter (triEdges s ⊆ ·), Finset.bernoulliWeight q E Ec := by
        rw [sum_comm]; exact sum_congr rfl fun s _ ↦ (sum_filter ..).symm
    _ = ∑ s ∈ H.cliqueFinset 3, q ^ 3 := sum_congr rfl fun s hs ↦ by
        rw [Finset.sum_bernoulliWeight_filter_subset q (htri_sub s hs), htri_card s hs]
    _ = q ^ 3 * (#(H.cliqueFinset 3) : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Sparse regularity and density preservation under random subsampling**: if `E ⊆ E(K_{3n})`
is `(ε₀ / 3, 2, p)`-upper-uniform, `H ≤ edgeSampleGraph E` is `(ε, p)`-sparse-regular of density
`≥ d` on `(V 0, V 1, V 2)` with `ε ≤ ε₀ / 2` and `ε₀ ≤ min (d / 2) (1 / 3)`, and `q * p * n ^ 2`
is sufficiently large relative to `ε₀ ^ (-4) * n`, then a `q`-random subgraph
`H ⊓ edgeSampleGraph Ec` fails to be `(ε₀, q * p)`-sparse-regular of density `≥ d / 2` with
probability less than `1 / 4`. -/
theorem prob_subsample_not_sparseRegular_le {n : ℕ} (hn : 1 ≤ n) {d ε ε₀ p q : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_d : ε₀ ≤ d / 2) (hε₀_third : ε₀ ≤ 1 / 3) (hε : ε ≤ ε₀ / 2)
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hqp : (256 / ε₀ ^ 4) * (Real.log 4 + 5) * (n : ℝ) ≤ q * p * (n : ℝ) ^ 2)
    {E : Finset (Sym2 (Fin (3 * n)))}
    (hUnif : (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p)
    {V : Fin 3 → Finset (Fin (3 * n))} (hVdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hVcard : ∀ i, #(V i) = n) (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj]
    (hHE : H ≤ edgeSampleGraph E)
    (hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) :
    ∑ Ec ∈ E.powerset, Set.indicator
        {Ec | ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
          (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (q * p) (V i) (V j) ∧
            d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) (V i) (V j)}
        (Finset.bernoulliWeight q E) Ec < 1 / 4 := by
  classical
  rw [sum_indicator_eq_sum_filter]
  have hH_sub_E : H.edgeFinset ⊆ E := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => exact (edgeSampleGraph_adj.mp (hHE (mem_edgeFinset.mp he))).1
  let idxPairs : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 2)}
  let bigPairs : Fin 3 × Fin 3 → Finset (Finset (Fin (3 * n)) × Finset (Fin (3 * n))) :=
    fun ij ↦ ((V ij.1).powerset ×ˢ (V ij.2).powerset).filter fun AB ↦
      ε₀ * (n : ℝ) ≤ (#AB.1 : ℝ) ∧ ε₀ * (n : ℝ) ≤ (#AB.2 : ℝ)
  let badUp : Finset (Fin (3 * n)) × Finset (Fin (3 * n)) → Finset (Finset (Sym2 (Fin (3 * n)))) :=
    fun AB ↦ E.powerset.filter fun Ec ↦
      (ε₀ / 32) * (q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ)) +
        (ε₀ / 32) * ((ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ))) ≤
        (ε₀ / 32) * (#((H.edgeFinset ∩ pairEdges AB.1 AB.2) ∩ Ec) : ℝ)
  let badLo : Finset (Fin (3 * n)) × Finset (Fin (3 * n)) → Finset (Finset (Sym2 (Fin (3 * n)))) :=
    fun AB ↦ E.powerset.filter fun Ec ↦
      -(ε₀ / 32) * (q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ)) +
        (ε₀ / 32) * ((ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ))) ≤
        -(ε₀ / 32) * (#((H.edgeFinset ∩ pairEdges AB.1 AB.2) ∩ Ec) : ℝ)
  have hinter_inf : ∀ Ec ∈ E.powerset, ∀ {A B : Finset (Fin (3 * n))}, Disjoint A B →
      #((H ⊓ edgeSampleGraph Ec).interedges A B) = #((H.edgeFinset ∩ pairEdges A B) ∩ Ec) := by
    intro Ec hEc A B hd
    rw [← card_edgeFinset_inter_pairEdges _ hd]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_inter, mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
        edgeSampleGraph_adj]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩,
        fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2, H.ne_of_adj h1⟩, h3⟩⟩
  have hcov : E.powerset.filter (fun Ec ↦
      ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
        (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (q * p) (V i) (V j) ∧
          d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) (V i) (V j)) ⊆
      idxPairs.biUnion fun ij ↦ (bigPairs ij).biUnion fun AB ↦ badUp AB ∪ badLo AB := by
    intro Ec hEc
    rcases mem_filter.mp hEc with ⟨hEcp, hnot⟩
    by_contra hnotmem
    have hgood_pair : ∀ ij ∈ idxPairs, ∀ AB ∈ bigPairs ij,
        |(H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) AB.1 AB.2 -
          H.sparseDensity p AB.1 AB.2| < ε₀ / 4 := fun ij hij AB hAB ↦ by
      have hne_ij : ij.1 ≠ ij.2 := by
        simp only [idxPairs, mem_insert, mem_singleton] at hij
        rcases hij with rfl | rfl | rfl <;> decide
      rcases mem_filter.mp hAB with ⟨hABp, hA, hB⟩
      rcases mem_product.mp hABp with ⟨hAV, hBV⟩
      have hd : Disjoint AB.1 AB.2 :=
        (hVdisj hne_ij).mono (mem_powerset.mp hAV) (mem_powerset.mp hBV)
      have hnotU : Ec ∉ badUp AB := fun h ↦
        hnotmem (mem_biUnion.mpr ⟨ij, hij, mem_biUnion.mpr ⟨AB, hAB, mem_union_left _ h⟩⟩)
      have hnotL : Ec ∉ badLo AB := fun h ↦
        hnotmem (mem_biUnion.mpr ⟨ij, hij, mem_biUnion.mpr ⟨AB, hAB, mem_union_right _ h⟩⟩)
      have hUp : (#((H.edgeFinset ∩ pairEdges AB.1 AB.2) ∩ Ec) : ℝ) <
          q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) +
            (ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)) := by
        by_contra! hge; exact hnotU (mem_filter.mpr ⟨hEcp, by nlinarith⟩)
      have hLo : q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) -
            (ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)) <
          (#((H.edgeFinset ∩ pairEdges AB.1 AB.2) ∩ Ec) : ℝ) := by
        by_contra! hle; exact hnotL (mem_filter.mpr ⟨hEcp, by nlinarith⟩)
      have hApos : (0 : ℝ) < (#AB.1 : ℝ) := lt_of_lt_of_le (by positivity) hA
      have hBpos : (0 : ℝ) < (#AB.2 : ℝ) := lt_of_lt_of_le (by positivity) hB
      have hden_pos : (0 : ℝ) < q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ) := by positivity
      have hsd1 : (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) AB.1 AB.2 =
          (#((H.edgeFinset ∩ pairEdges AB.1 AB.2) ∩ Ec) : ℝ) /
            (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)) := by
        rw [sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
          Rat.cast_natCast, Rat.cast_natCast, hinter_inf Ec hEcp hd, div_div]; ring
      have hsd2 : H.sparseDensity p AB.1 AB.2 =
          (q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ)) /
            (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)) := by
        rw [sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
          Rat.cast_natCast, Rat.cast_natCast, ← card_edgeFinset_inter_pairEdges H hd, div_div]
        field_simp [hq₀.ne', hp₀.ne', hApos.ne', hBpos.ne']
      rw [hsd1, hsd2, ← sub_div, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, abs_lt]
      constructor <;> linarith
    have hgood_symm : ∀ i j : Fin 3, i ≠ j → ∀ A ⊆ V i, ∀ B ⊆ V j,
        ε₀ * (n : ℝ) ≤ (#A : ℝ) → ε₀ * (n : ℝ) ≤ (#B : ℝ) →
        |(H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) A B - H.sparseDensity p A B| < ε₀ / 4 := by
      intro i j hij A hA B hB hcA hcB
      have hcheck : (i, j) ∈ idxPairs ∨ (j, i) ∈ idxPairs := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [idxPairs]
      rcases hcheck with h1 | h2
      · exact hgood_pair (i, j) h1 (A, B) (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powerset.mpr hA, mem_powerset.mpr hB⟩, hcA, hcB⟩)
      · rw [(H ⊓ edgeSampleGraph Ec).sparseDensity_comm (q * p) A B, H.sparseDensity_comm p A B]
        exact hgood_pair (j, i) h2 (B, A) (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powerset.mpr hB, mem_powerset.mpr hA⟩, hcB, hcA⟩)
    apply hnot; intro i j hij
    have hVge : ε₀ * (n : ℝ) ≤ (#(V i) : ℝ) ∧ ε₀ * (n : ℝ) ≤ (#(V j) : ℝ) := by
      rw [hVcard i, hVcard j]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have htop := hgood_symm i j hij (V i) Subset.rfl (V j) Subset.rfl hVge.1 hVge.2
    have htop_abs := abs_sub_lt_iff.mp htop
    refine ⟨isSparseRegular_iff.mpr fun A hA B hB hcA hcB ↦ ?_, by linarith [(hreg i j hij).2]⟩
    rw [hVcard i] at hcA; rw [hVcard j] at hcB
    have hsub_lt := hgood_symm i j hij A hA B hB hcA hcB
    have hreg_H := (isSparseRegular_iff.mp (hreg i j hij).1) A hA B hB
      (by rw [hVcard i]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      (by rw [hVcard j]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    set d₁ := (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) A B
    set d₂ := H.sparseDensity p A B
    set d₃ := H.sparseDensity p (V i) (V j)
    set d₄ := (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) (V i) (V j)
    have htri : |d₁ - d₄| ≤ |d₁ - d₂| + |d₂ - d₃| + |d₃ - d₄| := by
      have h1 : |d₁ - d₄| ≤ |d₁ - d₂| + |d₂ - d₄| := by
        rw [show d₁ - d₄ = (d₁ - d₂) + (d₂ - d₄) by ring]; exact abs_add_le _ _
      have h2 : |d₂ - d₄| ≤ |d₂ - d₃| + |d₃ - d₄| := by
        rw [show d₂ - d₄ = (d₂ - d₃) + (d₃ - d₄) by ring]; exact abs_add_le _ _
      linarith
    rw [abs_sub_comm d₃ d₄] at htri
    linarith
  have heach : ∀ ij ∈ idxPairs, ∀ AB ∈ bigPairs ij,
      ∑ Ec ∈ badUp AB ∪ badLo AB, Finset.bernoulliWeight q E Ec ≤
        2 * Real.exp (-(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2) := fun ij hij AB hAB ↦ by
    have hne_ij : ij.1 ≠ ij.2 := by
      simp only [idxPairs, mem_insert, mem_singleton] at hij
      rcases hij with rfl | rfl | rfl <;> decide
    rcases mem_filter.mp hAB with ⟨hABp, hA, hB⟩
    rcases mem_product.mp hABp with ⟨hAV, hBV⟩
    have hd : Disjoint AB.1 AB.2 :=
      (hVdisj hne_ij).mono (mem_powerset.mp hAV) (mem_powerset.mp hBV)
    have hTsub : H.edgeFinset ∩ pairEdges AB.1 AB.2 ⊆ E := inter_subset_left.trans hH_sub_E
    have hT_le :
        (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) ≤ 2 * p * (#AB.1 : ℝ) * (#AB.2 : ℝ) := by
      have hdens := (isUpperUniform_iff.mp hUnif) AB.1 AB.2 hd
        (by simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; linarith)
        (by simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; linarith)
      have hApos : (0 : ℝ) < (#AB.1 : ℝ) := lt_of_lt_of_le (by positivity) hA
      have hBpos : (0 : ℝ) < (#AB.2 : ℝ) := lt_of_lt_of_le (by positivity) hB
      rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, div_le_iff₀ (mul_pos hApos hBpos)] at hdens
      have hle_inter :
          #(H.edgeFinset ∩ pairEdges AB.1 AB.2) ≤ #((edgeSampleGraph E).interedges AB.1 AB.2) := by
        rw [card_edgeFinset_inter_pairEdges H hd]
        exact card_le_card fun ⟨u, v⟩ huv ↦
          let ⟨hu, hv, ha⟩ := H.mem_interedges_iff.mp huv
          (edgeSampleGraph E).mem_interedges_iff.mpr ⟨hu, hv, hHE ha⟩
      have hreal : (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) ≤
          (#((edgeSampleGraph E).interedges AB.1 AB.2) : ℝ) := by exact_mod_cast hle_inter
      linarith
    have hprod_ge : ε₀ ^ 2 * (n : ℝ) ^ 2 ≤ (#AB.1 : ℝ) * (#AB.2 : ℝ) := by
      nlinarith [mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)]
    have hexp_bd : 2 * q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) * (ε₀ / 32) ^ 2 -
        (ε₀ / 32) * ((ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ))) ≤
        -(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2 := by
      have h1 : 2 * q * (#(H.edgeFinset ∩ pairEdges AB.1 AB.2) : ℝ) * (ε₀ / 32) ^ 2 ≤
          2 * q * (2 * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)) * (ε₀ / 32) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by positivity)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hprod_ge (show 0 ≤ (ε₀ ^ 2 / 256) * q * p by positivity)
      linarith
    have hUp := (bernoulliWeight_chernoff_tail hTsub hq₀.le hq₁ (s := ε₀ / 32)
      (t := (ε₀ / 32) * ((ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)))) (by linarith)).trans
      (Real.exp_le_exp.mpr hexp_bd)
    have hLo : ∑ Ec ∈ badLo AB, Finset.bernoulliWeight q E Ec ≤
        Real.exp (-(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2) := by
      refine (bernoulliWeight_chernoff_tail hTsub hq₀.le hq₁ (s := -(ε₀ / 32))
        (t := (ε₀ / 32) * ((ε₀ / 4) * (q * p * (#AB.1 : ℝ) * (#AB.2 : ℝ)))) (by linarith)).trans
        (Real.exp_le_exp.mpr ?_)
      rw [neg_sq]; exact hexp_bd
    have hun := Finset.sum_union_inter (s₁ := badUp AB) (s₂ := badLo AB)
      (f := Finset.bernoulliWeight q E)
    have hint_nn : 0 ≤ ∑ Ec ∈ badUp AB ∩ badLo AB, Finset.bernoulliWeight q E Ec :=
      sum_nonneg fun _ _ ↦ Finset.bernoulliWeight_nonneg hq₀.le hq₁ E _
    linarith
  have hsum_bd : ∑ Ec ∈ E.powerset.filter (fun Ec ↦
        ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
          (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (q * p) (V i) (V j) ∧
            d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (q * p) (V i) (V j)),
        Finset.bernoulliWeight q E Ec ≤
      6 * (4 : ℝ) ^ n * Real.exp (-(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2) := by
    have h1 := (sum_le_sum_of_subset_of_nonneg hcov fun Ec _ _ ↦
      Finset.bernoulliWeight_nonneg hq₀.le hq₁ E Ec).trans
      (sum_biUnion_le_of_nonneg idxPairs _ fun Ec ↦ Finset.bernoulliWeight_nonneg hq₀.le hq₁ E Ec)
    have h2 : ∑ ij ∈ idxPairs, ∑ Ec ∈ (bigPairs ij).biUnion (fun AB ↦ badUp AB ∪ badLo AB),
          Finset.bernoulliWeight q E Ec ≤
        ∑ ij ∈ idxPairs, (4 : ℝ) ^ n * (2 * Real.exp (-(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2)) := by
      refine sum_le_sum fun ij hij ↦ ?_
      refine (sum_biUnion_le_of_nonneg (bigPairs ij) _ fun Ec ↦
        Finset.bernoulliWeight_nonneg hq₀.le hq₁ E Ec).trans ?_
      refine ((sum_le_sum fun AB hAB ↦ heach ij hij AB hAB).trans_eq
        (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hcard : #(bigPairs ij) ≤ 4 ^ n := by
        have h3 : #(bigPairs ij) ≤ 2 ^ n * 2 ^ n := (card_filter_le _ _).trans_eq
          (by simp only [card_product, card_powerset, hVcard])
        exact h3.trans_eq (by rw [← mul_pow]; norm_num)
      exact_mod_cast hcard
    have hidx_card : #idxPairs = 3 := by decide
    exact (h1.trans h2).trans_eq (by rw [sum_const, hidx_card, nsmul_eq_mul]; ring)
  have hexp5 : 6 * (4 : ℝ) ^ n * Real.exp (-(ε₀ ^ 4 / 256) * q * p * (n : ℝ) ^ 2) ≤
      6 * Real.exp (-5) := by
    have h4 : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h4, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hqp (show 0 ≤ ε₀ ^ 4 / 256 by positivity)
    have heq : (ε₀ ^ 4 / 256) * ((256 / ε₀ ^ 4) * (Real.log 4 + 5) * (n : ℝ)) =
        (Real.log 4 + 5) * (n : ℝ) := by field_simp [hε₀.ne']
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h6_lt : 6 * Real.exp (-5) < 1 / 4 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (32 : ℝ) ≤ Real.exp 5 := by
      have := pow_le_pow_left₀ (by norm_num) h2e 5
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    have hpos := Real.exp_pos (5 : ℝ)
    rw [Real.exp_neg]; nlinarith [mul_inv_cancel₀ hpos.ne']
  exact lt_of_le_of_lt (hsum_bd.trans hexp5) h6_lt

end SubsampleTools

/-! ### Section 4: Canonical `Ω(p^3 n^3)` Probabilistic KŁR Triangle Counting -/

section KlrAmplification

private lemma card_cliqueFinset_three_gt_of_isKlrGoodOutcome {ε d β p : ℝ} {n : ℕ}
    {G H : SimpleGraph (Fin (3 * n))} [DecidableRel H.Adj]
    (hHG : H ≤ G) (hklr : (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n p G)
    {V : Fin 3 → Finset (Fin (3 * n))}
    (hVdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hVcard : ∀ i, #(V i) = n)
    (hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) :
    β * p * (n : ℝ) ^ 2 < (#(H.cliqueFinset 3) : ℝ) := by classical
  by_contra! hle
  let T := (H.cliqueFinset 3).filter fun s ↦
    (V 0 ∩ s).Nonempty ∧ (V 1 ∩ s).Nonempty ∧ (V 2 ∩ s).Nonempty
  let E_del : Finset (Sym2 (Fin (3 * n))) := T.attach.image fun s ↦
    have hs := (mem_filter.mp s.2).2; s(hs.1.choose, hs.2.1.choose)
  let H' := H.deleteEdges (E_del : Set (Sym2 (Fin (3 * n))))
  have hdel_sub : H.edgeFinset \ H'.edgeFinset ⊆ E_del := fun _ he ↦ by
    rcases mem_sdiff.mp he with ⟨heH, heNot⟩; rw [mem_edgeFinset] at heH heNot; by_contra hnot
    exact heNot ((H.edgeSet_deleteEdges (E_del : Set (Sym2 (Fin (3 * n))))).symm ▸ ⟨heH, hnot⟩)
  have hdel_le : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr <| (card_le_card hdel_sub).trans <| (card_image_le.trans
      (by rw [card_attach])).trans (card_filter_le _ _)).trans hle
  obtain ⟨f, hfV, hfAdj⟩ :=
    (isKlrGoodOutcome_iff.mp hklr) V hVdisj hVcard H hHG hreg H' (deleteEdges_le _) hdel_le
  let s : Finset (Fin (3 * n)) := {f 0, f 1, f 2}
  have hne : ∀ {i j : Fin 3}, i ≠ j → f i ≠ f j := fun hij hEq ↦
    Finset.disjoint_left.mp (hVdisj hij) (hfV _) (hEq ▸ hfV _)
  have hsT : s ∈ T := mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨fun _ hu _ hv huv ↦ by
    simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact (deleteEdges_le _ : H' ≤ H) (hfAdj _ _ (by decide)),
    by rw [card_insert_of_notMem (by simp [hne (by decide : (0 : Fin 3) ≠ 1),
        hne (by decide : (0 : Fin 3) ≠ 2)]), card_pair (hne (by decide : (1 : Fin 3) ≠ 2))]⟩,
    ⟨f 0, mem_inter.mpr ⟨hfV 0, by simp [s]⟩⟩, ⟨f 1, mem_inter.mpr ⟨hfV 1, by simp [s]⟩⟩,
    ⟨f 2, mem_inter.mpr ⟨hfV 2, by simp [s]⟩⟩⟩
  have hpick : ∀ {i : Fin 3} {w}, w ∈ V i → w ∈ s → w = f i := fun {i _} hw hws ↦ by
    simp only [s, mem_insert, mem_singleton] at hws
    fin_cases i <;> rcases hws with rfl | rfl | rfl <;>
      first | rfl | exact absurd (hfV _) (Finset.disjoint_left.mp (hVdisj (by decide)) hw)
  have hs_spec := (mem_filter.mp hsT).2
  exact (deleteEdges_adj.mp (hfAdj 0 1 (by decide))).2 (mem_image.mpr ⟨⟨s, hsT⟩, mem_attach _ _,
    by simp [hpick (mem_inter.mp hs_spec.1.choose_spec).1 (mem_inter.mp hs_spec.1.choose_spec).2,
      hpick (mem_inter.mp hs_spec.2.1.choose_spec).1 (mem_inter.mp hs_spec.2.1.choose_spec).2]⟩)

private lemma isKlrGoodOutcome_of_scale {ε₀ ε₁ d β₀ r q : ℝ} {n : ℕ}
    {G : SimpleGraph (Fin (3 * n))} (hε : ε₀ ≤ ε₁) (hd₀ : 0 < d) (hβ₀ : 0 < β₀)
    (hr : 0 < r) (hrq : r ≤ q) (hq2r : q ≤ 2 * r)
    (h : (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₁ (d / 4) β₀ n q G) :
    (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₀ (d / 2) β₀ n r G := by
  have hq : 0 < q := lt_of_lt_of_le hr hrq
  have hscale : ∀ (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj]
      (A B : Finset (Fin (3 * n))), H.sparseDensity q A B = (r / q) * H.sparseDensity r A B := by
    intro H _ A B; rw [sparseDensity_def, sparseDensity_def]; field_simp [hr.ne', hq.ne']
  have hrq1 : r / q ≤ 1 := (div_le_one hq).mpr hrq
  have hrq_half : (1 / 2 : ℝ) ≤ r / q := (le_div_iff₀ hq).mpr (by linarith)
  rw [isKlrGoodOutcome_iff] at h ⊢
  intro V hVdisj hVcard H _ hHG hreg H' _ hH' hdel
  refine h V hVdisj hVcard H hHG (fun i j hij ↦ ⟨?_, ?_⟩) H' hH'
    (hdel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrq hβ₀.le)
      (sq_nonneg (n : ℝ))))
  · rw [isSparseRegular_iff]; intro X' hX' Y' hY' hcX hcY
    rw [hscale H X' Y', hscale H (V i) (V j), ← mul_sub, abs_mul, abs_of_pos (div_pos hr hq)]
    have habs := (isSparseRegular_iff.mp (hreg i j hij).1) X' hX' Y' hY'
      (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hcX)
      (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hcY)
    nlinarith [abs_nonneg (H.sparseDensity r X' Y' - H.sparseDensity r (V i) (V j))]
  · rw [hscale H (V i) (V j)]
    have hd := (hreg i j hij).2
    nlinarith [div_pos hr hq]

private lemma bernoulliWeight_le_four_mul_sum_badColor {α : Type*} [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) (hs : 4 * (s - 1) ≤ k) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {U E : Finset α} (hEU : E ⊆ U) {P : Finset α → Prop} [DecidablePred P]
    (hge : (1 / 2 : ℝ) ≤ ∑ Ec ∈ E.powerset.filter P, Finset.bernoulliWeight (1 / (k : ℝ)) E Ec) :
    Finset.bernoulliWeight p U E ≤
      4 * ∑ g : ↥U → Option (Fin k) with
          multiColorSupp g = E ∧ s ≤ #(univ.filter fun c : Fin k ↦ P (multiColorClass g c)),
        multiColorWeight (p / (k : ℝ)) univ U g := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw_nn : ∀ g : ↥U → Option (Fin k), 0 ≤ multiColorWeight (p / (k : ℝ)) univ U g :=
    multiColorWeight_nonneg (div_nonneg hp₀ hk_pos.le) (by
      rw [card_univ, Fintype.card_fin, mul_div_cancel₀ p hk_pos.ne']; exact hp₁)
  have hper_c : ∀ c : Fin k, (1 / 2 : ℝ) * Finset.bernoulliWeight p U E ≤
      ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E ∧ P (multiColorClass g c),
        multiColorWeight (p / (k : ℝ)) univ U g := fun c ↦ by
    have hfib : ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E ∧ P (multiColorClass g c),
          multiColorWeight (p / (k : ℝ)) univ U g =
        ∑ Ec ∈ E.powerset.filter P,
          Finset.bernoulliWeight p U E * Finset.bernoulliWeight (1 / (k : ℝ)) E Ec := by
      have hmaps : ∀ g ∈ univ.filter (fun g : ↥U → Option (Fin k) ↦
          multiColorSupp g = E ∧ P (multiColorClass g c)),
          multiColorClass g c ∈ E.powerset.filter P := fun g hg ↦ by
        rcases mem_filter.mp hg with ⟨_, hS, hB⟩
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, hB⟩
        rw [← hS]; obtain ⟨ha, hEq⟩ := mem_multiColorClass_iff.mp hx
        exact mem_multiColorSupp_iff.mpr ⟨ha, by simp [hEq]⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun Ec hEc ↦ ?_
      have hEcE : Ec ⊆ E := mem_powerset.mp (mem_filter.mp hEc).1
      have hB : P Ec := (mem_filter.mp hEc).2
      rw [← sum_multiColorWeight_colorClass_given_supp hk p U E Ec hEU hEcE c]
      refine sum_congr (by ext g; simp only [mem_filter, mem_univ, true_and]; exact
        ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hB⟩, h2⟩⟩) fun _ _ ↦ rfl
    rw [hfib, ← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_left hge (Finset.bernoulliWeight_nonneg hp₀ hp₁ U E)
  have hsum_c : (k : ℝ) * ((1 / 2 : ℝ) * Finset.bernoulliWeight p U E) ≤
      ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E,
        multiColorWeight (p / (k : ℝ)) univ U g *
          (#(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) : ℝ) := by
    have hswap : ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E,
          multiColorWeight (p / (k : ℝ)) univ U g *
            (#(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) : ℝ) =
        ∑ c : Fin k, ∑ g : ↥U → Option (Fin k) with
            multiColorSupp g = E ∧ P (multiColorClass g c),
          multiColorWeight (p / (k : ℝ)) univ U g := by
      trans ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E,
          ∑ c : Fin k, if P (multiColorClass g c) then multiColorWeight (p / (k : ℝ)) univ U g
            else 0
      · refine sum_congr rfl fun g _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      · rw [sum_comm]; refine sum_congr rfl fun c _ ↦ ?_
        rw [← sum_filter]; refine sum_congr (by ext g; simp) fun _ _ ↦ rfl
    rw [hswap]
    exact (sum_le_sum fun c _ ↦ hper_c c).trans' (by rw [sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul])
  let Q : (↥U → Option (Fin k)) → Prop := fun g ↦
    s ≤ #(univ.filter fun c : Fin k ↦ P (multiColorClass g c))
  have hsplit_g : ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E,
        multiColorWeight (p / (k : ℝ)) univ U g *
          (#(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) : ℝ) ≤
      (k : ℝ) * (∑ g : ↥U → Option (Fin k) with multiColorSupp g = E ∧ Q g,
          multiColorWeight (p / (k : ℝ)) univ U g) +
        ((k : ℝ) / 4) * Finset.bernoulliWeight p U E := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun g ↦ multiColorSupp g = E) Q]
    refine add_le_add ?_ ?_
    · rw [show (univ.filter fun g : ↥U → Option (Fin k) ↦ multiColorSupp g = E).filter Q =
          univ.filter fun g ↦ multiColorSupp g = E ∧ Q g by ext g; simp [Q], mul_sum]
      refine sum_le_sum fun g _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin k)) (hw_nn g)
    · rw [← sum_multiColorWeight_colorSupp hk p U E hEU, mul_sum]
      refine (sum_le_sum fun g hg ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun g _ _ ↦ mul_nonneg (by positivity) (hw_nn g))
      have hlt : #(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) < s :=
        Nat.lt_of_not_ge (mem_filter.mp hg).2
      have hle4 : (#(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) : ℝ) ≤ (k : ℝ) / 4 := by
        have : 4 * #(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) ≤ k := by omega
        have : (4 : ℝ) * (#(univ.filter fun c : Fin k ↦ P (multiColorClass g c)) : ℝ) ≤ (k : ℝ) :=
          by exact_mod_cast this
        linarith
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle4 (hw_nn g)
  have h4 : (k : ℝ) * Finset.bernoulliWeight p U E ≤
      (k : ℝ) * (4 * ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E ∧ Q g,
        multiColorWeight (p / (k : ℝ)) univ U g) := by linarith
  exact le_of_mul_le_mul_left h4 hk_pos

private lemma sum_bernoulliWeight_le_four_pow_two_mul {α : Type*} [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) (h4s : 4 * (s - 1) ≤ k) {p B : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hB : 0 ≤ B)
    (hsr : (s : ℝ) * (p / (k : ℝ)) ≤ 1 / 2) (U : Finset α) (badE : Finset (Finset α))
    (hbad_sub : badE ⊆ U.powerset) {P : Finset α → Prop} [DecidablePred P]
    (hP : ∀ A B, A ⊆ B → P A → P B)
    (hE_cond : ∀ E ∈ badE, (1 / 2 : ℝ) ≤
      ∑ Ec ∈ E.powerset.filter P, Finset.bernoulliWeight (1 / (k : ℝ)) E Ec)
    (hP_bound : ∀ q : ℝ, p / (k : ℝ) ≤ q → q ≤ 2 * (p / (k : ℝ)) →
      ∑ E ∈ U.powerset.filter P, Finset.bernoulliWeight q U E ≤ B) :
    ∑ E ∈ badE, Finset.bernoulliWeight p U E ≤ 4 * (2 : ℝ) ^ k * B ^ s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : 0 < p / (k : ℝ) := div_pos hp₀ hk_pos
  have hw_nn : ∀ g : ↥U → Option (Fin k), 0 ≤ multiColorWeight (p / (k : ℝ)) univ U g :=
    multiColorWeight_nonneg hr_pos.le (by
      rw [card_univ, Fintype.card_fin, mul_div_cancel₀ p hk_pos.ne']; exact hp₁)
  have hsum1 : ∑ E ∈ badE, Finset.bernoulliWeight p U E ≤
      4 * ∑ g : ↥U → Option (Fin k) with
          s ≤ #(univ.filter fun c : Fin k ↦ P (multiColorClass g c)),
        multiColorWeight (p / (k : ℝ)) univ U g := by
    refine (sum_le_sum fun E hE ↦ bernoulliWeight_le_four_mul_sum_badColor hk h4s hp₀.le hp₁
      (mem_powerset.mp (hbad_sub hE)) (hE_cond E hE)).trans ?_
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hmaps : ∀ g ∈ univ.filter (fun g : ↥U → Option (Fin k) ↦
        s ≤ #(univ.filter fun c : Fin k ↦ P (multiColorClass g c))),
        multiColorSupp g ∈ U.powerset := fun g _ ↦
      mem_powerset.mpr fun x hx ↦ (mem_multiColorSupp_iff.mp hx).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (sum_le_sum_of_subset_of_nonneg hbad_sub fun E _ _ ↦
      sum_nonneg fun g _ ↦ hw_nn g).trans' (sum_le_sum fun E _ ↦ le_of_eq ?_)
    refine sum_congr (by ext g; simp [and_comm]) fun _ _ ↦ rfl
  have hcov_S : univ.filter (fun g : ↥U → Option (Fin k) ↦
        s ≤ #(univ.filter fun c : Fin k ↦ P (multiColorClass g c))) ⊆
      ((univ : Finset (Fin k)).powersetCard s).biUnion fun S ↦
        univ.filter fun g : ↥U → Option (Fin k) ↦ ∀ c ∈ S, P (multiColorClass g c) := by
    intro g hg
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (mem_filter.mp hg).2
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hScard⟩,
      mem_filter.mpr ⟨mem_univ _, fun c hc ↦ (mem_filter.mp (hSsub hc)).2⟩⟩
  have hS_bound : ∀ S ∈ (univ : Finset (Fin k)).powersetCard s,
      ∑ g : ↥U → Option (Fin k) with ∀ c ∈ S, P (multiColorClass g c),
        multiColorWeight (p / (k : ℝ)) univ U g ≤ B ^ s := fun S hS ↦ by
    have hScard : #S = s := (mem_powersetCard.mp hS).2
    rw [← hScard]
    exact sum_multiColorWeight_forall_le S U hr_pos (by rwa [hScard]) hB hP hP_bound
  have hcard_S : (#((univ : Finset (Fin k)).powersetCard s) : ℝ) ≤ (2 : ℝ) ^ k := by
    have : #((univ : Finset (Fin k)).powersetCard s) ≤ #(univ : Finset (Fin k)).powerset :=
      card_le_card fun S _ ↦ mem_powerset.mpr (subset_univ S)
    rw [card_powerset, card_univ, Fintype.card_fin] at this; exact_mod_cast this
  calc ∑ E ∈ badE, Finset.bernoulliWeight p U E
      ≤ 4 * ∑ S ∈ (univ : Finset (Fin k)).powersetCard s,
          ∑ g : ↥U → Option (Fin k) with ∀ c ∈ S, P (multiColorClass g c),
            multiColorWeight (p / (k : ℝ)) univ U g :=
        hsum1.trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hcov_S
          fun g _ _ ↦ hw_nn g).trans (sum_biUnion_le_of_nonneg _ _ hw_nn)) (by norm_num))
    _ ≤ 4 * ((2 : ℝ) ^ k * B ^ s) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum hS_bound).trans (by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_S (pow_nonneg hB s))) (by norm_num)
    _ = 4 * (2 : ℝ) ^ k * B ^ s := by ring

private lemma klr_fail_prob_le {ε d β q : ℝ} {n : ℕ} {b : ℝ}
    [DecidablePred (fun E : Finset (Sym2 (Fin (3 * n))) ↦
      (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n q (edgeSampleGraph E))]
    (h : 1 - b ≤ (⊤ : SimpleGraph (Fin 3)).klrGoodProb ε d β n q) :
    ∑ E ∈ (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset.powerset.filter (fun E ↦
        ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n q (edgeSampleGraph E)),
      Finset.bernoulliWeight q (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset E ≤ b := by
  let U := (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset
  let P : Finset (Sym2 (Fin (3 * n))) → Prop := fun E ↦
    (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n q (edgeSampleGraph E)
  have htot := Finset.sum_bernoulliWeight_powerset q U
  rw [← sum_filter_add_sum_filter_not U.powerset P] at htot
  rw [klrGoodProb_def] at h
  have hgood := sum_indicator_eq_sum_filter U.powerset P (Finset.bernoulliWeight q U)
  change 1 - b ≤ ∑ E ∈ U.powerset, Set.indicator {E | P E} (Finset.bernoulliWeight q U) E at h
  rw [hgood] at h; linarith

private lemma sparse_klr_E_cond_ge {n k : ℕ} {d ε ε₀ p C₁ β₀ δ : ℝ} (hn : 1 ≤ n)
    (hε₀ : 0 < ε₀) (hε₀_d : ε₀ ≤ d / 2) (hε₀_third : ε₀ ≤ 1 / 3) (hε : ε ≤ ε₀ / 2)
    (hp₀ : 0 < p) (hk2 : 2 ≤ k) (hC₁ : 0 < C₁) (hβ₀ : 0 < β₀) (hδ : 0 < δ)
    (hδ_le : δ ≤ β₀ / (32 * C₁ ^ 2))
    (hrn2 : (256 / ε₀ ^ 4) * (Real.log 4 + 5) * (n : ℝ) ≤ (1 / (k : ℝ)) * p * (n : ℝ) ^ 2)
    (hr_le : p / (k : ℝ) ≤ 2 * (C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ))))
    {E : Finset (Sym2 (Fin (3 * n)))}
    (hUnif : (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p)
    {V : Fin 3 → Finset (Fin (3 * n))} (hVdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hVcard : ∀ i, #(V i) = n) (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj]
    (hHE : H ≤ edgeSampleGraph E)
    (hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j))
    (htri_le : (#(H.cliqueFinset 3) : ℝ) ≤ δ * p ^ 3 * (n : ℝ) ^ 3)
    [DecidablePred (fun Ec : Finset (Sym2 (Fin (3 * n))) ↦
      ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₀ (d / 2) β₀ n (p / (k : ℝ))
        (edgeSampleGraph Ec))] :
    (1 / 2 : ℝ) ≤ ∑ Ec ∈ E.powerset.filter (fun Ec ↦
        ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₀ (d / 2) β₀ n (p / (k : ℝ))
          (edgeSampleGraph Ec)),
      Finset.bernoulliWeight (1 / (k : ℝ)) E Ec := by
  let _ : DecidablePred (fun Ec : Finset (Sym2 (Fin (3 * n))) ↦
    ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (1 / (k : ℝ) * p) (V i) (V j) ∧
        d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (1 / (k : ℝ) * p) (V i) (V j)) :=
    Classical.decPred _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
  have hq_le1 : 1 / (k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) hk_pos.le
  let r : ℝ := p / (k : ℝ)
  have hr_pos : 0 < r := div_pos hp₀ hk_pos
  have hsub_reg : ∑ Ec ∈ E.powerset.filter (fun Ec ↦
        ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
          (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (1 / (k : ℝ) * p) (V i) (V j) ∧
            d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (1 / (k : ℝ) * p) (V i) (V j)),
      Finset.bernoulliWeight (1 / (k : ℝ)) E Ec < 1 / 4 := by
    rw [← sum_indicator_eq_sum_filter]
    exact prob_subsample_not_sparseRegular_le hn hε₀ hε₀_d hε₀_third hε
      hp₀ hq_pos hq_le1 hrn2 hUnif hVdisj hVcard H hHE hreg
  have hmarkov_tri : ∑ Ec ∈ E.powerset.filter (fun Ec ↦
        β₀ * r * (n : ℝ) ^ 2 < (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ)),
        Finset.bernoulliWeight (1 / (k : ℝ)) E Ec ≤ 1 / 8 := by
    have hexp := sum_bernoulliWeight_card_cliqueFinset_three H hHE (1 / (k : ℝ))
    have hlb : β₀ * r * (n : ℝ) ^ 2 *
        ∑ Ec ∈ E.powerset.filter (fun Ec ↦
          β₀ * r * (n : ℝ) ^ 2 < (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ)),
          Finset.bernoulliWeight (1 / (k : ℝ)) E Ec ≤
        (1 / (k : ℝ)) ^ 3 * (#(H.cliqueFinset 3) : ℝ) := by
      rw [← hexp, mul_sum]
      refine (sum_le_sum fun Ec hEc ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun Ec _ _ ↦ mul_nonneg
          (Finset.bernoulliWeight_nonneg hq_pos.le hq_le1 E Ec) (Nat.cast_nonneg _))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hEc).2.le
        (Finset.bernoulliWeight_nonneg hq_pos.le hq_le1 E Ec)
    have hr2n : r ^ 2 * (n : ℝ) ≤ 4 * C₁ ^ 2 := by
      have hsq : r ^ 2 ≤ (2 * (C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ hr_pos.le hr_le 2
      have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (n : ℝ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
          inv_mul_cancel₀ hnpos.ne']
      calc r ^ 2 * (n : ℝ) ≤ (2 * (C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hnpos.le
        _ = 4 * C₁ ^ 2 * (((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (n : ℝ)) := by ring
        _ = 4 * C₁ ^ 2 := by rw [hpow, mul_one]
    have hrhs : (1 / (k : ℝ)) ^ 3 * (#(H.cliqueFinset 3) : ℝ) ≤
        (1 / 8 : ℝ) * (β₀ * r * (n : ℝ) ^ 2) := by
      have h1 : (1 / (k : ℝ)) ^ 3 * (#(H.cliqueFinset 3) : ℝ) ≤ δ * r ^ 3 * (n : ℝ) ^ 3 := by
        calc (1 / (k : ℝ)) ^ 3 * (#(H.cliqueFinset 3) : ℝ)
            ≤ (1 / (k : ℝ)) ^ 3 * (δ * p ^ 3 * (n : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left htri_le (by positivity)
          _ = δ * r ^ 3 * (n : ℝ) ^ 3 := by dsimp [r]; ring
      have h2 : δ * (4 * C₁ ^ 2) ≤ β₀ / 8 := by
        have := (le_div_iff₀ (show 0 < 32 * C₁ ^ 2 by positivity)).mp hδ_le; linarith
      calc (1 / (k : ℝ)) ^ 3 * (#(H.cliqueFinset 3) : ℝ)
          ≤ δ * r ^ 3 * (n : ℝ) ^ 3 := h1
        _ = (δ * (r ^ 2 * (n : ℝ))) * (r * (n : ℝ) ^ 2) := by ring
        _ ≤ (δ * (4 * C₁ ^ 2)) * (r * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2n hδ.le) (by positivity)
        _ ≤ (β₀ / 8) * (r * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 8 : ℝ) * (β₀ * r * (n : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left (hlb.trans (by linarith))
      (show 0 < β₀ * r * (n : ℝ) ^ 2 by positivity)
  let badColor : Finset (Sym2 (Fin (3 * n))) → Prop := fun Ec ↦
    ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₀ (d / 2) β₀ n r (edgeSampleGraph Ec)
  have hsub_not : E.powerset.filter (fun Ec ↦ ¬ badColor Ec) ⊆
      E.powerset.filter (fun Ec ↦ ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
        (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (1 / (k : ℝ) * p) (V i) (V j) ∧
          d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (1 / (k : ℝ) * p) (V i) (V j)) ∪
      E.powerset.filter (fun Ec ↦
        β₀ * r * (n : ℝ) ^ 2 < (#((H ⊓ edgeSampleGraph Ec).cliqueFinset 3) : ℝ)) := by
    intro Ec hEc; rcases mem_filter.mp hEc with ⟨hEcp, hgoodc⟩
    simp only [badColor, not_not] at hgoodc
    rw [mem_union, mem_filter, mem_filter]
    by_cases hregc : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
        (H ⊓ edgeSampleGraph Ec).IsSparseRegular ε₀ (1 / (k : ℝ) * p) (V i) (V j) ∧
          d / 2 ≤ (H ⊓ edgeSampleGraph Ec).sparseDensity (1 / (k : ℝ) * p) (V i) (V j)
    · right; refine ⟨hEcp, card_cliqueFinset_three_gt_of_isKlrGoodOutcome inf_le_right hgoodc
        hVdisj hVcard ?_⟩
      simpa only [show (1 / (k : ℝ)) * p = r by dsimp [r]; ring] using hregc
    · left; exact ⟨hEcp, hregc⟩
  have hnot_le : ∑ Ec ∈ E.powerset.filter (fun Ec ↦ ¬ badColor Ec),
      Finset.bernoulliWeight (1 / (k : ℝ)) E Ec ≤ 1 / 2 := by
    have h1 := (sum_le_sum_of_subset_of_nonneg hsub_not fun Ec _ _ ↦
      Finset.bernoulliWeight_nonneg hq_pos.le hq_le1 E Ec).trans
      (sum_union_le_of_nonneg fun Ec ↦ Finset.bernoulliWeight_nonneg hq_pos.le hq_le1 E Ec)
    linarith
  have htot := Finset.sum_bernoulliWeight_powerset (1 / (k : ℝ)) E
  rw [← sum_filter_add_sum_filter_not E.powerset badColor] at htot; linarith

/-- **Canonical `Ω(p^3 n^3)` probabilistic KŁR triangle counting**: for every `0 < d ≤ 1`, there
exist `δ, ε, C, c₁ > 0` such that for all `1 ≤ n` and `C * n ^ (-(1 / 2)) ≤ p ≤ 1`, with
probability at least `1 - exp (-c₁ * p * n ^ 2)` in `G(3 * n, p)`, every `(ε, p)`-regular
`d`-dense tripartite subgraph `H ≤ G(3 * n, p)` contains strictly more than `δ * p ^ 3 * n ^ 3`
triangles. -/
theorem probabilistic_sparse_klr_triangle_count {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ δ > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 → C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          ∑ E ∈ (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset.powerset,
            Set.indicator
              {E | ∀ (V : Fin 3 → Finset (Fin (3 * n)))
                (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj],
                Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
                H ≤ edgeSampleGraph E →
                (∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
                  H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
                δ * p ^ 3 * (n : ℝ) ^ 3 < (#(H.cliqueFinset 3) : ℝ)}
              (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset) E := by
  obtain ⟨β₀, hβ₀, ε₁, hε₁, C₀, hC₀, c₁₀, hc₁₀, hklr⟩ :=
    probabilistic_klr_triangle (d := d / 4) (by linarith) (by linarith)
  obtain ⟨ε₀, hε₀_pos, hε₀_le₁, hε₀_d, hε₀_third⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ε₀ ≤ d / 2 ∧ ε₀ ≤ 1 / 3 :=
    ⟨min ε₁ (min (d / 2) (1 / 3)), lt_min hε₁ (lt_min (by linarith) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε_pos, hε_le₀, hε_d, hε_8⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ / 2 ∧ ε ≤ d / 8 ∧ ε ≤ 1 / 8 :=
    ⟨min (ε₀ / 2) (min (d / 8) (1 / 8)),
      lt_min (by positivity) (lt_min (by positivity) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C₁, hC₁_pos, hC₀_le, hC_unif, hC_sub, hC_klog⟩ :
      ∃ C₁ : ℝ, 0 < C₁ ∧ C₀ ≤ C₁ ∧ 96 * Real.log 2 / ε₀ ^ 2 ≤ C₁ ∧
        (256 / ε₀ ^ 4) * (Real.log 4 + 5) ≤ C₁ ∧ 16 * Real.log 2 / c₁₀ ≤ C₁ :=
    ⟨max (max (max C₀ 1) (96 * Real.log 2 / ε₀ ^ 2))
        (max ((256 / ε₀ ^ 4) * (Real.log 4 + 5)) (16 * Real.log 2 / c₁₀)),
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        ((le_max_right C₀ 1).trans ((le_max_left _ _).trans (le_max_left _ _))),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨c_raw, hc_raw, hc_raw_u, hc_raw_k⟩ :
      ∃ c_raw : ℝ, 0 < c_raw ∧ c_raw ≤ ε₀ ^ 2 / 16 ∧ c_raw ≤ c₁₀ / 8 :=
    ⟨min (ε₀ ^ 2 / 16) (c₁₀ / 8), lt_min (by positivity) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c₁, hc₁, hc₁_eq⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ = c_raw / 2 :=
    ⟨c_raw / 2, by positivity, rfl⟩
  obtain ⟨C, hC_pos, hC_2C₁, hC_log4, hC_log2⟩ :
      ∃ C : ℝ, 0 < C ∧ 2 * C₁ ≤ C ∧ 16 * Real.log 4 / c₁₀ ≤ C ∧ 2 * Real.log 2 / c_raw ≤ C :=
    ⟨max (2 * C₁) (max (16 * Real.log 4 / c₁₀) (2 * Real.log 2 / c_raw)),
      lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨δ, hδ_pos, hδ_dense, hδ_sparse⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 / 2 : ℝ) * (7 * d / 8) ^ 3 ∧ δ ≤ β₀ / (32 * C₁ ^ 2) :=
    ⟨min ((1 / 2 : ℝ) * (7 * d / 8) ^ 3) (β₀ / (32 * C₁ ^ 2)),
      lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ_pos, ε, hε_pos, C, hC_pos, c₁, hc₁, fun n hn p hp₀ hp₁ hpC ↦ ?_⟩
  let ground := (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset
  let good : Finset (Sym2 (Fin (3 * n))) → Prop := fun E ↦
    ∀ (V : Fin 3 → Finset (Fin (3 * n))) (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj],
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) → H ≤ edgeSampleGraph E →
      (∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
        H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
      δ * p ^ 3 * (n : ℝ) ^ 3 < (#(H.cliqueFinset 3) : ℝ)
  let _ : DecidablePred good := Classical.decPred _
  let _ : DecidablePred (fun E : Finset (Sym2 (Fin (3 * n))) ↦
    (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p) := Classical.decPred _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcompl : ∑ E ∈ ground.powerset, Set.indicator {E | good E}
      (Finset.bernoulliWeight p ground) E =
      1 - ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ good E), Finset.bernoulliWeight p ground E := by
    have h1 := Finset.sum_bernoulliWeight_powerset p ground
    rw [← sum_filter_add_sum_filter_not ground.powerset good] at h1
    rw [sum_indicator_eq_sum_filter]; linarith
  rw [hcompl]
  suffices hbad_le : ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ good E),
      Finset.bernoulliWeight p ground E ≤ Real.exp (-c₁ * p * (n : ℝ) ^ 2) by linarith
  by_cases hdense : 4 * ε / d ≤ p
  · have hall : ground.powerset.filter (fun E ↦ ¬ good E) = ∅ := by
      refine filter_eq_empty_iff.mpr fun E _ hnot ↦ hnot fun V H _ hVdisj hVcard _ hreg ↦ ?_
      have hge := card_cliqueFinset_three_ge_of_dense_isSparseRegular hn hd₀ hε_pos hε_d hε_8
        hp₀ hdense hVdisj hVcard H hreg
      have hlt : δ * p ^ 3 * (n : ℝ) ^ 3 < (3 / 4 : ℝ) * (7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 3 := by
        have hpos : 0 < (7 * d / 8) ^ 3 * p ^ 3 * (n : ℝ) ^ 3 := by positivity
        linarith only [hpos,
          mul_le_mul_of_nonneg_right hδ_dense (show 0 ≤ p ^ 3 * (n : ℝ) ^ 3 by positivity)]
      exact lt_of_lt_of_le hlt hge
    rw [hall, sum_empty]; exact (Real.exp_pos _).le
  push Not at hdense
  have hp_half : p < 1 / 2 :=
    lt_of_lt_of_le hdense ((div_le_iff₀ hd₀).mpr (by linarith only [hε_d]))
  obtain ⟨p₀, hp₀_eq⟩ : ∃ p₀ : ℝ, p₀ = C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hp₀_pos : 0 < p₀ := hp₀_eq ▸ mul_pos hC₁_pos (Real.rpow_pos_of_pos hnpos _)
  have h2p₀_le : 2 * p₀ ≤ p := by
    rw [show 2 * p₀ = 2 * C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) by rw [hp₀_eq]; ring]
    exact (mul_le_mul_of_nonneg_right hC_2C₁ (Real.rpow_nonneg hnpos.le _)).trans hpC
  obtain ⟨k, hk2, hk_le, hlt_k1⟩ : ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ p / p₀ ∧ p / p₀ < (k : ℝ) + 1 :=
    ⟨⌊p / p₀⌋₊, Nat.le_floor ((le_div_iff₀ hp₀_pos).mpr (by push_cast; linarith only [h2p₀_le])),
      Nat.floor_le (by positivity), Nat.lt_floor_add_one (p / p₀)⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < p / (k : ℝ) := div_pos hp₀ hk_pos
  have hp₀_le_r : p₀ ≤ p / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by
    have h1 := (le_div_iff₀ hp₀_pos).mp hk_le; linarith only [h1])
  have hr_le_2p₀ : p / (k : ℝ) ≤ 2 * p₀ := (div_le_iff₀ hk_pos).mpr (by
    have h1 := (div_lt_iff₀ hp₀_pos).mp hlt_k1
    have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith only [h1, h2, hp₀_pos])
  have hr_le_half : p / (k : ℝ) ≤ 1 / 4 := (div_le_iff₀ hk_pos).mpr (by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith only [h2, hp_half])
  obtain ⟨s, hs_le_k, hk_le_4s, h4sm1_le_k⟩ :
      ∃ s : ℕ, s ≤ k ∧ k ≤ 4 * s ∧ 4 * (s - 1) ≤ k :=
    ⟨(k + 3) / 4, by omega, by omega, by omega⟩
  have hsr_le : (s : ℝ) * (p / (k : ℝ)) ≤ 1 / 2 := by
    have hsk : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs_le_k
    have hkr : (k : ℝ) * (p / (k : ℝ)) = p := mul_div_cancel₀ p hk_pos.ne'
    linarith only [mul_le_mul_of_nonneg_right hsk hr_pos.le, hkr, hp_half]
  let badColor : Finset (Sym2 (Fin (3 * n))) → Prop := fun Ec ↦
    ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₀ (d / 2) β₀ n (p / (k : ℝ)) (edgeSampleGraph Ec)
  let _ : DecidablePred badColor := Classical.decPred _
  have hbadColor_mono : ∀ A B, A ⊆ B → badColor A → badColor B := fun A B hAB hA hB ↦ hA <| by
    rw [isKlrGoodOutcome_iff] at hB ⊢
    intro V hVd hVc H _ hHA hreg H' _ hH' hdel
    exact hB V hVd hVc H (hHA.trans fun _ _ h ↦ edgeSampleGraph_adj.mpr
      ⟨hAB (edgeSampleGraph_adj.mp h).1, (edgeSampleGraph_adj.mp h).2⟩) hreg H' hH' hdel
  have hnr_ge : (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos,
      show -(1 / 2 : ℝ) + (2 : ℕ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hnpos.ne']
    exact le_mul_of_one_le_left hnpos.le (Real.one_le_rpow hn1 (by norm_num))
  have hrn2_sub :
      (256 / ε₀ ^ 4) * (Real.log 4 + 5) * (n : ℝ) ≤ (1 / (k : ℝ)) * p * (n : ℝ) ^ 2 := by
    have h1 : (1 / (k : ℝ)) * p * (n : ℝ) ^ 2 = (p / (k : ℝ)) * (n : ℝ) ^ 2 := by ring
    rw [h1]
    calc (256 / ε₀ ^ 4) * (Real.log 4 + 5) * (n : ℝ)
        ≤ C₁ * (n : ℝ) := mul_le_mul_of_nonneg_right hC_sub hnpos.le
      _ ≤ C₁ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnr_ge hC₁_pos.le
      _ = p₀ * (n : ℝ) ^ 2 := by rw [hp₀_eq]; ring
      _ ≤ (p / (k : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp₀_le_r (sq_nonneg _)
  have hE_cond : ∀ E ∈ ground.powerset.filter
      (fun E ↦ ¬ good E ∧ (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p),
      (1 / 2 : ℝ) ≤ ∑ Ec ∈ E.powerset.filter badColor,
        Finset.bernoulliWeight (1 / (k : ℝ)) E Ec := fun E hE ↦ by
    rcases mem_filter.mp hE with ⟨_, hnot, hUnif⟩
    simp only [good, not_forall, not_lt] at hnot
    obtain ⟨V, H, _, hVdisj, hVcard, hHE, hreg, htri_le⟩ := hnot
    exact sparse_klr_E_cond_ge hn hε₀_pos hε₀_d hε₀_third hε_le₀ hp₀ hk2 hC₁_pos hβ₀ hδ_pos
      hδ_sparse hrn2_sub (hp₀_eq ▸ hr_le_2p₀) hUnif hVdisj hVcard H hHE hreg htri_le
  have hP_bound : ∀ q : ℝ, p / (k : ℝ) ≤ q → q ≤ 2 * (p / (k : ℝ)) →
      ∑ E ∈ ground.powerset.filter badColor, Finset.bernoulliWeight q ground E ≤
        Real.exp (-c₁₀ * (p / (k : ℝ)) * (n : ℝ) ^ 2) := fun q hq1 hq2 ↦ by
    let _ : DecidablePred (fun E : Finset (Sym2 (Fin (3 * n))) ↦
      (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₁ (d / 4) β₀ n q (edgeSampleGraph E)) :=
      Classical.decPred _
    have hq_pos : 0 < q := lt_of_lt_of_le hr_pos hq1
    have hq_le1 : q ≤ 1 := hq2.trans (by linarith only [hr_le_half])
    have hqC₀ : C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ q :=
      (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hnpos.le _)).trans
        ((hp₀_eq ▸ hp₀_le_r).trans hq1)
    have hq_fail : ∑ E ∈ ground.powerset.filter (fun E ↦
        ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₁ (d / 4) β₀ n q (edgeSampleGraph E)),
        Finset.bernoulliWeight q ground E ≤ Real.exp (-c₁₀ * q * (n : ℝ) ^ 2) :=
      klr_fail_prob_le (hklr n hn hq_pos hq_le1 hqC₀)
    have hsub_fail : ground.powerset.filter badColor ⊆ ground.powerset.filter (fun E ↦
        ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε₁ (d / 4) β₀ n q (edgeSampleGraph E)) :=
      fun E hE ↦ mem_filter.mpr ⟨(mem_filter.mp hE).1, fun hG ↦ (mem_filter.mp hE).2
        (isKlrGoodOutcome_of_scale hε₀_le₁ hd₀ hβ₀ hr_pos hq1 hq2 hG)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub_fail
        fun E _ _ ↦ Finset.bernoulliWeight_nonneg hq_pos.le hq_le1 ground E).trans
      (hq_fail.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by nlinarith only [hc₁₀, hq1]) (sq_nonneg (n : ℝ)))))
  have hbad_unif_le : ∑ E ∈ ground.powerset.filter
      (fun E ↦ ¬ good E ∧ (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p),
      Finset.bernoulliWeight p ground E ≤
      4 * (2 : ℝ) ^ k * Real.exp (-(c₁₀ / 4) * p * (n : ℝ) ^ 2) := by
    have hpow_le : Real.exp (-c₁₀ * (p / (k : ℝ)) * (n : ℝ) ^ 2) ^ s ≤
        Real.exp (-(c₁₀ / 4) * p * (n : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hsr_ge : p / 4 ≤ (s : ℝ) * (p / (k : ℝ)) := by
        have h1 : (k : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hk_le_4s
        have h2 : (k : ℝ) * (p / (k : ℝ)) = p := mul_div_cancel₀ p hk_pos.ne'
        linarith only [h2, mul_le_mul_of_nonneg_right h1 hr_pos.le]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_ge hc₁₀.le)
        (sq_nonneg (n : ℝ))
      linarith only [h3]
    have hamp := sum_bernoulliWeight_le_four_pow_two_mul (by omega : 1 ≤ k) h4sm1_le_k hp₀ hp₁
      (Real.exp_pos _).le hsr_le ground _ (filter_subset _ _) hbadColor_mono hE_cond hP_bound
    exact hamp.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hterm1 : ∑ E ∈ ground.powerset.filter
      (fun E ↦ ¬ (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p),
      Finset.bernoulliWeight p ground E ≤ Real.exp (-c_raw * p * (n : ℝ) ^ 2) := by
    have hp_unif : 96 * Real.log 2 / ε₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p :=
      (mul_le_mul_of_nonneg_right hC_unif (Real.rpow_nonneg hnpos.le _)).trans
        (by rw [hp₀_eq] at h2p₀_le; linarith only [h2p₀_le, hp₀_pos, hp₀_eq])
    rw [← sum_indicator_eq_sum_filter]
    refine (prob_not_isUpperUniform_le hn hε₀_pos hp₀ hp₁ hp_unif).trans (Real.exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right hc_raw_u (show 0 ≤ p * (n : ℝ) ^ 2 by positivity)
    linarith only [h1]
  have hpn2_ge_C : C ≤ p * (n : ℝ) ^ 2 := by
    have h1 : C * (n : ℝ) ≤ C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hnr_ge hC_pos.le
    have h2 : C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) ≤ p * (n : ℝ) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hpC (sq_nonneg (n : ℝ)); linarith only [h3]
    nlinarith only [h1, h2, hn1, hC_pos]
  have hterm2 : 4 * (2 : ℝ) ^ k * Real.exp (-(c₁₀ / 4) * p * (n : ℝ) ^ 2) ≤
      Real.exp (-c_raw * p * (n : ℝ) ^ 2) := by
    have h42k : 4 * (2 : ℝ) ^ k = Real.exp (Real.log 4 + (k : ℝ) * Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h42k, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlog4_le : Real.log 4 ≤ (c₁₀ / 16) * p * (n : ℝ) ^ 2 := by
      have h1 := (div_le_iff₀ hc₁₀).mp (hC_log4.trans hpn2_ge_C); linarith only [h1]
    have hklog2_le : (k : ℝ) * Real.log 2 ≤ (c₁₀ / 16) * p * (n : ℝ) ^ 2 := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h1 : (k : ℝ) * Real.log 2 ≤ (p / p₀) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hk_le hlog2
      have h2 : (p / p₀) * Real.log 2 = (Real.log 2 / C₁) * (p * (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hp₀_eq, Real.rpow_neg hnpos.le]
        field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos hnpos _).ne']
      have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (n : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h4 : Real.log 2 / C₁ ≤ c₁₀ / 16 := (div_le_iff₀ hC₁_pos).mpr (by
        have h5 := (div_le_iff₀ hc₁₀).mp hC_klog; linarith only [h5])
      calc (k : ℝ) * Real.log 2 ≤ (Real.log 2 / C₁) * (p * (n : ℝ) ^ (1 / 2 : ℝ)) := h2 ▸ h1
        _ ≤ (c₁₀ / 16) * (p * (n : ℝ) ^ 2) := mul_le_mul h4
            (mul_le_mul_of_nonneg_left h3 hp₀.le) (by positivity) (by positivity)
        _ = (c₁₀ / 16) * p * (n : ℝ) ^ 2 := by ring
    have hcr := mul_le_mul_of_nonneg_right hc_raw_k (show 0 ≤ p * (n : ℝ) ^ 2 by positivity)
    linarith only [hlog4_le, hklog2_le, hcr]
  have hsplit_bad : ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ good E),
        Finset.bernoulliWeight p ground E ≤
      (∑ E ∈ ground.powerset.filter
          (fun E ↦ ¬ (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p),
        Finset.bernoulliWeight p ground E) +
      (∑ E ∈ ground.powerset.filter
          (fun E ↦ ¬ good E ∧ (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p),
        Finset.bernoulliWeight p ground E) := by
    refine (sum_le_sum_of_subset_of_nonneg (fun E hE ↦ ?_) fun E _ _ ↦
      Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E).trans
      (sum_union_le_of_nonneg fun E ↦ Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
    rcases mem_filter.mp hE with ⟨hEp, hng⟩
    rw [mem_union, mem_filter, mem_filter]
    by_cases hU : (edgeSampleGraph E).IsUpperUniform (ε₀ / 3) 2 p
    · right; exact ⟨hEp, hng, hU⟩
    · left; exact ⟨hEp, hU⟩
  have h2exp : 2 * Real.exp (-c_raw * p * (n : ℝ) ^ 2) ≤ Real.exp (-c₁ * p * (n : ℝ) ^ 2) := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (div_le_iff₀ hc_raw).mp (hC_log2.trans hpn2_ge_C)
    rw [hc₁_eq]; linarith only [h1]
  linarith only [hsplit_bad, hbad_unif_le, hterm1, hterm2, h2exp]

end KlrAmplification

end PaperLib.SimpleGraph
