module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multicolor Regularity Reduced Graph for Complete Edge-Labeled Graphs

This module packages the seeded multicolor Szemerédi regularity lemma from
`TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization` into an equitable partition
and an edge-labeled reduced graph `R` on `Fin K` whose edges correspond to `ε'`-regular pairs
carrying majority color density at least `1 / c`.

## Main declarations

* `SimpleGraph.exists_pairColor_regular_reducedGraph`: every complete `c`-edge-labeled graph on
  `N ≥ equitablePairColorRegularityBound ε' k₀ * max 3 m₀` vertices admits an equitable
  partition into `K` parts (`k₀ ≤ K ≤ equitablePairColorRegularityBound ε' k₀`) of sizes `s` or
  `s + 1` (`3 ≤ s`, `m₀ ≤ s`, `K * s ≤ Fintype.card V ≤ K * (s + 1)`) and a `c`-edge-labeled
  reduced graph `R` on `Fin K` with `Rᶜ.edgeFinset.card ≤ ε' * K ^ 2` such that every
  `col`-colored edge of `R` corresponds to a `(3 / 2 * ε')`-uniform pair of density at least
  `1 / c` in `C.labelGraph col`.
-/

open Finset
open TauCeti

namespace SimpleGraph

public section

private def topPairColorSystem {V : Type*} {c : ℕ} (C : TopEdgeLabeling V (Fin c)) :
    PairColorSystem (Fin c) V where
  color p := C.get p.1.1 p.1.2 p.2
  rev := id
  rev_involutive _ := rfl
  color_rev p := by
    simp only [id_eq]
    exact C.get_comm p.1.1 p.1.2 p.2.symm

private lemma colorOfPair_topPairColorSystem_eq_some_iff {V : Type*} {c : ℕ}
    (C : TopEdgeLabeling V (Fin c)) (col : Fin c) (u v : V) :
    (topPairColorSystem C).colorOfPair u v = some col ↔ (C.labelGraph col).Adj u v := by
  rw [PairColorSystem.colorOfPair_eq_some_iff, TopEdgeLabeling.labelGraph_adj]
  rfl

private lemma pairColorDensity_topPairColorSystem {V : Type*} [DecidableEq V] {c : ℕ}
    (C : TopEdgeLabeling V (Fin c)) (col : Fin c) {A B : Finset V} (hAB : Disjoint A B) :
    pairColorDensity (topPairColorSystem C) col A B = (C.labelGraph col).edgeDensity A B := by
  rw [pairColorDensity_eq_edgeDensity_of_disjoint (topPairColorSystem C) col hAB]
  congr 1
  ext u v
  exact colorOfPair_topPairColorSystem_eq_some_iff C col u v

private lemma isUniform_labelGraph_of_isRegularPair {V : Type*} [DecidableEq V] {c : ℕ}
    {C : TopEdgeLabeling V (Fin c)} {ε' : ℝ} (hε' : 0 < ε') {A B : Finset V}
    (hAB : Disjoint A B) (hreg : (topPairColorSystem C).IsRegularPair ε' A B) (col : Fin c) :
    (C.labelGraph col).IsUniform (3 / 2 * ε') A B := by
  classical
  by_contra hnot
  obtain ⟨A', hA', B', hB', hA'card, hB'card, hdiff⟩ := not_isUniform_iff.1 hnot
  have hdisj' : Disjoint A' B' := hAB.mono hA' hB'
  have hA'e : ε' * (#A : ℝ) ≤ (#A' : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (#A : ℝ) from Nat.cast_nonneg _]
  have hB'e : ε' * (#B : ℝ) ≤ (#B' : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (#B : ℝ) from Nat.cast_nonneg _]
  have hbound := (PairColorSystem.isRegularPair_iff.1 hreg) col A' hA' B' hB' hA'e hB'e
  rw [pairColorDensity_topPairColorSystem C col hdisj',
    pairColorDensity_topPairColorSystem C col hAB] at hbound
  push_cast at hdiff
  linarith

private lemma sum_filter_adj_eq_twice_edgeFinset_card {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : Fin K × Fin K ↦ G.Adj p.1 p.2).card =
      2 * G.edgeFinset.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hdeg : ∀ u : Fin K, (∑ v : Fin K, if G.Adj u v then 1 else 0) = G.degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- **Multicolor regularity reduced graph.** Every `c`-edge-labeling `C` of the complete graph on
`V` with `equitablePairColorRegularityBound ε' k₀ * max 3 m₀ ≤ Fintype.card V` admits an
equipartition `parts : Fin K → Finset V` into `K` parts of sizes in `{s, s + 1}` (with
`k₀ ≤ K ≤ equitablePairColorRegularityBound ε' k₀`, `3 ≤ s`, `m₀ ≤ s`, and
`K * s ≤ Fintype.card V ≤ K * (s + 1)`) and a `c`-edge-labeled reduced graph `R` on `Fin K` with
`Rᶜ.edgeFinset.card ≤ ε' * K ^ 2` such that every `col`-colored edge of `R` corresponds to a
`(3 / 2 * ε')`-uniform pair of density at least `1 / c` in `C.labelGraph col`. -/
theorem exists_pairColor_regular_reducedGraph {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℕ} (hc : 0 < c) (C : TopEdgeLabeling V (Fin c))
    {ε' : ℝ} (hε' : 0 < ε') {k₀ m₀ : ℕ} (hk₀ : 0 < k₀)
    (hN : equitablePairColorRegularityBound ε' k₀ * max 3 m₀ ≤ Fintype.card V) :
    ∃ (K s : ℕ) (parts : Fin K → Finset V) (R : SimpleGraph (Fin K))
      (_ : DecidableRel R.Adj) (C_R : R.EdgeLabeling (Fin c)),
      k₀ ≤ K ∧
      K ≤ equitablePairColorRegularityBound ε' k₀ ∧
      3 ≤ s ∧
      m₀ ≤ s ∧
      K * s ≤ Fintype.card V ∧
      Fintype.card V ≤ K * (s + 1) ∧
      (∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j)) ∧
      (∀ i : Fin K, s ≤ #(parts i) ∧ #(parts i) ≤ s + 1) ∧
      (Rᶜ.edgeFinset.card : ℝ) ≤ ε' * (K : ℝ) ^ 2 ∧
      ∀ (col : Fin c) (i j : Fin K), (C_R.labelGraph col).Adj i j →
        (C.labelGraph col).IsUniform (3 / 2 * ε') (parts i) (parts j) ∧
        1 / (c : ℝ) ≤ ((C.labelGraph col).edgeDensity (parts i) (parts j) : ℝ) := by
  classical
  let S := topPairColorSystem C
  have hk₀_le_bound : k₀ ≤ equitablePairColorRegularityBound ε' k₀ := by
    rw [equitablePairColorRegularityBound_def]
    have hstep : ∀ k : ℕ, k ≤ ⌈8 / ε' ^ 5⌉₊ * (k * 4 ^ k ^ 2) :=
      fun k ↦ le_ceil_mul_mul_four_pow_sq hε' k
    have hiter : ∀ m k : ℕ, k ≤ (fun x ↦ ⌈8 / ε' ^ 5⌉₊ * (x * 4 ^ x ^ 2))^[m] k := by
      intro m
      induction m with
      | zero => intro k; exact le_rfl
      | succ m ih =>
        intro k
        rw [Function.iterate_succ_apply']
        exact (ih k).trans (hstep _)
    exact (le_max_left k₀ 1).trans (hiter _ _)
  have hk₀_le_N : k₀ ≤ Fintype.card V := by
    have hmax : 1 ≤ max 3 m₀ := le_trans (by omega) (le_max_left 3 m₀)
    calc k₀ ≤ equitablePairColorRegularityBound ε' k₀ := hk₀_le_bound
      _ ≤ equitablePairColorRegularityBound ε' k₀ * max 3 m₀ := Nat.le_mul_of_pos_right _ hmax
      _ ≤ Fintype.card V := hN
  obtain ⟨P₀, hP₀_eq, hP₀_card⟩ := Finpartition.exists_equipartition_card_eq
    (s := (Finset.univ : Finset V)) hk₀.ne' (by simpa using hk₀_le_N)
  obtain ⟨P, hPP₀, hP_eq, hP_card, hP_irreg⟩ :=
    S.exists_refining_equipartition_sum_irregularPairs_le P₀ hP₀_eq hε'
  let K : ℕ := #P.parts
  have hk₀_le_K : k₀ ≤ K := hP₀_card.symm.trans_le (Finpartition.card_mono hPP₀)
  have hK_pos : 0 < K := hk₀.trans_le hk₀_le_K
  rw [hP₀_card] at hP_card
  have hK_le : K ≤ equitablePairColorRegularityBound ε' k₀ := hP_card
  let s : ℕ := Fintype.card V / K
  have hs_ge_max : max 3 m₀ ≤ s := by
    rw [Nat.le_div_iff_mul_le hK_pos]
    exact (Nat.mul_le_mul_left _ hK_le).trans (by rw [Nat.mul_comm]; exact hN)
  have hs3 : 3 ≤ s := (le_max_left 3 m₀).trans hs_ge_max
  have hsm₀ : m₀ ≤ s := (le_max_right 3 m₀).trans hs_ge_max
  let e : P.parts ≃ Fin K := P.parts.equivFin
  let parts : Fin K → Finset V := fun i ↦ (e.symm i).1
  have hpart_mem : ∀ i, parts i ∈ P.parts := fun i ↦ (e.symm i).2
  have hparts_inj : Function.Injective parts := fun i j h ↦ e.symm.injective (Subtype.ext h)
  have hparts_disj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j) :=
    fun i j hij ↦ P.disjoint (hpart_mem i) (hpart_mem j) (hparts_inj.ne hij)
  have hparts_size : ∀ i : Fin K, s ≤ #(parts i) ∧ #(parts i) ≤ s + 1 := by
    intro i
    have havg := hP_eq.average_le_card_part (hpart_mem i)
    have havg1 := hP_eq.card_part_le_average_add_one (hpart_mem i)
    simpa [s, K, Finset.card_univ] using ⟨havg, havg1⟩
  have hdiv := Nat.div_add_mod (Fintype.card V) K
  have hmod := Nat.mod_lt (Fintype.card V) hK_pos
  change K * s + Fintype.card V % K = Fintype.card V at hdiv
  have hKs_le : K * s ≤ Fintype.card V := by omega
  have hN_le : Fintype.card V ≤ K * (s + 1) := by nlinarith
  let R : SimpleGraph (Fin K) :=
    { Adj := fun i j ↦ i ≠ j ∧ S.IsRegularPair ε' (parts i) (parts j)
      symm := ⟨fun _ _ ⟨hne, hreg⟩ ↦ ⟨hne.symm, hreg.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hRc_card : (Rᶜ.edgeFinset.card : ℝ) ≤ ε' * (K : ℝ) ^ 2 := by
    let badIdx : Finset (Fin K × Fin K) :=
      Finset.univ.filter fun p : Fin K × Fin K ↦ Rᶜ.Adj p.1 p.2
    let f : Fin K × Fin K → Finset V × Finset V := fun p ↦ (parts p.1, parts p.2)
    have hf_inj : Function.Injective f := fun p q h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (hparts_inj h1) (hparts_inj h2)
    have hf_mem : ∀ p ∈ badIdx, f p ∈ S.irregularPairs ε' P := by
      intro p hp
      have hRc : Rᶜ.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
      have hne : p.1 ≠ p.2 := hRc.1
      have hnotR : ¬ R.Adj p.1 p.2 := hRc.2
      have hnotReg : ¬ S.IsRegularPair ε' (parts p.1) (parts p.2) :=
        fun hreg ↦ hnotR ⟨hne, hreg⟩
      exact S.mem_irregularPairs.2
        ⟨hpart_mem p.1, hpart_mem p.2, hparts_inj.ne hne, hnotReg⟩
    have hbad_sub : badIdx.image f ⊆ S.irregularPairs ε' P :=
      Finset.image_subset_iff.2 hf_mem
    have hsum_bad : (badIdx.card : ℝ) * (s : ℝ) ^ 2 ≤
        ∑ AB ∈ badIdx.image f, (#AB.1 * #AB.2 : ℝ) := by
      rw [← Finset.card_image_of_injective badIdx hf_inj]
      have hterm : ∀ AB ∈ badIdx.image f, (s : ℝ) ^ 2 ≤ (#AB.1 * #AB.2 : ℝ) := by
        intro AB hAB
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hAB
        have hs1 : (s : ℝ) ≤ (#(parts p.1) : ℝ) := Nat.cast_le.2 (hparts_size p.1).1
        have hs2 : (s : ℝ) ≤ (#(parts p.2) : ℝ) := Nat.cast_le.2 (hparts_size p.2).1
        nlinarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg _]
      calc ((badIdx.image f).card : ℝ) * (s : ℝ) ^ 2
          = ∑ _AB ∈ badIdx.image f, (s : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ AB ∈ badIdx.image f, (#AB.1 * #AB.2 : ℝ) := Finset.sum_le_sum hterm
    have hsum_le : ∑ AB ∈ badIdx.image f, (#AB.1 * #AB.2 : ℝ) ≤
        ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ ↦ by positivity
    have hbad_eq : badIdx.card = 2 * Rᶜ.edgeFinset.card :=
      sum_filter_adj_eq_twice_edgeFinset_card Rᶜ
    have hN_cast : (Fintype.card V : ℝ) ≤ (K : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast hN_le
    have hs_sq : ((s : ℝ) + 1) ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by
      have hs3_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      nlinarith
    have hineq : 2 * (Rᶜ.edgeFinset.card : ℝ) * (s : ℝ) ^ 2 ≤
        2 * (ε' * (K : ℝ) ^ 2) * (s : ℝ) ^ 2 := by
      calc 2 * (Rᶜ.edgeFinset.card : ℝ) * (s : ℝ) ^ 2
          = (badIdx.card : ℝ) * (s : ℝ) ^ 2 := by
            rw [hbad_eq]; push_cast; ring
        _ ≤ ∑ AB ∈ badIdx.image f, (#AB.1 * #AB.2 : ℝ) := hsum_bad
        _ ≤ ∑ AB ∈ S.irregularPairs ε' P, (#AB.1 * #AB.2 : ℝ) := hsum_le
        _ ≤ ε' * (Fintype.card V : ℝ) ^ 2 := hP_irreg
        _ ≤ ε' * ((K : ℝ) * ((s : ℝ) + 1)) ^ 2 := by gcongr
        _ = ε' * (K : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 := by ring
        _ ≤ ε' * (K : ℝ) ^ 2 * (2 * (s : ℝ) ^ 2) := by gcongr
        _ = 2 * (ε' * (K : ℝ) ^ 2) * (s : ℝ) ^ 2 := by ring
    have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have h2s2 : 0 < 2 * (s : ℝ) ^ 2 := by positivity
    nlinarith
  have has_maj : ∀ i j : Fin K, i ≠ j →
      ∃ col : Fin c, 1 / (c : ℝ) ≤ (pairColorDensity S col (parts i) (parts j) : ℝ) := by
    intro i j hij
    have hi_ne : (parts i).Nonempty := by
      rw [← Finset.card_pos]; exact (hparts_size i).1.trans_lt' (by omega)
    have hj_ne : (parts j).Nonempty := by
      rw [← Finset.card_pos]; exact (hparts_size j).1.trans_lt' (by omega)
    obtain ⟨x, hx⟩ := hi_ne
    obtain ⟨y, hy⟩ := hj_ne
    have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.1 (hparts_disj i j hij) hx (h ▸ hy)
    have hsupp : ((parts i ×ˢ parts j).filter fun p : V × V ↦ p.1 ≠ p.2).Nonempty :=
      ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy_ne⟩⟩
    have hsum1 : (∑ col : Fin c, (pairColorDensity S col (parts i) (parts j) : ℝ)) = 1 := by
      calc (∑ col : Fin c, (pairColorDensity S col (parts i) (parts j) : ℝ))
          = ((∑ col : Fin c, pairColorDensity S col (parts i) (parts j) : ℚ) : ℝ) :=
            (map_sum (Rat.castHom ℝ)
              (fun col ↦ pairColorDensity S col (parts i) (parts j)) Finset.univ).symm
        _ = 1 := by exact_mod_cast sum_pairColorDensity S (parts i) (parts j) hsupp
    by_contra! hlt
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hfin_ne : (Finset.univ : Finset (Fin c)).Nonempty :=
      ⟨⟨0, hc⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ col : Fin c, (pairColorDensity S col (parts i) (parts j) : ℝ)) <
        ∑ _col : Fin c, (1 / (c : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hfin_ne fun col _ ↦ hlt col
    have hconst : (∑ _col : Fin c, (1 / (c : ℝ))) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hc_pos.ne']
    linarith
  have hR_out : ∀ e : R.edgeSet, R.Adj e.val.out.1 e.val.out.2 := by
    intro e
    have hmem : s(e.val.out.1, e.val.out.2) ∈ R.edgeSet := by
      change Quot.mk (Sym2.Rel (Fin K)) e.val.out ∈ R.edgeSet
      rw [Quot.out_eq]
      exact e.2
    exact hmem
  let C_R : R.EdgeLabeling (Fin c) := fun e ↦
    Classical.choose (has_maj e.val.out.1 e.val.out.2 (R.ne_of_adj (hR_out e)))
  refine ⟨K, s, parts, R, inferInstance, C_R, hk₀_le_K, hK_le, hs3, hsm₀, hKs_le, hN_le,
    hparts_disj, hparts_size, hRc_card, ?_⟩
  intro col i j hij
  obtain ⟨hR, hcol⟩ := (EdgeLabeling.labelGraph_adj i j).1 hij
  have hne : i ≠ j := R.ne_of_adj hR
  have hreg : S.IsRegularPair ε' (parts i) (parts j) := hR.2
  refine ⟨isUniform_labelGraph_of_isRegularPair hε' (hparts_disj i j hne) hreg col, ?_⟩
  let e : R.edgeSet := ⟨s(i, j), hR⟩
  have hne_out : e.val.out.1 ≠ e.val.out.2 := R.ne_of_adj (hR_out e)
  have hspec := Classical.choose_spec (has_maj e.val.out.1 e.val.out.2 hne_out)
  have hcol_e : Classical.choose (has_maj e.val.out.1 e.val.out.2 hne_out) = col := hcol
  rw [hcol_e] at hspec
  have hsym : s(e.val.out.1, e.val.out.2) = s(i, j) := by
    change Quot.mk (Sym2.Rel (Fin K)) e.val.out = s(i, j)
    exact Quot.out_eq e.val
  rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hspec
    have hden := pairColorDensity_topPairColorSystem C col (hparts_disj i j hne)
    exact hspec.trans_eq (by exact_mod_cast hden)
  · rw [h1, h2] at hspec
    have hden := pairColorDensity_topPairColorSystem C col (hparts_disj j i hne.symm)
    have hcomm := SimpleGraph.edgeDensity_comm (C.labelGraph col) (parts j) (parts i)
    have hden_r : (pairColorDensity S col (parts j) (parts i) : ℝ) =
        ((C.labelGraph col).edgeDensity (parts i) (parts j) : ℝ) := by
      exact_mod_cast hden.trans hcomm
    exact hspec.trans_eq hden_r

end

end SimpleGraph
