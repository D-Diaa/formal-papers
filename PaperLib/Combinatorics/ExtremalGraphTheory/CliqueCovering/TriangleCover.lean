module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.ErdosCliqueCount
import PaperLib.Combinatorics.SpectralGraph.CliqueSpectrum.MoonMoser
import PaperLib.Combinatorics.TrianglePacking.Multipartite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Deletion Covering Recursion and Triangle Cover Extremality

This module formalizes the clique-deletion recursion for higher-order clique cover numbers
`PaperLib.SimpleGraph.nCliqueCoverNum` and proves the Dau–Milenkovic–Puleo (2020) triangle-cover
extremal theorem (`t = 3`): for every finite simple graph `G` on `n` vertices,
`nCliqueCoverNum G 3 ≤ nCliqueCoverNum (turanGraph n 3) 3 ≤ n ^ 3 / 27`, with equality when
`3 ≤ n` if and only if `G` is isomorphic to `turanGraph n 3`. It also derives the Turán
triangle-cover difference identity at `⌊3n/4⌋` and records concrete sharpness witnesses on `Fin 2`.

## Main results

* **Clique-deletion covering recursion**:
  `PaperLib.SimpleGraph.nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_le_induce_sdiff_add`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_four_le_induce_sdiff_add`.
* **Dau–Milenkovic–Puleo (2020) triangle-cover theorem**:
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_turanGraph`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_le_turanGraph`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_eq_turanGraph_iff`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_le_cubed_div`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_turanGraph_three_mul_div_four`.
* **Sharpness witness**:
  `PaperLib.SimpleGraph.nCliqueCoverNum_three_sharpness_fin_two`.

## References

* H. Dau, O. Milenkovic, and G. J. Puleo, *On the triangle clique cover and $K_t$ clique cover
  problems*, Discrete Math. **343** (2020), 111773, DOI: 10.1016/j.disc.2019.111773.
* P. Erdős, *On an extremal problem in graph theory*, Colloq. Math. **13** (1964), 251–254,
  DOI: 10.4064/cm-13-2-251-254.
* P. Erdős, A. W. Goodman, and L. Pósa, *The representation of a graph by set intersections*,
  Canad. J. Math. **18** (1966), 106–112, DOI: 10.4153/CJM-1966-014-3.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  DOI: 10.1007/978-1-4612-0619-4.

## Tags

simple graph, clique cover, triangle cover, Turán graph, extremal graph theory
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Clique-Deletion Covering Recursion -/

section CliqueDeletion

/-- **Clique-deletion covering recursion**: deleting a nonempty clique `C` reduces the `r`-clique
cover number (`1 ≤ r`) to that of `G.induce (Cᶜ : Set V)` plus `1` and the total number of
`m`-cliques (`1 ≤ m < r`) in `G.induce (Cᶜ : Set V)`. -/
theorem nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} (hC : G.IsClique (C : Set V))
    (hCne : C.Nonempty) {r : ℕ} (hr : 1 ≤ r) :
    nCliqueCoverNum G r ≤
      nCliqueCoverNum (G.induce (Cᶜ : Set V)) r + 1 +
        ∑ m ∈ Finset.Ico 1 r, #((G.induce (Cᶜ : Set V)).cliqueFinset m) := by
  let U : Set V := (Cᶜ : Set V)
  let G' : SimpleGraph U := G.induce U
  let eU : U ↪ V := .subtype (· ∈ U)
  have hmem_U : ∀ x : V, x ∈ U ↔ x ∉ C := fun x ↦ by simp [U]
  obtain ⟨𝒞', hcov', hcard'⟩ := exists_isNCliqueCover_card_eq G' r
  let joinC : Finset U → Finset V := fun S ↦
    S.map eU ∪ C.filter fun u ↦ ∀ s ∈ S, G.Adj u s.1
  have hjoin_clique : ∀ {S : Finset U}, G'.IsClique (S : Set U) →
      G.IsClique (joinC S : Set V) := by
    intro S hS x hx y hy hxy
    simp only [joinC, Finset.coe_union, Finset.coe_map, Finset.coe_filter, Set.mem_union,
      Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq] at hx hy
    rcases hx with ⟨sx, hsx, rfl⟩ | ⟨hxC, hxAdj⟩ <;>
      rcases hy with ⟨sy, hsy, rfl⟩ | ⟨hyC, hyAdj⟩
    · exact (isClique_induce_iff.mp hS) (Set.mem_image_of_mem _ hsx)
        (Set.mem_image_of_mem _ hsy) hxy
    · exact (hyAdj sx hsx).symm
    · exact hxAdj sy hsy
    · exact hC hxC hyC hxy
  let 𝒞₁ : Finset (Finset V) := 𝒞'.image (Finset.map eU)
  let 𝒞₀ : Finset (Finset V) :=
    (Finset.Ico 0 r).biUnion fun m ↦ (G'.cliqueFinset m).image joinC
  let 𝒞 : Finset (Finset V) := 𝒞₁ ∪ 𝒞₀
  have hcov : IsNCliqueCover G r 𝒞 := by
    refine isNCliqueCover_iff.mpr ⟨fun D hD ↦ ?_, fun K hK ↦ ?_⟩
    · rcases Finset.mem_union.mp hD with hD₁ | hD₀
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hD₁
        rw [Finset.coe_map]
        exact isClique_induce_iff.mp (hcov'.isClique hB)
      · obtain ⟨m, _, hDm⟩ := Finset.mem_biUnion.mp hD₀
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hDm
        exact hjoin_clique (mem_cliqueFinset_iff.mp hS).isClique
    · let S₀ : Finset V := K \ C
      have hS₀_U : ∀ x ∈ S₀, x ∈ U := fun x hx ↦ (hmem_U x).mpr (Finset.mem_sdiff.mp hx).2
      let S : Finset U := S₀.subtype (· ∈ U)
      have hS_map : S.map eU = S₀ :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hS₀_U)
      have hS_cl : G'.IsNClique S.card S := by
        rw [isNClique_induce_iff, hS_map]
        exact ⟨hK.isClique.subset Finset.sdiff_subset, by rw [← hS_map, Finset.card_map]⟩
      have hS_le : S.card ≤ r := by
        rw [← Finset.card_map eU, hS_map, ← hK.card_eq]
        exact Finset.card_le_card Finset.sdiff_subset
      rcases lt_or_eq_of_le hS_le with hlt | heq
      · refine ⟨joinC S, Finset.mem_union_right _ ?_, fun x hxK ↦ ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩,
            Finset.mem_image_of_mem _ (mem_cliqueFinset_iff.mpr hS_cl)⟩
        · by_cases hxC : x ∈ C
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxC, fun s hs ↦ ?_⟩)
            have hsK : s.1 ∈ K :=
              Finset.sdiff_subset (hS_map ▸ Finset.mem_map_of_mem eU hs)
            have hne : x ≠ s.1 := fun hEq ↦ ((hmem_U s.1).mp s.2) (hEq ▸ hxC)
            exact hK.isClique hxK hsK hne
          · refine Finset.mem_union_left _ ?_
            have hxS₀ : x ∈ S₀ := Finset.mem_sdiff.mpr ⟨hxK, hxC⟩
            exact hS_map.symm ▸ hxS₀
      · have hK_eq : S.map eU = K :=
          Finset.eq_of_subset_of_card_le (hS_map ▸ Finset.sdiff_subset)
            (by rw [Finset.card_map, heq, hK.card_eq])
        have hS_r : G'.IsNClique r S := by
          rw [isNClique_induce_iff, hK_eq]
          exact hK
        obtain ⟨B, hB, hSB⟩ := hcov'.exists_subset hS_r
        exact ⟨B.map eU, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB),
          hK_eq ▸ Finset.map_subset_map.mpr hSB⟩
  let 𝒞₃ : Finset (Finset V) :=
    (Finset.Ico 1 r).biUnion fun m ↦ (G'.cliqueFinset m).image joinC
  have hzero_set : (G'.cliqueFinset 0).image joinC = {C} := by
    have hcl0 : G'.cliqueFinset 0 = {∅} := by
      ext S
      simp [mem_cliqueFinset_iff]
    have hjoin0 : joinC ∅ = C := by
      ext x
      simp [joinC]
    rw [hcl0, Finset.image_singleton, hjoin0]
  have h𝒞₀_eq : 𝒞₀ = insert C 𝒞₃ := by
    have hIco : Finset.Ico 0 r = insert 0 (Finset.Ico 1 r) :=
      (Finset.insert_Ico_add_one_left_eq_Ico hr).symm
    dsimp only [𝒞₀, 𝒞₃]
    rw [hIco, Finset.biUnion_insert, hzero_set, Finset.singleton_union]
  have h𝒞_eq : 𝒞 = insert C (𝒞₁ ∪ 𝒞₃) := by
    dsimp only [𝒞]
    rw [h𝒞₀_eq, Finset.union_insert]
  have hC_notMem : C ∉ 𝒞₁ ∪ 𝒞₃ := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hC₁ | hC₃
    · obtain ⟨B, _, hBC⟩ := Finset.mem_image.mp hC₁
      obtain ⟨c, hcC⟩ := hCne
      have hcB : c ∈ B.map eU := hBC ▸ hcC
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hcB
      exact ((hmem_U u.1).mp u.2) hcC
    · obtain ⟨m, hm, hCm⟩ := Finset.mem_biUnion.mp hC₃
      obtain ⟨S, hS, hSC⟩ := Finset.mem_image.mp hCm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hSne : S.Nonempty := Finset.card_pos.mp ((mem_cliqueFinset_iff.mp hS).card_eq ▸ hm1)
      obtain ⟨u, huS⟩ := hSne
      have huC : u.1 ∈ C := hSC ▸ Finset.mem_union_left _ (Finset.mem_map_of_mem eU huS)
      exact ((hmem_U u.1).mp u.2) huC
  calc
    nCliqueCoverNum G r ≤ 𝒞.card := hcov.nCliqueCoverNum_le
    _ = (𝒞₁ ∪ 𝒞₃).card + 1 := by rw [h𝒞_eq, Finset.card_insert_of_notMem hC_notMem]
    _ ≤ 𝒞₁.card + 𝒞₃.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ 𝒞'.card + (∑ m ∈ Finset.Ico 1 r, ((G'.cliqueFinset m).image joinC).card) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le) 1
    _ ≤ nCliqueCoverNum G' r + (∑ m ∈ Finset.Ico 1 r, #(G'.cliqueFinset m)) + 1 := by
        rw [hcard']
        refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) 1
        exact Finset.sum_le_sum fun m _ ↦ Finset.card_image_le
    _ = nCliqueCoverNum G' r + 1 + ∑ m ∈ Finset.Ico 1 r, #(G'.cliqueFinset m) := by omega

/-- Specialization of `PaperLib.SimpleGraph.nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset`
to triangle coverings (`r = 3`). -/
theorem nCliqueCoverNum_three_le_induce_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} (hC : G.IsClique (C : Set V))
    (hCne : C.Nonempty) :
    nCliqueCoverNum G 3 ≤
      nCliqueCoverNum (G.induce (Cᶜ : Set V)) 3 + 1 + Fintype.card (Cᶜ : Set V) +
        #((G.induce (Cᶜ : Set V)).edgeFinset) := by
  have h := nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset G hC hCne (r := 3) (by decide)
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide), card_cliqueFinset_one,
    ← card_edgeFinset_eq_card_cliqueFinset_two] at h
  omega

/-- Specialization of `PaperLib.SimpleGraph.nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset`
to `4`-clique coverings (`r = 4`). -/
theorem nCliqueCoverNum_four_le_induce_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} (hC : G.IsClique (C : Set V))
    (hCne : C.Nonempty) :
    nCliqueCoverNum G 4 ≤
      nCliqueCoverNum (G.induce (Cᶜ : Set V)) 4 + 1 + Fintype.card (Cᶜ : Set V) +
        #((G.induce (Cᶜ : Set V)).edgeFinset) + #((G.induce (Cᶜ : Set V)).cliqueFinset 3) := by
  have h := nCliqueCoverNum_le_induce_sdiff_add_sum_cliqueFinset G hC hCne (r := 4) (by decide)
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide), card_cliqueFinset_one,
    ← card_edgeFinset_eq_card_cliqueFinset_two] at h
  omega

end CliqueDeletion

/-! ### 2. Dau–Milenkovic–Puleo (2020) Triangle-Cover Theorem -/

section TriangleCoverExtremal

/-- Exact `3`-clique cover number of the `3`-partite Turán graph `turanGraph n 3`. -/
@[simp]
theorem nCliqueCoverNum_three_turanGraph (n : ℕ) :
    nCliqueCoverNum (turanGraph n 3) 3 = (n / 3) * ((n + 1) / 3) * ((n + 2) / 3) := by
  rw [nCliqueCoverNum_turanGraph n 3 (by decide), card_cliqueFinset_turanGraph_three]

private lemma mul_turan3_le_cube (n : ℕ) :
    27 * nCliqueCoverNum (turanGraph n 3) 3 ≤ n ^ 3 := by
  rw [nCliqueCoverNum_three_turanGraph]
  have hn : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : n % 3 < 3 := Nat.mod_lt n (by decide)
  set q := n / 3
  set r := n % 3
  have hdiv : ∀ k : ℕ, (3 * q + k) / 3 = q + k / 3 :=
    fun k ↦ Nat.mul_add_div (by decide : 0 < 3) q k
  interval_cases r <;> rw [hn] <;>
    simp only [add_zero, add_assoc, Nat.reduceAdd, hdiv, Nat.reduceDiv] <;>
    nlinarith

private lemma cube_le_mul_turan3_add (n : ℕ) :
    n ^ 3 ≤ 27 * nCliqueCoverNum (turanGraph n 3) 3 + 3 * n + 2 := by
  rw [nCliqueCoverNum_three_turanGraph]
  have hn : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : n % 3 < 3 := Nat.mod_lt n (by decide)
  set q := n / 3
  set r := n % 3
  have hdiv : ∀ k : ℕ, (3 * q + k) / 3 = q + k / 3 :=
    fun k ↦ Nat.mul_add_div (by decide : 0 < 3) q k
  interval_cases r <;> rw [hn] <;>
    simp only [add_zero, add_assoc, Nat.reduceAdd, hdiv, Nat.reduceDiv] <;>
    nlinarith

private lemma card_compl_finset_eq {V : Type*} [Fintype V] (C : Finset V)
    [Fintype (Cᶜ : Set V)] :
    Fintype.card (Cᶜ : Set V) + C.card = Fintype.card V := by
  classical
  have heq : Fintype.card (Cᶜ : Set V) = (Finset.univ \ C).card :=
    Fintype.card_of_subtype (Finset.univ \ C) (fun x ↦ by simp)
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  exact Nat.sub_add_cancel (Finset.card_le_univ C)

private lemma arith_step_four {a b e s t : ℕ} (hdel : a ≤ b + 1 + s + e)
    (he : 8 * e ≤ 3 * s ^ 2) (hb : 27 * b ≤ s ^ 3)
    (ht : (s + 4) ^ 3 ≤ 27 * t + 3 * (s + 4) + 2) : a < t := by
  have hpoly : 8 * (s + 4) ^ 3 =
      (8 * s ^ 3 + 216 + 216 * s + 81 * s ^ 2 + 24 * (s + 4) + 16) +
        (15 * s ^ 2 + 144 * s + 184) := by ring
  omega

private lemma arith_step_five {a b e s t : ℕ} (hdel : a ≤ b + 1 + s + e)
    (he : 2 * e ≤ s ^ 2) (hb : 27 * b ≤ s ^ 3)
    (ht : (s + 5) ^ 3 ≤ 27 * t + 3 * (s + 5) + 2) : a < t := by
  have hpoly : 2 * (s + 5) ^ 3 =
      (2 * s ^ 3 + 54 + 54 * s + 27 * s ^ 2 + 6 * (s + 5) + 4) +
        (3 * s ^ 2 + 90 * s + 162) := by ring
  omega

private lemma nCliqueCoverNum_three_turan_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      nCliqueCoverNum G 3 ≤ nCliqueCoverNum (turanGraph n 3) 3 ∧
        (3 ≤ n →
          (nCliqueCoverNum G 3 = nCliqueCoverNum (turanGraph n 3) 3 ↔
            Nonempty (G ≃g turanGraph n 3))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn
    classical
    by_cases hlt3 : n < 3
    · have hcf3 : G.CliqueFree 3 := cliqueFree_of_card_lt (hn ▸ hlt3)
      have h0 : nCliqueCoverNum G 3 = 0 := nCliqueCoverNum_eq_zero_iff_cliqueFree.mpr hcf3
      rw [h0]
      exact ⟨Nat.zero_le _, fun hn3 ↦ by omega⟩
    · have hn3 : 3 ≤ n := by omega
      by_cases hcf4 : G.CliqueFree 4
      · have hG_eq : nCliqueCoverNum G 3 = #(G.cliqueFinset 3) :=
          nCliqueCoverNum_eq_card_cliqueFinset_of_cliqueFree hcf4
        have hT_eq : nCliqueCoverNum (turanGraph n 3) 3 = #((turanGraph n 3).cliqueFinset 3) :=
          nCliqueCoverNum_turanGraph n 3 (by decide)
        rw [hG_eq, hT_eq]
        refine ⟨CliqueFree.card_cliqueFinset_le_turanGraph hcf4 (by decide : 3 < 4) hn,
          fun _ ↦ ?_⟩
        exact CliqueFree.card_cliqueFinset_eq_turanGraph_iff hcf4 (by decide : 2 ≤ 3)
          (by decide : 3 < 4) hn3 hn
      · have hlt_turan : nCliqueCoverNum G 3 < nCliqueCoverNum (turanGraph n 3) 3 := by
          by_cases hcf5 : G.CliqueFree 5
          · obtain ⟨C, hC⟩ : ∃ C : Finset V, G.IsNClique 4 C := by
              by_contra! hno
              exact hcf4 hno
            set s : ℕ := Fintype.card (Cᶜ : Set V)
            have hs_add : s + 4 = n := by
              have h := card_compl_finset_eq C
              rw [hC.card_eq, hn] at h
              exact h
            have hs_lt : s < n := by omega
            have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hC.card_eq]; decide)
            let G' := G.induce (Cᶜ : Set V)
            have hdel : nCliqueCoverNum G 3 ≤ nCliqueCoverNum G' 3 + 1 + s + #G'.edgeFinset :=
              nCliqueCoverNum_three_le_induce_sdiff_add G hC.isClique hCne
            have hih : nCliqueCoverNum G' 3 ≤ nCliqueCoverNum (turanGraph s 3) 3 :=
              (ih s hs_lt G' rfl).1
            have hG'_cf5 : G'.CliqueFree 5 :=
              (G.cliqueFree_induce_iff (Cᶜ : Set V) 5).mpr hcf5.cliqueFreeOn
            have hedge_le : #G'.edgeFinset ≤ turanNumber s 4 := hG'_cf5.card_edgeFinset_le
            have hmul_edge : 8 * #G'.edgeFinset ≤ 3 * s ^ 2 := by
              have htur := mul_turanNumber_le (n := s) (r := 4)
              omega
            have hG'_cov : 27 * nCliqueCoverNum G' 3 ≤ s ^ 3 :=
              (Nat.mul_le_mul_left 27 hih).trans (mul_turan3_le_cube s)
            have htur_lb := cube_le_mul_turan3_add n
            rw [← hs_add] at htur_lb ⊢
            exact arith_step_four hdel hmul_edge hG'_cov htur_lb
          · obtain ⟨C, hC⟩ : ∃ C : Finset V, G.IsNClique 5 C := by
              by_contra! hno
              exact hcf5 hno
            set s : ℕ := Fintype.card (Cᶜ : Set V)
            have hs_add : s + 5 = n := by
              have h := card_compl_finset_eq C
              rw [hC.card_eq, hn] at h
              exact h
            have hs_lt : s < n := by omega
            have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hC.card_eq]; decide)
            let G' := G.induce (Cᶜ : Set V)
            have hdel : nCliqueCoverNum G 3 ≤ nCliqueCoverNum G' 3 + 1 + s + #G'.edgeFinset :=
              nCliqueCoverNum_three_le_induce_sdiff_add G hC.isClique hCne
            have hih : nCliqueCoverNum G' 3 ≤ nCliqueCoverNum (turanGraph s 3) 3 :=
              (ih s hs_lt G' rfl).1
            have hmul_edge : 2 * #G'.edgeFinset ≤ s ^ 2 := by
              have hedge : #G'.edgeFinset ≤ s.choose 2 := G'.card_edgeFinset_le_card_choose_two
              rw [Nat.choose_two_right] at hedge
              have hsq : s * (s - 1) ≤ s ^ 2 :=
                (Nat.mul_le_mul_left s (Nat.sub_le s 1)).trans_eq (sq s).symm
              omega
            have hG'_cov : 27 * nCliqueCoverNum G' 3 ≤ s ^ 3 :=
              (Nat.mul_le_mul_left 27 hih).trans (mul_turan3_le_cube s)
            have htur_lb := cube_le_mul_turan3_add n
            rw [← hs_add] at htur_lb ⊢
            exact arith_step_five hdel hmul_edge hG'_cov htur_lb
        refine ⟨hlt_turan.le, fun _ ↦ ⟨fun heq ↦ absurd heq hlt_turan.ne, fun ⟨e⟩ ↦ ?_⟩⟩
        exact absurd (Iso.nCliqueCoverNum_eq e 3) hlt_turan.ne

/-- **Dau–Milenkovic–Puleo (2020) triangle-cover inequality**: every finite simple graph `G`
satisfies `nCliqueCoverNum G 3 ≤ nCliqueCoverNum (turanGraph (Fintype.card V) 3) 3`. -/
theorem nCliqueCoverNum_three_le_turanGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    nCliqueCoverNum G 3 ≤ nCliqueCoverNum (turanGraph (Fintype.card V) 3) 3 :=
  (nCliqueCoverNum_three_turan_aux (Fintype.card V) G rfl).1

/-- **Dau–Milenkovic–Puleo (2020) triangle-cover uniqueness**: when `3 ≤ Fintype.card V`,
equality `nCliqueCoverNum G 3 = nCliqueCoverNum (turanGraph (Fintype.card V) 3) 3` holds if and
only if `G` is isomorphic to `turanGraph (Fintype.card V) 3`. -/
theorem nCliqueCoverNum_three_eq_turanGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) :
    nCliqueCoverNum G 3 = nCliqueCoverNum (turanGraph (Fintype.card V) 3) 3 ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) 3) :=
  (nCliqueCoverNum_three_turan_aux (Fintype.card V) G rfl).2 hn

/-- Real cubic upper bound for triangle clique coverings:
`(nCliqueCoverNum G 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 / 27`. -/
theorem nCliqueCoverNum_three_le_cubed_div {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (nCliqueCoverNum G 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 / 27 := by
  have hnat : 27 * nCliqueCoverNum G 3 ≤ Fintype.card V ^ 3 :=
    (Nat.mul_le_mul_left 27 (nCliqueCoverNum_three_le_turanGraph G)).trans
      (mul_turan3_le_cube (Fintype.card V))
  have hreal : (27 : ℝ) * (nCliqueCoverNum G 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
    exact_mod_cast hnat
  linarith

/-- Turán triangle-cover count at `3 * n / 4` equals the one-step difference of Turán `4`-clique
cover numbers (`1 ≤ n`). -/
theorem nCliqueCoverNum_three_turanGraph_three_mul_div_four (n : ℕ) (hn : 1 ≤ n) :
    nCliqueCoverNum (turanGraph (3 * n / 4) 3) 3 =
      nCliqueCoverNum (turanGraph n 4) 4 - nCliqueCoverNum (turanGraph (n - 1) 4) 4 := by
  rw [nCliqueCoverNum_three_turanGraph, nCliqueCoverNum_turanGraph n 4 (by decide),
    nCliqueCoverNum_turanGraph (n - 1) 4 (by decide), card_cliqueFinset_turanGraph_four,
    card_cliqueFinset_turanGraph_four]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn2 : n - 1 + 2 = n + 1 := by omega
  have hn3 : n - 1 + 3 = n + 2 := by omega
  rw [hn1, hn2, hn3]
  have hmul : (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) * ((n + 3) / 4) -
      ((n - 1) / 4) * (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) =
      (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) * ((n + 3) / 4 - (n - 1) / 4) := by
    have hcomm : ((n - 1) / 4) * (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) =
        (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) * ((n - 1) / 4) := by ring
    rw [hcomm, ← Nat.mul_sub_left_distrib]
  have hstep : (n + 3) / 4 - (n - 1) / 4 = 1 := by
    have h4 : n + 3 = n - 1 + 4 := by omega
    rw [h4, Nat.add_div_right _ (by decide : 0 < 4)]
    omega
  rw [hmul, hstep, mul_one]
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  set q := n / 4
  set r := n % 4
  have hdiv4 : ∀ a b : ℕ, (4 * a + b) / 4 = a + b / 4 :=
    fun a b ↦ Nat.mul_add_div (by decide : 0 < 4) a b
  have hdiv3 : ∀ a b : ℕ, (3 * a + b) / 3 = a + b / 3 :=
    fun a b ↦ Nat.mul_add_div (by decide : 0 < 3) a b
  interval_cases r <;> rw [hmod]
  · rw [add_zero, show 3 * (4 * q) = 4 * (3 * q) + 0 by ring, hdiv4, Nat.zero_div, add_zero]
    simp only [hdiv4, hdiv3, Nat.mul_div_right _ (by decide : 0 < 3), Nat.reduceDiv, add_zero]
  · rw [show 3 * (4 * q + 1) = 4 * (3 * q) + 3 by ring, hdiv4]
    simp only [add_assoc, Nat.reduceAdd, hdiv4, hdiv3, Nat.reduceDiv, add_zero,
      Nat.mul_div_right _ (by decide : 0 < 3)]
  · rw [show 3 * (4 * q + 2) = 4 * (3 * q + 1) + 2 by ring, hdiv4]
    simp only [add_assoc, Nat.reduceAdd, hdiv4, hdiv3, Nat.reduceDiv, add_zero]
  · rw [show 3 * (4 * q + 3) = 4 * (3 * q + 2) + 1 by ring, hdiv4]
    simp only [add_assoc, Nat.reduceAdd, hdiv4, hdiv3, Nat.reduceDiv, add_zero]

end TriangleCoverExtremal

/-! ### 3. Concrete Benchmark and Sharpness Witnesses -/

section Witnesses

private theorem nCliqueCoverNum_three_fin_five_witnesses :
    nCliqueCoverNum (completeGraph (Fin 5)) 3 = 1 ∧
      1 < nCliqueCoverNum (turanGraph 5 3) 3 ∧
      nCliqueCoverNum (turanGraph 5 3) 3 = 4 := by
  have htur : nCliqueCoverNum (turanGraph 5 3) 3 = 4 := by
    rw [nCliqueCoverNum_three_turanGraph]
  have hcomp : nCliqueCoverNum (completeGraph (Fin 5)) 3 = 1 := by
    have hcov : IsNCliqueCover (completeGraph (Fin 5)) 3
        ({Finset.univ} : Finset (Finset (Fin 5))) :=
      isNCliqueCover_iff.mpr ⟨fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ IsClique.top _,
        fun K _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ K⟩⟩
    have hle : nCliqueCoverNum (completeGraph (Fin 5)) 3 ≤ 1 :=
      hcov.nCliqueCoverNum_le.trans (by simp)
    have hne : nCliqueCoverNum (completeGraph (Fin 5)) 3 ≠ 0 := by
      rw [ne_eq, nCliqueCoverNum_eq_zero_iff_cliqueFree]
      exact IsNClique.not_cliqueFree
        ⟨IsClique.top _, (by decide : ({0, 1, 2} : Finset (Fin 5)).card = 3)⟩
    omega
  exact ⟨hcomp, by omega, htur⟩

/-- Sharpness witness for `3 ≤ Fintype.card V` in
`PaperLib.SimpleGraph.nCliqueCoverNum_three_eq_turanGraph_iff`: on `Fin 2`,
`(⊥ : SimpleGraph (Fin 2))` attains the same `3`-clique cover number (`0`) as `turanGraph 2 3`,
yet is not isomorphic to `turanGraph 2 3`. -/
theorem nCliqueCoverNum_three_sharpness_fin_two :
    nCliqueCoverNum (⊥ : SimpleGraph (Fin 2)) 3 = nCliqueCoverNum (turanGraph 2 3) 3 ∧
      ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g turanGraph 2 3) := by
  have hbot : nCliqueCoverNum (⊥ : SimpleGraph (Fin 2)) 3 = 0 :=
    nCliqueCoverNum_eq_zero_iff_cliqueFree.mpr (cliqueFree_bot (by decide))
  have htur : nCliqueCoverNum (turanGraph 2 3) 3 = 0 := by
    rw [nCliqueCoverNum_three_turanGraph]
  have hnot : ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g turanGraph 2 3) := by
    rintro ⟨e⟩
    exact (bot_adj (e.symm 0) (e.symm 1)).mp (e.symm.map_adj_iff.mpr (by simp [turanGraph_adj]))
  exact ⟨by rw [hbot, htur], hnot⟩

end Witnesses

end PaperLib.SimpleGraph
