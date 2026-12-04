module

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.StructuralDecomposition.TPerfect

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Marcus's Odd-Cycle Transversal Lemma and Sebő's h-Perfect Coloring Reduction

This module proves two fundamental structural coloring results for t-perfect and h-perfect graphs on
arbitrary (possibly infinite) vertex types under standard Lean axioms:

1. **Marcus (1996) (`PaperLib.SimpleGraph.IsTPerfect.exists_isIndepSet_inter_odd_isCycle`)**: every
   t-perfect simple graph admits a single independent set intersecting every shortest odd simple
   cycle (every odd simple cycle of length `G.eoddGirth`).
2. **Sebő's Reduction**
   (`PaperLib.SimpleGraph.IsHPerfect.colorable_of_cliqueFree_of_forall_isTPerfect`
   and `PaperLib.SimpleGraph.IsHPerfect.colorable_of_forall_isTPerfect`): if every induced
   t-perfect subgraph
   of an h-perfect graph `G` is `k`-colorable (`2 ≤ k`), then `G` is `(ω + k - 2)`-colorable
   whenever `G.CliqueFree (ω + 1)`, and in particular `(G.cliqueNum + k - 2)`-colorable when
   `V` is finite.

## Main declarations

* `PaperLib.SimpleGraph.IsTPerfect.exists_isIndepSet_inter_odd_isCycle`
* `PaperLib.SimpleGraph.IsHPerfect.colorable_of_cliqueFree_of_forall_isTPerfect`
* `PaperLib.SimpleGraph.IsHPerfect.colorable_of_forall_isTPerfect`
* `PaperLib.SimpleGraph.exists_isIndepSet_inter_odd_isCycle_top_fin_three`,
  `PaperLib.SimpleGraph.colorable_five_top_fin_four_of_isHPerfect`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Helpers

variable {V : Type*}

private lemma list_map_sum_sum_smul {ι V : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → (V → ℝ))
    (L : List V) :
    (L.map (∑ i ∈ s, w i • z i)).sum = ∑ i ∈ s, w i * (L.map (z i)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ih,
      mul_add, Finset.sum_add_distrib]

private lemma exists_pos_of_sum_eq_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i : ι, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) : ∃ i : ι, 0 < w i := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw0 i)
  linarith

private lemma colorable_bot_one {G : SimpleGraph V} (h : G = ⊥) : G.Colorable 1 := by
  subst h
  exact ⟨Coloring.mk (fun _ ↦ 0) fun hadj _ ↦ hadj⟩

private lemma isIndepSet_colorable_one {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    (G.induce I).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hadj _ ↦
    hI a.2 b.2 (G.ne_of_adj (induce_adj.mp hadj)) (induce_adj.mp hadj)⟩

private lemma cliqueFree_induce_of_forall_inter {G : SimpleGraph V} {I : Set V} {n : ℕ}
    (hinter : ∀ K : Finset V, G.IsNClique n K → ∃ v ∈ K, v ∈ I) :
    (G.induce (Iᶜ : Set V)).CliqueFree n := by
  classical
  intro S hS
  let K : Finset V := S.image Subtype.val
  have hinj : Set.InjOn Subtype.val (S : Set (Iᶜ : Set V)) := fun _ _ _ _ h ↦ Subtype.ext h
  have hK : G.IsNClique n K := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [K, Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact induce_adj.mp (hS.1 ha hb (fun h ↦ huv (congrArg Subtype.val h)))
    · rw [Finset.card_image_of_injOn hinj, hS.2]
  obtain ⟨v, hvK, hvI⟩ := hinter K hK
  simp only [K, Finset.mem_image] at hvK
  obtain ⟨a, _, rfl⟩ := hvK
  exact a.2 hvI

end Helpers

/-! ### 1. Marcus's Shortest Odd-Cycle Transversal Lemma -/

section Marcus

/-- **Marcus's lemma (1996)**: every t-perfect simple graph `G` on an arbitrary vertex type admits
an independent set `I` that intersects every shortest odd simple cycle of `G`. -/
theorem IsTPerfect.exists_isIndepSet_inter_odd_isCycle {V : Type*} {G : SimpleGraph V}
    (hG : IsTPerfect G) :
    ∃ I : Set V, G.IsIndepSet I ∧
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
        (c.length : ℕ∞) = G.eoddGirth → ∃ v ∈ c.support, v ∈ I := by
  classical
  by_cases hbip : G.IsBipartite
  · refine ⟨∅, by simp, fun u c hc hodd _ ↦ ?_⟩
    exact absurd ⟨u, c, hc, hodd⟩ (isBipartite_iff_not_exists_odd_isCycle.mp hbip)
  · have hodd_girth : Odd G.oddGirth := odd_oddGirth hbip
    have h3_le : 3 ≤ G.oddGirth := three_le_oddGirth hbip
    let k : ℕ := (G.oddGirth - 1) / 2
    have hk1 : 1 ≤ k := by omega
    have hgirth_eq : G.oddGirth = 2 * k + 1 := by
      obtain ⟨t, ht⟩ := hodd_girth
      omega
    have hdenom_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) := by positivity
    let x : V → ℝ := fun _ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)
    have hx_mem : x ∈ tStableSetPolytope G := by
      rw [mem_tStableSetPolytope_iff]
      refine ⟨fun _ ↦ ⟨by positivity, ?_⟩, fun _ _ _ ↦ ?_, fun u c hc hodd ↦ ?_⟩
      · rw [div_le_one hdenom_pos]
        linarith
      · dsimp [x]
        rw [← add_div, div_le_one hdenom_pos]
        linarith
      · have hle_len : G.oddGirth ≤ c.length := hc.oddGirth_le_length hodd
        obtain ⟨m, hm⟩ := hodd
        have hkm : k ≤ m := by omega
        have hsum_eq : (c.support.tail.map x).sum =
            (c.length : ℝ) * ((k : ℝ) / (2 * (k : ℝ) + 1)) := by
          have hlen : c.support.tail.length = c.length := by
            rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
          simp [x, List.map_const', List.sum_replicate]
        have hm_sub : ((c.length - 1 : ℕ) : ℝ) / 2 = (m : ℝ) := by
          rw [show c.length - 1 = 2 * m by omega]
          push_cast
          ring
        rw [hsum_eq, hm_sub, hm, mul_div_assoc', div_le_iff₀ hdenom_pos]
        have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        push_cast
        linarith
    rw [isTPerfect_iff] at hG
    have hxS : x ∈ stableSetPolytope G := hG ▸ hx_mem
    rw [stableSetPolytope_def, mem_convexHull_iff_exists_fintype] at hxS
    obtain ⟨ι, _, w, z, hw0, hw1, hz_mem, hx_comb⟩ := hxS
    choose I hI_ind hI_eq using hz_mem
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one w hw0 hw1
    refine ⟨I i₀, hI_ind i₀, fun u c hc hodd hlen ↦ ?_⟩
    have hlen_nat : c.length = 2 * k + 1 := by
      have hcast : (c.length : ℕ∞) = (G.oddGirth : ℕ∞) :=
        hlen.trans (natCast_oddGirth_eq_eoddGirth hbip).symm
      exact (ENat.natCast_inj.mp hcast).trans hgirth_eq
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
    have hLx : (c.support.tail.map x).sum = (k : ℝ) := by
      have hsum_eq : (c.support.tail.map x).sum =
          (c.length : ℝ) * ((k : ℝ) / (2 * (k : ℝ) + 1)) := by
        simp [x, List.map_const', List.sum_replicate]
      rw [hsum_eq, hlen_nat]
      push_cast
      field_simp [hdenom_pos.ne']
    have hL_bound : ∀ i : ι, (c.support.tail.map (z i)).sum ≤ (k : ℝ) := fun i ↦ by
      have hmem_t : z i ∈ tStableSetPolytope G :=
        hI_eq i ▸ indicator_mem_tStableSetPolytope (hI_ind i)
      rw [mem_tStableSetPolytope_iff] at hmem_t
      have hineq := hmem_t.2.2 u c hc hodd
      have hk_div : ((c.length - 1 : ℕ) : ℝ) / 2 = (k : ℝ) := by
        rw [show c.length - 1 = 2 * k by omega]
        push_cast
        ring
      rwa [hk_div] at hineq
    have hL_comb : ∑ i : ι, w i * (c.support.tail.map (z i)).sum = (k : ℝ) := by
      rw [← list_map_sum_sum_smul Finset.univ w z c.support.tail, hx_comb, hLx]
    have hLi₀_ge : (k : ℝ) ≤ (c.support.tail.map (z i₀)).sum := by
      by_contra! hlt
      have hstrict : ∑ i : ι, w i * (c.support.tail.map (z i)).sum <
          ∑ i : ι, w i * (k : ℝ) := by
        refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hL_bound i) (hw0 i))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hlt hi₀⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hstrict
      linarith
    by_contra hnone
    push Not at hnone
    have hzero : (c.support.tail.map (z i₀)).sum = 0 := by
      refine List.sum_eq_zero fun r hr ↦ ?_
      rw [List.mem_map] at hr
      obtain ⟨v, hv_tail, rfl⟩ := hr
      have hv_supp : v ∈ c.support := List.mem_of_mem_tail hv_tail
      rw [← hI_eq i₀]
      simp [Set.indicator, hnone v hv_supp]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith

end Marcus

/-! ### 2. Sebő's h-Perfect Coloring Reduction -/

section Sebo

private lemma isHPerfect_colorable_of_cliqueFree_aux :
    ∀ (ω : ℕ) {V : Type*} {G : SimpleGraph V},
      (IsHPerfect G) → ∀ {k : ℕ}, 2 ≤ k → G.CliqueFree (ω + 1) →
        (∀ S : Set V, (IsTPerfect (G.induce S)) → (G.induce S).Colorable k) →
        G.Colorable (ω + k - 2)
  | 0, _, _, _, _, hk, hω, _ =>
    have : IsEmpty _ := cliqueFree_one.mp hω
    (Colorable.of_isEmpty 0).mono (Nat.zero_le _)
  | 1, _, _, _, _, hk, hω, _ =>
    (colorable_bot_one (cliqueFree_two.mp hω)).mono (by omega)
  | 2, V, G, hG, k, hk, hω, hcol => by
    classical
    have hcf_univ : (G.induce Set.univ).CliqueFree 3 := by
      intro S hS
      let f : G.induce Set.univ ↪g G := Embedding.induce Set.univ
      let K : Finset V := S.image f
      have hK : G.IsNClique 3 K := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [K, Finset.mem_coe, Finset.mem_image] at hu hv
          obtain ⟨a, ha, rfl⟩ := hu
          obtain ⟨b, hb, rfl⟩ := hv
          exact f.map_adj_iff.mpr (hS.1 ha hb (fun h ↦ huv (congrArg f h)))
        · rw [Finset.card_image_of_injOn f.injective.injOn, hS.2]
      exact hω K hK
    have hT_univ : IsTPerfect (G.induce Set.univ) :=
      (hG.induce Set.univ).isTPerfect_of_cliqueFree_three hcf_univ
    have hcol_univ : (G.induce Set.univ).Colorable k := hcol Set.univ hT_univ
    have hcol_G : G.Colorable k := hcol_univ.of_hom G.induceUnivIso.symm.toHom
    exact hcol_G.mono (by omega)
  | m + 3, V, G, hG, k, hk, hω, hcol => by
    classical
    let n : ℕ := m + 3
    have hn3 : 3 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let x : V → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
    have hx_mem : x ∈ hStableSetPolytope G := by
      rw [mem_hStableSetPolytope_iff]
      refine ⟨⟨fun _ ↦ by positivity, fun K hK ↦ ?_⟩, fun u c hc hodd ↦ ?_⟩
      · have hcard : K.card ≤ n := by
          by_contra! hgt
          obtain ⟨S, hSK, hS⟩ := Finset.exists_subset_card_eq (by omega : n + 1 ≤ K.card)
          exact hω S ⟨hK.subset hSK, hS⟩
        have hsum_eq : ∑ v ∈ K, x v = (K.card : ℝ) / (n : ℝ) := by
          simp only [x, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [hsum_eq, div_le_one hn_pos]
        exact_mod_cast hcard
      · obtain ⟨t, ht⟩ := hodd
        have h3 : 3 ≤ c.length := hc.three_le_length
        have ht1 : 1 ≤ t := by omega
        have hsum_eq : (c.support.tail.map x).sum = (c.length : ℝ) / (n : ℝ) := by
          simp [x, List.map_const', List.sum_replicate, div_eq_mul_inv]
        have ht_sub : ((c.length - 1 : ℕ) : ℝ) / 2 = (t : ℝ) := by
          rw [show c.length - 1 = 2 * t by omega]
          push_cast
          ring
        rw [hsum_eq, ht_sub, div_le_iff₀ hn_pos, ht]
        have h3n : 2 * t + 1 ≤ t * n := by
          have h1 : 2 * t + 1 ≤ 3 * t := by omega
          have h2 : 3 * t ≤ n * t := Nat.mul_le_mul_right t hn3
          linarith [Nat.mul_comm n t]
        exact_mod_cast h3n
    rw [isHPerfect_iff] at hG
    have hxS : x ∈ stableSetPolytope G := hG ▸ hx_mem
    rw [stableSetPolytope_def, mem_convexHull_iff_exists_fintype] at hxS
    obtain ⟨ι, _, w, z, hw0, hw1, hz_mem, hx_comb⟩ := hxS
    choose I hI_ind hI_eq using hz_mem
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one w hw0 hw1
    have hinter : ∀ K : Finset V, G.IsNClique n K → ∃ v ∈ K, v ∈ I i₀ := by
      intro K hK
      by_contra hnone
      push Not at hnone
      have hK_sum_x : ∑ v ∈ K, x v = 1 := by
        simp only [x, Finset.sum_const, nsmul_eq_mul, hK.2, mul_one_div]
        exact div_self hn_pos.ne'
      have hK_sum_comb : ∑ v ∈ K, x v = ∑ i : ι, w i * ∑ v ∈ K, z i v := by
        conv_lhs => rw [← hx_comb]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
      have hK_bound : ∀ i : ι, ∑ v ∈ K, z i v ≤ 1 := fun i ↦ by
        have hfrac := indicator_mem_fractionalStableSetPolytope (hI_ind i)
        rw [mem_fractionalStableSetPolytope_iff] at hfrac
        exact (hI_eq i) ▸ hfrac.2 K hK.1
      have hK_i₀ : ∑ v ∈ K, z i₀ v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [← hI_eq i₀]
        simp [Set.indicator, hnone v hv]
      have hstrict : ∑ i : ι, w i * ∑ v ∈ K, z i v < ∑ i : ι, w i * (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hK_bound i) (hw0 i))
          ⟨i₀, Finset.mem_univ i₀, by rw [hK_i₀]; linarith⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hstrict
      linarith
    have hcf_compl : (G.induce ((I i₀)ᶜ : Set V)).CliqueFree (m + 2 + 1) :=
      cliqueFree_induce_of_forall_inter hinter
    have hH_compl : IsHPerfect (G.induce ((I i₀)ᶜ : Set V)) :=
      ((isHPerfect_iff G).mpr hG).induce ((I i₀)ᶜ : Set V)
    have hcol_compl :
        ∀ S : Set ((I i₀)ᶜ : Set V),
          (IsTPerfect ((G.induce ((I i₀)ᶜ : Set V)).induce S)) →
          ((G.induce ((I i₀)ᶜ : Set V)).induce S).Colorable k := by
      intro S hST
      let f : (G.induce ((I i₀)ᶜ : Set V)).induce S ↪g G :=
        (Embedding.induce ((I i₀)ᶜ : Set V)).comp (Embedding.induce S)
      let e : ((G.induce ((I i₀)ᶜ : Set V)).induce S) ≃g G.induce (Set.range f) :=
        f.isoInduceRange
      have hT_range : IsTPerfect (G.induce (Set.range f)) := (Iso.isTPerfect_iff e).mp hST
      exact (hcol (Set.range f) hT_range).of_hom e.toHom
    have ih := isHPerfect_colorable_of_cliqueFree_aux (m + 2) hH_compl hk hcf_compl hcol_compl
    have hI₀_col : (G.induce (I i₀)).Colorable 1 := isIndepSet_colorable_one (hI_ind i₀)
    have hcomb := colorable_of_union_induce (fun v ↦ em (v ∈ I i₀)) hI₀_col ih
    exact hcomb.mono (by omega)

/-- **Sebő's h-perfect coloring reduction (clique-free form on arbitrary vertex types)**: if
every induced t-perfect subgraph of an h-perfect simple graph `G` is `k`-colorable (`2 ≤ k`) and
`G` is `K_{ω + 1}`-free, then `G` is `(ω + k - 2)`-colorable. -/
theorem IsHPerfect.colorable_of_cliqueFree_of_forall_isTPerfect {V : Type*} {G : SimpleGraph V}
    (hG : IsHPerfect G) {ω k : ℕ} (hk : 2 ≤ k) (hω : G.CliqueFree (ω + 1))
    (hcol : ∀ S : Set V, (IsTPerfect (G.induce S)) → (G.induce S).Colorable k) :
    G.Colorable (ω + k - 2) :=
  isHPerfect_colorable_of_cliqueFree_aux ω hG hk hω hcol

/-- **Sebő's h-perfect coloring reduction (finite graph form)**: if every induced t-perfect
subgraph of a finite h-perfect simple graph `G` is `k`-colorable (`2 ≤ k`), then `G` is
`(G.cliqueNum + k - 2)`-colorable. -/
theorem IsHPerfect.colorable_of_forall_isTPerfect {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsHPerfect G) {k : ℕ} (hk : 2 ≤ k)
    (hcol : ∀ S : Set V, (IsTPerfect (G.induce S)) → (G.induce S).Colorable k) :
    G.Colorable (G.cliqueNum + k - 2) := by
  have hω : G.CliqueFree (G.cliqueNum + 1) := fun K hK ↦ by
    have hle := hK.isClique.card_le_cliqueNum
    rw [hK.card_eq] at hle
    omega
  exact hG.colorable_of_cliqueFree_of_forall_isTPerfect hk hω hcol

end Sebo

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- Non-vacuity witness for Marcus's theorem on the t-perfect triangle $K_3$: there exists an
independent set intersecting every odd simple cycle of minimal length. -/
theorem exists_isIndepSet_inter_odd_isCycle_top_fin_three :
    ∃ I : Set (Fin 3), (⊤ : SimpleGraph (Fin 3)).IsIndepSet I ∧
      ∀ (u : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk u u), c.IsCycle → Odd c.length →
        (c.length : ℕ∞) = (⊤ : SimpleGraph (Fin 3)).eoddGirth → ∃ v ∈ c.support, v ∈ I :=
  isTPerfect_top_fin_three.exists_isIndepSet_inter_odd_isCycle

/-- Witness for Sebő's h-perfect coloring reduction on $K_4$ with $k = 3$: since $K_4$ is
h-perfect and $K_5$-free, the bound gives `4 + 3 - 2 = 5`-colorability whenever induced
t-perfect subgraphs are $3$-colorable. -/
theorem colorable_five_top_fin_four_of_isHPerfect
    (hcol : ∀ S : Set (Fin 4),
      (IsTPerfect ((⊤ : SimpleGraph (Fin 4)).induce S)) →
      ((⊤ : SimpleGraph (Fin 4)).induce S).Colorable 3) :
    (⊤ : SimpleGraph (Fin 4)).Colorable 5 := by
  have hω : (⊤ : SimpleGraph (Fin 4)).CliqueFree (4 + 1) := cliqueFree_of_card_lt (by decide)
  exact isHPerfect_top_fin_four.colorable_of_cliqueFree_of_forall_isTPerfect (by decide) hω hcol

end Witnesses

end PaperLib.SimpleGraph
