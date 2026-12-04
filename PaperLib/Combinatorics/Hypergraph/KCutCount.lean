module

public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction Counting Bound for Minimum Hypergraph k-Cut-Sets

This module defines the finite family `MultiHypergraph.weightedMinKCutSets` of minimum `k`-cut-sets
of a finite edge-indexed multi-hypergraph `H` under edge weights `c` (and its unit-weight
specialization `MultiHypergraph.minKCutSets`), and proves the Chandrasekaran--Xu--Yu /
Fox--Panigrahi--Zhang contraction and singleton-peeling upper bound: for every strictly positive
real edge-weight function `c : E → ℝ` and every `k ≥ 2`, the number of minimum `k`-cut-sets is at
most `(#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1)`, and hence at most
`(#H.verts) ^ (2 * k - 2)` for every `k ≥ 1`. Concrete `Fin 3` path and triangle witnesses and a
zero-weight sharpness counterexample on `K_7` (`(⊤ : SimpleGraph (Fin 7)).toMultiHypergraph`)
complete the development.

## Main declarations

- `MultiHypergraph.weightedMinKCutSets`, `MultiHypergraph.minKCutSets`,
  `MultiHypergraph.minKCutSets_eq_weightedMinKCutSets_real`
- `MultiHypergraph.card_weightedMinKCutSets_one`,
  `MultiHypergraph.card_weightedMinKCutSets_one_eq_one`,
  `MultiHypergraph.card_weightedMinKCutSets_le_choose_mul`,
  `MultiHypergraph.card_weightedMinKCutSets_le_pow`,
  `MultiHypergraph.card_minKCutSets_le_choose_mul`,
  `MultiHypergraph.card_minKCutSets_le_pow`
- `MultiHypergraph.triangleThreeWitness`,
  `MultiHypergraph.card_minKCutSets_pathThreeWitness`,
  `MultiHypergraph.card_minKCutSets_triangleThreeWitness`,
  `MultiHypergraph.gt_pow_card_weightedMinKCutSets_zero_completeSeven`
-/

open scoped Finset

namespace MultiHypergraph

/-! ### Minimum `k`-cut-set families -/

section MinKCutSetFamilies

variable {V E K : Type*}

/-- The finite family `𝓜_k(H, c)` of minimum `k`-cut-sets of `H` under edge weights `c`. -/
@[expose] public noncomputable def weightedMinKCutSets (H : MultiHypergraph V E) [AddCommMonoid K]
    [Preorder K] (c : E → K) (k : ℕ) : Finset (Finset E) :=
  @Finset.filter (Finset E) (fun F ↦ H.IsMinKCutSet c k F) (Classical.decPred _) H.edges.powerset

public lemma weightedMinKCutSets_def (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K]
    (c : E → K) (k : ℕ) :
    H.weightedMinKCutSets c k =
      @Finset.filter (Finset E) (fun F ↦ H.IsMinKCutSet c k F) (Classical.decPred _)
        H.edges.powerset := rfl

@[simp, grind =] public lemma mem_weightedMinKCutSets_iff {H : MultiHypergraph V E}
    [AddCommMonoid K] [Preorder K] {c : E → K} {k : ℕ} {F : Finset E} :
    F ∈ H.weightedMinKCutSets c k ↔ H.IsMinKCutSet c k F := by
  rw [weightedMinKCutSets_def, @Finset.mem_filter (Finset E) _ (Classical.decPred _),
    Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isKCutSet.subset_edges, h⟩⟩

/-- The finite family `𝓜_k(H)` of unit-weight minimum `k`-cut-sets of `H`. -/
@[expose] public noncomputable def minKCutSets (H : MultiHypergraph V E) (k : ℕ) :
    Finset (Finset E) :=
  H.weightedMinKCutSets (fun _ ↦ (1 : ℕ)) k

public lemma minKCutSets_def (H : MultiHypergraph V E) (k : ℕ) :
    H.minKCutSets k =
      @Finset.filter (Finset E) (fun F ↦ H.IsMinKCutSet (fun _ ↦ (1 : ℕ)) k F)
        (Classical.decPred _) H.edges.powerset := rfl

@[simp, grind =] public lemma mem_minKCutSets_iff {H : MultiHypergraph V E} {k : ℕ}
    {F : Finset E} :
    F ∈ H.minKCutSets k ↔ H.IsMinKCutSet (fun _ ↦ (1 : ℕ)) k F :=
  mem_weightedMinKCutSets_iff

/-- The unit-weight minimum `k`-cut-set family over `ℕ` coincides with the unit-weight minimum
`k`-cut-set family over `ℝ`. -/
public theorem minKCutSets_eq_weightedMinKCutSets_real (H : MultiHypergraph V E) (k : ℕ) :
    H.minKCutSets k = H.weightedMinKCutSets (fun _ ↦ (1 : ℝ)) k := by
  have hle : ∀ P Q : Fin k → Finset V,
      (H.partitionCutVal (fun _ ↦ (1 : ℝ)) P ≤ H.partitionCutVal (fun _ ↦ (1 : ℝ)) Q) ↔
        H.partitionCutVal (fun _ ↦ (1 : ℕ)) P ≤ H.partitionCutVal (fun _ ↦ (1 : ℕ)) Q :=
    fun _ _ ↦ by simp [partitionCutVal_def]
  ext F
  simp only [mem_minKCutSets_iff, mem_weightedMinKCutSets_iff, isMinKCutSet_iff,
    isOptKCutPartition_iff, hle]

private lemma partitionCutEdges_fin_one (H : MultiHypergraph V E) (P : Fin 1 → Finset V) :
    H.partitionCutEdges P = ∅ := by
  ext e; simp only [mem_partitionCutEdges_iff, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨i, j, hij, _⟩; exact hij (Subsingleton.elim i j)

/-- For `k = 1`, `H` has at most one minimum `1`-cut-set under any edge weights `c`. -/
theorem card_weightedMinKCutSets_one (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K]
    (c : E → K) : #(H.weightedMinKCutSets c 1) ≤ 1 := by
  refine Finset.card_le_one.mpr fun F₁ h₁ F₂ h₂ ↦ ?_
  obtain ⟨P₁, _, rfl⟩ := mem_weightedMinKCutSets_iff.mp h₁
  obtain ⟨P₂, _, rfl⟩ := mem_weightedMinKCutSets_iff.mp h₂
  rw [H.partitionCutEdges_fin_one P₁, H.partitionCutEdges_fin_one P₂]

/-- When `1 ≤ #H.verts`, `∅` is the unique minimum `1`-cut-set of `H`, so
`#(H.weightedMinKCutSets c 1) = 1`. -/
theorem card_weightedMinKCutSets_one_eq_one {H : MultiHypergraph V E} [AddCommMonoid K]
    [Preorder K] (c : E → K) (h : 1 ≤ #H.verts) : #(H.weightedMinKCutSets c 1) = 1 := by
  refine le_antisymm (H.card_weightedMinKCutSets_one c) (Finset.one_le_card.mpr ⟨∅, ?_⟩)
  let P : Fin 1 → Finset V := fun _ ↦ H.verts
  have hP : H.IsKPartition P := by
    rw [isKPartition_iff]
    refine ⟨fun _ ↦ Finset.card_pos.mp h, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
    classical
    rw [Subsingleton.elim (Classical.decEq V) inferInstance]
    ext v; rw [Finset.mem_biUnion]
    exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨0, Finset.mem_univ 0, hv⟩⟩
  refine mem_weightedMinKCutSets_iff.mpr ⟨P, ⟨hP, fun Q _ ↦ ?_⟩,
    (H.partitionCutEdges_fin_one P).symm⟩
  simp [partitionCutVal_def, H.partitionCutEdges_fin_one]

end MinKCutSetFamilies

/-! ### Contraction and singleton-peeling counting bound -/

section ContractionBound

variable {V E : Type*}

private lemma deleteEdges_isKPartition_iff (H : MultiHypergraph V E) (D : Finset E) {k : ℕ}
    (P : Fin k → Finset V) : (H.deleteEdges D).IsKPartition P ↔ H.IsKPartition P := by
  simp only [isKPartition_iff, deleteEdges_verts]

private lemma deleteEdges_partitionCutEdges_eq [DecidableEq E] (H : MultiHypergraph V E)
    (D : Finset E) {k : ℕ} (P : Fin k → Finset V) :
    (H.deleteEdges D).partitionCutEdges P = H.partitionCutEdges P \ D := by
  ext e; simp only [mem_partitionCutEdges_iff, mem_deleteEdges_edges_iff, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨he, heD⟩, hex⟩ ↦ ⟨⟨he, by rwa [deleteEdges_inc_of_notMem heD] at hex⟩, heD⟩,
    fun ⟨⟨he, hex⟩, heD⟩ ↦ ⟨⟨he, heD⟩, by rwa [deleteEdges_inc_of_notMem heD]⟩⟩

private lemma two_le_card_inc_of_mem_partitionCutEdges {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) {e : E} (he : e ∈ H.partitionCutEdges P) :
    2 ≤ #(H.inc e) := by
  rcases mem_partitionCutEdges_iff.mp he with ⟨_, i, j, hij, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩⟩
  exact Finset.one_lt_card_iff.mpr
    ⟨u, v, hu, hv, fun h ↦ Finset.disjoint_left.mp (hP.2.1 hij) hui (h ▸ hvj)⟩

private lemma card_weightedMinKCutSets_le_one_of_verts_eq {H : MultiHypergraph V E} {c : E → ℝ}
    {k : ℕ} (hn : #H.verts = k) : #(H.weightedMinKCutSets c k) ≤ 1 := by
  classical
  have hcut : ∀ P : Fin k → Finset V, H.IsKPartition P →
      H.partitionCutEdges P = H.edges.filter (fun e ↦ 2 ≤ #(H.inc e)) := fun P hP ↦ by
    have hsum : ∑ i : Fin k, #(P i) = #H.verts := by
      rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.card_biUnion]
      exact fun _ _ _ _ hij ↦ hP.2.1 hij
    have hcard1 : ∀ i : Fin k, #(P i) = 1 := fun i ↦ by
      have hge : 1 ≤ #(P i) := (hP.1 i).card_pos
      by_contra hne
      have hlt : ∑ _ : Fin k, 1 < ∑ j : Fin k, #(P j) :=
        Finset.sum_lt_sum (fun j _ ↦ (hP.1 j).card_pos) ⟨i, Finset.mem_univ i, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        hsum, hn] at hlt
      exact lt_irrefl k hlt
    ext e; rw [Finset.mem_filter]
    refine ⟨fun he ↦ ⟨H.partitionCutEdges_subset_edges P he,
      two_le_card_inc_of_mem_partitionCutEdges hP he⟩, fun ⟨he, h2⟩ ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp h2
    have huV := H.inc_subset_verts he hu
    have hvV := H.inc_subset_verts he hv
    rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance,
      Finset.mem_biUnion] at huV hvV
    rcases huV with ⟨i, _, hui⟩; rcases hvV with ⟨j, _, hvj⟩
    refine mem_partitionCutEdges_iff.mpr ⟨he, i, j, fun hij ↦ huv ?_, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcard1 i)
    rw [← hij] at hvj; rw [hw] at hui hvj
    exact (Finset.mem_singleton.mp hui).trans (Finset.mem_singleton.mp hvj).symm
  refine Finset.card_le_one.mpr fun F₁ h₁ F₂ h₂ ↦ ?_
  obtain ⟨P₁, hP₁, rfl⟩ := mem_weightedMinKCutSets_iff.mp h₁
  obtain ⟨P₂, hP₂, rfl⟩ := mem_weightedMinKCutSets_iff.mp h₂
  rw [hcut P₁ hP₁.1, hcut P₂ hP₂.1]

private lemma card_weightedMinKCutSets_le_one_of_nonpos {H : MultiHypergraph V E} {c : E → ℝ}
    (hc : ∀ e ∈ H.edges, 0 < c e) {k : ℕ} {P₀ : Fin k → Finset V}
    (hP₀ : H.IsOptKCutPartition c P₀) (hle : H.partitionCutVal c P₀ ≤ 0) :
    #(H.weightedMinKCutSets c k) ≤ 1 := by
  have hemp : ∀ F ∈ H.weightedMinKCutSets c k, F = ∅ := fun F hF ↦ by
    obtain ⟨P, hP, rfl⟩ := mem_weightedMinKCutSets_iff.mp hF
    have hval : ∑ e ∈ H.partitionCutEdges P, c e ≤ 0 := (hP.2 P₀ hP₀.1).trans hle
    by_contra hne
    linarith [Finset.sum_pos (fun e he ↦ hc e (H.partitionCutEdges_subset_edges P he))
      (Finset.nonempty_iff_ne_empty.mpr hne)]
  exact Finset.card_le_one.mpr fun F₁ h₁ F₂ h₂ ↦ (hemp F₁ h₁).trans (hemp F₂ h₂).symm

private lemma strip_small_and_forced (H : MultiHypergraph V E) (c : E → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H' : MultiHypergraph V E,
      H'.verts = H.verts ∧ H'.edges ⊆ H.edges ∧
      (∀ e ∈ H'.edges, 2 ≤ #(H'.inc e) ∧ k - 1 ≤ #H'.verts - #(H'.inc e)) ∧
      #(H.weightedMinKCutSets c k) ≤ #(H'.weightedMinKCutSets c k) := by
  classical
  let D₁ : Finset E := H.edges.filter (fun e ↦ #(H.inc e) ≤ 1)
  let D₂ : Finset E := H.edges.filter (fun e ↦ 2 ≤ #(H.inc e) ∧ #H.verts - #(H.inc e) < k - 1)
  let H' : MultiHypergraph V E := H.deleteEdges (D₁ ∪ D₂)
  have hdisj₁ : ∀ P : Fin k → Finset V, H.IsKPartition P →
      Disjoint (H.partitionCutEdges P) D₁ := fun P hP ↦
    Finset.disjoint_left.mpr fun e heP heD ↦ by
      have := two_le_card_inc_of_mem_partitionCutEdges hP heP
      have := (Finset.mem_filter.mp heD).2; omega
  have hforced : ∀ P : Fin k → Finset V, H.IsKPartition P → D₂ ⊆ H.partitionCutEdges P := by
    intro P hP e heD₂
    obtain ⟨he, h2, hlt⟩ := Finset.mem_filter.mp heD₂
    by_contra heNot
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #(H.inc e))
    have hv₀V := H.inc_subset_verts he hv₀
    rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hv₀V
    rcases hv₀V with ⟨i₀, _, hv₀i₀⟩
    have hinc_sub : H.inc e ⊆ P i₀ := fun v hv ↦ by
      have hvV := H.inc_subset_verts he hv
      rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hvV
      rcases hvV with ⟨j, _, hvj⟩
      exact if hij : i₀ = j then hij ▸ hvj else False.elim
        (heNot (mem_partitionCutEdges_iff.mpr ⟨he, i₀, j, hij, ⟨v₀, hv₀, hv₀i₀⟩, ⟨v, hv, hvj⟩⟩))
    have herase_sub : (Finset.univ.erase i₀).biUnion P ⊆ H.verts \ H.inc e := fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      exact Finset.mem_sdiff.mpr ⟨hP.subset_verts j hxj, fun hxe ↦
        Finset.disjoint_left.mp (hP.2.1 (Finset.ne_of_mem_erase hj)) hxj (hinc_sub hxe)⟩
    have hcard_erase : k - 1 ≤ #((Finset.univ.erase i₀).biUnion P) := calc
      k - 1 = ∑ _ ∈ Finset.univ.erase i₀, 1 := by simp [Finset.card_erase_of_mem]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, #(P j) := Finset.sum_le_sum fun j _ ↦ (hP.1 j).card_pos
      _ = #((Finset.univ.erase i₀).biUnion P) :=
          (Finset.card_biUnion fun _ _ _ _ hne ↦ hP.2.1 hne).symm
    have hcard_le := (Finset.card_le_card herase_sub).trans_eq
      (Finset.card_sdiff_of_subset (H.inc_subset_verts he))
    omega
  have hcut' : ∀ P : Fin k → Finset V, H.IsKPartition P →
      H'.partitionCutEdges P = H.partitionCutEdges P \ D₂ := fun P hP ↦ by
    rw [H.deleteEdges_partitionCutEdges_eq (D₁ ∪ D₂) P]
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun h₂ ↦ h (Or.inr h₂)⟩,
      fun ⟨he, h₂⟩ ↦ ⟨he, fun h ↦ h.elim (Finset.disjoint_left.mp (hdisj₁ P hP) he) h₂⟩⟩
  have hval' : ∀ P : Fin k → Finset V, H.IsKPartition P →
      H.partitionCutVal c P = H'.partitionCutVal c P + ∑ e ∈ D₂, c e := fun P hP ↦ by
    rw [partitionCutVal_def, partitionCutVal_def, hcut' P hP, Finset.sum_sdiff (hforced P hP)]
  have hsub : H.weightedMinKCutSets c k ⊆
      (H'.weightedMinKCutSets c k).image (· ∪ D₂) := fun F hF ↦ by
    obtain ⟨P, ⟨hP, hmin⟩, rfl⟩ := mem_weightedMinKCutSets_iff.mp hF
    refine Finset.mem_image.mpr ⟨H'.partitionCutEdges P, mem_weightedMinKCutSets_iff.mpr
      ⟨P, ⟨(H.deleteEdges_isKPartition_iff _ P).mpr hP, fun Q hQ ↦ ?_⟩, rfl⟩, ?_⟩
    · have hQ' := (H.deleteEdges_isKPartition_iff _ Q).mp hQ
      have hle := hmin Q hQ'; rw [hval' P hP, hval' Q hQ'] at hle; linarith
    · rw [hcut' P hP, Finset.sdiff_union_of_subset (hforced P hP)]
  refine ⟨H', rfl, (H.isSubhypergraph_deleteEdges _).2.1, fun e he ↦ ?_,
    (Finset.card_le_card hsub).trans Finset.card_image_le⟩
  obtain ⟨heH, heU⟩ := mem_deleteEdges_edges_iff.mp he
  rw [Finset.mem_union, not_or] at heU
  rw [deleteEdges_inc_of_mem_edges he]
  have hnot₁ : ¬ #(H.inc e) ≤ 1 := fun h ↦ heU.1 (Finset.mem_filter.mpr ⟨heH, h⟩)
  have hnot₂ : ¬ (2 ≤ #(H.inc e) ∧ #H.verts - #(H.inc e) < k - 1) :=
    fun h ↦ heU.2 (Finset.mem_filter.mpr ⟨heH, h⟩)
  exact ⟨by omega, by simp only [H', deleteEdges_verts]; omega⟩

private lemma singleton_peeling_sum_le {H : MultiHypergraph V E} {c : E → ℝ}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) (hk_lt : k < #H.verts)
    {P₀ : Fin k → Finset V} (hP₀ : H.IsOptKCutPartition c P₀) :
    ∑ e ∈ H.edges, c e * ((#H.verts - #(H.inc e)).choose (k - 1) : ℝ) ≤
      ((#H.verts).choose (k - 1) : ℝ) * ((∑ e ∈ H.edges, c e) - H.partitionCutVal c P₀) := by
  classical
  have hS_bound : ∀ S ∈ H.verts.powersetCard (k - 1),
      (∑ e ∈ H.edges with H.inc e ⊆ H.verts \ S, c e) ≤
        (∑ e ∈ H.edges, c e) - H.partitionCutVal c P₀ := by
    intro S hS
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
    let eS : Fin #S ≃ S := S.equivFin.symm
    let PS : Fin k → Finset V := fun i ↦
      if hi : i.1 < k - 1 then {(eS ⟨i.1, hi.trans_eq hS_card.symm⟩ : V)} else H.verts \ S
    have hPS : H.IsKPartition PS := by
      rw [isKPartition_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · dsimp only [PS]; split_ifs with hi
        · exact Finset.singleton_nonempty _
        · rw [← Finset.card_pos, Finset.card_sdiff_of_subset hS_sub, hS_card]; omega
      · dsimp only [Function.onFun, PS]
        split_ifs with hi hj hj
        · exact Finset.disjoint_singleton.mpr fun heq ↦
            hij (Fin.ext (Fin.mk.inj (eS.injective (Subtype.ext heq))))
        · exact Finset.disjoint_singleton_left.mpr fun hmem ↦
            (Finset.mem_sdiff.mp hmem).2 (eS _).2
        · exact Finset.disjoint_singleton_right.mpr fun hmem ↦
            (Finset.mem_sdiff.mp hmem).2 (eS _).2
        · exact absurd (Fin.ext (by omega)) hij
      · ext v; rw [Finset.mem_biUnion]
        refine ⟨fun ⟨i, _, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
        · dsimp only [PS] at hv; split_ifs at hv with hi
          · exact hS_sub ((Finset.mem_singleton.mp hv) ▸ (eS _).2)
          · exact Finset.sdiff_subset hv
        · by_cases hvS : v ∈ S
          · let idx : Fin #S := eS.symm ⟨v, hvS⟩
            have hidx_lt : idx.1 < k - 1 := idx.2.trans_eq hS_card
            refine ⟨⟨idx.1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [PS, hidx_lt, ↓reduceDIte, Finset.mem_singleton]
            have heq_idx : (⟨idx.1, hidx_lt.trans_eq hS_card.symm⟩ : Fin #S) = idx := Fin.ext rfl
            rw [heq_idx]
            exact (congrArg Subtype.val (eS.apply_symm_apply ⟨v, hvS⟩)).symm
          · refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [PS, lt_self_iff_false, ↓reduceDIte]
            exact Finset.mem_sdiff.mpr ⟨hv, hvS⟩
    have hsub_sdiff : H.edges.filter (fun e ↦ H.inc e ⊆ H.verts \ S) ⊆
        H.edges \ H.partitionCutEdges PS := fun e he ↦ by
      obtain ⟨heH, hinc⟩ := Finset.mem_filter.mp he
      refine Finset.mem_sdiff.mpr ⟨heH, fun heCut ↦ ?_⟩
      rcases mem_partitionCutEdges_iff.mp heCut with ⟨_, i, j, hij, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩⟩
      have hi_eq : ¬ i.1 < k - 1 := fun hi ↦ by
        simp only [PS, hi, ↓reduceDIte, Finset.mem_singleton] at hui
        exact (Finset.mem_sdiff.mp (hinc hu)).2 (hui ▸ (eS _).2)
      have hj_eq : ¬ j.1 < k - 1 := fun hj ↦ by
        simp only [PS, hj, ↓reduceDIte, Finset.mem_singleton] at hvj
        exact (Finset.mem_sdiff.mp (hinc hv)).2 (hvj ▸ (eS _).2)
      exact hij (Fin.ext (by omega))
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff fun e he _ ↦
      hc e (Finset.sdiff_subset he)
    have hsdiff := Finset.sum_sdiff (f := c) (H.partitionCutEdges_subset_edges PS)
    have hopt := hP₀.2 PS hPS
    rw [partitionCutVal_def, partitionCutVal_def] at hopt
    rw [partitionCutVal_def]; linarith
  have hsum_le := Finset.sum_le_sum hS_bound
  have hrhs : ∑ _S ∈ H.verts.powersetCard (k - 1),
      ((∑ e ∈ H.edges, c e) - H.partitionCutVal c P₀) =
      ((#H.verts).choose (k - 1) : ℝ) * ((∑ e ∈ H.edges, c e) - H.partitionCutVal c P₀) := by
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hlhs : (∑ S ∈ H.verts.powersetCard (k - 1),
      ∑ e ∈ H.edges with H.inc e ⊆ H.verts \ S, c e) =
      ∑ e ∈ H.edges, c e * ((#H.verts - #(H.inc e)).choose (k - 1) : ℝ) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (H.verts.powersetCard (k - 1)).filter (fun S ↦ H.inc e ⊆ H.verts \ S) =
        (H.verts \ H.inc e).powersetCard (k - 1) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hSV, hSc⟩, hinc⟩ ↦ ⟨fun x hxS ↦ Finset.mem_sdiff.mpr ⟨hSV hxS,
          fun hxe ↦ (Finset.mem_sdiff.mp (hinc hxe)).2 hxS⟩, hSc⟩,
        fun ⟨hSdiff, hSc⟩ ↦ ⟨⟨hSdiff.trans Finset.sdiff_subset, hSc⟩,
          fun x hxe ↦ Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he hxe,
            fun hxS ↦ (Finset.mem_sdiff.mp (hSdiff hxS)).2 hxe⟩⟩⟩
    rw [hfilt, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (H.inc_subset_verts he), nsmul_eq_mul, mul_comm]
  linarith

private lemma contract_edge_filter_le [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {c : E → ℝ} {k : ℕ} {e : E} (he : e ∈ H.edges) {v₀ : V} (hv₀ : v₀ ∈ H.inc e) :
    let φ : V → V := fun v ↦ if v ∈ H.inc e then v₀ else v
    #(H.contract φ).verts = #H.verts - #(H.inc e) + 1 ∧
      #((H.weightedMinKCutSets c k).filter (e ∉ ·)) ≤
        #((H.contract φ).weightedMinKCutSets c k) := by
  intro φ
  let H' := H.contract φ
  have hverts_eq : H'.verts = insert v₀ (H.verts \ H.inc e) := by
    ext w; rw [mem_contract_verts_iff, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hve : v ∈ H.inc e <;> simp [φ, hve, hv]
    · rintro (rfl | ⟨hwV, hwe⟩)
      · exact ⟨w, H.inc_subset_verts he hv₀, by simp [φ]⟩
      · exact ⟨w, hwV, by simp [φ, hwe]⟩
  have hcard_verts : #H'.verts = #H.verts - #(H.inc e) + 1 := by
    rw [hverts_eq, Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hv₀),
      Finset.card_sdiff_of_subset (H.inc_subset_verts he)]
  have hpull : ∀ Q : Fin k → Finset V, H'.IsKPartition Q →
      let P' : Fin k → Finset V := fun i ↦ H.verts.filter (fun v ↦ φ v ∈ Q i)
      H.IsKPartition P' ∧ H.partitionCutEdges P' = H'.partitionCutEdges Q := by
    intro Q hQ P'
    refine ⟨?_, ?_⟩
    · rw [isKPartition_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hQ.1 i
        obtain ⟨v, hv, hvw⟩ := mem_contract_verts_iff.mp (hQ.subset_verts i hw)
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvw ▸ hw⟩⟩
      · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          Finset.disjoint_left.mp (hQ.2.1 hij) (Finset.mem_filter.mp hv₁).2
            (Finset.mem_filter.mp hv₂).2
      · ext v; rw [Finset.mem_biUnion]
        refine ⟨fun ⟨_, _, hv⟩ ↦ (Finset.mem_filter.mp hv).1, fun hv ↦ ?_⟩
        have hφv : φ v ∈ H'.verts := mem_contract_verts_iff.mpr ⟨v, hv, rfl⟩
        rw [← hQ.2.2, Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.mem_biUnion] at hφv
        rcases hφv with ⟨i, _, hφi⟩
        exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hv, hφi⟩⟩
    · ext f; rw [mem_partitionCutEdges_iff, mem_partitionCutEdges_iff, contract_edges]
      refine and_congr_right fun hf ↦ ?_
      have hex : ∀ i : Fin k, (∃ u ∈ H.inc f, u ∈ P' i) ↔ ∃ w ∈ H'.inc f, w ∈ Q i := fun i ↦
        ⟨fun ⟨u, hu, huP⟩ ↦ ⟨φ u, mem_contract_inc_iff.mpr ⟨u, hu, rfl⟩,
            (Finset.mem_filter.mp huP).2⟩,
          fun ⟨w, hw, hwQ⟩ ↦ let ⟨u, hu, hφu⟩ := mem_contract_inc_iff.mp hw
            ⟨u, hu, Finset.mem_filter.mpr ⟨H.inc_subset_verts hf hu, hφu ▸ hwQ⟩⟩⟩
      simp_rw [hex]
  refine ⟨hcard_verts, Finset.card_le_card fun F hF ↦ ?_⟩
  obtain ⟨hFM, heF⟩ := Finset.mem_filter.mp hF
  obtain ⟨P, hP, rfl⟩ := mem_weightedMinKCutSets_iff.mp hFM
  have hv₀V := H.inc_subset_verts he hv₀
  rw [← hP.1.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hv₀V
  rcases hv₀V with ⟨i₀, _, hv₀i₀⟩
  have hinc_sub : H.inc e ⊆ P i₀ := fun u hu ↦ by
    have huV := H.inc_subset_verts he hu
    rw [← hP.1.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at huV
    rcases huV with ⟨j, _, huj⟩
    exact if hij : i₀ = j then hij ▸ huj else False.elim
      (heF (mem_partitionCutEdges_iff.mpr ⟨he, i₀, j, hij, ⟨v₀, hv₀, hv₀i₀⟩, ⟨u, hu, huj⟩⟩))
  let Q : Fin k → Finset V := fun i ↦ (P i).image φ
  have hφ_inc : ∀ y : V, φ y ∈ H.inc e ↔ y ∈ H.inc e := fun y ↦ by
    dsimp only [φ]; split_ifs with hy <;> simp [hy, hv₀]
  have hφ_mem : ∀ v ∈ H.verts, ∀ i : Fin k, φ v ∈ Q i ↔ v ∈ P i := fun v _ i ↦ by
    refine ⟨fun hmem ↦ ?_, fun hvP ↦ Finset.mem_image_of_mem φ hvP⟩
    obtain ⟨x, hxP, hφeq⟩ := Finset.mem_image.mp hmem
    by_cases hve : v ∈ H.inc e
    · have hxe : x ∈ H.inc e := (hφ_inc x).mp (hφeq ▸ (hφ_inc v).mpr hve)
      have hii₀ : i = i₀ := by_contra fun hne ↦
        Finset.disjoint_left.mp (hP.1.2.1 hne) hxP (hinc_sub hxe)
      exact hii₀ ▸ hinc_sub hve
    · have hxe : x ∉ H.inc e := fun hxe ↦ hve ((hφ_inc v).mp (hφeq ▸ (hφ_inc x).mpr hxe))
      have heq_vx : x = v := by simp only [φ, hxe, hve, ↓reduceIte] at hφeq; exact hφeq
      exact heq_vx ▸ hxP
  have hQ_part : H'.IsKPartition Q := by
    rw [isKPartition_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
    refine ⟨fun i ↦ (hP.1.1 i).image φ, fun i j hij ↦ ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun w hwi hwj ↦ ?_
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hwi
      exact Finset.disjoint_left.mp (hP.1.2.1 hij) hxP
        ((hφ_mem x (hP.1.subset_verts i hxP) j).mp hwj)
    · ext w; rw [Finset.mem_biUnion, mem_contract_verts_iff]
      refine ⟨fun ⟨i, _, hwi⟩ ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
      · obtain ⟨x, hxP, hxw⟩ := Finset.mem_image.mp hwi
        exact ⟨x, hP.1.subset_verts i hxP, hxw⟩
      · subst hvw
        rw [← hP.1.2.2, Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.mem_biUnion] at hv
        rcases hv with ⟨i, _, hvP⟩
        exact ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem φ hvP⟩
  have hP_eq_pull : (fun i ↦ H.verts.filter (fun v ↦ φ v ∈ Q i)) = P := by
    ext i v; rw [Finset.mem_filter]
    exact ⟨fun ⟨hv, hφ⟩ ↦ (hφ_mem v hv i).mp hφ,
      fun hvP ↦ ⟨hP.1.subset_verts i hvP, Finset.mem_image_of_mem φ hvP⟩⟩
  have hcut_eq : H'.partitionCutEdges Q = H.partitionCutEdges P := by
    have hp := (hpull Q hQ_part).2; rw [hP_eq_pull] at hp; exact hp.symm
  refine mem_weightedMinKCutSets_iff.mpr ⟨Q, ⟨hQ_part, fun Q₁ hQ₁ ↦ ?_⟩, hcut_eq.symm⟩
  obtain ⟨hP₁, hcut₁⟩ := hpull Q₁ hQ₁
  rw [partitionCutVal_def, partitionCutVal_def, hcut_eq, ← hcut₁]
  exact hP.2 _ hP₁

private theorem card_weightedMinKCutSets_le_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (H : MultiHypergraph V E) {c : E → ℝ},
      #H.verts = n → (∀ e ∈ H.edges, 0 < c e) →
      #(H.weightedMinKCutSets c k) ≤ n.choose (k - 1) * (n - 1).choose (k - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H c hn hc
    classical
    by_cases hnk : n < k
    · have hemp : H.weightedMinKCutSets c k = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦ by
        obtain ⟨P, hP, _⟩ := mem_weightedMinKCutSets_iff.mp hF
        have := hP.1.card_le_verts; omega
      simp [hemp]
    have hgn_pos : 1 ≤ n.choose (k - 1) * (n - 1).choose (k - 1) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    by_cases hneq : n = k
    · subst hneq
      exact (card_weightedMinKCutSets_le_one_of_verts_eq hn).trans hgn_pos
    have hk_lt : k < n := by omega
    obtain ⟨H', hverts', hedges', hinc', hcard_le⟩ :=
      H.strip_small_and_forced c (k := k) (by omega)
    have hn' : #H'.verts = n := hverts' ▸ hn
    have hc' : ∀ e ∈ H'.edges, 0 < c e := fun e he ↦ hc e (hedges' he)
    obtain ⟨P₀, hP₀⟩ := H'.exists_isOptKCutPartition c (k := k) (by omega) (by omega)
    by_cases hopt_le : H'.partitionCutVal c P₀ ≤ 0
    · exact hcard_le.trans
        ((card_weightedMinKCutSets_le_one_of_nonpos hc' hP₀ hopt_le).trans hgn_pos)
    push Not at hopt_le
    have hedges_ne : H'.edges.Nonempty := by
      by_contra hemp
      have hsub := H'.partitionCutEdges_subset_edges P₀
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.subset_empty] at hsub
      simp [partitionCutVal_def, hsub] at hopt_le
    let 𝓜 := H'.weightedMinKCutSets c k
    let W : ℝ := ∑ e ∈ H'.edges, c e
    let lam : ℝ := H'.partitionCutVal c P₀
    let g : ℕ := n.choose (k - 1) * (n - 1).choose (k - 1)
    have hpeel := singleton_peeling_sum_le (fun e he ↦ (hc' e he).le) hk (hn'.symm ▸ hk_lt) hP₀
    rw [hn'] at hpeel
    have hdenom_pos : 0 < (n.choose (k - 1) : ℝ) * (W - lam) :=
      (Finset.sum_pos (fun e he ↦ mul_pos (hc' e he)
        (Nat.cast_pos.mpr (Nat.choose_pos (hn' ▸ (hinc' e he).2)))) hedges_ne).trans_le hpeel
    have hcontract_bound : ∀ e ∈ H'.edges,
        n.choose (k - 1) * #(𝓜.filter (e ∉ ·)) ≤ g * (n - #(H'.inc e)).choose (k - 1) := by
      intro e he
      obtain ⟨h2, hr⟩ := hinc' e he; rw [hn'] at hr
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #(H'.inc e))
      obtain ⟨hcv, hfilt⟩ := contract_edge_filter_le (c := c) (k := k) he hv₀
      rw [hn'] at hcv
      have hr_le : #(H'.inc e) ≤ n := hn' ▸ Finset.card_le_card (H'.inc_subset_verts he)
      have hih := ih (n - #(H'.inc e) + 1) (by omega) _ hcv
        (fun f hf ↦ hc' f (by simpa using hf))
      have hstep : #(𝓜.filter (e ∉ ·)) ≤
          (n - 1).choose (k - 1) * (n - #(H'.inc e)).choose (k - 1) :=
        hfilt.trans (hih.trans (by
          rw [Nat.add_sub_cancel]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_choose (k - 1) (by omega))))
      exact (Nat.mul_le_mul_left _ hstep).trans_eq (Nat.mul_assoc _ _ _).symm
    have hdouble : (#𝓜 : ℝ) * (W - lam) =
        ∑ e ∈ H'.edges, c e * (#(𝓜.filter (e ∉ ·)) : ℝ) := by
      have hF_sdiff : ∀ F ∈ 𝓜, ∑ e ∈ H'.edges \ F, c e = W - lam := fun F hF ↦ by
        obtain ⟨P, hP, rfl⟩ := mem_weightedMinKCutSets_iff.mp hF
        have hval : H'.partitionCutVal c P = lam := le_antisymm (hP.2 P₀ hP₀.1) (hP₀.2 P hP.1)
        have hs := Finset.sum_sdiff (f := c) (H'.partitionCutEdges_subset_edges P)
        rw [← partitionCutVal_def, hval] at hs; dsimp only [W]; linarith
      calc (#𝓜 : ℝ) * (W - lam)
        _ = ∑ _F ∈ 𝓜, (W - lam) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ F ∈ 𝓜, ∑ e ∈ H'.edges \ F, c e := (Finset.sum_congr rfl hF_sdiff).symm
        _ = ∑ F ∈ 𝓜, ∑ e ∈ H'.edges, if e ∉ F then c e else 0 :=
            Finset.sum_congr rfl fun F _ ↦ by rw [Finset.sdiff_eq_filter, Finset.sum_filter]
        _ = ∑ e ∈ H'.edges, ∑ F ∈ 𝓜, if e ∉ F then c e else 0 := Finset.sum_comm
        _ = ∑ e ∈ H'.edges, c e * (#(𝓜.filter (e ∉ ·)) : ℝ) := Finset.sum_congr rfl fun e _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmul_ineq : (#𝓜 : ℝ) * ((n.choose (k - 1) : ℝ) * (W - lam)) ≤
        (g : ℝ) * ((n.choose (k - 1) : ℝ) * (W - lam)) := calc
      (#𝓜 : ℝ) * ((n.choose (k - 1) : ℝ) * (W - lam))
        = (n.choose (k - 1) : ℝ) * ((#𝓜 : ℝ) * (W - lam)) := by ring
      _ = ∑ e ∈ H'.edges, c e * (((n.choose (k - 1) * #(𝓜.filter (e ∉ ·)) : ℕ) : ℝ)) := by
          rw [hdouble, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      _ ≤ ∑ e ∈ H'.edges, c e * (((g * (n - #(H'.inc e)).choose (k - 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (hcontract_bound e he)) (hc' e he).le
      _ = (g : ℝ) * ∑ e ∈ H'.edges, c e * ((n - #(H'.inc e)).choose (k - 1) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      _ ≤ (g : ℝ) * ((n.choose (k - 1) : ℝ) * (W - lam)) :=
          mul_le_mul_of_nonneg_left hpeel (Nat.cast_nonneg g)
    exact hcard_le.trans (Nat.cast_le.mp (le_of_mul_le_mul_right hmul_ineq hdenom_pos))

/-- **Contraction counting bound (product-of-binomials form).** For every strictly positive real
edge-weight function `c` on `H` and every `k ≥ 2`, the number of minimum `k`-cut-sets of `(H, c)`
is at most `(#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1)`. -/
theorem card_weightedMinKCutSets_le_choose_mul (H : MultiHypergraph V E) {c : E → ℝ}
    (hc : ∀ e ∈ H.edges, 0 < c e) {k : ℕ} (hk : 2 ≤ k) :
    #(H.weightedMinKCutSets c k) ≤
      (#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1) :=
  card_weightedMinKCutSets_le_aux hk #H.verts H rfl hc

private lemma nat_choose_le_pow : ∀ m r : ℕ, m.choose r ≤ m ^ r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, r + 1 =>
    calc (m + 1).choose (r + 1)
      _ ≤ (m + 1).choose (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
      _ = (m + 1) * m.choose r := (Nat.add_one_mul_choose_eq m r).symm
      _ ≤ (m + 1) * m ^ r := Nat.mul_le_mul_left (m + 1) (nat_choose_le_pow m r)
      _ ≤ (m + 1) * (m + 1) ^ r :=
          Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) r)
      _ = (m + 1) ^ (r + 1) := (pow_succ' (m + 1) r).symm

/-- **Contraction counting bound (polynomial form).** For every strictly positive real edge-weight
function `c` on `H` and every `k ≥ 1`, `#(H.weightedMinKCutSets c k) ≤ (#H.verts) ^ (2 * k - 2)`.
-/
theorem card_weightedMinKCutSets_le_pow (H : MultiHypergraph V E) {c : E → ℝ}
    (hc : ∀ e ∈ H.edges, 0 < c e) {k : ℕ} (hk : 1 ≤ k) :
    #(H.weightedMinKCutSets c k) ≤ (#H.verts) ^ (2 * k - 2) := by
  by_cases hk2 : 2 ≤ k
  · calc #(H.weightedMinKCutSets c k)
      _ ≤ (#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1) :=
          H.card_weightedMinKCutSets_le_choose_mul hc hk2
      _ ≤ (#H.verts) ^ (k - 1) * (#H.verts - 1) ^ (k - 1) :=
          Nat.mul_le_mul (nat_choose_le_pow _ _) (nat_choose_le_pow _ _)
      _ ≤ (#H.verts) ^ (k - 1) * (#H.verts) ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = (#H.verts) ^ (2 * k - 2) := by rw [← pow_add]; congr 1; omega
  · obtain rfl : k = 1 := by omega
    simpa using H.card_weightedMinKCutSets_one c

/-- **Unit-weight contraction counting bound (product-of-binomials form).** For every `k ≥ 2`,
`#(H.minKCutSets k) ≤ (#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1)`. -/
theorem card_minKCutSets_le_choose_mul (H : MultiHypergraph V E) {k : ℕ} (hk : 2 ≤ k) :
    #(H.minKCutSets k) ≤ (#H.verts).choose (k - 1) * (#H.verts - 1).choose (k - 1) := by
  rw [H.minKCutSets_eq_weightedMinKCutSets_real k]
  exact H.card_weightedMinKCutSets_le_choose_mul (fun _ _ ↦ zero_lt_one) hk

/-- **Unit-weight contraction counting bound (polynomial form).** For every `k ≥ 1`,
`#(H.minKCutSets k) ≤ (#H.verts) ^ (2 * k - 2)`. -/
theorem card_minKCutSets_le_pow (H : MultiHypergraph V E) {k : ℕ} (hk : 1 ≤ k) :
    #(H.minKCutSets k) ≤ (#H.verts) ^ (2 * k - 2) := by
  rw [H.minKCutSets_eq_weightedMinKCutSets_real k]
  exact H.card_weightedMinKCutSets_le_pow (fun _ _ ↦ zero_lt_one) hk

end ContractionBound

/-! ### Concrete `[Nontrivial]` witnesses and sharpness of strict weight positivity -/

section Witnesses

/-- Concrete `3`-vertex triangle multi-hypergraph on `Fin 3` with edges `{0, 1}`, `{1, 2}`, and
`{0, 2}`. -/
def triangleThreeWitness : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma triangleThreeWitness_def :
    triangleThreeWitness.verts = Finset.univ ∧ triangleThreeWitness.edges = Finset.univ ∧
      triangleThreeWitness.inc 0 = {0, 1} ∧ triangleThreeWitness.inc 1 = {1, 2} ∧
      triangleThreeWitness.inc 2 = {0, 2} := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma mem_minKCutSets_two_fin_three_iff {E : Type*} (H : MultiHypergraph (Fin 3) E)
    (hverts : H.verts = Finset.univ) (F : Finset E) :
    F ∈ H.minKCutSets 2 ↔
      (F = H.cutEdges {0} ∨ F = H.cutEdges {1} ∨ F = H.cutEdges {2}) ∧
        #F ≤ #(H.cutEdges {0}) ∧ #F ≤ #(H.cutEdges {1}) ∧ #F ≤ #(H.cutEdges {2}) := by
  have hpart_cut : ∀ Q : Fin 2 → Finset (Fin 3), H.IsKPartition Q →
      ∃ x : Fin 3, H.partitionCutEdges Q = H.cutEdges {x} := fun Q hQ ↦ by
    obtain ⟨h0ne, _, hsub, _⟩ := isKPartition_two_iff.mp hQ
    rw [partitionCutEdges_two_eq_cutEdges hQ]
    have hlt : #(Q 0) < 3 := by simpa [hverts] using Finset.card_lt_card hsub
    have hge : 1 ≤ #(Q 0) := h0ne.card_pos
    by_cases hc1 : #(Q 0) = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1; exact ⟨x, hx ▸ rfl⟩
    · have hc2 : #(Finset.univ \ Q 0) = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc2
      exact ⟨x, by rw [← H.cutEdges_sdiff_verts (Q 0), hverts, hx]⟩
  let P_s : Fin 3 → Fin 2 → Finset (Fin 3) := fun x i ↦
    if i = 0 then {x} else Finset.univ \ {x}
  have hPs : ∀ x : Fin 3, H.IsKPartition (P_s x) ∧ H.partitionCutEdges (P_s x) = H.cutEdges {x} :=
    fun x ↦ by
      have hp : H.IsKPartition (P_s x) := by
        fin_cases x <;> exact isKPartition_two_iff.mpr
          ⟨by decide, by decide, hverts ▸ by decide, hverts ▸ by decide⟩
      exact ⟨hp, partitionCutEdges_two_eq_cutEdges hp⟩
  have hex_iff : (∃ x : Fin 3, F = H.cutEdges {x}) ↔
      F = H.cutEdges {0} ∨ F = H.cutEdges {1} ∨ F = H.cutEdges {2} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ h.elim (⟨0, ·⟩) fun h ↦ h.elim (⟨1, ·⟩) (⟨2, ·⟩)⟩
    fin_cases x
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hall_iff : (∀ y : Fin 3, #F ≤ #(H.cutEdges {y})) ↔
      #F ≤ #(H.cutEdges {0}) ∧ #F ≤ #(H.cutEdges {1}) ∧ #F ≤ #(H.cutEdges {2}) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ y ↦ by fin_cases y <;> assumption⟩
  rw [← hex_iff, ← hall_iff, mem_minKCutSets_iff, isMinKCutSet_iff]
  refine ⟨fun ⟨P, hP, hF⟩ ↦ ⟨hF ▸ hpart_cut P hP.1, fun y ↦ ?_⟩, fun ⟨⟨x, hFx⟩, hmin⟩ ↦ ?_⟩
  · have h := hP.2 (P_s y) (hPs y).1
    simpa [partitionCutVal_one_eq_partitionCutCard, partitionCutCard_def, ← hF, (hPs y).2] using h
  · refine ⟨P_s x, ⟨(hPs x).1, fun Q hQ ↦ ?_⟩, hFx.trans (hPs x).2.symm⟩
    obtain ⟨y, hy⟩ := hpart_cut Q hQ
    simpa [partitionCutVal_one_eq_partitionCutCard, partitionCutCard_def, (hPs x).2, ← hFx, hy]
      using hmin y

/-- The `3`-vertex path multi-hypergraph `pathThreeWitness` has `2` unit-weight minimum
`2`-cut-sets (`{0}` and `{1}`). -/
theorem card_minKCutSets_pathThreeWitness : #(pathThreeWitness.minKCutSets 2) = 2 := by
  obtain ⟨hverts, hedges, hinc0, hinc1⟩ := pathThreeWitness_def
  have hc0 : pathThreeWitness.cutEdges {0} = {0} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]] <;> decide
  have hc1 : pathThreeWitness.cutEdges {1} = {0, 1} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]] <;> decide
  have hc2 : pathThreeWitness.cutEdges {2} = {1} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]] <;> decide
  have heq : pathThreeWitness.minKCutSets 2 = {{0}, {1}} := by
    ext F
    rw [mem_minKCutSets_two_fin_three_iff pathThreeWitness hverts, hc0, hc1, hc2]
    constructor
    · rintro ⟨rfl | rfl | rfl, h0, _, _⟩ <;> [decide; (exfalso; revert h0; decide); decide]
    · intro hF; rcases Finset.mem_insert.mp hF with rfl | hF
      · exact ⟨Or.inl rfl, by decide, by decide, by decide⟩
      · rw [Finset.mem_singleton] at hF; subst hF
        exact ⟨Or.inr (Or.inr rfl), by decide, by decide, by decide⟩
  rw [heq]; decide

/-- The `3`-vertex triangle multi-hypergraph `triangleThreeWitness` has `3` unit-weight minimum
`2`-cut-sets (`{0, 2}`, `{0, 1}`, and `{1, 2}`). -/
theorem card_minKCutSets_triangleThreeWitness : #(triangleThreeWitness.minKCutSets 2) = 3 := by
  obtain ⟨hverts, hedges, hinc0, hinc1, hinc2⟩ := triangleThreeWitness_def
  have hc0 : triangleThreeWitness.cutEdges {0} = {0, 2} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]; rw [hinc2]] <;> decide
  have hc1 : triangleThreeWitness.cutEdges {1} = {0, 1} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]; rw [hinc2]] <;> decide
  have hc2 : triangleThreeWitness.cutEdges {2} = {1, 2} := by
    ext e; rw [mem_cutEdges_iff, hedges]
    fin_cases e <;> dsimp <;> [rw [hinc0]; rw [hinc1]; rw [hinc2]] <;> decide
  have heq : triangleThreeWitness.minKCutSets 2 = {{0, 2}, {0, 1}, {1, 2}} := by
    ext F
    rw [mem_minKCutSets_two_fin_three_iff triangleThreeWitness hverts, hc0, hc1, hc2]
    constructor
    · rintro ⟨rfl | rfl | rfl, _⟩ <;> decide
    · intro hF
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact ⟨Or.inl rfl, by decide, by decide, by decide⟩
      · rcases Finset.mem_insert.mp hF with rfl | hF
        · exact ⟨Or.inr (Or.inl rfl), by decide, by decide, by decide⟩
        · rw [Finset.mem_singleton] at hF; subst hF
          exact ⟨Or.inr (Or.inr rfl), by decide, by decide, by decide⟩
  rw [heq]; decide

/-- **Sharpness of strict edge-weight positivity `0 < c e`.** On the complete graph `K_7` viewed
as `(⊤ : SimpleGraph (Fin 7)).toMultiHypergraph` with nonnegative zero weights
`c := fun _ ↦ (0 : ℝ)`, the number of minimum `2`-cut-sets is at least `2 ^ 6 - 1 = 63`, strictly
exceeding `(#verts) ^ (2 * 2 - 2) = 7 ^ 2 = 49`. -/
theorem gt_pow_card_weightedMinKCutSets_zero_completeSeven :
    (#(⊤ : SimpleGraph (Fin 7)).toMultiHypergraph.verts) ^ (2 * 2 - 2) <
      #((⊤ : SimpleGraph (Fin 7)).toMultiHypergraph.weightedMinKCutSets (fun _ ↦ (0 : ℝ)) 2) := by
  let G : SimpleGraph (Fin 7) := ⊤
  let H := G.toMultiHypergraph
  let R : Finset (Fin 7) := Finset.univ.erase 0
  let 𝓕 : Finset (Finset (Fin 7)) := R.powerset.erase R
  let f : Finset (Fin 7) → Finset (Sym2 (Fin 7)) := fun U ↦ H.cutEdges (insert 0 U)
  have hf_mem : ∀ U ∈ 𝓕, f U ∈ H.weightedMinKCutSets (fun _ ↦ (0 : ℝ)) 2 := fun U hU ↦ by
    obtain ⟨hU_ne, hU_sub⟩ := Finset.mem_erase.mp hU
    obtain ⟨v, hvR, hvU⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hU_sub, hU_ne⟩)
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hvR
    have hv_not : v ∉ insert 0 U := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | h <;> contradiction
    let PU : Fin 2 → Finset (Fin 7) := fun i ↦
      if i = 0 then insert 0 U else Finset.univ \ insert 0 U
    have hPU : H.IsKPartition PU := by
      rw [isKPartition_two_iff, SimpleGraph.toMultiHypergraph_verts]
      exact ⟨Finset.insert_nonempty 0 U, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩⟩,
        (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
          ⟨v, Finset.mem_univ v, hv_not⟩, rfl⟩
    exact mem_weightedMinKCutSets_iff.mpr
      ⟨PU, ⟨hPU, fun _ _ ↦ by simp [partitionCutVal_def]⟩,
        (partitionCutEdges_two_eq_cutEdges hPU).symm⟩
  have hf_mem_edge : ∀ (U : Finset (Fin 7)) {v : Fin 7}, v ≠ 0 →
      (s(0, v) ∈ f U ↔ v ∉ U) := fun U v hv0 ↦ by
    have he : s(0, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hv0.symm
    have hinc : H.inc s(0, v) = (s(0, v)).toFinset := SimpleGraph.toMultiHypergraph_inc_of_mem G he
    dsimp only [f]
    rw [mem_cutEdges_iff, show H.edges = G.edgeFinset from SimpleGraph.toMultiHypergraph_edges G]
    refine ⟨fun ⟨_, _, w, hw, hw_not⟩ hvU ↦ ?_, fun hvU ↦ ⟨he, ⟨0, ?_, Finset.mem_insert_self 0 U⟩,
      ⟨v, ?_, fun h ↦ by rcases Finset.mem_insert.mp h with rfl | h <;> contradiction⟩⟩⟩
    · rw [hinc, Sym2.mem_toFinset, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hw_not (Finset.mem_insert_self 0 U)
      · exact hw_not (Finset.mem_insert_of_mem hvU)
    · rw [hinc, Sym2.mem_toFinset]; exact Sym2.mem_mk_left 0 v
    · rw [hinc, Sym2.mem_toFinset]; exact Sym2.mem_mk_right 0 v
  have hf_inj : Set.InjOn f ↑𝓕 := fun U₁ h₁ U₂ h₂ heq ↦ by
    have h₁_sub := Finset.mem_powerset.mp (Finset.mem_erase.mp h₁).2
    have h₂_sub := Finset.mem_powerset.mp (Finset.mem_erase.mp h₂).2
    ext x; by_cases hx0 : x = 0
    · subst hx0
      exact iff_of_false (fun h ↦ Finset.notMem_erase 0 Finset.univ (h₁_sub h))
        (fun h ↦ Finset.notMem_erase 0 Finset.univ (h₂_sub h))
    · rw [← not_iff_not, ← hf_mem_edge U₁ hx0, ← hf_mem_edge U₂ hx0, heq]
  have hle_card : #𝓕 ≤ #(H.weightedMinKCutSets (fun _ ↦ (0 : ℝ)) 2) :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hcard_F : #𝓕 = 63 := by
    have hcard_R : #R = 6 := by decide
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
      Finset.card_powerset, hcard_R]; decide
  have hcard_pow : (#H.verts) ^ (2 * 2 - 2) = 49 := by
    rw [SimpleGraph.toMultiHypergraph_verts, Finset.card_univ, Fintype.card_fin]; decide
  dsimp only [H, G] at hle_card hcard_pow
  omega

end Witnesses

end MultiHypergraph
