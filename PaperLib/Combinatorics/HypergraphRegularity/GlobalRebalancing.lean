/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.RefiningBase
import PaperLib.Combinatorics.HypergraphRegularity.AddressPartition
import PaperLib.Combinatorics.HypergraphRegularity.AddressSpace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Color Rebalancing for Energy-Stable Polyadic Pairs

This module provides the local-to-global rebalancing machinery that turns an energy-stable pair of
exact-equitable partition families `(P, P')` (`P'.Refines P`) into a perfectly `ε_P`-regular
partition `G` approximating `H` in `L¹` while preserving exact `Q.parts k` and non-crossing
containment.

## Main declarations

* `TauCeti.exists_local_rebalance_on_subpolyad`: rebalances colors inside a single fine sub-polyad
  `Qhat` of a coarse polyad `Phat` (splitting cleanly into crossing and non-crossing cases).
* `TauCeti.exists_global_rebalance_of_stable_pair`: glues all local rebalancings via
  `isPolyadRegular_of_exact_glue` and bounds total edit distance via
  `weighted_l1_of_partial_refines`.
-/

open Finset
open scoped symmDiff

namespace TauCeti

open PartitePartitionFamily

section LocalRebalancing

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma colorDensity_eq_div {α : Type*} {q : ℕ}
    (χ : α → Fin q) (B : Finset α) (b : Fin q) :
    colorDensity χ B b = (#(B.filter fun x ↦ χ x = b) : ℝ) / (#B : ℝ) := rfl

private def LocalRebalanceSpec {k s : ℕ} {aQ aP aP' : ℕ → ℕ}
    (o : ℕ) (ε_D δ' : ℝ)
    (Q : PartitePartitionFamily (k + 1) aQ V)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (Phat Qhat : Finset (Finset V)) : Prop :=
  let KP := crossCliquesOf P.cluster (k - 1) k Phat
  let KQ := crossCliquesOf P'.cluster (k - 1) k Qhat
  let ε_loc := (9 * (s : ℝ) + 3) * δ' + 9 * ε_D
  ∃ G_loc : Fin s → Finset (Finset V),
    (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
    univ.biUnion G_loc = KQ ∧
    (∀ b : Fin s, IsPolyadRegular P'.finpartition k ε_loc (colorDensity χ KP b) 1
      (G_loc b) Qhat) ∧
    (∀ b : Fin s, (∀ C ∈ Q.parts k, H b ⊆ C → G_loc b ⊆ C) ∧
      (H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k →
        G_loc b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)) ∧
    ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
        (KQ.filter fun e ↦ χ e = b) Qhat) →
      (∑ b : Fin s, (#(G_loc b ∆ (H b ∩ KQ)) : ℝ)) ≤
        ((∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b|) +
          6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#KQ : ℝ))

/-- Crossing case of local rebalancing: `K_P(Phat)` meets `crossEdgesOf Q.cluster k`, hence lies
inside a unique `Q`-polyad `Qhat₀` partitioned by `aQ k` cells `D_of i ∈ Q.parts k`. -/
private theorem exists_local_rebalance_crossing {k o s : ℕ} {aQ aP aP' : ℕ → ℕ}
    {μ ε_D δ' c_lo C_hi : ℝ}
    (hk : 2 ≤ k)
    (Q : PartitePartitionFamily (k + 1) aQ V) (φQ : Q.Labelling)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (hQ_eq : Q.IsExactEquitable (1 / (aQ 1 : ℝ)) μ) (hQ_bd : Q.IsBounded o)
    (hPQ : P.Refines (Q.truncate hk)) (hP'P : P'.Refines P)
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hH_ref : ∀ b : Fin s, (∃ C ∈ Q.parts k, H b ⊆ C) ∨
      H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)
    (hχ : ∀ e ∈ (univ : Finset V).powersetCard k, ∀ b : Fin s, e ∈ H b ↔ χ e = b)
    {Phat Qhat : Finset (Finset V)}
    (hPhat : Phat ∈ P.polyads (k - 1)) (hQhat : Qhat ∈ P'.polyads (k - 1))
    (hsub_KP : crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat)
    (hhit : (crossCliquesOf P.cluster (k - 1) k Phat ∩ crossEdgesOf Q.cluster k).Nonempty)
    (hc_lo : 0 < c_lo)
    (hKP_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ))
    (hKQ_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ))
    (hQ0_hi : ∀ Qhat₀ ∈ Q.polyads (k - 1),
      (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ) ≤ C_hi * (Fintype.card V : ℝ) ^ k)
    (hn_pos : 0 < Fintype.card V)
    (hεD0 : 0 < ε_D) (hδ'0 : 0 < δ')
    (hμε : μ ≤ ε_D) (hμ_ratio : μ * C_hi ≤ ε_D * c_lo)
    (hεD_o : 2 * (o : ℝ) * ε_D < 1)
    (hε_tot_rebal : 3 * (s : ℝ) * δ' + 2 * ε_D ≤ 1)
    (hε_tot_dir : 3 * ε_D ≤ 1)
    (hcard_rebal : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k))
    (hcard_dir : (1 : ℝ) + (s : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k)) :
    LocalRebalanceSpec o ε_D δ' Q P P' H χ Phat Qhat := by
  classical
  dsimp only [LocalRebalanceSpec]
  set Ω := (univ : Finset V).powersetCard k
  set KP := crossCliquesOf P.cluster (k - 1) k Phat
  set KQ := crossCliquesOf P'.cluster (k - 1) k Qhat
  set ε_loc : ℝ := (9 * (s : ℝ) + 3) * δ' + 9 * ε_D
  have hk_mem : k ∈ Icc 2 k := mem_Icc.mpr ⟨hk, le_rfl⟩
  have hk1_Q : k - 1 ∈ Icc 1 (k + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hk1_P : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hKP_sub_Ω : KP ⊆ Ω := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
  have hKQ_sub_Ω : KQ ⊆ Ω := hsub_KP.trans hKP_sub_Ω
  have hKP_posR : (0 : ℝ) < (#KP : ℝ) := lt_of_lt_of_le (by positivity) hKP_lo
  have hKQ_posR : (0 : ℝ) < (#KQ : ℝ) := lt_of_lt_of_le (by positivity) hKQ_lo
  have hKP_pos : 0 < #KP := Nat.cast_pos.mp hKP_posR
  have hKQ_pos : 0 < #KQ := Nat.cast_pos.mp hKQ_posR
  have hKP_supp : polyadSupportedCliques P.finpartition k Phat = KP :=
    P.polyadSupportedCliques_finpartition k Phat
  have hKQ_supp : polyadSupportedCliques P'.finpartition k Qhat = KQ :=
    P'.polyadSupportedCliques_finpartition k Qhat
  have hQhat_card : (#Qhat : ℝ) ≤ (Fintype.card V : ℝ) ^ (k - 1) := by
    exact_mod_cast P'.card_polyad_le_pow hk1_P hQhat
  have hH_filter : ∀ {B : Finset (Finset V)}, B ⊆ Ω → ∀ b : Fin s,
      H b ∩ B = B.filter fun e ↦ χ e = b := fun hB b ↦ by
    ext e; simp only [mem_inter, mem_filter]
    exact ⟨fun ⟨heH, heB⟩ ↦ ⟨heB, (hχ e (hB heB) b).mp heH⟩,
      fun ⟨heB, hce⟩ ↦ ⟨(hχ e (hB heB) b).mpr hce, heB⟩⟩
  have hP'Q : P'.Refines (Q.truncate hk) := hP'P.trans hPQ
  have hQtr_fin : (Q.truncate hk).finpartition = Q.finpartition := Q.truncate_finpartition hk
  have hP_le_Q : P.finpartition ≤ Q.finpartition := hQtr_fin ▸ hPQ.finpartition_le
  have hP'_le_Q : P'.finpartition ≤ Q.finpartition := hQtr_fin ▸ hP'Q.finpartition_le
  have hhit_tr : (KP ∩ crossEdgesOf (Q.truncate hk).cluster k).Nonempty := by
    simpa only [Q.truncate_cluster hk] using hhit
  obtain ⟨B₀, hB₀, hKP_sub_B₀⟩ := P.polyadBlocks_refines_of_refines hPQ
    (P.polyadBlocks_def ▸ mem_image_of_mem _ hPhat) hhit_tr
  rw [(Q.truncate hk).polyadBlocks_def] at hB₀
  rcases mem_image.mp hB₀ with ⟨Qhat₀, hQhat₀_tr, rfl⟩
  have hQhat₀ : Qhat₀ ∈ Q.polyads (k - 1) := by rwa [Q.truncate_polyads hk hk1_P] at hQhat₀_tr
  have hKP_sub_Q0 : KP ⊆ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := by
    simpa only [Q.truncate_cluster hk] using hKP_sub_B₀
  have hKQ_sub_Q0 : KQ ⊆ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := hsub_KP.trans hKP_sub_Q0
  have hPhat_sub_Q0 : Phat ⊆ Qhat₀ :=
    (polyad_exact_partition_of_refines hPQ hk_mem hQhat₀_tr).2.2.1 Phat
      (mem_filter.mpr ⟨hPhat, hKP_sub_B₀⟩) (card_pos.mp hKP_pos)
  have hQhat_sub_Q0 : Qhat ⊆ Qhat₀ :=
    (polyad_exact_partition_of_refines hP'Q hk_mem hQhat₀_tr).2.2.1 Qhat
      (mem_filter.mpr ⟨hQhat, hsub_KP.trans hKP_sub_B₀⟩) (card_pos.mp hKQ_pos)
  obtain ⟨x₀, hx₀, hQhat₀_eq⟩ := (φQ.polyadOfAddress_bijOn hk1_Q).surjOn (mem_coe.mpr hQhat₀)
  have haQk_le : aQ k ≤ o := Q.isBounded_iff.mp hQ_bd k (mem_Icc.mpr ⟨by omega, by omega⟩)
  have haQk_pos : 1 ≤ aQ k := by
    by_contra h0; push Not at h0
    have ha0 : aQ k = 0 := by omega
    have hcov0 := φQ.cellOfAddress_refines_polyadOfAddress (by omega : 1 ≤ k - 1)
      (by omega : k - 1 + 1 ≤ k + 1 - 1) x₀
    rw [hk_sub, ha0, range_zero, biUnion_empty] at hcov0
    have hK0_eq : crossCliquesOf Q.cluster (k - 1) k Qhat₀ = ∅ := hQhat₀_eq ▸ hcov0.symm
    have hKP_e : KP = ∅ := subset_empty.mp (hK0_eq ▸ hKP_sub_Q0)
    rw [hKP_e, card_empty] at hKP_pos; omega
  let D_of : Fin (aQ k) → Finset (Finset V) := fun i ↦ φQ.cellOfAddress (k - 1) x₀ i.1
  have hD_mem : ∀ i : Fin (aQ k), D_of i ∈ Q.parts k := fun i ↦ by
    have hbij := φQ.cellOfAddress_bijOn (by omega : 1 ≤ k - 1)
      (by omega : k - 1 + 1 ≤ k + 1 - 1)
    have hi_r : i.1 ∈ range (aQ (k - 1 + 1)) := mem_range.mpr (hk_sub.symm ▸ i.2)
    have hmap := hbij.mapsTo (Set.mk_mem_prod hx₀ (mem_coe.mpr hi_r))
    simpa only [hk_sub, mem_coe] using hmap
  have hD_disj : Pairwise fun i j : Fin (aQ k) ↦ Disjoint (D_of i) (D_of j) := fun i j hne ↦ by
    have hbij := φQ.cellOfAddress_bijOn (by omega : 1 ≤ k - 1)
      (by omega : k - 1 + 1 ≤ k + 1 - 1)
    have hDne : D_of i ≠ D_of j := fun hEq ↦ by
      have hi_r : i.1 ∈ range (aQ (k - 1 + 1)) := mem_range.mpr (hk_sub.symm ▸ i.2)
      have hj_r : j.1 ∈ range (aQ (k - 1 + 1)) := mem_range.mpr (hk_sub.symm ▸ j.2)
      have hinj := hbij.injOn (Set.mk_mem_prod hx₀ (mem_coe.mpr hi_r))
        (Set.mk_mem_prod hx₀ (mem_coe.mpr hj_r)) hEq
      exact hne (Fin.ext (congrArg Prod.snd hinj))
    exact Q.parts_disjoint k (mem_Icc.mpr ⟨hk, by omega⟩) (hD_mem i) (hD_mem j) hDne
  have hD_cov : univ.biUnion D_of = crossCliquesOf Q.cluster (k - 1) k Qhat₀ := by
    have hcov := φQ.cellOfAddress_refines_polyadOfAddress (by omega : 1 ≤ k - 1)
      (by omega : k - 1 + 1 ≤ k + 1 - 1) x₀
    rw [hk_sub, hQhat₀_eq] at hcov
    rw [← hcov]; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_range, D_of]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨c, hc, hce⟩ ↦ ⟨⟨c, hc⟩, hce⟩⟩
  have hD_sub_Q0 : ∀ i : Fin (aQ k), D_of i ⊆ crossCliquesOf Q.cluster (k - 1) k Qhat₀ :=
    fun i ↦ hD_cov ▸ subset_biUnion_of_mem D_of (mem_univ i)
  have hD_regQ0 : ∀ i : Fin (aQ k),
      IsPolyadRegular Q.finpartition k μ (1 / (aQ k : ℝ)) 1 (D_of i) Qhat₀ := fun i ↦
    (Q.isExactEquitable_iff.mp hQ_eq).2.2 k (mem_Icc.mpr ⟨hk, by omega⟩) Qhat₀ hQhat₀
      (D_of i) (hD_mem i) (hD_sub_Q0 i)
  have hμ0_nonneg : 0 ≤ μ := by
    by_contra hlt; push Not at hlt
    have h1' := (hD_regQ0 ⟨0, haQk_pos⟩).abs_density_sub_le
      (by rw [Q.polyadSupportedCliques_finpartition k Qhat₀]
          exact (card_pos.mp hKP_pos).mono hKP_sub_Q0) (by linarith)
    linarith [abs_nonneg ((#(D_of ⟨0, haQk_pos⟩ ∩
        polyadSupportedCliques Q.finpartition k Qhat₀) : ℝ) /
      (#(polyadSupportedCliques Q.finpartition k Qhat₀) : ℝ) - 1 / (aQ k : ℝ))]
  have hratio_P : μ * (#(polyadSupportedCliques Q.finpartition k Qhat₀) : ℝ) ≤
      ε_D * (#(polyadSupportedCliques P.finpartition k Phat) : ℝ) := by
    rw [Q.polyadSupportedCliques_finpartition k Qhat₀, hKP_supp]
    calc μ * (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ)
        ≤ μ * (C_hi * (Fintype.card V : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hQ0_hi Qhat₀ hQhat₀) hμ0_nonneg
      _ = (μ * C_hi) * (Fintype.card V : ℝ) ^ k := by ring
      _ ≤ (ε_D * c_lo) * (Fintype.card V : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hμ_ratio (by positivity)
      _ = ε_D * (c_lo * (Fintype.card V : ℝ) ^ k) := by ring
      _ ≤ ε_D * (#KP : ℝ) := mul_le_mul_of_nonneg_left hKP_lo hεD0.le
  have hratio_Q : μ * (#(polyadSupportedCliques Q.finpartition k Qhat₀) : ℝ) ≤
      ε_D * (#(polyadSupportedCliques P'.finpartition k Qhat) : ℝ) := by
    rw [Q.polyadSupportedCliques_finpartition k Qhat₀, hKQ_supp]
    calc μ * (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ)
        ≤ μ * (C_hi * (Fintype.card V : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hQ0_hi Qhat₀ hQhat₀) hμ0_nonneg
      _ = (μ * C_hi) * (Fintype.card V : ℝ) ^ k := by ring
      _ ≤ (ε_D * c_lo) * (Fintype.card V : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hμ_ratio (by positivity)
      _ = ε_D * (c_lo * (Fintype.card V : ℝ) ^ k) := by ring
      _ ≤ ε_D * (#KQ : ℝ) := mul_le_mul_of_nonneg_left hKQ_lo hεD0.le
  have hD_regP : ∀ i : Fin (aQ k),
      IsPolyadRegular P.finpartition k ε_D (1 / (aQ k : ℝ)) 1 (D_of i) Phat := fun i ↦
    isPolyadRegular_of_subpolyad hP_le_Q hPhat_sub_Q0
      (by rw [hKP_supp, Q.polyadSupportedCliques_finpartition k Qhat₀]; exact hKP_sub_Q0)
      (hD_regQ0 i) hμε hratio_P
  have hD_regP' : ∀ i : Fin (aQ k),
      IsPolyadRegular P'.finpartition k ε_D (1 / (aQ k : ℝ)) 1 (D_of i) Qhat := fun i ↦
    isPolyadRegular_of_subpolyad hP'_le_Q hQhat_sub_Q0
      (by rw [hKQ_supp, Q.polyadSupportedCliques_finpartition k Qhat₀]; exact hKQ_sub_Q0)
      (hD_regQ0 i) hμε hratio_Q
  let B_of : Fin (aQ k) → Finset (Fin s) := fun i ↦
    univ.filter fun b : Fin s ↦ (H b).Nonempty ∧ H b ⊆ D_of i
  have hB_disj : Pairwise fun i j : Fin (aQ k) ↦ Disjoint (B_of i) (B_of j) :=
    fun i j hne ↦ Finset.disjoint_left.mpr fun b hbi hbj ↦ by
      obtain ⟨e, he⟩ := (mem_filter.mp hbi).2.1
      exact Finset.disjoint_left.mp (hD_disj hne) ((mem_filter.mp hbi).2.2 he)
        ((mem_filter.mp hbj).2.2 he)
  have hB_cov : ∀ {X : Finset (Finset V)}, X ⊆ Ω → ∀ i : Fin (aQ k),
      (B_of i).biUnion (fun b ↦ H b ∩ X) = D_of i ∩ X := fun hX i ↦ by
    ext e; simp only [mem_biUnion, mem_inter, B_of, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨b, ⟨_, hsub⟩, heH, heX⟩ ↦ ⟨hsub heH, heX⟩, fun ⟨heD, heX⟩ ↦ ?_⟩
    have heH : e ∈ H (χ e) := (hχ e (hX heX) (χ e)).mpr rfl
    have hD_cross : e ∈ crossEdgesOf Q.cluster k := (mem_crossCliquesOf.mp (hD_sub_Q0 i heD)).1
    rcases hH_ref (χ e) with ⟨C, hC, hsubC⟩ | hnon
    · have hEq : C = D_of i := by_contra fun hne ↦
        Finset.disjoint_left.mp (Q.parts_disjoint k (mem_Icc.mpr ⟨hk, by omega⟩) hC (hD_mem i)
          hne) (hsubC heH) heD
      exact ⟨χ e, ⟨⟨e, heH⟩, hEq ▸ hsubC⟩, heH, heX⟩
    · exact absurd hD_cross (mem_sdiff.mp (hnon heH)).2
  have hB_ne : ∀ i : Fin (aQ k), (B_of i).Nonempty := fun i ↦ by
    have habs := (hD_regP' i).abs_density_sub_le (by rw [hKQ_supp]; exact card_pos.mp hKQ_pos)
      (by linarith)
    rw [hKQ_supp] at habs
    have hinv : ε_D < 1 / (aQ k : ℝ) := by
      have ha_le : (aQ k : ℝ) ≤ (o : ℝ) := by exact_mod_cast haQk_le
      have ha_pos : (0 : ℝ) < (aQ k : ℝ) := Nat.cast_pos.mpr haQk_pos
      rw [lt_div_iff₀ ha_pos]; nlinarith
    have hpos_num : (0 : ℝ) < (#(D_of i ∩ KQ) : ℝ) / (#KQ : ℝ) := by linarith [(abs_le.mp habs).1]
    have hne_DK : (D_of i ∩ KQ).Nonempty := card_pos.mp (by
      by_contra h0; push Not at h0
      rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_div] at hpos_num
      exact lt_irrefl _ hpos_num)
    rw [← hB_cov hKQ_sub_Ω i] at hne_DK
    obtain ⟨e, he⟩ := hne_DK; rcases mem_biUnion.mp he with ⟨b, hb, _⟩; exact ⟨b, hb⟩
  have hsum_dP : ∀ i : Fin (aQ k),
      (∑ b ∈ B_of i, colorDensity χ KP b) = (#(D_of i ∩ KP) : ℝ) / (#KP : ℝ) := fun i ↦ by
    simp only [colorDensity_eq_div, ← sum_div, ← Nat.cast_sum]
    congr 2
    have hEq : ∑ b ∈ B_of i, #(KP.filter fun e ↦ χ e = b) = ∑ b ∈ B_of i, #(H b ∩ KP) :=
      sum_congr rfl fun b _ ↦ by rw [hH_filter hKP_sub_Ω b]
    rw [hEq, ← card_biUnion (fun a _ b _ hne ↦ (hH_disj hne).mono inter_subset_left
      inter_subset_left), hB_cov hKP_sub_Ω i]
  have hsum_close_1a : ∀ i : Fin (aQ k),
      |1 / (aQ k : ℝ) - ∑ b ∈ B_of i, colorDensity χ KP b| ≤ ε_D := fun i ↦ by
    rw [hsum_dP i, abs_sub_comm]
    have habs := (hD_regP i).abs_density_sub_le (by rw [hKP_supp]; exact card_pos.mp hKP_pos)
      (by linarith)
    rwa [hKP_supp] at habs
  have hsum_close_Q : ∀ i : Fin (aQ k),
      |(#(D_of i ∩ KQ) : ℝ) / (#KQ : ℝ) - ∑ b ∈ B_of i, colorDensity χ KP b| ≤ 2 * ε_D :=
    fun i ↦ by
      have h1 := (hD_regP' i).abs_density_sub_le (by rw [hKQ_supp]; exact card_pos.mp hKQ_pos)
        (by linarith)
      rw [hKQ_supp] at h1
      have h2 := hsum_close_1a i
      have htri := abs_sub_le ((#(D_of i ∩ KQ) : ℝ) / (#KQ : ℝ)) (1 / (aQ k : ℝ))
        (∑ b ∈ B_of i, colorDensity χ KP b)
      linarith
  have hcell_exists : ∀ i : Fin (aQ k), ∃ g : Fin s → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (g a) (g b)) ∧
      (B_of i).biUnion g = D_of i ∩ KQ ∧
      (∀ b, b ∉ B_of i → g b = ∅) ∧
      (∀ b ∈ B_of i, IsPolyadRegular P'.finpartition k ε_loc (colorDensity χ KP b) 1 (g b)
        Qhat) ∧
      ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          (KQ.filter fun e ↦ χ e = b) Qhat) →
        (∑ b ∈ B_of i, (#(g b ∆ (H b ∩ KQ)) : ℝ)) ≤
          ((∑ b ∈ B_of i, |colorDensity χ KP b - colorDensity χ KQ b|) +
            6 * (#(B_of i) : ℝ) * δ' + 4 * ε_D) * (#KQ : ℝ)) := fun i ↦ by
    have hB_le_s : #(B_of i) ≤ s := (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hB_le_sR : (#(B_of i) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hB_le_s
    by_cases hreg_all : ∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
        (KQ.filter fun e ↦ χ e = b) Qhat
    · obtain ⟨g, hg_disj, hg_cov, hg_out, hg_reg, hg_ed⟩ :=
        exists_polyad_color_rebalance (P₁ := P'.finpartition) (j := k) (G := Qhat) (D := D_of i)
          (H := H) (B := B_of i) (δ' := δ') (η_sum := 2 * ε_D) (d_new := colorDensity χ KP)
          (hB_ne i) (fun a _ b _ hne ↦ hH_disj hne)
          (by rw [hKQ_supp]; exact hB_cov hKQ_sub_Ω i)
          (by rw [hKQ_supp]; exact hKQ_pos) hδ'0 (by linarith) (by nlinarith)
          (fun b _ ↦ by
            have hr := isPolyadSelfRegular_iff.mp (hreg_all b)
            rw [hKQ_supp] at hr ⊢
            have hEq_f : (KQ.filter fun e ↦ χ e = b) ∩ KQ = H b ∩ KQ := by
              rw [inter_eq_left.mpr (filter_subset _ _), hH_filter hKQ_sub_Ω b]
            rw [hEq_f] at hr
            exact (isPolyadRegular_congr_inter (by rw [hKQ_supp]; exact hEq_f)).mp hr)
          (fun b _ ↦ colorDensity_nonneg χ KP b)
          (by rw [hKQ_supp]; exact hsum_close_Q i)
          (by
            rw [hKQ_supp]
            have h1 : ((#(B_of i) + 2 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right hB_le_s 2
            have h2 : (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k) ≤
                (3 / 2 : ℝ) * δ' ^ 3 * (#KQ : ℝ) :=
              mul_le_mul_of_nonneg_left hKQ_lo (by positivity)
            linarith)
      refine ⟨g, hg_disj, by rwa [hKQ_supp] at hg_cov, hg_out, fun b hb ↦
        (hg_reg b hb).mono_delta (by simp only [ε_loc]; nlinarith), fun _ ↦ ?_⟩
      rw [hKQ_supp] at hg_ed
      have hd_eq : ∀ b : Fin s,
          (#(H b ∩ KQ) : ℝ) / (#KQ : ℝ) = colorDensity χ KQ b := fun b ↦ by
        rw [hH_filter hKQ_sub_Ω b]; rfl
      simp only [hd_eq] at hg_ed
      have h4 : 2 * (2 * ε_D) = 4 * ε_D := by ring
      rwa [h4] at hg_ed
    · obtain ⟨g, hg_disj, hg_cov, hg_out, hg_reg⟩ :=
        exists_polyad_color_direct_slice (P₁ := P'.finpartition) (j := k) (G := Qhat)
          (D := D_of i) (B := B_of i) (ε_D := ε_D) (d_D := 1 / (aQ k : ℝ)) (η_sum := ε_D)
          (d_new := colorDensity χ KP) (hB_ne i) (hD_regP' i) hεD0 hεD0.le (by linarith)
          (fun b _ ↦ colorDensity_nonneg χ KP b) (hsum_close_1a i)
          (by
            rw [hKQ_supp]
            have hpow : ε_D ^ 3 ≤ (ε_D + ε_D) ^ 3 := pow_le_pow_left₀ hεD0.le (by linarith) 3
            have h2 : (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k) ≤
                (3 / 2 : ℝ) * (ε_D + ε_D) ^ 3 * (#KQ : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hKQ_lo
                (by positivity) (by positivity)
            linarith)
      exact ⟨g, hg_disj, by rwa [hKQ_supp] at hg_cov, hg_out, fun b hb ↦
        (hg_reg b hb).mono_delta (by simp only [ε_loc]; nlinarith),
        fun h ↦ absurd h hreg_all⟩
  let g_of : Fin (aQ k) → Fin s → Finset (Finset V) := fun i ↦ (hcell_exists i).choose
  have hg_spec : ∀ i : Fin (aQ k),
      (Pairwise fun a b ↦ Disjoint (g_of i a) (g_of i b)) ∧
      (B_of i).biUnion (g_of i) = D_of i ∩ KQ ∧
      (∀ b, b ∉ B_of i → g_of i b = ∅) ∧
      (∀ b ∈ B_of i, IsPolyadRegular P'.finpartition k ε_loc (colorDensity χ KP b) 1
        (g_of i b) Qhat) ∧
      ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          (KQ.filter fun e ↦ χ e = b) Qhat) →
        (∑ b ∈ B_of i, (#(g_of i b ∆ (H b ∩ KQ)) : ℝ)) ≤
          ((∑ b ∈ B_of i, |colorDensity χ KP b - colorDensity χ KQ b|) +
            6 * (#(B_of i) : ℝ) * δ' + 4 * ε_D) * (#KQ : ℝ)) :=
    fun i ↦ (hcell_exists i).choose_spec
  have hg_sub_D : ∀ i b, g_of i b ⊆ D_of i ∩ KQ := fun i b ↦ by
    by_cases hb : b ∈ B_of i
    · exact (hg_spec i).2.1 ▸ subset_biUnion_of_mem (g_of i) hb
    · rw [(hg_spec i).2.2.1 b hb]; exact empty_subset _
  let G_loc : Fin s → Finset (Finset V) := fun b ↦ univ.biUnion fun i ↦ g_of i b
  have hG_at_B : ∀ i, ∀ b ∈ B_of i, G_loc b = g_of i b := fun i b hb ↦ by
    ext e; simp only [G_loc, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨j, he⟩ ↦ ?_, fun he ↦ ⟨i, he⟩⟩
    by_cases hij : j = i
    · exact hij ▸ he
    · have hnot : b ∉ B_of j := Finset.disjoint_left.mp (hB_disj (Ne.symm hij)) hb
      rw [(hg_spec j).2.2.1 b hnot] at he; exact absurd he (notMem_empty e)
  have hG_outside : ∀ b, (∀ i, b ∉ B_of i) → G_loc b = ∅ := fun b hall ↦ by
    ext e; simp only [G_loc, mem_biUnion, mem_univ, true_and, notMem_empty, iff_false, not_exists]
    intro i; rw [(hg_spec i).2.2.1 b (hall i)]; exact notMem_empty e
  refine ⟨G_loc, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine Finset.disjoint_left.mpr fun e ha hb ↦ ?_
    rcases mem_biUnion.mp ha with ⟨i, _, hai⟩; rcases mem_biUnion.mp hb with ⟨j, _, hbj⟩
    by_cases hij : i = j
    · subst hij; exact Finset.disjoint_left.mp ((hg_spec i).1 hab) hai hbj
    · exact Finset.disjoint_left.mp (hD_disj hij) (mem_inter.mp (hg_sub_D i a hai)).1
        (mem_inter.mp (hg_sub_D j b hbj)).1
  · ext e; simp only [G_loc, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨b, i, he⟩ ↦ (mem_inter.mp (hg_sub_D i b he)).2, fun heKQ ↦ ?_⟩
    have heQ0 : e ∈ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := hKQ_sub_Q0 heKQ
    rw [← hD_cov] at heQ0; rcases mem_biUnion.mp heQ0 with ⟨i, _, heD⟩
    have heDK : e ∈ (B_of i).biUnion (g_of i) := (hg_spec i).2.1.symm ▸ mem_inter.mpr ⟨heD, heKQ⟩
    rcases mem_biUnion.mp heDK with ⟨b, _, heb⟩; exact ⟨b, i, heb⟩
  · intro b
    by_cases hex : ∃ i, b ∈ B_of i
    · obtain ⟨i, hi⟩ := hex; rw [hG_at_B i b hi]; exact (hg_spec i).2.2.2.1 b hi
    · push Not at hex; rw [hG_outside b hex]
      have hKP_b0 : KP.filter (fun e ↦ χ e = b) = ∅ := by
        rw [← hH_filter hKP_sub_Ω b, eq_empty_iff_forall_notMem]
        intro e he
        have heQ0 : e ∈ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := hKP_sub_Q0 (mem_inter.mp he).2
        rw [← hD_cov] at heQ0; rcases mem_biUnion.mp heQ0 with ⟨i, _, heD⟩
        have hebi : e ∈ (B_of i).biUnion (fun c ↦ H c ∩ KP) :=
          (hB_cov hKP_sub_Ω i).symm ▸ mem_inter.mpr ⟨heD, (mem_inter.mp he).2⟩
        rcases mem_biUnion.mp hebi with ⟨c, hc, heHc⟩
        have hbc : b = c := by_contra fun hne ↦
          Finset.disjoint_left.mp (hH_disj hne) (mem_inter.mp he).1 (mem_inter.mp heHc).1
        exact hex i (hbc ▸ hc)
      have hd0 : colorDensity χ KP b = 0 := by simp [colorDensity_eq_div, hKP_b0]
      rw [hd0]; exact isPolyadRegular_empty_zero (by simp only [ε_loc]; positivity) Qhat
  · intro b
    refine ⟨fun C hC hsubC ↦ ?_, fun hsub_out ↦ ?_⟩
    · intro e he; rcases mem_biUnion.mp he with ⟨i, _, hei⟩
      by_cases hbi : b ∈ B_of i
      · obtain ⟨e₀, he₀⟩ := (mem_filter.mp hbi).2.1
        have hEq : D_of i = C := by_contra fun hne ↦
          Finset.disjoint_left.mp (Q.parts_disjoint k (mem_Icc.mpr ⟨hk, by omega⟩) (hD_mem i) hC
            hne) ((mem_filter.mp hbi).2.2 he₀) (hsubC he₀)
        exact hEq ▸ (mem_inter.mp (hg_sub_D i b hei)).1
      · rw [(hg_spec i).2.2.1 b hbi] at hei; exact absurd hei (notMem_empty e)
    · intro e he; rcases mem_biUnion.mp he with ⟨i, _, hei⟩
      by_cases hbi : b ∈ B_of i
      · obtain ⟨e₀, he₀⟩ := (mem_filter.mp hbi).2.1
        exact absurd (mem_crossCliquesOf.mp (hD_sub_Q0 i ((mem_filter.mp hbi).2.2 he₀))).1
          (mem_sdiff.mp (hsub_out he₀)).2
      · rw [(hg_spec i).2.2.1 b hbi] at hei; exact absurd hei (notMem_empty e)
  · intro hreg_all
    set B_all := (univ : Finset (Fin (aQ k))).biUnion B_of
    have hout_ed : ∀ b ∈ (univ : Finset (Fin s)) \ B_all,
        (#(G_loc b ∆ (H b ∩ KQ)) : ℝ) = 0 := fun b hb ↦ by
      have hnot : ∀ i, b ∉ B_of i := fun i hi ↦
        (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
      rw [hG_outside b hnot]
      have hHK0 : H b ∩ KQ = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro e he
        have heQ0 : e ∈ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := hKQ_sub_Q0 (mem_inter.mp he).2
        rw [← hD_cov] at heQ0; rcases mem_biUnion.mp heQ0 with ⟨i, _, heD⟩
        have hebi : e ∈ (B_of i).biUnion (fun c ↦ H c ∩ KQ) :=
          (hB_cov hKQ_sub_Ω i).symm ▸ mem_inter.mpr ⟨heD, (mem_inter.mp he).2⟩
        rcases mem_biUnion.mp hebi with ⟨c, hc, heHc⟩
        have hbc : b = c := by_contra fun hne ↦
          Finset.disjoint_left.mp (hH_disj hne) (mem_inter.mp he).1 (mem_inter.mp heHc).1
        exact hnot i (hbc ▸ hc)
      rw [hHK0, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
    have hsum_split : (∑ b : Fin s, (#(G_loc b ∆ (H b ∩ KQ)) : ℝ)) =
        ∑ i : Fin (aQ k), ∑ b ∈ B_of i, (#(g_of i b ∆ (H b ∩ KQ)) : ℝ) := by
      rw [← sum_sdiff (subset_univ B_all), sum_eq_zero hout_ed, zero_add,
        sum_biUnion fun i _ j _ hne ↦ hB_disj hne]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun b hb ↦ by rw [hG_at_B i b hb]
    rw [hsum_split]
    have hstep := sum_le_sum fun i (_ : i ∈ univ) ↦ (hg_spec i).2.2.2.2 hreg_all
    have hsum_B_card : (∑ i : Fin (aQ k), (#(B_of i) : ℝ)) ≤ (s : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion fun i _ j _ hne ↦ hB_disj hne]
      exact_mod_cast (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hsum_abs : (∑ i : Fin (aQ k), ∑ b ∈ B_of i,
          |colorDensity χ KP b - colorDensity χ KQ b|) ≤
        ∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b| := by
      rw [← sum_biUnion fun i _ j _ hne ↦ hB_disj hne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have haQk_leR : (aQ k : ℝ) ≤ (o : ℝ) := by exact_mod_cast haQk_le
    have hrhs : (∑ i : Fin (aQ k),
          ((∑ b ∈ B_of i, |colorDensity χ KP b - colorDensity χ KQ b|) +
            6 * (#(B_of i) : ℝ) * δ' + 4 * ε_D) * (#KQ : ℝ)) ≤
        ((∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b|) +
          6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#KQ : ℝ) := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (∑ i : Fin (aQ k), 6 * (#(B_of i) : ℝ) * δ') ≤ 6 * (s : ℝ) * δ' := by
        have : (∑ i : Fin (aQ k), 6 * (#(B_of i) : ℝ) * δ') =
            (6 * δ') * (∑ i : Fin (aQ k), (#(B_of i) : ℝ)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [this]; nlinarith
      nlinarith
    exact hstep.trans hrhs

/-- Non-crossing case of local rebalancing: `K_P(Phat)` is disjoint from
`crossEdgesOf Q.cluster k`, so all active colors lie in `Ω \ crossEdgesOf Q.cluster k`. -/
private theorem exists_local_rebalance_noncrossing {k o s : ℕ} {aQ aP aP' : ℕ → ℕ}
    {ε_D δ' c_lo : ℝ}
    (hk : 2 ≤ k)
    (Q : PartitePartitionFamily (k + 1) aQ V)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hH_ref : ∀ b : Fin s, (∃ C ∈ Q.parts k, H b ⊆ C) ∨
      H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)
    (hχ : ∀ e ∈ (univ : Finset V).powersetCard k, ∀ b : Fin s, e ∈ H b ↔ χ e = b)
    {Phat Qhat : Finset (Finset V)}
    (hQhat : Qhat ∈ P'.polyads (k - 1))
    (hsub_KP : crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat)
    (hmiss : ¬ (crossCliquesOf P.cluster (k - 1) k Phat ∩ crossEdgesOf Q.cluster k).Nonempty)
    (hc_lo : 0 < c_lo)
    (hKP_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ))
    (hKQ_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ))
    (hn_pos : 0 < Fintype.card V)
    (hεD0 : 0 < ε_D) (hδ'0 : 0 < δ')
    (hε_tot_rebal : 3 * (s : ℝ) * δ' + 2 * ε_D ≤ 1)
    (hε_tot_dir : 3 * ε_D ≤ 1)
    (hcard_rebal : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k))
    (hcard_dir : (1 : ℝ) + (s : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k)) :
    LocalRebalanceSpec o ε_D δ' Q P P' H χ Phat Qhat := by
  classical
  dsimp only [LocalRebalanceSpec]
  set Ω := (univ : Finset V).powersetCard k
  set KP := crossCliquesOf P.cluster (k - 1) k Phat
  set KQ := crossCliquesOf P'.cluster (k - 1) k Qhat
  set ε_loc : ℝ := (9 * (s : ℝ) + 3) * δ' + 9 * ε_D
  have hk1_P : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hKP_sub_Ω : KP ⊆ Ω := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
  have hKQ_sub_Ω : KQ ⊆ Ω := hsub_KP.trans hKP_sub_Ω
  have hKP_posR : (0 : ℝ) < (#KP : ℝ) := lt_of_lt_of_le (by positivity) hKP_lo
  have hKQ_posR : (0 : ℝ) < (#KQ : ℝ) := lt_of_lt_of_le (by positivity) hKQ_lo
  have hKQ_pos : 0 < #KQ := Nat.cast_pos.mp hKQ_posR
  have hKQ_supp : polyadSupportedCliques P'.finpartition k Qhat = KQ :=
    P'.polyadSupportedCliques_finpartition k Qhat
  have hQhat_card : (#Qhat : ℝ) ≤ (Fintype.card V : ℝ) ^ (k - 1) := by
    exact_mod_cast P'.card_polyad_le_pow hk1_P hQhat
  have hH_filter : ∀ {B : Finset (Finset V)}, B ⊆ Ω → ∀ b : Fin s,
      H b ∩ B = B.filter fun e ↦ χ e = b := fun hB b ↦ by
    ext e; simp only [mem_inter, mem_filter]
    exact ⟨fun ⟨heH, heB⟩ ↦ ⟨heB, (hχ e (hB heB) b).mp heH⟩,
      fun ⟨heB, hce⟩ ↦ ⟨(hχ e (hB heB) b).mpr hce, heB⟩⟩
  have hKP_out : KP ⊆ Ω \ crossEdgesOf Q.cluster k := fun e he ↦
    mem_sdiff.mpr ⟨hKP_sub_Ω he, fun heQ ↦ hmiss ⟨e, mem_inter.mpr ⟨he, heQ⟩⟩⟩
  have hKQ_out : KQ ⊆ Ω \ crossEdgesOf Q.cluster k := hsub_KP.trans hKP_out
  let B_out : Finset (Fin s) := univ.filter fun b : Fin s ↦
    (H b).Nonempty ∧ H b ⊆ Ω \ crossEdgesOf Q.cluster k
  have hB_cov : ∀ {X : Finset (Finset V)}, X ⊆ Ω \ crossEdgesOf Q.cluster k →
      B_out.biUnion (fun b ↦ H b ∩ X) = Ω ∩ X := fun hX ↦ by
    ext e; simp only [mem_biUnion, mem_inter, B_out, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨b, ⟨_, hsub⟩, heH, heX⟩ ↦ ⟨(mem_sdiff.mp (hsub heH)).1, heX⟩,
      fun ⟨heΩ, heX⟩ ↦ ?_⟩
    have heH : e ∈ H (χ e) := (hχ e heΩ (χ e)).mpr rfl
    rcases hH_ref (χ e) with ⟨C, hC, hsubC⟩ | hsub_out
    · have hC_cross : C ⊆ crossEdgesOf Q.cluster k :=
        Q.parts_cover k (mem_Icc.mpr ⟨hk, by omega⟩) ▸ subset_biUnion_of_mem id hC
      exact absurd (hC_cross (hsubC heH)) (mem_sdiff.mp (hX heX)).2
    · exact ⟨χ e, ⟨⟨e, heH⟩, hsub_out⟩, heH, heX⟩
  have hB_ne : B_out.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp hKQ_pos
    have hebi : e ∈ B_out.biUnion (fun b ↦ H b ∩ KQ) :=
      (hB_cov hKQ_out).symm ▸ mem_inter.mpr ⟨hKQ_sub_Ω he, he⟩
    rcases mem_biUnion.mp hebi with ⟨b, hb, _⟩; exact ⟨b, hb⟩
  have hsum_dP : (∑ b ∈ B_out, colorDensity χ KP b) = 1 := by
    simp only [colorDensity_eq_div, ← sum_div, ← Nat.cast_sum]
    have hEq : ∑ b ∈ B_out, #(KP.filter fun e ↦ χ e = b) = ∑ b ∈ B_out, #(H b ∩ KP) :=
      sum_congr rfl fun b _ ↦ by rw [hH_filter hKP_sub_Ω b]
    rw [hEq, ← card_biUnion (fun a _ b _ hne ↦ (hH_disj hne).mono inter_subset_left
      inter_subset_left), hB_cov hKP_out, inter_eq_right.mpr hKP_sub_Ω, div_self hKP_posR.ne']
  have hB_le_s : #B_out ≤ s := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hB_le_sR : (#B_out : ℝ) ≤ (s : ℝ) := by exact_mod_cast hB_le_s
  have hcell : ∃ G_loc : Fin s → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
      B_out.biUnion G_loc = KQ ∧
      (∀ b, b ∉ B_out → G_loc b = ∅) ∧
      (∀ b ∈ B_out, IsPolyadRegular P'.finpartition k ε_loc (colorDensity χ KP b) 1
        (G_loc b) Qhat) ∧
      ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          (KQ.filter fun e ↦ χ e = b) Qhat) →
        (∑ b ∈ B_out, (#(G_loc b ∆ (H b ∩ KQ)) : ℝ)) ≤
          ((∑ b ∈ B_out, |colorDensity χ KP b - colorDensity χ KQ b|) +
            6 * (#B_out : ℝ) * δ') * (#KQ : ℝ)) := by
    by_cases hreg_all : ∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
        (KQ.filter fun e ↦ χ e = b) Qhat
    · obtain ⟨g, hg_disj, hg_cov, hg_out, hg_reg, hg_ed⟩ :=
        exists_polyad_color_rebalance (P₁ := P'.finpartition) (j := k) (G := Qhat) (D := Ω)
          (H := H) (B := B_out) (δ' := δ') (η_sum := 0) (d_new := colorDensity χ KP)
          hB_ne (fun a _ b _ hne ↦ hH_disj hne)
          (by rw [hKQ_supp]; exact hB_cov hKQ_out)
          (by rw [hKQ_supp]; exact hKQ_pos) hδ'0 le_rfl (by nlinarith)
          (fun b _ ↦ by
            have hr := isPolyadSelfRegular_iff.mp (hreg_all b)
            rw [hKQ_supp] at hr ⊢
            have hEq_f : (KQ.filter fun e ↦ χ e = b) ∩ KQ = H b ∩ KQ := by
              rw [inter_eq_left.mpr (filter_subset _ _), hH_filter hKQ_sub_Ω b]
            rw [hEq_f] at hr
            exact (isPolyadRegular_congr_inter (by rw [hKQ_supp]; exact hEq_f)).mp hr)
          (fun b _ ↦ colorDensity_nonneg χ KP b)
          (by
            rw [hKQ_supp, inter_eq_right.mpr hKQ_sub_Ω, div_self hKQ_posR.ne', hsum_dP, sub_self,
              abs_zero])
          (by
            rw [hKQ_supp]
            have h1 : ((#B_out + 2 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right hB_le_s 2
            have h2 : (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k) ≤
                (3 / 2 : ℝ) * δ' ^ 3 * (#KQ : ℝ) :=
              mul_le_mul_of_nonneg_left hKQ_lo (by positivity)
            linarith)
      rw [hKQ_supp, inter_eq_right.mpr hKQ_sub_Ω] at hg_cov
      rw [hKQ_supp] at hg_ed
      have hd_eq : ∀ b : Fin s,
          (#(H b ∩ KQ) : ℝ) / (#KQ : ℝ) = colorDensity χ KQ b := fun b ↦ by
        rw [hH_filter hKQ_sub_Ω b]; rfl
      simp only [hd_eq, mul_zero, add_zero] at hg_ed
      exact ⟨g, hg_disj, hg_cov, hg_out, fun b hb ↦
        (hg_reg b hb).mono_delta (by simp only [ε_loc]; nlinarith), fun _ ↦ hg_ed⟩
    · obtain ⟨g, hg_disj, hg_cov, hg_out, hg_reg⟩ :=
        exists_polyad_color_direct_slice (P₁ := P'.finpartition) (j := k) (G := Qhat) (D := Ω)
          (B := B_out) (ε_D := ε_D) (d_D := 1) (η_sum := 0) (d_new := colorDensity χ KP)
          hB_ne (isPolyadRegular_complete hεD0.le Qhat) hεD0 le_rfl (by linarith)
          (fun b _ ↦ colorDensity_nonneg χ KP b)
          (by rw [hsum_dP, sub_self, abs_zero])
          (by
            rw [hKQ_supp, add_zero]
            have h2 : (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k) ≤
                (3 / 2 : ℝ) * ε_D ^ 3 * (#KQ : ℝ) :=
              mul_le_mul_of_nonneg_left hKQ_lo (by positivity)
            linarith)
      rw [hKQ_supp, inter_eq_right.mpr hKQ_sub_Ω] at hg_cov
      exact ⟨g, hg_disj, hg_cov, hg_out, fun b hb ↦
        (hg_reg b hb).mono_delta (by simp only [ε_loc]; nlinarith),
        fun h ↦ absurd h hreg_all⟩
  obtain ⟨G_loc, hG_disj, hG_cov, hG_out, hG_reg, hG_ed⟩ := hcell
  refine ⟨G_loc, hG_disj, ?_, ?_, ?_, ?_⟩
  · rw [← hG_cov]; ext e; simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨b, heb⟩ ↦ ?_, fun ⟨b, _, heb⟩ ↦ ⟨b, heb⟩⟩
    by_cases hb : b ∈ B_out
    · exact ⟨b, hb, heb⟩
    · rw [hG_out b hb] at heb; exact absurd heb (notMem_empty e)
  · intro b
    by_cases hb : b ∈ B_out
    · exact hG_reg b hb
    · rw [hG_out b hb]
      have hKP_b0 : KP.filter (fun e ↦ χ e = b) = ∅ := by
        rw [← hH_filter hKP_sub_Ω b, eq_empty_iff_forall_notMem]; intro e he
        have hebi : e ∈ B_out.biUnion (fun c ↦ H c ∩ KP) :=
          (hB_cov hKP_out).symm ▸ mem_inter.mpr ⟨hKP_sub_Ω (mem_inter.mp he).2,
            (mem_inter.mp he).2⟩
        rcases mem_biUnion.mp hebi with ⟨c, hc, heHc⟩
        have hbc : b = c := by_contra fun hne ↦
          Finset.disjoint_left.mp (hH_disj hne) (mem_inter.mp he).1 (mem_inter.mp heHc).1
        exact hb (hbc ▸ hc)
      have hd0 : colorDensity χ KP b = 0 := by simp [colorDensity_eq_div, hKP_b0]
      rw [hd0]; exact isPolyadRegular_empty_zero (by simp only [ε_loc]; positivity) Qhat
  · intro b
    refine ⟨fun C hC hsubC ↦ ?_, fun _ ↦ ?_⟩
    · by_cases hb : b ∈ B_out
      · obtain ⟨e₀, he₀⟩ := (mem_filter.mp hb).2.1
        have hC_cross : C ⊆ crossEdgesOf Q.cluster k :=
          Q.parts_cover k (mem_Icc.mpr ⟨hk, by omega⟩) ▸ subset_biUnion_of_mem id hC
        exact absurd (hC_cross (hsubC he₀)) (mem_sdiff.mp ((mem_filter.mp hb).2.2 he₀)).2
      · rw [hG_out b hb]; exact empty_subset _
    · by_cases hb : b ∈ B_out
      · exact (hG_cov ▸ subset_biUnion_of_mem G_loc hb).trans hKQ_out
      · rw [hG_out b hb]; exact empty_subset _
  · intro hreg_all
    have hout_ed : ∀ b ∈ (univ : Finset (Fin s)) \ B_out,
        (#(G_loc b ∆ (H b ∩ KQ)) : ℝ) = 0 := fun b hb ↦ by
      have hnb : b ∉ B_out := (mem_sdiff.mp hb).2
      rw [hG_out b hnb]
      have hHK0 : H b ∩ KQ = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro e he
        have hebi : e ∈ B_out.biUnion (fun c ↦ H c ∩ KQ) :=
          (hB_cov hKQ_out).symm ▸ mem_inter.mpr ⟨hKQ_sub_Ω (mem_inter.mp he).2,
            (mem_inter.mp he).2⟩
        rcases mem_biUnion.mp hebi with ⟨c, hc, heHc⟩
        have hbc : b = c := by_contra fun hne ↦
          Finset.disjoint_left.mp (hH_disj hne) (mem_inter.mp he).1 (mem_inter.mp heHc).1
        exact hnb (hbc ▸ hc)
      rw [hHK0, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
    rw [← sum_sdiff (subset_univ B_out), sum_eq_zero hout_ed, zero_add]
    have h1 := hG_ed hreg_all
    have hsum_abs : (∑ b ∈ B_out, |colorDensity χ KP b - colorDensity χ KQ b|) ≤
        ∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hrhs : ((∑ b ∈ B_out, |colorDensity χ KP b - colorDensity χ KQ b|) +
          6 * (#B_out : ℝ) * δ') * (#KQ : ℝ) ≤
        ((∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b|) +
          6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#KQ : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    exact h1.trans hrhs

/-- Local rebalancing on a single fine sub-polyad `Qhat` inside a coarse polyad `Phat`. -/
public theorem exists_local_rebalance_on_subpolyad {k o s : ℕ} {aQ aP aP' : ℕ → ℕ}
    {μ ε_D δ' c_lo C_hi : ℝ}
    (hk : 2 ≤ k)
    (Q : PartitePartitionFamily (k + 1) aQ V) (φQ : Q.Labelling)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (hQ_eq : Q.IsExactEquitable (1 / (aQ 1 : ℝ)) μ) (hQ_bd : Q.IsBounded o)
    (hPQ : P.Refines (Q.truncate hk)) (hP'P : P'.Refines P)
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hH_ref : ∀ b : Fin s, (∃ C ∈ Q.parts k, H b ⊆ C) ∨
      H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)
    (hχ : ∀ e ∈ (univ : Finset V).powersetCard k, ∀ b : Fin s, e ∈ H b ↔ χ e = b)
    {Phat Qhat : Finset (Finset V)}
    (hPhat : Phat ∈ P.polyads (k - 1)) (hQhat : Qhat ∈ P'.polyads (k - 1))
    (hsub_KP : crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat)
    (hc_lo : 0 < c_lo)
    (hKP_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ))
    (hKQ_lo : c_lo * (Fintype.card V : ℝ) ^ k ≤
      (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ))
    (hQ0_hi : ∀ Qhat₀ ∈ Q.polyads (k - 1),
      (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ) ≤ C_hi * (Fintype.card V : ℝ) ^ k)
    (hn_pos : 0 < Fintype.card V)
    (hεD0 : 0 < ε_D) (hδ'0 : 0 < δ')
    (hμε : μ ≤ ε_D) (hμ_ratio : μ * C_hi ≤ ε_D * c_lo)
    (hεD_o : 2 * (o : ℝ) * ε_D < 1)
    (hε_tot_rebal : 3 * (s : ℝ) * δ' + 2 * ε_D ≤ 1)
    (hε_tot_dir : 3 * ε_D ≤ 1)
    (hcard_rebal : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k))
    (hcard_dir : (1 : ℝ) + (s : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k)) :
    let KP := crossCliquesOf P.cluster (k - 1) k Phat
    let KQ := crossCliquesOf P'.cluster (k - 1) k Qhat
    let ε_loc := (9 * (s : ℝ) + 3) * δ' + 9 * ε_D
    ∃ G_loc : Fin s → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
      univ.biUnion G_loc = KQ ∧
      (∀ b : Fin s, IsPolyadRegular P'.finpartition k ε_loc (colorDensity χ KP b) 1
        (G_loc b) Qhat) ∧
      (∀ b : Fin s, (∀ C ∈ Q.parts k, H b ⊆ C → G_loc b ⊆ C) ∧
        (H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k →
          G_loc b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)) ∧
      ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          (KQ.filter fun e ↦ χ e = b) Qhat) →
        (∑ b : Fin s, (#(G_loc b ∆ (H b ∩ KQ)) : ℝ)) ≤
          ((∑ b : Fin s, |colorDensity χ KP b - colorDensity χ KQ b|) +
            6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#KQ : ℝ)) := by
  by_cases hhit : (crossCliquesOf P.cluster (k - 1) k Phat ∩ crossEdgesOf Q.cluster k).Nonempty
  · exact exists_local_rebalance_crossing hk Q φQ P P' H χ hQ_eq hQ_bd hPQ hP'P hH_disj hH_ref hχ
      hPhat hQhat hsub_KP hhit hc_lo hKP_lo hKQ_lo hQ0_hi hn_pos hεD0 hδ'0 hμε hμ_ratio hεD_o
      hε_tot_rebal hε_tot_dir hcard_rebal hcard_dir
  · exact exists_local_rebalance_noncrossing hk Q P P' H χ hH_disj hH_ref hχ hQhat hsub_KP hhit
      hc_lo hKP_lo hKQ_lo hn_pos hεD0 hδ'0 hε_tot_rebal hε_tot_dir hcard_rebal hcard_dir

end LocalRebalancing

/-! ### Global Rebalancing and `L¹` Edit-Distance Accounting -/

section GlobalRebalancing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edit-distance bound for a globally assembled sub-polyad rebalancing using
`weighted_l1_of_partial_refines`. -/
private theorem sum_symmDiff_le_of_rebalance {k o s : ℕ} {aP aP' : ℕ → ℕ}
    {ε_D δ' ν' γ c_lo : ℝ}
    (hk : 2 ≤ k)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (gLoc : Finset (Finset V) → Finset (Finset V) → Fin s → Finset (Finset V))
    (hP'P : P'.Refines P)
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hχ : ∀ e ∈ (univ : Finset V).powersetCard k, ∀ b : Fin s, e ∈ H b ↔ χ e = b)
    (hc_lo : 0 < c_lo) (hn_pos : 0 < Fintype.card V)
    (hKP_lo : ∀ Phat ∈ P.polyads (k - 1),
      c_lo * (Fintype.card V : ℝ) ^ k ≤ (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ))
    (hKQ_lo : ∀ Qhat ∈ P'.polyads (k - 1),
      c_lo * (Fintype.card V : ℝ) ^ k ≤ (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ))
    (hεD0 : 0 < ε_D) (hδ'0 : 0 < δ') (hν'0 : 0 < ν')
    (hγ_ν : γ ≤ ν' / 16) (hsγ : (s : ℝ) * γ ≤ (ν' / 4) ^ 2)
    (hδ'_ν : (6 * (s : ℝ) + 2) * δ' ≤ ν' / 4)
    (hεD_ν : 4 * (o : ℝ) * ε_D ≤ ν' / 4)
    (hnoncross : (#((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) : ℝ) ≤
      (γ / 8) * ((Fintype.card V).choose k : ℝ))
    (henergy : colorEnergy ((univ : Finset V).powersetCard k) χ P'.polyadBlocks -
      colorEnergy ((univ : Finset V).powersetCard k) χ P.polyadBlocks ≤ γ / 2)
    (hirreg : (#(P'.irregularPolyadEdges δ' χ) : ℝ) ≤
      δ' * ((Fintype.card V).choose k : ℝ))
    (hg_disj : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ P'.polyads (k - 1),
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat →
      Pairwise fun a b ↦ Disjoint (gLoc Phat Qhat a) (gLoc Phat Qhat b))
    (hg_cov : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ P'.polyads (k - 1),
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat →
      univ.biUnion (gLoc Phat Qhat) = crossCliquesOf P'.cluster (k - 1) k Qhat)
    (hg_ed : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ P'.polyads (k - 1),
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat →
      (∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          ((crossCliquesOf P'.cluster (k - 1) k Qhat).filter fun e ↦ χ e = b) Qhat) →
      (∑ b : Fin s, (#(gLoc Phat Qhat b ∆
          (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
        ((∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
            colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) +
          6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
          (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) :
    let S (Phat : Finset (Finset V)) := (P'.polyads (k - 1)).filter fun Qhat ↦
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat
    (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat, ∑ b : Fin s,
        (#(gLoc Phat Qhat b ∆ (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
      ν' * ((Fintype.card V).choose k : ℝ) := by
  classical
  dsimp only
  set Ω := (univ : Finset V).powersetCard k
  set Ω_good := crossEdgesOf P.cluster k
  have hk_mem : k ∈ Icc 2 k := mem_Icc.mpr ⟨hk, le_rfl⟩
  have hΩ_card : (#Ω : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [Ω, card_powersetCard, card_univ]
  let S (Phat : Finset (Finset V)) : Finset (Finset (Finset V)) :=
    (P'.polyads (k - 1)).filter fun Qhat ↦
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat
  have hS_part : ∀ Phat ∈ P.polyads (k - 1),
      ((S Phat : Set (Finset (Finset V))).PairwiseDisjoint
        (crossCliquesOf P'.cluster (k - 1) k)) ∧
      (S Phat).biUnion (crossCliquesOf P'.cluster (k - 1) k) =
        crossCliquesOf P.cluster (k - 1) k Phat := fun Phat hPhat ↦
    let h := polyad_exact_partition_of_refines hP'P hk_mem hPhat
    ⟨h.1, h.2.1⟩
  have hP_cov : (P.polyads (k - 1)).biUnion (crossCliquesOf P.cluster (k - 1) k) = Ω_good := by
    ext e; rw [show Ω_good = P.polyadBlocks.biUnion id from P.polyadBlocks_biUnion.symm,
      P.polyadBlocks_def]
    simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨Phat, hPhat, he⟩ ↦ ⟨_, ⟨Phat, hPhat, rfl⟩, he⟩,
      fun ⟨_, ⟨Phat, hPhat, rfl⟩, he⟩ ↦ ⟨Phat, hPhat, he⟩⟩
  -- Apply `weighted_l1_of_partial_refines` to `P.polyadBlocks` and `P'.polyadBlocks`.
  obtain ⟨W, hW0, hW2, hL1⟩ := weighted_l1_of_partial_refines (Ω := Ω) (Ω_good := Ω_good) χ
    P.polyadBlocks_pairwiseDisjoint P'.polyadBlocks_pairwiseDisjoint
    P.polyadBlocks_subset P'.polyadBlocks_subset
    (by rw [P'.polyadBlocks_biUnion]; exact hP'P.crossEdgesOf_subset k)
    (fun C hC hne ↦ by
      obtain ⟨B, hB, hCB⟩ := P'.polyadBlocks_refines_of_refines hP'P hC hne
      exact ⟨B, hB, inter_subset_left.trans hCB⟩)
  have hinj_P : (P.polyads (k - 1) : Set (Finset (Finset V))).InjOn
      (crossCliquesOf P.cluster (k - 1) k) := fun P₁ h₁ P₂ h₂ hEq ↦ by
    by_contra hne
    obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hKP_lo P₁ h₁)))
    exact Finset.disjoint_left.mp (P.polyads_crossCliques_disjoint hk_mem h₁ h₂ hne) he (hEq ▸ he)
  have hinj_P' : (P'.polyads (k - 1) : Set (Finset (Finset V))).InjOn
      (crossCliquesOf P'.cluster (k - 1) k) := fun Q₁ h₁ Q₂ h₂ hEq ↦ by
    by_contra hne
    obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hKQ_lo Q₁ h₁)))
    exact Finset.disjoint_left.mp (P'.polyads_crossCliques_disjoint hk_mem h₁ h₂ hne)
      he (hEq ▸ he)
  have hL1_PQ : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
        (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) *
          ∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
            colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) ≤
      8 * (#(Ω \ Ω_good) : ℝ) + W := by
    have heq_sum : (∑ B ∈ P.polyadBlocks,
          ∑ C ∈ (P'.polyadBlocks.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B),
            (#C : ℝ) * ∑ b : Fin s, |colorDensity χ C b - colorDensity χ B b|) =
        ∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
          (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) *
            ∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
              colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b| := by
      rw [P.polyadBlocks_def, sum_image hinj_P]
      refine sum_congr rfl fun Phat h1 ↦ ?_
      have hfilt : P'.polyadBlocks.filter
          (fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ crossCliquesOf P.cluster (k - 1) k Phat) =
          (S Phat).image (crossCliquesOf P'.cluster (k - 1) k) := by
        ext C; simp only [mem_filter, P'.polyadBlocks_def, mem_image, S]
        constructor
        · rintro ⟨⟨Qhat, hQhat, rfl⟩, hneC, hsubC⟩
          obtain ⟨B, hB, hCB⟩ := P'.polyadBlocks_refines_of_refines hP'P
            (P'.polyadBlocks_def ▸ mem_image_of_mem _ hQhat) hneC
          have hBeq : B = crossCliquesOf P.cluster (k - 1) k Phat := by
            obtain ⟨e, he⟩ := hneC
            by_contra hne
            exact Finset.disjoint_left.mp (P.polyadBlocks_pairwiseDisjoint hB
              (P.polyadBlocks_def ▸ mem_image_of_mem _ h1) hne)
              (hCB (mem_inter.mp he).1) (hsubC he)
          exact ⟨Qhat, ⟨hQhat, hBeq ▸ hCB⟩, rfl⟩
        · rintro ⟨Qhat, ⟨hQhat, hsubQ⟩, rfl⟩
          have hQ_good : crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ Ω_good := fun e he ↦
            (mem_crossCliquesOf.mp (hsubQ he)).1
          have hneQ : (crossCliquesOf P'.cluster (k - 1) k Qhat).Nonempty :=
            card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hKQ_lo Qhat hQhat)))
          exact ⟨⟨Qhat, hQhat, rfl⟩, by rwa [inter_eq_left.mpr hQ_good],
            by rwa [inter_eq_left.mpr hQ_good]⟩
      rw [hfilt, sum_image (fun Q₁ h₁ Q₂ h₂ ↦ hinj_P' (mem_filter.mp h₁).1 (mem_filter.mp h₂).1)]
      exact sum_congr rfl fun Qhat _ ↦ congrArg _ (sum_congr rfl fun b _ ↦ abs_sub_comm _ _)
    linarith
  have hW_le : W ≤ (ν' / 4) * (#Ω : ℝ) := by
    have hraw_diff : rawEnergy χ P'.polyadBlocks - rawEnergy χ P.polyadBlocks ≤
        (γ / 2) * (#Ω : ℝ) := by
      by_cases hΩ0 : #Ω = 0
      · rw [hΩ0, Nat.cast_zero, mul_zero]
        have hP0 : P'.polyadBlocks = ∅ := by
          by_contra hne; obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.mpr hne
          rw [P'.polyadBlocks_def] at hC; rcases mem_image.mp hC with ⟨Qhat, hQ, rfl⟩
          obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp
            (lt_of_lt_of_le (by positivity) (hKQ_lo Qhat hQ)))
          have heΩ : e ∈ Ω := P'.polyadBlocks_subset (mem_biUnion.mpr ⟨_, P'.polyadBlocks_def ▸
            mem_image_of_mem _ hQ, he⟩)
          rw [card_eq_zero.mp hΩ0] at heΩ; exact notMem_empty e heΩ
        rw [hP0, rawEnergy_empty]; linarith [rawEnergy_nonneg χ P.polyadBlocks]
      · have hΩpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ0)
        rw [colorEnergy_def, colorEnergy_def, ← sub_div, div_le_iff₀ hΩpos] at henergy
        exact henergy
    have hW2_bound : W ^ 2 ≤ ((ν' / 4) * (#Ω : ℝ)) ^ 2 := by
      have hinner : rawEnergy χ P'.polyadBlocks - rawEnergy χ P.polyadBlocks +
          2 * (#(Ω \ Ω_good) : ℝ) ≤ γ * (#Ω : ℝ) := by
        rw [← hΩ_card] at hnoncross; linarith
      have hstep1 : W ^ 2 ≤ (s : ℝ) * (#Ω : ℝ) * (γ * (#Ω : ℝ)) :=
        hW2.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
      have hstep2 : (s : ℝ) * (#Ω : ℝ) * (γ * (#Ω : ℝ)) = ((s : ℝ) * γ) * (#Ω : ℝ) ^ 2 := by ring
      rw [hstep2] at hstep1
      calc W ^ 2 ≤ ((s : ℝ) * γ) * (#Ω : ℝ) ^ 2 := hstep1
        _ ≤ (ν' / 4) ^ 2 * (#Ω : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsγ (by positivity)
        _ = ((ν' / 4) * (#Ω : ℝ)) ^ 2 := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ν' / 4) (Nat.cast_nonneg (α := ℝ) #Ω)]
  -- Bound each `(Phat, Qhat)` inner sum by regular bound + irregular indicator.
  let isReg (Qhat : Finset (Finset V)) : Prop :=
    ∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
      ((crossCliquesOf P'.cluster (k - 1) k Qhat).filter fun e ↦ χ e = b) Qhat
  have hinner_bd : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ S Phat,
      (∑ b : Fin s, (#(gLoc Phat Qhat b ∆
          (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
        (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) *
          (∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
            colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) +
        (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
          (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) +
        if isReg Qhat then 0 else 2 * (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) :=
    fun Phat h1 Qhat h2 ↦ by
      have hQ := (mem_filter.mp h2).1; have hsub := (mem_filter.mp h2).2
      split_ifs with hreg
      · have h := hg_ed Phat h1 Qhat hQ hsub hreg; linarith
      · have hle2 : (∑ b : Fin s, (#(gLoc Phat Qhat b ∆
            (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
          2 * (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) := by
          have h1' : ∑ b : Fin s, #(gLoc Phat Qhat b ∆
              (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) ≤
            ∑ b : Fin s, (#(gLoc Phat Qhat b) +
              #(H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) :=
            sum_le_sum fun b _ ↦ (card_le_card symmDiff_subset_union).trans (card_union_le _ _)
          have hGsum : (∑ b : Fin s, #(gLoc Phat Qhat b)) =
              #(crossCliquesOf P'.cluster (k - 1) k Qhat) := by
            rw [← card_biUnion (fun a _ b _ hne ↦ hg_disj Phat h1 Qhat hQ hsub hne),
              hg_cov Phat h1 Qhat hQ hsub]
          have hHsum : (∑ b : Fin s, #(H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) =
              #(crossCliquesOf P'.cluster (k - 1) k Qhat) := by
            rw [← card_biUnion (fun a _ b _ hne ↦ (hH_disj hne).mono inter_subset_left
              inter_subset_left)]
            congr 1; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
            refine ⟨fun ⟨_, _, he⟩ ↦ he, fun he ↦ ?_⟩
            have heΩ : e ∈ Ω := mem_powersetCard.mpr
              ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
            exact ⟨χ e, (hχ e heΩ (χ e)).mpr rfl, he⟩
          rw [sum_add_distrib, hGsum, hHsum] at h1'
          have : (∑ b : Fin s, (#(gLoc Phat Qhat b ∆
              (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
            ((#(crossCliquesOf P'.cluster (k - 1) k Qhat) +
              #(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℕ) : ℝ) := by exact_mod_cast h1'
          push_cast at this; linarith
        have hnn1 : 0 ≤ (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) *
            (∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
              colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) :=
          mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hnn2 : 0 ≤ (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
            (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ) := by positivity
        linarith
  have hsum_K : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
        (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) ≤ (#Ω : ℝ) := by
    have h1 : ∀ Phat ∈ P.polyads (k - 1),
        (∑ Qhat ∈ S Phat, (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) =
          (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ) := fun Phat h1 ↦ by
      rw [← Nat.cast_sum, ← card_biUnion (hS_part Phat h1).1, (hS_part Phat h1).2]
    rw [sum_congr rfl h1, ← Nat.cast_sum,
      ← card_biUnion (fun P₁ h₁ P₂ h₂ hne ↦ P.polyads_crossCliques_disjoint hk_mem h₁ h₂ hne),
      hP_cov]
    exact_mod_cast card_le_card fun e he ↦
      mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp he).1⟩
  have hsum_irreg : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
        if isReg Qhat then (0 : ℝ) else 2 * (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) ≤
      2 * (#(P'.irregularPolyadEdges δ' χ) : ℝ) := by
    let irCell (Qhat : Finset (Finset V)) : Finset (Finset V) :=
      if isReg Qhat then ∅ else crossCliquesOf P'.cluster (k - 1) k Qhat
    have hirCell_sub : ∀ Qhat, irCell Qhat ⊆ crossCliquesOf P'.cluster (k - 1) k Qhat :=
      fun Qhat ↦ by simp only [irCell]; split_ifs <;> simp
    have hsub_irreg : ((P.polyads (k - 1)).biUnion fun Phat ↦ (S Phat).biUnion irCell) ⊆
        P'.irregularPolyadEdges δ' χ := by
      intro e he; rcases mem_biUnion.mp he with ⟨Phat, _, he1⟩
      rcases mem_biUnion.mp he1 with ⟨Qhat, h2, he2⟩
      simp only [irCell] at he2; split_ifs at he2 with hreg
      · exact absurd he2 (notMem_empty e)
      · exact (P'.mem_irregularPolyadEdges δ' χ).mpr ⟨Qhat, (mem_filter.mp h2).1, hreg, he2⟩
    have hcard_ir := card_le_card hsub_irreg
    rw [card_biUnion] at hcard_ir
    · have hcard_ir' : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat, #(irCell Qhat)) ≤
          #(P'.irregularPolyadEdges δ' χ) := by
        refine (le_of_eq ?_).trans hcard_ir
        refine sum_congr rfl fun Phat h1 ↦ (card_biUnion ?_).symm
        intro Q₁ h₁ Q₂ h₂ hne
        exact ((hS_part Phat h1).1 h₁ h₂ hne).mono (hirCell_sub Q₁) (hirCell_sub Q₂)
      have hcast : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat, (#(irCell Qhat) : ℝ)) ≤
          (#(P'.irregularPolyadEdges δ' χ) : ℝ) := by exact_mod_cast hcard_ir'
      have h2eq : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
            if isReg Qhat then (0 : ℝ)
            else 2 * (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) =
          2 * (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat, (#(irCell Qhat) : ℝ)) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun Qhat _ ↦ ?_
        simp only [irCell]; split_ifs <;> simp
      linarith
    · intro P₁ h₁ P₂ h₂ hne
      exact (P.polyads_crossCliques_disjoint hk_mem h₁ h₂ hne).mono
        (biUnion_subset.mpr fun Q₁ hQ₁ ↦ (hirCell_sub Q₁).trans (mem_filter.mp hQ₁).2)
        (biUnion_subset.mpr fun Q₂ hQ₂ ↦ (hirCell_sub Q₂).trans (mem_filter.mp hQ₂).2)
  rw [← hΩ_card]
  have htot := sum_le_sum fun Phat h1 ↦ sum_le_sum fun Qhat h2 ↦ hinner_bd Phat h1 Qhat h2
  simp only [sum_add_distrib] at htot
  have hmid : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
        (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
          (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) ≤
      (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#Ω : ℝ) := by
    have hfac : (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
          (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
            (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) =
        (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
          (∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
            (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    rw [hfac]; exact mul_le_mul_of_nonneg_left hsum_K (by positivity)
  rw [← hΩ_card] at hnoncross hirreg
  have h8 : 8 * (#(Ω \ Ω_good) : ℝ) ≤ (ν' / 16) * (#Ω : ℝ) := by
    have : 8 * (#(Ω \ Ω_good) : ℝ) ≤ γ * (#Ω : ℝ) := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) #Ω]
  have hcomb : (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#Ω : ℝ) +
      2 * (δ' * (#Ω : ℝ)) ≤ (ν' / 2) * (#Ω : ℝ) := by
    have hcoef : (6 * (s : ℝ) + 2) * δ' + 4 * (o : ℝ) * ε_D ≤ ν' / 2 := by linarith
    have : (6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) * (#Ω : ℝ) + 2 * (δ' * (#Ω : ℝ)) =
        ((6 * (s : ℝ) + 2) * δ' + 4 * (o : ℝ) * ε_D) * (#Ω : ℝ) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) #Ω]

/-- Global rebalancing from an energy-stable pair `(P, P')`: assembles local sub-polyad
rebalancings into a partition `G` of `univ.powersetCard k` that is perfectly `ε_P`-regular with
respect to `P`, has total edit distance `≤ ν' * C(|V|, k)`, and preserves exact `Q.parts k` and
non-crossing containment. -/
public theorem exists_global_rebalance_of_stable_pair {k o s : ℕ} {aQ aP aP' : ℕ → ℕ}
    {μ ε_P ε_D δ' ν' γ c_lo C_hi : ℝ}
    (hk : 2 ≤ k)
    (Q : PartitePartitionFamily (k + 1) aQ V) (φQ : Q.Labelling)
    (P : PartitePartitionFamily k aP V) (P' : PartitePartitionFamily k aP' V)
    (H : Fin s → Finset (Finset V)) (χ : Finset V → Fin s)
    (hQ_eq : Q.IsExactEquitable (1 / (aQ 1 : ℝ)) μ) (hQ_bd : Q.IsBounded o)
    (hPQ : P.Refines (Q.truncate hk)) (hP'P : P'.Refines P)
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hH_cov : univ.biUnion H = (univ : Finset V).powersetCard k)
    (hH_ref : ∀ b : Fin s, (∃ C ∈ Q.parts k, H b ⊆ C) ∨
      H b ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)
    (hχ : ∀ e ∈ (univ : Finset V).powersetCard k, ∀ b : Fin s, e ∈ H b ↔ χ e = b)
    (hc_lo : 0 < c_lo)
    (hKP_lo : ∀ Phat ∈ P.polyads (k - 1),
      c_lo * (Fintype.card V : ℝ) ^ k ≤ (#(crossCliquesOf P.cluster (k - 1) k Phat) : ℝ))
    (hKQ_lo : ∀ Qhat ∈ P'.polyads (k - 1),
      c_lo * (Fintype.card V : ℝ) ^ k ≤ (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ))
    (hQ0_hi : ∀ Qhat₀ ∈ Q.polyads (k - 1),
      (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ) ≤ C_hi * (Fintype.card V : ℝ) ^ k)
    (hn_pos : 0 < Fintype.card V)
    (hεP0 : 0 < ε_P)
    (hεD0 : 0 < ε_D) (hδ'0 : 0 < δ') (hν'0 : 0 < ν')
    (hμε : μ ≤ ε_D) (hμ_ratio : μ * C_hi ≤ ε_D * c_lo)
    (hεD_o : 2 * (o : ℝ) * ε_D < 1)
    (hε_tot_rebal : 3 * (s : ℝ) * δ' + 2 * ε_D ≤ 1)
    (hε_tot_dir : 3 * ε_D ≤ 1)
    (hglue : ((9 * (s : ℝ) + 3) * δ' + 9 * ε_D) * (1 + 1 / ε_P) ≤ ε_P)
    (hγ_ν : γ ≤ ν' / 16) (hsγ : (s : ℝ) * γ ≤ (ν' / 4) ^ 2)
    (hδ'_ν : (6 * (s : ℝ) + 2) * δ' ≤ ν' / 4)
    (hεD_ν : 4 * (o : ℝ) * ε_D ≤ ν' / 4)
    (hcard_rebal : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * δ' ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k))
    (hcard_dir : (1 : ℝ) + (s : ℝ) + ((Fintype.card V : ℝ) ^ (k - 1)) <
      (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k))
    (hnoncross : (#((univ : Finset V).powersetCard k \ crossEdgesOf P.cluster k) : ℝ) ≤
      (γ / 8) * ((Fintype.card V).choose k : ℝ))
    (henergy : colorEnergy ((univ : Finset V).powersetCard k) χ P'.polyadBlocks -
      colorEnergy ((univ : Finset V).powersetCard k) χ P.polyadBlocks ≤ γ / 2)
    (hirreg : (#(P'.irregularPolyadEdges δ' χ) : ℝ) ≤
      δ' * ((Fintype.card V).choose k : ℝ)) :
    ∃ G : Fin s → Finset (Finset V),
      (Pairwise fun i j ↦ Disjoint (G i) (G j)) ∧
      univ.biUnion G = (univ : Finset V).powersetCard k ∧
      (∀ i : Fin s, P.IsPerfectlyRegular ε_P (G i)) ∧
      (∑ i : Fin s, (#(G i ∆ H i) : ℝ)) ≤ ν' * ((Fintype.card V).choose k : ℝ) ∧
      (∀ i : Fin s, (∀ C ∈ Q.parts k, H i ⊆ C → G i ⊆ C) ∧
        (H i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k →
          G i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)) := by
  classical
  set Ω := (univ : Finset V).powersetCard k
  set ε_loc : ℝ := (9 * (s : ℝ) + 3) * δ' + 9 * ε_D
  have hk_mem : k ∈ Icc 2 k := mem_Icc.mpr ⟨hk, le_rfl⟩
  let S (Phat : Finset (Finset V)) : Finset (Finset (Finset V)) :=
    (P'.polyads (k - 1)).filter fun Qhat ↦
      crossCliquesOf P'.cluster (k - 1) k Qhat ⊆ crossCliquesOf P.cluster (k - 1) k Phat
  have hS_part : ∀ Phat ∈ P.polyads (k - 1),
      ((S Phat : Set (Finset (Finset V))).PairwiseDisjoint
        (crossCliquesOf P'.cluster (k - 1) k)) ∧
      (S Phat).biUnion (crossCliquesOf P'.cluster (k - 1) k) =
        crossCliquesOf P.cluster (k - 1) k Phat := fun Phat hPhat ↦
    let h := polyad_exact_partition_of_refines hP'P hk_mem hPhat
    ⟨h.1, h.2.1⟩
  have hloc : ∀ Phat (hPhat : Phat ∈ P.polyads (k - 1)) Qhat (hQhat : Qhat ∈ S Phat),
      ∃ G_loc : Fin s → Finset (Finset V),
        (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
        univ.biUnion G_loc = crossCliquesOf P'.cluster (k - 1) k Qhat ∧
        (∀ b : Fin s, IsPolyadRegular P'.finpartition k ε_loc
          (colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b) 1 (G_loc b) Qhat) ∧
        (∀ b : Fin s, (∀ C ∈ Q.parts k, H b ⊆ C → G_loc b ⊆ C) ∧
          (H b ⊆ Ω \ crossEdgesOf Q.cluster k → G_loc b ⊆ Ω \ crossEdgesOf Q.cluster k)) ∧
        ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
            ((crossCliquesOf P'.cluster (k - 1) k Qhat).filter fun e ↦ χ e = b) Qhat) →
          (∑ b : Fin s, (#(G_loc b ∆ (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
            ((∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
                colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) +
              6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
              (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) := fun Phat hPhat Qhat hQhat ↦
    exists_local_rebalance_on_subpolyad hk Q φQ P P' H χ hQ_eq hQ_bd hPQ hP'P hH_disj
      hH_ref hχ hPhat (mem_filter.mp hQhat).1 (mem_filter.mp hQhat).2 hc_lo
      (hKP_lo Phat hPhat) (hKQ_lo Qhat (mem_filter.mp hQhat).1) hQ0_hi hn_pos hεD0 hδ'0 hμε
      hμ_ratio hεD_o hε_tot_rebal hε_tot_dir hcard_rebal hcard_dir
  let gLoc (Phat Qhat : Finset (Finset V)) (b : Fin s) : Finset (Finset V) :=
    if h1 : Phat ∈ P.polyads (k - 1) then
      if h2 : Qhat ∈ S Phat then (hloc Phat h1 Qhat h2).choose b else ∅
    else ∅
  have hgLoc_spec : ∀ Phat (h1 : Phat ∈ P.polyads (k - 1)) Qhat (h2 : Qhat ∈ S Phat),
      (Pairwise fun a b ↦ Disjoint (gLoc Phat Qhat a) (gLoc Phat Qhat b)) ∧
      univ.biUnion (gLoc Phat Qhat) = crossCliquesOf P'.cluster (k - 1) k Qhat ∧
      (∀ b : Fin s, IsPolyadRegular P'.finpartition k ε_loc
        (colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b) 1 (gLoc Phat Qhat b) Qhat) ∧
      (∀ b : Fin s, (∀ C ∈ Q.parts k, H b ⊆ C → gLoc Phat Qhat b ⊆ C) ∧
        (H b ⊆ Ω \ crossEdgesOf Q.cluster k → gLoc Phat Qhat b ⊆ Ω \ crossEdgesOf Q.cluster k)) ∧
      ((∀ b : Fin s, IsPolyadSelfRegular P'.finpartition k δ' 1
          ((crossCliquesOf P'.cluster (k - 1) k Qhat).filter fun e ↦ χ e = b) Qhat) →
        (∑ b : Fin s, (#(gLoc Phat Qhat b ∆
            (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ)) ≤
          ((∑ b : Fin s, |colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b -
              colorDensity χ (crossCliquesOf P'.cluster (k - 1) k Qhat) b|) +
            6 * (s : ℝ) * δ' + 4 * (o : ℝ) * ε_D) *
            (#(crossCliquesOf P'.cluster (k - 1) k Qhat) : ℝ)) := fun Phat h1 Qhat h2 ↦ by
    simpa only [gLoc, h1, h2, ↓reduceDIte] using (hloc Phat h1 Qhat h2).choose_spec
  have hgLoc_sub_KQ : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ S Phat, ∀ b,
      gLoc Phat Qhat b ⊆ crossCliquesOf P'.cluster (k - 1) k Qhat := fun Phat h1 Qhat h2 b ↦
    (hgLoc_spec Phat h1 Qhat h2).2.1 ▸ subset_biUnion_of_mem (gLoc Phat Qhat) (mem_univ b)
  have hP_cov : (P.polyads (k - 1)).biUnion (crossCliquesOf P.cluster (k - 1) k) =
      crossEdgesOf P.cluster k := by
    ext e; rw [← P.polyadBlocks_biUnion, P.polyadBlocks_def]
    simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨Phat, hPhat, he⟩ ↦ ⟨_, ⟨Phat, hPhat, rfl⟩, he⟩,
      fun ⟨_, ⟨Phat, hPhat, rfl⟩, he⟩ ↦ ⟨Phat, hPhat, he⟩⟩
  let G (b : Fin s) : Finset (Finset V) :=
    ((P.polyads (k - 1)).biUnion fun Phat ↦ (S Phat).biUnion fun Qhat ↦ gLoc Phat Qhat b) ∪
      (H b \ crossEdgesOf P.cluster k)
  have hG_inter_KQ : ∀ Phat ∈ P.polyads (k - 1), ∀ Qhat ∈ S Phat, ∀ b,
      G b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat = gLoc Phat Qhat b :=
    fun Phat h1 Qhat h2 b ↦ by
      ext e; simp only [G, mem_inter, mem_union, mem_biUnion, mem_sdiff]
      refine ⟨fun ⟨heG, heKQ⟩ ↦ ?_, fun he ↦ ⟨Or.inl ⟨Phat, h1, Qhat, h2, he⟩,
        hgLoc_sub_KQ Phat h1 Qhat h2 b he⟩⟩
      have heKP : e ∈ crossCliquesOf P.cluster (k - 1) k Phat := (mem_filter.mp h2).2 heKQ
      have heCross : e ∈ crossEdgesOf P.cluster k := (mem_crossCliquesOf.mp heKP).1
      rcases heG with ⟨Phat', h1', Qhat', h2', he'⟩ | ⟨_, hnot⟩
      · have heKP' : e ∈ crossCliquesOf P.cluster (k - 1) k Phat' :=
          (mem_filter.mp h2').2 (hgLoc_sub_KQ Phat' h1' Qhat' h2' b he')
        have hPeq : Phat = Phat' := by_contra fun hne ↦
          Finset.disjoint_left.mp (P.polyads_crossCliques_disjoint hk_mem h1 h1' hne) heKP heKP'
        rcases hPeq with rfl
        have hQeq : Qhat = Qhat' := by_contra fun hne ↦
          Finset.disjoint_left.mp ((hS_part Phat h1).1 h2 h2' hne) heKQ
            (hgLoc_sub_KQ Phat h1 Qhat' h2' b he')
        exact hQeq ▸ he'
      · exact absurd heCross hnot
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine Finset.disjoint_left.mpr fun e hea heb ↦ ?_
    rcases mem_union.mp hea with ha1 | ha2
    · rcases mem_biUnion.mp ha1 with ⟨Phat, h1, ha1'⟩
      rcases mem_biUnion.mp ha1' with ⟨Qhat, h2, haQ⟩
      have heKQ := hgLoc_sub_KQ Phat h1 Qhat h2 a haQ
      have hbQ : e ∈ gLoc Phat Qhat b := (hG_inter_KQ Phat h1 Qhat h2 b) ▸ mem_inter.mpr ⟨heb, heKQ⟩
      exact Finset.disjoint_left.mp ((hgLoc_spec Phat h1 Qhat h2).1 hab) haQ hbQ
    · rcases mem_union.mp heb with hb1 | hb2
      · rcases mem_biUnion.mp hb1 with ⟨Phat, h1, hb1'⟩
        rcases mem_biUnion.mp hb1' with ⟨Qhat, h2, hbQ⟩
        exact (mem_sdiff.mp ha2).2 (mem_crossCliquesOf.mp ((mem_filter.mp h2).2
          (hgLoc_sub_KQ Phat h1 Qhat h2 b hbQ))).1
      · exact Finset.disjoint_left.mp (hH_disj hab) (mem_sdiff.mp ha2).1 (mem_sdiff.mp hb2).1
  · ext e; simp only [mem_biUnion, mem_univ, true_and, G, mem_union, mem_sdiff]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun heΩ ↦ ?_⟩
    · rcases hb with ⟨Phat, h1, Qhat, h2, he⟩ | ⟨heH, _⟩
      · have heCross := (mem_crossCliquesOf.mp ((mem_filter.mp h2).2
          (hgLoc_sub_KQ Phat h1 Qhat h2 b he))).1
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp heCross).1⟩
      · exact hH_cov ▸ mem_biUnion.mpr ⟨b, mem_univ b, heH⟩
    · by_cases hcr : e ∈ crossEdgesOf P.cluster k
      · rw [← hP_cov] at hcr; rcases mem_biUnion.mp hcr with ⟨Phat, h1, heKP⟩
        rw [← (hS_part Phat h1).2] at heKP; rcases mem_biUnion.mp heKP with ⟨Qhat, h2, heKQ⟩
        rw [← (hgLoc_spec Phat h1 Qhat h2).2.1] at heKQ
        rcases mem_biUnion.mp heKQ with ⟨b, _, heb⟩
        exact ⟨b, Or.inl ⟨Phat, h1, Qhat, h2, heb⟩⟩
      · exact ⟨χ e, Or.inr ⟨(hχ e heΩ (χ e)).mpr rfl, hcr⟩⟩
  · intro b; refine P.isPerfectlyRegular_iff.mpr fun Phat h1 ↦ ?_
    refine ⟨colorDensity χ (crossCliquesOf P.cluster (k - 1) k Phat) b,
      ⟨colorDensity_nonneg _ _ _, colorDensity_le_one _ _ _⟩, ?_⟩
    refine isPolyadRegular_of_exact_glue hP'P hk_mem h1 (by simp only [ε_loc]; positivity) hεP0
      (colorDensity_nonneg _ _ _) (colorDensity_le_one _ _ _) hglue fun Qhat hQhat hsub ↦ ?_
    have h2 : Qhat ∈ S Phat := mem_filter.mpr ⟨hQhat, hsub⟩
    exact (isPolyadRegular_congr_inter (by
      rw [P'.polyadSupportedCliques_finpartition k Qhat, hG_inter_KQ Phat h1 Qhat h2 b,
        inter_eq_left.mpr (hgLoc_sub_KQ Phat h1 Qhat h2 b)])).mpr
      ((hgLoc_spec Phat h1 Qhat h2).2.2.1 b)
  · have hsymm_part : ∀ b : Fin s,
        G b ∆ H b = (P.polyads (k - 1)).biUnion fun Phat ↦
          (S Phat).biUnion fun Qhat ↦
            gLoc Phat Qhat b ∆ (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat) := fun b ↦ by
      ext e; simp only [mem_symmDiff, mem_biUnion]
      by_cases hcr : e ∈ crossEdgesOf P.cluster k
      · have hcr' := hcr; rw [← hP_cov] at hcr'; rcases mem_biUnion.mp hcr' with ⟨Phat, h1, heKP⟩
        rw [← (hS_part Phat h1).2] at heKP; rcases mem_biUnion.mp heKP with ⟨Qhat, h2, heKQ⟩
        have hGb : e ∈ G b ↔ e ∈ gLoc Phat Qhat b := by
          rw [← hG_inter_KQ Phat h1 Qhat h2 b, mem_inter]; exact ⟨fun h ↦ ⟨h, heKQ⟩, fun h ↦ h.1⟩
        constructor
        · intro h; refine ⟨Phat, h1, Qhat, h2, ?_⟩
          rcases h with ⟨heG, hnotH⟩ | ⟨heH, hnotG⟩
          · exact Or.inl ⟨hGb.mp heG, fun h' ↦ hnotH (mem_inter.mp h').1⟩
          · exact Or.inr ⟨mem_inter.mpr ⟨heH, heKQ⟩, fun h' ↦ hnotG (hGb.mpr h')⟩
        · rintro ⟨Phat', h1', Qhat', h2', hsd⟩
          have heKQ' : e ∈ crossCliquesOf P'.cluster (k - 1) k Qhat' := by
            rcases hsd with ⟨hg, _⟩ | ⟨hh, _⟩
            · exact hgLoc_sub_KQ Phat' h1' Qhat' h2' b hg
            · exact (mem_inter.mp hh).2
          have hPeq : Phat = Phat' := by_contra fun hne ↦
            Finset.disjoint_left.mp (P.polyads_crossCliques_disjoint hk_mem h1 h1' hne)
              ((mem_filter.mp h2).2 heKQ) ((mem_filter.mp h2').2 heKQ')
          rcases hPeq with rfl
          have hQeq : Qhat = Qhat' := by_contra fun hne ↦
            Finset.disjoint_left.mp ((hS_part Phat h1).1 h2 h2' hne) heKQ heKQ'
          rcases hQeq with rfl
          rcases hsd with ⟨hg, hnot⟩ | ⟨hh, hnot⟩
          · exact Or.inl ⟨hGb.mpr hg, fun heH ↦ hnot (mem_inter.mpr ⟨heH, heKQ⟩)⟩
          · exact Or.inr ⟨(mem_inter.mp hh).1, fun heG ↦ hnot (hGb.mp heG)⟩
      · have hGb : e ∈ G b ↔ e ∈ H b := by
          simp only [G, mem_union, mem_biUnion, mem_sdiff]
          refine ⟨fun h ↦ ?_, fun heH ↦ Or.inr ⟨heH, hcr⟩⟩
          rcases h with ⟨Phat, h1, Qhat, h2, he⟩ | ⟨heH, _⟩
          · exact absurd (mem_crossCliquesOf.mp ((mem_filter.mp h2).2
              (hgLoc_sub_KQ Phat h1 Qhat h2 b he))).1 hcr
          · exact heH
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (hGb.mp h1) h2
          · exact absurd (hGb.mpr h1) h2
        · rintro ⟨Phat, h1, Qhat, h2, hsd⟩
          have heKQ : e ∈ crossCliquesOf P'.cluster (k - 1) k Qhat := by
            rcases hsd with ⟨hg, _⟩ | ⟨hh, _⟩
            · exact hgLoc_sub_KQ Phat h1 Qhat h2 b hg
            · exact (mem_inter.mp hh).2
          exact absurd (mem_crossCliquesOf.mp ((mem_filter.mp h2).2 heKQ)).1 hcr
    have hcard_Gb : ∀ b : Fin s, (#(G b ∆ H b) : ℝ) =
        ∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat,
          (#(gLoc Phat Qhat b ∆ (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ) := fun b ↦ by
      rw [hsymm_part b, card_biUnion]
      · rw [Nat.cast_sum]
        refine sum_congr rfl fun Phat h1 ↦ ?_
        rw [card_biUnion, Nat.cast_sum]
        intro Q₁ hQ₁ Q₂ hQ₂ hne
        exact ((hS_part Phat h1).1 hQ₁ hQ₂ hne).mono
          (symmDiff_subset_union.trans (union_subset (hgLoc_sub_KQ Phat h1 Q₁ hQ₁ b)
            inter_subset_right))
          (symmDiff_subset_union.trans (union_subset (hgLoc_sub_KQ Phat h1 Q₂ hQ₂ b)
            inter_subset_right))
      · intro P₁ hP₁ P₂ hP₂ hne
        exact (P.polyads_crossCliques_disjoint hk_mem hP₁ hP₂ hne).mono
          (biUnion_subset.mpr fun Q₁ hQ₁ ↦ (symmDiff_subset_union.trans
            (union_subset (hgLoc_sub_KQ P₁ hP₁ Q₁ hQ₁ b) inter_subset_right)).trans
              (mem_filter.mp hQ₁).2)
          (biUnion_subset.mpr fun Q₂ hQ₂ ↦ (symmDiff_subset_union.trans
            (union_subset (hgLoc_sub_KQ P₂ hP₂ Q₂ hQ₂ b) inter_subset_right)).trans
              (mem_filter.mp hQ₂).2)
    have hsum_swap : (∑ b : Fin s, (#(G b ∆ H b) : ℝ)) =
        ∑ Phat ∈ P.polyads (k - 1), ∑ Qhat ∈ S Phat, ∑ b : Fin s,
          (#(gLoc Phat Qhat b ∆ (H b ∩ crossCliquesOf P'.cluster (k - 1) k Qhat)) : ℝ) := by
      simp_rw [hcard_Gb]; rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [hsum_swap]
    exact sum_symmDiff_le_of_rebalance hk P P' H χ gLoc hP'P hH_disj hχ hc_lo hn_pos hKP_lo hKQ_lo
      hεD0 hδ'0 hν'0 hγ_ν hsγ hδ'_ν hεD_ν hnoncross henergy hirreg
      (fun Phat h1 Qhat hQ hsub ↦ (hgLoc_spec Phat h1 Qhat (mem_filter.mpr ⟨hQ, hsub⟩)).1)
      (fun Phat h1 Qhat hQ hsub ↦ (hgLoc_spec Phat h1 Qhat (mem_filter.mpr ⟨hQ, hsub⟩)).2.1)
      (fun Phat h1 Qhat hQ hsub ↦ (hgLoc_spec Phat h1 Qhat (mem_filter.mpr ⟨hQ, hsub⟩)).2.2.2.2)
  · intro b
    refine ⟨fun C hC hsubC ↦ ?_, fun hsub_out ↦ ?_⟩
    · exact union_subset
        (biUnion_subset.mpr fun Phat h1 ↦ biUnion_subset.mpr fun Qhat h2 ↦
          ((hgLoc_spec Phat h1 Qhat h2).2.2.2.1 b).1 C hC hsubC)
        (sdiff_subset.trans hsubC)
    · exact union_subset
        (biUnion_subset.mpr fun Phat h1 ↦ biUnion_subset.mpr fun Qhat h2 ↦
          ((hgLoc_spec Phat h1 Qhat h2).2.2.2.1 b).2 hsub_out)
        (sdiff_subset.trans hsub_out)

end GlobalRebalancing

end TauCeti
