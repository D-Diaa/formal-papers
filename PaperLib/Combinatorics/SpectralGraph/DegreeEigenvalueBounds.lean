/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SecantRayleighBound
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds

/-!
# Unweighted Degree–Eigenvalue Bounds (Brouwer–Haemers / Farber–Kaminer)

This module establishes the unweighted Brouwer–Haemers / Farber–Kaminer Laplacian
degree–eigenvalue sandwich inequalities on finite simple graphs `G : SimpleGraph V` on
`n = |V|` vertices:
\[
  d_i(G) - (n - i) + 2 \le \lambda_i(G) \le d_{i - 1}(G) + i - 1
\]
(in 0-based indexing `0 ≤ i < n`, i.e., `d_m(G) - n + m + 1 ≤ λ_m(G) ≤ d_{m - 1}(G) + m - 2` in
1-based indexing `1 ≤ m ≤ n`), together with the sharp excluded split/join characterization:
- the lower bound holds whenever `G` is not isomorphic to `K_{n - i} ⊕_g i K_1`, and in fact fails
  if and only if `G ≃g K_{n - i} ⊕_g i K_1`;
- for `1 ≤ i`, the upper bound holds whenever `Gᶜ` is not isomorphic to `K_i ⊕_g (n - i) K_1`.

## Main declarations

- **Brouwer–Haemers / Farber–Kaminer bounds**:
  `SimpleGraph.ascLapEigenvalue_farber_kaminer_lower_of_subset`,
  `SimpleGraph.ascLapEigenvalue_farber_kaminer_upper_of_subset`,
  `SimpleGraph.ascLapEigenvalue_farber_kaminer_lower`,
  `SimpleGraph.ascLapEigenvalue_farber_kaminer_upper`,
  `SimpleGraph.le_algebraicConnectivity_add_card`,
  `SimpleGraph.maxLapEigenvalue_le_sortedDegreeSeq_add_card_sub_two`,
  `SimpleGraph.iso_clique_sum_bot_iff_ascLapEigenvalue_lt`.
- **Witnesses**: `SimpleGraph.farber_kaminer_witness_cycle_four`,
  `SimpleGraph.farber_kaminer_sharp_complete_split_witness`.
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

section InductionCore

private lemma degree_top_apply {W : Type*} [Fintype W] [DecidableEq W] (w : W) :
    (⊤ : SimpleGraph W).degree w = Fintype.card W - 1 := by
  rw [← card_neighborFinset_eq_degree,
    show (⊤ : SimpleGraph W).neighborFinset w = Finset.univ.erase w by ext x; simp,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]

private lemma card_coe_set {V : Type*} (S : Finset V) [Fintype (S : Set V)] :
    Fintype.card (S : Set V) = S.card := by
  convert Fintype.card_coe S

private lemma farber_kaminer_upper_k_top {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Finset V) {n k : ℕ}
    (hcard : Fintype.card V = n) (hk1 : 1 ≤ k) (hk_top : k = n - 1) (hk2 : 2 ≤ k)
    (hLcard : L.card = k) (hdegL : ∀ u ∈ L, H.degree u ≤ 1)
    (hnoiso : ¬ Nonempty
      (Hᶜ ≃g (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - k))))) :
    H.ascLapEigenvalue ⟨k, by omega⟩ ≤ (1 : ℝ) + (k : ℝ) - 1 := by
  classical
  have hScard : (Lᶜ : Finset V).card = 1 := by
    have := Finset.card_add_card_compl L; omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hScard
  have hk_lt_card : k < Fintype.card V := by omega
  have h1_le_card : 1 ≤ Fintype.card V := by omega
  have hidx_max : (⟨k, hk_lt_card⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - 1, Nat.sub_lt h1_le_card Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  by_cases hall_adj : ∀ u ∈ L, H.Adj s u
  · exfalso
    apply hnoiso
    have hnbr_s : ∀ u ∈ L, H.neighborFinset u = {s} := fun u hu ↦ by
      have hsub : {s} ⊆ H.neighborFinset u := Finset.singleton_subset_iff.mpr
        ((H.mem_neighborFinset u s).mpr (hall_adj u hu).symm)
      have hcard_le : (H.neighborFinset u).card ≤ ({s} : Finset V).card := by
        rw [H.card_neighborFinset_eq_degree, Finset.card_singleton]
        exact hdegL u hu
      exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
    refine exists_iso_top_sum_bot_of_partition Hᶜ L hLcard
      (by rw [hs, Finset.card_singleton]; omega) ?_ ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ hne
      rw [compl_adj]
      refine ⟨hne, fun hadj ↦ ?_⟩
      have hmem : u₂ ∈ H.neighborFinset u₁ := (H.mem_neighborFinset u₁ u₂).mpr hadj
      rw [hnbr_s u₁ hu₁, Finset.mem_singleton] at hmem
      have hsL : s ∉ L := by
        have h1 : s ∈ (Lᶜ : Finset V) := hs ▸ Finset.mem_singleton_self s
        exact Finset.mem_compl.mp h1
      exact hsL (hmem ▸ hu₂)
    · intro u hu w hw hadj
      rw [hs, Finset.mem_singleton] at hw
      subst hw
      exact ((compl_adj _ _ _).mp hadj).2 (hall_adj u hu).symm
    · intro s₁ hs₁ s₂ hs₂ hadj
      rw [hs, Finset.mem_singleton] at hs₁ hs₂
      subst hs₁; subst hs₂
      exact ((compl_adj _ _ _).mp hadj).1 rfl
  · push Not at hall_adj
    obtain ⟨u₀, hu₀L, hnadj_s⟩ := hall_adj
    by_cases hu₀0 : H.degree u₀ = 0
    · have her := H.ascLapEigenvalue_erase_isolated u₀ hu₀0 hk1 (by omega)
      let V' : Set V := {w : V | w ≠ u₀}
      have hcv : Fintype.card V' = Fintype.card V - 1 := by
        change Fintype.card {x : V // ¬ x = u₀} = Fintype.card V - 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq u₀]
      have hle_n1 := (H.induce V').ascLapEigenvalue_le_card ⟨k - 1, by rw [hcv]; omega⟩
      have hfin : (H.induce V').ascLapEigenvalue ⟨k - 1, by rw [hcv]; omega⟩ ≤ (n - 1 : ℝ) := by
        have hcast : (Fintype.card V' : ℝ) = (n : ℝ) - 1 := by
          rw [hcv, hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        exact hle_n1.trans_eq hcast
      have hrhs : (n : ℝ) - 1 = (1 : ℝ) + (k : ℝ) - 1 := by
        rw [hk_top, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      exact (her.trans hfin).trans_eq hrhs
    · have hu₀1 : H.degree u₀ = 1 := by have := hdegL u₀ hu₀L; omega
      obtain ⟨u₁, hu₁_nbr⟩ := Finset.card_eq_one.mp (H.card_neighborFinset_eq_degree u₀ ▸ hu₀1)
      have hadj01 : H.Adj u₀ u₁ := (H.mem_neighborFinset u₀ u₁).mp
        (hu₁_nbr ▸ Finset.mem_singleton_self u₁)
      have hne01 : u₀ ≠ u₁ := hadj01.ne
      have hu₁L : u₁ ∈ L := by
        by_contra hnL
        have hwS : u₁ ∈ (Lᶜ : Finset V) := Finset.mem_compl.mpr hnL
        rw [hs, Finset.mem_singleton] at hwS
        exact hnadj_s (hwS ▸ hadj01.symm)
      have hnbr₁ : H.neighborFinset u₁ = {u₀} := by
        have hsub : {u₀} ⊆ H.neighborFinset u₁ := Finset.singleton_subset_iff.mpr
          ((H.mem_neighborFinset u₁ u₀).mpr hadj01.symm)
        have hle1 : (H.neighborFinset u₁).card ≤ ({u₀} : Finset V).card := by
          rw [H.card_neighborFinset_eq_degree, Finset.card_singleton]
          exact hdegL u₁ hu₁L
        exact (Finset.eq_of_subset_of_card_le hsub hle1).symm
      let P : Finset V := {u₀, u₁}
      let S_P : Set V := (Pᶜ : Finset V)
      let H'' := H.induce S_P
      have hP_card : P.card = 2 := Finset.card_pair hne01
      have hPc_card : Fintype.card S_P = n - 2 := by
        have h1 : Fintype.card S_P = (Pᶜ : Finset V).card := card_coe_set Pᶜ
        have := Finset.card_add_card_compl P
        omega
      have hquad_le : ∀ y : V → ℝ,
          y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y) ≤ ((n : ℝ) - 1) * (y ⬝ᵥ y) := fun y ↦ by
        let y'' : S_P → ℝ := fun w ↦ y w.1
        have hH'' := H''.dotProduct_lapMatrix_mulVec_le_card y''
        rw [hPc_card] at hH''
        rw [← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ y]
        rw [← Matrix.toLinearMap₂'_apply', H''.lapMatrix_toLinearMap₂' ℝ y''] at hH''
        have hsplit : ∀ g : V → ℝ,
            (∑ w : V, g w) = g u₀ + g u₁ + ∑ w : S_P, g w.1 := fun g ↦ by
          rw [← Finset.sum_add_sum_compl P g, Finset.sum_pair hne01, ← Finset.sum_coe_sort Pᶜ g]
          congr 1
        have hno_cross : ∀ u ∈ P, ∀ w ∈ Pᶜ, ¬ H.Adj u w := fun u hu w hw hadj ↦ by
          have hwP : w ∉ P := Finset.mem_compl.mp hw
          rcases Finset.mem_insert.mp hu with hu0 | hu'
          · rw [hu0] at hadj
            have hmem : w ∈ H.neighborFinset u₀ := (H.mem_neighborFinset u₀ w).mpr hadj
            rw [hu₁_nbr, Finset.mem_singleton] at hmem
            exact hwP (hmem ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
          · rw [Finset.mem_singleton.mp hu'] at hadj
            have hmem : w ∈ H.neighborFinset u₁ := (H.mem_neighborFinset u₁ w).mpr hadj
            rw [hnbr₁, Finset.mem_singleton] at hmem
            exact hwP (hmem ▸ Finset.mem_insert_self u₀ {u₁})
        have hsum_eq :
            (∑ w₁ : V, ∑ w₂ : V, if H.Adj w₁ w₂ then (y w₁ - y w₂) ^ 2 else 0) =
              2 * (y u₀ - y u₁) ^ 2 +
                ∑ w₁ : S_P, ∑ w₂ : S_P,
                  if H''.Adj w₁ w₂ then (y'' w₁ - y'' w₂) ^ 2 else 0 := by
          let f : V → V → ℝ := fun w₁ w₂ ↦ if H.Adj w₁ w₂ then (y w₁ - y w₂) ^ 2 else 0
          change (∑ w₁ : V, ∑ w₂ : V, f w₁ w₂) = _
          have hrow_u0 : ∑ w₂ : V, f u₀ w₂ = (y u₀ - y u₁) ^ 2 := by
            rw [hsplit (f u₀)]
            have h0 : f u₀ u₀ = 0 := by simp [f]
            have h1 : f u₀ u₁ = (y u₀ - y u₁) ^ 2 := by simp [f, hadj01]
            have hc : ∑ w₂ : S_P, f u₀ w₂.1 = 0 := Finset.sum_eq_zero fun w₂ _ ↦ by
              simp [f, hno_cross u₀ (Finset.mem_insert_self u₀ {u₁}) w₂.1 w₂.2]
            rw [h0, h1, hc]; ring
          have hrow_u1 : ∑ w₂ : V, f u₁ w₂ = (y u₀ - y u₁) ^ 2 := by
            rw [hsplit (f u₁)]
            have h0 : f u₁ u₀ = (y u₀ - y u₁) ^ 2 := by
              simp only [f, hadj01.symm, ↓reduceIte]; ring
            have h1 : f u₁ u₁ = 0 := by simp [f]
            have hc : ∑ w₂ : S_P, f u₁ w₂.1 = 0 := Finset.sum_eq_zero fun w₂ _ ↦ by
              simp [f, hno_cross u₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
                w₂.1 w₂.2]
            rw [h0, h1, hc]; ring
          have hrow_Pc : ∀ w₁ : S_P,
              ∑ w₂ : V, f w₁.1 w₂ = ∑ w₂ : S_P, f w₁.1 w₂.1 := fun w₁ ↦ by
            rw [hsplit (f w₁.1)]
            have h0 : f w₁.1 u₀ = 0 := by
              dsimp only [f]
              split_ifs with h
              · exact absurd h.symm
                  (hno_cross u₀ (Finset.mem_insert_self u₀ {u₁}) w₁.1 w₁.2)
              · rfl
            have h1 : f w₁.1 u₁ = 0 := by
              dsimp only [f]
              split_ifs with h
              · exact absurd h.symm
                  (hno_cross u₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
                    w₁.1 w₁.2)
              · rfl
            rw [h0, h1, zero_add, zero_add]
          rw [hsplit, hrow_u0, hrow_u1]
          simp_rw [hrow_Pc]
          have hsub_eq : (∑ w₁ : S_P, ∑ w₂ : S_P, f w₁.1 w₂.1) =
              ∑ w₁ : S_P, ∑ w₂ : S_P,
                if H''.Adj w₁ w₂ then (y'' w₁ - y'' w₂) ^ 2 else 0 := rfl
          rw [hsub_eq]; ring
        have hdot_split : y ⬝ᵥ y = y u₀ ^ 2 + y u₁ ^ 2 + y'' ⬝ᵥ y'' := by
          have h := hsplit (fun w ↦ y w * y w)
          change y ⬝ᵥ y = _
          rw [dotProduct, h]
          simp only [dotProduct, y'', ← sq]
        have hsq_le : (y u₀ - y u₁) ^ 2 ≤ 2 * (y u₀ ^ 2 + y u₁ ^ 2) := by
          nlinarith [sq_nonneg (y u₀ + y u₁)]
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        have hdot_nn : 0 ≤ y'' ⬝ᵥ y'' := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hn_sub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]
        rw [hn_sub2] at hH''
        have h2_le : (2 : ℝ) * (y u₀ ^ 2 + y u₁ ^ 2) ≤
            ((n : ℝ) - 1) * (y u₀ ^ 2 + y u₁ ^ 2) := by
          nlinarith [sq_nonneg (y u₀), sq_nonneg (y u₁)]
        have hV''_le : ((n : ℝ) - 2) * (y'' ⬝ᵥ y'') ≤ ((n : ℝ) - 1) * (y'' ⬝ᵥ y'') :=
          mul_le_mul_of_nonneg_right (by linarith) hdot_nn
        rw [hsum_eq, hdot_split]
        linarith
      have hmax_le := maxLapEigenvalue_le_of_forall_dotProduct_le H
        (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith) hquad_le
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rw [hidx_max, ascLapEigenvalue_last_eq_maxLapEigenvalue]
      have hrhs : (n : ℝ) - 1 = (1 : ℝ) + (k : ℝ) - 1 := by
        rw [hk_top, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      exact hmax_le.trans_eq hrhs

private lemma ascLapEigenvalue_farber_kaminer_upper_core :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (L : Finset V) (k d' : ℕ)
      (hcard : Fintype.card V = n), 1 ≤ k → (hk : k < n) →
      L.card = k → (∀ u ∈ L, H.degree u ≤ d') →
        ¬ Nonempty (Hᶜ ≃g (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - k)))) →
          H.ascLapEigenvalue ⟨k, by omega⟩ ≤ (d' : ℝ) + (k : ℝ) - 1 := by
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  intro V _ H _ L k d' hcard hk1 hk hLcard hdegL hnoiso
  classical
  -- Branch 1: `d' = 0`
  by_cases hd0 : d' = 0
  · have hisol : ∀ u ∈ L, ∀ w : V, ¬ H.Adj u w := fun u hu w hadj ↦ by
      have h1 := (H.degree_pos_iff_exists_adj u).mpr ⟨w, hadj⟩
      have h2 := hdegL u hu
      omega
    have hle0 := ascLapEigenvalue_le_zero_of_isolated_subset H L (by omega) hisol
    have hcast : (⟨L.card, by omega⟩ : Fin (Fintype.card V)) = ⟨k, by omega⟩ := Fin.ext hLcard
    rw [hcast] at hle0
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [hd0, Nat.cast_zero, zero_add]
    linarith
  -- Branch 2: `n - k + 1 ≤ d'`
  · have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero hd0
    by_cases hd_big : n - k + 1 ≤ d'
    · have hle_n : H.ascLapEigenvalue ⟨k, by omega⟩ ≤ (n : ℝ) := by
        simpa [hcard] using H.ascLapEigenvalue_le_card ⟨k, by omega⟩
      have hreal : (n : ℝ) ≤ (d' : ℝ) + (k : ℝ) - 1 := by
        have : (n + 1 : ℕ) ≤ d' + k := by omega
        have h1 : (n : ℝ) + 1 ≤ (d' : ℝ) + (k : ℝ) := by exact_mod_cast this
        linarith
      exact hle_n.trans hreal
    -- Now `1 ≤ d' ≤ n - k`
    · have hd_le : d' ≤ n - k := by omega
      -- Branch 3: `k = 1`
      by_cases hk_one : k = 1
      · subst hk_one
        obtain ⟨u, hu⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
        have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hH_ne : H ≠ ⊤ := fun htop ↦ by
          apply hnoiso
          have hHc : Hᶜ = ⊥ := by rw [htop, compl_top]
          exact exists_iso_top_sum_bot_of_partition Hᶜ {u} (Finset.card_singleton u)
            (by have := Finset.card_compl_add_card {u}; simp only [Finset.card_singleton,
              hcard] at this ⊢; omega)
            (fun u₁ hu₁ u₂ hu₂ hne ↦ absurd
              ((Finset.mem_singleton.mp hu₁).trans (Finset.mem_singleton.mp hu₂).symm) hne)
            (fun _ _ _ _ hadj ↦ by rw [hHc] at hadj; exact hadj)
            (fun _ _ _ _ hadj ↦ by rw [hHc] at hadj; exact hadj)
        have hFied := H.algebraicConnectivity_le_minDegree_of_ne_top hH_ne u
        have hidx : (⟨1, by omega⟩ : Fin (Fintype.card V)) = ⟨1, Fintype.one_lt_card⟩ := rfl
        rw [hidx, ascLapEigenvalue_one_eq_algebraicConnectivity]
        have hdu : (H.degree u : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hdegL u hu
        have hn1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
        linarith
      -- Branch 4: `k = n - 1`
      · have hk2 : 2 ≤ k := by omega
        by_cases hk_top : k = n - 1
        · have hd1_eq : d' = 1 := by omega
          have h := farber_kaminer_upper_k_top H L hcard hk1 hk_top hk2 hLcard
            (fun u hu ↦ hd1_eq ▸ hdegL u hu) hnoiso
          rw [hd1_eq, Nat.cast_one]
          exact h
        -- Branch 5: `2 ≤ k ≤ n - 2`, `1 ≤ d' ≤ n - k`
        · have hk_ub : k ≤ n - 2 := by omega
          -- Step 5a: isolated vertex in `H`
          by_cases hex_isol : ∃ v : V, H.degree v = 0
          · obtain ⟨v, hv⟩ := hex_isol
            have her := H.ascLapEigenvalue_erase_isolated v hv hk1 (by omega)
            let V' : Set V := {w : V | w ≠ v}
            let H₀ := H.induce V'
            have hcv : Fintype.card V' = n - 1 := by
              change Fintype.card {x : V // ¬ x = v} = n - 1
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v, hcard]
            let Lsub : Finset V' := Finset.univ.filter (fun w : V' ↦ w.1 ∈ L)
            have hLsub_card : k - 1 ≤ Lsub.card := by
              have hinj : Function.Injective (Subtype.val : V' → V) := Subtype.coe_injective
              have himg : Lsub.image Subtype.val = L.erase v := by
                ext w
                simp only [Lsub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, Subtype.exists, V', Set.mem_ofPred_eq]
                exact ⟨fun ⟨a, ha, hmem, ha_eq⟩ ↦ ⟨ha_eq ▸ ha, ha_eq ▸ hmem⟩,
                  fun ⟨hw, hwL⟩ ↦ ⟨w, hw, hwL, rfl⟩⟩
              rw [← Finset.card_image_of_injective Lsub hinj, himg]
              exact (Finset.pred_card_le_card_erase).trans' (by omega)
            obtain ⟨L', hL'sub, hL'card⟩ := Finset.exists_subset_card_eq hLsub_card
            have hdegL' : ∀ w ∈ L', H₀.degree w ≤ d' := fun w hw ↦ by
              have hwL : w.1 ∈ L := (Finset.mem_filter.mp (hL'sub hw)).2
              have hsub : (H₀.neighborFinset w).image Subtype.val ⊆ H.neighborFinset w.1 := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                exact (H.mem_neighborFinset w.1 y.1).mpr ((H₀.mem_neighborFinset w y).mp hy)
              have hle : H₀.degree w ≤ H.degree w.1 := by
                rw [← H₀.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
                  ← Finset.card_image_of_injective _ Subtype.coe_injective]
                exact Finset.card_le_card hsub
              exact hle.trans (hdegL w.1 hwL)
            by_cases hiso0 : Nonempty (H₀ᶜ ≃g
                (⊤ : SimpleGraph (Fin (k - 1))) ⊕g (⊥ : SimpleGraph (Fin (n - 1 - (k - 1)))))
            · obtain ⟨e⟩ := hiso0
              have hnk : n - 1 - (k - 1) = n - k := by omega
              have hmin0 : ∀ w : V', n - k ≤ H₀.degree w := fun w ↦ by
                have hcompl_deg : H₀ᶜ.degree w = k - 2 ∨ H₀ᶜ.degree w = 0 := by
                  rw [← e.degree_eq w]
                  cases hcw : e w with
                  | inl a =>
                    left
                    rw [degree_sum_inl a, degree_top_apply, Fintype.card_fin]
                    omega
                  | inr b =>
                    right
                    have h1 : ((⊤ : SimpleGraph (Fin (k - 1))) ⊕g
                        (⊥ : SimpleGraph (Fin (n - 1 - (k - 1))))).degree (.inr b) =
                        (⊥ : SimpleGraph (Fin (n - 1 - (k - 1)))).degree b :=
                      degree_sum_inr (G := (⊤ : SimpleGraph (Fin (k - 1))))
                        (H := (⊥ : SimpleGraph (Fin (n - 1 - (k - 1))))) b
                    rw [h1, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
                      Finset.eq_empty_iff_forall_notMem]
                    simp
                have hc := H₀.degree_compl w
                have hlt := H₀.degree_lt_card_verts w
                rw [hcv] at hc hlt
                rcases hcompl_deg with h | h <;> omega
              obtain ⟨w₀, hw₀⟩ : L'.Nonempty := Finset.card_pos.mp (by omega)
              have hd_eq : d' = n - k := by
                have := hmin0 w₀
                have := hdegL' w₀ hw₀
                omega
              have hle_n1 := H₀.ascLapEigenvalue_le_card ⟨k - 1, by rw [hcv]; omega⟩
              have hcast : (Fintype.card V' : ℝ) = (n : ℝ) - 1 := by
                rw [hcv, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              have hrhs : (n : ℝ) - 1 = (d' : ℝ) + (k : ℝ) - 1 := by
                rw [hd_eq, Nat.cast_sub (by omega : k ≤ n)]; ring
              exact (her.trans (hle_n1.trans_eq hcast)).trans_eq hrhs
            · have hIH := ih (n - 1) (by omega) V' H₀ L' (k - 1) d' hcv (by omega) (by omega)
                hL'card hdegL' hiso0
              have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                rw [Nat.cast_sub hk1, Nat.cast_one]
              rw [hcast] at hIH
              linarith
          -- Step 5b: universal vertex in `H`
          · by_cases hex_univ : ∃ v : V, H.degree v = n - 1
            · obtain ⟨v, hv⟩ := hex_univ
              have her := H.ascLapEigenvalue_erase_universal v (hcard ▸ hv) (k := k) (by omega)
              dsimp only at her
              let V' : Set V := {w : V | w ≠ v}
              let H₀ := H.induce V'
              have hcv : Fintype.card V' = n - 1 := by
                change Fintype.card {x : V // ¬ x = v} = n - 1
                rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v, hcard]
              have hv_not_L : v ∉ L := fun hvL ↦ by have := hdegL v hvL; omega
              let L' : Finset V' := Finset.univ.filter (fun w : V' ↦ w.1 ∈ L)
              have hL'card : L'.card = k := by
                have hinj : Function.Injective (Subtype.val : V' → V) := Subtype.coe_injective
                have himg : L'.image Subtype.val = L := by
                  ext w
                  simp only [L', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                    Subtype.exists, V', Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
                  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun h ↦ hv_not_L (h ▸ hw), hw⟩⟩
                rw [← Finset.card_image_of_injective L' hinj, himg, hLcard]
              have hadj_v : ∀ w : V, w ≠ v → H.Adj v w := fun w hw ↦ by
                have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun x hx ↦
                  Finset.mem_erase.mpr ⟨((H.mem_neighborFinset v x).mp hx).ne', Finset.mem_univ x⟩
                have hcard_eq : (Finset.univ.erase v).card ≤ (H.neighborFinset v).card := by
                  rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
                    Finset.card_univ, hcard, hv]
                have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq
                exact (H.mem_neighborFinset v w).mp
                  (heq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
              have hdegL' : ∀ w ∈ L', H₀.degree w ≤ d' - 1 := fun w hw ↦ by
                have hwL : w.1 ∈ L := (Finset.mem_filter.mp hw).2
                have himg : (H₀.neighborFinset w).image Subtype.val ⊆
                    (H.neighborFinset w.1).erase v := by
                  intro x hx
                  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                  exact Finset.mem_erase.mpr
                    ⟨y.2, (H.mem_neighborFinset w.1 y.1).mpr ((H₀.mem_neighborFinset w y).mp hy)⟩
                have hv_mem : v ∈ H.neighborFinset w.1 :=
                  (H.mem_neighborFinset w.1 v).mpr (hadj_v w.1 w.2).symm
                have hle : H₀.degree w ≤ H.degree w.1 - 1 := by
                  rw [← H₀.card_neighborFinset_eq_degree,
                    ← Finset.card_image_of_injective _ Subtype.coe_injective]
                  refine (Finset.card_le_card himg).trans_eq ?_
                  rw [Finset.card_erase_of_mem hv_mem, H.card_neighborFinset_eq_degree]
                exact hle.trans (Nat.sub_le_sub_right (hdegL w.1 hwL) 1)
              have hiso0 : ¬ Nonempty (H₀ᶜ ≃g
                  (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - 1 - k)))) := by
                rintro ⟨e⟩
                apply hnoiso
                let L₀ : Finset V :=
                  (Finset.univ.filter (fun w : V' ↦ (e w).isLeft)).image Subtype.val
                have hL₀card : L₀.card = k := by
                  rw [Finset.card_image_of_injective _ Subtype.coe_injective]
                  have hsum_eq : (Finset.univ.filter (fun w : V' ↦ (e w).isLeft)).card =
                      (Finset.univ.filter (fun x : Fin k ⊕ Fin (n - 1 - k) ↦ x.isLeft)).card :=
                    Finset.card_bij (fun w _ ↦ e w)
                      (fun w hw ↦ Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                      (fun w₁ _ w₂ _ h ↦ e.injective h)
                      (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩,
                        e.apply_symm_apply x⟩)
                  rw [hsum_eq]
                  have hfilt : Finset.univ.filter (fun x : Fin k ⊕ Fin (n - 1 - k) ↦ x.isLeft) =
                      Finset.univ.image Sum.inl := by
                    ext x; cases x <;> simp
                  rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective,
                    Finset.card_univ, Fintype.card_fin]
                refine exists_iso_top_sum_bot_of_partition Hᶜ L₀ hL₀card
                  (by have := Finset.card_add_card_compl L₀; omega) ?_ ?_ ?_
                · intro u₁ hu₁ u₂ hu₂ hne
                  rcases Finset.mem_image.mp hu₁ with ⟨w₁, hw₁, rfl⟩
                  rcases Finset.mem_image.mp hu₂ with ⟨w₂, hw₂, rfl⟩
                  have hw₁L := (Finset.mem_filter.mp hw₁).2
                  have hw₂L := (Finset.mem_filter.mp hw₂).2
                  rcases hcw₁ : e w₁ with a₁ | b₁ <;> simp [hcw₁] at hw₁L
                  rcases hcw₂ : e w₂ with a₂ | b₂ <;> simp [hcw₂] at hw₂L
                  have hne_a : a₁ ≠ a₂ := fun h ↦ hne <| congrArg Subtype.val <|
                    e.injective (hcw₁.trans (congrArg Sum.inl h |>.trans hcw₂.symm))
                  have hadj_sum : ((⊤ : SimpleGraph (Fin k)) ⊕g
                      (⊥ : SimpleGraph (Fin (n - 1 - k)))).Adj (e w₁) (e w₂) := by
                    rw [hcw₁, hcw₂, sum_adj_inl, top_adj]; exact hne_a
                  have hadj0 : H₀ᶜ.Adj w₁ w₂ := e.map_rel_iff.mp hadj_sum
                  rw [compl_adj] at hadj0 ⊢
                  exact ⟨hne, hadj0.2⟩
                · intro u hu w hw hadj
                  rcases Finset.mem_image.mp hu with ⟨w₁, hw₁, rfl⟩
                  by_cases hwv : w = v
                  · subst hwv
                    exact ((compl_adj _ _ _).mp hadj).2 (hadj_v w₁.1 w₁.2).symm
                  · let w₂ : V' := ⟨w, hwv⟩
                    have hw₂_not : ¬ (e w₂).isLeft := fun hl ↦
                      (Finset.mem_compl.mp hw) (Finset.mem_image.mpr
                        ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
                    have hw₁L := (Finset.mem_filter.mp hw₁).2
                    rcases hcw₁ : e w₁ with a₁ | b₁ <;> simp [hcw₁] at hw₁L
                    rcases hcw₂ : e w₂ with a₂ | b₂ <;> simp [hcw₂] at hw₂_not
                    have hne12 : w₁ ≠ w₂ := fun h ↦ by
                      have hwu : w = w₁.1 := (congrArg Subtype.val h).symm
                      exact (Finset.mem_compl.mp hw) (hwu ▸ hu)
                    have hadj0 : H₀ᶜ.Adj w₁ w₂ := ⟨hne12, ((compl_adj _ _ _).mp hadj).2⟩
                    have hadj_sum : ((⊤ : SimpleGraph (Fin k)) ⊕g
                        (⊥ : SimpleGraph (Fin (n - 1 - k)))).Adj (e w₁) (e w₂) :=
                      e.map_rel_iff.mpr hadj0
                    rw [hcw₁, hcw₂, sum_adj] at hadj_sum
                    exact hadj_sum
                · intro s₁ hs₁ s₂ hs₂ hadj
                  by_cases hs₁v : s₁ = v
                  · subst hs₁v
                    exact ((compl_adj _ _ _).mp hadj).2
                      (hadj_v s₂ ((compl_adj _ _ _).mp hadj).1.symm)
                  · by_cases hs₂v : s₂ = v
                    · subst hs₂v
                      exact ((compl_adj _ _ _).mp hadj).2
                        (hadj_v s₁ ((compl_adj _ _ _).mp hadj).1).symm
                    · let w₁ : V' := ⟨s₁, hs₁v⟩
                      let w₂ : V' := ⟨s₂, hs₂v⟩
                      have hw₁_not : ¬ (e w₁).isLeft := fun hl ↦
                        (Finset.mem_compl.mp hs₁) (Finset.mem_image.mpr
                          ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
                      have hw₂_not : ¬ (e w₂).isLeft := fun hl ↦
                        (Finset.mem_compl.mp hs₂) (Finset.mem_image.mpr
                          ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
                      rcases hcw₁ : e w₁ with a₁ | b₁ <;> simp [hcw₁] at hw₁_not
                      rcases hcw₂ : e w₂ with a₂ | b₂ <;> simp [hcw₂] at hw₂_not
                      have hne12 : w₁ ≠ w₂ := fun h ↦
                        ((compl_adj _ _ _).mp hadj).1 (congrArg Subtype.val h)
                      have hadj0 : H₀ᶜ.Adj w₁ w₂ := ⟨hne12, ((compl_adj _ _ _).mp hadj).2⟩
                      have hadj_sum := e.map_rel_iff.mpr hadj0
                      rw [hcw₁, hcw₂, sum_adj_inr, bot_adj] at hadj_sum
                      exact hadj_sum
              have hIH := ih (n - 1) (by omega) V' H₀ L' k (d' - 1) hcv hk1 (by omega)
                hL'card hdegL' hiso0
              have hcast : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by
                rw [Nat.cast_sub hd1, Nat.cast_one]
              rw [hcast] at hIH
              linarith
            -- Step 5c: saturate `Lᶜ` to clique `H⁺`
            · let S : Finset V := Lᶜ
              have hcomplS : L.card + S.card = Fintype.card V := Finset.card_add_card_compl L
              have hS2 : 2 ≤ S.card := by omega
              let Hplus : SimpleGraph V :=
                { Adj := fun u v ↦ H.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
                  symm := ⟨fun u v h ↦ by
                    rcases h with h | ⟨hne, hu, hv⟩
                    · exact Or.inl h.symm
                    · exact Or.inr ⟨hne.symm, hv, hu⟩⟩
                  loopless := ⟨fun u h ↦ by
                    rcases h with h | ⟨hne, _, _⟩
                    · exact H.loopless.irrefl u h
                    · exact hne rfl⟩ }
              have hH_le : H ≤ Hplus := fun _ _ h ↦ Or.inl h
              have hdegL_plus : ∀ u ∈ L, Hplus.degree u ≤ d' := fun u hu ↦ by
                have heq : Hplus.neighborFinset u = H.neighborFinset u := by
                  ext w
                  simp only [mem_neighborFinset, Hplus]
                  have huS : u ∉ S := Finset.mem_compl.not.mpr (not_not.mpr hu)
                  tauto
                rw [← Hplus.card_neighborFinset_eq_degree, heq, H.card_neighborFinset_eq_degree]
                exact hdegL u hu
              have hmono := ascLapEigenvalue_mono_of_le hH_le ⟨k, by omega⟩
              by_cases hnonuniv : ∀ s ∈ S, (L.filter fun u ↦ Hplus.Adj u s).card ≤ k - 1
              · have hScard_eq : S.card = n - k := by omega
                have hsec := ascLapEigenvalue_le_of_nonuniv_compl Hplus L (by omega)
                  (hLcard ▸ hk2) hS2 hd1 (hd_le.trans_eq hScard_eq.symm)
                  hdegL_plus (hLcard ▸ hnonuniv)
                have hidx : (⟨L.card, by omega⟩ : Fin (Fintype.card V)) = ⟨k, by omega⟩ :=
                  Fin.ext hLcard
                rw [hidx, hLcard] at hsec
                exact hmono.trans hsec
              · push Not at hnonuniv
                obtain ⟨s, hsS, hs_gt⟩ := hnonuniv
                have hs_all : ∀ u ∈ L, Hplus.Adj u s := fun u hu ↦ by
                  by_contra hn
                  have hsub : (L.filter fun u ↦ Hplus.Adj u s) ⊆ L.erase u := fun w hw ↦
                    Finset.mem_erase.mpr
                      ⟨fun hweq ↦ hn (hweq ▸ (Finset.mem_filter.mp hw).2),
                       (Finset.mem_filter.mp hw).1⟩
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hu, hLcard] at hle
                  omega
                have hs_univ : Hplus.degree s = Fintype.card V - 1 := by
                  have heq : Hplus.neighborFinset s = Finset.univ.erase s := by
                    ext w
                    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
                    constructor
                    · exact fun h ↦ h.ne'
                    · intro hne
                      by_cases hwL : w ∈ L
                      · exact (hs_all w hwL).symm
                      · exact Or.inr ⟨hne.symm, hsS, Finset.mem_compl.mpr hwL⟩
                  rw [← Hplus.card_neighborFinset_eq_degree, heq,
                    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
                have her := Hplus.ascLapEigenvalue_erase_universal s hs_univ (k := k) (by omega)
                dsimp only at her
                let V' : Set V := {w : V | w ≠ s}
                let H₀ := Hplus.induce V'
                have hcv : Fintype.card V' = n - 1 := by
                  change Fintype.card {x : V // ¬ x = s} = n - 1
                  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq s, hcard]
                have hs_not_L : s ∉ L := Finset.mem_compl.mp hsS
                let L' : Finset V' := Finset.univ.filter (fun w : V' ↦ w.1 ∈ L)
                have hL'card : L'.card = k := by
                  have hinj : Function.Injective (Subtype.val : V' → V) := Subtype.coe_injective
                  have himg : L'.image Subtype.val = L := by
                    ext w
                    simp only [L', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                      Subtype.exists, V', Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
                    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun h ↦ hs_not_L (h ▸ hw), hw⟩⟩
                  rw [← Finset.card_image_of_injective L' hinj, himg, hLcard]
                have hdegL' : ∀ w ∈ L', H₀.degree w ≤ d' - 1 := fun w hw ↦ by
                  have hwL : w.1 ∈ L := (Finset.mem_filter.mp hw).2
                  have himg : (H₀.neighborFinset w).image Subtype.val ⊆
                      (Hplus.neighborFinset w.1).erase s := by
                    intro x hx
                    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                    exact Finset.mem_erase.mpr
                      ⟨y.2, (Hplus.mem_neighborFinset w.1 y.1).mpr
                        ((H₀.mem_neighborFinset w y).mp hy)⟩
                  have hs_mem : s ∈ Hplus.neighborFinset w.1 :=
                    (Hplus.mem_neighborFinset w.1 s).mpr (hs_all w.1 hwL)
                  have hle : H₀.degree w ≤ Hplus.degree w.1 - 1 := by
                    rw [← H₀.card_neighborFinset_eq_degree,
                      ← Finset.card_image_of_injective _ Subtype.coe_injective]
                    refine (Finset.card_le_card himg).trans_eq ?_
                    rw [Finset.card_erase_of_mem hs_mem, Hplus.card_neighborFinset_eq_degree]
                  exact hle.trans (Nat.sub_le_sub_right (hdegL_plus w.1 hwL) 1)
                by_cases hiso0 : Nonempty (H₀ᶜ ≃g
                    (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - 1 - k))))
                · obtain ⟨e⟩ := hiso0
                  have hL'_isLeft : ∀ w ∈ L', (e w).isLeft := fun w hw ↦ by
                    have hc_deg : k - 1 ≤ H₀ᶜ.degree w := by
                      rw [H₀.degree_compl w, hcv]
                      have := hdegL' w hw
                      omega
                    cases hew : e w with
                    | inl a => simp
                    | inr b =>
                      exfalso
                      have hedeg : H₀ᶜ.degree w = 0 := by
                        rw [← e.degree_eq w, hew,
                          degree_sum_inr (G := (⊤ : SimpleGraph (Fin k)))
                            (H := (⊥ : SimpleGraph (Fin (n - 1 - k)))) b,
                          ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
                          Finset.eq_empty_iff_forall_notMem]
                        simp
                      omega
                  have hL'_bij : ∀ a : Fin k, ∃ w ∈ L', e w = .inl a := fun a ↦ by
                    let img : Finset (Fin k) :=
                      L'.attach.image fun w ↦ match e w.1 with
                        | .inl x => x
                        | .inr _ => a
                    have himg_card : img.card = k := by
                      rw [Finset.card_image_of_injective]
                      · rw [Finset.card_attach, hL'card]
                      · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
                        have hl₁ := hL'_isLeft w₁ hw₁
                        have hl₂ := hL'_isLeft w₂ hw₂
                        rcases hcw₁ : e w₁ with x₁ | y₁ <;> simp [hcw₁] at hl₁
                        rcases hcw₂ : e w₂ with x₂ | y₂ <;> simp [hcw₂] at hl₂
                        simp only [hcw₁, hcw₂] at h
                        subst h
                        exact Subtype.ext (e.injective (hcw₁.trans hcw₂.symm))
                    have himg_eq : img = Finset.univ :=
                      Finset.eq_univ_of_card img (by rw [himg_card, Fintype.card_fin])
                    have ha_mem : a ∈ img := himg_eq ▸ Finset.mem_univ a
                    rcases Finset.mem_image.mp ha_mem with ⟨⟨w, hw⟩, _, heq⟩
                    have hl := hL'_isLeft w hw
                    rcases hcw : e w with x | y <;> simp [hcw] at hl
                    simp only [hcw] at heq
                    exact ⟨w, hw, heq ▸ hcw⟩
                  have hS'_isRight : ∀ w : V', w ∉ L' → ¬ (e w).isLeft := fun w hw hl ↦ by
                    rcases hcw : e w with a | b <;> simp [hcw] at hl
                    obtain ⟨w₀, hw₀L, hw₀e⟩ := hL'_bij a
                    have heq : w = w₀ := e.injective (hcw.trans hw₀e.symm)
                    exact hw (heq ▸ hw₀L)
                  have hH_indep_L : ∀ u₁ ∈ L, ∀ u₂ ∈ L, u₁ ≠ u₂ → Hᶜ.Adj u₁ u₂ := by
                    intro u₁ hu₁ u₂ hu₂ hne
                    have hu₁s : u₁ ≠ s := fun h ↦ hs_not_L (h ▸ hu₁)
                    have hu₂s : u₂ ≠ s := fun h ↦ hs_not_L (h ▸ hu₂)
                    let w₁ : V' := ⟨u₁, hu₁s⟩
                    let w₂ : V' := ⟨u₂, hu₂s⟩
                    have hw₁ : w₁ ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
                    have hw₂ : w₂ ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩
                    have hl₁ := hL'_isLeft w₁ hw₁
                    have hl₂ := hL'_isLeft w₂ hw₂
                    rcases hcw₁ : e w₁ with a₁ | b₁ <;> simp [hcw₁] at hl₁
                    rcases hcw₂ : e w₂ with a₂ | b₂ <;> simp [hcw₂] at hl₂
                    have hne_a : a₁ ≠ a₂ := fun h ↦ hne <| congrArg Subtype.val <|
                      e.injective (hcw₁.trans (congrArg Sum.inl h |>.trans hcw₂.symm))
                    have hadj_sum : ((⊤ : SimpleGraph (Fin k)) ⊕g
                        (⊥ : SimpleGraph (Fin (n - 1 - k)))).Adj (e w₁) (e w₂) := by
                      rw [hcw₁, hcw₂, sum_adj_inl, top_adj]; exact hne_a
                    have hadj0 : H₀ᶜ.Adj w₁ w₂ := e.map_rel_iff.mp hadj_sum
                    rw [compl_adj] at hadj0 ⊢
                    exact ⟨hne, fun h ↦ hadj0.2 (Or.inl h)⟩
                  have hH_comp_LS : ∀ u ∈ L, ∀ w ∈ S, H.Adj u w := fun u hu w hw ↦ by
                    by_cases hws : w = s
                    · subst hws
                      rcases hs_all u hu with h | ⟨_, huS, _⟩
                      · exact h
                      · exact absurd huS (Finset.mem_compl.not.mpr (not_not.mpr hu))
                    · have hus : u ≠ s := fun h ↦ hs_not_L (h ▸ hu)
                      let w₁ : V' := ⟨u, hus⟩
                      let w₂ : V' := ⟨w, hws⟩
                      have hw₁ : w₁ ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                      have hw₂ : w₂ ∉ L' := fun hm ↦
                        (Finset.mem_compl.mp hw) (Finset.mem_filter.mp hm).2
                      have hl₁ := hL'_isLeft w₁ hw₁
                      have hr₂ := hS'_isRight w₂ hw₂
                      rcases hcw₁ : e w₁ with a₁ | b₁ <;> simp [hcw₁] at hl₁
                      rcases hcw₂ : e w₂ with a₂ | b₂ <;> simp [hcw₂] at hr₂
                      have hnadj_sum : ¬ ((⊤ : SimpleGraph (Fin k)) ⊕g
                          (⊥ : SimpleGraph (Fin (n - 1 - k)))).Adj (e w₁) (e w₂) := by
                        rw [hcw₁, hcw₂, sum_adj]; simp
                      have hnadj0 : ¬ H₀ᶜ.Adj w₁ w₂ := fun h ↦
                        hnadj_sum (e.map_rel_iff.mpr h)
                      have hne12 : w₁ ≠ w₂ := fun h ↦ by
                        have hwu : w = u := (congrArg Subtype.val h).symm
                        exact (Finset.mem_compl.mp hw) (hwu ▸ hu)
                      have hadj_plus : Hplus.Adj u w := by
                        by_contra hn
                        exact hnadj0 ⟨hne12, hn⟩
                      rcases hadj_plus with h | ⟨_, huS, _⟩
                      · exact h
                      · exact absurd huS (Finset.mem_compl.not.mpr (not_not.mpr hu))
                  obtain ⟨u₀, hu₀⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
                  have hd_eq : d' = n - k := by
                    have hsub : S ⊆ H.neighborFinset u₀ := fun w hw ↦
                      (H.mem_neighborFinset u₀ w).mpr (hH_comp_LS u₀ hu₀ w hw)
                    have hle : n - k ≤ H.degree u₀ := by
                      rw [← H.card_neighborFinset_eq_degree, show n - k = S.card by omega]
                      exact Finset.card_le_card hsub
                    have := hdegL u₀ hu₀
                    omega
                  obtain ⟨eH⟩ := exists_iso_top_sum_graph_of_partition Hᶜ L hLcard
                    (fun u₁ hu₁ u₂ hu₂ hne ↦ hH_indep_L u₁ hu₁ u₂ hu₂ hne)
                    (fun u hu w hw hadj ↦ ((compl_adj _ _ _).mp hadj).2 (hH_comp_LS u hu w hw))
                  have hLc_card : (Lᶜ : Finset V).card = n - k := by
                    have := Finset.card_add_card_compl L
                    omega
                  have hS_ne_bot : Hᶜ.induce (Lᶜ : Finset V) ≠ ⊥ := fun hbot ↦ by
                    apply hnoiso
                    have hbot' : ∀ s₁ ∈ Lᶜ, ∀ s₂ ∈ Lᶜ, ¬ Hᶜ.Adj s₁ s₂ := fun s₁ hs₁ s₂ hs₂ h ↦ by
                      have : (Hᶜ.induce (Lᶜ : Finset V)).Adj ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ := h
                      rw [hbot] at this
                      exact this
                    exact exists_iso_top_sum_bot_of_partition Hᶜ L hLcard hLc_card
                      (fun u₁ hu₁ u₂ hu₂ hne ↦ hH_indep_L u₁ hu₁ u₂ hu₂ hne)
                      (fun u hu w hw hadj ↦ ((compl_adj _ _ _).mp hadj).2 (hH_comp_LS u hu w hw))
                      hbot'
                  have hSc_card : Fintype.card ((Lᶜ : Finset V) : Set V) = n - k :=
                    (card_coe_set Lᶜ).trans hLc_card
                  have h1_le := one_le_ascLapEigenvalue_top_sum (A := Fin k)
                    (Hᶜ.induce ((Lᶜ : Finset V) : Set V))
                    (by rw [Fintype.card_fin]; exact hk1) (by rw [hSc_card]; omega) hS_ne_bot
                  have hk_le_n : k ≤ n := hk.le
                  have hre := ascLapEigenvalue_reindex eH
                    ⟨Fintype.card ((Lᶜ : Finset V) : Set V), by
                      rw [Fintype.card_sum, Fintype.card_fin]; omega⟩
                  have hidx_eq : Fin.cast (Fintype.card_congr eH.toEquiv).symm
                      ⟨Fintype.card ((Lᶜ : Finset V) : Set V), by
                        rw [Fintype.card_sum, Fintype.card_fin]; omega⟩ =
                      ⟨n - k, by rw [← hcard]; omega⟩ :=
                    Fin.ext (by dsimp; convert hSc_card)
                  rw [hidx_eq] at hre
                  have hHc_ge : 1 ≤ Hᶜ.ascLapEigenvalue ⟨n - k, by rw [← hcard]; omega⟩ := by
                    rw [← hre]
                    exact h1_le
                  have hadd := H.ascLapEigenvalue_add_compl (i := ⟨k, by omega⟩) hk1
                  have hidx_compl : (⟨Fintype.card V - k, by omega⟩ : Fin (Fintype.card V)) =
                      ⟨n - k, by rw [← hcard]; omega⟩ := Fin.ext (by simp [hcard])
                  rw [hidx_compl] at hadd
                  have hn_cast : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hcard
                  have hd_cast : (d' : ℝ) = (n : ℝ) - (k : ℝ) := by
                    rw [hd_eq, Nat.cast_sub (by omega : k ≤ n)]
                  linarith
                · have hIH := ih (n - 1) (by omega) V' H₀ L' k (d' - 1) hcv hk1 (by omega)
                    hL'card hdegL' hiso0
                  have hcast : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by
                    rw [Nat.cast_sub hd1, Nat.cast_one]
                  rw [hcast] at hIH
                  linarith

end InductionCore

/-! ### Brouwer–Haemers / Farber–Kaminer Unweighted Degree–Eigenvalue Bounds -/

section FarberKaminerUnweighted

variable {V : Type*} [Fintype V]

/-- **Farber–Kaminer / Brouwer–Haemers lower bound (subset form)**: if `L` is a set of
`n - i` vertices with `∀ u ∈ L, d ≤ G.degree u` and
`G` is not isomorphic to `K_{n - i} ⊕_g i K_1`, then `d - (n - i) + 2 ≤ G.ascLapEigenvalue i`. -/
theorem ascLapEigenvalue_farber_kaminer_lower_of_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V))
    (L : Finset V) (hLcard : L.card = Fintype.card V - i.1)
    {d : ℕ} (hd : ∀ u ∈ L, d ≤ G.degree u)
    (hnoiso : ¬ Nonempty
      (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - i.1))) ⊕g (⊥ : SimpleGraph (Fin i.1)))) :
    (d : ℝ) - ((Fintype.card V : ℝ) - (i.1 : ℝ)) + 2 ≤ G.ascLapEigenvalue i := by
  classical
  let n : ℕ := Fintype.card V
  have hneV : Nonempty V := Fintype.card_pos_iff.mp i.pos
  by_cases hi0 : i.1 = 0
  · have hLuniv : L = Finset.univ := Finset.eq_univ_of_card L (by omega)
    have hne_top : G ≠ ⊤ := fun htop ↦ by
      apply hnoiso
      let e0 := Fintype.equivFinOfCardEq (show Fintype.card V = Fintype.card V - i.1 by omega)
      let eV : V ≃ Fin (Fintype.card V - i.1) ⊕ Fin i.1 :=
        { toFun := fun v ↦ .inl (e0 v)
          invFun := fun s ↦ match s with
            | .inl a => e0.symm a
            | .inr b => (Fin.cast hi0 b).elim0
          left_inv := fun v ↦ by simp
          right_inv := fun s ↦ by
            cases s with
            | inl a => simp
            | inr b => exact (Fin.cast hi0 b).elim0 }
      refine ⟨⟨eV, fun {u v} ↦ ?_⟩⟩
      simp only [eV, Equiv.coe_fn_mk, sum_adj_inl, top_adj]
      rw [htop, top_adj]
      exact e0.injective.ne_iff
    obtain ⟨x, y, hxy, hnxy⟩ : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra h
      push Not at h
      exact hne_top (by ext a b; exact ⟨fun ha ↦ ha.ne, fun hne ↦ h a b hne⟩)
    have hx_sub : G.neighborFinset x ⊆ (Finset.univ.erase x).erase y := fun w hw ↦ by
      have hadj := (G.mem_neighborFinset x w).mp hw
      refine Finset.mem_erase.mpr ⟨fun hwy ↦ ?_, Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ w⟩⟩
      rw [hwy] at hadj
      exact hnxy hadj
    have hx_deg : G.degree x ≤ n - 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card hx_sub).trans_eq ?_
      have hy_mem : y ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ]
      dsimp [n]; omega
    have hd_le : d ≤ n - 2 := (hd x (hLuniv ▸ Finset.mem_univ x)).trans hx_deg
    have hi_zero : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rw [hi_zero, ascLapEigenvalue_zero]
    simp only [Nat.cast_zero, sub_zero]
    have h1lt : 1 < n := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    have h_real : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : d + 2 ≤ n)
    linarith
  · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    let k : ℕ := n - i.1
    have hk1 : 1 ≤ k := by omega
    have hk_lt : k < n := by omega
    obtain ⟨u₀, hu₀⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
    have hd_le_n1 : d ≤ n - 1 :=
      (hd u₀ hu₀).trans (Nat.le_sub_one_of_lt (G.degree_lt_card_verts u₀))
    let d' : ℕ := n - 1 - d
    have hdeg_compl : ∀ u ∈ L, Gᶜ.degree u ≤ d' := fun u hu ↦ by
      rw [G.degree_compl u]
      have := hd u hu
      omega
    have hnoiso_compl : ¬ Nonempty
        ((Gᶜ)ᶜ ≃g (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - k)))) := by
      rintro ⟨e⟩
      apply hnoiso
      have hnk : n - k = i.1 := by omega
      have hGcc : (Gᶜ)ᶜ = G := compl_compl G
      let eG : G ≃g (Gᶜ)ᶜ :=
        { toEquiv := Equiv.refl V
          map_rel_iff' := by simp [hGcc] }
      let e₀ : (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (n - k))) ≃g
          (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin i.1)) :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin k)) (finCongr hnk)
          map_rel_iff' := fun {a b} ↦ by
            cases a with
            | inl a₁ => cases b with
              | inl b₁ => simp
              | inr b₂ => simp [sum_adj]
            | inr a₂ => cases b with
              | inl b₁ => simp [sum_adj]
              | inr b₂ => simp }
      exact ⟨eG.trans (e.trans e₀)⟩
    have hup := ascLapEigenvalue_farber_kaminer_upper_core n V Gᶜ L k d' rfl hk1 hk_lt hLcard
      hdeg_compl hnoiso_compl
    have hadd := G.ascLapEigenvalue_add_compl hi1
    have hidx : (⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)) = ⟨k, hk_lt⟩ := rfl
    rw [hidx] at hadd
    have hd'_cast : (d' : ℝ) = (n : ℝ) - 1 - (d : ℝ) := by
      rw [Nat.cast_sub hd_le_n1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hk_cast : (k : ℝ) = (n : ℝ) - (i.1 : ℝ) := by
      rw [Nat.cast_sub i.isLt.le]
    rw [hd'_cast, hk_cast] at hup
    linarith

/-- **Farber–Kaminer / Brouwer–Haemers upper bound (subset form)**: for `1 ≤ i.1`, if `L` is
a set of `i.1` vertices with `∀ u ∈ L, G.degree u ≤ d` and `Gᶜ` is not isomorphic to
`K_i ⊕_g (n - i) K_1`, then `G.ascLapEigenvalue i ≤ d + i - 1`. -/
theorem ascLapEigenvalue_farber_kaminer_upper_of_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1)
    (L : Finset V) (hLcard : L.card = i.1) {d : ℕ} (hd : ∀ u ∈ L, G.degree u ≤ d)
    (hnoiso : ¬ Nonempty
      (Gᶜ ≃g (⊤ : SimpleGraph (Fin i.1)) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - i.1))))) :
    G.ascLapEigenvalue i ≤ (d : ℝ) + (i.1 : ℝ) - 1 := by
  classical
  have hup := ascLapEigenvalue_farber_kaminer_upper_core (Fintype.card V) V G L i.1 d rfl hi
    i.isLt hLcard hd hnoiso
  simpa using hup

/-- **Farber–Kaminer / Brouwer–Haemers lower bound**: if `G` is not isomorphic to
`K_{n - i} ⊕_g i K_1`, then `G.sortedDegreeSeq i - (n - i) + 2 ≤ G.ascLapEigenvalue i`. -/
theorem ascLapEigenvalue_farber_kaminer_lower (G : SimpleGraph V) (i : Fin (Fintype.card V))
    (hnoiso : ¬ Nonempty
      (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - i.1))) ⊕g (⊥ : SimpleGraph (Fin i.1)))) :
    (G.sortedDegreeSeq i : ℝ) - ((Fintype.card V : ℝ) - (i.1 : ℝ)) + 2 ≤
      G.ascLapEigenvalue i := by
  classical
  obtain ⟨π, -, hπ_eq⟩ := G.exists_monotone_equiv_degree
  let S : Finset V := (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ i.1 ≤ j.1)).image π
  have hScard : S.card = Fintype.card V - i.1 := by
    rw [Finset.card_image_of_injective _ π.injective]
    have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ i.1 ≤ j.1) =
        Finset.Ici i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
    rw [hfilt, Fin.card_Ici]
  have hd : ∀ u ∈ S, G.sortedDegreeSeq i ≤ G.degree u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    have hdj : G.degree (π j) = G.sortedDegreeSeq j := congr_fun hπ_eq j
    rw [hdj]
    exact G.monotone_sortedDegreeSeq hij
  exact G.ascLapEigenvalue_farber_kaminer_lower_of_subset i S hScard hd hnoiso

/-- **Farber–Kaminer / Brouwer–Haemers upper bound**: for `1 ≤ i.1`, if `Gᶜ` is not isomorphic
to `K_i ⊕_g (n - i) K_1`, then `G.ascLapEigenvalue i ≤ G.sortedDegreeSeq ⟨i.1 - 1, _⟩ + i - 1`. -/
theorem ascLapEigenvalue_farber_kaminer_upper (G : SimpleGraph V)
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1)
    (hnoiso : ¬ Nonempty
      (Gᶜ ≃g (⊤ : SimpleGraph (Fin i.1)) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - i.1))))) :
    G.ascLapEigenvalue i ≤
      (G.sortedDegreeSeq ⟨i.1 - 1, by omega⟩ : ℝ) + (i.1 : ℝ) - 1 := by
  classical
  obtain ⟨π, -, hπ_eq⟩ := G.exists_monotone_equiv_degree
  let L : Finset V := (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < i.1)).image π
  have hLcard : L.card = i.1 := by
    rw [Finset.card_image_of_injective _ π.injective]
    have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < i.1) =
        Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hfilt, Fin.card_Iio]
  have hd : ∀ u ∈ L, G.degree u ≤ G.sortedDegreeSeq ⟨i.1 - 1, by omega⟩ := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    have hji : j ≤ ⟨i.1 - 1, by omega⟩ := by
      have : j.1 < i.1 := (Finset.mem_filter.mp hj).2
      change j.1 ≤ i.1 - 1
      omega
    have hdj : G.degree (π j) = G.sortedDegreeSeq j := congr_fun hπ_eq j
    rw [hdj]
    exact G.monotone_sortedDegreeSeq hji
  exact G.ascLapEigenvalue_farber_kaminer_upper_of_subset hi L hLcard hd hnoiso

/-- **Farber–Kaminer lower bound for algebraic connectivity (`i = 1`)**: if `G` is not isomorphic
to `K_{n - 1} ⊕_g K_1`, then `d₁(G) + 3 ≤ a(G) + n`. -/
theorem le_algebraicConnectivity_add_card [Nontrivial V] (G : SimpleGraph V)
    (hnoiso : ¬ Nonempty
      (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) ⊕g (⊥ : SimpleGraph (Fin 1)))) :
    (G.sortedDegreeSeq ⟨1, Fintype.one_lt_card⟩ : ℝ) + 3 ≤
      G.algebraicConnectivity + (Fintype.card V : ℝ) := by
  have h := G.ascLapEigenvalue_farber_kaminer_lower ⟨1, Fintype.one_lt_card⟩ hnoiso
  rw [ascLapEigenvalue_one_eq_algebraicConnectivity] at h
  simp only [Nat.cast_one] at h
  linarith

/-- **Farber–Kaminer upper bound for maximum Laplacian eigenvalue (`i = n - 1`)**: if `Gᶜ` is not
isomorphic to `K_{n - 1} ⊕_g K_1`, then `λ_max(G) ≤ d_{n - 2}(G) + n - 2`. -/
theorem maxLapEigenvalue_le_sortedDegreeSeq_add_card_sub_two [Nontrivial V] (G : SimpleGraph V)
    (hnoiso : ¬ Nonempty
      (Gᶜ ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - (Fintype.card V - 1)))))) :
    G.maxLapEigenvalue ≤
      (G.sortedDegreeSeq ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ : ℝ) +
        (Fintype.card V : ℝ) - 2 := by
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card
  let i : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have h := G.ascLapEigenvalue_farber_kaminer_upper (i := i) (by dsimp [i]; omega) hnoiso
  rw [ascLapEigenvalue_last_eq_maxLapEigenvalue] at h
  have hsub1 : (⟨i.1 - 1, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - 2, by omega⟩ := Fin.ext (by simp [i]; omega)
  have hi_cast : (i.1 : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simp only [i]
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hsub1, hi_cast] at h
  linarith

/-- **Exact split/join characterization of strict failure of the lower bound**:
`G` is isomorphic to `K_{n - i} ⊕_g i K_1` if and only if
`G.ascLapEigenvalue i < G.sortedDegreeSeq i - (n - i) + 2`. -/
theorem iso_clique_sum_bot_iff_ascLapEigenvalue_lt (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    Nonempty
        (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - i.1))) ⊕g (⊥ : SimpleGraph (Fin i.1))) ↔
      G.ascLapEigenvalue i <
        (G.sortedDegreeSeq i : ℝ) - ((Fintype.card V : ℝ) - (i.1 : ℝ)) + 2 := by
  classical
  have hi_lt : i.1 < Fintype.card V := i.isLt
  constructor
  · rintro ⟨e⟩
    let G₀ := (⊤ : SimpleGraph (Fin (Fintype.card V - i.1))) ⊕g (⊥ : SimpleGraph (Fin i.1))
    let L₀ : Finset (Fin (Fintype.card V - i.1) ⊕ Fin i.1) := Finset.univ.image Sum.inr
    have hL₀_card : L₀.card = i.1 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have hL₀_lt : L₀.card < Fintype.card (Fin (Fintype.card V - i.1) ⊕ Fin i.1) := by
      rw [hL₀_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hL₀_isol : ∀ u ∈ L₀, ∀ w : Fin (Fintype.card V - i.1) ⊕ Fin i.1, ¬ G₀.Adj u w := by
      intro u hu w hadj
      rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
      cases w with
      | inl a => simp [G₀, sum_adj] at hadj
      | inr b' => simp [G₀, bot_adj] at hadj
    have heig0 : G₀.ascLapEigenvalue ⟨L₀.card, hL₀_lt⟩ ≤ 0 :=
      ascLapEigenvalue_le_zero_of_isolated_subset G₀ L₀ hL₀_lt hL₀_isol
    have hcard_eq : Fintype.card (Fin (Fintype.card V - i.1) ⊕ Fin i.1) = Fintype.card V := by
      simp [Fintype.card_sum]
    have hre := ascLapEigenvalue_reindex e.symm i
    have hidx : Fin.cast hcard_eq.symm i = ⟨L₀.card, hL₀_lt⟩ := Fin.ext hL₀_card.symm
    rw [hidx] at hre
    have hG_le0 : G.ascLapEigenvalue i ≤ 0 := by rw [hre]; exact heig0
    let f : Fin (Fintype.card V) → Fin (Fintype.card V - i.1) ⊕ Fin i.1 := fun j ↦
      if hj : j.1 < i.1 then .inr ⟨j.1, hj⟩ else .inl ⟨j.1 - i.1, by omega⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
      by_cases h1 : j₁.1 < i.1 <;> by_cases h2 : j₂.1 < i.1
      · simp only [f, h1, h2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
        exact Fin.ext h
      · simp only [f, h1, h2, ↓reduceDIte] at h; cases h
      · simp only [f, h1, h2, ↓reduceDIte] at h; cases h
      · simp only [f, h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at h
        exact Fin.ext (by omega)
    let π₀ : Fin (Fintype.card V) ≃ Fin (Fintype.card V - i.1) ⊕ Fin i.1 :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by simp [hcard_eq]⟩)
    let π : Fin (Fintype.card V) ≃ V := π₀.trans e.symm.toEquiv
    have hbot_deg : ∀ b : Fin i.1, (⊥ : SimpleGraph (Fin i.1)).degree b = 0 := fun b ↦ by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simp
    have hπ_deg : ∀ j : Fin (Fintype.card V),
        G.degree (π j) = if j.1 < i.1 then 0 else Fintype.card V - i.1 - 1 := fun j ↦ by
      change G.degree (e.symm (π₀ j)) = _
      rw [e.symm.degree_eq (π₀ j)]
      change G₀.degree (f j) = _
      by_cases hj : j.1 < i.1
      · have hfj : f j = .inr ⟨j.1, hj⟩ := by dsimp only [f]; split_ifs; rfl
        rw [hfj]
        simp only [hj, ↓reduceIte]
        rw [degree_sum_inr (G := (⊤ : SimpleGraph (Fin (Fintype.card V - i.1))))
          (H := (⊥ : SimpleGraph (Fin i.1))) ⟨j.1, hj⟩, hbot_deg]
      · have hfj : f j = .inl ⟨j.1 - i.1, by omega⟩ := by dsimp only [f]; split_ifs; rfl
        rw [hfj]
        simp only [hj, ↓reduceIte]
        rw [degree_sum_inl, degree_top_apply, Fintype.card_fin]
    have hπ_mono : Monotone (fun j ↦ G.degree (π j)) := fun a b hab ↦ by
      dsimp only
      rw [hπ_deg a, hπ_deg b]
      split_ifs with ha hb hb <;> omega
    have hsorted := congr_fun (G.degree_comp_eq_sortedDegreeSeq hπ_mono) i
    change G.degree (π i) = G.sortedDegreeSeq i at hsorted
    rw [hπ_deg i] at hsorted
    simp only [lt_irrefl, ↓reduceIte] at hsorted
    have hds_cast : (G.sortedDegreeSeq i : ℝ) = (Fintype.card V : ℝ) - (i.1 : ℝ) - 1 := by
      rw [← hsorted, Nat.cast_sub (by omega : 1 ≤ Fintype.card V - i.1),
        Nat.cast_sub i.isLt.le, Nat.cast_one]
    linarith
  · intro hlt
    by_contra hno
    have hle := G.ascLapEigenvalue_farber_kaminer_lower i hno
    linarith

/-! ### Concrete Witnesses -/

/-- **Cycle `C₄` witness**: `d_i(C₄) = 2` for all `i : Fin 4`, `a(C₄) = 2`, `λ_max(C₄) = 4`, and
both Farber–Kaminer bounds hold with equality at `i = 0, 1, 2, 3` (`λ_max = d₂ + 4 - 2 = 4`). -/
theorem farber_kaminer_witness_cycle_four :
    (∀ i : Fin 4, (cycleGraph 4).sortedDegreeSeq i = 2) ∧
      (cycleGraph 4).algebraicConnectivity = 2 ∧
      (cycleGraph 4).maxLapEigenvalue = 4 ∧
      ((cycleGraph 4).sortedDegreeSeq ⟨1, by decide⟩ : ℝ) + 3 ≤
        (cycleGraph 4).algebraicConnectivity + (Fintype.card (Fin 4) : ℝ) ∧
      (cycleGraph 4).maxLapEigenvalue =
        ((cycleGraph 4).sortedDegreeSeq ⟨2, by decide⟩ : ℝ) + (Fintype.card (Fin 4) : ℝ) - 2 := by
  have hdeg4 : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := by decide
  have hmono : Monotone (fun v : Fin 4 ↦ (cycleGraph 4).degree v) := fun a b _ ↦ by
    dsimp only; rw [hdeg4 a, hdeg4 b]
  have hsorted : ∀ i : Fin (Fintype.card (Fin 4)),
      (cycleGraph 4).sortedDegreeSeq i = 2 := fun i ↦ by
    have h := congr_fun ((cycleGraph 4).degree_comp_eq_sortedDegreeSeq (π := Equiv.refl _) hmono) i
    exact h.symm.trans (hdeg4 i)
  have ha : (cycleGraph 4).algebraicConnectivity = 2 := by
    rw [algebraicConnectivity_cycleGraph (by decide)]
    have harg : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]
    ring
  have hmax : (cycleGraph 4).maxLapEigenvalue = 4 :=
    maxLapEigenvalue_cycleGraph_of_even (by decide) ⟨2, rfl⟩
  refine ⟨hsorted, ha, hmax, ?_, ?_⟩
  · rw [hsorted ⟨1, by decide⟩, ha]; norm_num
  · rw [hsorted ⟨2, by decide⟩, hmax]; norm_num

/-- **Sharp complete-split witness (`K₂ ⊕_g 2 K₁` and `K₄ - e`)**:
`G = K₂ ⊕_g 2 K₁` attains `λ₂(G) = 0 < 1 = d₂(G) - (4 - 2) + 2` (failing the lower bound at
`i = 2`), while its complement `Gᶜ = K₄ - e` attains `λ₂(Gᶜ) = 4 > 3 = d₁(Gᶜ) + 2 - 1` (failing
the upper bound at `i = 2`). -/
theorem farber_kaminer_sharp_complete_split_witness :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))
    G.ascLapEigenvalue ⟨2, by decide⟩ = 0 ∧
      (G.sortedDegreeSeq ⟨2, by decide⟩ : ℝ) - ((4 : ℝ) - 2) + 2 = 1 ∧
      Gᶜ.ascLapEigenvalue ⟨2, by decide⟩ = 4 ∧
      (Gᶜ.sortedDegreeSeq ⟨1, by decide⟩ : ℝ) + 2 - 1 = 3 := by
  classical
  intro G
  let f : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inr 0, .inr 1, .inl 0, .inl 1]
  have hf_inj : Function.Injective f := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f]
  let π : Fin 4 ≃ Fin 2 ⊕ Fin 2 := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hbot_deg : ∀ b : Fin 2, (⊥ : SimpleGraph (Fin 2)).degree b = 0 := fun b ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp
  have hπ_fin : ∀ i : Fin 4, G.degree (π i) = ![0, 0, 1, 1] i := fun i ↦ by
    fin_cases i
    · change G.degree (π 0) = 0; rw [show π 0 = .inr 0 from rfl]
      convert (degree_sum_inr (G := (⊤ : SimpleGraph (Fin 2)))
        (H := (⊥ : SimpleGraph (Fin 2))) 0).trans (hbot_deg 0)
    · change G.degree (π 1) = 0; rw [show π 1 = .inr 1 from rfl]
      convert (degree_sum_inr (G := (⊤ : SimpleGraph (Fin 2)))
        (H := (⊥ : SimpleGraph (Fin 2))) 1).trans (hbot_deg 1)
    · change G.degree (π 2) = 1; rw [show π 2 = .inl 0 from rfl]
      convert (degree_sum_inl (G := (⊤ : SimpleGraph (Fin 2)))
        (H := (⊥ : SimpleGraph (Fin 2))) 0).trans
        (by rw [degree_top_apply, Fintype.card_fin])
    · change G.degree (π 3) = 1; rw [show π 3 = .inl 1 from rfl]
      convert (degree_sum_inl (G := (⊤ : SimpleGraph (Fin 2)))
        (H := (⊥ : SimpleGraph (Fin 2))) 1).trans
        (by rw [degree_top_apply, Fintype.card_fin])
  have hπ_mono : Monotone (fun i : Fin 4 ↦ G.degree (π i)) := fun a b hab ↦ by
    dsimp only
    rw [hπ_fin a, hπ_fin b]
    fin_cases a <;> fin_cases b <;> simp at hab <;> decide
  let π' : Fin (Fintype.card (Fin 2 ⊕ Fin 2)) ≃ Fin 2 ⊕ Fin 2 :=
    (finCongr (by simp)).trans π
  have hπ'_mono : Monotone (fun j : Fin (Fintype.card (Fin 2 ⊕ Fin 2)) ↦ G.degree (π' j)) :=
    fun a b hab ↦ hπ_mono hab
  have hsorted : ∀ j : Fin (Fintype.card (Fin 2 ⊕ Fin 2)),
      G.sortedDegreeSeq j = ![0, 0, 1, 1] (finCongr (by simp) j) := fun j ↦ by
    have hsorted_eq : (fun k ↦ G.degree (π' k)) = G.sortedDegreeSeq := by
      convert G.degree_comp_eq_sortedDegreeSeq (π := π') fun a b hab ↦ by
        convert hπ'_mono hab <;> (dsimp only; congr 1; exact Subsingleton.elim _ _)
    have h := congr_fun hsorted_eq j
    change G.degree (π (finCongr (by simp) j)) = G.sortedDegreeSeq j at h
    rw [← h, hπ_fin]
  have hG2_le0 : G.ascLapEigenvalue ⟨2, by decide⟩ ≤ 0 := by
    have hL_isol : ∀ u ∈ (Finset.univ.image (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)),
        ∀ w : Fin 2 ⊕ Fin 2, ¬ G.Adj u w := fun u hu w hadj ↦ by
      rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
      cases w with
      | inl a => simp [G, sum_adj] at hadj
      | inr b' => simp [G, bot_adj] at hadj
    have hcard_lt : (Finset.univ.image (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)).card <
        Fintype.card (Fin 2 ⊕ Fin 2) := by
      simp [Finset.card_image_of_injective _ Sum.inr_injective]
    have hle := ascLapEigenvalue_le_zero_of_isolated_subset G
      (Finset.univ.image (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)) hcard_lt hL_isol
    have hidx : (⟨(Finset.univ.image (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)).card, hcard_lt⟩ :
        Fin (Fintype.card (Fin 2 ⊕ Fin 2))) = ⟨2, by decide⟩ :=
      Fin.ext (by simp [Finset.card_image_of_injective _ Sum.inr_injective])
    rw [hidx] at hle
    exact hle
  have hG2_eq0 : G.ascLapEigenvalue ⟨2, by decide⟩ = 0 :=
    le_antisymm hG2_le0 (G.ascLapEigenvalue_nonneg _)
  have hadd := G.ascLapEigenvalue_add_compl (i := ⟨2, by decide⟩) (by decide)
  have hidx_c : (⟨Fintype.card (Fin 2 ⊕ Fin 2) - 2, by decide⟩ :
      Fin (Fintype.card (Fin 2 ⊕ Fin 2))) = ⟨2, by decide⟩ := Fin.ext (by decide)
  rw [hidx_c, hG2_eq0, zero_add] at hadd
  have hGc2 : Gᶜ.ascLapEigenvalue ⟨2, by decide⟩ = 4 := by
    simpa [Fintype.card_sum] using hadd
  have hG_deg2 : G.sortedDegreeSeq ⟨2, by decide⟩ = 1 :=
    (hsorted ⟨2, by decide⟩).trans rfl
  have hGc_deg1 : Gᶜ.sortedDegreeSeq ⟨1, by decide⟩ = 2 := by
    have hc := G.sortedDegreeSeq_compl ⟨1, by decide⟩
    have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 2))).rev = ⟨2, by decide⟩ :=
      Fin.ext (by decide)
    rw [hrev, hG_deg2] at hc
    simpa [Fintype.card_sum] using hc
  refine ⟨hG2_eq0, ?_, hGc2, ?_⟩
  · rw [hG_deg2]; norm_num
  · rw [hGc_deg1]; norm_num

end FarberKaminerUnweighted

end SimpleGraph
