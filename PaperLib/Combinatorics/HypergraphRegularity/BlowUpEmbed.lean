module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpState

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Lemma: Phase 1 Sequential Embedding of Buffer Neighborhoods

This module executes Phase 1 of the Komlós–Sárközy–Szemerédi Blow-Up Lemma proof via
deterministic Method of Conditional Expectations over `BlowUpState`: it embeds
`NB = N_H(BAll)` by processing each buffer vertex `b₀ ∈ BAll` in turn, choosing images for
`N_H(b₀)` sequentially to keep the combined potential `Φ = Φ₁₂ + Φ₁₃ + Φ₂ ≤ 3 / 4`
non-increasing while maintaining large reservoir candidate sets `candR b₀`.
-/

open Finset

namespace SimpleGraph

section EmbedPhases

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r Δ : ℕ} {δ : ℝ} {R : SimpleGraph (Fin r)} [DecidableRel R.Adj]
  {G : SimpleGraph α} [DecidableRel G.Adj] {H : SimpleGraph β} [DecidableRel H.Adj]

/-! ### Section 1: Phase 1 — Sequential Embedding of Buffer Neighborhoods `N_H(BAll)` -/

private noncomputable def availP1 (E : BlowUpEnv R G H Δ δ) (st : BlowUpState α β r)
    (b₀ x : β) : Finset α :=
  E.cand st x \
    ((if x ∈ E.Touch (E.c x) then E.V (E.c x) \ E.U (E.c x) else ∅) ∪
     E.badSet (E.c x) (E.candR st b₀) ∪
     (H.neighborFinset x ∩ (E.HMain \ insert x st.emb)).biUnion
       (fun y ↦ E.badSet (E.c x) (E.candFull st y)))

private structure InvP1 (E : BlowUpEnv R G H Δ δ) (st : BlowUpState α β r) : Prop where
  basic : E.InvBasic st
  hit : E.InvHit st
  emb_eq : st.emb = st.procB.biUnion (fun b ↦ H.neighborFinset b)
  cf_ge : ∀ y ∈ E.HMain \ st.emb,
    (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (E.n (E.c y) : ℝ) ≤
      (#(E.candFull st y) : ℝ)
  cr_ge : ∀ b ∈ st.procB, E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤ (#(E.candR st b) : ℝ)
  phi_le : E.phi st ≤ 3 / 4

private structure InvP1Mid (E : BlowUpEnv R G H Δ δ) (b₀ : β) (L : List β)
    (st : BlowUpState α β r) : Prop where
  hb₀ : b₀ ∈ E.BAll \ st.procB
  hNodup : L.Nodup
  hLsub : ∀ x ∈ L, x ∈ H.neighborFinset b₀
  hLpart : ∀ x ∈ H.neighborFinset b₀, x ∈ L ↔ x ∉ st.emb
  basic : E.InvBasic st
  hit : E.InvHit st
  emb_sub_NB : st.emb ⊆ E.NB
  procB_emb : ∀ b ∈ st.procB, H.neighborFinset b ⊆ st.emb
  emb_sub_cur : st.emb ⊆ (insert b₀ st.procB).biUnion (fun b ↦ H.neighborFinset b)
  cf_ge : ∀ y ∈ E.HMain \ st.emb,
    (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (E.n (E.c y) : ℝ) ≤
      (#(E.candFull st y) : ℝ)
  cr_b0_ge : (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#(E.Res (E.c b₀)) : ℝ) ≤
    (#(E.candR st b₀) : ℝ)
  cr_proc_ge : ∀ b ∈ st.procB, E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤ (#(E.candR st b) : ℝ)

private lemma card_used_le_of_sub_NB (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hsub : st.emb ⊆ E.NB) (i : Fin r) :
    (#(E.used st i) : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * E.P.α * (E.n i : ℝ) := by
  have h1 : E.used st i ⊆ (st.emb ∩ E.X i).image st.φ := by
    intro a ha
    rcases E.mem_used_iff.1 ha with ⟨u, hu, hcu, rfl⟩
    exact mem_image.2 ⟨u, mem_inter.2 ⟨hu, E.mem_X_iff.2 hcu⟩, rfl⟩
  have hnat : #(E.used st i) ≤ #(E.NB ∩ E.X i) :=
    (card_le_card h1).trans (card_image_le.trans (card_le_card (inter_subset_inter_right hsub)))
  exact (by exact_mod_cast hnat : (#(E.used st i) : ℝ) ≤ (#(E.NB ∩ E.X i) : ℝ)).trans
    (E.card_NB_inter_X_le i)

private lemma candR_b0_ge_eps (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) :
    (E.n (E.c b₀) : ℝ) * E.P.ε ≤ (#(E.candR st b₀) : ℝ) := by
  have hb₀L : E.c b₀ ∈ E.Large := E.c_mem_Large_of_mem_B_all (mem_sdiff.1 hM.hb₀).1
  have hdeg : #(H.neighborFinset b₀ ∩ st.emb) ≤ Δ :=
    (card_le_card inter_subset_left).trans
      (by rw [card_neighborFinset_eq_degree]; exact E.hΔH b₀)
  have hpow1 : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ Δ :=
    pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ
  have hpow2 : (δ - E.P.ε) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) :=
    pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg
  have hk := E.k_ge_third hb₀L
  have h1 : (E.n (E.c b₀) : ℝ) * E.P.ε ≤ E.P.σ₁ * (E.n (E.c b₀) : ℝ) := by
    have := E.P.hε_σ₁; nlinarith [Nat.cast_nonneg (α := ℝ) (E.n (E.c b₀))]
  have h2 : E.P.σ₁ * (E.n (E.c b₀) : ℝ) ≤
      (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n (E.c b₀) : ℝ)) := by
    rw [E.P.hσ₁_eq]
    have hnn : (0 : ℝ) ≤ (δ / 2) ^ Δ * (E.P.α * (E.n (E.c b₀) : ℝ)) := by
      have := E.hδ0; have := E.P.hα_pos; positivity
    nlinarith
  have h3 : (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n (E.c b₀) : ℝ)) ≤
      (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#(E.Res (E.c b₀)) : ℝ) :=
    mul_le_mul (hpow1.trans hpow2) hk (by have := E.P.hα_pos; positivity)
      (pow_nonneg E.delta_sub_eps_pos.le _)
  exact (h1.trans (h2.trans h3)).trans hM.cr_b0_ge

private lemma candFull_ge_half_pow (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) {y : β} (hy : y ∈ E.HMain \ st.emb) :
    (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) ≤ (#(E.candFull st y) : ℝ) := by
  have hdeg : #(H.neighborFinset y ∩ st.emb) ≤ Δ :=
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree]; exact E.hΔH y)
  have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) :=
    (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
      (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg)
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (hM.cf_ge y hy)

private lemma availP1_card_ge (E : BlowUpEnv R G H Δ δ) {b₀ x : β} {xs : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ (x :: xs) st) :
    ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (E.n (E.c x) : ℝ) ≤ (#(availP1 E st b₀ x) : ℝ) := by
  have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
  have hxnot : x ∉ st.emb := (hM.hLpart x hxnb).1 (List.mem_cons_self ..)
  have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hM.hb₀).1
  have hxNB : x ∈ E.NB := E.mem_NB_iff.2 ⟨b₀, hb₀B, (mem_neighborFinset H b₀ x).1 hxnb⟩
  have hxM : x ∈ E.HMain := E.NB_sub_H_main hxNB
  have hxL : E.c x ∈ E.Large := E.c_mem_Large_of_mem_H_main hxM
  have hb₀L : E.c b₀ ∈ E.Large := E.c_mem_Large_of_mem_B_all hb₀B
  have hcf := candFull_ge_half_pow E hM (mem_sdiff.2 ⟨hxM, hxnot⟩)
  set remY := H.neighborFinset x ∩ (E.HMain \ insert x st.emb)
  have hsub : E.candFull st x \ availP1 E st b₀ x ⊆
      E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
        E.badSet (E.c x) (E.candR st b₀) ∪
        remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)) := by
    intro a ha
    rcases mem_sdiff.1 ha with ⟨haCF, hanotA⟩
    have haV : a ∈ E.V (E.c x) := E.candFull_sub_V st x haCF
    by_cases haR : a ∈ E.Res (E.c x)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ haR)))
    · by_cases haU : a ∈ E.used st (E.c x)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ haU)))
      · have haCand : a ∈ E.cand st x :=
          E.cand_eq st x ▸ mem_inter.2 ⟨haCF, E.mem_free_iff.2 ⟨haV, haR, haU⟩⟩
        have haExcl : a ∈ (if x ∈ E.Touch (E.c x) then E.V (E.c x) \ E.U (E.c x) else ∅) ∪
            E.badSet (E.c x) (E.candR st b₀) ∪
            remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)) := by
          by_contra hno; exact hanotA (mem_sdiff.2 ⟨haCand, hno⟩)
        rcases mem_union.1 haExcl with h12 | h3
        · rcases mem_union.1 h12 with h1 | h2
          · split_ifs at h1
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
            · exact False.elim (notMem_empty _ h1)
          · exact mem_union_left _ (mem_union_right _ h2)
        · exact mem_union_right _ h3
  have hcard_sdiff : (#(E.candFull st x \ availP1 E st b₀ x) : ℝ) ≤
      (#(E.Res (E.c x)) : ℝ) + (#(E.used st (E.c x)) : ℝ) +
      (#(E.V (E.c x) \ E.U (E.c x)) : ℝ) + (#(E.badSet (E.c x) (E.candR st b₀)) : ℝ) +
      ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) := by
    have hnat : #(E.candFull st x \ availP1 E st b₀ x) ≤
        #(E.Res (E.c x)) + #(E.used st (E.c x)) + #(E.V (E.c x) \ E.U (E.c x)) +
        #(E.badSet (E.c x) (E.candR st b₀)) +
        ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) := by
      calc
        #(E.candFull st x \ availP1 E st b₀ x)
            ≤ #(E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
                E.badSet (E.c x) (E.candR st b₀) ∪
                remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y))) := card_le_card hsub
        _ ≤ #(E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
              E.badSet (E.c x) (E.candR st b₀)) +
            #(remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y))) := card_union_le _ _
        _ ≤ #(E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x))) +
            #(E.badSet (E.c x) (E.candR st b₀)) +
            ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) :=
          Nat.add_le_add (card_union_le _ _) card_biUnion_le
        _ ≤ #(E.Res (E.c x) ∪ E.used st (E.c x)) + #(E.V (E.c x) \ E.U (E.c x)) +
            #(E.badSet (E.c x) (E.candR st b₀)) +
            ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) := by
          have := card_union_le (E.Res (E.c x) ∪ E.used st (E.c x)) (E.V (E.c x) \ E.U (E.c x))
          omega
        _ ≤ #(E.Res (E.c x)) + #(E.used st (E.c x)) + #(E.V (E.c x) \ E.U (E.c x)) +
            #(E.badSet (E.c x) (E.candR st b₀)) +
            ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) := by
          have := card_union_le (E.Res (E.c x)) (E.used st (E.c x)); omega
    exact_mod_cast hnat
  have hbadR : (#(E.badSet (E.c x) (E.candR st b₀)) : ℝ) ≤ (E.n (E.c x) : ℝ) * E.P.ε :=
    (E.card_badSet_lt hxL hb₀L (E.c.map_rel ((mem_neighborFinset H b₀ x).1 hxnb).symm)
      (E.candR_sub_V st b₀) (candR_b0_ge_eps E hM)).le
  have hbadY : ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) ≤
      (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by
    have hterm : ∀ y ∈ remY,
        (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) ≤ (E.n (E.c x) : ℝ) * E.P.ε := by
      intro y hy
      rcases mem_inter.1 hy with ⟨hxy, hyMnot⟩
      rcases mem_sdiff.1 hyMnot with ⟨hyM, hynotIns⟩
      have hynot : y ∉ st.emb := fun h ↦ hynotIns (mem_insert_of_mem h)
      have hyL : E.c y ∈ E.Large := E.c_mem_Large_of_mem_H_main hyM
      have hcfy := candFull_ge_half_pow E hM (mem_sdiff.2 ⟨hyM, hynot⟩)
      have heps_le : E.P.ε ≤ (δ / 2) ^ Δ := by
        have h1 := E.P.hε_σ₁
        rw [E.P.hσ₁_eq] at h1
        have hα := E.P.hα_le_half
        have hpos : (0 : ℝ) ≤ (δ / 2) ^ Δ := by have := E.hδ0; positivity
        nlinarith
      have hge : (E.n (E.c y) : ℝ) * E.P.ε ≤ (#(E.candFull st y) : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (E.n (E.c y))]
      exact (E.card_badSet_lt hxL hyL (E.c.map_rel ((mem_neighborFinset H x y).1 hxy))
        (E.candFull_sub_V st y) hge).le
    have hcard_rem : (#remY : ℝ) ≤ (Δ : ℝ) := by
      have hnat : #remY ≤ Δ := (card_le_card inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree]; exact E.hΔH x)
      exact_mod_cast hnat
    calc
      ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ)
          ≤ ∑ _y ∈ remY, (E.n (E.c x) : ℝ) * E.P.ε := sum_le_sum hterm
      _ = (#remY : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) :=
        mul_le_mul_of_nonneg_right hcard_rem (by have := E.P.hε_pos; positivity)
  have hRes := E.k_le_half_alpha_n hxL
  have hUsed := card_used_le_of_sub_NB E hM.emb_sub_NB (E.c x)
  have hU := E.card_sdiff_U_le (E.c x)
  have hload := E.P.hα_load
  have hbp1 := E.P.hε_bad_p1
  have hsubA : availP1 E st b₀ x ⊆ E.candFull st x :=
    sdiff_subset.trans (E.cand_sub_candFull st x)
  have hsum_card : #(availP1 E st b₀ x) + #(E.candFull st x \ availP1 E st b₀ x) =
      #(E.candFull st x) := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hsubA
  have hsum_cardR : (#(availP1 E st b₀ x) : ℝ) +
      (#(E.candFull st x \ availP1 E st b₀ x) : ℝ) =
      (#(E.candFull st x) : ℝ) := by exact_mod_cast hsum_card
  have hn_nn : (0 : ℝ) ≤ (E.n (E.c x) : ℝ) := Nat.cast_nonneg _
  have h1 : (E.P.α / 2 + 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * E.P.α) * (E.n (E.c x) : ℝ) ≤
      ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (E.n (E.c x) : ℝ) :=
    mul_le_mul_of_nonneg_right hload hn_nn
  have h2 : (((Δ + 1 : ℕ) : ℝ) * E.P.ε +
      (r : ℝ) * ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) * E.P.ε) * (E.n (E.c x) : ℝ) ≤
      ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (E.n (E.c x) : ℝ) := by
    have hΔle : ((Δ + 1 : ℕ) : ℝ) ≤ ((2 * Δ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hε := E.P.hε_pos
    have hcoeff : ((Δ + 1 : ℕ) : ℝ) * E.P.ε +
        (r : ℝ) * ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) * E.P.ε ≤
        (1 / 4 : ℝ) * (δ / 2) ^ Δ := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hn_nn
  have hpos_pow : (0 : ℝ) ≤ (δ / 2) ^ Δ * (E.n (E.c x) : ℝ) := by have := E.hδ0; positivity
  push_cast at h2 hU
  linarith

private lemma availP1_nonempty (E : BlowUpEnv R G H Δ δ) {b₀ x : β} {xs : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ (x :: xs) st) :
    (availP1 E st b₀ x).Nonempty := by
  have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
  have hxL : E.c x ∈ E.Large := E.c_mem_Large_of_mem_H_main
    (E.NB_sub_H_main (E.mem_NB_iff.2 ⟨b₀, (mem_sdiff.1 hM.hb₀).1,
      (mem_neighborFinset H b₀ x).1 hxnb⟩))
  have hpos : (0 : ℝ) < ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (E.n (E.c x) : ℝ) := by
    have := E.hδ0
    have hn : (0 : ℝ) < (E.n (E.c x) : ℝ) := by
      rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hxL).card_pos
    positivity
  exact card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le hpos (availP1_card_ge E hM)))

private lemma stepCore_invP1Mid (E : BlowUpEnv R G H Δ δ) {b₀ x : β} {xs : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ (x :: xs) st)
    {w : α} (hw : w ∈ availP1 E st b₀ x) :
    InvP1Mid E b₀ xs (E.stepCore st x w) := by
  have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
  have hxnot : x ∉ st.emb := (hM.hLpart x hxnb).1 (List.mem_cons_self ..)
  have hxnotxs : x ∉ xs := (List.nodup_cons.1 hM.hNodup).1
  have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hM.hb₀).1
  have hxNB : x ∈ E.NB := E.mem_NB_iff.2 ⟨b₀, hb₀B, (mem_neighborFinset H b₀ x).1 hxnb⟩
  have hxM : x ∈ E.HMain := E.NB_sub_H_main hxNB
  have hwCand : w ∈ E.cand st x := (mem_sdiff.1 hw).1
  have hwV : w ∈ E.V (E.c x) := E.cand_sub_V st x hwCand
  have hwNotExcl := (mem_sdiff.1 hw).2
  have hwU : x ∈ E.Touch (E.c x) → w ∈ E.U (E.c x) := by
    intro hxT
    by_contra hnotU
    exact hwNotExcl (mem_union_left _ (mem_union_left _ (by
      rw [ite_eq_left hxT]; exact mem_sdiff.2 ⟨hwV, hnotU⟩)))
  refine ⟨by simpa using hM.hb₀, (List.nodup_cons.1 hM.hNodup).2,
    fun z hz ↦ hM.hLsub z (List.mem_cons_of_mem x hz), ?_,
    E.stepCore_invBasic hM.basic hxM hxnot hwCand hwU,
    E.stepCore_invHit hM.hit hxnot,
    by rw [E.stepCore_emb]; exact insert_subset hxNB hM.emb_sub_NB,
    fun b hb ↦ by
      rw [E.stepCore_procB] at hb
      rw [E.stepCore_emb]
      exact (hM.procB_emb b hb).trans (subset_insert x st.emb),
    by
      rw [E.stepCore_emb, E.stepCore_procB]
      exact insert_subset (mem_biUnion.2 ⟨b₀, mem_insert_self _ _, hxnb⟩) hM.emb_sub_cur,
    ?_, ?_, ?_⟩
  · intro z hz
    have hzL := hM.hLpart z hz
    simp only [E.stepCore_emb, mem_insert, not_or]
    constructor
    · intro hzs
      have hne : z ≠ x := fun hEq ↦ hxnotxs (hEq ▸ hzs)
      exact ⟨hne, hzL.1 (List.mem_cons_of_mem x hzs)⟩
    · rintro ⟨hne, hznot⟩
      rcases List.mem_cons.1 (hzL.2 hznot) with rfl | hzs
      · exact absurd rfl hne
      · exact hzs
  · intro y hy
    rcases mem_sdiff.1 hy with ⟨hyM, hynot'⟩
    rw [E.stepCore_emb] at hynot'
    have hynot : y ∉ st.emb := fun h ↦ hynot' (mem_insert_of_mem h)
    by_cases hadj : H.Adj x y
    · have hwnotBad : w ∉ E.badSet (E.c x) (E.candFull st y) := fun hbad ↦
        hwNotExcl (mem_union_right _ (mem_biUnion.2 ⟨y,
          mem_inter.2 ⟨(mem_neighborFinset H x y).2 hadj,
            mem_sdiff.2 ⟨hyM, hynot'⟩⟩, hbad⟩))
      have hgood := E.not_mem_badSet_ge hwV hwnotBad
      have hnb_eq : H.neighborFinset y ∩ insert x st.emb =
          insert x (H.neighborFinset y ∩ st.emb) := by
        ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huy, hu⟩
        · rintro (rfl | ⟨huy, hu⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨huy, Or.inr hu⟩
      have hxnotNb : x ∉ H.neighborFinset y ∩ st.emb := fun h ↦ hxnot (mem_inter.1 h).2
      rw [E.stepCore_emb, hnb_eq, card_insert_of_notMem hxnotNb, E.candFull_stepCore_adj hxnot hadj,
        pow_succ']
      calc
        (δ - E.P.ε) * (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (E.n (E.c y) : ℝ)
            = (δ - E.P.ε) *
                ((δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (E.n (E.c y) : ℝ)) :=
          by ring
        _ ≤ (δ - E.P.ε) * (#(E.candFull st y) : ℝ) :=
          mul_le_mul_of_nonneg_left (hM.cf_ge y (mem_sdiff.2 ⟨hyM, hynot⟩))
            E.delta_sub_eps_pos.le
        _ ≤ (#(G.neighborFinset w ∩ E.candFull st y) : ℝ) := hgood
    · have hnb_eq : H.neighborFinset y ∩ insert x st.emb = H.neighborFinset y ∩ st.emb := by
        ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hu⟩
          · exact absurd huy.symm hadj
          · exact ⟨huy, hu⟩
        · rintro ⟨huy, hu⟩; exact ⟨huy, Or.inr hu⟩
      rw [E.stepCore_emb, hnb_eq, E.candFull_stepCore_not_adj hxnot hadj]
      exact hM.cf_ge y (mem_sdiff.2 ⟨hyM, hynot⟩)
  · have hadj : H.Adj x b₀ := ((mem_neighborFinset H b₀ x).1 hxnb).symm
    have hwnotBad : w ∉ E.badSet (E.c x) (E.candR st b₀) := fun hbad ↦
      hwNotExcl (mem_union_left _ (mem_union_right _ hbad))
    have hgood := E.not_mem_badSet_ge hwV hwnotBad
    have hnb_eq : H.neighborFinset b₀ ∩ insert x st.emb =
        insert x (H.neighborFinset b₀ ∩ st.emb) := by
      ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
      constructor
      · rintro ⟨hub, rfl | hu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hub, hu⟩
      · rintro (rfl | ⟨hub, hu⟩)
        · exact ⟨hadj.symm, Or.inl rfl⟩
        · exact ⟨hub, Or.inr hu⟩
    have hxnotNb : x ∉ H.neighborFinset b₀ ∩ st.emb := fun h ↦ hxnot (mem_inter.1 h).2
    rw [E.stepCore_emb, hnb_eq, card_insert_of_notMem hxnotNb, E.candR_stepCore_adj hxnot hadj,
      pow_succ']
    calc
      (δ - E.P.ε) * (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) *
          (#(E.Res (E.c b₀)) : ℝ)
          = (δ - E.P.ε) * ((δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) *
              (#(E.Res (E.c b₀)) : ℝ)) := by ring
      _ ≤ (δ - E.P.ε) * (#(E.candR st b₀) : ℝ) :=
        mul_le_mul_of_nonneg_left hM.cr_b0_ge E.delta_sub_eps_pos.le
      _ ≤ (#(G.neighborFinset w ∩ E.candR st b₀) : ℝ) := hgood
  · intro b hb
    rw [E.stepCore_procB] at hb
    have hbB : b ∈ E.BAll := hM.basic.procB_sub hb
    have hne : b ≠ b₀ := fun hEq ↦ (mem_sdiff.1 hM.hb₀).2 (hEq ▸ hb)
    have hdisj := (E.hBind (E.c b) (E.c b₀) b (E.mem_B_all_iff.1 hbB).2 b₀
      (E.mem_B_all_iff.1 hb₀B).2 hne).2.1
    have hnadj : ¬ H.Adj x b := fun hadj ↦
      Finset.disjoint_left.1 hdisj ((mem_neighborFinset H b x).2 hadj.symm) hxnb
    rw [E.candR_stepCore_not_adj hxnot hnadj]
    exact hM.cr_proc_ge b hb

private noncomputable def seqAvg (E : BlowUpEnv R G H Δ δ) (b₀ : β)
    (F : BlowUpState α β r → ℝ) : List β → BlowUpState α β r → ℝ
  | [], st => F { st with procB := insert b₀ st.procB }
  | x :: xs, st =>
      let A := availP1 E st b₀ x
      (1 / (#A : ℝ)) * ∑ w ∈ A, seqAvg E b₀ F xs (E.stepCore st x w)

private def StepP1Reach (E : BlowUpEnv R G H Δ δ) (b₀ : β) :
    List β → BlowUpState α β r → BlowUpState α β r → Prop
  | [], st, st' => st' = { st with procB := insert b₀ st.procB }
  | x :: xs, st, st' => ∃ w ∈ availP1 E st b₀ x, StepP1Reach E b₀ xs (E.stepCore st x w) st'

private lemma seqAvg_add (E : BlowUpEnv R G H Δ δ) (b₀ : β)
    (F₁ F₂ : BlowUpState α β r → ℝ) (L : List β) (st : BlowUpState α β r) :
    seqAvg E b₀ (fun s ↦ F₁ s + F₂ s) L st =
      seqAvg E b₀ F₁ L st + seqAvg E b₀ F₂ L st := by
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqAvg, ih, sum_add_distrib, mul_add]

private lemma seqAvg_const_mul (E : BlowUpEnv R G H Δ δ) (b₀ : β)
    (c : ℝ) (F : BlowUpState α β r → ℝ) (L : List β) (st : BlowUpState α β r) :
    seqAvg E b₀ (fun s ↦ c * F s) L st = c * seqAvg E b₀ F L st := by
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqAvg, ih, ← mul_sum]
    ring

private lemma seqAvg_sum {ι : Type*} (E : BlowUpEnv R G H Δ δ) (b₀ : β) (s : Finset ι)
    (F : ι → BlowUpState α β r → ℝ) (L : List β) (st : BlowUpState α β r) :
    seqAvg E b₀ (fun st' ↦ ∑ k ∈ s, F k st') L st =
      ∑ k ∈ s, seqAvg E b₀ (F k) L st := by
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqAvg, ih]
    rw [sum_comm, mul_sum]

private lemma seqAvg_le_of_reach (E : BlowUpEnv R G H Δ δ) {b₀ : β}
    {F₁ F₂ : BlowUpState α β r → ℝ} {L : List β} {st : BlowUpState α β r}
    (h : ∀ st', StepP1Reach E b₀ L st st' → F₁ st' ≤ F₂ st') :
    seqAvg E b₀ F₁ L st ≤ seqAvg E b₀ F₂ L st := by
  induction L generalizing st with
  | nil => exact h _ rfl
  | cons x xs ih =>
    dsimp [seqAvg]
    refine mul_le_mul_of_nonneg_left
      (sum_le_sum fun w hw ↦ ih fun st' hr ↦ h st' ⟨w, hw, hr⟩) (by positivity)

private lemma seqAvg_eq_of_reach (E : BlowUpEnv R G H Δ δ) {b₀ : β}
    {F₁ F₂ : BlowUpState α β r → ℝ} {L : List β} {st : BlowUpState α β r}
    (h : ∀ st', StepP1Reach E b₀ L st st' → F₁ st' = F₂ st') :
    seqAvg E b₀ F₁ L st = seqAvg E b₀ F₂ L st :=
  le_antisymm (seqAvg_le_of_reach E fun s hs ↦ (h s hs).le)
    (seqAvg_le_of_reach E fun s hs ↦ (h s hs).ge)

private lemma seqAvg_const (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) (c : ℝ) :
    seqAvg E b₀ (fun _ ↦ c) L st = c := by
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih =>
    dsimp [seqAvg]
    have hne := availP1_nonempty E hM
    have hpos : (0 : ℝ) < (#(availP1 E st b₀ x) : ℝ) := Nat.cast_pos.2 hne.card_pos
    rw [sum_congr rfl fun w hw ↦ ih (stepCore_invP1Mid E hM hw), sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']

private lemma exists_stepP1Reach_le (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) (F : BlowUpState α β r → ℝ) :
    ∃ st', StepP1Reach E b₀ L st st' ∧ F st' ≤ seqAvg E b₀ F L st := by
  induction L generalizing st with
  | nil => exact ⟨{ st with procB := insert b₀ st.procB }, rfl, le_rfl⟩
  | cons x xs ih =>
    have hne := availP1_nonempty E hM
    have hpos : (0 : ℝ) < (#(availP1 E st b₀ x) : ℝ) := Nat.cast_pos.2 hne.card_pos
    obtain ⟨w, hw, hmin⟩ := exists_min_image (availP1 E st b₀ x)
      (fun w ↦ seqAvg E b₀ F xs (E.stepCore st x w)) hne
    have havg : seqAvg E b₀ F xs (E.stepCore st x w) ≤ seqAvg E b₀ F (x :: xs) st := by
      dsimp [seqAvg]
      have hsum : (#(availP1 E st b₀ x) : ℝ) * seqAvg E b₀ F xs (E.stepCore st x w) ≤
          ∑ w' ∈ availP1 E st b₀ x, seqAvg E b₀ F xs (E.stepCore st x w') := by
        calc
          (#(availP1 E st b₀ x) : ℝ) * seqAvg E b₀ F xs (E.stepCore st x w)
              = ∑ _w' ∈ availP1 E st b₀ x, seqAvg E b₀ F xs (E.stepCore st x w) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ w' ∈ availP1 E st b₀ x, seqAvg E b₀ F xs (E.stepCore st x w') :=
            sum_le_sum hmin
      have hmul := mul_le_mul_of_nonneg_left hsum
        (show (0 : ℝ) ≤ 1 / (#(availP1 E st b₀ x) : ℝ) by positivity)
      have hcancel : 1 / (#(availP1 E st b₀ x) : ℝ) *
          ((#(availP1 E st b₀ x) : ℝ) * seqAvg E b₀ F xs (E.stepCore st x w)) =
          seqAvg E b₀ F xs (E.stepCore st x w) := by field_simp [hpos.ne']
      linarith
    obtain ⟨st', hr, hle⟩ := ih (stepCore_invP1Mid E hM hw)
    exact ⟨st', ⟨w, hw, hr⟩, hle.trans havg⟩

private lemma stepP1Reach_procB (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st st' : BlowUpState α β r} (hr : StepP1Reach E b₀ L st st') :
    st'.procB = insert b₀ st.procB := by
  induction L generalizing st with
  | nil => subst hr; rfl
  | cons x xs ih =>
    rcases hr with ⟨w, _, hr'⟩
    rw [ih hr', E.stepCore_procB]

private lemma stepP1Reach_candFull_other (E : BlowUpEnv R G H Δ δ) {b₀ b : β} {L : List β}
    {st st' : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) (hr : StepP1Reach E b₀ L st st')
    (hb : b ∈ st.procB) : E.candFull st' b = E.candFull st b := by
  induction L generalizing st with
  | nil => subst hr; exact E.candFull_with_procB st _ b
  | cons x xs ih =>
    rcases hr with ⟨w, hw, hr'⟩
    have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
    have hxnot : x ∉ st.emb := (hM.hLpart x hxnb).1 (List.mem_cons_self ..)
    have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hM.hb₀).1
    have hbB : b ∈ E.BAll := hM.basic.procB_sub hb
    have hne : b ≠ b₀ := fun hEq ↦ (mem_sdiff.1 hM.hb₀).2 (hEq ▸ hb)
    have hdisj := (E.hBind (E.c b) (E.c b₀) b (E.mem_B_all_iff.1 hbB).2 b₀
      (E.mem_B_all_iff.1 hb₀B).2 hne).2.1
    have hnadj : ¬ H.Adj x b := fun hadj ↦
      Finset.disjoint_left.1 hdisj ((mem_neighborFinset H b x).2 hadj.symm) hxnb
    rw [ih (stepCore_invP1Mid E hM hw) hr' (by simpa using hb),
      E.candFull_stepCore_not_adj hxnot hnadj]

private lemma invP1_of_reach (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st st' : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) (hr : StepP1Reach E b₀ L st st')
    (hphi : E.phi st' ≤ 3 / 4) : InvP1 E st' := by
  induction L generalizing st with
  | nil =>
    subst hr
    have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hM.hb₀).1
    have hb₀L : E.c b₀ ∈ E.Large := E.c_mem_Large_of_mem_B_all hb₀B
    have hbasic' : E.InvBasic { st with procB := insert b₀ st.procB } :=
      ⟨hM.basic.emb_sub, insert_subset hb₀B hM.basic.procB_sub,
        hM.basic.mem_V, hM.basic.inj, hM.basic.adj, hM.basic.touch⟩
    have hhit' : E.InvHit { st with procB := insert b₀ st.procB } :=
      ⟨by simpa [E.candFull_with_procB] using hM.hit.not_hit,
        hM.hit.card_hitSet, hM.hit.seen_le⟩
    have hemb : st.emb = (insert b₀ st.procB).biUnion (fun b ↦ H.neighborFinset b) := by
      refine Subset.antisymm hM.emb_sub_cur ?_
      intro x hx
      rcases mem_biUnion.1 hx with ⟨b, hb, hxb⟩
      rcases mem_insert.1 hb with rfl | hb'
      · by_contra hnot; exact List.not_mem_nil ((hM.hLpart x hxb).2 hnot)
      · exact hM.procB_emb b hb' hxb
    refine ⟨hbasic', hhit', hemb, by simpa [E.candFull_with_procB] using hM.cf_ge, ?_, hphi⟩
    intro b hb
    rcases mem_insert.1 hb with hbb₀ | hb'
    · subst hbb₀
      rw [E.candR_with_procB]
      have hdeg : #(H.neighborFinset b ∩ st.emb) ≤ Δ :=
        (card_le_card inter_subset_left).trans
          (by rw [card_neighborFinset_eq_degree]; exact E.hΔH b)
      have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset b ∩ st.emb) :=
        (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
          (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg)
      have hk := E.k_ge_m_div_three hb₀L
      have hc1 : E.P.c₁ * (#(E.B (E.c b)) : ℝ) =
          (δ / 2) ^ Δ * ((#(E.B (E.c b)) : ℝ) / 3) := by
        rw [E.P.hc₁_eq]; ring
      rw [hc1]
      exact (mul_le_mul hpow hk (by positivity) (pow_nonneg E.delta_sub_eps_pos.le _)).trans
        hM.cr_b0_ge
    · rw [E.candR_with_procB]
      exact hM.cr_proc_ge b hb'
  | cons x xs ih =>
    rcases hr with ⟨w, hw, hr'⟩
    exact ih (stepCore_invP1Mid E hM hw) hr'

private lemma seqAvg_phi2_le (E : BlowUpEnv R G H Δ δ) {b₀ : β} {L : List β}
    {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st) :
    seqAvg E b₀ E.phi2 L st ≤ E.phi2 st := by
  induction L generalizing st with
  | nil => simp [seqAvg]
  | cons x xs ih =>
    dsimp [seqAvg]
    have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
    have hxL : E.c x ∈ E.Large := E.c_mem_Large_of_mem_H_main
      (E.NB_sub_H_main (E.mem_NB_iff.2 ⟨b₀, (mem_sdiff.1 hM.hb₀).1,
        (mem_neighborFinset H b₀ x).1 hxnb⟩))
    have hAsub : availP1 E st b₀ x ⊆ E.V (E.c x) :=
      sdiff_subset.trans (E.cand_sub_V st x)
    have hAcard : (E.P.σ₂ / 2) * (E.n (E.c x) : ℝ) ≤ (#(availP1 E st b₀ x) : ℝ) :=
      (mul_le_mul_of_nonneg_right E.sigma2_half_le_p1 (Nat.cast_nonneg _)).trans
        (availP1_card_ge E hM)
    have h1 : (1 / (#(availP1 E st b₀ x) : ℝ)) *
        ∑ w ∈ availP1 E st b₀ x, seqAvg E b₀ E.phi2 xs (E.stepCore st x w) ≤
        (1 / (#(availP1 E st b₀ x) : ℝ)) *
        ∑ w ∈ availP1 E st b₀ x, E.phi2 (E.stepCore st x w) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun w hw ↦ ih (stepCore_invP1Mid E hM hw))
        (by positivity)
    exact h1.trans (E.avg_phi2_stepCore_le hxL hAsub hAcard)

private lemma seqAvg_bad12_le (E : BlowUpEnv R G H Δ δ) {b₀ : β} {i : Fin r}
    (hiL : i ∈ E.Large) (hcb₀ : E.c b₀ = i) {T : Finset α} (hT : T ∈ E.T12Set i)
    {L : List β} {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st)
    (hcur : (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#T : ℝ) ≤
      (#(E.candFull st b₀ ∩ T) : ℝ)) :
    seqAvg E b₀ (fun s ↦ if (#(E.candFull s b₀ ∩ T) : ℝ) <
        (δ - E.P.ε) ^ (#(H.neighborFinset b₀ ∩ st.emb) + L.length) * (#T : ℝ)
        then (1 : ℝ) else 0) L st ≤
      (L.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by
  classical
  induction L generalizing st with
  | nil =>
    simp only [seqAvg, E.candFull_with_procB, List.length_nil, add_zero, Nat.cast_zero, zero_mul]
    rw [ite_eq_right (not_lt.2 hcur)]
  | cons x xs ih =>
    have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
    have hxnot : x ∉ st.emb := (hM.hLpart x hxnb).1 (List.mem_cons_self ..)
    have hxb₀ : H.Adj x b₀ := ((mem_neighborFinset H b₀ x).1 hxnb).symm
    have hxL : E.c x ∈ E.Large := E.c_mem_Large_of_mem_H_main
      (E.NB_sub_H_main (E.mem_NB_iff.2 ⟨b₀, (mem_sdiff.1 hM.hb₀).1, hxb₀.symm⟩))
    have hR : R.Adj (E.c x) i := hcb₀ ▸ E.c.map_rel hxb₀
    have hAcard := availP1_card_ge E hM
    have hApos : (0 : ℝ) < (#(availP1 E st b₀ x) : ℝ) :=
      Nat.cast_pos.2 (availP1_nonempty E hM).card_pos
    have hnb_card : ∀ w, #(H.neighborFinset b₀ ∩ (E.stepCore st x w).emb) =
        #(H.neighborFinset b₀ ∩ st.emb) + 1 := by
      intro w
      have hEq : H.neighborFinset b₀ ∩ insert x st.emb =
          insert x (H.neighborFinset b₀ ∩ st.emb) := by
        ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨hub, rfl | hu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hub, hu⟩
        · rintro (rfl | ⟨hub, hu⟩)
          · exact ⟨hxb₀.symm, Or.inl rfl⟩
          · exact ⟨hub, Or.inr hu⟩
      have hxnotNb : x ∉ H.neighborFinset b₀ ∩ st.emb := fun h ↦ hxnot (mem_inter.1 h).2
      rw [E.stepCore_emb, hEq, card_insert_of_notMem hxnotNb]
    have hTsub : T ⊆ E.V i := (E.mem_T12Set_iff.1 hT).1
    have hTcard : E.P.c₃ * (#(E.B i) : ℝ) ≤ (#T : ℝ) := (E.mem_T12Set_iff.1 hT).2
    have hdeg : #(H.neighborFinset b₀ ∩ st.emb) ≤ Δ :=
      (card_le_card inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree]; exact E.hΔH b₀)
    have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) :=
      (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
        (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg)
    have hcfT_ge : (E.n i : ℝ) * E.P.ε ≤ (#(E.candFull st b₀ ∩ T) : ℝ) := by
      have hm := E.m_ge_half hiL
      have h1 : (E.n i : ℝ) * E.P.ε ≤
          (δ / 2) ^ Δ * E.P.c₃ * (E.P.α / 2) * (E.n i : ℝ) := by
        have := E.P.hε_c₃; nlinarith [Nat.cast_nonneg (α := ℝ) (E.n i)]
      have h2 : E.P.c₃ * ((E.P.α / 2) * (E.n i : ℝ)) ≤ (#T : ℝ) :=
        (mul_le_mul_of_nonneg_left hm E.c3_pos.le).trans hTcard
      have h3 : (δ / 2) ^ Δ * (E.P.c₃ * ((E.P.α / 2) * (E.n i : ℝ))) ≤
          (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#T : ℝ) :=
        mul_le_mul hpow h2 (by have := E.c3_pos; have := E.P.hα_pos; positivity)
          (pow_nonneg E.delta_sub_eps_pos.le _)
      linarith
    have hbad_lt := E.card_badSet_lt hxL hiL hR (inter_subset_right.trans hTsub) hcfT_ge
    set A := availP1 E st b₀ x
    set Bset := A.filter fun w ↦ w ∈ E.badSet (E.c x) (E.candFull st b₀ ∩ T)
    have hB_lt : (#Bset : ℝ) < (E.n (E.c x) : ℝ) * E.P.ε :=
      lt_of_le_of_lt (by exact_mod_cast card_le_card (fun w hw ↦ (mem_filter.1 hw).2)) hbad_lt
    have hterm : ∀ w ∈ A, seqAvg E b₀
        (fun s ↦ if (#(E.candFull s b₀ ∩ T) : ℝ) <
          (δ - E.P.ε) ^ (#(H.neighborFinset b₀ ∩ st.emb) + (x :: xs).length) * (#T : ℝ)
          then (1 : ℝ) else 0) xs (E.stepCore st x w) ≤
        (if w ∈ Bset then (1 : ℝ) else 0) +
          (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by
      intro w hw
      have hM' := stepCore_invP1Mid E hM hw
      by_cases hwB : w ∈ Bset
      · rw [ite_eq_left hwB]
        have hle1 : seqAvg E b₀
            (fun s ↦ if (#(E.candFull s b₀ ∩ T) : ℝ) <
              (δ - E.P.ε) ^ (#(H.neighborFinset b₀ ∩ st.emb) + (x :: xs).length) * (#T : ℝ)
              then (1 : ℝ) else 0) xs (E.stepCore st x w) ≤ 1 := by
          calc
            _ ≤ seqAvg E b₀ (fun _ ↦ (1 : ℝ)) xs (E.stepCore st x w) :=
              seqAvg_le_of_reach E fun s _ ↦ by split_ifs <;> norm_num
            _ = 1 := seqAvg_const E hM' 1
        have hnn : (0 : ℝ) ≤
            (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by
          have := E.P.hε_pos; have := E.hδ0; positivity
        linarith
      · rw [ite_eq_right hwB, zero_add]
        have hwnotBad : w ∉ E.badSet (E.c x) (E.candFull st b₀ ∩ T) := fun hbad ↦
          hwB (mem_filter.2 ⟨hw, hbad⟩)
        have hwV : w ∈ E.V (E.c x) := E.cand_sub_V st x (mem_sdiff.1 hw).1
        have hgood := E.not_mem_badSet_ge hwV hwnotBad
        have hcur' : (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ (E.stepCore st x w).emb) *
            (#T : ℝ) ≤ (#(E.candFull (E.stepCore st x w) b₀ ∩ T) : ℝ) := by
          rw [hnb_card w, E.candFull_stepCore_adj hxnot hxb₀, inter_assoc, pow_succ']
          calc
            (δ - E.P.ε) * (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#T : ℝ)
                = (δ - E.P.ε) *
                    ((δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#T : ℝ)) := by
              ring
            _ ≤ (δ - E.P.ε) * (#(E.candFull st b₀ ∩ T) : ℝ) :=
              mul_le_mul_of_nonneg_left hcur E.delta_sub_eps_pos.le
            _ ≤ (#(G.neighborFinset w ∩ (E.candFull st b₀ ∩ T)) : ℝ) := hgood
        have hexp : #(H.neighborFinset b₀ ∩ st.emb) + (x :: xs).length =
            #(H.neighborFinset b₀ ∩ (E.stepCore st x w).emb) + xs.length := by
          rw [hnb_card w, List.length_cons]; omega
        rw [hexp]
        exact ih hM' hcur'
    dsimp [seqAvg]
    have hsum1 : ∑ w ∈ A, ((if w ∈ Bset then (1 : ℝ) else 0) +
        (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ))) =
        (#Bset : ℝ) +
          (#A : ℝ) * ((xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ))) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const,
        nsmul_eq_mul, mul_one]
      have hflt : A.filter (fun w ↦ w ∈ Bset) = Bset := by ext w; simp [Bset]
      rw [hflt]
    have hfrac : (1 / (#A : ℝ)) * (#Bset : ℝ) ≤ E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ) := by
      have hn_pos : (0 : ℝ) < (E.n (E.c x) : ℝ) := by
        rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hxL).card_pos
      have hden_pos : (0 : ℝ) < (1 / 4 : ℝ) * (δ / 2) ^ Δ := by have := E.hδ0; positivity
      rw [one_div_mul_eq_div, div_le_div_iff₀ hApos hden_pos]
      have h1 : (#Bset : ℝ) * ((1 / 4 : ℝ) * (δ / 2) ^ Δ) ≤
          ((E.n (E.c x) : ℝ) * E.P.ε) * ((1 / 4 : ℝ) * (δ / 2) ^ Δ) :=
        mul_le_mul_of_nonneg_right hB_lt.le hden_pos.le
      have h2 : E.P.ε * (((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (E.n (E.c x) : ℝ)) ≤
          E.P.ε * (#A : ℝ) :=
        mul_le_mul_of_nonneg_left hAcard E.P.hε_pos.le
      linarith
    calc
      (1 / (#A : ℝ)) * ∑ w ∈ A, seqAvg E b₀ _ xs (E.stepCore st x w)
          ≤ (1 / (#A : ℝ)) * ∑ w ∈ A, ((if w ∈ Bset then (1 : ℝ) else 0) +
              (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = (1 / (#A : ℝ)) * (#Bset : ℝ) +
            (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by
        rw [hsum1, mul_add]; congr 1; field_simp [hApos.ne']
      _ ≤ E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ) +
            (xs.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by linarith
      _ = ((x :: xs).length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma invP1Mid_start (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP1 : InvP1 E st) {b₀ : β} (hb₀ : b₀ ∈ E.BAll \ st.procB) :
    InvP1Mid E b₀ (H.neighborFinset b₀).toList st := by
  have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hb₀).1
  have hdisj_emb : Disjoint (H.neighborFinset b₀) st.emb := by
    rw [hP1.emb_eq, Finset.disjoint_right]
    intro x hx hxb₀
    rcases mem_biUnion.1 hx with ⟨b, hb, hxb⟩
    have hne : b₀ ≠ b := fun hEq ↦ (mem_sdiff.1 hb₀).2 (hEq ▸ hb)
    have hdisj := (E.hBind (E.c b₀) (E.c b) b₀ (E.mem_B_all_iff.1 hb₀B).2 b
      (E.mem_B_all_iff.1 (hP1.basic.procB_sub hb)).2 hne).2.1
    exact Finset.disjoint_left.1 hdisj hxb₀ hxb
  have hnb_emp : H.neighborFinset b₀ ∩ st.emb = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 hdisj_emb
  refine ⟨hb₀, nodup_toList _, fun x hx ↦ mem_toList.1 hx, ?_, hP1.basic, hP1.hit,
    ?_, fun b hb ↦ hP1.emb_eq ▸ subset_biUnion_of_mem (fun b ↦ H.neighborFinset b) hb,
    hP1.emb_eq ▸ biUnion_subset_biUnion_of_subset_left _ (subset_insert b₀ st.procB),
    hP1.cf_ge, ?_, hP1.cr_ge⟩
  · intro x hx
    exact ⟨fun _ hxemb ↦ Finset.disjoint_left.1 hdisj_emb hx hxemb, fun _ ↦ mem_toList.2 hx⟩
  · rw [hP1.emb_eq]
    intro x hx
    rcases mem_biUnion.1 hx with ⟨b, hb, hxb⟩
    exact E.mem_NB_iff.2 ⟨b, hP1.basic.procB_sub hb, (mem_neighborFinset H b x).1 hxb⟩
  · have hcf : E.candFull st b₀ = E.V (E.c b₀) := by
      ext v; simp [E.mem_candFull_iff, hnb_emp]
    rw [hnb_emp, card_empty, pow_zero, one_mul, E.candR_eq, hcf,
      inter_eq_right.2 (E.hResSub (E.c b₀))]

private lemma seqAvg_phi12_le (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP1 : InvP1 E st) {b₀ : β} (hb₀ : b₀ ∈ E.BAll \ st.procB) :
    seqAvg E b₀ E.phi12 (H.neighborFinset b₀).toList st ≤ E.phi12 st := by
  set L := (H.neighborFinset b₀).toList
  have hM := invP1Mid_start E hP1 hb₀
  have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hb₀).1
  have hcb₀L : E.c b₀ ∈ E.Large := E.c_mem_Large_of_mem_B_all hb₀B
  rw [seqAvg_eq_of_reach E (fun s _ ↦ E.phi12_eq s), E.phi12_eq st]
  rw [seqAvg_sum]
  refine sum_le_sum fun i hiL ↦ ?_
  rw [seqAvg_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [seqAvg_sum]
  refine sum_le_sum fun T hT ↦ ?_
  by_cases hb₀Bi : b₀ ∈ E.B i
  · have hcb₀ : E.c b₀ = i :=
      (mem_filter.1 ((E.hBin i (by rw [← E.n_eq]; exact E.mem_Large_iff.1 hiL)).1 hb₀Bi)).2
    have hb₀not : b₀ ∉ E.B i ∩ st.procB := fun h ↦ (mem_sdiff.1 hb₀).2 (mem_inter.1 h).2
    have hprod_eq : ∀ st', StepP1Reach E b₀ L st st' →
        ∏ b ∈ E.B i ∩ st'.procB, E.factor12 st' T b =
        (∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b) * E.factor12 st' T b₀ := by
      intro st' hr
      have hproc' := stepP1Reach_procB E hr
      have hset : E.B i ∩ st'.procB = insert b₀ (E.B i ∩ st.procB) := by
        rw [hproc']; ext b; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hb1, rfl | hb2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hb1, hb2⟩
        · rintro (rfl | ⟨hb1, hb2⟩)
          · exact ⟨hb₀Bi, Or.inl rfl⟩
          · exact ⟨hb1, Or.inr hb2⟩
      rw [hset, prod_insert hb₀not, mul_comm]
      congr 1
      refine prod_congr rfl fun b hb ↦ ?_
      rw [E.factor12_eq, E.factor12_eq, stepP1Reach_candFull_other E hM hr (mem_inter.1 hb).2]
    rw [seqAvg_eq_of_reach E hprod_eq, seqAvg_const_mul]
    have hold_nn : 0 ≤ ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b :=
      Finset.prod_nonneg fun b _ ↦ E.factor12_nonneg st T b
    have hfac_le : seqAvg E b₀ (fun s ↦ E.factor12 s T b₀) L st ≤ 1 := by
      have hnb_emp : H.neighborFinset b₀ ∩ st.emb = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        intro x hx; exact (hM.hLpart x hx).1 (mem_toList.2 hx)
      have hcf0 : E.candFull st b₀ = E.V i := by
        ext v; simp [E.mem_candFull_iff, hnb_emp, hcb₀]
      have hcur0 : (δ - E.P.ε) ^ #(H.neighborFinset b₀ ∩ st.emb) * (#T : ℝ) ≤
          (#(E.candFull st b₀ ∩ T) : ℝ) := by
        rw [hnb_emp, card_empty, pow_zero, one_mul, hcf0,
          inter_eq_right.2 (E.mem_T12Set_iff.1 hT).1]
      have hTpos : (0 : ℝ) < (#T : ℝ) := by
        have hm := E.m_ge_half hiL
        have hTge := (E.mem_T12Set_iff.1 hT).2
        have hn : (0 : ℝ) < (E.n i : ℝ) := by
          rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hiL).card_pos
        have hBpos : (0 : ℝ) < (#(E.B i) : ℝ) := by nlinarith [E.P.hα_pos]
        nlinarith [E.c3_pos]
      have hpt : ∀ s, StepP1Reach E b₀ L st s → E.factor12 s T b₀ ≤
          (1 / 2 : ℝ) + ((2 : ℝ) ^ E.P.K₁ / 2) *
            (if (#(E.candFull s b₀ ∩ T) : ℝ) <
              (δ - E.P.ε) ^ (#(H.neighborFinset b₀ ∩ st.emb) + L.length) * (#T : ℝ)
              then (1 : ℝ) else 0) := by
        intro s _
        rw [E.factor12_eq]
        split_ifs with hdisj hlt
        · linarith
        · exfalso
          have h0 : #(E.candFull s b₀ ∩ T) = 0 := by
            rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, card_empty]
          rw [h0, Nat.cast_zero] at hlt
          exact hlt (mul_pos (pow_pos E.delta_sub_eps_pos _) hTpos)
        · have : (0 : ℝ) ≤ (2 : ℝ) ^ E.P.K₁ / 2 := by positivity
          linarith
        · linarith
      have hbad := seqAvg_bad12_le E hiL hcb₀ hT hM hcur0
      have hLlen : (L.length : ℝ) ≤ (Δ : ℝ) := by
        have hnat : L.length ≤ Δ := by
          rw [length_toList, card_neighborFinset_eq_degree]; exact E.hΔH b₀
        exact_mod_cast hnat
      have hstep1 := (seqAvg_le_of_reach E hpt).trans_eq
        (by rw [seqAvg_add, seqAvg_const E hM, seqAvg_const_mul])
      have hstep2 : ((2 : ℝ) ^ E.P.K₁ / 2) *
          ((L.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ))) ≤ 1 / 2 := by
        have h1 : (L.length : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) ≤
            (Δ : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ)) :=
          mul_le_mul_of_nonneg_right hLlen (by have := E.P.hε_pos; have := E.hδ0; positivity)
        have h2 : ((2 : ℝ) ^ E.P.K₁ / 2) *
            ((Δ : ℝ) * (E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ))) =
            ((Δ : ℝ) * E.P.ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (2 : ℝ) ^ E.P.K₁) / 2 := by
          ring
        have hK1 := E.P.hε_K₁
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ E.P.K₁ / 2 by
          positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbad (show (0 : ℝ) ≤ (2 : ℝ) ^ E.P.K₁ / 2 by
        positivity)
      linarith
    calc
      (∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b) *
          seqAvg E b₀ (fun s ↦ E.factor12 s T b₀) L st
          ≤ (∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b) * 1 :=
        mul_le_mul_of_nonneg_left hfac_le hold_nn
      _ = ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b := mul_one _
  · have hEq : ∀ st', StepP1Reach E b₀ L st st' →
        ∏ b ∈ E.B i ∩ st'.procB, E.factor12 st' T b =
        ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b := by
      intro st' hr
      have hset : E.B i ∩ st'.procB = E.B i ∩ st.procB := by
        rw [stepP1Reach_procB E hr]; ext b; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hb1, h⟩ ↦ ⟨hb1, h.resolve_left fun hEq ↦ hb₀Bi (hEq ▸ hb1)⟩,
          fun ⟨hb1, hb2⟩ ↦ ⟨hb1, Or.inr hb2⟩⟩
      rw [hset]
      refine prod_congr rfl fun b hb ↦ ?_
      rw [E.factor12_eq, E.factor12_eq, stepP1Reach_candFull_other E hM hr (mem_inter.1 hb).2]
    rw [seqAvg_eq_of_reach E hEq, seqAvg_const E hM]

private lemma seqAvg_good13_ge (E : BlowUpEnv R G H Δ δ) {b₀ : β} {i : Fin r}
    (hiL : i ∈ E.Large) (hcb₀ : E.c b₀ = i) {v : α} (_hvV : v ∈ E.V i)
    {L : List β} {st : BlowUpState α β r} (hM : InvP1Mid E b₀ L st)
    (hvCF : v ∈ E.candFull st b₀)
    (hcur : ∀ y ∈ L,
      (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (δ * (E.n (E.c y) : ℝ)) ≤
        (#(E.candFull st y ∩ G.neighborFinset v) : ℝ)) :
    E.P.q₀ ^ L.length ≤
      seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) L st := by
  induction L generalizing st with
  | nil =>
    simp only [seqAvg, E.candFull_with_procB, List.length_nil, pow_zero]
    rw [ite_eq_left hvCF]
  | cons x xs ih =>
    have hxnb : x ∈ H.neighborFinset b₀ := hM.hLsub x (List.mem_cons_self ..)
    have hxnot : x ∉ st.emb := (hM.hLpart x hxnb).1 (List.mem_cons_self ..)
    have hxb₀ : H.Adj x b₀ := ((mem_neighborFinset H b₀ x).1 hxnb).symm
    have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hM.hb₀).1
    have hxNB : x ∈ E.NB := E.mem_NB_iff.2 ⟨b₀, hb₀B, hxb₀.symm⟩
    have hxM : x ∈ E.HMain := E.NB_sub_H_main hxNB
    have hxL : E.c x ∈ E.Large := E.c_mem_Large_of_mem_H_main hxM
    have hApos : (0 : ℝ) < (#(availP1 E st b₀ x) : ℝ) :=
      Nat.cast_pos.2 (availP1_nonempty E hM).card_pos
    set A := availP1 E st b₀ x
    set xsAdj := xs.toFinset.filter (H.Adj x)
    set goodV := A.filter fun w ↦ G.Adj w v ∧
      ∀ y ∈ xsAdj, w ∉ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)
    have hq₀_nn : 0 ≤ E.P.q₀ := by rw [E.P.hq₀_eq]; have := E.hδ0; positivity
    have hgood_card : E.P.q₀ * (#A : ℝ) ≤ (#goodV : ℝ) := by
      have hdeg_le_sub : ∀ y ∈ x :: xs, #(H.neighborFinset y ∩ st.emb) ≤ Δ - 1 := by
        intro y hy
        have hynb : b₀ ∈ H.neighborFinset y :=
          (mem_neighborFinset H y b₀).2 ((mem_neighborFinset H b₀ y).1 (hM.hLsub y hy)).symm
        have hb₀not : b₀ ∉ st.emb := fun h ↦
          Finset.disjoint_left.1 E.disj_B_all_NB hb₀B (hM.emb_sub_NB h)
        have hssub : H.neighborFinset y ∩ st.emb ⊂ H.neighborFinset y :=
          Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun hEq ↦
            hb₀not (mem_inter.1 (hEq.symm ▸ hynb)).2⟩
        have hlt : #(H.neighborFinset y ∩ st.emb) < H.degree y := by
          rw [← card_neighborFinset_eq_degree]; exact card_lt_card hssub
        have hΔy := E.hΔH y
        omega
      have hpow_ge : ∀ y ∈ x :: xs,
          2 * (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * δ := by
        intro y hy
        have h1 : (δ / 2) ^ (Δ - 1) ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) :=
          (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge (Δ - 1)).trans
            (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one (hdeg_le_sub y hy))
        have h2 : 2 * (δ / 2) ^ Δ = (δ / 2) ^ (Δ - 1) * δ := by
          have hΔ1 : Δ = (Δ - 1) + 1 := (Nat.sub_add_cancel E.hΔ).symm
          conv_lhs => rw [hΔ1, pow_succ]
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 E.hδ0.le
      have hcfV_x : 2 * (δ / 2) ^ Δ * (E.n (E.c x) : ℝ) ≤
          (#(E.candFull st x ∩ G.neighborFinset v) : ℝ) := by
        have h1 := hcur x (List.mem_cons_self ..)
        have h2 := hpow_ge x (List.mem_cons_self ..)
        have h3 : 2 * (δ / 2) ^ Δ * (E.n (E.c x) : ℝ) ≤
            (δ - E.P.ε) ^ #(H.neighborFinset x ∩ st.emb) * δ * (E.n (E.c x) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        linarith
      set remY := H.neighborFinset x ∩ (E.HMain \ insert x st.emb)
      have hsub : (E.candFull st x ∩ G.neighborFinset v) \ goodV ⊆
          E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
          E.badSet (E.c x) (E.candR st b₀) ∪
          remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)) ∪
          xsAdj.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) := by
        intro w hw
        rcases mem_sdiff.1 hw with ⟨hwInter, hwnotG⟩
        rcases mem_inter.1 hwInter with ⟨hwCF, hwv⟩
        have hwV : w ∈ E.V (E.c x) := E.candFull_sub_V st x hwCF
        have hwvAdj : G.Adj w v := ((mem_neighborFinset G v w).1 hwv).symm
        by_cases hwA : w ∈ A
        · have hbad : ∃ y ∈ xsAdj,
              w ∈ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v) := by
            by_contra hno; push Not at hno
            exact hwnotG (mem_filter.2 ⟨hwA, hwvAdj, hno⟩)
          rcases hbad with ⟨y, hy, hwy⟩
          exact mem_union_right _ (mem_biUnion.2 ⟨y, hy, hwy⟩)
        · apply mem_union_left
          by_cases haR : w ∈ E.Res (E.c x)
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ haR)))
          · by_cases haU : w ∈ E.used st (E.c x)
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ haU)))
            · have haCand : w ∈ E.cand st x :=
                E.cand_eq st x ▸ mem_inter.2 ⟨hwCF, E.mem_free_iff.2 ⟨hwV, haR, haU⟩⟩
              have haExcl : w ∈
                  (if x ∈ E.Touch (E.c x) then E.V (E.c x) \ E.U (E.c x) else ∅) ∪
                  E.badSet (E.c x) (E.candR st b₀) ∪
                  remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)) := by
                by_contra hno; exact hwA (mem_sdiff.2 ⟨haCand, hno⟩)
              rcases mem_union.1 haExcl with h12 | h3
              · rcases mem_union.1 h12 with h1 | h2
                · split_ifs at h1
                  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
                  · exact False.elim (notMem_empty _ h1)
                · exact mem_union_left _ (mem_union_right _ h2)
              · exact mem_union_right _ h3
      have hbadR : (#(E.badSet (E.c x) (E.candR st b₀)) : ℝ) ≤ (E.n (E.c x) : ℝ) * E.P.ε :=
        (E.card_badSet_lt hxL (hcb₀.symm ▸ hiL) (E.c.map_rel hxb₀)
          (E.candR_sub_V st b₀) (candR_b0_ge_eps E hM)).le
      have hbadY : ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) ≤
          (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by
        have hterm : ∀ y ∈ remY,
            (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) ≤ (E.n (E.c x) : ℝ) * E.P.ε := by
          intro y hy
          rcases mem_inter.1 hy with ⟨hxy, hyMnot⟩
          rcases mem_sdiff.1 hyMnot with ⟨hyM, hynotIns⟩
          have hynot : y ∉ st.emb := fun h ↦ hynotIns (mem_insert_of_mem h)
          have hyL : E.c y ∈ E.Large := E.c_mem_Large_of_mem_H_main hyM
          have hcfy := candFull_ge_half_pow E hM (mem_sdiff.2 ⟨hyM, hynot⟩)
          have heps_le : E.P.ε ≤ (δ / 2) ^ Δ := by
            have h1 := E.P.hε_σ₁; rw [E.P.hσ₁_eq] at h1
            have hα := E.P.hα_le_half
            have hpos : (0 : ℝ) ≤ (δ / 2) ^ Δ := by have := E.hδ0; positivity
            nlinarith
          have hge : (E.n (E.c y) : ℝ) * E.P.ε ≤ (#(E.candFull st y) : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (E.n (E.c y))]
          exact (E.card_badSet_lt hxL hyL (E.c.map_rel ((mem_neighborFinset H x y).1 hxy))
            (E.candFull_sub_V st y) hge).le
        have hcard_rem : (#remY : ℝ) ≤ (Δ : ℝ) := by
          have hnat : #remY ≤ Δ := (card_le_card inter_subset_left).trans
            (by rw [card_neighborFinset_eq_degree]; exact E.hΔH x)
          exact_mod_cast hnat
        calc
          ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ)
              ≤ ∑ _y ∈ remY, (E.n (E.c x) : ℝ) * E.P.ε := sum_le_sum hterm
          _ = (#remY : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) :=
            mul_le_mul_of_nonneg_right hcard_rem (by have := E.P.hε_pos; positivity)
      have hbadXs : ∑ y ∈ xsAdj,
          (#(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) : ℝ) ≤
          (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by
        have hterm : ∀ y ∈ xsAdj,
            (#(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) : ℝ) ≤
              (E.n (E.c x) : ℝ) * E.P.ε := by
          intro y hy
          rcases mem_filter.1 hy with ⟨hyxs, hxy⟩
          have hyList : y ∈ xs := List.mem_toFinset.1 hyxs
          have hyCons : y ∈ x :: xs := List.mem_cons_of_mem x hyList
          have hyL : E.c y ∈ E.Large := E.c_mem_Large_of_mem_H_main (E.NB_sub_H_main
            (E.mem_NB_iff.2 ⟨b₀, hb₀B,
              (mem_neighborFinset H b₀ y).1 (hM.hLsub y hyCons)⟩))
          have hcfVy : 2 * (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) ≤
              (#(E.candFull st y ∩ G.neighborFinset v) : ℝ) := by
            have h1 := hcur y hyCons
            have h2 := hpow_ge y hyCons
            have h3 : 2 * (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) ≤
                (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * δ * (E.n (E.c y) : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
            linarith
          have heps_le : E.P.ε ≤ 2 * (δ / 2) ^ Δ := by
            have h1 := E.P.hε_σ₁; rw [E.P.hσ₁_eq] at h1
            have hα := E.P.hα_le_half
            have hpos : (0 : ℝ) ≤ (δ / 2) ^ Δ := by have := E.hδ0; positivity
            nlinarith
          have hge : (E.n (E.c y) : ℝ) * E.P.ε ≤
              (#(E.candFull st y ∩ G.neighborFinset v) : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (E.n (E.c y))]
          exact (E.card_badSet_lt hxL hyL (E.c.map_rel hxy)
            (inter_subset_left.trans (E.candFull_sub_V st y)) hge).le
        have hcard_xs : (#xsAdj : ℝ) ≤ (Δ : ℝ) := by
          have hsubNb : xsAdj ⊆ H.neighborFinset x := fun y hy ↦
            (mem_neighborFinset H x y).2 (mem_filter.1 hy).2
          have hnat : #xsAdj ≤ Δ := (card_le_card hsubNb).trans
            (by rw [card_neighborFinset_eq_degree]; exact E.hΔH x)
          exact_mod_cast hnat
        calc
          ∑ y ∈ xsAdj, (#(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) : ℝ)
              ≤ ∑ _y ∈ xsAdj, (E.n (E.c x) : ℝ) * E.P.ε := sum_le_sum hterm
          _ = (#xsAdj : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) :=
            mul_le_mul_of_nonneg_right hcard_xs (by have := E.P.hε_pos; positivity)
      have hcard_sd : (#((E.candFull st x ∩ G.neighborFinset v) \ goodV) : ℝ) ≤
          (#(E.Res (E.c x)) : ℝ) + (#(E.used st (E.c x)) : ℝ) +
          (#(E.V (E.c x) \ E.U (E.c x)) : ℝ) + (#(E.badSet (E.c x) (E.candR st b₀)) : ℝ) +
          ∑ y ∈ remY, (#(E.badSet (E.c x) (E.candFull st y)) : ℝ) +
          ∑ y ∈ xsAdj,
            (#(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) : ℝ) := by
        have hnat : #((E.candFull st x ∩ G.neighborFinset v) \ goodV) ≤
            #(E.Res (E.c x)) + #(E.used st (E.c x)) + #(E.V (E.c x) \ E.U (E.c x)) +
            #(E.badSet (E.c x) (E.candR st b₀)) +
            ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) +
            ∑ y ∈ xsAdj, #(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) := by
          have h0 := card_le_card hsub
          have h1 := card_union_le
            (E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
              E.badSet (E.c x) (E.candR st b₀) ∪
              remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)))
            (xsAdj.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)))
          have h2 := card_union_le
            (E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)) ∪
              E.badSet (E.c x) (E.candR st b₀))
            (remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y)))
          have h3 := card_union_le
            (E.Res (E.c x) ∪ E.used st (E.c x) ∪ (E.V (E.c x) \ E.U (E.c x)))
            (E.badSet (E.c x) (E.candR st b₀))
          have h4 := card_union_le (E.Res (E.c x) ∪ E.used st (E.c x)) (E.V (E.c x) \ E.U (E.c x))
          have h5 := card_union_le (E.Res (E.c x)) (E.used st (E.c x))
          have h6 : #(remY.biUnion (fun y ↦ E.badSet (E.c x) (E.candFull st y))) ≤
              ∑ y ∈ remY, #(E.badSet (E.c x) (E.candFull st y)) := card_biUnion_le
          have h7 : #(xsAdj.biUnion
                (fun y ↦ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v))) ≤
              ∑ y ∈ xsAdj,
                #(E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v)) :=
            card_biUnion_le
          omega
        exact_mod_cast hnat
      have hgood_sub : goodV ⊆ E.candFull st x ∩ G.neighborFinset v := by
        intro w hw
        rcases mem_filter.1 hw with ⟨hwA, hwv, _⟩
        exact mem_inter.2 ⟨E.cand_sub_candFull st x (mem_sdiff.1 hwA).1,
          (mem_neighborFinset G v w).2 hwv.symm⟩
      have hsum_eq : (#goodV : ℝ) + (#((E.candFull st x ∩ G.neighborFinset v) \ goodV) : ℝ) =
          (#(E.candFull st x ∩ G.neighborFinset v) : ℝ) := by
        have hnat : #goodV + #((E.candFull st x ∩ G.neighborFinset v) \ goodV) =
            #(E.candFull st x ∩ G.neighborFinset v) := by
          rw [add_comm]; exact card_sdiff_add_card_eq_card hgood_sub
        exact_mod_cast hnat
      have hRes := E.k_le_half_alpha_n hxL
      have hUsed := card_used_le_of_sub_NB E hM.emb_sub_NB (E.c x)
      have hU := E.card_sdiff_U_le (E.c x)
      have hn_nn : (0 : ℝ) ≤ (E.n (E.c x) : ℝ) := Nat.cast_nonneg _
      have hL1 := mul_le_mul_of_nonneg_right E.P.hα_load hn_nn
      have hL2 := mul_le_mul_of_nonneg_right E.P.hε_bad_p1 hn_nn
      have hAleN : (#A : ℝ) ≤ (E.n (E.c x) : ℝ) := by
        have hnat : #A ≤ E.n (E.c x) := by
          rw [E.n_eq]; exact card_le_card (sdiff_subset.trans (E.cand_sub_V st x))
        exact_mod_cast hnat
      have hq0_le : E.P.q₀ * (#A : ℝ) ≤ E.P.q₀ * (E.n (E.c x) : ℝ) :=
        mul_le_mul_of_nonneg_left hAleN hq₀_nn
      have hpow_nn : (0 : ℝ) ≤ (δ / 2) ^ Δ * (E.n (E.c x) : ℝ) := by
        have := E.hδ0; positivity
      rw [E.P.hq₀_eq] at hq0_le ⊢
      push_cast at hL2 hU
      linarith
    have hgood_ih : ∀ w ∈ goodV, E.P.q₀ ^ xs.length ≤
        seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0)
          xs (E.stepCore st x w) := by
      intro w hw
      rcases mem_filter.1 hw with ⟨hwA, hwv, hgoodY⟩
      have hM' := stepCore_invP1Mid E hM hwA
      have hvCF' : v ∈ E.candFull (E.stepCore st x w) b₀ := by
        rw [E.candFull_stepCore_adj hxnot hxb₀]
        exact mem_inter.2 ⟨(mem_neighborFinset G w v).2 hwv, hvCF⟩
      refine ih hM' hvCF' fun y hy ↦ ?_
      by_cases hxy : H.Adj x y
      · have hwnotBad : w ∉ E.badSet (E.c x) (E.candFull st y ∩ G.neighborFinset v) :=
          hgoodY y (mem_filter.2 ⟨List.mem_toFinset.2 hy, hxy⟩)
        have hwV : w ∈ E.V (E.c x) := E.cand_sub_V st x (mem_sdiff.1 hwA).1
        have hgood := E.not_mem_badSet_ge hwV hwnotBad
        have hnb_eq : H.neighborFinset y ∩ insert x st.emb =
            insert x (H.neighborFinset y ∩ st.emb) := by
          ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨huy, rfl | hu⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨huy, hu⟩
          · rintro (rfl | ⟨huy, hu⟩)
            · exact ⟨hxy.symm, Or.inl rfl⟩
            · exact ⟨huy, Or.inr hu⟩
        have hxnotNb : x ∉ H.neighborFinset y ∩ st.emb := fun h ↦ hxnot (mem_inter.1 h).2
        rw [E.stepCore_emb, hnb_eq, card_insert_of_notMem hxnotNb,
          E.candFull_stepCore_adj hxnot hxy, inter_assoc, pow_succ']
        calc
          (δ - E.P.ε) * (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) *
              (δ * (E.n (E.c y) : ℝ))
              = (δ - E.P.ε) * ((δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) *
                  (δ * (E.n (E.c y) : ℝ))) := by ring
          _ ≤ (δ - E.P.ε) * (#(E.candFull st y ∩ G.neighborFinset v) : ℝ) :=
            mul_le_mul_of_nonneg_left (hcur y (List.mem_cons_of_mem x hy)) E.delta_sub_eps_pos.le
          _ ≤ (#(G.neighborFinset w ∩ (E.candFull st y ∩ G.neighborFinset v)) : ℝ) := hgood
      · have hnb_eq : H.neighborFinset y ∩ insert x st.emb = H.neighborFinset y ∩ st.emb := by
          ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨huy, rfl | hu⟩
            · exact absurd huy.symm hxy
            · exact ⟨huy, hu⟩
          · rintro ⟨huy, hu⟩; exact ⟨huy, Or.inr hu⟩
        rw [E.stepCore_emb, hnb_eq, E.candFull_stepCore_not_adj hxnot hxy]
        exact hcur y (List.mem_cons_of_mem x hy)
    have hnn_all : ∀ w ∈ A, 0 ≤ seqAvg E b₀
        (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) xs (E.stepCore st x w) := by
      intro w hw
      calc
        0 = seqAvg E b₀ (fun _ ↦ (0 : ℝ)) xs (E.stepCore st x w) :=
          (seqAvg_const E (stepCore_invP1Mid E hM hw) 0).symm
        _ ≤ _ := seqAvg_le_of_reach E fun s _ ↦ by split_ifs <;> norm_num
    dsimp [seqAvg]
    have hsum_ge : (#goodV : ℝ) * E.P.q₀ ^ xs.length ≤
        ∑ w ∈ A, seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0)
          xs (E.stepCore st x w) := by
      calc
        (#goodV : ℝ) * E.P.q₀ ^ xs.length = ∑ _w ∈ goodV, E.P.q₀ ^ xs.length := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ goodV, seqAvg E b₀
            (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0)
            xs (E.stepCore st x w) := sum_le_sum hgood_ih
        _ ≤ ∑ w ∈ A, seqAvg E b₀
            (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0)
            xs (E.stepCore st x w) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w hw _ ↦ hnn_all w hw
    calc
      E.P.q₀ ^ (x :: xs).length
          = (1 / (#A : ℝ)) * ((E.P.q₀ * (#A : ℝ)) * E.P.q₀ ^ xs.length) := by
        rw [List.length_cons, pow_succ']; field_simp [hApos.ne']
      _ ≤ (1 / (#A : ℝ)) * ((#goodV : ℝ) * E.P.q₀ ^ xs.length) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgood_card (pow_nonneg hq₀_nn _))
          (by positivity)
      _ ≤ (1 / (#A : ℝ)) * ∑ w ∈ A, seqAvg E b₀
            (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) xs (E.stepCore st x w) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

private lemma seqAvg_phi13_le (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP1 : InvP1 E st) {b₀ : β} (hb₀ : b₀ ∈ E.BAll \ st.procB) :
    seqAvg E b₀ E.phi13 (H.neighborFinset b₀).toList st ≤ E.phi13 st := by
  set L := (H.neighborFinset b₀).toList
  have hM := invP1Mid_start E hP1 hb₀
  have hb₀B : b₀ ∈ E.BAll := (mem_sdiff.1 hb₀).1
  rw [seqAvg_eq_of_reach E (fun s _ ↦ E.phi13_eq s), E.phi13_eq st]
  rw [seqAvg_sum]
  refine sum_le_sum fun i hiL ↦ ?_
  rw [seqAvg_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [seqAvg_sum]
  refine sum_le_sum fun v hvV ↦ ?_
  by_cases hb₀Bi : b₀ ∈ E.B i
  · have hcb₀ : E.c b₀ = i :=
      (mem_filter.1 ((E.hBin i (by rw [← E.n_eq]; exact E.mem_Large_iff.1 hiL)).1 hb₀Bi)).2
    have hb₀not : b₀ ∉ E.B i ∩ st.procB := fun h ↦ (mem_sdiff.1 hb₀).2 (mem_inter.1 h).2
    have hprod_eq : ∀ st', StepP1Reach E b₀ L st st' →
        ∏ b ∈ E.B i ∩ st'.procB, E.factor13 st' v b =
        (∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b) * E.factor13 st' v b₀ := by
      intro st' hr
      have hset : E.B i ∩ st'.procB = insert b₀ (E.B i ∩ st.procB) := by
        rw [stepP1Reach_procB E hr]; ext b; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hb1, rfl | hb2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hb1, hb2⟩
        · rintro (rfl | ⟨hb1, hb2⟩)
          · exact ⟨hb₀Bi, Or.inl rfl⟩
          · exact ⟨hb1, Or.inr hb2⟩
      rw [hset, prod_insert hb₀not, mul_comm]
      congr 1
      refine prod_congr rfl fun b hb ↦ ?_
      rw [E.factor13_eq, E.factor13_eq, stepP1Reach_candFull_other E hM hr (mem_inter.1 hb).2]
    rw [seqAvg_eq_of_reach E hprod_eq, seqAvg_const_mul]
    have hold_nn : 0 ≤ ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b :=
      Finset.prod_nonneg fun b _ ↦ E.factor13_nonneg st v b
    have hfac_le : seqAvg E b₀ (fun s ↦ E.factor13 s v b₀) L st ≤ 1 := by
      have hnb_emp : H.neighborFinset b₀ ∩ st.emb = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        intro x hx; exact (hM.hLpart x hx).1 (mem_toList.2 hx)
      have hvCF0 : v ∈ E.candFull st b₀ := by
        rw [E.mem_candFull_iff, hcb₀, hnb_emp]
        exact ⟨hvV, fun _ h ↦ False.elim (notMem_empty _ h)⟩
      have hcur0 : ∀ y ∈ L,
          (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (δ * (E.n (E.c y) : ℝ)) ≤
            (#(E.candFull st y ∩ G.neighborFinset v) : ℝ) := by
        intro y hy
        have hynb : y ∈ H.neighborFinset b₀ := mem_toList.1 hy
        have hdisjY : H.neighborFinset y ∩ st.emb = ∅ := by
          rw [← Finset.disjoint_iff_inter_eq_empty, hP1.emb_eq, Finset.disjoint_right]
          intro z hz hzy
          rcases mem_biUnion.1 hz with ⟨b, hb, hzb⟩
          have hne : b₀ ≠ b := fun hEq ↦ (mem_sdiff.1 hb₀).2 (hEq ▸ hb)
          have hnoEdge := (E.hBind (E.c b₀) (E.c b) b₀ (E.mem_B_all_iff.1 hb₀B).2 b
            (E.mem_B_all_iff.1 (hP1.basic.procB_sub hb)).2 hne).2.2
          exact hnoEdge y hynb z hzb ((mem_neighborFinset H y z).1 hzy)
        have hcfY : E.candFull st y = E.V (E.c y) := by
          ext a; simp [E.mem_candFull_iff, hdisjY]
        rw [hdisjY, card_empty, pow_zero, one_mul, hcfY, inter_comm]
        have hR : R.Adj i (E.c y) := hcb₀ ▸ E.c.map_rel ((mem_neighborFinset H b₀ y).1 hynb)
        simpa [E.n_eq] using E.hdegL i (E.c y) hR v hvV
      have hgood := seqAvg_good13_ge E hiL hcb₀ hvV hM hvCF0 hcur0
      have hq_le : E.P.q ≤ E.P.q₀ ^ L.length := by
        rw [E.P.hq_eq]
        have hq₀_nn : 0 ≤ E.P.q₀ := by rw [E.P.hq₀_eq]; have := E.hδ0; positivity
        have hq₀_le1 : E.P.q₀ ≤ 1 := by
          rw [E.P.hq₀_eq]
          have hpow : (δ / 2) ^ Δ ≤ 1 :=
            pow_le_one₀ (by linarith [E.hδ0]) (by linarith [E.hδ1])
          linarith
        have hLlen : L.length ≤ Δ := by
          rw [length_toList, card_neighborFinset_eq_degree]; exact E.hΔH b₀
        exact pow_le_pow_of_le_one hq₀_nn hq₀_le1 hLlen
      have hden_pos : 0 < 1 - E.P.q / 2 := by linarith [E.P.hq_le_one]
      have hrew : ∀ s, StepP1Reach E b₀ L st s → E.factor13 s v b₀ =
          (1 / (1 - E.P.q / 2)) * (1 + (-(1 / 2 : ℝ)) *
            (if v ∈ E.candFull s b₀ then (1 : ℝ) else 0)) := by
        intro s _
        rw [E.factor13_eq]
        split_ifs <;> ring
      rw [seqAvg_eq_of_reach E hrew, seqAvg_const_mul, seqAvg_add, seqAvg_const E hM,
        seqAvg_const_mul]
      have hp : E.P.q ≤
          seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) L st :=
        hq_le.trans hgood
      have h1 : 1 + -(1 / 2 : ℝ) *
          seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) L st ≤
          1 - E.P.q / 2 := by linarith
      calc
        1 / (1 - E.P.q / 2) * (1 + -(1 / 2 : ℝ) *
            seqAvg E b₀ (fun s ↦ if v ∈ E.candFull s b₀ then (1 : ℝ) else 0) L st)
            ≤ 1 / (1 - E.P.q / 2) * (1 - E.P.q / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := one_div_mul_cancel hden_pos.ne'
    calc
      (∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b) *
          seqAvg E b₀ (fun s ↦ E.factor13 s v b₀) L st
          ≤ (∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b) * 1 :=
        mul_le_mul_of_nonneg_left hfac_le hold_nn
      _ = ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b := mul_one _
  · have hEq : ∀ st', StepP1Reach E b₀ L st st' →
        ∏ b ∈ E.B i ∩ st'.procB, E.factor13 st' v b =
        ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b := by
      intro st' hr
      have hset : E.B i ∩ st'.procB = E.B i ∩ st.procB := by
        rw [stepP1Reach_procB E hr]; ext b; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hb1, h⟩ ↦ ⟨hb1, h.resolve_left fun hEq ↦ hb₀Bi (hEq ▸ hb1)⟩,
          fun ⟨hb1, hb2⟩ ↦ ⟨hb1, Or.inr hb2⟩⟩
      rw [hset]
      refine prod_congr rfl fun b hb ↦ ?_
      rw [E.factor13_eq, E.factor13_eq, stepP1Reach_candFull_other E hM hr (mem_inter.1 hb).2]
    rw [seqAvg_eq_of_reach E hEq, seqAvg_const E hM]

private lemma phase1_complete (E : BlowUpEnv R G H Δ δ) :
    ∃ st : BlowUpState α β r, InvP1 E st ∧ st.procB = E.BAll := by
  have hstep : ∀ k : ℕ, ∀ st : BlowUpState α β r,
      InvP1 E st → #(E.BAll \ st.procB) = k →
      ∃ st' : BlowUpState α β r, InvP1 E st' ∧ st'.procB = E.BAll := by
    intro k
    induction k with
    | zero =>
      intro st hP1 h0
      have hsub : E.BAll ⊆ st.procB := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
      exact ⟨st, hP1, Subset.antisymm hP1.basic.procB_sub hsub⟩
    | succ k ih =>
      intro st hP1 hk
      obtain ⟨b₀, hb₀⟩ := card_pos.1 (by omega : 0 < #(E.BAll \ st.procB))
      set L := (H.neighborFinset b₀).toList
      have hM := invP1Mid_start E hP1 hb₀
      have hphi_avg : seqAvg E b₀ E.phi L st ≤ E.phi st := by
        rw [seqAvg_eq_of_reach E (fun s _ ↦ E.phi_eq s), E.phi_eq st, seqAvg_add, seqAvg_add]
        linarith [seqAvg_phi12_le E hP1 hb₀, seqAvg_phi13_le E hP1 hb₀, seqAvg_phi2_le E hM]
      obtain ⟨st₁, hr, hle⟩ := exists_stepP1Reach_le E hM E.phi
      have hphi₁ : E.phi st₁ ≤ 3 / 4 := hle.trans (hphi_avg.trans hP1.phi_le)
      have hP1' := invP1_of_reach E hM hr hphi₁
      have hcard' : #(E.BAll \ st₁.procB) = k := by
        rw [stepP1Reach_procB E hr, sdiff_insert, card_erase_of_mem hb₀, hk]
        omega
      exact ih st₁ hP1' hcard'
  have hinit : InvP1 E E.initState := by
    refine ⟨E.init_invBasic, E.init_invHit, by simp, ?_,
      fun _ h ↦ False.elim (notMem_empty _ (E.initState_procB ▸ h)), E.phi_init_le⟩
    intro y _
    simp [E.candFull_initState]
  exact hstep #(E.BAll \ E.initState.procB) E.initState hinit rfl

/-- Phase 1 completion theorem: there exists a state embedding exactly `N_H(BAll)` with all
buffer vertices processed, preserving all basic, hit, candidate-size, reservoir-candidate-size,
and combined-potential invariants. -/
public theorem blowUp_phase1_complete (E : BlowUpEnv R G H Δ δ) :
    ∃ st : BlowUpState α β r,
      E.InvBasic st ∧
      E.InvHit st ∧
      st.procB = E.BAll ∧
      st.emb = E.NB ∧
      (∀ y ∈ E.HMain \ st.emb,
        (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (E.n (E.c y) : ℝ) ≤
          (#(E.candFull st y) : ℝ)) ∧
      (∀ b ∈ E.BAll, E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤ (#(E.candR st b) : ℝ)) ∧
      E.phi st ≤ 3 / 4 := by
  obtain ⟨st, hP1, hproc⟩ := phase1_complete E
  refine ⟨st, hP1.basic, hP1.hit, hproc, ?_, hP1.cf_ge, ?_, hP1.phi_le⟩
  · rw [hP1.emb_eq, hproc]
    ext x; simp [E.mem_NB_iff]
  · intro b hb; exact hP1.cr_ge b (hproc ▸ hb)

end EmbedPhases

end SimpleGraph
