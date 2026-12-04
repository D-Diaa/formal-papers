module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpState

import PaperLib.Combinatorics.HypergraphRegularity.BlowUpEmbed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Lemma: Phase 2 Queue-Priority Embedding and Hall Inequalities

This module executes Phase 2 of the Komlós–Sárközy–Szemerédi Blow-Up Lemma proof starting
from the Phase 1 state produced by `blowUp_phase1_complete`:

1. **Phase 2**: embeds `HRest = HMain \ NB` one vertex at a time, giving strict priority to the
   shrinking-candidate queue `Q`. Using the combined potential `Φ ≤ 3 / 4 < 1` and `InvHit`, we
   prove `Qhist ∩ X i` stays strictly smaller than `cQ * n i`, guaranteeing every unembedded
   vertex maintains a candidate set of size at least `σ₂ * n i`.
2. **Hall inequalities (`blowUp_embed_main`)**: extracts the three bipartite expansion
   inequalities for the buffer sets `B i` (`i ∈ Large`) from `candR`, `Φ₁₂ ≤ 3 / 4`, and
   `Φ₁₃ ≤ 3 / 4`.
-/

open Finset

namespace SimpleGraph

section QueuePhase

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r Δ : ℕ} {δ : ℝ} {R : SimpleGraph (Fin r)} [DecidableRel R.Adj]
  {G : SimpleGraph α} [DecidableRel G.Adj] {H : SimpleGraph β} [DecidableRel H.Adj]

private noncomputable abbrev qfilter {γ : Type*} (p : γ → Prop) (s : Finset γ) : Finset γ :=
  @Finset.filter γ p (Classical.decPred p) s

/-! ### Section 1: Phase 2 Invariant and Queue-Overflow Prevention -/

private structure InvP2 (E : BlowUpEnv R G H Δ δ) (st : BlowUpState α β r) : Prop where
  basic : E.InvBasic st
  hit : E.InvHit st
  procB_eq : st.procB = E.BAll
  NB_sub : E.NB ⊆ st.emb
  Q_sub_rest : st.Q ⊆ E.HRest \ st.emb
  Q_sub_hist : st.Q ⊆ st.Qhist
  Qhist_sub_rest : st.Qhist ⊆ E.HRest
  Qhist_small : ∀ y ∈ st.Qhist, (#(E.cand st y) : ℝ) < E.P.σ₁ * (E.n (E.c y) : ℝ)
  nonQ_ge : ∀ y ∈ E.HRest \ st.emb, y ∉ st.Q →
    E.P.σ₁ * (E.n (E.c y) : ℝ) ≤ (#(E.cand st y) : ℝ)
  Q_bound : ∀ y ∈ st.Q,
    ∃ d₀ s₀ : ℕ, d₀ ≤ #(H.neighborFinset y ∩ st.emb) ∧
      s₀ ≤ #(st.Qhist ∩ E.X (E.c y) ∩ st.emb) ∧
      (δ - E.P.ε) ^ (#(H.neighborFinset y ∩ st.emb) - d₀) *
          (E.P.σ₁ * (E.n (E.c y) : ℝ)) -
        ((#(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ + 1 : ℕ) : ℝ) ≤
        (#(E.cand st y) : ℝ)
  cr_ge : ∀ b ∈ E.BAll, E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤ (#(E.candR st b) : ℝ)
  phi_le : E.phi st ≤ 3 / 4

private lemma qhist_lt_of_phi2 (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {i : Fin r} (hiL : i ∈ E.Large) :
    (#(st.Qhist ∩ E.X i) : ℝ) < E.P.cQ * (E.n i : ℝ) := by
  by_contra hge
  push Not at hge
  set S := st.Qhist ∩ E.X i
  have hSsub : S ⊆ E.HRest ∩ E.X i := inter_subset_inter_right hP2.Qhist_sub_rest
  have hDpos : (0 : ℝ) < ((Δ ^ 2 + 1 : ℕ) : ℝ) := by positivity
  have hk'_cond : E.k' i * (Δ ^ 2 + 1) ≤ #S + Δ ^ 2 := by
    by_cases hk0 : E.k' i = 0
    · rw [hk0, zero_mul]; exact Nat.zero_le _
    · have hk1 : 1 ≤ E.k' i := Nat.pos_of_ne_zero hk0
      have hlt : ((E.k' i - 1 : ℕ) : ℝ) <
          E.P.cQ * (E.n i : ℝ) / ((Δ ^ 2 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one, E.k'_eq]
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
          E.P.cQ * (E.n i : ℝ) / ((Δ ^ 2 + 1 : ℕ) : ℝ) by have := E.cQ_pos; positivity)
        linarith
      have hmul : ((E.k' i - 1 : ℕ) : ℝ) * ((Δ ^ 2 + 1 : ℕ) : ℝ) <
          E.P.cQ * (E.n i : ℝ) :=
        (lt_div_iff₀ hDpos).1 hlt
      have hR : ((E.k' i * (Δ ^ 2 + 1) : ℕ) : ℝ) < ((#S + Δ ^ 2 + 1 : ℕ) : ℝ) := by
        have hcast : ((E.k' i - 1 : ℕ) : ℝ) = (E.k' i : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hcast] at hmul
        push_cast at hmul ⊢
        linarith
      have hnat : E.k' i * (Δ ^ 2 + 1) < #S + Δ ^ 2 + 1 := by exact_mod_cast hR
      omega
  obtain ⟨S', hS'sub, hS'card, hS'disj⟩ :=
    blowUp_exists_disj_nbhd_subset H E.hΔH (E.k' i) S hk'_cond
  have hS'mem : S' ∈ E.SSet i :=
    E.mem_SSet_iff.2 ⟨hS'sub.trans hSsub, hS'card, hS'disj⟩
  set T := E.free st i
  have hTmem : T ∈ E.TSet i := E.free_mem_TSet hP2.basic hiL
  have hsub_hit : S' ⊆ st.hitSet i T S' := by
    intro y hyS'
    by_contra hynot
    have hyQ : y ∈ st.Qhist := (mem_inter.1 (hS'sub hyS')).1
    have hcy : E.c y = i := E.mem_X_iff.1 (mem_inter.1 (hS'sub hyS')).2
    have hsmall : (#(E.cand st y) : ℝ) < E.P.σ₁ * (E.n i : ℝ) :=
      hcy ▸ hP2.Qhist_small y hyQ
    have hnotHit := hP2.hit.not_hit i hiL T hTmem S' hS'mem y hyS' hynot
    have hdeg : #(H.neighborFinset y ∩ st.emb) ≤ Δ :=
      (card_le_card inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree]; exact E.hΔH y)
    have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) :=
      (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
        (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg)
    have hTge : (E.P.α / 3) * (E.n i : ℝ) ≤ (#T : ℝ) := E.free_card_ge hP2.basic hiL
    have hcand_eq : E.cand st y = E.candFull st y ∩ T := by rw [E.cand_eq, hcy]
    have hlow : (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n i : ℝ)) ≤ (#(E.cand st y) : ℝ) := by
      rw [hcand_eq]
      exact (mul_le_mul hpow hTge (by have := E.P.hα_pos; positivity)
        (pow_nonneg E.delta_sub_eps_pos.le _)).trans hnotHit
    have hn_pos : (0 : ℝ) < (E.n i : ℝ) := by
      rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hiL).card_pos
    have hpos_pow : (0 : ℝ) < (δ / 2) ^ Δ := by have := E.hδ0; positivity
    have hα_pos := E.P.hα_pos
    rw [E.P.hσ₁_eq] at hsmall
    have hstrict : (δ / 2) ^ Δ * (E.P.α / 4) * (E.n i : ℝ) <
        (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n i : ℝ)) := by
      have h1 : E.P.α / 4 < E.P.α / 3 := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hpos_pow
      have h3 := mul_lt_mul_of_pos_right h2 hn_pos
      linarith
    linarith
  have hhits : E.k' i ≤ st.hits i T S' := by
    calc
      E.k' i = #S' := hS'card.symm
      _ ≤ #(st.hitSet i T S') := card_le_card hsub_hit
      _ ≤ st.hits i T S' := hP2.hit.card_hitSet i hiL T hTmem S' hS'mem
  have hseen : st.seen i T S' ≤ Δ * E.k' i := by
    calc
      st.seen i T S' ≤ #(st.emb ∩ S'.biUnion (fun y ↦ H.neighborFinset y)) :=
        hP2.hit.seen_le i hiL T hTmem S' hS'mem
      _ ≤ #(S'.biUnion (fun y ↦ H.neighborFinset y)) := card_le_card inter_subset_right
      _ ≤ ∑ y ∈ S', #(H.neighborFinset y) := card_biUnion_le
      _ ≤ ∑ _y ∈ S', Δ := sum_le_sum fun y _ ↦ by
        rw [card_neighborFinset_eq_degree]; exact E.hΔH y
      _ = #S' * Δ := by rw [sum_const, smul_eq_mul]
      _ = Δ * E.k' i := by rw [hS'card, mul_comm]
  have hp2_ge1 : (1 : ℝ) ≤ 1 / E.p₂ := one_le_one_div E.p2_pos E.p2_le_one
  have hbase_ge : (2 : ℝ) ^ E.P.K₂ ≤ (1 / E.p₂) * (1 / 2 : ℝ) ^ Δ := by
    have hK2 := E.P.hε_K₂
    have hσ := E.sigma2_pos
    have hε := E.P.hε_pos
    have hrew : (1 / E.p₂) * (1 / 2 : ℝ) ^ Δ =
        E.P.σ₂ / ((2 : ℝ) ^ (Δ + 1) * E.P.ε) := by
      rw [E.p2_eq, pow_succ']
      field_simp [hσ.ne', hε.ne']
      rw [← mul_pow]
      norm_num
    rw [hrew, le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ E.P.K₂ * ((2 : ℝ) ^ (Δ + 1) * E.P.ε) =
        ((2 : ℝ) ^ (Δ + 1) * E.P.ε / E.P.σ₂ * (2 : ℝ) ^ E.P.K₂) * E.P.σ₂ := by
      field_simp [hσ.ne']
    rw [h1]
    have := mul_le_mul_of_nonneg_right hK2 hσ.le
    linarith
  have h4n_le : 4 * E.n i ≤ E.P.K₂ * E.k' i := by
    have hk'R : E.P.cQ * (E.n i : ℝ) / ((Δ ^ 2 + 1 : ℕ) : ℝ) ≤ (E.k' i : ℝ) := by
      rw [E.k'_eq]; exact Nat.le_ceil _
    have hK2b := E.P.hK₂_bound
    have h1 : (4 * (E.n i : ℝ)) * ((Δ ^ 2 + 1 : ℕ) : ℝ) ≤
        ((E.P.K₂ : ℝ) * (E.k' i : ℝ)) * ((Δ ^ 2 + 1 : ℕ) : ℝ) := by
      have hmul1 : E.P.cQ * (E.n i : ℝ) ≤ (E.k' i : ℝ) * ((Δ ^ 2 + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ hDpos).1 hk'R
      have hmul2 : (E.P.K₂ : ℝ) * (E.P.cQ * (E.n i : ℝ)) ≤
          (E.P.K₂ : ℝ) * ((E.k' i : ℝ) * ((Δ ^ 2 + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul1 (Nat.cast_nonneg _)
      have hmul3 : (4 * ((Δ ^ 2 + 1 : ℕ) : ℝ)) * (E.n i : ℝ) ≤
          (E.P.cQ * (E.P.K₂ : ℝ)) * (E.n i : ℝ) :=
        mul_le_mul_of_nonneg_right hK2b (Nat.cast_nonneg _)
      linarith
    have h2 : 4 * (E.n i : ℝ) ≤ (E.P.K₂ : ℝ) * (E.k' i : ℝ) :=
      le_of_mul_le_mul_right h1 hDpos
    exact_mod_cast h2
  have hterm_ge : (4 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i) ≤ E.term2 st i T S' := by
    rw [E.term2_eq]
    have h1 : (1 / E.p₂) ^ E.k' i ≤ (1 / E.p₂) ^ st.hits i T S' :=
      pow_le_pow_right₀ hp2_ge1 hhits
    have h2 : ((1 / 2 : ℝ) ^ Δ) ^ E.k' i ≤ (1 / 2 : ℝ) ^ st.seen i T S' := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hseen
    have h3 : ((2 : ℝ) ^ E.P.K₂) ^ E.k' i ≤
        (1 / E.p₂) ^ E.k' i * ((1 / 2 : ℝ) ^ Δ) ^ E.k' i := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase_ge _
    have h4 : (2 : ℝ) ^ (4 * E.n i) ≤ ((2 : ℝ) ^ E.P.K₂) ^ E.k' i := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) h4n_le
    have h5 : (4 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i) = (2 : ℝ) ^ (4 * E.n i) := by
      have h4eq : (4 : ℝ) ^ E.n i = (2 : ℝ) ^ (2 * E.n i) := by
        rw [pow_mul]; norm_num
      rw [h4eq, ← pow_add]
      congr 1; omega
    rw [h5]
    exact h4.trans (h3.trans (mul_le_mul h1 h2 (by positivity) (by positivity)))
  have hphi2_ge : (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) * E.term2 st i T S' ≤ E.phi2 st := by
    rw [E.phi2_eq]
    have hsum1 : E.term2 st i T S' ≤ ∑ S'' ∈ E.SSet i, E.term2 st i T S'' :=
      single_le_sum (fun S'' _ ↦ E.term2_nonneg st i T S'') hS'mem
    have hsum2 : ∑ S'' ∈ E.SSet i, E.term2 st i T S'' ≤
        ∑ T' ∈ E.TSet i, ∑ S'' ∈ E.SSet i, E.term2 st i T' S'' :=
      single_le_sum (fun T' _ ↦ sum_nonneg fun S'' _ ↦ E.term2_nonneg st i T' S'') hTmem
    have houter : (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
        ∑ T' ∈ E.TSet i, ∑ S'' ∈ E.SSet i, E.term2 st i T' S'' ≤
        ∑ j ∈ E.Large, (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n j)) *
          ∑ T' ∈ E.TSet j, ∑ S'' ∈ E.SSet j, E.term2 st j T' S'' :=
      single_le_sum
        (f := fun j ↦ (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n j)) *
          ∑ T' ∈ E.TSet j, ∑ S'' ∈ E.SSet j, E.term2 st j T' S'')
        (fun j _ ↦ mul_nonneg (by positivity)
          (sum_nonneg fun T' _ ↦ sum_nonneg fun S'' _ ↦ E.term2_nonneg st j T' S'')) hiL
    exact (mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (by positivity)).trans houter
  have hgt1 : 1 < (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
      ((4 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 E.hr
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ E.n i := by positivity
    have hpow_gt : 4 * (r : ℝ) < (2 : ℝ) ^ (2 * E.n i) :=
      lt_of_lt_of_le E.P.hN₀_pow2
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (E.n_ge_N0 hiL)))
    have hsimp : (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
        ((4 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)) =
        (2 : ℝ) ^ (2 * E.n i) / (4 * (r : ℝ)) := by
      field_simp [hr_pos.ne', h4_pos.ne']
    rw [hsimp, one_lt_div (by positivity)]
    exact hpow_gt
  have hphi2_gt1 : 1 < E.phi2 st :=
    lt_of_lt_of_le hgt1
      ((mul_le_mul_of_nonneg_left hterm_ge (by positivity)).trans hphi2_ge)
  have hphi_le := hP2.phi_le
  rw [E.phi_eq] at hphi_le
  linarith [E.phi12_nonneg st, E.phi13_nonneg st]

private lemma cand_ge_sigma2 (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {y : β} (hy : y ∈ E.HRest \ st.emb) :
    E.P.σ₂ * (E.n (E.c y) : ℝ) ≤ (#(E.cand st y) : ℝ) := by
  by_cases hyQ : y ∈ st.Q
  · rcases hP2.Q_bound y hyQ with ⟨d₀, s₀, hd₀, hs₀, hbd⟩
    have hyL : E.c y ∈ E.Large :=
      E.c_mem_Large_of_mem_H_main (E.H_rest_sub_H_main (mem_sdiff.1 hy).1)
    have hd_le : #(H.neighborFinset y ∩ st.emb) - d₀ ≤ Δ :=
      (Nat.sub_le _ _).trans ((card_le_card inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree]; exact E.hΔH y))
    have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ (#(H.neighborFinset y ∩ st.emb) - d₀) :=
      (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
        (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hd_le)
    have hq_lt := qhist_lt_of_phi2 E hP2 hyL
    have hs_le : ((#(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ : ℕ) : ℝ) ≤
        (#(st.Qhist ∩ E.X (E.c y)) : ℝ) := by
      have hnat : #(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ ≤ #(st.Qhist ∩ E.X (E.c y)) :=
        (Nat.sub_le _ _).trans (card_le_card inter_subset_left)
      exact_mod_cast hnat
    have h1_le : (1 : ℝ) ≤ E.P.cQ * (E.n (E.c y) : ℝ) := by
      have hn : (E.P.N₀ : ℝ) ≤ (E.n (E.c y) : ℝ) := by exact_mod_cast E.n_ge_N0 hyL
      have h2 := E.P.hN₀_cQ
      have hcQ := E.cQ_pos
      nlinarith
    have hmul : (δ / 2) ^ Δ * (E.P.σ₁ * (E.n (E.c y) : ℝ)) ≤
        (δ - E.P.ε) ^ (#(H.neighborFinset y ∩ st.emb) - d₀) *
          (E.P.σ₁ * (E.n (E.c y) : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (by have := E.sigma1_pos; positivity)
    have hcast : ((#(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ + 1 : ℕ) : ℝ) =
        ((#(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ : ℕ) : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hbd
    have hσ2 : E.P.σ₂ = 2 * E.P.cQ := by rw [E.P.hσ₂_eq, E.P.hcQ_eq]; ring
    have h4cQ : (δ / 2) ^ Δ * E.P.σ₁ = 4 * E.P.cQ := by rw [E.P.hcQ_eq]; ring
    have hmul' : 4 * E.P.cQ * (E.n (E.c y) : ℝ) ≤
        (δ - E.P.ε) ^ (#(H.neighborFinset y ∩ st.emb) - d₀) *
          (E.P.σ₁ * (E.n (E.c y) : ℝ)) := by
      have : (δ / 2) ^ Δ * (E.P.σ₁ * (E.n (E.c y) : ℝ)) =
          4 * E.P.cQ * (E.n (E.c y) : ℝ) := by
        rw [← mul_assoc, h4cQ]
      linarith
    rw [hσ2]
    linarith
  · have h1 := hP2.nonQ_ge y hy hyQ
    have h2 : E.P.σ₂ * (E.n (E.c y) : ℝ) ≤ E.P.σ₁ * (E.n (E.c y) : ℝ) :=
      mul_le_mul_of_nonneg_right E.sigma2_le_sigma1 (Nat.cast_nonneg _)
    exact h2.trans h1

/-! ### Section 2: Phase 2 One-Step Transition and Completion -/

private noncomputable def availP2 (E : BlowUpEnv R G H Δ δ) (st : BlowUpState α β r)
    (x : β) : Finset α :=
  E.cand st x \
    ((if x ∈ E.Touch (E.c x) then E.V (E.c x) \ E.U (E.c x) else ∅) ∪
     (H.neighborFinset x ∩ (E.HRest \ insert x st.emb)).biUnion
       (fun y ↦ E.badSet (E.c x) (E.cand st y)))

private lemma availP2_card_ge (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {x : β} (hx : x ∈ E.HRest \ st.emb) :
    (E.P.σ₂ / 2) * (E.n (E.c x) : ℝ) ≤ (#(availP2 E st x) : ℝ) := by
  have hxL : E.c x ∈ E.Large :=
    E.c_mem_Large_of_mem_H_main (E.H_rest_sub_H_main (mem_sdiff.1 hx).1)
  have hcx := cand_ge_sigma2 E hP2 hx
  set remY := H.neighborFinset x ∩ (E.HRest \ insert x st.emb)
  have hsub : E.cand st x \ availP2 E st x ⊆
      (E.V (E.c x) \ E.U (E.c x)) ∪ remY.biUnion (fun y ↦ E.badSet (E.c x) (E.cand st y)) := by
    intro a ha
    rcases mem_sdiff.1 ha with ⟨haC, hanotA⟩
    have haExcl : a ∈ (if x ∈ E.Touch (E.c x) then E.V (E.c x) \ E.U (E.c x) else ∅) ∪
        remY.biUnion (fun y ↦ E.badSet (E.c x) (E.cand st y)) := by
      by_contra hno; exact hanotA (mem_sdiff.2 ⟨haC, hno⟩)
    rcases mem_union.1 haExcl with h1 | h2
    · split_ifs at h1
      · exact mem_union_left _ h1
      · exact False.elim (notMem_empty _ h1)
    · exact mem_union_right _ h2
  have hbadY : ∑ y ∈ remY, (#(E.badSet (E.c x) (E.cand st y)) : ℝ) ≤
      (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by
    have hterm : ∀ y ∈ remY,
        (#(E.badSet (E.c x) (E.cand st y)) : ℝ) ≤ (E.n (E.c x) : ℝ) * E.P.ε := by
      intro y hy
      rcases mem_inter.1 hy with ⟨hxy, hyRnot⟩
      rcases mem_sdiff.1 hyRnot with ⟨hyR, hynotIns⟩
      have hynot : y ∉ st.emb := fun h ↦ hynotIns (mem_insert_of_mem h)
      have hyL : E.c y ∈ E.Large := E.c_mem_Large_of_mem_H_main (E.H_rest_sub_H_main hyR)
      have hcy := cand_ge_sigma2 E hP2 (mem_sdiff.2 ⟨hyR, hynot⟩)
      have hge : (E.n (E.c y) : ℝ) * E.P.ε ≤ (#(E.cand st y) : ℝ) := by
        have := E.eps_le_sigma2
        nlinarith [Nat.cast_nonneg (α := ℝ) (E.n (E.c y))]
      exact (E.card_badSet_lt hxL hyL (E.c.map_rel ((mem_neighborFinset H x y).1 hxy))
        (E.cand_sub_V st y) hge).le
    have hcard_rem : (#remY : ℝ) ≤ (Δ : ℝ) := by
      have hnat : #remY ≤ Δ := (card_le_card inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree]; exact E.hΔH x)
      exact_mod_cast hnat
    calc
      ∑ y ∈ remY, (#(E.badSet (E.c x) (E.cand st y)) : ℝ)
          ≤ ∑ _y ∈ remY, (E.n (E.c x) : ℝ) * E.P.ε := sum_le_sum hterm
      _ = (#remY : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * ((E.n (E.c x) : ℝ) * E.P.ε) :=
        mul_le_mul_of_nonneg_right hcard_rem (by have := E.P.hε_pos; positivity)
  have hsd_card : (#(E.cand st x \ availP2 E st x) : ℝ) ≤
      (#(E.V (E.c x) \ E.U (E.c x)) : ℝ) +
      ∑ y ∈ remY, (#(E.badSet (E.c x) (E.cand st y)) : ℝ) := by
    have hnat : #(E.cand st x \ availP2 E st x) ≤
        #(E.V (E.c x) \ E.U (E.c x)) + ∑ y ∈ remY, #(E.badSet (E.c x) (E.cand st y)) := by
      have h0 := card_le_card hsub
      have h1 := card_union_le (E.V (E.c x) \ E.U (E.c x))
        (remY.biUnion (fun y ↦ E.badSet (E.c x) (E.cand st y)))
      have h2 : #(remY.biUnion (fun y ↦ E.badSet (E.c x) (E.cand st y))) ≤
          ∑ y ∈ remY, #(E.badSet (E.c x) (E.cand st y)) := card_biUnion_le
      omega
    exact_mod_cast hnat
  have hsum_eq : (#(availP2 E st x) : ℝ) + (#(E.cand st x \ availP2 E st x) : ℝ) =
      (#(E.cand st x) : ℝ) := by
    have hnat : #(availP2 E st x) + #(E.cand st x \ availP2 E st x) = #(E.cand st x) := by
      rw [add_comm]; exact card_sdiff_add_card_eq_card sdiff_subset
    exact_mod_cast hnat
  have hU := E.card_sdiff_U_le (E.c x)
  have hbp2 := mul_le_mul_of_nonneg_right E.P.hε_bad_p2 (Nat.cast_nonneg (α := ℝ) (E.n (E.c x)))
  linarith

private lemma availP2_nonempty (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {x : β} (hx : x ∈ E.HRest \ st.emb) :
    (availP2 E st x).Nonempty := by
  have hxL : E.c x ∈ E.Large :=
    E.c_mem_Large_of_mem_H_main (E.H_rest_sub_H_main (mem_sdiff.1 hx).1)
  have hpos : (0 : ℝ) < (#(availP2 E st x) : ℝ) := by
    have hcard := availP2_card_ge E hP2 hx
    have hn_pos : (0 : ℝ) < (E.n (E.c x) : ℝ) := by
      rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hxL).card_pos
    have hσ2 := E.sigma2_pos
    have h1 : 0 < (E.P.σ₂ / 2) * (E.n (E.c x) : ℝ) := by positivity
    linarith
  exact card_pos.1 (Nat.cast_pos.1 hpos)

private noncomputable def stepP2 (E : BlowUpEnv R G H Δ δ) (st : BlowUpState α β r)
    (x : β) (w : α) : BlowUpState α β r :=
  let st0 := E.stepCore st x w
  let newQ := qfilter (fun y ↦ (#(E.cand st0 y) : ℝ) < E.P.σ₁ * (E.n (E.c y) : ℝ))
    (E.HRest \ st0.emb)
  { st0 with
    Q := st0.Q.erase x ∪ newQ
    Qhist := st0.Qhist ∪ newQ }

private lemma stepP2_phi_eq (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {x : β} (hx : x ∈ E.HRest \ st.emb) (w : α) :
    E.phi (stepP2 E st x w) = E.phi12 st + E.phi13 st + E.phi2 (E.stepCore st x w) := by
  have hxnot : x ∉ st.emb := (mem_sdiff.1 hx).2
  have hxnotNB : x ∉ E.NB := (E.mem_H_rest_iff.1 (mem_sdiff.1 hx).1).2
  have hcf_B : ∀ b ∈ E.BAll, E.candFull (E.stepCore st x w) b = E.candFull st b := by
    intro b hbB
    have hnadj : ¬ H.Adj x b := fun hadj ↦ hxnotNB (E.mem_NB_iff.2 ⟨b, hbB, hadj.symm⟩)
    exact E.candFull_stepCore_not_adj hxnot hnadj
  have h12 : E.phi12 (E.stepCore st x w) = E.phi12 st := by
    rw [E.phi12_eq, E.phi12_eq]
    refine sum_congr rfl fun i hiL ↦ ?_
    congr 1
    refine sum_congr rfl fun T _ ↦ ?_
    rw [E.stepCore_procB]
    refine prod_congr rfl fun b hb ↦ ?_
    have hbB : b ∈ E.BAll := hP2.basic.procB_sub (mem_inter.1 hb).2
    rw [E.factor12_eq, E.factor12_eq, hcf_B b hbB]
  have h13 : E.phi13 (E.stepCore st x w) = E.phi13 st := by
    rw [E.phi13_eq, E.phi13_eq]
    refine sum_congr rfl fun i hiL ↦ ?_
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    rw [E.stepCore_procB]
    refine prod_congr rfl fun b hb ↦ ?_
    have hbB : b ∈ E.BAll := hP2.basic.procB_sub (mem_inter.1 hb).2
    rw [E.factor13_eq, E.factor13_eq, hcf_B b hbB]
  dsimp [stepP2]
  rw [E.phi_with_Q, E.phi_eq, h12, h13]

private lemma stepP2_invP2 (E : BlowUpEnv R G H Δ δ) {st : BlowUpState α β r}
    (hP2 : InvP2 E st) {x : β} (hx : x ∈ E.HRest \ st.emb)
    (hprio : st.Q.Nonempty → x ∈ st.Q) {w : α} (hw : w ∈ availP2 E st x)
    (hphi : E.phi (stepP2 E st x w) ≤ 3 / 4) :
    InvP2 E (stepP2 E st x w) := by
  have hxR : x ∈ E.HRest := (mem_sdiff.1 hx).1
  have hxM : x ∈ E.HMain := E.H_rest_sub_H_main hxR
  have hxnot : x ∉ st.emb := (mem_sdiff.1 hx).2
  have hxnotNB : x ∉ E.NB := (E.mem_H_rest_iff.1 hxR).2
  have hwCand : w ∈ E.cand st x := (mem_sdiff.1 hw).1
  have hwNotExcl := (mem_sdiff.1 hw).2
  have hwV : w ∈ E.V (E.c x) := E.cand_sub_V st x hwCand
  have hwU : x ∈ E.Touch (E.c x) → w ∈ E.U (E.c x) := by
    intro hxT
    by_contra hnotU
    exact hwNotExcl (mem_union_left _ (by
      rw [ite_eq_left hxT]; exact mem_sdiff.2 ⟨hwV, hnotU⟩))
  set st0 := E.stepCore st x w
  set newQ := qfilter (fun y ↦ (#(E.cand st0 y) : ℝ) < E.P.σ₁ * (E.n (E.c y) : ℝ))
    (E.HRest \ st0.emb)
  have hst0_basic : E.InvBasic st0 := E.stepCore_invBasic hP2.basic hxM hxnot hwCand hwU
  have hst0_hit : E.InvHit st0 := E.stepCore_invHit hP2.hit hxnot
  have hnewQ_sub : newQ ⊆ E.HRest \ st0.emb := filter_subset _ _
  have hbasic' : E.InvBasic (stepP2 E st x w) :=
    ⟨hst0_basic.emb_sub, hst0_basic.procB_sub, hst0_basic.mem_V, hst0_basic.inj,
      hst0_basic.adj, hst0_basic.touch⟩
  have hhit' : E.InvHit (stepP2 E st x w) :=
    ⟨fun i hi T hT S hS y hy hnot ↦ by
      dsimp only [stepP2]
      rw [E.candFull_with_Q]
      exact hst0_hit.not_hit i hi T hT S hS y hy hnot,
      hst0_hit.card_hitSet, hst0_hit.seen_le⟩
  refine ⟨hbasic', hhit', by simpa [stepP2] using hP2.procB_eq,
    by simp only [stepP2, E.stepCore_emb]; exact hP2.NB_sub.trans (subset_insert x st.emb),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hphi⟩
  · intro y hy
    rcases mem_union.1 hy with hy1 | hy2
    · rcases mem_erase.1 hy1 with ⟨hyne, hyQ⟩
      rw [E.stepCore_Q] at hyQ
      have hyR0 := hP2.Q_sub_rest hyQ
      refine mem_sdiff.2 ⟨(mem_sdiff.1 hyR0).1, ?_⟩
      simp only [stepP2, E.stepCore_emb, mem_insert, not_or]
      exact ⟨hyne, (mem_sdiff.1 hyR0).2⟩
    · exact hnewQ_sub hy2
  · intro y hy
    rcases mem_union.1 hy with hy1 | hy2
    · change y ∈ st0.Qhist ∪ newQ
      rw [E.stepCore_Q] at hy1
      rw [E.stepCore_Qhist]
      exact mem_union_left _ (hP2.Q_sub_hist (erase_subset _ _ hy1))
    · exact mem_union_right _ hy2
  · intro y hy
    rcases mem_union.1 hy with hy1 | hy2
    · rw [E.stepCore_Qhist] at hy1
      exact hP2.Qhist_sub_rest hy1
    · exact (mem_sdiff.1 (hnewQ_sub hy2)).1
  · intro y hy
    change (#(E.cand
      { st0 with Q := st0.Q.erase x ∪ newQ, Qhist := st0.Qhist ∪ newQ } y) : ℝ) < _
    rw [E.cand_with_Q]
    rcases mem_union.1 hy with hy1 | hy2
    · rw [E.stepCore_Qhist] at hy1
      have hsubC : E.cand st0 y ⊆ E.cand st y := E.cand_stepCore_sub hxnot
      have hle : (#(E.cand st0 y) : ℝ) ≤ (#(E.cand st y) : ℝ) := by
        exact_mod_cast card_le_card hsubC
      exact lt_of_le_of_lt hle (hP2.Qhist_small y hy1)
    · exact (mem_filter.1 hy2).2
  · intro y hy hynotQ
    change E.P.σ₁ * (E.n (E.c y) : ℝ) ≤
      (#(E.cand { st0 with Q := st0.Q.erase x ∪ newQ, Qhist := st0.Qhist ∪ newQ } y) : ℝ)
    rw [E.cand_with_Q]
    by_contra hlt
    push Not at hlt
    exact hynotQ (mem_union_right _ (mem_filter.2 ⟨hy, hlt⟩))
  · intro y hy
    change ∃ d₀ s₀ : ℕ, d₀ ≤ #(H.neighborFinset y ∩ st0.emb) ∧
      s₀ ≤ #((st0.Qhist ∪ newQ) ∩ E.X (E.c y) ∩ st0.emb) ∧
      (δ - E.P.ε) ^ (#(H.neighborFinset y ∩ st0.emb) - d₀) *
          (E.P.σ₁ * (E.n (E.c y) : ℝ)) -
        ((#((st0.Qhist ∪ newQ) ∩ E.X (E.c y) ∩ st0.emb) - s₀ + 1 : ℕ) : ℝ) ≤
        (#(E.cand { st0 with Q := st0.Q.erase x ∪ newQ, Qhist := st0.Qhist ∪ newQ } y) : ℝ)
    simp_rw [E.cand_with_Q]
    have hqhist_emb : (st0.Qhist ∪ newQ) ∩ E.X (E.c y) ∩ st0.emb =
        st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb := by
      ext u
      simp only [st0, E.stepCore_Qhist, E.stepCore_emb, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨huQ | huN, huX⟩, huE⟩
        · exact ⟨⟨huQ, huX⟩, huE⟩
        · have huE0 : u ∈ st0.emb := by rw [E.stepCore_emb]; exact huE
          exact False.elim ((mem_sdiff.1 (hnewQ_sub huN)).2 huE0)
      · rintro ⟨⟨huQ, huX⟩, huE⟩
        exact ⟨⟨Or.inl huQ, huX⟩, huE⟩
    rw [hqhist_emb]
    have hyRestEmb : y ∈ E.HRest \ st0.emb := by
      rcases mem_union.1 hy with hy1 | hy2
      · rcases mem_erase.1 hy1 with ⟨hyne, hyQ⟩
        rw [E.stepCore_Q] at hyQ
        have hy0 := hP2.Q_sub_rest hyQ
        refine mem_sdiff.2 ⟨(mem_sdiff.1 hy0).1, ?_⟩
        rw [E.stepCore_emb, mem_insert, not_or]
        exact ⟨hyne, (mem_sdiff.1 hy0).2⟩
      · exact hnewQ_sub hy2
    rcases mem_sdiff.1 hyRestEmb with ⟨hyR, hynotIns⟩
    rw [E.stepCore_emb] at hynotIns
    have hynot : y ∉ st.emb := fun h ↦ hynotIns (mem_insert_of_mem h)
    have hnb_adj : H.Adj x y →
        #(H.neighborFinset y ∩ st0.emb) = #(H.neighborFinset y ∩ st.emb) + 1 := by
      intro hadj
      have hEq : H.neighborFinset y ∩ insert x st.emb =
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
      rw [E.stepCore_emb, hEq, card_insert_of_notMem hxnotNb]
    have hnb_not_adj : ¬ H.Adj x y →
        #(H.neighborFinset y ∩ st0.emb) = #(H.neighborFinset y ∩ st.emb) := by
      intro hnadj
      have hEq : H.neighborFinset y ∩ insert x st.emb = H.neighborFinset y ∩ st.emb := by
        ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hu⟩
          · exact absurd huy.symm hnadj
          · exact ⟨huy, hu⟩
        · rintro ⟨huy, hu⟩; exact ⟨huy, Or.inr hu⟩
      rw [E.stepCore_emb, hEq]
    have hgood_adj : H.Adj x y →
        (δ - E.P.ε) * (#(E.cand st y) : ℝ) ≤ (#(E.cand st0 y) : ℝ) := by
      intro hadj
      have hwnotBad : w ∉ E.badSet (E.c x) (E.cand st y) := fun hbad ↦
        hwNotExcl (mem_union_right _ (mem_biUnion.2 ⟨y,
          mem_inter.2 ⟨(mem_neighborFinset H x y).2 hadj,
            mem_sdiff.2 ⟨hyR, hynotIns⟩⟩, hbad⟩))
      rw [E.cand_stepCore_adj hxnot hadj]
      exact E.not_mem_badSet_ge hwV hwnotBad
    have herase_ge : ¬ H.Adj x y → E.c x = E.c y →
        (#(E.cand st y) : ℝ) - 1 ≤ (#(E.cand st0 y) : ℝ) := by
      intro hnadj hceq
      rw [E.cand_stepCore_not_adj_eq hxnot hnadj hceq]
      have hnat : #(E.cand st y) ≤ #((E.cand st y).erase w) + 1 := by
        by_cases hmem : w ∈ E.cand st y
        · rw [card_erase_add_one hmem]
        · rw [erase_eq_of_notMem hmem]; omega
      have hR : (#(E.cand st y) : ℝ) ≤ (#((E.cand st y).erase w) : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    by_cases hyOld : y ∈ st.Q
    · rcases hP2.Q_bound y hyOld with ⟨d₀, s₀, hd₀, hs₀, hbd⟩
      have hxQ : x ∈ st.Q := hprio ⟨y, hyOld⟩
      have hxQhist : x ∈ st.Qhist := hP2.Q_sub_hist hxQ
      by_cases hadj : H.Adj x y
      · have hcne : E.c x ≠ E.c y := R.ne_of_adj (E.c.map_rel hadj)
        have hs_eq : st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb =
            st.Qhist ∩ E.X (E.c y) ∩ st.emb := by
          ext u; simp only [mem_inter, mem_insert, E.mem_X_iff]
          constructor
          · rintro ⟨⟨huQ, hcu⟩, rfl | huE⟩
            · exact absurd hcu hcne
            · exact ⟨⟨huQ, hcu⟩, huE⟩
          · rintro ⟨⟨huQ, hcu⟩, huE⟩; exact ⟨⟨huQ, hcu⟩, Or.inr huE⟩
        refine ⟨d₀, s₀, hd₀.trans (by rw [hnb_adj hadj]; omega),
          by rw [hs_eq]; exact hs₀, ?_⟩
        rw [hnb_adj hadj, hs_eq]
        have hsub_eq : #(H.neighborFinset y ∩ st.emb) + 1 - d₀ =
            (#(H.neighborFinset y ∩ st.emb) - d₀) + 1 := by omega
        rw [hsub_eq]
        exact (blowUp_decay_sub_step E.delta_sub_eps_pos.le E.delta_sub_eps_le_one).1
          hbd (hgood_adj hadj)
      · by_cases hceq : E.c x = E.c y
        · have hs_eq : st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb =
              insert x (st.Qhist ∩ E.X (E.c y) ∩ st.emb) := by
            ext u; simp only [mem_inter, mem_insert, E.mem_X_iff]
            constructor
            · rintro ⟨⟨huQ, hcu⟩, rfl | huE⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨huQ, hcu⟩, huE⟩
            · rintro (rfl | ⟨⟨huQ, hcu⟩, huE⟩)
              · exact ⟨⟨hxQhist, hceq⟩, Or.inl rfl⟩
              · exact ⟨⟨huQ, hcu⟩, Or.inr huE⟩
          have hxnotS : x ∉ st.Qhist ∩ E.X (E.c y) ∩ st.emb :=
            fun h ↦ hxnot (mem_inter.1 h).2
          have hs_card : #(st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb) =
              #(st.Qhist ∩ E.X (E.c y) ∩ st.emb) + 1 := by
            rw [hs_eq, card_insert_of_notMem hxnotS]
          refine ⟨d₀, s₀, by rw [hnb_not_adj hadj]; exact hd₀,
            hs₀.trans (by rw [hs_card]; omega), ?_⟩
          rw [hnb_not_adj hadj, hs_card]
          have hsub_eq : #(st.Qhist ∩ E.X (E.c y) ∩ st.emb) + 1 - s₀ + 1 =
              (#(st.Qhist ∩ E.X (E.c y) ∩ st.emb) - s₀ + 1) + 1 := by omega
          rw [hsub_eq]
          exact (blowUp_decay_sub_step E.delta_sub_eps_pos.le E.delta_sub_eps_le_one).2
            hbd (herase_ge hadj hceq)
        · have hs_eq : st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb =
              st.Qhist ∩ E.X (E.c y) ∩ st.emb := by
            ext u; simp only [mem_inter, mem_insert, E.mem_X_iff]
            constructor
            · rintro ⟨⟨huQ, hcu⟩, rfl | huE⟩
              · exact absurd hcu hceq
              · exact ⟨⟨huQ, hcu⟩, huE⟩
            · rintro ⟨⟨huQ, hcu⟩, huE⟩; exact ⟨⟨huQ, hcu⟩, Or.inr huE⟩
          refine ⟨d₀, s₀, by rw [hnb_not_adj hadj]; exact hd₀,
            by rw [hs_eq]; exact hs₀, ?_⟩
          rw [hnb_not_adj hadj, hs_eq, E.cand_stepCore_not_adj_ne hxnot hadj hceq]
          exact hbd
    · have hyNew : y ∈ newQ := by
        rcases mem_union.1 hy with hy1 | hy2
        · rw [E.stepCore_Q] at hy1
          exact False.elim (hyOld (erase_subset _ _ hy1))
        · exact hy2
      have hprev : E.P.σ₁ * (E.n (E.c y) : ℝ) ≤ (#(E.cand st y) : ℝ) :=
        hP2.nonQ_ge y (mem_sdiff.2 ⟨hyR, hynot⟩) hyOld
      by_cases hadj : H.Adj x y
      · refine ⟨#(H.neighborFinset y ∩ st.emb),
          #(st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb),
          by rw [hnb_adj hadj]; omega, le_rfl, ?_⟩
        rw [hnb_adj hadj, Nat.add_sub_cancel_left, Nat.sub_self, zero_add, Nat.cast_one, pow_one]
        have h1 : (δ - E.P.ε) * (E.P.σ₁ * (E.n (E.c y) : ℝ)) ≤
            (δ - E.P.ε) * (#(E.cand st y) : ℝ) :=
          mul_le_mul_of_nonneg_left hprev E.delta_sub_eps_pos.le
        linarith [hgood_adj hadj]
      · by_cases hceq : E.c x = E.c y
        · refine ⟨#(H.neighborFinset y ∩ st0.emb),
            #(st.Qhist ∩ E.X (E.c y) ∩ insert x st.emb),
            le_rfl, le_rfl, ?_⟩
          rw [Nat.sub_self, Nat.sub_self, zero_add, Nat.cast_one, pow_zero, one_mul]
          linarith [herase_ge hadj hceq]
        · exfalso
          have hlt := (mem_filter.1 hyNew).2
          rw [E.cand_stepCore_not_adj_ne hxnot hadj hceq] at hlt
          linarith
  · intro b hbB
    change E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤
      (#(E.candR { st0 with Q := st0.Q.erase x ∪ newQ, Qhist := st0.Qhist ∪ newQ } b) : ℝ)
    rw [E.candR_with_Q]
    have hnadj : ¬ H.Adj x b := fun hadj ↦ hxnotNB (E.mem_NB_iff.2 ⟨b, hbB, hadj.symm⟩)
    rw [E.candR_stepCore_not_adj hxnot hnadj]
    exact hP2.cr_ge b hbB

private lemma phase2_start (E : BlowUpEnv R G H Δ δ) :
    ∃ st : BlowUpState α β r, InvP2 E st := by
  obtain ⟨st₁, hB, hH, hproc, hemb, hcf, hcr, hphi⟩ := blowUp_phase1_complete E
  set st₂ : BlowUpState α β r := { st₁ with Q := ∅, Qhist := ∅ }
  refine ⟨st₂, ⟨hB.emb_sub, hB.procB_sub, hB.mem_V, hB.inj, hB.adj, hB.touch⟩,
    ⟨fun i hi T hT S hS y hy hnot ↦ by
      simpa [st₂, E.candFull_with_Q] using hH.not_hit i hi T hT S hS y hy hnot,
      hH.card_hitSet, hH.seen_le⟩, hproc, by rw [hemb],
    empty_subset _, empty_subset _, empty_subset _,
    fun _ h ↦ False.elim (notMem_empty _ h), ?_,
    fun _ h ↦ False.elim (notMem_empty _ h),
    fun b hb ↦ by simpa [st₂, E.candR_with_Q] using hcr b hb,
    by simpa [st₂] using hphi⟩
  intro y hy _
  have hyR : y ∈ E.HRest := (mem_sdiff.1 hy).1
  have hyM : y ∈ E.HMain := E.H_rest_sub_H_main hyR
  have hyL : E.c y ∈ E.Large := E.c_mem_Large_of_mem_H_main hyM
  have hyMnot : y ∈ E.HMain \ st₁.emb := mem_sdiff.2 ⟨hyM, (mem_sdiff.1 hy).2⟩
  have hdeg : #(H.neighborFinset y ∩ st₁.emb) ≤ Δ :=
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree]; exact E.hΔH y)
  have hpow : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st₁.emb) :=
    (pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ).trans
      (pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg)
  have hcf_ge : (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) ≤ (#(E.candFull st₁ y) : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (hcf y hyMnot)
  have hsub_sd : E.candFull st₁ y \ E.cand st₁ y ⊆
      E.Res (E.c y) ∪ E.used st₁ (E.c y) := by
    intro a ha
    rcases mem_sdiff.1 ha with ⟨haCF, hanotC⟩
    have haV : a ∈ E.V (E.c y) := E.candFull_sub_V st₁ y haCF
    by_cases haR : a ∈ E.Res (E.c y)
    · exact mem_union_left _ haR
    · refine mem_union_right _ ?_
      by_contra haU
      exact hanotC (E.cand_eq st₁ y ▸
        mem_inter.2 ⟨haCF, E.mem_free_iff.2 ⟨haV, haR, haU⟩⟩)
  have hused_le : (#(E.used st₁ (E.c y)) : ℝ) ≤
      4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * E.P.α * (E.n (E.c y) : ℝ) := by
    have h1 : E.used st₁ (E.c y) ⊆ (st₁.emb ∩ E.X (E.c y)).image st₁.φ := by
      intro a ha
      rcases E.mem_used_iff.1 ha with ⟨u, hu, hcu, rfl⟩
      exact mem_image.2 ⟨u, mem_inter.2 ⟨hu, E.mem_X_iff.2 hcu⟩, rfl⟩
    have hnat : #(E.used st₁ (E.c y)) ≤ #(E.NB ∩ E.X (E.c y)) := by
      rw [← hemb]; exact (card_le_card h1).trans card_image_le
    exact (by exact_mod_cast hnat : (#(E.used st₁ (E.c y)) : ℝ) ≤
      (#(E.NB ∩ E.X (E.c y)) : ℝ)).trans (E.card_NB_inter_X_le (E.c y))
  have hRes_le := E.k_le_half_alpha_n hyL
  have hsd_le : (#(E.candFull st₁ y \ E.cand st₁ y) : ℝ) ≤
      (#(E.Res (E.c y)) : ℝ) + (#(E.used st₁ (E.c y)) : ℝ) := by
    exact_mod_cast (card_le_card hsub_sd).trans (card_union_le _ _)
  have hsplit : (#(E.cand st₁ y) : ℝ) + (#(E.candFull st₁ y \ E.cand st₁ y) : ℝ) =
      (#(E.candFull st₁ y) : ℝ) := by
    have hnat : #(E.cand st₁ y) + #(E.candFull st₁ y \ E.cand st₁ y) =
        #(E.candFull st₁ y) := by
      rw [add_comm]; exact card_sdiff_add_card_eq_card (E.cand_sub_candFull st₁ y)
    exact_mod_cast hnat
  have hload := mul_le_mul_of_nonneg_right E.P.hα_load (Nat.cast_nonneg (α := ℝ) (E.n (E.c y)))
  have hσ1_le : E.P.σ₁ * (E.n (E.c y) : ℝ) ≤
      (3 / 4 : ℝ) * (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) := by
    rw [E.P.hσ₁_eq]
    have hα := E.P.hα_le_half
    have hnn : (0 : ℝ) ≤ (δ / 2) ^ Δ * (E.n (E.c y) : ℝ) := by have := E.hδ0; positivity
    nlinarith
  have hcand_eq : E.cand st₂ y = E.cand st₁ y := E.cand_with_Q st₁ ∅ ∅ y
  rw [hcand_eq]
  linarith

private lemma phase2_complete (E : BlowUpEnv R G H Δ δ) :
    ∃ st : BlowUpState α β r, InvP2 E st ∧ st.emb = E.HMain := by
  have hstep : ∀ k : ℕ, ∀ st : BlowUpState α β r,
      InvP2 E st → #(E.HRest \ st.emb) = k →
      ∃ st' : BlowUpState α β r, InvP2 E st' ∧ st'.emb = E.HMain := by
    intro k
    induction k with
    | zero =>
      intro st hP2 h0
      have hsub : E.HRest ⊆ st.emb := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
      have hmain : E.HMain ⊆ st.emb := by
        intro u hu
        by_cases huNB : u ∈ E.NB
        · exact hP2.NB_sub huNB
        · exact hsub (E.mem_H_rest_iff.2 ⟨hu, huNB⟩)
      exact ⟨st, hP2, Subset.antisymm hP2.basic.emb_sub hmain⟩
    | succ k ih =>
      intro st hP2 hk
      have hneR : (E.HRest \ st.emb).Nonempty := card_pos.1 (by omega)
      have hexX : ∃ x ∈ E.HRest \ st.emb, st.Q.Nonempty → x ∈ st.Q := by
        by_cases hQ : st.Q.Nonempty
        · obtain ⟨x, hxQ⟩ := hQ
          exact ⟨x, hP2.Q_sub_rest hxQ, fun _ ↦ hxQ⟩
        · obtain ⟨x, hxR⟩ := hneR
          exact ⟨x, hxR, fun h ↦ absurd h hQ⟩
      obtain ⟨x, hx, hprio⟩ := hexX
      have hxL : E.c x ∈ E.Large :=
        E.c_mem_Large_of_mem_H_main (E.H_rest_sub_H_main (mem_sdiff.1 hx).1)
      have hAsub : availP2 E st x ⊆ E.V (E.c x) := sdiff_subset.trans (E.cand_sub_V st x)
      have hAcard := availP2_card_ge E hP2 hx
      have hAne := availP2_nonempty E hP2 hx
      have hApos : (0 : ℝ) < (#(availP2 E st x) : ℝ) := Nat.cast_pos.2 hAne.card_pos
      obtain ⟨w, hw, hmin⟩ := exists_min_image (availP2 E st x)
        (fun w ↦ E.phi (stepP2 E st x w)) hAne
      have hphi_avg : (1 / (#(availP2 E st x) : ℝ)) *
          ∑ w' ∈ availP2 E st x, E.phi (stepP2 E st x w') ≤ E.phi st := by
        have hrew : ∀ w' ∈ availP2 E st x,
            E.phi (stepP2 E st x w') =
              (E.phi12 st + E.phi13 st) + E.phi2 (E.stepCore st x w') :=
          fun w' _ ↦ stepP2_phi_eq E hP2 hx w'
        rw [sum_congr rfl hrew, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
        have hconst : (1 / (#(availP2 E st x) : ℝ)) *
            ((#(availP2 E st x) : ℝ) * (E.phi12 st + E.phi13 st)) = E.phi12 st + E.phi13 st := by
          field_simp [hApos.ne']
        rw [hconst, E.phi_eq]
        linarith [E.avg_phi2_stepCore_le (st := st) hxL hAsub hAcard]
      have hphi_le_avg : E.phi (stepP2 E st x w) ≤
          (1 / (#(availP2 E st x) : ℝ)) *
            ∑ w' ∈ availP2 E st x, E.phi (stepP2 E st x w') := by
        have hsum : (#(availP2 E st x) : ℝ) * E.phi (stepP2 E st x w) ≤
            ∑ w' ∈ availP2 E st x, E.phi (stepP2 E st x w') := by
          calc
            (#(availP2 E st x) : ℝ) * E.phi (stepP2 E st x w)
                = ∑ _w' ∈ availP2 E st x, E.phi (stepP2 E st x w) := by
              rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ w' ∈ availP2 E st x, E.phi (stepP2 E st x w') := sum_le_sum hmin
        have hmul := mul_le_mul_of_nonneg_left hsum
          (show (0 : ℝ) ≤ 1 / (#(availP2 E st x) : ℝ) by positivity)
        have hcancel : (1 / (#(availP2 E st x) : ℝ)) *
            ((#(availP2 E st x) : ℝ) * E.phi (stepP2 E st x w)) = E.phi (stepP2 E st x w) := by
          field_simp [hApos.ne']
        linarith
      have hphi' : E.phi (stepP2 E st x w) ≤ 3 / 4 :=
        hphi_le_avg.trans (hphi_avg.trans hP2.phi_le)
      have hP2' := stepP2_invP2 E hP2 hx hprio hw hphi'
      have hcard' : #(E.HRest \ (stepP2 E st x w).emb) = k := by
        have hemb' : (stepP2 E st x w).emb = insert x st.emb := by simp [stepP2]
        rw [hemb', sdiff_insert, card_erase_of_mem hx, hk]
        omega
      exact ih (stepP2 E st x w) hP2' hcard'
  obtain ⟨st₂, hP2⟩ := phase2_start E
  exact hstep #(E.HRest \ st₂.emb) st₂ hP2 rfl

/-! ### Section 3: Hall Expansion Bounds and Main Embedding Export -/

/-- Main Phase 1 + Phase 2 embedding theorem: produces a partial embedding of `HMain` whose
buffer candidate sets satisfy all three Hall-matching expansion inequalities on every large
cluster `i ∈ E.Large`. -/
public theorem blowUp_embed_main (E : BlowUpEnv R G H Δ δ) :
    ∃ st : BlowUpState α β r,
      st.emb = E.HMain ∧
      E.InvBasic st ∧
      (∀ b ∈ E.BAll, E.P.c₁ * (#(E.B (E.c b)) : ℝ) ≤ (#(E.candR st b) : ℝ)) ∧
      (∀ i ∈ E.Large, ∀ S ⊆ E.B i, E.P.c₁ * (#(E.B i) : ℝ) ≤ (#S : ℝ) →
        ∀ T ⊆ E.V i, (∀ b ∈ S, Disjoint (E.candFull st b) T) →
          (#T : ℝ) < E.P.c₃ * (#(E.B i) : ℝ)) ∧
      (∀ i ∈ E.Large, ∀ v ∈ E.V i,
        E.P.c₃ * (#(E.B i) : ℝ) <
          (#((E.B i).filter fun b ↦ v ∈ E.candFull st b) : ℝ)) := by
  obtain ⟨st, hP2, hemb⟩ := phase2_complete E
  refine ⟨st, hemb, hP2.basic, hP2.cr_ge, ?_, ?_⟩
  · intro i hiL S hSsub hScard T hTsub hdisj
    by_contra hTge
    push Not at hTge
    have hTmem : T ∈ E.T12Set i := E.mem_T12Set_iff.2 ⟨hTsub, hTge⟩
    have hiLargeV : E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ ≤ #(E.V i) := by
      rw [← E.n_eq]; exact E.mem_Large_iff.1 hiL
    have hBi_proc : E.B i ∩ st.procB = E.B i := by
      rw [hP2.procB_eq]
      exact inter_eq_left.2 fun b hb ↦ E.mem_B_all_iff.2
        ⟨by
          have hcb : E.c b = i := (mem_filter.1 ((E.hBin i hiLargeV).1 hb)).2
          rwa [hcb],
         by
          have hcb : E.c b = i := (mem_filter.1 ((E.hBin i hiLargeV).1 hb)).2
          rwa [hcb]⟩
    have hprod_ge : (2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i) ≤
        ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b := by
      rw [hBi_proc, ← prod_sdiff hSsub]
      have h1 : ∏ b ∈ S, E.factor12 st T b = ((2 : ℝ) ^ E.P.K₁ / 2) ^ #S := by
        rw [prod_congr rfl fun b hb ↦ by rw [E.factor12_eq, ite_eq_left (hdisj b hb)],
          prod_const]
      have h2 : (1 / 2 : ℝ) ^ #(E.B i \ S) ≤ ∏ b ∈ E.B i \ S, E.factor12 st T b := by
        refine Finset.induction_on (E.B i \ S) (by simp) fun a s ha ih ↦ ?_
        rw [card_insert_of_notMem ha, prod_insert ha, pow_succ']
        have hfa : (1 / 2 : ℝ) ≤ E.factor12 st T a := by
          rw [E.factor12_eq]
          split_ifs
          · have : (1 : ℝ) ≤ (2 : ℝ) ^ E.P.K₁ := one_le_pow₀ (by norm_num)
            linarith
          · exact le_rfl
        exact mul_le_mul hfa ih (by positivity) (by linarith)
      have h3 : ((2 : ℝ) ^ E.P.K₁ / 2) ^ #S * (1 / 2 : ℝ) ^ #(E.B i \ S) =
          (2 : ℝ) ^ (E.P.K₁ * #S) * (1 / 2 : ℝ) ^ #(E.B i) := by
        have hcard_add : #(E.B i \ S) + #S = #(E.B i) := card_sdiff_add_card_eq_card hSsub
        have hrew1 : ((2 : ℝ) ^ E.P.K₁ / 2) ^ #S =
            (2 : ℝ) ^ (E.P.K₁ * #S) * (1 / 2 : ℝ) ^ #S := by
          rw [div_eq_mul_one_div, mul_pow, pow_mul]
        rw [hrew1, mul_assoc, ← pow_add, add_comm #S, hcard_add]
      have h4n_le : 4 * E.n i ≤ E.P.K₁ * #S := by
        have hm := E.m_ge_half hiL
        have hK1 := E.P.hK₁_bound
        have hc1 := E.c1_pos
        have hR : 4 * (E.n i : ℝ) ≤ (E.P.K₁ : ℝ) * (#S : ℝ) := by
          have h1' : E.P.c₁ * ((E.P.α / 2) * (E.n i : ℝ)) ≤ (#S : ℝ) :=
            (mul_le_mul_of_nonneg_left hm hc1.le).trans hScard
          have h2' := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) E.P.K₁)
          have h3' := mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg (α := ℝ) (E.n i))
          linarith
        exact_mod_cast hR
      have hB_le_n : #(E.B i) ≤ E.n i := by
        have := card_le_card (E.hBin i hiLargeV).1
        rw [E.n_eq]; rwa [E.hcard i] at this
      have h4 : (2 : ℝ) ^ (4 * E.n i) * (1 / 2 : ℝ) ^ E.n i ≤
          (2 : ℝ) ^ (E.P.K₁ * #S) * (1 / 2 : ℝ) ^ #(E.B i) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) h4n_le)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hB_le_n)
          (by positivity) (by positivity)
      have h5 : (2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i) ≤
          (2 : ℝ) ^ (4 * E.n i) * (1 / 2 : ℝ) ^ E.n i := by
        have heq : (2 : ℝ) ^ (4 * E.n i) * (1 / 2 : ℝ) ^ E.n i =
            (2 : ℝ) ^ (3 * E.n i) := by
          have hsplit : 4 * E.n i = 3 * E.n i + E.n i := by omega
          rw [hsplit, pow_add, mul_assoc, ← mul_pow]
          norm_num
        rw [heq, ← pow_add]
        have : E.n i + 2 * E.n i = 3 * E.n i := by omega
        rw [this]
      calc
        (2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)
            ≤ (2 : ℝ) ^ (E.P.K₁ * #S) * (1 / 2 : ℝ) ^ #(E.B i) := h5.trans h4
        _ = ((2 : ℝ) ^ E.P.K₁ / 2) ^ #S * (1 / 2 : ℝ) ^ #(E.B i \ S) := h3.symm
        _ = (∏ b ∈ S, E.factor12 st T b) * (1 / 2 : ℝ) ^ #(E.B i \ S) := by rw [h1]
        _ ≤ (∏ b ∈ S, E.factor12 st T b) * ∏ b ∈ E.B i \ S, E.factor12 st T b :=
          mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun b _ ↦ E.factor12_nonneg st T b)
        _ = (∏ b ∈ E.B i \ S, E.factor12 st T b) * ∏ b ∈ S, E.factor12 st T b :=
          mul_comm _ _
    have hphi12_ge : (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
        ((2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)) ≤ E.phi12 st := by
      rw [E.phi12_eq]
      have hsum1 : ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b ≤
          ∑ T' ∈ E.T12Set i, ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T' b :=
        single_le_sum
          (fun T' _ ↦ Finset.prod_nonneg fun b _ ↦ E.factor12_nonneg st T' b) hTmem
      have houter : (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
          ∑ T' ∈ E.T12Set i, ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T' b ≤
          ∑ j ∈ E.Large, (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n j)) *
            ∑ T' ∈ E.T12Set j, ∏ b ∈ E.B j ∩ st.procB, E.factor12 st T' b :=
        single_le_sum
          (f := fun j ↦ (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n j)) *
            ∑ T' ∈ E.T12Set j, ∏ b ∈ E.B j ∩ st.procB, E.factor12 st T' b)
          (fun j _ ↦ mul_nonneg (by positivity)
            (sum_nonneg fun T' _ ↦
              Finset.prod_nonneg fun b _ ↦ E.factor12_nonneg st T' b)) hiL
      exact (mul_le_mul_of_nonneg_left (hprod_ge.trans hsum1) (by positivity)).trans houter
    have hgt1 : 1 < (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
        ((2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 E.hr
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ E.n i := by positivity
      have hpow_gt : 4 * (r : ℝ) < (2 : ℝ) ^ (2 * E.n i) :=
        lt_of_lt_of_le E.P.hN₀_pow2
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (E.n_ge_N0 hiL)))
      have hsimp : (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
          ((2 : ℝ) ^ E.n i * (2 : ℝ) ^ (2 * E.n i)) =
          (2 : ℝ) ^ (2 * E.n i) / (4 * (r : ℝ)) := by
        field_simp [hr_pos.ne', h2_pos.ne']
      rw [hsimp, one_lt_div (by positivity)]
      exact hpow_gt
    have hphi_le := hP2.phi_le
    rw [E.phi_eq] at hphi_le
    linarith [E.phi13_nonneg st, E.phi2_nonneg st]
  · intro i hiL v hvV
    by_contra hle
    push Not at hle
    set Gv := (E.B i).filter fun b ↦ v ∈ E.candFull st b
    set m := #(E.B i)
    set s := m / (2 * E.P.tCh)
    have hiLargeV : E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ ≤ #(E.V i) := by
      rw [← E.n_eq]; exact E.mem_Large_iff.1 hiL
    have hBi_proc : E.B i ∩ st.procB = E.B i := by
      rw [hP2.procB_eq]
      exact inter_eq_left.2 fun b hb ↦ E.mem_B_all_iff.2
        ⟨by
          have hcb : E.c b = i := (mem_filter.1 ((E.hBin i hiLargeV).1 hb)).2
          rwa [hcb],
         by
          have hcb : E.c b = i := (mem_filter.1 ((E.hBin i hiLargeV).1 hb)).2
          rwa [hcb]⟩
    have hg_le_s : #Gv ≤ s := by
      have ht_pos : (0 : ℝ) < (E.P.tCh : ℝ) := Nat.cast_pos.2 E.P.htCh_pos
      have h1 : (#Gv : ℝ) * (2 * (E.P.tCh : ℝ)) ≤ (m : ℝ) := by
        rw [E.P.hc₃_eq] at hle
        have := mul_le_mul_of_nonneg_right hle
          (show (0 : ℝ) ≤ 2 * (E.P.tCh : ℝ) by positivity)
        have hcancel :
            1 / (2 * (E.P.tCh : ℝ)) * (m : ℝ) * (2 * (E.P.tCh : ℝ)) = (m : ℝ) := by
          field_simp [ht_pos.ne']
        linarith
      have hnat : #Gv * (2 * E.P.tCh) ≤ m := by exact_mod_cast h1
      exact (Nat.le_div_iff_mul_le (by have := E.P.htCh_pos; omega)).2 hnat
    have hden_pos : 0 < 1 - E.P.q / 2 := by linarith [E.P.hq_le_one]
    have hden_le1 : 1 - E.P.q / 2 ≤ 1 := by linarith [E.P.hq_pos]
    have hinv_ge1 : (1 : ℝ) ≤ 1 / (1 - E.P.q / 2) := one_le_one_div hden_pos hden_le1
    have h2_le_pow : (2 : ℝ) ≤ (1 / (1 - E.P.q / 2)) ^ E.P.tCh := by
      have hbern := E.P.hbern
      have hpow_pos : (0 : ℝ) < (1 - E.P.q / 2) ^ E.P.tCh := pow_pos hden_pos _
      rw [one_div_pow, le_div_iff₀ hpow_pos]
      linarith
    have hprod_ge : (2 : ℝ) ^ s ≤ ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b := by
      rw [hBi_proc, ← prod_sdiff (filter_subset _ _ : Gv ⊆ E.B i)]
      have h1 : ∏ b ∈ Gv, E.factor13 st v b = ((1 / 2 : ℝ) / (1 - E.P.q / 2)) ^ #Gv := by
        rw [prod_congr rfl fun b hb ↦ by
            rw [E.factor13_eq, ite_eq_left (mem_filter.1 hb).2],
          prod_const]
      have h2 : ∏ b ∈ E.B i \ Gv, E.factor13 st v b =
          (1 / (1 - E.P.q / 2)) ^ #(E.B i \ Gv) := by
        rw [prod_congr rfl fun b hb ↦ by
            have hnot : v ∉ E.candFull st b := fun hv ↦
              (mem_sdiff.1 hb).2 (mem_filter.2 ⟨(mem_sdiff.1 hb).1, hv⟩)
            rw [E.factor13_eq, ite_eq_right hnot],
          prod_const]
      have h3 : (∏ b ∈ E.B i \ Gv, E.factor13 st v b) * ∏ b ∈ Gv, E.factor13 st v b =
          (1 / 2 : ℝ) ^ #Gv * (1 / (1 - E.P.q / 2)) ^ m := by
        rw [h1, h2]
        have hcard_add : #(E.B i \ Gv) + #Gv = m := card_sdiff_add_card_eq_card (filter_subset _ _)
        have hrew : ((1 / 2 : ℝ) / (1 - E.P.q / 2)) ^ #Gv =
            (1 / 2 : ℝ) ^ #Gv * (1 / (1 - E.P.q / 2)) ^ #Gv := by
          rw [div_eq_mul_one_div, mul_pow]
        rw [hrew, ← mul_assoc, mul_comm ((1 / (1 - E.P.q / 2)) ^ #(E.B i \ Gv)),
          mul_assoc, ← pow_add, hcard_add]
      rw [h3]
      have h4 : (2 : ℝ) ^ (2 * s) ≤ (1 / (1 - E.P.q / 2)) ^ m := by
        have hle_m : E.P.tCh * (2 * s) ≤ m := by
          have hcomm : E.P.tCh * (2 * s) = 2 * E.P.tCh * s := by ring
          rw [hcomm]
          exact Nat.mul_div_le m (2 * E.P.tCh)
        calc
          (2 : ℝ) ^ (2 * s) ≤ ((1 / (1 - E.P.q / 2)) ^ E.P.tCh) ^ (2 * s) :=
            pow_le_pow_left₀ (by norm_num) h2_le_pow _
          _ = (1 / (1 - E.P.q / 2)) ^ (E.P.tCh * (2 * s)) := by rw [← pow_mul]
          _ ≤ (1 / (1 - E.P.q / 2)) ^ m := pow_le_pow_right₀ hinv_ge1 hle_m
      have h5 : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ #Gv :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_le_s
      have h6 : (2 : ℝ) ^ s = (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s) := by
        have hsplit : 2 * s = s + s := by omega
        rw [hsplit, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
      rw [h6]
      exact mul_le_mul h5 h4 (by positivity) (by positivity)
    have hphi13_ge : (1 / (4 * (r : ℝ) * (E.n i : ℝ))) * (2 : ℝ) ^ s ≤ E.phi13 st := by
      rw [E.phi13_eq]
      have hsum1 : ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b ≤
          ∑ v' ∈ E.V i, ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v' b :=
        single_le_sum
          (fun v' _ ↦ Finset.prod_nonneg fun b _ ↦ E.factor13_nonneg st v' b) hvV
      have houter : (1 / (4 * (r : ℝ) * (E.n i : ℝ))) *
          ∑ v' ∈ E.V i, ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v' b ≤
          ∑ j ∈ E.Large, (1 / (4 * (r : ℝ) * (E.n j : ℝ))) *
            ∑ v' ∈ E.V j, ∏ b ∈ E.B j ∩ st.procB, E.factor13 st v' b :=
        single_le_sum
          (f := fun j ↦ (1 / (4 * (r : ℝ) * (E.n j : ℝ))) *
            ∑ v' ∈ E.V j, ∏ b ∈ E.B j ∩ st.procB, E.factor13 st v' b)
          (fun j _ ↦ mul_nonneg (by positivity)
            (sum_nonneg fun v' _ ↦
              Finset.prod_nonneg fun b _ ↦ E.factor13_nonneg st v' b)) hiL
      exact (mul_le_mul_of_nonneg_left (hprod_ge.trans hsum1) (by positivity)).trans houter
    have hgt1 : 1 < (1 / (4 * (r : ℝ) * (E.n i : ℝ))) * (2 : ℝ) ^ s := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 E.hr
      have hn_pos : (0 : ℝ) < (E.n i : ℝ) := by
        rw [E.n_eq]; exact Nat.cast_pos.2 (E.V_nonempty hiL).card_pos
      have hm_eq : m = Nat.floor (E.P.α * (E.n i : ℝ)) := by
        rw [E.n_eq]; exact (E.hBin i hiLargeV).2.2
      have hpow_gt : 4 * (r : ℝ) * (E.n i : ℝ) < (2 : ℝ) ^ s := by
        simpa [s, hm_eq] using E.P.hN₀_tCh (E.n i) (E.n_ge_N0 hiL)
      rw [one_div_mul_eq_div, one_lt_div (by positivity)]
      exact hpow_gt
    have hphi_le := hP2.phi_le
    rw [E.phi_eq] at hphi_le
    linarith [E.phi12_nonneg st, E.phi2_nonneg st]

end QueuePhase

end SimpleGraph
