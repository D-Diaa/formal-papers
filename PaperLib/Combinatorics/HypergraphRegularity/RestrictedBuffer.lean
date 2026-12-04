module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpProb

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Early Prefix Buffer-Survival Probability and Good Halted State Extraction

This module formalizes the deterministic `S ∪ N_H(B0)` prefix analysis, the per-block buffer
survival lower bound, the exponential moment bound for buffer degrees (Event `E_2`), and the
extraction of a halted embedding state avoiding both `badEvent` and `bufDegFailEvent`:

1. **Early prefix and `m`-step expectation**: `BlowUpCfg.EarlyState` and `BlowUpCfg.stepExp`,
   with exact agreement `expVal_eq_stepExp` over any deterministic prefix of `sList ++ nbList`.
2. **Block indexing and separation**: `BlowUpCfg.blockStart` locates each buffer neighborhood
   block `nbBlock bList[j]` inside `cfg.order`, showing `N_H(w) ∩ σ.dom = ∅` on entry and
   `N_H(b) ⊆ σ.dom` on exit so `cand τ b` freezes permanently afterward.
3. **One-block survival (`stepExp_nbBlock_cand_ge`)**: by induction across the `d ≤ Δ` vertices
   of `nbBlock b`, any `v ∈ V (c b)` survives in `cand σ' b` with probability at least `p₁ ^ d`.
4. **Buffer-degree event `bufDegFailEvent` (`expVal_bufDegFail_lt_half`)**: backward induction
   over `bList` bounds `E[(1/2)^deg_B(v)] ≤ (1 - pstar / 2)^m_i`, and Markov + union bound via
   `bernoulli_decay_two_thirds` gives `expVal initState (stateInd (bufDegFailEvent K)) < 1 / 2`.
5. **Combined extraction (`exists_good_halted_state`)**: steps deterministically through `sList`
   to establish `PostSInv`, then extracts a halted state satisfying `EmbedInv`, `PostSInv`,
   `¬ badEvent x`, and `¬ bufDegFailEvent K`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

namespace BlowUpCfg

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {r : ℕ} {R : SimpleGraph (Fin r)} {G : SimpleGraph α} [DecidableRel G.Adj]
variable {H : SimpleGraph β} [DecidableRel H.Adj]
variable (cfg : BlowUpCfg R G H)

/-! ### Section 1: Early-Prefix State and `m`-Step Expectation (`stepExp`) -/

/-- State reached after `k` steps of the deterministic queue-free prefix `cfg.order.take k`. -/
def EarlyState (k : ℕ) (σ : EmbedState α β) : Prop :=
  cfg.EmbedInv σ ∧ σ.enteredQ = ∅ ∧ σ.dom = (cfg.order.take k).toFinset

theorem earlyState_init : cfg.EarlyState 0 cfg.initState :=
  ⟨cfg.embedInv_init, rfl, by simp⟩

theorem earlyState_step {σ : EmbedState α β} {k : ℕ} {x : α}
    (he : cfg.EarlyState k σ) (hk : k < cfg.sList.length + cfg.nbList.length)
    (hx : x ∈ cfg.goodChoices σ (cfg.nextVertex σ)) :
    cfg.EarlyState (k + 1) (cfg.step σ x) := by
  have hk_ord : k < cfg.order.length := by
    rw [cfg.order_def, List.length_append, List.length_append]; omega
  have hnot := cfg.not_isHalted_of_prefix he.2.1 he.2.2 hk_ord
  have hstep := cfg.step_prefix_early he.1 he.2.1 he.2.2 hk hx
  exact ⟨cfg.embedInv_step he.1 hnot hx, hstep.1, hstep.2⟩

theorem not_isHalted_of_earlyState {σ : EmbedState α β} {k : ℕ}
    (he : cfg.EarlyState k σ) (hk : k < cfg.sList.length + cfg.nbList.length) :
    ¬ cfg.isHalted σ := by
  have hk_ord : k < cfg.order.length := by
    rw [cfg.order_def, List.length_append, List.length_append]; omega
  exact cfg.not_isHalted_of_prefix he.2.1 he.2.2 hk_ord

/-- Exact expectation of `h` after `m` steps of the greedy tree from state `σ`. -/
noncomputable def stepExp : ℕ → EmbedState α β → (EmbedState α β → ℝ) → ℝ
  | 0, σ, h => h σ
  | m + 1, σ, h =>
    (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), stepExp m (cfg.step σ x) h) /
      (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ)

@[simp]
theorem stepExp_zero (σ : EmbedState α β) (h : EmbedState α β → ℝ) :
    cfg.stepExp 0 σ h = h σ := rfl

theorem stepExp_succ (m : ℕ) (σ : EmbedState α β) (h : EmbedState α β → ℝ) :
    cfg.stepExp (m + 1) σ h =
      (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.stepExp m (cfg.step σ x) h) /
        (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) := rfl

theorem expVal_eq_stepExp {k m : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hkm : k + m ≤ cfg.sList.length + cfg.nbList.length)
    (f : EmbedState α β → ℝ) :
    cfg.expVal σ f = cfg.stepExp m σ (fun σ' ↦ cfg.expVal σ' f) := by
  induction m generalizing k σ with
  | zero => rfl
  | succ m ih =>
    have hk : k < cfg.sList.length + cfg.nbList.length := by omega
    have hnot := cfg.not_isHalted_of_earlyState he hk
    rw [cfg.expVal_of_not_halted he.1 hnot, cfg.stepExp_succ]
    congr 1
    refine sum_congr rfl fun x hx ↦ ?_
    exact ih (cfg.earlyState_step he hk hx) (by omega)

theorem stepExp_mono_early {k m : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hkm : k + m ≤ cfg.sList.length + cfg.nbList.length)
    {h₁ h₂ : EmbedState α β → ℝ}
    (h12 : ∀ σ', cfg.EarlyState (k + m) σ' → h₁ σ' ≤ h₂ σ') :
    cfg.stepExp m σ h₁ ≤ cfg.stepExp m σ h₂ := by
  induction m generalizing k σ with
  | zero => exact h12 σ (by simpa using he)
  | succ m ih =>
    have hk : k < cfg.sList.length + cfg.nbList.length := by omega
    rw [cfg.stepExp_succ, cfg.stepExp_succ]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (Nat.cast_nonneg _)
    refine ih (cfg.earlyState_step he hk hx) (by omega) fun σ' hσ' ↦ ?_
    exact h12 σ' (by rwa [show k + (m + 1) = k + 1 + m by omega])

theorem stepExp_const_early {k m : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hkm : k + m ≤ cfg.sList.length + cfg.nbList.length) (c : ℝ) :
    cfg.stepExp m σ (fun _ ↦ c) = c := by
  induction m generalizing k σ with
  | zero => rfl
  | succ m ih =>
    have hk : k < cfg.sList.length + cfg.nbList.length := by omega
    have hnot := cfg.not_isHalted_of_earlyState he hk
    have hne := cfg.goodChoices_nonempty he.1 hnot
    rw [cfg.stepExp_succ]
    have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
        cfg.stepExp m (cfg.step σ x) (fun _ ↦ c) =
        ∑ _x ∈ cfg.goodChoices σ (cfg.nextVertex σ), c :=
      sum_congr rfl fun x hx ↦ ih (cfg.earlyState_step he hk hx) (by omega)
    rw [hsum, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne')]

theorem stepExp_nonneg_early {k m : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hkm : k + m ≤ cfg.sList.length + cfg.nbList.length)
    {h : EmbedState α β → ℝ} (hnn : ∀ σ', cfg.EarlyState (k + m) σ' → 0 ≤ h σ') :
    0 ≤ cfg.stepExp m σ h := by
  have h1 := cfg.stepExp_mono_early he hkm hnn
  rwa [cfg.stepExp_const_early he hkm 0] at h1

theorem stepExp_affine_early {k m : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hkm : k + m ≤ cfg.sList.length + cfg.nbList.length)
    (a b : ℝ) (h : EmbedState α β → ℝ) :
    cfg.stepExp m σ (fun σ' ↦ a - b * h σ') = a - b * cfg.stepExp m σ h := by
  induction m generalizing k σ with
  | zero => rfl
  | succ m ih =>
    have hk : k < cfg.sList.length + cfg.nbList.length := by omega
    have hnot := cfg.not_isHalted_of_earlyState he hk
    have hne := cfg.goodChoices_nonempty he.1 hnot
    have hpos : (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 hne.card_pos.ne'
    rw [cfg.stepExp_succ, cfg.stepExp_succ]
    have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
        cfg.stepExp m (cfg.step σ x) (fun σ' ↦ a - b * h σ') =
        (∑ _x ∈ cfg.goodChoices σ (cfg.nextVertex σ), a) -
        b * ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.stepExp m (cfg.step σ x) h := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x hx ↦ ih (cfg.earlyState_step he hk hx) (by omega)
    rw [hsum, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hpos, mul_div_assoc]

/-! ### Section 2: Buffer-Block Indexing and Freezing After Completion -/

/-- Starting index in `cfg.order` of the neighborhood block for `cfg.bList[j]`. -/
def blockStart (j : ℕ) : ℕ :=
  cfg.sList.length + ((cfg.bList.take j).flatMap cfg.nbBlock).length

theorem blockStart_zero : cfg.blockStart 0 = cfg.sList.length := by
  simp [blockStart]

theorem blockStart_succ {j : ℕ} (hj : j < cfg.bList.length) :
    cfg.blockStart (j + 1) = cfg.blockStart j + (cfg.nbBlock cfg.bList[j]).length := by
  simp only [blockStart, List.take_succ_eq_append_getElem hj, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  omega

theorem blockStart_le {j : ℕ} (_hj : j ≤ cfg.bList.length) :
    cfg.blockStart j ≤ cfg.sList.length + cfg.nbList.length := by
  have hsplit : cfg.bList = cfg.bList.take j ++ cfg.bList.drop j := (List.take_append_drop j _).symm
  have hlen : cfg.nbList.length =
      ((cfg.bList.take j).flatMap cfg.nbBlock).length +
      ((cfg.bList.drop j).flatMap cfg.nbBlock).length := by
    conv_lhs => rw [cfg.nbList_def, hsplit, List.flatMap_append, List.length_append]
  simp only [blockStart]
  omega

theorem order_getElem_blockStart_add {j t : ℕ}
    (hj : j < cfg.bList.length) (ht : t < (cfg.nbBlock cfg.bList[j]).length)
    (hlt : cfg.blockStart j + t < cfg.order.length) :
    cfg.order[cfg.blockStart j + t] = (cfg.nbBlock cfg.bList[j])[t] := by
  have hsplit : cfg.bList =
      cfg.bList.take j ++ (cfg.bList[j] :: cfg.bList.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hnb : cfg.nbList =
      (cfg.bList.take j).flatMap cfg.nbBlock ++
      (cfg.nbBlock cfg.bList[j] ++ (cfg.bList.drop (j + 1)).flatMap cfg.nbBlock) := by
    rw [cfg.nbList_def]
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
  have hord : cfg.order =
      (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock) ++
      (cfg.nbBlock cfg.bList[j] ++
        ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList)) := by
    rw [cfg.order_def, hnb]
    simp [List.append_assoc]
  have hpref_len : (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length =
      cfg.blockStart j := by
    simp [blockStart]
  have hidx_ge : (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length ≤
      cfg.blockStart j + t := by omega
  have hsub : cfg.blockStart j + t - (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length =
      t := by omega
  have hlt2 : cfg.blockStart j + t <
      ((cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock) ++
        (cfg.nbBlock cfg.bList[j] ++
          ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList))).length := by
    rwa [← hord]
  have ht_app : t <
      (cfg.nbBlock cfg.bList[j] ++
        ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList)).length := by
    rw [List.length_append]; omega
  have hsub_app :
      cfg.blockStart j + t - (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length <
        (cfg.nbBlock cfg.bList[j] ++
          ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList)).length := by
    rwa [hsub]
  calc
    cfg.order[cfg.blockStart j + t]
        = ((cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock) ++
            (cfg.nbBlock cfg.bList[j] ++
              ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList)))[
            cfg.blockStart j + t] := by simp only [hord]
    _ = (cfg.nbBlock cfg.bList[j] ++
          ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList))[
          cfg.blockStart j + t - (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length] :=
      List.getElem_append_right hidx_ge
    _ = (cfg.nbBlock cfg.bList[j] ++
          ((cfg.bList.drop (j + 1)).flatMap cfg.nbBlock ++ cfg.bulkList))[t] := by
      simp only [hsub]
    _ = (cfg.nbBlock cfg.bList[j])[t] := List.getElem_append_left ht

theorem order_take_blockStart {j : ℕ} (_hj : j ≤ cfg.bList.length) :
    cfg.order.take (cfg.blockStart j) =
      cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock := by
  have hsplit : cfg.bList = cfg.bList.take j ++ cfg.bList.drop j := (List.take_append_drop j _).symm
  have hnb : cfg.nbList =
      (cfg.bList.take j).flatMap cfg.nbBlock ++ (cfg.bList.drop j).flatMap cfg.nbBlock := by
    rw [cfg.nbList_def]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append]
  have hord : cfg.order =
      (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock) ++
      ((cfg.bList.drop j).flatMap cfg.nbBlock ++ cfg.bulkList) := by
    rw [cfg.order_def, hnb]
    simp [List.append_assoc]
  have hlen : (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).length = cfg.blockStart j := by
    simp [blockStart]
  rw [hord, ← hlen, List.take_left]

theorem earlyState_dom_filter_card_le {k : ℕ} {σ : EmbedState α β}
    (he : cfg.EarlyState k σ) (hk : k ≤ cfg.sList.length + cfg.nbList.length) (i : Fin r) :
    (#(σ.dom.filter fun w ↦ cfg.c w = i) : ℝ) ≤
      (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀) * (#(cfg.V i) : ℝ) := by
  have hdom_sub : σ.dom ⊆ cfg.S ∪ cfg.nbB0 := by
    intro w hw
    rw [he.2.2, List.mem_toFinset] at hw
    have htake : cfg.order.take k = (cfg.sList ++ cfg.nbList).take k := by
      rw [cfg.order_def, List.take_append_of_le_length]
      rw [List.length_append]; exact hk
    rw [htake] at hw
    rcases List.mem_append.1 (List.mem_of_mem_take hw) with hwS | hwnb
    · exact mem_union_left _ ((cfg.hsList_mem w).1 hwS)
    · exact mem_union_right _ (cfg.mem_nbList_iff.1 hwnb)
  have hsub_u : σ.dom.filter (fun w ↦ cfg.c w = i) ⊆
      (cfg.S.filter fun w ↦ cfg.c w = i) ∪ cfg.nbB0 := by
    intro w hw
    rcases mem_filter.1 hw with ⟨hwdom, hcw⟩
    rcases mem_union.1 (hdom_sub hwdom) with hwS | hwnb
    · exact mem_union_left _ (mem_filter.2 ⟨hwS, hcw⟩)
    · exact mem_union_right _ hwnb
  have hcard_u : #(σ.dom.filter fun w ↦ cfg.c w = i) ≤
      #(cfg.S.filter fun w ↦ cfg.c w = i) + #cfg.nbB0 :=
    (card_le_card hsub_u).trans (card_union_le _ _)
  have hcard_R : (#(σ.dom.filter fun w ↦ cfg.c w = i) : ℝ) ≤
      (#(cfg.S.filter fun w ↦ cfg.c w = i) : ℝ) + (#cfg.nbB0 : ℝ) := by exact_mod_cast hcard_u
  linarith [cfg.hS i, cfg.card_nbB0_le i]

theorem earlyState_blockStart_disjoint_nbrs {j : ℕ} {σ : EmbedState α β}
    (hj : j < cfg.bList.length) (he : cfg.EarlyState (cfg.blockStart j) σ) :
    H.neighborFinset cfg.bList[j] ∩ σ.dom = ∅ ∧
      ∀ w ∈ cfg.nbBlock cfg.bList[j], H.neighborFinset w ∩ σ.dom = ∅ := by
  set b := cfg.bList[j]
  have hb0 : b ∈ cfg.B0 := (cfg.hbList_mem b).1 (List.getElem_mem hj)
  have hdom_eq : σ.dom = (cfg.sList ++ (cfg.bList.take j).flatMap cfg.nbBlock).toFinset := by
    rw [he.2.2, cfg.order_take_blockStart hj.le]
  have hb'_ne : ∀ b' ∈ cfg.bList.take j, b' ≠ b := by
    intro b' hb' heq
    rcases List.mem_iff_getElem.1 hb' with ⟨i', hi', hget⟩
    have hi'j : i' < j := by
      have := List.length_take_le j cfg.bList; omega
    rw [List.getElem_take] at hget
    have hidx : i' = j :=
      (cfg.hbList_nodup.getElem_inj_iff (i := i') (j := j) (hi := by omega) (hj := hj)).1
        (hget.trans heq)
    omega
  constructor
  · rw [eq_empty_iff_forall_notMem]
    intro z hz
    rcases mem_inter.1 hz with ⟨hzb, hzdom⟩
    rw [hdom_eq, List.mem_toFinset, List.mem_append] at hzdom
    rcases hzdom with hzS | hznb
    · exact cfg.hB0_sepS b hb0 z ((cfg.hsList_mem z).1 hzS)
        (mem_closedBall2_iff.2 (Or.inr (Or.inl ((mem_neighborFinset H b z).1 hzb).symm)))
    · rcases List.mem_flatMap.1 hznb with ⟨b', hb't, hzb'⟩
      have hb'0 : b' ∈ cfg.B0 := (cfg.hbList_mem b').1 (List.mem_of_mem_take hb't)
      have hnot3 := cfg.hB0_sepB b' hb'0 b hb0 (hb'_ne b' hb't)
      have hdisj := (disjoint_neighbors_of_notMem_closedBall2
        (not_adj_neighbors_of_notMem_closedBall3 hnot3).1).2.2
      exact Finset.disjoint_left.1 hdisj ((cfg.hnbBlock_mem b' hb'0 z).1 hzb') hzb
  · intro w hw
    have hwb : w ∈ H.neighborFinset b := (cfg.hnbBlock_mem b hb0 w).1 hw
    have hwnb : w ∈ cfg.nbB0 := cfg.mem_nbB0_iff.2 ⟨b, hb0, (mem_neighborFinset H b w).1 hwb⟩
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    rcases mem_inter.1 hz with ⟨hzw, hzdom⟩
    rw [hdom_eq, List.mem_toFinset, List.mem_append] at hzdom
    rcases hzdom with hzS | hznb
    · exact cfg.not_adj_S_nbB0 ((cfg.hsList_mem z).1 hzS) hwnb
        ((mem_neighborFinset H w z).1 hzw).symm
    · rcases List.mem_flatMap.1 hznb with ⟨b', hb't, hzb'⟩
      have hb'0 : b' ∈ cfg.B0 := (cfg.hbList_mem b').1 (List.mem_of_mem_take hb't)
      have hnotadj := (not_adj_neighbors_of_notMem_closedBall3
        (cfg.hB0_sepB b hb0 b' hb'0 (hb'_ne b' hb't).symm)).2
      exact hnotadj w hwb z ((cfg.hnbBlock_mem b' hb'0 z).1 hzb')
        ((mem_neighborFinset H w z).1 hzw)

theorem neighbors_subset_dom_of_blockStart_succ {j : ℕ} {σ : EmbedState α β}
    (hj : j < cfg.bList.length) (he : cfg.EarlyState (cfg.blockStart (j + 1)) σ) :
    H.neighborFinset cfg.bList[j] ⊆ σ.dom := by
  set b := cfg.bList[j]
  have hb0 : b ∈ cfg.B0 := (cfg.hbList_mem b).1 (List.getElem_mem hj)
  intro w hw
  rw [he.2.2, cfg.order_take_blockStart hj, List.mem_toFinset, List.mem_append]
  right
  refine List.mem_flatMap.2 ⟨b, ?_, (cfg.hnbBlock_mem b hb0 w).2 hw⟩
  rw [List.take_succ_eq_append_getElem hj]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Once all `H`-neighbors of `b` are embedded in `σ.dom`, `cfg.cand τ b` is permanently frozen
on the entire subtree rooted at `σ`. -/
theorem expVal_eq_of_neighbors_subset_dom {σ : EmbedState α β} {b : β}
    (hinv : cfg.EmbedInv σ) (hsub : H.neighborFinset b ⊆ σ.dom)
    {f g : EmbedState α β → ℝ}
    (hfg : ∀ τ, cfg.cand τ b = cfg.cand σ b → f τ = g τ) :
    cfg.expVal σ f = cfg.expVal σ g := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hh : cfg.isHalted σ
    · rw [cfg.expVal_of_halted hh, cfg.expVal_of_halted hh, hfg σ rfl]
    · rw [cfg.expVal_of_not_halted hinv hh, cfg.expVal_of_not_halted hinv hh]
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      have hvnot : cfg.nextVertex σ ∉ σ.dom := cfg.nextVertex_notMem_dom hh
      have hnadj : ¬ H.Adj (cfg.nextVertex σ) b := fun hadj ↦
        hvnot (hsub ((mem_neighborFinset H b _).2 hadj.symm))
      have hcand_eq : cfg.cand (cfg.step σ x) b = cfg.cand σ b :=
        cfg.cand_step_not_adj hvnot hnadj
      exact ih _ (hn ▸ cfg.step_rem_lt hh x) (cfg.embedInv_step hinv hh hx)
        (hsub.trans (subset_insert _ _)) (fun τ hτ ↦ hfg τ (hτ.trans hcand_eq)) rfl

/-! ### Section 3: One-Block Buffer Survival Probability -/

theorem stepExp_nbBlock_cand_ge {j t m : ℕ} {σ : EmbedState α β} {v : α} {p₁ : ℝ}
    (hj : j < cfg.bList.length)
    (htm : t + m = (cfg.nbBlock cfg.bList[j]).length)
    (he : cfg.EarlyState (cfg.blockStart j + t) σ)
    (hvcand : v ∈ cfg.cand σ cfg.bList[j])
    (hSv : ∀ w ∈ (cfg.nbBlock cfg.bList[j]).drop t,
      (cfg.δ - cfg.ε₀) ^ t * (cfg.δ * (#(cfg.V (cfg.c w)) : ℝ)) ≤
        (#(G.neighborFinset v ∩ cfg.cand σ w) : ℝ))
    (hp₁0 : 0 ≤ p₁)
    (hp₁_le : p₁ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ -
      (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀ + 2 * cfg.δ₃))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ) :
    p₁ ^ m ≤ cfg.stepExp m σ (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ cfg.bList[j]) σ') := by
  classical
  set b := cfg.bList[j]
  set l := cfg.nbBlock b
  have hb0 : b ∈ cfg.B0 := (cfg.hbList_mem b).1 (List.getElem_mem hj)
  have hllen : l.length ≤ cfg.Δ := by
    have h1 : l.length = #(H.neighborFinset b) := by
      rw [← List.toFinset_card_of_nodup (cfg.hnbBlock_nodup b hb0)]
      congr 1; ext z; simp [cfg.hnbBlock_mem b hb0]
    rw [h1]; exact cfg.hΔ b
  have hde0 : 0 ≤ cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hde1 : cfg.δ - cfg.ε₀ ≤ 1 := by linarith [cfg.hδ1, cfg.hε₀0]
  induction m generalizing t σ with
  | zero =>
    rw [pow_zero, cfg.stepExp_zero, stateInd_of_pos hvcand]
  | succ m ih =>
    have ht : t < l.length := by omega
    have hk_lt : cfg.blockStart j + t < cfg.sList.length + cfg.nbList.length := by
      have h1 := cfg.blockStart_succ hj
      have h2 := cfg.blockStart_le (by omega : j + 1 ≤ cfg.bList.length)
      have ht' : t < (cfg.nbBlock cfg.bList[j]).length := ht
      omega
    have hk_ord : cfg.blockStart j + t < cfg.order.length := by
      rw [cfg.order_def, List.length_append, List.length_append]; omega
    have hnot := cfg.not_isHalted_of_earlyState he hk_lt
    have hvnot : cfg.nextVertex σ ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
    have hnext : cfg.nextVertex σ = l[t] := by
      rw [cfg.nextVertex_eq_order_getElem he.2.1 he.2.2 hk_ord]
      exact cfg.order_getElem_blockStart_add hj ht hk_ord
    set wt := l[t]
    have hwt_mem : wt ∈ l.drop t := by
      rw [List.drop_eq_getElem_cons ht]; exact List.mem_cons_self
    have hwt_adj_b : H.Adj wt b :=
      ((mem_neighborFinset H b wt).1 ((cfg.hnbBlock_mem b hb0 wt).1 (List.getElem_mem ht))).symm
    have hpow_wt : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ (cfg.δ - cfg.ε₀) ^ t * cfg.δ := by
      have h1 : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ (cfg.δ - cfg.ε₀) ^ (t + 1) :=
        pow_le_pow_of_le_one hde0 hde1 (by omega)
      rw [pow_succ] at h1
      have h2 : (cfg.δ - cfg.ε₀) ^ t * (cfg.δ - cfg.ε₀) ≤ (cfg.δ - cfg.ε₀) ^ t * cfg.δ :=
        mul_le_mul_of_nonneg_left (by linarith [cfg.hε₀0]) (pow_nonneg hde0 _)
      exact h1.trans h2
    have hSv_wt : (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#(cfg.V (cfg.c wt)) : ℝ) ≤
        (#(G.neighborFinset v ∩ cfg.cand σ wt) : ℝ) := by
      have h1 := hSv wt hwt_mem
      have h2 := mul_le_mul_of_nonneg_right hpow_wt (Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c wt)))
      linarith
    set remW : Finset β := (l.drop (t + 1)).toFinset.filter fun w ↦ H.Adj wt w
    have hremW_le : (#remW : ℝ) ≤ (cfg.Δ : ℝ) := by
      have hsub : remW ⊆ H.neighborFinset wt := fun w hw ↦
        (mem_neighborFinset H wt w).2 (mem_filter.1 hw).2
      exact_mod_cast (card_le_card hsub).trans (cfg.hΔ wt)
    set Y := H.neighborFinset wt \ σ.dom
    have hY_le : (#Y : ℝ) ≤ (cfg.Δ : ℝ) := by
      exact_mod_cast (card_le_card sdiff_subset).trans (cfg.hΔ wt)
    set bad1 := (cfg.V (cfg.c wt)).filter fun a ↦
      ∃ y ∈ Y, (#(G.neighborFinset a ∩ cfg.availCand σ y) : ℝ) <
        (cfg.δ - cfg.ε₀) * (#(cfg.availCand σ y) : ℝ)
    set bad2 := (cfg.V (cfg.c wt)).filter fun a ↦
      ∃ w ∈ remW, (#(G.neighborFinset a ∩ (G.neighborFinset v ∩ cfg.cand σ w)) : ℝ) <
        (cfg.δ - cfg.ε₀) * (#(G.neighborFinset v ∩ cfg.cand σ w) : ℝ)
    set used := cfg.V (cfg.c wt) ∩ σ.dom.image σ.val
    have hbad1_le : (#bad1 : ℝ) ≤ cfg.δ₃ * (#(cfg.V (cfg.c wt)) : ℝ) := by
      have h1 : (#bad1 : ℝ) ≤ (#Y : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) := by
        refine card_union_bad_neighbors_le Y (fun y ↦ cfg.V (cfg.c y)) (fun y ↦ cfg.availCand σ y)
          (cfg.hVne (cfg.c wt)) ?_ (fun y _ ↦ cfg.hVne (cfg.c y))
          (fun y _ ↦ cfg.availCand_subset_V σ y) ?_
        · intro y hy
          exact cfg.hsr _ _ (cfg.c.map_rel ((mem_neighborFinset H wt y).1 (mem_sdiff.1 hy).1))
        · intro y hy
          have h2 := cfg.availCand_ge_two_delta3 he.1 hnot (mem_sdiff.1 hy).2
          nlinarith [cfg.hε₀_le_avail, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c y))]
      have hmul : (#Y : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) ≤
          (cfg.Δ : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) :=
        mul_le_mul_of_nonneg_right hY_le (mul_nonneg (Nat.cast_nonneg _) cfg.hε₀0.le)
      nlinarith [cfg.hε₀_le_good, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c wt))]
    have hbad2_le : (#bad2 : ℝ) ≤ cfg.δ₃ * (#(cfg.V (cfg.c wt)) : ℝ) := by
      have h1 : (#bad2 : ℝ) ≤ (#remW : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) := by
        refine card_union_bad_neighbors_le remW (fun w ↦ cfg.V (cfg.c w))
          (fun w ↦ G.neighborFinset v ∩ cfg.cand σ w)
          (cfg.hVne (cfg.c wt)) ?_ (fun w _ ↦ cfg.hVne (cfg.c w))
          (fun w _ ↦ inter_subset_right.trans
            ((cfg.cand_subset_initCand σ w).trans (cfg.initCand_subset w))) ?_
        · intro w hw
          exact cfg.hsr _ _ (cfg.c.map_rel (mem_filter.1 hw).2)
        · intro w hw
          have hwdrop : w ∈ l.drop t := by
            rw [List.drop_eq_getElem_cons ht]
            exact List.mem_cons_of_mem _ (List.mem_toFinset.1 (mem_filter.1 hw).1)
          have h2 := hSv w hwdrop
          have h3 := mul_le_mul_of_nonneg_right hpow_wt
            (Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c w)))
          nlinarith [hε₀_le, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c w))]
      have hmul : (#remW : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) ≤
          (cfg.Δ : ℝ) * ((#(cfg.V (cfg.c wt)) : ℝ) * cfg.ε₀) :=
        mul_le_mul_of_nonneg_right hremW_le (mul_nonneg (Nat.cast_nonneg _) cfg.hε₀0.le)
      nlinarith [cfg.hε₀_le_good, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c wt))]
    have hused_le : (#used : ℝ) ≤
        (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀) * (#(cfg.V (cfg.c wt)) : ℝ) := by
      have hcard_eq : #used = #(σ.dom.filter fun z ↦ cfg.c z = cfg.c wt) := by
        have himg : used = (σ.dom.filter fun z ↦ cfg.c z = cfg.c wt).image σ.val := by
          ext a
          simp only [used, mem_inter, mem_image, mem_filter]
          constructor
          · rintro ⟨haV, z, hzdom, rfl⟩
            have hzV : σ.val z ∈ cfg.V (cfg.c z) :=
              cfg.initCand_subset z (he.1.mem_initCand z hzdom)
            have hcz : cfg.c z = cfg.c wt := by
              by_contra hne
              exact Finset.disjoint_left.1 (cfg.hdisj _ _ hne) hzV haV
            exact ⟨z, ⟨hzdom, hcz⟩, rfl⟩
          · rintro ⟨z, ⟨hzdom, hcz⟩, rfl⟩
            exact ⟨hcz ▸ cfg.initCand_subset z (he.1.mem_initCand z hzdom), z, hzdom, rfl⟩
        rw [himg, card_image_of_injOn (he.1.injOn.mono (by intro z hz; exact (mem_filter.1 hz).1))]
      rw [hcard_eq]
      exact cfg.earlyState_dom_filter_card_le he hk_lt.le (cfg.c wt)
    set superGood := (G.neighborFinset v ∩ cfg.cand σ wt) \ (used ∪ bad1 ∪ bad2)
    have hsg_sub_good : superGood ⊆ cfg.goodChoices σ (cfg.nextVertex σ) := by
      intro x hx
      rw [hnext, cfg.mem_goodChoices_iff]
      rcases mem_sdiff.1 hx with ⟨hxSv, hxnot⟩
      rcases mem_inter.1 hxSv with ⟨_, hxcand⟩
      have hxV : x ∈ cfg.V (cfg.c wt) :=
        cfg.initCand_subset wt (cfg.cand_subset_initCand σ wt hxcand)
      have hxfree : x ∈ cfg.freeCluster σ (cfg.c wt) :=
        cfg.mem_freeCluster_iff.2 ⟨hxV, fun himg ↦
          hxnot (mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hxV, himg⟩)))⟩
      refine ⟨cfg.mem_availCand_iff.2 ⟨hxcand, hxfree⟩, fun y hy ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      exact hxnot (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hxV, y, hy, hlt⟩)))
    have hsg_ge : p₁ * (#(cfg.V (cfg.c wt)) : ℝ) ≤ (#superGood : ℝ) := by
      have h1 : #(G.neighborFinset v ∩ cfg.cand σ wt) ≤ #superGood + #(used ∪ bad1 ∪ bad2) :=
        card_le_card_sdiff_add_card
      have h2 : #(used ∪ bad1 ∪ bad2) ≤ #used + #bad1 + #bad2 :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have h12R : (#(G.neighborFinset v ∩ cfg.cand σ wt) : ℝ) ≤
          (#superGood : ℝ) + (#used : ℝ) + (#bad1 : ℝ) + (#bad2 : ℝ) := by
        have h12 : #(G.neighborFinset v ∩ cfg.cand σ wt) ≤
            #superGood + (#used + #bad1 + #bad2) :=
          h1.trans (Nat.add_le_add_left h2 _)
        have hR : (#(G.neighborFinset v ∩ cfg.cand σ wt) : ℝ) ≤
            (#superGood : ℝ) + ((#used : ℝ) + (#bad1 : ℝ) + (#bad2 : ℝ)) := by
          exact_mod_cast h12
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c wt))]
    have hG_le : (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) ≤ (#(cfg.V (cfg.c wt)) : ℝ) := by
      rw [hnext]
      exact_mod_cast card_le_card
        ((cfg.goodChoices_subset_availCand σ wt).trans (cfg.availCand_subset_V σ wt))
    have hGpos : (0 : ℝ) < (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) :=
      Nat.cast_pos.2 (cfg.goodChoices_nonempty he.1 hnot).card_pos
    have hih_sg : ∀ x ∈ superGood,
        p₁ ^ m ≤ cfg.stepExp m (cfg.step σ x)
          (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') := by
      intro x hx
      have hxgood := hsg_sub_good hx
      rcases mem_sdiff.1 hx with ⟨hxSv, hxnot⟩
      rcases mem_inter.1 hxSv with ⟨hxv, hxcand⟩
      have hxV : x ∈ cfg.V (cfg.c wt) :=
        cfg.initCand_subset wt (cfg.cand_subset_initCand σ wt hxcand)
      have he' : cfg.EarlyState (cfg.blockStart j + (t + 1)) (cfg.step σ x) := by
        simpa [Nat.add_assoc] using cfg.earlyState_step he hk_lt hxgood
      have hvcand' : v ∈ cfg.cand (cfg.step σ x) b := by
        rw [cfg.cand_step_adj hvnot (hnext.symm ▸ hwt_adj_b), mem_inter, mem_neighborFinset]
        exact ⟨((mem_neighborFinset G v x).1 hxv).symm, hvcand⟩
      refine ih he' hvcand' (by omega) fun w hwdrop ↦ ?_
      have hwdrop_t : w ∈ l.drop t := by
        rw [List.drop_eq_getElem_cons ht]; exact List.mem_cons_of_mem _ hwdrop
      by_cases hadj : H.Adj wt w
      · have hwrem : w ∈ remW := mem_filter.2 ⟨List.mem_toFinset.2 hwdrop, hadj⟩
        have hnotbad2 : ¬ (#(G.neighborFinset x ∩ (G.neighborFinset v ∩ cfg.cand σ w)) : ℝ) <
            (cfg.δ - cfg.ε₀) * (#(G.neighborFinset v ∩ cfg.cand σ w) : ℝ) := fun hlt ↦
          hxnot (mem_union_right _ (mem_filter.2 ⟨hxV, w, hwrem, hlt⟩))
        push Not at hnotbad2
        have hinter_eq : G.neighborFinset v ∩ cfg.cand (cfg.step σ x) w =
            G.neighborFinset x ∩ (G.neighborFinset v ∩ cfg.cand σ w) := by
          rw [cfg.cand_step_adj hvnot (hnext.symm ▸ hadj)]
          ext a; simp only [mem_inter]; tauto
        rw [hinter_eq, pow_succ']
        have hprev := hSv w hwdrop_t
        have hmul := mul_le_mul_of_nonneg_left hprev hde0
        linarith
      · rw [cfg.cand_step_not_adj hvnot (hnext.symm ▸ hadj)]
        have hpow_step : (cfg.δ - cfg.ε₀) ^ (t + 1) ≤ (cfg.δ - cfg.ε₀) ^ t :=
          pow_le_pow_of_le_one hde0 hde1 (Nat.le_succ t)
        have hprev := hSv w hwdrop_t
        have hmul := mul_le_mul_of_nonneg_right hpow_step
          (mul_nonneg cfg.hδ0.le (Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c w))))
        linarith
    rw [cfg.stepExp_succ]
    have hsum_ge : (#superGood : ℝ) * p₁ ^ m ≤
        ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
          cfg.stepExp m (cfg.step σ x) (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') := by
      calc
        (#superGood : ℝ) * p₁ ^ m = ∑ _x ∈ superGood, p₁ ^ m := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ superGood, cfg.stepExp m (cfg.step σ x)
              (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') := sum_le_sum hih_sg
        _ ≤ ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
              cfg.stepExp m (cfg.step σ x) (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') := by
          refine sum_le_sum_of_subset_of_nonneg hsg_sub_good fun x hx _ ↦ ?_
          exact cfg.stepExp_nonneg_early (cfg.earlyState_step he hk_lt hx) (by
            have h1 := cfg.blockStart_succ hj
            have h2 := cfg.blockStart_le (by omega : j + 1 ≤ cfg.bList.length)
            have htm' : t + (m + 1) = (cfg.nbBlock cfg.bList[j]).length := htm
            omega) (fun _ _ ↦ stateInd_nonneg _ _)
    rw [le_div_iff₀ hGpos, pow_succ']
    have hsg_mul : p₁ * (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) ≤ (#superGood : ℝ) :=
      (mul_le_mul_of_nonneg_left hG_le hp₁0).trans hsg_ge
    nlinarith [pow_nonneg hp₁0 m]

theorem stepExp_nbBlock_start_ge {j : ℕ} {σ : EmbedState α β} {v : α} {p₁ : ℝ}
    (hj : j < cfg.bList.length) (he : cfg.EarlyState (cfg.blockStart j) σ)
    (hvV : v ∈ cfg.V (cfg.c cfg.bList[j]))
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₁_le : p₁ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ -
      (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀ + 2 * cfg.δ₃))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ) :
    p₁ ^ cfg.Δ ≤
      cfg.stepExp (cfg.nbBlock cfg.bList[j]).length σ
        (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ cfg.bList[j]) σ') := by
  set b := cfg.bList[j]
  have hb0 : b ∈ cfg.B0 := (cfg.hbList_mem b).1 (List.getElem_mem hj)
  have hdisj := cfg.earlyState_blockStart_disjoint_nbrs hj he
  have hbNotS : b ∉ cfg.S := Finset.disjoint_left.1 cfg.disjoint_S_B0.symm hb0
  have hvcand : v ∈ cfg.cand σ b := by
    rw [cfg.mem_cand_iff, cfg.initCand_of_notMem hbNotS, hdisj.1]
    exact ⟨hvV, by simp⟩
  have hSv : ∀ w ∈ (cfg.nbBlock b).drop 0,
      (cfg.δ - cfg.ε₀) ^ 0 * (cfg.δ * (#(cfg.V (cfg.c w)) : ℝ)) ≤
        (#(G.neighborFinset v ∩ cfg.cand σ w) : ℝ) := by
    intro w hw
    rw [List.drop_zero] at hw
    have hwb : H.Adj b w := (mem_neighborFinset H b w).1 ((cfg.hnbBlock_mem b hb0 w).1 hw)
    have hwnb : w ∈ cfg.nbB0 := cfg.mem_nbB0_iff.2 ⟨b, hb0, hwb⟩
    have hwNotS : w ∉ cfg.S := Finset.disjoint_left.1 cfg.disjoint_S_nbB0.symm hwnb
    have hcand_w : cfg.cand σ w = cfg.V (cfg.c w) := by
      ext a
      rw [cfg.mem_cand_iff, cfg.initCand_of_notMem hwNotS, hdisj.2 w hw]
      simp
    rw [pow_zero, one_mul, hcand_w]
    have hsr := cfg.hsr _ _ (cfg.c.map_rel hwb)
    exact hsr.deg_left hvV
  have hllen : (cfg.nbBlock b).length ≤ cfg.Δ := by
    have h1 : (cfg.nbBlock b).length = #(H.neighborFinset b) := by
      rw [← List.toFinset_card_of_nodup (cfg.hnbBlock_nodup b hb0)]
      congr 1; ext z; simp [cfg.hnbBlock_mem b hb0]
    rw [h1]; exact cfg.hΔ b
  have hpow : p₁ ^ cfg.Δ ≤ p₁ ^ (cfg.nbBlock b).length :=
    pow_le_pow_of_le_one hp₁0 hp₁1 hllen
  exact hpow.trans (cfg.stepExp_nbBlock_cand_ge hj (Nat.zero_add _) (by simpa using he)
    hvcand hSv hp₁0 hp₁_le hε₀_le)

/-! ### Section 4: Buffer-Degree Moment Bound, Event `E_2`, and Good State Extraction -/

/-- Exponential moment bound on the buffer degree of any vertex `v ∈ V i`:
`E[(1 / 2) ^ #{b ∈ B0 ∩ W_i | v ∈ cand τ b}] ≤ (1 - p₁^Δ / 2) ^ #(B0 ∩ W_i)`. -/
theorem expVal_pow_half_bufDeg_le {i : Fin r} {v : α} (hvV : v ∈ cfg.V i) {p₁ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₁_le : p₁ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ -
      (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀ + 2 * cfg.δ₃))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ) :
    cfg.expVal cfg.initState
        (fun τ ↦ (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter
          fun b ↦ v ∈ cfg.cand τ b)) ≤
      (1 - p₁ ^ cfg.Δ / 2) ^ #(cfg.B0.filter fun b ↦ cfg.c b = i) := by
  set pstar := p₁ ^ cfg.Δ
  have hpstar0 : 0 ≤ pstar := pow_nonneg hp₁0 _
  have hpstar1 : pstar ≤ 1 := pow_le_one₀ hp₁0 hp₁1
  have hbase0 : 0 ≤ 1 - pstar / 2 := by linarith
  let remB (j : ℕ) : Finset β := (cfg.bList.drop j).toFinset.filter fun b ↦ cfg.c b = i
  let fJ (j : ℕ) (τ : EmbedState α β) : ℝ :=
    (1 / 2 : ℝ) ^ #((remB j).filter fun b ↦ v ∈ cfg.cand τ b)
  have hind : ∀ m : ℕ, ∀ j : ℕ, j + m = cfg.bList.length →
      ∀ σ : EmbedState α β, cfg.EarlyState (cfg.blockStart j) σ →
        cfg.expVal σ (fJ j) ≤ (1 - pstar / 2) ^ #(remB j) := by
    intro m
    induction m with
    | zero =>
      intro j hjlen σ _
      have hdrop : cfg.bList.drop j = [] := List.drop_eq_nil_iff.2 (by omega)
      have hrem : remB j = ∅ := by simp [remB, hdrop]
      have hf1 : fJ j = fun _ ↦ (1 : ℝ) := by ext τ; simp [fJ, hrem]
      rw [hf1, cfg.expVal_const, hrem, card_empty, pow_zero]
    | succ m ih =>
      intro j hjlen σ he
      have hj : j < cfg.bList.length := by omega
      set b := cfg.bList[j]
      have hdrop_cons : cfg.bList.drop j = b :: cfg.bList.drop (j + 1) :=
        List.drop_eq_getElem_cons hj
      have hbnotdrop : b ∉ cfg.bList.drop (j + 1) := by
        have hnod : (cfg.bList.drop j).Nodup := cfg.hbList_nodup.drop
        rw [hdrop_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hkm : cfg.blockStart j + (cfg.nbBlock b).length ≤
          cfg.sList.length + cfg.nbList.length := by
        rw [← cfg.blockStart_succ hj]; exact cfg.blockStart_le (by omega)
      rw [cfg.expVal_eq_stepExp he hkm]
      by_cases hcb : cfg.c b = i
      · have hrem_eq : remB j = insert b (remB (j + 1)) := by
          ext u
          simp only [remB, hdrop_cons, List.toFinset_cons, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hu, hcu⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hu, hcu⟩
          · rintro (rfl | ⟨hu, hcu⟩)
            · exact ⟨Or.inl rfl, hcb⟩
            · exact ⟨Or.inr hu, hcu⟩
        have hbnotrem : b ∉ remB (j + 1) := fun h ↦
          hbnotdrop (List.mem_toFinset.1 (mem_filter.1 h).1)
        have hrem_card : #(remB j) = #(remB (j + 1)) + 1 := by
          rw [hrem_eq, card_insert_of_notMem hbnotrem]
        have hstep_le : ∀ σ', cfg.EarlyState (cfg.blockStart j + (cfg.nbBlock b).length) σ' →
            cfg.expVal σ' (fJ j) ≤
              ((1 - (1 / 2 : ℝ) * stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') *
                (1 - pstar / 2) ^ #(remB (j + 1))) := by
          intro σ' he'
          have he'succ : cfg.EarlyState (cfg.blockStart (j + 1)) σ' := by
            rwa [← cfg.blockStart_succ hj] at he'
          have hsub_dom : H.neighborFinset b ⊆ σ'.dom :=
            cfg.neighbors_subset_dom_of_blockStart_succ hj he'succ
          have hih := ih (j + 1) (by omega) σ' he'succ
          by_cases hvin : v ∈ cfg.cand σ' b
          · have hfactor : cfg.expVal σ' (fJ j) = (1 / 2 : ℝ) * cfg.expVal σ' (fJ (j + 1)) := by
              rw [← cfg.expVal_mul_const]
              refine cfg.expVal_eq_of_neighbors_subset_dom he'succ.1 hsub_dom fun τ hcand ↦ ?_
              have hvin_τ : v ∈ cfg.cand τ b := hcand.symm ▸ hvin
              have hfilt : (remB j).filter (fun u ↦ v ∈ cfg.cand τ u) =
                  insert b ((remB (j + 1)).filter fun u ↦ v ∈ cfg.cand τ u) := by
                simp only [hrem_eq, filter_insert, hvin_τ, ↓reduceIte]
              have hbnotf : b ∉ (remB (j + 1)).filter fun u ↦ v ∈ cfg.cand τ u :=
                fun h ↦ hbnotrem (mem_filter.1 h).1
              simp only [fJ, hfilt, card_insert_of_notMem hbnotf, pow_succ']
            rw [hfactor, stateInd_of_pos hvin]
            linarith
          · have hfactor : cfg.expVal σ' (fJ j) = cfg.expVal σ' (fJ (j + 1)) := by
              refine cfg.expVal_eq_of_neighbors_subset_dom he'succ.1 hsub_dom fun τ hcand ↦ ?_
              have hvin_τ : v ∉ cfg.cand τ b := by rwa [hcand]
              have hfilt : (remB j).filter (fun u ↦ v ∈ cfg.cand τ u) =
                  (remB (j + 1)).filter fun u ↦ v ∈ cfg.cand τ u := by
                simp only [hrem_eq, filter_insert, hvin_τ, ↓reduceIte]
              simp only [fJ, hfilt]
            rw [hfactor, stateInd_of_neg hvin]
            linarith
        have hsurv : pstar ≤ cfg.stepExp (cfg.nbBlock b).length σ
            (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') :=
          cfg.stepExp_nbBlock_start_ge hj he (hcb.symm ▸ hvV) hp₁0 hp₁1 hp₁_le hε₀_le
        calc
          cfg.stepExp (cfg.nbBlock b).length σ (fun σ' ↦ cfg.expVal σ' (fJ j))
              ≤ cfg.stepExp (cfg.nbBlock b).length σ
                (fun σ' ↦ (1 - pstar / 2) ^ #(remB (j + 1)) -
                  ((1 / 2 : ℝ) * (1 - pstar / 2) ^ #(remB (j + 1))) *
                    stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') := by
            refine cfg.stepExp_mono_early he hkm fun σ' he' ↦ ?_
            have h1 := hstep_le σ' he'
            linarith
          _ = (1 - pstar / 2) ^ #(remB (j + 1)) -
                ((1 / 2 : ℝ) * (1 - pstar / 2) ^ #(remB (j + 1))) *
                  cfg.stepExp (cfg.nbBlock b).length σ
                    (fun σ' ↦ stateInd (fun τ ↦ v ∈ cfg.cand τ b) σ') :=
            cfg.stepExp_affine_early he hkm _ _ _
          _ ≤ (1 - pstar / 2) ^ #(remB (j + 1)) -
                ((1 / 2 : ℝ) * (1 - pstar / 2) ^ #(remB (j + 1))) * pstar := by
            have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - pstar / 2) ^ #(remB (j + 1)) :=
              mul_nonneg (by norm_num) (pow_nonneg hbase0 _)
            nlinarith
          _ = (1 - pstar / 2) ^ #(remB j) := by
            rw [hrem_card, pow_succ']; ring
      · have hrem_eq : remB j = remB (j + 1) := by
          ext u
          simp only [remB, hdrop_cons, List.toFinset_cons, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hu, hcu⟩
            · exact absurd hcu hcb
            · exact ⟨hu, hcu⟩
          · rintro ⟨hu, hcu⟩
            exact ⟨Or.inr hu, hcu⟩
        have hf_eq : fJ j = fJ (j + 1) := by ext τ; simp [fJ, hrem_eq]
        rw [hf_eq, hrem_eq]
        calc
          cfg.stepExp (cfg.nbBlock b).length σ (fun σ' ↦ cfg.expVal σ' (fJ (j + 1)))
              ≤ cfg.stepExp (cfg.nbBlock b).length σ
                  (fun _ ↦ (1 - pstar / 2) ^ #(remB (j + 1))) := by
            refine cfg.stepExp_mono_early he hkm fun σ' he' ↦ ?_
            exact ih (j + 1) (by omega) σ' (by rwa [← cfg.blockStart_succ hj] at he')
          _ = (1 - pstar / 2) ^ #(remB (j + 1)) := cfg.stepExp_const_early he hkm _
  have hrem0 : remB 0 = cfg.B0.filter fun b ↦ cfg.c b = i := by
    ext b; simp [remB, cfg.hbList_mem]
  have hf0 : fJ 0 = fun τ ↦
      (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter fun b ↦ v ∈ cfg.cand τ b) := by
    ext τ; simp [fJ, hrem0]
  rw [← hf0, ← hrem0]
  have hS_le : 0 + cfg.sList.length ≤ cfg.sList.length + cfg.nbList.length := by omega
  rw [cfg.expVal_eq_stepExp cfg.earlyState_init hS_le]
  calc
    cfg.stepExp cfg.sList.length cfg.initState (fun σ' ↦ cfg.expVal σ' (fJ 0))
        ≤ cfg.stepExp cfg.sList.length cfg.initState (fun _ ↦ (1 - pstar / 2) ^ #(remB 0)) := by
      refine cfg.stepExp_mono_early cfg.earlyState_init hS_le fun σ' he' ↦ ?_
      exact hind cfg.bList.length 0 (Nat.zero_add _) σ' (by simpa [cfg.blockStart_zero] using he')
    _ = (1 - pstar / 2) ^ #(remB 0) := cfg.stepExp_const_early cfg.earlyState_init hS_le _

/-- Buffer-degree failure event: some cluster `i` and vertex `v ∈ V i` belongs to `cand σ b` for
fewer than `#(B0 ∩ W_i) / K` buffer vertices `b ∈ B0 ∩ W_i`. -/
def bufDegFailEvent (K : ℕ) (σ : EmbedState α β) : Prop :=
  ∃ i : Fin r, ∃ v ∈ cfg.V i,
    #((cfg.B0.filter fun b ↦ cfg.c b = i).filter fun b ↦ v ∈ cfg.cand σ b) <
      #(cfg.B0.filter fun b ↦ cfg.c b = i) / K

theorem card_bufDeg_ge_of_not_bufDegFailEvent {K : ℕ} {σ : EmbedState α β}
    (hnot : ¬ cfg.bufDegFailEvent K σ) {i : Fin r} {v : α} (hvV : v ∈ cfg.V i) :
    #(cfg.B0.filter fun b ↦ cfg.c b = i) / K ≤
      #((cfg.B0.filter fun b ↦ cfg.c b = i).filter fun b ↦ v ∈ cfg.cand σ b) := by
  by_contra hlt
  push Not at hlt
  exact hnot ⟨i, v, hvV, hlt⟩

/-- Union bound for `bufDegFailEvent`: via Markov's inequality on `(1 / 2) ^ deg_B(v)` and
`bernoulli_decay_two_thirds`, `expVal initState (stateInd (bufDegFailEvent K)) < 1 / 2`. -/
theorem expVal_bufDegFail_lt_half {K kmin : ℕ} {p₁ : ℝ}
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ ≤ 1)
    (hp₁_le : p₁ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ -
      (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀ + 2 * cfg.δ₃))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ)
    (hK_ge : 4 ≤ (K : ℝ) * p₁ ^ cfg.Δ)
    (hkmin : ∀ i : Fin r, kmin ≤ #(cfg.B0.filter fun b ↦ cfg.c b = i) / K)
    (hunion : (∑ i : Fin r, (#(cfg.V i) : ℝ)) * (2 / 3 : ℝ) ^ kmin < 1 / 2) :
    cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent K)) < 1 / 2 := by
  let failAt (i : Fin r) (v : α) (τ : EmbedState α β) : Prop :=
    #((cfg.B0.filter fun b ↦ cfg.c b = i).filter fun b ↦ v ∈ cfg.cand τ b) <
      #(cfg.B0.filter fun b ↦ cfg.c b = i) / K
  have hpoint : ∀ τ : EmbedState α β,
      stateInd (cfg.bufDegFailEvent K) τ ≤
        ∑ i : Fin r, ∑ v ∈ cfg.V i, stateInd (failAt i v) τ := by
    intro τ
    by_cases hf : cfg.bufDegFailEvent K τ
    · rw [stateInd_of_pos hf]
      rcases hf with ⟨i, v, hvV, hlt⟩
      have h1 : stateInd (failAt i v) τ = 1 := stateInd_of_pos hlt
      calc
        (1 : ℝ) = stateInd (failAt i v) τ := h1.symm
        _ ≤ ∑ v' ∈ cfg.V i, stateInd (failAt i v') τ :=
          single_le_sum (fun _ _ ↦ stateInd_nonneg _ _) hvV
        _ ≤ ∑ i' : Fin r, ∑ v' ∈ cfg.V i', stateInd (failAt i' v') τ :=
          single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ stateInd_nonneg _ _) (mem_univ i)
    · rw [stateInd_of_neg hf]
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ stateInd_nonneg _ _
  have hle_sum : cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent K)) ≤
      ∑ i : Fin r, ∑ v ∈ cfg.V i, cfg.expVal cfg.initState (stateInd (failAt i v)) := by
    calc
      cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent K))
          ≤ cfg.expVal cfg.initState (fun τ ↦
              ∑ i : Fin r, ∑ v ∈ cfg.V i, stateInd (failAt i v) τ) :=
        cfg.expVal_mono _ hpoint
      _ = ∑ i : Fin r, ∑ v ∈ cfg.V i, cfg.expVal cfg.initState (stateInd (failAt i v)) := by
        rw [cfg.expVal_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [cfg.expVal_sum]
  have hdecay : 2 * (1 - p₁ ^ cfg.Δ / 2) ^ K ≤ 2 / 3 := by
    have hpstar1 : p₁ ^ cfg.Δ ≤ 1 := pow_le_one₀ hp₁0.le hp₁1
    exact bernoulli_decay_two_thirds (div_pos (pow_pos hp₁0 _) (by norm_num))
      (by linarith) (by linarith)
  have hpair : ∀ i : Fin r, ∀ v ∈ cfg.V i,
      cfg.expVal cfg.initState (stateInd (failAt i v)) ≤ (2 / 3 : ℝ) ^ kmin := by
    intro i v hvV
    set mi := #(cfg.B0.filter fun b ↦ cfg.c b = i)
    set ki := mi / K
    have hmarkov : ∀ τ : EmbedState α β,
        stateInd (failAt i v) τ ≤
          (2 : ℝ) ^ ki * (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter
            fun b ↦ v ∈ cfg.cand τ b) := by
      intro τ
      by_cases hf : failAt i v τ
      · rw [stateInd_of_pos hf]
        have hpow : (1 / 2 : ℝ) ^ ki ≤
            (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter
              fun b ↦ v ∈ cfg.cand τ b) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hf)
        have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ki)
        have hone : (2 : ℝ) ^ ki * (1 / 2 : ℝ) ^ ki = 1 := by
          rw [← mul_pow]; norm_num
        linarith
      · rw [stateInd_of_neg hf]
        positivity
    have hmom := cfg.expVal_pow_half_bufDeg_le hvV hp₁0.le hp₁1 hp₁_le hε₀_le
    have hbase0 : 0 ≤ 1 - p₁ ^ cfg.Δ / 2 := by
      have : p₁ ^ cfg.Δ ≤ 1 := pow_le_one₀ hp₁0.le hp₁1
      linarith
    have hbase1 : 1 - p₁ ^ cfg.Δ / 2 ≤ 1 := by
      have : 0 ≤ p₁ ^ cfg.Δ := pow_nonneg hp₁0.le _
      linarith
    have hdiv_le : K * ki ≤ mi := Nat.mul_div_le mi K
    calc
      cfg.expVal cfg.initState (stateInd (failAt i v))
          ≤ cfg.expVal cfg.initState (fun τ ↦
              (2 : ℝ) ^ ki * (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter
                fun b ↦ v ∈ cfg.cand τ b)) := cfg.expVal_mono _ hmarkov
      _ = (2 : ℝ) ^ ki * cfg.expVal cfg.initState (fun τ ↦
            (1 / 2 : ℝ) ^ #((cfg.B0.filter fun b ↦ cfg.c b = i).filter
              fun b ↦ v ∈ cfg.cand τ b)) := cfg.expVal_mul_const _ _ _
      _ ≤ (2 : ℝ) ^ ki * (1 - p₁ ^ cfg.Δ / 2) ^ mi :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
      _ ≤ (2 : ℝ) ^ ki * (1 - p₁ ^ cfg.Δ / 2) ^ (K * ki) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hbase0 hbase1 hdiv_le) (by positivity)
      _ = (2 * (1 - p₁ ^ cfg.Δ / 2) ^ K) ^ ki := by rw [pow_mul, ← mul_pow]
      _ ≤ (2 / 3 : ℝ) ^ ki :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hbase0 _)) hdecay ki
      _ ≤ (2 / 3 : ℝ) ^ kmin :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hkmin i)
  have hsum_le :
      ∑ i : Fin r, ∑ v ∈ cfg.V i, cfg.expVal cfg.initState (stateInd (failAt i v)) ≤
        (∑ i : Fin r, (#(cfg.V i) : ℝ)) * (2 / 3 : ℝ) ^ kmin := by
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    calc
      ∑ v ∈ cfg.V i, cfg.expVal cfg.initState (stateInd (failAt i v))
          ≤ ∑ _v ∈ cfg.V i, (2 / 3 : ℝ) ^ kmin := sum_le_sum fun v hv ↦ hpair i v hv
      _ = (#(cfg.V i) : ℝ) * (2 / 3 : ℝ) ^ kmin := by rw [sum_const, nsmul_eq_mul]
  exact hle_sum.trans_lt (hsum_le.trans_lt hunion)

/-- Deterministic prefix stepping + first-moment extraction: if `badEvent x` and `bufDegFailEvent K`
each have expectation `< 1 / 2`, then there exists a halted state satisfying `EmbedInv`,
`PostSInv`, `¬ badEvent x`, and `¬ bufDegFailEvent K`. -/
theorem exists_good_halted_state {x K : ℕ}
    (hbad : cfg.expVal cfg.initState (stateInd (cfg.badEvent x)) < 1 / 2)
    (hbuf : cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent K)) < 1 / 2) :
    ∃ σ : EmbedState α β, cfg.EmbedInv σ ∧ cfg.PostSInv σ ∧ cfg.isHalted σ ∧
      ¬ cfg.badEvent x σ ∧ ¬ cfg.bufDegFailEvent K σ := by
  let f : EmbedState α β → ℝ :=
    fun τ ↦ stateInd (cfg.badEvent x) τ + stateInd (cfg.bufDegFailEvent K) τ
  have hf_lt : cfg.expVal cfg.initState f < 1 := by
    have h1 : cfg.expVal cfg.initState f =
        cfg.expVal cfg.initState (stateInd (cfg.badEvent x)) +
        cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent K)) :=
      cfg.expVal_add _ _ _
    linarith
  have hreach_S : ∀ k ≤ cfg.sList.length,
      ∃ σ : EmbedState α β, cfg.EarlyState k σ ∧ cfg.expVal σ f < 1 := by
    intro k hk
    induction k with
    | zero => exact ⟨cfg.initState, cfg.earlyState_init, hf_lt⟩
    | succ k ih =>
      obtain ⟨σ, he, hlt⟩ := ih (by omega)
      have hk_early : k < cfg.sList.length + cfg.nbList.length := by omega
      have hnot := cfg.not_isHalted_of_earlyState he hk_early
      rw [cfg.expVal_of_not_halted he.1 hnot] at hlt
      have hne := cfg.goodChoices_nonempty he.1 hnot
      have hpos : (0 : ℝ) < (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) :=
        Nat.cast_pos.2 hne.card_pos
      have hsum_lt : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f <
          ∑ _x ∈ cfg.goodChoices σ (cfg.nextVertex σ), (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact (div_lt_iff₀ hpos).1 hlt
      obtain ⟨x, hx, hxlt⟩ := exists_lt_of_sum_lt hsum_lt
      exact ⟨cfg.step σ x, cfg.earlyState_step he hk_early hx, hxlt⟩
  obtain ⟨σS, heS, hltS⟩ := hreach_S cfg.sList.length le_rfl
  have hpostS : cfg.PostSInv σS := cfg.postSInv_of_prefix heS.2.1 heS.2.2 le_rfl
  obtain ⟨σ', hinv', hpost', hhalt', hlt'⟩ :=
    cfg.exists_halted_of_expVal_lt_inv heS.1 hpostS
      (fun τ a hinv hnot _ hpost ↦ cfg.postSInv_step hinv hnot hpost) hltS
  have hnbad : ¬ cfg.badEvent x σ' := by
    intro hb
    have h1 : stateInd (cfg.badEvent x) σ' = 1 := stateInd_of_pos hb
    have h2 : 0 ≤ stateInd (cfg.bufDegFailEvent K) σ' := stateInd_nonneg _ _
    dsimp only [f] at hlt'
    linarith
  have hnbuf : ¬ cfg.bufDegFailEvent K σ' := by
    intro hb
    have h1 : 0 ≤ stateInd (cfg.badEvent x) σ' := stateInd_nonneg _ _
    have h2 : stateInd (cfg.bufDegFailEvent K) σ' = 1 := stateInd_of_pos hb
    dsimp only [f] at hlt'
    linarith
  exact ⟨σ', hinv', hpost', hhalt', hnbad, hnbuf⟩

end BlowUpCfg

end SimpleGraph
