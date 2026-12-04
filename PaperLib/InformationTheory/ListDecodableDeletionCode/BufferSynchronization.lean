module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.ListDecodableDeletionCode.BufferWindows
public import PaperLib.InformationTheory.ListDecodableDeletionCode.ListRecovery

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Buffer Synchronization for High-Rate Binary Deletion Codes

This file develops the two-stage zero-buffer synchronization decoder and concatenated Reed–Solomon
outer / window-dense binary inner code construction achieving rate `1 - O(√ε log₂(1 / ε))` against
an `ε` fraction of worst-case binary deletions:

* `TauCeti.bufferConcatCandidates` and `TauCeti.bufferConcatDecode`: segments a received binary
  word via `TauCeti.bufferWindows B_min y`, decodes each window against the inner code, prunes
  coordinate conflicts via `TauCeti.pruneIndexPairs`, and applies Reed–Solomon errors-and-erasures
  decoding via `TauCeti.rsDecodeErrorsErasures`.
* `TauCeti.length_bufferWindows_sandwich` and `TauCeti.card_incorrect_bufferWindows_le`: proves
  that under an `ε` deletion fraction (`B = ⌈40 * √ε * m⌉₊`, `B_min = ⌈20 * √ε * m⌉₊`,
  `w_len = ⌊10 * √ε * m⌋₊`, `d = ⌈w_len / 10⌉₊`), the number of decoding windows lies in
  `[(1 - 2 * √ε) * n, (1 + 2 * √ε) * n]` and at most `4 * √ε * n` windows fail to decode to a true
  labeled outer symbol.
* `TauCeti.bufferConcatDecode_eq_some` and `TauCeti.isFracDeletionCode_zeroBufferedFinset`: proves
  exact unique recovery whenever the outer Reed–Solomon code satisfies
  `(k : ℝ) + 5 * √ε * n ≤ n` (in particular for `k = ⌈(1 - 24 * √ε) * n⌉₊`).
* `TauCeti.qaryEntropyBase_two_le`: elementary upper bound
  `Real.qaryEntropyBase 2 δ ≤ δ * Real.logb 2 (1 / δ) + 2 * δ` for `δ ∈ (0, 1)`.
-/

@[expose] public section

open scoped List

namespace TauCeti

/-! ### Buffer-Window Candidate Extraction and Two-Stage Decoder -/

/-- Candidate `(index, value)` pairs recovered by decoding each window in `bufferWindows B_min y`
against the inner code `Finset.univ.image Ein`. -/
noncomputable def bufferConcatCandidates {β : Type*} [Fintype β]
    {n m : ℕ} (B_min : ℕ) (Ein : Fin n × β → Fin m → Bool) (y : List Bool) :
    Set (Fin n × β) :=
  {p : Fin n × β | ∃ win ∈ bufferWindows B_min y,
    finsetDecodeDeletion (Finset.univ.image Ein) win = some (Ein p)}

/-- Unfolding characterization of `bufferConcatCandidates`. -/
theorem bufferConcatCandidates_def {β : Type*} [Fintype β]
    {n m : ℕ} (B_min : ℕ) (Ein : Fin n × β → Fin m → Bool) (y : List Bool) :
    bufferConcatCandidates B_min Ein y =
      {p : Fin n × β | ∃ win ∈ bufferWindows B_min y,
        finsetDecodeDeletion (Finset.univ.image Ein) win = some (Ein p)} := rfl

/-- Full two-stage zero-buffer + Reed–Solomon decoder for `zeroBufferedFinset`. -/
noncomputable def bufferConcatDecode {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} (B_min : ℕ) (α : Fin n → F) (k : ℕ)
    (Ein : Fin n × F → Fin m → Bool) (y : List Bool) : Option (Fin n → F) :=
  rsDecodeErrorsErasures α k (pruneIndexPairs (bufferConcatCandidates B_min Ein y))

/-- Unfolding characterization of `bufferConcatDecode`. -/
theorem bufferConcatDecode_def {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} (B_min : ℕ) (α : Fin n → F) (k : ℕ)
    (Ein : Fin n × F → Fin m → Bool) (y : List Bool) :
    bufferConcatDecode B_min α k Ein y =
      rsDecodeErrorsErasures α k (pruneIndexPairs (bufferConcatCandidates B_min Ein y)) := rfl

/-! ### Window-Density Counting and Coordinate Helpers -/

private lemma card_ones_in_window_ge {m w_len d start : ℕ} {u : Fin m → Bool}
    (hu : IsWindowDenseWord w_len d u) (hsw : start + w_len ≤ m) :
    d ≤ (Finset.univ.filter fun j : Fin m ↦
      start ≤ j.1 ∧ j.1 < start + w_len ∧ u j = true).card := by
  have hd := ((isWindowDenseWord_def w_len d u).mp hu).2 start hsw
  let f : Fin w_len → Fin m := fun j ↦ ⟨start + j.1, by omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [f] at hv; omega)
  let Src := Finset.univ.filter fun j : Fin w_len ↦ u ⟨start + j.1, by omega⟩ = true
  have hsub : Src.image f ⊆ Finset.univ.filter fun j : Fin m ↦
      start ≤ j.1 ∧ j.1 < start + w_len ∧ u j = true := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have huj : u ⟨start + j.1, by omega⟩ = true := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    exact ⟨by omega, by omega, huj⟩
  calc
    d ≤ Src.card := hd
    _ = (Src.image f).card := (Finset.card_image_of_injective Src hf_inj).symm
    _ ≤ (Finset.univ.filter fun j : Fin m ↦
          start ≤ j.1 ∧ j.1 < start + w_len ∧ u j = true).card := Finset.card_le_card hsub

private lemma card_ones_in_two_windows_ge {m w_len d start : ℕ} {u : Fin m → Bool}
    (hu : IsWindowDenseWord w_len d u) (hsw : start + 2 * w_len ≤ m) :
    2 * d ≤ (Finset.univ.filter fun j : Fin m ↦
      start ≤ j.1 ∧ j.1 < start + 2 * w_len ∧ u j = true).card := by
  let S₁ := Finset.univ.filter fun j : Fin m ↦
    start ≤ j.1 ∧ j.1 < start + w_len ∧ u j = true
  let S₂ := Finset.univ.filter fun j : Fin m ↦
    start + w_len ≤ j.1 ∧ j.1 < start + w_len + w_len ∧ u j = true
  have h1 : d ≤ S₁.card := card_ones_in_window_ge hu (by omega)
  have h2 : d ≤ S₂.card := card_ones_in_window_ge hu (by omega)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have ha := (Finset.mem_filter.mp hj₁).2
    have hb := (Finset.mem_filter.mp hj₂).2
    omega
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter fun j : Fin m ↦
      start ≤ j.1 ∧ j.1 < start + 2 * w_len ∧ u j = true := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · have ha := (Finset.mem_filter.mp hj₁).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha.1, by omega, ha.2.2⟩
    · have hb := (Finset.mem_filter.mp hj₂).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, by omega, hb.2.2⟩
  calc
    2 * d = d + d := Nat.two_mul d
    _ ≤ S₁.card + S₂.card := Nat.add_le_add h1 h2
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ.filter fun j : Fin m ↦
          start ≤ j.1 ∧ j.1 < start + 2 * w_len ∧ u j = true).card := Finset.card_le_card hsub

private lemma true_coord_in_codeword {n m B : ℕ} {w : Fin n → Fin m → Bool}
    {idx : Fin (n * m + (n - 1) * B)} (htrue : zeroBufferedWord B w idx = true) :
    idx.1 % (m + B) < m ∧ idx.1 / (m + B) < n := by
  by_contra hnot
  rw [zeroBufferedWord_def] at htrue
  dsimp only at htrue
  by_cases hrem : idx.1 % (m + B) < m
  · exact hnot ⟨hrem, div_lt_of_buffered_idx idx.2 hrem⟩
  · rw [dite_eq_right_of_eq_false (eq_false hrem)] at htrue
    exact Bool.false_ne_true htrue

private lemma strictMono_step_add {T N : ℕ} {φ : Fin T → Fin N} (hφ : StrictMono φ)
    (a : Fin T) :
    ∀ k (hk : a.1 + k < T), (φ a).1 + k ≤ (φ ⟨a.1 + k, hk⟩).1
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := strictMono_step_add hφ a k (by omega)
    have hlt := hφ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (a.1 + k)) :
      (⟨a.1 + k, by omega⟩ : Fin T) < ⟨a.1 + (k + 1), hk⟩)
    change (φ ⟨a.1 + k, _⟩).1 < (φ ⟨a.1 + (k + 1), hk⟩).1 at hlt
    omega

private lemma strictMono_nat_diff {T N : ℕ} {φ : Fin T → Fin N} (hφ : StrictMono φ)
    {a b : Fin T} (hab : a.1 ≤ b.1) :
    b.1 - a.1 ≤ (φ b).1 - (φ a).1 := by
  obtain ⟨k, heq_b⟩ : ∃ k, b.1 = a.1 + k := ⟨b.1 - a.1, by omega⟩
  have hs := strictMono_step_add hφ a k (heq_b ▸ b.2)
  have hbfin : (⟨a.1 + k, heq_b ▸ b.2⟩ : Fin T) = b := Fin.ext heq_b.symm
  rw [hbfin] at hs; omega

/-! ### Window-Count Upper Bound via Same-Block False Gaps -/

private lemma same_block_gap_del_ge {n m B B_min w_len d : ℕ}
    (hw_ge : 2 * w_len ≤ B_min) {w : Fin n → Fin m → Bool}
    (hwd : ∀ i : Fin n, IsWindowDenseWord w_len d (w i))
    {y : List Bool} {φ : Fin y.length → Fin (n * m + (n - 1) * B)}
    (hφ_mono : StrictMono φ) (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t))
    {k : ℕ} (hk : k + 1 < (bufferWindowBounds B_min y).length)
    (tL tR : Fin y.length)
    (htL : tL.1 = (bufferWindowBounds B_min y)[k].2)
    (htR : tR.1 = (bufferWindowBounds B_min y)[k + 1].1)
    (i : Fin n)
    (hblkL : (φ tL).1 / (m + B) = i.1) (hblkR : (φ tR).1 / (m + B) = i.1) :
    let Del := (Finset.univ : Finset (Fin (n * m + (n - 1) * B))) \ Finset.univ.image φ
    2 * d ≤ (Del.filter fun idx ↦ (φ tL).1 < idx.1 ∧ idx.1 < (φ tR).1).card := by
  intro Del
  have hpw := pairwise_lt_onesPositions y
  have hpL_on : tL.1 ∈ onesPositions y := by
    rw [htL]
    exact (mem_bounds_of_mem_groupOnesIntoWindows hpw
      (List.getElem_mem (Nat.lt_of_succ_lt hk))).2.2
  have hpR_on : tR.1 ∈ onesPositions y := by
    rw [htR]
    exact (mem_bounds_of_mem_groupOnesIntoWindows hpw (List.getElem_mem hk)).2.1
  have htrueL : zeroBufferedWord B w (φ tL) = true := by
    rcases mem_onesPositions_iff.mp hpL_on with ⟨hlt, hy_p⟩
    rw [getElem_of_eq_ofFn hy_eq tL.1 hlt] at hy_p
    have hf : (⟨tL.1, hlt⟩ : Fin y.length) = tL := Fin.ext rfl
    rwa [hf] at hy_p
  have htrueR : zeroBufferedWord B w (φ tR) = true := by
    rcases mem_onesPositions_iff.mp hpR_on with ⟨hlt, hy_p⟩
    rw [getElem_of_eq_ofFn hy_eq tR.1 hlt] at hy_p
    have hf : (⟨tR.1, hlt⟩ : Fin y.length) = tR := Fin.ext rfl
    rwa [hf] at hy_p
  have hremL : (φ tL).1 % (m + B) < m := (true_coord_in_codeword htrueL).1
  have hremR : (φ tR).1 % (m + B) < m := (true_coord_in_codeword htrueR).1
  let jL := (φ tL).1 % (m + B)
  let jR := (φ tR).1 % (m + B)
  have hvalL : (φ tL).1 = i.1 * (m + B) + jL := by
    have hd := Nat.div_add_mod (φ tL).1 (m + B)
    rw [hblkL, Nat.mul_comm (m + B) i.1] at hd; exact hd.symm
  have hvalR : (φ tR).1 = i.1 * (m + B) + jR := by
    have hd := Nat.div_add_mod (φ tR).1 (m + B)
    rw [hblkR, Nat.mul_comm (m + B) i.1] at hd; exact hd.symm
  have hgap_fb := false_between_bufferWindowBounds B_min y hk
  have htL_lt_R : tL.1 + B_min < tR.1 := by rw [htL, htR]; exact hgap_fb.1
  have hphi_diff := strictMono_nat_diff hφ_mono (a := tL) (b := tR) (by omega)
  have hj_span : (jL + 1) + 2 * w_len ≤ jR := by omega
  have h2d := card_ones_in_two_windows_ge (hwd i) (start := jL + 1) (by omega)
  let emb : Fin m → Fin (n * m + (n - 1) * B) :=
    fun j ↦ ⟨i.1 * (m + B) + j.1, codeword_idx_lt i j⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  let OnesWin := Finset.univ.filter fun j : Fin m ↦
    jL + 1 ≤ j.1 ∧ j.1 < (jL + 1) + 2 * w_len ∧ w i j = true
  have hsub_gap : OnesWin.image emb ⊆
      Del.filter fun idx ↦ (φ tL).1 < idx.1 ∧ idx.1 < (φ tR).1 := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨_, hj_lo, hj_hi, hw_true⟩
    have hlo_idx : (φ tL).1 < (emb j).1 := by dsimp [emb]; omega
    have hhi_idx : (emb j).1 < (φ tR).1 := by dsimp [emb]; omega
    have hnot_surv : emb j ∉ Finset.univ.image φ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, hphi_t⟩
      have ht_gt : (bufferWindowBounds B_min y)[k].2 < t.1 := by
        rw [← htL]; by_contra hle
        have hp_le := hφ_mono.monotone (show t ≤ tL from Nat.not_lt.mp hle)
        rw [hphi_t] at hp_le; omega
      have ht_lt : t.1 < (bufferWindowBounds B_min y)[k + 1].1 := by
        rw [← htR]; by_contra hge
        have hp_ge := hφ_mono.monotone (show tR ≤ t from Nat.not_lt.mp hge)
        rw [hphi_t] at hp_ge; omega
      rcases hgap_fb.2 t.1 ht_gt ht_lt with ⟨ht_len, hy_false⟩
      rw [getElem_of_eq_ofFn hy_eq t.1 ht_len] at hy_false
      have htf : (⟨t.1, ht_len⟩ : Fin y.length) = t := Fin.ext rfl
      rw [htf, hphi_t] at hy_false
      dsimp [emb] at hy_false
      rw [zeroBufferedWord_codeword B w i j, hw_true] at hy_false
      exact Bool.noConfusion hy_false
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_surv⟩,
      hlo_idx, hhi_idx⟩
  calc
    2 * d ≤ OnesWin.card := h2d
    _ = (OnesWin.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ (Del.filter fun idx ↦ (φ tL).1 < idx.1 ∧ idx.1 < (φ tR).1).card :=
          Finset.card_le_card hsub_gap

private lemma length_bufferWindows_sub_mul_le {n m B B_min w_len d : ℕ}
    (hw_ge : 2 * w_len ≤ B_min)
    {w : Fin n → Fin m → Bool} (hwd : ∀ i : Fin n, IsWindowDenseWord w_len d (w i))
    {y : List Bool} {φ : Fin y.length → Fin (n * m + (n - 1) * B)}
    (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t)) :
    ((bufferWindows B_min y).length - n) * (2 * d) ≤
      ((Finset.univ : Finset (Fin (n * m + (n - 1) * B))) \ Finset.univ.image φ).card := by
  rw [length_bufferWindows]
  let ws := bufferWindowBounds B_min y
  change (ws.length - n) * (2 * d) ≤ _
  by_cases hle_n : ws.length ≤ n
  · rw [Nat.sub_eq_zero_of_le hle_n, zero_mul]; exact Nat.zero_le _
  · have hgt_n : n < ws.length := Nat.lt_of_not_ge hle_n
    have hpw := pairwise_lt_onesPositions y
    have hbnd : ∀ ab ∈ ws, ab.1 ≤ ab.2 :=
      fun ab hab ↦ (mem_bounds_of_mem_groupOnesIntoWindows hpw hab).1
    have hch : List.IsChain (fun u v : ℕ × ℕ ↦ u.2 + B_min < v.1) ws :=
      isChain_gap_groupOnesIntoWindows (B_min := B_min) hpw
    have hp_lt : ∀ p ∈ onesPositions y, p < y.length :=
      fun _ hp ↦ (mem_onesPositions_iff.mp hp).1
    have hn_pos : 1 ≤ n := by
      have hw0_lt : 0 < ws.length := Nat.lt_of_le_of_lt (Nat.zero_le n) hgt_n
      have hp0_on : ws[0].1 ∈ onesPositions y :=
        (mem_bounds_of_mem_groupOnesIntoWindows hpw (List.getElem_mem hw0_lt)).2.1
      rcases mem_onesPositions_iff.mp hp0_on with ⟨hlt0, hy0⟩
      rw [getElem_of_eq_ofFn hy_eq _ hlt0] at hy0
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (true_coord_in_codeword hy0).2)
    let endR (r : Fin (ws.length - 1)) : Fin y.length :=
      ⟨ws[r.1]'(by have := r.2; omega) |>.2, hp_lt _ (mem_bounds_of_mem_groupOnesIntoWindows hpw
        (show ws[r.1]'(by have := r.2; omega) ∈ groupOnesIntoWindows B_min (onesPositions y) from
          List.getElem_mem (l := ws) (by have := r.2; omega))).2.2⟩
    let begNext (r : Fin (ws.length - 1)) : Fin y.length :=
      ⟨ws[r.1 + 1]'(by have := r.2; omega) |>.1, hp_lt _ (mem_bounds_of_mem_groupOnesIntoWindows hpw
        (show ws[r.1 + 1]'(by have := r.2; omega) ∈
            groupOnesIntoWindows B_min (onesPositions y) from
          List.getElem_mem (l := ws) (by have := r.2; omega))).2.1⟩
    have hnext_le_end : ∀ a b : Fin (ws.length - 1), a < b → begNext a ≤ endR b := by
      intro a b hab
      change (begNext a).1 ≤ (endR b).1
      dsimp only [begNext, endR]
      rcases eq_or_lt_of_le (show a.1 + 1 ≤ b.1 from hab) with heq | hlt_ab
      · have hb_le := hbnd (ws[b.1]'(by have := b.2; omega))
          (List.getElem_mem (l := ws) (by have := b.2; omega))
        have hget : (ws[a.1 + 1]'(by have := a.2; omega)).1 =
            (ws[b.1]'(by have := b.2; omega)).1 := by simp only [heq]
        omega
      · have hgap := chain_window_lt_of_lt hbnd hch (by have := a.2; omega)
          (by have := b.2; omega) hlt_ab
        have ha1_le := hbnd (ws[a.1 + 1]'(by have := a.2; omega))
          (List.getElem_mem (l := ws) (by have := a.2; omega))
        have hb_le := hbnd (ws[b.1]'(by have := b.2; omega))
          (List.getElem_mem (l := ws) (by have := b.2; omega))
        omega
    let blkL (r : Fin (ws.length - 1)) : ℕ := (φ (endR r)).1 / (m + B)
    let blkR (r : Fin (ws.length - 1)) : ℕ := (φ (begNext r)).1 / (m + B)
    have hblkR_lt_n : ∀ r : Fin (ws.length - 1), blkR r < n := fun r ↦ by
      have hp_on := (mem_bounds_of_mem_groupOnesIntoWindows hpw
        (show ws[r.1 + 1]'(by have := r.2; omega) ∈
            groupOnesIntoWindows B_min (onesPositions y) from
          List.getElem_mem (l := ws) (by have := r.2; omega))).2.1
      rcases mem_onesPositions_iff.mp hp_on with ⟨hlt, hy_p⟩
      rw [getElem_of_eq_ofFn hy_eq _ hlt] at hy_p
      exact (true_coord_in_codeword hy_p).2
    have hblkL_le_R : ∀ r : Fin (ws.length - 1), blkL r ≤ blkR r := fun r ↦ by
      have hr1_lt : r.1 + 1 < (bufferWindowBounds B_min y).length := by
        change r.1 + 1 < ws.length; have := r.2; omega
      have hgap := (false_between_bufferWindowBounds B_min y (k := r.1) hr1_lt).1
      have hlt_phi : (φ (endR r)).1 < (φ (begNext r)).1 :=
        hφ_mono (show endR r < begNext r from by
          change (endR r).1 < (begNext r).1; dsimp [endR, begNext, ws]; omega)
      exact Nat.div_le_div_right hlt_phi.le
    let DiffBlk : Finset (Fin (ws.length - 1)) := Finset.univ.filter fun r ↦ blkL r < blkR r
    let SameBlk : Finset (Fin (ws.length - 1)) := Finset.univ.filter fun r ↦ ¬ blkL r < blkR r
    have hDiff_card : DiffBlk.card ≤ n - 1 := by
      have hinj : Set.InjOn blkL (DiffBlk : Set (Fin (ws.length - 1))) := by
        intro r₁ hr₁ r₂ hr₂ hfeq
        by_contra hne
        have hstep_div : ∀ a b : Fin (ws.length - 1), a < b → blkR a ≤ blkL b := fun a b hab ↦
          Nat.div_le_div_right (hφ_mono.monotone (hnext_le_end a b hab))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := hstep_div r₁ r₂ hlt; omega
        · have h1 := (Finset.mem_filter.mp hr₂).2; have h2 := hstep_div r₂ r₁ hgt; omega
      have himg_sub : DiffBlk.image blkL ⊆ Finset.range (n - 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        have h1 := (Finset.mem_filter.mp hr).2; have h2 := hblkR_lt_n r
        exact Finset.mem_range.mpr (by omega)
      calc
        DiffBlk.card = (DiffBlk.image blkL).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card himg_sub
        _ = n - 1 := Finset.card_range _
    have hSame_card : ws.length - n ≤ SameBlk.card := by
      have htot : DiffBlk.card + SameBlk.card = ws.length - 1 := by
        simpa [DiffBlk, SameBlk, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (ws.length - 1))))
            (fun r ↦ blkL r < blkR r)
      omega
    let Del := (Finset.univ : Finset (Fin (n * m + (n - 1) * B))) \ Finset.univ.image φ
    let GapDel (r : Fin (ws.length - 1)) :=
      Del.filter fun idx ↦ (φ (endR r)).1 < idx.1 ∧ idx.1 < (φ (begNext r)).1
    have hGap_disj : Set.PairwiseDisjoint (SameBlk : Set (Fin (ws.length - 1))) GapDel := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, GapDel, Finset.mem_filter]
      rintro idx ⟨_, hlo₁, hhi₁⟩ ⟨_, hlo₂, hhi₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hφ_mono.monotone (hnext_le_end r₁ r₂ hlt); omega
      · have hp := hφ_mono.monotone (hnext_le_end r₂ r₁ hgt); omega
    have hGap_ge : ∀ r ∈ SameBlk, 2 * d ≤ (GapDel r).card := fun r hr ↦ by
      have heq_blk : blkL r = blkR r := le_antisymm (hblkL_le_R r)
        (Nat.not_lt.mp (Finset.mem_filter.mp hr).2)
      have hr1_lt : r.1 + 1 < (bufferWindowBounds B_min y).length := by
        change r.1 + 1 < ws.length; have := r.2; omega
      exact same_block_gap_del_ge hw_ge hwd hφ_mono hy_eq hr1_lt
        (endR r) (begNext r) rfl rfl ⟨blkL r, heq_blk ▸ hblkR_lt_n r⟩ rfl heq_blk.symm
    have hbi_sub : SameBlk.biUnion GapDel ⊆ Del := fun idx hidx ↦ by
      rcases Finset.mem_biUnion.mp hidx with ⟨r, _, hg⟩
      exact (Finset.mem_filter.mp hg).1
    calc
      (ws.length - n) * (2 * d)
        ≤ SameBlk.card * (2 * d) := Nat.mul_le_mul_right _ hSame_card
      _ = ∑ _r ∈ SameBlk, 2 * d := by simp
      _ ≤ ∑ r ∈ SameBlk, (GapDel r).card := Finset.sum_le_sum hGap_ge
      _ = (SameBlk.biUnion GapDel).card := (Finset.card_biUnion hGap_disj).symm
      _ ≤ Del.card := Finset.card_le_card hbi_sub

/-! ### Clean Outer Blocks and Exact Window Isolation -/

private def cwCoordSet {n m : ℕ} (B : ℕ) (i : Fin n) :
    Finset (Fin (n * m + (n - 1) * B)) :=
  Finset.univ.filter fun idx ↦ i.1 * (m + B) ≤ idx.1 ∧ idx.1 < i.1 * (m + B) + m

private def bufCoordSet {n m : ℕ} (B : ℕ) (b : Fin (n - 1)) :
    Finset (Fin (n * m + (n - 1) * B)) :=
  Finset.univ.filter fun idx ↦ b.1 * (m + B) + m ≤ idx.1 ∧ idx.1 < (b.1 + 1) * (m + B)

private lemma card_bufCoordSet {n m B : ℕ} (b : Fin (n - 1)) :
    (bufCoordSet (m := m) B b).card = B := by
  have hb_lt : b.1 + 1 < n := by omega
  let emb : Fin B → Fin (n * m + (n - 1) * B) :=
    fun s ↦ ⟨b.1 * (m + B) + m + s.1, buffer_idx_lt hb_lt s.2⟩
  have hinj : Function.Injective emb := fun s₁ s₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  have hbij : bufCoordSet (m := m) B b = Finset.univ.image emb := by
    ext idx
    simp only [bufCoordSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨idx.1 - (b.1 * (m + B) + m), by
      have : (b.1 + 1) * (m + B) = b.1 * (m + B) + m + B := by ring
      omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
    rintro ⟨s, rfl⟩
    dsimp only
    exact ⟨by omega, by have := s.2; linarith [show (b.1 + 1) * (m + B) =
      b.1 * (m + B) + m + B by ring]⟩
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma clean_block_surv_window {n m B w_len d : ℕ}
    {w : Fin n → Fin m → Bool} (hwd : ∀ i : Fin n, IsWindowDenseWord w_len d (w i))
    {y : List Bool} {φ : Fin y.length → Fin (n * m + (n - 1) * B)}
    (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t))
    (i : Fin n) (hcw_del : (cwCoordSet B i \ Finset.univ.image φ).card < d)
    {start : ℕ} (hsw : start + w_len ≤ m) :
    ∃ t : Fin y.length,
      i.1 * (m + B) + start ≤ (φ t).1 ∧
      (φ t).1 < i.1 * (m + B) + start + w_len ∧
      t.1 ∈ onesPositions y := by
  let emb : Fin m → Fin (n * m + (n - 1) * B) :=
    fun j ↦ ⟨i.1 * (m + B) + j.1, codeword_idx_lt i j⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  let OnesW := Finset.univ.filter fun j : Fin m ↦
    start ≤ j.1 ∧ j.1 < start + w_len ∧ w i j = true
  have hcardW : d ≤ (OnesW.image emb).card := by
    rw [Finset.card_image_of_injective _ hemb_inj]
    exact card_ones_in_window_ge (hwd i) hsw
  have hnot_sub : ¬ OnesW.image emb ⊆ cwCoordSet B i \ Finset.univ.image φ :=
    fun hsub ↦ not_lt_of_ge (hcardW.trans (Finset.card_le_card hsub)) hcw_del
  rcases Finset.not_subset.mp hnot_sub with ⟨idx, hidx_mem, hidx_not⟩
  rcases Finset.mem_image.mp hidx_mem with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hj_lo, hj_hi, hw_true⟩
  have hin_cw : emb j ∈ cwCoordSet B i := by
    simp only [cwCoordSet, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    exact ⟨by omega, by have := j.2; omega⟩
  have hin_surv : emb j ∈ Finset.univ.image φ := by
    by_contra hns; exact hidx_not (Finset.mem_sdiff.mpr ⟨hin_cw, hns⟩)
  rcases Finset.mem_image.mp hin_surv with ⟨t, _, hphi_t⟩
  have ht_ones : t.1 ∈ onesPositions y := by
    refine mem_onesPositions_iff.mpr ⟨t.2, ?_⟩
    rw [getElem_of_eq_ofFn hy_eq t.1 t.2]
    have htf : (⟨t.1, t.2⟩ : Fin y.length) = t := Fin.ext rfl
    rw [htf, hphi_t]; exact (zeroBufferedWord_codeword B w i j).trans hw_true
  exact ⟨t, by rw [hphi_t]; dsimp [emb]; omega, by rw [hphi_t]; dsimp [emb]; omega, ht_ones⟩

private lemma clean_block_left_right_gaps {n m B B_min : ℕ}
    {w : Fin n → Fin m → Bool} {y : List Bool}
    {φ : Fin y.length → Fin (n * m + (n - 1) * B)} (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t))
    (i : Fin n) (tmin tmax : Fin y.length)
    (htmin_cw : φ tmin ∈ cwCoordSet B i) (htmax_cw : φ tmax ∈ cwCoordSet B i)
    (hmin_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → tmin ≤ t)
    (hmax_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → t ≤ tmax)
    (hleft_buf : ∀ hb0 : 0 < i.1,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1 - 1, by omega⟩ ∩ Finset.univ.image φ).card)
    (hright_buf : ∀ hb1 : i.1 + 1 < n,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1, by omega⟩ ∩ Finset.univ.image φ).card) :
    (∀ q ∈ onesPositions y, q < tmin.1 → q + B_min < tmin.1) ∧
    (∀ q ∈ onesPositions y, tmax.1 < q → tmax.1 + B_min < q) := by
  constructor
  · intro q hq hqa
    rcases mem_onesPositions_iff.mp hq with ⟨hq_lt, hy_q⟩
    let tq : Fin y.length := ⟨q, hq_lt⟩
    have hphi_lt : (φ tq).1 < (φ tmin).1 := hφ_mono (Fin.mk_lt_mk.mpr hqa)
    have hnot_cw : φ tq ∉ cwCoordSet B i := fun hcw ↦ not_le_of_gt hqa (hmin_ones tq hcw hq)
    have hlt_cw : (φ tq).1 < i.1 * (m + B) := by
      simp only [cwCoordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_cw htmin_cw
      omega
    have hi_pos : 0 < i.1 := by
      by_contra h0
      have hz : i.1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, zero_mul] at hlt_cw
      omega
    have htrue_q : zeroBufferedWord B w (φ tq) = true := by
      rw [getElem_of_eq_ofFn hy_eq q hq_lt] at hy_q; exact hy_q
    have hrem_q := (true_coord_in_codeword htrue_q).1
    have hlt_buf : (φ tq).1 < (i.1 - 1) * (m + B) + m := by
      have hd := Nat.div_add_mod (φ tq).1 (m + B)
      have hdiv_lt : (φ tq).1 / (m + B) ≤ i.1 - 1 := by
        by_contra hge
        have hmul := Nat.mul_le_mul_right (m + B) (show i.1 ≤ (φ tq).1 / (m + B) by omega)
        rw [Nat.mul_comm (m + B)] at hd; omega
      have hmul := Nat.mul_le_mul_right (m + B) hdiv_lt
      rw [Nat.mul_comm (m + B)] at hd; omega
    set BufSurv := bufCoordSet (m := m) B ⟨i.1 - 1, by omega⟩ ∩ Finset.univ.image φ
    let MidT := Finset.univ.filter fun t : Fin y.length ↦ q < t.1 ∧ t.1 < tmin.1
    have hcard_le : BufSurv.card ≤ MidT.card := by
      have hsub : BufSurv ⊆ MidT.image φ := fun idx hidx ↦ by
        rcases Finset.mem_inter.mp hidx with ⟨hbuf, hsurv⟩
        rcases Finset.mem_filter.mp hbuf with ⟨_, hb_lo, hb_hi⟩
        rcases Finset.mem_image.mp hsurv with ⟨t, _, rfl⟩
        dsimp only at hb_lo hb_hi
        have hcw_lo := (Finset.mem_filter.mp htmin_cw).2.1
        have h1 : tq < t := by
          by_contra hge; have := hφ_mono.monotone (Fin.not_lt.mp hge); omega
        have h2 : t < tmin := by
          by_contra hge; have := hφ_mono.monotone (Fin.not_lt.mp hge)
          have hexp : (i.1 - 1 + 1) * (m + B) = i.1 * (m + B) := by
            rw [Nat.sub_add_cancel hi_pos]
          omega
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hMid_le : MidT.card ≤ tmin.1 - q - 1 := by
      have hsub : MidT.image Fin.val ⊆ Finset.Ico (q + 1) tmin.1 := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨_, h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
      rw [← Finset.card_image_of_injective MidT Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hB_le : B_min ≤ BufSurv.card := hleft_buf hi_pos
    omega
  · intro q hq hbq
    rcases mem_onesPositions_iff.mp hq with ⟨hq_lt, hy_q⟩
    let tq : Fin y.length := ⟨q, hq_lt⟩
    have hphi_gt : (φ tmax).1 < (φ tq).1 := hφ_mono (Fin.mk_lt_mk.mpr hbq)
    have hnot_cw : φ tq ∉ cwCoordSet B i := fun hcw ↦ not_le_of_gt hbq (hmax_ones tq hcw hq)
    have hgt_cw : i.1 * (m + B) + m ≤ (φ tq).1 := by
      simp only [cwCoordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_cw htmax_cw
      omega
    have htrue_q : zeroBufferedWord B w (φ tq) = true := by
      rw [getElem_of_eq_ofFn hy_eq q hq_lt] at hy_q; exact hy_q
    rcases true_coord_in_codeword htrue_q with ⟨hrem_q, hdiv_q⟩
    have hdiv_gt : i.1 + 1 ≤ (φ tq).1 / (m + B) := by
      have hd := Nat.div_add_mod (φ tq).1 (m + B)
      by_contra hlt
      have hmul := Nat.mul_le_mul_right (m + B) (show (φ tq).1 / (m + B) ≤ i.1 by omega)
      rw [Nat.mul_comm (m + B)] at hd; omega
    have hgt_buf : (i.1 + 1) * (m + B) ≤ (φ tq).1 := by
      have hd := Nat.div_add_mod (φ tq).1 (m + B)
      have hmul := Nat.mul_le_mul_right (m + B) hdiv_gt
      rw [Nat.mul_comm (m + B)] at hd; omega
    have hi_succ : i.1 + 1 < n := by omega
    set BufSurv := bufCoordSet (m := m) B ⟨i.1, by omega⟩ ∩ Finset.univ.image φ
    let MidT := Finset.univ.filter fun t : Fin y.length ↦ tmax.1 < t.1 ∧ t.1 < q
    have hcard_le : BufSurv.card ≤ MidT.card := by
      have hsub : BufSurv ⊆ MidT.image φ := fun idx hidx ↦ by
        rcases Finset.mem_inter.mp hidx with ⟨hbuf, hsurv⟩
        rcases Finset.mem_filter.mp hbuf with ⟨_, hb_lo, hb_hi⟩
        rcases Finset.mem_image.mp hsurv with ⟨t, _, rfl⟩
        dsimp only at hb_lo hb_hi
        have hcw_hi := (Finset.mem_filter.mp htmax_cw).2.2
        have h1 : tmax < t := by
          by_contra hge; have := hφ_mono.monotone (Fin.not_lt.mp hge); omega
        have h2 : t < tq := by
          by_contra hge; have := hφ_mono.monotone (Fin.not_lt.mp hge); omega
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hMid_le : MidT.card ≤ q - tmax.1 - 1 := by
      have hsub : MidT.image Fin.val ⊆ Finset.Ico (tmax.1 + 1) q := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨_, h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
      rw [← Finset.card_image_of_injective MidT Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hB_le : B_min ≤ BufSurv.card := hright_buf hi_succ
    omega

private lemma clean_block_slice_mem_outputs {n m B w_len d : ℕ}
    (hw_pos : 1 ≤ w_len) (hw_2m : 2 * w_len ≤ m)
    {δ : ℝ} (hδ_budget : ((2 * w_len + d : ℕ) : ℝ) ≤ δ * (m : ℝ))
    {w : Fin n → Fin m → Bool} (hwd : ∀ i : Fin n, IsWindowDenseWord w_len d (w i))
    {y : List Bool} {φ : Fin y.length → Fin (n * m + (n - 1) * B)} (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t))
    (i : Fin n) (hcw_del : (cwCoordSet B i \ Finset.univ.image φ).card < d)
    (tmin tmax : Fin y.length) (hab₀ : tmin.1 ≤ tmax.1)
    (htmin_cw : φ tmin ∈ cwCoordSet B i) (htmax_cw : φ tmax ∈ cwCoordSet B i)
    (hmin_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → tmin ≤ t)
    (hmax_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → t ≤ tmax) :
    (y.drop tmin.1).take (tmax.1 - tmin.1 + 1) ∈ fracDeletionOutputs δ (w i) := by
  rw [mem_fracDeletionOutputs_iff]
  let len := tmax.1 - tmin.1 + 1
  rcases Finset.mem_filter.mp htmin_cw with ⟨_, hcw_min, _⟩
  rcases Finset.mem_filter.mp htmax_cw with ⟨_, _, hcw_max⟩
  have hsub_wi : (y.drop tmin.1).take len <+ List.ofFn (w i) := by
    let off (s : Fin len) : Fin y.length :=
      ⟨tmin.1 + s.1, by have := tmax.2; have := s.2; dsimp [len] at *; omega⟩
    have hphi_in : ∀ s : Fin len,
        i.1 * (m + B) ≤ (φ (off s)).1 ∧ (φ (off s)).1 < i.1 * (m + B) + m := fun s ↦
      ⟨le_trans hcw_min (hφ_mono.monotone (show tmin ≤ off s from Nat.le_add_right _ _)),
        lt_of_le_of_lt (hφ_mono.monotone (show off s ≤ tmax from by
          change tmin.1 + s.1 ≤ tmax.1; have := s.2; dsimp [len] at *; omega)) hcw_max⟩
    let ψ : Fin len → Fin m := fun s ↦
      ⟨(φ (off s)).1 - i.1 * (m + B), by have := (hphi_in s).2; omega⟩
    have hψ_mono : StrictMono ψ := fun s₁ s₂ hs ↦ by
      have hp := hφ_mono (show off s₁ < off s₂ from Nat.add_lt_add_left hs tmin.1)
      have hlo1 := (hphi_in s₁).1
      exact Fin.mk_lt_mk.mpr (by omega)
    have hslice_eq : (y.drop tmin.1).take len = List.ofFn (fun s : Fin len ↦ w i (ψ s)) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := tmax.2; dsimp [len]; omega
      · intro k hk1 hk2
        rw [List.length_ofFn] at hk2
        rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          getElem_of_eq_ofFn hy_eq (tmin.1 + k) (by have := tmax.2; dsimp [len] at hk2; omega)]
        have hidx_eq : φ (off ⟨k, hk2⟩) =
            ⟨i.1 * (m + B) + (ψ ⟨k, hk2⟩).1, codeword_idx_lt i (ψ ⟨k, hk2⟩)⟩ := by
          apply Fin.ext
          have hlo := (hphi_in ⟨k, hk2⟩).1
          dsimp only [ψ]; omega
        exact (congrArg (zeroBufferedWord B w) hidx_eq).trans
          (zeroBufferedWord_codeword B w i (ψ ⟨k, hk2⟩))
    rw [hslice_eq]
    exact ofFn_comp_strictMono_sublist (w i) hψ_mono
  refine ⟨hsub_wi, ?_⟩
  have hj_min_lt : (φ tmin).1 < i.1 * (m + B) + w_len := by
    rcases clean_block_surv_window hwd hy_eq i hcw_del (start := 0) (by omega) with
      ⟨t, hlo, hhi, ht_on⟩
    have ht_cw : φ t ∈ cwCoordSet B i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have htle := hmin_ones t ht_cw ht_on
    have hp := hφ_mono.monotone htle
    omega
  have hj_max_ge : i.1 * (m + B) + (m - w_len) ≤ (φ tmax).1 := by
    rcases clean_block_surv_window hwd hy_eq i hcw_del (start := m - w_len) (by omega) with
      ⟨t, hlo, hhi, ht_on⟩
    have ht_cw : φ t ∈ cwCoordSet B i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have htge := hmax_ones t ht_cw ht_on
    have hp := hφ_mono.monotone htge
    omega
  let MidCw := Finset.univ.filter fun idx : Fin (n * m + (n - 1) * B) ↦
    (φ tmin).1 ≤ idx.1 ∧ idx.1 ≤ (φ tmax).1
  have hMid_card : MidCw.card = (φ tmax).1 - (φ tmin).1 + 1 :=
    fin_filter_Icc_card (hφ_mono.monotone hab₀) (φ tmax).2
  have hMid_sub_cw : MidCw ⊆ cwCoordSet B i := fun idx hidx ↦ by
    rcases Finset.mem_filter.mp hidx with ⟨_, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  have hMid_surv_le : (MidCw ∩ Finset.univ.image φ).card ≤ len := by
    let T_mid := Finset.univ.filter fun t : Fin y.length ↦ tmin.1 ≤ t.1 ∧ t.1 ≤ tmax.1
    have hsub : MidCw ∩ Finset.univ.image φ ⊆ T_mid.image φ := fun idx hidx ↦ by
      rcases Finset.mem_inter.mp hidx with ⟨hmid, hsurv⟩
      rcases Finset.mem_filter.mp hmid with ⟨_, h1, h2⟩
      rcases Finset.mem_image.mp hsurv with ⟨t, _, rfl⟩
      have ht1 : tmin ≤ t := by
        by_contra hlt; have := hφ_mono (Fin.not_le.mp hlt); omega
      have ht2 : t ≤ tmax := by
        by_contra hgt; have := hφ_mono (Fin.not_le.mp hgt); omega
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, ht2⟩, rfl⟩
    calc
      (MidCw ∩ Finset.univ.image φ).card ≤ (T_mid.image φ).card := Finset.card_le_card hsub
      _ ≤ T_mid.card := Finset.card_image_le
      _ = len := fin_filter_Icc_card hab₀ tmax.2
  have hMid_del_lt : (MidCw \ Finset.univ.image φ).card < d :=
    lt_of_le_of_lt
      (Finset.card_le_card (Finset.sdiff_subset_sdiff hMid_sub_cw Finset.Subset.rfl)) hcw_del
  have hMid_part : MidCw.card =
      (MidCw ∩ Finset.univ.image φ).card + (MidCw \ Finset.univ.image φ).card :=
    (Finset.card_inter_add_card_sdiff MidCw (Finset.univ.image φ)).symm
  have hlen_nat : m - (2 * w_len + d) < len := by omega
  have hslice_len : ((y.drop tmin.1).take len).length = len := by
    simp only [List.length_take, List.length_drop]
    have := tmax.2; dsimp [len]; omega
  rw [hslice_len]
  have hm_sub : (m : ℝ) - ((2 * w_len + d : ℕ) : ℝ) ≤ (len : ℝ) := by
    by_cases hle_m : 2 * w_len + d ≤ m
    · have hnat : m - (2 * w_len + d) ≤ len := Nat.le_of_lt hlen_nat
      have hr : ((m - (2 * w_len + d) : ℕ) : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr hnat
      rwa [Nat.cast_sub hle_m] at hr
    · have : (m : ℝ) < ((2 * w_len + d : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hle_m)
      linarith [Nat.cast_nonneg (α := ℝ) len]
  linarith

private lemma clean_block_window_isolated {n m B B_min w_len d : ℕ}
    (hw_pos : 1 ≤ w_len) (hw_2m : 2 * w_len ≤ m) (hw_Bmin : 2 * w_len ≤ B_min)
    {δ : ℝ} (hδ_budget : ((2 * w_len + d : ℕ) : ℝ) ≤ δ * (m : ℝ))
    {w : Fin n → Fin m → Bool} (hwd : ∀ i : Fin n, IsWindowDenseWord w_len d (w i))
    {y : List Bool} {φ : Fin y.length → Fin (n * m + (n - 1) * B)}
    (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn fun t ↦ zeroBufferedWord B w (φ t))
    (i : Fin n)
    (hcw_del : (cwCoordSet B i \ Finset.univ.image φ).card < d)
    (hleft_buf : ∀ hb0 : 0 < i.1,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1 - 1, by omega⟩ ∩ Finset.univ.image φ).card)
    (hright_buf : ∀ hb1 : i.1 + 1 < n,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1, by omega⟩ ∩ Finset.univ.image φ).card) :
    ∃ a₀ b₀ : ℕ,
      (a₀, b₀) ∈ bufferWindowBounds B_min y ∧
      ∃ ha₀_lt : a₀ < y.length, φ ⟨a₀, ha₀_lt⟩ ∈ cwCoordSet B i ∧
      (y.drop a₀).take (b₀ - a₀ + 1) ∈ fracDeletionOutputs δ (w i) := by
  let Ones_i : Finset (Fin y.length) :=
    Finset.univ.filter fun t ↦ φ t ∈ cwCoordSet B i ∧ t.1 ∈ onesPositions y
  have hOnes_ne : Ones_i.Nonempty := by
    rcases clean_block_surv_window hwd hy_eq i hcw_del (start := 0) (by omega) with
      ⟨t, hlo, hhi, ht_on⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ht_on⟩⟩
  let tmin := Ones_i.min' hOnes_ne
  let tmax := Ones_i.max' hOnes_ne
  have htmin_mem := Finset.min'_mem Ones_i hOnes_ne
  have htmax_mem := Finset.max'_mem Ones_i hOnes_ne
  have ha₀_ones : tmin.1 ∈ onesPositions y := (Finset.mem_filter.mp htmin_mem).2.2
  have hb₀_ones : tmax.1 ∈ onesPositions y := (Finset.mem_filter.mp htmax_mem).2.2
  have hab₀ : tmin.1 ≤ tmax.1 := Finset.min'_le Ones_i tmax htmax_mem
  have htmin_cw : φ tmin ∈ cwCoordSet B i := (Finset.mem_filter.mp htmin_mem).2.1
  have htmax_cw : φ tmax ∈ cwCoordSet B i := (Finset.mem_filter.mp htmax_mem).2.1
  have hmin_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → tmin ≤ t :=
    fun t hcw hon ↦ Finset.min'_le Ones_i t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcw, hon⟩)
  have hmax_ones : ∀ t : Fin y.length, φ t ∈ cwCoordSet B i → t.1 ∈ onesPositions y → t ≤ tmax :=
    fun t hcw hon ↦ Finset.le_max' Ones_i t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcw, hon⟩)
  rcases clean_block_left_right_gaps hφ_mono hy_eq i tmin tmax htmin_cw htmax_cw
    hmin_ones hmax_ones hleft_buf hright_buf with ⟨hleft, hright⟩
  have hconn : ∀ t : ℕ, tmin.1 ≤ t → t + B_min ≤ tmax.1 →
      ∃ q ∈ onesPositions y, t < q ∧ q ≤ t + B_min := by
    intro t ht_lo ht_hi
    let t1 : Fin y.length := ⟨t + 1, by have := tmax.2; omega⟩
    let t2 : Fin y.length := ⟨t + B_min, by have := tmax.2; omega⟩
    have hp1_lo : (φ tmin).1 ≤ (φ t1).1 :=
      hφ_mono.monotone (show tmin ≤ t1 from by change tmin.1 ≤ t + 1; omega)
    have hp2_hi : (φ t2).1 ≤ (φ tmax).1 :=
      hφ_mono.monotone (show t2 ≤ tmax from ht_hi)
    have hp_diff : B_min - 1 ≤ (φ t2).1 - (φ t1).1 := by
      have ht_le : t1 ≤ t2 := show t + 1 ≤ t + B_min by omega
      have ht_sub : B_min - 1 ≤ t2.1 - t1.1 := by dsimp [t1, t2]; omega
      exact ht_sub.trans (strictMono_nat_diff hφ_mono ht_le)
    rcases Finset.mem_filter.mp htmin_cw with ⟨_, hcw_min, _⟩
    rcases Finset.mem_filter.mp htmax_cw with ⟨_, _, hcw_max⟩
    let start := (φ t1).1 - i.1 * (m + B)
    have hstart_w : start + w_len ≤ m := by dsimp [start]; omega
    rcases clean_block_surv_window hwd hy_eq i hcw_del hstart_w with ⟨tq, hq_lo, hq_hi, hq_ones⟩
    have hq_ge : t1 ≤ tq := by
      by_contra hlt; have hp := hφ_mono (Fin.not_le.mp hlt)
      change (φ tq).1 < (φ t1).1 at hp; dsimp [start] at hq_lo; omega
    have hq_le : tq ≤ t2 := by
      by_contra hgt; have hp := hφ_mono (Fin.not_le.mp hgt)
      change (φ t2).1 < (φ tq).1 at hp; dsimp [start] at hq_hi; omega
    exact ⟨tq.1, hq_ones, by change t + 1 ≤ tq.1 at hq_ge; omega, hq_le⟩
  exact ⟨tmin.1, tmax.1,
    exact_window_mem_bufferWindowBounds ha₀_ones hb₀_ones hab₀ hleft hright hconn,
    tmin.2, htmin_cw,
    clean_block_slice_mem_outputs hw_pos hw_2m hδ_budget hwd hφ_mono hy_eq i hcw_del
      tmin tmax hab₀ htmin_cw htmax_cw hmin_ones hmax_ones⟩

private lemma bad_clean_blocks_count_le {n m B B_min d : ℕ} (hB_ge : B_min ≤ B)
    (Del : Finset (Fin (n * m + (n - 1) * B))) :
    let S_surv := (Finset.univ : Finset (Fin (n * m + (n - 1) * B))) \ Del
    let CleanBlk := (Finset.univ : Finset (Fin n)).filter fun i ↦
      (cwCoordSet B i ∩ Del).card < d ∧
      (∀ hb0 : 0 < i.1,
        B_min ≤ (bufCoordSet (m := m) B ⟨i.1 - 1, by omega⟩ ∩ S_surv).card) ∧
      (∀ hb1 : i.1 + 1 < n,
        B_min ≤ (bufCoordSet (m := m) B ⟨i.1, by omega⟩ ∩ S_surv).card)
    ∃ n_bad_cw n_bad_buf : ℕ,
      n_bad_cw * d ≤ Del.card ∧
      n_bad_buf * (B + 1 - B_min) ≤ Del.card ∧
      n - CleanBlk.card ≤ n_bad_cw + 2 * n_bad_buf := by
  intro S_surv CleanBlk
  let BadCw := (Finset.univ : Finset (Fin n)).filter fun i ↦ d ≤ (cwCoordSet B i ∩ Del).card
  let BadBuf := (Finset.univ : Finset (Fin (n - 1))).filter fun b ↦
    B + 1 - B_min ≤ (bufCoordSet (m := m) B b ∩ Del).card
  have hcw_disj : Set.PairwiseDisjoint (BadCw : Set (Fin n)) (fun i ↦ cwCoordSet B i ∩ Del) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_inter, cwCoordSet,
      Finset.mem_filter]
    rintro idx ⟨⟨_, hlo₁, hhi₁⟩, _⟩ ⟨⟨_, hlo₂, hhi₂⟩, _⟩
    have hval_ne : i₁.1 ≠ i₂.1 := fun hv ↦ hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hm1 : (i₁.1 + 1) * (m + B) ≤ i₂.1 * (m + B) :=
        Nat.mul_le_mul_right (m + B) hlt
      have hexp : (i₁.1 + 1) * (m + B) = i₁.1 * (m + B) + m + B := by ring
      omega
    · have hm1 : (i₂.1 + 1) * (m + B) ≤ i₁.1 * (m + B) :=
        Nat.mul_le_mul_right (m + B) hgt
      have hexp : (i₂.1 + 1) * (m + B) = i₂.1 * (m + B) + m + B := by ring
      omega
  have hbuf_disj : Set.PairwiseDisjoint (BadBuf : Set (Fin (n - 1)))
      (fun b ↦ bufCoordSet (m := m) B b ∩ Del) := by
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_inter, bufCoordSet,
      Finset.mem_filter]
    rintro idx ⟨⟨_, hlo₁, hhi₁⟩, _⟩ ⟨⟨_, hlo₂, hhi₂⟩, _⟩
    have hval_ne : b₁.1 ≠ b₂.1 := fun hv ↦ hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hm1 : (b₁.1 + 1) * (m + B) ≤ b₂.1 * (m + B) :=
        Nat.mul_le_mul_right (m + B) hlt
      omega
    · have hm1 : (b₂.1 + 1) * (m + B) ≤ b₁.1 * (m + B) :=
        Nat.mul_le_mul_right (m + B) hgt
      omega
  have hcw_mul : BadCw.card * d ≤ Del.card := by
    calc
      BadCw.card * d = ∑ _i ∈ BadCw, d := by simp
      _ ≤ ∑ i ∈ BadCw, (cwCoordSet B i ∩ Del).card :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (BadCw.biUnion fun i ↦ cwCoordSet B i ∩ Del).card :=
          (Finset.card_biUnion hcw_disj).symm
      _ ≤ Del.card := Finset.card_le_card fun idx hidx ↦ by
          rcases Finset.mem_biUnion.mp hidx with ⟨i, _, hmem⟩
          exact (Finset.mem_inter.mp hmem).2
  have hbuf_mul : BadBuf.card * (B + 1 - B_min) ≤ Del.card := by
    calc
      BadBuf.card * (B + 1 - B_min) = ∑ _b ∈ BadBuf, (B + 1 - B_min) := by simp
      _ ≤ ∑ b ∈ BadBuf, (bufCoordSet (m := m) B b ∩ Del).card :=
          Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
      _ = (BadBuf.biUnion fun b ↦ bufCoordSet (m := m) B b ∩ Del).card :=
          (Finset.card_biUnion hbuf_disj).symm
      _ ≤ Del.card := Finset.card_le_card fun idx hidx ↦ by
          rcases Finset.mem_biUnion.mp hidx with ⟨b, _, hmem⟩
          exact (Finset.mem_inter.mp hmem).2
  refine ⟨BadCw.card, BadBuf.card, hcw_mul, hbuf_mul, ?_⟩
  let ShiftR := BadBuf.image fun b : Fin (n - 1) ↦ (⟨b.1 + 1, by omega⟩ : Fin n)
  let ShiftL := BadBuf.image fun b : Fin (n - 1) ↦ (⟨b.1, by omega⟩ : Fin n)
  have hcomp_sub : Finset.univ \ CleanBlk ⊆ BadCw ∪ (ShiftR ∪ ShiftL) := by
    intro i hi
    have hnot : i ∉ CleanBlk := (Finset.mem_sdiff.mp hi).2
    by_cases hcw : i ∈ BadCw
    · exact Finset.mem_union_left _ hcw
    · have hcw_lt : (cwCoordSet B i ∩ Del).card < d :=
        Nat.lt_of_not_ge (fun hge ↦ hcw (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩))
      by_contra hnone
      simp only [Finset.mem_union, not_or] at hnone
      rcases hnone with ⟨_, hnotR, hnotL⟩
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcw_lt, ?_, ?_⟩
      · intro hb0
        let b : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
        have hb_not : b ∉ BadBuf := fun hb_in ↦ hnotR
          (Finset.mem_image.mpr ⟨b, hb_in, Fin.ext (by dsimp [b]; omega)⟩)
        have hdel_lt : (bufCoordSet (m := m) B b ∩ Del).card < B + 1 - B_min :=
          Nat.lt_of_not_ge (fun hge ↦ hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hge⟩))
        have hpart : (bufCoordSet (m := m) B b ∩ S_surv).card +
            (bufCoordSet (m := m) B b ∩ Del).card = B := by
          have hsdiff : bufCoordSet (m := m) B b ∩ S_surv =
              bufCoordSet (m := m) B b \ Del := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, S_surv, Finset.mem_univ,
              true_and]
          rw [hsdiff, add_comm, Finset.card_inter_add_card_sdiff, card_bufCoordSet]
        change B_min ≤ (bufCoordSet (m := m) B b ∩ S_surv).card
        omega
      · intro hb1
        let b : Fin (n - 1) := ⟨i.1, by omega⟩
        have hb_not : b ∉ BadBuf := fun hb_in ↦ hnotL
          (Finset.mem_image.mpr ⟨b, hb_in, Fin.ext rfl⟩)
        have hdel_lt : (bufCoordSet (m := m) B b ∩ Del).card < B + 1 - B_min :=
          Nat.lt_of_not_ge (fun hge ↦ hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hge⟩))
        have hpart : (bufCoordSet (m := m) B b ∩ S_surv).card +
            (bufCoordSet (m := m) B b ∩ Del).card = B := by
          have hsdiff : bufCoordSet (m := m) B b ∩ S_surv =
              bufCoordSet (m := m) B b \ Del := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, S_surv, Finset.mem_univ,
              true_and]
          rw [hsdiff, add_comm, Finset.card_inter_add_card_sdiff, card_bufCoordSet]
        change B_min ≤ (bufCoordSet (m := m) B b ∩ S_surv).card
        omega
  have hsdiff_card : (Finset.univ \ CleanBlk).card = n - CleanBlk.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  calc
    n - CleanBlk.card = (Finset.univ \ CleanBlk).card := hsdiff_card.symm
    _ ≤ (BadCw ∪ (ShiftR ∪ ShiftL)).card := Finset.card_le_card hcomp_sub
    _ ≤ BadCw.card + (ShiftR ∪ ShiftL).card := Finset.card_union_le _ _
    _ ≤ BadCw.card + (ShiftR.card + ShiftL.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ BadCw.card + (BadBuf.card + BadBuf.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
    _ = BadCw.card + 2 * BadBuf.card := by omega

/-! ### Quantitative Parameter Regime and Main Buffer-Synchronization Guarantees -/

private lemma buffer_param_bounds {m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ)) :
    let δ := 40 * Real.sqrt ε
    let B := ⌈δ * (m : ℝ)⌉₊
    let B_min := ⌈(δ / 2) * (m : ℝ)⌉₊
    let w_len := ⌊(δ / 4) * (m : ℝ)⌋₊
    let d := ⌈(w_len : ℝ) / 10⌉₊
    1 ≤ w_len ∧ 2 * w_len ≤ m ∧ 2 * w_len ≤ B_min ∧ B_min ≤ B ∧
    (19 / 20) * Real.sqrt ε * (m : ℝ) ≤ (d : ℝ) ∧
    20 * Real.sqrt ε * (m : ℝ) ≤ ((B + 1 - B_min : ℕ) : ℝ) ∧
    ((2 * w_len + d : ℕ) : ℝ) ≤ δ * (m : ℝ) ∧
    (B : ℝ) ≤ (3 / 5) * (m : ℝ) := by
  intro δ B B_min w_len d
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hm_sq : 2 ≤ Real.sqrt ε * (m : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hm_ge hsq_pos.le
    have h1 : Real.sqrt ε * (2 / Real.sqrt ε) = 2 := by field_simp
    linarith
  have hm_ge160 : (160 : ℝ) ≤ (m : ℝ) := by nlinarith
  have hw_ge20 : 20 ≤ w_len := Nat.le_floor (by dsimp [δ]; nlinarith)
  have hw_le_real : (w_len : ℝ) ≤ 10 * Real.sqrt ε * (m : ℝ) := by
    have hf := Nat.floor_le (show (0 : ℝ) ≤ (δ / 4) * (m : ℝ) by dsimp [δ]; positivity)
    dsimp [w_len, δ] at hf ⊢; linarith
  have hw_gt_real : 10 * Real.sqrt ε * (m : ℝ) - 1 < (w_len : ℝ) := by
    have hf := Nat.sub_one_lt_floor ((δ / 4) * (m : ℝ))
    dsimp [w_len, δ] at hf ⊢; linarith
  have h2w_m : 2 * w_len ≤ m := by
    have hr : ((2 * w_len : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith
    exact Nat.cast_le.mp hr
  have h2w_Bmin : 2 * w_len ≤ B_min := by
    have h1 : ((2 * w_len : ℕ) : ℝ) ≤ (δ / 2) * (m : ℝ) := by push_cast; dsimp [δ]; linarith
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  have hBmin_B : B_min ≤ B := Nat.ceil_mono (by dsimp [δ]; nlinarith)
  have hd_ge : (19 / 20) * Real.sqrt ε * (m : ℝ) ≤ (d : ℝ) := by
    have h1 : (19 / 20) * Real.sqrt ε * (m : ℝ) ≤ (w_len : ℝ) / 10 := by linarith
    exact h1.trans (Nat.le_ceil _)
  have hBBmin_ge : 20 * Real.sqrt ε * (m : ℝ) ≤ ((B + 1 - B_min : ℕ) : ℝ) := by
    have hB_ge : 40 * Real.sqrt ε * (m : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
    have hBm_lt : (B_min : ℝ) < 20 * Real.sqrt ε * (m : ℝ) + 1 := by
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (δ / 2) * (m : ℝ) by dsimp [δ]; positivity)
      dsimp [B_min, δ] at hc ⊢; linarith
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have hbudget : ((2 * w_len + d : ℕ) : ℝ) ≤ δ * (m : ℝ) := by
    have hd_lt : (d : ℝ) < (w_len : ℝ) / 10 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast; dsimp [δ]; linarith
  have hB_le : (B : ℝ) ≤ (3 / 5) * (m : ℝ) := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * (m : ℝ) by dsimp [δ]; positivity)
    dsimp [B, δ] at hc ⊢; nlinarith
  exact ⟨by omega, h2w_m, h2w_Bmin, hBmin_B, hd_ge, hBBmin_ge, hbudget, hB_le⟩

private lemma ncard_spurious_buffer_le_badWin {β : Type*} [Fintype β]
    {n m B_min : ℕ} {Ein : Fin n × β → Fin m → Bool} (hEin : Function.Injective Ein)
    (c : Fin n → β) (y : List Bool)
    (GoodWin : Finset (Fin (bufferWindows B_min y).length))
    (hGood_spec : ∀ r ∈ GoodWin, ∃ i : Fin n,
      finsetDecodeDeletion (Finset.univ.image Ein) ((bufferWindows B_min y)[r.1]) =
        some (Ein (i, c i))) :
    Set.ncard {p ∈ bufferConcatCandidates B_min Ein y | p.2 ≠ c p.1} ≤
      (bufferWindows B_min y).length - GoodWin.card := by
  classical
  let ws := bufferWindows B_min y
  let BadWin := (Finset.univ : Finset (Fin ws.length)) \ GoodWin
  let decOpt (r : Fin ws.length) : Option (Fin n × β) :=
    @dite _ (∃ p : Fin n × β,
      finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein p))
      (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let fib (r : Fin ws.length) : Finset (Fin n × β) :=
    match decOpt r with
    | some p => {p}
    | none => ∅
  let SpurFin : Finset (Fin n × β) := BadWin.biUnion fib
  have hsub : {p ∈ bufferConcatCandidates B_min Ein y | p.2 ≠ c p.1} ⊆
      (SpurFin : Set (Fin n × β)) := by
    rintro p ⟨⟨win, hwin_mem, hdec⟩, hne⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwin_mem
    let r : Fin ws.length := ⟨k, hk⟩
    have hr_not_good : r ∉ GoodWin := by
      intro hgood
      rcases hGood_spec r hgood with ⟨i, hdec_i⟩
      have heq_p : p = (i, c i) := hEin (Option.some.inj (hdec.symm.trans hdec_i))
      rw [heq_p] at hne; exact hne rfl
    have hex : ∃ p' : Fin n × β,
        finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein p') := ⟨p, hdec⟩
    have hp_eq : hex.choose = p :=
      hEin (Option.some.inj (hex.choose_spec.symm.trans hdec))
    have hdec_r : decOpt r = some p := by
      dsimp [decOpt]; rw [dite_eq_left_of_eq_true (eq_true hex), hp_eq]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_not_good⟩, ?_⟩
    dsimp [fib]; rw [hdec_r]; exact Finset.mem_singleton_self p
  have hSpur_card : SpurFin.card ≤ BadWin.card := by
    have hfib_le : ∀ r ∈ BadWin, (fib r).card ≤ 1 := fun r _ ↦ by
      dsimp [fib]; cases decOpt r <;> simp
    calc
      SpurFin.card ≤ ∑ r ∈ BadWin, (fib r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ BadWin, 1 := Finset.sum_le_sum hfib_le
      _ = BadWin.card := by simp
  have hBad_card : BadWin.card = ws.length - GoodWin.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact hSpur_card.trans_eq hBad_card)

private lemma card_clean_le_good_windows {β : Type*} [Fintype β]
    {n m B_min : ℕ} {Ein : Fin n × β → Fin m → Bool} (hEin : Function.Injective Ein)
    (c : Fin n → β) {y : List Bool} (CleanBlk : Finset (Fin n))
    (hclean_iso : ∀ i ∈ CleanBlk, ∃ r : Fin (bufferWindows B_min y).length,
      finsetDecodeDeletion (Finset.univ.image Ein) ((bufferWindows B_min y)[r.1]) =
        some (Ein (i, c i))) :
    CleanBlk.card ≤
      (Finset.univ.filter fun r : Fin (bufferWindows B_min y).length ↦
        ∃ i : Fin n, finsetDecodeDeletion (Finset.univ.image Ein)
          ((bufferWindows B_min y)[r.1]) = some (Ein (i, c i))).card := by
  classical
  let ws := bufferWindows B_min y
  let GoodWin : Finset (Fin ws.length) := Finset.univ.filter fun r ↦
    ∃ i : Fin n, finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))
  let pickR : CleanBlk → Fin ws.length := fun x ↦ (hclean_iso x.1 x.2).choose
  have hmaps : ∀ x : CleanBlk, pickR x ∈ GoodWin := fun x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, (hclean_iso x.1 x.2).choose_spec⟩
  have hinj : Function.Injective pickR := by
    intro x₁ x₂ heq
    have h₁ := (hclean_iso x₁.1 x₁.2).choose_spec
    have h₂ := (hclean_iso x₂.1 x₂.2).choose_spec
    have hws_eq : ws[(pickR x₁).1] = ws[(pickR x₂).1] := by simp only [heq]
    rw [hws_eq] at h₁
    have hp_eq := hEin (Option.some.inj (h₁.symm.trans h₂))
    exact Subtype.ext (Prod.mk.inj hp_eq).1
  calc
    CleanBlk.card = CleanBlk.attach.card := Finset.card_attach.symm
    _ = (CleanBlk.attach.image pickR).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ GoodWin.card := Finset.card_le_card fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
          exact hmaps x

private lemma div_del_budget_bounds {n m gap_sub n_bad_cw n_bad_buf sub_clean : ℕ}
    {ε d_r b_r del_r : ℝ} (hε0 : 0 < ε) (hm_pos : 0 < (m : ℝ))
    (hd_ge : (19 / 20) * Real.sqrt ε * (m : ℝ) ≤ d_r)
    (hb_ge : 20 * Real.sqrt ε * (m : ℝ) ≤ b_r)
    (hdel_le : del_r ≤ (8 / 5) * ε * (n : ℝ) * (m : ℝ))
    (hgap_mul : (gap_sub : ℝ) * (2 * d_r) ≤ del_r)
    (hcw_mul : (n_bad_cw : ℝ) * d_r ≤ del_r)
    (hbuf_mul : (n_bad_buf : ℝ) * b_r ≤ del_r)
    (hsub_le : (sub_clean : ℝ) ≤ (n_bad_cw : ℝ) + 2 * (n_bad_buf : ℝ)) :
    (gap_sub : ℝ) ≤ Real.sqrt ε * (n : ℝ) ∧
    (sub_clean : ℝ) ≤ (19 / 10) * Real.sqrt ε * (n : ℝ) := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
  have hgap_r : (gap_sub : ℝ) ≤ Real.sqrt ε * (n : ℝ) := by
    have h2d_ge : (19 / 10) * Real.sqrt ε * (m : ℝ) ≤ 2 * d_r := by linarith
    have hr := (mul_le_mul_of_nonneg_left h2d_ge (Nat.cast_nonneg _)).trans
      (hgap_mul.trans hdel_le)
    have hm_c := le_of_mul_le_mul_right (by linarith :
      ((gap_sub : ℝ) * ((19 / 10) * Real.sqrt ε)) * (m : ℝ) ≤
      ((8 / 5) * ε * (n : ℝ)) * (m : ℝ)) hm_pos
    have hs_c := le_of_mul_le_mul_right (by nlinarith :
      ((gap_sub : ℝ) * (19 / 10)) * Real.sqrt ε ≤
      ((8 / 5) * Real.sqrt ε * (n : ℝ)) * Real.sqrt ε) hsq_pos
    nlinarith
  have hcw_r : (n_bad_cw : ℝ) ≤ (32 / 19) * Real.sqrt ε * (n : ℝ) := by
    have hr := (mul_le_mul_of_nonneg_left hd_ge (Nat.cast_nonneg _)).trans
      (hcw_mul.trans hdel_le)
    have hm_c := le_of_mul_le_mul_right (by linarith :
      ((n_bad_cw : ℝ) * ((19 / 20) * Real.sqrt ε)) * (m : ℝ) ≤
      ((8 / 5) * ε * (n : ℝ)) * (m : ℝ)) hm_pos
    have hs_c := le_of_mul_le_mul_right (by nlinarith :
      ((n_bad_cw : ℝ) * (19 / 20)) * Real.sqrt ε ≤
      ((8 / 5) * Real.sqrt ε * (n : ℝ)) * Real.sqrt ε) hsq_pos
    linarith
  have hbuf_r : (n_bad_buf : ℝ) ≤ (2 / 25) * Real.sqrt ε * (n : ℝ) := by
    have hr := (mul_le_mul_of_nonneg_left hb_ge (Nat.cast_nonneg _)).trans
      (hbuf_mul.trans hdel_le)
    have hm_c := le_of_mul_le_mul_right (by linarith :
      ((n_bad_buf : ℝ) * (20 * Real.sqrt ε)) * (m : ℝ) ≤
      ((8 / 5) * ε * (n : ℝ)) * (m : ℝ)) hm_pos
    have hs_c := le_of_mul_le_mul_right (by nlinarith :
      ((n_bad_buf : ℝ) * 20) * Real.sqrt ε ≤
      ((8 / 5) * Real.sqrt ε * (n : ℝ)) * Real.sqrt ε) hsq_pos
    linarith
  exact ⟨hgap_r, by linarith⟩

private lemma clean_and_gap_accounting {β : Type*} [Fintype β]
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ))
    {Ein : Fin n × β → Fin m → Bool} (hEin : Function.Injective Ein)
    (hwd : ∀ p : Fin n × β, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
      ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p))
    (hCin : IsFracDeletionCode (40 * Real.sqrt ε)
      ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)))
    (c : Fin n → β) {y : List Bool}
    (hy : y ∈ fracDeletionOutputs ε
      (zeroBufferedWord ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ fun i ↦ Ein (i, c i))) :
    let B_min := ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊
    let ws := bufferWindows B_min y
    ∃ GoodWin : Finset (Fin ws.length),
      (∀ r ∈ GoodWin, ∃ i : Fin n,
        finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))) ∧
      ((ws.length : ℝ) ≤ (1 + Real.sqrt ε) * (n : ℝ)) ∧
      ((1 - 2 * Real.sqrt ε) * (n : ℝ) ≤ (GoodWin.card : ℝ)) ∧
      ((ws.length - GoodWin.card : ℕ) : ℝ) ≤ 3 * Real.sqrt ε * (n : ℝ) ∧
      ((Set.ncard {i : Fin n | (i, c i) ∉ bufferConcatCandidates B_min Ein y} +
          Set.ncard {p ∈ bufferConcatCandidates B_min Ein y | p.2 ≠ c p.1} : ℕ) : ℝ) ≤
        5 * Real.sqrt ε * (n : ℝ) := by
  classical
  intro B_min ws
  set δ := 40 * Real.sqrt ε
  set B := ⌈δ * (m : ℝ)⌉₊
  set w_len := ⌊(δ / 4) * (m : ℝ)⌋₊
  set d := ⌈(w_len : ℝ) / 10⌉₊
  have hBmin_eq : B_min = ⌈(δ / 2) * (m : ℝ)⌉₊ := by
    dsimp [B_min, δ]; congr 1; ring
  have hwlen_eq : w_len = ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ := by
    dsimp [w_len, δ]; congr 1; ring
  rcases buffer_param_bounds hε0 hδ_half hm_ge with
    ⟨hw_pos, hw_2m, hw_Bmin', hBmin_B', hd_ge, hBBmin_ge, hbudget, hB_le⟩
  rw [← hBmin_eq] at hw_Bmin' hBmin_B' hBBmin_ge
  rcases mem_fracDeletionOutputs_iff.mp hy with ⟨hy_sub, hy_len⟩
  rcases exists_strictMono_of_sublist_ofFn hy_sub with ⟨φ, hφ_mono, hy_eq⟩
  let N_tot := n * m + (n - 1) * B
  let S_surv : Finset (Fin N_tot) := Finset.univ.image φ
  let Del : Finset (Fin N_tot) := Finset.univ \ S_surv
  have hDel_real : (Del.card : ℝ) ≤ (8 / 5) * ε * (n : ℝ) * (m : ℝ) := by
    have hcard_del : Del.card = N_tot - y.length := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hφ_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hdel_le_eps : (Del.card : ℝ) ≤ ε * (N_tot : ℝ) := by
      rw [hcard_del, Nat.cast_sub (by simpa using hy_sub.length_le)]; linarith
    have hN_le : (N_tot : ℝ) ≤ (8 / 5) * (n : ℝ) * (m : ℝ) := by
      have hnB : ((n - 1) * B : ℕ) ≤ n * B := Nat.mul_le_mul_right B (Nat.sub_le n 1)
      have hnat : N_tot ≤ n * (m + B) := by dsimp [N_tot]; linarith
      have h1 : (N_tot : ℝ) ≤ (n : ℝ) * ((m : ℝ) + (B : ℝ)) := by exact_mod_cast hnat
      nlinarith
    exact hdel_le_eps.trans ((mul_le_mul_of_nonneg_left hN_le hε0.le).trans_eq (by ring))
  have hd_eq : d = ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ := by
    dsimp [d]; rw [hwlen_eq]
  have hwd_i : ∀ i : Fin n, IsWindowDenseWord w_len d (Ein (i, c i)) := fun i ↦ by
    rw [hwlen_eq, hd_eq]; exact hwd (i, c i)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le
    (div_pos two_pos (Real.sqrt_pos.mpr hε0)) hm_ge
  have hS_eq : (Finset.univ : Finset (Fin N_tot)) \ Del = S_surv := by ext x; simp [Del, S_surv]
  rcases bad_clean_blocks_count_le hBmin_B' Del with
    ⟨n_bad_cw, n_bad_buf, hcw_mul, hbuf_mul, hclean_sub⟩
  let CleanBlk := (Finset.univ : Finset (Fin n)).filter fun i ↦
    (cwCoordSet B i ∩ Del).card < d ∧
    (∀ hb0 : 0 < i.1,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1 - 1, by omega⟩ ∩
        ((Finset.univ : Finset (Fin N_tot)) \ Del)).card) ∧
    (∀ hb1 : i.1 + 1 < n,
      B_min ≤ (bufCoordSet (m := m) B ⟨i.1, by omega⟩ ∩
        ((Finset.univ : Finset (Fin N_tot)) \ Del)).card)
  have hgap_nat := length_bufferWindows_sub_mul_le hw_Bmin' hwd_i hφ_mono hy_eq
  rcases div_del_budget_bounds (n := n) (m := m) (gap_sub := ws.length - n)
    (n_bad_cw := n_bad_cw) (n_bad_buf := n_bad_buf) (sub_clean := n - CleanBlk.card)
    hε0 hm_pos hd_ge hBBmin_ge hDel_real (by exact_mod_cast hgap_nat)
    (by exact_mod_cast hcw_mul) (by exact_mod_cast hbuf_mul) (by exact_mod_cast hclean_sub) with
    ⟨hgap_ub, hbad_real⟩
  have hws_ub : (ws.length : ℝ) ≤ (1 + Real.sqrt ε) * (n : ℝ) := by
    by_cases hle : ws.length ≤ n
    · have hr : (ws.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
      have hsq_nn : 0 ≤ Real.sqrt ε * (n : ℝ) := by positivity
      linarith
    · have hr : (ws.length : ℝ) - (n : ℝ) = ((ws.length - n : ℕ) : ℝ) :=
        (Nat.cast_sub (Nat.le_of_not_ge hle)).symm
      linarith
  have hclean_iso : ∀ i ∈ CleanBlk, ∃ r : Fin ws.length,
      finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i)) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hcw_lt, hl_b, hr_b⟩
    have hsdiff_cw : cwCoordSet B i \ S_surv = cwCoordSet B i ∩ Del := by
      ext x; simp [Del, S_surv]
    rw [← hsdiff_cw] at hcw_lt
    simp only [hS_eq] at hl_b hr_b
    rcases clean_block_window_isolated hw_pos hw_2m hw_Bmin' hbudget hwd_i hφ_mono hy_eq
      i hcw_lt hl_b hr_b with ⟨a₀, b₀, hab_mem, _, _, hwin_out⟩
    obtain ⟨k, hk, hab_get⟩ := List.getElem_of_mem hab_mem
    have hk_ws : k < ws.length := by dsimp [ws]; rw [length_bufferWindows]; exact hk
    have hws_k : (bufferWindows B_min y)[k]'(by rw [length_bufferWindows]; exact hk) =
        (y.drop a₀).take (b₀ - a₀ + 1) := by
      simp only [bufferWindows_def, List.getElem_map, hab_get]
    refine ⟨⟨k, hk_ws⟩, ?_⟩
    change finsetDecodeDeletion (Finset.univ.image Ein)
      ((bufferWindows B_min y)[k]'(by rw [length_bufferWindows]; exact hk)) = some (Ein (i, c i))
    rw [hws_k]
    exact finsetDecodeDeletion_eq_some hCin (Finset.mem_image_of_mem Ein (Finset.mem_univ _))
      hwin_out
  let GoodWin : Finset (Fin ws.length) := Finset.univ.filter fun r ↦
    ∃ i : Fin n, finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))
  have hClean_le_Good : CleanBlk.card ≤ GoodWin.card :=
    card_clean_le_good_windows hEin c CleanBlk hclean_iso
  have hClean_ge : (1 - (19 / 10) * Real.sqrt ε) * (n : ℝ) ≤ (CleanBlk.card : ℝ) := by
    have hle_n : CleanBlk.card ≤ n := by simpa using Finset.card_le_univ CleanBlk
    rw [Nat.cast_sub hle_n] at hbad_real
    linarith
  have hGood_ge : (1 - 2 * Real.sqrt ε) * (n : ℝ) ≤ (GoodWin.card : ℝ) := by
    have hc_le : (CleanBlk.card : ℝ) ≤ (GoodWin.card : ℝ) := Nat.cast_le.mpr hClean_le_Good
    nlinarith
  have hGood_le_ws : GoodWin.card ≤ ws.length := by simpa using Finset.card_le_univ GoodWin
  have hBadWin_le : ((ws.length - GoodWin.card : ℕ) : ℝ) ≤ 3 * Real.sqrt ε * (n : ℝ) := by
    rw [Nat.cast_sub hGood_le_ws]
    linarith
  let L := bufferConcatCandidates B_min Ein y
  have hMiss_le : (Set.ncard {i : Fin n | (i, c i) ∉ L} : ℝ) ≤
      ((n - CleanBlk.card : ℕ) : ℝ) := by
    have hsub : {i : Fin n | (i, c i) ∉ L} ⊆
        ((Finset.univ \ CleanBlk : Finset (Fin n)) : Set _) := by
      intro i hi_miss
      rw [Finset.mem_coe, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ i, fun hi_clean ↦ hi_miss ?_⟩
      rcases hclean_iso i hi_clean with ⟨r, hdec⟩
      exact ⟨ws[r.1], List.getElem_mem r.2, hdec⟩
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hnc
    exact Nat.cast_le.mpr hnc
  have hSpur_le : (Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℝ) ≤
      ((ws.length - GoodWin.card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (ncard_spurious_buffer_le_badWin hEin c y GoodWin
      fun r hr ↦ (Finset.mem_filter.mp hr).2)
  refine ⟨GoodWin, fun r hr ↦ (Finset.mem_filter.mp hr).2, hws_ub, hGood_ge, hBadWin_le, ?_⟩
  push_cast
  linarith

/-- Under an `ε` fraction of deletions (`40 * √ε < 1 / 2`, `2 / √ε ≤ m`), the number of decoding
windows in `bufferWindows ⌈20 * √ε * m⌉₊ y` lies between `(1 - 2 * √ε) * n` and
`(1 + 2 * √ε) * n`. -/
theorem length_bufferWindows_sandwich {β : Type*} [Fintype β]
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ))
    {Ein : Fin n × β → Fin m → Bool} (hEin : Function.Injective Ein)
    (hwd : ∀ p : Fin n × β, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
      ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p))
    (hCin : IsFracDeletionCode (40 * Real.sqrt ε)
      ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)))
    (c : Fin n → β) {y : List Bool}
    (hy : y ∈ fracDeletionOutputs ε
      (zeroBufferedWord ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ fun i ↦ Ein (i, c i))) :
    let B_min := ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊
    (1 - 2 * Real.sqrt ε) * (n : ℝ) ≤ ((bufferWindows B_min y).length : ℝ) ∧
    ((bufferWindows B_min y).length : ℝ) ≤ (1 + 2 * Real.sqrt ε) * (n : ℝ) := by
  classical
  intro B_min
  rcases clean_and_gap_accounting hε0 hδ_half hm_ge hEin hwd hCin c hy with
    ⟨GoodWin, _, hws_ub, hGood_ge, _, _⟩
  have hc_ws : GoodWin.card ≤ (bufferWindows B_min y).length := by
    simpa using Finset.card_le_univ GoodWin
  have hGood_le : (GoodWin.card : ℝ) ≤ ((bufferWindows B_min y).length : ℝ) :=
    Nat.cast_le.mpr hc_ws
  have hsq_nn : 0 ≤ Real.sqrt ε * (n : ℝ) := by positivity
  exact ⟨hGood_ge.trans hGood_le, by linarith⟩

/-- Under an `ε` fraction of deletions (`40 * √ε < 1 / 2`, `2 / √ε ≤ m`), at most `4 * √ε * n`
windows in `bufferWindows ⌈20 * √ε * m⌉₊ y` fail to decode to a true pair `Ein (i, c i)`. -/
theorem card_incorrect_bufferWindows_le {β : Type*} [Fintype β]
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ))
    {Ein : Fin n × β → Fin m → Bool} (hEin : Function.Injective Ein)
    (hwd : ∀ p : Fin n × β, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
      ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p))
    (hCin : IsFracDeletionCode (40 * Real.sqrt ε)
      ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)))
    (c : Fin n → β) {y : List Bool}
    (hy : y ∈ fracDeletionOutputs ε
      (zeroBufferedWord ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ fun i ↦ Ein (i, c i))) :
    let B_min := ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊
    let ws := bufferWindows B_min y
    ((Finset.univ.filter fun r : Fin ws.length ↦
        ¬ ∃ i : Fin n,
          finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))).card : ℝ) ≤
      4 * Real.sqrt ε * (n : ℝ) := by
  classical
  intro B_min ws
  rcases clean_and_gap_accounting hε0 hδ_half hm_ge hEin hwd hCin c hy with
    ⟨GoodWin, hGood_spec, _, _, hBadWin_le, _⟩
  have hsub : (Finset.univ.filter fun r : Fin ws.length ↦
      ¬ ∃ i : Fin n,
        finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))) ⊆
      Finset.univ \ GoodWin := by
    intro r hr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ r,
      fun hg ↦ (Finset.mem_filter.mp hr).2 (hGood_spec r hg)⟩
  have hcard : (Finset.univ.filter fun r : Fin ws.length ↦
      ¬ ∃ i : Fin n,
        finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))).card ≤
      ws.length - GoodWin.card := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hr : ((Finset.univ.filter fun r : Fin ws.length ↦
      ¬ ∃ i : Fin n,
        finsetDecodeDeletion (Finset.univ.image Ein) (ws[r.1]) = some (Ein (i, c i))).card : ℝ) ≤
      ((ws.length - GoodWin.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  have hsq_nn : 0 ≤ Real.sqrt ε * (n : ℝ) := by positivity
  linarith

/-- Two-stage zero-buffer + Reed–Solomon decoding uniquely recovers `c ∈ reedSolomonCode α k` from
any `ε`-deletion output whenever `(k : ℝ) + 5 * √ε * n ≤ n`. -/
theorem bufferConcatDecode_eq_some {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ))
    {α : Fin n → F} (hα : Function.Injective α) {k : ℕ}
    (hk_le : (k : ℝ) + 5 * Real.sqrt ε * (n : ℝ) ≤ (n : ℝ))
    {Ein : Fin n × F → Fin m → Bool} (hEin : Function.Injective Ein)
    (hwd : ∀ p : Fin n × F, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
      ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p))
    (hCin : IsFracDeletionCode (40 * Real.sqrt ε)
      ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)))
    {c : Fin n → F} (hc : c ∈ reedSolomonCode α k) {y : List Bool}
    (hy : y ∈ fracDeletionOutputs ε
      (zeroBufferedWord ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ fun i ↦ Ein (i, c i))) :
    bufferConcatDecode ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊ α k Ein y = some c := by
  classical
  let B_min := ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊
  let L := bufferConcatCandidates B_min Ein y
  rcases clean_and_gap_accounting hε0 hδ_half hm_ge hEin hwd hCin c hy with
    ⟨_, _, _, _, _, hms_le⟩
  have hprune := erasureCount_add_two_mul_errorCount_pruneIndexPairs_le (Set.toFinite L) c
  have hbnd_real : ((erasureCount (pruneIndexPairs L) +
      2 * errorCount c (pruneIndexPairs L) + k : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hp_r : ((erasureCount (pruneIndexPairs L) +
        2 * errorCount c (pruneIndexPairs L) : ℕ) : ℝ) ≤
        ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
          Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℕ) : ℝ) := Nat.cast_le.mpr hprune
    push_cast at hp_r hms_le ⊢
    dsimp only [L, B_min] at hp_r ⊢
    linarith
  have hbnd_nat : erasureCount (pruneIndexPairs L) +
      2 * errorCount c (pruneIndexPairs L) + k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_le.mp hbnd_real
  exact rsDecodeErrorsErasures_eq_some_of_mem hα hc hbnd_nat

/-- Under the hypotheses of `bufferConcatDecode_eq_some`, `zeroBufferedFinset` is an `ε`-fraction
deletion code. -/
theorem isFracDeletionCode_zeroBufferedFinset {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hδ_half : 40 * Real.sqrt ε < 1 / 2) (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ))
    {α : Fin n → F} (hα : Function.Injective α) {k : ℕ}
    (hk_le : (k : ℝ) + 5 * Real.sqrt ε * (n : ℝ) ≤ (n : ℝ))
    {Ein : Fin n × F → Fin m → Bool} (hEin : Function.Injective Ein)
    (hwd : ∀ p : Fin n × F, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
      ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p))
    (hCin : IsFracDeletionCode (40 * Real.sqrt ε)
      ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)))
    {Cout : Finset (Fin n → F)} (hCout : (Cout : Set (Fin n → F)) ⊆ reedSolomonCode α k) :
    IsFracDeletionCode ε
      ((zeroBufferedFinset ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ Cout Ein :
        Finset (Fin (n * m + (n - 1) * ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊) → Bool)) :
        Set (Fin (n * m + (n - 1) * ⌈40 * Real.sqrt ε * (m : ℝ)⌉₊) → Bool)) := by
  classical
  rw [isFracDeletionCode_def]
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨c₁, hc₁_mem, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨c₂, hc₂_mem, rfl⟩
  have hd₁ := bufferConcatDecode_eq_some hε0 hδ_half hm_ge hα hk_le hEin hwd hCin
    (hCout hc₁_mem) hy₁
  have hd₂ := bufferConcatDecode_eq_some hε0 hδ_half hm_ge hα hk_le hEin hwd hCin
    (hCout hc₂_mem) hy₂
  have hc_eq : c₁ = c₂ := Option.some.inj (hd₁.symm.trans hd₂)
  exact hne (congrArg (fun c ↦ zeroBufferedWord _ fun i ↦ Ein (i, c i)) hc_eq)

/-! ### Binary Entropy Upper Bound and High-Rate Binary Deletion Code Construction -/

/-- For every `δ ∈ (0, 1)`, binary entropy satisfies
`Real.qaryEntropyBase 2 δ ≤ δ * Real.logb 2 (1 / δ) + 2 * δ`. -/
theorem qaryEntropyBase_two_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.qaryEntropyBase 2 δ ≤ δ * Real.logb 2 (1 / δ) + 2 * δ := by
  rw [Real.qaryEntropyBase_eq_logb]
  have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.logb_one, mul_zero, zero_sub]
  have hlog1 : -δ * Real.logb 2 δ = δ * Real.logb 2 (1 / δ) := by
    rw [Real.logb_div (by norm_num) hδ0.ne', Real.logb_one, zero_sub, mul_neg, neg_mul]
  have hlog2 : -(1 - δ) * Real.logb 2 (1 - δ) ≤ 2 * δ := by
    have h1d_pos : 0 < 1 - δ := by linarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hinv_log : Real.log (1 / (1 - δ)) ≤ δ / (1 - δ) := by
      have hle := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - δ) by positivity)
      have hrew : 1 / (1 - δ) - 1 = δ / (1 - δ) := by field_simp; ring
      rwa [hrew] at hle
    have hmul : -(1 - δ) * Real.log (1 - δ) ≤ δ := by
      have heq : -(1 - δ) * Real.log (1 - δ) = (1 - δ) * Real.log (1 / (1 - δ)) := by
        rw [Real.log_div one_ne_zero h1d_pos.ne', Real.log_one, zero_sub, mul_neg, neg_mul]
      have hm := mul_le_mul_of_nonneg_left hinv_log h1d_pos.le
      have hsimp : (1 - δ) * (δ / (1 - δ)) = δ := by field_simp
      linarith
    rw [Real.logb, show -(1 - δ) * (Real.log (1 - δ) / Real.log 2) =
      (-(1 - δ) * Real.log (1 - δ)) / Real.log 2 by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end TauCeti
