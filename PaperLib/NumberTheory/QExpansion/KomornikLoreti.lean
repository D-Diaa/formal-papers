/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.QExpansion.Univoque

/-!
# Komornik--Loreti Base and Univoque Base-Set Characterizations

Properties of the Komornik--Loreti sequence `komornikLoretiSeq m` and base
`komornikLoretiBase m`, together with shift characterizations of `univoqueBaseSet m` and
`doublyUnivoqueBaseSet m`.

## Main declarations

* Komornik--Loreti constant: `goodWord_singleton_mid`, `komornikLoretiSeq_eq_wordDoubleSeq`,
  `komornikLoretiBase`, `komornikLoretiBase_def`, `komornikLoretiBase_mem_Ioc`,
  `komornikLoretiBase_mem_Ioo`, `alphaSeq_komornikLoretiBase`,
  `komornikLoretiBase_mem_univoqueBaseSet`, `generalizedGoldenRatio_lt_komornikLoretiBase`,
  `komornikLoretiBase_le_of_mem_univoqueBaseSet`.
* Base-set characterizations: `qReflect_mem_univoqueSeqSet_iff`,
  `alphaSeq_eq_betaSeq_of_mem_univoqueBaseSet`, `mem_univoqueBaseSet_iff_lt`,
  `mem_doublyUnivoqueBaseSet_iff`, `generalizedGoldenRatio_lt_of_mem_doublyUnivoqueBaseSet_ne`.
-/

public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Private lexicographic and shift helpers -/

private lemma lex_lt_elim {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : toLex a < toLex b) :
    ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := h

private lemma qReflect_shift_iterate {m : ℕ} (c : ℕ → Fin (m + 1)) (k : ℕ) :
    qReflect (PiNat.shift^[k] c) = PiNat.shift^[k] (qReflect c) := by
  ext i; simp [PiNat.shift_iterate_apply]

private lemma fin_val_add_one {m : ℕ} {a : Fin (m + 1)} (h : a < Fin.last m) :
    ((a + 1 : Fin (m + 1)) : ℕ) = (a : ℕ) + 1 := by
  have ha : (a : ℕ) < m := by rw [Fin.lt_def, Fin.val_last] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_sub_one {m : ℕ} {a : Fin (m + 1)} (h : 0 < a) :
    ((a - 1 : Fin (m + 1)) : ℕ) = (a : ℕ) - 1 := by
  have ha : 0 < (a : ℕ) := h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_sub, h1, Nat.add_sub_cancel]
  have hm1 : m + (a : ℕ) = (a : ℕ) - 1 + (m + 1) := by omega
  rw [hm1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma list_lex_lt_iff_exists {m : ℕ} {u v : List (Fin (m + 1))} (h : u.length = v.length) :
    List.Lex (· < ·) u v ↔
      ∃ k, ∃ (hk : k < u.length), (∀ i (hi : i < k),
        u[i]'(hi.trans hk) = v[i]'(h ▸ hi.trans hk)) ∧ u[k]'hk < v[k]'(h ▸ hk) := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst hv; simp
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have huv : u.length = v.length := by simpa using h
      constructor
      · intro hl; cases hl with
        | rel hab => exact ⟨0, Nat.zero_lt_succ _, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, hab⟩
        | cons hl' =>
          obtain ⟨k, hk, heq, hlt⟩ := (ih (v := v) huv).mp hl'
          refine ⟨k + 1, Nat.succ_lt_succ hk, fun i hi ↦ ?_, hlt⟩
          rcases i with _ | i
          · rfl
          · exact heq i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨k, hk, heq, hlt⟩
        rcases k with _ | k
        · exact List.Lex.rel hlt
        · have hab : a = b := heq 0 (Nat.zero_lt_succ k)
          subst hab; apply List.Lex.cons
          refine (ih (v := v) huv).mpr ⟨k, Nat.lt_of_succ_lt_succ hk, ?_, hlt⟩
          intro i hi; exact heq (i + 1) (Nat.succ_lt_succ hi)

private lemma list_lex_lt_of_eq_lt {m : ℕ} {u v : List (Fin (m + 1))} (h : u.length = v.length)
    {k : ℕ} (hk : k < u.length)
    (heq : ∀ i (hi : i < k), u[i]'(hi.trans hk) = v[i]'(h ▸ hi.trans hk))
    (hlt : u[k]'hk < v[k]'(h ▸ hk)) : List.Lex (· < ·) u v :=
  (list_lex_lt_iff_exists h).mpr ⟨k, hk, heq, hlt⟩

private lemma wordReflect_lex_lt_iff {m : ℕ} {u v : List (Fin (m + 1))}
    (h : u.length = v.length) :
    List.Lex (· < ·) (wordReflect u) (wordReflect v) ↔ List.Lex (· < ·) v u := by
  simp only [list_lex_lt_iff_exists (by simpa using h : (wordReflect u).length =
    (wordReflect v).length), list_lex_lt_iff_exists h.symm, wordReflect_length]
  constructor
  · rintro ⟨k, hk, heq, hlt⟩
    refine ⟨k, h ▸ hk, fun i hi ↦ ?_, ?_⟩
    · have hi' := heq i hi
      rw [wordReflect_getElem, wordReflect_getElem, Fin.rev_inj] at hi'
      exact hi'.symm
    · rw [wordReflect_getElem, wordReflect_getElem, Fin.rev_lt_rev] at hlt; exact hlt
  · rintro ⟨k, hk, heq, hlt⟩
    refine ⟨k, h.symm ▸ hk, fun i hi ↦ ?_, ?_⟩
    · rw [wordReflect_getElem, wordReflect_getElem, Fin.rev_inj]
      exact (heq i hi).symm
    · rw [wordReflect_getElem, wordReflect_getElem, Fin.rev_lt_rev]; exact hlt

private lemma list_eq_of_not_lex_of_len_eq {m : ℕ} {u v : List (Fin (m + 1))}
    (h : u.length = v.length) (h1 : ¬ List.Lex (· < ·) u v) (h2 : ¬ List.Lex (· < ·) v u) :
    u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact absurd (List.Lex.rel hab) h1
      · congr 1
        exact ih (by simpa using h) (fun hl ↦ h1 (List.Lex.cons hl))
          (fun hl ↦ h2 (List.Lex.cons hl))
      · exact absurd (List.Lex.rel hab) h2

private lemma list_not_lex_of_seq_le {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : toLex a ≤ toLex b)
    (L : ℕ) : ¬ List.Lex (· < ·) (List.ofFn fun i : Fin L ↦ b i)
      (List.ofFn fun i : Fin L ↦ a i) := by
  intro hl
  obtain ⟨k, hk, heq, hlt⟩ := (list_lex_lt_iff_exists (by simp)).mp hl
  simp only [List.length_ofFn, List.getElem_ofFn] at hk heq hlt
  exact not_le_of_gt (toLex_lt_of_eq_lt heq hlt) h

private lemma alphaSeq_zero_pos {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    0 < alphaSeq m q 0 := by
  by_contra! h0
  have hzero : alphaSeq m q 0 = 0 := le_antisymm h0 (Fin.zero_le _)
  obtain ⟨k, _, hk⟩ := isInfiniteSeq_alphaSeq hq 1
  have hsh := shift_iterate_alphaSeq_le hq k
  exact not_le_of_gt (toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
    (by rw [hzero, PiNat.shift_iterate_apply, zero_add]; exact Fin.pos_of_ne_zero hk)) hsh

/-! ### Komornik--Loreti sequence and constant -/

section KomornikLoreti

/-- For `m ≥ 1`, the singleton word `[m / 2 + 1]` is admissible (`GoodWord`). -/
theorem goodWord_singleton_mid {m : ℕ} (hm : 0 < m) :
    GoodWord ([(⟨m / 2 + 1, by omega⟩ : Fin (m + 1))]) := by
  let d : Fin (m + 1) := ⟨m / 2 + 1, by omega⟩
  refine ⟨List.cons_ne_nil d [], by simp [d, Fin.lt_def], ?_, fun j hj0 hj1 ↦ by simp at hj1; omega⟩
  refine List.Lex.rel (Fin.lt_def.mpr ?_)
  simp [Fin.val_rev]; omega

/-- For `m ≥ 1`, `komornikLoretiSeq m` coincides with the word-doubling limit
`wordDoubleSeq [m / 2 + 1]`. -/
theorem komornikLoretiSeq_eq_wordDoubleSeq {m : ℕ} (hm : 0 < m) :
    komornikLoretiSeq m = wordDoubleSeq [(⟨m / 2 + 1, by omega⟩ : Fin (m + 1))] := by
  let d : Fin (m + 1) := ⟨m / 2 + 1, by omega⟩
  have hgood := goodWord_singleton_mid hm
  have hkey : ∀ ℓ : ℕ, ∀ r (hr : r < (wordDoubleIter [d] ℓ).length),
      (wordDoubleIter [d] ℓ)[r]'hr = komornikLoretiSeq m r := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro r hr
      simp only [wordDoubleIter_zero, List.length_singleton] at hr
      obtain rfl : r = 0 := by omega
      simp only [wordDoubleIter_zero, List.getElem_singleton, komornikLoretiSeq_def,
        dite_eq_right hm.ne']
      split_ifs with hodd <;> ext <;> simp [d]
    | succ ℓ ih =>
      intro r hr
      set c := wordDoubleIter [d] ℓ
      have hc_len : c.length = 2 ^ ℓ := by simp [c, wordDoubleIter_length]
      have hgood_c := goodWord_wordDoubleIter hgood ℓ
      obtain ⟨hc_ne, hc_last, _, _⟩ := hgood_c
      have hrc_ne : wordReflect c ≠ [] := by simpa [wordReflect_def] using hc_ne
      have hrc_last : (wordReflect c).getLast hrc_ne < Fin.last m := by
        rw [List.getLast_eq_getElem]
        have h1 := wordReflect_getElem c (i := (wordReflect c).length - 1) (by
          rcases hrc : wordReflect c with _ | _
          · exact absurd hrc hrc_ne
          · simp)
        rw [h1, ← Fin.rev_zero, Fin.rev_lt_rev]
        rw [List.getLast_eq_getElem] at hc_last
        simpa only [wordReflect_length] using hc_last
      have hc1_eq : wordDoubleIter [d] (ℓ + 1) = c ++ wordInc (wordReflect c) := by
        rw [wordDoubleIter_succ, wordDouble_def]
      have h2l : (wordDoubleIter [d] (ℓ + 1)).length = 2 ^ ℓ + 2 ^ ℓ := by
        rw [hc1_eq, List.length_append, wordInc_length, wordReflect_length, hc_len]
      simp only [hc1_eq] at hr ⊢
      rcases lt_or_ge r (2 ^ ℓ) with hr1 | hr1
      · rw [List.getElem_append_left (hc_len ▸ hr1)]
        exact ih r (hc_len ▸ hr1)
      · set s := r - 2 ^ ℓ
        have hs_lt : s < 2 ^ ℓ := by
          rw [List.length_append, wordInc_length, wordReflect_length, hc_len] at hr
          omega
        have hrs : r = 2 ^ ℓ + s := by omega
        rw [List.getElem_append_right (hc_len ▸ hr1)]
        simp only [hc_len]
        have hs_eq : c[s]'(hc_len ▸ hs_lt) = komornikLoretiSeq m s := ih s (hc_len ▸ hs_lt)
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs_lt) with hs_pred | hs_last
        · have hs_inc : s + 1 < (wordReflect c).length := by rw [wordReflect_length, hc_len]; omega
          rw [wordInc_getElem_of_lt hs_inc, wordReflect_getElem, hs_eq]
          ext
          rw [Fin.val_rev, hrs]
          simp only [komornikLoretiSeq_def, dite_eq_right hm.ne']
          have htm_s : TauCeti.thueMorse (2 ^ ℓ + s) = !TauCeti.thueMorse s :=
            TauCeti.thueMorse_two_pow_add hs_lt
          have htm_s1 : TauCeti.thueMorse (2 ^ ℓ + s + 1) = !TauCeti.thueMorse (s + 1) := by
            rw [Nat.add_assoc]; exact TauCeti.thueMorse_two_pow_add (by omega)
          split_ifs with hodd
          · cases hts1 : TauCeti.thueMorse (s + 1) <;> simp [htm_s1, hts1] <;> omega
          · cases hts : TauCeti.thueMorse s <;> cases hts1 : TauCeti.thueMorse (s + 1) <;>
              simp [htm_s, htm_s1, hts, hts1] <;> omega
        · have hs_val : s = 2 ^ ℓ - 1 := hs_last
          have hlast_idx : (wordReflect c).length - 1 = s := by
            rw [wordReflect_length, hc_len, hs_val]
          have hget_last : ((wordInc (wordReflect c))[s]'(by
              rw [wordInc_length, wordReflect_length, hc_len]; exact hs_lt) : ℕ) =
              ((wordReflect c)[s]'(by rw [wordReflect_length, hc_len]; exact hs_lt) : ℕ) + 1 := by
            have hlv := wordInc_getLast_val hrc_ne hrc_last
            simp only [List.getLast_eq_getElem] at hlv
            have hincl : (wordInc (wordReflect c)).length - 1 = s := by
              rw [wordInc_length]; exact hlast_idx
            simp only [hincl, hlast_idx] at hlv
            exact hlv
          ext
          rw [hget_last, wordReflect_getElem, Fin.val_rev, hs_eq, hrs]
          simp only [komornikLoretiSeq_def, dite_eq_right hm.ne']
          have hr1_pow : 2 ^ ℓ + s + 1 = 2 ^ (ℓ + 1) := by rw [hs_val, pow_succ']; omega
          have htm_s : TauCeti.thueMorse (2 ^ ℓ + s) = !TauCeti.thueMorse s :=
            TauCeti.thueMorse_two_pow_add hs_lt
          have htm_s1 : TauCeti.thueMorse (s + 1) = true := by
            rw [show s + 1 = 2 ^ ℓ by omega, TauCeti.thueMorse_two_pow]
          have htm_r1 : TauCeti.thueMorse (2 ^ ℓ + s + 1) = true := by
            rw [hr1_pow, TauCeti.thueMorse_two_pow]
          split_ifs with hodd
          · simp [htm_s1, htm_r1]; omega
          · cases hts : TauCeti.thueMorse s <;> simp [htm_s, htm_s1, htm_r1, hts] <;> omega
  funext n
  have hlen : n < (wordDoubleIter [d] (n + 1)).length := by
    rw [wordDoubleIter_length, List.length_singleton, mul_one]
    exact Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self (n := n + 1))
  rw [wordDoubleSeq_apply_eq_iter (List.cons_ne_nil d []) (n + 1) n hlen]
  exact (hkey (n + 1) n hlen).symm

/-- The Komornik--Loreti constant `komornikLoretiBase m` (`q_{KL}(m)`): for `m ≥ 1`, the unique
base `q ∈ (1, m + 1]` with `alphaSeq m q = komornikLoretiSeq m` (defaulting to `1` at `m = 0`). -/
noncomputable def komornikLoretiBase (m : ℕ) : ℝ :=
  if hm : 0 < m then
    Classical.choose (exists_alphaSeq_eq_wordDoubleSeq (goodWord_singleton_mid hm)).exists
  else 1

theorem komornikLoretiBase_def (m : ℕ) : komornikLoretiBase m =
    if hm : 0 < m then
      Classical.choose (exists_alphaSeq_eq_wordDoubleSeq (goodWord_singleton_mid hm)).exists
    else 1 := by
  unfold komornikLoretiBase; rfl

theorem komornikLoretiBase_mem_Ioc {m : ℕ} (hm : 0 < m) :
    komornikLoretiBase m ∈ Set.Ioc 1 ((m : ℝ) + 1) := by
  simp only [komornikLoretiBase_def, hm, ↓reduceDIte]
  exact (Classical.choose_spec
    (exists_alphaSeq_eq_wordDoubleSeq (goodWord_singleton_mid hm)).exists).1

theorem alphaSeq_komornikLoretiBase {m : ℕ} (hm : 0 < m) :
    alphaSeq m (komornikLoretiBase m) = komornikLoretiSeq m := by
  simp only [komornikLoretiBase_def, hm, ↓reduceDIte, komornikLoretiSeq_eq_wordDoubleSeq hm]
  exact (Classical.choose_spec
    (exists_alphaSeq_eq_wordDoubleSeq (goodWord_singleton_mid hm)).exists).2

theorem komornikLoretiBase_mem_univoqueBaseSet {m : ℕ} (hm : 0 < m) :
    komornikLoretiBase m ∈ univoqueBaseSet m := by
  have hmem := komornikLoretiBase_mem_Ioc hm
  have hα := alphaSeq_komornikLoretiBase hm
  rw [komornikLoretiSeq_eq_wordDoubleSeq hm] at hα
  have hws := wordDoubleSeq_mem_univoqueSeqSet (goodWord_singleton_mid hm) hmem hα
  rw [mem_univoqueSeqSet_iff, ← hα, qEval_alphaSeq hmem] at hws
  exact ⟨hmem, hws⟩

theorem komornikLoretiBase_mem_Ioo {m : ℕ} (hm : 0 < m) :
    komornikLoretiBase m ∈ Set.Ioo 1 ((m : ℝ) + 1) := by
  have hmem := komornikLoretiBase_mem_Ioc hm
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  have hα := alphaSeq_komornikLoretiBase hm
  rw [heq, alphaSeq_upper, komornikLoretiSeq_eq_wordDoubleSeq hm] at hα
  have hd := (wordDoubleSeq_isDoublyInfinite (goodWord_singleton_mid hm)).2
  rw [← hα, qReflect_const_last] at hd
  exact not_isInfiniteSeq_const_zero hd

theorem generalizedGoldenRatio_lt_komornikLoretiBase {m : ℕ} (hm : 0 < m) :
    generalizedGoldenRatio m < komornikLoretiBase m := by
  by_contra! hle
  have hq := komornikLoretiBase_mem_Ioo hm
  have h1 := univoqueSet_eq_endpoints_of_le_generalizedGoldenRatio hm ⟨hq.1, hle⟩
  have hmem := (komornikLoretiBase_mem_univoqueBaseSet hm).2
  rw [h1] at hmem
  rcases hmem with h0 | hm1
  · exact one_ne_zero h0
  · rw [Set.mem_singleton_iff] at hm1
    have hq1 : 0 < komornikLoretiBase m - 1 := sub_pos.mpr hq.1
    rw [eq_div_iff hq1.ne', one_mul] at hm1
    linarith [hq.2]

end KomornikLoreti

/-! ### Shift characterizations of univoque, doubly univoque, and closure base sets -/

section BaseCharacterizations

theorem qReflect_mem_univoqueSeqSet_iff {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)} :
    qReflect c ∈ univoqueSeqSet m q ↔ c ∈ univoqueSeqSet m q := by
  simp only [mem_univoqueSeqSet_iff, mem_univoqueSet_iff, qEval_qReflect hq.1]
  constructor
  · rintro ⟨_, a, ha, ha_u⟩
    refine ⟨qEval_mem_qInterval hq.1 c, c, rfl, fun d hd ↦ ?_⟩
    have hqd : qEval m q (qReflect d) = (m : ℝ) / (q - 1) - qEval m q c := by
      rw [qEval_qReflect hq.1, hd]
    have hqc : qEval m q (qReflect c) = (m : ℝ) / (q - 1) - qEval m q c := by
      rw [qEval_qReflect hq.1]
    exact qReflect_injective ((ha_u _ hqd).trans (ha_u _ hqc).symm)
  · rintro ⟨_, a, ha, ha_u⟩
    have hmem_rc : (m : ℝ) / (q - 1) - qEval m q c ∈ qInterval m q := by
      rw [← qEval_qReflect hq.1 c]; exact qEval_mem_qInterval hq.1 (qReflect c)
    refine ⟨hmem_rc, qReflect c, qEval_qReflect hq.1 c, fun d hd ↦ ?_⟩
    have hqd : qEval m q (qReflect d) = qEval m q c := by
      rw [qEval_qReflect hq.1, hd]; ring
    exact qReflect_injective (by
      have := (ha_u (qReflect d) hqd).trans (ha_u c rfl).symm
      rw [qReflect_qReflect]; exact this)

theorem alphaSeq_eq_betaSeq_of_mem_univoqueBaseSet {m : ℕ} {q : ℝ}
    (hq : q ∈ univoqueBaseSet m) : alphaSeq m q = betaSeq m q := by
  obtain ⟨hq_mem, _, c, _, hc_u⟩ := hq
  exact (hc_u _ (qEval_alphaSeq hq_mem)).trans (hc_u _ (qEval_betaSeq hq_mem)).symm

/-- `q ∈ 𝒰_m \ {m + 1}` iff `q ∈ (1, m + 1)` and `qReflect (α q) < σ^n (α q) < α q`
for all `n ≥ 1`. -/
theorem mem_univoqueBaseSet_iff_lt {m : ℕ} {q : ℝ} :
    q ∈ univoqueBaseSet m \ {(m : ℝ) + 1} ↔
      q ∈ Set.Ioo 1 ((m : ℝ) + 1) ∧ ∀ n : ℕ, 1 ≤ n →
        toLex (qReflect (alphaSeq m q)) < toLex (PiNat.shift^[n] (alphaSeq m q)) ∧
          toLex (PiNat.shift^[n] (alphaSeq m q)) < toLex (alphaSeq m q) := by
  constructor
  · rintro ⟨⟨hq_mem, h1u⟩, hne⟩
    have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq_mem.1, lt_of_le_of_ne hq_mem.2 hne⟩
    have hα_u : alphaSeq m q ∈ univoqueSeqSet m q := by
      rwa [mem_univoqueSeqSet_iff, qEval_alphaSeq hq_mem]
    rw [mem_univoqueSeqSet_iff_prefix_ne hq_mem] at hα_u
    have ha0 : alphaSeq m q 0 ≠ 0 := (alphaSeq_zero_pos hq_mem).ne'
    have hlt_m : ∃ k : ℕ, alphaSeq m q k < Fin.last m := by
      by_contra! hall
      have hconst : alphaSeq m q = fun _ ↦ Fin.last m :=
        funext fun k ↦ le_antisymm (Fin.le_last _) (hall k)
      have hev := qEval_alphaSeq hq_mem
      rw [hconst, qEval_const_last hq_mem.1] at hev
      have hq1 : (0 : ℝ) < q - 1 := sub_pos.mpr hq_mem.1
      rw [div_eq_iff hq1.ne', one_mul] at hev
      linarith [hq_ioo.2]
    let k0 := Nat.find hlt_m
    have hk0_spec : alphaSeq m q k0 < Fin.last m := Nat.find_spec hlt_m
    refine ⟨hq_ioo, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have h1 := hα_u.2 n ⟨0, hn, ha0⟩
      simpa only [qReflect_qReflect] using toLex_qReflect_lt_iff.mpr h1
    · rcases lt_or_ge k0 n with hkn | hnk
      · exact hα_u.1 n ⟨k0, hkn, hk0_spec.ne⟩
      · have hk0_sub : k0 - n < k0 := by omega
        refine toLex_lt_of_eq_lt (k := k0 - n) (fun i hi ↦ ?_) ?_
        · have hi1 : i + n < k0 := by omega
          have hi2 : i < k0 := by omega
          have h1 : alphaSeq m q (i + n) = Fin.last m :=
            le_antisymm (Fin.le_last _) (not_lt.mp (Nat.find_min hlt_m hi1))
          have h2 : alphaSeq m q i = Fin.last m :=
            le_antisymm (Fin.le_last _) (not_lt.mp (Nat.find_min hlt_m hi2))
          rw [PiNat.shift_iterate_apply, h1, h2]
        · have h2 : alphaSeq m q (k0 - n) = Fin.last m :=
            le_antisymm (Fin.le_last _) (not_lt.mp (Nat.find_min hlt_m hk0_sub))
          rw [PiNat.shift_iterate_apply, show k0 - n + n = k0 by omega, h2]
          exact hk0_spec
  · rintro ⟨hq_ioo, hsh⟩
    have hq_mem := Ioo_subset_Ioc_self hq_ioo
    refine ⟨⟨hq_mem, ?_⟩, hq_ioo.2.ne⟩
    rw [← qEval_alphaSeq hq_mem, ← mem_univoqueSeqSet_iff, mem_univoqueSeqSet_iff_prefix_ne hq_mem]
    refine ⟨fun k ⟨_, _, _⟩ ↦ ?_, fun k ⟨_, _, _⟩ ↦ ?_⟩
    · exact (hsh k (by omega)).2
    · simpa only [qReflect_qReflect] using toLex_qReflect_lt_iff.mpr (hsh k (by omega)).1

/-- `komornikLoretiBase m` is the minimum of `univoqueBaseSet m` for `m ≥ 1`. -/
theorem komornikLoretiBase_le_of_mem_univoqueBaseSet {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ univoqueBaseSet m) : komornikLoretiBase m ≤ q := by
  have hkl_mem := komornikLoretiBase_mem_Ioo hm
  rcases eq_or_ne q ((m : ℝ) + 1) with rfl | hne
  · exact hkl_mem.2.le
  · obtain ⟨hq_ioo, hsh⟩ := mem_univoqueBaseSet_iff_lt.mp ⟨hq, hne⟩
    set a := alphaSeq m q
    let d0 : Fin (m + 1) := ⟨m / 2 + 1, by omega⟩
    have ha0_ge : d0 ≤ a 0 := by
      by_contra! hlt
      have h0_lt : (a 0 : ℕ) ≤ m / 2 := by
        have : (a 0 : ℕ) < (d0 : ℕ) := hlt; dsimp [d0] at this; omega
      have hrev_ge : (a 0 : ℕ) ≤ ((a 0).rev : ℕ) := by rw [Fin.val_rev]; omega
      rcases lt_or_eq_of_le hrev_ge with hlt_r | heq_r
      · have hlt_a : toLex a < toLex (qReflect a) := toLex_lt_of_eq_lt (k := 0)
          (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) (Fin.lt_def.mpr hlt_r)
        exact lt_asymm ((hsh 1 le_rfl).1.trans (hsh 1 le_rfl).2) hlt_a
      · have hconst : ∀ n : ℕ, a n = a 0 := fun n ↦ by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rfl
          · have hlo : toLex (qReflect a) < toLex (PiNat.shift^[n] a) := (hsh n hn).1
            have hup : toLex (PiNat.shift^[n] a) < toLex a := (hsh n hn).2
            have hge0 : (a 0).rev ≤ a n := by
              by_contra! hlt0
              exact lt_asymm hlo (toLex_lt_of_eq_lt (k := 0)
                (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
                (by simpa [PiNat.shift_iterate_apply, qReflect_apply] using hlt0))
            have hle0 : a n ≤ a 0 := by
              by_contra! hgt0
              exact lt_asymm hup (toLex_lt_of_eq_lt (k := 0)
                (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
                (by simpa [PiNat.shift_iterate_apply] using hgt0))
            exact le_antisymm hle0 (le_trans (Fin.ext heq_r).le hge0)
        have heq1 : PiNat.shift^[1] a = a := funext fun n ↦ by
          rw [PiNat.shift_iterate_apply, hconst (n + 1), hconst n]
        exact absurd heq1 (hsh 1 le_rfl).2.ne
    have hstep : toLex (wordDoubleSeq [d0]) ≤ toLex a := by
      rcases lt_or_eq_of_le ha0_ge with hlt0 | heq0
      · refine le_of_lt (toLex_lt_of_eq_lt (k := 0)
          (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_)
        have hw0 : wordDoubleSeq [d0] 0 = d0 := by
          rw [wordDoubleSeq_apply_eq_iter (List.cons_ne_nil d0 []) 0 0 (by simp)]
          rfl
        rwa [hw0]
      · have hgood := goodWord_singleton_mid hm
        have hind : ∀ ℓ : ℕ, toLex (wordDoubleSeq [d0]) < toLex a ∨
            ∀ i (hi : i < (wordDoubleIter [d0] ℓ).length),
              a i = (wordDoubleIter [d0] ℓ)[i]'hi := by
          intro ℓ
          induction ℓ with
          | zero =>
            right; intro i hi
            simp only [wordDoubleIter_zero, List.length_singleton] at hi
            obtain rfl : i = 0 := by omega
            exact heq0.symm
          | succ ℓ ih =>
            rcases ih with hlt | hpref
            · exact Or.inl hlt
            · set c := wordDoubleIter [d0] ℓ
              have hc_len : c.length = 2 ^ ℓ := by simp [c, wordDoubleIter_length]
              have hgood_c := goodWord_wordDoubleIter hgood ℓ
              obtain ⟨hc_ne, hc_last, _, _⟩ := hgood_c
              have hrc_ne : wordReflect c ≠ [] := by simpa [wordReflect_def] using hc_ne
              have hrc_last : (wordReflect c).getLast hrc_ne < Fin.last m := by
                rw [List.getLast_eq_getElem]
                have h1 := wordReflect_getElem c (i := (wordReflect c).length - 1) (by
                  rcases hrc : wordReflect c with _ | _
                  · exact absurd hrc hrc_ne
                  · simp)
                rw [h1, ← Fin.rev_zero, Fin.rev_lt_rev]
                rw [List.getLast_eq_getElem] at hc_last
                simpa only [wordReflect_length] using hc_last
              have hc1_eq : wordDoubleIter [d0] (ℓ + 1) = c ++ wordInc (wordReflect c) := by
                rw [wordDoubleIter_succ, wordDouble_def]
              have hc1_len : (wordDoubleIter [d0] (ℓ + 1)).length = 2 ^ ℓ + 2 ^ ℓ := by
                rw [hc1_eq, List.length_append, wordInc_length, wordReflect_length, hc_len]
              have hwd_eq : ∀ i (hi : i < (wordDoubleIter [d0] (ℓ + 1)).length),
                  wordDoubleSeq [d0] i = (wordDoubleIter [d0] (ℓ + 1))[i]'hi := fun i hi ↦
                wordDoubleSeq_apply_eq_iter (List.cons_ne_nil d0 []) (ℓ + 1) i hi
              by_cases hex : ∃ i : ℕ, ∃ (hi : i < 2 ^ ℓ),
                  (wordReflect c)[i]'(by rw [wordReflect_length, hc_len]; exact hi) ≠
                    a (2 ^ ℓ + i)
              · let k := Nat.find hex
                have hk_spec : ∃ (hk : k < 2 ^ ℓ),
                    (wordReflect c)[k]'(by rw [wordReflect_length, hc_len]; exact hk) ≠
                      a (2 ^ ℓ + k) := Nat.find_spec hex
                obtain ⟨hk_lt, hk_ne⟩ := hk_spec
                have hk_min : ∀ j (hj : j < k),
                    (wordReflect c)[j]'(by rw [wordReflect_length, hc_len]; exact hj.trans hk_lt) =
                      a (2 ^ ℓ + j) := fun j hj ↦ by
                  by_contra hne
                  exact Nat.find_min hex hj ⟨hj.trans hk_lt, hne⟩
                have hk_gt : (wordReflect c)[k]'(by rw [wordReflect_length, hc_len]; exact hk_lt) <
                    a (2 ^ ℓ + k) := by
                  refine lt_of_le_of_ne ?_ hk_ne
                  by_contra! hlt_k
                  have hlt_sh : toLex (PiNat.shift^[2 ^ ℓ] a) < toLex (qReflect a) := by
                    refine toLex_lt_of_eq_lt (k := k) (fun j hj ↦ ?_) ?_
                    · rw [PiNat.shift_iterate_apply, qReflect_apply,
                        hpref j (hc_len ▸ hj.trans hk_lt), Nat.add_comm j (2 ^ ℓ)]
                      have h1 := hk_min j hj
                      rw [wordReflect_getElem] at h1
                      exact h1.symm
                    · rw [PiNat.shift_iterate_apply, qReflect_apply,
                        hpref k (hc_len ▸ hk_lt), Nat.add_comm k (2 ^ ℓ)]
                      have h1 := hlt_k
                      rw [wordReflect_getElem] at h1
                      exact h1
                  exact lt_asymm (hsh (2 ^ ℓ) (Nat.one_le_two_pow)).1 hlt_sh
                rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk_lt) with hk_pred | hk_last
                · left
                  refine toLex_lt_of_eq_lt (k := 2 ^ ℓ + k) (fun i hi ↦ ?_) ?_
                  · have hi_len : i < (wordDoubleIter [d0] (ℓ + 1)).length := by omega
                    rw [hwd_eq i hi_len]
                    simp only [hc1_eq]
                    rcases lt_or_ge i (2 ^ ℓ) with hi1 | hi1
                    · rw [List.getElem_append_left (hc_len ▸ hi1), hpref i (hc_len ▸ hi1)]
                    · rw [List.getElem_append_right (hc_len ▸ hi1)]
                      simp only [hc_len]
                      rw [wordInc_getElem_of_lt (by rw [wordReflect_length, hc_len]; omega),
                        hk_min (i - 2 ^ ℓ) (by omega), show 2 ^ ℓ + (i - 2 ^ ℓ) = i by omega]
                  · have hk_len : 2 ^ ℓ + k < (wordDoubleIter [d0] (ℓ + 1)).length := by omega
                    rw [hwd_eq _ hk_len]
                    simp only [hc1_eq]
                    rw [List.getElem_append_right (by rw [hc_len]; omega)]
                    simp only [hc_len, Nat.add_sub_cancel_left]
                    rw [wordInc_getElem_of_lt (by rw [wordReflect_length, hc_len]; omega)]
                    exact hk_gt
                · have hk_eq_last : k = 2 ^ ℓ - 1 := hk_last
                  have hinc_last : ((wordInc (wordReflect c))[k]'(by
                      rw [wordInc_length, wordReflect_length, hc_len]; exact hk_lt) : ℕ) =
                      ((wordReflect c)[k]'(by
                        rw [wordReflect_length, hc_len]; exact hk_lt) : ℕ) + 1 := by
                    have hlv := wordInc_getLast_val hrc_ne hrc_last
                    simp only [List.getLast_eq_getElem] at hlv
                    have hrcl : (wordReflect c).length - 1 = k := by
                      rw [wordReflect_length, hc_len, hk_eq_last]
                    have hincl : (wordInc (wordReflect c)).length - 1 = k := by
                      rw [wordInc_length]; exact hrcl
                    simp only [hincl, hrcl] at hlv
                    exact hlv
                  have hle_last : (wordInc (wordReflect c))[k]'(by
                      rw [wordInc_length, wordReflect_length, hc_len]; exact hk_lt) ≤
                      a (2 ^ ℓ + k) := by
                    rw [Fin.le_def, hinc_last]; exact hk_gt
                  rcases lt_or_eq_of_le hle_last with hlt_last | heq_last
                  · left
                    refine toLex_lt_of_eq_lt (k := 2 ^ ℓ + k) (fun i hi ↦ ?_) ?_
                    · have hi_len : i < (wordDoubleIter [d0] (ℓ + 1)).length := by omega
                      rw [hwd_eq i hi_len]
                      simp only [hc1_eq]
                      rcases lt_or_ge i (2 ^ ℓ) with hi1 | hi1
                      · rw [List.getElem_append_left (hc_len ▸ hi1), hpref i (hc_len ▸ hi1)]
                      · rw [List.getElem_append_right (hc_len ▸ hi1)]
                        simp only [hc_len]
                        rw [wordInc_getElem_of_lt (by rw [wordReflect_length, hc_len]; omega),
                          hk_min (i - 2 ^ ℓ) (by omega), show 2 ^ ℓ + (i - 2 ^ ℓ) = i by omega]
                    · have hk_len : 2 ^ ℓ + k < (wordDoubleIter [d0] (ℓ + 1)).length := by omega
                      rw [hwd_eq _ hk_len]
                      simp only [hc1_eq]
                      rw [List.getElem_append_right (by rw [hc_len]; omega)]
                      simp only [hc_len, Nat.add_sub_cancel_left]
                      exact hlt_last
                  · right
                    intro i hi
                    simp only [hc1_eq] at hi ⊢
                    rcases lt_or_ge i (2 ^ ℓ) with hi1 | hi1
                    · rw [List.getElem_append_left (hc_len ▸ hi1), hpref i (hc_len ▸ hi1)]
                    · rw [List.getElem_append_right (hc_len ▸ hi1)]
                      simp only [hc_len]
                      have hi2 : i - 2 ^ ℓ ≤ k := by
                        rw [List.length_append, wordInc_length, wordReflect_length, hc_len] at hi
                        omega
                      rcases lt_or_eq_of_le hi2 with hi_lt | hi_eq
                      · rw [wordInc_getElem_of_lt (by rw [wordReflect_length, hc_len]; omega),
                          hk_min _ hi_lt, show 2 ^ ℓ + (i - 2 ^ ℓ) = i by omega]
                      · simp only [hi_eq, heq_last, show 2 ^ ℓ + k = i by omega]
              · push Not at hex
                exfalso
                have h2l_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
                let P : ℕ := 2 ^ (ℓ + 1)
                have hP_pos : 0 < P := Nat.two_pow_pos (ℓ + 1)
                have hP_eq : P = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
                let b : ℕ → Fin (m + 1) := fun n ↦
                  if (n / 2 ^ ℓ) % 2 = 0 then
                    c[n % 2 ^ ℓ]'(by rw [hc_len]; exact Nat.mod_lt n h2l_pos)
                  else (c[n % 2 ^ ℓ]'(by rw [hc_len]; exact Nat.mod_lt n h2l_pos)).rev
                have hb_per : ∀ n : ℕ, b (n + P) = b n := fun n ↦ by
                  have hdiv : (n + P) / 2 ^ ℓ = n / 2 ^ ℓ + 2 := by
                    rw [hP_eq, mul_comm 2 (2 ^ ℓ), Nat.add_mul_div_left _ _ h2l_pos]
                  have hmod : (n + P) % 2 ^ ℓ = n % 2 ^ ℓ := by
                    rw [hP_eq, mul_comm 2 (2 ^ ℓ)]
                    exact Nat.add_mul_mod_self_left n (2 ^ ℓ) 2
                  simp only [b, hdiv, hmod, Nat.add_mod_right]
                have hb_ref : ∀ n : ℕ, (b n).rev = b (n + 2 ^ ℓ) := fun n ↦ by
                  have hdiv : (n + 2 ^ ℓ) / 2 ^ ℓ = n / 2 ^ ℓ + 1 :=
                    Nat.add_div_right n h2l_pos
                  have hmod : (n + 2 ^ ℓ) % 2 ^ ℓ = n % 2 ^ ℓ := Nat.add_mod_right n (2 ^ ℓ)
                  simp only [b, hdiv, hmod]
                  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ ℓ) with h | h
                  · have h1 : (n / 2 ^ ℓ + 1) % 2 ≠ 0 := by omega
                    simp [h, h1]
                  · have hn : (n / 2 ^ ℓ) % 2 ≠ 0 := by omega
                    have h1 : (n / 2 ^ ℓ + 1) % 2 = 0 := by omega
                    simp [hn, h1]
                have hab : ∀ n : ℕ, a n = b n := fun n ↦ by
                  induction n using Nat.strong_induction_on with | _ n ihn =>
                    rcases lt_or_ge n P with hn_lt | hn_ge
                    · rcases lt_or_ge n (2 ^ ℓ) with hn1 | hn1
                      · have hdiv : n / 2 ^ ℓ = 0 := Nat.div_eq_of_lt hn1
                        have hmod : n % 2 ^ ℓ = n := Nat.mod_eq_of_lt hn1
                        simp only [b, hdiv, Nat.zero_mod, ↓reduceIte, hmod]
                        exact hpref n (hc_len ▸ hn1)
                      · have hdiv : n / 2 ^ ℓ = 1 := by
                          have : 2 ^ ℓ * 1 ≤ n := by omega
                          have : n < 2 ^ ℓ * 2 := by rw [← pow_succ]; exact hn_lt
                          exact Nat.div_eq_of_lt_le (by omega) (by omega)
                        have hmod : n % 2 ^ ℓ = n - 2 ^ ℓ := by
                          rw [Nat.mod_eq_sub_mod hn1, Nat.mod_eq_of_lt (by omega)]
                        simp only [b, hdiv, Nat.one_mod, one_ne_zero, ↓reduceIte, hmod]
                        have h1 := hex (n - 2 ^ ℓ) (by omega)
                        rw [wordReflect_getElem, show 2 ^ ℓ + (n - 2 ^ ℓ) = n by omega] at h1
                        exact h1.symm
                    · have hup_n : a n ≤ b n := by
                        have hsh_p := (hsh P hP_pos).2
                        by_contra! hgt
                        exact lt_asymm hsh_p (toLex_lt_of_eq_lt (k := n - P) (fun i hi ↦ by
                          rw [PiNat.shift_iterate_apply, Nat.add_comm i P,
                            ihn i (by omega), ihn (P + i) (by omega), Nat.add_comm P i, hb_per i])
                          (by
                            rw [PiNat.shift_iterate_apply, show n - P + P = n by omega,
                              ihn (n - P) (by omega), ← hb_per (n - P),
                              show n - P + P = n by omega]
                            exact hgt))
                      have hlo_n : b n ≤ a n := by
                        have hsh_ref := (hsh (2 ^ ℓ) h2l_pos).1
                        by_contra! hlt
                        exact lt_asymm hsh_ref (toLex_lt_of_eq_lt (k := n - 2 ^ ℓ) (fun i hi ↦ by
                          rw [PiNat.shift_iterate_apply, qReflect_apply, Nat.add_comm i (2 ^ ℓ),
                            ihn i (by omega), ihn (2 ^ ℓ + i) (by omega), Nat.add_comm (2 ^ ℓ) i,
                            hb_ref i])
                          (by
                            rw [PiNat.shift_iterate_apply, qReflect_apply,
                              show n - 2 ^ ℓ + 2 ^ ℓ = n by omega,
                              ihn (n - 2 ^ ℓ) (by omega), hb_ref (n - 2 ^ ℓ),
                              show n - 2 ^ ℓ + 2 ^ ℓ = n by omega]
                            exact hlt))
                      exact le_antisymm hup_n hlo_n
                have hper_a : PiNat.shift^[P] a = a := funext fun n ↦ by
                  rw [PiNat.shift_iterate_apply, hab (n + P), hab n, hb_per n]
                exact absurd hper_a (hsh P hP_pos).2.ne
        by_cases hlt : toLex (wordDoubleSeq [d0]) < toLex a
        · exact le_of_lt hlt
        · refine le_of_eq (congrArg toLex (funext fun n ↦ ?_))
          have hℓ : n < (wordDoubleIter [d0] (n + 1)).length := by
            rw [wordDoubleIter_length, List.length_singleton, mul_one]
            exact Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self (n := n + 1))
          rcases hind (n + 1) with hlt' | hpref'
          · exact absurd hlt' hlt
          · rw [wordDoubleSeq_apply_eq_iter (List.cons_ne_nil d0 []) (n + 1) n hℓ]
            exact (hpref' n hℓ).symm
    have hα_kl : alphaSeq m (komornikLoretiBase m) = wordDoubleSeq [d0] := by
      rw [alphaSeq_komornikLoretiBase hm, komornikLoretiSeq_eq_wordDoubleSeq hm]
    rw [← hα_kl] at hstep
    by_contra! hgt
    exact not_le_of_gt (alphaSeq_strictMonoOn (Ioo_subset_Ioc_self hq_ioo)
      (Ioo_subset_Ioc_self hkl_mem) hgt) hstep

/-- Shift characterization of the doubly univoque base set `𝒱_m`:
`q ∈ 𝒱_m` iff `q ∈ (1, m + 1]` and `qReflect (α q) ≤ σ^n (α q) ≤ α q` for all `n ≥ 1`. -/
theorem mem_doublyUnivoqueBaseSet_iff {m : ℕ} {q : ℝ} :
    q ∈ doublyUnivoqueBaseSet m ↔
      q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ ∀ n : ℕ, 1 ≤ n →
        toLex (qReflect (alphaSeq m q)) ≤ toLex (PiNat.shift^[n] (alphaSeq m q)) ∧
          toLex (PiNat.shift^[n] (alphaSeq m q)) ≤ toLex (alphaSeq m q) := by
  constructor
  · rintro ⟨hq_mem, h1v⟩
    refine ⟨hq_mem, fun n hn ↦ ⟨?_, shift_iterate_alphaSeq_le hq_mem n⟩⟩
    rcases eq_or_lt_of_le hq_mem.2 with rfl | hq_lt
    · have hm : 0 < m := by
        by_contra! hm0; obtain rfl : m = 0 := by omega
        have hm0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
        linarith [hq_mem.1]
      rw [alphaSeq_upper, qReflect_const_last]
      refine le_of_lt (toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_)
      rw [PiNat.shift_iterate_apply]
      exact Fin.lt_def.mpr hm
    · have hm : 0 < m := by
        by_contra! hm0; obtain rfl : m = 0 := by omega
        have hm0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
        linarith [hq_mem.1, hq_lt]
      have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq_mem.1, hq_lt⟩
      by_contra! hlt
      set a := alphaSeq m q
      have hlt_ref : toLex a < toLex (qReflect (PiNat.shift^[n] a)) := by
        have h1 : toLex (qReflect (qReflect (PiNat.shift^[n] a))) < toLex (qReflect a) := by
          rw [qReflect_qReflect]; exact hlt
        exact toLex_qReflect_lt_iff.mp h1
      have hex_pos : ∃ r < n, 0 < a r := ⟨0, hn, alphaSeq_zero_pos hq_mem⟩
      let S := (Finset.range n).filter fun r ↦ 0 < a r
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,
        alphaSeq_zero_pos hq_mem⟩⟩
      let r := S.max' hS_ne
      have hr_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
      have hr_lt : r < n := Finset.mem_range.mp hr_mem.1
      have hr_pos : 0 < a r := hr_mem.2
      have hr_zero : ∀ i, r < i → i < n → a i = 0 := fun i hri hin ↦ by
        by_contra hne
        have hmem_i : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,
          Fin.pos_of_ne_zero hne⟩
        exact absurd (S.le_max' i hmem_i) (not_le_of_gt hri)
      set c := qReflect (PiNat.shift^[r + 1] a)
      have hc_apply : ∀ j : ℕ, c j = (a (j + (r + 1))).rev := fun j ↦ by
        simp [c, qReflect_apply, PiNat.shift_iterate_apply, Nat.add_assoc]
      have hc_gt : toLex a < toLex c := by
        by_cases hex_lt : ∃ i < n - (r + 1), a i < Fin.last m
        · let i := Nat.find hex_lt
          have hi_spec := Nat.find_spec hex_lt
          refine toLex_lt_of_eq_lt (k := i) (fun j hj ↦ ?_) ?_
          · have hj_last : a j = Fin.last m :=
              le_antisymm (Fin.le_last _) (not_lt.mp fun hlt_j ↦
                Nat.find_min hex_lt hj ⟨by omega, hlt_j⟩)
            have hzr : a (r + 1 + j) = 0 := hr_zero (r + 1 + j) (by omega) (by omega)
            rw [hj_last, hc_apply j, Nat.add_comm j (r + 1), hzr, Fin.rev_zero]
          · have hzr : a (r + 1 + i) = 0 := hr_zero (r + 1 + i) (by omega) (by omega)
            rw [hc_apply i, Nat.add_comm i (r + 1), hzr, Fin.rev_zero]
            exact hi_spec.2
        · push Not at hex_lt
          set t := n - (r + 1)
          let w : List (Fin (m + 1)) := List.replicate t (Fin.last m)
          have ha_eq : a = PiNat.prependWord w (PiNat.shift^[t] a) := by
            ext j
            rcases lt_or_ge j t with hjt | hjt
            · rw [PiNat.prependWord_apply_of_lt (by simpa [w] using hjt)]
              simp only [w, List.getElem_replicate]
              exact le_antisymm (Fin.le_last _) (hex_lt j hjt)
            · rw [PiNat.prependWord_apply_of_le (by simpa [w] using hjt),
                PiNat.shift_iterate_apply]
              simp only [w, List.length_replicate]
              rw [show j - t + t = j by omega]
          have hc_eq : c = PiNat.prependWord w (qReflect (PiNat.shift^[n] a)) := by
            ext j
            rcases lt_or_ge j t with hjt | hjt
            · rw [PiNat.prependWord_apply_of_lt (by simpa [w] using hjt)]
              simp only [w, List.getElem_replicate]
              have hzr : a (r + 1 + j) = 0 := hr_zero (r + 1 + j) (by omega) (by omega)
              rw [hc_apply j, Nat.add_comm j (r + 1), hzr, Fin.rev_zero]
            · rw [PiNat.prependWord_apply_of_le (by simpa [w] using hjt), qReflect_apply,
                PiNat.shift_iterate_apply]
              simp only [w, List.length_replicate]
              rw [hc_apply j, show j - t + n = j + (r + 1) by omega]
          rw [ha_eq, hc_eq, toLex_prependWord_lt_prependWord_iff]
          exact lt_of_le_of_lt (shift_iterate_alphaSeq_le hq_mem t) hlt_ref
      have hc_dinf : IsDoublyInfinite c := by
        rw [show c = qReflect (PiNat.shift^[r + 1] a) from rfl, isDoublyInfinite_qReflect_iff]
        have hsh_dinf : ∀ k : ℕ, IsDoublyInfinite (PiNat.shift^[k] a) := fun k ↦ by
          induction k with
          | zero => exact isDoublyInfinite_alphaSeq hq_ioo
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact isDoublyInfinite_shift_iff.mpr ih
        exact hsh_dinf (r + 1)
      set y := qEval m q c
      have hy_mem : y ∈ Set.Ioc 0 ((m : ℝ) / (q - 1)) := by
        refine ⟨lt_of_le_of_ne (qEval_nonneg hq_mem.1 c) fun hy0 ↦ ?_, qEval_le hq_mem.1 c⟩
        have hc0 := (qEval_eq_zero_iff hq_mem.1).mp hy0.symm
        obtain ⟨k, _, hk⟩ := hc_dinf.1 0
        exact hk (congrFun hc0 k)
      have hc_le_qg : toLex c ≤ toLex (quasiGreedySeq m q y) :=
        quasiGreedySeq_eq_max hq_mem hy_mem hc_dinf.1 rfl
      have hqg_lt : toLex (quasiGreedySeq m q 1) < toLex (quasiGreedySeq m q y) := by
        rw [← alphaSeq_def]
        exact lt_of_lt_of_le hc_gt hc_le_qg
      have hy_gt_one : 1 < y := by
        by_contra! hy_le
        rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
        · exact lt_asymm hqg_lt (quasiGreedySeq_strictMono hq_mem hy_mem
            ⟨zero_lt_one, by rw [le_div_iff₀ (sub_pos.mpr hq_mem.1)]; linarith [hq_mem.2]⟩ hy_lt)
        · rw [hy_eq] at hqg_lt; exact lt_irrefl _ hqg_lt
      set z := 1 + qEval m q (PiNat.shift^[r + 1] a)
      have hz_ioo : z ∈ Set.Ioo 0 ((m : ℝ) / (q - 1)) := by
        refine ⟨by linarith [qEval_nonneg hq_mem.1 (PiNat.shift^[r + 1] a)], ?_⟩
        have hy_eq : y = (m : ℝ) / (q - 1) - qEval m q (PiNat.shift^[r + 1] a) :=
          qEval_qReflect hq_mem.1 (PiNat.shift^[r + 1] a)
        linarith
      let w0 : List (Fin (m + 1)) := List.ofFn fun i : Fin r ↦ a i
      let w1 : List (Fin (m + 1)) := w0 ++ [a r - 1]
      let b : ℕ → Fin (m + 1) := PiNat.prependWord w1 (quasiGreedySeq m q z)
      have hb_dinf : IsDoublyInfinite b :=
        (isDoublyInfinite_prependWord_iff w1).mpr (isDoublyInfinite_quasiGreedySeq hq_ioo hz_ioo)
      have hb_eval : qEval m q b = 1 := by
        have ha_prep : a = PiNat.prependWord (w0 ++ [a r]) (PiNat.shift^[r + 1] a) := by
          ext i
          rcases lt_or_ge i (r + 1) with hi | hi
          · rw [PiNat.prependWord_apply_of_lt (by simp [w0]; omega)]
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hir | rfl
            · rw [List.getElem_append_left (by simp only [w0, List.length_ofFn]; exact hir)]
              simp [w0]
            · simp [w0]
          · rw [PiNat.prependWord_apply_of_le (by simp [w0]; omega), PiNat.shift_iterate_apply]
            have hlen : (w0 ++ [a r]).length = r + 1 := by simp [w0]
            rw [hlen, show i - (r + 1) + (r + 1) = i by omega]
        have ha_ev : qEval m q a = 1 := qEval_alphaSeq hq_mem
        rw [ha_prep, qEval_prependWord hq_mem.1] at ha_ev
        dsimp only [b]
        rw [qEval_prependWord hq_mem.1, qEval_quasiGreedySeq hq_mem (Ioo_subset_Ioc_self hz_ioo)]
        have hlen1 : w1.length = r + 1 := by simp [w1, w0]
        have hlen0 : (w0 ++ [a r]).length = r + 1 := by simp [w0]
        set S0 := ∑ i : Fin (w0 ++ [a r]).length, ((w0 ++ [a r])[i] : ℝ) / q ^ ((i : ℕ) + 1)
        have hsum_diff : (∑ i : Fin w1.length, (w1[i] : ℝ) / q ^ ((i : ℕ) + 1)) =
            S0 - 1 / q ^ (r + 1) := by
          have hL : (∑ i : Fin w1.length, (w1[i] : ℝ) / q ^ ((i : ℕ) + 1)) =
              ∑ i ∈ Finset.range (r + 1), (w1[i]! : ℝ) / q ^ (i + 1) := by
            rw [← hlen1]
            refine Finset.sum_nbij (fun i : Fin w1.length ↦ (i : ℕ))
              (fun i _ ↦ Finset.mem_range.mpr i.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ ?_)
            rw [getElem!_pos w1 (i : ℕ) i.isLt]; rfl
          have hR : S0 = ∑ i ∈ Finset.range (r + 1), ((w0 ++ [a r])[i]! : ℝ) / q ^ (i + 1) := by
            dsimp only [S0]
            rw [← hlen0]
            refine Finset.sum_nbij (fun i : Fin (w0 ++ [a r]).length ↦ (i : ℕ))
              (fun i _ ↦ Finset.mem_range.mpr i.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ ?_)
            rw [getElem!_pos (w0 ++ [a r]) (i : ℕ) i.isLt]; rfl
          rw [hL, hR, Finset.sum_range_succ, Finset.sum_range_succ]
          have hpref : ∑ i ∈ Finset.range r, (w1[i]! : ℝ) / q ^ (i + 1) =
              ∑ i ∈ Finset.range r, ((w0 ++ [a r])[i]! : ℝ) / q ^ (i + 1) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hir : i < r := Finset.mem_range.mp hi
            rw [getElem!_pos w1 i (by simp [w1, w0]; omega),
              getElem!_pos (w0 ++ [a r]) i (by simp [w0]; omega)]
            simp only [w1]
            rw [List.getElem_append_left (by simp only [w0, List.length_ofFn]; exact hir),
              List.getElem_append_left (by simp only [w0, List.length_ofFn]; exact hir)]
          rw [hpref]
          have hw1r : (w1[r]! : ℝ) = (a r : ℝ) - 1 := by
            have hlen_w0 : w0.length = r := by simp [w0]
            have hidx : r < w1.length := by simp [w1, w0]
            rw [getElem!_pos w1 r hidx]
            simp only [w1]
            rw [List.getElem_append_right (by omega)]
            simp only [hlen_w0, Nat.sub_self, List.getElem_singleton]
            rw [fin_val_sub_one hr_pos]
            have hr_pos' : 1 ≤ (a r : ℕ) := hr_pos
            rw [Nat.cast_sub hr_pos', Nat.cast_one]
          have hw0r : ((w0 ++ [a r])[r]! : ℝ) = (a r : ℝ) := by
            have hlen_w0 : w0.length = r := by simp [w0]
            have hidx : r < (w0 ++ [a r]).length := by simp [w0]
            rw [getElem!_pos (w0 ++ [a r]) r hidx]
            rw [List.getElem_append_right (by omega)]
            simp [hlen_w0]
          rw [hw1r, hw0r]
          ring
        rw [hsum_diff, hlen1]
        rw [hlen0] at ha_ev
        have hq0 : q ^ (r + 1) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hq_mem.1).ne'
        dsimp only [z]
        field_simp at ha_ev ⊢
        linarith
      have hba_ne : b ≠ a := by
        intro heq
        have hr_eq := congrFun heq r
        have hlen_w0 : w0.length = r := by simp [w0]
        have hidx : r < w1.length := by simp [w1, w0]
        dsimp only [b] at hr_eq
        rw [PiNat.prependWord_apply_of_lt hidx] at hr_eq
        simp only [w1] at hr_eq
        rw [List.getElem_append_right (by omega)] at hr_eq
        simp only [hlen_w0, Nat.sub_self, List.getElem_singleton] at hr_eq
        have hval := congrArg Fin.val hr_eq
        rw [fin_val_sub_one hr_pos] at hval
        omega
      exact hba_ne ((mem_doublyUnivoqueSet_iff.mp h1v).2 b a hb_dinf hb_eval
        (isDoublyInfinite_alphaSeq hq_ioo) (qEval_alphaSeq hq_mem))
  · rintro ⟨hq_mem, hsh⟩
    refine ⟨hq_mem, ?_⟩
    have hres := (mem_doublyUnivoqueSet_of_shift_le_betaSeq hq_mem
      (fun n _ ↦ (hsh (n + 1) (by omega)).2.trans (greedySeq_eq_max hq_mem (qEval_alphaSeq hq_mem)))
      (fun n _ ↦ by
        have h1 : toLex (qReflect (PiNat.shift^[n + 1] (alphaSeq m q))) ≤
            toLex (qReflect (qReflect (alphaSeq m q))) :=
          toLex_qReflect_le_iff.mpr (hsh (n + 1) (by omega)).1
        rw [qReflect_qReflect] at h1
        exact h1.trans (greedySeq_eq_max hq_mem (qEval_alphaSeq hq_mem)))).1
    rwa [qEval_alphaSeq hq_mem] at hres

/-- Every element of `doublyUnivoqueBaseSet m` other than `generalizedGoldenRatio m` lies
strictly above `generalizedGoldenRatio m`. -/
theorem generalizedGoldenRatio_lt_of_mem_doublyUnivoqueBaseSet_ne {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ doublyUnivoqueBaseSet m) (hne : q ≠ generalizedGoldenRatio m) :
    generalizedGoldenRatio m < q := by
  by_contra! hle
  have hlt : q < generalizedGoldenRatio m := lt_of_le_of_ne hle hne
  obtain ⟨hq_mem, hsh⟩ := mem_doublyUnivoqueBaseSet_iff.mp hq
  have hg_mem := generalizedGoldenRatio_mem_Ioo hm
  set a := alphaSeq m q
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 0 < k := by omega
    have ha_lt : toLex a < toLex (fun _ : ℕ ↦ (⟨k, by omega⟩ : Fin (2 * k + 1))) := by
      have heven := alphaSeq_generalizedGoldenRatio_even hk
      change alphaSeq (2 * k) (generalizedGoldenRatio (2 * k)) = _ at heven
      rw [← heven]
      exact alphaSeq_strictMonoOn hq_mem (Ioo_subset_Ioc_self hg_mem) hlt
    let d : Fin (2 * k + 1) := ⟨k, by omega⟩
    have ha0_ge : d ≤ a 0 := by
      by_contra! ha0_lt
      have ha0_val : (a 0 : ℕ) < k := ha0_lt
      have hrev_gt : a 0 < (a 0).rev := by
        rw [Fin.lt_def, Fin.val_rev]; omega
      have hlt_ref : toLex a < toLex (qReflect a) :=
        toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) hrev_gt
      have h1 : toLex (qReflect a) ≤ toLex (PiNat.shift^[1] a) := (hsh 1 le_rfl).1
      exact not_le_of_gt (lt_of_le_of_lt (shift_iterate_alphaSeq_le hq_mem 1) hlt_ref) h1
    obtain ⟨j, _, hj_ne⟩ := lex_lt_elim ha_lt
    have hex : ∃ j : ℕ, a j ≠ d := ⟨j, hj_ne.ne⟩
    let j0 := Nat.find hex
    have hj0_ne : a j0 ≠ d := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      rcases Nat.eq_zero_or_pos j0 with hj0 | hj0
      · exfalso
        have ha0_le : a 0 ≤ d := by
          by_contra! ha0_gt
          exact not_le_of_gt (toLex_lt_of_eq_lt (k := 0)
            (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ha0_gt) ha_lt.le
        exact hj0_ne (hj0 ▸ le_antisymm ha0_le ha0_ge)
      · exact hj0
    have hj0_lt : a j0 < d := by
      refine lt_of_le_of_ne ?_ hj0_ne
      by_contra! hj0_gt
      exact not_le_of_gt (toLex_lt_of_eq_lt (k := j0) (fun i hi ↦ by
        by_contra hne_i; exact Nat.find_min hex hi (Ne.symm hne_i)) hj0_gt) ha_lt.le
    have ha0_eq : a 0 = d := by
      by_contra hne0; exact Nat.find_min hex hj0_pos hne0
    have hlt_ref : toLex (PiNat.shift^[j0] a) < toLex (qReflect a) := by
      refine toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_
      rw [PiNat.shift_iterate_apply, zero_add, qReflect_apply, ha0_eq, Fin.lt_def, Fin.val_rev]
      have hj0_val : (a j0 : ℕ) < k := hj0_lt
      have hd_val : (d : ℕ) = k := rfl
      rw [hd_val]; omega
    exact not_le_of_gt hlt_ref (hsh j0 hj0_pos).1
  · let b : ℕ → Fin (2 * k + 1 + 1) :=
      fun n ↦ if n % 2 = 0 then ⟨k + 1, by omega⟩ else ⟨k, by omega⟩
    have ha_lt : toLex a < toLex b := by
      have hodd := alphaSeq_generalizedGoldenRatio_odd k
      change alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1)) = b at hodd
      rw [← hodd]
      exact alphaSeq_strictMonoOn hq_mem (Ioo_subset_Ioc_self hg_mem) hlt
    have ha0_ge : (⟨k + 1, by omega⟩ : Fin (2 * k + 1 + 1)) ≤ a 0 := by
      by_contra! ha0_lt
      have ha0_val : (a 0 : ℕ) < k + 1 := ha0_lt
      have hrev_gt : a 0 < (a 0).rev := by
        rw [Fin.lt_def, Fin.val_rev]; omega
      have hlt_ref : toLex a < toLex (qReflect a) :=
        toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) hrev_gt
      have h1 : toLex (qReflect a) ≤ toLex (PiNat.shift^[1] a) := (hsh 1 le_rfl).1
      exact not_le_of_gt (lt_of_le_of_lt (shift_iterate_alphaSeq_le hq_mem 1) hlt_ref) h1
    have ha0_eq : a 0 = ⟨k + 1, by omega⟩ := by
      refine le_antisymm ?_ ha0_ge
      by_contra! ha0_gt
      exact not_le_of_gt (toLex_lt_of_eq_lt (k := 0)
        (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) (by simpa [b] using ha0_gt)) ha_lt.le
    obtain ⟨j, _, hj_ne⟩ := lex_lt_elim ha_lt
    have hex : ∃ j : ℕ, a j ≠ b j := ⟨j, hj_ne.ne⟩
    let j0 := Nat.find hex
    have hj0_ne : a j0 ≠ b j0 := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      rcases Nat.eq_zero_or_pos j0 with hj0 | hj0
      · exact absurd (hj0 ▸ ha0_eq) (by simpa [b, hj0] using hj0_ne)
      · exact hj0
    have hj0_lt : a j0 < b j0 := by
      refine lt_of_le_of_ne ?_ hj0_ne
      by_contra! hj0_gt
      exact not_le_of_gt (toLex_lt_of_eq_lt (k := j0) (fun i hi ↦ by
        by_contra hne_i; exact Nat.find_min hex hi (Ne.symm hne_i)) hj0_gt) ha_lt.le
    rcases Nat.even_or_odd' j0 with ⟨t, hj0_eq | hj0_eq⟩
    · have ht_pos : 0 < t := by omega
      have hj0_val : (a (2 * t) : ℕ) ≤ k := by
        have : (a (2 * t) : ℕ) < (b (2 * t) : ℕ) := hj0_eq ▸ hj0_lt
        simp [b] at this; omega
      rcases lt_or_eq_of_le hj0_val with hlt_k | heq_k
      · refine not_le_of_gt (toLex_lt_of_eq_lt (k := 0)
          (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_) (hsh (2 * t) (by omega)).1
        rw [PiNat.shift_iterate_apply, zero_add, qReflect_apply, ha0_eq, Fin.lt_def, Fin.val_rev]
        simp; omega
      · have hprev : a (2 * t - 1) = ⟨k, by omega⟩ := by
          have hp := Classical.byContradiction fun hne ↦
            Nat.find_min hex (by omega : 2 * t - 1 < j0) hne
          have hodd : (2 * t - 1) % 2 = 1 := by omega
          simpa [b, hodd] using hp
        have ha1_eq : a 1 = ⟨k, by omega⟩ := by
          have h1 := Classical.byContradiction fun hne ↦
            Nat.find_min hex (by omega : 1 < j0) hne
          simpa [b] using h1
        refine not_le_of_gt (toLex_lt_of_eq_lt (k := 1) (fun i hi ↦ ?_) ?_)
          (hsh (2 * t - 1) (by omega)).1
        · obtain rfl : i = 0 := by omega
          rw [PiNat.shift_iterate_apply, zero_add, qReflect_apply, ha0_eq, hprev]
          ext; rw [Fin.val_rev]; simp; omega
        · rw [PiNat.shift_iterate_apply, show 1 + (2 * t - 1) = 2 * t by omega,
            qReflect_apply, ha1_eq, Fin.lt_def, Fin.val_rev]
          simp; omega
    · have hj0_val : (a (2 * t + 1) : ℕ) < k := by
        have : (a (2 * t + 1) : ℕ) < (b (2 * t + 1) : ℕ) := hj0_eq ▸ hj0_lt
        have hodd : (2 * t + 1) % 2 = 1 := by omega
        simp [b, hodd] at this; omega
      refine not_le_of_gt (toLex_lt_of_eq_lt (k := 0)
        (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_) (hsh (2 * t + 1) (by omega)).1
      rw [PiNat.shift_iterate_apply, zero_add, qReflect_apply, ha0_eq, Fin.lt_def, Fin.val_rev]
      simp; omega

end BaseCharacterizations

end NumberTheory.QExpansion
