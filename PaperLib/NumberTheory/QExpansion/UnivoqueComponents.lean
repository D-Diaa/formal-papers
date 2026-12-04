/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.QExpansion.UnivoqueClosure

/-!
# Closedness and Local Constancy of Univoque Sets

Topological closedness criteria for `univoqueSeqSet m q`, `univoqueSet m q`, and
`doublyUnivoqueBaseSet m`; characterization of `univoqueSet m q = doublyUnivoqueSet m q`; and
local and interval constancy of `univoqueSeqSet m q` outside `doublyUnivoqueBaseSet m`.

## Main declarations

* `isClosed_univoqueSeqSet_of_not_mem_closure`: `univoqueSeqSet m q` is closed in Cantor space
  when `q ∈ (1, m + 1] \ closure (univoqueBaseSet m)`.
* `isClosed_univoqueSet_of_not_mem_closure`: `univoqueSet m q` is closed in `ℝ` when
  `q ∈ (1, m + 1] \ closure (univoqueBaseSet m)`.
* `isClosed_univoqueSet_iff`: for `0 < m` and `q ∈ (1, m + 1]`, `univoqueSet m q` is closed iff
  `q ∉ closure (univoqueBaseSet m)`.
* `univoqueSet_eq_doublyUnivoqueSet_iff`: for `0 < m` and `q ∈ (1, m + 1]`,
  `univoqueSet m q = doublyUnivoqueSet m q` iff `q ∉ doublyUnivoqueBaseSet m`.
* `isClosed_doublyUnivoqueBaseSet`: `doublyUnivoqueBaseSet m` is closed in `ℝ`.
* `univoqueSeqSet_eqOn_nhds_of_not_mem_doublyUnivoqueBaseSet`: local constancy of
  `univoqueSeqSet m` on neighborhoods of points in `(1, m + 1] \ doublyUnivoqueBaseSet m`.
* `univoqueSeqSet_eq_of_Ioo_disjoint_doublyUnivoqueBaseSet`: interval constancy of
  `univoqueSeqSet m` on `(p₁, p₂]` when `(p₁, p₂)` avoids `doublyUnivoqueBaseSet m` and
  `p₂ ∉ closure (univoqueBaseSet m)`.
-/

public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Private lexicographic, shift, and evaluation helpers -/

private lemma lex_lt_elim {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : toLex a < toLex b) :
    ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := h

private noncomputable def firstDiff {m : ℕ} (a b : ℕ → Fin (m + 1)) : ℕ :=
  by classical exact if h : ∃ k : ℕ, a k ≠ b k then Nat.find h else 0

private lemma firstDiff_spec {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : a ≠ b) :
    a (firstDiff a b) ≠ b (firstDiff a b) := by
  classical
  have hex : ∃ k : ℕ, a k ≠ b k := by by_contra! hall; exact h (funext hall)
  dsimp only [firstDiff]; split_ifs
  exact Nat.find_spec hex

private lemma firstDiff_lt {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : a ≠ b) (i : ℕ)
    (hi : i < firstDiff a b) : a i = b i := by
  classical
  have hex : ∃ k : ℕ, a k ≠ b k := by by_contra! hall; exact h (funext hall)
  dsimp only [firstDiff] at hi; split_ifs at hi
  by_contra hne
  exact Nat.find_min hex hi hne

private lemma firstDiff_lt_of_toLex_lt {m : ℕ} {a b : ℕ → Fin (m + 1)}
    (h : toLex a < toLex b) : a (firstDiff a b) < b (firstDiff a b) := by
  have hne : a ≠ b := h.ne
  refine lt_of_le_of_ne ?_ (firstDiff_spec hne)
  by_contra! hgt
  exact lt_asymm h (toLex_lt_of_eq_lt (k := firstDiff a b)
    (fun i hi ↦ (firstDiff_lt hne i hi).symm) hgt)

private lemma qReflect_shift_iterate {m : ℕ} (c : ℕ → Fin (m + 1)) (k : ℕ) :
    qReflect (PiNat.shift^[k] c) = PiNat.shift^[k] (qReflect c) := by
  ext i; simp [qReflect_apply, PiNat.shift_iterate_apply]

private lemma alphaSeq_zero_pos {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 1 < q) :
    0 < alphaSeq m q 0 := by
  rw [alphaSeq_apply, quasiGreedySeq_def]
  simp only [quasiGreedyRem_zero, mul_one, Fin.lt_def, Fin.val_zero]
  have hceil : 1 < ⌈q⌉₊ := Nat.lt_ceil.mpr (by simpa using hq)
  omega

private lemma upper_mem_univoqueBaseSet {m : ℕ} (hm : 0 < m) :
    (m : ℝ) + 1 ∈ univoqueBaseSet m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq : (m : ℝ) + 1 ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  refine ⟨hq, ?_⟩
  have h_mem : qEval m ((m : ℝ) + 1) (alphaSeq m ((m : ℝ) + 1)) ∈
      univoqueSet m ((m : ℝ) + 1) := by
    rw [← mem_univoqueSeqSet_iff, alphaSeq_upper, mem_univoqueSeqSet_iff_prefix_ne hq]
    refine ⟨fun _ ⟨_, _, hi⟩ ↦ (hi rfl).elim, fun _ _ ↦ ?_⟩
    refine toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_
    rw [qReflect_apply, PiNat.shift_iterate_apply, Fin.rev_last, alphaSeq_upper]
    exact Fin.lt_def.mpr hm
  rwa [qEval_alphaSeq hq] at h_mem

private lemma pos_m_of_mem_Ioc {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) : 0 < m := by
  by_contra! hm0
  obtain rfl : m = 0 := by omega
  have hm0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  linarith [hq.1, hq.2]

private lemma prependWord_singleton_zero {α : Type*} (a : α) (t : ℕ → α) :
    PiNat.prependWord [a] t 0 = a := by
  rw [PiNat.prependWord_apply_of_lt (by simp)]; rfl

private lemma prependWord_singleton_succ {α : Type*} (a : α) (t : ℕ → α) (n : ℕ) :
    PiNat.prependWord [a] t (n + 1) = t n := by
  rw [PiNat.prependWord_apply_of_le (by simp)]; simp

private lemma shift_iterate_mem_univoqueSeqSet {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) {c : ℕ → Fin (m + 1)}
    (hc : c ∈ univoqueSeqSet m q) (k : ℕ) : PiNat.shift^[k] c ∈ univoqueSeqSet m q := by
  rw [mem_univoqueSeqSet_iff_shift hq] at hc ⊢
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [PiNat.shift_iterate_apply] at hn
    have h1 := hc.1 (n + k) hn
    rwa [show n + k + 1 = (n + 1) + k by omega, Function.iterate_add_apply] at h1
  · rw [PiNat.shift_iterate_apply] at hn
    have h1 := hc.2 (n + k) hn
    rwa [show n + k + 1 = (n + 1) + k by omega, Function.iterate_add_apply] at h1

private lemma prependWord_zero_mem_univoqueSeqSet {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) {t : ℕ → Fin (m + 1)}
    (ht : t ∈ univoqueSeqSet m q) (hlt : toLex t < toLex (alphaSeq m q)) :
    PiNat.prependWord [0] t ∈ univoqueSeqSet m q := by
  rw [mem_univoqueSeqSet_iff_shift hq] at ht ⊢
  have hsh1 : PiNat.shift (PiNat.prependWord [0] t) = t := by
    ext i; rw [PiNat.shift_apply, prependWord_singleton_succ]
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rcases n with _ | n
    · simpa [hsh1] using hlt
    · rw [prependWord_singleton_succ] at hn
      have heq : PiNat.shift^[n + 2] (PiNat.prependWord [0] t) = PiNat.shift^[n + 1] t := by
        rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_add_apply,
          Function.iterate_one, hsh1]
      rw [heq]; exact ht.1 n hn
  · rcases n with _ | n
    · rw [prependWord_singleton_zero] at hn
      exact (lt_irrefl 0 hn).elim
    · rw [prependWord_singleton_succ] at hn
      have heq : PiNat.shift^[n + 2] (PiNat.prependWord [0] t) = PiNat.shift^[n + 1] t := by
        rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_add_apply,
          Function.iterate_one, hsh1]
      rw [heq]; exact ht.2 n hn

private lemma qEval_prependWord_zero_alphaSeq {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    qEval m q (PiNat.prependWord [0] (alphaSeq m q)) = 1 / q := by
  rw [qEval_prependWord hq.1, qEval_alphaSeq hq]
  simp

private lemma one_div_not_mem_univoqueSet {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) : (1 : ℝ) / q ∉ univoqueSet m q := by
  rw [mem_univoqueSet_iff]
  rintro ⟨_, c, _, hc_uniq⟩
  let c₁ : ℕ → Fin (m + 1) := PiNat.prependWord [⟨1, Nat.succ_lt_succ hm⟩] fun _ ↦ 0
  let c₂ : ℕ → Fin (m + 1) := PiNat.prependWord [0] (alphaSeq m q)
  have hev₁ : qEval m q c₁ = 1 / q := by
    rw [qEval_prependWord hq.1, qEval_const_zero]
    simp
  have hev₂ : qEval m q c₂ = 1 / q := qEval_prependWord_zero_alphaSeq hq
  have h12 : c₁ = c₂ := (hc_uniq c₁ hev₁).trans (hc_uniq c₂ hev₂).symm
  have h0 : c₁ 0 = c₂ 0 := congrFun h12 0
  dsimp only [c₁, c₂] at h0
  rw [prependWord_singleton_zero, prependWord_singleton_zero] at h0
  exact absurd (congrArg Fin.val h0) (by simp)

private lemma tendsto_of_eventually_agree {m : ℕ} {u : ℕ → ℕ → Fin (m + 1)}
    {c : ℕ → Fin (m + 1)} (h : ∀ i : ℕ, ∀ᶠ N in atTop, u N i = c i) :
    Tendsto u atTop (𝓝 c) :=
  tendsto_pi_nhds.mpr fun i ↦
    tendsto_atTop_of_eventually_const (Filter.eventually_atTop.mp (h i)).choose_spec

/-! ### Closedness of `univoqueSeqSet` and `univoqueSet` -/

section Closedness

private lemma univoqueSeqSet_prefix_bound {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1) \ closure (univoqueBaseSet m)) :
    ∃ n ≥ 1,
      (∀ c ∈ univoqueSeqSet m q, ∀ j : ℕ, c j < Fin.last m →
        ∃ i < n, PiNat.shift^[j + 1] c i ≠ alphaSeq m q i) ∧
      (∀ c ∈ univoqueSeqSet m q, ∀ j : ℕ, 0 < c j →
        ∃ i < n, qReflect (PiNat.shift^[j + 1] c) i ≠ alphaSeq m q i) := by
  have hm : 0 < m := pos_m_of_mem_Ioc hq.1
  have hnot : ¬ (q ∈ closure (univoqueBaseSet m)) := hq.2
  rw [mem_closure_univoqueBaseSet_iff] at hnot
  push Not at hnot
  obtain ⟨n, hn, hn_not⟩ := hnot hq.1
  have hle_ref : toLex (PiNat.shift^[n] (alphaSeq m q)) ≤ toLex (qReflect (alphaSeq m q)) := by
    by_contra! hlt
    exact not_le_of_gt (hn_not hlt) (shift_iterate_alphaSeq_le hq.1 n)
  have hupper : ∀ c ∈ univoqueSeqSet m q, ∀ j : ℕ, c j < Fin.last m →
      ∃ i < n, PiNat.shift^[j + 1] c i ≠ alphaSeq m q i := by
    intro c hc j hcj
    by_contra! hagree
    have hcj1_pos : 0 < c (j + 1) := by
      have h0 := hagree 0 (by omega)
      rw [PiNat.shift_iterate_apply, zero_add] at h0
      rw [h0]
      exact alphaSeq_zero_pos hm hq.1.1
    have href_lt : toLex (qReflect (PiNat.shift^[j + 1 + n] c)) < toLex (alphaSeq m q) :=
      ((mem_univoqueSeqSet_iff_prefix_ne hq.1).mp hc).2 (j + 1 + n)
        ⟨j + 1, by omega, hcj1_pos.ne'⟩
    have href_gt : toLex (qReflect (alphaSeq m q)) < toLex (PiNat.shift^[j + 1 + n] c) := by
      rw [← toLex_qReflect_lt_iff, qReflect_qReflect]
      exact href_lt
    have hsh_gt : toLex (PiNat.shift^[n] (alphaSeq m q)) <
        toLex (PiNat.shift^[j + 1 + n] c) := lt_of_le_of_lt hle_ref href_gt
    have hsh_lt : toLex (PiNat.shift^[j + 1] c) < toLex (alphaSeq m q) :=
      ((mem_univoqueSeqSet_iff_shift hq.1).mp hc).1 j hcj
    obtain ⟨r, hr_eq, hr_lt⟩ := lex_lt_elim hsh_lt
    have hnr : n ≤ r := by
      by_contra! hrn
      exact hr_lt.ne (hagree r hrn)
    have hsh_lt' : toLex (PiNat.shift^[j + 1 + n] c) <
        toLex (PiNat.shift^[n] (alphaSeq m q)) := by
      refine toLex_lt_of_eq_lt (k := r - n) (fun i hi ↦ ?_) ?_
      · rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply]
        have h1 := hr_eq (i + n) (by omega)
        rwa [PiNat.shift_iterate_apply, show i + n + (j + 1) = i + (j + 1 + n) by omega] at h1
      · rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply]
        have h1 := hr_lt
        rwa [PiNat.shift_iterate_apply, show r = r - n + n by omega,
          show r - n + n + (j + 1) = r - n + (j + 1 + n) by omega] at h1
    exact lt_asymm hsh_gt hsh_lt'
  refine ⟨n, hn, hupper, fun c hc j hcj ↦ ?_⟩
  have hrc : qReflect c ∈ univoqueSeqSet m q := (qReflect_mem_univoqueSeqSet_iff hq.1).mpr hc
  have hrcj : qReflect c j < Fin.last m := by
    rw [qReflect_apply, ← Fin.rev_zero, Fin.rev_lt_rev]
    exact hcj
  obtain ⟨i, hi, hne⟩ := hupper (qReflect c) hrc j hrcj
  exact ⟨i, hi, by rwa [qReflect_shift_iterate]⟩

private lemma univoqueSeqSet_subset_of_alphaSeq_agree {m : ℕ} {q p : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hp : p ∈ Set.Ioc 1 ((m : ℝ) + 1)) {n : ℕ}
    (hup : ∀ c ∈ univoqueSeqSet m q, ∀ j : ℕ, c j < Fin.last m →
      ∃ i < n, PiNat.shift^[j + 1] c i ≠ alphaSeq m q i)
    (hlo : ∀ c ∈ univoqueSeqSet m q, ∀ j : ℕ, 0 < c j →
      ∃ i < n, qReflect (PiNat.shift^[j + 1] c) i ≠ alphaSeq m q i)
    (hagree : ∀ i < n, alphaSeq m p i = alphaSeq m q i) :
    univoqueSeqSet m q ⊆ univoqueSeqSet m p := by
  intro c hc
  have hc' := (mem_univoqueSeqSet_iff_shift hq).mp hc
  rw [mem_univoqueSeqSet_iff_shift hp]
  refine ⟨fun j hcj ↦ ?_, fun j hcj ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hne₀⟩ := hup c hc j hcj
    have hlt := hc'.1 j hcj
    let k := firstDiff (PiNat.shift^[j + 1] c) (alphaSeq m q)
    have hk_lt : k < n := by
      by_contra! hge
      exact hne₀ (firstDiff_lt hlt.ne i₀ (lt_of_lt_of_le hi₀ hge))
    refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_
    · rw [hagree i (lt_trans hi hk_lt)]
      exact firstDiff_lt hlt.ne i hi
    · rw [hagree k hk_lt]
      exact firstDiff_lt_of_toLex_lt hlt
  · obtain ⟨i₀, hi₀, hne₀⟩ := hlo c hc j hcj
    have hlt := hc'.2 j hcj
    let k := firstDiff (qReflect (PiNat.shift^[j + 1] c)) (alphaSeq m q)
    have hk_lt : k < n := by
      by_contra! hge
      exact hne₀ (firstDiff_lt hlt.ne i₀ (lt_of_lt_of_le hi₀ hge))
    refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_
    · rw [hagree i (lt_trans hi hk_lt)]
      exact firstDiff_lt hlt.ne i hi
    · rw [hagree k hk_lt]
      exact firstDiff_lt_of_toLex_lt hlt

/-- If `q ∈ (1, m + 1] \ closure (univoqueBaseSet m)`, then `univoqueSeqSet m q` is closed in
Cantor space `ℕ → Fin (m + 1)`. -/
theorem isClosed_univoqueSeqSet_of_not_mem_closure {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1) \ closure (univoqueBaseSet m)) :
    IsClosed (univoqueSeqSet m q) := by
  obtain ⟨n, _, hup, _⟩ := univoqueSeqSet_prefix_bound hq
  have hopen_up : ∀ c : ℕ → Fin (m + 1),
      (∃ j : ℕ, c j < Fin.last m ∧ ¬ toLex (PiNat.shift^[j + 1] c) < toLex (alphaSeq m q)) →
        (univoqueSeqSet m q)ᶜ ∈ 𝓝 c := by
    rintro c ⟨j, hcj, hle⟩
    have hU : (Set.pi (↑(Finset.range (j + 1 + n))) fun i ↦ {c i}) ∈ 𝓝 c :=
      (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).mem_nhds fun _ _ ↦ rfl
    refine Filter.mem_of_superset hU fun d hd hd_mem ↦ hle ?_
    have hdj : d j < Fin.last m :=
      hd j (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) ▸ hcj
    obtain ⟨i₀, hi₀, hne₀⟩ := hup d hd_mem j hdj
    have hlt := ((mem_univoqueSeqSet_iff_shift hq.1).mp hd_mem).1 j hdj
    let k := firstDiff (PiNat.shift^[j + 1] d) (alphaSeq m q)
    have hk_lt : k < n := by
      by_contra! hge; exact hne₀ (firstDiff_lt hlt.ne i₀ (lt_of_lt_of_le hi₀ hge))
    refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_
    · have heq : d (i + (j + 1)) = c (i + (j + 1)) :=
        hd (i + (j + 1)) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      have hfd : PiNat.shift^[j + 1] d i = alphaSeq m q i := firstDiff_lt hlt.ne i hi
      rw [PiNat.shift_iterate_apply] at hfd ⊢
      exact heq.symm.trans hfd
    · have heq : d (k + (j + 1)) = c (k + (j + 1)) :=
        hd (k + (j + 1)) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      have hfd : PiNat.shift^[j + 1] d k < alphaSeq m q k := firstDiff_lt_of_toLex_lt hlt
      rw [PiNat.shift_iterate_apply] at hfd ⊢
      exact heq.symm ▸ hfd
  have hcont_ref : Continuous (@qReflect m) := continuous_pi fun i ↦ by
    have hqeq : (fun x : ℕ → Fin (m + 1) ↦ qReflect x i) = fun x ↦ Fin.rev (x i) :=
      funext fun x ↦ qReflect_apply x i
    rw [hqeq]
    exact (continuous_of_discreteTopology (f := Fin.rev)).comp (continuous_apply i)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro c hc
  rw [Set.mem_compl_iff, mem_univoqueSeqSet_iff_shift hq.1] at hc; push Not at hc
  by_cases h1 : ∃ j : ℕ, c j < Fin.last m ∧
      ¬ toLex (PiNat.shift^[j + 1] c) < toLex (alphaSeq m q)
  · exact hopen_up c h1
  · push Not at h1
    obtain ⟨j, hcj, hle⟩ := hc h1
    have h2 : ∃ j : ℕ, qReflect c j < Fin.last m ∧
        ¬ toLex (PiNat.shift^[j + 1] (qReflect c)) < toLex (alphaSeq m q) :=
      ⟨j, by rw [qReflect_apply, ← Fin.rev_zero, Fin.rev_lt_rev]; exact hcj,
        by rwa [← qReflect_shift_iterate]⟩
    refine Filter.mem_of_superset ((hcont_ref.tendsto c).eventually
      (hopen_up (qReflect c) h2)) fun d hd ↦ ?_
    exact fun hd_mem ↦ hd ((qReflect_mem_univoqueSeqSet_iff hq.1).mpr hd_mem)

/-- If `q ∈ (1, m + 1] \ closure (univoqueBaseSet m)`, then `univoqueSet m q` is closed in `ℝ`. -/
theorem isClosed_univoqueSet_of_not_mem_closure {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1) \ closure (univoqueBaseSet m)) :
    IsClosed (univoqueSet m q) := by
  have himg : qEval m q '' univoqueSeqSet m q = univoqueSet m q := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact mem_univoqueSeqSet_iff.mp hc
    · intro hx
      obtain ⟨_, c, hc_ev, _⟩ := mem_univoqueSet_iff.mp hx
      exact ⟨c, mem_univoqueSeqSet_iff.mpr (hc_ev.symm ▸ hx), hc_ev⟩
  rw [← himg]
  exact ((isClosed_univoqueSeqSet_of_not_mem_closure hq).isCompact.image
    (continuous_qEval hq.1.1)).isClosed

private lemma exists_univoqueSeqSet_lt_alphaSeq_agree {m : ℕ} {q : ℝ}
    (hq : q ∈ univoqueBaseSet m \ {(m : ℝ) + 1}) (N : ℕ) :
    ∃ t ∈ univoqueSeqSet m q, toLex t < toLex (alphaSeq m q) ∧
      ∀ i < N, t i = alphaSeq m q i := by
  obtain ⟨hq_ioo, hsh⟩ := mem_univoqueBaseSet_iff_lt.mp hq
  have hq_ioc : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := Ioo_subset_Ioc_self hq_ioo
  set a := alphaSeq m q
  have ha_mem : a ∈ univoqueSeqSet m q := by
    rw [mem_univoqueSeqSet_iff, qEval_alphaSeq hq_ioc]
    exact hq.1.2
  let L : ℕ → ℕ := fun s ↦ firstDiff (qReflect a) (PiNat.shift^[s] a)
  have hL_spec : ∀ s : ℕ, 1 ≤ s →
      (∀ i < L s, (a i).rev = a (i + s)) ∧ (a (L s)).rev < a (L s + s) := by
    intro s hs
    have hlt := (hsh s hs).1
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [qReflect_apply, PiNat.shift_iterate_apply] using firstDiff_lt hlt.ne i hi
    · simpa [qReflect_apply, PiNat.shift_iterate_apply] using firstDiff_lt_of_toLex_lt hlt
  by_cases hbdd : BddAbove (L '' Set.Ici 1)
  · obtain ⟨M, hM⟩ := hbdd
    have hqa_lt : toLex (qReflect a) < toLex a := (hsh 1 le_rfl).1.trans (hsh 1 le_rfl).2
    let K0 := firstDiff (qReflect a) a + 1
    let step := M + 1
    let K : ℕ → ℕ := fun i ↦ max N K0 + 1 + i * step
    let f : ℕ → ℕ := fun i ↦ sSup (L '' Set.Ici (K i))
    have hne_K : ∀ i : ℕ, (L '' Set.Ici (K i)).Nonempty := fun i ↦
      ⟨L (K i), ⟨K i, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
    have hbdd_K : ∀ i : ℕ, BddAbove (L '' Set.Ici (K i)) := fun i ↦
      ⟨M, fun y ⟨s, hs, hsy⟩ ↦ hM ⟨s, le_trans (by dsimp only [K]; omega : 1 ≤ K i) hs, hsy⟩⟩
    have hf0 : f 0 ≤ M := csSup_le (hne_K 0) fun y ⟨s, hs, hsy⟩ ↦
      hM ⟨s, le_trans (by dsimp only [K]; omega : 1 ≤ K 0) hs, hsy⟩
    have hf_anti : ∀ i : ℕ, f (i + 1) ≤ f i := fun i ↦
      csSup_le_csSup (hbdd_K i) (hne_K (i + 1))
        (Set.image_mono (Set.Ici_subset_Ici.mpr (by
          dsimp only [K]; have := Nat.mul_le_mul_right step (Nat.le_add_right i 1); omega)))
    have hex_eq : ∃ i ≤ M, f (i + 1) = f i := by
      by_contra! hstrict
      have hdrop : ∀ i ≤ M + 1, f i + i ≤ f 0 := by
        intro i; induction i with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 : f (k + 1) + 1 ≤ f k :=
            Nat.succ_le_of_lt (lt_of_le_of_ne (hf_anti k) (hstrict k (by omega)))
          omega
      have := hdrop (M + 1) le_rfl
      omega
    let i0 := hex_eq.choose
    have hi0_eq : f (i0 + 1) = f i0 := hex_eq.choose_spec.2
    obtain ⟨s2, hs2_ge, hs2_eq⟩ := Nat.sSup_mem (hne_K (i0 + 1)) (hbdd_K (i0 + 1))
    have h_s2_ge : K (i0 + 1) ≤ s2 := hs2_ge
    have h_K_step : K (i0 + 1) = K i0 + M + 1 := by dsimp only [K, step]; ring
    have hs2_max : ∀ s ≥ K i0, L s ≤ L s2 := fun s hs ↦ by
      rw [hs2_eq]; change L s ≤ f (i0 + 1); rw [hi0_eq]
      exact le_csSup (hbdd_K i0) ⟨s, hs, rfl⟩
    have hs2_pos : 1 ≤ s2 := by omega
    set R := s2 + L s2
    have hR_gt_M : M < R := by dsimp only [R]; omega
    have hR_gt_N : N < R := by
      have hN : N ≤ K i0 := by dsimp only [K]; omega
      dsimp only [R]; omega
    have hR_gt_K0 : K0 ≤ R := by
      have hk0 : K0 ≤ K i0 := by dsimp only [K]; omega
      dsimp only [R]; omega
    have haR_pos : 0 < a R := by
      have h1 := (hL_spec s2 hs2_pos).2
      rw [Nat.add_comm (L s2) s2] at h1
      exact lt_of_le_of_lt (Fin.zero_le _) h1
    let aR_dec : Fin (m + 1) := ⟨(a R : ℕ) - 1, by omega⟩
    have haR_dec_lt : aR_dec < a R := by
      have hpos : 0 < (a R : ℕ) := Fin.lt_def.mp haR_pos
      rw [Fin.lt_def]; dsimp only [aR_dec]; omega
    let b : ℕ → Fin (m + 1) := fun idx ↦
      if idx % (R + 1) < R then a (idx % (R + 1)) else aR_dec
    have hb_per : Function.Periodic b (R + 1) := fun idx ↦ by
      dsimp only [b]; rw [Nat.add_mod_right]
    have hb_sh_mod : ∀ k : ℕ, PiNat.shift^[k] b = PiNat.shift^[k % (R + 1)] b := fun k ↦
      funext fun i ↦ by
        rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply]
        have hdiv : i + k = i + k % (R + 1) + (k / (R + 1)) * (R + 1) := by
          have := Nat.div_add_mod' k (R + 1); omega
        rw [hdiv]; exact Function.Periodic.nat_mul hb_per (k / (R + 1)) (i + k % (R + 1))
    have hb_of_lt : ∀ i < R, b i = a i := fun i hi ↦ by
      dsimp only [b]; rw [Nat.mod_eq_of_lt (by omega)]; simp only [hi, ↓reduceIte]
    have hb_R : b R = aR_dec := by
      dsimp only [b]; rw [Nat.mod_eq_of_lt (by omega)]; simp only [lt_irrefl, ↓reduceIte]
    have hb_lt_a : toLex b < toLex a := toLex_lt_of_eq_lt (k := R) hb_of_lt (hb_R ▸ haR_dec_lt)
    have hb_sh_lt_a : ∀ k : ℕ, toLex (PiNat.shift^[k] b) < toLex a := fun k ↦ by
      set j := k % (R + 1); rw [hb_sh_mod k]
      change toLex (PiNat.shift^[j] b) < toLex a
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · rw [hj0]; exact hb_lt_a
      · have hj_le : j ≤ R := Nat.le_of_lt_succ (Nat.mod_lt k (by omega))
        have hsh_le := shift_iterate_alphaSeq_le hq_ioc j
        by_cases hex : ∃ i < R - j, a (i + j) ≠ a i
        · let d := Nat.find hex; have hd_spec := Nat.find_spec hex
          refine toLex_lt_of_eq_lt (k := d) (fun i hi ↦ ?_) ?_
          · rw [PiNat.shift_iterate_apply, hb_of_lt (i + j) (by omega)]
            by_contra hne; exact Nat.find_min hex hi ⟨lt_trans hi hd_spec.1, hne⟩
          · rw [PiNat.shift_iterate_apply, hb_of_lt (d + j) (by omega)]
            refine lt_of_le_of_ne ?_ hd_spec.2; by_contra! hgt
            exact not_lt_of_ge hsh_le (toLex_lt_of_eq_lt (k := d) (fun i hi ↦ by
              rw [PiNat.shift_iterate_apply]; by_contra hne
              exact Nat.find_min hex hi ⟨lt_trans hi hd_spec.1, Ne.symm hne⟩)
              (by rw [PiNat.shift_iterate_apply]; exact hgt))
        · push Not at hex
          have haR_le : a R ≤ a (R - j) := by
            by_contra! hgt
            exact not_lt_of_ge hsh_le (toLex_lt_of_eq_lt (k := R - j) (fun i hi ↦ by
              rw [PiNat.shift_iterate_apply]; exact (hex i hi).symm)
              (by rw [PiNat.shift_iterate_apply, show R - j + j = R by omega]; exact hgt))
          refine toLex_lt_of_eq_lt (k := R - j) (fun i hi ↦ ?_) ?_
          · rw [PiNat.shift_iterate_apply, hb_of_lt (i + j) (by omega)]; exact hex i hi
          · rw [PiNat.shift_iterate_apply, show R - j + j = R by omega, hb_R]
            exact lt_of_lt_of_le haR_dec_lt haR_le
    have hwrap : ∀ j ≤ R, (∀ i ≤ R - j, (qReflect a) i = (PiNat.shift^[j] b) i) →
        toLex (qReflect a) < toLex (PiNat.shift^[j] b) := fun j hj hpref ↦ by
      set D := R - j; have hD1 : 1 ≤ D + 1 := Nat.succ_pos D
      have hLD_lt : L (D + 1) < R := lt_of_le_of_lt (hM ⟨D + 1, hD1, rfl⟩) hR_gt_M
      refine toLex_lt_of_eq_lt (k := D + 1 + L (D + 1)) (fun i hi ↦ ?_) ?_
      · rcases le_or_gt i D with hiD | hiD
        · exact hpref i hiD
        · set r := i - (D + 1); have hr_lt : r < L (D + 1) := by omega
          have h1 : (PiNat.shift^[j] b) i = b r := by
            rw [PiNat.shift_iterate_apply, show i + j = r + (R + 1) by omega, hb_per r]
          rw [h1, hb_of_lt r (lt_trans hr_lt hLD_lt), qReflect_apply]
          have h3 := congrArg Fin.rev ((hL_spec (D + 1) hD1).1 r hr_lt)
          rw [Fin.rev_rev] at h3; rw [h3]; congr 2; omega
      · have h1 : (PiNat.shift^[j] b) (D + 1 + L (D + 1)) = b (L (D + 1)) := by
          rw [PiNat.shift_iterate_apply,
            show D + 1 + L (D + 1) + j = L (D + 1) + (R + 1) by omega, hb_per (L (D + 1))]
        rw [h1, hb_of_lt (L (D + 1)) hLD_lt, qReflect_apply]
        have h3 := Fin.rev_lt_rev.mpr (hL_spec (D + 1) hD1).2
        rw [Fin.rev_rev] at h3
        rw [show L (D + 1) + (D + 1) = D + 1 + L (D + 1) by omega] at h3
        exact h3
    have hb_sh_gt_ref : ∀ k : ℕ, toLex (qReflect a) < toLex (PiNat.shift^[k] b) := fun k ↦ by
      set j := k % (R + 1); rw [hb_sh_mod k]
      change toLex (qReflect a) < toLex (PiNat.shift^[j] b)
      have hj_le : j ≤ R := Nat.le_of_lt_succ (Nat.mod_lt k (by omega))
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · rw [hj0]; refine toLex_lt_of_eq_lt (k := firstDiff (qReflect a) a) (fun i hi ↦ ?_) ?_
        · rw [PiNat.shift_iterate_apply, add_zero,
            hb_of_lt i (lt_of_lt_of_le (Nat.lt_succ_of_lt hi) hR_gt_K0)]
          exact firstDiff_lt hqa_lt.ne i hi
        · rw [PiNat.shift_iterate_apply, add_zero,
            hb_of_lt _ (lt_of_lt_of_le (Nat.lt_succ_self _) hR_gt_K0)]
          exact firstDiff_lt_of_toLex_lt hqa_lt
      · have hle_s2 : (a (L s2)).rev ≤ aR_dec := by
          have h1 := (hL_spec s2 hs2_pos).2; rw [Nat.add_comm (L s2) s2] at h1
          have h2 := Fin.lt_def.mp (show (a (L s2)).rev < a R from h1)
          rw [Fin.le_def]; dsimp only [aR_dec]; omega
        rcases lt_trichotomy j s2 with hjs | heq_js | hjs
        · have hLj_lt : L j < R - j := by
            rcases lt_or_ge j (K i0) with hjK | hjK
            · have := hM ⟨j, hj_pos, rfl⟩; omega
            · have := hs2_max j hjK; omega
          refine toLex_lt_of_eq_lt (k := L j) (fun i hi ↦ ?_) ?_
          · rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (i + j) (by omega)]
            exact (hL_spec j hj_pos).1 i hi
          · rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (L j + j) (by omega)]
            exact (hL_spec j hj_pos).2
        · rw [heq_js]; rcases lt_or_eq_of_le hle_s2 with hlt_d | heq_d
          · refine toLex_lt_of_eq_lt (k := L s2) (fun i hi ↦ ?_) ?_
            · rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (i + s2) (by omega)]
              exact (hL_spec s2 hs2_pos).1 i hi
            · rw [qReflect_apply, PiNat.shift_iterate_apply, show L s2 + s2 = R by omega, hb_R]
              exact hlt_d
          · refine hwrap s2 (by omega) fun i hi ↦ ?_
            rcases lt_or_eq_of_le (show i ≤ L s2 by omega) with hlt_i | rfl
            · rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (i + s2) (by omega)]
              exact (hL_spec s2 hs2_pos).1 i hlt_i
            · rw [qReflect_apply, PiNat.shift_iterate_apply,
                show L s2 + s2 = R by omega, hb_R, heq_d]
        · set t := j - s2; have ht_pos : 1 ≤ t := by omega
          set D := R - j; let Ut := firstDiff (PiNat.shift^[t] a) a
          have hUt_lt := firstDiff_lt_of_toLex_lt (hsh t ht_pos).2
          have hUt_eq : ∀ i < Ut, a (i + t) = a i := fun i hi ↦ by
            simpa [PiNat.shift_iterate_apply] using firstDiff_lt (hsh t ht_pos).2.ne i hi
          have hle_D : (a (t + D)).rev ≤ aR_dec := (show t + D = L s2 by omega).symm ▸ hle_s2
          have h_st : ∀ i < Ut, i < D → (qReflect a) i = (PiNat.shift^[j] b) i :=
            fun i hiU hiD ↦ by
              rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (i + j) (by omega)]
              have h1 := (hL_spec s2 hs2_pos).1 (i + t) (by omega)
              rw [show i + t + s2 = i + j by omega] at h1; rw [← h1, hUt_eq i hiU]
          rcases lt_trichotomy Ut D with hUD | hUD | hUD
          · refine toLex_lt_of_eq_lt (k := Ut) (fun i hi ↦ h_st i hi (lt_trans hi hUD)) ?_
            rw [qReflect_apply, PiNat.shift_iterate_apply, hb_of_lt (Ut + j) (by omega)]
            have h1 := (hL_spec s2 hs2_pos).1 (Ut + t) (by omega)
            rw [show Ut + t + s2 = Ut + j by omega] at h1; rw [← h1, Fin.rev_lt_rev]
            simpa [PiNat.shift_iterate_apply] using hUt_lt
          · refine toLex_lt_of_eq_lt (k := D) (fun i hi ↦ h_st i (hUD ▸ hi) hi) ?_
            rw [qReflect_apply, PiNat.shift_iterate_apply, show D + j = R by omega, hb_R]
            have hrev : (a D).rev < (a (t + D)).rev := by
              rw [Fin.rev_lt_rev, ← hUD, Nat.add_comm t Ut]
              simpa [PiNat.shift_iterate_apply] using hUt_lt
            exact lt_of_lt_of_le hrev hle_D
          · have hle_D' : (a D).rev ≤ aR_dec := by
              rwa [Nat.add_comm t D, hUt_eq D hUD] at hle_D
            rcases lt_or_eq_of_le hle_D' with hlt_d | heq_d
            · refine toLex_lt_of_eq_lt (k := D) (fun i hi ↦ h_st i (lt_trans hi hUD) hi) ?_
              rw [qReflect_apply, PiNat.shift_iterate_apply, show D + j = R by omega, hb_R]
              exact hlt_d
            · refine hwrap j hj_le fun i hi ↦ ?_
              rcases lt_or_eq_of_le hi with hlt_i | rfl
              · exact h_st i (lt_trans hlt_i hUD) hlt_i
              · rw [qReflect_apply, PiNat.shift_iterate_apply,
                  show D + j = R by omega, hb_R, heq_d]
    have hb_mem : b ∈ univoqueSeqSet m q := by
      rw [mem_univoqueSeqSet_iff_shift hq_ioc]
      refine ⟨fun n _ ↦ hb_sh_lt_a (n + 1), fun n _ ↦ ?_⟩
      rw [← toLex_qReflect_lt_iff, qReflect_qReflect]; exact hb_sh_gt_ref (n + 1)
    exact ⟨b, hb_mem, hb_lt_a, fun i hi ↦ hb_of_lt i (lt_trans hi hR_gt_N)⟩
  · have hex_gt : ∃ s : ℕ, 1 ≤ s ∧ N ≤ L s := by
      by_contra! hall; exact hbdd ⟨N, fun y ⟨s, hs, hsy⟩ ↦ hsy ▸ (hall s hs).le⟩
    obtain ⟨s, hs, hsN⟩ := hex_gt
    let t := qReflect (PiNat.shift^[s] a)
    have ht_mem : t ∈ univoqueSeqSet m q :=
      (qReflect_mem_univoqueSeqSet_iff hq_ioc).mpr
        (shift_iterate_mem_univoqueSeqSet hq_ioc ha_mem s)
    have ht_lt : toLex t < toLex a := by
      dsimp only [t]; rw [← toLex_qReflect_lt_iff, qReflect_qReflect]; exact (hsh s hs).1
    refine ⟨t, ht_mem, ht_lt, fun i hi ↦ ?_⟩
    have h2 := congrArg Fin.rev ((hL_spec s hs).1 i (lt_of_lt_of_le hi hsN))
    rw [Fin.rev_rev] at h2; simpa [t, qReflect_apply, PiNat.shift_iterate_apply] using h2.symm

/-- For `0 < m` and `q ∈ (1, m + 1]`, `univoqueSet m q` is closed in `ℝ` if and only if
`q ∉ closure (univoqueBaseSet m)`. -/
theorem isClosed_univoqueSet_iff {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    IsClosed (univoqueSet m q) ↔ q ∉ closure (univoqueBaseSet m) := by
  refine ⟨fun hclosed hq_cl ↦ ?_, fun hnot ↦ isClosed_univoqueSet_of_not_mem_closure ⟨hq, hnot⟩⟩
  suffices hex : ∃ u : ℕ → ℕ → Fin (m + 1),
      (∀ N : ℕ, u N ∈ univoqueSeqSet m q) ∧
        Tendsto u atTop (𝓝 (PiNat.prependWord [0] (alphaSeq m q))) by
    obtain ⟨u, hu_mem, hu_lim⟩ := hex
    have hev_lim : Tendsto (fun N ↦ qEval m q (u N)) atTop (𝓝 (1 / q)) := by
      rw [← qEval_prependWord_zero_alphaSeq hq]
      exact (continuous_qEval hq.1).tendsto _ |>.comp hu_lim
    exact one_div_not_mem_univoqueSet hm hq (hclosed.mem_of_tendsto hev_lim
      (Filter.Eventually.of_forall fun N ↦ mem_univoqueSeqSet_iff.mp (hu_mem N)))
  rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
  · have hlt_last : ∀ c : ℕ → Fin (m + 1), (∃ k : ℕ, c k < Fin.last m) →
        toLex c < toLex (fun _ ↦ Fin.last m) := fun c hex_k ↦
      toLex_lt_of_eq_lt (k := Nat.find hex_k)
        (fun _ hi ↦ le_antisymm (Fin.le_last _) (not_lt.mp (Nat.find_min hex_k hi)))
        (Nat.find_spec hex_k)
    let tail : ℕ → Fin (m + 1) := fun i ↦ if i % 2 = 0 then 0 else Fin.last m
    let u : ℕ → ℕ → Fin (m + 1) := fun N ↦
      PiNat.prependWord (0 :: List.replicate N (Fin.last m)) tail
    have hlen_le : ∀ N n k : ℕ, N + 1 ≤ k →
        (0 :: List.replicate N (Fin.last m)).length ≤ k + (n + 1) := fun _ _ _ _ ↦ by simp; omega
    refine ⟨u, fun N ↦ ?_, ?_⟩
    · rw [mem_univoqueSeqSet_iff_shift hq, alphaSeq_upper]
      refine ⟨fun n _ ↦ hlt_last _ ⟨if (n + 1) % 2 = 0 then N + 1 else N + 2, ?_⟩,
        fun n _ ↦ hlt_last _ ⟨if (n + 1) % 2 = 1 then N + 1 else N + 2, ?_⟩⟩
      · dsimp only [u, tail]; split_ifs with hpar
        · rw [PiNat.shift_iterate_apply, PiNat.prependWord_apply_of_le (hlen_le N n _ le_rfl)]
          simp only [List.length_cons, List.length_replicate,
            show N + 1 + (n + 1) - (N + 1) = n + 1 by omega, hpar, ↓reduceIte]
          exact Fin.lt_def.mpr hm
        · rw [PiNat.shift_iterate_apply, PiNat.prependWord_apply_of_le (hlen_le N n _ (by omega))]
          simp only [List.length_cons, List.length_replicate,
            show N + 2 + (n + 1) - (N + 1) = n + 2 by omega, show (n + 2) % 2 = 0 by omega,
            ↓reduceIte]
          exact Fin.lt_def.mpr hm
      · dsimp only [u, tail]; split_ifs with hpar
        · rw [qReflect_apply, PiNat.shift_iterate_apply,
            PiNat.prependWord_apply_of_le (hlen_le N n _ le_rfl)]
          simp only [List.length_cons, List.length_replicate,
            show N + 1 + (n + 1) - (N + 1) = n + 1 by omega, show (n + 1) % 2 ≠ 0 by omega,
            ↓reduceIte, Fin.rev_last]
          exact Fin.lt_def.mpr hm
        · rw [qReflect_apply, PiNat.shift_iterate_apply,
            PiNat.prependWord_apply_of_le (hlen_le N n _ (by omega))]
          simp only [List.length_cons, List.length_replicate,
            show N + 2 + (n + 1) - (N + 1) = n + 2 by omega, show (n + 2) % 2 ≠ 0 by omega,
            ↓reduceIte, Fin.rev_last]
          exact Fin.lt_def.mpr hm
    · rw [alphaSeq_upper]
      refine tendsto_of_eventually_agree fun i ↦
        Filter.eventually_atTop.mpr ⟨i + 1, fun N hNi ↦ ?_⟩
      rcases i with _ | i
      · dsimp only [u]; rw [PiNat.prependWord_apply_of_lt (by simp), prependWord_singleton_zero]
        rfl
      · dsimp only [u]
        rw [PiNat.prependWord_apply_of_lt (by simp; omega), prependWord_singleton_succ]; simp
  · by_cases hqU : q ∈ univoqueBaseSet m
    · choose t ht_mem ht_lt ht_agree using
        fun N : ℕ ↦ exists_univoqueSeqSet_lt_alphaSeq_agree ⟨hqU, hq_lt.ne⟩ N
      refine ⟨fun N ↦ PiNat.prependWord [0] (t N),
        fun N ↦ prependWord_zero_mem_univoqueSeqSet hq (ht_mem N) (ht_lt N),
        tendsto_of_eventually_agree fun i ↦ Filter.eventually_atTop.mpr ⟨i, fun N hNi ↦ ?_⟩⟩
      rcases i with _ | i
      · rw [prependWord_singleton_zero, prependWord_singleton_zero]
      · rw [prependWord_singleton_succ, prependWord_singleton_succ]; exact ht_agree N i (by omega)
    · obtain ⟨p, hp, hper⟩ := periodic_alphaSeq_of_mem_closure_diff ⟨hq_cl, hqU⟩
      obtain ⟨_, hsh⟩ := mem_closure_univoqueBaseSet_iff.mp hq_cl
      obtain ⟨v, hv_mem, hv_lim⟩ :=
        exists_tendsto_within_univoqueBaseSet ⟨hq.1, hq_lt⟩ hp hper hsh
      have hv_nhds : Tendsto v atTop (𝓝[<] q) :=
        tendsto_nhdsWithin_iff.mpr ⟨hv_lim, Filter.Eventually.of_forall fun N ↦ (hv_mem N).2⟩
      have hα_lim := (tendsto_alphaSeq_within_Iio hm hq).comp hv_nhds
      refine ⟨fun N ↦ PiNat.prependWord [0] (alphaSeq m (v N)), fun N ↦ ?_, ?_⟩
      · have hv_ioc : v N ∈ Set.Ioc 1 ((m : ℝ) + 1) := (hv_mem N).1.1
        have hv_seq : alphaSeq m (v N) ∈ univoqueSeqSet m q :=
          univoqueSeqSet_mono hv_ioc hq (hv_mem N).2.le
            (by rw [mem_univoqueSeqSet_iff, qEval_alphaSeq hv_ioc]; exact (hv_mem N).1.2)
        exact prependWord_zero_mem_univoqueSeqSet hq hv_seq
          (alphaSeq_strictMonoOn hv_ioc hq (hv_mem N).2)
      · rw [tendsto_pi_nhds] at hα_lim ⊢
        rintro (_ | i)
        · simp only [prependWord_singleton_zero]; exact tendsto_const_nhds
        · simp only [prependWord_singleton_succ]; exact hα_lim i

end Closedness

/-! ### Equality with `doublyUnivoqueSet` and closedness of `doublyUnivoqueBaseSet` -/

section DoublyUnivoque

private lemma eventually_nhds_of_Iio_Ioi {q : ℝ} {P : ℝ → Prop} (hq : P q)
    (hL : ∀ᶠ p in 𝓝[<] q, P p) (hR : ∀ᶠ p in 𝓝[>] q, P p) : ∀ᶠ p in 𝓝 q, P p := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hL
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp hR
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact hsub₁ ⟨lt_of_lt_of_le hp (min_le_left _ _), hpq⟩
  · exact hq
  · exact hsub₂ ⟨lt_of_lt_of_le hp (min_le_right _ _), hpq⟩

private lemma eventually_Ioo_nhdsWithin_Ioi {a b : ℝ} (hab : a < b) :
    ∀ᶠ p in 𝓝[>] a, p ∈ Set.Ioo a b :=
  Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab))

private lemma eventually_Ioo_nhdsWithin_Iio {a b : ℝ} (hab : a < b) :
    ∀ᶠ p in 𝓝[<] b, p ∈ Set.Ioo a b :=
  Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hab)) self_mem_nhdsWithin

private lemma eventually_agree_of_tendsto {m : ℕ} {l : Filter ℝ} {f : ℝ → ℕ → Fin (m + 1)}
    {c : ℕ → Fin (m + 1)} (ht : Tendsto f l (𝓝 c)) (M : ℕ) :
    ∀ᶠ p in l, ∀ i < M, f p i = c i := by
  have hV : (Set.pi (↑(Finset.range M)) fun i ↦ {c i}) ∈ 𝓝 c :=
    (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).mem_nhds fun _ _ ↦ rfl
  exact Filter.mem_of_superset (ht hV) fun p hp i hi ↦
    hp i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))

private lemma qEval_prependWord_snoc_eq {m : ℕ} {q : ℝ} (hq : 1 < q)
    (a : ℕ → Fin (m + 1)) (k : ℕ) (d : Fin (m + 1)) (t : ℕ → Fin (m + 1))
    (hsum : (d : ℝ) + qEval m q t = (a k : ℝ) + qEval m q (PiNat.shift^[k + 1] a)) :
    qEval m q (PiNat.prependWord ((List.ofFn fun i : Fin k ↦ a i) ++ [d]) t) =
      qEval m q a := by
  let w := (List.ofFn fun i : Fin k ↦ a i) ++ [d]
  let c := PiNat.prependWord w t
  have hw_len : w.length = k + 1 := by simp [w]
  have hc_lt : ∀ i < k, c i = a i := fun i hi ↦ by
    dsimp only [c, w]
    rw [PiNat.prependWord_apply_of_lt (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_ofFn]
  have hc_k : (PiNat.shift^[k] c) 0 = d := by
    rw [PiNat.shift_iterate_apply, zero_add]
    dsimp only [c, w]
    rw [PiNat.prependWord_apply_of_lt (by simp), List.getElem_append_right (by simp)]
    simp
  have hc_sh : PiNat.shift (PiNat.shift^[k] c) = t := funext fun i ↦ by
    rw [PiNat.shift_apply, PiNat.shift_iterate_apply]
    dsimp only [c]; rw [PiNat.prependWord_apply_of_le (by omega)]; congr 1; omega
  have hsh_a : PiNat.shift (PiNat.shift^[k] a) = PiNat.shift^[k + 1] a := funext fun i ↦ by
    simp [PiNat.shift_apply, PiNat.shift_iterate_apply, Nat.add_assoc, Nat.add_comm 1 k]
  rw [qEval_split_shift hq c k, qEval_split_shift hq a k,
    Finset.sum_congr rfl fun i hi ↦ by rw [hc_lt i (Finset.mem_range.mp hi)],
    qEval_eq_head_add_shift hq (PiNat.shift^[k] c),
    qEval_eq_head_add_shift hq (PiNat.shift^[k] a), hc_k, hc_sh, hsh_a,
    PiNat.shift_iterate_apply, zero_add]
  have hq0 : q ≠ 0 := by linarith
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  field_simp; linarith

private lemma not_mem_doublyUnivoqueSet_of_lt_at {m : ℕ} {q x : ℝ}
    (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) {u v : ℕ → Fin (m + 1)} (huv : u ≠ v)
    (hu_di : IsDoublyInfinite u) (hu_ev : qEval m q u = 1)
    (hv_di : IsDoublyInfinite v) (hv_ev : qEval m q v = 1)
    {a b : ℕ → Fin (m + 1)} (ha_ev : qEval m q a = x) (hb_ev : qEval m q b = x)
    {k : ℕ} (heq : ∀ i < k, a i = b i) (hlt : a k < b k) :
    x ∉ doublyUnivoqueSet m q := by
  have hq_ioc : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := Ioo_subset_Ioc_self hq
  intro hx_dv
  obtain ⟨_, hsub⟩ := mem_doublyUnivoqueSet_iff.mp hx_dv
  have hqk_pos : 0 < q ^ k := pow_pos (by linarith [hq.1]) k
  have hsh_eq : qEval m q (PiNat.shift^[k] a) = qEval m q (PiNat.shift^[k] b) := by
    have h1 := qEval_split_shift hq.1 a k
    have h2 := qEval_split_shift hq.1 b k
    rw [ha_ev, Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_range.mp hi)]] at h1
    rw [hb_ev] at h2
    exact (div_left_inj₀ hqk_pos.ne').mp (by linarith)
  have hsh_a1 : PiNat.shift (PiNat.shift^[k] a) = PiNat.shift^[k + 1] a := funext fun i ↦ by
    simp [PiNat.shift_apply, PiNat.shift_iterate_apply, Nat.add_assoc, Nat.add_comm 1 k]
  have hsh_b1 : PiNat.shift (PiNat.shift^[k] b) = PiNat.shift^[k + 1] b := funext fun i ↦ by
    simp [PiNat.shift_apply, PiNat.shift_iterate_apply, Nat.add_assoc, Nat.add_comm 1 k]
  set S : ℝ := (a k : ℝ) + qEval m q (PiNat.shift^[k + 1] a)
  have hS_b : S = (b k : ℝ) + qEval m q (PiNat.shift^[k + 1] b) := by
    have ha0 := qEval_eq_head_add_shift hq.1 (PiNat.shift^[k] a)
    have hb0 := qEval_eq_head_add_shift hq.1 (PiNat.shift^[k] b)
    rw [hsh_a1, PiNat.shift_iterate_apply, zero_add] at ha0
    rw [hsh_b1, PiNat.shift_iterate_apply, zero_add, ← hsh_eq, ha0] at hb0
    have hq0 : q ≠ 0 := by linarith [hq.1]
    field_simp at hb0; dsimp only [S]; linarith
  have hbk_le : (b k : ℝ) ≤ S := by
    rw [hS_b]; linarith [qEval_nonneg hq.1 (PiNat.shift^[k + 1] b)]
  have hS_le : S ≤ (a k : ℝ) + (m : ℝ) / (q - 1) := by
    dsimp only [S]; linarith [qEval_le hq.1 (PiNat.shift^[k + 1] a)]
  have hak_lt_bk : (a k : ℝ) + 1 ≤ (b k : ℝ) := by exact_mod_cast Fin.lt_def.mp hlt
  let pref := List.ofFn fun i : Fin k ↦ a i
  rcases eq_or_lt_of_le hbk_le with hbk_eq | hbk_lt
  · have hbk_pos : 1 ≤ (b k : ℕ) := by have := Fin.lt_def.mp hlt; omega
    let d : Fin (m + 1) := ⟨(b k : ℕ) - 1, by omega⟩
    have hd_coe : (d : ℝ) = (b k : ℝ) - 1 := by dsimp only [d]; rw [Nat.cast_sub hbk_pos]; simp
    let c₁ := PiNat.prependWord (pref ++ [d]) u
    let c₂ := PiNat.prependWord (pref ++ [d]) v
    have h12 : c₁ = c₂ := hsub c₁ c₂ ((isDoublyInfinite_prependWord_iff _).mpr hu_di)
      ((qEval_prependWord_snoc_eq hq.1 a k d u (by rw [hd_coe, hu_ev]; linarith)).trans ha_ev)
      ((isDoublyInfinite_prependWord_iff _).mpr hv_di)
      ((qEval_prependWord_snoc_eq hq.1 a k d v (by rw [hd_coe, hv_ev]; linarith)).trans ha_ev)
    refine huv (funext fun i ↦ ?_)
    have hi := congrFun h12 (k + 1 + i)
    have hlen : (pref ++ [d]).length = k + 1 := by simp [pref]
    dsimp only [c₁, c₂] at hi
    rw [PiNat.prependWord_apply_of_le (by omega), PiNat.prependWord_apply_of_le (by omega)] at hi
    simpa [hlen] using hi
  · rcases eq_or_lt_of_le hS_le with hS_eq | hS_lt
    · have hak_lt_m : (a k : ℕ) + 1 < m + 1 := by
        have := (b k).isLt; have := Fin.lt_def.mp hlt; omega
      let d : Fin (m + 1) := ⟨(a k : ℕ) + 1, hak_lt_m⟩
      have hd_coe : (d : ℝ) = (a k : ℝ) + 1 := by dsimp only [d]; push_cast; ring
      let c₁ := PiNat.prependWord (pref ++ [d]) (qReflect u)
      let c₂ := PiNat.prependWord (pref ++ [d]) (qReflect v)
      have h12 : c₁ = c₂ := hsub c₁ c₂
        ((isDoublyInfinite_prependWord_iff _).mpr (isDoublyInfinite_qReflect_iff.mpr hu_di))
        ((qEval_prependWord_snoc_eq hq.1 a k d (qReflect u)
          (by rw [hd_coe, qEval_qReflect hq.1, hu_ev]; linarith)).trans ha_ev)
        ((isDoublyInfinite_prependWord_iff _).mpr (isDoublyInfinite_qReflect_iff.mpr hv_di))
        ((qEval_prependWord_snoc_eq hq.1 a k d (qReflect v)
          (by rw [hd_coe, qEval_qReflect hq.1, hv_ev]; linarith)).trans ha_ev)
      refine huv (qReflect_injective (funext fun i ↦ ?_))
      have hi := congrFun h12 (k + 1 + i)
      have hlen : (pref ++ [d]).length = k + 1 := by simp [pref]
      dsimp only [c₁, c₂] at hi
      rw [PiNat.prependWord_apply_of_le (by omega), PiNat.prependWord_apply_of_le (by omega)] at hi
      simpa [hlen] using hi
    · let r₁ := S - (b k : ℝ)
      let r₂ := S - (a k : ℝ)
      have hr₁_mem : r₁ ∈ Set.Ioo 0 ((m : ℝ) / (q - 1)) :=
        ⟨by dsimp only [r₁]; linarith, by dsimp only [r₁]; linarith⟩
      have hr₂_mem : r₂ ∈ Set.Ioo 0 ((m : ℝ) / (q - 1)) :=
        ⟨by dsimp only [r₂]; linarith, by dsimp only [r₂]; linarith⟩
      let c₁ := PiNat.prependWord (pref ++ [b k]) (quasiGreedySeq m q r₁)
      let c₂ := PiNat.prependWord (pref ++ [a k]) (quasiGreedySeq m q r₂)
      have h12 : c₁ = c₂ := hsub c₁ c₂
        ((isDoublyInfinite_prependWord_iff _).mpr (isDoublyInfinite_quasiGreedySeq hq hr₁_mem))
        ((qEval_prependWord_snoc_eq hq.1 a k (b k) _
          (by rw [qEval_quasiGreedySeq hq_ioc (Ioo_subset_Ioc_self hr₁_mem)]
              dsimp only [r₁]; ring)).trans ha_ev)
        ((isDoublyInfinite_prependWord_iff _).mpr (isDoublyInfinite_quasiGreedySeq hq hr₂_mem))
        ((qEval_prependWord_snoc_eq hq.1 a k (a k) _
          (by rw [qEval_quasiGreedySeq hq_ioc (Ioo_subset_Ioc_self hr₂_mem)]
              dsimp only [r₂]; ring)).trans ha_ev)
      have hk_eq : c₁ k = c₂ k := congrFun h12 k
      dsimp only [c₁, c₂] at hk_eq
      rw [PiNat.prependWord_apply_of_lt (by simp [pref]),
        PiNat.prependWord_apply_of_lt (by simp [pref]),
        List.getElem_append_right (by simp [pref]),
        List.getElem_append_right (by simp [pref])] at hk_eq
      simp only [pref, List.length_ofFn, Nat.sub_self, List.getElem_singleton] at hk_eq
      exact hlt.ne' hk_eq

/-- For `0 < m` and `q ∈ (1, m + 1]`, `univoqueSet m q = doublyUnivoqueSet m q` if and only if
`q ∉ doublyUnivoqueBaseSet m`. -/
theorem univoqueSet_eq_doublyUnivoqueSet_iff {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    univoqueSet m q = doublyUnivoqueSet m q ↔ q ∉ doublyUnivoqueBaseSet m := by
  constructor
  · intro heq hqV
    by_cases hqU : q ∈ univoqueBaseSet m
    · apply one_div_not_mem_univoqueSet hm hq
      rw [heq, mem_doublyUnivoqueSet_iff]
      let c₁ : ℕ → Fin (m + 1) := PiNat.prependWord [⟨1, Nat.succ_lt_succ hm⟩] fun _ ↦ 0
      have hev₁ : qEval m q c₁ = 1 / q := by rw [qEval_prependWord hq.1, qEval_const_zero]; simp
      refine ⟨hev₁ ▸ qEval_mem_qInterval hq.1 c₁, ?_⟩
      suffices huniq : ∀ c : ℕ → Fin (m + 1), IsDoublyInfinite c → qEval m q c = 1 / q →
          c = PiNat.prependWord [0] (alphaSeq m q) by
        intro a b ha_di ha_ev hb_di hb_ev
        exact (huniq a ha_di ha_ev).trans (huniq b hb_di hb_ev).symm
      intro c hc_di hc_ev
      have hhead := qEval_eq_head_add_shift hq.1 c
      rw [hc_ev] at hhead
      have hq0 : q ≠ 0 := by linarith [hq.1]
      have hsum : (c 0 : ℝ) + qEval m q (PiNat.shift c) = 1 := by field_simp at hhead; linarith
      have hc0_le : (c 0 : ℕ) ≤ 1 := by
        have h1 : ((c 0 : ℕ) : ℝ) ≤ 1 := by linarith [qEval_nonneg hq.1 (PiNat.shift c)]
        exact_mod_cast h1
      rcases Nat.eq_zero_or_pos (c 0 : ℕ) with hc0 | hc0_pos
      · have hc0_fin : c 0 = 0 := Fin.ext hc0
        have hsh_ev : qEval m q (PiNat.shift c) = 1 := by
          rw [hc0_fin, Fin.val_zero, Nat.cast_zero, zero_add] at hsum; exact hsum
        obtain ⟨_, d, hd_ev, hd_uniq⟩ := mem_univoqueSet_iff.mp hqU.2
        have hsh_eq : PiNat.shift c = alphaSeq m q :=
          (hd_uniq (PiNat.shift c) hsh_ev).trans
            (hd_uniq (alphaSeq m q) (qEval_alphaSeq hq)).symm
        ext i; rcases i with _ | i
        · rw [hc0_fin, prependWord_singleton_zero]
        · rw [prependWord_singleton_succ, ← congrFun hsh_eq i, PiNat.shift_apply]
      · have hc0_eq1 : (c 0 : ℕ) = 1 := by omega
        have hsh_ev0 : qEval m q (PiNat.shift c) = 0 := by
          have : ((c 0 : ℕ) : ℝ) = 1 := by exact_mod_cast hc0_eq1
          linarith
        have hsh_inf : IsInfiniteSeq (PiNat.shift c) :=
          isInfiniteSeq_shift_iff.mpr (isDoublyInfinite_iff.mp hc_di).1
        rw [(qEval_eq_zero_iff hq.1).mp hsh_ev0] at hsh_inf
        exact (not_isInfiniteSeq_const_zero hsh_inf).elim
    · have h1_dv : (1 : ℝ) ∈ doublyUnivoqueSet m q := (mem_doublyUnivoqueBaseSet_def_iff.mp hqV).2
      rw [← heq] at h1_dv
      exact hqU ⟨hq, h1_dv⟩
  · intro hnotV
    refine Set.Subset.antisymm (univoqueSet_subset_doublyUnivoqueSet m q) fun x hx_dv ↦ ?_
    by_contra hx_nu
    have hq_lt : q < (m : ℝ) + 1 := lt_of_le_of_ne hq.2 fun heq ↦
      hnotV (univoqueBaseSet_subset_doublyUnivoqueBaseSet m
        (heq ▸ upper_mem_univoqueBaseSet hm))
    have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq.1, hq_lt⟩
    have h1_qint : (1 : ℝ) ∈ qInterval m q :=
      qEval_alphaSeq hq ▸ qEval_mem_qInterval hq.1 _
    have hnot1 : (1 : ℝ) ∉ doublyUnivoqueSet m q := fun h1 ↦
      hnotV (mem_doublyUnivoqueBaseSet_def_iff.mpr ⟨hq, h1⟩)
    rw [mem_doublyUnivoqueSet_iff] at hnot1; push Not at hnot1
    obtain ⟨u, v, hu_di, hu_ev, hv_di, hv_ev, huv⟩ := hnot1 h1_qint
    have hx_int : x ∈ qInterval m q := (mem_doublyUnivoqueSet_iff.mp hx_dv).1
    obtain ⟨a, ha_ev⟩ := exists_qEval_eq hq hx_int
    have hex_b : ∃ b : ℕ → Fin (m + 1), qEval m q b = x ∧ a ≠ b := by
      by_contra! hall
      exact hx_nu (mem_univoqueSet_iff.mpr ⟨hx_int, a, ha_ev, fun b hb ↦ (hall b hb).symm⟩)
    obtain ⟨b, hb_ev, hab⟩ := hex_b
    let k := firstDiff a b
    have hk_eq : ∀ i < k, a i = b i := fun i hi ↦ firstDiff_lt hab i hi
    rcases lt_or_gt_of_ne (firstDiff_spec hab) with hlt | hgt
    · exact not_mem_doublyUnivoqueSet_of_lt_at hq_ioo huv hu_di hu_ev hv_di hv_ev
        ha_ev hb_ev hk_eq hlt hx_dv
    · exact not_mem_doublyUnivoqueSet_of_lt_at hq_ioo huv hu_di hu_ev hv_di hv_ev
        hb_ev ha_ev (fun i hi ↦ (hk_eq i hi).symm) hgt hx_dv

private lemma exists_word_of_not_isInfiniteSeq_betaSeq {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hfin : ¬ IsInfiniteSeq (betaSeq m q)) :
    ∃ w : List (Fin (m + 1)), ∃ hw : w ≠ [],
      0 < w.getLast hw ∧ betaSeq m q = PiNat.prependWord w fun _ ↦ 0 := by
  rw [not_isInfiniteSeq_iff_isFiniteSeq, isFiniteSeq_iff] at hfin
  obtain ⟨M0, hM0⟩ := hfin
  have hb_ne0 : ∃ i : ℕ, betaSeq m q i ≠ 0 := by
    by_contra! h0
    have hev := qEval_betaSeq hq
    rw [funext h0, qEval_const_zero] at hev
    exact zero_ne_one hev
  let S := (Finset.range M0).filter fun i ↦ betaSeq m q i ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hb_ne0
    have hiM : i < M0 := by by_contra! hge; exact hi (hM0 i hge)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiM, hi⟩⟩
  let r := S.max' hS_ne
  let w := List.ofFn fun i : Fin (r + 1) ↦ betaSeq m q i
  have hw : w ≠ [] := by simp [w]
  refine ⟨w, hw, ?_, funext fun i ↦ ?_⟩
  · rw [List.getLast_eq_getElem]
    simp only [w, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    exact Fin.pos_of_ne_zero (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  · rcases lt_or_ge i (r + 1) with hi | hi
    · rw [PiNat.prependWord_apply_of_lt (by simpa [w] using hi)]
      simp only [w, List.getElem_ofFn]
    · rw [PiNat.prependWord_apply_of_le (by simpa [w] using hi)]
      rcases lt_or_ge i M0 with hiM | hiM
      · by_contra hne
        have := S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiM, hne⟩)
        omega
      · exact hM0 i hiM

private lemma tendsto_alphaSeq_within_Ioi_of_isInfiniteSeq {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) (hinf : IsInfiniteSeq (betaSeq m q)) :
    Tendsto (alphaSeq m) (𝓝[>] q) (𝓝 (alphaSeq m q)) := by
  have hq_ioc : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := Ioo_subset_Ioc_self hq
  have hba : alphaSeq m q = betaSeq m q := alphaSeq_eq_betaSeq_of_isInfiniteSeq hq_ioc hinf
  rw [tendsto_pi_nhds]
  intro K
  have hev := Filter.Eventually.and
    (eventually_agree_of_tendsto (tendsto_betaSeq_within_Ioi hq) (K + 1))
    (eventually_Ioo_nhdsWithin_Ioi hq.2)
  refine tendsto_const_nhds.congr' (hev.mono fun p ⟨hp_b, hp_ioo⟩ ↦ ?_)
  have hp_ioc : p ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_trans hq.1 hp_ioo.1, hp_ioo.2.le⟩
  have hα_lt : toLex (alphaSeq m q) < toLex (alphaSeq m p) :=
    alphaSeq_strictMonoOn hq_ioc hp_ioc hp_ioo.1
  have hα_le_β : toLex (alphaSeq m p) ≤ toLex (betaSeq m p) := by
    rw [betaSeq_def]; exact greedySeq_eq_max hp_ioc (qEval_alphaSeq hp_ioc)
  by_contra hne
  have hne_fn : alphaSeq m q ≠ alphaSeq m p := hα_lt.ne
  let d := firstDiff (alphaSeq m q) (alphaSeq m p)
  have hd_le : d ≤ K := by by_contra! hgt; exact hne (firstDiff_lt hne_fn K hgt)
  have hd_lt_a : alphaSeq m q d < alphaSeq m p d := firstDiff_lt_of_toLex_lt hα_lt
  have hbd_eq : betaSeq m p d = alphaSeq m q d := (hp_b d (by omega)).trans (congrFun hba.symm d)
  have hβ_lt_α : toLex (betaSeq m p) < toLex (alphaSeq m p) :=
    toLex_lt_of_eq_lt (k := d) (fun j hj ↦ by
      rw [hp_b j (by omega), ← hba]; exact firstDiff_lt hne_fn j hj) (hbd_eq ▸ hd_lt_a)
  exact not_le_of_gt hβ_lt_α hα_le_β

private lemma eventually_alphaSeq_agree_betaSeq_within_Ioi {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) {w : List (Fin (m + 1))}
    (hbeta : betaSeq m q = PiNat.prependWord w fun _ ↦ 0) (M : ℕ) :
    ∀ᶠ p in 𝓝[>] q, ∀ i < M, alphaSeq m p i = (PiNat.prependWord w fun _ ↦ 0) i := by
  let M' := max M w.length + 1
  refine (Filter.Eventually.and
    (eventually_agree_of_tendsto (tendsto_betaSeq_within_Ioi hq) M')
    (eventually_Ioo_nhdsWithin_Ioi hq.2)).mono fun p ⟨hp_b, hp_ioo⟩ i hi ↦ ?_
  have hp_ioc : p ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_trans hq.1 hp_ioo.1, hp_ioo.2.le⟩
  have hbp_eq : ∀ j < M', betaSeq m p j = (PiNat.prependWord w fun _ ↦ 0) j := fun j hj ↦ by
    rw [← hbeta]; exact hp_b j hj
  by_cases hinf_p : IsInfiniteSeq (betaSeq m p)
  · rw [alphaSeq_eq_betaSeq_of_isInfiniteSeq hp_ioc hinf_p]
    exact hbp_eq i (by dsimp only [M']; omega)
  · obtain ⟨w', hw', hlast', hbeta'⟩ := exists_word_of_not_isInfiniteSeq_betaSeq hp_ioc hinf_p
    have hlt_b : toLex (betaSeq m q) < toLex (betaSeq m p) :=
      betaSeq_strictMonoOn (Ioo_subset_Ioc_self hq) hp_ioc hp_ioo.1
    have hne_b : betaSeq m q ≠ betaSeq m p := hlt_b.ne
    let d := firstDiff (betaSeq m q) (betaSeq m p)
    have hd_ge : M' ≤ d := by
      by_contra! hlt_d
      exact (firstDiff_spec hne_b) ((hp_b d hlt_d).symm)
    have hbd_pos : 0 < betaSeq m p d :=
      lt_of_le_of_lt (Fin.zero_le _) (firstDiff_lt_of_toLex_lt hlt_b)
    have hd_lt_len : d < w'.length := by
      by_contra! hle_len
      rw [hbeta', PiNat.prependWord_apply_of_le hle_len] at hbd_pos
      exact lt_irrefl 0 hbd_pos
    have hαp := alphaSeq_of_betaSeq_prependWord ⟨lt_trans hq.1 hp_ioo.1, hp_ioo.2⟩
      hw' hlast' hbeta'
    have hi_lt_w' : i + 1 < w'.length := by dsimp only [M'] at hd_ge; omega
    have hget : alphaSeq m p i = w'[i]'(by omega) := by
      rw [hαp]; simp only [Nat.mod_eq_of_lt (show i < w'.length by omega)]
      exact wordDec_getElem_of_lt hi_lt_w'
    rw [hget, ← PiNat.prependWord_apply_of_lt (x := fun _ ↦ (0 : Fin (m + 1))) (by omega),
      ← hbeta']
    exact hbp_eq i (by dsimp only [M']; omega)

/-- The doubly univoque base set `doublyUnivoqueBaseSet m` is closed in `ℝ`. -/
theorem isClosed_doublyUnivoqueBaseSet (m : ℕ) : IsClosed (doublyUnivoqueBaseSet m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : doublyUnivoqueBaseSet 0 = ∅ := by ext x; simp [doublyUnivoqueBaseSet_def]
    rw [h0]; exact isClosed_empty
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq_compl
    have hq_notV : q ∉ doublyUnivoqueBaseSet m := hq_compl
    by_cases hq_le1 : q ≤ 1
    · have hG_gt1 : 1 < generalizedGoldenRatio m := (generalizedGoldenRatio_mem_Ioo hm).1
      refine Filter.mem_of_superset (Iio_mem_nhds (lt_of_le_of_lt hq_le1 hG_gt1))
        fun p hp hpV ↦ ?_
      rcases eq_or_ne p (generalizedGoldenRatio m) with rfl | hne
      · exact lt_irrefl _ hp
      · exact lt_asymm hp (generalizedGoldenRatio_lt_of_mem_doublyUnivoqueBaseSet_ne hm hpV hne)
    · push Not at hq_le1
      by_cases hq_gt : (m : ℝ) + 1 < q
      · refine Filter.mem_of_superset (Ioi_mem_nhds hq_gt) fun p hp hpV ↦
          not_le_of_gt hp (mem_doublyUnivoqueBaseSet_def_iff.mp hpV).1.2
      · push Not at hq_gt
        have hq_ioc : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨hq_le1, hq_gt⟩
        have hq_lt : q < (m : ℝ) + 1 := lt_of_le_of_ne hq_gt fun heq ↦
          hq_notV (univoqueBaseSet_subset_doublyUnivoqueBaseSet m
            (heq ▸ upper_mem_univoqueBaseSet hm))
        have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq_le1, hq_lt⟩
        have hnot_iff := hq_notV; rw [mem_doublyUnivoqueBaseSet_iff] at hnot_iff
        push Not at hnot_iff
        obtain ⟨n₀, hn₀, hn₀_not⟩ := hnot_iff hq_ioc
        have hlt_n₀ : toLex (PiNat.shift^[n₀] (alphaSeq m q)) <
            toLex (qReflect (alphaSeq m q)) := by
          by_contra hle
          exact not_le_of_gt (hn₀_not (not_lt.mp hle)) (shift_iterate_alphaSeq_le hq_ioc n₀)
        let r := firstDiff (PiNat.shift^[n₀] (alphaSeq m q)) (qReflect (alphaSeq m q))
        have hnotV_of_agree : ∀ p : ℝ,
            (∀ i < n₀ + r + 1, alphaSeq m p i = alphaSeq m q i) →
              p ∈ (doublyUnivoqueBaseSet m)ᶜ := fun p hagree hpV ↦ by
          have hne_q : PiNat.shift^[n₀] (alphaSeq m q) ≠ qReflect (alphaSeq m q) := hlt_n₀.ne
          have hlt_p : toLex (PiNat.shift^[n₀] (alphaSeq m p)) <
              toLex (qReflect (alphaSeq m p)) := by
            refine toLex_lt_of_eq_lt (k := r) (fun i hi ↦ ?_) ?_
            · have hfd := firstDiff_lt hne_q i hi
              rw [PiNat.shift_iterate_apply, qReflect_apply] at hfd ⊢
              rw [hagree (i + n₀) (by omega), hagree i (by omega), hfd]
            · have hfd := firstDiff_lt_of_toLex_lt hlt_n₀
              rw [PiNat.shift_iterate_apply, qReflect_apply] at hfd ⊢
              rw [hagree (r + n₀) (by omega), hagree r (by omega)]; exact hfd
          exact not_le_of_gt hlt_p ((mem_doublyUnivoqueBaseSet_iff.mp hpV).2 n₀ hn₀).1
        have hL : ∀ᶠ p in 𝓝[<] q, p ∈ (doublyUnivoqueBaseSet m)ᶜ :=
          (eventually_agree_of_tendsto (tendsto_alphaSeq_within_Iio hm hq_ioc)
            (n₀ + r + 1)).mono hnotV_of_agree
        have hR : ∀ᶠ p in 𝓝[>] q, p ∈ (doublyUnivoqueBaseSet m)ᶜ := by
          by_cases hinf : IsInfiniteSeq (betaSeq m q)
          · exact (eventually_agree_of_tendsto
              (tendsto_alphaSeq_within_Ioi_of_isInfiniteSeq hq_ioo hinf)
              (n₀ + r + 1)).mono hnotV_of_agree
          · obtain ⟨w, hw, _, hbeta⟩ := exists_word_of_not_isInfiniteSeq_betaSeq hq_ioc hinf
            have hlen_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
            refine (eventually_alphaSeq_agree_betaSeq_within_Ioi hq_ioo hbeta
              (2 * w.length + 2)).mono fun p hagree hpV ↦ ?_
            have h0_le : ∀ i ≤ w.length, PiNat.shift^[w.length] (alphaSeq m p) i = 0 :=
              fun i hi ↦ by
                rw [PiNat.shift_iterate_apply, hagree (i + w.length) (by omega),
                  PiNat.prependWord_apply_of_le (by omega)]
            have href_pos : ∃ i ≤ w.length, 0 < qReflect (alphaSeq m p) i := by
              refine ⟨w.length, le_rfl, ?_⟩
              rw [qReflect_apply, hagree w.length (by omega),
                PiNat.prependWord_apply_of_le le_rfl, Fin.rev_zero]
              exact Fin.lt_def.mpr hm
            let k₀ := Nat.find href_pos
            have hk₀_spec := Nat.find_spec href_pos
            have hlt_L : toLex (PiNat.shift^[w.length] (alphaSeq m p)) <
                toLex (qReflect (alphaSeq m p)) :=
              toLex_lt_of_eq_lt (k := k₀) (fun i hi ↦ by
                rw [h0_le i (lt_of_lt_of_le hi hk₀_spec.1).le]
                exact (le_antisymm (not_lt.mp fun hpos ↦
                  Nat.find_min href_pos hi ⟨(lt_of_lt_of_le hi hk₀_spec.1).le, hpos⟩)
                  (Fin.zero_le _)).symm)
                (by rw [h0_le k₀ hk₀_spec.1]; exact hk₀_spec.2)
            exact not_le_of_gt hlt_L
              ((mem_doublyUnivoqueBaseSet_iff.mp hpV).2 w.length hlen_pos).1
        exact eventually_nhds_of_Iio_Ioi hq_compl hL hR

end DoublyUnivoque

/-! ### Local and interval constancy of `univoqueSeqSet` -/

section LocalConstancy

/-- On `(1, m + 1] \ doublyUnivoqueBaseSet m`, the symbolic univoque code set `univoqueSeqSet m`
is locally constant. -/
theorem univoqueSeqSet_eqOn_nhds_of_not_mem_doublyUnivoqueBaseSet {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1) \ doublyUnivoqueBaseSet m) :
    ∀ᶠ p in 𝓝 q, univoqueSeqSet m p = univoqueSeqSet m q := by
  have hm : 0 < m := pos_m_of_mem_Ioc hq.1
  have hq_lt : q < (m : ℝ) + 1 := lt_of_le_of_ne hq.1.2 fun heq ↦
    hq.2 (univoqueBaseSet_subset_doublyUnivoqueBaseSet m (heq ▸ upper_mem_univoqueBaseSet hm))
  have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq.1.1, hq_lt⟩
  have hq_ncl : q ∉ closure (univoqueBaseSet m) := fun hcl ↦ by
    obtain ⟨_, hsh⟩ := mem_closure_univoqueBaseSet_iff.mp hcl
    exact hq.2 (mem_doublyUnivoqueBaseSet_iff.mpr
      ⟨hq.1, fun n hn ↦ ⟨(hsh n hn).1.le, (hsh n hn).2⟩⟩)
  have hL : ∀ᶠ p in 𝓝[<] q, univoqueSeqSet m p = univoqueSeqSet m q := by
    obtain ⟨n, _, hup, hlo⟩ := univoqueSeqSet_prefix_bound ⟨hq.1, hq_ncl⟩
    refine (Filter.Eventually.and
      (eventually_agree_of_tendsto (tendsto_alphaSeq_within_Iio hm hq.1) n)
      (eventually_Ioo_nhdsWithin_Iio hq.1.1)).mono fun p ⟨hagree, hp_ioo⟩ ↦ ?_
    have hp_ioc : p ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨hp_ioo.1, (lt_trans hp_ioo.2 hq_lt).le⟩
    exact Set.Subset.antisymm (univoqueSeqSet_mono hp_ioc hq.1 hp_ioo.2.le)
      (univoqueSeqSet_subset_of_alphaSeq_agree hq.1 hp_ioc hup hlo hagree)
  have hnot_iff := hq.2; rw [mem_doublyUnivoqueBaseSet_iff] at hnot_iff; push Not at hnot_iff
  obtain ⟨n₀, hn₀, hn₀_not⟩ := hnot_iff hq.1
  have hlt_n₀ : toLex (PiNat.shift^[n₀] (alphaSeq m q)) <
      toLex (qReflect (alphaSeq m q)) := by
    by_contra hle
    exact not_le_of_gt (hn₀_not (not_lt.mp hle)) (shift_iterate_alphaSeq_le hq.1 n₀)
  have href_n₀ : toLex (alphaSeq m q) < toLex (qReflect (PiNat.shift^[n₀] (alphaSeq m q))) := by
    rw [← toLex_qReflect_lt_iff, qReflect_qReflect]; exact hlt_n₀
  have hex_bad_upper : ∀ {p : ℝ} (hp : p ∈ Set.Ioc 1 ((m : ℝ) + 1))
      {c : ℕ → Fin (m + 1)} (_ : c ∈ univoqueSeqSet m p) (_ : c ∉ univoqueSeqSet m q),
      ∃ d ∈ univoqueSeqSet m p, ∃ j : ℕ,
        d j < Fin.last m ∧ toLex (alphaSeq m q) ≤ toLex (PiNat.shift^[j + 1] d) := by
    intro p hp c hcp hcnq
    rw [mem_univoqueSeqSet_iff_shift hq.1] at hcnq; push Not at hcnq
    by_cases h1 : ∃ j : ℕ, c j < Fin.last m ∧
        ¬ toLex (PiNat.shift^[j + 1] c) < toLex (alphaSeq m q)
    · obtain ⟨j, hcj, hle⟩ := h1; exact ⟨c, hcp, j, hcj, not_lt.mp hle⟩
    · push Not at h1; obtain ⟨j, hcj, hle⟩ := hcnq h1
      refine ⟨qReflect c, (qReflect_mem_univoqueSeqSet_iff hp).mpr hcp, j, ?_, ?_⟩
      · rw [qReflect_apply, ← Fin.rev_zero, Fin.rev_lt_rev]; exact hcj
      · rw [← qReflect_shift_iterate]; exact not_lt.mp hle
  have hR : ∀ᶠ p in 𝓝[>] q, univoqueSeqSet m p = univoqueSeqSet m q := by
    have hev_ioo := eventually_Ioo_nhdsWithin_Ioi hq_lt
    by_cases hinf : IsInfiniteSeq (betaSeq m q)
    · let r := firstDiff (alphaSeq m q) (qReflect (PiNat.shift^[n₀] (alphaSeq m q)))
      let M := n₀ + r + 1
      refine (Filter.Eventually.and
        (eventually_agree_of_tendsto (tendsto_alphaSeq_within_Ioi_of_isInfiniteSeq hq_ioo hinf) M)
        hev_ioo).mono fun p ⟨hagree, hp_ioo⟩ ↦ ?_
      have hp_ioc : p ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_trans hq.1.1 hp_ioo.1, hp_ioo.2.le⟩
      refine Set.Subset.antisymm (fun c hcp ↦ ?_) (univoqueSeqSet_mono hq.1 hp_ioc hp_ioo.1.le)
      by_contra hcnq
      obtain ⟨d, hdp, j, hdj, hle_d⟩ := hex_bad_upper hp_ioc hcp hcnq
      have hlt_dp := ((mem_univoqueSeqSet_iff_shift hp_ioc).mp hdp).1 j hdj
      have hd_agree : ∀ i < M, PiNat.shift^[j + 1] d i = alphaSeq m q i := by
        intro i hi; by_contra hne_i
        rcases eq_or_ne (alphaSeq m q) (PiNat.shift^[j + 1] d) with heq_fn | hne_fn
        · exact hne_i (congrFun heq_fn.symm i)
        · let k := firstDiff (alphaSeq m q) (PiNat.shift^[j + 1] d)
          have hk_le : k ≤ i := by by_contra! hgt; exact hne_i (firstDiff_lt hne_fn i hgt).symm
          have hk_lt_d := firstDiff_lt_of_toLex_lt (lt_of_le_of_ne hle_d hne_fn)
          exact lt_asymm hlt_dp (toLex_lt_of_eq_lt (k := k)
            (fun s hs ↦ (hagree s (by omega)).trans (firstDiff_lt hne_fn s hs))
            ((hagree k (by omega)).trans_lt hk_lt_d))
      have hdj1_pos : 0 < d (j + 1) := by
        have h0 := hd_agree 0 (by dsimp only [M]; omega)
        rw [PiNat.shift_iterate_apply, zero_add] at h0
        rw [h0]; exact alphaSeq_zero_pos hm hq.1.1
      have href_dp := ((mem_univoqueSeqSet_iff_prefix_ne hp_ioc).mp hdp).2 (j + 1 + n₀)
        ⟨j + 1, by omega, hdj1_pos.ne'⟩
      have hne_r : alphaSeq m q ≠ qReflect (PiNat.shift^[n₀] (alphaSeq m q)) := href_n₀.ne
      refine lt_asymm href_dp (toLex_lt_of_eq_lt (k := r) (fun s hs ↦ ?_) ?_)
      · have hfd := firstDiff_lt hne_r s hs
        have h1 := hd_agree (s + n₀) (by dsimp only [M]; omega)
        rw [PiNat.shift_iterate_apply] at h1
        rw [hagree s (by dsimp only [M]; omega), hfd, qReflect_apply, qReflect_apply,
          PiNat.shift_iterate_apply, PiNat.shift_iterate_apply]
        congr 1; rw [show s + (j + 1 + n₀) = s + n₀ + (j + 1) by omega]; exact h1.symm
      · have hfd := firstDiff_lt_of_toLex_lt href_n₀
        have h1 := hd_agree (r + n₀) (by dsimp only [M]; omega)
        rw [PiNat.shift_iterate_apply] at h1
        rw [hagree r (by dsimp only [M]; omega), qReflect_apply, PiNat.shift_iterate_apply,
          show r + (j + 1 + n₀) = r + n₀ + (j + 1) by omega, h1]
        simpa [qReflect_apply, PiNat.shift_iterate_apply] using hfd
    · obtain ⟨w, hw, hlast, hbeta⟩ := exists_word_of_not_isInfiniteSeq_betaSeq hq.1 hinf
      set L := w.length
      have hL_pos : 1 ≤ L := List.length_pos_of_ne_nil hw
      have hαq := alphaSeq_of_betaSeq_prependWord hq_ioo hw hlast hbeta
      have hαq_per : Function.Periodic (alphaSeq m q) L := fun i ↦ by
        rw [hαq]; dsimp only; simp only [show L = w.length from rfl, Nat.add_mod_right]
      have hw0_pos : 0 < w[0]'hL_pos := by
        rcases eq_or_lt_of_le hL_pos with hL1 | hL2
        · have hgl := List.getLast_eq_getElem hw
          have hlast' : 0 < w[w.length - 1] := hgl ▸ hlast
          have hidx : w.length - 1 = 0 := by omega
          have heq0 : w[w.length - 1] = w[0] := by congr 1
          exact heq0 ▸ hlast'
        · have h0_pos := alphaSeq_zero_pos hm hq.1.1
          rw [hαq] at h0_pos; simp only [Nat.zero_mod] at h0_pos
          rw [wordDec_getElem_of_lt (w := w) (i := 0) (by omega)] at h0_pos
          exact h0_pos
      refine (Filter.Eventually.and
        (eventually_alphaSeq_agree_betaSeq_within_Ioi hq_ioo hbeta (2 * L + 2))
        hev_ioo).mono fun p ⟨hagree, hp_ioo⟩ ↦ ?_
      have hp_ioc : p ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_trans hq.1.1 hp_ioo.1, hp_ioo.2.le⟩
      refine Set.Subset.antisymm (fun c hcp ↦ ?_) (univoqueSeqSet_mono hq.1 hp_ioc hp_ioo.1.le)
      by_contra hcnq
      obtain ⟨d, hdp, j, hdj, hle_d⟩ := hex_bad_upper hp_ioc hcp hcnq
      set u := PiNat.shift^[j + 1] d
      have hu_sh_lt : ∀ t : ℕ, toLex (PiNat.shift^[t] u) < toLex (alphaSeq m p) := fun t ↦ by
        have h1 := ((mem_univoqueSeqSet_iff_prefix_ne hp_ioc).mp hdp).1 (j + 1 + t)
          ⟨j, by omega, hdj.ne⟩
        have heq : PiNat.shift^[j + 1 + t] d = PiNat.shift^[t] u := funext fun s ↦ by
          simp [u, PiNat.shift_iterate_apply, Nat.add_assoc, Nat.add_comm (j + 1) t]
        rw [← heq]; exact h1
      have hu0_pos : 0 < u 0 := by
        refine lt_of_lt_of_le (alphaSeq_zero_pos hm hq.1.1) ?_
        by_contra! hlt0
        exact not_lt_of_ge hle_d
          (toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) hlt0)
      have hu_ref_lt : ∀ s : ℕ, 1 ≤ s →
          toLex (qReflect (PiNat.shift^[s] u)) < toLex (alphaSeq m p) := fun s hs ↦ by
        have hdj1_ne0 : d (j + 1) ≠ 0 := by
          simpa [u, PiNat.shift_iterate_apply] using hu0_pos.ne'
        have h1 := ((mem_univoqueSeqSet_iff_prefix_ne hp_ioc).mp hdp).2 (j + 1 + s)
          ⟨j + 1, by omega, hdj1_ne0⟩
        have heq : PiNat.shift^[j + 1 + s] d = PiNat.shift^[s] u := funext fun i ↦ by
          simp [u, PiNat.shift_iterate_apply, Nat.add_assoc, Nat.add_comm (j + 1) s]
        rw [← heq]; exact h1
      have h_no_w : ∀ t : ℕ, ¬ ∀ i (hi : i < L), u (t + i) = w[i]'hi := by
        intro t hpref
        have hzeros : ∀ i ≤ L, u (t + L + i) = 0 := by
          intro i hi; by_contra hne0
          let S0 := (Finset.range (i + 1)).filter fun s ↦ u (t + L + s) ≠ 0
          have hS0_ne : S0.Nonempty :=
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩⟩
          let s₀ := S0.min' hS0_ne
          have hs₀_mem := S0.min'_mem hS0_ne
          have hs₀_lt : s₀ ≤ i := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hs₀_mem).1; omega
          refine lt_asymm (hu_sh_lt t) (toLex_lt_of_eq_lt (k := L + s₀) (fun r hr ↦ ?_) ?_)
          · rcases lt_or_ge r L with hrL | hrL
            · rw [hagree r (by omega), PiNat.prependWord_apply_of_lt hrL,
                PiNat.shift_iterate_apply, Nat.add_comm r t, hpref r hrL]
            · rw [hagree r (by omega), PiNat.prependWord_apply_of_le hrL,
                PiNat.shift_iterate_apply]
              by_contra hne_r
              have hmem_r : r - L ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                by rw [show t + L + (r - L) = r + t by omega]; exact Ne.symm hne_r⟩
              exact not_le_of_gt (show r - L < s₀ by omega) (S0.min'_le _ hmem_r)
          · rw [hagree (L + s₀) (by omega), PiNat.prependWord_apply_of_le (by omega),
              PiNat.shift_iterate_apply, show L + s₀ + t = t + L + s₀ by omega]
            exact Fin.pos_of_ne_zero (Finset.mem_filter.mp hs₀_mem).2
        have hex_lt : ∃ i ≤ L, alphaSeq m p i < Fin.last m := ⟨L, le_rfl, by
          rw [hagree L (by omega), PiNat.prependWord_apply_of_le le_rfl]
          exact Fin.lt_def.mpr hm⟩
        let k₀ := Nat.find hex_lt
        have hk₀ := Nat.find_spec hex_lt
        refine lt_asymm (hu_ref_lt (t + L) (by omega))
          (toLex_lt_of_eq_lt (k := k₀) (fun i hi ↦ ?_) ?_)
        · have hi_le : i ≤ L := (lt_of_lt_of_le hi hk₀.1).le
          have hap_last : alphaSeq m p i = Fin.last m := le_antisymm (Fin.le_last _)
            (not_lt.mp fun hlt_i ↦ Nat.find_min hex_lt hi ⟨hi_le, hlt_i⟩)
          rw [hap_last, qReflect_apply, PiNat.shift_iterate_apply,
            show i + (t + L) = t + L + i by omega, hzeros i hi_le, Fin.rev_zero]
        · rw [qReflect_apply, PiNat.shift_iterate_apply,
            show k₀ + (t + L) = t + L + k₀ by omega, hzeros k₀ hk₀.1, Fin.rev_zero]
          exact hk₀.2
      have hsqueeze : ∀ v : ℕ → Fin (m + 1),
          toLex (alphaSeq m q) ≤ toLex v → toLex v < toLex (alphaSeq m p) →
            (∀ i (hi : i < L), v i = (wordDec w)[i]'(by rw [wordDec_length]; exact hi)) ∨
              (∀ i (hi : i < L), v i = w[i]'hi) := by
        intro v hqv hvp
        have hpre : ∀ i (hi : i + 1 < L), v i = w[i]'(by omega) := fun i hi ↦ by
          induction i using Nat.strong_induction_on with | _ i ih =>
            have hdec_i : alphaSeq m q i = w[i]'(by omega) := by
              rw [hαq]; simp only [Nat.mod_eq_of_lt (show i < w.length by omega)]
              exact wordDec_getElem_of_lt hi
            have hap_i : alphaSeq m p i = w[i]'(by omega) := by
              rw [hagree i (by omega), PiNat.prependWord_apply_of_lt (by omega)]
            refine le_antisymm ?_ ?_
            · by_contra! hgt_v
              refine lt_asymm hvp (toLex_lt_of_eq_lt (k := i) (fun r hr ↦ ?_) (hap_i ▸ hgt_v))
              rw [ih r hr (by omega), hagree r (by omega),
                PiNat.prependWord_apply_of_lt (by omega)]
            · by_contra! hlt_v
              refine not_lt_of_ge hqv (toLex_lt_of_eq_lt (k := i) (fun r hr ↦ ?_) (hdec_i ▸ hlt_v))
              rw [ih r hr (by omega), hαq]
              simp only [Nat.mod_eq_of_lt (show r < w.length by omega)]
              exact (wordDec_getElem_of_lt (by omega)).symm
        have hαq_last : alphaSeq m q (L - 1) =
            (wordDec w)[L - 1]'(by rw [wordDec_length]; omega) := by
          rw [hαq]; simp only [Nat.mod_eq_of_lt (show L - 1 < w.length by omega)]
        have hap_last : alphaSeq m p (L - 1) = w[L - 1]'(by omega) := by
          rw [hagree (L - 1) (by omega), PiNat.prependWord_apply_of_lt (by omega)]
        have hle_lo : (wordDec w)[L - 1]'(by rw [wordDec_length]; omega) ≤ v (L - 1) := by
          by_contra! hlt_v
          refine not_lt_of_ge hqv (toLex_lt_of_eq_lt (k := L - 1) (fun r hr ↦ ?_)
            (hαq_last ▸ hlt_v))
          rw [hpre r (by omega), hαq]; simp only [Nat.mod_eq_of_lt (show r < w.length by omega)]
          exact (wordDec_getElem_of_lt (by omega)).symm
        have hle_hi : v (L - 1) ≤ w[L - 1]'(by omega) := by
          by_contra! hgt_v
          refine lt_asymm hvp (toLex_lt_of_eq_lt (k := L - 1) (fun r hr ↦ ?_)
            (hap_last ▸ hgt_v))
          rw [hpre r (by omega), hagree r (by omega), PiNat.prependWord_apply_of_lt (by omega)]
        have hlast_pos_val : 0 < (w[L - 1]'(by omega) : ℕ) :=
          Fin.lt_def.mp ((List.getLast_eq_getElem hw) ▸ hlast)
        have hdec_val : ((wordDec w)[L - 1]'(by rw [wordDec_length]; omega) : ℕ) =
            (w[L - 1]'(by omega) : ℕ) - 1 := by
          have hgl := wordDec_getLast_val hw hlast
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem] at hgl
          simpa only [wordDec_length] using hgl
        rcases eq_or_lt_of_le hle_hi with heq_hi | hlt_hi
        · right; intro i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show i < (L - 1).succ by omega)) with _ | rfl
          · exact hpre i (by omega)
          · exact heq_hi
        · left
          have heq_lo : v (L - 1) = (wordDec w)[L - 1]'(by rw [wordDec_length]; omega) := by
            apply Fin.ext; have := Fin.le_def.mp hle_lo; have := Fin.lt_def.mp hlt_hi; omega
          intro i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show i < (L - 1).succ by omega)) with _ | rfl
          · rw [hpre i (by omega), wordDec_getElem_of_lt (by omega)]
          · exact heq_lo
      have hblock : ∀ k : ℕ, toLex (alphaSeq m q) ≤ toLex (PiNat.shift^[k * L] u) ∧
          ∀ i (hi : i < L), u (k * L + i) =
            (wordDec w)[i]'(by rw [wordDec_length]; exact hi) := fun k ↦ by
        induction k with
        | zero =>
          simp only [zero_mul, Function.iterate_zero, id_eq, zero_add]
          rcases hsqueeze u hle_d (hu_sh_lt 0) with hdec | hw_eq
          · exact ⟨hle_d, hdec⟩
          · exact (h_no_w 0 fun i hi ↦ by simpa using hw_eq i hi).elim
        | succ k ih =>
          have hle_next : toLex (alphaSeq m q) ≤ toLex (PiNat.shift^[(k + 1) * L] u) := by
            by_contra! hlt_next
            obtain ⟨r, hr_eq, hr_lt⟩ := lex_lt_elim hlt_next
            refine not_lt_of_ge ih.1 (toLex_lt_of_eq_lt (k := L + r) (fun s hs ↦ ?_) ?_)
            · rcases lt_or_ge s L with hsL | hsL
              · rw [PiNat.shift_iterate_apply, Nat.add_comm s (k * L), ih.2 s hsL, hαq]
                simp only [Nat.mod_eq_of_lt (show s < w.length from hsL)]
              · have h1 := hr_eq (s - L) (by omega)
                rw [PiNat.shift_iterate_apply] at h1 ⊢
                have hidx : s + k * L = s - L + (k + 1) * L := by
                  calc
                    s + k * L = (s - L) + (k * L + L) := by omega
                    _ = s - L + (k + 1) * L := by rw [Nat.succ_mul]
                rw [hidx, h1]
                have hper := (hαq_per (s - L)).symm
                rw [show s - L + L = s by omega] at hper
                exact hper
            · rw [PiNat.shift_iterate_apply] at hr_lt ⊢
              rw [show L + r + k * L = r + (k + 1) * L by ring]
              have hper := (hαq_per r).symm
              rw [Nat.add_comm r L] at hper
              rw [← hper]
              exact hr_lt
          rcases hsqueeze (PiNat.shift^[(k + 1) * L] u) hle_next (hu_sh_lt ((k + 1) * L))
              with hdec | hw_eq
          · refine ⟨hle_next, fun i hi ↦ ?_⟩
            have h1 := hdec i hi
            rw [PiNat.shift_iterate_apply, Nat.add_comm i ((k + 1) * L)] at h1
            exact h1
          · exact (h_no_w ((k + 1) * L) fun i hi ↦ by
              have h1 := hw_eq i hi
              rw [PiNat.shift_iterate_apply, Nat.add_comm i ((k + 1) * L)] at h1
              exact h1).elim
      have hu_eq_α : u = alphaSeq m q := funext fun idx ↦ by
        have h1 := (hblock (idx / L)).2 (idx % L) (Nat.mod_lt idx hL_pos)
        rw [Nat.div_add_mod' idx L] at h1
        rw [hαq]
        exact h1
      set z := qReflect (PiNat.shift^[n₀] (alphaSeq m q))
      have hz_lt_p : toLex z < toLex (alphaSeq m p) := by
        dsimp only [z]; rw [← hu_eq_α]; exact hu_ref_lt n₀ hn₀
      have hz_per : Function.Periodic z L := fun i ↦ by
        simp only [z, qReflect_apply, PiNat.shift_iterate_apply]
        rw [show i + L + n₀ = i + n₀ + L by omega, hαq_per (i + n₀)]
      rcases hsqueeze z href_n₀.le hz_lt_p with hz_dec | hz_w
      · have hz_eq : z = alphaSeq m q := funext fun idx ↦ by
          have hdiv : idx = idx % L + idx / L * L := by have := Nat.div_add_mod' idx L; omega
          calc z idx = z (idx % L + idx / L * L) := congrArg z hdiv
            _ = z (idx % L) := Function.Periodic.nat_mul hz_per (idx / L) (idx % L)
            _ = (wordDec w)[idx % L]'(by rw [wordDec_length]; exact Nat.mod_lt idx hL_pos) :=
              hz_dec (idx % L) (Nat.mod_lt idx hL_pos)
            _ = alphaSeq m q idx := by rw [hαq]
        exact href_n₀.ne hz_eq.symm
      · refine lt_asymm hz_lt_p (toLex_lt_of_eq_lt (k := L) (fun i hi ↦ ?_) ?_)
        · rw [hagree i (by omega), PiNat.prependWord_apply_of_lt hi, hz_w i hi]
        · rw [hagree L (by omega), PiNat.prependWord_apply_of_le le_rfl]
          have hzL : z L = z 0 := by simpa using hz_per 0
          rw [hzL, hz_w 0 hL_pos]; exact hw0_pos
  exact eventually_nhds_of_Iio_Ioi rfl hL hR

/-- If `1 ≤ p₁ < p₂ ≤ m + 1`, `p₂ ∉ closure (univoqueBaseSet m)`, and `(p₁, p₂)` is disjoint from
`doublyUnivoqueBaseSet m`, then `univoqueSeqSet m q = univoqueSeqSet m p₂` for all
`q ∈ (p₁, p₂]`. -/
theorem univoqueSeqSet_eq_of_Ioo_disjoint_doublyUnivoqueBaseSet {m : ℕ} {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ (m : ℝ) + 1)
    (hp₂_cl : p₂ ∉ closure (univoqueBaseSet m))
    (hdisj : Disjoint (Set.Ioo p₁ p₂) (doublyUnivoqueBaseSet m)) {q : ℝ}
    (hq : q ∈ Set.Ioc p₁ p₂) :
    univoqueSeqSet m q = univoqueSeqSet m p₂ := by
  rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
  · rfl
  · have hp₂_ioc : p₂ ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_of_le_of_lt hp₁ hp₁₂, hp₂⟩
    have hm : 0 < m := pos_m_of_mem_Ioc hp₂_ioc
    obtain ⟨n, _, hup, hlo⟩ := univoqueSeqSet_prefix_bound ⟨hp₂_ioc, hp₂_cl⟩
    obtain ⟨δ, hδ, hsub_δ⟩ := Metric.mem_nhdsWithin_iff.mp
      (eventually_agree_of_tendsto (tendsto_alphaSeq_within_Iio hm hp₂_ioc) n)
    let x₀ := max ((p₁ + p₂) / 2) (p₂ - δ / 2)
    have hx₀_ioo : x₀ ∈ Set.Ioo p₁ p₂ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hx₀_eq : univoqueSeqSet m x₀ = univoqueSeqSet m p₂ := by
      have hx₀_ioc : x₀ ∈ Set.Ioc 1 ((m : ℝ) + 1) :=
        ⟨lt_of_le_of_lt hp₁ hx₀_ioo.1, (lt_of_lt_of_le hx₀_ioo.2 hp₂).le⟩
      have hx₀_ball : x₀ ∈ Metric.ball p₂ δ ∩ Set.Iio p₂ := by
        refine ⟨?_, hx₀_ioo.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hx₀_ioo.2])]
        linarith [le_max_right ((p₁ + p₂) / 2) (p₂ - δ / 2)]
      exact Set.Subset.antisymm (univoqueSeqSet_mono hx₀_ioc hp₂_ioc hx₀_ioo.2.le)
        (univoqueSeqSet_subset_of_alphaSeq_agree hp₂_ioc hx₀_ioc hup hlo (hsub_δ hx₀_ball))
    let U₁ := interior {x : ℝ | univoqueSeqSet m x = univoqueSeqSet m p₂}
    let U₂ := interior {x : ℝ | univoqueSeqSet m x ≠ univoqueSeqSet m p₂}
    have hcov : Set.Ioo p₁ p₂ ⊆ U₁ ∪ U₂ := fun x hx ↦ by
      have hx_ioc : x ∈ Set.Ioc 1 ((m : ℝ) + 1) :=
        ⟨lt_of_le_of_lt hp₁ hx.1, (lt_of_lt_of_le hx.2 hp₂).le⟩
      have hev := univoqueSeqSet_eqOn_nhds_of_not_mem_doublyUnivoqueBaseSet
        ⟨hx_ioc, Set.disjoint_left.mp hdisj hx⟩
      by_cases hxeq : univoqueSeqSet m x = univoqueSeqSet m p₂
      · left; exact mem_interior_iff_mem_nhds.mpr (hev.mono fun _ hy ↦ hy.trans hxeq)
      · right; exact mem_interior_iff_mem_nhds.mpr (hev.mono fun _ hy ↦ hy.symm ▸ hxeq)
    have hne₁ : (Set.Ioo p₁ p₂ ∩ U₁).Nonempty := ⟨x₀, hx₀_ioo,
      (hcov hx₀_ioo).resolve_right fun h2 ↦ interior_subset h2 hx₀_eq⟩
    by_contra hq_neq
    have hne₂ : (Set.Ioo p₁ p₂ ∩ U₂).Nonempty := ⟨q, ⟨hq.1, hq_lt⟩,
      (hcov ⟨hq.1, hq_lt⟩).resolve_left fun h1 ↦ hq_neq (interior_subset h1)⟩
    obtain ⟨z, _, hz₁, hz₂⟩ :=
      isPreconnected_Ioo (a := p₁) (b := p₂) U₁ U₂ isOpen_interior isOpen_interior hcov hne₁ hne₂
    exact interior_subset hz₂ (interior_subset hz₁)

end LocalConstancy

end NumberTheory.QExpansion
