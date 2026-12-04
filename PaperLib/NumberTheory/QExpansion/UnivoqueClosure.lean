/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.QExpansion.KomornikLoreti

/-!
# Closure of the Univoque Base Set and One-Sided Approximations

Shift characterization of `closure (univoqueBaseSet m)`, periodicity of
`closure (univoqueBaseSet m) \ univoqueBaseSet m`, and left/right sequence approximations in
`univoqueBaseSet m`.

## Main declarations

* `exists_tendsto_within_univoqueBaseSet`: left approximation in `univoqueBaseSet m` for
  periodic `alphaSeq m q` satisfying the closure shift bounds.
* `mem_closure_univoqueBaseSet_iff`: shift characterization of `closure (univoqueBaseSet m)`.
* `periodic_alphaSeq_of_mem_closure_diff`: periodicity of `alphaSeq m q` on
  `closure (univoqueBaseSet m) \ univoqueBaseSet m`.
* `exists_tendsto_Ioi_univoqueBaseSet`: right approximation in `univoqueBaseSet m` for every
  `q ∈ univoqueBaseSet m \ {m + 1}`.
-/

public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Private lexicographic, first-difference, and digit helpers -/

private lemma lex_lt_elim {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : toLex a < toLex b) :
    ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := h

private noncomputable def firstDiff {m : ℕ} (a b : ℕ → Fin (m + 1)) : ℕ :=
  by classical exact if h : ∃ k : ℕ, a k ≠ b k then Nat.find h else 0

private lemma firstDiff_spec {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : a ≠ b) :
    a (firstDiff a b) ≠ b (firstDiff a b) := by
  classical
  have hex : ∃ k : ℕ, a k ≠ b k := by
    by_contra! hall; exact h (funext hall)
  dsimp only [firstDiff]; split_ifs
  exact Nat.find_spec hex

private lemma firstDiff_lt {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : a ≠ b) (i : ℕ)
    (hi : i < firstDiff a b) : a i = b i := by
  classical
  have hex : ∃ k : ℕ, a k ≠ b k := by
    by_contra! hall; exact h (funext hall)
  dsimp only [firstDiff] at hi; split_ifs at hi
  by_contra hne
  exact Nat.find_min hex hi hne

private lemma periodic_mod {α : Type*} {f : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic f p) (n : ℕ) : f (n % p) = f n := by
  induction n using Nat.strong_induction_on with | _ n ihn =>
    rcases lt_or_ge n p with hn | hn
    · rw [Nat.mod_eq_of_lt hn]
    · rw [Nat.mod_eq_sub_mod hn, ihn (n - p) (by omega), ← hper (n - p),
        show n - p + p = n by omega]

private lemma wordDoubleSeq_apply_of_lt_len {m : ℕ} {w : List (Fin (m + 1))} (hw : w ≠ [])
    {i : ℕ} (hi : i < w.length) :
    wordDoubleSeq w i = w[i]'hi := by
  have h0 : i < (wordDoubleIter w 0).length := by rw [wordDoubleIter_zero]; exact hi
  rw [wordDoubleSeq_apply_eq_iter hw 0 i h0]
  have heq : wordDoubleIter w 0 = w := wordDoubleIter_zero w
  simp only [heq]

private lemma wordDoubleSeq_apply_of_lt_two_mul {m : ℕ} {w : List (Fin (m + 1))} (hw : w ≠ [])
    {i : ℕ} (hi : i < w.length + w.length) :
    wordDoubleSeq w i = (w ++ wordInc (wordReflect w))[i]'(by
      rw [List.length_append, wordInc_length, wordReflect_length]; exact hi) := by
  have h1 : i < (wordDoubleIter w 1).length := by
    rw [wordDoubleIter_succ, wordDoubleIter_zero, wordDouble_length]; omega
  rw [wordDoubleSeq_apply_eq_iter hw 1 i h1]
  have heq : wordDoubleIter w 1 = w ++ wordInc (wordReflect w) := by
    rw [wordDoubleIter_succ, wordDoubleIter_zero, wordDouble_def]
  simp only [heq]

private lemma fin_val_add_one {m : ℕ} {a : Fin (m + 1)} (h : a < Fin.last m) :
    ((a + 1 : Fin (m + 1)) : ℕ) = (a : ℕ) + 1 := by
  have ha : (a : ℕ) < m := by rw [Fin.lt_def, Fin.val_last] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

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

/-! ### Left approximation, closure characterization, and right approximation -/

section ClosureAndApproximations

/-- Left approximation in `univoqueBaseSet m` for any periodic `alphaSeq m q` satisfying the
closure shift inequalities. -/
theorem exists_tendsto_within_univoqueBaseSet {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic (alphaSeq m q) p)
    (hsh : ∀ n : ℕ, 1 ≤ n →
      toLex (qReflect (alphaSeq m q)) < toLex (PiNat.shift^[n] (alphaSeq m q)) ∧
        toLex (PiNat.shift^[n] (alphaSeq m q)) ≤ toLex (alphaSeq m q)) :
    ∃ u : ℕ → ℝ, (∀ N : ℕ, u N ∈ univoqueBaseSet m ∧ u N < q) ∧
      Tendsto u atTop (𝓝 q) := by
  set a := alphaSeq m q
  have hsh0 : ∀ s : ℕ, toLex (qReflect a) < toLex (PiNat.shift^[s] a) := fun s ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact (hsh 1 le_rfl).1.trans_le (hsh 1 le_rfl).2
    · exact (hsh s hs).1
  let L : ℕ → ℕ := fun s ↦ firstDiff (qReflect a) (PiNat.shift^[s] a)
  have hL_spec : ∀ s : ℕ, (∀ i < L s, (a i).rev = a (i + s)) ∧ (a (L s)).rev < a (L s + s) := by
    intro s
    have hne : qReflect a ≠ PiNat.shift^[s] a := fun heq ↦ lt_irrefl _ (heq ▸ hsh0 s)
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := firstDiff_lt hne i hi
      simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1
    · refine lt_of_le_of_ne ?_ ?_
      · by_contra! hgt
        exact lt_asymm (hsh0 s) (toLex_lt_of_eq_lt (k := L s) (fun i hi ↦ by
          have h1 := firstDiff_lt hne i hi
          simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1.symm)
          (by simpa [qReflect_apply, PiNat.shift_iterate_apply] using hgt))
      · have h1 := firstDiff_spec hne
        simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1
  have hL_lt_p : ∀ s : ℕ, L s < p := fun s ↦ by
    by_contra! hge
    have heq : qReflect a = PiNat.shift^[s] a := by
      funext n
      rw [qReflect_apply, PiNat.shift_iterate_apply, ← periodic_mod hp hper n,
        ← periodic_mod hp hper (n + s), Nat.add_mod]
      have hmod_lt : n % p < p := Nat.mod_lt n hp
      have h1 := (hL_spec s).1 (n % p) (lt_of_lt_of_le hmod_lt hge)
      rw [← periodic_mod hp hper (n % p + s), Nat.add_mod, Nat.mod_mod] at h1
      exact h1
    exact lt_irrefl _ (heq ▸ hsh0 s)
  have hL_mod : ∀ s : ℕ, L s = L (s % p) := fun s ↦ by
    have hsh_mod : PiNat.shift^[s] a = PiNat.shift^[s % p] a := by
      funext i; rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply,
        ← periodic_mod hp hper (i + s), ← periodic_mod hp hper (i + s % p), Nat.add_mod,
        Nat.add_mod i (s % p), Nat.mod_mod]
    simp only [L, hsh_mod]
  obtain ⟨s0, hs0_mem, hs0_max⟩ :=
    Finset.exists_max_image (Finset.range p) L ⟨0, Finset.mem_range.mpr hp⟩
  have hs0_lt : s0 < p := Finset.mem_range.mp hs0_mem
  set Lstar := L s0
  have hL_le_star : ∀ s : ℕ, L s ≤ Lstar := fun s ↦ by
    rw [hL_mod s]
    exact hs0_max (s % p) (Finset.mem_range.mpr (Nat.mod_lt s hp))
  let w : ℕ → List (Fin (m + 1)) := fun N ↦
    List.ofFn fun i : Fin ((N + 1) * p + s0 + Lstar + 1) ↦ a i
  have hw_len : ∀ N : ℕ, (w N).length = (N + 1) * p + s0 + Lstar + 1 := fun N ↦ by simp [w]
  have hw_good : ∀ N : ℕ, GoodWord (w N) := fun N ↦ by
    have hwlen := hw_len N
    have hw_ne : w N ≠ [] := by
      intro h; rw [h, List.length_nil] at hwlen; omega
    have hw_last_eq : (w N).getLast hw_ne = a (s0 + Lstar) := by
      rw [List.getLast_eq_getElem]
      simp only [w, List.length_ofFn, List.getElem_ofFn]
      have hidx : (N + 1) * p + s0 + Lstar + 1 - 1 = (s0 + Lstar) + (N + 1) * p := by omega
      rw [hidx, ← periodic_mod hp hper ((s0 + Lstar) + (N + 1) * p),
        Nat.add_mul_mod_self_right, periodic_mod hp hper]
    have hw_last_pos : 0 < (w N).getLast hw_ne := by
      rw [hw_last_eq]
      have hlt := (hL_spec s0).2
      rw [Nat.add_comm Lstar s0] at hlt
      exact lt_of_le_of_lt (Fin.zero_le _) hlt
    have hlow : ∀ j : ℕ, j < (w N).length →
        List.Lex (· < ·) (wordReflect ((w N).take ((w N).length - j))) ((w N).drop j) := by
      intro j hj
      rw [hw_len] at hj
      set M := (w N).length - j
      have hM_eq : M = (N + 1) * p + s0 + Lstar + 1 - j := by
        dsimp only [M]; rw [hw_len]
      have hM_pos : 0 < M := by omega
      have hlen_eq : (wordReflect ((w N).take M)).length = ((w N).drop j).length := by
        rw [wordReflect_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      rcases le_or_gt p M with hpM | hpM
      · have hLj_lt : L j < M := lt_of_lt_of_le (hL_lt_p j) hpM
        refine list_lex_lt_of_eq_lt hlen_eq (k := L j)
          (by rw [wordReflect_length, List.length_take, Nat.min_eq_left (by omega)]; exact hLj_lt)
          (fun i hi ↦ ?_) ?_
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          simp only [w, List.getElem_ofFn]
          rw [Nat.add_comm j i]
          exact (hL_spec j).1 i hi
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          simp only [w, List.getElem_ofFn]
          rw [Nat.add_comm j (L j)]
          exact (hL_spec j).2
      · by_cases hLj_lt : L j < M
        · refine list_lex_lt_of_eq_lt hlen_eq (k := L j)
            (by rw [wordReflect_length, List.length_take, Nat.min_eq_left (by omega)]; exact hLj_lt)
            (fun i hi ↦ ?_) ?_
          · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
            simp only [w, List.getElem_ofFn]
            rw [Nat.add_comm j i]
            exact (hL_spec j).1 i hi
          · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
            simp only [w, List.getElem_ofFn]
            rw [Nat.add_comm j (L j)]
            exact (hL_spec j).2
        · exfalso
          have hM_le : M ≤ L j := Nat.not_lt.mp hLj_lt
          have hM_le_star : M ≤ Lstar := le_trans hM_le (hL_le_star j)
          have hLstar_p : Lstar < p := hL_lt_p s0
          have hNp : p ≤ (N + 1) * p := Nat.le_mul_of_pos_left p (by omega)
          have hj_eq : j = (N + 1) * p + s0 + Lstar + 1 - M := by omega
          have hshift_eq : ∀ i < M, (a i).rev = a (i + j) := fun i hi ↦
            (hL_spec j).1 i (lt_of_lt_of_le hi hM_le)
          have hshift_gt : toLex a < toLex (PiNat.shift^[Lstar + 1 - M] a) := by
            refine toLex_lt_of_eq_lt (k := M - 1) (fun i hi ↦ ?_) ?_
            · rw [PiNat.shift_iterate_apply]
              have h1 := hshift_eq i (by omega)
              have h2 := (hL_spec s0).1 (i + (Lstar + 1 - M)) (by omega)
              have hmod1 : a (i + j) = a (i + (Lstar + 1 - M) + s0) := by
                rw [← periodic_mod hp hper (i + j),
                  ← periodic_mod hp hper (i + (Lstar + 1 - M) + s0)]
                congr 1
                have hdiff : i + j = (i + (Lstar + 1 - M) + s0) + (N + 1) * p := by omega
                rw [hdiff, Nat.add_mul_mod_self_right]
              have h3 := h1.trans (hmod1.trans h2.symm)
              exact Fin.rev_inj.mp h3
            · rw [PiNat.shift_iterate_apply]
              have h1 : (a Lstar).rev < a (Lstar + s0) := (hL_spec s0).2
              have h2 := hshift_eq (M - 1) (by omega)
              have hmod2 : a ((M - 1) + j) = a (Lstar + s0) := by
                rw [← periodic_mod hp hper ((M - 1) + j), ← periodic_mod hp hper (Lstar + s0)]
                congr 1
                have hdiff : (M - 1) + j = (Lstar + s0) + (N + 1) * p := by omega
                rw [hdiff, Nat.add_mul_mod_self_right]
              rw [hmod2] at h2
              have h3 : (a Lstar).rev < (a (M - 1)).rev := by
                rw [← h2] at h1
                exact h1
              have h4 : a (M - 1) < a Lstar := Fin.rev_lt_rev.mp h3
              rwa [show M - 1 + (Lstar + 1 - M) = Lstar by omega]
          exact not_le_of_gt hshift_gt (shift_iterate_alphaSeq_le (Ioo_subset_Ioc_self hq) _)
    refine ⟨hw_ne, hw_last_pos, ?_, fun j hj0 hj1 ↦ ⟨hlow j hj1, ?_⟩⟩
    · have h0 := hlow 0 (by omega)
      simp only [Nat.sub_zero, List.take_length, List.drop_zero] at h0
      exact h0
    · intro hl
      obtain ⟨k, hk, heq, hlt⟩ := (list_lex_lt_iff_exists (by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)])).mp hl
      simp only [List.getElem_take, List.getElem_drop] at heq hlt
      simp only [w, List.getElem_ofFn] at heq hlt
      have hsh_gt : toLex a < toLex (PiNat.shift^[j] a) := by
        refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_
        · rw [PiNat.shift_iterate_apply, Nat.add_comm i j]
          exact heq i hi
        · rw [PiNat.shift_iterate_apply, Nat.add_comm k j]
          exact hlt
      exact not_le_of_gt hsh_gt (shift_iterate_alphaSeq_le (Ioo_subset_Ioc_self hq) j)
  let u : ℕ → ℝ := fun N ↦
    Classical.choose (exists_alphaSeq_eq_wordDoubleSeq (hw_good N)).exists
  have hu_spec : ∀ N : ℕ, u N ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ alphaSeq m (u N) = wordDoubleSeq (w N) :=
    fun N ↦ Classical.choose_spec (exists_alphaSeq_eq_wordDoubleSeq (hw_good N)).exists
  have hu_lt : ∀ N : ℕ, u N < q := fun N ↦ by
    have hwd_lt : toLex (wordDoubleSeq (w N)) < toLex a := by
      have hwlen := hw_len N
      have hw_ne : w N ≠ [] := (hw_good N).1
      have hL_end : L ((w N).length) < p := hL_lt_p ((w N).length)
      have hL_end' : L ((N + 1) * p + s0 + Lstar + 1) < p := hwlen ▸ hL_end
      have hL_end_lt : L ((w N).length) + 1 < (w N).length := by
        have : 1 * p ≤ (N + 1) * p := Nat.mul_le_mul_right p (by omega); omega
      refine toLex_lt_of_eq_lt (k := (w N).length + L ((w N).length)) (fun i hi ↦ ?_) ?_
      · rw [wordDoubleSeq_apply_of_lt_two_mul hw_ne (by omega)]
        rcases lt_or_ge i (w N).length with hil | hil
        · rw [List.getElem_append_left hil]
          simp only [w, List.getElem_ofFn]
        · set d := i - (w N).length
          have hd_lt : d < L ((w N).length) := by omega
          rw [List.getElem_append_right hil]
          rw [wordInc_getElem_of_lt (by rw [wordReflect_length]; omega),
            wordReflect_getElem]
          simp only [w, List.getElem_ofFn]
          have h1 := (hL_spec ((w N).length)).1 d hd_lt
          rw [Nat.add_comm d ((w N).length), show (w N).length + d = i by omega] at h1
          exact h1
      · set k := (w N).length + L ((w N).length)
        rw [wordDoubleSeq_apply_of_lt_two_mul hw_ne (by omega),
          List.getElem_append_right (by omega)]
        simp only [k, Nat.add_sub_cancel_left]
        rw [wordInc_getElem_of_lt (by rw [wordReflect_length]; exact hL_end_lt),
          wordReflect_getElem]
        simp only [w, List.getElem_ofFn]
        have h1 := (hL_spec ((w N).length)).2
        rw [Nat.add_comm (L ((w N).length)) ((w N).length)] at h1
        exact h1
    by_contra! hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hmon := alphaSeq_strictMonoOn (Ioo_subset_Ioc_self hq) (hu_spec N).1 hgt
      dsimp only at hmon
      rw [(hu_spec N).2] at hmon
      exact lt_asymm hwd_lt hmon
    · have haeq : alphaSeq m q = alphaSeq m (u N) := congrArg (alphaSeq m) heq
      rw [(hu_spec N).2] at haeq
      dsimp only [a] at hwd_lt
      rw [haeq] at hwd_lt
      exact lt_irrefl _ hwd_lt
  refine ⟨u, fun N ↦ ?_, ?_⟩
  · refine ⟨⟨(hu_spec N).1, ?_⟩, hu_lt N⟩
    have hws := wordDoubleSeq_mem_univoqueSeqSet (hw_good N) (hu_spec N).1 (hu_spec N).2
    rwa [mem_univoqueSeqSet_iff, ← (hu_spec N).2, qEval_alphaSeq (hu_spec N).1] at hws
  · rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra! hnot
    choose φ hφ_ge hφ_dist using fun n : ℕ ↦ hnot n
    let r : ℝ := max ((1 + q) / 2) (q - ε / 2)
    have hr_gt1 : 1 < r := lt_of_lt_of_le (by linarith [hq.1]) (le_max_left _ _)
    have hr_ltq : r < q := max_lt (by linarith [hq.1]) (by linarith)
    have hr_mem : r ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨hr_gt1, le_of_lt (lt_trans hr_ltq hq.2)⟩
    have hα_lt : toLex (alphaSeq m r) < toLex (alphaSeq m q) :=
      alphaSeq_strictMonoOn hr_mem (Ioo_subset_Ioc_self hq) hr_ltq
    have hα_ne : alphaSeq m r ≠ alphaSeq m q := fun heq ↦ lt_irrefl _ (heq ▸ hα_lt)
    let K := firstDiff (alphaSeq m r) (alphaSeq m q)
    let N := φ (K + 1)
    have hN_ge : K + 1 ≤ N := hφ_ge (K + 1)
    have hu_dist : ε ≤ dist (u N) q := hφ_dist (K + 1)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hu_lt N)), neg_sub] at hu_dist
    have hu_le_r : u N ≤ r := le_trans (by linarith) (le_max_right _ _)
    have hu_le_α : toLex (alphaSeq m (u N)) ≤ toLex (alphaSeq m r) := by
      rcases lt_or_eq_of_le hu_le_r with hlt_r | heq_r
      · exact (alphaSeq_strictMonoOn (hu_spec N).1 hr_mem hlt_r).le
      · rw [heq_r]
    have hK_lt_w : K < (w N).length := by
      rw [hw_len]
      have : K + 1 ≤ (N + 1) * p := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hp)
      omega
    have hagree : ∀ i ≤ K, alphaSeq m (u N) i = alphaSeq m q i := fun i hi ↦ by
      rw [(hu_spec N).2, wordDoubleSeq_apply_of_lt_len (hw_good N).1 (lt_of_le_of_lt hi hK_lt_w)]
      simp only [w, List.getElem_ofFn]
      rfl
    have hr_lt_u : toLex (alphaSeq m r) < toLex (alphaSeq m (u N)) := by
      refine toLex_lt_of_eq_lt (k := K) (fun i hi ↦ ?_) ?_
      · rw [hagree i hi.le]
        exact firstDiff_lt hα_ne i hi
      · rw [hagree K le_rfl]
        refine lt_of_le_of_ne ?_ (firstDiff_spec hα_ne)
        by_contra! hgt
        exact lt_asymm hα_lt (toLex_lt_of_eq_lt (k := K)
          (fun i hi ↦ (firstDiff_lt hα_ne i hi).symm) hgt)
    exact not_le_of_gt hr_lt_u hu_le_α

/-- Shift characterization of the closure `closure (univoqueBaseSet m)`:
`q ∈ closure 𝒰_m` iff `q ∈ (1, m + 1]` and `qReflect (α q) < σ^n (α q) ≤ α q` for all `n ≥ 1`. -/
theorem mem_closure_univoqueBaseSet_iff {m : ℕ} {q : ℝ} :
    q ∈ closure (univoqueBaseSet m) ↔
      q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ ∀ n : ℕ, 1 ≤ n →
        toLex (qReflect (alphaSeq m q)) < toLex (PiNat.shift^[n] (alphaSeq m q)) ∧
          toLex (PiNat.shift^[n] (alphaSeq m q)) ≤ toLex (alphaSeq m q) := by
  constructor
  · intro hq_cl
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have h0 : univoqueBaseSet 0 = ∅ := by
        ext x; simp [univoqueBaseSet_def]
      rw [h0, closure_empty] at hq_cl
      exact hq_cl
    · rw [mem_closure_iff_seq_limit] at hq_cl
      obtain ⟨u, hu_mem, hu_lim⟩ := hq_cl
      have hq_mem : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := by
        have hlo : komornikLoretiBase m ≤ q :=
          isClosed_Ici.closure_subset_iff.mpr (fun x hx ↦
            komornikLoretiBase_le_of_mem_univoqueBaseSet hm hx)
            (mem_closure_iff_seq_limit.mpr ⟨u, hu_mem, hu_lim⟩)
        have hhi : q ≤ (m : ℝ) + 1 :=
          isClosed_Iic.closure_subset_iff.mpr (fun x hx ↦ (mem_univoqueBaseSet_iff.mp hx).1.2)
            (mem_closure_iff_seq_limit.mpr ⟨u, hu_mem, hu_lim⟩)
        exact ⟨lt_of_lt_of_le (komornikLoretiBase_mem_Ioo hm).1 hlo, hhi⟩
      have hlast_pos : (0 : Fin (m + 1)) < Fin.last m := Fin.lt_def.mpr hm
      rcases eq_or_lt_of_le hq_mem.2 with rfl | hq_lt
      · refine ⟨hq_mem, fun n _ ↦ ⟨?_, shift_iterate_alphaSeq_le hq_mem n⟩⟩
        rw [alphaSeq_upper, qReflect_const_last]
        refine toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_
        rw [PiNat.shift_iterate_apply]
        exact hlast_pos
      · have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq_mem.1, hq_lt⟩
        have hnot_fin_beta : ∀ N1 : ℕ, (∀ k ≥ N1, q < u k) →
            ¬ IsInfiniteSeq (betaSeq m q) → False := by
          intro N1 hN1 hbeta_inf
          rw [not_isInfiniteSeq_iff_isFiniteSeq] at hbeta_inf
          obtain ⟨M0, hM0⟩ := hbeta_inf
          have hb_ne0 : ∃ i : ℕ, betaSeq m q i ≠ 0 := by
            by_contra! h0
            have hev := qEval_betaSeq hq_mem
            rw [funext h0, qEval_const_zero] at hev
            exact zero_ne_one hev
          let S := (Finset.range M0).filter fun i ↦ betaSeq m q i ≠ 0
          have hS_ne : S.Nonempty := by
            obtain ⟨i, hi⟩ := hb_ne0
            have hiM : i < M0 := by by_contra! hge; exact hi (hM0 i hge)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiM, hi⟩⟩
          let r := S.max' hS_ne
          have hr_zero : ∀ i, r < i → betaSeq m q i = 0 := fun i hri ↦ by
            rcases lt_or_ge i M0 with hiM | hiM
            · by_contra hne
              exact absurd (S.le_max' i (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hiM, hne⟩)) (not_le_of_gt hri)
            · exact hM0 i hiM
          obtain ⟨U, hU_open, hq_U, hU_sub⟩ :=
            mem_nhdsWithin.mp ((tendsto_betaSeq_within_Ioi hq_ioo)
              ((isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
                (s := Set.pi (↑(Finset.range (2 * r + 4))) fun i ↦ {betaSeq m q i})
                (fun i _ ↦ rfl)))
          obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
            (hu_lim.eventually (hU_open.mem_nhds hq_U))
          let k := max N0 N1
          have hku_gt : q < u k := hN1 k (le_max_right _ _)
          have hagree : ∀ i < 2 * r + 4, alphaSeq m (u k) i = betaSeq m q i := fun i hi ↦ by
            rw [alphaSeq_eq_betaSeq_of_mem_univoqueBaseSet (hu_mem k)]
            exact (hU_sub ⟨hN0 k (le_max_left _ _), hku_gt⟩) i
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
          have huk_lt : u k < (m : ℝ) + 1 := by
            by_contra! hge
            have huk_eq : u k = (m : ℝ) + 1 := le_antisymm (hu_mem k).1.2 hge
            have h2 := hagree (r + 1) (by omega)
            rw [huk_eq, alphaSeq_upper, hr_zero (r + 1) (by omega)] at h2
            exact hlast_pos.ne' h2
          have hsh_uk := ((mem_univoqueBaseSet_iff_lt.mp ⟨hu_mem k, huk_lt.ne⟩).2
            (r + 1) (by omega)).1
          have hlt_r1 : toLex (PiNat.shift^[r + 1] (alphaSeq m (u k))) <
              toLex (qReflect (alphaSeq m (u k))) := by
            by_cases hex_pos : ∃ i ≤ r, 0 < (betaSeq m q i).rev
            · let i0 := Nat.find hex_pos
              have hi0_spec := Nat.find_spec hex_pos
              refine toLex_lt_of_eq_lt (k := i0) (fun i hi ↦ ?_) ?_
              · have hi_rev0 : (betaSeq m q i).rev = 0 :=
                  le_antisymm (not_lt.mp fun hlt_i ↦
                    Nat.find_min hex_pos hi ⟨by omega, hlt_i⟩) (Fin.zero_le _)
                rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (i + (r + 1)) (by omega), hagree i (by omega),
                  hr_zero (i + (r + 1)) (by omega), hi_rev0]
              · rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (i0 + (r + 1)) (by omega), hagree i0 (by omega),
                  hr_zero (i0 + (r + 1)) (by omega)]
                exact hi0_spec.2
            · push Not at hex_pos
              refine toLex_lt_of_eq_lt (k := r + 1) (fun i hi ↦ ?_) ?_
              · have hi_rev0 : (betaSeq m q i).rev = 0 :=
                  le_antisymm (hex_pos i (by omega)) (Fin.zero_le _)
                rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (i + (r + 1)) (by omega), hagree i (by omega),
                  hr_zero (i + (r + 1)) (by omega), hi_rev0]
              · rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (r + 1 + (r + 1)) (by omega), hagree (r + 1) (by omega),
                  hr_zero (r + 1 + (r + 1)) (by omega), hr_zero (r + 1) (by omega), Fin.rev_zero]
                exact hlast_pos
          exact lt_asymm hsh_uk hlt_r1
        have hdv : q ∈ doublyUnivoqueBaseSet m := by
          rw [mem_doublyUnivoqueBaseSet_iff]
          refine ⟨hq_mem, fun n hn ↦ ⟨?_, shift_iterate_alphaSeq_le hq_mem n⟩⟩
          by_contra! hlt
          set a := alphaSeq m q
          have hne : PiNat.shift^[n] a ≠ qReflect a := hlt.ne
          let L := firstDiff (PiNat.shift^[n] a) (qReflect a)
          have hL_lt : a (L + n) < (a L).rev := by
            refine lt_of_le_of_ne ?_ ?_
            · by_contra! hgt
              exact lt_asymm hlt (toLex_lt_of_eq_lt (k := L) (fun i hi ↦ by
                have h1 := firstDiff_lt hne i hi
                simpa [PiNat.shift_iterate_apply, qReflect_apply] using h1.symm)
                (by simpa [PiNat.shift_iterate_apply, qReflect_apply] using hgt))
            · have h1 := firstDiff_spec hne
              simpa [PiNat.shift_iterate_apply, qReflect_apply] using h1
          have hL_eq : ∀ i < L, a (i + n) = (a i).rev := fun i hi ↦ by
            have h1 := firstDiff_lt hne i hi
            simpa [PiNat.shift_iterate_apply, qReflect_apply] using h1
          by_cases hinf_le : ∀ N : ℕ, ∃ k ≥ N, u k ≤ q
          · obtain ⟨U, hU_open, hq_U, hU_sub⟩ :=
              mem_nhdsWithin.mp ((tendsto_alphaSeq_within_Iio hm hq_mem)
                ((isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
                  (s := Set.pi (↑(Finset.range (L + n + 1))) fun i ↦ {a i})
                  (fun i _ ↦ rfl)))
            obtain ⟨N0, hN0⟩ :=
              Filter.eventually_atTop.mp (hu_lim.eventually (hU_open.mem_nhds hq_U))
            obtain ⟨k, hk_ge, hku_le⟩ := hinf_le N0
            have hagree : ∀ i < L + n + 1, alphaSeq m (u k) i = a i := by
              rcases lt_or_eq_of_le hku_le with hku_lt | rfl
              · exact fun i hi ↦ (hU_sub ⟨hN0 k hk_ge, hku_lt⟩) i
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
              · exact fun _ _ ↦ rfl
            have hlt_uk : toLex (PiNat.shift^[n] (alphaSeq m (u k))) <
                toLex (qReflect (alphaSeq m (u k))) := by
              refine toLex_lt_of_eq_lt (k := L) (fun i hi ↦ ?_) ?_
              · rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (i + n) (by omega), hagree i (by omega)]
                exact hL_eq i hi
              · rw [PiNat.shift_iterate_apply, qReflect_apply,
                  hagree (L + n) (by omega), hagree L (by omega)]
                exact hL_lt
            have h_uk_lt_m1 : u k < (m : ℝ) + 1 := lt_of_le_of_lt hku_le hq_lt
            exact not_le_of_gt hlt_uk
              ((mem_univoqueBaseSet_iff_lt.mp ⟨hu_mem k, h_uk_lt_m1.ne⟩).2 n hn).1.le
          · push Not at hinf_le
            obtain ⟨N1, hN1⟩ := hinf_le
            by_cases hbeta_inf : IsInfiniteSeq (betaSeq m q)
            · have hba := alphaSeq_eq_betaSeq_of_isInfiniteSeq hq_mem hbeta_inf
              obtain ⟨U, hU_open, hq_U, hU_sub⟩ :=
                mem_nhdsWithin.mp ((tendsto_betaSeq_within_Ioi hq_ioo)
                  ((isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
                    (s := Set.pi (↑(Finset.range (L + n + 1))) fun i ↦ {betaSeq m q i})
                    (fun i _ ↦ rfl)))
              obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
                (hu_lim.eventually (hU_open.mem_nhds hq_U))
              let k := max N0 N1
              have hku_gt : q < u k := hN1 k (le_max_right _ _)
              have hagree : ∀ i < L + n + 1, alphaSeq m (u k) i = a i := fun i hi ↦ by
                dsimp only [a]
                rw [alphaSeq_eq_betaSeq_of_mem_univoqueBaseSet (hu_mem k), hba]
                exact (hU_sub ⟨hN0 k (le_max_left _ _), hku_gt⟩) i
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
              have hlt_uk : toLex (PiNat.shift^[n] (alphaSeq m (u k))) <
                  toLex (qReflect (alphaSeq m (u k))) := by
                refine toLex_lt_of_eq_lt (k := L) (fun i hi ↦ ?_) ?_
                · rw [PiNat.shift_iterate_apply, qReflect_apply,
                    hagree (i + n) (by omega), hagree i (by omega)]
                  exact hL_eq i hi
                · rw [PiNat.shift_iterate_apply, qReflect_apply,
                    hagree (L + n) (by omega), hagree L (by omega)]
                  exact hL_lt
              rcases eq_or_lt_of_le (hu_mem k).1.2 with huk_m1 | huk_lt
              · rw [huk_m1, alphaSeq_upper, qReflect_const_last] at hlt_uk
                obtain ⟨i, _, hi⟩ := lex_lt_elim hlt_uk
                exact absurd hi (Fin.not_lt_zero _)
              · exact lt_asymm hlt_uk
                  ((mem_univoqueBaseSet_iff_lt.mp ⟨hu_mem k, huk_lt.ne⟩).2 n hn).1
            · exact hnot_fin_beta N1 hN1 hbeta_inf
        obtain ⟨_, hdv_sh⟩ := mem_doublyUnivoqueBaseSet_iff.mp hdv
        refine ⟨hq_mem, fun n hn ↦ ⟨?_, (hdv_sh n hn).2⟩⟩
        refine lt_of_le_of_ne (hdv_sh n hn).1 fun heq ↦ ?_
        set a := alphaSeq m q
        have heq_fn : PiNat.shift^[n] a = qReflect a := heq.symm
        have hper2n : Function.Periodic a (2 * n) := fun i ↦ by
          have h1 : a (i + 2 * n) = (PiNat.shift^[n] a) (i + n) := by
            rw [PiNat.shift_iterate_apply]; congr 1; omega
          have h2 : (PiNat.shift^[n] a) (i + n) = (qReflect a) (i + n) := congrFun heq_fn (i + n)
          have h3 : (qReflect a) (i + n) = ((PiNat.shift^[n] a) i).rev := by
            rw [qReflect_apply, PiNat.shift_iterate_apply]
          have h4 : (PiNat.shift^[n] a) i = (qReflect a) i := congrFun heq_fn i
          rw [h1, h2, h3, h4, qReflect_apply, Fin.rev_rev]
        by_cases hinf_le : ∀ N : ℕ, ∃ k ≥ N, u k ≤ q
        · obtain ⟨U, hU_open, hq_U, hU_sub⟩ :=
            mem_nhdsWithin.mp ((tendsto_alphaSeq_within_Iio hm hq_mem)
              ((isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
                (s := Set.pi (↑(Finset.range (2 * n + 1))) fun i ↦ {a i})
                (fun i _ ↦ rfl)))
          obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hu_lim.eventually (hU_open.mem_nhds hq_U))
          obtain ⟨k, hk_ge, hku_le⟩ := hinf_le N0
          have hku_lt : u k < q := lt_of_le_of_ne hku_le fun huk_eq ↦ by
            have hu_mem_k := hu_mem k
            rw [huk_eq] at hu_mem_k
            have hsh_k := (mem_univoqueBaseSet_iff_lt.mp ⟨hu_mem_k, hq_lt.ne⟩).2 n hn
            exact hsh_k.1.ne heq
          have hα_lt : toLex (alphaSeq m (u k)) < toLex a :=
            alphaSeq_strictMonoOn (hu_mem k).1 hq_mem hku_lt
          have hα_ne : alphaSeq m (u k) ≠ a := hα_lt.ne
          let L := firstDiff (alphaSeq m (u k)) a
          have hL_ge : 2 * n + 1 ≤ L := by
            by_contra! hL_lt
            have h1 := firstDiff_spec hα_ne
            have h2 := (hU_sub ⟨hN0 k hk_ge, hku_lt⟩) L
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hL_lt))
            exact h1 h2
          have hL_lt_a : alphaSeq m (u k) L < a L := by
            refine lt_of_le_of_ne ?_ (firstDiff_spec hα_ne)
            by_contra! hgt
            exact lt_asymm hα_lt (toLex_lt_of_eq_lt (k := L)
              (fun i hi ↦ (firstDiff_lt hα_ne i hi).symm) hgt)
          have hsh_uk_lt : toLex (PiNat.shift^[n] (alphaSeq m (u k))) <
              toLex (qReflect (alphaSeq m (u k))) := by
            refine toLex_lt_of_eq_lt (k := L - n) (fun i hi ↦ ?_) ?_
            · rw [PiNat.shift_iterate_apply, qReflect_apply,
                firstDiff_lt hα_ne (i + n) (by omega),
                firstDiff_lt hα_ne i (by omega)]
              have h1 : (qReflect a) i = (PiNat.shift^[n] a) i := congrFun heq i
              simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1.symm
            · rw [PiNat.shift_iterate_apply, qReflect_apply,
                show L - n + n = L by omega, firstDiff_lt hα_ne (L - n) (by omega)]
              have h1 : (qReflect a) (L - n) = (PiNat.shift^[n] a) (L - n) :=
                congrFun heq (L - n)
              simp only [qReflect_apply, PiNat.shift_iterate_apply,
                show L - n + n = L by omega] at h1
              rw [h1]
              exact hL_lt_a
          have huk_lt_m1 : u k < (m : ℝ) + 1 := lt_trans hku_lt hq_lt
          exact lt_asymm hsh_uk_lt
            ((mem_univoqueBaseSet_iff_lt.mp ⟨hu_mem k, huk_lt_m1.ne⟩).2 n hn).1
        · push Not at hinf_le
          obtain ⟨N1, hN1⟩ := hinf_le
          refine hnot_fin_beta N1 hN1 fun hbeta_inf ↦ ?_
          have hba := alphaSeq_eq_betaSeq_of_isInfiniteSeq hq_mem hbeta_inf
          have hsh_b := shift_iterate_betaSeq_lt hq_ioo (by omega : 1 ≤ 2 * n)
          rw [← hba] at hsh_b
          exact hsh_b.ne (congrArg toLex (funext fun i ↦ by
            rw [PiNat.shift_iterate_apply]; exact hper2n i))
  · rintro ⟨hq_mem, hsh⟩
    have hm : 0 < m := by
      by_contra! hm0; obtain rfl : m = 0 := by omega
      have hm0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      linarith [hq_mem.1, hq_mem.2]
    have hlast_pos : (0 : Fin (m + 1)) < Fin.last m := Fin.lt_def.mpr hm
    rcases eq_or_lt_of_le hq_mem.2 with rfl | hq_lt
    · refine subset_closure ⟨hq_mem, ?_⟩
      have h_mem : qEval m ((m : ℝ) + 1) (alphaSeq m ((m : ℝ) + 1)) ∈
          univoqueSet m ((m : ℝ) + 1) := by
        rw [← mem_univoqueSeqSet_iff, alphaSeq_upper, mem_univoqueSeqSet_iff_prefix_ne hq_mem]
        refine ⟨fun k ⟨i, _, hi⟩ ↦ (hi rfl).elim, fun k _ ↦ ?_⟩
        refine toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_
        rw [qReflect_apply, PiNat.shift_iterate_apply, Fin.rev_last, alphaSeq_upper]
        exact hlast_pos
      rwa [qEval_alphaSeq hq_mem] at h_mem
    · have hq_ioo : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨hq_mem.1, hq_lt⟩
      by_cases hall : ∀ n : ℕ, 1 ≤ n →
          toLex (PiNat.shift^[n] (alphaSeq m q)) < toLex (alphaSeq m q)
      · exact subset_closure (mem_univoqueBaseSet_iff_lt.mpr
          ⟨hq_ioo, fun n hn ↦ ⟨(hsh n hn).1, hall n hn⟩⟩).1
      · push Not at hall
        obtain ⟨p, hp, hp_not⟩ := hall
        have hper : Function.Periodic (alphaSeq m q) p := by
          have heq : toLex (PiNat.shift^[p] (alphaSeq m q)) = toLex (alphaSeq m q) :=
            le_antisymm (hsh p hp).2 (not_lt.mp hp_not)
          intro i
          have h1 : (PiNat.shift^[p] (alphaSeq m q)) i = alphaSeq m q i :=
            congrFun (show PiNat.shift^[p] (alphaSeq m q) = alphaSeq m q from heq) i
          rwa [PiNat.shift_iterate_apply] at h1
        obtain ⟨u, hu_mem, hu_lim⟩ :=
          exists_tendsto_within_univoqueBaseSet hq_ioo hp hper hsh
        exact mem_closure_iff_seq_limit.mpr ⟨u, fun N ↦ (hu_mem N).1, hu_lim⟩

/-- Every `q ∈ closure (univoqueBaseSet m) \ univoqueBaseSet m` has periodic `alphaSeq m q`. -/
theorem periodic_alphaSeq_of_mem_closure_diff {m : ℕ} {q : ℝ}
    (hq : q ∈ closure (univoqueBaseSet m) \ univoqueBaseSet m) :
    ∃ p ≥ 1, Function.Periodic (alphaSeq m q) p := by
  obtain ⟨hq_mem, hsh⟩ := mem_closure_univoqueBaseSet_iff.mp hq.1
  have hm : 0 < m := by
    by_contra! hm0; obtain rfl : m = 0 := by omega
    have hm0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    linarith [hq_mem.1, hq_mem.2]
  have hlast_pos : (0 : Fin (m + 1)) < Fin.last m := Fin.lt_def.mpr hm
  have hne : q ≠ (m : ℝ) + 1 := by
    rintro rfl
    apply hq.2
    refine ⟨hq_mem, ?_⟩
    have h_mem : qEval m ((m : ℝ) + 1) (alphaSeq m ((m : ℝ) + 1)) ∈
        univoqueSet m ((m : ℝ) + 1) := by
      rw [← mem_univoqueSeqSet_iff, alphaSeq_upper, mem_univoqueSeqSet_iff_prefix_ne hq_mem]
      refine ⟨fun k ⟨i, _, hi⟩ ↦ (hi rfl).elim, fun k _ ↦ ?_⟩
      refine toLex_lt_of_eq_lt (k := 0) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) ?_
      rw [qReflect_apply, PiNat.shift_iterate_apply, Fin.rev_last, alphaSeq_upper]
      exact hlast_pos
    rwa [qEval_alphaSeq hq_mem] at h_mem
  have hnot_u : ¬ (q ∈ univoqueBaseSet m \ {(m : ℝ) + 1}) := fun h ↦ hq.2 h.1
  rw [mem_univoqueBaseSet_iff_lt] at hnot_u
  push Not at hnot_u
  obtain ⟨p, hp, hp_not⟩ := hnot_u ⟨hq_mem.1, lt_of_le_of_ne hq_mem.2 hne⟩
  refine ⟨p, hp, fun i ↦ ?_⟩
  have heq : toLex (PiNat.shift^[p] (alphaSeq m q)) = toLex (alphaSeq m q) :=
    le_antisymm (hsh p hp).2 (not_lt.mp (hp_not (hsh p hp).1))
  have h1 : (PiNat.shift^[p] (alphaSeq m q)) i = alphaSeq m q i :=
    congrFun (show PiNat.shift^[p] (alphaSeq m q) = alphaSeq m q from heq) i
  rwa [PiNat.shift_iterate_apply] at h1

/-- Right approximation in `univoqueBaseSet m` for every `q ∈ univoqueBaseSet m \ {m + 1}`. -/
theorem exists_tendsto_Ioi_univoqueBaseSet {m : ℕ} {q : ℝ}
    (hq : q ∈ univoqueBaseSet m \ {(m : ℝ) + 1}) :
    ∃ u : ℕ → ℝ, (∀ N : ℕ, u N ∈ univoqueBaseSet m ∧ q < u N) ∧
      Tendsto u atTop (𝓝 q) := by
  obtain ⟨hq_ioo, hsh⟩ := mem_univoqueBaseSet_iff_lt.mp hq
  set a := alphaSeq m q
  have hL_spec : ∀ s : ℕ, 1 ≤ s →
      (∀ i < firstDiff (qReflect a) (PiNat.shift^[s] a), (a i).rev = a (i + s)) ∧
        (a (firstDiff (qReflect a) (PiNat.shift^[s] a))).rev <
          a (firstDiff (qReflect a) (PiNat.shift^[s] a) + s) := by
    intro s hs
    have hne : qReflect a ≠ PiNat.shift^[s] a := (hsh s hs).1.ne
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := firstDiff_lt hne i hi
      simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1
    · refine lt_of_le_of_ne ?_ ?_
      · by_contra! hgt
        exact lt_asymm (hsh s hs).1 (toLex_lt_of_eq_lt
          (k := firstDiff (qReflect a) (PiNat.shift^[s] a)) (fun i hi ↦ by
            have h1 := firstDiff_lt hne i hi
            simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1.symm)
          (by simpa [qReflect_apply, PiNat.shift_iterate_apply] using hgt))
      · have h1 := firstDiff_spec hne
        simpa [qReflect_apply, PiNat.shift_iterate_apply] using h1
  let U : ℕ → ℕ := fun s ↦ firstDiff (PiNat.shift^[s] a) a
  have hU_spec : ∀ s : ℕ, 1 ≤ s →
      (∀ i < U s, a (i + s) = a i) ∧ a (U s + s) < a (U s) := by
    intro s hs
    have hne : PiNat.shift^[s] a ≠ a := (hsh s hs).2.ne
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := firstDiff_lt hne i hi
      simpa [PiNat.shift_iterate_apply] using h1
    · refine lt_of_le_of_ne ?_ ?_
      · by_contra! hgt
        exact lt_asymm (hsh s hs).2 (toLex_lt_of_eq_lt (k := U s) (fun i hi ↦ by
          have h1 := firstDiff_lt hne i hi
          simpa [PiNat.shift_iterate_apply] using h1.symm)
          (by simpa [PiNat.shift_iterate_apply] using hgt))
      · have h1 := firstDiff_spec hne
        simpa [PiNat.shift_iterate_apply] using h1
  have hex_r : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ a r < Fin.last m ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
        (∃ i < r - j, a (j + i) ≠ a i) ∨
          ((∀ i < r - j, a (j + i) = a i) ∧ (a r : ℕ) + 1 ≤ (a (r - j) : ℕ)) := by
    intro N
    by_cases hbdd : BddAbove (U '' Set.Ici 1)
    · obtain ⟨M, hM⟩ := hbdd
      let step := M + 1
      let K : ℕ → ℕ := fun i ↦ N + 1 + i * step
      let f : ℕ → ℕ := fun i ↦ sSup (U '' Set.Ici (K i))
      have hne_K : ∀ i : ℕ, (U '' Set.Ici (K i)).Nonempty := fun i ↦
        ⟨U (K i), ⟨K i, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
      have hbdd_K : ∀ i : ℕ, BddAbove (U '' Set.Ici (K i)) := fun i ↦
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
          intro i
          induction i with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 : f (n + 1) + 1 ≤ f n :=
              Nat.succ_le_of_lt (lt_of_le_of_ne (hf_anti n) (hstrict n (by omega)))
            omega
        have := hdrop (M + 1) le_rfl
        omega
      let i0 := hex_eq.choose
      have hi0_eq : f (i0 + 1) = f i0 := hex_eq.choose_spec.2
      obtain ⟨s2, hs2_ge, hs2_eq⟩ := Nat.sSup_mem (hne_K (i0 + 1)) (hbdd_K (i0 + 1))
      have h_s2_ge : K (i0 + 1) ≤ s2 := hs2_ge
      have h_K_step : K (i0 + 1) = K i0 + M + 1 := by
        dsimp only [K, step]; ring
      have hs2_max : ∀ s ≥ K i0, U s ≤ U s2 := fun s hs ↦ by
        rw [hs2_eq]
        change U s ≤ f (i0 + 1)
        rw [hi0_eq]
        exact le_csSup (hbdd_K i0) ⟨s, hs, rfl⟩
      have hs2_pos : 1 ≤ s2 := by dsimp only [K] at h_s2_ge; omega
      refine ⟨s2 + U s2, by dsimp only [K] at h_s2_ge; omega, ?_, fun j hj1 hjr ↦ ?_⟩
      · rw [Nat.add_comm s2 (U s2)]
        exact lt_of_lt_of_le (hU_spec s2 hs2_pos).2 (Fin.le_last _)
      · rcases lt_trichotomy j s2 with hjs | heq | hjs
        · left
          have hUj_lt : U j < s2 + U s2 - j := by
            rcases lt_or_ge j (K i0) with hjK | hjK
            · have hUj_le : U j ≤ M := hM ⟨j, hj1, rfl⟩
              omega
            · have hUj_le : U j ≤ U s2 := hs2_max j hjK
              omega
          refine ⟨U j, hUj_lt, ?_⟩
          rw [Nat.add_comm j (U j)]
          exact ((hU_spec j hj1).2).ne
        · subst j
          right
          simp only [Nat.add_sub_cancel_left]
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · rw [Nat.add_comm s2 i]
            exact (hU_spec s2 hs2_pos).1 i hi
          · rw [Nat.add_comm s2 (U s2)]
            exact Nat.succ_le_of_lt ((hU_spec s2 hs2_pos).2)
        · set t := j - s2
          have ht_pos : 1 ≤ t := by omega
          have hsub_le : s2 + U s2 - j ≤ U s2 := by omega
          rcases lt_or_ge (U t) (s2 + U s2 - j) with hUt | hUt
          · left
            refine ⟨U t, hUt, ?_⟩
            have h1 : a (j + U t) = a (t + U t) := by
              have h2 := (hU_spec s2 hs2_pos).1 (t + U t) (by omega)
              rwa [show t + U t + s2 = j + U t by omega] at h2
            rw [h1, Nat.add_comm t (U t)]
            exact ((hU_spec t ht_pos).2).ne
          · right
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · have h1 : a (j + i) = a (t + i) := by
                have h2 := (hU_spec s2 hs2_pos).1 (t + i) (by omega)
                rwa [show t + i + s2 = j + i by omega] at h2
              rw [h1, Nat.add_comm t i]
              exact (hU_spec t ht_pos).1 i (lt_of_lt_of_le hi hUt)
            · set d := s2 + U s2 - j
              have h1 : a (s2 + U s2) < a (U s2) := by
                rw [Nat.add_comm s2 (U s2)]; exact (hU_spec s2 hs2_pos).2
              have h2 : a (U s2) = a (t + d) := by congr 1; omega
              have h3 : a (t + d) ≤ a d := by
                rcases lt_or_eq_of_le hUt with hlt_d | heq_d
                · rw [Nat.add_comm t d]; exact ((hU_spec t ht_pos).1 d hlt_d).le
                · rw [show d = U t from heq_d, Nat.add_comm t (U t)]
                  exact ((hU_spec t ht_pos).2).le
              have h4 : (a (s2 + U s2) : ℕ) < (a d : ℕ) := lt_of_lt_of_le (h2 ▸ h1) h3
              omega
    · let B := Finset.sup (Finset.Icc 1 N) U
      have hex_gt : ∃ s : ℕ, 1 ≤ s ∧ B < U s := by
        by_contra! hall
        exact hbdd ⟨B, fun y ⟨s, hs, hsy⟩ ↦ hsy ▸ hall s hs⟩
      let s1 := Nat.find hex_gt
      have hs1_spec := Nat.find_spec hex_gt
      have hs1_gt_N : N < s1 := by
        by_contra! hle
        have hmem : s1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hs1_spec.1, hle⟩
        exact not_lt_of_ge (Finset.le_sup hmem) hs1_spec.2
      refine ⟨s1 + U s1, by omega, ?_, fun j hj1 hjr ↦ ?_⟩
      · rw [Nat.add_comm s1 (U s1)]
        exact lt_of_lt_of_le (hU_spec s1 hs1_spec.1).2 (Fin.le_last _)
      · rcases lt_trichotomy j s1 with hjs | rfl | hjs
        · left
          have hUj_lt : U j < U s1 := by
            by_contra! hge
            exact Nat.find_min hex_gt hjs ⟨hj1, lt_of_lt_of_le hs1_spec.2 hge⟩
          refine ⟨U j, by omega, ?_⟩
          rw [Nat.add_comm j (U j)]
          exact ((hU_spec j hj1).2).ne
        · right
          simp only [Nat.add_sub_cancel_left]
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · rw [Nat.add_comm s1 i]
            exact (hU_spec s1 hs1_spec.1).1 i hi
          · rw [Nat.add_comm s1 (U s1)]
            exact Nat.succ_le_of_lt ((hU_spec s1 hs1_spec.1).2)
        · set t := j - s1
          have ht_pos : 1 ≤ t := by omega
          rcases lt_or_ge (U t) (s1 + U s1 - j) with hUt | hUt
          · left
            refine ⟨U t, hUt, ?_⟩
            have h1 : a (j + U t) = a (t + U t) := by
              have h2 := (hU_spec s1 hs1_spec.1).1 (t + U t) (by omega)
              rwa [show t + U t + s1 = j + U t by omega] at h2
            rw [h1, Nat.add_comm t (U t)]
            exact ((hU_spec t ht_pos).2).ne
          · right
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · have h1 : a (j + i) = a (t + i) := by
                have h2 := (hU_spec s1 hs1_spec.1).1 (t + i) (by omega)
                rwa [show t + i + s1 = j + i by omega] at h2
              rw [h1, Nat.add_comm t i]
              exact (hU_spec t ht_pos).1 i (lt_of_lt_of_le hi hUt)
            · set d := s1 + U s1 - j
              have h1 : a (s1 + U s1) < a (U s1) := by
                rw [Nat.add_comm s1 (U s1)]; exact (hU_spec s1 hs1_spec.1).2
              have h2 : a (U s1) = a (t + d) := by congr 1; omega
              have h3 : a (t + d) ≤ a d := by
                rcases lt_or_eq_of_le hUt with hlt_d | heq_d
                · rw [Nat.add_comm t d]; exact ((hU_spec t ht_pos).1 d hlt_d).le
                · rw [heq_d, Nat.add_comm t (U t)]; exact ((hU_spec t ht_pos).2).le
              have h4 : (a (s1 + U s1) : ℕ) < (a d : ℕ) := lt_of_lt_of_le (h2 ▸ h1) h3
              omega
  choose r hr_ge hr_lt hr_prop using hex_r
  let w : ℕ → List (Fin (m + 1)) := fun N ↦ wordInc (List.ofFn fun i : Fin (r N + 1) ↦ a i)
  have hw_len : ∀ N : ℕ, (w N).length = r N + 1 := fun N ↦ by simp [w, wordInc_length]
  have hw_get : ∀ N i (hi : i < r N + 1),
      (w N)[i]'(by rw [hw_len]; exact hi) =
        if i < r N then a i else a (r N) + 1 := fun N i hi ↦ by
    dsimp only [w]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hir | rfl
    · rw [wordInc_getElem_of_lt (by simp; omega)]
      simp only [List.getElem_ofFn, hir, ↓reduceIte]
    · have hne : (List.ofFn fun j : Fin (r N + 1) ↦ a j) ≠ [] := by simp
      have hlast : (List.ofFn fun j : Fin (r N + 1) ↦ a j).getLast hne < Fin.last m := by
        rw [List.getLast_eq_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn]
        exact hr_lt N
      have hgl := wordInc_getLast hne hlast
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem] at hgl
      simp only [wordInc_length, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel] at hgl
      simpa only [lt_irrefl, ↓reduceIte] using hgl
  have hw_good : ∀ N : ℕ, GoodWord (w N) := fun N ↦ by
    have hwlen := hw_len N
    have hw_ne : w N ≠ [] := by
      intro h; rw [h, List.length_nil] at hwlen; omega
    have hw_last_pos : 0 < (w N).getLast hw_ne := by
      rw [List.getLast_eq_getElem]
      have hidx : (w N).length - 1 = r N := by omega
      simp only [hidx]
      rw [hw_get N (r N) (by omega)]
      simp only [lt_irrefl, ↓reduceIte]
      rw [Fin.lt_def, Fin.val_zero, fin_val_add_one (hr_lt N)]
      omega
    have hlow : ∀ j : ℕ, j < (w N).length →
        List.Lex (· < ·) (wordReflect ((w N).take ((w N).length - j))) ((w N).drop j) := by
      intro j hj
      rw [hw_len] at hj
      set M := (w N).length - j
      have hM_eq : M = r N + 1 - j := by dsimp only [M]; rw [hw_len]
      have hlen_eq : (wordReflect ((w N).take M)).length = ((w N).drop j).length := by
        rw [wordReflect_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · set L0 := firstDiff (qReflect a) a
        have hne0 : qReflect a ≠ a := ((hsh 1 le_rfl).1.trans (hsh 1 le_rfl).2).ne
        have hL0_lt : (a L0).rev < a L0 := by
          refine lt_of_le_of_ne ?_ ?_
          · by_contra! hgt
            exact lt_asymm ((hsh 1 le_rfl).1.trans (hsh 1 le_rfl).2) (toLex_lt_of_eq_lt (k := L0)
              (fun i hi ↦ by
                have h1 := firstDiff_lt hne0 i hi; simpa [qReflect_apply] using h1.symm)
              (by simpa [qReflect_apply] using hgt))
          · have h1 := firstDiff_spec hne0; simpa [qReflect_apply] using h1
        let k := min L0 (r N)
        refine list_lex_lt_of_eq_lt hlen_eq (k := k)
          (by rw [wordReflect_length, List.length_take, Nat.min_eq_left (by omega), hM_eq]; omega)
          (fun i hi ↦ ?_) ?_
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          simp only [Nat.zero_add]
          rw [hw_get N i (by omega)]
          simp only [show i < r N by omega, ↓reduceIte]
          have h1 := firstDiff_lt hne0 i (lt_of_lt_of_le hi (min_le_left _ _))
          simpa [qReflect_apply] using h1
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          simp only [Nat.zero_add]
          rcases le_or_gt (r N) L0 with hrL | hLr
          · have hk_eq : k = r N := min_eq_right hrL
            simp only [hk_eq]
            rw [hw_get N (r N) (by omega)]
            simp only [lt_irrefl, ↓reduceIte]
            have hle : (a (r N)).rev ≤ a (r N) := by
              rcases lt_or_eq_of_le hrL with hlt_L | heq_L
              · have h1 := firstDiff_lt hne0 (r N) hlt_L
                simpa [qReflect_apply] using h1.le
              · rw [heq_L]
                exact hL0_lt.le
            have hrev_lt : (a (r N) + 1).rev < (a (r N)).rev :=
              Fin.rev_lt_rev.mpr (by rw [Fin.lt_def, fin_val_add_one (hr_lt N)]; omega)
            rw [Fin.lt_def, fin_val_add_one (hr_lt N)]
            have h1 := Fin.lt_def.mp hrev_lt
            have h2 := Fin.le_def.mp hle
            omega
          · have hk_eq : k = L0 := min_eq_left hLr.le
            simp only [hk_eq]
            rw [hw_get N L0 (by omega)]
            simp only [hLr, ↓reduceIte]
            exact hL0_lt
      · set Lj := firstDiff (qReflect a) (PiNat.shift^[j] a)
        let k := min Lj (r N - j)
        refine list_lex_lt_of_eq_lt hlen_eq (k := k)
          (by rw [wordReflect_length, List.length_take, Nat.min_eq_left (by omega), hM_eq]; omega)
          (fun i hi ↦ ?_) ?_
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          rw [hw_get N i (by omega), hw_get N (j + i) (by omega)]
          simp only [show i < r N by omega, show j + i < r N by omega, ↓reduceIte]
          rw [Nat.add_comm j i]
          exact (hL_spec j hj_pos).1 i (lt_of_lt_of_le hi (min_le_left _ _))
        · rw [wordReflect_getElem, List.getElem_take, List.getElem_drop]
          rcases le_or_gt (r N - j) Lj with hrL | hLr
          · have hk_eq : k = r N - j := min_eq_right hrL
            simp only [hk_eq]
            rw [hw_get N (r N - j) (by omega), hw_get N (j + (r N - j)) (by omega)]
            simp only [show r N - j < r N by omega, show j + (r N - j) = r N by omega,
              lt_irrefl, ↓reduceIte]
            have hle : (a (r N - j)).rev ≤ a (r N) := by
              rcases lt_or_eq_of_le hrL with hlt_L | heq_L
              · have h1 := (hL_spec j hj_pos).1 (r N - j) hlt_L
                rw [show r N - j + j = r N by omega] at h1
                exact h1.le
              · have h1 : (a Lj).rev ≤ a (Lj + j) := (hL_spec j hj_pos).2.le
                rw [← heq_L, show r N - j + j = r N by omega] at h1
                exact h1
            rw [Fin.lt_def, fin_val_add_one (hr_lt N)]
            exact Nat.lt_succ_of_le (Fin.le_def.mp hle)
          · have hk_eq : k = Lj := min_eq_left hLr.le
            simp only [hk_eq]
            rw [hw_get N Lj (by omega), hw_get N (j + Lj) (by omega)]
            simp only [show Lj < r N by omega, show j + Lj < r N by omega, ↓reduceIte]
            have h1 := (hL_spec j hj_pos).2
            rwa [Nat.add_comm Lj j] at h1
    refine ⟨hw_ne, hw_last_pos, ?_, fun j hj0 hj1 ↦ ⟨hlow j hj1, ?_⟩⟩
    · have h0 := hlow 0 (by omega)
      simp only [Nat.sub_zero, List.take_length, List.drop_zero] at h0
      exact h0
    · rw [hw_len] at hj1
      have hlen_eq : ((w N).take ((w N).length - j)).length = ((w N).drop j).length := by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      rcases hr_prop N j hj0 (by omega) with ⟨i0, hi0_lt, hi0_ne⟩ | ⟨hall_eq, hlast_le⟩
      · have hex_diff : ∃ i < r N - j, a (j + i) ≠ a i := ⟨i0, hi0_lt, hi0_ne⟩
        let d := Nat.find hex_diff
        have hd_spec := Nat.find_spec hex_diff
        intro hl
        obtain ⟨k, hk, heq, hlt⟩ := (list_lex_lt_iff_exists hlen_eq).mp hl
        simp only [List.getElem_take, List.getElem_drop] at heq hlt
        rw [List.length_take, Nat.min_eq_left (by omega), hw_len] at hk
        have hlt_a : toLex a < toLex (PiNat.shift^[j] a) := by
          rcases lt_trichotomy k d with hkd | rfl | hdk
          · exfalso
            have hk_lt : k < r N - j := by omega
            have h1 : a (j + k) = a k := by
              by_contra hne_k
              exact Nat.find_min hex_diff hkd ⟨hk_lt, hne_k⟩
            have h2 := hlt
            rw [hw_get N k (by omega), hw_get N (j + k) (by omega)] at h2
            simp only [show k < r N by omega, show j + k < r N by omega, ↓reduceIte] at h2
            exact h2.ne h1.symm
          · refine toLex_lt_of_eq_lt (k := d) (fun i hi ↦ ?_) ?_
            · have hi_lt : i < r N - j := by omega
              rw [PiNat.shift_iterate_apply, Nat.add_comm i j]
              by_contra hne_i
              exact Nat.find_min hex_diff hi ⟨hi_lt, Ne.symm hne_i⟩
            · rw [PiNat.shift_iterate_apply, Nat.add_comm d j]
              have h2 := hlt
              rw [hw_get N d (by omega), hw_get N (j + d) (by omega)] at h2
              simp only [show d < r N by omega, show j + d < r N by omega, ↓reduceIte] at h2
              exact h2
          · exfalso
            have h1 := heq d hdk
            rw [hw_get N d (by omega), hw_get N (j + d) (by omega)] at h1
            simp only [show d < r N by omega, show j + d < r N by omega, ↓reduceIte] at h1
            exact hd_spec.2 h1.symm
        exact not_le_of_gt hlt_a (shift_iterate_alphaSeq_le (Ioo_subset_Ioc_self hq_ioo) j)
      · intro hl
        obtain ⟨k, hk, heq, hlt⟩ := (list_lex_lt_iff_exists hlen_eq).mp hl
        simp only [List.getElem_take, List.getElem_drop] at heq hlt
        rw [List.length_take, Nat.min_eq_left (by omega), hw_len] at hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show k < (r N - j).succ by omega)) with hkr | hkr
        · rw [hw_get N k (by omega), hw_get N (j + k) (by omega)] at hlt
          simp only [show k < r N by omega, show j + k < r N by omega, ↓reduceIte] at hlt
          exact hlt.ne (hall_eq k hkr).symm
        · have h1 : (w N)[k]'(by omega) = (w N)[r N - j]'(by omega) := by congr 1
          have h2 : (w N)[j + k]'(by omega) = (w N)[j + (r N - j)]'(by omega) := by congr 1; omega
          rw [h1, h2] at hlt
          rw [hw_get N (r N - j) (by omega), hw_get N (j + (r N - j)) (by omega)] at hlt
          simp only [show r N - j < r N by omega, show j + (r N - j) = r N by omega,
            lt_irrefl, ↓reduceIte] at hlt
          rw [Fin.lt_def, fin_val_add_one (hr_lt N)] at hlt
          omega
  let u : ℕ → ℝ := fun N ↦
    Classical.choose (exists_alphaSeq_eq_wordDoubleSeq (hw_good N)).exists
  have hu_spec : ∀ N : ℕ, u N ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ alphaSeq m (u N) = wordDoubleSeq (w N) :=
    fun N ↦ Classical.choose_spec (exists_alphaSeq_eq_wordDoubleSeq (hw_good N)).exists
  have hu_gt : ∀ N : ℕ, q < u N := fun N ↦ by
    have ha_lt_wd : toLex a < toLex (wordDoubleSeq (w N)) := by
      have hwlen := hw_len N
      refine toLex_lt_of_eq_lt (k := r N) (fun i hi ↦ ?_) ?_
      · rw [wordDoubleSeq_apply_of_lt_len (hw_good N).1 (by omega), hw_get N i (by omega)]
        simp only [hi, ↓reduceIte]
      · rw [wordDoubleSeq_apply_of_lt_len (hw_good N).1 (by omega), hw_get N (r N) (by omega)]
        simp only [lt_irrefl, ↓reduceIte]
        rw [Fin.lt_def, fin_val_add_one (hr_lt N)]
        omega
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hmon := alphaSeq_strictMonoOn (hu_spec N).1 (Ioo_subset_Ioc_self hq_ioo) hlt
      dsimp only at hmon
      rw [(hu_spec N).2] at hmon
      exact lt_asymm ha_lt_wd hmon
    · have hbeq : alphaSeq m (u N) = alphaSeq m q := congrArg (alphaSeq m) heq
      rw [(hu_spec N).2] at hbeq
      dsimp only [a] at ha_lt_wd
      rw [← hbeq] at ha_lt_wd
      exact lt_irrefl _ ha_lt_wd
  refine ⟨u, fun N ↦ ?_, ?_⟩
  · refine ⟨⟨(hu_spec N).1, ?_⟩, hu_gt N⟩
    have hws := wordDoubleSeq_mem_univoqueSeqSet (hw_good N) (hu_spec N).1 (hu_spec N).2
    rwa [mem_univoqueSeqSet_iff, ← (hu_spec N).2, qEval_alphaSeq (hu_spec N).1] at hws
  · rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra! hnot
    choose φ hφ_ge hφ_dist using fun n : ℕ ↦ hnot n
    let r0 : ℝ := min ((q + ((m : ℝ) + 1)) / 2) (q + ε / 2)
    have hr0_gtq : q < r0 := lt_min (by linarith [hq_ioo.2]) (by linarith)
    have hr0_ltm1 : r0 < (m : ℝ) + 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hq_ioo.2])
    have hr0_mem : r0 ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨lt_trans hq_ioo.1 hr0_gtq, hr0_ltm1.le⟩
    have hα_lt : toLex (alphaSeq m q) < toLex (alphaSeq m r0) :=
      alphaSeq_strictMonoOn (Ioo_subset_Ioc_self hq_ioo) hr0_mem hr0_gtq
    have hα_ne : alphaSeq m q ≠ alphaSeq m r0 := hα_lt.ne
    let K := firstDiff (alphaSeq m q) (alphaSeq m r0)
    let N := φ (K + 1)
    have hN_ge : K + 1 ≤ N := hφ_ge (K + 1)
    have hu_dist : ε ≤ dist (u N) q := hφ_dist (K + 1)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hu_gt N))] at hu_dist
    have hr0_le_u : r0 ≤ u N := le_trans (min_le_right _ _) (by linarith)
    have hα_r0_le : toLex (alphaSeq m r0) ≤ toLex (alphaSeq m (u N)) := by
      rcases lt_or_eq_of_le hr0_le_u with hlt_u | heq_u
      · exact (alphaSeq_strictMonoOn hr0_mem (hu_spec N).1 hlt_u).le
      · rw [heq_u]
    have hK_lt_r : K < r N := lt_of_lt_of_le (by omega) (hr_ge N)
    have hagree : ∀ i ≤ K, alphaSeq m (u N) i = alphaSeq m q i := fun i hi ↦ by
      have hwlen := hw_len N
      rw [(hu_spec N).2, wordDoubleSeq_apply_of_lt_len (hw_good N).1 (by omega),
        hw_get N i (by omega)]
      simp only [show i < r N by omega, ↓reduceIte]
      rfl
    have hu_lt_r0 : toLex (alphaSeq m (u N)) < toLex (alphaSeq m r0) := by
      refine toLex_lt_of_eq_lt (k := K) (fun i hi ↦ ?_) ?_
      · rw [hagree i hi.le]
        exact firstDiff_lt hα_ne i hi
      · rw [hagree K le_rfl]
        refine lt_of_le_of_ne ?_ (firstDiff_spec hα_ne)
        by_contra! hgt
        exact lt_asymm hα_lt (toLex_lt_of_eq_lt (k := K)
          (fun i hi ↦ (firstDiff_lt hα_ne i hi).symm) hgt)
    exact not_le_of_gt hu_lt_r0 hα_r0_le

end ClosureAndApproximations

end NumberTheory.QExpansion
