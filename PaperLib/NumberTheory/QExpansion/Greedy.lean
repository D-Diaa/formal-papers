/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.QExpansion.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Greedy and Quasi-Greedy Real $q$-Expansions

Greedy and quasi-greedy expansion algorithms in non-integer bases $q \in (1, m + 1]$ over
$\{0, \dots, m\}$, lexicographic extremality, shift-domination, and Parry--Baiocchi--Komornik
characterizations of $\alpha(q)$ and $\beta(q)$.

## Main declarations

* Algorithms: `greedyRem`, `greedySeq`, `betaSeq`, `quasiGreedyRem`, `quasiGreedySeq`,
  `alphaSeq`, `greedyRem_add`, `quasiGreedyRem_add`, `shift_iterate_greedySeq`,
  `shift_iterate_quasiGreedySeq`.
* Extremality & periodicity: `qEval_split_shift`, `qEval_greedySeq`, `qEval_betaSeq`,
  `greedySeq_eq_max`, `greedySeq_strictMono`, `qEval_quasiGreedySeq`,
  `isInfiniteSeq_quasiGreedySeq`, `qEval_alphaSeq`, `quasiGreedySeq_eq_max`,
  `quasiGreedySeq_strictMono`, `shift_iterate_alphaSeq_le`, `shift_iterate_betaSeq_lt`,
  `prependWord_one_lt_betaSeq`, `alphaSeq_of_betaSeq_prependWord`,
  `betaSeq_of_minimal_periodic_alphaSeq`.
* Shift-domination & Parry/BK: `qEval_lt_of_base_lt`, `shift_domination_le`,
  `shift_domination_eq_one`, `alphaSeq_strictMonoOn`, `betaSeq_strictMonoOn`,
  `exists_alphaSeq_eq`, `exists_betaSeq_eq`, `tendsto_alphaSeq_within_Iio`,
  `tendsto_betaSeq_within_Ioi`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Greedy and quasi-greedy remainders and digit sequences -/

section Algorithms

/-- Recursive greedy remainder sequence in base `q` starting from `x` over `{0, ..., m}`. -/
noncomputable def greedyRem (m : ℕ) (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => let r := greedyRem m q x n; q * r - ((min m ⌊q * r⌋₊ : ℕ) : ℝ)

theorem greedyRem_def (m : ℕ) (q x : ℝ) :
    greedyRem m q x = Nat.rec x (fun _ r ↦ q * r - ((min m ⌊q * r⌋₊ : ℕ) : ℝ)) := by
  ext n; induction n with | zero => rfl | succ n ih => simp [greedyRem, ih]

@[simp, grind =] theorem greedyRem_zero (m : ℕ) (q x : ℝ) : greedyRem m q x 0 = x := rfl

@[simp, grind =] theorem greedyRem_succ (m : ℕ) (q x : ℝ) (n : ℕ) :
    greedyRem m q x (n + 1) =
      q * greedyRem m q x n - ((min m ⌊q * greedyRem m q x n⌋₊ : ℕ) : ℝ) := rfl

/-- The greedy base-`q` expansion of `x` over `{0, ..., m}`. -/
noncomputable def greedySeq (m : ℕ) (q x : ℝ) : ℕ → Fin (m + 1) := fun n ↦
  ⟨min m ⌊q * greedyRem m q x n⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem greedySeq_def (m : ℕ) (q x : ℝ) : greedySeq m q x = fun n ↦
    ⟨min m ⌊q * greedyRem m q x n⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

theorem greedySeq_val_coe (m : ℕ) (q x : ℝ) (n : ℕ) :
    ((greedySeq m q x n : ℕ) : ℝ) = ((min m ⌊q * greedyRem m q x n⌋₊ : ℕ) : ℝ) := rfl

/-- The greedy base-`q` expansion `β(q)` of `1` over `{0, ..., m}`. -/
noncomputable def betaSeq (m : ℕ) (q : ℝ) : ℕ → Fin (m + 1) := greedySeq m q 1

theorem betaSeq_def (m : ℕ) (q : ℝ) : betaSeq m q = greedySeq m q 1 := rfl

@[simp, grind =] theorem betaSeq_apply (m : ℕ) (q : ℝ) (n : ℕ) :
    betaSeq m q n = greedySeq m q 1 n := rfl

/-- Recursive quasi-greedy remainder sequence in base `q` starting from `x` over `{0, ..., m}`. -/
noncomputable def quasiGreedyRem (m : ℕ) (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => let r := quasiGreedyRem m q x n; q * r - ((min m (⌈q * r⌉₊ - 1) : ℕ) : ℝ)

theorem quasiGreedyRem_def (m : ℕ) (q x : ℝ) : quasiGreedyRem m q x =
    Nat.rec x (fun _ r ↦ q * r - ((min m (⌈q * r⌉₊ - 1) : ℕ) : ℝ)) := by
  ext n; induction n with | zero => rfl | succ n ih => simp [quasiGreedyRem, ih]

@[simp, grind =] theorem quasiGreedyRem_zero (m : ℕ) (q x : ℝ) :
    quasiGreedyRem m q x 0 = x := rfl

@[simp, grind =] theorem quasiGreedyRem_succ (m : ℕ) (q x : ℝ) (n : ℕ) :
    quasiGreedyRem m q x (n + 1) =
      q * quasiGreedyRem m q x n - ((min m (⌈q * quasiGreedyRem m q x n⌉₊ - 1) : ℕ) : ℝ) := rfl

/-- The quasi-greedy base-`q` expansion of `x` over `{0, ..., m}`. -/
noncomputable def quasiGreedySeq (m : ℕ) (q x : ℝ) : ℕ → Fin (m + 1) := fun n ↦
  ⟨min m (⌈q * quasiGreedyRem m q x n⌉₊ - 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem quasiGreedySeq_def (m : ℕ) (q x : ℝ) : quasiGreedySeq m q x = fun n ↦
    ⟨min m (⌈q * quasiGreedyRem m q x n⌉₊ - 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

theorem quasiGreedySeq_val_coe (m : ℕ) (q x : ℝ) (n : ℕ) :
    ((quasiGreedySeq m q x n : ℕ) : ℝ) =
      ((min m (⌈q * quasiGreedyRem m q x n⌉₊ - 1) : ℕ) : ℝ) := rfl

/-- The quasi-greedy base-`q` expansion `α(q)` of `1` over `{0, ..., m}`. -/
noncomputable def alphaSeq (m : ℕ) (q : ℝ) : ℕ → Fin (m + 1) := quasiGreedySeq m q 1

theorem alphaSeq_def (m : ℕ) (q : ℝ) : alphaSeq m q = quasiGreedySeq m q 1 := rfl

@[simp, grind =] theorem alphaSeq_apply (m : ℕ) (q : ℝ) (n : ℕ) :
    alphaSeq m q n = quasiGreedySeq m q 1 n := rfl

theorem greedyRem_add (m : ℕ) (q x : ℝ) (k n : ℕ) :
    greedyRem m q (greedyRem m q x k) n = greedyRem m q x (n + k) := by
  induction n with | zero => simp | succ n ih => simp [Nat.succ_add, ih]

theorem quasiGreedyRem_add (m : ℕ) (q x : ℝ) (k n : ℕ) :
    quasiGreedyRem m q (quasiGreedyRem m q x k) n = quasiGreedyRem m q x (n + k) := by
  induction n with | zero => simp | succ n ih => simp [Nat.succ_add, ih]

theorem shift_iterate_greedySeq (m : ℕ) (q x : ℝ) (k : ℕ) :
    PiNat.shift^[k] (greedySeq m q x) = greedySeq m q (greedyRem m q x k) := by
  ext n; simp [PiNat.shift_iterate_apply, greedySeq_def, greedyRem_add]

theorem shift_iterate_quasiGreedySeq (m : ℕ) (q x : ℝ) (k : ℕ) :
    PiNat.shift^[k] (quasiGreedySeq m q x) = quasiGreedySeq m q (quasiGreedyRem m q x k) := by
  ext n; simp [PiNat.shift_iterate_apply, quasiGreedySeq_def, quasiGreedyRem_add]

end Algorithms

/-! ### Remainder invariants, evaluation identities, and lexicographic extremality -/

section Extremality

variable {m : ℕ}

private lemma lex_lt_elim {a b : ℕ → Fin (m + 1)} (h : toLex a < toLex b) :
    ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := h

private lemma fin_val_sub_one {a : Fin (m + 1)} (h : 0 < a) :
    ((a - 1 : Fin (m + 1)) : ℕ) = (a : ℕ) - 1 := by
  have ha : 0 < (a : ℕ) := by rw [Fin.lt_def] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; have := a.isLt; omega
  rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, h1]; omega), h1]

private lemma isInfiniteSeq_shift_iterate {c : ℕ → Fin (m + 1)} (k : ℕ) :
    IsInfiniteSeq (PiNat.shift^[k] c) ↔ IsInfiniteSeq c := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', isInfiniteSeq_shift_iff, ih]

private lemma list_eq_append_singleton {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ u a, w = u ++ [a] := by
  obtain ⟨u, a, hwa⟩ := (List.eq_nil_or_concat w).resolve_left hw
  exact ⟨u, a, by rwa [List.concat_eq_append] at hwa⟩

/-- Splitting `qEval m q c` after `k` coordinates expresses the tail as
`qEval m q (PiNat.shift^[k] c) / q ^ k`. -/
theorem qEval_split_shift {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) (k : ℕ) :
    qEval m q c = ∑ i ∈ Finset.range k, (c i : ℝ) / q ^ (i + 1) +
      qEval m q (PiNat.shift^[k] c) / q ^ k := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [qEval_def, ← Summable.sum_add_tsum_nat_add k (summable_qEval hq c)]
  congr 1; rw [qEval_def, div_eq_mul_inv, ← tsum_mul_right]; refine tsum_congr fun i ↦ ?_
  rw [PiNat.shift_iterate_apply, add_comm i k, pow_add]; field_simp; ring

private lemma qEval_shift_sub_of_pref_eq {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)}
    {k : ℕ} (heq : ∀ i < k, a i = b i) :
    qEval m q (PiNat.shift^[k + 1] a) - qEval m q (PiNat.shift^[k + 1] b) =
      q ^ (k + 1) * (qEval m q a - qEval m q b) + ((b k : ℝ) - (a k : ℝ)) := by
  have ha := qEval_split_shift hq a (k + 1); have hb := qEval_split_shift hq b (k + 1)
  have hpref : ∑ i ∈ Finset.range k, (a i : ℝ) / q ^ (i + 1) =
      ∑ i ∈ Finset.range k, (b i : ℝ) / q ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_range.mp hi)]
  rw [Finset.sum_range_succ, hpref] at ha; rw [Finset.sum_range_succ] at hb
  have hpow : q ^ (k + 1) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hq).ne'
  have h1 : (qEval m q a - qEval m q b) * q ^ (k + 1) = ((a k : ℝ) - (b k : ℝ)) +
      (qEval m q (PiNat.shift^[k + 1] a) - qEval m q (PiNat.shift^[k + 1] b)) := by
    rw [ha, hb]; field_simp; ring
  linarith

private lemma qEval_of_rem_mem {q x : ℝ} (hq : 1 < q) {c : ℕ → Fin (m + 1)}
    {rem : ℕ → ℝ} (hrem : ∀ n : ℕ, rem n ∈ qInterval m q)
    (heq : ∀ n : ℕ, rem n = q ^ n * (x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1))) :
    qEval m q c = x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hbd : ∀ n : ℕ, 0 ≤ x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) ∧
      x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) ≤ ((m : ℝ) / (q - 1)) * q⁻¹ ^ n := by
    intro n; have hm := mem_qInterval_iff.mp (hrem n); have hp : 0 < q ^ n := pow_pos hq0 n
    refine ⟨nonneg_of_mul_nonneg_right (heq n ▸ hm).1 hp, ?_⟩
    calc x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) = rem n / q ^ n := by
          rw [heq n]; field_simp
      _ ≤ ((m : ℝ) / (q - 1)) / q ^ n := div_le_div_of_nonneg_right hm.2 hp.le
      _ = ((m : ℝ) / (q - 1)) * q⁻¹ ^ n := by rw [div_eq_mul_inv, inv_pow]
  exact tendsto_nhds_unique (hasSum_qEval hq c).tendsto_sum_nat (by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hq)).const_mul ((m : ℝ) / (q - 1))))
        (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2)))

private lemma one_mem_qInterval {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    (1 : ℝ) ∈ qInterval m q :=
  ⟨zero_le_one, (le_div_iff₀ (sub_pos.mpr hq.1)).mpr (by linarith [hq.2])⟩

/-- Every greedy remainder stays inside `qInterval m q` for `q ∈ (1, m + 1]`. -/
theorem greedyRem_mem_qInterval {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ qInterval m q) (n : ℕ) : greedyRem m q x n ∈ qInterval m q := by
  induction n with | zero => exact hx | succ n ih =>
    rw [mem_qInterval_iff] at ih ⊢; set r := greedyRem m q x n
    have hqr0 : 0 ≤ q * r := mul_nonneg (zero_lt_one.trans hq.1).le ih.1
    have hqsub : 0 < q - 1 := sub_pos.mpr hq.1
    rw [greedyRem_succ]; refine ⟨sub_nonneg.mpr
      ((Nat.cast_le.mpr (Nat.min_le_right m _)).trans (Nat.floor_le hqr0)), ?_⟩
    rcases le_or_gt m ⌊q * r⌋₊ with hm_le | hm_gt
    · rw [min_eq_left hm_le]
      have hstep : q * ((m : ℝ) / (q - 1)) - (m : ℝ) = (m : ℝ) / (q - 1) := by
        have hne := hqsub.ne'; field_simp; ring
      linarith [mul_le_mul_of_nonneg_left ih.2 (zero_lt_one.trans hq.1).le]
    · rw [min_eq_right hm_gt.le]
      have hone : 1 ≤ (m : ℝ) / (q - 1) := by rw [le_div_iff₀ hqsub]; linarith [hq.2]
      linarith [Nat.lt_floor_add_one (q * r)]

theorem greedyRem_eq_sub_sum {q x : ℝ} (hq : q ≠ 0) (n : ℕ) : greedyRem m q x n =
    q ^ n * (x - ∑ i ∈ Finset.range n, (greedySeq m q x i : ℝ) / q ^ (i + 1)) := by
  induction n with | zero => simp | succ n ih =>
    rw [greedyRem_succ, ← greedySeq_val_coe, ih, Finset.sum_range_succ, pow_succ']
    have hpow : q * q ^ n ≠ 0 := mul_ne_zero hq (pow_ne_zero n hq); field_simp; ring

/-- `greedySeq m q x` evaluates to `x` for `q ∈ (1, m + 1]` and `x ∈ qInterval m q`. -/
theorem qEval_greedySeq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ qInterval m q) : qEval m q (greedySeq m q x) = x :=
  qEval_of_rem_mem hq.1 (greedyRem_mem_qInterval hq hx)
    (greedyRem_eq_sub_sum (zero_lt_one.trans hq.1).ne')

theorem qEval_shift_iterate_greedySeq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ qInterval m q) (k : ℕ) :
    qEval m q (PiNat.shift^[k] (greedySeq m q x)) = greedyRem m q x k := by
  rw [shift_iterate_greedySeq]; exact qEval_greedySeq hq (greedyRem_mem_qInterval hq hx k)

/-- `betaSeq m q` evaluates to `1` for `q ∈ (1, m + 1]`. -/
theorem qEval_betaSeq {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    qEval m q (betaSeq m q) = 1 := qEval_greedySeq hq (one_mem_qInterval hq)

/-- `greedySeq m q x` is the lexicographically largest `q`-expansion of `x`. -/
theorem greedySeq_eq_max {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {d : ℕ → Fin (m + 1)} (hd : qEval m q d = x) :
    toLex d ≤ toLex (greedySeq m q x) := by
  by_contra! hlt; obtain ⟨k, heq, hgt⟩ := lex_lt_elim hlt
  have hcm : (greedySeq m q x k : ℕ) < m := lt_of_lt_of_le hgt (Nat.le_of_lt_succ (d k).isLt)
  have hfl : ⌊q * greedyRem m q x k⌋₊ < m := by
    by_contra! hm_le; have : (greedySeq m q x k : ℕ) = m := by simp [greedySeq, min_eq_left hm_le]
    omega
  have hk_eq : (greedySeq m q x k : ℕ) = ⌊q * greedyRem m q x k⌋₊ := by
    simp [greedySeq, min_eq_right hfl.le]
  have hr_eq : qEval m q (PiNat.shift^[k] d) = greedyRem m q x k := by
    have hrem : greedyRem m q x k =
        q ^ k * (qEval m q d - ∑ i ∈ Finset.range k, (d i : ℝ) / q ^ (i + 1)) := by
      rw [greedyRem_eq_sub_sum (zero_lt_one.trans hq.1).ne', hd]
      congr 2; exact Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_range.mp hi)]
    rw [hrem, qEval_split_shift hq.1 d k, add_sub_cancel_left,
      mul_div_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hq.1).ne')]
  have hlt_fl : q * greedyRem m q x k < (d k : ℝ) := by
    have h1 : (⌊q * greedyRem m q x k⌋₊ : ℝ) + 1 ≤ (d k : ℝ) := by
      exact_mod_cast (by rw [← hk_eq]; exact hgt : ⌊q * greedyRem m q x k⌋₊ + 1 ≤ d k)
    linarith [Nat.lt_floor_add_one (q * greedyRem m q x k)]
  have hhead := qEval_eq_head_add_shift hq.1 (PiNat.shift^[k] d)
  rw [hr_eq, PiNat.shift_iterate_apply, zero_add] at hhead
  have hnn := div_nonneg (qEval_nonneg hq.1 (PiNat.shift (PiNat.shift^[k] d)))
    (zero_lt_one.trans hq.1).le
  have hmul : (d k : ℝ) ≤ q * greedyRem m q x k :=
    ((div_le_iff₀ (zero_lt_one.trans hq.1)).mp (by linarith)).trans_eq (mul_comm _ _)
  linarith

/-- Strict monotonicity of `greedySeq m q` on `qInterval m q`. -/
theorem greedySeq_strictMono {q x y : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ qInterval m q) (hy : y ∈ qInterval m q) (hxy : x < y) :
    toLex (greedySeq m q x) < toLex (greedySeq m q y) := by
  have hne : greedySeq m q x ≠ greedySeq m q y := fun h ↦ by
    have := congrArg (qEval m q) h
    rw [qEval_greedySeq hq hx, qEval_greedySeq hq hy] at this; linarith
  let k := PiNat.firstDiff (greedySeq m q x) (greedySeq m q y)
  have hrem_lt : ∀ i ≤ k, greedyRem m q x i < greedyRem m q y i := fun i hi ↦ by
    induction i with | zero => simpa using hxy | succ i ih =>
      have hcoe : ((greedySeq m q x i : ℕ) : ℝ) = ((greedySeq m q y i : ℕ) : ℝ) :=
        congrArg (fun d : Fin (m + 1) ↦ (d : ℝ)) (PiNat.apply_eq_of_lt_firstDiff hi)
      rw [greedySeq_val_coe, greedySeq_val_coe] at hcoe
      rw [greedyRem_succ, greedyRem_succ, hcoe]; nlinarith [ih (Nat.le_of_lt hi), hq.1]
  exact toLex_lt_of_eq_lt (fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi)
    (lt_of_le_of_ne (min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (hrem_lt k le_rfl).le (zero_lt_one.trans hq.1).le))) (PiNat.apply_firstDiff_ne hne))

/-- Every quasi-greedy remainder remains in `(0, m / (q - 1)]` when `q ∈ (1, m + 1]` and
`x ∈ (0, m / (q - 1)]`. -/
theorem quasiGreedyRem_mem {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) (n : ℕ) :
    quasiGreedyRem m q x n ∈ Set.Ioc 0 ((m : ℝ) / (q - 1)) := by
  induction n with | zero => exact hx | succ n ih =>
    rw [mem_Ioc] at ih ⊢; set r := quasiGreedyRem m q x n
    have hqr_pos : 0 < q * r := mul_pos (zero_lt_one.trans hq.1) ih.1
    have hqsub : 0 < q - 1 := sub_pos.mpr hq.1
    have hcp : 1 ≤ ⌈q * r⌉₊ := Nat.ceil_pos.mpr hqr_pos
    rw [quasiGreedyRem_succ]
    rcases le_or_gt m (⌈q * r⌉₊ - 1) with hm_le | hm_gt
    · rw [min_eq_left hm_le]; have hm_lt : (m : ℝ) < q * r := by rw [← Nat.lt_ceil]; omega
      have hstep : q * ((m : ℝ) / (q - 1)) - (m : ℝ) = (m : ℝ) / (q - 1) := by
        have hne := hqsub.ne'; field_simp; ring
      exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left ih.2 (zero_lt_one.trans hq.1).le]⟩
    · rw [min_eq_right hm_gt.le]; set d := ⌈q * r⌉₊ - 1
      have hlow : (d : ℝ) < q * r := by by_contra! hle; have := Nat.ceil_le.mpr hle; omega
      have hhi : q * r ≤ (d : ℝ) + 1 := by
        have := Nat.le_ceil (q * r); rw [show ⌈q * r⌉₊ = d + 1 by omega] at this
        exact_mod_cast this
      have hone : 1 ≤ (m : ℝ) / (q - 1) := by rw [le_div_iff₀ hqsub]; linarith [hq.2]
      exact ⟨by linarith, by linarith⟩

/-- For `q ∈ (1, m + 1)` and `x ∈ (0, m / (q - 1))`, every quasi-greedy remainder stays strictly
below `m / (q - 1)`. -/
theorem quasiGreedyRem_lt_upper {q x : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioo 0 ((m : ℝ) / (q - 1))) (n : ℕ) :
    quasiGreedyRem m q x n < (m : ℝ) / (q - 1) := by
  induction n with | zero => exact hx.2 | succ n ih =>
    set r := quasiGreedyRem m q x n
    have hqr_pos : 0 < q * r := mul_pos (zero_lt_one.trans hq.1)
      (quasiGreedyRem_mem (Ioo_subset_Ioc_self hq) (Ioo_subset_Ioc_self hx) n).1
    have hqsub : 0 < q - 1 := sub_pos.mpr hq.1
    rw [quasiGreedyRem_succ]
    rcases le_or_gt m (⌈q * r⌉₊ - 1) with hm_le | hm_gt
    · rw [min_eq_left hm_le]
      have hstep : q * ((m : ℝ) / (q - 1)) - (m : ℝ) = (m : ℝ) / (q - 1) := by
        have hne := hqsub.ne'; field_simp; ring
      nlinarith [hq.1]
    · rw [min_eq_right hm_gt.le]; have hcp : 1 ≤ ⌈q * r⌉₊ := Nat.ceil_pos.mpr hqr_pos
      have hhi : q * r ≤ ((⌈q * r⌉₊ - 1 : ℕ) : ℝ) + 1 := by
        have := Nat.le_ceil (q * r); rw [show ⌈q * r⌉₊ = ⌈q * r⌉₊ - 1 + 1 by omega] at this
        exact_mod_cast this
      have hone_lt : 1 < (m : ℝ) / (q - 1) := by rw [lt_div_iff₀ hqsub]; linarith [hq.2]
      linarith

theorem quasiGreedyRem_eq_sub_sum {q x : ℝ} (hq : q ≠ 0) (n : ℕ) : quasiGreedyRem m q x n =
    q ^ n * (x - ∑ i ∈ Finset.range n, (quasiGreedySeq m q x i : ℝ) / q ^ (i + 1)) := by
  induction n with | zero => simp | succ n ih =>
    rw [quasiGreedyRem_succ, ← quasiGreedySeq_val_coe, ih, Finset.sum_range_succ, pow_succ']
    have hpow : q * q ^ n ≠ 0 := mul_ne_zero hq (pow_ne_zero n hq); field_simp; ring

/-- `quasiGreedySeq m q x` evaluates to `x` for `q ∈ (1, m + 1]` and `x ∈ (0, m / (q - 1)]`. -/
theorem qEval_quasiGreedySeq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) : qEval m q (quasiGreedySeq m q x) = x :=
  qEval_of_rem_mem hq.1 (fun n ↦ Ioc_subset_Icc_self (quasiGreedyRem_mem hq hx n))
    (quasiGreedyRem_eq_sub_sum (zero_lt_one.trans hq.1).ne')

theorem qEval_shift_iterate_quasiGreedySeq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) (k : ℕ) :
    qEval m q (PiNat.shift^[k] (quasiGreedySeq m q x)) = quasiGreedyRem m q x k := by
  rw [shift_iterate_quasiGreedySeq]; exact qEval_quasiGreedySeq hq (quasiGreedyRem_mem hq hx k)

/-- Every quasi-greedy expansion `quasiGreedySeq m q x` (`x ∈ (0, m / (q - 1)]`) is infinite. -/
theorem isInfiniteSeq_quasiGreedySeq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) : IsInfiniteSeq (quasiGreedySeq m q x) := by
  rw [isInfiniteSeq_iff]; intro N
  have hpos : 0 < qEval m q (PiNat.shift^[N] (quasiGreedySeq m q x)) := by
    rw [qEval_shift_iterate_quasiGreedySeq hq hx N]; exact (quasiGreedyRem_mem hq hx N).1
  have hne : PiNat.shift^[N] (quasiGreedySeq m q x) ≠ fun _ ↦ 0 := fun hz ↦ by
    rw [hz, qEval_const_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  exact ⟨N + k, by omega, by simpa [PiNat.shift_iterate_apply, Nat.add_comm] using hk⟩

/-- Every quasi-greedy expansion `quasiGreedySeq m q x` (`q ∈ (1, m + 1)`, `x ∈ (0, m/(q-1))`)
is doubly infinite. -/
theorem isDoublyInfinite_quasiGreedySeq {q x : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioo 0 ((m : ℝ) / (q - 1))) : IsDoublyInfinite (quasiGreedySeq m q x) := by
  refine ⟨isInfiniteSeq_quasiGreedySeq (Ioo_subset_Ioc_self hq) (Ioo_subset_Ioc_self hx), ?_⟩
  by_contra hnot; obtain ⟨N, hN⟩ := isFiniteSeq_iff.mp (not_isInfiniteSeq_iff_isFiniteSeq.mp hnot)
  have hsh : PiNat.shift^[N] (quasiGreedySeq m q x) = fun _ ↦ Fin.last m := funext fun i ↦ by
    have h0 := hN (i + N) (by omega)
    rw [qReflect_apply, Fin.rev_eq_iff] at h0; simpa [PiNat.shift_iterate_apply] using h0
  have hev := qEval_shift_iterate_quasiGreedySeq (Ioo_subset_Ioc_self hq)
    (Ioo_subset_Ioc_self hx) N
  rw [hsh, qEval_const_last hq.1] at hev; exact (quasiGreedyRem_lt_upper hq hx N).ne hev.symm

theorem isInfiniteSeq_alphaSeq {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    IsInfiniteSeq (alphaSeq m q) :=
  isInfiniteSeq_quasiGreedySeq hq ⟨zero_lt_one, (one_mem_qInterval hq).2⟩

theorem isDoublyInfinite_alphaSeq {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) :
    IsDoublyInfinite (alphaSeq m q) :=
  isDoublyInfinite_quasiGreedySeq hq
    ⟨zero_lt_one, by rw [lt_div_iff₀ (sub_pos.mpr hq.1)]; linarith [hq.2]⟩

/-- `alphaSeq m q` evaluates to `1` for `q ∈ (1, m + 1]`. -/
theorem qEval_alphaSeq {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    qEval m q (alphaSeq m q) = 1 :=
  qEval_quasiGreedySeq hq ⟨zero_lt_one, (one_mem_qInterval hq).2⟩

/-- `quasiGreedySeq m q x` is the lexicographically largest infinite `q`-expansion of `x`. -/
theorem quasiGreedySeq_eq_max {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) {c : ℕ → Fin (m + 1)}
    (hc_inf : IsInfiniteSeq c) (hc : qEval m q c = x) :
    toLex c ≤ toLex (quasiGreedySeq m q x) := by
  by_contra! hlt; obtain ⟨k, heq, hgt⟩ := lex_lt_elim hlt
  have hcm : (quasiGreedySeq m q x k : ℕ) < m := lt_of_lt_of_le hgt (Nat.le_of_lt_succ (c k).isLt)
  have hcl : ⌈q * quasiGreedyRem m q x k⌉₊ - 1 < m := by
    by_contra! hm_le
    have : (quasiGreedySeq m q x k : ℕ) = m := by simp [quasiGreedySeq, min_eq_left hm_le]
    omega
  have hk_eq : (quasiGreedySeq m q x k : ℕ) = ⌈q * quasiGreedyRem m q x k⌉₊ - 1 := by
    simp [quasiGreedySeq, min_eq_right hcl.le]
  have hcp : 1 ≤ ⌈q * quasiGreedyRem m q x k⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos (zero_lt_one.trans hq.1) (quasiGreedyRem_mem hq hx k).1)
  have hgt' : ⌈q * quasiGreedyRem m q x k⌉₊ - 1 < (c k : ℕ) := hk_eq ▸ hgt
  have hle_c : q * quasiGreedyRem m q x k ≤ (c k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈q * quasiGreedyRem m q x k⌉₊ ≤ c k))
  have hr_eq : qEval m q (PiNat.shift^[k] c) = quasiGreedyRem m q x k := by
    have hrem : quasiGreedyRem m q x k =
        q ^ k * (qEval m q c - ∑ i ∈ Finset.range k, (c i : ℝ) / q ^ (i + 1)) := by
      rw [quasiGreedyRem_eq_sub_sum (zero_lt_one.trans hq.1).ne', hc]
      congr 2; exact Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_range.mp hi)]
    rw [hrem, qEval_split_shift hq.1 c k, add_sub_cancel_left,
      mul_div_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hq.1).ne')]
  have htail_pos : 0 < qEval m q (PiNat.shift (PiNat.shift^[k] c)) := by
    have hinf : IsInfiniteSeq (PiNat.shift (PiNat.shift^[k] c)) := by
      rw [isInfiniteSeq_shift_iff, isInfiniteSeq_shift_iterate]; exact hc_inf
    obtain ⟨j, _, hj⟩ := hinf 0
    have hne : PiNat.shift (PiNat.shift^[k] c) ≠ fun _ ↦ 0 := fun hz ↦ hj (by rw [hz])
    exact (qEval_nonneg hq.1 _).lt_of_ne' fun h ↦ hne ((qEval_eq_zero_iff hq.1).mp h)
  have hsplit := qEval_eq_head_add_shift hq.1 (PiNat.shift^[k] c)
  rw [hr_eq, PiNat.shift_iterate_apply, zero_add] at hsplit
  have hne0 : q ≠ 0 := (zero_lt_one.trans hq.1).ne'
  have hmul := congrArg (q * ·) hsplit
  rw [mul_add, mul_div_cancel₀ _ hne0, mul_div_cancel₀ _ hne0] at hmul; linarith

/-- Strict monotonicity of `quasiGreedySeq m q` on `(0, m / (q - 1)]`. -/
theorem quasiGreedySeq_strictMono {q x y : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx : x ∈ Set.Ioc 0 ((m : ℝ) / (q - 1))) (hy : y ∈ Set.Ioc 0 ((m : ℝ) / (q - 1)))
    (hxy : x < y) : toLex (quasiGreedySeq m q x) < toLex (quasiGreedySeq m q y) := by
  have hne : quasiGreedySeq m q x ≠ quasiGreedySeq m q y := fun h ↦ by
    have := congrArg (qEval m q) h
    rw [qEval_quasiGreedySeq hq hx, qEval_quasiGreedySeq hq hy] at this; linarith
  let k := PiNat.firstDiff (quasiGreedySeq m q x) (quasiGreedySeq m q y)
  have hrem_lt : ∀ i ≤ k, quasiGreedyRem m q x i < quasiGreedyRem m q y i := fun i hi ↦ by
    induction i with | zero => simpa using hxy | succ i ih =>
      have hcoe : ((quasiGreedySeq m q x i : ℕ) : ℝ) = ((quasiGreedySeq m q y i : ℕ) : ℝ) :=
        congrArg (fun d : Fin (m + 1) ↦ (d : ℝ)) (PiNat.apply_eq_of_lt_firstDiff hi)
      rw [quasiGreedySeq_val_coe, quasiGreedySeq_val_coe] at hcoe
      rw [quasiGreedyRem_succ, quasiGreedyRem_succ, hcoe]; nlinarith [ih (Nat.le_of_lt hi), hq.1]
  exact toLex_lt_of_eq_lt (fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi)
    (lt_of_le_of_ne (min_le_min le_rfl (Nat.sub_le_sub_right (Nat.ceil_mono
      (mul_le_mul_of_nonneg_left (hrem_lt k le_rfl).le (zero_lt_one.trans hq.1).le)) 1))
      (PiNat.apply_firstDiff_ne hne))

/-- At `q = m + 1`, `betaSeq m (m + 1) = fun _ ↦ Fin.last m`. -/
theorem betaSeq_upper (m : ℕ) : betaSeq m ((m : ℝ) + 1) = fun _ ↦ Fin.last m := by
  have hfl : ⌊(m : ℝ) + 1⌋₊ = m + 1 := by exact_mod_cast Nat.floor_natCast (m + 1)
  have hrem : ∀ n : ℕ, greedyRem m ((m : ℝ) + 1) 1 n = 1 := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [greedyRem_succ, ih, mul_one, min_eq_left (by omega : m ≤ ⌊(m : ℝ) + 1⌋₊)]; ring
  ext n; simp [betaSeq, greedySeq, hrem, hfl]

/-- At `q = m + 1`, `alphaSeq m (m + 1) = fun _ ↦ Fin.last m`. -/
theorem alphaSeq_upper (m : ℕ) : alphaSeq m ((m : ℝ) + 1) = fun _ ↦ Fin.last m := by
  have hcl : ⌈(m : ℝ) + 1⌉₊ = m + 1 := by exact_mod_cast Nat.ceil_natCast (m + 1)
  have hrem : ∀ n : ℕ, quasiGreedyRem m ((m : ℝ) + 1) 1 n = 1 := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [quasiGreedyRem_succ, ih, mul_one, min_eq_left (by omega : m ≤ ⌈(m : ℝ) + 1⌉₊ - 1)]
      ring
  ext n; simp [alphaSeq, quasiGreedySeq, hrem, hcl]

/-- For `q ∈ (1, m + 1)`, every greedy remainder of `1` at `n ≥ 1` is `< 1`. -/
theorem greedyRem_one_lt_one {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) {n : ℕ} (hn : 1 ≤ n) :
    greedyRem m q 1 n < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    rw [zero_add, greedyRem_succ, greedyRem_zero, mul_one]
    have hfl : ⌊q⌋₊ ≤ m :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (zero_lt_one.trans hq.1).le).mpr (by exact_mod_cast hq.2))
    rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one q]
  | succ k ih =>
    have ih' := ih (by omega); rw [greedyRem_succ]
    rcases le_or_gt m ⌊q * greedyRem m q 1 (k + 1)⌋₊ with hm_le | hm_gt
    · rw [min_eq_left hm_le]; nlinarith [hq.1, hq.2]
    · rw [min_eq_right hm_gt.le]; linarith [Nat.lt_floor_add_one (q * greedyRem m q 1 (k + 1))]

/-- For `q ∈ (1, m + 1]` and `0 < x ≤ 1`, every quasi-greedy remainder of `x` stays `≤ 1`. -/
theorem quasiGreedyRem_le_one_of_le_one {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) : quasiGreedyRem m q x n ≤ 1 := by
  induction n with | zero => exact hx1 | succ n ih =>
    rw [quasiGreedyRem_succ]; set r := quasiGreedyRem m q x n
    rcases le_or_gt m (⌈q * r⌉₊ - 1) with hm_le | hm_gt
    · rw [min_eq_left hm_le]; nlinarith [hq.1, hq.2]
    · rw [min_eq_right hm_gt.le]
      have hcp : 1 ≤ ⌈q * r⌉₊ := Nat.ceil_pos.mpr (mul_pos (zero_lt_one.trans hq.1)
        (quasiGreedyRem_mem hq ⟨hx0, hx1.trans (one_mem_qInterval hq).2⟩ n).1)
      have hcast : ((⌈q * r⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈q * r⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hcp
      linarith [Nat.le_ceil (q * r)]

theorem quasiGreedyRem_one_le_one {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (n : ℕ) :
    quasiGreedyRem m q 1 n ≤ 1 := quasiGreedyRem_le_one_of_le_one hq zero_lt_one le_rfl n

/-- For `q ∈ (1, m + 1]`, every shift of `alphaSeq m q` is `≤ alphaSeq m q`. -/
theorem shift_iterate_alphaSeq_le {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (n : ℕ) :
    toLex (PiNat.shift^[n] (alphaSeq m q)) ≤ toLex (alphaSeq m q) := by
  rw [alphaSeq_def, shift_iterate_quasiGreedySeq]
  rcases eq_or_lt_of_le (quasiGreedyRem_one_le_one hq n) with heq | hlt
  · rw [heq]
  · exact (quasiGreedySeq_strictMono hq
      (quasiGreedyRem_mem hq ⟨zero_lt_one, (one_mem_qInterval hq).2⟩ n)
      ⟨zero_lt_one, (one_mem_qInterval hq).2⟩ hlt).le

/-- For `q ∈ (1, m + 1)`, every positive shift of `betaSeq m q` is `< betaSeq m q`. -/
theorem shift_iterate_betaSeq_lt {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1))
    {n : ℕ} (hn : 1 ≤ n) : toLex (PiNat.shift^[n] (betaSeq m q)) < toLex (betaSeq m q) := by
  rw [betaSeq_def, shift_iterate_greedySeq]
  exact greedySeq_strictMono (Ioo_subset_Ioc_self hq)
    (greedyRem_mem_qInterval (Ioo_subset_Ioc_self hq)
      (one_mem_qInterval (Ioo_subset_Ioc_self hq)) n)
    (one_mem_qInterval (Ioo_subset_Ioc_self hq)) (greedyRem_one_lt_one hq hn)

/-- For `0 < m` and `q ∈ (1, m + 1)`, `1 0^∞ < betaSeq m q`. -/
theorem prependWord_one_lt_betaSeq (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) :
    toLex (PiNat.prependWord [(⟨1, Nat.succ_lt_succ hm⟩ : Fin (m + 1))] fun _ ↦ 0) <
      toLex (betaSeq m q) := by
  set d1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  set oneSeq := PiNat.prependWord [d1] fun _ ↦ 0
  have hne : oneSeq ≠ betaSeq m q := fun heq ↦ by
    have hv := congrArg (qEval m q) heq; rw [qEval_betaSeq (Ioo_subset_Ioc_self hq)] at hv
    have hq1 : (1 : ℝ) / q = 1 := by
      simpa [oneSeq, d1, qEval_prependWord hq.1, qEval_const_zero] using hv
    rw [div_eq_one_iff_eq (zero_lt_one.trans hq.1).ne'] at hq1; linarith [hq.1]
  have h0 : 1 ≤ (betaSeq m q 0 : ℕ) := by
    simp only [betaSeq, greedySeq, greedyRem_zero, mul_one]
    exact le_min hm (Nat.floor_pos.mpr hq.1.le)
  have h0_one : oneSeq 0 = d1 := PiNat.prependWord_apply_of_lt (by simp)
  rcases lt_or_eq_of_le h0 with hgt | heq
  · exact toLex_lt_of_eq_lt (k := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (by rw [h0_one]; exact Fin.lt_def.mpr hgt)
  · have hex : ∃ k, 1 ≤ k ∧ betaSeq m q k ≠ 0 := by
      by_contra! hall; apply hne; ext (_ | i) : 1
      · rw [h0_one]; exact Fin.ext (show (d1 : ℕ) = betaSeq m q 0 from heq)
      · rw [hall (i + 1) (by omega)]; simp [oneSeq, PiNat.prependWord_apply_of_le]
    let k := Nat.find hex; have hk := Nat.find_spec hex
    have hk_one : oneSeq k = 0 :=
      PiNat.prependWord_apply_of_le (show [d1].length ≤ k from hk.1)
    refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) (hk_one ▸ Fin.pos_of_ne_zero hk.2)
    rcases i with _ | i
    · rw [h0_one]; exact Fin.ext (show (d1 : ℕ) = betaSeq m q 0 from heq)
    · have hbi := Nat.find_min hex hi; push Not at hbi
      rw [hbi (by omega)]; simp [oneSeq, PiNat.prependWord_apply_of_le]

/-- When `betaSeq m q` is infinite, `alphaSeq m q = betaSeq m q`. -/
theorem alphaSeq_eq_betaSeq_of_isInfiniteSeq {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hinf : IsInfiniteSeq (betaSeq m q)) :
    alphaSeq m q = betaSeq m q :=
  toLex.injective (le_antisymm (greedySeq_eq_max hq (qEval_alphaSeq hq))
    (quasiGreedySeq_eq_max hq ⟨zero_lt_one, (one_mem_qInterval hq).2⟩ hinf (qEval_betaSeq hq)))

private lemma qEval_prependWord_append {q : ℝ} (hq : 1 < q) (u : List (Fin (m + 1)))
    (x : Fin (m + 1)) : qEval m q (PiNat.prependWord (u ++ [x]) fun _ ↦ 0) =
      qEval m q (PiNat.prependWord u fun _ ↦ 0) + (x : ℝ) / q ^ (u.length + 1) := by
  have heq : PiNat.prependWord (u ++ [x]) (fun _ : ℕ ↦ (0 : Fin (m + 1))) =
      PiNat.prependWord u (PiNat.prependWord [x] fun _ ↦ 0) := by
    ext i; rcases lt_trichotomy i u.length with hi | rfl | hi
    · rw [PiNat.prependWord_apply_of_lt (by simp; omega),
        PiNat.prependWord_apply_of_lt hi, List.getElem_append_left hi]
    · simp [PiNat.prependWord_apply_of_lt]
    · rw [PiNat.prependWord_apply_of_le (by simp; omega),
        PiNat.prependWord_apply_of_le hi.le, PiNat.prependWord_apply_of_le (by simp; omega)]
  rw [heq, qEval_prependWord hq, qEval_prependWord hq, qEval_prependWord hq]
  simp [pow_succ, div_div, mul_comm q]

private lemma qEval_prependWord_wordDec {q : ℝ} (hq : 1 < q) {w : List (Fin (m + 1))}
    (hw : w ≠ []) (hlast : 0 < w.getLast hw) :
    qEval m q (PiNat.prependWord (wordDec w) fun _ ↦ 0) =
      qEval m q (PiNat.prependWord w fun _ ↦ 0) - 1 / q ^ w.length := by
  obtain ⟨u, d, rfl⟩ := list_eq_append_singleton hw
  simp only [List.getLast_append_singleton] at hlast
  have hdec : wordDec (u ++ [d]) = u ++ [d - 1] := by
    rw [wordDec_append_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
  have hsub : ((d - 1 : Fin (m + 1)) : ℝ) = (d : ℝ) - 1 := by
    have hd : 0 < (d : ℕ) := hlast; rw [fin_val_sub_one hlast, Nat.cast_sub hd, Nat.cast_one]
  rw [hdec, qEval_prependWord_append hq, qEval_prependWord_append hq, hsub, List.length_append,
    List.length_singleton, sub_div]; ring

private lemma qEval_periodic_eq_of_prefix {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 < q)
    {c : ℕ → Fin (m + 1)} (hc : Function.Periodic c n) (w : List (Fin (m + 1))) (hw : w.length = n)
    (hpref : ∀ i : Fin n, c i = w[i]'(hw ▸ i.isLt)) :
    qEval m q c = (q ^ n / (q ^ n - 1)) * qEval m q (PiNat.prependWord w fun _ ↦ 0) := by
  have hpow : q ^ n - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq hn.ne').ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hsh : PiNat.shift^[n] c = c := funext fun i ↦ by rw [PiNat.shift_iterate_apply]; exact hc i
  have hpref_eq : ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) =
      qEval m q (PiNat.prependWord w fun _ ↦ 0) := by
    rw [qEval_prependWord hq, qEval_const_zero, zero_div, add_zero, ← Fin.sum_univ_eq_sum_range]
    subst hw; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpref i]
  have hsplit := qEval_split_shift hq c n; rw [hsh, hpref_eq] at hsplit
  have hmul : qEval m q c * (q ^ n - 1) = q ^ n * qEval m q (PiNat.prependWord w fun _ ↦ 0) := by
    have h1 := congrArg (· * q ^ n) hsplit
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero n hq0)] at h1; linarith
  exact ((eq_div_iff hpow).mpr (by linarith)).trans (div_mul_eq_mul_div _ _ _).symm

/-- When `betaSeq m q = w 0^∞` with `w ≠ []` and `0 < w.getLast`, `alphaSeq m q` is
`(wordDec w)^∞`. -/
theorem alphaSeq_of_betaSeq_prependWord {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1))
    {w : List (Fin (m + 1))} (hw : w ≠ []) (hlast : 0 < w.getLast hw)
    (hbeta : betaSeq m q = PiNat.prependWord w fun _ ↦ 0) :
    alphaSeq m q = fun i : ℕ ↦ (wordDec w)[i % w.length]'(by
      rw [wordDec_length]; exact Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) := by
  set n := w.length; have hn : 0 < n := List.length_pos_of_ne_nil hw
  set w' := wordDec w; have hw'_len : w'.length = n := wordDec_length w
  set a : ℕ → Fin (m + 1) := fun i ↦ w'[i % n]'(by rw [hw'_len]; exact Nat.mod_lt _ hn)
  have ha_per : Function.Periodic a n := fun i ↦ by dsimp [a]; simp [Nat.add_mod_right]
  have hw_eval : qEval m q (PiNat.prependWord w fun _ ↦ 0) = 1 := by
    rw [← hbeta]; exact qEval_betaSeq (Ioo_subset_Ioc_self hq)
  have ha_eval : qEval m q a = 1 := by
    rw [qEval_periodic_eq_of_prefix hn hq.1 ha_per w' hw'_len (fun i ↦ by
      simp [a, Nat.mod_eq_of_lt i.isLt]), qEval_prependWord_wordDec hq.1 hw hlast, hw_eval]
    change q ^ n / (q ^ n - 1) * (1 - 1 / q ^ n) = 1
    have hpow : q ^ n - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq.1 hn.ne').ne'
    have hpow0 : q ^ n ≠ 0 := pow_ne_zero n (zero_lt_one.trans hq.1).ne'
    field_simp
  have ha_inf : IsInfiniteSeq a := by
    have hne0 : a ≠ fun _ ↦ 0 := fun hz ↦ by
      rw [hz, qEval_const_zero] at ha_eval; exact zero_ne_one ha_eval
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
    intro N; refine ⟨N * n + j % n, (Nat.le_mul_of_pos_right N hn).trans (Nat.le_add_right _ _), ?_⟩
    have hmod : a (N * n + j % n) = a j := by dsimp [a]; simp [Nat.add_mod]
    rwa [hmod]
  refine toLex.injective (le_antisymm ?_ (quasiGreedySeq_eq_max (Ioo_subset_Ioc_self hq)
    ⟨zero_lt_one, (one_mem_qInterval (Ioo_subset_Ioc_self hq)).2⟩ ha_inf ha_eval))
  by_contra! hgt; obtain ⟨k, hkeq, hkgt⟩ := lex_lt_elim hgt
  set c' := PiNat.shift^[k / n * n] (alphaSeq m q); set r := k % n
  have hsh_lt : toLex c' < toLex (betaSeq m q) :=
    (shift_iterate_alphaSeq_le (Ioo_subset_Ioc_self hq) (k / n * n)).trans_lt
      (lt_of_le_of_ne (greedySeq_eq_max (Ioo_subset_Ioc_self hq)
        (qEval_alphaSeq (Ioo_subset_Ioc_self hq))) fun heq ↦ by
          have hinf_b : IsInfiniteSeq (betaSeq m q) := by
            rw [← toLex.injective heq]; exact isInfiniteSeq_alphaSeq (Ioo_subset_Ioc_self hq)
          rw [hbeta, isInfiniteSeq_prependWord_iff] at hinf_b
          exact not_isInfiniteSeq_const_zero hinf_b)
  have hc'_pref : ∀ i (hi : i < r),
      c' i = w'[i]'(by rw [hw'_len]; exact hi.trans (Nat.mod_lt k hn)) := fun i hi ↦ by
    have hr_lt := Nat.mod_lt k hn
    have hlt_k : k / n * n + i < k := by have := Nat.div_add_mod' k n; omega
    dsimp [c']; rw [PiNat.shift_iterate_apply, Nat.add_comm i (k / n * n), ← hkeq _ hlt_k]
    dsimp [a]; simp [Nat.add_mod, Nat.mod_eq_of_lt (hi.trans hr_lt)]
  have hc'_r : w'[r]'(by rw [hw'_len]; exact Nat.mod_lt _ hn) < c' r := by
    have hcr : c' r = alphaSeq m q k := by
      dsimp [c', r]; rw [PiNat.shift_iterate_apply, Nat.add_comm (k % n), Nat.div_add_mod' k n]; rfl
    change (w'[k % n]'(by rw [hw'_len]; exact Nat.mod_lt _ hn)) < c' r; rw [hcr]; exact hkgt
  have hw_dec_lt : ∀ i (hi : i < n - 1), w'[i]'(by rw [hw'_len]; omega) = w[i]'(by omega) :=
    fun i hi ↦ wordDec_getElem_of_lt (by omega)
  have hw_dec_last : (w'[n - 1]'(by rw [hw'_len]; omega) : ℕ) + 1 = (w[n - 1]'(by omega) : ℕ) := by
    have hlv := wordDec_getLast_val hw hlast; simp only [List.getLast_eq_getElem] at hlv hlast
    have h0 : 0 < (w[n - 1]'(by omega) : ℕ) := hlast
    have hlv' : (w'[n - 1]'(by rw [hw'_len]; omega) : ℕ) = (w[n - 1]'(by omega) : ℕ) - 1 := by
      simpa [hw'_len] using hlv
    omega
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (Nat.mod_lt k hn)) with hr_lt | hr_eq
  · exact lt_asymm hsh_lt (toLex_lt_of_eq_lt (k := r) (fun i hi ↦ by
      rw [hbeta, PiNat.prependWord_apply_of_lt (by omega), hc'_pref i hi,
        hw_dec_lt i (hi.trans hr_lt)]) (by
      rw [hbeta, PiNat.prependWord_apply_of_lt (by omega), ← hw_dec_lt r hr_lt]; exact hc'_r))
  · have hc'_pref_w : ∀ i (hi : i < n - 1), w[i]'(by omega) = c' i := fun i hi ↦
      (hc'_pref i (by omega) |>.trans (hw_dec_lt i hi)).symm
    have hc'_last : (w[n - 1]'(by omega) : ℕ) ≤ (c' (n - 1) : ℕ) := by
      have : (w'[n - 1]'(by rw [hw'_len]; omega) : ℕ) < (c' (n - 1) : ℕ) := by
        simp_rw [← hr_eq]; exact hc'_r
      omega
    rcases lt_or_eq_of_le hc'_last with hlt_last | heq_last
    · exact lt_asymm hsh_lt (toLex_lt_of_eq_lt (k := n - 1) (fun i hi ↦ by
        rw [hbeta, PiNat.prependWord_apply_of_lt (by omega), hc'_pref_w i hi]) (by
        rw [hbeta, PiNat.prependWord_apply_of_lt (by omega)]; exact hlt_last))
    · have hc'_inf : IsInfiniteSeq c' :=
        (isInfiniteSeq_shift_iterate (k / n * n)).mpr
          (isInfiniteSeq_alphaSeq (Ioo_subset_Ioc_self hq))
      let M := Nat.find (hc'_inf n); have hM := Nat.find_spec (hc'_inf n)
      exact lt_asymm hsh_lt (toLex_lt_of_eq_lt (k := M) (fun i hi ↦ by
        rcases lt_or_ge i n with hin | hin
        · rw [hbeta, PiNat.prependWord_apply_of_lt hin]
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hin) with hi' | rfl
          · exact hc'_pref_w i hi'
          · exact Fin.ext heq_last
        · rw [hbeta, PiNat.prependWord_apply_of_le hin]
          by_contra! hne; exact Nat.find_min (hc'_inf n) hi ⟨hin, hne.symm⟩) (by
        rw [hbeta, PiNat.prependWord_apply_of_le hM.1]; exact Fin.pos_of_ne_zero hM.2))

/-- If `alphaSeq m q` (`q ∈ (1, m + 1)`) has minimal period `p ≥ 1`, then
`betaSeq m q = wordInc (α_0 ... α_{p-1}) 0^∞`. -/
theorem betaSeq_of_minimal_periodic_alphaSeq {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1))
    {p : ℕ} (hp : 0 < p) (hper : Function.Periodic (alphaSeq m q) p)
    (hmin : ∀ i : ℕ, 0 < i → i < p → PiNat.shift^[i] (alphaSeq m q) ≠ alphaSeq m q) :
    betaSeq m q = PiNat.prependWord
      (wordInc (List.ofFn fun i : Fin p ↦ alphaSeq m q i)) fun _ ↦ 0 := by
  have hlast_lt : alphaSeq m q (p - 1) < Fin.last m := by
    by_contra! hge
    have hlast : alphaSeq m q (p - 1) = Fin.last m := le_antisymm (Fin.le_last _) hge
    have hall : ∀ j : ℕ, alphaSeq m q j = Fin.last m := fun j ↦ by
      induction j using Nat.strong_induction_on with | _ j ih =>
        have hsh := shift_iterate_alphaSeq_le (Ioo_subset_Ioc_self hq) (p - 1)
        by_contra hne; have hlt : alphaSeq m q j < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hne
        have hpref : ∀ i < j, alphaSeq m q i = PiNat.shift^[p - 1] (alphaSeq m q) i := fun i hi ↦ by
          rw [PiNat.shift_iterate_apply]; rcases i with _ | i
          · rw [zero_add, hlast, ih 0 hi]
          · rw [show i + 1 + (p - 1) = i + p by omega, hper i, ih i (by omega), ih (i + 1) hi]
        exact not_lt_of_ge hsh (toLex_lt_of_eq_lt hpref (by
          rw [PiNat.shift_iterate_apply]; rcases j with _ | j
          · rw [zero_add, hlast]; exact hlt
          · rw [show j + 1 + (p - 1) = j + p by omega, hper j, ih j (by omega)]; exact hlt))
    have hev := qEval_alphaSeq (Ioo_subset_Ioc_self hq)
    rw [show alphaSeq m q = fun _ ↦ Fin.last m from funext hall, qEval_const_last hq.1] at hev
    have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq.1).ne'
    have hq_eq : q = (m : ℝ) + 1 := by field_simp at hev; linarith
    linarith [hq.2]
  set w0 : List (Fin (m + 1)) := List.ofFn fun i : Fin p ↦ alphaSeq m q i
  set w := wordInc w0
  have hw0_len : w0.length = p := by simp [w0]
  have hw0_ne : w0 ≠ [] := List.ne_nil_of_length_pos (hw0_len ▸ hp)
  have hw0_last : w0.getLast hw0_ne = alphaSeq m q (p - 1) := by
    rw [List.getLast_eq_getElem]; simp [w0]
  have hw_len : w.length = p := by simp [w, wordInc_length, w0]
  have hw_ne : w ≠ [] := wordInc_ne_nil hw0_ne
  have hw_last_gt : 0 < w.getLast hw_ne := by
    rw [Fin.lt_def, Fin.val_zero, wordInc_getLast_val hw0_ne (hw0_last ▸ hlast_lt)]
    exact Nat.succ_pos _
  have hdec_w : wordDec w = w0 := wordDec_wordInc hw0_ne (hw0_last ▸ hlast_lt)
  have hv_eval : qEval m q (PiNat.prependWord w fun _ ↦ 0) = 1 := by
    have hα_eval := qEval_alphaSeq (Ioo_subset_Ioc_self hq)
    rw [qEval_periodic_eq_of_prefix hp hq.1 hper w0 hw0_len (fun i ↦ by simp [w0])] at hα_eval
    have hpow : q ^ p - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq.1 hp.ne').ne'
    have hpow0 : q ^ p ≠ 0 := pow_ne_zero p (zero_lt_one.trans hq.1).ne'
    have hw0_ev : qEval m q (PiNat.prependWord w0 fun _ ↦ 0) = 1 - 1 / q ^ p := by
      have := congrArg ((q ^ p - 1) / q ^ p * ·) hα_eval; field_simp at this ⊢; linarith
    have hdiff := qEval_prependWord_wordDec hq.1 hw_ne hw_last_gt
    rw [hdec_w, hw_len, hw0_ev] at hdiff; linarith
  set v := PiNat.prependWord w fun _ ↦ 0
  refine (toLex.injective (le_antisymm
    (greedySeq_eq_max (Ioo_subset_Ioc_self hq) hv_eval) ?_)).symm
  by_contra! hgt; obtain ⟨k, hkeq, hkgt⟩ := lex_lt_elim hgt
  rcases le_or_gt p k with hpk | hkp
  · have hv_lt : qEval m q v < qEval m q (betaSeq m q) := qEval_lt_of_le_of_lt hq.1 (fun i ↦ by
      rcases lt_trichotomy i k with hik | rfl | hik
      · exact (hkeq i hik).le
      · exact hkgt.le
      · dsimp [v]; rw [PiNat.prependWord_apply_of_le (by rw [hw_len]; omega)]; exact Fin.zero_le _)
      hkgt
    rw [hv_eval, qEval_betaSeq (Ioo_subset_Ioc_self hq)] at hv_lt; exact lt_irrefl _ hv_lt
  · have hw_pref : ∀ i (hi : i < p - 1), w[i]'(by rw [hw_len]; omega) = alphaSeq m q i :=
      fun i hi ↦ (wordInc_getElem_of_lt (by simp [w0]; omega)).trans (by simp [w0])
    have hw_last : (w[p - 1]'(by rw [hw_len]; omega) : ℕ) = (alphaSeq m q (p - 1) : ℕ) + 1 := by
      have hlv := wordInc_getLast_val hw0_ne (hw0_last ▸ hlast_lt)
      simp only [List.getLast_eq_getElem] at hlv
      have hw0p : (w0[w0.length - 1]'(by simp [w0]; omega) : ℕ) = (alphaSeq m q (p - 1) : ℕ) := by
        simp [w0]
      simpa [w, hw_len, hw0p] using hlv
    have hα_k_eq : ∀ i < k, alphaSeq m q i = betaSeq m q i := fun i hi ↦ by
      dsimp [betaSeq]; rw [← hkeq i hi]; dsimp [v]
      rw [PiNat.prependWord_apply_of_lt (by rw [hw_len]; omega)]; exact (hw_pref i (by omega)).symm
    have hvk : (v k : ℕ) < (betaSeq m q k : ℕ) := hkgt
    dsimp [v] at hvk; rw [PiNat.prependWord_apply_of_lt (by rw [hw_len]; exact hkp)] at hvk
    have hdiff := qEval_shift_sub_of_pref_eq hq.1 hα_k_eq
    rw [qEval_alphaSeq (Ioo_subset_Ioc_self hq), qEval_betaSeq (Ioo_subset_Ioc_self hq),
      sub_self, mul_zero, zero_add] at hdiff
    have hqrem_le : qEval m q (PiNat.shift^[k + 1] (alphaSeq m q)) ≤ 1 := by
      rw [alphaSeq_def, qEval_shift_iterate_quasiGreedySeq (Ioo_subset_Ioc_self hq)
        ⟨zero_lt_one, (one_mem_qInterval (Ioo_subset_Ioc_self hq)).2⟩ (k + 1)]
      exact quasiGreedyRem_one_le_one (Ioo_subset_Ioc_self hq) (k + 1)
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hkp) with hlt | rfl
    · rw [hw_pref k hlt] at hvk; change (alphaSeq m q k : ℕ) < (betaSeq m q k : ℕ) at hvk
      have hdiff_ge : (1 : ℝ) ≤ (betaSeq m q k : ℝ) - (alphaSeq m q k : ℝ) := by
        have : (alphaSeq m q k : ℝ) + 1 ≤ betaSeq m q k := by exact_mod_cast hvk
        linarith
      have hnn := qEval_nonneg hq.1 (PiNat.shift^[k + 1] (betaSeq m q))
      have hsh_tail0 : PiNat.shift^[k + 1] (betaSeq m q) = fun _ ↦ 0 :=
        (qEval_eq_zero_iff hq.1).mp (by linarith)
      have hbk_eq : (betaSeq m q k : ℕ) = (alphaSeq m q k : ℕ) + 1 := by
        have hle_r : ((betaSeq m q k : ℕ) : ℝ) ≤ ((alphaSeq m q k : ℕ) + 1 : ℕ) := by
          push_cast; linarith
        have hle_n : (betaSeq m q k : ℕ) ≤ (alphaSeq m q k : ℕ) + 1 := by exact_mod_cast hle_r
        omega
      have hαk_lt : alphaSeq m q k < Fin.last m := by
        rw [Fin.lt_def, Fin.val_last]; have := (betaSeq m q k).isLt; omega
      let u0 := List.ofFn fun i : Fin (k + 1) ↦ alphaSeq m q i
      let u' := wordInc u0
      have hu0_ne : u0 ≠ [] := List.ne_nil_of_length_pos (by simp [u0])
      have hu0_last : u0.getLast hu0_ne = alphaSeq m q k := by
        rw [List.getLast_eq_getElem]
        simp only [u0, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
      have hu'_len : u'.length = k + 1 := by simp only [u', wordInc_length, u0, List.length_ofFn]
      have hu'_ne : u' ≠ [] := wordInc_ne_nil hu0_ne
      have hu'_last : 0 < u'.getLast hu'_ne := by
        rw [Fin.lt_def, Fin.val_zero, wordInc_getLast_val hu0_ne (hu0_last ▸ hαk_lt)]
        exact Nat.succ_pos _
      have hβ_eq_u' : betaSeq m q = PiNat.prependWord u' fun _ ↦ 0 := by
        ext i : 1; rcases lt_or_ge i (k + 1) with hi | hi
        · rw [PiNat.prependWord_apply_of_lt (by omega)]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
          · have h1 : u'[i]'(by omega) = alphaSeq m q i :=
              (wordInc_getElem_of_lt (by simp only [u0, List.length_ofFn]; omega)).trans
                (by dsimp only [u0]; rw [List.getElem_ofFn])
            exact (hα_k_eq i hi').symm.trans h1.symm
          · have hlv := wordInc_getLast_val hu0_ne (hu0_last ▸ hαk_lt)
            simp only [List.getLast_eq_getElem] at hlv
            have hu0i : (u0[u0.length - 1]'(by simp [u0]) : ℕ) = (alphaSeq m q i : ℕ) := by
              simp only [u0, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
            have hu'i : (u'[i]'(by omega) : ℕ) = (alphaSeq m q i : ℕ) + 1 := by
              simpa [u', hu'_len, hu0i] using hlv
            exact Fin.ext (by omega)
        · rw [PiNat.prependWord_apply_of_le (by omega)]
          have hsi := congrFun hsh_tail0 (i - (k + 1))
          rwa [PiNat.shift_iterate_apply, show i - (k + 1) + (k + 1) = i by omega] at hsi
      have hα_per := alphaSeq_of_betaSeq_prependWord hq hu'_ne hu'_last hβ_eq_u'
      refine hmin (k + 1) (Nat.succ_pos k) (by omega) ?_
      ext i : 1; rw [PiNat.shift_iterate_apply, hα_per]
      have hmod : (i + (k + 1)) % u'.length = i % u'.length := by
        rw [hu'_len, Nat.add_mod_right]
      simp only [hmod]
    · rw [hw_last] at hvk; change (alphaSeq m q (p - 1) : ℕ) + 1 < (betaSeq m q (p - 1) : ℕ) at hvk
      have hdiff_ge : (2 : ℝ) ≤ (betaSeq m q (p - 1) : ℝ) - (alphaSeq m q (p - 1) : ℝ) := by
        have : (alphaSeq m q (p - 1) : ℝ) + 2 ≤ betaSeq m q (p - 1) := by
          exact_mod_cast (by omega : (alphaSeq m q (p - 1) : ℕ) + 2 ≤ betaSeq m q (p - 1))
        linarith
      linarith [qEval_nonneg hq.1 (PiNat.shift^[p - 1 + 1] (betaSeq m q))]

end Extremality

/-! ### Shift-domination principle, Parry--Baiocchi--Komornik bijections, and continuity -/

section Parry

variable {m : ℕ}

/-- Strict base-monotonicity: for a nonzero sequence `c`, `qEval m q c < qEval m p c` when
`1 < p < q`. -/
theorem qEval_lt_of_base_lt {c : ℕ → Fin (m + 1)} (hc : c ≠ fun _ ↦ 0) {p q : ℝ}
    (hp : 1 < p) (hpq : p < q) : qEval m q c < qEval m p c := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
  exact (summable_qEval (hp.trans hpq) c).tsum_lt_tsum (i := k)
    (fun i ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans hp) _)
      (pow_le_pow_left₀ (zero_lt_one.trans hp).le hpq.le _))
    (div_lt_div_of_pos_left (Nat.cast_pos.mpr (Fin.pos_of_ne_zero hk))
      (pow_pos (zero_lt_one.trans hp) _)
      (pow_lt_pow_left₀ hpq (zero_lt_one.trans hp).le (by omega)))
    (summable_qEval hp c)

private lemma shift_dom_step {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)}
    (hb : qEval m q b = 1) (halt : toLex a < toLex b) :
    let n := PiNat.firstDiff a b
    qEval m q (PiNat.shift^[n + 1] a) - 1 =
      q ^ (n + 1) * (qEval m q a - 1) + ((b n : ℝ) - (a n : ℝ) - 1) +
        qEval m q (PiNat.shift^[n + 1] b) ∧
    (0 : ℝ) ≤ (b n : ℝ) - (a n : ℝ) - 1 := by
  intro n; have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ halt
  have hlt_n : a n < b n := by
    by_contra! hge; obtain ⟨j, hj, hjlt⟩ := lex_lt_elim halt
    rcases lt_trichotomy j n with hj' | rfl | hj'
    · rw [PiNat.apply_eq_of_lt_firstDiff hj'] at hjlt; exact hjlt.false
    · exact (lt_of_lt_of_le hjlt hge).false
    · exact PiNat.apply_firstDiff_ne hne (hj _ hj')
  have hdiff := qEval_shift_sub_of_pref_eq hq (a := a) (b := b) (k := n)
    fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi
  rw [hb] at hdiff
  have hbd : (1 : ℝ) ≤ (b n : ℝ) - (a n : ℝ) := by
    have : (a n : ℝ) + 1 ≤ (b n : ℝ) := by exact_mod_cast hlt_n
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Shift-domination upper bound: if `qEval m q b = 1` and `σ^j a ≤ b` for all `j`, then
`qEval m q a ≤ 1`. -/
theorem shift_domination_le {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)} (hb : qEval m q b = 1)
    (hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] a) ≤ toLex b) : qEval m q a ≤ 1 := by
  by_contra! hgt; set δ : ℝ := qEval m q a - 1; have hδ : 0 < δ := sub_pos.mpr hgt
  have hstep : ∀ r : ℕ, ∃ k ≥ r, q ^ k * δ ≤ qEval m q (PiNat.shift^[k] a) - 1 := fun r ↦ by
    induction r with | zero => exact ⟨0, le_rfl, by simp [δ]⟩ | succ r ih =>
      obtain ⟨k, hkr, hk⟩ := ih
      have hgt_k : 1 < qEval m q (PiNat.shift^[k] a) := by
        have : 0 < q ^ k * δ := mul_pos (pow_pos (zero_lt_one.trans hq) k) hδ; linarith
      have hlt_k : toLex (PiNat.shift^[k] a) < toLex b :=
        lt_of_le_of_ne (hsh k) fun heq ↦ by
          have : qEval m q (PiNat.shift^[k] a) = qEval m q b :=
            congrArg (qEval m q) (toLex.injective heq)
          rw [hb] at this; linarith
      obtain ⟨heq_s, _⟩ := shift_dom_step hq hb hlt_k
      set n := PiNat.firstDiff (PiNat.shift^[k] a) b
      have hb_nn := qEval_nonneg hq (PiNat.shift^[n + 1] b)
      rw [← Function.iterate_add_apply, Nat.add_comm (n + 1) k] at heq_s
      refine ⟨k + (n + 1), by omega, ?_⟩; rw [pow_add, mul_assoc]
      have h1 := mul_le_mul_of_nonneg_left hk (pow_pos (zero_lt_one.trans hq) (n + 1)).le
      linarith
  have hlim : Tendsto (fun k : ℕ ↦ q ^ k * δ) atTop atTop :=
    Tendsto.atTop_mul_const hδ (tendsto_pow_atTop_atTop_of_one_lt hq)
  obtain ⟨K, hK⟩ := (hlim.eventually_gt_atTop ((m : ℝ) / (q - 1) - 1)).exists
  obtain ⟨k, hKk, hk_bd⟩ := hstep K
  have hpow_le : q ^ K * δ ≤ q ^ k * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hKk) hδ.le
  linarith [qEval_le hq (PiNat.shift^[k] a)]

/-- Shift-domination equality rigidity: if `qEval m q b = 1`, `σ^j a < b` for all `j`, and
`qEval m q a = 1`, then `b` is finite and `a` is purely periodic and infinite. -/
theorem shift_domination_eq_one {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)}
    (hb : qEval m q b = 1) (hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] a) < toLex b)
    (ha : qEval m q a = 1) :
    IsFiniteSeq b ∧ ∃ p ≥ 1, Function.Periodic a p ∧ IsInfiniteSeq a := by
  have step_eq : ∀ x : ℕ → Fin (m + 1), (∀ j, toLex (PiNat.shift^[j] x) < toLex b) →
      qEval m q x = 1 → let n := PiNat.firstDiff x b
      (∀ i < n, x i = b i) ∧ (x n : ℕ) + 1 = (b n : ℕ) ∧
        (∀ i ≥ n + 1, b i = 0) ∧ qEval m q (PiNat.shift^[n + 1] x) = 1 := by
    intro x hsh_x hx1 n
    obtain ⟨heq_s, _⟩ := shift_dom_step hq hb (by simpa using hsh_x 0)
    have hle1 := shift_domination_le hq hb fun j ↦ by
      rw [← Function.iterate_add_apply]; exact (hsh_x (j + (n + 1))).le
    have hb_nn := qEval_nonneg hq (PiNat.shift^[n + 1] b)
    rw [hx1, sub_self, mul_zero, zero_add] at heq_s
    have hbn_nat : (x n : ℕ) + 1 = (b n : ℕ) := by
      have : (x n : ℝ) + 1 = (b n : ℝ) := by linarith
      exact_mod_cast this
    have hb_zero_seq : PiNat.shift^[n + 1] b = fun _ ↦ 0 := (qEval_eq_zero_iff hq).mp (by linarith)
    refine ⟨fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi, hbn_nat, fun i hi ↦ ?_, by linarith⟩
    have hsi := congrFun hb_zero_seq (i - (n + 1))
    rwa [PiNat.shift_iterate_apply, show i - (n + 1) + (n + 1) = i by omega] at hsi
  obtain ⟨hpref, hxn, hbfin, _⟩ := step_eq a hsh ha
  set n := PiNat.firstDiff a b
  have hbn_pos : 0 < (b n : ℕ) := by change (a n : ℕ) + 1 = (b n : ℕ) at hxn; omega
  have hfd_eq : ∀ x : ℕ → Fin (m + 1), (∀ j, toLex (PiNat.shift^[j] x) < toLex b) →
      qEval m q x = 1 → PiNat.firstDiff x b = n := fun x hsh_x hx1 ↦ by
    obtain ⟨_, hxn', hbfin', _⟩ := step_eq x hsh_x hx1
    rcases lt_trichotomy (PiNat.firstDiff x b) n with hlt | heq | hgt
    · have h0 : (b n : ℕ) = 0 := congrArg Fin.val (hbfin' n hlt); omega
    · exact heq
    · have h0 := hbfin (PiNat.firstDiff x b) hgt
      have : (x (PiNat.firstDiff x b) : ℕ) + 1 = (b (PiNat.firstDiff x b) : ℕ) := hxn'
      rw [h0] at this; simp at this
  have hstep_r : ∀ r : ℕ, (∀ i < n + 1, (PiNat.shift^[r * (n + 1)] a) i = a i) ∧
      qEval m q (PiNat.shift^[r * (n + 1)] a) = 1 := fun r ↦ by
    induction r with
    | zero => exact ⟨fun _ _ ↦ by simp, by simpa using ha⟩
    | succ r ih =>
      have hsh_r : ∀ j, toLex (PiNat.shift^[j] (PiNat.shift^[r * (n + 1)] a)) < toLex b :=
        fun j ↦ by rw [← Function.iterate_add_apply]; exact hsh _
      have h_next' : qEval m q (PiNat.shift^[(r + 1) * (n + 1)] a) = 1 := by
        have hst := (step_eq _ hsh_r ih.2).2.2.2
        rwa [hfd_eq _ hsh_r ih.2, ← Function.iterate_add_apply, Nat.add_comm (n + 1),
          ← Nat.succ_mul] at hst
      have hsh_s : ∀ j, toLex (PiNat.shift^[j] (PiNat.shift^[(r + 1) * (n + 1)] a)) < toLex b :=
        fun j ↦ by rw [← Function.iterate_add_apply]; exact hsh _
      obtain ⟨hp_s, hxn_s, _⟩ := step_eq _ hsh_s h_next'
      rw [hfd_eq _ hsh_s h_next'] at hp_s hxn_s
      refine ⟨fun i hi ↦ ?_, h_next'⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi_lt | rfl
      · exact (hp_s i hi_lt).trans (hpref i hi_lt).symm
      · have h1 : ((PiNat.shift^[(r + 1) * (n + 1)] a) n : ℕ) + 1 = (b n : ℕ) := hxn_s
        change (a n : ℕ) + 1 = (b n : ℕ) at hxn; exact Fin.ext (by omega)
  have ha_per : Function.Periodic a (n + 1) := fun i ↦ by
    have h1 := (hstep_r (i / (n + 1) + 1)).1 (i % (n + 1)) (Nat.mod_lt i (Nat.succ_pos n))
    have h2 := (hstep_r (i / (n + 1))).1 (i % (n + 1)) (Nat.mod_lt i (Nat.succ_pos n))
    rw [PiNat.shift_iterate_apply] at h1 h2
    have hid1 : i % (n + 1) + (i / (n + 1) + 1) * (n + 1) = i + (n + 1) := by
      have := Nat.div_add_mod i (n + 1); nlinarith
    have hid2 : i % (n + 1) + (i / (n + 1)) * (n + 1) = i := Nat.mod_add_div' i (n + 1)
    rw [hid1] at h1; rw [hid2] at h2; exact h1.trans h2.symm
  have ha_inf : IsInfiniteSeq a := by
    have ha_ne0 : a ≠ fun _ ↦ 0 := fun hz ↦ by
      rw [hz, qEval_const_zero] at ha; exact zero_ne_one ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha_ne0
    intro N; refine ⟨N * (n + 1) + j % (n + 1),
      (Nat.le_mul_of_pos_right N (Nat.succ_pos n)).trans (Nat.le_add_right _ _), ?_⟩
    have hm1 := (hstep_r N).1 (j % (n + 1)) (Nat.mod_lt j (Nat.succ_pos n))
    have hm2 := (hstep_r (j / (n + 1))).1 (j % (n + 1)) (Nat.mod_lt j (Nat.succ_pos n))
    rw [PiNat.shift_iterate_apply, Nat.add_comm (j % (n + 1))] at hm1
    rw [PiNat.shift_iterate_apply, show j % (n + 1) + j / (n + 1) * (n + 1) = j from by
      have := Nat.div_add_mod j (n + 1); linarith] at hm2
    rw [hm1.trans hm2.symm]; exact hj
  exact ⟨⟨n + 1, hbfin⟩, n + 1, Nat.succ_pos n, ha_per, ha_inf⟩

/-- Strict lexicographic monotonicity of `alphaSeq m` on `(1, m + 1]`. -/
theorem alphaSeq_strictMonoOn :
    StrictMonoOn (fun q ↦ toLex (alphaSeq m q)) (Set.Ioc 1 ((m : ℝ) + 1)) := by
  intro p hp q hq hpq
  have hnz : alphaSeq m p ≠ fun _ ↦ 0 := fun hz ↦ by
    obtain ⟨k, _, hk⟩ := isInfiniteSeq_alphaSeq hp 0; exact hk (congrFun hz k)
  have hlt1 : qEval m q (alphaSeq m p) < 1 :=
    (qEval_lt_of_base_lt hnz hp.1 hpq).trans_eq (qEval_alphaSeq hp)
  have hpos : 0 < qEval m q (alphaSeq m p) :=
    (qEval_nonneg hq.1 _).lt_of_ne' fun h ↦ hnz ((qEval_eq_zero_iff hq.1).mp h)
  exact lt_of_le_of_lt (α := Lex (ℕ → Fin (m + 1)))
    (quasiGreedySeq_eq_max hq ⟨hpos, qEval_le hq.1 _⟩ (isInfiniteSeq_alphaSeq hp) rfl)
    (quasiGreedySeq_strictMono hq ⟨hpos, qEval_le hq.1 _⟩
      ⟨zero_lt_one, (one_mem_qInterval hq).2⟩ hlt1)

/-- Strict lexicographic monotonicity of `betaSeq m` on `(1, m + 1]`. -/
theorem betaSeq_strictMonoOn :
    StrictMonoOn (fun q ↦ toLex (betaSeq m q)) (Set.Ioc 1 ((m : ℝ) + 1)) := by
  intro p hp q hq hpq
  have hm1 : 1 ≤ m := by
    by_contra! hm0; obtain rfl : m = 0 := by omega
    norm_num at hp
  have hnz : betaSeq m p ≠ fun _ ↦ 0 := fun hz ↦ by
    have hfl : 1 ≤ ⌊p⌋₊ := Nat.floor_pos.mpr hp.1.le
    have : (betaSeq m p 0 : ℕ) = 0 := congrArg Fin.val (congrFun hz 0)
    simp only [betaSeq, greedySeq, greedyRem_zero, mul_one] at this; omega
  have hlt1 : qEval m q (betaSeq m p) < 1 :=
    (qEval_lt_of_base_lt hnz hp.1 hpq).trans_eq (qEval_betaSeq hp)
  exact lt_of_le_of_lt (α := Lex (ℕ → Fin (m + 1))) (greedySeq_eq_max hq rfl)
    (greedySeq_strictMono hq (qEval_mem_qInterval hq.1 _) (one_mem_qInterval hq) hlt1)

private lemma exists_gt_one_qEval_gt_one (hm : 0 < m) {c : ℕ → Fin (m + 1)} (hc0 : 1 ≤ (c 0 : ℕ))
    {k : ℕ} (hk1 : 1 ≤ k) (hknz : c k ≠ 0) :
    ∃ r ∈ Set.Ioo 1 ((m : ℝ) + 1), 1 < qEval m r c := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (c 0 : ℝ) / t ^ 1 + (c k : ℝ) / t ^ (k + 1)) 1 := by
    fun_prop (disch := positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let r : ℝ := min (1 + δ / 2) (1 + (m : ℝ) / 2); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr1 : 1 < r := lt_min (by linarith) (by linarith)
  have hr_dist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
    linarith [min_le_left (1 + δ / 2) (1 + (m : ℝ) / 2)]
  have hge2 : (2 : ℝ) ≤ (c 0 : ℝ) + (c k : ℝ) := by
    have := Fin.pos_of_ne_zero hknz; exact_mod_cast (by omega : 2 ≤ (c 0 : ℕ) + (c k : ℕ))
  have hval := (abs_lt.mp (by simpa [Real.dist_eq] using hclose hr_dist)).1
  have hle_sum : (c 0 : ℝ) / r ^ 1 + (c k : ℝ) / r ^ (k + 1) ≤ qEval m r c := by
    calc (c 0 : ℝ) / r ^ 1 + (c k : ℝ) / r ^ (k + 1) =
          ∑ i ∈ ({0, k} : Finset ℕ), (c i : ℝ) / r ^ (i + 1) := by rw [Finset.sum_pair (by omega)]
      _ ≤ qEval m r c := (summable_qEval hr1 c).sum_le_tsum {0, k} fun _ _ ↦
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_lt_one.trans hr1).le _)
  simp only [pow_one] at hval hle_sum
  exact ⟨r, ⟨hr1, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, by linarith⟩

/-- Parry characterization of `alphaSeq`: `q ↦ alphaSeq m q` is a bijection from `(1, m + 1]`
onto infinite sequences `a` satisfying `σ^n a ≤ a` for all `n`. -/
theorem exists_alphaSeq_eq (hm : 0 < m) {a : ℕ → Fin (m + 1)} (ha_inf : IsInfiniteSeq a)
    (hsh : ∀ n : ℕ, toLex (PiNat.shift^[n] a) ≤ toLex a) :
    ∃! q : ℝ, q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ alphaSeq m q = a := by
  have ha0 : a 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨k, _, hk⟩ := ha_inf 0
    exact not_le_of_gt (toLex_lt_of_eq_lt (k := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (by rw [h0, PiNat.shift_iterate_apply, zero_add]; exact Fin.pos_of_ne_zero hk)) (hsh k)
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_add_of_pos_left hm
  have ha_le : qEval m ((m : ℝ) + 1) a ≤ 1 := by
    have := qEval_le hm1 a
    rwa [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring, div_self (Nat.cast_ne_zero.mpr hm.ne')] at this
  obtain ⟨q, hq, hqa⟩ : ∃ q ∈ Set.Ioc 1 ((m : ℝ) + 1), qEval m q a = 1 := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · exact ⟨(m : ℝ) + 1, ⟨hm1, le_rfl⟩, heq⟩
    · obtain ⟨k, hk1, hk_nz⟩ := ha_inf 1
      obtain ⟨r, hr, hfr⟩ := exists_gt_one_qEval_gt_one hm (Fin.pos_of_ne_zero ha0) hk1 hk_nz
      obtain ⟨q, hq_icc, hfq⟩ := intermediate_value_Icc' hr.2.le
        ((continuousOn_qEval_base a).mono fun _ hx ↦ hr.1.trans_le hx.1) ⟨hlt.le, hfr.le⟩
      exact ⟨q, ⟨lt_of_lt_of_le hr.1 hq_icc.1, hq_icc.2⟩, hfq⟩
  have hα_eq : alphaSeq m q = a := by
    have hle := quasiGreedySeq_eq_max hq ⟨zero_lt_one, (one_mem_qInterval hq).2⟩ ha_inf hqa
    rw [← alphaSeq_def] at hle; refine toLex.injective (le_antisymm ?_ hle)
    by_contra! hgt; obtain ⟨k, hkeq, hkgt⟩ := lex_lt_elim hgt
    have hdiff := qEval_shift_sub_of_pref_eq hq.1 hkeq
    rw [qEval_alphaSeq hq, hqa, sub_self, mul_zero, zero_add] at hdiff
    have htail_a := shift_domination_le hq.1 (a := PiNat.shift^[k + 1] a) hqa fun j ↦ by
      rw [← Function.iterate_add_apply]; exact hsh _
    have hdiff_ge : (1 : ℝ) ≤ (alphaSeq m q k : ℝ) - (a k : ℝ) := by
      have : (a k : ℝ) + 1 ≤ (alphaSeq m q k : ℝ) := by exact_mod_cast hkgt
      linarith
    have htail_α : 0 < qEval m q (PiNat.shift^[k + 1] (alphaSeq m q)) := by
      have h1 := one_mem_qInterval hq
      rw [alphaSeq_def, qEval_shift_iterate_quasiGreedySeq hq ⟨zero_lt_one, h1.2⟩ (k + 1)]
      exact (quasiGreedyRem_mem hq ⟨zero_lt_one, h1.2⟩ (k + 1)).1
    linarith
  refine ⟨q, ⟨hq, hα_eq⟩, fun q' ⟨hq', hqa'⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (alphaSeq_strictMonoOn hq' hq hlt).ne (congrArg toLex (hqa'.trans hα_eq.symm))
  · exact (alphaSeq_strictMonoOn hq hq' hlt).ne (congrArg toLex (hα_eq.trans hqa'.symm))

/-- Baiocchi--Komornik characterization of `betaSeq`: `q ↦ betaSeq m q` is a bijection from
`(1, m + 1)` onto sequences `b` satisfying `1 0^\infty < b` and `σ^n b < b` for all `n ≥ 1`. -/
theorem exists_betaSeq_eq (hm : 0 < m) {b : ℕ → Fin (m + 1)}
    (hb_low : toLex (PiNat.prependWord [(⟨1, Nat.succ_lt_succ hm⟩ : Fin (m + 1))] fun _ ↦ 0) <
      toLex b)
    (hsh : ∀ n : ℕ, 1 ≤ n → toLex (PiNat.shift^[n] b) < toLex b) :
    ∃! q : ℝ, q ∈ Set.Ioo 1 ((m : ℝ) + 1) ∧ betaSeq m q = b := by
  set d1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  set oneSeq := PiNat.prependWord [d1] fun _ ↦ 0
  have h0_one : oneSeq 0 = d1 := PiNat.prependWord_apply_of_lt (by simp)
  have hb_ne_last : b ≠ fun _ ↦ Fin.last m := fun heq ↦ by
    have h1 := hsh 1 le_rfl; rw [heq] at h1
    have hfix : PiNat.shift^[1] (fun _ : ℕ ↦ Fin.last m) = fun _ ↦ Fin.last m := rfl
    rw [hfix] at h1; exact lt_irrefl _ h1
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_add_of_pos_left hm
  have hup_lt : qEval m ((m : ℝ) + 1) b < 1 := by
    have hle := qEval_le hm1 b; have hm_ne : ((m : ℝ) + 1 - 1) = (m : ℝ) := by ring
    rw [hm_ne, div_self (Nat.cast_ne_zero.mpr hm.ne')] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hb_ne_last ((qEval_eq_upper_iff hm1).mp ?_)
    rwa [hm_ne, div_self (Nat.cast_ne_zero.mpr hm.ne')]
  have hb0_ge : 1 ≤ (b 0 : ℕ) := by
    by_contra! hlt0; obtain ⟨k, hk, hklt⟩ := lex_lt_elim hb_low
    rcases k with _ | k
    · rw [h0_one] at hklt; have : (d1 : ℕ) = 1 := rfl; have := Fin.lt_def.mp hklt; omega
    · have h0 := hk 0 (Nat.zero_lt_succ k); rw [h0_one] at h0
      have : (d1 : ℕ) = (b 0 : ℕ) := congrArg Fin.val h0; have : (d1 : ℕ) = 1 := rfl; omega
  have hlim : ∃ r ∈ Set.Ioo 1 ((m : ℝ) + 1), 1 < qEval m r b := by
    rcases lt_or_eq_of_le hb0_ge with hge2 | heq1
    · let r : ℝ := 1 + min (1 / 2) ((m : ℝ) / 2); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hr1 : 1 < r := by
        dsimp [r]
        linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < (m : ℝ) / 2)]
      have hterm : (2 : ℝ) / r ≤ qEval m r b :=
        (div_le_div_of_nonneg_right (show (2 : ℝ) ≤ (b 0 : ℝ) from by exact_mod_cast hge2)
          (zero_lt_one.trans hr1).le).trans
          (by simpa [qEval_def, pow_one] using (summable_qEval hr1 b).le_tsum 0 fun _ _ ↦
            div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_lt_one.trans hr1).le _))
      have hr_lt2 : r < 2 := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) ((m : ℝ) / 2)]
      exact ⟨r, ⟨hr1, by dsimp [r]; linarith [min_le_right (1 / 2 : ℝ) ((m : ℝ) / 2)]⟩,
        lt_of_lt_of_le ((one_lt_div (zero_lt_one.trans hr1)).mpr hr_lt2) hterm⟩
    · obtain ⟨k, _, hklt⟩ := lex_lt_elim hb_low
      rcases k with _ | k
      · rw [h0_one] at hklt; have : (d1 : ℕ) = 1 := rfl; have := Fin.lt_def.mp hklt; omega
      · have hknz : b (k + 1) ≠ 0 := by
          have hk0 : oneSeq (k + 1) = 0 := PiNat.prependWord_apply_of_le (by simp)
          rw [hk0] at hklt; exact Fin.ne_of_val_ne (Fin.lt_def.mp hklt).ne'
        exact exists_gt_one_qEval_gt_one hm hb0_ge (Nat.le_add_left 1 k) hknz
  obtain ⟨r, hr, hfr⟩ := hlim
  obtain ⟨q, hq_icc, hfq⟩ := intermediate_value_Icc' hr.2.le
    ((continuousOn_qEval_base b).mono fun _ hx ↦ hr.1.trans_le hx.1) ⟨hup_lt.le, hfr.le⟩
  change qEval m q b = 1 at hfq
  have hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1) := ⟨lt_of_lt_of_le hr.1 hq_icc.1,
    lt_of_le_of_ne hq_icc.2 fun hqm ↦ by rw [hqm] at hfq; linarith⟩
  have hβ_eq : betaSeq m q = b := by
    refine toLex.injective (le_antisymm ?_ (greedySeq_eq_max (Ioo_subset_Ioc_self hq) hfq))
    by_contra! hlt; obtain ⟨k, hkeq, hklt⟩ := lex_lt_elim hlt
    have hdiff := qEval_shift_sub_of_pref_eq hq.1 hkeq
    rw [hfq, qEval_betaSeq (Ioo_subset_Ioc_self hq), sub_self, mul_zero, zero_add] at hdiff
    have hdiff_ge : (1 : ℝ) ≤ (betaSeq m q k : ℝ) - (b k : ℝ) := by
      have : (b k : ℝ) + 1 ≤ (betaSeq m q k : ℝ) := by exact_mod_cast hklt
      linarith
    have hge1 : (1 : ℝ) ≤ qEval m q (PiNat.shift^[k + 1] b) := by
      linarith [qEval_nonneg hq.1 (PiNat.shift^[k + 1] (betaSeq m q))]
    have hsh_tail : ∀ j : ℕ, toLex (PiNat.shift^[j] (PiNat.shift^[k + 1] b)) < toLex b :=
      fun j ↦ by rw [← Function.iterate_add_apply]; exact hsh _ (by omega)
    have hle1 := shift_domination_le hq.1 hfq fun j ↦ (hsh_tail j).le
    obtain ⟨hfin_b, _, _, _, hinf_sh⟩ :=
      shift_domination_eq_one hq.1 hfq hsh_tail (le_antisymm hle1 hge1)
    exact not_isInfiniteSeq_iff_isFiniteSeq.mpr hfin_b
      ((isInfiniteSeq_shift_iterate (k + 1)).mp hinf_sh)
  refine ⟨q, ⟨hq, hβ_eq⟩, fun q' ⟨hq', hqb'⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (betaSeq_strictMonoOn (Ioo_subset_Ioc_self hq') (Ioo_subset_Ioc_self hq) hlt).ne
      (congrArg toLex (hqb'.trans hβ_eq.symm))
  · exact (betaSeq_strictMonoOn (Ioo_subset_Ioc_self hq) (Ioo_subset_Ioc_self hq') hlt).ne
      (congrArg toLex (hβ_eq.trans hqb'.symm))

private lemma exists_left_limit_of_strictMonoOn {f : ℝ → ℕ → Fin (m + 1)}
    (hf : StrictMonoOn (fun q ↦ toLex (f q)) (Set.Ioc 1 ((m : ℝ) + 1)))
    {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    ∃ a : ℕ → Fin (m + 1), Tendsto f (𝓝[<] q) (𝓝 a) ∧
      ∀ k : ℕ, ∃ r₀ ∈ Set.Ioo 1 q, ∀ p ∈ Set.Ico r₀ q, ∀ i < k, f p i = a i := by
  classical
  have hrec : ∀ k : ℕ, ∃ p₀ ∈ Set.Ioo 1 q, ∀ p ∈ Set.Ico p₀ q, ∀ i < k, f p i = f p₀ i := fun k ↦ by
    induction k with
    | zero => exact ⟨(1 + q) / 2, ⟨by linarith [hq.1], by linarith [hq.1]⟩,
        fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨p₀, hp₀, hw⟩ := ih
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun d ↦ ∃ p ∈ Set.Ico p₀ q, f p k = d
      have hne : S.Nonempty :=
        ⟨f p₀ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀, ⟨le_rfl, hp₀.2⟩, rfl⟩⟩
      let dmax := S.max' hne
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := (Finset.mem_filter.mp (S.max'_mem hne)).2
      refine ⟨p₁, ⟨lt_of_lt_of_le hp₀.1 hp₁.1, hp₁.2⟩, fun p hp i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact (hw p ⟨hp₁.1.trans hp.1, hp.2⟩ i hik).trans (hw p₁ hp₁ i hik).symm
      · have hle := S.le_max' (f p i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, ⟨hp₁.1.trans hp.1, hp.2⟩, rfl⟩)
        have hge : dmax ≤ f p i := by
          dsimp only [dmax]; rw [← hp₁_eq]
          rcases eq_or_lt_of_le hp.1 with rfl | hlt; · exact le_rfl
          · have hlex := (hf ⟨lt_of_lt_of_le hp₀.1 hp₁.1, hp₁.2.le.trans hq.2⟩
              ⟨(lt_of_lt_of_le hp₀.1 hp₁.1).trans hlt, hp.2.le.trans hq.2⟩ hlt).le
            by_contra! hlt_k; exact not_le_of_gt (toLex_lt_of_eq_lt (k := i) (fun j hj ↦
              (hw p ⟨hp₁.1.trans hp.1, hp.2⟩ j hj).trans (hw p₁ hp₁ j hj).symm) hlt_k) hlex
        rw [hp₁_eq]; exact le_antisymm hle hge
  choose p₀ hp₀ hstab using hrec
  let a : ℕ → Fin (m + 1) := fun k ↦ f (p₀ (k + 1)) k
  have ha_lim : ∀ k : ℕ, ∃ r₀ ∈ Set.Ioo 1 q, ∀ p ∈ Set.Ico r₀ q, ∀ i < k, f p i = a i := fun k ↦ by
    induction k with
    | zero => exact ⟨(1 + q) / 2, ⟨by linarith [hq.1], by linarith [hq.1]⟩,
        fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨r₀, hr₀, hr⟩ := ih
      refine ⟨max r₀ (p₀ (k + 1)), ⟨lt_of_lt_of_le hr₀.1 (le_max_left _ _),
        max_lt hr₀.2 (hp₀ (k + 1)).2⟩, fun p hp i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact hr p ⟨(le_max_left r₀ _).trans hp.1, hp.2⟩ i hik
      · exact hstab (i + 1) p ⟨(le_max_right r₀ _).trans hp.1, hp.2⟩ i (Nat.lt_succ_self i)
  refine ⟨a, ?_, ha_lim⟩
  rw [tendsto_pi_nhds]; intro i; rw [nhds_discrete, tendsto_pure]
  obtain ⟨r₀, hr₀, hri⟩ := ha_lim (i + 1)
  filter_upwards [Ico_mem_nhdsLT hr₀.2] with p hp; exact hri p hp i (Nat.lt_succ_self i)

private lemma exists_right_limit_of_strictMonoOn {f : ℝ → ℕ → Fin (m + 1)}
    (hf : StrictMonoOn (fun q ↦ toLex (f q)) (Set.Ioc 1 ((m : ℝ) + 1)))
    {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) :
    ∃ b : ℕ → Fin (m + 1), Tendsto f (𝓝[>] q) (𝓝 b) ∧
      ∀ k : ℕ, ∃ r₀ ∈ Set.Ioo q ((m : ℝ) + 1), ∀ p ∈ Set.Ioc q r₀, ∀ i < k, f p i = b i := by
  classical
  have hrec : ∀ k : ℕ, ∃ p₀ ∈ Set.Ioo q ((m : ℝ) + 1), ∀ p ∈ Set.Ioc q p₀, ∀ i < k,
      f p i = f p₀ i := fun k ↦ by
    induction k with
    | zero => exact ⟨(q + ((m : ℝ) + 1)) / 2, ⟨by linarith [hq.2], by linarith [hq.2]⟩,
        fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨p₀, hp₀, hw⟩ := ih
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun d ↦ ∃ p ∈ Set.Ioc q p₀, f p k = d
      have hne : S.Nonempty :=
        ⟨f p₀ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀, ⟨hp₀.1, le_rfl⟩, rfl⟩⟩
      let dmin := S.min' hne
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := (Finset.mem_filter.mp (S.min'_mem hne)).2
      refine ⟨p₁, ⟨hp₁.1, hp₁.2.trans_lt hp₀.2⟩, fun p hp i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact (hw p ⟨hp.1, hp.2.trans hp₁.2⟩ i hik).trans (hw p₁ hp₁ i hik).symm
      · have hge := S.min'_le (f p i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, ⟨hp.1, hp.2.trans hp₁.2⟩, rfl⟩)
        have hle : f p i ≤ dmin := by
          dsimp only [dmin]; rw [← hp₁_eq]
          rcases eq_or_lt_of_le hp.2 with rfl | hlt; · exact le_rfl
          · have hlex := (hf ⟨hq.1.trans hp.1, (hp.2.trans hp₁.2).trans hp₀.2.le⟩
              ⟨hq.1.trans hp₁.1, hp₁.2.trans hp₀.2.le⟩ hlt).le
            by_contra! hlt_k; exact not_le_of_gt (toLex_lt_of_eq_lt (k := i) (fun j hj ↦
              (hw p₁ hp₁ j hj).trans (hw p ⟨hp.1, hp.2.trans hp₁.2⟩ j hj).symm) hlt_k) hlex
        rw [hp₁_eq]; exact le_antisymm hle hge
  choose p₀ hp₀ hstab using hrec
  let b : ℕ → Fin (m + 1) := fun k ↦ f (p₀ (k + 1)) k
  have hb_lim : ∀ k : ℕ, ∃ r₀ ∈ Set.Ioo q ((m : ℝ) + 1), ∀ p ∈ Set.Ioc q r₀, ∀ i < k,
      f p i = b i := fun k ↦ by
    induction k with
    | zero => exact ⟨(q + ((m : ℝ) + 1)) / 2, ⟨by linarith [hq.2], by linarith [hq.2]⟩,
        fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨r₀, hr₀, hr⟩ := ih
      refine ⟨min r₀ (p₀ (k + 1)), ⟨lt_min hr₀.1 (hp₀ (k + 1)).1,
        (min_le_left _ _).trans_lt hr₀.2⟩, fun p hp i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact hr p ⟨hp.1, hp.2.trans (min_le_left _ _)⟩ i hik
      · exact hstab (i + 1) p ⟨hp.1, hp.2.trans (min_le_right _ _)⟩ i (Nat.lt_succ_self i)
  refine ⟨b, ?_, hb_lim⟩
  rw [tendsto_pi_nhds]; intro i; rw [nhds_discrete, tendsto_pure]
  obtain ⟨r₀, hr₀, hri⟩ := hb_lim (i + 1)
  filter_upwards [Ioc_mem_nhdsGT hr₀.1] with p hp; exact hri p hp i (Nat.lt_succ_self i)

private lemma qEval_eq_one_of_tendsto {f : ℝ → ℕ → Fin (m + 1)} {q : ℝ} (hq : 1 < q)
    {F : Filter ℝ} [F.NeBot] {a : ℕ → Fin (m + 1)} (hft : Tendsto f F (𝓝 a))
    (hFq : Tendsto id F (𝓝 q)) (hfin : ∀ᶠ p in F, 1 < p ∧ qEval m p (f p) = 1) :
    qEval m q a = 1 := by
  have hcont := continuousOn_qEval_prod (q, a) ⟨hq, trivial⟩
  have hlim := hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hFq.prodMk_nhds hft) (hfin.mono fun _ h ↦ ⟨h.1, trivial⟩))
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' (hfin.mono fun _ h ↦ h.2.symm)) hlim).symm

/-- Left-continuity of `alphaSeq m` on `(1, m + 1]`. -/
theorem tendsto_alphaSeq_within_Iio (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) :
    Tendsto (alphaSeq m) (𝓝[<] q) (𝓝 (alphaSeq m q)) := by
  obtain ⟨a, ha_tend, ha_lim⟩ := exists_left_limit_of_strictMonoOn alphaSeq_strictMonoOn hq
  have ha_eval : qEval m q a = 1 := qEval_eq_one_of_tendsto hq.1 ha_tend
    (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsLT hq.1) fun _ hp ↦
      ⟨hp.1, qEval_alphaSeq ⟨hp.1, hp.2.le.trans hq.2⟩⟩)
  have ha_inf : IsInfiniteSeq a := by
    by_contra hnot; obtain ⟨N, hN⟩ := isFiniteSeq_iff.mp (not_isInfiniteSeq_iff_isFiniteSeq.mp hnot)
    obtain ⟨r₀, hr₀, hri⟩ := ha_lim N
    have hlt_eval : qEval m r₀ a < qEval m r₀ (alphaSeq m r₀) := by
      have ha_le : ∀ i : ℕ, a i ≤ alphaSeq m r₀ i := fun i ↦ by
        rcases lt_or_ge i N with hi | hi
        · exact (hri r₀ ⟨le_rfl, hr₀.2⟩ i hi).symm.le
        · rw [hN i hi]; exact Fin.zero_le _
      obtain ⟨k, hkN, hk_nz⟩ := isInfiniteSeq_alphaSeq ⟨hr₀.1, hr₀.2.le.trans hq.2⟩ N
      exact qEval_lt_of_le_of_lt hr₀.1 ha_le (by rw [hN k hkN]; exact Fin.pos_of_ne_zero hk_nz)
    rw [qEval_alphaSeq ⟨hr₀.1, hr₀.2.le.trans hq.2⟩] at hlt_eval
    have hle_eval : 1 ≤ qEval m r₀ a := by
      rw [← ha_eval]; refine (summable_qEval hq.1 a).tsum_le_tsum (fun i ↦
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans hr₀.1) _)
          (pow_le_pow_left₀ (zero_lt_one.trans hr₀.1).le hr₀.2.le _)) (summable_qEval hr₀.1 a)
    linarith
  have ha_sh : ∀ n : ℕ, toLex (PiNat.shift^[n] a) ≤ toLex a := fun n ↦ by
    by_contra! hgt; obtain ⟨k, hkeq, hklt⟩ := lex_lt_elim hgt
    obtain ⟨r₀, hr₀, hri⟩ := ha_lim (n + k + 1)
    exact not_le_of_gt (toLex_lt_of_eq_lt (k := k) (fun i hi ↦ by
      rw [hri r₀ ⟨le_rfl, hr₀.2⟩ i (by omega), PiNat.shift_iterate_apply,
        hri r₀ ⟨le_rfl, hr₀.2⟩ (i + n) (by omega)]
      simpa [PiNat.shift_iterate_apply] using hkeq i hi) (by
      rw [hri r₀ ⟨le_rfl, hr₀.2⟩ k (by omega), PiNat.shift_iterate_apply,
        hri r₀ ⟨le_rfl, hr₀.2⟩ (k + n) (by omega)]
      simpa [PiNat.shift_iterate_apply] using hklt))
      (shift_iterate_alphaSeq_le ⟨hr₀.1, hr₀.2.le.trans hq.2⟩ n)
  obtain ⟨q', ⟨hq', hq'a⟩, _⟩ := exists_alphaSeq_eq hm ha_inf ha_sh
  have ha_nz : a ≠ fun _ ↦ 0 := fun hz ↦ by
    obtain ⟨k, _, hk⟩ := ha_inf 0; exact hk (congrFun hz k)
  have hqq' : q' = q := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := qEval_lt_of_base_lt ha_nz hq'.1 hlt
      rw [← hq'a, qEval_alphaSeq hq', hq'a, ha_eval] at h1; exact lt_irrefl _ h1
    · have h1 := qEval_lt_of_base_lt ha_nz hq.1 hlt
      rw [ha_eval, ← hq'a, qEval_alphaSeq hq'] at h1; exact lt_irrefl _ h1
  rwa [← hq'a, hqq'] at ha_tend

/-- Right-continuity of `betaSeq m` on `(1, m + 1)`. -/
theorem tendsto_betaSeq_within_Ioi {q : ℝ} (hq : q ∈ Set.Ioo 1 ((m : ℝ) + 1)) :
    Tendsto (betaSeq m) (𝓝[>] q) (𝓝 (betaSeq m q)) := by
  obtain ⟨b, hb_tend, hb_lim⟩ := exists_right_limit_of_strictMonoOn betaSeq_strictMonoOn hq
  have hb_eval : qEval m q b = 1 := qEval_eq_one_of_tendsto hq.1 hb_tend
    (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsGT hq.2) fun _ hp ↦
      ⟨hq.1.trans hp.1, qEval_betaSeq ⟨hq.1.trans hp.1, hp.2.le⟩⟩)
  have hβ_le : toLex (betaSeq m q) ≤ toLex b := by
    by_contra! hgt; obtain ⟨k, hkeq, hklt⟩ := lex_lt_elim hgt
    obtain ⟨r₀, hr₀, hri⟩ := hb_lim (k + 1)
    exact not_lt_of_gt (betaSeq_strictMonoOn (Ioo_subset_Ioc_self hq)
      ⟨hq.1.trans hr₀.1, hr₀.2.le⟩ hr₀.1) (toLex_lt_of_eq_lt (k := k)
      (fun i hi ↦ (hri r₀ ⟨hr₀.1, le_rfl⟩ i (by omega)).trans (hkeq i hi))
      (by rw [hri r₀ ⟨hr₀.1, le_rfl⟩ k (by omega)]; exact hklt))
  have hβ_eq : b = betaSeq m q := toLex.injective (le_antisymm
    (greedySeq_eq_max (Ioo_subset_Ioc_self hq) hb_eval) hβ_le)
  rwa [← hβ_eq]

end Parry

end NumberTheory.QExpansion
