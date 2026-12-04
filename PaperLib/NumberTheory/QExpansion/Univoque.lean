/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.NumberTheory.QExpansion.Greedy

public import Mathlib.Analysis.Real.Sqrt

/-!
# Univoque Sets, Generalized Golden Ratios, and Word Doubling

Baiocchi--Komornik shift characterizations of unique and doubly infinite real $q$-expansions over
$\{0, \dots, m\}$, the generalized golden ratios $\mathcal{G}(m)$, the Komornik--Loreti sequence
$\kappa_m$, and the word-doubling admissibility hierarchy.

## Main declarations

* Sets & constants: `univoqueSet`, `univoqueSeqSet`, `doublyUnivoqueSet`, `univoqueBaseSet`,
  `doublyUnivoqueBaseSet`, `generalizedGoldenRatio`, `komornikLoretiSeq`, `wordDouble`,
  `wordDoubleIter`, `wordDoubleSeq`, `GoodWord`.
* Generalized golden ratio: `generalizedGoldenRatio_zero`, `generalizedGoldenRatio_even`,
  `generalizedGoldenRatio_odd`, `generalizedGoldenRatio_sq_odd`, `generalizedGoldenRatio_mem_Ioo`,
  `one_add_half_le_generalizedGoldenRatio`, `half_add_one_lt_generalizedGoldenRatio`,
  `generalizedGoldenRatio_lt_half_add_two`, `alphaSeq_generalizedGoldenRatio_even`,
  `alphaSeq_generalizedGoldenRatio_odd`.
* Baiocchi--Komornik: `univoqueSet_subset_doublyUnivoqueSet`,
  `univoqueBaseSet_subset_doublyUnivoqueBaseSet`, `mem_univoqueSeqSet_iff_shift`,
  `mem_univoqueSeqSet_iff_prefix_ne`, `univoqueSeqSet_mono`,
  `mem_doublyUnivoqueSet_of_shift_le_betaSeq`,
  `univoqueSet_eq_endpoints_of_le_generalizedGoldenRatio`.
* Word doubling: `goodWord_wordDouble`, `goodWord_wordDoubleIter`, `wordDoubleSeq_apply_eq_iter`,
  `wordDoubleSeq_shift_bounds`, `wordDoubleSeq_isDoublyInfinite`,
  `wordDoubleSeq_mem_univoqueSeqSet`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Univoque sets, generalized golden ratios, Komornik--Loreti base, and word doubling -/

section Definitions

/-- The univoque set `𝒰_{m,q}` of real numbers `x ∈ qInterval m q` admitting a unique
base-`q` expansion over `{0, ..., m}`. -/
noncomputable def univoqueSet (m : ℕ) (q : ℝ) : Set ℝ :=
  {x ∈ qInterval m q | ∃! c : ℕ → Fin (m + 1), qEval m q c = x}

theorem univoqueSet_def (m : ℕ) (q : ℝ) :
    univoqueSet m q = {x ∈ qInterval m q | ∃! c : ℕ → Fin (m + 1), qEval m q c = x} := rfl

@[simp, grind =] theorem mem_univoqueSet_iff {m : ℕ} {q x : ℝ} :
    x ∈ univoqueSet m q ↔ x ∈ qInterval m q ∧ ∃! c : ℕ → Fin (m + 1), qEval m q c = x :=
  Iff.rfl

/-- The symbolic code set `𝒰'_{m,q} := (qEval m q)⁻¹' (univoqueSet m q)`. -/
noncomputable def univoqueSeqSet (m : ℕ) (q : ℝ) : Set (ℕ → Fin (m + 1)) :=
  {c | qEval m q c ∈ univoqueSet m q}

theorem univoqueSeqSet_def (m : ℕ) (q : ℝ) :
    univoqueSeqSet m q = {c | qEval m q c ∈ univoqueSet m q} := rfl

@[simp, grind =] theorem mem_univoqueSeqSet_iff {m : ℕ} {q : ℝ} {c : ℕ → Fin (m + 1)} :
    c ∈ univoqueSeqSet m q ↔ qEval m q c ∈ univoqueSet m q := Iff.rfl

/-- The doubly univoque set `𝒱_{m,q}` of real numbers `x ∈ qInterval m q` admitting at most
one doubly infinite base-`q` expansion over `{0, ..., m}`. -/
noncomputable def doublyUnivoqueSet (m : ℕ) (q : ℝ) : Set ℝ :=
  {x ∈ qInterval m q |
    Set.Subsingleton {c : ℕ → Fin (m + 1) | IsDoublyInfinite c ∧ qEval m q c = x}}

theorem doublyUnivoqueSet_def (m : ℕ) (q : ℝ) : doublyUnivoqueSet m q =
    {x ∈ qInterval m q |
      Set.Subsingleton {c : ℕ → Fin (m + 1) | IsDoublyInfinite c ∧ qEval m q c = x}} := rfl

@[simp, grind =] theorem mem_doublyUnivoqueSet_iff {m : ℕ} {q x : ℝ} :
    x ∈ doublyUnivoqueSet m q ↔ x ∈ qInterval m q ∧
      ∀ a b : ℕ → Fin (m + 1), IsDoublyInfinite a → qEval m q a = x →
        IsDoublyInfinite b → qEval m q b = x → a = b := by
  simp only [doublyUnivoqueSet_def, Set.mem_ofPred_eq, Set.Subsingleton]
  exact and_congr_right fun _ ↦
    ⟨fun h a b ha hqa hb hqb ↦ h ⟨ha, hqa⟩ ⟨hb, hqb⟩,
      fun h _ ha _ hb ↦ h _ _ ha.1 ha.2 hb.1 hb.2⟩

/-- The univoque base set `𝒰_m := {q ∈ (1, m + 1] | 1 ∈ univoqueSet m q}`. -/
noncomputable def univoqueBaseSet (m : ℕ) : Set ℝ :=
  {q ∈ Set.Ioc 1 ((m : ℝ) + 1) | (1 : ℝ) ∈ univoqueSet m q}

theorem univoqueBaseSet_def (m : ℕ) :
    univoqueBaseSet m = {q ∈ Set.Ioc 1 ((m : ℝ) + 1) | (1 : ℝ) ∈ univoqueSet m q} := rfl

@[simp, grind =] theorem mem_univoqueBaseSet_iff {m : ℕ} {q : ℝ} :
    q ∈ univoqueBaseSet m ↔ q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ (1 : ℝ) ∈ univoqueSet m q :=
  Iff.rfl

/-- The doubly univoque base set `𝒱_m := {q ∈ (1, m + 1] | 1 ∈ doublyUnivoqueSet m q}`. -/
noncomputable def doublyUnivoqueBaseSet (m : ℕ) : Set ℝ :=
  {q ∈ Set.Ioc 1 ((m : ℝ) + 1) | (1 : ℝ) ∈ doublyUnivoqueSet m q}

theorem doublyUnivoqueBaseSet_def (m : ℕ) : doublyUnivoqueBaseSet m =
    {q ∈ Set.Ioc 1 ((m : ℝ) + 1) | (1 : ℝ) ∈ doublyUnivoqueSet m q} := rfl

@[simp, grind =] theorem mem_doublyUnivoqueBaseSet_def_iff {m : ℕ} {q : ℝ} :
    q ∈ doublyUnivoqueBaseSet m ↔
      q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ (1 : ℝ) ∈ doublyUnivoqueSet m q := Iff.rfl

/-- The generalized golden ratio `𝒢(m)` for alphabet `{0, ..., m}`: `k + 1` for `m = 2k` (`k ≥ 1`),
`(k + 1 + √(k^2 + 6k + 5)) / 2` for `m = 2k + 1`, and `1` for `m = 0`. -/
noncomputable def generalizedGoldenRatio (m : ℕ) : ℝ :=
  if m = 0 then (1 : ℝ)
  else if m % 2 = 0 then ((m / 2 : ℕ) : ℝ) + 1
  else let k : ℝ := (m / 2 : ℕ)
    (k + 1 + Real.sqrt (k ^ 2 + 6 * k + 5)) / 2

theorem generalizedGoldenRatio_def (m : ℕ) : generalizedGoldenRatio m =
    if m = 0 then (1 : ℝ)
    else if m % 2 = 0 then ((m / 2 : ℕ) : ℝ) + 1
    else let k : ℝ := (m / 2 : ℕ)
      (k + 1 + Real.sqrt (k ^ 2 + 6 * k + 5)) / 2 := rfl

/-- The Komornik--Loreti quasi-greedy sequence `κ_m` built from `TauCeti.thueMorse`. -/
def komornikLoretiSeq (m : ℕ) : ℕ → Fin (m + 1) :=
  if hm : m = 0 then fun _ ↦ 0
  else if hm2 : m % 2 = 1 then
    fun i ↦ ⟨m / 2 + if TauCeti.thueMorse (i + 1) then 1 else 0, by split_ifs <;> omega⟩
  else
    fun i ↦ ⟨m / 2 + (if TauCeti.thueMorse (i + 1) then 1 else 0) -
      (if TauCeti.thueMorse i then 1 else 0), by split_ifs <;> omega⟩

theorem komornikLoretiSeq_def (m : ℕ) : komornikLoretiSeq m =
    if hm : m = 0 then fun _ ↦ 0
    else if hm2 : m % 2 = 1 then
      fun i ↦ ⟨m / 2 + if TauCeti.thueMorse (i + 1) then 1 else 0, by split_ifs <;> omega⟩
    else
      fun i ↦ ⟨m / 2 + (if TauCeti.thueMorse (i + 1) then 1 else 0) -
        (if TauCeti.thueMorse i then 1 else 0), by split_ifs <;> omega⟩ := rfl

/-- Word-doubling step `D(w) := w ++ wordInc (wordReflect w)`. -/
def wordDouble {m : ℕ} (w : List (Fin (m + 1))) : List (Fin (m + 1)) :=
  w ++ wordInc (wordReflect w)

theorem wordDouble_def {m : ℕ} (w : List (Fin (m + 1))) :
    wordDouble w = w ++ wordInc (wordReflect w) := rfl

@[simp, grind =] theorem wordDouble_length {m : ℕ} (w : List (Fin (m + 1))) :
    (wordDouble w).length = 2 * w.length := by
  rw [wordDouble_def, List.length_append, wordInc_length, wordReflect_length, two_mul]

/-- Iterated word doubling `D^ℓ(w)`. -/
def wordDoubleIter {m : ℕ} (w : List (Fin (m + 1))) : ℕ → List (Fin (m + 1))
  | 0 => w
  | ℓ + 1 => wordDouble (wordDoubleIter w ℓ)

@[simp, grind =] theorem wordDoubleIter_zero {m : ℕ} (w : List (Fin (m + 1))) :
    wordDoubleIter w 0 = w := rfl

@[simp, grind =] theorem wordDoubleIter_succ {m : ℕ} (w : List (Fin (m + 1))) (ℓ : ℕ) :
    wordDoubleIter w (ℓ + 1) = wordDouble (wordDoubleIter w ℓ) := rfl

@[simp, grind =] theorem wordDoubleIter_length {m : ℕ} (w : List (Fin (m + 1))) (ℓ : ℕ) :
    (wordDoubleIter w ℓ).length = 2 ^ ℓ * w.length := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [wordDoubleIter_succ, wordDouble_length, ih, pow_succ']; ring

/-- Infinite word-doubling limit sequence `D^∞(w)` for nonempty `w` (constant `0` if `w = []`). -/
def wordDoubleSeq {m : ℕ} (w : List (Fin (m + 1))) (n : ℕ) : Fin (m + 1) :=
  if hw : w = [] then 0
  else (wordDoubleIter w (n + 1))[n]'(by
    rw [wordDoubleIter_length]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self n)
      (Nat.lt_two_pow_self (n := n + 1))) (Nat.le_mul_of_pos_right _ hpos))

/-- A finite word `w` is admissible (`GoodWord`) if it is nonempty with positive last digit,
`wordReflect w < w`, and for every `0 < j < w.length`,
`wordReflect (w.take (w.length - j)) < w.drop j ≤ w.take (w.length - j)`. -/
def GoodWord {m : ℕ} (w : List (Fin (m + 1))) : Prop :=
  ∃ hw : w ≠ [], 0 < w.getLast hw ∧ List.Lex (· < ·) (wordReflect w) w ∧
    ∀ j, 0 < j → j < w.length →
      List.Lex (· < ·) (wordReflect (w.take (w.length - j))) (w.drop j) ∧
        ¬ List.Lex (· < ·) (w.take (w.length - j)) (w.drop j)

end Definitions

/-! ### Generalized golden ratios -/

section GoldenRatio

@[simp] theorem generalizedGoldenRatio_zero : generalizedGoldenRatio 0 = 1 := by
  simp [generalizedGoldenRatio_def]

theorem generalizedGoldenRatio_even {k : ℕ} (hk : 0 < k) :
    generalizedGoldenRatio (2 * k) = (k : ℝ) + 1 := by
  have hm0 : 2 * k ≠ 0 := by omega
  simp [generalizedGoldenRatio_def, hm0,
    show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]

theorem generalizedGoldenRatio_odd (k : ℕ) :
    generalizedGoldenRatio (2 * k + 1) =
      ((k : ℝ) + 1 + Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 5)) / 2 := by
  simp [generalizedGoldenRatio_def, show (2 * k + 1) / 2 = k by omega]

private lemma odd_golden_bounds (k : ℕ) :
    (k : ℝ) + 2 < Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 5) ∧
      Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 5) < (k : ℝ) + 3 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact ⟨Real.lt_sqrt_of_sq_lt (by nlinarith), Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)⟩

theorem generalizedGoldenRatio_sq_odd (k : ℕ) :
    let g := generalizedGoldenRatio (2 * k + 1)
    g ^ 2 - ((k : ℝ) + 1) * g - ((k : ℝ) + 1) = 0 := by
  intro g
  set s := Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 5)
  have hg : g = ((k : ℝ) + 1 + s) / 2 := generalizedGoldenRatio_odd k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : s ^ 2 = (k : ℝ) ^ 2 + 6 * (k : ℝ) + 5 := Real.sq_sqrt (by positivity)
  calc g ^ 2 - ((k : ℝ) + 1) * g - ((k : ℝ) + 1)
      = (s ^ 2 - ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 5)) / 4 := by rw [hg]; ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

theorem generalizedGoldenRatio_mem_Ioo {m : ℕ} (hm : 0 < m) :
    generalizedGoldenRatio m ∈ Set.Ioo 1 ((m : ℝ) + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 0 < k := by omega
    rw [show k + k = 2 * k by omega, generalizedGoldenRatio_even hk]
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; exact ⟨by linarith, by linarith⟩
  · rw [generalizedGoldenRatio_odd k]
    have ⟨hlo, hhi⟩ := odd_golden_bounds k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast; exact ⟨by linarith, by linarith⟩

theorem one_add_half_le_generalizedGoldenRatio (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ generalizedGoldenRatio m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 0 < k := by omega
    rw [show k + k = 2 * k by omega, generalizedGoldenRatio_even hk]
    push_cast; linarith
  · rw [generalizedGoldenRatio_odd k]
    have ⟨hlo, _⟩ := odd_golden_bounds k
    push_cast; linarith

theorem half_add_one_lt_generalizedGoldenRatio {m : ℕ} (hm : 0 < m) (hodd : m % 2 = 1) :
    ((m / 2 : ℕ) : ℝ) + 1 < generalizedGoldenRatio m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  rw [hkdiv, generalizedGoldenRatio_odd]
  have ⟨hlo, _⟩ := odd_golden_bounds k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem generalizedGoldenRatio_lt_half_add_two {m : ℕ} (hm : 0 < m) :
    generalizedGoldenRatio m < ((m / 2 : ℕ) : ℝ) + 2 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 0 < k := by omega
    have hkdiv : (2 * k) / 2 = k := by omega
    rw [show k + k = 2 * k by omega, generalizedGoldenRatio_even hk, hkdiv]
    linarith
  · have hkdiv : (2 * k + 1) / 2 = k := by omega
    rw [generalizedGoldenRatio_odd, hkdiv]
    have ⟨_, hhi⟩ := odd_golden_bounds k
    linarith

private lemma alphaSeq_eq_of_qEval_eq_one {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) {a : ℕ → Fin (m + 1)} (ha_inf : IsInfiniteSeq a)
    (hsh : ∀ n : ℕ, toLex (PiNat.shift^[n] a) ≤ toLex a) (heval : qEval m q a = 1) :
    alphaSeq m q = a := by
  obtain ⟨q', ⟨hq', hqa'⟩, _⟩ := exists_alphaSeq_eq hm ha_inf hsh
  have ha_nz : a ≠ fun _ ↦ 0 := fun hz ↦ by
    obtain ⟨k, _, hk⟩ := ha_inf 0; exact hk (congrFun hz k)
  have hqq' : q' = q := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := qEval_lt_of_base_lt ha_nz hq'.1 hlt
      rw [← hqa', qEval_alphaSeq hq', hqa', heval] at h1; exact lt_irrefl _ h1
    · have h1 := qEval_lt_of_base_lt ha_nz hq.1 hlt
      rw [heval, ← hqa', qEval_alphaSeq hq'] at h1; exact lt_irrefl _ h1
  rwa [← hqq']

/-- For `k ≥ 1`, `alphaSeq (2 * k) (generalizedGoldenRatio (2 * k))` is identically `k`. -/
theorem alphaSeq_generalizedGoldenRatio_even {k : ℕ} (hk : 0 < k) :
    alphaSeq (2 * k) (generalizedGoldenRatio (2 * k)) =
      fun _ ↦ ⟨k, by omega⟩ := by
  let a : ℕ → Fin (2 * k + 1) := fun _ ↦ ⟨k, by omega⟩
  have ha_inf : IsInfiniteSeq a :=
    isInfiniteSeq_const_of_ne_zero (Fin.ne_of_val_ne (by simp; omega))
  have hsh : ∀ n : ℕ, toLex (PiNat.shift^[n] a) ≤ toLex a := fun n ↦ by
    have : PiNat.shift^[n] a = a := by ext i; simp [PiNat.shift_iterate_apply, a]
    rw [this]
  have hmem := Ioo_subset_Ioc_self (generalizedGoldenRatio_mem_Ioo (by omega : 0 < 2 * k))
  have hev : qEval (2 * k) (generalizedGoldenRatio (2 * k)) a = 1 := by
    have hper : Function.Periodic a 1 := fun _ ↦ rfl
    rw [qEval_periodic one_pos hmem.1 hper, Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (a i : ℝ) * generalizedGoldenRatio (2 * k) ^ (1 - 1 - i)),
      Finset.sum_range_one]
    rw [generalizedGoldenRatio_even hk]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp only [a, tsub_self, pow_zero, mul_one, pow_one, add_sub_cancel_right]
    exact div_self hk0
  exact alphaSeq_eq_of_qEval_eq_one (by omega) hmem ha_inf hsh hev

/-- For `k ≥ 0`, `alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1))` is `(k + 1, k)^∞`. -/
theorem alphaSeq_generalizedGoldenRatio_odd (k : ℕ) :
    alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1)) =
      fun n ↦ if n % 2 = 0 then ⟨k + 1, by omega⟩ else ⟨k, by omega⟩ := by
  let d1 : Fin (2 * k + 2) := ⟨k + 1, by omega⟩
  let d0 : Fin (2 * k + 2) := ⟨k, by omega⟩
  let a : ℕ → Fin (2 * k + 2) := fun n ↦ if n % 2 = 0 then d1 else d0
  have ha_inf : IsInfiniteSeq a := fun N ↦ ⟨2 * N, by omega, by
    simp only [a, Nat.mul_mod_right, ↓reduceIte, d1, ne_eq, Fin.ext_iff, Fin.val_zero]; omega⟩
  have hsh : ∀ n : ℕ, toLex (PiNat.shift^[n] a) ≤ toLex a := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have : PiNat.shift^[r + r] a = a := by
        ext i; simp only [PiNat.shift_iterate_apply, a]; rw [show i + (r + r) = i + 2 * r by omega]
        simp [Nat.add_mul_mod_self_left]
      rw [this]
    · refine le_of_lt (toLex_lt_of_eq_lt (k := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) ?_)
      rw [PiNat.shift_iterate_apply, zero_add]
      have hmod : (2 * r + 1) % 2 = 1 := by omega
      simp only [a, hmod, Nat.zero_mod, ↓reduceIte]; exact Fin.lt_def.mpr (by simp [d0, d1])
  have hmem := Ioo_subset_Ioc_self (generalizedGoldenRatio_mem_Ioo (by omega : 0 < 2 * k + 1))
  have hev : qEval (2 * k + 1) (generalizedGoldenRatio (2 * k + 1)) a = 1 := by
    have hper : Function.Periodic a 2 := fun i ↦ by simp [a]
    rw [qEval_periodic (by decide) hmem.1 hper, Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (a i : ℝ) * generalizedGoldenRatio (2 * k + 1) ^ (2 - 1 - i)),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.add_one_sub_one,
      tsub_zero, pow_one, tsub_self, pow_zero, mul_one, d1, d0]
    have hsq := generalizedGoldenRatio_sq_odd k
    set g := generalizedGoldenRatio (2 * k + 1)
    have hpow : g ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hmem.1 (by decide)).ne'
    rw [div_eq_one_iff_eq hpow]; push_cast; linarith
  exact alphaSeq_eq_of_qEval_eq_one (by omega) hmem ha_inf hsh hev

end GoldenRatio

/-! ### Baiocchi--Komornik shift characterizations and monotonicity -/

section BaiocchiKomornik

variable {m : ℕ}

/-- Every univoque point is doubly univoque: `𝒰_{m,q} ⊆ 𝒱_{m,q}`. -/
theorem univoqueSet_subset_doublyUnivoqueSet (m : ℕ) (q : ℝ) :
    univoqueSet m q ⊆ doublyUnivoqueSet m q := by
  rintro x ⟨hxI, c, _, hc_u⟩
  exact ⟨hxI, fun a ha b hb ↦ (hc_u a ha.2).trans (hc_u b hb.2).symm⟩

/-- Every univoque base is doubly univoque: `𝒰_m ⊆ 𝒱_m`. -/
theorem univoqueBaseSet_subset_doublyUnivoqueBaseSet (m : ℕ) :
    univoqueBaseSet m ⊆ doublyUnivoqueBaseSet m :=
  fun _ hq ↦ ⟨hq.1, univoqueSet_subset_doublyUnivoqueSet m _ hq.2⟩

private lemma fin_val_add_one {a : Fin (m + 1)} (h : a < Fin.last m) :
    ((a + 1 : Fin (m + 1)) : ℕ) = (a : ℕ) + 1 := by
  have ha : (a : ℕ) < m := by rw [Fin.lt_def, Fin.val_last] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private lemma isInfiniteSeq_shift_iterate {c : ℕ → Fin (m + 1)} (k : ℕ) :
    IsInfiniteSeq (PiNat.shift^[k] c) ↔ IsInfiniteSeq c := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', isInfiniteSeq_shift_iff, ih]

private lemma qReflect_shift_iterate {m : ℕ} (c : ℕ → Fin (m + 1)) (k : ℕ) :
    qReflect (PiNat.shift^[k] c) = PiNat.shift^[k] (qReflect c) := by
  ext i; simp [PiNat.shift_iterate_apply]

private lemma qEval_shift_sub_of_pref_eq {m : ℕ} {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)}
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

private lemma shift_iterate_lt_alphaSeq_of_lt {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)}
    (hupper : ∀ n : ℕ, c n < Fin.last m → toLex (PiNat.shift^[n + 1] c) < toLex (alphaSeq m q))
    {n : ℕ} (hcn : c n < Fin.last m) (j : ℕ) :
    toLex (PiNat.shift^[n + 1 + j] c) < toLex (alphaSeq m q) := by
  induction j with
  | zero => exact hupper n hcn
  | succ j ih =>
    by_cases hj : c (n + 1 + j) < Fin.last m
    · simpa [Nat.add_assoc] using hupper (n + 1 + j) hj
    · have hj_last : c (n + 1 + j) = Fin.last m := le_antisymm (Fin.le_last _) (not_lt.mp hj)
      have h0 : PiNat.shift^[n + 1 + j] c 0 = Fin.last m := by
        simpa [PiNat.shift_iterate_apply] using hj_last
      have hα0 : alphaSeq m q 0 = Fin.last m := by
        apply le_antisymm (Fin.le_last _)
        by_contra! hlt
        exact not_le_of_gt ih (le_of_lt (toLex_lt_of_eq_lt (k := 0)
          (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (h0 ▸ hlt)))
      have hsh1 : toLex (PiNat.shift^[n + 1 + (j + 1)] c) <
          toLex (PiNat.shift^[1] (alphaSeq m q)) := by
        obtain ⟨k, hkeq, hklt⟩ := ih
        rcases k with _ | k
        · change PiNat.shift^[n + 1 + j] c 0 < alphaSeq m q 0 at hklt
          rw [h0, hα0] at hklt; exact (lt_irrefl _ hklt).elim
        · refine toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_
          · have hi' := hkeq (i + 1) (Nat.succ_lt_succ hi)
            change PiNat.shift^[n + 1 + j] c (i + 1) = alphaSeq m q (i + 1) at hi'
            simp only [PiNat.shift_iterate_apply] at hi' ⊢
            rw [show i + (n + 1 + (j + 1)) = i + 1 + (n + 1 + j) by omega,
              show i + 1 = i + 1 from rfl]
            exact hi'
          · change PiNat.shift^[n + 1 + j] c (k + 1) < alphaSeq m q (k + 1) at hklt
            simp only [PiNat.shift_iterate_apply] at hklt ⊢
            rw [show k + (n + 1 + (j + 1)) = k + 1 + (n + 1 + j) by omega]
            exact hklt
      exact hsh1.trans_le (shift_iterate_alphaSeq_le hq 1)

private lemma shift_iterate_le_betaSeq_of_le {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)}
    (hupper : ∀ n : ℕ, c n < Fin.last m → toLex (PiNat.shift^[n + 1] c) ≤ toLex (betaSeq m q))
    {n : ℕ} (hcn : c n < Fin.last m) (j : ℕ) :
    toLex (PiNat.shift^[n + 1 + j] c) ≤ toLex (betaSeq m q) := by
  induction j with
  | zero => exact hupper n hcn
  | succ j ih =>
    by_cases hj : c (n + 1 + j) < Fin.last m
    · simpa [Nat.add_assoc] using hupper (n + 1 + j) hj
    · rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
      · rw [betaSeq_upper]
        exact not_lt.mp fun ⟨k, _, hk⟩ ↦ not_lt_of_ge (Fin.le_last _) hk
      · have hj_last : c (n + 1 + j) = Fin.last m := le_antisymm (Fin.le_last _) (not_lt.mp hj)
        have h0 : PiNat.shift^[n + 1 + j] c 0 = Fin.last m := by
          simpa [PiNat.shift_iterate_apply] using hj_last
        have hβ0 : betaSeq m q 0 = Fin.last m := by
          apply le_antisymm (Fin.le_last _)
          by_contra! hlt
          exact not_le_of_gt (toLex_lt_of_eq_lt (k := 0)
            (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (h0 ▸ hlt)) ih
        have hsh1 : toLex (PiNat.shift^[n + 1 + (j + 1)] c) ≤
            toLex (PiNat.shift^[1] (betaSeq m q)) := by
          rcases eq_or_lt_of_le ih with heq | hlt
          · exact le_of_eq (congrArg toLex (by
              ext i
              have := congrFun (toLex.injective heq) (i + 1)
              simp only [PiNat.shift_iterate_apply] at this ⊢
              rw [show i + (n + 1 + (j + 1)) = i + 1 + (n + 1 + j) by omega]
              exact congrArg Fin.val this))
          · obtain ⟨k, hkeq, hklt⟩ := hlt
            rcases k with _ | k
            · change PiNat.shift^[n + 1 + j] c 0 < betaSeq m q 0 at hklt
              rw [h0, hβ0] at hklt; exact (lt_irrefl _ hklt).elim
            · refine le_of_lt (toLex_lt_of_eq_lt (k := k) (fun i hi ↦ ?_) ?_)
              · have hi' := hkeq (i + 1) (Nat.succ_lt_succ hi)
                change PiNat.shift^[n + 1 + j] c (i + 1) = betaSeq m q (i + 1) at hi'
                simp only [PiNat.shift_iterate_apply] at hi' ⊢
                rw [show i + (n + 1 + (j + 1)) = i + 1 + (n + 1 + j) by omega]
                exact hi'
              · change PiNat.shift^[n + 1 + j] c (k + 1) < betaSeq m q (k + 1) at hklt
                simp only [PiNat.shift_iterate_apply] at hklt ⊢
                rw [show k + (n + 1 + (j + 1)) = k + 1 + (n + 1 + j) by omega]
                exact hklt
        exact hsh1.trans (shift_iterate_betaSeq_lt ⟨hq.1, hq_lt⟩ le_rfl).le

private lemma shift_lt_alphaSeq_of_unique {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {s : ℕ → Fin (m + 1)} (hs_u : ∀ d : ℕ → Fin (m + 1), qEval m q d = qEval m q s → d = s)
    {n : ℕ} (hsn : s n < Fin.last m) :
    toLex (PiNat.shift^[n + 1] s) < toLex (alphaSeq m q) := by
  by_contra hlt_not
  have hle : toLex (alphaSeq m q) ≤ toLex (PiNat.shift^[n + 1] s) := not_lt.mp hlt_not
  have hge1 : 1 ≤ qEval m q (PiNat.shift^[n + 1] s) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← toLex.injective heq, qEval_alphaSeq hq]
    · by_contra! hlt1
      have hnz : PiNat.shift^[n + 1] s ≠ fun _ ↦ 0 := fun hz ↦ by
        let k0 := Nat.find (isInfiniteSeq_alphaSeq hq 0)
        have hk0 := Nat.find_spec (isInfiniteSeq_alphaSeq hq 0)
        have hlt0 : toLex (PiNat.shift^[n + 1] s) < toLex (alphaSeq m q) := by
          rw [hz]
          refine toLex_lt_of_eq_lt (k := k0) (fun i hi ↦ ?_) (Fin.pos_of_ne_zero hk0.2)
          by_contra hne
          exact Nat.find_min (isInfiniteSeq_alphaSeq hq 0) hi ⟨Nat.zero_le _, Ne.symm hne⟩
        exact hlt.not_gt hlt0
      have hpos : 0 < qEval m q (PiNat.shift^[n + 1] s) :=
        (qEval_nonneg hq.1 _).lt_of_ne' fun hz ↦ hnz ((qEval_eq_zero_iff hq.1).mp hz)
      have hx_mem : qEval m q (PiNat.shift^[n + 1] s) ∈ Set.Ioc 0 ((m : ℝ) / (q - 1)) :=
        ⟨hpos, qEval_le hq.1 _⟩
      let u := quasiGreedySeq m q (qEval m q (PiNat.shift^[n + 1] s))
      have hu_lt : toLex u < toLex (alphaSeq m q) :=
        quasiGreedySeq_strictMono hq hx_mem
          ⟨zero_lt_one, (qEval_alphaSeq hq ▸ qEval_le hq.1 (alphaSeq m q))⟩ hlt1
      by_cases hinf : IsInfiniteSeq (PiNat.shift^[n + 1] s)
      · have hle_u := quasiGreedySeq_eq_max hq hx_mem hinf rfl
        exact lt_irrefl _ ((hle.trans hle_u).trans_lt hu_lt)
      · have hu_ne : u ≠ PiNat.shift^[n + 1] s := fun heq ↦
          hinf (heq ▸ isInfiniteSeq_quasiGreedySeq hq hx_mem)
        let pref := List.ofFn fun i : Fin (n + 1) ↦ s i
        let s' := PiNat.prependWord pref u
        have hlen_pref : pref.length = n + 1 := by simp [pref]
        have hs'_ne : s' ≠ s := fun heq ↦ hu_ne (funext fun i ↦ by
          have h := congrFun heq (pref.length + i)
          rw [PiNat.shift_iterate_apply]; dsimp [s'] at h
          rwa [PiNat.prependWord_apply_length_add, hlen_pref,
            show n + 1 + i = i + (n + 1) by omega] at h)
        have hs'_eq : qEval m q s' = qEval m q s := by
          have h1 : ∑ i : Fin pref.length, (pref[i] : ℝ) / q ^ ((i : ℕ) + 1) =
              ∑ i ∈ Finset.range pref.length, (pref.getD i 0 : ℝ) / q ^ (i + 1) := by
            rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (pref.getD i 0 : ℝ) / q ^ (i + 1))]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getD_eq_getElem?_getD, i.isLt]
          rw [qEval_prependWord hq.1, qEval_split_shift hq.1 s (n + 1),
            qEval_quasiGreedySeq hq hx_mem, h1, hlen_pref]
          congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i < n + 1 := Finset.mem_range.mp hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen_pref ▸ hin),
            Option.getD_some]
          simp only [pref, List.getElem_ofFn]
        exact hs'_ne (hs_u s' hs'_eq)
  let y := qEval m q (PiNat.shift^[n + 1] s) - 1
  have hy_mem : y ∈ qInterval m q := by
    refine ⟨sub_nonneg.mpr hge1, ?_⟩
    have hle_m := qEval_le hq.1 (PiNat.shift^[n + 1] s)
    linarith
  obtain ⟨t, ht⟩ := exists_qEval_eq hq hy_mem
  let w := (List.ofFn fun i : Fin n ↦ s i) ++ [s n + 1]
  have hw_len : w.length = n + 1 := by simp [w]
  let s' := PiNat.prependWord w t
  have hs'_ne : s' ≠ s := fun heq ↦ by
    have hn_eq : s' n = s n := congrFun heq n
    have hget : w[n]'(by rw [hw_len]; exact Nat.lt_succ_self n) = s n + 1 := by
      simp [w, List.getElem_append_right]
    dsimp [s'] at hn_eq
    rw [PiNat.prependWord_apply_of_lt (by rw [hw_len]; exact Nat.lt_succ_self n), hget] at hn_eq
    have h1 : (s n : ℕ) + 1 = (s n : ℕ) := by
      have hcoe := congrArg Fin.val hn_eq
      rw [fin_val_add_one hsn] at hcoe
      exact hcoe
    omega
  have hs'_eq : qEval m q s' = qEval m q s := by
    conv_lhs => rw [qEval_prependWord hq.1, ht]
    rw [qEval_split_shift hq.1 s (n + 1)]
    have hsum_s : ∑ i ∈ Finset.range (n + 1), (s i : ℝ) / q ^ (i + 1) =
        ∑ i : Fin n, (s i : ℝ) / q ^ ((i : ℕ) + 1) + (s n : ℝ) / q ^ (n + 1) := by
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hsum_w : ∑ i : Fin w.length, (w[i] : ℝ) / q ^ ((i : ℕ) + 1) =
        ∑ i : Fin n, (s i : ℝ) / q ^ ((i : ℕ) + 1) + ((s n + 1 : Fin (m + 1)) : ℝ) /
          q ^ (n + 1) := by
      have h1 : ∑ i : Fin w.length, (w[i] : ℝ) / q ^ ((i : ℕ) + 1) =
          ∑ i ∈ Finset.range (n + 1), (w.getD i 0 : ℝ) / q ^ (i + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (w.getD i 0 : ℝ) / q ^ (i + 1)), ← hw_len]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [h1, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < w.length := by rw [hw_len]; exact Nat.lt_succ_of_lt i.isLt
        have hlen_fn : (i : ℕ) < (List.ofFn fun j : Fin n ↦ s j).length := by simp
        have hget : w[(i : ℕ)]'hi = s i := by
          simp [w, List.getElem_append_left hlen_fn]
        simp [List.getD_eq_getElem?_getD, hi, hget]
      · have hn_lt : n < w.length := by rw [hw_len]; exact Nat.lt_succ_self n
        have hget : w[n]'hn_lt = s n + 1 := by simp [w, List.getElem_append_right]
        simp [List.getD_eq_getElem?_getD, hn_lt, hget]
    have hcast : ((s n + 1 : Fin (m + 1)) : ℝ) = (s n : ℝ) + 1 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]; exact_mod_cast fin_val_add_one hsn
    rw [hsum_s, hsum_w, hcast, hw_len]
    have hpow : q ^ (n + 1) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hq.1).ne'
    dsimp [y]; field_simp; ring
  exact hs'_ne (hs_u s' hs'_eq)

/-- Baiocchi--Komornik shift characterization: `c ∈ 𝒰'_{m,q}` iff `σ^{n+1} c < α(q)` whenever
`c n < Fin.last m` and `qReflect (σ^{n+1} c) < α(q)` whenever `0 < c n`. -/
theorem mem_univoqueSeqSet_iff_shift {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)} :
    c ∈ univoqueSeqSet m q ↔
      (∀ n : ℕ, c n < Fin.last m → toLex (PiNat.shift^[n + 1] c) < toLex (alphaSeq m q)) ∧
        (∀ n : ℕ, 0 < c n →
          toLex (qReflect (PiNat.shift^[n + 1] c)) < toLex (alphaSeq m q)) := by
  rw [mem_univoqueSeqSet_iff, mem_univoqueSet_iff]
  constructor
  · rintro ⟨_, _, hc_eq, hc_u⟩
    have hc_only : ∀ d : ℕ → Fin (m + 1), qEval m q d = qEval m q c → d = c :=
      fun d hd ↦ (hc_u d hd).trans (hc_u c rfl).symm
    refine ⟨fun n hcn ↦ shift_lt_alphaSeq_of_unique hq hc_only hcn, fun n hcn ↦ ?_⟩
    have hrc_only : ∀ d : ℕ → Fin (m + 1),
        qEval m q d = qEval m q (qReflect c) → d = qReflect c := fun d hd ↦ by
      have hd' : qEval m q (qReflect d) = qEval m q c := by
        rw [qEval_qReflect hq.1]
        rw [qEval_qReflect hq.1] at hd; linarith
      simpa using congrArg qReflect (hc_only (qReflect d) hd')
    have hrcn : qReflect c n < Fin.last m := by
      rw [qReflect_apply, ← Fin.rev_zero]; exact Fin.rev_lt_rev.mpr hcn
    rw [qReflect_shift_iterate]
    exact shift_lt_alphaSeq_of_unique hq hrc_only hrcn
  · rintro ⟨hupper, hlower⟩
    refine ⟨qEval_mem_qInterval hq.1 c, c, rfl, fun d hd ↦ ?_⟩
    by_contra hne
    let n := PiNat.firstDiff c d
    have hpref : ∀ i < n, c i = d i := fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi
    have hdiff := qEval_shift_sub_of_pref_eq hq.1 hpref
    rw [hd, sub_self, mul_zero, zero_add] at hdiff
    rcases lt_trichotomy (c n) (d n) with hlt | heq | hgt
    · have hcn_lt : c n < Fin.last m := lt_of_lt_of_le hlt (Fin.le_last _)
      have hge1 : 1 ≤ qEval m q (PiNat.shift^[n + 1] c) := by
        have hcd : (c n : ℝ) + 1 ≤ (d n : ℝ) := by exact_mod_cast hlt
        linarith [qEval_nonneg hq.1 (PiNat.shift^[n + 1] d)]
      have hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] (PiNat.shift^[n + 1] c)) <
          toLex (alphaSeq m q) := fun j ↦ by
        rw [← Function.iterate_add_apply, Nat.add_comm j (n + 1)]
        exact shift_iterate_lt_alphaSeq_of_lt hq hupper hcn_lt j
      have hle1 := shift_domination_le hq.1 (qEval_alphaSeq hq) fun j ↦ (hsh j).le
      obtain ⟨hfin, _, _, _, _⟩ :=
        shift_domination_eq_one hq.1 (qEval_alphaSeq hq) hsh (le_antisymm hle1 hge1)
      exact not_isInfiniteSeq_iff_isFiniteSeq.mpr hfin (isInfiniteSeq_alphaSeq hq)
    · exact PiNat.apply_firstDiff_ne (Ne.symm hne) heq
    · have hcn_pos : 0 < c n := lt_of_le_of_lt (Fin.zero_le _) hgt
      have hge1 : 1 ≤ qEval m q (qReflect (PiNat.shift^[n + 1] c)) := by
        have hdc : (d n : ℝ) + 1 ≤ (c n : ℝ) := by exact_mod_cast hgt
        rw [qEval_qReflect hq.1]
        have hle_d : qEval m q (PiNat.shift^[n + 1] d) ≤ (m : ℝ) / (q - 1) := qEval_le hq.1 _
        linarith
      have hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] (qReflect (PiNat.shift^[n + 1] c))) <
          toLex (alphaSeq m q) := fun j ↦ by
        have hr_sh : PiNat.shift^[j] (qReflect (PiNat.shift^[n + 1] c)) =
            qReflect (PiNat.shift^[n + 1 + j] c) := by
          ext i; simp only [PiNat.shift_iterate_apply, qReflect_apply]
          rw [show i + j + (n + 1) = i + (n + 1 + j) by omega]
        rw [hr_sh, qReflect_shift_iterate]
        have hupper_ref : ∀ k : ℕ, qReflect c k < Fin.last m →
            toLex (PiNat.shift^[k + 1] (qReflect c)) < toLex (alphaSeq m q) := fun k hk ↦ by
          have hk_pos : 0 < c k := by
            rw [qReflect_apply, ← Fin.rev_zero] at hk; exact Fin.rev_lt_rev.mp hk
          rw [← qReflect_shift_iterate]; exact hlower k hk_pos
        have hrcn_lt : qReflect c n < Fin.last m := by
          rw [qReflect_apply, ← Fin.rev_zero]; exact Fin.rev_lt_rev.mpr hcn_pos
        exact shift_iterate_lt_alphaSeq_of_lt hq hupper_ref hrcn_lt j
      have hle1 := shift_domination_le hq.1 (qEval_alphaSeq hq) fun j ↦ (hsh j).le
      obtain ⟨hfin, _, _, _, _⟩ :=
        shift_domination_eq_one hq.1 (qEval_alphaSeq hq) hsh (le_antisymm hle1 hge1)
      exact not_isInfiniteSeq_iff_isFiniteSeq.mpr hfin (isInfiniteSeq_alphaSeq hq)

/-- Prefix-nonconstant form of `mem_univoqueSeqSet_iff_shift`: `c ∈ 𝒰'_{m,q}` iff `σ^k c < α(q)`
whenever `∃ i < k, c i ≠ Fin.last m` and `qReflect (σ^k c) < α(q)` whenever `∃ i < k, c i ≠ 0`. -/
theorem mem_univoqueSeqSet_iff_prefix_ne {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)} :
    c ∈ univoqueSeqSet m q ↔
      (∀ k : ℕ, (∃ i < k, c i ≠ Fin.last m) →
        toLex (PiNat.shift^[k] c) < toLex (alphaSeq m q)) ∧
        (∀ k : ℕ, (∃ i < k, c i ≠ 0) →
          toLex (qReflect (PiNat.shift^[k] c)) < toLex (alphaSeq m q)) := by
  rw [mem_univoqueSeqSet_iff_shift hq]; constructor
  · rintro ⟨hup, hlo⟩; refine ⟨fun k ⟨i, hik, hi⟩ ↦ ?_, fun k ⟨i, hik, hi⟩ ↦ ?_⟩
    · have hi_lt : c i < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hi
      simpa [show i + 1 + (k - (i + 1)) = k by omega] using
        shift_iterate_lt_alphaSeq_of_lt hq hup hi_lt (k - (i + 1))
    · have hi_pos : 0 < c i := Fin.pos_of_ne_zero hi
      have hrcn_lt : qReflect c i < Fin.last m := by
        rw [qReflect_apply, ← Fin.rev_zero]; exact Fin.rev_lt_rev.mpr hi_pos
      have hup_ref : ∀ r : ℕ, qReflect c r < Fin.last m →
          toLex (PiNat.shift^[r + 1] (qReflect c)) < toLex (alphaSeq m q) := fun r hr ↦ by
        have hr_pos : 0 < c r := by
          rw [qReflect_apply, ← Fin.rev_zero] at hr; exact Fin.rev_lt_rev.mp hr
        rw [← qReflect_shift_iterate]; exact hlo r hr_pos
      rw [qReflect_shift_iterate, show k = i + 1 + (k - (i + 1)) by omega]
      exact shift_iterate_lt_alphaSeq_of_lt hq hup_ref hrcn_lt (k - (i + 1))
  · rintro ⟨hup, hlo⟩
    exact ⟨fun n hn ↦ hup (n + 1) ⟨n, Nat.lt_succ_self n, hn.ne⟩,
      fun n hn ↦ hlo (n + 1) ⟨n, Nat.lt_succ_self n, hn.ne'⟩⟩

/-- Symbolic univoque sets are monotone in base: `𝒰'_{m,p} ⊆ 𝒰'_{m,q}` for `1 < p ≤ q ≤ m + 1`. -/
theorem univoqueSeqSet_mono {p q : ℝ} (hp : p ∈ Set.Ioc 1 ((m : ℝ) + 1))
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hpq : p ≤ q) :
    univoqueSeqSet m p ⊆ univoqueSeqSet m q := by
  intro c hc; rw [mem_univoqueSeqSet_iff_shift hq]
  rw [mem_univoqueSeqSet_iff_shift hp] at hc
  have hα : toLex (alphaSeq m p) ≤ toLex (alphaSeq m q) := by
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact (alphaSeq_strictMonoOn hp hq hlt).le
  exact ⟨fun n hn ↦ (hc.1 n hn).trans_le hα, fun n hn ↦ (hc.2 n hn).trans_le hα⟩

/-- Doubly infinite uniqueness criterion against `betaSeq`: if `σ^{n+1} c ≤ β(q)` whenever
`c n < Fin.last m` and `qReflect (σ^{n+1} c) ≤ β(q)` whenever `0 < c n`, then any doubly infinite
`d` with `qEval m q d = qEval m q c` equals `c`, and `(c)_q ∈ 𝒱_{m,q}`. -/
theorem mem_doublyUnivoqueSet_of_shift_le_betaSeq {q : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1))
    {c : ℕ → Fin (m + 1)}
    (hupper : ∀ n : ℕ, c n < Fin.last m → toLex (PiNat.shift^[n + 1] c) ≤ toLex (betaSeq m q))
    (hlower : ∀ n : ℕ, 0 < c n →
      toLex (qReflect (PiNat.shift^[n + 1] c)) ≤ toLex (betaSeq m q)) :
    qEval m q c ∈ doublyUnivoqueSet m q ∧
      ∀ d : ℕ → Fin (m + 1), IsDoublyInfinite d → qEval m q d = qEval m q c → d = c := by
  have hunique : ∀ d : ℕ → Fin (m + 1), IsDoublyInfinite d →
      qEval m q d = qEval m q c → d = c := by
    intro d hd_inf hd_eq
    by_contra hne
    let n := PiNat.firstDiff c d
    have hpref : ∀ i < n, c i = d i := fun _ hi ↦ PiNat.apply_eq_of_lt_firstDiff hi
    have hdiff := qEval_shift_sub_of_pref_eq hq.1 hpref
    rw [hd_eq, sub_self, mul_zero, zero_add] at hdiff
    rcases lt_trichotomy (c n) (d n) with hlt | heq | hgt
    · have hcn_lt : c n < Fin.last m := lt_of_lt_of_le hlt (Fin.le_last _)
      have hd_pos : 0 < qEval m q (PiNat.shift^[n + 1] d) := by
        have hd_sh_inf : IsInfiniteSeq (PiNat.shift^[n + 1] d) :=
          (isInfiniteSeq_shift_iterate (n + 1)).mpr hd_inf.1
        obtain ⟨k, _, hk⟩ := hd_sh_inf 0
        exact (qEval_nonneg hq.1 _).lt_of_ne' fun hz ↦
          hk (congrFun ((qEval_eq_zero_iff hq.1).mp hz) k)
      have hgt1 : 1 < qEval m q (PiNat.shift^[n + 1] c) := by
        have hcd : (c n : ℝ) + 1 ≤ (d n : ℝ) := by exact_mod_cast hlt
        linarith
      have hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] (PiNat.shift^[n + 1] c)) ≤
          toLex (betaSeq m q) := fun j ↦ by
        rw [← Function.iterate_add_apply, Nat.add_comm j (n + 1)]
        exact shift_iterate_le_betaSeq_of_le hq hupper hcn_lt j
      linarith [shift_domination_le hq.1 (qEval_betaSeq hq) hsh]
    · exact PiNat.apply_firstDiff_ne (Ne.symm hne) heq
    · have hcn_pos : 0 < c n := lt_of_le_of_lt (Fin.zero_le _) hgt
      have hrd_inf : IsInfiniteSeq (qReflect (PiNat.shift^[n + 1] d)) := by
        rw [qReflect_shift_iterate]
        exact (isInfiniteSeq_shift_iterate (n + 1)).mpr hd_inf.2
      have hrd_pos : 0 < qEval m q (qReflect (PiNat.shift^[n + 1] d)) := by
        obtain ⟨k, _, hk⟩ := hrd_inf 0
        exact (qEval_nonneg hq.1 _).lt_of_ne' fun hz ↦
          hk (congrFun ((qEval_eq_zero_iff hq.1).mp hz) k)
      have hgt1 : 1 < qEval m q (qReflect (PiNat.shift^[n + 1] c)) := by
        have hdc : (d n : ℝ) + 1 ≤ (c n : ℝ) := by exact_mod_cast hgt
        rw [qEval_qReflect hq.1] at hrd_pos ⊢
        linarith
      have hsh : ∀ j : ℕ, toLex (PiNat.shift^[j] (qReflect (PiNat.shift^[n + 1] c))) ≤
          toLex (betaSeq m q) := fun j ↦ by
        have hr_sh : PiNat.shift^[j] (qReflect (PiNat.shift^[n + 1] c)) =
            qReflect (PiNat.shift^[n + 1 + j] c) := by
          ext i; simp only [PiNat.shift_iterate_apply, qReflect_apply]
          rw [show i + j + (n + 1) = i + (n + 1 + j) by omega]
        rw [hr_sh, qReflect_shift_iterate]
        have hup_ref : ∀ k : ℕ, qReflect c k < Fin.last m →
            toLex (PiNat.shift^[k + 1] (qReflect c)) ≤ toLex (betaSeq m q) := fun k hk ↦ by
          have hk_pos : 0 < c k := by
            rw [qReflect_apply, ← Fin.rev_zero] at hk; exact Fin.rev_lt_rev.mp hk
          rw [← qReflect_shift_iterate]; exact hlower k hk_pos
        have hrcn_lt : qReflect c n < Fin.last m := by
          rw [qReflect_apply, ← Fin.rev_zero]; exact Fin.rev_lt_rev.mpr hcn_pos
        exact shift_iterate_le_betaSeq_of_le hq hup_ref hrcn_lt j
      linarith [shift_domination_le hq.1 (qEval_betaSeq hq) hsh]
  refine ⟨⟨qEval_mem_qInterval hq.1 c, fun a ha b hb ↦ ?_⟩, hunique⟩
  exact (hunique a ha.1 ha.2).trans (hunique b hb.1 hb.2).symm

/-- Below the generalized golden ratio (`1 < q ≤ 𝒢(m)`), only `{0, m / (q - 1)}`
have a unique `q`-expansion. -/
theorem univoqueSet_eq_endpoints_of_le_generalizedGoldenRatio {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 (generalizedGoldenRatio m)) :
    univoqueSet m q = {0, (m : ℝ) / (q - 1)} := by
  have hg_mem := generalizedGoldenRatio_mem_Ioo hm
  have hq_mem : q ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨hq.1, hq.2.trans hg_mem.2.le⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · have hc_mem_x : x ∈ univoqueSet m q := hx
    obtain ⟨_, c, hc_eq, hc_u⟩ := hx
    by_contra hx_end
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_end
    have hc_ne0 : c ≠ fun _ ↦ 0 := fun h0 ↦ hx_end.1 (by rw [← hc_eq, h0, qEval_const_zero])
    have hc_nem : c ≠ fun _ ↦ Fin.last m := fun hm' ↦
      hx_end.2 (by rw [← hc_eq, hm', qEval_const_last hq.1])
    obtain ⟨s0, hs0⟩ := Function.ne_iff.mp hc_nem
    obtain ⟨s1, hs1⟩ := Function.ne_iff.mp hc_ne0
    let K := max s0 s1 + 1
    let d := PiNat.shift^[K] c
    have hc_un := univoqueSeqSet_mono hq_mem (Ioo_subset_Ioc_self hg_mem) hq.2
      (show c ∈ univoqueSeqSet m q from by rw [mem_univoqueSeqSet_iff, hc_eq]; exact hc_mem_x)
    rw [mem_univoqueSeqSet_iff_prefix_ne (Ioo_subset_Ioc_self hg_mem)] at hc_un
    have hd_bnd : ∀ n : ℕ,
        toLex (PiNat.shift^[n] d) < toLex (alphaSeq m (generalizedGoldenRatio m)) ∧
        toLex (qReflect (PiNat.shift^[n] d)) < toLex (alphaSeq m (generalizedGoldenRatio m)) := by
      intro n
      have h1 : ∃ i < K + n, c i ≠ Fin.last m := ⟨s0, by omega, hs0⟩
      have h2 : ∃ i < K + n, c i ≠ 0 := ⟨s1, by omega, hs1⟩
      have hsh : PiNat.shift^[n] d = PiNat.shift^[K + n] c := by
        dsimp [d]; rw [← Function.iterate_add_apply, Nat.add_comm n K]
      rw [hsh]; exact ⟨hc_un.1 (K + n) h1, hc_un.2 (K + n) h2⟩
    rcases Nat.even_or_odd m with ⟨k, hm_eq⟩ | ⟨k, rfl⟩
    · obtain rfl : m = 2 * k := by omega
      have hk : 0 < k := by omega
      have hα := alphaSeq_generalizedGoldenRatio_even hk
      obtain ⟨hup, hlo⟩ := hd_bnd 0
      have hfix : qReflect (fun _ : ℕ ↦ (⟨k, by omega⟩ : Fin (2 * k + 1))) =
          fun _ ↦ ⟨k, by omega⟩ := by
        funext i; rw [qReflect_apply, Fin.ext_iff, Fin.val_rev]; dsimp; omega
      rw [Function.iterate_zero_apply, hα] at hup hlo
      rw [← hfix, toLex_qReflect_lt_iff] at hlo
      exact lt_asymm hup hlo
    · have hα := alphaSeq_generalizedGoldenRatio_odd k
      let d1 : Fin (2 * k + 2) := ⟨k + 1, by omega⟩
      let d0 : Fin (2 * k + 2) := ⟨k, by omega⟩
      have href_α : qReflect (alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1))) =
          fun n ↦ if n % 2 = 0 then d0 else d1 := by
        funext n; rw [qReflect_apply, hα]
        by_cases hn : n % 2 = 0 <;> simp [hn, Fin.ext_iff, d0, d1] <;> omega
      have hd_range : ∀ n : ℕ, d n = d0 ∨ d n = d1 := fun n ↦ by
        obtain ⟨hup, hlo⟩ := hd_bnd n
        rw [hα] at hup
        rw [← qReflect_qReflect (alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1))),
          toLex_qReflect_lt_iff, href_α] at hlo
        have hle_d1 : d n ≤ d1 := by
          by_contra! hgt
          exact lt_asymm hup (toLex_lt_of_eq_lt (k := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
            (by simpa [PiNat.shift_iterate_apply, d1] using hgt))
        have hd0_le : d0 ≤ d n := by
          by_contra! hlt
          exact lt_asymm hlo (toLex_lt_of_eq_lt (k := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
            (by simpa [PiNat.shift_iterate_apply, d0] using hlt))
        have hv1 : (d n : ℕ) ≤ k + 1 := hle_d1
        have hv0 : k ≤ (d n : ℕ) := hd0_le
        rcases (by omega : (d n : ℕ) = k ∨ (d n : ℕ) = k + 1) with heq | heq
        · left; exact Fin.ext heq
        · right; exact Fin.ext heq
      have hd_step : ∀ n : ℕ,
          (d n = d0 → d (n + 1) = d1) ∧ (d n = d1 → d (n + 1) = d0) := fun n ↦ by
        obtain ⟨hup, hlo⟩ := hd_bnd n
        rw [hα] at hup
        rw [← qReflect_qReflect (alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1))),
          toLex_qReflect_lt_iff, href_α] at hlo
        constructor
        · intro hdn
          rcases hd_range (n + 1) with h0 | h1
          · exfalso
            refine lt_asymm hlo (toLex_lt_of_eq_lt (k := 1) (fun i hi ↦ ?_) ?_)
            · obtain rfl : i = 0 := by omega
              simp [PiNat.shift_iterate_apply, hdn]
            · rw [PiNat.shift_iterate_apply, show 1 + n = n + 1 by omega, h0]
              exact Fin.lt_def.mpr (by simp [d0, d1])
          · exact h1
        · intro hdn
          rcases hd_range (n + 1) with h0 | h1
          · exact h0
          · exfalso
            refine lt_asymm hup (toLex_lt_of_eq_lt (k := 1) (fun i hi ↦ ?_) ?_)
            · obtain rfl : i = 0 := by omega
              simp only [PiNat.shift_iterate_apply, zero_add, hdn, Nat.zero_mod, ↓reduceIte]; rfl
            · rw [PiNat.shift_iterate_apply, show 1 + n = n + 1 by omega, h1]
              exact Fin.lt_def.mpr (by simp [d1])
      rcases hd_range 0 with h0 | h1
      · have hall : d = fun n ↦ if n % 2 = 0 then d0 else d1 := by
          funext n; induction n with
          | zero => simpa using h0
          | succ n ih =>
            rcases Nat.mod_two_eq_zero_or_one n with hn | hn
            · simp only [hn, ↓reduceIte] at ih
              have hns : (n + 1) % 2 = 1 := by omega
              simp [hns, (hd_step n).1 ih]
            · have hne : n % 2 ≠ 0 := by omega
              simp only [hne, ↓reduceIte] at ih
              have hns : (n + 1) % 2 = 0 := by omega
              simp [hns, (hd_step n).2 ih]
        obtain ⟨_, hlo⟩ := hd_bnd 0
        rw [Function.iterate_zero_apply,
          ← qReflect_qReflect (alphaSeq (2 * k + 1) (generalizedGoldenRatio (2 * k + 1))),
          toLex_qReflect_lt_iff, href_α, hall] at hlo
        exact lt_irrefl _ hlo
      · have hall : d = fun n ↦ if n % 2 = 0 then d1 else d0 := by
          funext n; induction n with
          | zero => simpa using h1
          | succ n ih =>
            rcases Nat.mod_two_eq_zero_or_one n with hn | hn
            · simp only [hn, ↓reduceIte] at ih
              have hns : (n + 1) % 2 = 1 := by omega
              simp [hns, (hd_step n).2 ih]
            · have hne : n % 2 ≠ 0 := by omega
              simp only [hne, ↓reduceIte] at ih
              have hns : (n + 1) % 2 = 0 := by omega
              simp [hns, (hd_step n).1 ih]
        obtain ⟨hup, _⟩ := hd_bnd 0
        rw [Function.iterate_zero_apply, hα, hall] at hup
        exact lt_irrefl _ hup
  · intro x hx; rcases hx with rfl | rfl
    · exact ⟨qEval_const_zero q ▸ qEval_mem_qInterval hq.1 _, fun _ ↦ 0, qEval_const_zero q,
        fun c hc ↦ (qEval_eq_zero_iff hq.1).mp hc⟩
    · exact ⟨qEval_const_last hq.1 ▸ qEval_mem_qInterval hq.1 _, fun _ ↦ Fin.last m,
        qEval_const_last hq.1, fun c hc ↦ (qEval_eq_upper_iff hq.1).mp hc⟩

end BaiocchiKomornik

/-! ### List lexicographic helpers, word doubling, and admissibility -/

section WordDoubling

variable {m : ℕ}

private lemma list_lex_lt_trans {a b c : List (Fin (m + 1))}
    (hab : List.Lex (· < ·) a b) (hbc : List.Lex (· < ·) b c) : List.Lex (· < ·) a c := by
  induction a generalizing b c with
  | nil => cases b with | nil => exact absurd hab (by simp) | cons x b =>
    cases c with | nil => exact absurd hbc (by simp) | cons y c => exact List.Lex.nil
  | cons x a ih =>
    cases b with
    | nil => cases hab
    | cons y b =>
      cases c with
      | nil => cases hbc
      | cons z c =>
        cases hab with
        | rel hxy =>
          cases hbc with
          | rel hyz => exact List.Lex.rel (hxy.trans hyz)
          | cons _ => exact List.Lex.rel hxy
        | cons hab' =>
          cases hbc with
          | rel hyz => exact List.Lex.rel hyz
          | cons hbc' => exact List.Lex.cons (ih hab' hbc')

private lemma list_lex_lt_irrefl (a : List (Fin (m + 1))) : ¬ List.Lex (· < ·) a a := by
  induction a with
  | nil => simp
  | cons x a ih =>
    intro h; cases h with
    | rel hlt => exact lt_irrefl x hlt
    | cons h' => exact ih h'

private lemma list_lex_lt_iff_exists {u v : List (Fin (m + 1))} (h : u.length = v.length) :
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

private lemma list_lex_lt_of_eq_lt {u v : List (Fin (m + 1))} (h : u.length = v.length)
    {k : ℕ} (hk : k < u.length)
    (heq : ∀ i (hi : i < k), u[i]'(hi.trans hk) = v[i]'(h ▸ hi.trans hk))
    (hlt : u[k]'hk < v[k]'(h ▸ hk)) : List.Lex (· < ·) u v :=
  (list_lex_lt_iff_exists h).mpr ⟨k, hk, heq, hlt⟩

private lemma not_list_lex_lt_iff {u v : List (Fin (m + 1))} (h : u.length = v.length) :
    ¬ List.Lex (· < ·) v u ↔ u = v ∨ List.Lex (· < ·) u v := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst hv; simp
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have huv : u.length = v.length := by simpa using h
      rcases lt_trichotomy a b with hab | rfl | hab
      · constructor
        · intro _; exact Or.inr (List.Lex.rel hab)
        · intro _ hl; cases hl with
          | rel hba => exact lt_asymm hab hba
          | cons _ => exact hab.ne rfl
      · constructor
        · intro hnot
          have hnot' : ¬ List.Lex (· < ·) v u := fun h' ↦ hnot (List.Lex.cons h')
          rcases (ih (v := v) huv).mp hnot' with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (List.Lex.cons hlt)
        · rintro (heq | hlt) hba
          · injection heq with _ hu; subst hu; cases hba with
            | rel hlt' => exact lt_irrefl _ hlt'
            | cons hba' => exact (ih (v := u) rfl).mpr (Or.inl rfl) hba'
          · cases hlt with
            | rel hlt' => exact lt_irrefl _ hlt'
            | cons hlt' =>
              cases hba with
              | rel hba' => exact lt_irrefl _ hba'
              | cons hba' => exact (ih (v := v) huv).mpr (Or.inr hlt') hba'
      · constructor
        · intro hnot; exact absurd (List.Lex.rel hab) hnot
        · rintro (heq | hlt)
          · injection heq with h' _; exact absurd h' hab.ne'
          · cases hlt with
            | rel hlt' => exact absurd (lt_trans hlt' hab) (lt_irrefl _)
            | cons _ => exact absurd rfl hab.ne

private lemma wordReflect_lex_lt_iff {u v : List (Fin (m + 1))} (h : u.length = v.length) :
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

private lemma list_lex_lt_append_left {p u v : List (Fin (m + 1))}
    (hlt : List.Lex (· < ·) u v) : List.Lex (· < ·) (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact hlt
  | cons a p ih => exact List.Lex.cons ih

private lemma list_lex_lt_append_right {u v s t : List (Fin (m + 1))}
    (h : u.length = v.length) (hlt : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (u ++ s) (v ++ t) := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst hv; cases hlt
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases hlt with
      | rel hab => exact List.Lex.rel hab
      | cons hlt' => exact List.Lex.cons (ih h hlt')

private lemma wordInc_lex_le_of_lt {u v : List (Fin (m + 1))} (h : u.length = v.length)
    (hlt : List.Lex (· < ·) u v) :
    ¬ List.Lex (· < ·) v (wordInc u) := by
  obtain ⟨k, hk, heq, hlt_k⟩ := (list_lex_lt_iff_exists h).mp hlt
  have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen : (wordInc u).length = v.length := by rw [wordInc_length, h]
  by_cases hlast : u.getLast hu < Fin.last m
  · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hk' | hk'
    · have hk1 : k + 1 < u.length := by omega
      have hlex : List.Lex (· < ·) (wordInc u) v :=
        list_lex_lt_of_eq_lt hlen (wordInc_length u ▸ hk)
          (fun i hi ↦ by rw [wordInc_getElem_of_lt (by omega)]; exact heq i hi)
          (by rw [wordInc_getElem_of_lt hk1]; exact hlt_k)
      exact fun hv ↦ absurd (list_lex_lt_trans hlex hv) (list_lex_lt_irrefl _)
    · have hult : k + 1 = u.length := by omega
      have hk_last : u.length - 1 = k := by omega
      have hinc_last : ((wordInc u)[k]'(by rw [wordInc_length]; exact hk) : ℕ) =
          (u[k]'hk : ℕ) + 1 := by
        have hlv := wordInc_getLast_val hu hlast
        simp only [List.getLast_eq_getElem] at hlv
        simpa [wordInc_length, hk_last] using hlv
      have hle_k : (wordInc u)[k]'(by rw [wordInc_length]; exact hk) ≤ v[k]'(h ▸ hk) := by
        rw [Fin.le_def, hinc_last]; exact Nat.succ_le_of_lt hlt_k
      rcases eq_or_lt_of_le hle_k with heqk | hltk
      · have heq_all : wordInc u = v := List.ext_getElem hlen fun i hi _ ↦ by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (wordInc_length u ▸ hi)) with hi' | hi'
          · rw [wordInc_getElem_of_lt (by omega)]; exact heq i (by omega)
          · have hik : i = k := by omega
            subst hik; exact heqk
        rw [heq_all]; exact list_lex_lt_irrefl v
      · have hlex : List.Lex (· < ·) (wordInc u) v :=
          list_lex_lt_of_eq_lt hlen (wordInc_length u ▸ hk)
            (fun i hi ↦ by rw [wordInc_getElem_of_lt (by omega)]; exact heq i hi)
            hltk
        exact fun hv ↦ absurd (list_lex_lt_trans hlex hv) (list_lex_lt_irrefl _)
  · have hinc_eq : wordInc u = u := by
      rw [wordInc_def, dite_eq_right hu, ite_eq_right hlast]
    rw [hinc_eq]
    exact fun hv ↦ absurd (list_lex_lt_trans hlt hv) (list_lex_lt_irrefl _)

private lemma wordInc_drop_eq {w : List (Fin (m + 1))} {i : ℕ} (hi : i < w.length) :
    wordInc (w.drop i) = (wordInc w).drop i := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases List.eq_nil_or_concat w with rfl | ⟨u, a, hwa⟩
  · exact (hw rfl).elim
  · rw [List.concat_eq_append] at hwa; subst hwa
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.drop_append_of_le_length (by omega), wordInc_append_singleton]
    split_ifs with ha
    · rw [wordInc_append_singleton, ite_eq_left ha, List.drop_append_of_le_length (by omega)]
    · rw [wordInc_append_singleton, ite_eq_right ha, List.drop_append_of_le_length (by omega)]

private lemma wordReflect_take (w : List (Fin (m + 1))) (k : ℕ) :
    wordReflect (w.take k) = (wordReflect w).take k := by
  rw [wordReflect_def, List.map_take, ← wordReflect_def]

private lemma wordReflect_drop (w : List (Fin (m + 1))) (k : ℕ) :
    wordReflect (w.drop k) = (wordReflect w).drop k := by
  rw [wordReflect_def, List.map_drop, ← wordReflect_def]

private lemma wordInc_getElem_last_pos {w : List (Fin (m + 1))} (hw : w ≠ [])
    (h : w.getLast hw < Fin.last m) : 0 < (wordInc w).getLast (wordInc_ne_nil hw) := by
  rw [Fin.lt_def, Fin.val_zero, wordInc_getLast_val hw h]; exact Nat.succ_pos _

private lemma wordReflect_getLast_lt {w : List (Fin (m + 1))} (hw : w ≠ []) (h : 0 < w.getLast hw) :
    (wordReflect w).getLast (by simpa [wordReflect_def] using hw) < Fin.last m := by
  rw [List.getLast_eq_getElem, wordReflect_getElem, ← Fin.rev_zero, Fin.rev_lt_rev]
  simpa [List.getLast_eq_getElem] using h

private lemma wordDouble_take_of_le {w : List (Fin (m + 1))} {k : ℕ} (hk : k ≤ w.length) :
    (wordDouble w).take k = w.take k := by
  rw [wordDouble_def, List.take_append_of_le_length hk]

private lemma wordDouble_strict_drop_lt {w : List (Fin (m + 1))} (hw : GoodWord w)
    {j : ℕ} (hj0 : 0 < j) (hjL : j < w.length) :
    List.Lex (· < ·) ((wordDouble w).drop j) ((wordDouble w).take (2 * w.length - j)) := by
  obtain ⟨hw_ne, hlast, _, hsh⟩ := hw
  set L := w.length
  set u := wordInc (wordReflect w)
  have hL : (wordDouble w).take (2 * L - j) = w ++ u.take (L - j) := by
    rw [wordDouble_def, List.take_append, List.take_of_length_le (by omega),
      show 2 * L - j - L = L - j by omega]
  have hdrop : (wordDouble w).drop j = w.drop j ++ u := by
    rw [wordDouble_def, List.drop_append_of_le_length hjL.le]
  rw [hL, hdrop]
  have hlen_sub : (w.drop j).length = (w.take (L - j)).length := by
    simp [List.length_drop, List.length_take]; omega
  obtain ⟨_, hupper⟩ := hsh j hj0 hjL
  rcases (not_list_lex_lt_iff hlen_sub).mp hupper with heq_w | hlt_w
  · conv_rhs => rw [show w = w.take (L - j) ++ w.drop (L - j) from (List.take_append_drop _ _).symm]
    rw [← heq_w, List.append_assoc]
    refine list_lex_lt_append_left ?_
    have hlt_lj : 0 < L - j := by omega
    have hlt_ljL : L - j < L := by omega
    obtain ⟨hlower_lj, _⟩ := hsh (L - j) hlt_lj hlt_ljL
    have heq_utake : u.take j = wordReflect (w.take j) := by
      have hu_eq : u.take j = (wordReflect w).take j := by
        refine List.ext_getElem (by simp [u, wordInc_length, wordReflect_length])
          fun i hi _ ↦ ?_
        have hiL : i + 1 < (wordReflect w).length := by
          rw [wordReflect_length]; simp only [List.length_take] at hi; omega
        simp only [List.getElem_take, u]
        exact wordInc_getElem_of_lt hiL
      rw [hu_eq, wordReflect_take]
    have hlen_j : (u.take j).length = (w.drop (L - j)).length := by
      simp [u, List.length_take, List.length_drop, wordInc_length, wordReflect_length]; omega
    rw [show u = u.take j ++ u.drop j from (List.take_append_drop _ _).symm]
    refine list_lex_lt_append_right hlen_j ?_
    rw [heq_utake]
    simpa [Nat.sub_sub_self hjL.le] using hlower_lj
  · conv_rhs =>
      rw [show w = w.take (L - j) ++ w.drop (L - j) from (List.take_append_drop _ _).symm]
    rw [List.append_assoc]
    exact list_lex_lt_append_right hlen_sub hlt_w

private lemma wordDouble_strict_reflect_lt {w : List (Fin (m + 1))} (hw : GoodWord w)
    {j : ℕ} (hj0 : 0 < j) (hjL : j < w.length) :
    List.Lex (· < ·) (wordReflect ((wordDouble w).take (2 * w.length - j)))
      ((wordDouble w).drop j) := by
  obtain ⟨_, _, _, hsh⟩ := hw
  set L := w.length
  set u := wordInc (wordReflect w)
  have htake : wordReflect ((wordDouble w).take (2 * L - j)) =
      wordReflect w ++ wordReflect (u.take (L - j)) := by
    rw [wordDouble_def, List.take_append, List.take_of_length_le (by omega),
      show 2 * L - j - L = L - j by omega, wordReflect_append]
  have hdrop : (wordDouble w).drop j = w.drop j ++ u := by
    rw [wordDouble_def, List.drop_append_of_le_length hjL.le]
  rw [htake, hdrop]
  obtain ⟨hlower, _⟩ := hsh j hj0 hjL
  have hlen1 : (wordReflect (w.take (L - j))).length = (w.drop j).length := by
    simp [wordReflect_length, List.length_take, List.length_drop]; omega
  rw [show wordReflect w = wordReflect (w.take (L - j)) ++ wordReflect (w.drop (L - j)) from by
    rw [← wordReflect_append, List.take_append_drop], List.append_assoc]
  exact list_lex_lt_append_right hlen1 hlower

/-- Word doubling `D(w) = w \overline{w}^+` preserves admissibility (`GoodWord`). -/
theorem goodWord_wordDouble {w : List (Fin (m + 1))} (hw : GoodWord w) :
    GoodWord (wordDouble w) := by
  obtain ⟨hw_ne, hlast, href_lt, hsh⟩ := hw
  set L := w.length
  have hL : 0 < L := List.length_pos_of_ne_nil hw_ne
  set rw := wordReflect w
  have hrw_ne : rw ≠ [] := by simpa [rw, wordReflect_def] using hw_ne
  have hrw_last : rw.getLast hrw_ne < Fin.last m := wordReflect_getLast_lt hw_ne hlast
  set u := wordInc rw
  have hu_ne : u ≠ [] := wordInc_ne_nil hrw_ne
  have hu_last : 0 < u.getLast hu_ne := wordInc_getElem_last_pos hrw_ne hrw_last
  have hne : wordDouble w ≠ [] := List.append_ne_nil_of_left_ne_nil hw_ne _
  refine ⟨hne, ?_, ?_, fun j hj0 hj2L ↦ ?_⟩
  · simp only [wordDouble_def]
    rw [List.getLast_append_of_ne_nil _ hu_ne]; exact hu_last
  · rw [wordDouble_def, wordReflect_append]
    exact list_lex_lt_append_right (by simp [wordReflect_length]) href_lt
  · rw [wordDouble_length] at hj2L ⊢
    rcases lt_trichotomy j L with hjL | rfl | hjL
    · exact ⟨wordDouble_strict_reflect_lt ⟨hw_ne, hlast, href_lt, hsh⟩ hj0 hjL,
        fun hba ↦ absurd (list_lex_lt_trans
          (wordDouble_strict_drop_lt ⟨hw_ne, hlast, href_lt, hsh⟩ hj0 hjL) hba)
          (list_lex_lt_irrefl _)⟩
    · have htake : (wordDouble w).take L = w := (wordDouble_take_of_le (w := w) le_rfl).trans
        List.take_length
      have hdrop : (wordDouble w).drop L = u := by
        rw [wordDouble_def, List.drop_append_of_le_length le_rfl]; simp [u, rw]
      rw [show 2 * L - L = L by omega, htake, hdrop]
      refine ⟨?_, wordInc_lex_le_of_lt (wordReflect_length w) href_lt⟩
      have hu_lt : List.Lex (· < ·) rw u := by
        have hlen : rw.length = u.length := (wordInc_length rw).symm
        refine list_lex_lt_of_eq_lt hlen (k := L - 1) (by rw [wordReflect_length]; omega)
          (fun i hi ↦ (wordInc_getElem_of_lt (by rw [wordReflect_length]; omega)).symm) ?_
        have hlv := wordInc_getLast_val hrw_ne hrw_last
        simp only [List.getLast_eq_getElem] at hlv
        have hrw_len : rw.length = L := wordReflect_length w
        rw [Fin.lt_def]
        have hlv' : (u[L - 1]'(by simp [u, wordInc_length, hrw_len]; omega) : ℕ) =
            (rw[L - 1]'(by rw [hrw_len]; omega) : ℕ) + 1 := by
          simp_rw [← hrw_len]; simpa [u, wordInc_length] using hlv
        omega
      exact hu_lt
    · set i := j - L
      have hi0 : 0 < i := by omega
      have hiL : i < L := by omega
      have hsub : 2 * L - j = L - i := by omega
      have hjw : w.length ≤ j := hjL.le
      rw [hsub, wordDouble_take_of_le (by omega), wordDouble_def,
        List.drop_append, List.drop_eq_nil_of_le hjw, List.nil_append]
      change List.Lex (· < ·) (wordReflect (w.take (L - i))) (u.drop i) ∧
        ¬ List.Lex (· < ·) (w.take (L - i)) (u.drop i)
      obtain ⟨hlow_i, hup_i⟩ := hsh i hi0 hiL
      have hlen_i : (rw.drop i).length = (w.take (L - i)).length := by
        simp [rw, wordReflect_length, List.length_drop, List.length_take]; omega
      have hdrop_u : u.drop i = wordInc (rw.drop i) := by
        rw [wordInc_drop_eq (by rw [wordReflect_length]; exact hiL)]
      have href_lt_i : List.Lex (· < ·) (rw.drop i) (w.take (L - i)) := by
        rw [← wordReflect_lex_lt_iff hlen_i.symm]
        simpa [rw, ← wordReflect_drop] using hlow_i
      have href_le_i : ¬ List.Lex (· < ·) (rw.drop i) (wordReflect (w.take (L - i))) := by
        rw [← wordReflect_lex_lt_iff (by simpa [wordReflect_length] using hlen_i.symm)]
        simpa [rw, ← wordReflect_drop] using hup_i
      refine ⟨?_, ?_⟩
      · have hrw_len : rw.length = L := wordReflect_length w
        have hrw_i_ne : rw.drop i ≠ [] := by
          simp only [ne_eq, List.drop_eq_nil_iff, hrw_len]; omega
        have hrw_i_last : (rw.drop i).getLast hrw_i_ne < Fin.last m := by
          rw [List.getLast_drop hrw_i_ne]; exact hrw_last
        have hinc_gt : List.Lex (· < ·) (rw.drop i) (wordInc (rw.drop i)) := by
          have hlen' : (rw.drop i).length = (wordInc (rw.drop i)).length := (wordInc_length _).symm
          have hdl : 0 < (rw.drop i).length := List.length_pos_of_ne_nil hrw_i_ne
          refine list_lex_lt_of_eq_lt hlen' (k := (rw.drop i).length - 1)
            (Nat.sub_lt hdl Nat.one_pos)
            (fun r hr ↦ (wordInc_getElem_of_lt (by omega)).symm) ?_
          have hlv := wordInc_getLast_val hrw_i_ne hrw_i_last
          simp only [List.getLast_eq_getElem] at hlv
          rw [Fin.lt_def]
          simpa [wordInc_length] using Nat.lt_succ_of_le (le_of_eq hlv.symm)
        rw [hdrop_u]
        rcases (not_list_lex_lt_iff (by simpa [wordReflect_length] using hlen_i.symm)).mp
            href_le_i with heq | hlt
        · rw [heq]; exact hinc_gt
        · exact list_lex_lt_trans hlt hinc_gt
      · rw [hdrop_u]
        exact wordInc_lex_le_of_lt hlen_i href_lt_i

/-- All iterates `D^ℓ(w)` of an admissible word are admissible (`GoodWord`). -/
theorem goodWord_wordDoubleIter {w : List (Fin (m + 1))} (hw : GoodWord w) (ℓ : ℕ) :
    GoodWord (wordDoubleIter w ℓ) := by
  induction ℓ with
  | zero => exact hw
  | succ ℓ ih => exact goodWord_wordDouble ih

private lemma wordDoubleIter_getElem_succ {w : List (Fin (m + 1))} (ℓ i : ℕ)
    (hi : i < (wordDoubleIter w ℓ).length) :
    (wordDoubleIter w (ℓ + 1))[i]'(by
      rw [wordDoubleIter_succ, wordDouble_length]; omega) = (wordDoubleIter w ℓ)[i]'hi := by
  simp only [wordDoubleIter_succ, wordDouble_def, List.getElem_append_left hi]

private lemma wordDoubleIter_getElem_of_le {w : List (Fin (m + 1))} {ℓ k : ℕ} (hlk : ℓ ≤ k)
    {i : ℕ} (hi : i < (wordDoubleIter w ℓ).length) :
    (wordDoubleIter w k)[i]'(by
      rw [wordDoubleIter_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlk))) =
      (wordDoubleIter w ℓ)[i]'hi := by
  induction k, hlk using Nat.le_induction with
  | base => rfl
  | succ k hlk ih =>
    have hik : i < (wordDoubleIter w k).length := by
      rw [wordDoubleIter_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlk))
    exact (wordDoubleIter_getElem_succ k i hik).trans ih

theorem wordDoubleSeq_apply_eq_iter {w : List (Fin (m + 1))} (hw : w ≠ []) (ℓ i : ℕ)
    (hi : i < (wordDoubleIter w ℓ).length) :
    wordDoubleSeq w i = (wordDoubleIter w ℓ)[i]'hi := by
  simp only [wordDoubleSeq, dite_eq_right hw]
  rcases le_or_gt ℓ (i + 1) with hle | hgt
  · exact wordDoubleIter_getElem_of_le hle hi
  · have hi' : i < (wordDoubleIter w (i + 1)).length := by
      rw [wordDoubleIter_length]
      exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self i)
        (Nat.lt_two_pow_self (n := i + 1))) (Nat.le_mul_of_pos_right _
        (List.length_pos_of_ne_nil hw))
    exact (wordDoubleIter_getElem_of_le (w := w) hgt.le hi').symm

theorem wordDoubleSeq_shift_bounds {w : List (Fin (m + 1))} (hw : GoodWord w) (k : ℕ)
    (hk : 1 ≤ k) :
    toLex (qReflect (wordDoubleSeq w)) < toLex (PiNat.shift^[k] (wordDoubleSeq w)) ∧
      toLex (PiNat.shift^[k] (wordDoubleSeq w)) < toLex (wordDoubleSeq w) := by
  have hw_ne : w ≠ [] := hw.1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, k < (wordDoubleIter w ℓ).length := by
    refine ⟨k, ?_⟩; rw [wordDoubleIter_length]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hw_ne))
  have hgood := goodWord_wordDoubleIter hw ℓ
  set c := wordDoubleIter w ℓ
  have hup := wordDouble_strict_drop_lt hgood hk hℓ
  have hlow := wordDouble_strict_reflect_lt hgood hk hℓ
  have hlen_match : ((wordDouble c).drop k).length =
      ((wordDouble c).take (2 * c.length - k)).length := by
    simp [wordDouble_length, List.length_drop, List.length_take]
  have hlen_ref : (wordReflect ((wordDouble c).take (2 * c.length - k))).length =
      ((wordDouble c).drop k).length := by
    simp [wordReflect_length, wordDouble_length, List.length_drop, List.length_take]
  obtain ⟨i1, hi1, heq1, hlt1⟩ := (list_lex_lt_iff_exists hlen_match).mp hup
  obtain ⟨i2, hi2, heq2, hlt2⟩ := (list_lex_lt_iff_exists hlen_ref).mp hlow
  have hlen_c1 : (wordDoubleIter w (ℓ + 1)).length = 2 * c.length := by
    rw [wordDoubleIter_succ, wordDouble_length]
  have hc_seq : ∀ r (hr : r < 2 * c.length),
      wordDoubleSeq w r = (wordDouble c)[r]'(by rw [wordDouble_length]; exact hr) :=
    fun r hr ↦ wordDoubleSeq_apply_eq_iter hw_ne (ℓ + 1) r (hlen_c1.symm ▸ hr)
  refine ⟨?_, ?_⟩
  · refine toLex_lt_of_eq_lt (k := i2) (fun r hr ↦ ?_) ?_
    · have hr_bd : r < 2 * c.length - k := by
        simp only [wordReflect_length, List.length_take, wordDouble_length] at hi2; omega
      have hr1 := heq2 r hr
      simp only [List.getElem_drop, wordReflect_getElem, List.getElem_take] at hr1
      rw [qReflect_apply, PiNat.shift_iterate_apply, Nat.add_comm r k, hc_seq r (by omega),
        hc_seq (k + r) (by omega), ← hr1]
    · have hi2_bd : i2 < 2 * c.length - k := by
        simp only [wordReflect_length, List.length_take, wordDouble_length] at hi2; omega
      simp only [List.getElem_drop, wordReflect_getElem, List.getElem_take] at hlt2
      rw [qReflect_apply, PiNat.shift_iterate_apply, Nat.add_comm i2 k, hc_seq i2 (by omega),
        hc_seq (k + i2) (by omega)]
      exact hlt2
  · refine toLex_lt_of_eq_lt (k := i1) (fun r hr ↦ ?_) ?_
    · have hr_bd : r < 2 * c.length - k := by
        simp only [List.length_drop, wordDouble_length] at hi1; omega
      have hr1 := heq1 r hr
      simp only [List.getElem_drop, List.getElem_take] at hr1
      rw [PiNat.shift_iterate_apply, Nat.add_comm r k, hc_seq (k + r) (by omega),
        hc_seq r (by omega), hr1]
    · have hi1_bd : i1 < 2 * c.length - k := by
        simp only [List.length_drop, wordDouble_length] at hi1; omega
      simp only [List.getElem_drop, List.getElem_take] at hlt1
      rw [PiNat.shift_iterate_apply, Nat.add_comm i1 k, hc_seq (k + i1) (by omega),
        hc_seq i1 (by omega)]
      exact hlt1

theorem goodWord_pos_m {w : List (Fin (m + 1))} (hw : GoodWord w) : 0 < m := by
  by_contra! hm0; obtain rfl : m = 0 := by omega
  obtain ⟨hw_ne, _, href, _⟩ := hw
  have hlen : (wordReflect w).length = w.length := wordReflect_length w
  obtain ⟨i, hi, _, hlt_i⟩ := (list_lex_lt_iff_exists hlen).mp href
  have hsub : Subsingleton (Fin 1) := inferInstance
  exact absurd (hsub.allEq _ _) hlt_i.ne

theorem wordDoubleSeq_isDoublyInfinite {w : List (Fin (m + 1))} (hw : GoodWord w) :
    IsDoublyInfinite (wordDoubleSeq w) := by
  have hw' := hw
  obtain ⟨hw_ne, _, href, _⟩ := hw
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
  have hlen : (wordReflect w).length = w.length := wordReflect_length w
  obtain ⟨i, hi, _, hlt_i⟩ := (list_lex_lt_iff_exists hlen).mp href
  have hi_w : i < w.length := hlen ▸ hi
  have hwi_pos : 0 < w[i]'hi_w := by
    rw [wordReflect_getElem] at hlt_i; exact lt_of_le_of_lt (Fin.zero_le _) hlt_i
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · let ℓ := N + 1
    let idx := (wordDoubleIter w ℓ).length - 1
    have hpow : N + 2 ≤ 2 ^ ℓ := by
      have : ℓ + 1 ≤ 2 ^ ℓ := Nat.lt_two_pow_self
      omega
    have hidx_lt : idx < (wordDoubleIter w ℓ).length := Nat.sub_lt
      (by rw [wordDoubleIter_length]; exact Nat.mul_pos (by positivity) hw_pos) one_pos
    have hidx_ge : N ≤ idx := by
      rw [show idx = (wordDoubleIter w ℓ).length - 1 from rfl, wordDoubleIter_length]
      have : N + 2 ≤ 2 ^ ℓ * w.length := hpow.trans (Nat.le_mul_of_pos_right _ hw_pos)
      omega
    refine ⟨idx, hidx_ge, ?_⟩
    rw [wordDoubleSeq_apply_eq_iter hw_ne ℓ idx hidx_lt]
    obtain ⟨_, hℓ_last, _, _⟩ := goodWord_wordDoubleIter hw' ℓ
    rw [List.getLast_eq_getElem] at hℓ_last
    exact hℓ_last.ne'
  · let ℓ := N + 1
    let L := (wordDoubleIter w ℓ).length
    have hL_ge : N + 2 ≤ L := by
      rw [show L = (wordDoubleIter w ℓ).length from rfl, wordDoubleIter_length]
      have hpow : ℓ + 1 ≤ 2 ^ ℓ := Nat.lt_two_pow_self
      exact (by omega : N + 2 ≤ ℓ + 1).trans (hpow.trans (Nat.le_mul_of_pos_right _ hw_pos))
    have hL_gt_w : w.length < L := by
      rw [show L = (wordDoubleIter w ℓ).length from rfl, wordDoubleIter_length]
      have hpow : 1 < 2 ^ ℓ := Nat.one_lt_two_pow (by omega)
      exact lt_of_eq_of_lt (one_mul w.length).symm (Nat.mul_lt_mul_of_pos_right hpow hw_pos)
    have hLi_lt : L + i < (wordDoubleIter w (ℓ + 1)).length := by
      rw [wordDoubleIter_succ, wordDouble_length]; omega
    refine ⟨L + i, by omega, ?_⟩
    rw [qReflect_apply, wordDoubleSeq_apply_eq_iter hw_ne (ℓ + 1) (L + i) hLi_lt]
    change ((wordDoubleIter w ℓ ++
      wordInc (wordReflect (wordDoubleIter w ℓ)))[L + i]'(by
        rw [← wordDouble_def, ← wordDoubleIter_succ]; exact hLi_lt)).rev ≠ 0
    rw [List.getElem_append_right (Nat.le_add_right L i)]
    simp only [L, Nat.add_sub_cancel_left]
    have hi_inc : i + 1 < (wordReflect (wordDoubleIter w ℓ)).length := by
      rw [wordReflect_length]; exact lt_of_le_of_lt hi_w hL_gt_w
    have h0 : (wordDoubleIter w 0)[i]'hi_w = w[i]'hi_w := rfl
    rw [wordInc_getElem_of_lt hi_inc, wordReflect_getElem,
      wordDoubleIter_getElem_of_le (Nat.zero_le ℓ) hi_w, h0, Fin.rev_rev]
    exact hwi_pos.ne'

theorem exists_alphaSeq_eq_wordDoubleSeq {w : List (Fin (m + 1))} (hw : GoodWord w) :
    ∃! q : ℝ, q ∈ Set.Ioc 1 ((m : ℝ) + 1) ∧ alphaSeq m q = wordDoubleSeq w := by
  refine exists_alphaSeq_eq (goodWord_pos_m hw) (wordDoubleSeq_isDoublyInfinite hw).1 fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (wordDoubleSeq_shift_bounds hw n hn).2.le

/-- Every admissible limit sequence `D^∞(w)` belongs to `𝒰'_{m,q}` for the base `q` with
`α(q) = D^∞(w)`. -/
theorem wordDoubleSeq_mem_univoqueSeqSet {w : List (Fin (m + 1))} (hw : GoodWord w) {q : ℝ}
    (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hα : alphaSeq m q = wordDoubleSeq w) :
    wordDoubleSeq w ∈ univoqueSeqSet m q := by
  rw [mem_univoqueSeqSet_iff_shift hq, hα]
  refine ⟨fun n _ ↦ (wordDoubleSeq_shift_bounds hw (n + 1) (by omega)).2, fun n _ ↦ ?_⟩
  rw [← qReflect_qReflect (wordDoubleSeq w), toLex_qReflect_lt_iff, qReflect_qReflect]
  exact (wordDoubleSeq_shift_bounds hw (n + 1) (by omega)).1

end WordDoubling

end NumberTheory.QExpansion
