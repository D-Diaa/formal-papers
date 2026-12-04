module

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.ListDecodableDeletionCode.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supersequence Enumeration, LCS Ball Bounds, and Fractional Binomial-Entropy Bounds

This module establishes exact supersequence enumeration over arbitrary finite alphabets together
with universal $q$-ary and sharp binary supersequence bounds, longest-common-subsequence ball
cardinality bounds, and fractional ceiling binomial-entropy bounds:

1. **Levenshtein–Hirschberg exact supersequence identity (`TauCeti.superseqFinset`,
   `TauCeti.superseqCountSum`, `TauCeti.card_superseqFinset_eq_superseqCountSum`)**: proves that
   for every nonempty word `s : Fin ℓ → α` (`1 ≤ ℓ`) over a finite alphabet `α` of size `q`, the
   number of words `u : Fin m → α` containing `List.ofFn s` as a subsequence depends only on
   `(q, m, ℓ)` and equals $\sum_{t = \ell}^m \binom{t - 1}{\ell - 1} q^{m - t} (q - 1)^{t - \ell}$.
2. **Universal $q$-ary and sharp binary supersequence bounds
   (`TauCeti.superseqCountSum_le_pow_mul_choose`, `TauCeti.card_superseqFinset_le_pow_mul_choose`,
   `TauCeti.superseqCountSum_two_le`, `TauCeti.card_superseqFinset_two_le`,
   `TauCeti.card_superseqFinset_two_le_mul_choose`,
   `TauCeti.mul_choose_pred_le_sub_mul_choose_iff`)**: proves $\le q^{m - \ell} \binom{m}{\ell}$
   for all `1 ≤ ℓ`, proves $\le (m - \ell + 1) \binom{m - 1}{\ell - 1} \le (m - \ell + 1)
   \binom{m}{\ell}$ for binary alphabets when `m + 1 ≤ 2 * ℓ`, and characterizes when the stricter
   factor `m - ℓ` holds (`ℓ ≤ (m - ℓ) ^ 2`).
3. **LCS ball cardinality and fractional ceiling binomial bounds (`TauCeti.wordOfList`,
   `TauCeti.card_filter_le_wordLcsLen_le`, `TauCeti.qaryEntropyBase_two_one_sub`,
   `TauCeti.choose_ceil_one_sub_le_rpow_mul_shift`,
   `TauCeti.choose_ceil_one_sub_le_two_rpow`)**: bounds the number of length-`m` words sharing a
   common subsequence of length `ℓ` with a fixed word and bounds
   $\binom{m}{\lceil(1 - \delta)m\rceil}$ in terms of binary Shannon entropy.

## Main declarations

- `TauCeti.superseqFinset`, `TauCeti.superseqFinset_def`, `TauCeti.mem_superseqFinset_iff`
- `TauCeti.superseqCountSum`, `TauCeti.superseqCountSum_def`,
  `TauCeti.card_superseqFinset_eq_superseqCountSum`
- `TauCeti.superseqCountSum_le_pow_mul_choose`, `TauCeti.card_superseqFinset_le_pow_mul_choose`,
  `TauCeti.superseqCountSum_two_le`, `TauCeti.card_superseqFinset_two_le`,
  `TauCeti.card_superseqFinset_two_le_mul_choose`, `TauCeti.mul_choose_pred_le_sub_mul_choose_iff`
- `TauCeti.wordOfList`, `TauCeti.wordOfList_def`, `TauCeti.ofFn_wordOfList`,
  `TauCeti.card_filter_le_wordLcsLen_le`
- `TauCeti.qaryEntropyBase_two_one_sub`, `TauCeti.choose_ceil_one_sub_le_rpow_mul_shift`,
  `TauCeti.choose_ceil_one_sub_le_two_rpow`
-/

@[expose] public section

open Finset Function Set
open scoped List

namespace TauCeti

/-! ### Exact Levenshtein–Hirschberg supersequence enumeration -/

section SupersequenceEnumeration

/-- Finset of all length-`m` words `u : Fin m → α` containing `List.ofFn s` as a subsequence. -/
def superseqFinset {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) {ℓ : ℕ}
    (s : Fin ℓ → α) : Finset (Fin m → α) :=
  Finset.univ.filter fun u ↦ List.ofFn s <+ List.ofFn u

/-- Definitional unfolding of `TauCeti.superseqFinset`. -/
theorem superseqFinset_def {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) {ℓ : ℕ}
    (s : Fin ℓ → α) :
    superseqFinset m s = Finset.univ.filter fun u ↦ List.ofFn s <+ List.ofFn u := rfl

/-- Membership characterization for `superseqFinset m s`. -/
@[simp, grind =]
theorem mem_superseqFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {m ℓ : ℕ}
    {s : Fin ℓ → α} {u : Fin m → α} :
    u ∈ superseqFinset m s ↔ List.ofFn s <+ List.ofFn u := by
  simp [superseqFinset_def]

/-- Closed-form Levenshtein–Hirschberg sum
$\sum_{t = \ell}^m \binom{t - 1}{\ell - 1} q^{m - t} (q - 1)^{t - \ell}$. -/
def superseqCountSum (q m ℓ : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc ℓ m, (t - 1).choose (ℓ - 1) * q ^ (m - t) * (q - 1) ^ (t - ℓ)

/-- Definitional unfolding of `TauCeti.superseqCountSum`. -/
theorem superseqCountSum_def (q m ℓ : ℕ) :
    superseqCountSum q m ℓ =
      ∑ t ∈ Finset.Icc ℓ m, (t - 1).choose (ℓ - 1) * q ^ (m - t) * (q - 1) ^ (t - ℓ) := rfl

private lemma cons_sublist_cons_same {α : Type*} (a : α) (s w : List α) :
    a :: s <+ a :: w ↔ s <+ w := by
  constructor
  · intro h
    cases h with
    | cons _ hsw => exact (List.sublist_cons_self a s).trans hsw
    | cons_cons _ hsw => exact hsw
  · exact fun h ↦ h.cons_cons a

private lemma cons_sublist_cons_ne {α : Type*} {a x : α} (hne : a ≠ x) (s w : List α) :
    a :: s <+ x :: w ↔ a :: s <+ w := by
  constructor
  · intro h
    cases h with
    | cons _ hsw => exact hsw
    | cons_cons _ _ => exact absurd rfl hne
  · exact fun h ↦ h.cons x

private lemma superseqCountSum_zero_mid {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    superseqCountSum q 0 ℓ = 0 := by
  rw [superseqCountSum_def]
  have hemp : Finset.Icc ℓ 0 = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.sum_empty]

private lemma superseqCountSum_succ_one (q m : ℕ) :
    superseqCountSum q (m + 1) 1 = q ^ m + (q - 1) * superseqCountSum q m 1 := by
  rw [superseqCountSum_def, superseqCountSum_def]
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, pow_zero, mul_one,
    Nat.add_sub_cancel]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
  · intro u hu; rw [Finset.mem_Icc] at hu
    exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have ht1 : t - 1 = (t - 2) + 1 := by omega
    have hm1 : m + 1 - t = m - (t - 1) := by omega
    have hpow : (q - 1) ^ (t - 1) = (q - 1) * (q - 1) ^ (t - 1 - 1) := by
      conv_lhs => rw [ht1]
      rw [pow_succ', show t - 2 = t - 1 - 1 by omega]
    rw [hm1, hpow]
    ring

private lemma superseqCountSum_succ_succ (q m r : ℕ) (hr : 1 ≤ r) :
    superseqCountSum q (m + 1) (r + 1) =
      superseqCountSum q m r + (q - 1) * superseqCountSum q m (r + 1) := by
  rw [superseqCountSum_def, superseqCountSum_def, superseqCountSum_def, Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  have hbij : ∑ t ∈ Finset.Icc (r + 1) (m + 1),
        (t - 1).choose r * q ^ (m + 1 - t) * (q - 1) ^ (t - (r + 1)) =
      ∑ u ∈ Finset.Icc r m, u.choose r * q ^ (m - u) * (q - 1) ^ (u - r) := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro u hu; rw [Finset.mem_Icc] at hu
      exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht
      have h1 : m + 1 - t = m - (t - 1) := by omega
      have h2 : t - (r + 1) = t - 1 - r := by omega
      rw [h1, h2]
  rw [hbij]
  have hpascal : ∀ u ∈ Finset.Icc r m,
      u.choose r * q ^ (m - u) * (q - 1) ^ (u - r) =
        (u - 1).choose (r - 1) * q ^ (m - u) * (q - 1) ^ (u - r) +
          (u - 1).choose r * q ^ (m - u) * (q - 1) ^ (u - r) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hu1 : (u - 1) + 1 = u := by omega
    have hr1 : (r - 1) + 1 = r := by omega
    have hch : u.choose r = (u - 1).choose (r - 1) + (u - 1).choose r := by
      simpa [hu1, hr1] using Nat.choose_succ_succ (u - 1) (r - 1)
    rw [hch]
    ring
  rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
  congr 1
  by_cases hrm : r ≤ m
  · have hsplit : Finset.Icc r m = insert r (Finset.Icc (r + 1) m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hzero : (r - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, zero_mul, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hexp : u - r = (u - (r + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  · have hemp1 : Finset.Icc r m = ∅ := Finset.Icc_eq_empty hrm
    have hemp2 : Finset.Icc (r + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp1, hemp2, Finset.sum_empty, Finset.sum_empty]

/-- **Levenshtein–Hirschberg exact supersequence count**: for every finite alphabet `α`, every
`m : ℕ`, and every word `s : Fin ℓ → α` of positive length `1 ≤ ℓ`, the number of words
`u : Fin m → α` containing `List.ofFn s` as a subsequence equals
`superseqCountSum (Fintype.card α) m ℓ`, independent of the letters of `s`. -/
theorem card_superseqFinset_eq_superseqCountSum {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → α) :
    (superseqFinset m s).card = superseqCountSum (Fintype.card α) m ℓ := by
  induction m generalizing ℓ with
  | zero =>
    rw [superseqCountSum_zero_mid hℓ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_superseqFinset_iff] at hu
    have hlen := hu.length_le
    simp only [List.length_ofFn] at hlen
    omega
  | succ m ih =>
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun p ↦ by simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    have hofFn_cons : ∀ (a : α) (w : Fin m → α),
        List.ofFn (Fin.cons a w) = a :: List.ofFn w := by
      intro a w
      rw [List.ofFn_succ]
      rfl
    have hcard_prod : (superseqFinset (m + 1) s).card =
        ((Finset.univ : Finset (α × (Fin m → α))).filter
          fun p ↦ List.ofFn s <+ p.1 :: List.ofFn p.2).card := by
      refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
      · intro u hu
        rw [mem_superseqFinset_iff] at hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcons : Fin.cons (e.symm u).1 (e.symm u).2 = u := e.apply_symm_apply u
        have hofFn : List.ofFn u = (e.symm u).1 :: List.ofFn (e.symm u).2 := by
          conv_lhs => rw [← hcons]
          exact hofFn_cons _ _
        rwa [← hofFn]
      · intro u₁ _ u₂ _ heq
        exact e.symm.injective heq
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [mem_superseqFinset_iff]
        change List.ofFn s <+ List.ofFn (Fin.cons p.1 p.2)
        rw [hofFn_cons]
        exact hp.2
    rw [hcard_prod]
    have hsplit_a : ((Finset.univ : Finset (α × (Fin m → α))).filter
          fun p ↦ List.ofFn s <+ p.1 :: List.ofFn p.2).card =
        ∑ x : α, ((Finset.univ : Finset (Fin m → α)).filter
          fun w ↦ List.ofFn s <+ x :: List.ofFn w).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    rw [hsplit_a, ← Finset.add_sum_erase Finset.univ
      (fun x : α ↦ ((Finset.univ : Finset (Fin m → α)).filter
        fun w ↦ List.ofFn s <+ x :: List.ofFn w).card) (Finset.mem_univ (s 0))]
    have hs_ofFn : List.ofFn s = s 0 :: List.ofFn (Fin.tail s) := by
      rw [List.ofFn_succ]; rfl
    have hsame : ((Finset.univ : Finset (Fin m → α)).filter
          fun w ↦ List.ofFn s <+ s 0 :: List.ofFn w) =
        (Finset.univ : Finset (Fin m → α)).filter
          fun w ↦ List.ofFn (Fin.tail s) <+ List.ofFn w := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hs_ofFn]
      exact cons_sublist_cons_same (s 0) (List.ofFn (Fin.tail s)) (List.ofFn w)
    have hdiff : ∀ x ∈ Finset.univ.erase (s 0),
        ((Finset.univ : Finset (Fin m → α)).filter
          fun w ↦ List.ofFn s <+ x :: List.ofFn w).card = (superseqFinset m s).card := by
      intro x hx
      congr 1
      have hne : s 0 ≠ x := (Finset.mem_erase.mp hx).1.symm
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_superseqFinset_iff]
      conv_lhs => rw [hs_ofFn]
      rw [cons_sublist_cons_ne hne, ← hs_ofFn]
    rw [hsame, Finset.sum_congr rfl hdiff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (s 0)), Finset.card_univ, smul_eq_mul,
      ih (Nat.succ_pos r) s]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have huniv : ((Finset.univ : Finset (Fin m → α)).filter
            fun w ↦ List.ofFn (Fin.tail s) <+ List.ofFn w) = Finset.univ := by
        ext w; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, superseqCountSum_succ_one]
    · change (superseqFinset m (Fin.tail s)).card + _ = _
      rw [ih hr (Fin.tail s), superseqCountSum_succ_succ _ _ _ hr]

end SupersequenceEnumeration

/-! ### Universal $q$-ary and sharp binary supersequence bounds -/

section SupersequenceBounds

private lemma sum_Icc_choose_pred (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ t ∈ Finset.Icc ℓ m, (t - 1).choose (ℓ - 1) = m.choose ℓ := by
  induction m with
  | zero =>
    have hemp : Finset.Icc ℓ 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    by_cases hle : ℓ ≤ m + 1
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · have h1 : Finset.Icc (m + 1) (m + 1) = {m + 1} := Finset.Icc_self (m + 1)
        rw [h1, Finset.sum_singleton, Nat.add_sub_cancel, Nat.choose_self, Nat.choose_self]
      · have hsplit : Finset.Icc ℓ (m + 1) = insert (m + 1) (Finset.Icc ℓ m) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
        have hℓ1 : (ℓ - 1) + 1 = ℓ := by omega
        have hch : (m + 1).choose ℓ = m.choose (ℓ - 1) + m.choose ℓ := by
          simpa [hℓ1] using Nat.choose_succ_succ m (ℓ - 1)
        linarith
    · have hemp : Finset.Icc ℓ (m + 1) = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

/-- Universal $q$-ary upper bound on `superseqCountSum`: for `1 ≤ ℓ`,
`superseqCountSum q m ℓ ≤ q ^ (m - ℓ) * m.choose ℓ`. -/
theorem superseqCountSum_le_pow_mul_choose (q m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    superseqCountSum q m ℓ ≤ q ^ (m - ℓ) * m.choose ℓ := by
  rw [superseqCountSum_def, ← sum_Icc_choose_pred m ℓ hℓ, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  have hpow : (q - 1) ^ (t - ℓ) ≤ q ^ (t - ℓ) := Nat.pow_le_pow_left (Nat.sub_le q 1) (t - ℓ)
  calc
    (t - 1).choose (ℓ - 1) * q ^ (m - t) * (q - 1) ^ (t - ℓ)
        ≤ (t - 1).choose (ℓ - 1) * q ^ (m - t) * q ^ (t - ℓ) :=
      Nat.mul_le_mul_left _ hpow
    _ = (t - 1).choose (ℓ - 1) * (q ^ (m - t) * q ^ (t - ℓ)) := by ring
    _ = (t - 1).choose (ℓ - 1) * q ^ (m - ℓ) := by
      rw [← pow_add, show m - t + (t - ℓ) = m - ℓ by omega]
    _ = q ^ (m - ℓ) * (t - 1).choose (ℓ - 1) := by ring

/-- Universal $q$-ary upper bound on `(superseqFinset m s).card`. -/
theorem card_superseqFinset_le_pow_mul_choose {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → α) :
    (superseqFinset m s).card ≤ (Fintype.card α) ^ (m - ℓ) * m.choose ℓ := by
  rw [card_superseqFinset_eq_superseqCountSum m hℓ s]
  exact superseqCountSum_le_pow_mul_choose (Fintype.card α) m ℓ hℓ

private lemma mul_choose_eq_choose_mul (n k : ℕ) (hk : k ≤ n) :
    (n - k + 1) * (n + 1).choose k = (n + 1) * n.choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have h1 := Nat.add_one_mul_choose_eq n r
    have h3 : (n + 1).choose (r + 1) = n.choose r + n.choose (r + 1) := Nat.choose_succ_succ n r
    have h4 : (n - (r + 1) + 1) + (r + 1) = n + 1 := by omega
    have h5 : ((n - (r + 1) + 1) + (r + 1)) * (n + 1).choose (r + 1) =
        (n + 1) * (n.choose r + n.choose (r + 1)) := by rw [h4, h3]
    nlinarith

private lemma two_term_mono_step {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (ht_ge : ℓ ≤ t) (ht2 : t + 2 ≤ 2 * ℓ) :
    2 * (t - 1).choose (ℓ - 1) ≤ t.choose (ℓ - 1) := by
  have ht1 : (t - 1) + 1 = t := by omega
  have hsub : (t - 1) - (ℓ - 1) + 1 = t - ℓ + 1 := by omega
  have hid := mul_choose_eq_choose_mul (t - 1) (ℓ - 1) (by omega)
  rw [ht1, hsub] at hid
  have h2le : 2 * (t - ℓ + 1) ≤ t := by omega
  have hpos : 0 < t - ℓ + 1 := by omega
  nlinarith

/-- Sharp binary supersequence bound: for `1 ≤ ℓ ≤ m` with `m + 1 ≤ 2 * ℓ` (`ℓ > m / 2`),
`superseqCountSum 2 m ℓ ≤ (m - ℓ + 1) * (m - 1).choose (ℓ - 1)`. -/
theorem superseqCountSum_two_le {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (h2ℓ : m + 1 ≤ 2 * ℓ) :
    superseqCountSum 2 m ℓ ≤ (m - ℓ + 1) * (m - 1).choose (ℓ - 1) := by
  rw [superseqCountSum_def]
  have hterm : ∀ t ∈ Finset.Icc ℓ m,
      (t - 1).choose (ℓ - 1) * 2 ^ (m - t) * (2 - 1) ^ (t - ℓ) ≤ (m - 1).choose (ℓ - 1) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    simp only [Nat.reduceSub, one_pow, mul_one]
    suffices ∀ d t, ℓ ≤ t → t + d = m →
        (t - 1).choose (ℓ - 1) * 2 ^ d ≤ (m - 1).choose (ℓ - 1) from
      this (m - t) t ht.1 (by omega)
    intro d
    induction d with
    | zero =>
      intro t _ htm
      have htm' : t = m := by omega
      subst htm'; simp
    | succ d ih =>
      intro t ht_ge htd
      have ht2 : t + 2 ≤ 2 * ℓ := by omega
      have hstep := two_term_mono_step hℓ ht_ge ht2
      calc
        (t - 1).choose (ℓ - 1) * 2 ^ (d + 1)
            = (2 * (t - 1).choose (ℓ - 1)) * 2 ^ d := by ring
        _ ≤ t.choose (ℓ - 1) * 2 ^ d := Nat.mul_le_mul_right _ hstep
        _ = ((t + 1) - 1).choose (ℓ - 1) * 2 ^ d := by simp
        _ ≤ (m - 1).choose (ℓ - 1) := ih (t + 1) (by omega) (by omega)
  calc
    ∑ t ∈ Finset.Icc ℓ m, (t - 1).choose (ℓ - 1) * 2 ^ (m - t) * (2 - 1) ^ (t - ℓ)
        ≤ ∑ _ ∈ Finset.Icc ℓ m, (m - 1).choose (ℓ - 1) := Finset.sum_le_sum hterm
    _ = (Finset.Icc ℓ m).card * (m - 1).choose (ℓ - 1) := by simp
    _ = (m - ℓ + 1) * (m - 1).choose (ℓ - 1) := by
      rw [Nat.card_Icc, show m + 1 - ℓ = m - ℓ + 1 by omega]

/-- Sharp binary supersequence bound on `(superseqFinset m s).card` over any 2-letter alphabet. -/
theorem card_superseqFinset_two_le {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (h2ℓ : m + 1 ≤ 2 * ℓ)
    (s : Fin ℓ → α) :
    (superseqFinset m s).card ≤ (m - ℓ + 1) * (m - 1).choose (ℓ - 1) := by
  rw [card_superseqFinset_eq_superseqCountSum m hℓ s, hα]
  exact superseqCountSum_two_le hℓ hℓm h2ℓ

/-- Corollary replacing `(m - 1).choose (ℓ - 1)` by `m.choose ℓ` in the binary bound. -/
theorem card_superseqFinset_two_le_mul_choose {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (h2ℓ : m + 1 ≤ 2 * ℓ)
    (s : Fin ℓ → α) :
    (superseqFinset m s).card ≤ (m - ℓ + 1) * m.choose ℓ := by
  refine (card_superseqFinset_two_le hα hℓ hℓm h2ℓ s).trans (Nat.mul_le_mul_left _ ?_)
  have hm1 : m = (m - 1) + 1 := by omega
  have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
  conv_rhs => rw [hm1, hℓ1]
  rw [Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

/-- Exact criterion comparing `(m - ℓ + 1) * (m - 1).choose (ℓ - 1)` with `(m - ℓ) * m.choose ℓ`:
for `1 ≤ ℓ ≤ m`,
`(m - ℓ + 1) * (m - 1).choose (ℓ - 1) ≤ (m - ℓ) * m.choose ℓ ↔ ℓ ≤ (m - ℓ) ^ 2`. -/
theorem mul_choose_pred_le_sub_mul_choose_iff {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (m - ℓ + 1) * (m - 1).choose (ℓ - 1) ≤ (m - ℓ) * m.choose ℓ ↔ ℓ ≤ (m - ℓ) ^ 2 := by
  have hm_pos : 0 < m := by omega
  have hch_pos : 0 < m.choose ℓ := Nat.choose_pos hℓm
  have hid : m * (m - 1).choose (ℓ - 1) = ℓ * m.choose ℓ := by
    have h1 := Nat.add_one_mul_choose_eq (m - 1) (ℓ - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
    rw [hm1, hℓ1] at h1
    linarith
  constructor
  · intro hle
    have hmul := Nat.mul_le_mul_left m hle
    have hlhs : m * ((m - ℓ + 1) * (m - 1).choose (ℓ - 1)) =
        (m - ℓ + 1) * (m * (m - 1).choose (ℓ - 1)) := by ring
    rw [hlhs, hid] at hmul
    have hrhs : m * ((m - ℓ) * m.choose ℓ) = ((m - ℓ) * m) * m.choose ℓ := by ring
    have hlhs2 : (m - ℓ + 1) * (ℓ * m.choose ℓ) = ((m - ℓ + 1) * ℓ) * m.choose ℓ := by ring
    rw [hlhs2, hrhs] at hmul
    have h1 := Nat.le_of_mul_le_mul_right hmul hch_pos
    have hsub : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓm
    nlinarith
  · intro hsq
    have hsub : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓm
    have h1 : (m - ℓ + 1) * ℓ ≤ (m - ℓ) * m := by nlinarith
    have hmul := Nat.mul_le_mul_right (m.choose ℓ) h1
    have hlhs : ((m - ℓ + 1) * ℓ) * m.choose ℓ =
        m * ((m - ℓ + 1) * (m - 1).choose (ℓ - 1)) := by
      calc
        ((m - ℓ + 1) * ℓ) * m.choose ℓ = (m - ℓ + 1) * (ℓ * m.choose ℓ) := by ring
        _ = (m - ℓ + 1) * (m * (m - 1).choose (ℓ - 1)) := by rw [← hid]
        _ = m * ((m - ℓ + 1) * (m - 1).choose (ℓ - 1)) := by ring
    have hrhs : ((m - ℓ) * m) * m.choose ℓ = m * ((m - ℓ) * m.choose ℓ) := by ring
    rw [hlhs, hrhs] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hm_pos

end SupersequenceBounds

/-! ### LCS ball cardinality and fractional binomial-entropy bounds -/

section LcsBallAndEntropy

/-- Converts a list `l : List α` of certified length `l.length = ℓ` into a word `Fin ℓ → α`. -/
def wordOfList {α : Type*} {ℓ : ℕ} (l : List α) (hl : l.length = ℓ) : Fin ℓ → α :=
  fun i ↦ l[i.1]'(by omega)

/-- Definitional unfolding of `TauCeti.wordOfList`. -/
theorem wordOfList_def {α : Type*} {ℓ : ℕ} (l : List α) (hl : l.length = ℓ) (i : Fin ℓ) :
    wordOfList l hl i = l[i.1]'(by omega) := rfl

/-- `List.ofFn` recovers the underlying list of `wordOfList l hl`. -/
@[simp, grind =]
theorem ofFn_wordOfList {α : Type*} {ℓ : ℕ} (l : List α) (hl : l.length = ℓ) :
    List.ofFn (wordOfList l hl) = l :=
  List.ext_getElem (by rw [List.length_ofFn, hl]) fun i _ _ ↦ by
    rw [List.getElem_ofFn, wordOfList_def]

/-- For every fixed word `u : Fin m → α` and `1 ≤ ℓ`, the number of words `v : Fin m → α`
satisfying `ℓ ≤ wordLcsLen u v` is at most `m.choose ℓ * superseqCountSum (Fintype.card α) m ℓ`. -/
theorem card_filter_le_wordLcsLen_le {α : Type*} [Fintype α]
    {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : Fin m → α) :
    (Finset.univ.filter fun v : Fin m → α ↦ ℓ ≤ wordLcsLen u v).card ≤
      m.choose ℓ * superseqCountSum (Fintype.card α) m ℓ := by
  classical
  let subs : List (List α) := (List.ofFn u).sublistsLen ℓ
  have hsubs_len : subs.length = m.choose ℓ := by
    simp [subs, List.length_sublistsLen]
  have hcov : (Finset.univ.filter fun v : Fin m → α ↦ ℓ ≤ wordLcsLen u v) ⊆
      subs.toFinset.biUnion fun s ↦
        if hs : s.length = ℓ then superseqFinset m (wordOfList s hs) else ∅ := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases le_wordLcsLen_iff.mp hv.2 with ⟨s, hsu, hsv, hslen⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsu, hslen⟩), ?_⟩
    simp only [hslen, ↓reduceDIte, mem_superseqFinset_iff, ofFn_wordOfList]
    exact hsv
  calc
    (Finset.univ.filter fun v : Fin m → α ↦ ℓ ≤ wordLcsLen u v).card
        ≤ (subs.toFinset.biUnion fun s ↦
            if hs : s.length = ℓ then superseqFinset m (wordOfList s hs) else ∅).card :=
      Finset.card_le_card hcov
    _ ≤ ∑ s ∈ subs.toFinset,
          (if hs : s.length = ℓ then superseqFinset m (wordOfList s hs) else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ subs.toFinset, superseqCountSum (Fintype.card α) m ℓ := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with hs
      · rw [card_superseqFinset_eq_superseqCountSum m hℓ]
      · simp
    _ = subs.toFinset.card * superseqCountSum (Fintype.card α) m ℓ := by simp
    _ ≤ subs.length * superseqCountSum (Fintype.card α) m ℓ :=
      Nat.mul_le_mul_right _ (List.toFinset_card_le subs)
    _ = m.choose ℓ * superseqCountSum (Fintype.card α) m ℓ := by rw [hsubs_len]

/-- Symmetry `Real.qaryEntropyBase 2 (1 - x) = Real.qaryEntropyBase 2 x`. -/
theorem qaryEntropyBase_two_one_sub (x : ℝ) :
    Real.qaryEntropyBase 2 (1 - x) = Real.qaryEntropyBase 2 x := by
  rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat]
  have h1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  rw [h1]
  ring_nf

private lemma choose_mul_pow_one_sub_le_one {m ℓ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓm : ℓ ≤ m) :
    (m.choose ℓ : ℝ) * (1 - δ) ^ ℓ * δ ^ (m - ℓ) ≤ 1 := by
  have hsum : ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ((1 - δ) ^ j * δ ^ (m - j)) = 1 := by
    have h := add_pow (1 - δ) δ m
    rw [sub_add_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm
  have h1mp : 0 < 1 - δ := by linarith
  have hle := Finset.single_le_sum
    (f := fun j ↦ (m.choose j : ℝ) * ((1 - δ) ^ j * δ ^ (m - j)))
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓm))
  linarith [hle.trans_eq hsum,
    show (m.choose ℓ : ℝ) * ((1 - δ) ^ ℓ * δ ^ (m - ℓ)) =
      (m.choose ℓ : ℝ) * (1 - δ) ^ ℓ * δ ^ (m - ℓ) by ring]

private lemma two_rpow_qaryEntropyBase_two_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) =
      (1 - δ) ^ (-(1 - δ) * (m : ℝ)) * δ ^ (-δ * (m : ℝ)) := by
  have h1mp : 0 < 1 - δ := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1mp, Real.log_rpow hδ0, Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat]
  have h21 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  rw [h21]
  simp only [Real.logb]
  field_simp [hlog2]
  ring

/-- Fractional ceiling binomial bound: for `m : ℕ`, `δ ∈ (0, 1)`, and `ℓ = ⌈(1 - δ) * m⌉₊`,
`(m.choose ℓ : ℝ) ≤ 2 ^ (m * h(δ)) * (δ / (1 - δ)) ^ (ℓ - (1 - δ) * m)`. -/
theorem choose_ceil_one_sub_le_rpow_mul_shift (m : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (m.choose ⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
        (δ / (1 - δ)) ^ ((⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) - (1 - δ) * (m : ℝ)) := by
  set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
  have h1mp : 0 < 1 - δ := by linarith
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith)
  have hbin := choose_mul_pow_one_sub_le_one hδ0 hδ1 hℓm
  rw [two_rpow_qaryEntropyBase_two_eq hδ0 hδ1 m, Real.div_rpow hδ0.le h1mp.le]
  set θ : ℝ := (ℓ : ℝ) - (1 - δ) * (m : ℝ)
  have h1 : (1 - δ) ^ (-(1 - δ) * (m : ℝ)) / (1 - δ) ^ θ = (1 - δ) ^ (-(ℓ : ℝ)) := by
    rw [← Real.rpow_sub h1mp]
    congr 1; dsimp [θ]; ring
  have h2 : δ ^ (-δ * (m : ℝ)) * δ ^ θ = δ ^ (-((m - ℓ : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hδ0, Nat.cast_sub hℓm]
    congr 1; dsimp [θ]; ring
  have hrhs : (1 - δ) ^ (-(1 - δ) * (m : ℝ)) * δ ^ (-δ * (m : ℝ)) * (δ ^ θ / (1 - δ) ^ θ) =
      ((1 - δ) ^ ℓ * δ ^ (m - ℓ))⁻¹ := by
    calc
      (1 - δ) ^ (-(1 - δ) * (m : ℝ)) * δ ^ (-δ * (m : ℝ)) * (δ ^ θ / (1 - δ) ^ θ)
          = ((1 - δ) ^ (-(1 - δ) * (m : ℝ)) / (1 - δ) ^ θ) *
              (δ ^ (-δ * (m : ℝ)) * δ ^ θ) := by ring
      _ = (1 - δ) ^ (-(ℓ : ℝ)) * δ ^ (-((m - ℓ : ℕ) : ℝ)) := by rw [h1, h2]
      _ = ((1 - δ) ^ ℓ)⁻¹ * (δ ^ (m - ℓ))⁻¹ := by
        rw [Real.rpow_neg h1mp.le, Real.rpow_natCast, Real.rpow_neg hδ0.le, Real.rpow_natCast]
      _ = ((1 - δ) ^ ℓ * δ ^ (m - ℓ))⁻¹ := by rw [mul_inv]
  rw [hrhs, inv_eq_one_div, le_div_iff₀ (by positivity)]
  linarith

/-- For `m : ℕ` and `δ ∈ (0, 1 / 2]`, `(m.choose ⌈(1 - δ) * m⌉₊ : ℝ) ≤ 2 ^ (m * h(δ))`. -/
theorem choose_ceil_one_sub_le_two_rpow (m : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (m.choose ⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) := by
  have hlt1 : δ < 1 := by linarith
  have hbase := choose_ceil_one_sub_le_rpow_mul_shift m hδ0 hlt1
  have hθ0 : 0 ≤ (⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) - (1 - δ) * (m : ℝ) :=
    sub_nonneg.mpr (Nat.le_ceil _)
  have hrat_le : δ / (1 - δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow_le : (δ / (1 - δ)) ^ ((⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) - (1 - δ) * (m : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by positivity) hrat_le hθ0
  calc
    (m.choose ⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ)
        ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
            (δ / (1 - δ)) ^ ((⌈(1 - δ) * (m : ℝ)⌉₊ : ℝ) - (1 - δ) * (m : ℝ)) := hbase
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) * 1 :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) := mul_one _

end LcsBallAndEntropy

end TauCeti
