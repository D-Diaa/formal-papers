/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.Kneading
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Order.PiLex

import PaperLib.Dynamics.IntervalMap.MarkovPartition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Lex
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Milnor–Thurston Parity Kneading Coordinates and Periodic Tent Realization

This module embeds the alternating Milnor–Thurston unimodal kneading order into both standard
lexicographic order on base-$3$ parity-adjusted digit sequences (`kneadingParityDigit`) and the
usual real order via the base-$4$ kneading coordinate (`kneadingParityCoord`), establishes
unimodal itinerary monotonicity for `kneadingParityCoord`, proves periodic binary itinerary
realization for the full tent map via its two-branch Markov partition, and demonstrates strict
order separation against the tent kneading invariant.

## Main declarations

* **Lexicographic rank and parity-digit order embeddings**:
  `kneadingSymbol_rank_strictMono`, `kneadingSymbol_lt_iff_rank_lt`,
  `kneadingSymbol_rank_lexOrder_strictMono`, `kneadingSymbol_rank_lexOrder_lt_iff`,
  `kneadingSymbol_rank_finLex_strictMono`, `kneadingSymbol_rank_list_strictMono`,
  `kneadingParityDigit`, `kneadingParityDigit_lt_three`,
  `kneadingLt_iff_lex_kneadingParityDigit`, and `kneadingLe_iff_lex_kneadingParityDigit`.
* **Real kneading coordinate and tent-map periodic realization**:
  `kneadingParityCoord`, `summable_kneadingParityCoord`, `kneadingParityCoord_nonneg`,
  `kneadingParityCoord_le_two_thirds`, `kneadingLt_iff_kneadingParityCoord_lt`,
  `kneadingLe_iff_kneadingParityCoord_le`, `kneadingParityCoord_injective`,
  `kneadingParityCoord_itinerary_monotone`, `exists_periodic_binary_tent_realization`, and
  `kneadingParityCoord_tailConstSeq_L_R_lt_tentMap`.
-/

public section

namespace PaperLib.Dynamics.IntervalMap

open _root_.Dynamics

/-! ### 1. Kneading Symbol Rank, Lexicographic Orders, and Parity Coordinates -/

section KneadingRankOrder

/-- Numerical rank `Dynamics.Kneading.Symbol.rank` is strictly monotone on `Kneading.Symbol`. -/
theorem kneadingSymbol_rank_strictMono : StrictMono Kneading.Symbol.rank := by
  intro a b hab
  cases a <;> cases b <;> first | exact absurd hab (by decide) | decide

/-- Equivalence between `Kneading.Symbol` order and numerical rank order. -/
@[simp, grind =]
theorem kneadingSymbol_lt_iff_rank_lt (a b : Kneading.Symbol) :
    a < b ↔ a.rank < b.rank :=
  kneadingSymbol_rank_strictMono.lt_iff_lt

/-- Lexicographic rank strict monotonicity: mapping `s : Lex (ℕ → Kneading.Symbol)` to
`toLex (fun n ↦ (ofLex s n).rank)` in `Lex (ℕ → ℕ)` is strictly monotone. -/
theorem kneadingSymbol_rank_lexOrder_strictMono :
    StrictMono (fun s : Lex (ℕ → Kneading.Symbol) ↦ toLex (fun n ↦ (ofLex s n).rank)) := by
  intro s t hst
  rcases hst with ⟨i, hpre, hlt⟩
  refine ⟨i, fun j hj ↦ ?_, kneadingSymbol_rank_strictMono hlt⟩
  exact congrArg Kneading.Symbol.rank (hpre j hj)

/-- Exact iff characterization of `kneadingSymbol_rank_lexOrder_strictMono`. -/
theorem kneadingSymbol_rank_lexOrder_lt_iff (s t : Lex (ℕ → Kneading.Symbol)) :
    toLex (fun n ↦ (ofLex s n).rank) < toLex (fun n ↦ (ofLex t n).rank) ↔ s < t :=
  kneadingSymbol_rank_lexOrder_strictMono.lt_iff_lt

/-- Finite-prefix lexicographic rank strict monotonicity on `Lex (Fin n → Kneading.Symbol)`. -/
theorem kneadingSymbol_rank_finLex_strictMono (n : ℕ) :
    StrictMono (fun w : Lex (Fin n → Kneading.Symbol) ↦ toLex (fun i ↦ (ofLex w i).rank)) := by
  intro w₁ w₂ hw
  rcases hw with ⟨i, hpre, hlt⟩
  refine ⟨i, fun j hj ↦ ?_, kneadingSymbol_rank_strictMono hlt⟩
  exact congrArg Kneading.Symbol.rank (hpre j hj)

/-- Word-level lexicographic rank strict monotonicity on `List Kneading.Symbol`. -/
theorem kneadingSymbol_rank_list_strictMono :
    StrictMono (fun w : List Kneading.Symbol ↦ w.map Kneading.Symbol.rank) := by
  intro w₁ w₂ hw
  have hlex : List.Lex (· < ·) w₁ w₂ := (List.lt_iff_lex_lt w₁ w₂).mp hw
  clear hw
  refine (List.lt_iff_lex_lt (w₁.map Kneading.Symbol.rank)
    (w₂.map Kneading.Symbol.rank)).mpr ?_
  induction hlex with
  | nil => exact List.Lex.nil
  | cons _ ih => exact List.Lex.cons ih
  | rel h => exact List.Lex.rel (kneadingSymbol_rank_strictMono h)

/-- Parity-adjusted kneading rank digit in $\{0, 1, 2\}$ of $s \in \Sigma^{\mathbb{N}}$ at index
$n \in \mathbb{N}$: equal to `rank (s n)` when `#_R(s, n)` is even, and `2 - rank (s n)` when
`#_R(s, n)` is odd. -/
@[expose] def kneadingParityDigit (s : Kneading.Seq) (n : ℕ) : ℕ :=
  if Even (Kneading.countR s n) then (s n).rank else 2 - (s n).rank

/-- Definitional unfolding of `kneadingParityDigit`. -/
lemma kneadingParityDigit_def (s : Kneading.Seq) (n : ℕ) :
    kneadingParityDigit s n =
      if Even (Kneading.countR s n) then (s n).rank else 2 - (s n).rank := rfl

/-- Every parity-adjusted kneading rank digit lies in $\{0, 1, 2\}$, hence is strictly less than
$3$. -/
theorem kneadingParityDigit_lt_three (s : Kneading.Seq) (n : ℕ) :
    kneadingParityDigit s n < 3 := by
  rw [kneadingParityDigit_def]
  have hle : (s n).rank ≤ 2 := by cases s n <;> decide
  split_ifs <;> omega

private lemma rank_le_two (a : Kneading.Symbol) : a.rank ≤ 2 := by cases a <;> decide

private lemma kneadingParityDigit_eq_iff_of_prefix {s t : Kneading.Seq} {i : ℕ}
    (hpre : ∀ j < i, s j = t j) :
    kneadingParityDigit s i = kneadingParityDigit t i ↔ s i = t i := by
  have hcnt : Kneading.countR s i = Kneading.countR t i := Kneading.countR_congr hpre
  rw [kneadingParityDigit_def, kneadingParityDigit_def, hcnt]
  split_ifs with he
  · exact ⟨fun h ↦ Kneading.Symbol.rank_injective h, fun h ↦ h ▸ rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h1 := rank_le_two (s i)
    have h2 := rank_le_two (t i)
    exact Kneading.Symbol.rank_injective (by omega)

/-- Exact equivalence between the alternating Milnor–Thurston kneading order `kneadingLt` and
the standard lexicographic order on `Lex (ℕ → ℕ)` applied to `kneadingParityDigit`. -/
theorem kneadingLt_iff_lex_kneadingParityDigit (s t : Kneading.Seq) :
    Kneading.kneadingLt s t ↔
      toLex (kneadingParityDigit s) < toLex (kneadingParityDigit t) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨n, hpre, hcmp⟩
    refine ⟨n, fun i hi ↦ ?_, ?_⟩
    · change kneadingParityDigit s i = kneadingParityDigit t i
      have hcnt : Kneading.countR s i = Kneading.countR t i :=
        Kneading.countR_congr fun j hj ↦ hpre j (hj.trans hi)
      simp only [kneadingParityDigit_def, hcnt, hpre i hi]
    · change kneadingParityDigit s n < kneadingParityDigit t n
      have hcnt : Kneading.countR s n = Kneading.countR t n := Kneading.countR_congr hpre
      rw [kneadingParityDigit_def, kneadingParityDigit_def, hcnt]
      rcases hcmp with ⟨he, hlt⟩ | ⟨ho, hlt⟩
      · have het : Even (Kneading.countR t n) := hcnt ▸ he
        simp only [het, ↓reduceIte]
        exact kneadingSymbol_rank_strictMono hlt
      · have hne : ¬ Even (Kneading.countR t n) := hcnt ▸ (Nat.not_even_iff_odd.mpr ho)
        simp only [hne, ↓reduceIte]
        have h1 := rank_le_two (s n)
        have h2 := rank_le_two (t n)
        have hr : (t n).rank < (s n).rank := kneadingSymbol_rank_strictMono hlt
        omega
  · rcases h with ⟨n, hpre, hlt⟩
    change kneadingParityDigit s n < kneadingParityDigit t n at hlt
    have hpre_sym : ∀ i < n, s i = t i := fun i hi ↦ by
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        have hp : ∀ j < i, s j = t j := fun j hj ↦ ih j hj (hj.trans hi)
        exact (kneadingParityDigit_eq_iff_of_prefix hp).mp (hpre i hi)
    have hcnt : Kneading.countR s n = Kneading.countR t n := Kneading.countR_congr hpre_sym
    rw [kneadingParityDigit_def, kneadingParityDigit_def, hcnt] at hlt
    rcases Nat.even_or_odd (Kneading.countR s n) with he | ho
    · have het : Even (Kneading.countR t n) := hcnt ▸ he
      simp only [het, ↓reduceIte] at hlt
      exact Kneading.kneadingLt_of_even_prefix hpre_sym he
        ((kneadingSymbol_lt_iff_rank_lt _ _).mpr hlt)
    · have hos : ¬ Even (Kneading.countR s n) := Nat.not_even_iff_odd.mpr ho
      have hot : ¬ Even (Kneading.countR t n) := hcnt ▸ hos
      simp only [hot, ↓reduceIte] at hlt
      have h1 := rank_le_two (s n)
      have h2 := rank_le_two (t n)
      exact Kneading.kneadingLt_of_odd_prefix hpre_sym ho
        ((kneadingSymbol_lt_iff_rank_lt _ _).mpr (by omega))

/-- Nonstrict kneading order `kneadingLe` coincides with `≤` on `Lex (ℕ → ℕ)` under
`kneadingParityDigit`. -/
theorem kneadingLe_iff_lex_kneadingParityDigit (s t : Kneading.Seq) :
    Kneading.kneadingLe s t ↔
      toLex (kneadingParityDigit s) ≤ toLex (kneadingParityDigit t) := by
  have heq : s = t ↔ toLex (kneadingParityDigit s) = toLex (kneadingParityDigit t) := by
    refine ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun n ↦ ?_⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      exact (kneadingParityDigit_eq_iff_of_prefix ih).mp (congrFun (congrArg ofLex h) n)
  rw [Kneading.kneadingLe_def, le_iff_eq_or_lt, heq, kneadingLt_iff_lex_kneadingParityDigit]
  exact Iff.rfl

/-- Base-$4$ Milnor–Thurston real kneading coordinate
$\theta_4(s) = \sum_{n=0}^{\infty} d_n(s) / 4^{n+1} \in [0, 2/3]$. -/
@[expose] noncomputable def kneadingParityCoord (s : Kneading.Seq) : ℝ :=
  ∑' n : ℕ, (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `kneadingParityCoord`. -/
lemma kneadingParityCoord_def (s : Kneading.Seq) :
    kneadingParityCoord s = ∑' n : ℕ, (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1) := rfl

/-- The base-$4$ series defining `kneadingParityCoord s` is summable. -/
theorem summable_kneadingParityCoord (s : Kneading.Seq) :
    Summable (fun n : ℕ ↦ (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
    have hs := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    refine hs.congr fun n ↦ ?_
    rw [pow_succ']
    ring
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hd : (kneadingParityDigit s n : ℝ) ≤ 2 := by
    exact_mod_cast Nat.lt_succ_iff.mp (kneadingParityDigit_lt_three s n)
  calc
    (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1)
        ≤ 2 / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hd (by positivity)
    _ = 2 * (1 / 4 : ℝ) ^ (n + 1) := by rw [one_div, inv_pow]; ring

/-- The base-$4$ kneading coordinate `kneadingParityCoord s` is nonnegative. -/
theorem kneadingParityCoord_nonneg (s : Kneading.Seq) : 0 ≤ kneadingParityCoord s := by
  rw [kneadingParityCoord_def]
  exact tsum_nonneg fun _ ↦ by positivity

/-- The base-$4$ kneading coordinate `kneadingParityCoord s` is at most $2/3$. -/
theorem kneadingParityCoord_le_two_thirds (s : Kneading.Seq) :
    kneadingParityCoord s ≤ 2 / 3 := by
  rw [kneadingParityCoord_def]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have hle : ∑' n : ℕ, (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1) ≤
      ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
    refine (summable_kneadingParityCoord s).tsum_le_tsum (fun n ↦ ?_) hgeom
    have hd : (kneadingParityDigit s n : ℝ) ≤ 2 := by
      exact_mod_cast Nat.lt_succ_iff.mp (kneadingParityDigit_lt_three s n)
    calc
      (kneadingParityDigit s n : ℝ) / (4 : ℝ) ^ (n + 1)
          ≤ 2 / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hd (by positivity)
      _ = 2 * (1 / 4 : ℝ) ^ (n + 1) := by rw [one_div, inv_pow]; ring
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [pow_succ']; ring
  have hsum : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n = 2 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact hle.trans_eq hsum

private lemma kneadingParityCoord_tail_lt (s : Kneading.Seq) (N : ℕ) :
    ∑' k : ℕ, (kneadingParityDigit s (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1) <
      1 / (4 : ℝ) ^ (N + 1) := by
  have hgeom : Summable (fun k : ℕ ↦ (2 / (4 : ℝ) ^ (N + 2)) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have hs_tail : Summable
      (fun k : ℕ ↦ (kneadingParityDigit s (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    have hd : (kneadingParityDigit s (N + 1 + k) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.lt_succ_iff.mp (kneadingParityDigit_lt_three s (N + 1 + k))
    have hpow : (4 : ℝ) ^ (N + 1 + k + 1) = (4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k := by
      rw [show N + 1 + k + 1 = (N + 2) + k by omega, pow_add]
    rw [hpow]
    calc
      (kneadingParityDigit s (N + 1 + k) : ℝ) / ((4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k)
          ≤ 2 / ((4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hd (by positivity)
      _ = (2 / (4 : ℝ) ^ (N + 2)) * (1 / 4 : ℝ) ^ k := by
            rw [one_div, inv_pow]; ring
  have hle : ∑' k : ℕ, (kneadingParityDigit s (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1) ≤
      ∑' k : ℕ, (2 / (4 : ℝ) ^ (N + 2)) * (1 / 4 : ℝ) ^ k := by
    refine hs_tail.tsum_le_tsum (fun k ↦ ?_) hgeom
    have hd : (kneadingParityDigit s (N + 1 + k) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.lt_succ_iff.mp (kneadingParityDigit_lt_three s (N + 1 + k))
    have hpow : (4 : ℝ) ^ (N + 1 + k + 1) = (4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k := by
      rw [show N + 1 + k + 1 = (N + 2) + k by omega, pow_add]
    rw [hpow]
    calc
      (kneadingParityDigit s (N + 1 + k) : ℝ) / ((4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k)
          ≤ 2 / ((4 : ℝ) ^ (N + 2) * (4 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hd (by positivity)
      _ = (2 / (4 : ℝ) ^ (N + 2)) * (1 / 4 : ℝ) ^ k := by
            rw [one_div, inv_pow]; ring
  have hsum : ∑' k : ℕ, (2 / (4 : ℝ) ^ (N + 2)) * (1 / 4 : ℝ) ^ k =
      (2 / 3 : ℝ) * (1 / (4 : ℝ) ^ (N + 1)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
    ring
  have hpos : (0 : ℝ) < 1 / (4 : ℝ) ^ (N + 1) := by positivity
  linarith

private lemma kneadingParityCoord_split (s : Kneading.Seq) (N : ℕ) :
    kneadingParityCoord s =
      (∑ i ∈ Finset.range N, (kneadingParityDigit s i : ℝ) / (4 : ℝ) ^ (i + 1)) +
        (kneadingParityDigit s N : ℝ) / (4 : ℝ) ^ (N + 1) +
        ∑' k : ℕ, (kneadingParityDigit s (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1) := by
  rw [kneadingParityCoord_def]
  have h1 := ((summable_kneadingParityCoord s).sum_add_tsum_nat_add (N + 1)).symm
  have htail : ∑' i : ℕ, (kneadingParityDigit s (i + (N + 1)) : ℝ) / (4 : ℝ) ^ (i + (N + 1) + 1) =
      ∑' k : ℕ, (kneadingParityDigit s (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1) := by
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_comm k (N + 1)]
  rw [h1, Finset.sum_range_succ, htail]

private lemma kneadingParityCoord_lt_of_kneadingLt {s t : Kneading.Seq}
    (h : Kneading.kneadingLt s t) : kneadingParityCoord s < kneadingParityCoord t := by
  obtain ⟨N, hpre, hlt⟩ := (kneadingLt_iff_lex_kneadingParityDigit s t).mp h
  change kneadingParityDigit s N < kneadingParityDigit t N at hlt
  rw [kneadingParityCoord_split s N, kneadingParityCoord_split t N]
  have hsum_pre :
      (∑ i ∈ Finset.range N, (kneadingParityDigit s i : ℝ) / (4 : ℝ) ^ (i + 1)) =
        ∑ i ∈ Finset.range N, (kneadingParityDigit t i : ℝ) / (4 : ℝ) ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have heq : kneadingParityDigit s i = kneadingParityDigit t i := hpre i hiN
    rw [heq]
  rw [hsum_pre]
  have hdig : (kneadingParityDigit s N : ℝ) + 1 ≤ (kneadingParityDigit t N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have htail_s := kneadingParityCoord_tail_lt s N
  have htail_t_nonneg :
      0 ≤ ∑' k : ℕ, (kneadingParityDigit t (N + 1 + k) : ℝ) / (4 : ℝ) ^ (N + 1 + k + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have hstep : (kneadingParityDigit s N : ℝ) / (4 : ℝ) ^ (N + 1) + 1 / (4 : ℝ) ^ (N + 1) ≤
      (kneadingParityDigit t N : ℝ) / (4 : ℝ) ^ (N + 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hdig (by positivity)
  linarith

/-- Strict Milnor–Thurston kneading order `kneadingLt` is faithfully encoded by the strict real
order on `kneadingParityCoord`. -/
theorem kneadingLt_iff_kneadingParityCoord_lt (s t : Kneading.Seq) :
    Kneading.kneadingLt s t ↔ kneadingParityCoord s < kneadingParityCoord t := by
  refine ⟨kneadingParityCoord_lt_of_kneadingLt, fun hlt ↦ ?_⟩
  rcases Kneading.kneadingLt_trichotomous s t with hst | rfl | hts
  · exact hst
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (kneadingParityCoord_lt_of_kneadingLt hts) (lt_asymm hlt)

/-- Nonstrict kneading order `kneadingLe` is faithfully encoded by `≤` on `kneadingParityCoord`.
-/
theorem kneadingLe_iff_kneadingParityCoord_le (s t : Kneading.Seq) :
    Kneading.kneadingLe s t ↔ kneadingParityCoord s ≤ kneadingParityCoord t := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · rcases h with rfl | hlt
    · exact le_rfl
    · exact (kneadingLt_iff_kneadingParityCoord_lt s t).mp hlt |>.le
  · rcases Kneading.kneadingLt_trichotomous s t with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl rfl
    · exact absurd ((kneadingLt_iff_kneadingParityCoord_lt t s).mp hgt) (not_lt_of_ge hle)

/-- `kneadingParityCoord` is injective on `Kneading.Seq`. -/
theorem kneadingParityCoord_injective : Function.Injective kneadingParityCoord := fun s t h ↦
  Kneading.kneadingLe_antisymm
    ((kneadingLe_iff_kneadingParityCoord_le s t).mpr h.le)
    ((kneadingLe_iff_kneadingParityCoord_le t s).mpr h.ge)

/-- Unimodal itinerary monotonicity transported to `kneadingParityCoord`: for any map $f$ strictly
increasing on $(-\infty, c]$ and strictly decreasing on $[c, \infty)$,
$x \mapsto \theta_4(I_f(x))$ is monotonically nondecreasing. -/
theorem kneadingParityCoord_itinerary_monotone {f : ℝ → ℝ} {c : ℝ}
    (hL : StrictMonoOn f (Set.Iic c)) (hR : StrictAntiOn f (Set.Ici c)) :
    Monotone (fun x : ℝ ↦ kneadingParityCoord (Kneading.itinerary f c x)) :=
  fun _ _ hxy ↦
    (kneadingLe_iff_kneadingParityCoord_le _ _).mp (Kneading.kneadingLe_itinerary_of_le hL hR hxy)

end KneadingRankOrder

/-! ### 2. Periodic Binary Tent Realization and Kneading Separation -/

section TentRealization

private lemma isMarkovCoveringRel_tentMap_halves :
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
    IsMarkovCoveringRel _root_.Dynamics.tentMap a b (fun _ _ ↦ True) := by
  rw [isMarkovCoveringRel_iff]
  intro s t _
  rw [coversInterval_iff]
  intro y hy
  fin_cases s <;> fin_cases t <;>
    simp only [Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte] at hy ⊢
  · refine ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [_root_.Dynamics.tentMap_apply, abs_of_nonpos (by linarith [hy.2])]
    ring
  · refine ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [_root_.Dynamics.tentMap_apply, abs_of_nonpos (by linarith [hy.1, hy.2])]
    ring
  · refine ⟨1 - y / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    rw [_root_.Dynamics.tentMap_apply, abs_of_nonneg (by linarith [hy.2])]
    ring
  · refine ⟨1 - y / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    rw [_root_.Dynamics.tentMap_apply, abs_of_nonneg (by linarith [hy.1, hy.2])]
    ring

/-- Realization of periodic binary itineraries for `Dynamics.tentMap` via the Markov halves
$[0, 1/2]$ and $[1/2, 1]$. -/
theorem exists_periodic_binary_tent_realization (ω : ℕ → Fin 2) {n : ℕ} (hn : 1 ≤ n)
    (hper : Function.IsPeriodicPt oneSidedShift n ω) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.IsPeriodicPt _root_.Dynamics.tentMap n x ∧
      ∀ k : ℕ, (_root_.Dynamics.tentMap^[k]) x ∈
        if ω k = 0 then Set.Icc (0 : ℝ) (1 / 2) else Set.Icc (1 / 2 : ℝ) 1 := by
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
  have hab : IsNondegenerateIntervalFamily a b := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hcov : IsMarkovCoveringRel _root_.Dynamics.tentMap a b (fun _ _ ↦ True) :=
    isMarkovCoveringRel_tentMap_halves
  obtain ⟨x, -, hx_per, hx_itin⟩ :=
    exists_isPeriodicPt_and_hasInfiniteItinerary_of_isMarkovAdmissible hn hab
      continuous_tentMap hcov (fun _ ↦ trivial) hper
  have hx0 : x ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 := hx_itin 0
    rw [Function.iterate_zero_apply] at h0
    by_cases hω : ω 0 = 0 <;> simp only [a, b, hω, ↓reduceIte] at h0
    · exact ⟨h0.1, h0.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h0.1, h0.2⟩
  refine ⟨x, hx0, hx_per, fun k ↦ ?_⟩
  have hk := hx_itin k
  by_cases hω : ω k = 0 <;> simp only [a, b, hω, ↓reduceIte] at hk ⊢ <;> exact hk

/-- Strict kneading-coordinate separation: the non-shift-maximal sequence $L R^\infty$ has
strictly smaller `kneadingParityCoord` than the kneading invariant of the full tent map. -/
theorem kneadingParityCoord_tailConstSeq_L_R_lt_tentMap :
    ¬ Kneading.IsShiftMaximal (Kneading.tailConstSeq [Kneading.Symbol.L] Kneading.Symbol.R) ∧
      kneadingParityCoord (Kneading.tailConstSeq [Kneading.Symbol.L] Kneading.Symbol.R) <
        kneadingParityCoord (Kneading.kneadingInvariant _root_.Dynamics.tentMap (1 / 2)) := by
  refine ⟨Kneading.not_isShiftMaximal_tailConstSeq_L_R, ?_⟩
  rw [Kneading.kneadingInvariant_tentMap, ← kneadingLt_iff_kneadingParityCoord_lt]
  exact Kneading.kneadingLt_of_even_prefix (n := 0)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by simp) (by simp)

end TentRealization

end PaperLib.Dynamics.IntervalMap

end
