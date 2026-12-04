/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.AbelianBalance
public import PaperLib.Combinatorics.Words.AbelianComplexity
public import PaperLib.Combinatorics.Words.StandardSequence
public import PaperLib.Combinatorics.Words.SturmianPalindrome
public import PaperLib.Combinatorics.Words.SturmianRotation
public import PaperLib.Combinatorics.Words.SturmianWords
public import PaperLib.Dynamics.SymbolicDynamics.SturmianFactor

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Lattice.Nat

/-!
# Sturmian Complexity, Balance Function, Abelian Complexity, Frequencies, and Substitution Law

This module develops (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the
factor balance function (`InfiniteWord.balanceFun`) bridged to `InfiniteWord.IsBalancedWord`, the
exact action of elementary binary substitutions `σ_d : 0 ↦ 0^d 1, 1 ↦ 0` on characteristic
Sturmian words (`InfiniteWord.elemSubst_characteristicSturmian`), and the exact invariants of
irrational characteristic Sturmian words (`B_w(n) = 1`, `oneSidedAbelianComplexity w n = 2`,
`IsBalancedWord w 1`, `HasLetterFrequency`, complementing
`oneSidedComplexity_characteristicSturmian` and `characteristicSturmian_not_eventually_periodic`).

## Main definitions

* `InfiniteWord.balanceFun`: factor balance function $B_w(n)$ over arbitrary decidable alphabets.

## Main results

* `InfiniteWord.isBalancedWord_iff_forall_balanceFun_le`,
  `InfiniteWord.natAbs_count_false_sub_eq_natAbs_count_true`,
  `InfiniteWord.hasLetterFrequency_bool_of_true_tendsto`: balance-function characterization of
  `IsBalancedWord` and binary frequency determination from `1`-density.
* `InfiniteWord.eq_of_elemSubst_comp_eq`, `InfiniteWord.elemSubst_characteristicSturmian`:
  uniqueness of two-step `σ_{d₁} ∘ σ_{d₂}` fixed points and the substitution formula
  $\sigma_d(c_\psi) = c_{(1 - \psi)/(d + 1 - d\psi)}$.
* `InfiniteWord.characteristicSturmian_eq_sturmianSeq`: bridge between `List.characteristicSturmian`
  and `Dynamics.sturmianSeq`.
* `InfiniteWord.isSturmianOneSided_characteristicSturmian`,
  `InfiniteWord.isBalancedWord_characteristicSturmian`,
  `InfiniteWord.oneSidedAbelianComplexity_characteristicSturmian`,
  `InfiniteWord.balanceFun_characteristicSturmian`,
  `InfiniteWord.hasLetterFrequency_characteristicSturmian`,
  `InfiniteWord.letterFrequency_characteristicSturmian_true`,
  `InfiniteWord.letterFrequency_characteristicSturmian_false`,
  `InfiniteWord.elemSubst_fibonacciWord_witness`:
  exact Sturmian invariants and joint non-vacuity realization on `List.fibonacciWord`.

## References

* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications **90**, Cambridge University Press, 2002, Ch. 2,
  doi:10.1017/CBO9781107326019, ISBN 978-0-521-81220-7.
* J. Berstel, A. Lauve, C. Reutenauer, and F. V. Saliola, *Combinatorics on Words: Christoffel
  Words and Repetitions in Words*, CRM Monograph Series **27**, American Mathematical Society,
  2009, ISBN 978-0-8218-4480-9.
* M. Morse and G. A. Hedlund, *Symbolic dynamics II. Sturmian trajectories*, Amer. J. Math. **62**
  (1940), 1–42, doi:10.2307/2371431.
* E. M. Coven and G. A. Hedlund, *Sequences with minimal block growth*, Math. Systems Theory **7**
  (1973), 138–153, doi:10.1007/BF01762232.

## Tags

Sturmian words, balance function, abelian complexity, letter frequency, elementary substitution
-/

public section

open Filter List

namespace InfiniteWord

/-! ### 1. Balance Function and Binary Letter Frequencies -/

section Invariants

private lemma count_false_add_count_true (u : List Bool) :
    u.count false + u.count true = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp <;> omega

/-- Difference in `false` (`0`) counts equals difference in `true` (`1`) counts for binary words
of equal length. -/
theorem natAbs_count_false_sub_eq_natAbs_count_true {u v : List Bool} (hlen : u.length = v.length) :
    Int.natAbs ((u.count false : ℤ) - (v.count false : ℤ)) =
      Int.natAbs ((u.count true : ℤ) - (v.count true : ℤ)) := by
  have hu := count_false_add_count_true u
  have hv := count_false_add_count_true v
  have hneg : (u.count false : ℤ) - (v.count false : ℤ) =
      -((u.count true : ℤ) - (v.count true : ℤ)) := by omega
  rw [hneg, Int.natAbs_neg]

private lemma length_mem_balanceSet {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    n ∈ {C : ℕ | ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w n,
      ∀ v ∈ oneSidedLanguageOfLength w n,
      Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C} := by
  intro a u hu v hv
  have hlu : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
  have hlv : v.length = n := length_eq_of_mem_oneSidedLanguageOfLength hv
  have hcu : u.count a ≤ n := hlu ▸ List.count_le_length
  have hcv : v.count a ≤ n := hlv ▸ List.count_le_length
  omega

/-- The balance function `B_w(n)` of a one-sided infinite word `w : ℕ → α`, recording the minimum
`C : ℕ` bounding `||u|_a - |v|_a|` over all letters `a : α` and length-`n` factors `u, v`
of `w`. -/
@[expose]
noncomputable def balanceFun {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) : ℕ :=
  sInf {C : ℕ | ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w n,
    ∀ v ∈ oneSidedLanguageOfLength w n,
    Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C}

/-- Definitional expansion of `InfiniteWord.balanceFun`. -/
theorem balanceFun_def {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    balanceFun w n =
      sInf {C : ℕ | ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w n,
        ∀ v ∈ oneSidedLanguageOfLength w n,
        Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C} :=
  rfl

private lemma balanceFun_spec {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w n, ∀ v ∈ oneSidedLanguageOfLength w n,
      Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ balanceFun w n :=
  Nat.sInf_mem ⟨n, length_mem_balanceSet w n⟩

/-- The balance function vanishes at factor length `0`. -/
@[simp] theorem balanceFun_zero {α : Type*} [DecidableEq α] (w : ℕ → α) :
    balanceFun w 0 = 0 := by
  have h0 : (0 : ℕ) ∈
      {C : ℕ | ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w 0,
        ∀ v ∈ oneSidedLanguageOfLength w 0,
        Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C} := by
    intro a u hu v hv
    simp only [oneSidedLanguageOfLength_zero, Set.mem_singleton_iff] at hu hv
    subst hu hv
    simp
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Upper bound on `balanceFun w n` from a uniform bound on length-`n` factor count differences. -/
theorem balanceFun_le_of_forall {α : Type*} [DecidableEq α] {w : ℕ → α} {n C : ℕ}
    (h : ∀ a : α, ∀ u ∈ oneSidedLanguageOfLength w n, ∀ v ∈ oneSidedLanguageOfLength w n,
      Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C) :
    balanceFun w n ≤ C :=
  Nat.sInf_le h

/-- Lower bound on `balanceFun w n` from a letter `a` and a pair of length-`n` factors. -/
theorem le_balanceFun_of_exists {α : Type*} [DecidableEq α] {w : ℕ → α} {n C : ℕ}
    (h : ∃ a : α, ∃ u ∈ oneSidedLanguageOfLength w n, ∃ v ∈ oneSidedLanguageOfLength w n,
      C ≤ Int.natAbs ((u.count a : ℤ) - (v.count a : ℤ))) :
    C ≤ balanceFun w n := by
  obtain ⟨a, u, hu, v, hv, hle⟩ := h
  exact hle.trans (balanceFun_spec w n a u hu v hv)

/-- `IsBalancedWord w C` holds iff `balanceFun w n ≤ C` for every `n : ℕ`. -/
theorem isBalancedWord_iff_forall_balanceFun_le {α : Type*} [DecidableEq α]
    {w : ℕ → α} {C : ℕ} :
    IsBalancedWord w C ↔ ∀ n : ℕ, balanceFun w n ≤ C := by
  rw [isBalancedWord_iff]
  refine ⟨fun h n ↦ balanceFun_le_of_forall fun a u hu v hv ↦ ?_, fun h a ↦ ?_⟩
  · have h1 := (isBalancedOnLetter_iff_language.mp (h a)) n u hu v hv
    have h2 := (isBalancedOnLetter_iff_language.mp (h a)) n v hv u hu
    omega
  · refine isBalancedOnLetter_iff_language.mpr fun n u hu v hv ↦ ?_
    have hb := (balanceFun_spec w n a u hu v hv).trans (h n)
    omega

/-- For a binary word `w : ℕ → Bool`, if the prefix `true`-density tends to `r`, then `w` admits
the canonical letter-frequency distribution `fun b ↦ if b then r else 1 - r`. -/
theorem hasLetterFrequency_bool_of_true_tendsto {w : ℕ → Bool} {r : ℝ}
    (htrue : Filter.Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count true : ℝ) / (n : ℝ))
      Filter.atTop (nhds r)) :
    HasLetterFrequency w (fun b : Bool ↦ if b then r else 1 - r) := by
  rw [hasLetterFrequency_iff]
  intro a
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ 1 - ((infSlice w 0 n).count true : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 - r)) :=
      tendsto_const_nhds.sub htrue
    refine hsub.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hsum : (infSlice w 0 n).count false + (infSlice w 0 n).count true = n := by
      simpa [length_infSlice] using count_false_add_count_true (infSlice w 0 n)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hreal : ((infSlice w 0 n).count false : ℝ) + ((infSlice w 0 n).count true : ℝ) =
        (n : ℝ) := by
      exact_mod_cast hsum
    field_simp [hn0]
    linarith
  · simpa using htrue

end Invariants

/-! ### 2. Characteristic Sturmian Substitution Law -/

section SubstitutionLaw

private def doubleSubstIter (d₁ d₂ : ℕ) : ℕ → List Bool
  | 0 => [false]
  | k + 1 => List.elemSubst d₁ (List.elemSubst d₂ (doubleSubstIter d₁ d₂ k))

private lemma length_doubleSubstIter (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (k : ℕ) :
    k + 1 ≤ (doubleSubstIter d₁ d₂ k).length := by
  induction k with
  | zero => simp [doubleSubstIter]
  | succ k ih =>
    simp only [doubleSubstIter, List.length_elemSubst, List.count_false_elemSubst]
    have hsum := count_false_add_count_true (doubleSubstIter d₁ d₂ k)
    have hge1 : (doubleSubstIter d₁ d₂ k).length ≤
        d₂ * (doubleSubstIter d₁ d₂ k).count false + (doubleSubstIter d₁ d₂ k).count true := by
      have hmul : (doubleSubstIter d₁ d₂ k).count false ≤
          d₂ * (doubleSubstIter d₁ d₂ k).count false :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hge2 : (doubleSubstIter d₁ d₂ k).length ≤
        d₁ * (d₂ * (doubleSubstIter d₁ d₂ k).count false +
          (doubleSubstIter d₁ d₂ k).count true) :=
      hge1.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega

private lemma infPrefix_doubleSubstIter {w : ℕ → Bool} {d₁ d₂ : ℕ}
    (hw0 : w 0 = false) (hfix : elemSubst d₁ (elemSubst d₂ w) = w) (k : ℕ) :
    infPrefix w (doubleSubstIter d₁ d₂ k).length = doubleSubstIter d₁ d₂ k := by
  induction k with
  | zero =>
    simp [doubleSubstIter, infPrefix_one, hw0]
  | succ k ih =>
    have hsub := infPrefix_elemSubst d₁ (elemSubst d₂ w)
      (List.elemSubst d₂ (doubleSubstIter d₁ d₂ k)).length
    have hsub₂ := infPrefix_elemSubst d₂ w (doubleSubstIter d₁ d₂ k).length
    rw [ih] at hsub₂
    rw [hsub₂, hfix] at hsub
    exact hsub

/-- **Fixed-point uniqueness for `elemSubst d₁ ∘ elemSubst d₂`**: for `1 ≤ d₁` and `1 ≤ d₂`,
there is at most one infinite word `w : ℕ → Bool` starting with `false` that satisfies
`elemSubst d₁ (elemSubst d₂ w) = w`. -/
theorem eq_of_elemSubst_comp_eq {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {w₁ w₂ : ℕ → Bool} (hw₁0 : w₁ 0 = false) (hw₂0 : w₂ 0 = false)
    (hfix₁ : elemSubst d₁ (elemSubst d₂ w₁) = w₁)
    (hfix₂ : elemSubst d₁ (elemSubst d₂ w₂) = w₂) :
    w₁ = w₂ := by
  funext n
  have hlt : n < (doubleSubstIter d₁ d₂ n).length := by
    have := length_doubleSubstIter d₁ d₂ hd₁ hd₂ n
    omega
  have h₁ := congrArg (fun l : List Bool ↦ l[n]?)
    (infPrefix_doubleSubstIter hw₁0 hfix₁ n)
  have h₂ := congrArg (fun l : List Bool ↦ l[n]?)
    (infPrefix_doubleSubstIter hw₂0 hfix₂ n)
  rw [List.getElem?_eq_getElem (by simpa using hlt), getElem_infPrefix] at h₁ h₂
  exact Option.some.inj (h₁.trans h₂.symm)

private lemma count_true_infPrefix_characteristicSturmian {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1)
    (m : ℕ) :
    ((infPrefix (List.characteristicSturmian ψ) m).count true : ℤ) =
      ⌊((m + 1 : ℕ) : ℝ) * ψ⌋ := by
  have hshift : ∀ k : ℕ, List.prefixCount (List.lowerSturmian ψ) (k + 1) =
      (if List.lowerSturmian ψ 0 then 1 else 0) +
        List.prefixCount (List.characteristicSturmian ψ) k := by
    intro k
    induction k with
    | zero => simp [List.prefixCount_succ]
    | succ k ih =>
      rw [List.prefixCount_succ, ih, List.prefixCount_succ, List.characteristicSturmian_def]
      omega
  have h0 : List.lowerSturmian ψ 0 = false := List.lowerSturmian_zero hψ0 hψ1
  have hpref : (infPrefix (List.characteristicSturmian ψ) m).count true =
      List.prefixCount (List.characteristicSturmian ψ) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [infPrefix_succ, List.count_append, List.count_singleton, ih, List.prefixCount_succ]
      cases List.characteristicSturmian ψ m <;> simp
  have hlow := List.prefixCount_lowerSturmian hψ0 hψ1 (m + 1)
  rw [hpref]
  rw [hshift m, h0] at hlow
  simpa using hlow

private lemma characteristicSturmian_eq_iff_floor_lt {θ : ℝ} {N : ℕ} :
    List.characteristicSturmian θ N = true ↔
      ⌊((N + 1 : ℕ) : ℝ) * θ⌋ < ⌊((N + 2 : ℕ) : ℝ) * θ⌋ := by
  rw [List.characteristicSturmian_def, List.lowerSturmian_def]
  simp only [gt_iff_lt, decide_eq_true_eq]

private lemma characteristicSturmian_eq_false_iff_floor_eq {θ : ℝ} (hθ0 : 0 ≤ θ) {N : ℕ} :
    List.characteristicSturmian θ N = false ↔
      ⌊((N + 2 : ℕ) : ℝ) * θ⌋ = ⌊((N + 1 : ℕ) : ℝ) * θ⌋ := by
  have hle : ⌊((N + 1 : ℕ) : ℝ) * θ⌋ ≤ ⌊((N + 2 : ℕ) : ℝ) * θ⌋ := by
    refine Int.floor_mono ?_
    have hnat : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + 1 ≤ N + 2)
    exact mul_le_mul_of_nonneg_right hnat hθ0
  rw [List.characteristicSturmian_def, List.lowerSturmian_def]
  simp only [gt_iff_lt, decide_eq_false_iff_not, not_lt]
  rw [show N + 1 + 1 = N + 2 from rfl]
  omega

private lemma floor_mul_div_eq {A B D : ℝ} (hD : 0 < D) {q : ℤ}
    (hlo : (q : ℝ) * D ≤ A * B) (hhi : A * B < ((q + 1 : ℤ) : ℝ) * D) :
    ⌊A * (B / D)⌋ = q := by
  rw [show A * (B / D) = (A * B) / D by ring, Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hD).mpr hlo, (div_lt_iff₀ hD).mpr ?_⟩
  simpa using hhi

/-- **Substitution action on characteristic Sturmian words**: for every `1 ≤ d` and every
irrational slope `ψ ∈ (0, 1)`, applying `InfiniteWord.elemSubst d` (`0 ↦ 0^d 1, 1 ↦ 0`) to
`List.characteristicSturmian ψ` produces `List.characteristicSturmian θ` where
`θ = (1 - ψ) / (d + 1 - d * ψ)`. -/
theorem elemSubst_characteristicSturmian {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ}
    (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (hψ_irr : Irrational ψ) :
    elemSubst d (List.characteristicSturmian ψ) =
      List.characteristicSturmian ((1 - ψ) / ((d : ℝ) + 1 - (d : ℝ) * ψ)) := by
  -- Step 1: Set up the transformed slope `θ = (1 - ψ) / D` and prefix length sequence `L m`.
  set D : ℝ := (d : ℝ) + 1 - (d : ℝ) * ψ
  set θ : ℝ := (1 - ψ) / D
  have hD_pos : 0 < D := by
    have : (0 : ℝ) ≤ (d : ℝ) * (1 - ψ) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
    dsimp [D]; linarith
  have hD_gt_one : 1 < D := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmul : 1 - ψ ≤ (d : ℝ) * (1 - ψ) := le_mul_of_one_le_left (by linarith) hd1
    dsimp [D]; linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hD_pos.le
  let c : ℕ → Bool := List.characteristicSturmian ψ
  let L : ℕ → ℕ := fun m ↦ (List.elemSubst d (infPrefix c m)).length
  have hL0 : L 0 = 0 := by simp [L]
  have hLstep : ∀ m : ℕ, L (m + 1) = L m + (if c m then 1 else d + 1) := fun m ↦ by
    dsimp [L]
    rw [infPrefix_succ, List.elemSubst_append, List.length_append]
    cases c m <;> simp
  have hLmono : ∀ m : ℕ, L m < L (m + 1) := fun m ↦ by
    rw [hLstep]
    split_ifs <;> omega
  have hL_unbounded : ∀ N : ℕ, ∃ m : ℕ, N < L (m + 1) := fun N ↦ by
    induction N with
    | zero => exact ⟨0, by rw [hLstep 0, hL0]; split_ifs <;> omega⟩
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, lt_of_le_of_lt hm (hLmono (m + 1))⟩
  -- Step 2: Locate arbitrary index `N` inside the unique block `[L m₀, L (m₀ + 1))`.
  funext N
  obtain ⟨m, hm_lt⟩ := hL_unbounded N
  let m₀ := Nat.find (⟨m, hm_lt⟩ : ∃ k : ℕ, N < L (k + 1))
  have hm₀_lt : N < L (m₀ + 1) := Nat.find_spec (⟨m, hm_lt⟩ : ∃ k : ℕ, N < L (k + 1))
  have hm₀_ge : L m₀ ≤ N := by
    by_cases hm0 : m₀ = 0
    · simp [hm0, hL0]
    · have hlt : m₀ - 1 < m₀ := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one
      have hnot := Nat.find_min (⟨m, hm_lt⟩ : ∃ j : ℕ, N < L (j + 1)) hlt
      rw [show m₀ - 1 + 1 = m₀ by omega] at hnot
      exact Nat.le_of_not_lt hnot
  obtain ⟨r, hN_eq⟩ := Nat.exists_eq_add_of_le hm₀_ge
  have hr_lt : r < (if c m₀ then 1 else d + 1) := by
    have := hLstep m₀
    omega
  have hpref_m1 : infPrefix (elemSubst d c) (L (m₀ + 1)) =
      List.elemSubst d (infPrefix c m₀) ++ List.elemSubst d [c m₀] := by
    have h1 : infPrefix (elemSubst d c) (L (m₀ + 1)) =
        List.elemSubst d (infPrefix c (m₀ + 1)) :=
      infPrefix_elemSubst d c (m₀ + 1)
    rw [h1, infPrefix_succ, List.elemSubst_append]
  have hN_len_pref : N < (infPrefix (elemSubst d c) (L (m₀ + 1))).length := by
    simpa [length_infPrefix] using hm₀_lt
  have hlhs_get : elemSubst d c N =
      (List.elemSubst d (infPrefix c m₀) ++ List.elemSubst d [c m₀])[L m₀ + r]'(by
        rw [← hpref_m1, length_infPrefix]; omega) := by
    have h1 : (infPrefix (elemSubst d c) (L (m₀ + 1)))[N]'hN_len_pref = elemSubst d c N :=
      getElem_infPrefix (elemSubst d c) (L (m₀ + 1)) N hN_len_pref
    have h2 : (infPrefix (elemSubst d c) (L (m₀ + 1)))[N]'hN_len_pref =
        (List.elemSubst d (infPrefix c m₀) ++ List.elemSubst d [c m₀])[L m₀ + r]'(by
          rw [← hpref_m1, length_infPrefix]; omega) := by
      congr 1
    exact h1.symm.trans h2
  -- Step 3: Compute `L m₀` and the floor parameters `K`, `Q`, and `δ ∈ (0, 1)`.
  set u := infPrefix c m₀
  have hcu_le : u.count true ≤ m₀ := by
    simpa [u, length_infPrefix] using (List.count_le_length : u.count true ≤ u.length)
  have hcu_false : u.count false = m₀ - u.count true := by
    have hsum := count_false_add_count_true u
    have hlen : u.length = m₀ := length_infPrefix c m₀
    omega
  have hLm₀_nat : L m₀ = (d + 1) * m₀ - d * u.count true := by
    dsimp [L]
    change (List.elemSubst d u).length = (d + 1) * m₀ - d * u.count true
    rw [List.length_elemSubst_eq_mul_add, hcu_false]
    have hmul1 : d * u.count true ≤ d * m₀ := Nat.mul_le_mul_left d hcu_le
    have hmul2 : (d + 1) * (m₀ - u.count true) + u.count true =
        (d + 1) * m₀ - d * u.count true := by
      zify [hcu_le, hmul1, show d * u.count true ≤ (d + 1) * m₀ from
        hmul1.trans (Nat.mul_le_mul_right m₀ (Nat.le_succ d))]
      ring
    exact hmul2
  set K : ℤ := (u.count true : ℤ)
  have hK_floor : K = ⌊((m₀ + 1 : ℕ) : ℝ) * ψ⌋ :=
    count_true_infPrefix_characteristicSturmian hψ0.le hψ1 m₀
  set Q : ℤ := (m₀ : ℤ) - K
  have hQ_nat : (Q : ℝ) = ((m₀ - u.count true : ℕ) : ℝ) := by
    have hle : u.count true ≤ m₀ := hcu_le
    dsimp [Q, K]
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  set δ : ℝ := ((m₀ + 1 : ℕ) : ℝ) * ψ - (K : ℝ)
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    rw [hK_floor]
    exact sub_nonneg.mpr (Int.floor_le _)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heq : ((m₀ : ℝ) + 1) * ψ = (K : ℝ) := by
      have : ((m₀ + 1 : ℕ) : ℝ) * ψ = (K : ℝ) := by dsimp [δ] at h0; linarith
      push_cast at this
      exact this
    have hmpos : ((m₀ : ℝ) + 1) ≠ 0 := by positivity
    exact hψ_irr ⟨(K : ℚ) / ((m₀ + 1 : ℕ) : ℚ), by push_cast; field_simp [hmpos]; linarith⟩
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_ne)
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    rw [hK_floor]
    linarith [Int.lt_floor_add_one (((m₀ + 1 : ℕ) : ℝ) * ψ)]
  have halg : ∀ s : ℕ,
      ((L m₀ + s + 1 : ℕ) : ℝ) * (1 - ψ) - (Q : ℝ) * D = (1 - δ) + (s : ℝ) * (1 - ψ) := by
    intro s
    have hLm₀_real : (L m₀ : ℝ) = ((d : ℝ) + 1) * (m₀ : ℝ) - (d : ℝ) * (K : ℝ) := by
      rw [hLm₀_nat]
      have hmul : d * u.count true ≤ (d + 1) * m₀ := by
        calc d * u.count true ≤ d * m₀ := Nat.mul_le_mul_left d hcu_le
          _ ≤ (d + 1) * m₀ := Nat.mul_le_mul_right m₀ (Nat.le_succ d)
      rw [Nat.cast_sub hmul]
      push_cast [K]
      ring
    push_cast [D, Q, δ]
    rw [hLm₀_real]
    ring
  have hfloor_le_d : ∀ s : ℕ, s ≤ d → ⌊((L m₀ + s + 1 : ℕ) : ℝ) * θ⌋ = Q := by
    intro s hs
    have halg_s := halg s
    push_cast at halg_s
    have hs_real : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs
    have hlo : (Q : ℝ) * D ≤ ((L m₀ + s + 1 : ℕ) : ℝ) * (1 - ψ) := by
      have : (0 : ℝ) ≤ (s : ℝ) * (1 - ψ) := mul_nonneg (Nat.cast_nonneg s) (by linarith)
      push_cast
      linarith
    have hhi : ((L m₀ + s + 1 : ℕ) : ℝ) * (1 - ψ) < ((Q + 1 : ℤ) : ℝ) * D := by
      have hmul : (s : ℝ) * (1 - ψ) ≤ (d : ℝ) * (1 - ψ) :=
        mul_le_mul_of_nonneg_right hs_real (by linarith)
      have hD_eq : D = 1 + (d : ℝ) * (1 - ψ) := by dsimp [D]; ring
      push_cast
      linarith [hD_eq]
    exact floor_mul_div_eq hD_pos hlo hhi
  -- Step 4: Match `elemSubst d c (L m₀ + r)` with `characteristicSturmian θ (L m₀ + r)`.
  cases hcm : c m₀
  · have hr_le : r ≤ d := by simp [hcm] at hr_lt; omega
    have hcm_floor : ⌊((m₀ + 2 : ℕ) : ℝ) * ψ⌋ = K := by
      rw [hK_floor]
      exact (characteristicSturmian_eq_false_iff_floor_eq hψ0.le).mp hcm
    have hδψ_sub : δ + ψ = ((m₀ + 2 : ℕ) : ℝ) * ψ - (⌊((m₀ + 2 : ℕ) : ℝ) * ψ⌋ : ℝ) := by
      rw [hcm_floor]
      dsimp [δ]
      push_cast
      ring
    have hδψ_nonneg : 0 ≤ δ + ψ := by
      rw [hδψ_sub]
      exact sub_nonneg.mpr (Int.floor_le _)
    have hδψ_lt_one : δ + ψ < 1 := by
      rw [hδψ_sub]
      linarith [Int.lt_floor_add_one (((m₀ + 2 : ℕ) : ℝ) * ψ)]
    have hlhs_val : elemSubst d c N = decide (r = d) := by
      rw [hlhs_get, List.getElem_append_right (by dsimp [L]; omega)]
      have hsub_len : L m₀ + r - (List.elemSubst d (infPrefix c m₀)).length = r := by
        dsimp [L]; omega
      simp only [hsub_len, hcm, List.elemSubst_cons, Bool.false_eq_true, ↓reduceIte,
        List.elemSubst_nil, List.append_nil]
      by_cases hrd : r = d
      · subst hrd
        simp [List.getElem_append_right]
      · have hrd_lt : r < d := by omega
        simp [List.getElem_append_left, hrd_lt, hrd]
    rw [hlhs_val, hN_eq]
    by_cases hrd : r = d
    · subst hrd
      simp only [decide_true]
      symm
      rw [characteristicSturmian_eq_iff_floor_lt]
      have hf1 : ⌊((L m₀ + r + 1 : ℕ) : ℝ) * θ⌋ = Q := hfloor_le_d r le_rfl
      have halg_succ := halg (r + 1)
      push_cast at halg_succ
      have hstep_eq : (1 - δ) + ((r : ℝ) + 1) * (1 - ψ) = D + (1 - (δ + ψ)) := by
        dsimp [D]; ring
      have hlo2 : ((Q + 1 : ℤ) : ℝ) * D ≤ ((L m₀ + (r + 1) + 1 : ℕ) : ℝ) * (1 - ψ) := by
        push_cast
        linarith [hstep_eq]
      have hhi2 : ((L m₀ + (r + 1) + 1 : ℕ) : ℝ) * (1 - ψ) < ((Q + 1 + 1 : ℤ) : ℝ) * D := by
        push_cast
        linarith [hstep_eq]
      have hf2 : ⌊((L m₀ + (r + 1) + 1 : ℕ) : ℝ) * θ⌋ = Q + 1 :=
        floor_mul_div_eq hD_pos hlo2 hhi2
      have hcast_eq : L m₀ + r + 2 = L m₀ + (r + 1) + 1 := by omega
      rw [hcast_eq, hf1, hf2]
      omega
    · have hrd_lt : r < d := by omega
      simp only [hrd, decide_false]
      symm
      rw [characteristicSturmian_eq_false_iff_floor_eq hθ0]
      have hcast_eq : L m₀ + r + 2 = L m₀ + (r + 1) + 1 := by omega
      rw [hcast_eq, hfloor_le_d (r + 1) (by omega), hfloor_le_d r hrd_lt.le]
  · have hr0 : r = 0 := by simp [hcm] at hr_lt; omega
    subst hr0
    have hlhs_val : elemSubst d c N = false := by
      rw [hlhs_get, List.getElem_append_right (by dsimp [L]; omega)]
      simp [hcm]
    rw [hlhs_val, hN_eq, Nat.add_zero]
    symm
    rw [characteristicSturmian_eq_false_iff_floor_eq hθ0]
    have hf1 : ⌊((L m₀ + 1 : ℕ) : ℝ) * θ⌋ = Q := by
      simpa using hfloor_le_d 0 (Nat.zero_le d)
    have hf2 : ⌊((L m₀ + 2 : ℕ) : ℝ) * θ⌋ = Q := by
      have h1d : (1 : ℕ) ≤ d := hd
      simpa [Nat.add_assoc] using hfloor_le_d 1 h1d
    rw [hf1, hf2]

end SubstitutionLaw

/-! ### 3. Invariants of Characteristic Sturmian Words -/

section CharacteristicInvariants

private lemma lowerSturmian_eq_sturmianSeq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (k : ℕ) :
    List.lowerSturmian θ k = Dynamics.sturmianSeq θ 0 ((k + 1 : ℕ) : ℤ) := by
  rw [List.lowerSturmian_def, Dynamics.sturmianSeq_apply, zero_add, Int.cast_natCast]
  set f : ℝ := Int.fract ((k : ℝ) * θ)
  have hf0 : 0 ≤ f := Int.fract_nonneg ((k : ℝ) * θ)
  have hf1 : f < 1 := Int.fract_lt_one ((k : ℝ) * θ)
  have hdecomp : ((k + 1 : ℕ) : ℝ) * θ = (⌊(k : ℝ) * θ⌋ : ℝ) + (f + θ) := by
    have hf_add := Int.fract_add_floor ((k : ℝ) * θ)
    push_cast
    linarith [show f = Int.fract ((k : ℝ) * θ) from rfl]
  change decide (⌊((k + 1 : ℕ) : ℝ) * θ⌋ > ⌊(k : ℝ) * θ⌋) =
      decide (Int.fract (((k + 1 : ℕ) : ℝ) * θ) < θ)
  by_cases hlt : f + θ < 1
  · have hfl : ⌊((k + 1 : ℕ) : ℝ) * θ⌋ = ⌊(k : ℝ) * θ⌋ := by
      rw [hdecomp, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨by linarith, hlt⟩, add_zero]
    have hfr : Int.fract (((k + 1 : ℕ) : ℝ) * θ) = f + θ := by
      rw [hdecomp, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, hlt⟩]
    have hge_θ : ¬ (Int.fract (((k + 1 : ℕ) : ℝ) * θ) < θ) := by linarith
    have hfl_not_gt : ¬ (⌊((k + 1 : ℕ) : ℝ) * θ⌋ > ⌊(k : ℝ) * θ⌋) := by omega
    simp only [gt_iff_lt, hfl_not_gt, decide_false, hge_θ]
  · push Not at hlt
    have hfl : ⌊((k + 1 : ℕ) : ℝ) * θ⌋ = ⌊(k : ℝ) * θ⌋ + 1 := by
      have hfl1 : ⌊f + θ⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hdecomp, Int.floor_intCast_add, hfl1]
    have hdecomp1 : ((k + 1 : ℕ) : ℝ) * θ = ((⌊(k : ℝ) * θ⌋ + 1 : ℤ) : ℝ) + (f + θ - 1) := by
      push_cast at hdecomp ⊢
      linarith
    have hfr : Int.fract (((k + 1 : ℕ) : ℝ) * θ) = f + θ - 1 := by
      rw [hdecomp1, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    have hfr_lt : Int.fract (((k + 1 : ℕ) : ℝ) * θ) < θ := by linarith
    have hfl_gt : ⌊((k + 1 : ℕ) : ℝ) * θ⌋ > ⌊(k : ℝ) * θ⌋ := by omega
    simp only [gt_iff_lt, hfl_gt, decide_true, hfr_lt]

/-- For `0 ≤ θ < 1`, `List.characteristicSturmian θ n` equals `Dynamics.sturmianSeq θ 0 (n + 2)`. -/
theorem characteristicSturmian_eq_sturmianSeq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    List.characteristicSturmian θ n = Dynamics.sturmianSeq θ 0 ((n + 2 : ℕ) : ℤ) := by
  rw [List.characteristicSturmian_def]
  exact lowerSturmian_eq_sturmianSeq hθ0 hθ1 (n + 1)

private lemma count_true_infSlice_characteristicSturmian {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m n : ℕ) :
    ((infSlice (List.characteristicSturmian θ) m n).count true : ℤ) =
      ⌊((m + 1 + n : ℕ) : ℝ) * θ⌋ - ⌊((m + 1 : ℕ) : ℝ) * θ⌋ := by
  have hpref_add : infPrefix (List.characteristicSturmian θ) (m + n) =
      infPrefix (List.characteristicSturmian θ) m ++
        List.infSlice (List.characteristicSturmian θ) m n :=
    List.infPrefix_add (List.characteristicSturmian θ) m n
  have hslice_eq : List.infSlice (List.characteristicSturmian θ) m n =
      infSlice (List.characteristicSturmian θ) m n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hslice_eq] at hpref_add
  have hcnt := congrArg (List.count true) hpref_add
  rw [List.count_append] at hcnt
  have h1 := count_true_infPrefix_characteristicSturmian hθ0 hθ1 (m + n)
  have h2 := count_true_infPrefix_characteristicSturmian hθ0 hθ1 m
  have heq : m + n + 1 = m + 1 + n := by omega
  rw [heq] at h1
  omega

/-- Every irrational characteristic Sturmian word satisfies `InfiniteWord.IsSturmianOneSided`. -/
theorem isSturmianOneSided_characteristicSturmian {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ_irr : Irrational θ) :
    IsSturmianOneSided (List.characteristicSturmian θ) :=
  isSturmianOneSided_iff.mpr (oneSidedComplexity_characteristicSturmian ⟨hθ0, hθ1⟩ hθ_irr)

/-- Every characteristic Sturmian word of slope `θ ∈ [0, 1)` is `1`-balanced
(`InfiniteWord.IsBalancedWord _ 1`). -/
theorem isBalancedWord_characteristicSturmian {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    IsBalancedWord (List.characteristicSturmian θ) 1 := by
  have htrue : IsBalancedOnLetter (List.characteristicSturmian θ) true 1 := by
    refine isBalancedOnLetter_iff_language.mpr fun n u ⟨i, hi⟩ v ⟨j, hj⟩ ↦ ?_
    rw [← hi, ← hj]
    have hci := count_true_infSlice_characteristicSturmian hθ0 hθ1 i n
    have hcj := count_true_infSlice_characteristicSturmian hθ0 hθ1 j n
    have hbound : ∀ m : ℕ,
        ⌊(n : ℝ) * θ⌋ ≤ ⌊((m + 1 + n : ℕ) : ℝ) * θ⌋ - ⌊((m + 1 : ℕ) : ℝ) * θ⌋ ∧
        ⌊((m + 1 + n : ℕ) : ℝ) * θ⌋ - ⌊((m + 1 : ℕ) : ℝ) * θ⌋ ≤ ⌊(n : ℝ) * θ⌋ + 1 := fun m ↦ by
      have hfl_m := Int.floor_le (((m + 1 : ℕ) : ℝ) * θ)
      have hfl_n := Int.floor_le ((n : ℝ) * θ)
      have hlt_m := Int.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * θ)
      have hlt_n := Int.lt_floor_add_one ((n : ℝ) * θ)
      have hlo : ((⌊((m + 1 : ℕ) : ℝ) * θ⌋ + ⌊(n : ℝ) * θ⌋ : ℤ) : ℝ) ≤
          ((m + 1 + n : ℕ) : ℝ) * θ := by
        push_cast at hfl_m hfl_n ⊢
        linarith
      have hhi : ((m + 1 + n : ℕ) : ℝ) * θ <
          ((⌊((m + 1 : ℕ) : ℝ) * θ⌋ + ⌊(n : ℝ) * θ⌋ + 2 : ℤ) : ℝ) := by
        push_cast at hlt_m hlt_n ⊢
        linarith
      have := Int.le_floor.mpr hlo
      have := Int.floor_lt.mpr hhi
      omega
    have := hbound i
    have := hbound j
    omega
  rw [isBalancedWord_iff]
  intro a
  cases a
  · exact (isBalancedOnLetter_bool_iff (List.characteristicSturmian θ) 1).mp htrue
  · exact htrue

/-- For irrational `θ ∈ (0, 1)` and `n ≥ 1`, the canonical Abelian complexity
`oneSidedAbelianComplexity (List.characteristicSturmian θ) n` is identically `2`. -/
theorem oneSidedAbelianComplexity_characteristicSturmian {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ_irr : Irrational θ) {n : ℕ} (hn : 1 ≤ n) :
    oneSidedAbelianComplexity (List.characteristicSturmian θ) n = 2 :=
  ((coven_hedlund_oneSided (List.characteristicSturmian θ)).mp
    (isSturmianOneSided_characteristicSturmian hθ0 hθ1 hθ_irr)).2 n hn

/-- For irrational `θ ∈ (0, 1)` and `n ≥ 1`, the balance function of
`List.characteristicSturmian θ` is identically `1`. -/
theorem balanceFun_characteristicSturmian {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ_irr : Irrational θ) {n : ℕ} (hn : 1 ≤ n) :
    balanceFun (List.characteristicSturmian θ) n = 1 := by
  have hle1 : balanceFun (List.characteristicSturmian θ) n ≤ 1 :=
    isBalancedWord_iff_forall_balanceFun_le.mp
      (isBalancedWord_characteristicSturmian hθ0.le hθ1) n
  have hge1 : 1 ≤ balanceFun (List.characteristicSturmian θ) n := by
    have hab := oneSidedAbelianComplexity_characteristicSturmian hθ0 hθ1 hθ_irr hn
    rw [oneSidedAbelianComplexity_bool_eq] at hab
    obtain ⟨u, hu, hmax⟩ :=
      (isGreatest_oneSidedMaxLetterCount (List.characteristicSturmian θ) true n).1
    obtain ⟨v, hv, hmin⟩ :=
      (isLeast_oneSidedMinLetterCount (List.characteristicSturmian θ) true n).1
    dsimp only at hmax hmin
    have hle := oneSidedMinLetterCount_le_oneSidedMaxLetterCount
      (List.characteristicSturmian θ) true n
    refine le_balanceFun_of_exists ⟨true, u, hu, v, hv, ?_⟩
    omega
  exact le_antisymm hle1 hge1

/-- For `θ ∈ [0, 1)`, `List.characteristicSturmian θ` admits asymptotic letter frequency `θ` for
`true` (`1`) and `1 - θ` for `false` (`0`). -/
theorem hasLetterFrequency_characteristicSturmian {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasLetterFrequency (List.characteristicSturmian θ)
      (fun b : Bool ↦ if b then θ else 1 - θ) := by
  refine hasLetterFrequency_bool_of_true_tendsto ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hslice_eq : infSlice (List.characteristicSturmian θ) 0 n =
      infPrefix (List.characteristicSturmian θ) n :=
    List.ext_getElem (by simp) fun j hj _ ↦ by simp
  have hcnt : ((infSlice (List.characteristicSturmian θ) 0 n).count true : ℝ) =
      (⌊((n + 1 : ℕ) : ℝ) * θ⌋ : ℝ) := by
    rw [hslice_eq]
    exact_mod_cast count_true_infPrefix_characteristicSturmian hθ0 hθ1 n
  have hfl_le := Int.floor_le (((n + 1 : ℕ) : ℝ) * θ)
  have hfl_lt := Int.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * θ)
  push_cast at hcnt hfl_le hfl_lt
  have hnum :
      |((infSlice (List.characteristicSturmian θ) 0 n).count true : ℝ) - (n : ℝ) * θ| ≤ 2 := by
    rw [hcnt, abs_le]
    constructor <;> linarith
  have hdiv :
      |((infSlice (List.characteristicSturmian θ) 0 n).count true : ℝ) / (n : ℝ) - θ| ≤
        2 / (n : ℝ) := by
    have heq :
        ((infSlice (List.characteristicSturmian θ) 0 n).count true : ℝ) / (n : ℝ) - θ =
          (((infSlice (List.characteristicSturmian θ) 0 n).count true : ℝ) -
            (n : ℝ) * θ) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hnum hn_pos.le
  have h2n : 2 / (n : ℝ) < ε := by
    have hN_lt : 2 / ε < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    exact (div_lt_iff₀ hn_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN_lt)
  exact lt_of_le_of_lt hdiv h2n

/-- Exact letter frequency `letterFrequency (List.characteristicSturmian θ) true = θ`. -/
theorem letterFrequency_characteristicSturmian_true {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    letterFrequency (List.characteristicSturmian θ) true = θ :=
  congrFun (hasLetterFrequency_characteristicSturmian hθ0 hθ1).letterFrequency_eq true

/-- Exact letter frequency `letterFrequency (List.characteristicSturmian θ) false = 1 - θ`. -/
theorem letterFrequency_characteristicSturmian_false {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    letterFrequency (List.characteristicSturmian θ) false = 1 - θ :=
  congrFun (hasLetterFrequency_characteristicSturmian hθ0 hθ1).letterFrequency_eq false

/-- Joint non-vacuity witness instantiating the substitution fixed-point and Sturmian invariant
theorems on `List.fibonacciWord = List.characteristicSturmian (1 - 1 / Real.goldenRatio)` with
`d₁ = d₂ = 1`. -/
theorem elemSubst_fibonacciWord_witness :
    let ψ : ℝ := 1 - 1 / Real.goldenRatio
    let w : ℕ → Bool := List.characteristicSturmian ψ
    1 ≤ (1 : ℕ) ∧ 0 < ψ ∧ ψ < 1 ∧ Irrational ψ ∧
      w = List.fibonacciWord ∧ w 0 = false ∧
      elemSubst 1 (elemSubst 1 w) = w ∧
      IsBalancedWord w 1 ∧
      (∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n = 2 ∧ balanceFun w n = 1) ∧
      HasLetterFrequency w (fun b : Bool ↦ if b then ψ else 1 - ψ) := by
  intro ψ w
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := by linarith
  have hinv_pos : 0 < 1 / Real.goldenRatio := div_pos zero_lt_one hφ_pos
  have hinv_lt : 1 / Real.goldenRatio < 1 := (div_lt_one hφ_pos).mpr hφ_gt
  have hψ0 : 0 < ψ := by dsimp [ψ]; linarith
  have hψ1 : ψ < 1 := by dsimp [ψ]; linarith
  have hψ_irr : Irrational ψ := List.irrational_one_sub_inv_goldenRatio
  have hw_eq : w = List.fibonacciWord :=
    List.characteristicSturmian_one_sub_inv_goldenRatio_eq
  have hw0 : w 0 = false := by rw [hw_eq]; exact List.fibonacciWord_zero
  have hslope : (1 - ψ) / (((1 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ) * ψ) = ψ := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hφ_ne : Real.goldenRatio ≠ 0 := hφ_pos.ne'
    have hden_ne : (((1 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ) * ψ) ≠ 0 := by push_cast; linarith
    rw [div_eq_iff hden_ne]
    push_cast
    have hinv : 1 - ψ = 1 / Real.goldenRatio := by dsimp [ψ]; ring
    have htwo : 1 + 1 - 1 * ψ = 1 + 1 / Real.goldenRatio := by dsimp [ψ]; ring
    rw [hinv, htwo]
    dsimp [ψ]
    apply mul_right_cancel₀ (pow_ne_zero 2 hφ_ne)
    calc
      (1 / Real.goldenRatio) * Real.goldenRatio ^ 2 = Real.goldenRatio := by
        field_simp [hφ_ne]
      _ = Real.goldenRatio ^ 2 - 1 := by linarith
      _ = (1 - 1 / Real.goldenRatio) * (1 + 1 / Real.goldenRatio) * Real.goldenRatio ^ 2 := by
        field_simp [hφ_ne]
        ring
  have hfix1 : elemSubst 1 w = w := by
    dsimp [w]
    rw [elemSubst_characteristicSturmian le_rfl hψ0 hψ1 hψ_irr, hslope]
  have hfix2 : elemSubst 1 (elemSubst 1 w) = w := by
    rw [hfix1, hfix1]
  refine ⟨le_rfl, hψ0, hψ1, hψ_irr, hw_eq, hw0, hfix2,
    isBalancedWord_characteristicSturmian hψ0.le hψ1,
    fun n hn ↦ ⟨oneSidedAbelianComplexity_characteristicSturmian hψ0 hψ1 hψ_irr hn,
      balanceFun_characteristicSturmian hψ0 hψ1 hψ_irr hn⟩,
    hasLetterFrequency_characteristicSturmian hψ0.le hψ1⟩

end CharacteristicInvariants

end InfiniteWord
