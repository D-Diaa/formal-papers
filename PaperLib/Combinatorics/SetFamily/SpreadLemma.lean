/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Spread Lemma (Robust Sunflower Lemma)

This module proves the spread lemma (also known as the robust sunflower lemma) due to Alweiss,
Lovett, Wu, and Zhang (2020), Rao (2020), Tao (2020), and Bell, Chueluecha, and Warnke (2021),
under standard Lean axioms.

Given a finite universe `A` and a nonempty `r`-spread family `ℱ` of subsets of `A`, each of size
at most `s ≥ 2`, a `p`-random subset `W ⊆ A` fails to contain any member of `ℱ` with probability
at most `ε`, provided `r ≥ K · (1 / p) · log (s / ε)` for an absolute constant `K`.

## Main definitions

* `PaperLib.SetFamily.bernoulliWeight`: product Bernoulli weight `p ^ |W| * (1 - p) ^ (|A| - |W|)`
  of a subset `W ⊆ A`.
* `PaperLib.SetFamily.bernoulliMissProb`: the probability under the `p`-random subset distribution
  on `A` that no member of a family `ℱ` is contained in `W`.
* `PaperLib.SetFamily.IsSpread`: `r`-spreadness of a finite set family `ℱ`.
* `PaperLib.SetFamily.IsIndexedSpread`: `r`-spreadness of a finite indexed family `(I, φ)`.

## Main results

* `PaperLib.SetFamily.sum_bernoulliWeight`: the Bernoulli weights on `A.powerset` sum to `1`.
* `PaperLib.SetFamily.bernoulli_sum_antitone`: monotone coupling of `p`-random subsets for antitone
  events.
* `PaperLib.SetFamily.spread_lemma`: the spread lemma (robust sunflower lemma) with an explicit
  universal constant `K`.

## References

* R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
  Annals of Mathematics **194** (2021), 795–815, `doi:10.4007/annals.2021.194.3.5`.
* A. Rao, *Coding for sunflowers*, Discrete Analysis **2020**:2, 8 pp.,
  `doi:10.19086/da.11887`.
* T. Tao, *The sunflower lemma via Shannon entropy*, What's new (2020).
* T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*, Discrete Mathematics **344**
  (2021), 112367, `doi:10.1016/j.disc.2021.112367`.
-/

public section

namespace PaperLib.SetFamily

variable {α : Type*}

/-! ### 1. Product Bernoulli Measure on Subsets of a Finite Universe -/

/-- The weight `p ^ |W| * (1 - p) ^ (|A| - |W|)` of a subset `W` under the `p`-random subset
distribution on a finite universe `A`. -/
@[expose] def bernoulliWeight (A : Finset α) (p : ℝ) (W : Finset α) : ℝ :=
  p ^ W.card * (1 - p) ^ (A.card - W.card)

/-- `bernoulliWeight` is nonnegative for `p ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg (A : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset α) : 0 ≤ bernoulliWeight A p W := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- The Bernoulli weight of the empty subset `∅ ⊆ A` is `(1 - p) ^ |A|`. -/
@[simp] theorem bernoulliWeight_empty (A : Finset α) (p : ℝ) :
    bernoulliWeight A p ∅ = (1 - p) ^ A.card := by
  simp [bernoulliWeight]

/-- The Bernoulli weight of the full universe `A ⊆ A` is `p ^ |A|`. -/
@[simp] theorem bernoulliWeight_self (A : Finset α) (p : ℝ) :
    bernoulliWeight A p A = p ^ A.card := by
  simp [bernoulliWeight]

/-- Scaling the `(1 / k)`-Bernoulli weight of `W ⊆ A` by `k ^ |A|` yields
`(k - 1) ^ (|A| - |W|)`. -/
theorem mul_bernoulliWeight_one_div (A : Finset α) {k : ℝ} (hk : k ≠ 0) {W : Finset α}
    (hW : W ⊆ A) :
    k ^ A.card * bernoulliWeight A (1 / k) W = (k - 1) ^ (A.card - W.card) := by
  have hle : W.card ≤ A.card := Finset.card_le_card hW
  have hpow : k ^ A.card = k ^ W.card * k ^ (A.card - W.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have h1sub : 1 - 1 / k = (k - 1) / k := by field_simp [hk]
  rw [bernoulliWeight, h1sub, one_div_pow, div_pow, hpow]
  field_simp [hk]

/-- The probability under the `p`-random subset distribution on `A` that a random subset `W ⊆ A`
contains no member of the set family `ℱ`. -/
@[expose] noncomputable def bernoulliMissProb [DecidableEq α] (A : Finset α) (p : ℝ)
    (ℱ : Finset (Finset α)) : ℝ :=
  ∑ W ∈ A.powerset, if ∀ S ∈ ℱ, ¬ S ⊆ W then bernoulliWeight A p W else 0

private lemma powerset_insert_sum [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (f : Finset α → ℝ) :
    ∑ W ∈ (insert a s).powerset, f W =
      ∑ W ∈ s.powerset, f W + ∑ W ∈ s.powerset, f (insert a W) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    intro W₁ hW₁ W₂ hW₂ hEq
    have h1 : a ∉ W₁ := fun h ↦ ha (Finset.mem_powerset.mp hW₁ h)
    have h2 : a ∉ W₂ := fun h ↦ ha (Finset.mem_powerset.mp hW₂ h)
    have := congrArg (fun t ↦ t.erase a) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro W hWs hWimg
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hWimg
    exact ha (Finset.mem_powerset.mp hWs (Finset.mem_insert_self a V))

private lemma bernoulliWeight_insert_of_notMem [DecidableEq α] {a : α} {s W : Finset α}
    (ha : a ∉ s) (hW : W ⊆ s) (p : ℝ) :
    bernoulliWeight (insert a s) p W = (1 - p) * bernoulliWeight s p W := by
  unfold bernoulliWeight
  have hle : W.card ≤ s.card := Finset.card_le_card hW
  rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
  ring

private lemma bernoulliWeight_insert_insert [DecidableEq α] {a : α} {s W : Finset α}
    (ha : a ∉ s) (hW : W ⊆ s) (p : ℝ) :
    bernoulliWeight (insert a s) p (insert a W) = p * bernoulliWeight s p W := by
  unfold bernoulliWeight
  have haW : a ∉ W := fun h ↦ ha (hW h)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haW,
    Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

/-- The Bernoulli subset weights on `A.powerset` sum to `1`. -/
@[simp] theorem sum_bernoulliWeight (A : Finset α) (p : ℝ) :
    ∑ W ∈ A.powerset, bernoulliWeight A p W = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    rw [powerset_insert_sum ha]
    have h1 : ∑ W ∈ s.powerset, bernoulliWeight (insert a s) p W =
        (1 - p) * ∑ W ∈ s.powerset, bernoulliWeight s p W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦
        bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW) p
    have h2 : ∑ W ∈ s.powerset, bernoulliWeight (insert a s) p (insert a W) =
        p * ∑ W ∈ s.powerset, bernoulliWeight s p W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦
        bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW) p
    rw [h1, h2, ih]
    ring

/-- The empty family is missed with probability `1`. -/
@[simp] theorem bernoulliMissProb_empty [DecidableEq α] (A : Finset α) (p : ℝ) :
    bernoulliMissProb A p ∅ = 1 := by
  simp [bernoulliMissProb]

/-- Scalar multiplication distributes inside `bernoulliMissProb`. -/
theorem mul_bernoulliMissProb [DecidableEq α] (A : Finset α) (p c : ℝ)
    (ℱ : Finset (Finset α)) :
    c * bernoulliMissProb A p ℱ =
      ∑ W ∈ A.powerset, if ∀ S ∈ ℱ, ¬ S ⊆ W then c * bernoulliWeight A p W else 0 := by
  rw [bernoulliMissProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ by split_ifs <;> simp

/-- Monotone coupling: for any antitone real-valued function on `A.powerset`, the expectation
under the `p`-random subset distribution decreases as `p` increases in `[0, 1]`. -/
theorem bernoulli_sum_antitone (A : Finset α) {f : Finset α → ℝ}
    (hf : ∀ W₁ W₂, W₁ ⊆ W₂ → W₂ ⊆ A → f W₂ ≤ f W₁) {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hp1 : p ≤ 1) :
    ∑ W ∈ A.powerset, bernoulliWeight A p W * f W ≤
      ∑ W ∈ A.powerset, bernoulliWeight A q W * f W := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    have hp0 : 0 ≤ p := hq0.trans hqp
    have hq1 : q ≤ 1 := hqp.trans hp1
    have hsplit : ∀ r : ℝ,
        ∑ W ∈ (insert a s).powerset, bernoulliWeight (insert a s) r W * f W =
          (1 - r) * (∑ W ∈ s.powerset, bernoulliWeight s r W * f W) +
          r * (∑ W ∈ s.powerset, bernoulliWeight s r W * f (insert a W)) := by
      intro r
      rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW) r]; ring
      · refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW) r]; ring
    rw [hsplit p, hsplit q]
    have hS0 : ∑ W ∈ s.powerset, bernoulliWeight s p W * f W ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f W :=
      ih (fun W₁ W₂ h12 h2s ↦ hf W₁ W₂ h12 (h2s.trans (Finset.subset_insert a s)))
    have hS1 : ∑ W ∈ s.powerset, bernoulliWeight s p W * f (insert a W) ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f (insert a W) :=
      ih (fun W₁ W₂ h12 h2s ↦
        hf (insert a W₁) (insert a W₂) (Finset.insert_subset_insert a h12)
          (Finset.insert_subset_insert a h2s))
    have h10 : ∑ W ∈ s.powerset, bernoulliWeight s q W * f (insert a W) ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f W := by
      refine Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left ?_
        (bernoulliWeight_nonneg s hq0 hq1 W)
      exact hf W (insert a W) (Finset.subset_insert a W)
        (Finset.insert_subset_insert a (Finset.mem_powerset.mp hW))
    nlinarith

/-- Union law for independent product Bernoulli subsets: if `W₁ ~ U(A, p₁)` and `W₂ ~ U(A, p₂)`
independently, then `W₁ ∪ W₂ ~ U(A, p₁ + p₂ - p₁ * p₂)`. -/
theorem sum_bernoulliWeight_union [DecidableEq α] (A : Finset α) (p₁ p₂ : ℝ) (f : Finset α → ℝ) :
    ∑ W₁ ∈ A.powerset, ∑ W₂ ∈ A.powerset,
        bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W ∈ A.powerset, bernoulliWeight A (p₁ + p₂ - p₁ * p₂) W * f W := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    rw [powerset_insert_sum ha]
    have hL1 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernoulliWeight (insert a s) p₁ W₁ * bernoulliWeight (insert a s) p₂ W₂ * f (W₁ ∪ W₂) =
        (1 - p₁) * (1 - p₂) * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (W₁ ∪ W₂)) +
        (1 - p₁) * p₂ * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      trans ∑ W₁ ∈ s.powerset,
          ((1 - p₁) * (1 - p₂) * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (W₁ ∪ W₂)) +
          (1 - p₁) * p₂ * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))))
      · refine Finset.sum_congr rfl fun W₁ hW₁ ↦ ?_
        rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₂) p₂]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.union_insert]
          ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hL2 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernoulliWeight (insert a s) p₁ (insert a W₁) *
            bernoulliWeight (insert a s) p₂ W₂ * f (insert a W₁ ∪ W₂) =
        p₁ * (1 - p₂) * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) +
        p₁ * p₂ * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      trans ∑ W₁ ∈ s.powerset,
          (p₁ * (1 - p₂) * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) +
          p₁ * p₂ * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))))
      · refine Finset.sum_congr rfl fun W₁ hW₁ ↦ ?_
        rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.insert_union]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.insert_union, Finset.union_insert, Finset.insert_idem]
          ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hL1, hL2, ih f, ih (fun W ↦ f (insert a W)), powerset_insert_sum ha]
    have hR1 : ∑ W ∈ s.powerset, bernoulliWeight (insert a s) (p₁ + p₂ - p₁ * p₂) W * f W =
        (1 - (p₁ + p₂ - p₁ * p₂)) *
          ∑ W ∈ s.powerset, bernoulliWeight s (p₁ + p₂ - p₁ * p₂) W * f W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW)]; ring
    have hR2 : ∑ W ∈ s.powerset,
          bernoulliWeight (insert a s) (p₁ + p₂ - p₁ * p₂) (insert a W) * f (insert a W) =
        (p₁ + p₂ - p₁ * p₂) *
          ∑ W ∈ s.powerset, bernoulliWeight s (p₁ + p₂ - p₁ * p₂) W * f (insert a W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW)]; ring
    rw [hR1, hR2]
    ring

private lemma one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (1 - q) ^ m ≤ (m : ℝ) * q := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ (1 - q) ^ m := pow_nonneg (sub_nonneg.mpr hq1) m
    have h2 : (1 - q) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
    nlinarith

/-- Independent amplification of an antitone bad event over `m` independent `q`-random subsets. -/
private lemma bernoulli_amplify (A : Finset α) {E : Finset α → Prop}
    [DecidablePred E] (hE : ∀ W₁ W₂, W₁ ⊆ W₂ → W₂ ⊆ A → E W₂ → E W₁)
    {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ)
    (h1 : ∑ W ∈ A.powerset, (if E W then bernoulliWeight A q W else 0) ≤ δ) (m : ℕ) :
    ∑ W ∈ A.powerset, (if E W then bernoulliWeight A (1 - (1 - q) ^ m) W else 0) ≤ δ ^ m := by
  classical
  induction m with
  | zero =>
    simp only [pow_zero, sub_self]
    calc ∑ W ∈ A.powerset, (if E W then bernoulliWeight A 0 W else 0)
        ≤ ∑ W ∈ A.powerset, bernoulliWeight A 0 W := by
          refine Finset.sum_le_sum fun W _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact bernoulliWeight_nonneg A le_rfl zero_le_one W
      _ = 1 := sum_bernoulliWeight A 0
  | succ m ih =>
    have hpm0 : 0 ≤ 1 - (1 - q) ^ m :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith))
    have hpm1 : 1 - (1 - q) ^ m ≤ 1 := by
      have : 0 ≤ (1 - q) ^ m := pow_nonneg (sub_nonneg.mpr hq1) m
      linarith
    have hp_eq : (1 - (1 - q) ^ m) + q - (1 - (1 - q) ^ m) * q = 1 - (1 - q) ^ (m + 1) := by
      rw [pow_succ]; ring
    have hrew : ∀ r : ℝ,
        ∑ W ∈ A.powerset, (if E W then bernoulliWeight A r W else 0) =
          ∑ W ∈ A.powerset, bernoulliWeight A r W * (if E W then (1 : ℝ) else 0) := by
      intro r
      refine Finset.sum_congr rfl fun W _ ↦ by split_ifs <;> ring
    rw [hrew, ← hp_eq, ← sum_bernoulliWeight_union]
    calc ∑ W₁ ∈ A.powerset, ∑ W₂ ∈ A.powerset,
            bernoulliWeight A (1 - (1 - q) ^ m) W₁ * bernoulliWeight A q W₂ *
              (if E (W₁ ∪ W₂) then (1 : ℝ) else 0)
        ≤ ∑ W₁ ∈ A.powerset, ∑ W₂ ∈ A.powerset,
            (bernoulliWeight A (1 - (1 - q) ^ m) W₁ * (if E W₁ then (1 : ℝ) else 0)) *
            (bernoulliWeight A q W₂ * (if E W₂ then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun W₁ hW₁ ↦ Finset.sum_le_sum fun W₂ hW₂ ↦ ?_
          have hw1 := bernoulliWeight_nonneg A hpm0 hpm1 W₁
          have hw2 := bernoulliWeight_nonneg A hq0 hq1 W₂
          have hsub : W₁ ∪ W₂ ⊆ A :=
            Finset.union_subset (Finset.mem_powerset.mp hW₁) (Finset.mem_powerset.mp hW₂)
          by_cases h12 : E (W₁ ∪ W₂)
          · have hE1 := hE W₁ (W₁ ∪ W₂) Finset.subset_union_left hsub h12
            have hE2 := hE W₂ (W₁ ∪ W₂) Finset.subset_union_right hsub h12
            simp only [h12, hE1, hE2, ↓reduceIte]
            linarith [mul_nonneg hw1 hw2]
          · simp only [h12, ↓reduceIte, mul_zero]
            split_ifs <;> positivity
      _ = (∑ W₁ ∈ A.powerset,
            bernoulliWeight A (1 - (1 - q) ^ m) W₁ * (if E W₁ then (1 : ℝ) else 0)) *
          (∑ W₂ ∈ A.powerset, bernoulliWeight A q W₂ * (if E W₂ then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun W₁ _ ↦ by rw [Finset.mul_sum]
      _ ≤ δ ^ m * δ := by
          rw [← hrew, ← hrew]
          refine mul_le_mul ih h1 ?_ (pow_nonneg hδ0 m)
          refine Finset.sum_nonneg fun W _ ↦ ?_
          split_ifs
          · exact bernoulliWeight_nonneg A hq0 hq1 W
          · exact le_rfl
      _ = δ ^ (m + 1) := by rw [pow_succ]

/-! ### 2. Spread Set Families and Indexed Spread Families -/

/-- A finite set family `ℱ` is `r`-spread if for every set `Z`, at most `r ^ (-|Z|) * |ℱ|` sets in
`ℱ` contain `Z`, stated without division as `|{S ∈ ℱ | Z ⊆ S}| * r ^ |Z| ≤ |ℱ|`. -/
@[expose] def IsSpread [DecidableEq α] (r : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ Z : Finset α, ((ℱ.filter fun S ↦ Z ⊆ S).card : ℝ) * r ^ Z.card ≤ ℱ.card

/-- The empty set family is trivially `r`-spread for every `r`. -/
@[simp] theorem isSpread_empty [DecidableEq α] (r : ℝ) :
    IsSpread r (∅ : Finset (Finset α)) := by
  intro Z; simp

/-- For positive `r` and nonempty `ℱ`, `IsSpread r ℱ` is equivalent to the probability bound
`Pr_{S ~ U(ℱ)}[Z ⊆ S] ≤ r ^ (-|Z|)`. -/
theorem isSpread_iff_div [DecidableEq α] {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset α)}
    (hℱ : ℱ.Nonempty) :
    IsSpread r ℱ ↔ ∀ Z : Finset α,
      ((ℱ.filter fun S ↦ Z ⊆ S).card : ℝ) / ℱ.card ≤ r ^ (-(Z.card : ℤ)) := by
  have hpos : (0 : ℝ) < ℱ.card := Nat.cast_pos.mpr hℱ.card_pos
  constructor
  · intro h Z
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hpos]
    have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    rw [← mul_le_mul_iff_right₀ hrpow, mul_inv_cancel_left₀ hrpow.ne', mul_comm]
    exact h Z
  · intro h Z
    have hZ := h Z
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hpos] at hZ
    have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    have hmul := (mul_le_mul_iff_right₀ hrpow).mpr hZ
    rw [mul_inv_cancel_left₀ hrpow.ne', mul_comm] at hmul
    exact hmul

/-- An indexed finite family `(I, φ)` is `r`-spread if for every set `Z`,
`|{i ∈ I | Z ⊆ φ i}| * r ^ |Z| ≤ |I|`. -/
def IsIndexedSpread {ι : Type*} [DecidableEq α] (r : ℝ) (I : Finset ι)
    (φ : ι → Finset α) : Prop :=
  ∀ Z : Finset α, ((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * r ^ Z.card ≤ I.card

/-- A set family `ℱ` is `r`-spread if and only if it is `r`-spread as an identity-indexed family. -/
theorem isSpread_iff_isIndexedSpread [DecidableEq α] (r : ℝ) (ℱ : Finset (Finset α)) :
    IsSpread r ℱ ↔ IsIndexedSpread r ℱ id :=
  Iff.rfl

/-- Passing to a subset `I' ⊆ I` of relative size `≥ c` and shrinking each `φ i` to a subset
`ψ i ⊆ φ i` preserves spreadness with parameter `c * r`. -/
theorem isIndexedSpread_shrink {ι : Type*} [DecidableEq α] {r c : ℝ}
    (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {I I' : Finset ι} {φ ψ : ι → Finset α} (hsp : IsIndexedSpread r I φ) (hsub : I' ⊆ I)
    (hψ : ∀ i ∈ I', ψ i ⊆ φ i) (hcard : c * I.card ≤ I'.card) :
    IsIndexedSpread (c * r) I' ψ := by
  intro Z
  by_cases hZ : Z.card = 0
  · rw [hZ, pow_zero, mul_one]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  · have hZpos : 1 ≤ Z.card := Nat.one_le_iff_ne_zero.mpr hZ
    have hflt : (I'.filter fun i ↦ Z ⊆ ψ i).card ≤ (I.filter fun i ↦ Z ⊆ φ i).card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hsub hi.1, hi.2.trans (hψ i hi.1)⟩
    have hc_pow : c ^ Z.card ≤ c := by
      calc c ^ Z.card = c * c ^ (Z.card - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hZpos]
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc0 hc1) hc0
        _ = c := mul_one c
    calc ((I'.filter fun i ↦ Z ⊆ ψ i).card : ℝ) * (c * r) ^ Z.card
        = ((I'.filter fun i ↦ Z ⊆ ψ i).card : ℝ) * (c ^ Z.card * r ^ Z.card) := by
          rw [mul_pow]
      _ ≤ ((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * (c * r ^ Z.card) :=
          mul_le_mul (Nat.cast_le.mpr hflt)
            (mul_le_mul_of_nonneg_right hc_pow (pow_nonneg hr _))
            (mul_nonneg (pow_nonneg hc0 _) (pow_nonneg hr _)) (Nat.cast_nonneg _)
      _ = c * (((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * r ^ Z.card) := by ring
      _ ≤ c * I.card := mul_le_mul_of_nonneg_left (hsp Z) hc0
      _ ≤ I'.card := hcard

/-! ### 3. Deterministic Set Selector and Single-Round Shrinking Bound -/

private def pickSet [DecidableEq α] (L : List (Finset α)) (U : Finset α) : Option (Finset α) :=
  L.find? fun S ↦ decide (S ⊆ U)

private lemma pickSet_isSome [DecidableEq α] {L : List (Finset α)} {U S : Finset α}
    (hSL : S ∈ L) (hSU : S ⊆ U) : (pickSet L U).isSome := by
  unfold pickSet
  rw [List.find?_isSome]
  exact ⟨S, hSL, decide_eq_true hSU⟩

private lemma pickSet_subset [DecidableEq α] {L : List (Finset α)} {U S : Finset α}
    (h : pickSet L U = some S) : S ∈ L ∧ S ⊆ U := by
  unfold pickSet at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨hm, of_decide_eq_true hp⟩

private lemma pickSet_of_between [DecidableEq α] {L : List (Finset α)} {U W' S : Finset α}
    (h : pickSet L U = some S) (hSW' : S ⊆ W') (hW'U : W' ⊆ U) :
    pickSet L W' = some S := by
  unfold pickSet at h ⊢
  rw [List.find?_eq_some_iff_append] at h ⊢
  rcases h with ⟨_, pre, suf, hL, hpre⟩
  refine ⟨decide_eq_true hSW', pre, suf, hL, fun S' hS' ↦ ?_⟩
  have hnot := hpre S' hS'
  have hns : ¬ (S' ⊆ W') := fun hsub ↦ by
    have hsubU : S' ⊆ U := hsub.trans hW'U
    simp [hsubU] at hnot
  simp [hns]

private lemma sum_biUnion_le_of_nonneg {β γ : Type*} [DecidableEq γ]
    (s : Finset β) (t : β → Finset γ) (f : γ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have hEq := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private def pickSetBad [DecidableEq α] (L : List (Finset α)) (k : ℕ)
    (W U : Finset α) : Bool :=
  match pickSet L U with
  | some S => decide (k ≤ (S \ W).card)
  | none => false

/-- Single-round shrinking bound via injective double counting. -/
private lemma single_round_shrink_expectation {ι : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset ι) (φ : ι → Finset α)
    (hsub : ∀ i ∈ I, φ i ⊆ A) {s k : ℕ} (hcard : ∀ i ∈ I, (φ i).card ≤ s)
    {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hqr : 1 ≤ q * r)
    (hsp : IsIndexedSpread r I φ) (L : List (Finset α))
    (hL : ∀ S, S ∈ L ↔ ∃ i ∈ I, φ i = S) :
    ∑ W ∈ A.powerset, bernoulliWeight A q W *
        ((I.filter fun i ↦ pickSetBad L k W (φ i ∪ W) = true).card : ℝ) ≤
      (2 : ℝ) ^ s * (1 / (q * r)) ^ k * I.card := by
  classical
  let badPred : ι → Finset α → Prop := fun i W ↦ pickSetBad L k W (φ i ∪ W) = true
  let P : Finset (Finset α × ι) :=
    (A.powerset ×ˢ I).filter fun p ↦ badPred p.2 p.1
  let Q : Finset (Finset α × Finset α × ι) :=
    A.powerset.biUnion fun W' ↦
      match pickSet L W' with
      | some S =>
        (S.powerset.filter fun T ↦ k ≤ T.card).biUnion fun T ↦
          (I.filter fun i ↦ T ⊆ φ i).image fun i ↦ (W', T, i)
      | none => ∅
  let g : Finset α × ι → Finset α × Finset α × ι := fun p ↦
    match pickSet L (φ p.2 ∪ p.1) with
    | some S => (p.1 ∪ S, S \ p.1, p.2)
    | none => (p.1, ∅, p.2)
  let wt : Finset α × Finset α × ι → ℝ := fun q' ↦
    bernoulliWeight A q q'.1 * ((1 - q) / q) ^ q'.2.1.card
  -- Step 1: Rewrite LHS as a sum over `P`.
  have hLHS :
      ∑ W ∈ A.powerset, bernoulliWeight A q W *
          ((I.filter fun i ↦ badPred i W).card : ℝ) =
        ∑ p ∈ P, bernoulliWeight A q p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hLHS]
  -- Step 2: `g` maps `P` injectively into `Q` and preserves weights.
  have hg_maps : ∀ p ∈ P, g p ∈ Q := by
    intro ⟨W, i⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hWA, hiI⟩, hbad⟩
    have hWA' : W ⊆ A := Finset.mem_powerset.mp hWA
    have hsome : (pickSet L (φ i ∪ W)).isSome :=
      pickSet_isSome ((hL (φ i)).mpr ⟨i, hiI, rfl⟩) Finset.subset_union_left
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hSL, hSU⟩ := pickSet_subset hS
    obtain ⟨j, hjI, rfl⟩ := (hL S).mp hSL
    have hkT : k ≤ (φ j \ W).card := by simpa [badPred, pickSetBad, hS] using hbad
    have hW'A : W ∪ φ j ⊆ A := Finset.union_subset hWA' (hsub j hjI)
    have hW'U : W ∪ φ j ⊆ φ i ∪ W :=
      Finset.union_subset Finset.subset_union_right hSU
    have hpickW' : pickSet L (W ∪ φ j) = some (φ j) :=
      pickSet_of_between hS Finset.subset_union_right hW'U
    have hTsub : φ j \ W ⊆ φ i := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp (hSU hx.1) with hxi | hxW
      · exact hxi
      · exact absurd hxW hx.2
    simp only [g, hS, Q, Finset.mem_biUnion, Finset.mem_powerset]
    refine ⟨W ∪ φ j, hW'A, ?_⟩
    rw [hpickW']
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    exact ⟨φ j \ W, ⟨Finset.sdiff_subset, hkT⟩, i, ⟨hiI, hTsub⟩, rfl⟩
  have hg_inj : Set.InjOn g (P : Set (Finset α × ι)) := by
    intro ⟨W₁, i₁⟩ h1 ⟨W₂, i₂⟩ h2 hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
    obtain ⟨S₁, hS₁⟩ := Option.isSome_iff_exists.mp
      (pickSet_isSome ((hL (φ i₁)).mpr ⟨i₁, h1.1.2, rfl⟩)
        (Finset.subset_union_left (s₂ := W₁)))
    obtain ⟨S₂, hS₂⟩ := Option.isSome_iff_exists.mp
      (pickSet_isSome ((hL (φ i₂)).mpr ⟨i₂, h2.1.2, rfl⟩)
        (Finset.subset_union_left (s₂ := W₂)))
    simp only [g, hS₁, hS₂, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hU, hT, rfl⟩
    have hW1_eq : (W₁ ∪ S₁) \ (S₁ \ W₁) = W₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hW2_eq : (W₂ ∪ S₂) \ (S₂ \ W₂) = W₂ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hW : W₁ = W₂ := by rw [← hW1_eq, hU, hT, hW2_eq]
    exact Prod.ext hW rfl
  have hg_wt : ∀ p ∈ P, bernoulliWeight A q p.1 = wt (g p) := by
    intro ⟨W, i⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hWA : W ⊆ A := Finset.mem_powerset.mp hp.1.1
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp
      (pickSet_isSome ((hL (φ i)).mpr ⟨i, hp.1.2, rfl⟩)
        (Finset.subset_union_left (s₂ := W)))
    obtain ⟨hSL, _⟩ := pickSet_subset hS
    obtain ⟨j, hjI, rfl⟩ := (hL S).mp hSL
    have hW'A : W ∪ φ j ⊆ A := Finset.union_subset hWA (hsub j hjI)
    have hdisj : Disjoint W (φ j \ W) := Finset.disjoint_sdiff
    have hunion : W ∪ (φ j \ W) = W ∪ φ j := Finset.union_sdiff_self_eq_union
    have hcard_eq : (W ∪ φ j).card = W.card + (φ j \ W).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hle1 : W.card + (φ j \ W).card ≤ A.card := by
      rw [← hcard_eq]; exact Finset.card_le_card hW'A
    have hsub_eq : A.card - W.card = (A.card - (W ∪ φ j).card) + (φ j \ W).card := by omega
    simp only [wt, g, hS, bernoulliWeight]
    rw [hsub_eq, hcard_eq, pow_add, pow_add, div_pow]
    field_simp [hq0.ne']
  -- Step 3: Upper bound via sum over `Q`.
  have hleQ : ∑ p ∈ P, bernoulliWeight A q p.1 ≤ ∑ q' ∈ Q, wt q' := by
    calc ∑ p ∈ P, bernoulliWeight A q p.1
        = ∑ p ∈ P, wt (g p) := Finset.sum_congr rfl hg_wt
      _ = ∑ q' ∈ P.image g, wt q' := (Finset.sum_image hg_inj).symm
      _ ≤ ∑ q' ∈ Q, wt q' := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro q' hq'
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
            exact hg_maps p hp
          · intro q' _ _
            exact mul_nonneg (bernoulliWeight_nonneg A hq0.le hq1 q'.1)
              (pow_nonneg (div_nonneg (sub_nonneg.mpr hq1) hq0.le) _)
  -- Step 4: Bound `∑ q' ∈ Q, wt q'`.
  have hwt_nonneg : ∀ q', 0 ≤ wt q' := fun q' ↦
    mul_nonneg (bernoulliWeight_nonneg A hq0.le hq1 q'.1)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hq1) hq0.le) _)
  have hQ_bound : ∑ q' ∈ Q, wt q' ≤ (2 : ℝ) ^ s * (1 / (q * r)) ^ k * I.card := by
    have h1 : ∑ q' ∈ Q, wt q' ≤
        ∑ W' ∈ A.powerset,
          match pickSet L W' with
          | some S =>
            ∑ T ∈ S.powerset.filter (fun T ↦ k ≤ T.card),
              ∑ i ∈ I.filter (fun i ↦ T ⊆ φ i), wt (W', T, i)
          | none => 0 := by
      dsimp only [Q]
      refine (sum_biUnion_le_of_nonneg _ _ wt hwt_nonneg).trans ?_
      refine Finset.sum_le_sum fun W' _ ↦ ?_
      cases pickSet L W' with
      | none => simp
      | some S =>
        refine (sum_biUnion_le_of_nonneg _ _ wt hwt_nonneg).trans ?_
        refine Finset.sum_le_sum fun T _ ↦ ?_
        rw [Finset.sum_image]
        intro i₁ _ i₂ _ hEq
        exact (Prod.mk.inj (Prod.mk.inj hEq).2).2
    refine h1.trans ?_
    calc ∑ W' ∈ A.powerset,
            (match pickSet L W' with
            | some S =>
              ∑ T ∈ S.powerset.filter (fun T ↦ k ≤ T.card),
                ∑ i ∈ I.filter (fun i ↦ T ⊆ φ i), wt (W', T, i)
            | none => 0)
        ≤ ∑ W' ∈ A.powerset,
            bernoulliWeight A q W' * ((2 : ℝ) ^ s * (1 / (q * r)) ^ k * (I.card : ℝ)) := by
          refine Finset.sum_le_sum fun W' _ ↦ ?_
          have hwW' := bernoulliWeight_nonneg A hq0.le hq1 W'
          cases hpk : pickSet L W' with
          | none => positivity
          | some S =>
            obtain ⟨hSL, _⟩ := pickSet_subset hpk
            obtain ⟨j, hjI, rfl⟩ := (hL S).mp hSL
            have hScard : (φ j).card ≤ s := hcard j hjI
            have hinner :
                ∑ T ∈ (φ j).powerset.filter (fun T ↦ k ≤ T.card),
                  ∑ i ∈ I.filter (fun i ↦ T ⊆ φ i), wt (W', T, i) ≤
                bernoulliWeight A q W' *
                  ∑ T ∈ (φ j).powerset.filter (fun T ↦ k ≤ T.card),
                    ((1 / (q * r)) ^ k * I.card) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun T hT ↦ ?_
              have hkT : k ≤ T.card := (Finset.mem_filter.mp hT).2
              simp only [wt, Finset.sum_const, nsmul_eq_mul]
              have hspT := hsp T
              have hrpow : (0 : ℝ) < r ^ T.card := pow_pos hr T.card
              have hflt_le : ((I.filter fun i ↦ T ⊆ φ i).card : ℝ) ≤
                  (I.card : ℝ) / r ^ T.card := by
                rw [le_div_iff₀ hrpow]; exact hspT
              have hbase : (1 - q) / (q * r) ≤ 1 / (q * r) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              have hbase_le_one : 1 / (q * r) ≤ 1 := by
                rw [div_le_one (by positivity)]; exact hqr
              have hpow_le : ((1 - q) / (q * r)) ^ T.card ≤ (1 / (q * r)) ^ k :=
                calc ((1 - q) / (q * r)) ^ T.card
                    ≤ (1 / (q * r)) ^ T.card :=
                      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hq1) (by positivity)) hbase _
                  _ ≤ (1 / (q * r)) ^ k :=
                      pow_le_pow_of_le_one (by positivity) hbase_le_one hkT
              calc ((I.filter fun i ↦ T ⊆ φ i).card : ℝ) *
                    (bernoulliWeight A q W' * ((1 - q) / q) ^ T.card)
                  ≤ ((I.card : ℝ) / r ^ T.card) *
                    (bernoulliWeight A q W' * ((1 - q) / q) ^ T.card) :=
                    mul_le_mul_of_nonneg_right hflt_le
                      (mul_nonneg hwW' (pow_nonneg (div_nonneg (sub_nonneg.mpr hq1) hq0.le) _))
                _ = bernoulliWeight A q W' * (((1 - q) / (q * r)) ^ T.card * I.card) := by
                    rw [div_pow, div_pow, mul_pow]; field_simp [hq0.ne', hr.ne']
                _ ≤ bernoulliWeight A q W' * ((1 / (q * r)) ^ k * I.card) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hwW'
            refine hinner.trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_left ?_ hwW'
            have hcnt : (((φ j).powerset.filter fun T ↦ k ≤ T.card).card : ℝ) ≤ (2 : ℝ) ^ s := by
              have hc1 : ((φ j).powerset.filter fun T ↦ k ≤ T.card).card ≤ 2 ^ (φ j).card := by
                calc ((φ j).powerset.filter fun T ↦ k ≤ T.card).card
                    ≤ (φ j).powerset.card := Finset.card_filter_le _ _
                  _ = 2 ^ (φ j).card := Finset.card_powerset _
              exact_mod_cast hc1.trans (Nat.pow_le_pow_right (by omega) hScard)
            calc (((φ j).powerset.filter fun T ↦ k ≤ T.card).card : ℝ) *
                  ((1 / (q * r)) ^ k * I.card)
                ≤ (2 : ℝ) ^ s * ((1 / (q * r)) ^ k * I.card) :=
                  mul_le_mul_of_nonneg_right hcnt (by positivity)
              _ = (2 : ℝ) ^ s * (1 / (q * r)) ^ k * I.card := by ring
      _ = (∑ W' ∈ A.powerset, bernoulliWeight A q W') *
            ((2 : ℝ) ^ s * (1 / (q * r)) ^ k * (I.card : ℝ)) := by
          rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ s * (1 / (q * r)) ^ k * (I.card : ℝ) := by
          rw [sum_bernoulliWeight, one_mul]
  exact hleQ.trans hQ_bound

/-! ### 4. Multi-Stage Inductive Proof of the Spread Lemma -/

private def spreadSteps : ℕ → ℕ
  | 0 => 0
  | s + 1 => spreadSteps ((s + 1) / 2) + 1

private lemma spreadSteps_le (s : ℕ) : spreadSteps s ≤ Nat.log 2 s + 1 := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    cases s with
    | zero => simp [spreadSteps]
    | succ s =>
      rw [spreadSteps]
      by_cases h0 : (s + 1) / 2 = 0
      · rw [h0, spreadSteps]; omega
      · have hlt : (s + 1) / 2 < s + 1 := Nat.div_lt_self (Nat.succ_pos s) (by omega)
        have h1 := ih ((s + 1) / 2) hlt
        have h2 : Nat.log 2 ((s + 1) / 2) + 1 = Nat.log 2 (s + 1) := by
          have hs2 : 2 ≤ s + 1 := by omega
          rw [Nat.log_of_one_lt_of_le (by omega) hs2]
        omega

private noncomputable def spreadThreshold (s : ℕ) : ℝ :=
  512 - 256 / ((s : ℝ) + 1)

private lemma spreadThreshold_ge (s : ℕ) : 256 ≤ spreadThreshold s := by
  unfold spreadThreshold
  have h1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have h2 : 256 / ((s : ℝ) + 1) ≤ 256 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

private lemma spreadThreshold_lt (s : ℕ) : spreadThreshold s < 512 := by
  unfold spreadThreshold
  have hpos : (0 : ℝ) < 256 / ((s : ℝ) + 1) := by positivity
  linarith

private noncomputable def spreadRoundBudget (s : ℕ) (ε : ℝ) : ℝ :=
  2 * (spreadSteps s : ℝ) + 4 * (1 - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε)

private lemma nat_mul_eight_le_eight_pow (k : ℕ) (hk : 1 ≤ k) : (8 * k : ℝ) ≤ (8 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have h1 : (8 : ℝ) ≤ (8 : ℝ) ^ k := by
      calc (8 : ℝ) = (8 : ℝ) ^ 1 := by norm_num
        _ ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith

private lemma logb_le_self_of_one_le (k : ℕ) (hk : 1 ≤ k) : Real.logb 2 (k : ℝ) ≤ (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hkpos, Real.rpow_natCast]
  have hnat : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  exact_mod_cast hnat

private lemma spreadRoundBudget_nonneg (s : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 ≤ spreadRoundBudget s ε := by
  unfold spreadRoundBudget
  have hlog : 0 ≤ Real.logb 2 (4 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hε0]; linarith)
  have hfac : (0 : ℝ) ≤ 1 - 1 / ((s : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  positivity

private lemma spread_step_combine {α ι : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset ι) (φ : ι → Finset α)
    (E : Finset α → Prop) [DecidablePred E]
    {p p₁ p₂ b₁ b₂ : ℝ} (hp1_0 : 0 ≤ p₁) (hp1_1 : p₁ ≤ 1) (hp2_0 : 0 ≤ p₂) (hp2_1 : p₂ ≤ 1)
    (hp_le : p₁ + p₂ - p₁ * p₂ ≤ p) (hp_1 : p ≤ 1) (hb2_0 : 0 ≤ b₂)
    (hbad : ∑ W₁ ∈ A.powerset, (if E W₁ then bernoulliWeight A p₁ W₁ else 0) ≤ b₁)
    (hgood : ∀ W₁ ∈ A.powerset, ¬ E W₁ →
      ∑ W₂ ∈ A.powerset, bernoulliWeight A p₂ W₂ *
        (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) ≤ b₂) :
    ∑ W ∈ A.powerset, (if ∀ i ∈ I, ¬ φ i ⊆ W then bernoulliWeight A p W else 0) ≤ b₁ + b₂ := by
  classical
  have hp12_0 : 0 ≤ p₁ + p₂ - p₁ * p₂ := by nlinarith
  have hmiss_eq :
      ∑ W ∈ A.powerset, (if ∀ i ∈ I, ¬ φ i ⊆ W then bernoulliWeight A p W else 0) =
        ∑ W ∈ A.powerset,
          bernoulliWeight A p W * (if ∀ i ∈ I, ¬ φ i ⊆ W then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun W _ ↦ by split_ifs <;> ring
  rw [hmiss_eq]
  have hcouple := bernoulli_sum_antitone A
    (f := fun W ↦ if ∀ i ∈ I, ¬ φ i ⊆ W then (1 : ℝ) else 0)
    (fun W₁ W₂ h12 _ ↦ by
      split_ifs with h2 h1
      · exact le_rfl
      · exfalso; exact h1 fun i hi hsub ↦ h2 i hi (hsub.trans h12)
      · norm_num
      · exact le_rfl)
    hp12_0 hp_le hp_1
  refine hcouple.trans ?_
  rw [← sum_bernoulliWeight_union A p₁ p₂]
  have houter :
      ∑ W₁ ∈ A.powerset, ∑ W₂ ∈ A.powerset,
          bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ *
            (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) ≤
        ∑ W₁ ∈ A.powerset, (if E W₁ then bernoulliWeight A p₁ W₁ else 0) +
        ∑ W₁ ∈ A.powerset, bernoulliWeight A p₁ W₁ * b₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun W₁ hW₁ ↦ ?_
    have hw1 := bernoulliWeight_nonneg A hp1_0 hp1_1 W₁
    by_cases hEW₁ : E W₁
    · simp only [hEW₁, ↓reduceIte]
      have hle1 : ∑ W₂ ∈ A.powerset,
          bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ *
            (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) ≤
          bernoulliWeight A p₁ W₁ := by
        calc ∑ W₂ ∈ A.powerset,
              bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ *
                (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0)
            ≤ ∑ W₂ ∈ A.powerset, bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ := by
              refine Finset.sum_le_sum fun W₂ _ ↦ ?_
              have hw2 := bernoulliWeight_nonneg A hp2_0 hp2_1 W₂
              split_ifs <;> nlinarith
          _ = bernoulliWeight A p₁ W₁ * ∑ W₂ ∈ A.powerset, bernoulliWeight A p₂ W₂ := by
              rw [← Finset.mul_sum]
          _ = bernoulliWeight A p₁ W₁ := by rw [sum_bernoulliWeight, mul_one]
      linarith [mul_nonneg hw1 hb2_0]
    · simp only [hEW₁, ↓reduceIte, zero_add]
      have hfac : ∑ W₂ ∈ A.powerset,
            bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ *
              (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) =
          bernoulliWeight A p₁ W₁ * ∑ W₂ ∈ A.powerset,
            bernoulliWeight A p₂ W₂ *
              (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W₂ _ ↦ by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (hgood W₁ hW₁ hEW₁) hw1
  refine houter.trans ?_
  have hsum2 : ∑ W₁ ∈ A.powerset, bernoulliWeight A p₁ W₁ * b₂ = b₂ := by
    rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]
  linarith

/-- Core inductive theorem for indexed spread families. -/
private lemma spread_lemma_indexed {ι : Type*} [DecidableEq α]
    (s : ℕ) (A : Finset α) (I : Finset ι) (φ : ι → Finset α) (hI : I.Nonempty)
    (hsub : ∀ i ∈ I, φ i ⊆ A) (hcard : ∀ i ∈ I, (φ i).card ≤ s)
    {r q₀ p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hq0 : 0 < q₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : spreadThreshold s / q₀ ≤ r)
    (hp : q₀ * spreadRoundBudget s ε ≤ p)
    (hsp : IsIndexedSpread r I φ) :
    ∑ W ∈ A.powerset, (if ∀ i ∈ I, ¬ φ i ⊆ W then bernoulliWeight A p W else 0) ≤
      (1 - 1 / ((s : ℝ) + 1)) * ε := by
  classical
  induction s using Nat.strongRecOn generalizing I φ r p with
  | ind s ih =>
    cases s with
    | zero =>
      simp only [Nat.cast_zero, zero_add, div_one, sub_self, zero_mul]
      obtain ⟨i₀, hi₀⟩ := hI
      have hφ0 : φ i₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard i₀ hi₀))
      have hzero : ∀ W ∈ A.powerset,
          (if ∀ i ∈ I, ¬ φ i ⊆ W then bernoulliWeight A p W else 0) = 0 := by
        intro W _
        have hnot : ¬ ∀ i ∈ I, ¬ φ i ⊆ W := fun hall ↦
          hall i₀ hi₀ (by rw [hφ0]; exact Finset.empty_subset W)
        simp [hnot]
      rw [Finset.sum_eq_zero hzero]
    | succ s₀ =>
      let s : ℕ := s₀ + 1
      let s' : ℕ := s / 2
      let k : ℕ := s' + 1
      have hs'_lt : s' < s := Nat.div_lt_self (Nat.succ_pos s₀) (by omega)
      have hk1 : 1 ≤ k := Nat.succ_pos s'
      have hs_le_2k : s ≤ 2 * k := by dsimp only [s, s', k]; omega
      -- Step 1: Reciprocal gap `1 / (4 * k) ≤ 1 / (s' + 1) - 1 / (s + 1)`.
      have hgap : (1 : ℝ) / (4 * (k : ℝ)) ≤ 1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1) := by
        have hk_eq : (k : ℝ) = (s' : ℝ) + 1 := by simp [k]
        have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        rw [← hk_eq, div_sub_div _ _ hk_pos.ne' hs_pos.ne', one_mul, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hnat_ineq : s + 1 ≤ 4 * (s - s') := by dsimp only [s, s']; omega
        have hcast : (s : ℝ) + 1 ≤ 4 * ((s : ℝ) - (s' : ℝ)) := by
          have hs'_le : s' ≤ s := le_of_lt hs'_lt
          have := Nat.cast_le (α := ℝ).mpr hnat_ineq
          push_cast [Nat.cast_sub hs'_le] at this
          linarith
        nlinarith [hk_eq]
      -- Step 2: Spreadness retention ratio `c = spreadThreshold s' / spreadThreshold s`.
      let c : ℝ := spreadThreshold s' / spreadThreshold s
      have hTs_pos : 0 < spreadThreshold s := by linarith [spreadThreshold_ge s]
      have hTs'_pos : 0 < spreadThreshold s' := by linarith [spreadThreshold_ge s']
      have hc0 : 0 < c := div_pos hTs'_pos hTs_pos
      have hc1 : c ≤ 1 := by
        rw [div_le_one hTs_pos]
        unfold spreadThreshold
        have : (s' : ℝ) + 1 ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_lt hs'_lt)
        have : 256 / ((s : ℝ) + 1) ≤ 256 / ((s' : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
        linarith
      have halpha : (1 : ℝ) / (8 * (k : ℝ)) ≤ 1 - c := by
        have hsub_T : 1 - c =
            (256 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1))) / spreadThreshold s := by
          dsimp only [c]
          rw [one_sub_div hTs_pos.ne']
          congr 1
          unfold spreadThreshold
          ring
        rw [hsub_T, le_div_iff₀ hTs_pos]
        have hlt512 := spreadThreshold_lt s
        calc (1 : ℝ) / (8 * (k : ℝ)) * spreadThreshold s
            ≤ (1 : ℝ) / (8 * (k : ℝ)) * 512 := by
              exact mul_le_mul_of_nonneg_left hlt512.le (by positivity)
          _ = 256 * ((1 : ℝ) / (4 * (k : ℝ))) := by ring
          _ ≤ 256 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) := by nlinarith
      -- Basic positivity and parameter bounds.
      have hsteps_pos : 1 ≤ spreadSteps s := by dsimp only [s]; rw [spreadSteps]; omega
      have hlog_nonneg : 0 ≤ Real.logb 2 (4 / ε) :=
        Real.logb_nonneg (by norm_num) (by rw [one_le_div hε0]; linarith)
      have hbud_ge : 2 ≤ spreadRoundBudget s ε := by
        unfold spreadRoundBudget
        have h1 : (1 : ℝ) ≤ (spreadSteps s : ℝ) := by exact_mod_cast hsteps_pos
        have h2 : (0 : ℝ) ≤ 1 - 1 / ((s : ℝ) + 1) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        nlinarith [mul_nonneg h2 hlog_nonneg]
      have hq0_le1 : q₀ ≤ 1 := by nlinarith
      have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hTs_pos hq0) hr
      have hqr_ge : 256 ≤ q₀ * r := by
        calc (256 : ℝ) ≤ spreadThreshold s := spreadThreshold_ge s
          _ = q₀ * (spreadThreshold s / q₀) := by field_simp [hq0.ne']
          _ ≤ q₀ * r := mul_le_mul_of_nonneg_left hr hq0.le
      -- Step 3: Semantic bad index set and single-round Markov bound.
      let badIdx : Finset α → Finset ι := fun W ↦
        I.filter fun i ↦ ∀ j ∈ I, φ j ⊆ φ i ∪ W → k ≤ (φ j \ W).card
      let E : Finset α → Prop := fun W ↦
        (1 - c) * (I.card : ℝ) < ((badIdx W).card : ℝ)
      have hE_anti : ∀ W₁ W₂, W₁ ⊆ W₂ → W₂ ⊆ A → E W₂ → E W₁ := by
        intro W₁ W₂ h12 _ hE2
        dsimp only [E] at hE2 ⊢
        refine hE2.trans_le (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, fun j hj hsub1 ↦ ?_⟩
        have hsub2 : φ j ⊆ φ i ∪ W₂ := hsub1.trans (Finset.union_subset_union_right h12)
        have hsd : φ j \ W₂ ⊆ φ j \ W₁ := Finset.sdiff_subset_sdiff Finset.Subset.rfl h12
        exact (hi.2 j hj hsub2).trans (Finset.card_le_card hsd)
      let L : List (Finset α) := (I.image φ).toList
      have hL : ∀ S, S ∈ L ↔ ∃ i ∈ I, φ i = S := by
        intro S; simp only [L, Finset.mem_toList, Finset.mem_image]
      have hbad_sub_pick : ∀ W : Finset α,
          (badIdx W).card ≤ (I.filter fun i ↦ pickSetBad L k W (φ i ∪ W) = true).card := by
        intro W
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp
          (pickSet_isSome ((hL (φ i)).mpr ⟨i, hi.1, rfl⟩)
            (Finset.subset_union_left (s₂ := W)))
        obtain ⟨hSL, hSU⟩ := pickSet_subset hS
        obtain ⟨j, hjI, rfl⟩ := (hL S).mp hSL
        simpa [pickSetBad, hS] using hi.2 j hjI hSU
      have hexp := single_round_shrink_expectation A I φ hsub (s := s) (k := k) hcard hr_pos hq0
        hq0_le1 (by linarith) hsp L hL
      have hmarkov : ∑ W ∈ A.powerset, (if E W then bernoulliWeight A q₀ W else 0) ≤
          (1 / 2 : ℝ) ^ k := by
        have hIpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
        have h1c_pos : 0 < 1 - c := lt_of_lt_of_le (by positivity) halpha
        have hmul : ((1 - c) * (I.card : ℝ)) *
            ∑ W ∈ A.powerset, (if E W then bernoulliWeight A q₀ W else 0) ≤
            (2 : ℝ) ^ s * (1 / (q₀ * r)) ^ k * (I.card : ℝ) := by
          rw [Finset.mul_sum]
          calc ∑ W ∈ A.powerset, (1 - c) * (I.card : ℝ) *
                (if E W then bernoulliWeight A q₀ W else 0)
              ≤ ∑ W ∈ A.powerset, bernoulliWeight A q₀ W * ((badIdx W).card : ℝ) := by
                refine Finset.sum_le_sum fun W _ ↦ ?_
                have hw := bernoulliWeight_nonneg A hq0.le hq0_le1 W
                by_cases hEW : E W
                · simp only [hEW, ↓reduceIte]
                  dsimp only [E] at hEW
                  nlinarith
                · simp only [hEW, ↓reduceIte, mul_zero]
                  positivity
            _ ≤ ∑ W ∈ A.powerset, bernoulliWeight A q₀ W *
                ((I.filter fun i ↦ pickSetBad L k W (φ i ∪ W) = true).card : ℝ) := by
                refine Finset.sum_le_sum fun W _ ↦
                  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hbad_sub_pick W))
                    (bernoulliWeight_nonneg A hq0.le hq0_le1 W)
            _ ≤ (2 : ℝ) ^ s * (1 / (q₀ * r)) ^ k * (I.card : ℝ) := hexp
        have h1 : (2 : ℝ) ^ s * (1 / (q₀ * r)) ^ k ≤ (1 / 64 : ℝ) ^ k := by
          have h2s : (2 : ℝ) ^ s ≤ (4 : ℝ) ^ k := by
            calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 * k) :=
                  pow_le_pow_right₀ (by norm_num) hs_le_2k
              _ = ((2 : ℝ) ^ 2) ^ k := by rw [pow_mul]
              _ = (4 : ℝ) ^ k := by norm_num
          have hqr_inv : 1 / (q₀ * r) ≤ 1 / 256 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqr_ge
          calc (2 : ℝ) ^ s * (1 / (q₀ * r)) ^ k
              ≤ (4 : ℝ) ^ k * (1 / 256 : ℝ) ^ k :=
                mul_le_mul h2s (pow_le_pow_left₀ (by positivity) hqr_inv k) (by positivity)
                  (by positivity)
            _ = (4 * (1 / 256 : ℝ)) ^ k := by rw [← mul_pow]
            _ = (1 / 64 : ℝ) ^ k := by norm_num
        have h2 : (1 / 64 : ℝ) ^ k ≤ (1 - c) * (1 / 2 : ℝ) ^ k := by
          calc (1 / 64 : ℝ) ^ k = (1 / 8 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
            _ ≤ (1 / (8 * (k : ℝ))) * (1 / 2 : ℝ) ^ k := by
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · rw [one_div_pow]
                  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
                    (nat_mul_eight_le_eight_pow k hk1)
                · exact pow_le_pow_left₀ (by positivity) (by norm_num) k
            _ ≤ (1 - c) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right halpha (by positivity)
        have htot : ((1 - c) * (I.card : ℝ)) *
            ∑ W ∈ A.powerset, (if E W then bernoulliWeight A q₀ W else 0) ≤
            ((1 - c) * (I.card : ℝ)) * (1 / 2 : ℝ) ^ k := by
          calc ((1 - c) * (I.card : ℝ)) *
                ∑ W ∈ A.powerset, (if E W then bernoulliWeight A q₀ W else 0)
              ≤ (2 : ℝ) ^ s * (1 / (q₀ * r)) ^ k * (I.card : ℝ) := hmul
            _ ≤ (1 / 64 : ℝ) ^ k * (I.card : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hIpos.le
            _ ≤ ((1 - c) * (1 / 2 : ℝ) ^ k) * (I.card : ℝ) :=
                mul_le_mul_of_nonneg_right h2 hIpos.le
            _ = ((1 - c) * (I.card : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
        exact le_of_mul_le_mul_left htot (mul_pos h1c_pos hIpos)
      -- Step 4: Amplify over `m` independent rounds so `(1 / 2) ^ (k * m) ≤ ε / (4 * k)`.
      let m : ℕ := Nat.ceil (Real.logb 2 (4 * (k : ℝ) / ε) / (k : ℝ))
      have h4kε_pos : 0 < 4 * (k : ℝ) / ε := by positivity
      have hm_le : (m : ℝ) ≤ 2 + Real.logb 2 (4 / ε) / (k : ℝ) := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hlog_split : Real.logb 2 (4 * (k : ℝ) / ε) =
            Real.logb 2 (4 / ε) + Real.logb 2 (k : ℝ) := by
          rw [show 4 * (k : ℝ) / ε = (4 / ε) * (k : ℝ) by ring,
            Real.logb_mul (by positivity) hkpos.ne']
        have hlogk_div : Real.logb 2 (k : ℝ) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hkpos]; exact logb_le_self_of_one_le k hk1
        have hceil : (m : ℝ) < Real.logb 2 (4 * (k : ℝ) / ε) / (k : ℝ) + 1 :=
          Nat.ceil_lt_add_one (div_nonneg (Real.logb_nonneg (by norm_num) (by
            rw [one_le_div hε0]
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            linarith)) hkpos.le)
        rw [hlog_split, add_div] at hceil
        linarith
      have hamp_prob : ((1 / 2 : ℝ) ^ k) ^ m ≤ (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * ε := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hkm : Real.logb 2 (4 * (k : ℝ) / ε) ≤ (k * m : ℝ) := by
          have := Nat.le_ceil (Real.logb 2 (4 * (k : ℝ) / ε) / (k : ℝ))
          rw [div_le_iff₀ hkpos] at this
          linarith
        have hpow_ge : 4 * (k : ℝ) / ε ≤ (2 : ℝ) ^ (k * m) := by
          rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) h4kε_pos]
          exact_mod_cast hkm
        have hinv : ((1 / 2 : ℝ) ^ k) ^ m ≤ ε / (4 * (k : ℝ)) := by
          rw [← pow_mul, one_div_pow,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          rw [div_le_iff₀ hε0] at hpow_ge
          linarith
        calc ((1 / 2 : ℝ) ^ k) ^ m ≤ ε / (4 * (k : ℝ)) := hinv
          _ = (1 / (4 * (k : ℝ))) * ε := by ring
          _ ≤ (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * ε :=
              mul_le_mul_of_nonneg_right hgap hε0.le
      -- Step 5: Split `p` into `p₁ = 1 - (1 - q₀)^m` and `p₂ = q₀ * spreadRoundBudget s' ε`.
      let p₁ : ℝ := 1 - (1 - q₀) ^ m
      let p₂ : ℝ := q₀ * spreadRoundBudget s' ε
      have hp1_nonneg : 0 ≤ p₁ :=
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq0_le1) (by linarith))
      have hp1_le1 : p₁ ≤ 1 := by
        have : 0 ≤ (1 - q₀) ^ m := pow_nonneg (sub_nonneg.mpr hq0_le1) m
        linarith
      have hp2_nonneg : 0 ≤ p₂ :=
        mul_nonneg hq0.le (spreadRoundBudget_nonneg s' hε0 hε1)
      have hbud_step : (m : ℝ) + spreadRoundBudget s' ε ≤ spreadRoundBudget s ε := by
        have hstep_eq : spreadSteps s = spreadSteps s' + 1 := by
          dsimp only [s, s']; rw [spreadSteps]
        unfold spreadRoundBudget
        rw [hstep_eq]
        push_cast
        have hdiff : 4 * (1 - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε) -
            4 * (1 - 1 / ((s' : ℝ) + 1)) * Real.logb 2 (4 / ε) =
            4 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε) := by ring
        have h4gap : Real.logb 2 (4 / ε) / (k : ℝ) ≤
            4 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε) := by
          have : 1 / (k : ℝ) ≤ 4 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) := by
            have := mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 4)
            have h4 : 4 * ((1 : ℝ) / (4 * (k : ℝ))) = 1 / (k : ℝ) := by
              have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
              field_simp [hkpos.ne']
            linarith
          calc Real.logb 2 (4 / ε) / (k : ℝ) = (1 / (k : ℝ)) * Real.logb 2 (4 / ε) := by ring
            _ ≤ 4 * (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε) :=
                mul_le_mul_of_nonneg_right this hlog_nonneg
        linarith
      have hp2_le1 : p₂ ≤ 1 := by
        have hle : p₂ ≤ q₀ * spreadRoundBudget s ε :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) m]) hq0.le
        exact (hle.trans hp).trans hp1
      have hp12_le_p : p₁ + p₂ - p₁ * p₂ ≤ p := by
        have hp1_le_mq : p₁ ≤ (m : ℝ) * q₀ := one_sub_pow_le_mul hq0.le hq0_le1 m
        have h0 : 0 ≤ p₁ * p₂ := mul_nonneg hp1_nonneg hp2_nonneg
        have hsum : (m : ℝ) * q₀ + p₂ = q₀ * ((m : ℝ) + spreadRoundBudget s' ε) := by
          dsimp only [p₂]; ring
        have hle : q₀ * ((m : ℝ) + spreadRoundBudget s' ε) ≤ q₀ * spreadRoundBudget s ε :=
          mul_le_mul_of_nonneg_left hbud_step hq0.le
        linarith
      -- Step 6: Couple `p` to `p₁ + p₂ - p₁ * p₂` and combine Stage `s` with IH at `s'`.
      have hih_nonneg : 0 ≤ (1 - 1 / ((s' : ℝ) + 1)) * ε := by
        have : (0 : ℝ) ≤ 1 - 1 / ((s' : ℝ) + 1) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        exact mul_nonneg this hε0.le
      have hamp : ∑ W₁ ∈ A.powerset, (if E W₁ then bernoulliWeight A p₁ W₁ else 0) ≤
          ((1 / 2 : ℝ) ^ k) ^ m :=
        bernoulli_amplify A hE_anti hq0.le hq0_le1 (by positivity) hmarkov m
      have hgood : ∀ W₁ ∈ A.powerset, ¬ E W₁ →
          ∑ W₂ ∈ A.powerset, bernoulliWeight A p₂ W₂ *
            (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0) ≤
          (1 - 1 / ((s' : ℝ) + 1)) * ε := by
        intro W₁ _ hEW₁
        let I' : Finset ι := I \ badIdx W₁
        have hI'_sub : I' ⊆ I := Finset.sdiff_subset
        have hbad_sub : badIdx W₁ ⊆ I := Finset.filter_subset _ _
        have hI'_card : c * (I.card : ℝ) ≤ (I'.card : ℝ) := by
          have hle_bad : ((badIdx W₁).card : ℝ) ≤ (1 - c) * (I.card : ℝ) :=
            not_lt.mp hEW₁
          have hcard_sd : (I'.card : ℝ) = (I.card : ℝ) - ((badIdx W₁).card : ℝ) := by
            have hnat : (I \ badIdx W₁).card = I.card - (badIdx W₁).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbad_sub]
            have hle := Finset.card_le_card hbad_sub
            rw [show I' = I \ badIdx W₁ from rfl, hnat, Nat.cast_sub hle]
          linarith
        have hI'_nonempty : I'.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have h0 : (I'.card : ℝ) = 0 := by simp [hemp]
          have hpos : 0 < c * (I.card : ℝ) := mul_pos hc0 (Nat.cast_pos.mpr hI.card_pos)
          linarith
        have hex : ∀ i ∈ I', ∃ j ∈ I, φ j ⊆ φ i ∪ W₁ ∧ (φ j \ W₁).card ≤ s' := by
          intro i hi
          rw [Finset.mem_sdiff] at hi
          have hnot : ¬ ∀ j ∈ I, φ j ⊆ φ i ∪ W₁ → k ≤ (φ j \ W₁).card := by
            intro hall
            exact hi.2 (Finset.mem_filter.mpr ⟨hi.1, hall⟩)
          push Not at hnot
          obtain ⟨j, hjI, hjSub, hjLt⟩ := hnot
          exact ⟨j, hjI, hjSub, by dsimp only [k] at hjLt; omega⟩
        let witness : ι → ι := fun i ↦
          if hi : i ∈ I' then (hex i hi).choose else i
        let ψ : ι → Finset α := fun i ↦ φ (witness i) \ W₁
        have hψ_spec : ∀ i ∈ I', witness i ∈ I ∧ φ (witness i) ⊆ φ i ∪ W₁ ∧
            (ψ i).card ≤ s' := by
          intro i hi
          have h := (hex i hi).choose_spec
          simpa [witness, ψ, hi] using h
        have hψ_sub_φ : ∀ i ∈ I', ψ i ⊆ φ i := by
          intro i hi x hx
          rw [Finset.mem_sdiff] at hx
          rcases Finset.mem_union.mp ((hψ_spec i hi).2.1 hx.1) with hxi | hxW
          · exact hxi
          · exact absurd hxW hx.2
        have hψ_sub_A : ∀ i ∈ I', ψ i ⊆ A := fun i hi ↦
          (hψ_sub_φ i hi).trans (hsub i (hI'_sub hi))
        have hψ_spread : IsIndexedSpread (c * r) I' ψ :=
          isIndexedSpread_shrink hr_pos.le hc0.le hc1 hsp hI'_sub hψ_sub_φ hI'_card
        have hcr_ge : spreadThreshold s' / q₀ ≤ c * r := by
          calc spreadThreshold s' / q₀
              = c * (spreadThreshold s / q₀) := by dsimp only [c]; field_simp [hTs_pos.ne']
            _ ≤ c * r := mul_le_mul_of_nonneg_left hr hc0.le
        have hih_res := ih s' hs'_lt I' ψ hI'_nonempty hψ_sub_A
          (fun i hi ↦ (hψ_spec i hi).2.2) hp2_nonneg hp2_le1 hcr_ge le_rfl hψ_spread
        calc ∑ W₂ ∈ A.powerset,
              bernoulliWeight A p₂ W₂ *
                (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then (1 : ℝ) else 0)
            = ∑ W₂ ∈ A.powerset,
                (if ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂ then bernoulliWeight A p₂ W₂ else 0) :=
              Finset.sum_congr rfl fun W₂ _ ↦ by split_ifs <;> ring
          _ ≤ ∑ W₂ ∈ A.powerset,
                (if ∀ i ∈ I', ¬ ψ i ⊆ W₂ then bernoulliWeight A p₂ W₂ else 0) := by
              refine Finset.sum_le_sum fun W₂ _ ↦ ?_
              have hw2 := bernoulliWeight_nonneg A hp2_nonneg hp2_le1 W₂
              by_cases h12 : ∀ i ∈ I, ¬ φ i ⊆ W₁ ∪ W₂
              · have h2' : ∀ i ∈ I', ¬ ψ i ⊆ W₂ := by
                  intro i hi hsub2
                  have hwi := (hψ_spec i hi).1
                  apply h12 (witness i) hwi
                  intro x hx
                  by_cases hxW₁ : x ∈ W₁
                  · exact Finset.mem_union_left W₂ hxW₁
                  · exact Finset.mem_union_right W₁
                      (hsub2 (Finset.mem_sdiff.mpr ⟨hx, hxW₁⟩))
                rw [ite_eq_left h12, ite_eq_left h2']
              · rw [ite_eq_right h12]
                split_ifs
                · exact hw2
                · exact le_rfl
          _ ≤ (1 - 1 / ((s' : ℝ) + 1)) * ε := hih_res
      have hcomb := spread_step_combine A I φ E hp1_nonneg hp1_le1 hp2_nonneg hp2_le1
        hp12_le_p hp1 hih_nonneg hamp hgood
      have htot_eps :
          (1 / ((s' : ℝ) + 1) - 1 / ((s : ℝ) + 1)) * ε + (1 - 1 / ((s' : ℝ) + 1)) * ε =
            (1 - 1 / ((s : ℝ) + 1)) * ε := by ring
      linarith [hamp_prob]

/-- **The Spread Lemma (Robust Sunflower Lemma)** (Alweiss–Lovett–Wu–Zhang 2020, Rao 2020,
Tao 2020, Bell–Chueluecha–Warnke 2021).

There exists a universal constant `K > 0` such that for any finite universe `A`, any nonempty
`r`-spread family `ℱ` of subsets of `A` of cardinality at most `s ≥ 2`, and any `0 < p, ε ≤ 1 / 2`
satisfying `r ≥ K * (1 / p) * Real.log (s / ε)`, the probability that a `p`-random subset `W ⊆ A`
contains no member of `ℱ` is at most `ε`. -/
theorem spread_lemma :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : Type*} [DecidableEq α] (A : Finset α) (ℱ : Finset (Finset α)) (s : ℕ)
        {p ε r : ℝ},
        ℱ.Nonempty →
        (∀ S ∈ ℱ, S ⊆ A) →
        (∀ S ∈ ℱ, S.card ≤ s) →
        2 ≤ s →
        0 < p → p ≤ 1 / 2 →
        0 < ε → ε ≤ 1 / 2 →
        K * (1 / p) * Real.log ((s : ℝ) / ε) ≤ r →
        IsSpread r ℱ →
        bernoulliMissProb A p ℱ ≤ ε := by
  refine ⟨16384, by norm_num, ?_⟩
  intro α _ A ℱ s p ε r hℱ hsub hcard hs hp0 hp1 hε0 hε1 hr hsp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs2_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog_s : Real.logb 2 (s : ℝ) ≥ 1 :=
    (Real.le_logb_iff_rpow_le (by norm_num) hs_pos).mpr (by simpa using hs2_real)
  have hlog_inv_eps : Real.logb 2 (1 / ε) ≥ 1 :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by
      rw [Real.rpow_one, le_div_iff₀ hε0]; linarith)
  have hsteps : (spreadSteps s : ℝ) ≤ 2 * Real.logb 2 (s : ℝ) := by
    have hnat_log : (Nat.log 2 s : ℝ) ≤ Real.logb 2 (s : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hst : (spreadSteps s : ℝ) ≤ (Nat.log 2 s : ℝ) + 1 := by
      exact_mod_cast spreadSteps_le s
    linarith
  have hbud_le : spreadRoundBudget s ε ≤ 32 * Real.log ((s : ℝ) / ε) := by
    unfold spreadRoundBudget
    have hlog4 : Real.logb 2 (4 / ε) = 2 + Real.logb 2 (1 / ε) := by
      rw [show (4 : ℝ) / ε = 4 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity)]
      have : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one
          (by norm_num)]
        ring
      rw [this]
    have hfac_le : 1 - 1 / ((s : ℝ) + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((s : ℝ) + 1) := by positivity
      linarith
    have hlog_4eps_pos : 0 ≤ Real.logb 2 (4 / ε) := by linarith
    have hsum_logb : Real.logb 2 (s : ℝ) + Real.logb 2 (1 / ε) =
        Real.logb 2 ((s : ℝ) / ε) := by
      rw [← Real.logb_mul hs_pos.ne' (by positivity), mul_one_div]
    have hlogb_le_log : Real.logb 2 ((s : ℝ) / ε) ≤ 2 * Real.log ((s : ℝ) / ε) := by
      rw [Real.logb]
      have hlog_pos : 0 ≤ Real.log ((s : ℝ) / ε) :=
        Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    calc 2 * (spreadSteps s : ℝ) + 4 * (1 - 1 / ((s : ℝ) + 1)) * Real.logb 2 (4 / ε)
        ≤ 2 * (2 * Real.logb 2 (s : ℝ)) + 4 * 1 * (2 + Real.logb 2 (1 / ε)) := by
          rw [hlog4]; nlinarith
      _ ≤ 12 * (Real.logb 2 (s : ℝ) + Real.logb 2 (1 / ε)) := by linarith
      _ = 12 * Real.logb 2 ((s : ℝ) / ε) := by rw [hsum_logb]
      _ ≤ 12 * (2 * Real.log ((s : ℝ) / ε)) := by linarith
      _ ≤ 32 * Real.log ((s : ℝ) / ε) := by
          have : 0 ≤ Real.log ((s : ℝ) / ε) :=
            Real.log_nonneg (by rw [one_le_div hε0]; linarith)
          linarith
  have hlog_pos : 0 < Real.log ((s : ℝ) / ε) :=
    Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let q₀ : ℝ := 512 / r
  have hq0_pos : 0 < q₀ := by positivity
  have hTs_le : spreadThreshold s / q₀ ≤ r := by
    dsimp only [q₀]
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_right (spreadThreshold_lt s).le hr_pos.le).trans_eq (mul_comm _ _)
  have hqp_le : q₀ * spreadRoundBudget s ε ≤ p := by
    dsimp only [q₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    calc 512 * spreadRoundBudget s ε
        ≤ 512 * (32 * Real.log ((s : ℝ) / ε)) := by linarith
      _ = (16384 * (1 / p) * Real.log ((s : ℝ) / ε)) * p := by field_simp [hp0.ne']; ring
      _ ≤ r * p := mul_le_mul_of_nonneg_right hr hp0.le
      _ = p * r := mul_comm r p
  have hres := spread_lemma_indexed s A ℱ id hℱ hsub hcard hε0 hε1 hq0_pos hp0.le (by linarith)
    hTs_le hqp_le ((isSpread_iff_isIndexedSpread r ℱ).mp hsp)
  calc bernoulliMissProb A p ℱ
      = ∑ W ∈ A.powerset, (if ∀ S ∈ ℱ, ¬ S ⊆ W then bernoulliWeight A p W else 0) := rfl
    _ ≤ (1 - 1 / ((s : ℝ) + 1)) * ε := hres
    _ ≤ 1 * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε0.le
        have : (0 : ℝ) ≤ 1 / ((s : ℝ) + 1) := by positivity
        linarith
    _ = ε := one_mul ε

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

private example : IsSpread (2 : ℝ) ({({0} : Finset ℕ), ({1} : Finset ℕ)} : Finset (Finset ℕ)) := by
  intro Z
  by_cases h0 : Z = ∅
  · subst h0; norm_num
  · by_cases h1 : Z = {0}
    · subst h1; norm_num; decide
    · by_cases h2 : Z = {1}
      · subst h2; norm_num; decide
      · have hfilt : ({({0} : Finset ℕ), {1}} : Finset (Finset ℕ)).filter (fun S ↦ Z ⊆ S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro S hS hZS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl
          · rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
            · exact h0 rfl
            · exact h1 rfl
          · rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
            · exact h0 rfl
            · exact h2 rfl
        rw [hfilt]; simp

end PaperLib.SetFamily
