/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balinski–Young Divisor Apportionment Methods and Quota Properties

This module formalizes classical divisor apportionment methods over arbitrary finite state index
types `ι` following Balinski and Young (2001):

1. **Divisor functions (`DivisorFunction`)**: strictly increasing functions `δ : ℕ → ℝ`
   satisfying the Balinski–Young rounding bounds `s ≤ δ s ≤ s + 1` for all `s : ℕ`, including
   both unconstrained methods (`δ 0 > 0`) and methods guaranteeing nonzero allocations
   (`GuaranteesNonzero δ`, i.e., `δ 0 = 0`).
2. **Standard quotas and quota violations**: `standardDivisor`, `standardQuota`, `lowerQuota`,
   `upperQuota`, `ViolatesLowerQuota`, `ViolatesUpperQuota`, `HasLowerQuotaViolation`,
   `HasUpperQuotaViolation`, and `HasQuotaViolation`.
3. **Min-max priority characterization and uniqueness**: `IsDivisorApportionment` (exact
   Balinski–Young cutoff condition), `exists_isDivisorApportionment` (greedy step construction),
   `isDivisorApportionment_unique_of_noTies`, and the noncomputable `divisorApportion` function.
4. **Classical and modified divisor methods**: `adamsDivisor`, `jeffersonDivisor`,
   `modifiedJeffersonDivisor`, `websterDivisor`, `modifiedWebsterDivisor`,
   `huntingtonHillDivisor`, and `deanDivisor`.
5. **Balinski–Young structural theorems**: neutrality (`divisorApportion_comp_equiv`),
   proportionality / scale invariance (`divisorApportion_smul`), house monotonicity
   (`isDivisorApportionment_houseMonotone`, `divisorApportion_houseMonotone`), incompatibility of
   simultaneous upper and lower quota violations (`no_upper_and_lower_quota_violation`), and
   absence of quota violations for two states (`no_quota_violation_two_states`).

## Main declarations

- `PaperLib.SocialChoice.DivisorFunction`,
  `PaperLib.SocialChoice.DivisorFunction.GuaranteesNonzero`,
  `PaperLib.SocialChoice.IsDivisorApportionment`, `PaperLib.SocialChoice.NoPriorityTies`,
  `PaperLib.SocialChoice.divisorApportion`.
- `PaperLib.SocialChoice.standardDivisor`, `PaperLib.SocialChoice.standardQuota`,
  `PaperLib.SocialChoice.lowerQuota`, `PaperLib.SocialChoice.upperQuota`,
  `PaperLib.SocialChoice.ViolatesLowerQuota`, `PaperLib.SocialChoice.ViolatesUpperQuota`,
  `PaperLib.SocialChoice.HasQuotaViolation`.
- `PaperLib.SocialChoice.adamsDivisor`, `PaperLib.SocialChoice.jeffersonDivisor`,
  `PaperLib.SocialChoice.modifiedJeffersonDivisor`, `PaperLib.SocialChoice.websterDivisor`,
  `PaperLib.SocialChoice.modifiedWebsterDivisor`, `PaperLib.SocialChoice.huntingtonHillDivisor`,
  `PaperLib.SocialChoice.deanDivisor`.
- `PaperLib.SocialChoice.isDivisorApportionment_comp_equiv`,
  `PaperLib.SocialChoice.divisorApportion_comp_equiv`,
  `PaperLib.SocialChoice.isDivisorApportionment_smul`,
  `PaperLib.SocialChoice.divisorApportion_smul`,
  `PaperLib.SocialChoice.isDivisorApportionment_houseMonotone`,
  `PaperLib.SocialChoice.divisorApportion_houseMonotone`,
  `PaperLib.SocialChoice.no_upper_and_lower_quota_violation`,
  `PaperLib.SocialChoice.no_quota_violation_two_states`.

## References

- M. L. Balinski and H. P. Young, *The Quota Method of Apportionment*, Amer. Math. Monthly 82
  (1975), 701–730, doi:10.1080/00029890.1975.11993911.
- M. L. Balinski and H. P. Young, *Fair Representation: Meeting the Ideal of One Man, One Vote*,
  2nd ed., Brookings Institution Press, 2001.
-/

public section

namespace PaperLib.SocialChoice

/-! ### Divisor functions -/

/-- A Balinski–Young divisor function `δ : ℕ → ℝ` is strictly increasing and satisfies the
signpost rounding bounds `s ≤ δ s ≤ s + 1` for every `s : ℕ`. -/
@[ext]
structure DivisorFunction where
  /-- Underlying sequence of divisor thresholds at integer seat counts. -/
  toFun : ℕ → ℝ
  /-- Strict monotonicity of divisor thresholds. -/
  strictMono' : StrictMono toFun
  /-- Lower rounding bound `s ≤ δ s`. -/
  nat_le' : ∀ s : ℕ, (s : ℝ) ≤ toFun s
  /-- Upper rounding bound `δ s ≤ s + 1`. -/
  le_nat_add_one' : ∀ s : ℕ, toFun s ≤ (s : ℝ) + 1

instance instCoeFunDivisorFunction : CoeFun DivisorFunction (fun _ ↦ ℕ → ℝ) :=
  ⟨DivisorFunction.toFun⟩

namespace DivisorFunction

lemma strictMono (δ : DivisorFunction) : StrictMono δ :=
  δ.strictMono'

lemma nat_le (δ : DivisorFunction) (s : ℕ) : (s : ℝ) ≤ δ s :=
  δ.nat_le' s

lemma le_nat_add_one (δ : DivisorFunction) (s : ℕ) : δ s ≤ (s : ℝ) + 1 :=
  δ.le_nat_add_one' s

lemma nonneg (δ : DivisorFunction) (s : ℕ) : 0 ≤ δ s :=
  le_trans (Nat.cast_nonneg s) (δ.nat_le s)

lemma pos_of_pos (δ : DivisorFunction) {s : ℕ} (hs : 0 < s) : 0 < δ s :=
  lt_of_le_of_lt (δ.nonneg 0) (δ.strictMono hs)

lemma pos_of_ne_zero (δ : DivisorFunction) (h0 : δ 0 ≠ 0) (s : ℕ) : 0 < δ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact lt_of_le_of_ne (δ.nonneg 0) (Ne.symm h0)
  · exact δ.pos_of_pos hs

/-- A divisor function guarantees nonzero allocations (`a i ≥ 1` whenever `M ≥ |ι|`) iff
`δ 0 = 0`. -/
def GuaranteesNonzero (δ : DivisorFunction) : Prop :=
  δ 0 = 0

lemma guaranteesNonzero_def (δ : DivisorFunction) :
    δ.GuaranteesNonzero = (δ 0 = 0) := by rfl

lemma guaranteesNonzero_iff {δ : DivisorFunction} :
    δ.GuaranteesNonzero ↔ δ 0 = 0 := by rfl

/-- Initial seat count assigned to each state before priority allocation: `1` if `δ 0 = 0` and
`0` otherwise. -/
noncomputable def initSeats (δ : DivisorFunction) : ℕ :=
  if δ 0 = 0 then 1 else 0

lemma initSeats_def (δ : DivisorFunction) :
    δ.initSeats = if δ 0 = 0 then 1 else 0 := by rfl

@[simp]
lemma initSeats_eq_one (δ : DivisorFunction) (h : δ.GuaranteesNonzero) :
    δ.initSeats = 1 := by
  rw [guaranteesNonzero_iff] at h
  simp [initSeats, h]

@[simp]
lemma initSeats_eq_zero (δ : DivisorFunction) (h : ¬ δ.GuaranteesNonzero) :
    δ.initSeats = 0 := by
  rw [guaranteesNonzero_iff] at h
  simp [initSeats, h]

lemma initSeats_le_one (δ : DivisorFunction) : δ.initSeats ≤ 1 := by
  dsimp [initSeats]
  split_ifs <;> omega

lemma pos_of_initSeats_le (δ : DivisorFunction) {s : ℕ} (hs : δ.initSeats ≤ s) :
    0 < δ s := by
  dsimp [initSeats] at hs
  split_ifs at hs with h0
  · exact δ.pos_of_pos (lt_of_lt_of_le Nat.zero_lt_one hs)
  · exact δ.pos_of_ne_zero h0 s

lemma pos_pred_of_initSeats_lt (δ : DivisorFunction) {s : ℕ} (hs : δ.initSeats < s) :
    0 < δ (s - 1) :=
  δ.pos_of_initSeats_le (Nat.le_sub_one_of_lt hs)

end DivisorFunction

/-! ### Standard quotas and quota violations -/

section Quotas

variable {ι : Type*} [Fintype ι]

/-- Standard divisor `P / M` for population profile `p : ι → ℝ` and seat count `M : ℕ`. -/
noncomputable def standardDivisor (p : ι → ℝ) (M : ℕ) : ℝ :=
  (∑ i, p i) / (M : ℝ)

lemma standardDivisor_def (p : ι → ℝ) (M : ℕ) :
    standardDivisor p M = (∑ i, p i) / (M : ℝ) := by rfl

lemma standardDivisor_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) [Nonempty ι]
    {M : ℕ} (hM : 0 < M) : 0 < standardDivisor p M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum : 0 < ∑ i, p i := Finset.sum_pos (fun i _ ↦ hp i) ⟨i₀, Finset.mem_univ i₀⟩
  exact div_pos hsum (Nat.cast_pos.mpr hM)

/-- Standard quota `M * p i / ∑ j, p j` for state `i`. -/
noncomputable def standardQuota (p : ι → ℝ) (M : ℕ) (i : ι) : ℝ :=
  (M : ℝ) * p i / ∑ j, p j

lemma standardQuota_def (p : ι → ℝ) (M : ℕ) (i : ι) :
    standardQuota p M i = (M : ℝ) * p i / ∑ j, p j := by rfl

/-- Relation between standard quota and standard divisor. The hypothesis `_hM : M ≠ 0` is retained
so that `standardDivisor p M = (∑ i, p i) / M` avoids division by zero. -/
lemma standardQuota_eq_div_standardDivisor {p : ι → ℝ} {M : ℕ} (_hM : M ≠ 0) (i : ι) :
    standardQuota p M i = p i / standardDivisor p M := by
  simp only [standardQuota, standardDivisor]
  rw [div_div_eq_mul_div, mul_comm (p i) (M : ℝ)]

lemma standardQuota_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (M : ℕ) (i : ι) :
    0 ≤ standardQuota p M i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg M) (hp i)) (Finset.sum_nonneg fun j _ ↦ hp j)

lemma standardQuota_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) {M : ℕ} (hM : 0 < M) (i : ι) :
    0 < standardQuota p M i := by
  have hsum : 0 < ∑ j, p j := Finset.sum_pos (fun j _ ↦ hp j) ⟨i, Finset.mem_univ i⟩
  exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (hp i)) hsum

@[simp]
lemma sum_standardQuota {p : ι → ℝ} (hsum : ∑ j, p j ≠ 0) (M : ℕ) :
    ∑ i, standardQuota p M i = (M : ℝ) := by
  simp only [standardQuota, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
  exact mul_div_cancel_right₀ (M : ℝ) hsum

@[simp]
lemma standardQuota_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (i : ι) :
    standardQuota (fun j ↦ c * p j) M i = standardQuota p M i := by
  simp only [standardQuota, ← Finset.mul_sum]
  rw [mul_left_comm (M : ℝ) c (p i), mul_div_mul_left _ _ hc]

@[simp]
lemma standardQuota_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (p : ι → ℝ) (M : ℕ) (k : κ) :
    standardQuota (p ∘ e) M k = standardQuota p M (e k) := by
  simp only [standardQuota, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Lower quota `⌊q_i⌋` (in `ℕ`) for state `i`. -/
noncomputable def lowerQuota (p : ι → ℝ) (M : ℕ) (i : ι) : ℕ :=
  Nat.floor (standardQuota p M i)

/-- Upper quota `⌈q_i⌉` (in `ℕ`) for state `i`. -/
noncomputable def upperQuota (p : ι → ℝ) (M : ℕ) (i : ι) : ℕ :=
  Nat.ceil (standardQuota p M i)

lemma lowerQuota_def (p : ι → ℝ) (M : ℕ) (i : ι) :
    lowerQuota p M i = Nat.floor (standardQuota p M i) := by rfl

lemma upperQuota_def (p : ι → ℝ) (M : ℕ) (i : ι) :
    upperQuota p M i = Nat.ceil (standardQuota p M i) := by rfl

lemma lowerQuota_le_standardQuota {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (M : ℕ) (i : ι) :
    (lowerQuota p M i : ℝ) ≤ standardQuota p M i :=
  Nat.floor_le (standardQuota_nonneg hp M i)

lemma standardQuota_le_upperQuota (p : ι → ℝ) (M : ℕ) (i : ι) :
    standardQuota p M i ≤ (upperQuota p M i : ℝ) :=
  Nat.le_ceil (standardQuota p M i)

lemma lowerQuota_le_upperQuota (p : ι → ℝ) (M : ℕ) (i : ι) :
    lowerQuota p M i ≤ upperQuota p M i :=
  Nat.floor_le_ceil _

@[simp]
lemma lowerQuota_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (i : ι) :
    lowerQuota (fun j ↦ c * p j) M i = lowerQuota p M i := by
  simp only [lowerQuota, standardQuota_smul hc]

@[simp]
lemma upperQuota_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (i : ι) :
    upperQuota (fun j ↦ c * p j) M i = upperQuota p M i := by
  simp only [upperQuota, standardQuota_smul hc]

@[simp]
lemma lowerQuota_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (p : ι → ℝ) (M : ℕ) (k : κ) :
    lowerQuota (p ∘ e) M k = lowerQuota p M (e k) := by
  simp only [lowerQuota, standardQuota_comp_equiv]

@[simp]
lemma upperQuota_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (p : ι → ℝ) (M : ℕ) (k : κ) :
    upperQuota (p ∘ e) M k = upperQuota p M (e k) := by
  simp only [upperQuota, standardQuota_comp_equiv]

/-- State `i` suffers a lower quota violation if `a i < ⌊q_i⌋`. -/
def ViolatesLowerQuota (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) : Prop :=
  a i < lowerQuota p M i

/-- State `i` suffers an upper quota violation if `a i > ⌈q_i⌉`. -/
def ViolatesUpperQuota (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) : Prop :=
  upperQuota p M i < a i

/-- Apportionment `a` has a lower quota violation on some state. -/
def HasLowerQuotaViolation (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) : Prop :=
  ∃ i, ViolatesLowerQuota p M a i

/-- Apportionment `a` has an upper quota violation on some state. -/
def HasUpperQuotaViolation (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) : Prop :=
  ∃ i, ViolatesUpperQuota p M a i

/-- Apportionment `a` violates quota if some state violates either lower or upper quota. -/
def HasQuotaViolation (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) : Prop :=
  ∃ i, ViolatesLowerQuota p M a i ∨ ViolatesUpperQuota p M a i

lemma violatesLowerQuota_def (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) :
    ViolatesLowerQuota p M a i = (a i < lowerQuota p M i) := by rfl

lemma violatesLowerQuota_iff (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) :
    ViolatesLowerQuota p M a i ↔ a i < lowerQuota p M i := by rfl

lemma violatesUpperQuota_def (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) :
    ViolatesUpperQuota p M a i = (upperQuota p M i < a i) := by rfl

lemma violatesUpperQuota_iff (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) (i : ι) :
    ViolatesUpperQuota p M a i ↔ upperQuota p M i < a i := by rfl

lemma hasLowerQuotaViolation_def (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasLowerQuotaViolation p M a = (∃ i, ViolatesLowerQuota p M a i) := by rfl

lemma hasLowerQuotaViolation_iff (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasLowerQuotaViolation p M a ↔ ∃ i, ViolatesLowerQuota p M a i := by rfl

lemma hasUpperQuotaViolation_def (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasUpperQuotaViolation p M a = (∃ i, ViolatesUpperQuota p M a i) := by rfl

lemma hasUpperQuotaViolation_iff (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasUpperQuotaViolation p M a ↔ ∃ i, ViolatesUpperQuota p M a i := by rfl

lemma hasQuotaViolation_def (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasQuotaViolation p M a =
      (∃ i, ViolatesLowerQuota p M a i ∨ ViolatesUpperQuota p M a i) := by rfl

@[simp]
lemma hasQuotaViolation_iff (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    HasQuotaViolation p M a ↔
      HasLowerQuotaViolation p M a ∨ HasUpperQuotaViolation p M a := by
  simp only [HasQuotaViolation, HasLowerQuotaViolation, HasUpperQuotaViolation, exists_or]

@[simp]
lemma hasLowerQuotaViolation_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (a : ι → ℕ) :
    HasLowerQuotaViolation (fun j ↦ c * p j) M a ↔ HasLowerQuotaViolation p M a := by
  simp only [HasLowerQuotaViolation, ViolatesLowerQuota, lowerQuota_smul hc]

@[simp]
lemma hasUpperQuotaViolation_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (a : ι → ℕ) :
    HasUpperQuotaViolation (fun j ↦ c * p j) M a ↔ HasUpperQuotaViolation p M a := by
  simp only [HasUpperQuotaViolation, ViolatesUpperQuota, upperQuota_smul hc]

lemma hasQuotaViolation_smul {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (M : ℕ) (a : ι → ℕ) :
    HasQuotaViolation (fun j ↦ c * p j) M a ↔ HasQuotaViolation p M a := by
  simp only [hasQuotaViolation_iff, hasLowerQuotaViolation_smul hc,
    hasUpperQuotaViolation_smul hc]

end Quotas

/-! ### Divisor apportionment characterization, existence, and uniqueness -/

section Apportionment

variable {ι : Type*} [Fintype ι]

/-- An allocation `a : ι → ℕ` is a valid `δ`-divisor apportionment of `M` seats for populations
`p` iff `∑ i, a i = M`, every state receives at least `δ.initSeats` seats, and every unchosen seat
has priority at most every chosen optional seat (`p i / δ (a i) ≤ p j / δ (a j - 1)`). -/
def IsDivisorApportionment (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) : Prop :=
  (∑ i, a i = M) ∧
  (∀ i, δ.initSeats ≤ a i) ∧
  (∀ i j, δ.initSeats < a j → p i / δ (a i) ≤ p j / δ (a j - 1))

lemma isDivisorApportionment_def (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    IsDivisorApportionment δ p M a =
      ((∑ i, a i = M) ∧ (∀ i, δ.initSeats ≤ a i) ∧
        (∀ i j, δ.initSeats < a j → p i / δ (a i) ≤ p j / δ (a j - 1))) := by
  rfl

/-- Absence of priority ties up to `M` seats: for distinct states `i ≠ j` and seat counts
`δ.initSeats ≤ s, t ≤ M`, the priorities `p i / δ s` and `p j / δ t` are distinct. -/
def NoPriorityTies (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ s t, δ.initSeats ≤ s → s ≤ M → δ.initSeats ≤ t → t ≤ M →
    p i / δ s ≠ p j / δ t

omit [Fintype ι] in
lemma noPriorityTies_def (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) :
    NoPriorityTies δ p M =
      (∀ i j, i ≠ j → ∀ s t, δ.initSeats ≤ s → s ≤ M → δ.initSeats ≤ t → t ≤ M →
        p i / δ s ≠ p j / δ t) := by
  rfl

private lemma exists_apportion_add_steps [Nonempty ι] (δ : DivisorFunction) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) :
    ∀ k : ℕ, ∃ a : ι → ℕ,
      (∑ i, a i = Fintype.card ι * δ.initSeats + k) ∧
      (∀ i, δ.initSeats ≤ a i) ∧
      (∀ i j, δ.initSeats < a j → p i / δ (a i) ≤ p j / δ (a j - 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ δ.initSeats, ?_, fun _ ↦ le_rfl, fun _ _ h ↦ (lt_irrefl _ h).elim⟩
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  | succ k ih =>
    rcases ih with ⟨a, hsum, hinit, hprio⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.univ.exists_max_image (fun i ↦ p i / δ (a i)) Finset.univ_nonempty
    refine ⟨Function.update a i₀ (a i₀ + 1), ?_, ?_, ?_⟩
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      have ha : ∑ i ∈ Finset.univ.erase i₀, a i + a i₀ = ∑ i, a i :=
        Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
      omega
    · intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        exact le_trans (hinit i) (Nat.le_succ _)
      · rw [Function.update_of_ne hi]
        exact hinit i
    · intro i j hj
      have hdiv_le : p i / δ (Function.update a i₀ (a i₀ + 1) i) ≤ p i / δ (a i) := by
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          exact div_le_div_of_nonneg_left (hp i).le (δ.pos_of_initSeats_le (hinit i))
            (δ.strictMono (Nat.lt_succ_self _)).le
        · rw [Function.update_of_ne hi]
      by_cases hj0 : j = i₀
      · subst hj0
        simp only [Function.update_self, Nat.add_sub_cancel]
        exact le_trans hdiv_le (hi₀ i (Finset.mem_univ i))
      · rw [Function.update_of_ne hj0] at hj ⊢
        exact le_trans hdiv_le (hprio i j hj)

/-- Existence of a `δ`-divisor apportionment whenever `M ≥ |ι| * δ.initSeats` (for `[Nonempty ι]`
or `M = 0`). -/
theorem exists_isDivisorApportionment (δ : DivisorFunction) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) {M : ℕ} (hM : Fintype.card ι * δ.initSeats ≤ M)
    (hne : Nonempty ι ∨ M = 0) :
    ∃ a : ι → ℕ, IsDivisorApportionment δ p M a := by
  rcases hne with hne | rfl
  · obtain ⟨a, hsum, hinit, hprio⟩ :=
      exists_apportion_add_steps δ p hp (M - Fintype.card ι * δ.initSeats)
    refine ⟨a, ?_, hinit, hprio⟩
    omega
  · have hzero : Fintype.card ι * δ.initSeats = 0 := Nat.eq_zero_of_le_zero hM
    rcases Nat.mul_eq_zero.mp hzero with hcard | hinit0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨0, by simp, fun i ↦ (IsEmpty.false i).elim, fun i _ ↦ (IsEmpty.false i).elim⟩
    · refine ⟨0, by simp, fun _ ↦ by simp [hinit0], fun _ _ h ↦ ?_⟩
      simp at h

/-- Uniqueness of divisor apportionment for positive populations under `NoPriorityTies`. -/
theorem isDivisorApportionment_unique_of_noTies {δ : DivisorFunction} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) {M : ℕ} (htie : NoPriorityTies δ p M) {a b : ι → ℕ}
    (ha : IsDivisorApportionment δ p M a) (hb : IsDivisorApportionment δ p M b) :
    a = b := by
  by_contra hne
  have hsum : ∑ i, a i = ∑ i, b i := ha.1.trans hb.1.symm
  have hex1 : ∃ i, a i < b i := by
    by_contra! hle
    have heq : ∀ i ∈ Finset.univ, b i = a i :=
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ hle j)).mp hsum.symm
    exact hne (funext fun i ↦ (heq i (Finset.mem_univ i)).symm)
  have hex2 : ∃ j, b j < a j := by
    by_contra! hle
    have heq : ∀ i ∈ Finset.univ, a i = b i :=
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ hle j)).mp hsum
    exact hne (funext fun i ↦ heq i (Finset.mem_univ i))
  rcases hex1 with ⟨i, hi⟩
  rcases hex2 with ⟨j, hj⟩
  have hij : i ≠ j := by
    rintro rfl
    omega
  have hai_le : a i ≤ M :=
    ha.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hbj_le : b j ≤ M :=
    hb.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have haj_gt : δ.initSeats < a j := lt_of_le_of_lt (hb.2.1 j) hj
  have hbi_gt : δ.initSeats < b i := lt_of_le_of_lt (ha.2.1 i) hi
  have h1 : p i / δ (a i) ≤ p j / δ (a j - 1) := ha.2.2 i j haj_gt
  have h2 : p j / δ (a j - 1) ≤ p j / δ (b j) := by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
    · exact div_le_div_of_nonneg_left (hp j).le (δ.pos_of_initSeats_le (hb.2.1 j))
        (δ.strictMono hlt).le
    · rw [heq]
  have h3 : p j / δ (b j) ≤ p i / δ (b i - 1) := hb.2.2 j i hbi_gt
  have h4 : p i / δ (b i - 1) ≤ p i / δ (a i) := by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
    · exact div_le_div_of_nonneg_left (hp i).le (δ.pos_of_initSeats_le (ha.2.1 i))
        (δ.strictMono hlt).le
    · rw [heq]
  have heq_prio : p i / δ (a i) = p j / δ (b j) :=
    le_antisymm (le_trans h1 h2) (le_trans h3 h4)
  exact htie i j hij (a i) (b j) (ha.2.1 i) hai_le (hb.2.1 j) hbj_le heq_prio

/-- Canonical `δ`-divisor apportionment of `M` seats for populations `p : ι → ℝ`, returning a
valid apportionment whenever `∃ a, IsDivisorApportionment δ p M a`. -/
noncomputable def divisorApportion (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) : ι → ℕ := by
  classical
  exact if h : ∃ a : ι → ℕ, IsDivisorApportionment δ p M a then Classical.choose h else 0

lemma divisorApportion_spec {δ : DivisorFunction} {p : ι → ℝ} {M : ℕ}
    (h : ∃ a : ι → ℕ, IsDivisorApportionment δ p M a) :
    IsDivisorApportionment δ p M (divisorApportion δ p M) := by
  classical
  dsimp [divisorApportion]
  split_ifs
  exact Classical.choose_spec h

lemma divisorApportion_isDivisorApportionment [Nonempty ι] (δ : DivisorFunction) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) {M : ℕ} (hM : Fintype.card ι * δ.initSeats ≤ M) :
    IsDivisorApportionment δ p M (divisorApportion δ p M) :=
  divisorApportion_spec (exists_isDivisorApportionment δ p hp hM (Or.inl inferInstance))

lemma divisorApportion_eq_of_isDivisorApportionment {δ : DivisorFunction} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) {M : ℕ} (htie : NoPriorityTies δ p M) {a : ι → ℕ}
    (ha : IsDivisorApportionment δ p M a) :
    divisorApportion δ p M = a :=
  isDivisorApportionment_unique_of_noTies hp htie (divisorApportion_spec ⟨a, ha⟩) ha

end Apportionment

/-! ### Classical and modified divisor methods -/

section ClassicalMethods

/-- Adams's divisor function `δ(s) = s`. Guarantees nonzero allocations (`δ(0) = 0`). -/
noncomputable def adamsDivisor : DivisorFunction where
  toFun s := (s : ℝ)
  strictMono' _ _ h := Nat.cast_lt.mpr h
  nat_le' _ := le_rfl
  le_nat_add_one' s := by linarith

@[simp]
lemma adamsDivisor_apply (s : ℕ) : adamsDivisor s = (s : ℝ) := by rfl

@[simp]
lemma adamsDivisor_guaranteesNonzero : adamsDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff, adamsDivisor_apply]

/-- Jefferson's divisor function `δ(s) = s + 1`. -/
noncomputable def jeffersonDivisor : DivisorFunction where
  toFun s := (s : ℝ) + 1
  strictMono' a b h := by
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr h
    linarith
  nat_le' s := by linarith
  le_nat_add_one' _ := le_rfl

@[simp]
lemma jeffersonDivisor_apply (s : ℕ) : jeffersonDivisor s = (s : ℝ) + 1 := by rfl

lemma jeffersonDivisor_not_guaranteesNonzero : ¬ jeffersonDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff]

/-- Modified Jefferson divisor function: `δ(0) = 0` and `δ(s) = s + 1` for `s ≥ 1`. -/
noncomputable def modifiedJeffersonDivisor : DivisorFunction where
  toFun s := if s = 0 then 0 else (s : ℝ) + 1
  strictMono' a b hab := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : b ≠ 0 := hab.ne'
      simp only [↓reduceIte, hb]
      positivity
    · have hb : b ≠ 0 := (lt_trans ha hab).ne'
      have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      simp only [ha.ne', hb, ↓reduceIte]
      linarith
  nat_le' s := by
    split_ifs with hs
    · simp [hs]
    · linarith
  le_nat_add_one' s := by
    split_ifs with hs
    · simp [hs]
    · exact le_rfl

@[simp]
lemma modifiedJeffersonDivisor_zero : modifiedJeffersonDivisor 0 = 0 := by rfl

@[simp]
lemma modifiedJeffersonDivisor_succ (s : ℕ) :
    modifiedJeffersonDivisor (s + 1) = (s : ℝ) + 2 := by
  change (if s + 1 = 0 then (0 : ℝ) else ((s + 1 : ℕ) : ℝ) + 1) = (s : ℝ) + 2
  simp [Nat.cast_add]; ring

lemma modifiedJeffersonDivisor_apply {s : ℕ} (hs : 1 ≤ s) :
    modifiedJeffersonDivisor s = (s : ℝ) + 1 := by
  change (if s = 0 then (0 : ℝ) else (s : ℝ) + 1) = (s : ℝ) + 1
  simp [Nat.pos_iff_ne_zero.mp hs]

@[simp]
lemma modifiedJeffersonDivisor_guaranteesNonzero :
    modifiedJeffersonDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff]

/-- Webster's divisor function `δ(s) = s + 1 / 2`. -/
noncomputable def websterDivisor : DivisorFunction where
  toFun s := (s : ℝ) + 1 / 2
  strictMono' a b h := by
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr h
    linarith
  nat_le' s := by linarith
  le_nat_add_one' s := by linarith

@[simp]
lemma websterDivisor_apply (s : ℕ) : websterDivisor s = (s : ℝ) + 1 / 2 := by rfl

lemma websterDivisor_not_guaranteesNonzero : ¬ websterDivisor.GuaranteesNonzero := by
  rw [DivisorFunction.guaranteesNonzero_iff, websterDivisor_apply]
  norm_num

/-- Modified Webster divisor function: `δ(0) = 0` and `δ(s) = s + 1 / 2` for `s ≥ 1`. -/
noncomputable def modifiedWebsterDivisor : DivisorFunction where
  toFun s := if s = 0 then 0 else (s : ℝ) + 1 / 2
  strictMono' a b hab := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : b ≠ 0 := hab.ne'
      simp only [↓reduceIte, hb]
      positivity
    · have hb : b ≠ 0 := (lt_trans ha hab).ne'
      have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      simp only [ha.ne', hb, ↓reduceIte]
      linarith
  nat_le' s := by
    split_ifs with hs
    · simp [hs]
    · linarith
  le_nat_add_one' s := by
    split_ifs with hs
    · simp [hs]
    · linarith

@[simp]
lemma modifiedWebsterDivisor_zero : modifiedWebsterDivisor 0 = 0 := by rfl

@[simp]
lemma modifiedWebsterDivisor_succ (s : ℕ) :
    modifiedWebsterDivisor (s + 1) = (s : ℝ) + 3 / 2 := by
  change (if s + 1 = 0 then (0 : ℝ) else ((s + 1 : ℕ) : ℝ) + 1 / 2) = (s : ℝ) + 3 / 2
  simp [Nat.cast_add]; ring

lemma modifiedWebsterDivisor_apply {s : ℕ} (hs : 1 ≤ s) :
    modifiedWebsterDivisor s = (s : ℝ) + 1 / 2 := by
  change (if s = 0 then (0 : ℝ) else (s : ℝ) + 1 / 2) = (s : ℝ) + 1 / 2
  simp [Nat.pos_iff_ne_zero.mp hs]

@[simp]
lemma modifiedWebsterDivisor_guaranteesNonzero :
    modifiedWebsterDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff]

/-- Huntington–Hill divisor function `δ(s) = √(s * (s + 1))`. Guarantees nonzero allocations. -/
noncomputable def huntingtonHillDivisor : DivisorFunction where
  toFun s := Real.sqrt ((s : ℝ) * ((s : ℝ) + 1))
  strictMono' a b hab := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  nat_le' s := by
    calc
      (s : ℝ) = Real.sqrt ((s : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg s)).symm
      _ ≤ Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
  le_nat_add_one' s := by
    calc
      Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) ≤ Real.sqrt (((s : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
      _ = (s : ℝ) + 1 := Real.sqrt_sq (by positivity)

@[simp]
lemma huntingtonHillDivisor_apply (s : ℕ) :
    huntingtonHillDivisor s = Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) := by rfl

@[simp]
lemma huntingtonHillDivisor_guaranteesNonzero :
    huntingtonHillDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff]

/-- Dean's divisor function `δ(s) = 2 * s * (s + 1) / (2 * s + 1)`. Guarantees nonzero
allocations. -/
noncomputable def deanDivisor : DivisorFunction where
  toFun s := 2 * (s : ℝ) * ((s : ℝ) + 1) / (2 * (s : ℝ) + 1)
  strictMono' a b hab := by
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    have hda : 0 < 2 * (a : ℝ) + 1 := by positivity
    have hdb : 0 < 2 * (b : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hda hdb, ← sub_pos]
    have hfac :
        2 * (b : ℝ) * ((b : ℝ) + 1) * (2 * (a : ℝ) + 1) -
          2 * (a : ℝ) * ((a : ℝ) + 1) * (2 * (b : ℝ) + 1) =
        2 * ((b : ℝ) - (a : ℝ)) * (2 * (a : ℝ) * (b : ℝ) + (a : ℝ) + (b : ℝ) + 1) := by
      ring
    rw [hfac]
    have : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
    positivity
  nat_le' s := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  le_nat_add_one' s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith

@[simp]
lemma deanDivisor_apply (s : ℕ) :
    deanDivisor s = 2 * (s : ℝ) * ((s : ℝ) + 1) / (2 * (s : ℝ) + 1) := by rfl

@[simp]
lemma deanDivisor_guaranteesNonzero : deanDivisor.GuaranteesNonzero := by
  simp [DivisorFunction.guaranteesNonzero_iff]

end ClassicalMethods

/-! ### Balinski–Young structural theorems -/

section StructuralTheorems

variable {ι : Type*} [Fintype ι]

/-- Neutrality (permutation equivariance) for `IsDivisorApportionment`. -/
theorem isDivisorApportionment_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) (a : ι → ℕ) :
    IsDivisorApportionment δ (p ∘ e) M (a ∘ e) ↔ IsDivisorApportionment δ p M a := by
  simp only [IsDivisorApportionment, Function.comp_apply]
  constructor
  · rintro ⟨hsum, hinit, hprio⟩
    refine ⟨(Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm.trans hsum, ?_, ?_⟩
    · intro i
      simpa using hinit (e.symm i)
    · intro i j hj
      have hj' : δ.initSeats < a (e (e.symm j)) := by simpa using hj
      simpa using hprio (e.symm i) (e.symm j) hj'
  · rintro ⟨hsum, hinit, hprio⟩
    refine ⟨(Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans hsum,
      fun k ↦ hinit (e k), fun k l hl ↦ hprio (e k) (e l) hl⟩

omit [Fintype ι] in
lemma noPriorityTies_comp_equiv {κ : Type*} (e : κ ≃ ι)
    (δ : DivisorFunction) (p : ι → ℝ) (M : ℕ) :
    NoPriorityTies δ (p ∘ e) M ↔ NoPriorityTies δ p M := by
  simp only [NoPriorityTies, Function.comp_apply]
  constructor
  · intro h i j hij s t hs hsM ht htM
    have hne : e.symm i ≠ e.symm j := fun heq ↦ hij (e.symm.injective heq)
    simpa using h (e.symm i) (e.symm j) hne s t hs hsM ht htM
  · intro h k l hkl s t hs hsM ht htM
    exact h (e k) (e l) (fun heq ↦ hkl (e.injective heq)) s t hs hsM ht htM

/-- Neutrality of `divisorApportion`: permuting states permutes their seat allocations. -/
theorem divisorApportion_comp_equiv {κ : Type*} [Fintype κ] [Nonempty ι] (e : κ ≃ ι)
    (δ : DivisorFunction) (p : ι → ℝ) (hp : ∀ i, 0 < p i) {M : ℕ}
    (hM : Fintype.card ι * δ.initSeats ≤ M) (htie : NoPriorityTies δ p M) :
    divisorApportion δ (p ∘ e) M = divisorApportion δ p M ∘ e := by
  have ha := divisorApportion_isDivisorApportionment δ p hp hM
  have hae : IsDivisorApportionment δ (p ∘ e) M (divisorApportion δ p M ∘ e) :=
    (isDivisorApportionment_comp_equiv e δ p M _).mpr ha
  have htie' : NoPriorityTies δ (p ∘ e) M := (noPriorityTies_comp_equiv e δ p M).mpr htie
  exact divisorApportion_eq_of_isDivisorApportionment (fun k ↦ hp (e k)) htie' hae

/-- Proportionality (positive scaling invariance) for `IsDivisorApportionment`. -/
theorem isDivisorApportionment_smul (δ : DivisorFunction) (p : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (M : ℕ) (a : ι → ℕ) :
    IsDivisorApportionment δ (fun i ↦ c * p i) M a ↔ IsDivisorApportionment δ p M a := by
  simp only [IsDivisorApportionment]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hj
    have h' := h i j hj
    rw [mul_div_assoc, mul_div_assoc] at h'
    exact (mul_le_mul_iff_right₀ hc).mp h'
  · intro h i j hj
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i j hj) hc.le

omit [Fintype ι] in
lemma noPriorityTies_smul (δ : DivisorFunction) (p : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (M : ℕ) :
    NoPriorityTies δ (fun i ↦ c * p i) M ↔ NoPriorityTies δ p M := by
  simp only [NoPriorityTies, mul_div_assoc]
  constructor
  · intro h i j hij s t hs hsM ht htM heq
    exact h i j hij s t hs hsM ht htM (by rw [heq])
  · intro h i j hij s t hs hsM ht htM heq
    exact h i j hij s t hs hsM ht htM (mul_left_cancel₀ hc heq)

/-- Proportionality of `divisorApportion`: scaling all populations by `c > 0` leaves
allocations unchanged. -/
theorem divisorApportion_smul [Nonempty ι] (δ : DivisorFunction) (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : Fintype.card ι * δ.initSeats ≤ M)
    (htie : NoPriorityTies δ p M) :
    divisorApportion δ (fun i ↦ c * p i) M = divisorApportion δ p M := by
  have ha := divisorApportion_isDivisorApportionment δ p hp hM
  have has : IsDivisorApportionment δ (fun i ↦ c * p i) M (divisorApportion δ p M) :=
    (isDivisorApportionment_smul δ p hc M _).mpr ha
  have hties : NoPriorityTies δ (fun i ↦ c * p i) M :=
    (noPriorityTies_smul δ p hc.ne' M).mpr htie
  exact divisorApportion_eq_of_isDivisorApportionment (fun i ↦ mul_pos hc (hp i)) hties has

/-- House monotonicity step: from a `δ`-divisor apportionment `a` of `M` seats, incrementing a
maximizer `i₀` of `p i / δ (a i)` yields a `δ`-divisor apportionment of `M + 1` seats. -/
theorem isDivisorApportionment_houseMonotone [Nonempty ι] (δ : DivisorFunction) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) {M : ℕ} {a : ι → ℕ} (ha : IsDivisorApportionment δ p M a) :
    ∃ (i₀ : ι) (a' : ι → ℕ), (∀ i, p i / δ (a i) ≤ p i₀ / δ (a i₀)) ∧
      (a' i₀ = a i₀ + 1 ∧ ∀ i ≠ i₀, a' i = a i) ∧
      IsDivisorApportionment δ p (M + 1) a' := by
  classical
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.univ.exists_max_image (fun i ↦ p i / δ (a i)) Finset.univ_nonempty
  refine ⟨i₀, Function.update a i₀ (a i₀ + 1), fun i ↦ hi₀ i (Finset.mem_univ i),
    ⟨Function.update_self _ _ _, fun i hi ↦ Function.update_of_ne hi _ _⟩, ?_, ?_, ?_⟩
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    have hsum : ∑ i ∈ Finset.univ.erase i₀, a i + a i₀ = M :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i₀)).trans ha.1
    omega
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      exact le_trans (ha.2.1 i) (Nat.le_succ _)
    · rw [Function.update_of_ne hi]
      exact ha.2.1 i
  · intro i j hj
    have hdiv_le : p i / δ (Function.update a i₀ (a i₀ + 1) i) ≤ p i / δ (a i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        exact div_le_div_of_nonneg_left (hp i).le (δ.pos_of_initSeats_le (ha.2.1 i))
          (δ.strictMono (Nat.lt_succ_self _)).le
      · rw [Function.update_of_ne hi]
    by_cases hj0 : j = i₀
    · subst hj0
      simp only [Function.update_self, Nat.add_sub_cancel]
      exact le_trans hdiv_le (hi₀ i (Finset.mem_univ i))
    · rw [Function.update_of_ne hj0] at hj ⊢
      exact le_trans hdiv_le (ha.2.2 i j hj)

/-- House monotonicity of `divisorApportion`: under `NoPriorityTies` up to `M + 1`, increasing
`M` to `M + 1` adds exactly one seat to the unique state maximizing `p i / δ (a i)`. -/
theorem divisorApportion_houseMonotone [Nonempty ι] (δ : DivisorFunction) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) {M : ℕ} (hM : Fintype.card ι * δ.initSeats ≤ M)
    (htie : NoPriorityTies δ p (M + 1)) :
    ∃ i₀ : ι,
      (∀ i, p i / δ (divisorApportion δ p M i) ≤ p i₀ / δ (divisorApportion δ p M i₀)) ∧
      divisorApportion δ p (M + 1) i₀ = divisorApportion δ p M i₀ + 1 ∧
      ∀ i ≠ i₀, divisorApportion δ p (M + 1) i = divisorApportion δ p M i := by
  have ha := divisorApportion_isDivisorApportionment δ p hp hM
  obtain ⟨i₀, a', hmax, hupd, ha'⟩ := isDivisorApportionment_houseMonotone δ p hp ha
  have heq : divisorApportion δ p (M + 1) = a' :=
    divisorApportion_eq_of_isDivisorApportionment hp htie ha'
  refine ⟨i₀, hmax, ?_, ?_⟩
  · simpa [heq] using hupd.1
  · intro i hi
    simpa [heq] using hupd.2 i hi

/-- Balinski–Young Opposition Quota Theorem: under `NoPriorityTies`, no divisor-method
apportionment can simultaneously contain both a lower quota violation and an upper quota
violation. -/
theorem no_upper_and_lower_quota_violation {δ : DivisorFunction} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) {M : ℕ} (htie : NoPriorityTies δ p M) {a : ι → ℕ}
    (ha : IsDivisorApportionment δ p M a) :
    ¬ (HasLowerQuotaViolation p M a ∧ HasUpperQuotaViolation p M a) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [violatesLowerQuota_def] at hi
  rw [violatesUpperQuota_def] at hj
  have hM : 0 < M := by
    by_contra! hM0
    have hM_eq : M = 0 := Nat.eq_zero_of_le_zero hM0
    simp only [lowerQuota, standardQuota, hM_eq, Nat.cast_zero, zero_mul,
      zero_div, Nat.floor_zero] at hi
    omega
  have hij : i ≠ j := by
    rintro rfl
    have hle := lowerQuota_le_upperQuota p M i
    omega
  have hSD : 0 < standardDivisor p M :=
    @standardDivisor_pos ι _ p hp ⟨i⟩ M hM
  have hai_le : a i ≤ M :=
    ha.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have haj_le : a j ≤ M :=
    ha.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  -- `j` has `upperQuota p M j < a j`, and `1 ≤ upperQuota` since `0 < standardQuota`.
  have hqj_pos : 0 < standardQuota p M j := standardQuota_pos hp hM j
  have hceil_pos : 1 ≤ upperQuota p M j := by
    rw [upperQuota_def]
    exact Nat.ceil_pos.mpr hqj_pos
  have haj_gt : δ.initSeats < a j :=
    lt_of_le_of_lt (le_trans δ.initSeats_le_one hceil_pos) hj
  have hprio_le : p i / δ (a i) ≤ p j / δ (a j - 1) := ha.2.2 i j haj_gt
  have hprio_ne : p i / δ (a i) ≠ p j / δ (a j - 1) := by
    apply htie i j hij (a i) (a j - 1) (ha.2.1 i) hai_le
    · exact Nat.le_sub_one_of_lt haj_gt
    · exact le_trans (Nat.sub_le _ _) haj_le
  have hprio_lt : p i / δ (a i) < p j / δ (a j - 1) := lt_of_le_of_ne hprio_le hprio_ne
  -- Divide by `standardDivisor p M > 0` to compare quotas `q_i / δ(a_i) < q_j / δ(a_j - 1)`.
  have hq_lt : standardQuota p M i / δ (a i) < standardQuota p M j / δ (a j - 1) := by
    rw [standardQuota_eq_div_standardDivisor hM.ne' i,
      standardQuota_eq_div_standardDivisor hM.ne' j, div_div, div_div,
      div_lt_div_iff₀ (mul_pos hSD (δ.pos_of_initSeats_le (ha.2.1 i)))
        (mul_pos hSD (δ.pos_pred_of_initSeats_lt haj_gt))]
    rw [div_lt_div_iff₀ (δ.pos_of_initSeats_le (ha.2.1 i))
      (δ.pos_pred_of_initSeats_lt haj_gt)] at hprio_lt
    nlinarith
  -- Yet `δ(a i) ≤ a i + 1 ≤ q_i` gives `1 ≤ q_i / δ(a i)`, while `q_j ≤ a j - 1 ≤ δ(a j - 1)`
  -- gives `q_j / δ(a j - 1) ≤ 1`.
  have hqi_ge : 1 ≤ standardQuota p M i / δ (a i) := by
    rw [one_le_div (δ.pos_of_initSeats_le (ha.2.1 i))]
    have h1 : (a i : ℝ) + 1 ≤ (lowerQuota p M i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hi
    have h2 : (lowerQuota p M i : ℝ) ≤ standardQuota p M i :=
      lowerQuota_le_standardQuota (fun k ↦ (hp k).le) M i
    exact le_trans (δ.le_nat_add_one (a i)) (le_trans h1 h2)
  have hqj_le : standardQuota p M j / δ (a j - 1) ≤ 1 := by
    rw [div_le_one (δ.pos_pred_of_initSeats_lt haj_gt)]
    have h1 : standardQuota p M j ≤ (upperQuota p M j : ℝ) := standardQuota_le_upperQuota p M j
    have h2 : (upperQuota p M j : ℝ) ≤ ((a j - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hj
    exact le_trans h1 (le_trans h2 (δ.nat_le (a j - 1)))
  linarith

/-- Balinski–Young Two-State Theorem: when there are `n = 2` states and no priority ties,
no quota violations occur in any divisor method. -/
theorem no_quota_violation_two_states {δ : DivisorFunction} {p : ι → ℝ}
    (hcard : Fintype.card ι = 2) (hp : ∀ i, 0 < p i) {M : ℕ}
    (htie : NoPriorityTies δ p M) {a : ι → ℕ} (ha : IsDivisorApportionment δ p M a) :
    ¬ HasQuotaViolation p M a := by
  classical
  rintro ⟨i, hi⟩
  have hother : ∃ j : ι, j ≠ i ∧ Finset.univ = {i, j} := by
    have hcard_erase : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_erase
    have hji : j ≠ i := by
      have hj_mem : j ∈ Finset.univ.erase i := by rw [hj]; exact Finset.mem_singleton_self j
      exact (Finset.mem_erase.mp hj_mem).1
    refine ⟨j, hji, ?_⟩
    have hsub := Finset.insert_erase (Finset.mem_univ i)
    rw [hj] at hsub
    exact hsub.symm
  rcases hother with ⟨j, hji, huniv⟩
  have hsum_a : (a i : ℝ) + (a j : ℝ) = (M : ℝ) := by
    have h1 : ∑ k, a k = a i + a j := by
      rw [← Finset.sum_pair hji.symm, ← huniv]
    exact_mod_cast h1.symm.trans ha.1
  have hsum_pos : ∑ k, p k ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ hp k) ⟨i, Finset.mem_univ i⟩).ne'
  have hsum_q : standardQuota p M i + standardQuota p M j = (M : ℝ) := by
    have h1 : ∑ k, standardQuota p M k = standardQuota p M i + standardQuota p M j := by
      rw [← Finset.sum_pair hji.symm, ← huniv]
    exact h1.symm.trans (sum_standardQuota hsum_pos M)
  rcases hi with hlow | hupp
  · -- Lower violation on `i` forces upper violation on `j`.
    have hlow' : a i < lowerQuota p M i := (violatesLowerQuota_def p M a i) ▸ hlow
    have hai1 : (a i : ℝ) + 1 ≤ standardQuota p M i := by
      have h1 : (a i : ℝ) + 1 ≤ (lowerQuota p M i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlow'
      exact le_trans h1 (lowerQuota_le_standardQuota (fun k ↦ (hp k).le) M i)
    have : standardQuota p M j + 1 ≤ (a j : ℝ) := by linarith
    have hupp_j : ViolatesUpperQuota p M a j := by
      rw [violatesUpperQuota_def, upperQuota_def]
      by_contra! hle
      have hceil_lt : (Nat.ceil (standardQuota p M j) : ℝ) < standardQuota p M j + 1 :=
        Nat.ceil_lt_add_one (standardQuota_nonneg (fun k ↦ (hp k).le) M j)
      have hle' : (a j : ℝ) ≤ (Nat.ceil (standardQuota p M j) : ℝ) := by exact_mod_cast hle
      linarith
    exact no_upper_and_lower_quota_violation hp htie ha ⟨⟨i, hlow⟩, ⟨j, hupp_j⟩⟩
  · -- Upper violation on `i` forces lower violation on `j`.
    have hupp' : upperQuota p M i < a i := (violatesUpperQuota_def p M a i) ▸ hupp
    have hqi1 : standardQuota p M i + 1 ≤ (a i : ℝ) := by
      have h1 : (upperQuota p M i : ℝ) + 1 ≤ (a i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hupp'
      linarith [standardQuota_le_upperQuota p M i]
    have : (a j : ℝ) + 1 ≤ standardQuota p M j := by linarith
    have hlow_j : ViolatesLowerQuota p M a j := by
      rw [violatesLowerQuota_def, lowerQuota_def]
      by_contra! hle
      have hlt : standardQuota p M j < (Nat.floor (standardQuota p M j) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle' : (Nat.floor (standardQuota p M j) : ℝ) ≤ (a j : ℝ) := by exact_mod_cast hle
      linarith
    exact no_upper_and_lower_quota_violation hp htie ha ⟨⟨j, hlow_j⟩, ⟨i, hupp⟩⟩

end StructuralTheorems

end PaperLib.SocialChoice
