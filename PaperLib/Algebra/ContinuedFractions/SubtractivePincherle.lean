/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Field

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Pincherle's Continued-Fraction Theorem for Second-Order Linear Recurrences

Develops subtractive generalized continued fractions, proper convergent limits, second-order
subtractive linear recurrences and minimal solutions, and Pincherle's theorem over normed fields,
proved under standard Lean axioms:

1. **Subtractive continued fractions**: `PaperLib.GenContFract.subContFract`,
   `PaperLib.GenContFract.headSubContFract`, recurrences, head/tail identities, and
   `PaperLib.GenContFract.HasProperLimit` (guarding totalized `/ 0 = 0`).
2. **Second-order recurrences**: `PaperLib.LinearRecurrence.IsSubThreeTermSol`,
   `PaperLib.LinearRecurrence.subThreeTermSol`, continuant decomposition
   $u_{n+1} = u_1 B_n - u_0 A_n$, backward extension ($\gamma_k \ne 0$), and
   `PaperLib.LinearRecurrence.IsMinimalThreeTermSol`.
3. **Pincherle's theorem**: proper convergence iff a normalized minimal solution exists, plus
   shifted tail ratio convergence away from $u^*_n = 0$.
4. **Sanity and sharpness examples**: constant-coefficient real example and $u^*_n \ne 0$
   sharpness example.

## Main definitions

* `PaperLib.GenContFract.subContFract`, `PaperLib.GenContFract.headSubContFract`:
  subtractive and head-shifted subtractive generalized continued fractions.
* `PaperLib.GenContFract.HasProperLimit`: convergent limit with eventually nonvanishing
  denominator continuants.
* `PaperLib.LinearRecurrence.IsSubThreeTermSol`, `PaperLib.LinearRecurrence.subThreeTermSol`:
  predicate and canonical initial-value solution for second-order subtractive linear recurrences.
* `PaperLib.LinearRecurrence.IsMinimalThreeTermSol`: minimal (subdominant) recurrence solutions.

## Main results

* `PaperLib.GenContFract.headSubContFract_dens_eq`,
  `PaperLib.GenContFract.headSubContFract_nums_eq`,
  `PaperLib.GenContFract.headSubContFract_convs_eq`,
  `PaperLib.GenContFract.subContFract_convs_succ_eq_div`,
  `PaperLib.GenContFract.hasProperLimit_headSubContFract_iff`,
  `PaperLib.GenContFract.hasProperLimit_subContFract_of_headSubContFract`:
  continuant identities, head/tail correspondences, and proper-limit equivalences.
* `PaperLib.LinearRecurrence.IsSubThreeTermSol.eq_mul_dens_sub_mul_nums`,
  `PaperLib.LinearRecurrence.exists_isSubThreeTermSol_eq_at`,
  `PaperLib.LinearRecurrence.IsMinimalThreeTermSol.exists_smul_eq`,
  `PaperLib.LinearRecurrence.IsMinimalThreeTermSol.shift`:
  continuant decomposition, backward extension, scalar uniqueness, and shift invariance.
* `PaperLib.LinearRecurrence.isMinimalThreeTermSol_of_hasProperLimit`,
  `PaperLib.LinearRecurrence.hasProperLimit_of_isMinimalThreeTermSol`,
  `PaperLib.LinearRecurrence.exists_hasProperLimit_subContFract_iff`,
  `PaperLib.LinearRecurrence.hasProperLimit_subContFract_shift_of_isMinimal`:
  Pincherle's theorem and shifted tail ratio convergence.

## References

* Walter Gautschi, *Computational Aspects of Three-Term Recurrence Relations*, SIAM Review **9**
  (1967), 24–82, `doi:10.1137/1009002`.
* H. S. Wall, *Analytic Theory of Continued Fractions*, Chelsea Publishing Company (1967).
* William B. Jones, Wolfgang J. Thron, and Haakon Waadeland, *Analytic Theory of Continued
  Fractions*, Springer-Verlag, Berlin (1982), `doi:10.1007/bfb0093301`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib

private lemma eventually_of_eventually_succ {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P (n + 1)) : ∀ᶠ n in atTop, P n := by
  rw [eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N + 1, fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact hN k (by omega)⟩

namespace GenContFract

/-! ### Subtractive generalized continued fractions -/

section SubContFractDefs

variable {α : Type*}

/-- Subtractive generalized continued fraction `0 + γ₁ / (β₁ - γ₂ / (β₂ - …))`. -/
@[expose]
def subContFract [Zero α] [Neg α] (β γ : ℕ → α) : _root_.GenContFract α :=
  ⟨0, Stream'.Seq.ofStream fun k ↦ if k = 0 then ⟨γ 1, β 1⟩ else ⟨-γ (k + 1), β (k + 1)⟩⟩

/-- Definitional unfolding of `PaperLib.GenContFract.subContFract`. -/
theorem subContFract_def [Zero α] [Neg α] (β γ : ℕ → α) : subContFract β γ =
    ⟨0, Stream'.Seq.ofStream fun k ↦ if k = 0 then ⟨γ 1, β 1⟩ else ⟨-γ (k + 1), β (k + 1)⟩⟩ :=
  rfl

/-- The head term of `subContFract β γ` is `0`. -/
@[simp, grind =]
theorem subContFract_h [Zero α] [Neg α] (β γ : ℕ → α) :
    (subContFract β γ).h = 0 := rfl

/-- The `k`-th partial pair of `subContFract β γ`. -/
@[simp, grind =]
theorem subContFract_s_get? [Zero α] [Neg α] (β γ : ℕ → α) (k : ℕ) :
    (subContFract β γ).s.get? k =
      some (if k = 0 then ⟨γ 1, β 1⟩ else ⟨-γ (k + 1), β (k + 1)⟩) := rfl

/-- The `0`-th partial pair of `subContFract β γ` is `⟨γ 1, β 1⟩`. -/
theorem subContFract_s_get?_zero [Zero α] [Neg α] (β γ : ℕ → α) :
    (subContFract β γ).s.get? 0 = some ⟨γ 1, β 1⟩ := rfl

/-- The `(k + 1)`-st partial pair of `subContFract β γ` is `⟨-γ (k + 2), β (k + 2)⟩`. -/
theorem subContFract_s_get?_succ [Zero α] [Neg α] (β γ : ℕ → α) (k : ℕ) :
    (subContFract β γ).s.get? (k + 1) = some ⟨-γ (k + 2), β (k + 2)⟩ := rfl

/-- `subContFract β γ` never terminates. -/
@[simp]
theorem not_terminatedAt_subContFract [Zero α] [Neg α] (β γ : ℕ → α) (n : ℕ) :
    ¬(subContFract β γ).TerminatedAt n := by
  simp [_root_.GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Head-shifted subtractive generalized continued fraction `β₀ - γ₁ / (β₁ - γ₂ / (β₂ - …))`. -/
@[expose]
def headSubContFract [Neg α] (β γ : ℕ → α) : _root_.GenContFract α :=
  ⟨β 0, Stream'.Seq.ofStream fun k ↦ ⟨-γ (k + 1), β (k + 1)⟩⟩

/-- Definitional unfolding of `PaperLib.GenContFract.headSubContFract`. -/
theorem headSubContFract_def [Neg α] (β γ : ℕ → α) :
    headSubContFract β γ = ⟨β 0, Stream'.Seq.ofStream fun k ↦ ⟨-γ (k + 1), β (k + 1)⟩⟩ := rfl

/-- The head term of `headSubContFract β γ` is `β 0`. -/
@[simp, grind =]
theorem headSubContFract_h [Neg α] (β γ : ℕ → α) :
    (headSubContFract β γ).h = β 0 := rfl

/-- The `k`-th partial pair of `headSubContFract β γ` is `⟨-γ (k + 1), β (k + 1)⟩`. -/
@[simp, grind =]
theorem headSubContFract_s_get? [Neg α] (β γ : ℕ → α) (k : ℕ) :
    (headSubContFract β γ).s.get? k = some ⟨-γ (k + 1), β (k + 1)⟩ := rfl

/-- `headSubContFract β γ` never terminates. -/
@[simp]
theorem not_terminatedAt_headSubContFract [Neg α] (β γ : ℕ → α) (n : ℕ) :
    ¬(headSubContFract β γ).TerminatedAt n := by
  simp [_root_.GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

end SubContFractDefs

/-! ### Continuant recurrences and algebraic head/tail correspondences -/

section DivisionRing

variable {K : Type*} [DivisionRing K] (β γ : ℕ → K)

/-- The `0`-th continuant pair of `subContFract β γ` is `⟨0, 1⟩`. -/
@[simp, grind =]
theorem subContFract_conts_zero :
    (subContFract β γ).conts 0 = ⟨0, 1⟩ := by
  rw [_root_.GenContFract.zeroth_cont_eq_h_one, subContFract_h]

/-- The `0`-th numerator continuant of `subContFract β γ` is `0`. -/
@[simp, grind =]
theorem subContFract_nums_zero :
    (subContFract β γ).nums 0 = 0 := by
  rw [_root_.GenContFract.zeroth_num_eq_h, subContFract_h]

/-- The `0`-th denominator continuant of `subContFract β γ` is `1`. -/
@[simp, grind =]
theorem subContFract_dens_zero :
    (subContFract β γ).dens 0 = 1 := _root_.GenContFract.zeroth_den_eq_one

/-- The `0`-th convergent of `subContFract β γ` is `0`. -/
@[grind =]
theorem subContFract_convs_zero :
    (subContFract β γ).convs 0 = 0 := by
  rw [_root_.GenContFract.zeroth_conv_eq_h, subContFract_h]

/-- The `1`-st continuant pair of `subContFract β γ` is `⟨γ 1, β 1⟩`. -/
@[simp, grind =]
theorem subContFract_conts_one : (subContFract β γ).conts 1 = ⟨γ 1, β 1⟩ := by
  rw [_root_.GenContFract.first_cont_eq (subContFract_s_get?_zero β γ), subContFract_h,
    mul_zero, zero_add]

/-- The `1`-st numerator continuant of `subContFract β γ` is `γ 1`. -/
@[simp, grind =]
theorem subContFract_nums_one :
    (subContFract β γ).nums 1 = γ 1 := by
  rw [_root_.GenContFract.num_eq_conts_a, subContFract_conts_one]

/-- The `1`-st denominator continuant of `subContFract β γ` is `β 1`. -/
@[simp, grind =]
theorem subContFract_dens_one :
    (subContFract β γ).dens 1 = β 1 := by
  rw [_root_.GenContFract.den_eq_conts_b, subContFract_conts_one]

/-- Three-term recurrence for the continuant pairs of `subContFract β γ` at `n + 2`. -/
theorem subContFract_conts_succ_succ (n : ℕ) : (subContFract β γ).conts (n + 2) =
    ⟨β (n + 2) * (subContFract β γ).nums (n + 1) - γ (n + 2) * (subContFract β γ).nums n,
     β (n + 2) * (subContFract β γ).dens (n + 1) - γ (n + 2) * (subContFract β γ).dens n⟩ := by
  rw [_root_.GenContFract.conts_recurrence (subContFract_s_get?_succ β γ n) rfl rfl]
  simp only [neg_mul, ← sub_eq_add_neg, _root_.GenContFract.num_eq_conts_a,
    _root_.GenContFract.den_eq_conts_b]

/-- Three-term recurrence for the continuant pairs of `subContFract β γ` at `n ≥ 1`. -/
theorem subContFract_conts_recurrence {n : ℕ} (hn : 1 ≤ n) : (subContFract β γ).conts (n + 1) =
    ⟨β (n + 1) * (subContFract β γ).nums n - γ (n + 1) * (subContFract β γ).nums (n - 1),
     β (n + 1) * (subContFract β γ).dens n - γ (n + 1) * (subContFract β γ).dens (n - 1)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [show m + 1 + 1 = m + 2 from rfl, Nat.add_sub_cancel]
  exact subContFract_conts_succ_succ β γ m

/-- Three-term recurrence for the numerator continuants of `subContFract β γ` at `n ≥ 1`. -/
theorem subContFract_nums_recurrence {n : ℕ} (hn : 1 ≤ n) : (subContFract β γ).nums (n + 1) =
    β (n + 1) * (subContFract β γ).nums n - γ (n + 1) * (subContFract β γ).nums (n - 1) := by
  rw [_root_.GenContFract.num_eq_conts_a, subContFract_conts_recurrence β γ hn]

/-- Three-term recurrence for the denominator continuants of `subContFract β γ` at `n ≥ 1`. -/
theorem subContFract_dens_recurrence {n : ℕ} (hn : 1 ≤ n) : (subContFract β γ).dens (n + 1) =
    β (n + 1) * (subContFract β γ).dens n - γ (n + 1) * (subContFract β γ).dens (n - 1) := by
  rw [_root_.GenContFract.den_eq_conts_b, subContFract_conts_recurrence β γ hn]

private lemma subContFract_nums_succ_succ (n : ℕ) : (subContFract β γ).nums (n + 2) =
    β (n + 2) * (subContFract β γ).nums (n + 1) - γ (n + 2) * (subContFract β γ).nums n := by
  rw [_root_.GenContFract.num_eq_conts_a, subContFract_conts_succ_succ]

private lemma subContFract_dens_succ_succ (n : ℕ) : (subContFract β γ).dens (n + 2) =
    β (n + 2) * (subContFract β γ).dens (n + 1) - γ (n + 2) * (subContFract β γ).dens n := by
  rw [_root_.GenContFract.den_eq_conts_b, subContFract_conts_succ_succ]

/-- The `0`-th continuant pair of `headSubContFract β γ` is `⟨β 0, 1⟩`. -/
@[simp, grind =]
theorem headSubContFract_conts_zero :
    (headSubContFract β γ).conts 0 = ⟨β 0, 1⟩ := by
  rw [_root_.GenContFract.zeroth_cont_eq_h_one, headSubContFract_h]

/-- The `0`-th numerator continuant of `headSubContFract β γ` is `β 0`. -/
@[simp, grind =]
theorem headSubContFract_nums_zero :
    (headSubContFract β γ).nums 0 = β 0 := by
  rw [_root_.GenContFract.zeroth_num_eq_h, headSubContFract_h]

/-- The `0`-th denominator continuant of `headSubContFract β γ` is `1`. -/
@[simp, grind =]
theorem headSubContFract_dens_zero :
    (headSubContFract β γ).dens 0 = 1 := _root_.GenContFract.zeroth_den_eq_one

/-- The `0`-th convergent of `headSubContFract β γ` is `β 0`. -/
@[grind =]
theorem headSubContFract_convs_zero :
    (headSubContFract β γ).convs 0 = β 0 := by
  rw [_root_.GenContFract.zeroth_conv_eq_h, headSubContFract_h]

/-- The `1`-st continuant pair of `headSubContFract β γ` is `⟨β 1 * β 0 - γ 1, β 1⟩`. -/
@[simp, grind =]
theorem headSubContFract_conts_one :
    (headSubContFract β γ).conts 1 = ⟨β 1 * β 0 - γ 1, β 1⟩ := by
  rw [_root_.GenContFract.first_cont_eq (headSubContFract_s_get? β γ 0), headSubContFract_h,
    zero_add, ← sub_eq_add_neg]

/-- The `1`-st numerator continuant of `headSubContFract β γ` is `β 1 * β 0 - γ 1`. -/
@[simp, grind =]
theorem headSubContFract_nums_one :
    (headSubContFract β γ).nums 1 = β 1 * β 0 - γ 1 := by
  rw [_root_.GenContFract.num_eq_conts_a, headSubContFract_conts_one]

/-- The `1`-st denominator continuant of `headSubContFract β γ` is `β 1`. -/
@[simp, grind =]
theorem headSubContFract_dens_one :
    (headSubContFract β γ).dens 1 = β 1 := by
  rw [_root_.GenContFract.den_eq_conts_b, headSubContFract_conts_one]

/-- Three-term recurrence for the continuant pairs of `headSubContFract β γ` at `n + 2`. -/
theorem headSubContFract_conts_succ_succ (n : ℕ) : (headSubContFract β γ).conts (n + 2) =
    ⟨β (n + 2) * (headSubContFract β γ).nums (n + 1) -
      γ (n + 2) * (headSubContFract β γ).nums n,
     β (n + 2) * (headSubContFract β γ).dens (n + 1) -
      γ (n + 2) * (headSubContFract β γ).dens n⟩ := by
  rw [_root_.GenContFract.conts_recurrence (headSubContFract_s_get? β γ (n + 1)) rfl rfl]
  simp only [neg_mul, ← sub_eq_add_neg, _root_.GenContFract.num_eq_conts_a,
    _root_.GenContFract.den_eq_conts_b]

/-- Three-term recurrence for the continuant pairs of `headSubContFract β γ` at `n ≥ 1`. -/
theorem headSubContFract_conts_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (headSubContFract β γ).conts (n + 1) =
      ⟨β (n + 1) * (headSubContFract β γ).nums n - γ (n + 1) * (headSubContFract β γ).nums (n - 1),
       β (n + 1) * (headSubContFract β γ).dens n -
        γ (n + 1) * (headSubContFract β γ).dens (n - 1)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [show m + 1 + 1 = m + 2 from rfl, Nat.add_sub_cancel]
  exact headSubContFract_conts_succ_succ β γ m

/-- Three-term recurrence for the numerator continuants of `headSubContFract β γ` at `n ≥ 1`. -/
theorem headSubContFract_nums_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (headSubContFract β γ).nums (n + 1) =
      β (n + 1) * (headSubContFract β γ).nums n -
        γ (n + 1) * (headSubContFract β γ).nums (n - 1) := by
  rw [_root_.GenContFract.num_eq_conts_a, headSubContFract_conts_recurrence β γ hn]

/-- Three-term recurrence for the denominator continuants of `headSubContFract β γ` at `n ≥ 1`. -/
theorem headSubContFract_dens_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (headSubContFract β γ).dens (n + 1) =
      β (n + 1) * (headSubContFract β γ).dens n -
        γ (n + 1) * (headSubContFract β γ).dens (n - 1) := by
  rw [_root_.GenContFract.den_eq_conts_b, headSubContFract_conts_recurrence β γ hn]

private lemma headSubContFract_nums_succ_succ (n : ℕ) : (headSubContFract β γ).nums (n + 2) =
    β (n + 2) * (headSubContFract β γ).nums (n + 1) -
      γ (n + 2) * (headSubContFract β γ).nums n := by
  rw [_root_.GenContFract.num_eq_conts_a, headSubContFract_conts_succ_succ]

private lemma headSubContFract_dens_succ_succ (n : ℕ) : (headSubContFract β γ).dens (n + 2) =
    β (n + 2) * (headSubContFract β γ).dens (n + 1) -
      γ (n + 2) * (headSubContFract β γ).dens n := by
  rw [_root_.GenContFract.den_eq_conts_b, headSubContFract_conts_succ_succ]

/-- Over any division ring, `headSubContFract β γ` and `subContFract β γ` share identical
denominator continuants. -/
theorem headSubContFract_dens_eq (n : ℕ) :
    (headSubContFract β γ).dens n = (subContFract β γ).dens n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => rw [headSubContFract_dens_succ_succ, subContFract_dens_succ_succ, ih0, ih1]

/-- Shifted tail correspondence over any division ring: `(subContFract β γ).dens (n + 1)` equals
`(headSubContFract (β ∘ (+1)) (γ ∘ (+1))).nums n`. -/
theorem subContFract_dens_succ_eq_headSubContFract_nums (n : ℕ) :
    (subContFract β γ).dens (n + 1) =
      (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))).nums n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, subContFract_dens_succ_succ]; simp
  | more k ih0 ih1 =>
    rw [show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, subContFract_dens_succ_succ,
      headSubContFract_nums_succ_succ, ih0, ih1]

/-- Shifted tail correspondence over any division ring: `(subContFract β γ).nums (n + 1)` equals
`(headSubContFract (β ∘ (+1)) (γ ∘ (+1))).dens n * γ 1`. -/
theorem subContFract_nums_succ_eq_headSubContFract_dens_mul (n : ℕ) :
    (subContFract β γ).nums (n + 1) =
      (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))).dens n * γ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, subContFract_nums_succ_succ]; simp
  | more k ih0 ih1 =>
    rw [show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, subContFract_nums_succ_succ,
      headSubContFract_dens_succ_succ, ih0, ih1, sub_mul, mul_assoc, mul_assoc]

end DivisionRing

section Field

variable {K : Type*} [Field K] (β γ : ℕ → K)

/-- Over a field, `(headSubContFract β γ).nums n` equals
`β 0 * (subContFract β γ).dens n - (subContFract β γ).nums n`. -/
theorem headSubContFract_nums_eq (n : ℕ) : (headSubContFract β γ).nums n =
    β 0 * (subContFract β γ).dens n - (subContFract β γ).nums n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [mul_comm]
  | more k ih0 ih1 =>
    rw [headSubContFract_nums_succ_succ, subContFract_dens_succ_succ,
      subContFract_nums_succ_succ, ih0, ih1]; ring

/-- Over a field, whenever `(subContFract β γ).dens n ≠ 0`,
`(headSubContFract β γ).convs n = β 0 - (subContFract β γ).convs n`. -/
theorem headSubContFract_convs_eq {n : ℕ} (hn : (subContFract β γ).dens n ≠ 0) :
    (headSubContFract β γ).convs n = β 0 - (subContFract β γ).convs n := by
  rw [_root_.GenContFract.conv_eq_num_div_den, _root_.GenContFract.conv_eq_num_div_den,
    headSubContFract_nums_eq, headSubContFract_dens_eq, sub_div, mul_div_cancel_right₀ _ hn]

/-- Over a field, `(subContFract β γ).nums (n + 1)` equals
`γ 1 * (headSubContFract (β ∘ (+1)) (γ ∘ (+1))).dens n`. -/
theorem subContFract_nums_succ_eq_mul_headSubContFract_dens (n : ℕ) :
    (subContFract β γ).nums (n + 1) =
      γ 1 * (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))).dens n := by
  rw [subContFract_nums_succ_eq_headSubContFract_dens_mul, mul_comm]

/-- Over a field, unconditionally for all `n : ℕ`,
`(subContFract β γ).convs (n + 1) = γ 1 / (headSubContFract (β ∘ (+1)) (γ ∘ (+1))).convs n`. -/
theorem subContFract_convs_succ_eq_div (n : ℕ) :
    (subContFract β γ).convs (n + 1) =
      γ 1 / (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))).convs n := by
  rw [_root_.GenContFract.conv_eq_num_div_den, _root_.GenContFract.conv_eq_num_div_den,
    subContFract_nums_succ_eq_mul_headSubContFract_dens,
    subContFract_dens_succ_eq_headSubContFract_nums, div_div_eq_mul_div]

end Field

/-! ### Proper limits of generalized continued fractions -/

section HasProperLimit

/-- A generalized continued fraction `g` over a topological division ring `K` has *proper limit*
`L : K` if `g.dens n ≠ 0` eventually and `g.convs` converges to `L` along `Filter.atTop`. -/
@[expose]
def HasProperLimit {K : Type*} [TopologicalSpace K] [DivisionRing K]
    (g : _root_.GenContFract K) (L : K) : Prop :=
  (∀ᶠ n in atTop, g.dens n ≠ 0) ∧ Tendsto g.convs atTop (𝓝 L)

/-- Definitional expansion of `PaperLib.GenContFract.HasProperLimit`. -/
theorem hasProperLimit_def {K : Type*} [TopologicalSpace K] [DivisionRing K]
    (g : _root_.GenContFract K) (L : K) : HasProperLimit g L =
      ((∀ᶠ n in atTop, g.dens n ≠ 0) ∧ Tendsto g.convs atTop (𝓝 L)) := rfl

/-- Characterization of `PaperLib.GenContFract.HasProperLimit`. -/
@[grind =]
theorem hasProperLimit_iff {K : Type*} [TopologicalSpace K] [DivisionRing K]
    {g : _root_.GenContFract K} {L : K} : HasProperLimit g L ↔
      (∀ᶠ n in atTop, g.dens n ≠ 0) ∧ Tendsto g.convs atTop (𝓝 L) :=
  Iff.rfl

/-- Eventual denominator nonvanishing extracted from `HasProperLimit`. -/
theorem HasProperLimit.eventually_dens_ne_zero {K : Type*} [TopologicalSpace K] [DivisionRing K]
    {g : _root_.GenContFract K} {L : K} (h : HasProperLimit g L) :
    ∀ᶠ n in atTop, g.dens n ≠ 0 := h.1

/-- Convergent limit extracted from `HasProperLimit`. -/
theorem HasProperLimit.tendsto_convs {K : Type*} [TopologicalSpace K] [DivisionRing K]
    {g : _root_.GenContFract K} {L : K} (h : HasProperLimit g L) :
    Tendsto g.convs atTop (𝓝 L) := h.2

/-- Over a Hausdorff topological division ring, proper limits of continued fractions are unique. -/
theorem HasProperLimit.unique {K : Type*} [TopologicalSpace K] [T2Space K] [DivisionRing K]
    {g : _root_.GenContFract K} {L₁ L₂ : K} (h₁ : HasProperLimit g L₁)
    (h₂ : HasProperLimit g L₂) : L₁ = L₂ := tendsto_nhds_unique h₁.2 h₂.2

/-- Over a topological field with continuous subtraction, `headSubContFract β γ` has proper limit
`β 0 - L` if and only if `subContFract β γ` has proper limit `L`. -/
theorem hasProperLimit_headSubContFract_iff {K : Type*} [TopologicalSpace K] [Field K]
    [ContinuousSub K] {β γ : ℕ → K} {L : K} :
    HasProperLimit (headSubContFract β γ) (β 0 - L) ↔ HasProperLimit (subContFract β γ) L := by
  have hdens : (∀ᶠ n in atTop, (headSubContFract β γ).dens n ≠ 0) ↔
      ∀ᶠ n in atTop, (subContFract β γ).dens n ≠ 0 := by simp [headSubContFract_dens_eq]
  refine ⟨fun ⟨hden, hlim⟩ ↦ ?_, fun ⟨hden, hlim⟩ ↦ ⟨hdens.mpr hden, ?_⟩⟩
  · have hden' : ∀ᶠ n in atTop, (subContFract β γ).dens n ≠ 0 := hdens.mp hden
    have hsub : Tendsto (fun n ↦ β 0 - (headSubContFract β γ).convs n) atTop (𝓝 L) := by
      simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := β 0)).sub hlim
    exact ⟨hden', hsub.congr' (hden'.mono fun n hn ↦ by
      rw [headSubContFract_convs_eq β γ hn, sub_sub_cancel])⟩
  · exact ((tendsto_const_nhds (x := β 0)).sub hlim).congr'
      (hden.mono fun n hn ↦ (headSubContFract_convs_eq β γ hn).symm)

/-- Over a topological field with continuous subtraction, `headSubContFract β γ` has proper limit
`M` if and only if `subContFract β γ` has proper limit `β 0 - M`. -/
theorem hasProperLimit_headSubContFract_iff_subContFract {K : Type*} [TopologicalSpace K]
    [Field K] [ContinuousSub K] {β γ : ℕ → K} {M : K} :
    HasProperLimit (headSubContFract β γ) M ↔ HasProperLimit (subContFract β γ) (β 0 - M) := by
  simpa only [sub_sub_cancel] using
    (hasProperLimit_headSubContFract_iff (β := β) (γ := γ) (L := β 0 - M))

/-- Tail-to-head proper-limit identity: if `headSubContFract (β ∘ (+1)) (γ ∘ (+1))` has proper
limit `M ≠ 0`, then `subContFract β γ` has proper limit `γ 1 / M`. -/
theorem hasProperLimit_subContFract_of_headSubContFract {K : Type*} [TopologicalSpace K] [Field K]
    [T1Space K] [ContinuousMul K] [ContinuousInv₀ K] {β γ : ℕ → K} {M : K}
    (hM_lim : HasProperLimit (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) M)
    (hM : M ≠ 0) : HasProperLimit (subContFract β γ) (γ 1 / M) := by
  have hden_succ : ∀ᶠ n in atTop, (subContFract β γ).dens (n + 1) ≠ 0 :=
    (hM_lim.2.eventually_ne hM).mono fun n hn h0 ↦ hn
      (by
        rw [_root_.GenContFract.conv_eq_num_div_den,
          ← subContFract_dens_succ_eq_headSubContFract_nums, h0, zero_div])
  refine ⟨eventually_of_eventually_succ hden_succ, ?_⟩
  change Tendsto (fun n ↦ (subContFract β γ).convs n) atTop (𝓝 (γ 1 / M))
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (tendsto_const_nhds.div hM_lim.2 hM).congr fun n ↦
    (subContFract_convs_succ_eq_div β γ n).symm

/-- Head-to-tail proper-limit identity: if `subContFract β γ` has proper limit `L ≠ 0`, then
`headSubContFract (β ∘ (+1)) (γ ∘ (+1))` has proper limit `γ 1 / L`. -/
theorem hasProperLimit_headSubContFract_of_subContFract {K : Type*} [TopologicalSpace K] [Field K]
    [T1Space K] [ContinuousMul K] [ContinuousInv₀ K] {β γ : ℕ → K} {L : K}
    (hL_lim : HasProperLimit (subContFract β γ) L) (hL : L ≠ 0) :
    HasProperLimit (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) (γ 1 / L) := by
  have hconv_succ : Tendsto (fun n ↦ (subContFract β γ).convs (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL_lim.2
  have hev_ne := hconv_succ.eventually_ne hL
  have hden' : ∀ᶠ n in atTop,
      (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))).dens n ≠ 0 :=
    hev_ne.mono fun n hn h0 ↦ hn (by
      rw [_root_.GenContFract.conv_eq_num_div_den,
        subContFract_nums_succ_eq_mul_headSubContFract_dens, h0, mul_zero, zero_div])
  refine ⟨hden', (tendsto_const_nhds.div hconv_succ hL).congr' (hev_ne.mono fun n hn ↦ ?_)⟩
  rw [Pi.div_apply, subContFract_convs_succ_eq_div]
  exact div_div_cancel₀ fun h0 ↦ hn (by rw [subContFract_convs_succ_eq_div, h0, zero_div])

/-- Over a Hausdorff topological field with continuous multiplication and inversion, if
`subContFract β γ` has proper limit `L` and `headSubContFract (β ∘ (+1)) (γ ∘ (+1))` has proper
limit `M ≠ 0`, then `L = γ 1 / M`. -/
theorem eq_div_of_hasProperLimit_headSubContFract {K : Type*} [TopologicalSpace K] [Field K]
    [T2Space K] [ContinuousMul K] [ContinuousInv₀ K] {β γ : ℕ → K} {L M : K}
    (hL : HasProperLimit (subContFract β γ) L)
    (hM_lim : HasProperLimit (headSubContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) M)
    (hM : M ≠ 0) : L = γ 1 / M :=
  hL.unique (hasProperLimit_subContFract_of_headSubContFract hM_lim hM)

/-- If `subContFract β γ` has proper limit `L ≠ 0`, then `subContFract (β ∘ (+1)) (γ ∘ (+1))` has
proper limit `β 1 - γ 1 / L`. -/
theorem hasProperLimit_subContFract_shift_of_ne_zero {K : Type*} [TopologicalSpace K] [Field K]
    [T1Space K] [IsTopologicalDivisionRing K] {β γ : ℕ → K} {L : K}
    (hL_lim : HasProperLimit (subContFract β γ) L) (hL : L ≠ 0) :
    HasProperLimit (subContFract (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) (β 1 - γ 1 / L) :=
  hasProperLimit_headSubContFract_iff_subContFract.mp
    (hasProperLimit_headSubContFract_of_subContFract hL_lim hL)

end HasProperLimit

end GenContFract

namespace LinearRecurrence

/-! ### Second-order subtractive linear recurrences and minimal solutions -/

section SubThreeTerm

variable {R : Type*} [Ring R]

/-- A sequence `u : ℕ → R` solves the second-order subtractive linear recurrence with coefficients
`(β, γ)` if `u (n + 1) = β n * u n - γ n * u (n - 1)` for all `n ≥ 1`. -/
@[expose]
def IsSubThreeTermSol (β γ u : ℕ → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1)

/-- Definitional expansion of `PaperLib.LinearRecurrence.IsSubThreeTermSol`. -/
theorem isSubThreeTermSol_def (β γ u : ℕ → R) : IsSubThreeTermSol β γ u =
    (∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1)) := rfl

/-- Characterization of `PaperLib.LinearRecurrence.IsSubThreeTermSol`. -/
@[grind =]
theorem isSubThreeTermSol_iff {β γ u : ℕ → R} :
    IsSubThreeTermSol β γ u ↔ ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1) :=
  Iff.rfl

/-- Canonical solution of `IsSubThreeTermSol β γ` with prescribed initial values `(u₀, u₁)`. -/
@[expose]
def subThreeTermSol (β γ : ℕ → R) (u₀ u₁ : R) : ℕ → R
  | 0 => u₀ | 1 => u₁
  | n + 2 => β (n + 1) * subThreeTermSol β γ u₀ u₁ (n + 1) - γ (n + 1) * subThreeTermSol β γ u₀ u₁ n

/-- Definitional expansion of `PaperLib.LinearRecurrence.subThreeTermSol`. -/
theorem subThreeTermSol_def (β γ : ℕ → R) (u₀ u₁ : R) (n : ℕ) :
    subThreeTermSol β γ u₀ u₁ n = match n with
      | 0 => u₀ | 1 => u₁
      | k + 2 =>
        β (k + 1) * subThreeTermSol β γ u₀ u₁ (k + 1) -
          γ (k + 1) * subThreeTermSol β γ u₀ u₁ k := by
  rcases n with _ | _ | k <;> rfl

/-- Initial value of `subThreeTermSol β γ u₀ u₁` at index `0`. -/
@[simp, grind =]
theorem subThreeTermSol_zero (β γ : ℕ → R) (u₀ u₁ : R) :
    subThreeTermSol β γ u₀ u₁ 0 = u₀ := rfl

/-- Initial value of `subThreeTermSol β γ u₀ u₁` at index `1`. -/
@[simp, grind =]
theorem subThreeTermSol_one (β γ : ℕ → R) (u₀ u₁ : R) :
    subThreeTermSol β γ u₀ u₁ 1 = u₁ := rfl

/-- Recurrence step of `subThreeTermSol β γ u₀ u₁` at `n + 2`. -/
@[simp, grind =]
theorem subThreeTermSol_succ_succ (β γ : ℕ → R) (u₀ u₁ : R) (n : ℕ) :
    subThreeTermSol β γ u₀ u₁ (n + 2) =
      β (n + 1) * subThreeTermSol β γ u₀ u₁ (n + 1) - γ (n + 1) * subThreeTermSol β γ u₀ u₁ n := rfl

/-- `subThreeTermSol β γ u₀ u₁` satisfies `IsSubThreeTermSol β γ`. -/
theorem isSubThreeTermSol_subThreeTermSol (β γ : ℕ → R) (u₀ u₁ : R) :
    IsSubThreeTermSol β γ (subThreeTermSol β γ u₀ u₁) := fun n hn ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.add_sub_cancel]; exact subThreeTermSol_succ_succ β γ u₀ u₁ k

/-- The identically zero sequence solves `IsSubThreeTermSol β γ`. -/
theorem IsSubThreeTermSol.zero (β γ : ℕ → R) : IsSubThreeTermSol β γ 0 := fun _ _ ↦ by simp

/-- The pointwise sum of two solutions of `IsSubThreeTermSol β γ` is a solution. -/
theorem IsSubThreeTermSol.add {β γ u v : ℕ → R} (hu : IsSubThreeTermSol β γ u)
    (hv : IsSubThreeTermSol β γ v) : IsSubThreeTermSol β γ (u + v) := fun n hn ↦ by
  simp only [Pi.add_apply, hu n hn, hv n hn, mul_add]; abel

/-- The pointwise negation of a solution of `IsSubThreeTermSol β γ` is a solution. -/
theorem IsSubThreeTermSol.neg {β γ u : ℕ → R} (hu : IsSubThreeTermSol β γ u) :
    IsSubThreeTermSol β γ (-u) := fun n hn ↦ by simp only [Pi.neg_apply, hu n hn, mul_neg]; abel

/-- The pointwise difference of two solutions of `IsSubThreeTermSol β γ` is a solution. -/
theorem IsSubThreeTermSol.sub {β γ u v : ℕ → R} (hu : IsSubThreeTermSol β γ u)
    (hv : IsSubThreeTermSol β γ v) : IsSubThreeTermSol β γ (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Right scalar multiplication preserves solutions of `IsSubThreeTermSol β γ`. -/
theorem IsSubThreeTermSol.mul_const {β γ u : ℕ → R} (hu : IsSubThreeTermSol β γ u) (c : R) :
    IsSubThreeTermSol β γ (fun n ↦ u n * c) := fun n hn ↦ by
  dsimp only; rw [hu n hn, sub_mul, mul_assoc, mul_assoc]

/-- Left scalar multiplication preserves solutions of `IsSubThreeTermSol β γ` over a commutative
ring. -/
theorem IsSubThreeTermSol.const_mul {K : Type*} [CommRing K] {β γ u : ℕ → K}
    (hu : IsSubThreeTermSol β γ u) (c : K) : IsSubThreeTermSol β γ (fun n ↦ c * u n) := by
  simpa only [mul_comm _ c] using hu.mul_const c

/-- Forward shift invariance of `IsSubThreeTermSol`. -/
theorem IsSubThreeTermSol.shift {β γ u : ℕ → R} (hu : IsSubThreeTermSol β γ u) (n : ℕ) :
    IsSubThreeTermSol (fun k ↦ β (k + n)) (fun k ↦ γ (k + n)) (fun k ↦ u (k + n)) := by
  intro k hk; dsimp only
  rw [show k + 1 + n = k + n + 1 by omega, show k - 1 + n = k + n - 1 by omega]
  exact hu (k + n) (by omega)

/-- Uniqueness of three-term recurrence solutions from their initial values `(u 0, u 1)`. -/
theorem IsSubThreeTermSol.eq_of_eq_zero_one {β γ u v : ℕ → R}
    (hu : IsSubThreeTermSol β γ u) (hv : IsSubThreeTermSol β γ v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih0 ih1 =>
    rw [hu (k + 1) (by omega), hv (k + 1) (by omega), Nat.add_sub_cancel, ih0, ih1]

/-- Any solution of `IsSubThreeTermSol β γ` agrees pointwise with
`subThreeTermSol β γ (u 0) (u 1)`. -/
theorem IsSubThreeTermSol.eq_subThreeTermSol {β γ u : ℕ → R}
    (hu : IsSubThreeTermSol β γ u) (n : ℕ) :
    u n = subThreeTermSol β γ (u 0) (u 1) n :=
  hu.eq_of_eq_zero_one (isSubThreeTermSol_subThreeTermSol β γ (u 0) (u 1)) rfl rfl n

end SubThreeTerm

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Backward extension over a division ring: if `γ k ≠ 0` for `1 ≤ k ≤ n`, then any pair
`(a, b)` at indices `(n, n + 1)` extends to a solution of `IsSubThreeTermSol β γ`. -/
theorem exists_isSubThreeTermSol_eq_at {β γ : ℕ → K} {n : ℕ}
    (hγ : ∀ k, 1 ≤ k → k ≤ n → γ k ≠ 0) (a b : K) :
    ∃ u : ℕ → K, IsSubThreeTermSol β γ u ∧ u n = a ∧ u (n + 1) = b := by
  induction n generalizing a b with
  | zero => exact ⟨subThreeTermSol β γ a b, isSubThreeTermSol_subThreeTermSol β γ a b, rfl, rfl⟩
  | succ m ih =>
    have hγm : γ (m + 1) ≠ 0 := hγ (m + 1) (by omega) le_rfl
    obtain ⟨u, hu, hum, hum1⟩ :=
      ih (fun k hk hkm ↦ hγ k hk (by omega)) ((γ (m + 1))⁻¹ * (β (m + 1) * a - b)) a
    refine ⟨u, hu, hum1, ?_⟩
    rw [hu (m + 1) (by omega), Nat.add_sub_cancel, hum1, hum, mul_inv_cancel_left₀ hγm]; abel

/-- Backward uniqueness over a division ring: if `γ k ≠ 0` for `1 ≤ k ≤ n`, two solutions
agreeing at `n` and `n + 1` agree everywhere. -/
theorem IsSubThreeTermSol.eq_of_eq_at {β γ u v : ℕ → K} {n : ℕ}
    (hγ : ∀ k, 1 ≤ k → k ≤ n → γ k ≠ 0) (hu : IsSubThreeTermSol β γ u)
    (hv : IsSubThreeTermSol β γ v) (hn : u n = v n) (hn1 : u (n + 1) = v (n + 1))
    (m : ℕ) : u m = v m := by
  have hzero : ∀ k, k ≤ n → u k = v k ∧ u (k + 1) = v (k + 1) := fun k hk ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero => rw [show k = n by omega]; exact ⟨hn, hn1⟩
    | succ d ih =>
      have hk1 : k + 1 ≤ n := by omega
      obtain ⟨h_k1, h_k2⟩ := ih (k + 1) hk1 (by omega)
      refine ⟨?_, h_k1⟩
      have hu_rec := hu (k + 1) (by omega)
      have hv_rec := hv (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hu_rec hv_rec
      have hdiff : γ (k + 1) * (u k - v k) = 0 := by
        rw [mul_sub]
        have hsub : β (k + 1) * u (k + 1) - γ (k + 1) * u k =
            β (k + 1) * v (k + 1) - γ (k + 1) * v k := by rw [← hu_rec, ← hv_rec, h_k2]
        rw [h_k1] at hsub
        calc γ (k + 1) * u k - γ (k + 1) * v k
          _ = (β (k + 1) * v (k + 1) - γ (k + 1) * v k) -
              (β (k + 1) * v (k + 1) - γ (k + 1) * u k) := by abel
          _ = 0 := by rw [← hsub, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hγ (k + 1) (by omega) hk1))
  obtain ⟨h0, h1⟩ := hzero 0 (Nat.zero_le n)
  exact hu.eq_of_eq_zero_one hv h0 h1 m

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- **Continuant decomposition theorem**: over a field `K`, every solution `u` of
`IsSubThreeTermSol β γ u` satisfies
`u (n + 1) = u 1 * (subContFract β γ).dens n - u 0 * (subContFract β γ).nums n` for all `n`. -/
theorem IsSubThreeTermSol.eq_mul_dens_sub_mul_nums {β γ u : ℕ → K}
    (hu : IsSubThreeTermSol β γ u) (n : ℕ) :
    u (n + 1) = u 1 * (GenContFract.subContFract β γ).dens n -
      u 0 * (GenContFract.subContFract β γ).nums n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [hu 1 le_rfl, Nat.sub_self, GenContFract.subContFract_dens_one,
      GenContFract.subContFract_nums_one]; ring
  | more k ih0 ih1 =>
    rw [hu (k + 2) (by omega), show k + 2 - 1 = k + 1 from rfl,
      GenContFract.subContFract_dens_recurrence β γ (by omega),
      GenContFract.subContFract_nums_recurrence β γ (by omega), Nat.add_sub_cancel, ih0, ih1]; ring

/-- The `(n + 1)`-st value of `subThreeTermSol β γ 0 1` equals
`(PaperLib.GenContFract.subContFract β γ).dens n`. -/
theorem subThreeTermSol_zero_one_succ (β γ : ℕ → K) (n : ℕ) :
    subThreeTermSol β γ 0 1 (n + 1) = (GenContFract.subContFract β γ).dens n := by
  rw [(isSubThreeTermSol_subThreeTermSol β γ 0 1).eq_mul_dens_sub_mul_nums n,
    subThreeTermSol_zero, subThreeTermSol_one, one_mul, zero_mul, sub_zero]

/-- The `(n + 1)`-st value of `subThreeTermSol β γ 1 0` equals
`-(PaperLib.GenContFract.subContFract β γ).nums n`. -/
theorem subThreeTermSol_one_zero_succ (β γ : ℕ → K) (n : ℕ) :
    subThreeTermSol β γ 1 0 (n + 1) = -(GenContFract.subContFract β γ).nums n := by
  rw [(isSubThreeTermSol_subThreeTermSol β γ 1 0).eq_mul_dens_sub_mul_nums n,
    subThreeTermSol_zero, subThreeTermSol_one, zero_mul, one_mul, zero_sub]

end Field

/-! ### Minimal solutions of second-order linear recurrences -/

section Minimal

variable {K : Type*} [NormedField K]

/-- A sequence `u_star : ℕ → K` is a *minimal solution* of `IsSubThreeTermSol β γ` over `K` if
it solves the recurrence, is nonzero at some index, and for every linearly independent solution `u`,
`u n ≠ 0` eventually and `u_star n / u n → 0`. -/
@[expose]
def IsMinimalThreeTermSol (β γ u_star : ℕ → K) : Prop :=
  IsSubThreeTermSol β γ u_star ∧ (∃ n, u_star n ≠ 0) ∧
    ∀ u, IsSubThreeTermSol β γ u → (¬∃ c : K, ∀ n, u n = c * u_star n) →
      (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n ↦ u_star n / u n) atTop (𝓝 0)

/-- Definitional expansion of `PaperLib.LinearRecurrence.IsMinimalThreeTermSol`. -/
theorem isMinimalThreeTermSol_def (β γ u_star : ℕ → K) :
    IsMinimalThreeTermSol β γ u_star =
      (IsSubThreeTermSol β γ u_star ∧ (∃ n, u_star n ≠ 0) ∧
        ∀ u, IsSubThreeTermSol β γ u → (¬∃ c : K, ∀ n, u n = c * u_star n) →
          (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n ↦ u_star n / u n) atTop (𝓝 0)) := rfl

/-- Characterization of `PaperLib.LinearRecurrence.IsMinimalThreeTermSol`. -/
@[grind =]
theorem isMinimalThreeTermSol_iff {β γ u_star : ℕ → K} :
    IsMinimalThreeTermSol β γ u_star ↔
      IsSubThreeTermSol β γ u_star ∧ (∃ n, u_star n ≠ 0) ∧
        ∀ u, IsSubThreeTermSol β γ u → (¬∃ c : K, ∀ n, u n = c * u_star n) →
          (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n ↦ u_star n / u n) atTop (𝓝 0) :=
  Iff.rfl

/-- A minimal solution solves the underlying three-term recurrence. -/
theorem IsMinimalThreeTermSol.isSubThreeTermSol {β γ u_star : ℕ → K}
    (h : IsMinimalThreeTermSol β γ u_star) : IsSubThreeTermSol β γ u_star := h.1

/-- A minimal solution is nonzero at some index. -/
theorem IsMinimalThreeTermSol.exists_ne_zero {β γ u_star : ℕ → K}
    (h : IsMinimalThreeTermSol β γ u_star) : ∃ n, u_star n ≠ 0 := h.2.1

/-- Every linearly independent solution is eventually nonzero relative to a minimal solution. -/
theorem IsMinimalThreeTermSol.eventually_ne_zero {β γ u_star u : ℕ → K}
    (h : IsMinimalThreeTermSol β γ u_star) (hu : IsSubThreeTermSol β γ u)
    (hlin : ¬∃ c : K, ∀ n, u n = c * u_star n) : ∀ᶠ n in atTop, u n ≠ 0 :=
  (h.2.2 u hu hlin).1

/-- The ratio of a minimal solution to any linearly independent solution tends to `0`. -/
theorem IsMinimalThreeTermSol.tendsto_div_zero {β γ u_star u : ℕ → K}
    (h : IsMinimalThreeTermSol β γ u_star) (hu : IsSubThreeTermSol β γ u)
    (hlin : ¬∃ c : K, ∀ n, u n = c * u_star n) :
    Tendsto (fun n ↦ u_star n / u n) atTop (𝓝 0) := (h.2.2 u hu hlin).2

/-- Scaling a minimal solution by a nonzero scalar preserves minimality. -/
theorem IsMinimalThreeTermSol.const_mul {β γ u_star : ℕ → K}
    (h : IsMinimalThreeTermSol β γ u_star) {a : K} (ha : a ≠ 0) :
    IsMinimalThreeTermSol β γ (fun n ↦ a * u_star n) := by
  refine ⟨h.1.const_mul a, h.2.1.imp fun n hn ↦ mul_ne_zero ha hn, fun u hu hlin ↦ ?_⟩
  have hlin' : ¬∃ c : K, ∀ n, u n = c * u_star n := fun ⟨c, hc⟩ ↦
    hlin ⟨c * a⁻¹, fun n ↦ by rw [hc n, ← mul_assoc, inv_mul_cancel_right₀ ha]⟩
  exact ⟨h.eventually_ne_zero hu hlin', by
    simpa only [mul_div_assoc, mul_zero] using
      tendsto_const_nhds.mul (h.tendsto_div_zero hu hlin')⟩

/-- Minimal solutions of a three-term recurrence are unique up to nonzero scalar multiples. -/
theorem IsMinimalThreeTermSol.exists_smul_eq {β γ u₁ u₂ : ℕ → K}
    (h₁ : IsMinimalThreeTermSol β γ u₁) (h₂ : IsMinimalThreeTermSol β γ u₂) :
    ∃ c : K, c ≠ 0 ∧ ∀ n, u₂ n = c * u₁ n := by
  by_contra hnot
  have hnot1 : ¬∃ c : K, ∀ n, u₂ n = c * u₁ n := fun ⟨c, hc⟩ ↦
    (eq_or_ne c 0).elim (fun hc0 ↦ let ⟨n, hn⟩ := h₂.2.1; hn (by simpa [hc0] using hc n))
      fun hc0 ↦ hnot ⟨c, hc0, hc⟩
  have hnot2 : ¬∃ c : K, ∀ n, u₁ n = c * u₂ n := fun ⟨c, hc⟩ ↦
    (eq_or_ne c 0).elim (fun hc0 ↦ let ⟨n, hn⟩ := h₁.2.1; hn (by simpa [hc0] using hc n))
      fun hc0 ↦ hnot ⟨c⁻¹, inv_ne_zero hc0, fun n ↦ by rw [hc n, inv_mul_cancel_left₀ hc0]⟩
  have hprod : Tendsto (fun n ↦ (u₁ n / u₂ n) * (u₂ n / u₁ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (h₁.tendsto_div_zero h₂.1 hnot1).mul (h₂.tendsto_div_zero h₁.1 hnot2)
  have hone : Tendsto (fun _ : ℕ ↦ (1 : K)) atTop (𝓝 0) :=
    hprod.congr' (((h₁.eventually_ne_zero h₂.1 hnot1).and
      (h₂.eventually_ne_zero h₁.1 hnot2)).mono fun n ⟨hn2, hn1⟩ ↦ by
      rw [div_mul_div_cancel₀ hn2, div_self hn1])
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

/-- Shift invariance of minimal solutions when all recurrence coefficients `γ k` (`1 ≤ k`) are
nonzero. -/
theorem IsMinimalThreeTermSol.shift {β γ u_star : ℕ → K}
    (hγ : ∀ k, 1 ≤ k → γ k ≠ 0) (h : IsMinimalThreeTermSol β γ u_star) (n : ℕ) :
    IsMinimalThreeTermSol (fun k ↦ β (k + n)) (fun k ↦ γ (k + n)) (fun k ↦ u_star (k + n)) := by
  refine ⟨h.1.shift n, ?_, fun v hv hlin ↦ ?_⟩
  · by_contra hzero; push Not at hzero; obtain ⟨m, hm⟩ := h.2.1
    exact hm (h.1.eq_of_eq_at (fun k hk _ ↦ hγ k hk) (IsSubThreeTermSol.zero β γ)
      (by simpa using hzero 0) (by simpa only [Nat.add_comm 1 n, Pi.zero_apply] using hzero 1) m)
  · obtain ⟨u, hu, hun, hun1⟩ :=
      exists_isSubThreeTermSol_eq_at (fun k hk _ ↦ hγ k hk) (v 0) (v 1)
    have huv : ∀ k, u (k + n) = v k := (hu.shift n).eq_of_eq_zero_one hv
      (by simpa only [Nat.zero_add] using hun) (by simpa only [Nat.add_comm 1 n] using hun1)
    have hlin_u : ¬∃ c : K, ∀ m, u m = c * u_star m := fun ⟨c, hc⟩ ↦
      hlin ⟨c, fun k ↦ by rw [← huv k, hc (k + n)]⟩
    exact ⟨((tendsto_add_atTop_nat n).eventually (h.eventually_ne_zero hu hlin_u)).mono
        fun k hk ↦ by rwa [← huv k],
      ((h.tendsto_div_zero hu hlin_u).comp (tendsto_add_atTop_nat n)).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [huv k]⟩

end Minimal

/-! ### Pincherle's Theorem -/

section Pincherle

variable {K : Type*} [NormedField K]

/-- **Pincherle's Theorem (constructive forward direction)**: if
`PaperLib.GenContFract.subContFract β γ` has proper limit `L : K`, then
`u_star := subThreeTermSol β γ 1 L` (with `u_star 0 = 1` and `u_star 1 = L`) is a minimal solution
of `IsSubThreeTermSol β γ`. -/
theorem isMinimalThreeTermSol_of_hasProperLimit {β γ : ℕ → K} {L : K}
    (hL : GenContFract.HasProperLimit (GenContFract.subContFract β γ) L) :
    IsMinimalThreeTermSol β γ (subThreeTermSol β γ 1 L) := by
  have hu_star := isSubThreeTermSol_subThreeTermSol β γ 1 L
  refine ⟨hu_star, ⟨0, by simp⟩, fun u hu hlin ↦ ?_⟩
  have hB_ne := hL.1
  -- Step 1: Show `u_star (n + 1) / B_n → 0` from convergence of the continued fraction to `L`.
  have hratio_star : Tendsto
      (fun n ↦ subThreeTermSol β γ 1 L (n + 1) / (GenContFract.subContFract β γ).dens n)
      atTop (𝓝 0) := by
    have hlim_sub : Tendsto (fun n ↦ L - (GenContFract.subContFract β γ).convs n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub hL.2
    refine hlim_sub.congr' (hB_ne.mono fun n hn ↦ ?_)
    dsimp only
    rw [_root_.GenContFract.conv_eq_num_div_den, hu_star.eq_mul_dens_sub_mul_nums n,
      subThreeTermSol_zero, subThreeTermSol_one, one_mul, sub_div, mul_div_cancel_right₀ _ hn]
  -- Step 2: Express `u (n + 1) = d * B_n + u 0 * u_star (n + 1)` with `d ≠ 0`.
  let d : K := u 1 - u 0 * L
  have hd : d ≠ 0 := fun hd0 ↦ hlin ⟨u 0, fun n ↦ hu.eq_of_eq_zero_one
    (hu_star.const_mul (u 0)) (by simp) (by simp [sub_eq_zero.mp hd0]) n⟩
  have hdecomp : ∀ n, u (n + 1) =
      d * (GenContFract.subContFract β γ).dens n + u 0 * subThreeTermSol β γ 1 L (n + 1) :=
    fun n ↦ by
      rw [hu.eq_mul_dens_sub_mul_nums n, hu_star.eq_mul_dens_sub_mul_nums n,
        subThreeTermSol_zero, subThreeTermSol_one, one_mul]
      dsimp only [d]; ring
  -- Step 3: Deduce `u n ≠ 0` eventually from `u (n + 1) / B_n → d ≠ 0`.
  have hratio_u : Tendsto
      (fun n ↦ u (n + 1) / (GenContFract.subContFract β γ).dens n) atTop (𝓝 d) := by
    have hlim : Tendsto
        (fun n ↦ d + u 0 *
          (subThreeTermSol β γ 1 L (n + 1) / (GenContFract.subContFract β γ).dens n))
        atTop (𝓝 d) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := d)).add ((tendsto_const_nhds (x := u 0)).mul hratio_star)
    exact hlim.congr' (hB_ne.mono fun n hn ↦ by
      dsimp only; rw [hdecomp n, add_div, mul_div_cancel_right₀ _ hn, mul_div_assoc])
  have hev_u : ∀ᶠ n in atTop, u n ≠ 0 :=
    eventually_of_eventually_succ
      ((hratio_u.eventually_ne hd).mono fun n hn h0 ↦ hn (by rw [h0, zero_div]))
  -- Step 4: Conclude `u_star n / u n → 0` by dividing the ratios and shifting indices.
  have hlim_succ : Tendsto (fun n ↦ subThreeTermSol β γ 1 L (n + 1) / u (n + 1)) atTop (𝓝 0) := by
    have hlim_q := hratio_star.div hratio_u hd; rw [zero_div] at hlim_q
    exact hlim_q.congr' (hB_ne.mono fun n hn ↦ by rw [Pi.div_apply, div_div_div_cancel_right₀ hn])
  exact ⟨hev_u, (tendsto_add_atTop_iff_nat 1).mp hlim_succ⟩

/-- **Pincherle's Theorem (backward direction)**: if `u_star` is a minimal solution of
`IsSubThreeTermSol β γ` with `u_star 0 ≠ 0`, then `PaperLib.GenContFract.subContFract β γ` has
proper limit `u_star 1 / u_star 0`. -/
theorem hasProperLimit_of_isMinimalThreeTermSol {β γ u_star : ℕ → K}
    (hmin : IsMinimalThreeTermSol β γ u_star) (h0 : u_star 0 ≠ 0) :
    GenContFract.HasProperLimit (GenContFract.subContFract β γ) (u_star 1 / u_star 0) := by
  have hu := isSubThreeTermSol_subThreeTermSol β γ 0 1
  have hlin : ¬∃ c : K, ∀ n, subThreeTermSol β γ 0 1 n = c * u_star n := fun ⟨c, hc⟩ ↦ by
    have hc0 : c = 0 :=
      (mul_eq_zero.mp ((subThreeTermSol_zero β γ 0 1).symm.trans (hc 0)).symm).resolve_right h0
    have h1 := hc 1; rw [subThreeTermSol_one, hc0, zero_mul] at h1; exact one_ne_zero h1
  have hden_ne : ∀ᶠ n in atTop, (GenContFract.subContFract β γ).dens n ≠ 0 :=
    ((tendsto_add_atTop_nat 1).eventually (hmin.eventually_ne_zero hu hlin)).mono
      fun n hn ↦ by rwa [← subThreeTermSol_zero_one_succ β γ n]
  have hratio_succ : Tendsto
      (fun n ↦ u_star (n + 1) / (GenContFract.subContFract β γ).dens n) atTop (𝓝 0) :=
    ((hmin.tendsto_div_zero hu hlin).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [subThreeTermSol_zero_one_succ β γ n]
  refine ⟨hden_ne, ?_⟩
  have hlim : Tendsto (fun n ↦ u_star 1 / u_star 0 -
      (u_star (n + 1) / (GenContFract.subContFract β γ).dens n) / u_star 0)
      atTop (𝓝 (u_star 1 / u_star 0)) := by
    simpa only [zero_div, sub_zero] using
      (tendsto_const_nhds (x := u_star 1 / u_star 0)).sub (hratio_succ.div_const (u_star 0))
  refine hlim.congr' (hden_ne.mono fun n hn ↦ ?_)
  rw [_root_.GenContFract.conv_eq_num_div_den, hmin.1.eq_mul_dens_sub_mul_nums n]
  field_simp [h0, hn]; ring

/-- Normalized backward Pincherle theorem when `u_star 0 = 1`:
`PaperLib.GenContFract.subContFract β γ` has proper limit `u_star 1`. -/
theorem hasProperLimit_of_isMinimalThreeTermSol_one {β γ u_star : ℕ → K}
    (hmin : IsMinimalThreeTermSol β γ u_star) (h0 : u_star 0 = 1) :
    GenContFract.HasProperLimit (GenContFract.subContFract β γ) (u_star 1) := by
  simpa only [h0, div_one] using hasProperLimit_of_isMinimalThreeTermSol hmin (by simp [h0])

/-- **Pincherle's Theorem**: over any normed field `K`, `PaperLib.GenContFract.subContFract β γ`
admits a proper limit iff `IsSubThreeTermSol β γ` admits a minimal solution `u_star` with
`u_star 0 = 1`. -/
theorem exists_hasProperLimit_subContFract_iff (β γ : ℕ → K) :
    (∃ L : K, GenContFract.HasProperLimit (GenContFract.subContFract β γ) L) ↔
      ∃ u_star : ℕ → K, IsMinimalThreeTermSol β γ u_star ∧ u_star 0 = 1 :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨subThreeTermSol β γ 1 L, isMinimalThreeTermSol_of_hasProperLimit hL, rfl⟩,
    fun ⟨u_star, hmin, h0⟩ ↦ ⟨u_star 1, hasProperLimit_of_isMinimalThreeTermSol_one hmin h0⟩⟩

/-- **Pincherle's shifted tail ratio theorem**: if `γ k ≠ 0` for all `k ≥ 1`, `u_star` is a
minimal solution of `IsSubThreeTermSol β γ`, and `u_star n ≠ 0`, then the `n`-shifted subtractive
continued fraction `subContFract (β ∘ (+n)) (γ ∘ (+n))` has proper limit
`u_star (n + 1) / u_star n`. -/
theorem hasProperLimit_subContFract_shift_of_isMinimal {β γ u_star : ℕ → K}
    (hγ : ∀ k, 1 ≤ k → γ k ≠ 0) (hmin : IsMinimalThreeTermSol β γ u_star)
    {n : ℕ} (hn : u_star n ≠ 0) :
    GenContFract.HasProperLimit
      (GenContFract.subContFract (fun k ↦ β (k + n)) (fun k ↦ γ (k + n)))
      (u_star (n + 1) / u_star n) := by
  simpa only [Nat.zero_add, Nat.add_comm 1 n] using
    hasProperLimit_of_isMinimalThreeTermSol (hmin.shift hγ n) (by simpa using hn)

end Pincherle

/-! ### Sanity and sharpness examples over `ℝ` -/

section Examples

private lemma const_witness_isSubThreeTermSol :
    IsSubThreeTermSol (fun _ : ℕ ↦ (5 / 2 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := fun n hn ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.add_sub_cancel]; ring

private lemma const_witness_pow_two_isSubThreeTermSol :
    IsSubThreeTermSol (fun _ : ℕ ↦ (5 / 2 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := fun n hn ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.add_sub_cancel]; ring

-- Non-vacuity example over `ℝ`: for constant coefficients `β = 5 / 2` and `γ = 1`, the geometric
-- sequence `u_star n = (1 / 2) ^ n` is a minimal solution of `IsSubThreeTermSol β γ` and
-- `PaperLib.GenContFract.subContFract β γ` has proper limit `1 / 2`.
example :
    IsMinimalThreeTermSol (fun _ : ℕ ↦ (5 / 2 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))
        (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ∧
      GenContFract.HasProperLimit
        (GenContFract.subContFract (fun _ : ℕ ↦ (5 / 2 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))) (1 / 2) := by
  let β : ℕ → ℝ := fun _ ↦ 5 / 2
  let γ : ℕ → ℝ := fun _ ↦ 1
  let u_star : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hu_star := const_witness_isSubThreeTermSol
  have h2 := const_witness_pow_two_isSubThreeTermSol
  have hmin : IsMinimalThreeTermSol β γ u_star := by
    refine ⟨hu_star, ⟨0, by norm_num [u_star]⟩, fun u hu hlin ↦ ?_⟩
    let A : ℝ := (2 * u 1 - u 0) / 3
    let B : ℝ := (4 * u 0 - 2 * u 1) / 3
    have hAB : ∀ n : ℕ, u n = A * (2 : ℝ) ^ n + B * (1 / 2 : ℝ) ^ n := fun n ↦
      hu.eq_of_eq_zero_one ((h2.const_mul A).add (hu_star.const_mul B))
        (by dsimp only [A, B, Pi.add_apply]; ring) (by dsimp only [A, B, Pi.add_apply]; ring) n
    have hA : A ≠ 0 := fun hA0 ↦ hlin ⟨B, fun n ↦ by rw [hAB n, hA0, zero_mul, zero_add]⟩
    have hquarter : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hratio2 : Tendsto (fun n ↦ u n / (2 : ℝ) ^ n) atTop (𝓝 A) := by
      have hlim : Tendsto (fun n ↦ A + B * (1 / 4 : ℝ) ^ n) atTop (𝓝 A) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul hquarter)
      refine hlim.congr fun n ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ n / (2 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by rw [← div_pow]; norm_num
      rw [hAB n, add_div, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc, hpow]
    have hlim_div : Tendsto (fun n ↦ u_star n / u n) atTop (𝓝 0) := by
      have hlim_q := hquarter.div hratio2 hA; rw [zero_div] at hlim_q
      refine hlim_q.congr fun n ↦ ?_
      have hpow : (1 / 4 : ℝ) ^ n = u_star n / (2 : ℝ) ^ n := by
        dsimp only [u_star]; rw [← div_pow]; norm_num
      rw [Pi.div_apply, hpow, div_div_div_cancel_right₀ (by positivity)]
    exact ⟨(hratio2.eventually_ne hA).mono fun n hn h0 ↦ hn (by rw [h0, zero_div]), hlim_div⟩
  exact ⟨hmin, by
    simpa only [u_star, pow_one] using
      hasProperLimit_of_isMinimalThreeTermSol_one hmin (by norm_num [u_star])⟩

private noncomputable def sharpBeta (n : ℕ) : ℝ := (5 * (n : ℝ) + 8) / (2 * (n : ℝ) + 14)

private noncomputable def sharpGamma (n : ℕ) : ℝ := (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 14)

private noncomputable def sharpMinimal (n : ℕ) : ℝ := (1 - (n : ℝ)) / (2 : ℝ) ^ n

private lemma sharpGamma_pos (k : ℕ) : 0 < sharpGamma k := by dsimp [sharpGamma]; positivity

private lemma neg_sharpMinimal_eq (k : ℕ) : -sharpMinimal k = ((k : ℝ) - 1) / (2 : ℝ) ^ k := by
  dsimp [sharpMinimal]; ring

private lemma sharpMinimal_isSubThreeTermSol :
    IsSubThreeTermSol sharpBeta sharpGamma sharpMinimal := fun n hn ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.add_sub_cancel]
  dsimp [sharpBeta, sharpGamma, sharpMinimal]
  push_cast; field_simp [show 2 * ((m : ℝ) + 1) + 14 ≠ 0 by positivity]; ring

private noncomputable def sharpCasoratian (n : ℕ) : ℝ :=
  sharpMinimal n * subThreeTermSol sharpBeta sharpGamma 0 1 (n + 1) -
    sharpMinimal (n + 1) * subThreeTermSol sharpBeta sharpGamma 0 1 n

private lemma sharpCasoratian_succ (k : ℕ) :
    sharpCasoratian (k + 1) = sharpGamma (k + 1) * sharpCasoratian k := by
  have hv := subThreeTermSol_succ_succ sharpBeta sharpGamma 0 1 k
  have hs : sharpMinimal (k + 2) =
      sharpBeta (k + 1) * sharpMinimal (k + 1) - sharpGamma (k + 1) * sharpMinimal k := by
    simpa only [Nat.add_sub_cancel] using sharpMinimal_isSubThreeTermSol (k + 1) (by omega)
  dsimp only [sharpCasoratian]; rw [hv, hs]; ring

private lemma sharpCasoratian_pos (n : ℕ) : 0 < sharpCasoratian n := by
  induction n with
  | zero => dsimp only [sharpCasoratian, sharpMinimal]; norm_num
  | succ k ih => rw [sharpCasoratian_succ]; exact mul_pos (sharpGamma_pos _) ih

private lemma sharpCasoratian_lower (m : ℕ) :
    sharpCasoratian 6 * (1 / 2 : ℝ) ^ m ≤ sharpCasoratian (6 + m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hhalf : (1 / 2 : ℝ) ≤ sharpGamma (6 + k + 1) := by
      dsimp [sharpGamma]; rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    rw [show 6 + (k + 1) = (6 + k) + 1 by omega, sharpCasoratian_succ (6 + k), pow_succ]
    calc sharpCasoratian 6 * ((1 / 2 : ℝ) ^ k * (1 / 2))
      _ = (1 / 2) * (sharpCasoratian 6 * (1 / 2 : ℝ) ^ k) := by ring
      _ ≤ sharpGamma (6 + k + 1) * sharpCasoratian (6 + k) :=
          mul_le_mul hhalf ih (mul_nonneg (sharpCasoratian_pos 6).le (by positivity))
            (sharpGamma_pos _).le

private lemma sharp_v_six : subThreeTermSol sharpBeta sharpGamma 0 1 6 = -13 / 768 := by
  have h2 : subThreeTermSol sharpBeta sharpGamma 0 1 2 = 13 / 16 := by
    rw [subThreeTermSol_succ_succ, subThreeTermSol_one, subThreeTermSol_zero]
    dsimp [sharpBeta, sharpGamma]; norm_num
  have h3 : subThreeTermSol sharpBeta sharpGamma 0 1 3 = 23 / 48 := by
    rw [subThreeTermSol_succ_succ, h2, subThreeTermSol_one]
    dsimp [sharpBeta, sharpGamma]; norm_num
  have h4 : subThreeTermSol sharpBeta sharpGamma 0 1 4 = 217 / 960 := by
    rw [subThreeTermSol_succ_succ, h3, h2]
    dsimp [sharpBeta, sharpGamma]; norm_num
  have h5 : subThreeTermSol sharpBeta sharpGamma 0 1 5 = 123 / 1760 := by
    rw [subThreeTermSol_succ_succ, h4, h3]
    dsimp [sharpBeta, sharpGamma]; norm_num
  rw [subThreeTermSol_succ_succ, h5, h4]
  dsimp [sharpBeta, sharpGamma]; norm_num

private lemma sharp_v_neg_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    subThreeTermSol sharpBeta sharpGamma 0 1 n < 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rw [Nat.add_zero, sharp_v_six]; norm_num
  | succ k ih =>
    have hk_neg := ih (by omega)
    have hcas_pos := sharpCasoratian_pos (6 + k)
    have hcas_def : sharpCasoratian (6 + k) =
        sharpMinimal (6 + k) * subThreeTermSol sharpBeta sharpGamma 0 1 (6 + k + 1) -
          sharpMinimal (6 + k + 1) * subThreeTermSol sharpBeta sharpGamma 0 1 (6 + k) := rfl
    have hs0 : sharpMinimal (6 + k) < 0 := by
      dsimp [sharpMinimal]; apply div_neg_of_neg_of_pos _ (by positivity); push_cast; linarith
    have hs1 : sharpMinimal (6 + k + 1) < 0 := by
      dsimp [sharpMinimal]; apply div_neg_of_neg_of_pos _ (by positivity); push_cast; linarith
    have hmul_pos := mul_pos_of_neg_of_neg hs1 hk_neg
    have hmul_neg :
        0 < sharpMinimal (6 + k) * subThreeTermSol sharpBeta sharpGamma 0 1 (6 + (k + 1)) := by
      rw [show 6 + (k + 1) = 6 + k + 1 by omega]; linarith
    by_contra hge; push Not at hge; linarith [mul_nonpos_of_nonpos_of_nonneg hs0.le hge]

private lemma sharpMinimal_div_v_bound (m : ℕ) :
    ‖sharpMinimal (7 + m) / subThreeTermSol sharpBeta sharpGamma 0 1 (7 + m)‖ ≤
      (1 / (32 * sharpCasoratian 6)) * (((7 + m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (7 + m)) := by
  let v := subThreeTermSol sharpBeta sharpGamma 0 1
  let a0 := -sharpMinimal (6 + m); let a1 := -sharpMinimal (6 + m + 1)
  let b0 := -v (6 + m); let b1 := -v (6 + m + 1)
  -- Step 1: Establish positivity of `a0`, `a1`, `b0`, `b1` and bound `b1 / a1` via Casoratian.
  have hb0 : 0 < b0 := neg_pos.mpr (sharp_v_neg_of_six_le (by omega))
  have hb1 : 0 < b1 := neg_pos.mpr (sharp_v_neg_of_six_le (by omega))
  have ha0 : 0 < a0 := by
    dsimp only [a0]; rw [neg_sharpMinimal_eq]; apply div_pos _ (by positivity); push_cast; linarith
  have ha1 : 0 < a1 := by
    dsimp only [a1]; rw [neg_sharpMinimal_eq]; apply div_pos _ (by positivity); push_cast; linarith
  have hcas_eq : a0 * b1 - a1 * b0 = sharpCasoratian (6 + m) := by
    dsimp only [a0, a1, b0, b1, sharpCasoratian, v]; ring
  have hq_gt : sharpCasoratian (6 + m) / (a0 * a1) < b1 / a1 := by
    have hdiv_eq : b1 / a1 - b0 / a0 = sharpCasoratian (6 + m) / (a0 * a1) := by
      rw [← hcas_eq]; field_simp [ha0.ne', ha1.ne']
    linarith [div_pos hb0 ha0]
  -- Step 2: Upper-bound `a0 * a1` and deduce a lower bound on `b1 / a1`.
  have ha0_le : a0 ≤ ((7 + m : ℕ) : ℝ) / (2 : ℝ) ^ (6 + m) := by
    dsimp only [a0]; rw [neg_sharpMinimal_eq]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have ha1_le : a1 ≤ ((7 + m : ℕ) : ℝ) / (2 : ℝ) ^ (6 + m) := by
    dsimp only [a1]; rw [neg_sharpMinimal_eq]
    exact div_le_div₀ (by push_cast; linarith) (by push_cast; linarith) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hprod_le : a0 * a1 ≤ ((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m) :=
    calc a0 * a1 ≤ (((7 + m : ℕ) : ℝ) / (2 : ℝ) ^ (6 + m)) *
          (((7 + m : ℕ) : ℝ) / (2 : ℝ) ^ (6 + m)) :=
          mul_le_mul ha0_le ha1_le ha1.le (by positivity)
      _ = ((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m) := by
          rw [div_mul_div_comm, ← pow_two, ← pow_two, ← pow_mul, mul_comm (6 + m) 2, pow_mul]
          norm_num
  have hc6 := sharpCasoratian_pos 6
  have hq_big : (sharpCasoratian 6 * (1 / 2 : ℝ) ^ m) /
      (((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m)) ≤ b1 / a1 :=
    calc (sharpCasoratian 6 * (1 / 2 : ℝ) ^ m) / (((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m))
      _ ≤ sharpCasoratian (6 + m) / (((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m)) :=
          div_le_div_of_nonneg_right (sharpCasoratian_lower m) (by positivity)
      _ ≤ sharpCasoratian (6 + m) / (a0 * a1) :=
          div_le_div_of_nonneg_left (sharpCasoratian_pos _).le (mul_pos ha0 ha1) hprod_le
      _ ≤ b1 / a1 := hq_gt.le
  -- Step 3: Invert `b1 / a1` to bound `‖sharpMinimal (7 + m) / v (7 + m)‖`.
  rw [show ‖sharpMinimal (7 + m) / v (7 + m)‖ = a1 / b1 by
    rw [show 7 + m = 6 + m + 1 by omega, Real.norm_eq_abs,
      show sharpMinimal (6 + m + 1) / v (6 + m + 1) = (-a1) / (-b1) by dsimp only [a1, b1]; simp,
      neg_div_neg_eq, abs_of_pos (div_pos ha1 hb1)]]
  calc a1 / b1 = 1 / (b1 / a1) := (one_div_div b1 a1).symm
    _ ≤ 1 / ((sharpCasoratian 6 * (1 / 2 : ℝ) ^ m) /
          (((7 + m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (6 + m))) :=
        one_div_le_one_div_of_le (by positivity) hq_big
    _ = (1 / (32 * sharpCasoratian 6)) * (((7 + m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (7 + m)) := by
        have h42 : (4 : ℝ) ^ (6 + m) * (1 / 2 : ℝ) ^ m = 4 ^ 6 * (2 : ℝ) ^ m := by
          rw [pow_add, mul_assoc, ← mul_pow]; norm_num
        have h27 : (2 : ℝ) ^ (7 + m) = 2 ^ 7 * (2 : ℝ) ^ m := by rw [pow_add]
        rw [one_div_div, div_div, mul_left_comm (4 ^ (6 + m)), h42, h27]; field_simp [hc6.ne']; ring

private lemma sharpMinimal_div_v_tendsto_zero :
    Tendsto (fun n : ℕ ↦ sharpMinimal n / subThreeTermSol sharpBeta sharpGamma 0 1 n)
      atTop (𝓝 0) := by
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (1 / (32 * sharpCasoratian 6)) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / (32 * sharpCasoratian 6))).mul
      (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2))
  refine squeeze_zero_norm' ?_ hlim_rhs
  rw [eventually_atTop]
  exact ⟨7, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; exact sharpMinimal_div_v_bound m⟩

-- Sharpness example for Pincherle's shifted tail ratio theorem over `ℝ`: for
-- `β n = (5 * n + 8) / (2 * n + 14)`, `γ n = (2 * n + 2) / (2 * n + 14)`, and
-- `u_star n = (1 - n) / 2 ^ n`, we have `γ k ≠ 0` for all `k ≥ 1`,
-- `IsMinimalThreeTermSol β γ u_star`, `u_star 0 = 1`, and `(subContFract β γ).HasProperLimit 0`,
-- yet `u_star 1 = 0` and `subContFract (β ∘ (+1)) (γ ∘ (+1))` has no proper limit.
example :
    (∀ k, 1 ≤ k → sharpGamma k ≠ 0) ∧ IsMinimalThreeTermSol sharpBeta sharpGamma sharpMinimal ∧
      sharpMinimal 0 = 1 ∧
      GenContFract.HasProperLimit (GenContFract.subContFract sharpBeta sharpGamma) 0 ∧
      sharpMinimal 1 = 0 ∧ ¬∃ L : ℝ, GenContFract.HasProperLimit
        (GenContFract.subContFract (fun k ↦ sharpBeta (k + 1)) (fun k ↦ sharpGamma (k + 1))) L := by
  have hγ : ∀ k, 1 ≤ k → sharpGamma k ≠ 0 := fun k _ ↦ (sharpGamma_pos k).ne'
  have hs0 : sharpMinimal 0 = 1 := by dsimp [sharpMinimal]; norm_num
  have hs1 : sharpMinimal 1 = 0 := by dsimp [sharpMinimal]; norm_num
  let v := subThreeTermSol sharpBeta sharpGamma 0 1
  have hv := isSubThreeTermSol_subThreeTermSol sharpBeta sharpGamma 0 1
  -- Step 1: Verify `sharpMinimal` is minimal for `IsSubThreeTermSol sharpBeta sharpGamma`.
  have hmin : IsMinimalThreeTermSol sharpBeta sharpGamma sharpMinimal := by
    refine ⟨sharpMinimal_isSubThreeTermSol, ⟨0, by simp [hs0]⟩, fun u hu hlin ↦ ?_⟩
    have hdecomp : ∀ n : ℕ, u n = u 0 * sharpMinimal n + u 1 * v n := fun n ↦
      hu.eq_of_eq_zero_one ((sharpMinimal_isSubThreeTermSol.const_mul (u 0)).add
        (hv.const_mul (u 1)))
        (by dsimp only [Pi.add_apply, v]; rw [hs0, subThreeTermSol_zero]; ring)
        (by dsimp only [Pi.add_apply, v]; rw [hs1, subThreeTermSol_one]; ring) n
    have hu1 : u 1 ≠ 0 := fun h0 ↦ hlin ⟨u 0, fun n ↦ by rw [hdecomp n, h0, zero_mul, add_zero]⟩
    have hev_v : ∀ᶠ n in atTop, v n ≠ 0 := by
      rw [eventually_atTop]; exact ⟨6, fun n hn ↦ (sharp_v_neg_of_six_le hn).ne⟩
    have hratio : Tendsto (fun n : ℕ ↦ u n / v n) atTop (𝓝 (u 1)) := by
      have hlim : Tendsto (fun n ↦ u 0 * (sharpMinimal n / v n) + u 1) atTop (𝓝 (u 1)) := by
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds (x := u 0)).mul sharpMinimal_div_v_tendsto_zero).add
            (tendsto_const_nhds (x := u 1))
      exact hlim.congr' (hev_v.mono fun n hn ↦ by
        dsimp only; rw [hdecomp n, add_div, mul_div_cancel_right₀ _ hn, mul_div_assoc])
    have hdiv : Tendsto (fun n ↦ sharpMinimal n / u n) atTop (𝓝 0) := by
      have hlim_q := sharpMinimal_div_v_tendsto_zero.div hratio hu1; rw [zero_div] at hlim_q
      exact hlim_q.congr' (hev_v.mono fun n hn ↦ by rw [Pi.div_apply, div_div_div_cancel_right₀ hn])
    exact ⟨(hratio.eventually_ne hu1).mono fun n hn h0 ↦ hn (by rw [h0, zero_div]), hdiv⟩
  -- Step 2: Deduce proper limit `0` and rule out a proper limit for the `1`-shifted fraction.
  refine ⟨hγ, hmin, hs0,
    by simpa only [hs1] using hasProperLimit_of_isMinimalThreeTermSol_one hmin hs0, hs1, ?_⟩
  rintro ⟨L', hL'⟩
  obtain ⟨w_star, hw_min, hw0⟩ :=
    (exists_hasProperLimit_subContFract_iff (fun k ↦ sharpBeta (k + 1))
      (fun k ↦ sharpGamma (k + 1))).mp ⟨L', hL'⟩
  obtain ⟨c, _, hc⟩ := (hmin.shift hγ 1).exists_smul_eq hw_min
  have hc0 := hc 0
  rw [Nat.zero_add, hs1, mul_zero] at hc0
  exact one_ne_zero (hw0.symm.trans hc0)

end Examples

end LinearRecurrence

end PaperLib
