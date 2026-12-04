module

public import PaperLib.InformationTheory.Coding.PlessMoments
public import PaperLib.InformationTheory.Coding.TraceCode
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $M$-Weight Codes, Griesmer Optimality, and the First Five Pless Power Moments

This module develops three standard coding-theoretic building blocks for finite-field linear codes
$C \le F^\iota$ of length $n = \lvert \iota \rvert$ and dimension $k = \dim_F C$ over a finite
field $F$ of cardinality $q = \lvert F \rvert$:

1. **$M$-weight codes**: `PaperLib.CodingTheory.IsMWeightCode C M` asserts that the finite set of
   nonzero Hamming weights `PaperLib.InformationTheory.Coding.nonzeroWeights C` has cardinality
   `M`.
2. **Griesmer optimality**: `PaperLib.CodingTheory.IsGriesmerOptimal C` asserts that the block
   length `Fintype.card ι` attains the Griesmer lower bound
   `TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist`.
   We record the positive-dimension Griesmer bound `PaperLib.CodingTheory.griesmer_bound` and the
   resulting length-minimality property
   `PaperLib.CodingTheory.IsGriesmerOptimal.le_card_of_finrank_eq_of_hammingMinDist_eq`.
3. **First five Pless power-moment identities ($0 \le r \le 4$)**: under the full-length dual
   condition $A_1^\perp = 0$ (and unconditionally for order $0$), we establish the first five
   classical Pless power-moment identities in both division-free integer (`ℤ`) form and normalized
   rational (`ℚ`) form, derived directly from the general binomial Pless moments in
   `PaperLib.InformationTheory.Coding.PlessMoments`.
4. **Non-vacuity witnesses**: we verify on the ternary $[4, 2, 3]_3$ tetracode that it is a
   Griesmer-optimal $1$-weight code satisfying the fifth Pless power-moment identity.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.CodingTheory.IsMWeightCode`, `PaperLib.CodingTheory.isMWeightCode_def`,
  `PaperLib.CodingTheory.isMWeightCode_iff`.
* `PaperLib.CodingTheory.IsGriesmerOptimal`, `PaperLib.CodingTheory.isGriesmerOptimal_def`,
  `PaperLib.CodingTheory.isGriesmerOptimal_iff`, `PaperLib.CodingTheory.griesmer_bound`,
  `PaperLib.CodingTheory.IsGriesmerOptimal.le_card_of_finrank_eq_of_hammingMinDist_eq`.
* `PaperLib.CodingTheory.pless_identity_one_int`, `PaperLib.CodingTheory.pless_identity_one`,
  `PaperLib.CodingTheory.pless_identity_two_int`, `PaperLib.CodingTheory.pless_identity_two`,
  `PaperLib.CodingTheory.pless_identity_three_int`, `PaperLib.CodingTheory.pless_identity_three`,
  `PaperLib.CodingTheory.pless_identity_four_int`, `PaperLib.CodingTheory.pless_identity_four`,
  `PaperLib.CodingTheory.pless_identity_five_int`, `PaperLib.CodingTheory.pless_identity_fifth`.
* `PaperLib.CodingTheory.isGriesmerOptimal_tetracode`,
  `PaperLib.CodingTheory.isMWeightCode_tetracode`,
  `PaperLib.CodingTheory.pless_identity_fifth_tetracode`.
-/

public section

namespace PaperLib.CodingTheory

open Finset PaperLib.InformationTheory.Coding

/-! ### 1. $M$-weight codes -/

section MWeightCodes

/-- A code `C : Set (ι → F)` is an **`M`-weight code** if it has exactly `M` distinct nonzero
Hamming weights, i.e., `(nonzeroWeights C).card = M`. -/
def IsMWeightCode {F : Type*} [Zero F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (C : Set (ι → F)) (M : ℕ) : Prop :=
  (nonzeroWeights C).card = M

/-- Defining equation for `IsMWeightCode`. -/
theorem isMWeightCode_def {F : Type*} [Zero F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (C : Set (ι → F)) (M : ℕ) :
    IsMWeightCode C M = ((nonzeroWeights C).card = M) := by rfl

/-- Characterization of `IsMWeightCode` as `(nonzeroWeights C).card = M`. -/
@[simp, grind =]
theorem isMWeightCode_iff {F : Type*} [Zero F] [DecidableEq F] {ι : Type*} [Fintype ι]
    {C : Set (ι → F)} {M : ℕ} :
    IsMWeightCode C M ↔ (nonzeroWeights C).card = M := Iff.rfl

end MWeightCodes

/-! ### 2. Griesmer bound and Griesmer-optimal linear codes -/

section GriesmerOptimal

/-- A linear code `C : TauCeti.LinearCode F ι` over a finite field `F` is **Griesmer-optimal** if
its block length `Fintype.card ι` attains the Griesmer bound
`TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist`. -/
def IsGriesmerOptimal {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) : Prop :=
  Fintype.card ι =
    TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist

/-- Defining equation for `IsGriesmerOptimal`. -/
theorem isGriesmerOptimal_def {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    IsGriesmerOptimal C =
      (Fintype.card ι =
        TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist) := by rfl

/-- Characterization of `IsGriesmerOptimal` in terms of `TauCeti.griesmerBound`. -/
@[simp, grind =]
theorem isGriesmerOptimal_iff {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} :
    IsGriesmerOptimal C ↔
      Fintype.card ι =
        TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist := Iff.rfl

/-- **Griesmer bound** for positive-dimension linear codes: for a linear code
`C : TauCeti.LinearCode F ι` with `1 ≤ Module.finrank F C`, the Griesmer bound does not exceed the
block length `Fintype.card ι`. -/
theorem griesmer_bound {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (hk : 1 ≤ Module.finrank F C) :
    TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
      (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι := by
  refine TauCeti.griesmerBound_le_card ?_
  rintro rfl
  rw [finrank_bot] at hk
  omega

/-- Any Griesmer-optimal positive-dimension linear code `C` achieves the minimal possible block
length among all linear codes `D` over `F` of the same dimension and minimum Hamming distance. -/
theorem IsGriesmerOptimal.le_card_of_finrank_eq_of_hammingMinDist_eq
    {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode F ι} (hopt : IsGriesmerOptimal C) (hk : 1 ≤ Module.finrank F C)
    (D : TauCeti.LinearCode F κ) (hdim : Module.finrank F D = Module.finrank F C)
    (hd : (D : Set (κ → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist) :
    Fintype.card ι ≤ Fintype.card κ := by
  rw [isGriesmerOptimal_iff.mp hopt, ← hdim, ← hd]
  exact griesmer_bound D (hdim ▸ hk)

end GriesmerOptimal

/-! ### 3. First five Pless power-moment identities -/

section PlessPowerMoments

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext i
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma sum_Icc_pow_mul_weightDistribution_eq_sum_range
    {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] {r : ℕ} (hr : 1 ≤ r) (C : Set (ι → F)) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι), (i : ℤ) ^ r * (C.weightDistribution i : ℤ) =
      ∑ i ∈ Finset.range (Fintype.card ι + 1), (i : ℤ) ^ r * (C.weightDistribution i : ℤ) := by
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (Fintype.card ι) := by simp
  rw [range_succ_eq_insert_Icc, Finset.sum_insert h0, Nat.cast_zero, zero_pow (by omega),
    zero_mul, zero_add]

private lemma two_mul_choose_two_int (x : ℕ) :
    2 * (x.choose 2 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add, mul_add, ih, Nat.cast_succ]
    ring

private lemma six_mul_choose_three_int (x : ℕ) :
    6 * (x.choose 3 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) * ((x : ℤ) - 2) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ, Nat.cast_add, mul_add, ih,
      show 6 * (x.choose 2 : ℤ) = 3 * (2 * (x.choose 2 : ℤ)) by ring,
      two_mul_choose_two_int, Nat.cast_succ]
    ring

private lemma twentyFour_mul_choose_four_int (x : ℕ) :
    24 * (x.choose 4 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) * ((x : ℤ) - 2) * ((x : ℤ) - 3) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.choose_succ_succ, Nat.cast_add, mul_add, ih,
      show 24 * (x.choose 3 : ℤ) = 4 * (6 * (x.choose 3 : ℤ)) by ring,
      six_mul_choose_three_int, Nat.cast_succ]
    ring

private lemma two_mul_choose_two_card_sub_two_mul_dual_two
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    2 * ((Fintype.card ι - 2).choose 2 : ℤ) *
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ) =
      ((Fintype.card ι : ℤ) - 2) * ((Fintype.card ι : ℤ) - 3) *
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ) := by
  rw [two_mul_choose_two_int]
  by_cases hn : Fintype.card ι < 2
  · simp [Set.weightDistribution_eq_zero_of_card_lt hn]
  · rw [Nat.cast_sub (not_lt.mp hn)]
    push_cast
    ring

private lemma card_sub_three_mul_dual_three
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    ((Fintype.card ι - 3 : ℕ) : ℤ) *
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ) =
      ((Fintype.card ι : ℤ) - 3) *
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ) := by
  by_cases hn : Fintype.card ι < 3
  · simp [Set.weightDistribution_eq_zero_of_card_lt hn]
  · rw [Nat.cast_sub (not_lt.mp hn)]
    push_cast
    rfl

private lemma eq_zpow_sub_mul_of_pow_mul_eq {q : ℚ} (hq : q ≠ 0) (k r : ℕ) {lhs rhs : ℚ}
    (h : q ^ r * lhs = q ^ k * rhs) :
    lhs = q ^ ((k : ℤ) - (r : ℤ)) * rhs := by
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero r hq), mul_comm, h]

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- Division-free integer form of the **first Pless power-moment identity**:
$\sum_{i = 1}^n A_i = q^k - 1$. -/
theorem pless_identity_one_int (C : TauCeti.LinearCode F ι) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι), ((C : Set (ι → F)).weightDistribution i : ℤ) =
      (Fintype.card F : ℤ) ^ Module.finrank F C - 1 := by
  have htot : ∑ i ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution i : ℤ) =
      (Fintype.card F : ℤ) ^ Module.finrank F C := by
    have h := TauCeti.LinearCode.sum_weightDistribution_eq_pow_finrank C
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (Fintype.card ι) := by simp
  rw [range_succ_eq_insert_Icc, Finset.sum_insert h0, Set.weightDistribution_zero C.zero_mem,
    Nat.cast_one] at htot
  linarith

/-- Rational (`ℚ`) form of the **first Pless power-moment identity**:
$\sum_{i = 1}^n A_i = q^k - 1$. -/
theorem pless_identity_one (C : TauCeti.LinearCode F ι) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι), ((C : Set (ι → F)).weightDistribution i : ℚ) =
      (Fintype.card F : ℚ) ^ Module.finrank F C - 1 := by
  exact_mod_cast pless_identity_one_int C

/-- Division-free integer form of the **second Pless power-moment identity**: when $A_1^\perp = 0$
and $m = n(q - 1)$, $q \sum_{i = 1}^n i A_i = q^k m$. -/
theorem pless_identity_two_int (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℤ := Fintype.card F
    let m : ℤ := (Fintype.card ι : ℤ) * (q - 1)
    q * ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℤ) * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      q ^ Module.finrank F C * m := by
  dsimp only
  have h1 : ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
      (i : ℤ) * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (i : ℤ) * ((C : Set (ι → F)).weightDistribution i : ℤ) := by
    simpa only [pow_one] using
      sum_Icc_pow_mul_weightDistribution_eq_sum_range (r := 1) le_rfl (C : Set (ι → F))
  have hm := TauCeti.LinearCode.card_mul_sum_mul_weightDistribution C
  rw [Nat.card_eq_fintype_card, hA1, Nat.cast_zero, sub_zero] at hm
  rw [h1, hm]
  ring

/-- Rational (`ℚ`) form of the **second Pless power-moment identity**: when $A_1^\perp = 0$ and
$m = n(q - 1)$, $\sum_{i = 1}^n i A_i = q^{k - 1} m$. -/
theorem pless_identity_two (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℚ := Fintype.card F
    let m : ℚ := (Fintype.card ι : ℚ) * (q - 1)
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℚ) * ((C : Set (ι → F)).weightDistribution i : ℚ) =
      q ^ ((Module.finrank F C : ℤ) - 1) * m := by
  dsimp only
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint := congrArg (Int.cast : ℤ → ℚ) (pless_identity_two_int C hA1)
  push_cast at hint
  simpa only [Nat.cast_one] using
    eq_zpow_sub_mul_of_pow_mul_eq hq0 (Module.finrank F C) 1 (by simpa only [pow_one] using hint)

/-- Division-free integer form of the **third Pless power-moment identity**: when $A_1^\perp = 0$
and $m = n(q - 1)$, $q^2 \sum_{i = 1}^n i^2 A_i = q^k (m(m + 1) + 2 A_2^\perp)$. -/
theorem pless_identity_three_int (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℤ := Fintype.card F
    let m : ℤ := (Fintype.card ι : ℤ) * (q - 1)
    q ^ 2 * ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      q ^ Module.finrank F C *
        (m * (m + 1) +
          2 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ)) := by
  dsimp only
  rw [sum_Icc_pow_mul_weightDistribution_eq_sum_range (r := 2) (by decide)]
  have hm := TauCeti.LinearCode.card_sq_mul_sum_sq_mul_weightDistribution C
  rw [Nat.card_eq_fintype_card, hA1, Nat.cast_zero] at hm
  rw [hm]
  ring

/-- Rational (`ℚ`) form of the **third Pless power-moment identity**: when $A_1^\perp = 0$ and
$m = n(q - 1)$, $\sum_{i = 1}^n i^2 A_i = q^{k - 2} (m(m + 1) + 2 A_2^\perp)$. -/
theorem pless_identity_three (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℚ := Fintype.card F
    let m : ℚ := (Fintype.card ι : ℚ) * (q - 1)
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℚ) ^ 2 * ((C : Set (ι → F)).weightDistribution i : ℚ) =
      q ^ ((Module.finrank F C : ℤ) - 2) *
        (m * (m + 1) +
          2 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℚ)) := by
  dsimp only
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint := congrArg (Int.cast : ℤ → ℚ) (pless_identity_three_int C hA1)
  push_cast at hint
  exact eq_zpow_sub_mul_of_pow_mul_eq hq0 (Module.finrank F C) 2 hint

/-- Division-free integer form of the **fourth Pless power-moment identity**: when $A_1^\perp = 0$
and $m = n(q - 1)$,
$q^3 \sum_{i = 1}^n i^3 A_i = q^k (m(m(m + 3) - q + 2) + 6(m - q + 2) A_2^\perp - 6 A_3^\perp)$. -/
theorem pless_identity_four_int (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℤ := Fintype.card F
    let m : ℤ := (Fintype.card ι : ℤ) * (q - 1)
    q ^ 3 * ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      q ^ Module.finrank F C *
        (m * (m * (m + 3) - q + 2) +
          6 * (m - q + 2) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ) -
          6 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ)) := by
  dsimp only
  rw [sum_Icc_pow_mul_weightDistribution_eq_sum_range (r := 3) (by decide)]
  have hm := TauCeti.LinearCode.card_cube_mul_sum_cube_mul_weightDistribution C
  rw [Nat.card_eq_fintype_card, hA1, Nat.cast_zero] at hm
  rw [hm]
  ring

/-- Rational (`ℚ`) form of the **fourth Pless power-moment identity**: when $A_1^\perp = 0$ and
$m = n(q - 1)$,
$\sum_{i = 1}^n i^3 A_i = q^{k - 3} (m(m(m + 3) - q + 2) + 6(m - q + 2) A_2^\perp - 6 A_3^\perp)$.
-/
theorem pless_identity_four (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℚ := Fintype.card F
    let m : ℚ := (Fintype.card ι : ℚ) * (q - 1)
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℚ) ^ 3 * ((C : Set (ι → F)).weightDistribution i : ℚ) =
      q ^ ((Module.finrank F C : ℤ) - 3) *
        (m * (m * (m + 3) - q + 2) +
          6 * (m - q + 2) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℚ) -
          6 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℚ)) := by
  dsimp only
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint := congrArg (Int.cast : ℤ → ℚ) (pless_identity_four_int C hA1)
  push_cast at hint
  exact eq_zpow_sub_mul_of_pow_mul_eq hq0 (Module.finrank F C) 3 hint

/-- Division-free integer form of the **fifth Pless power-moment identity**: when $A_1^\perp = 0$
and $m = n(q - 1)$,
$q^4 \sum_{i = 1}^n i^4 A_i = q^k (m(m(m(m + 6) - 4q + 11) + q^2 - 6(q - 1)) +
  (12m(m - 2q + 5) + 14q^2 - 72(q - 1)) A_2^\perp - (24m - 36(q - 2)) A_3^\perp + 24 A_4^\perp)$.
-/
theorem pless_identity_five_int (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℤ := Fintype.card F
    let m : ℤ := (Fintype.card ι : ℤ) * (q - 1)
    q ^ 4 * ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℤ) ^ 4 * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      q ^ Module.finrank F C *
        (m * (m * (m * (m + 6) - 4 * q + 11) + q ^ 2 - 6 * (q - 1)) +
          (12 * m * (m - 2 * q + 5) + 14 * q ^ 2 - 72 * (q - 1)) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ) -
          (24 * m - 36 * (q - 2)) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ) +
          24 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 4 : ℤ)) := by
  dsimp only
  rw [sum_Icc_pow_mul_weightDistribution_eq_sum_range (r := 4) (by decide)]
  set q : ℤ := (Fintype.card F : ℤ)
  have h4 := congrArg (24 * ·)
    (TauCeti.LinearCode.pow_mul_sum_choose_weightDistribution_eq C 4)
  rw [Nat.card_eq_fintype_card] at h4
  have hlhs : 24 * (q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution i : ℤ) * (i.choose 4 : ℤ)) =
      q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (i : ℤ) ^ 4 * ((C : Set (ι → F)).weightDistribution i : ℤ) -
      6 * q * (q ^ 3 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (i : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution i : ℤ)) +
      11 * q ^ 2 * (q ^ 2 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (i : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution i : ℤ)) -
      6 * q ^ 3 * (q * ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (i : ℤ) * ((C : Set (ι → F)).weightDistribution i : ℤ)) := by
    calc
      24 * (q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
          ((C : Set (ι → F)).weightDistribution i : ℤ) * (i.choose 4 : ℤ))
        = q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
            ((C : Set (ι → F)).weightDistribution i : ℤ) * (24 * (i.choose 4 : ℤ)) := by
          rw [mul_left_comm, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      _ = q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
            ((i : ℤ) ^ 4 * ((C : Set (ι → F)).weightDistribution i : ℤ) -
              6 * ((i : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution i : ℤ)) +
              11 * ((i : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution i : ℤ)) -
              6 * ((i : ℤ) * ((C : Set (ι → F)).weightDistribution i : ℤ))) := by
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [twentyFour_mul_choose_four_int]; ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have h1 := TauCeti.LinearCode.card_mul_sum_mul_weightDistribution C
  have h2 := TauCeti.LinearCode.card_sq_mul_sum_sq_mul_weightDistribution C
  have h3 := TauCeti.LinearCode.card_cube_mul_sum_cube_mul_weightDistribution C
  rw [Nat.card_eq_fintype_card, hA1, Nat.cast_zero] at h1 h2 h3
  rw [hlhs, h1, h2, h3] at h4
  have hneg2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
  have hneg3 : (-1 : ℤ) ^ (3 : ℕ) = -1 := by norm_num
  have hneg4 : (-1 : ℤ) ^ (4 : ℕ) = 1 := by norm_num
  have hsub2 : (4 : ℕ) - 2 = 2 := rfl
  have hsub3 : (4 : ℕ) - 3 = 1 := rfl
  conv_rhs at h4 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Set.weightDistribution_zero C.euclideanDual.zero_mem, hA1,
      Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, tsub_zero, tsub_self,
      hsub2, hsub3, Nat.choose_one_right, Nat.choose_zero_right, pow_one, hneg2, hneg3, hneg4,
      mul_one]
  have h4' : q ^ 4 * ∑ i ∈ Finset.range (Fintype.card ι + 1),
      (i : ℤ) ^ 4 * ((C : Set (ι → F)).weightDistribution i : ℤ) =
      q ^ Module.finrank F C *
        ((24 * ((Fintype.card ι).choose 4 : ℤ)) * (q - 1) ^ 4 +
          12 * (2 * ((Fintype.card ι - 2).choose 2 : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ)) *
              (q - 1) ^ 2 -
          24 * (((Fintype.card ι - 3 : ℕ) : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ)) *
              (q - 1) +
          24 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 4 : ℤ)) +
      6 * q * (q ^ Module.finrank F C *
        ((q - 1) * (Fintype.card ι : ℤ) *
            (q ^ 2 * (Fintype.card ι : ℤ) ^ 2 - 2 * q * (Fintype.card ι : ℤ) ^ 2 +
              3 * q * (Fintype.card ι : ℤ) - q + (Fintype.card ι : ℤ) ^ 2 -
              3 * (Fintype.card ι : ℤ) + 2) -
          (3 * (q - 1) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              3 * (q - 1) * (q - 3) * (Fintype.card ι : ℤ) + q ^ 2 - 6 * q + 6) * 0 +
          6 * ((q - 1) * (Fintype.card ι : ℤ) - q + 2) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ) -
          6 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℤ))) -
      11 * q ^ 2 * (q ^ Module.finrank F C *
        ((q - 1) * (Fintype.card ι : ℤ) * (q * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) -
          (2 * q * (Fintype.card ι : ℤ) - 2 * (Fintype.card ι : ℤ) - q + 2) * 0 +
          2 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℤ))) +
      6 * q ^ 3 * (q ^ Module.finrank F C * ((q - 1) * (Fintype.card ι : ℤ) - 0)) := by
    linarith
  rw [h4', twentyFour_mul_choose_four_int, two_mul_choose_two_card_sub_two_mul_dual_two,
    card_sub_three_mul_dual_three]
  ring

/-- Rational (`ℚ`) form of the **fifth Pless power-moment identity**: when $A_1^\perp = 0$ and
$m = n(q - 1)$,
$\sum_{i = 1}^n i^4 A_i = q^{k - 4} (m(m(m(m + 6) - 4q + 11) + q^2 - 6(q - 1)) +
  (12m(m - 2q + 5) + 14q^2 - 72(q - 1)) A_2^\perp - (24m - 36(q - 2)) A_3^\perp + 24 A_4^\perp)$.
-/
theorem pless_identity_fifth (C : TauCeti.LinearCode F ι)
    (hA1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0) :
    let q : ℚ := Fintype.card F
    let m : ℚ := (Fintype.card ι : ℚ) * (q - 1)
    ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (i : ℚ) ^ 4 * ((C : Set (ι → F)).weightDistribution i : ℚ) =
      q ^ ((Module.finrank F C : ℤ) - 4) *
        (m * (m * (m * (m + 6) - 4 * q + 11) + q ^ 2 - 6 * (q - 1)) +
          (12 * m * (m - 2 * q + 5) + 14 * q ^ 2 - 72 * (q - 1)) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : ℚ) -
          (24 * m - 36 * (q - 2)) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 3 : ℚ) +
          24 * ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 4 : ℚ)) := by
  dsimp only
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint := congrArg (Int.cast : ℤ → ℚ) (pless_identity_five_int C hA1)
  push_cast at hint
  exact eq_zpow_sub_mul_of_pow_mul_eq hq0 (Module.finrank F C) 4 hint

end PlessPowerMoments

/-! ### 4. Non-vacuity witnesses on the ternary tetracode -/

section Witnesses

/-- Non-vacuity witness: the ternary `[4, 2, 3]_3` tetracode is Griesmer-optimal. -/
theorem isGriesmerOptimal_tetracode : IsGriesmerOptimal TauCeti.tetracode :=
  isGriesmerOptimal_iff.mpr TauCeti.griesmerBound_tetracode.2.symm

/-- Non-vacuity witness: the ternary `[4, 2, 3]_3` tetracode is a `1`-weight code (every nonzero
codeword has Hamming weight `3`). -/
theorem isMWeightCode_tetracode :
    IsMWeightCode (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 1 := by
  rw [isMWeightCode_iff]
  have hnw : nonzeroWeights (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) = {3} := by
    ext w
    rw [mem_nonzeroWeights_iff, Finset.mem_singleton, TauCeti.weightDistribution_tetracode]
    by_cases hw0 : w = 0
    · simp [hw0]
    · by_cases hw3 : w = 3
      · simp [hw3]
      · simp [hw0, hw3]
  rw [hnw, Finset.card_singleton]

/-- Non-vacuity witness: evaluating `pless_identity_fifth` on the self-dual ternary `[4, 2, 3]_3`
tetracode yields the exact fourth power moment `∑ i ∈ Icc 1 4, i^4 * A_i = 648`. -/
theorem pless_identity_fifth_tetracode :
    ∑ i ∈ Finset.Icc 1 (Fintype.card (Fin 4)),
      (i : ℚ) ^ 4 * ((TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution i : ℚ) =
      648 := by
  have hA1 :
      (Submodule.euclideanDual TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 1 =
        0 := by
    simp [TauCeti.euclideanDual_tetracode, TauCeti.weightDistribution_tetracode]
  have h5 := pless_identity_fifth TauCeti.tetracode hA1
  dsimp only at h5
  rw [h5, TauCeti.finrank_tetracode, TauCeti.euclideanDual_tetracode,
    TauCeti.weightDistribution_tetracode, TauCeti.weightDistribution_tetracode,
    TauCeti.weightDistribution_tetracode, Fintype.card_fin, ZMod.card]
  norm_num

end Witnesses

end PaperLib.CodingTheory
