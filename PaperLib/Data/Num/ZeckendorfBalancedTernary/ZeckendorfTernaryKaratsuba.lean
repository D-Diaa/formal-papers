module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Num.Bitwise
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Data.Nat.Zeckendorf
import PaperLib.Data.Num.Basic
import PaperLib.Data.Int.ResidueSystem
import Batteries.Data.List.Lemmas
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Num.ZNum
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Subtype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Zeckendorf, Balanced Ternary, and Binary Karatsuba Foundations

This module formalizes three discrete arithmetic foundations under standard Lean axioms:

1. **Zeckendorf representation and greedy subtraction** on `ℕ` and `Num`, bridging
   `Mathlib`'s `Nat.zeckendorf` and `List.IsZeckendorfRep` to existence-uniqueness,
   greedy subtraction step invariants, ascending-index representations `IsAscendingZeckendorf`,
   and binary `Num` evaluation.
2. **Canonical balanced ternary** (`{-1, 0, +1}` via `SignType`) in LSB-first order on `ℤ` and
   `ZNum`, establishing centered modulo-`3` encoding `toBalancedTernary`, digitwise negation,
   the trailing-nonzero canonicality predicate `IsCanonicalBalancedTernary`, and the equivalence
   `balancedTernary_signedInt_uniqueBijection`.
3. **Binary Karatsuba multiplication** on `Num` and `PosNum`, defining bit-level limb splitting
   `numSplit`, the non-clamping three-multiplication step `karatsubaSplitStep`, the full recursive
   multiplier `karatsubaMul` with width invariant `W(k) = 2^k + 2` (splitting at `2^k + 1`),
   operation counting `karatsubaMulWithOps`, the exact telescoping recurrence
   `T(k + 1) = 3 * T(k) + 8 * 2^k ≤ 17 * 3^k`, and the asymptotic `O(n^{\log_2 3})` bound.

## Main definitions

- `IsAscendingZeckendorf`, `ascendingZeckendorf`, `ascendingZeckendorfEquiv`, `numZeckendorf`
- `balancedTernaryEval`, `IsCanonicalBalancedTernary`, `balancedTernaryNeg`, `toBalancedTernary`,
  `balancedTernaryEquiv`, `znumToBalancedTernary`, `balancedTernaryToZNum`,
  `znumBalancedTernaryEquiv`
- `numSplit`, `karatsubaSplitStep`, `karatsubaWidth`, `karatsubaMul`, `karatsubaLevelCost`,
  `karatsubaMulWithOps`, `karatsubaLevel`, `karatsubaMulOps`

## Main results

- `zeckendorfRepresentation_existsUnique`, `zeckendorf_greedy_step`,
  `ascendingZeckendorf_existsUnique`, `numZeckendorf_existsUnique`, `numZeckendorf_lt_iff`
- `balancedTernary_signedInt_uniqueBijection`, `balancedTernary_existsUnique`,
  `balancedTernary_two_mul_abs_lt_pow`, `balancedTernary_pow_pred_succ_le_of_canonical`
- `karatsubaSplit_threeMuls_exactEval`, `karatsuba_subproblems_lt`, `karatsubaMul_eq_mul`,
  `karatsubaLevelCost_telescoping`, `karatsubaMulOps_le_const_mul_rpow`,
  `karatsubaMulOps_asymptotic_bound`

## References

- J. L. Brown, *Zeckendorf's Theorem and Some Applications*, The Fibonacci Quarterly 2 (1964),
  163–168, DOI: `10.1080/00150517.1964.12431482`.
- L. Carlitz, R. Scoville, and V. E. Hoggatt, *Fibonacci Representations*, The Fibonacci
  Quarterly 10 (1972), 1–28, DOI: `10.1080/00150517.1972.12430967`.
- D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms*,
  Addison-Wesley, 1981.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009, ISBN `978-0-262-03384-8`.
-/

public section

namespace PaperLib.Data.Num.ZeckendorfBalancedTernary

/-! ## Section 1: Zeckendorf Representation and Greedy Subtraction -/

/-- Every `List ℕ` satisfying `List.IsZeckendorfRep` with Fibonacci sum `n` equals
`Nat.zeckendorf n`. -/
theorem zeckendorf_unique {n : ℕ} {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hsum : (l.map Nat.fib).sum = n) : l = Nat.zeckendorf n := by
  subst hsum; exact (Nat.zeckendorf_sum_fib hl).symm

/-- Characterization of `l = Nat.zeckendorf n` by `List.IsZeckendorfRep` and Fibonacci sum. -/
theorem zeckendorf_eq_iff (n : ℕ) (l : List ℕ) :
    l = Nat.zeckendorf n ↔ l.IsZeckendorfRep ∧ (l.map Nat.fib).sum = n := by
  constructor
  · rintro rfl; exact ⟨Nat.isZeckendorfRep_zeckendorf n, Nat.sum_zeckendorf_fib n⟩
  · rintro ⟨hl, hsum⟩; exact zeckendorf_unique hl hsum

/-- Every natural number `n` admits a unique Zeckendorf representation `l : List ℕ` satisfying
`l.IsZeckendorfRep ∧ (l.map Nat.fib).sum = n`. -/
theorem zeckendorfRepresentation_existsUnique (n : ℕ) :
    ∃! l : List ℕ, l.IsZeckendorfRep ∧ (l.map Nat.fib).sum = n := by
  refine ⟨Nat.zeckendorf n, ⟨Nat.isZeckendorfRep_zeckendorf n, Nat.sum_zeckendorf_fib n⟩, ?_⟩
  rintro l ⟨hl, hsum⟩; exact zeckendorf_unique hl hsum

/-- Greedy subtraction step equation and invariants for `Nat.zeckendorf n` when `0 < n`. -/
theorem zeckendorf_greedy_step {n : ℕ} (hn : 0 < n) :
    Nat.zeckendorf n = Nat.greatestFib n :: Nat.zeckendorf (n - Nat.fib (Nat.greatestFib n)) ∧
      2 ≤ Nat.greatestFib n ∧ Nat.fib (Nat.greatestFib n) ≤ n ∧
      n < Nat.fib (Nat.greatestFib n + 1) ∧
      n - Nat.fib (Nat.greatestFib n) < Nat.fib (Nat.greatestFib n - 1) := by
  have h2 : 2 ≤ Nat.greatestFib n := by rw [Nat.le_greatestFib, Nat.fib_two]; exact hn
  have hle : Nat.fib (Nat.greatestFib n) ≤ n := Nat.fib_greatestFib_le n
  have hlt : n < Nat.fib (Nat.greatestFib n + 1) := Nat.lt_fib_greatestFib_add_one n
  have hsub : n - Nat.fib (Nat.greatestFib n) < Nat.fib (Nat.greatestFib n - 1) := by
    have hidx : Nat.greatestFib n - 1 + 2 = Nat.greatestFib n + 1 := by omega
    have hidx1 : Nat.greatestFib n - 1 + 1 = Nat.greatestFib n := by omega
    have hfib : Nat.fib (Nat.greatestFib n + 1) =
        Nat.fib (Nat.greatestFib n - 1) + Nat.fib (Nat.greatestFib n) := by
      rw [← hidx, Nat.fib_add_two, hidx1]
    omega
  exact ⟨Nat.zeckendorf_of_pos hn, h2, hle, hlt, hsub⟩

/-- Greedy subtraction strictly decreases any positive natural number. -/
theorem zeckendorf_step_sub_lt {n : ℕ} (hn : 0 < n) :
    n - Nat.fib (Nat.greatestFib n) < n := by
  have h2 : 2 ≤ Nat.greatestFib n := by rw [Nat.le_greatestFib, Nat.fib_two]; exact hn
  have hpos : 0 < Nat.fib (Nat.greatestFib n) := Nat.fib_pos.mpr (by omega)
  have hle : Nat.fib (Nat.greatestFib n) ≤ n := Nat.fib_greatestFib_le n
  omega

/-- Identification of the greedy Fibonacci index `k ≥ 2` from `fib k ≤ n < fib (k + 1)`. -/
theorem zeckendorf_greedy_step_of_bounds {n k : ℕ} (hk : 2 ≤ k) (hlo : Nat.fib k ≤ n)
    (hhi : n < Nat.fib (k + 1)) :
    Nat.greatestFib n = k ∧ Nat.zeckendorf n = k :: Nat.zeckendorf (n - Nat.fib k) := by
  have hge : k ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr hlo
  have hlt : Nat.greatestFib n < k + 1 := Nat.greatestFib_lt.mpr hhi
  have hgf : Nat.greatestFib n = k := by omega
  have hn : 0 < n := lt_of_lt_of_le (Nat.fib_pos.mpr (by omega)) hlo
  refine ⟨hgf, ?_⟩
  rw [Nat.zeckendorf_of_pos hn, hgf]

/-- Predicate for Zeckendorf index lists in strictly ascending order with gaps `≥ 2` and
entries `≥ 2`. -/
def IsAscendingZeckendorf (l : List ℕ) : Prop :=
  (∀ k ∈ l, 2 ≤ k) ∧ l.Pairwise (fun a b ↦ a + 2 ≤ b)

/-- Unapplied definitional equation for `IsAscendingZeckendorf`. -/
theorem isAscendingZeckendorf_def :
    IsAscendingZeckendorf = fun l ↦ (∀ k ∈ l, 2 ≤ k) ∧ l.Pairwise (fun a b ↦ a + 2 ≤ b) := by
  rfl

/-- Applied characterization of `IsAscendingZeckendorf`. -/
theorem isAscendingZeckendorf_iff (l : List ℕ) :
    IsAscendingZeckendorf l ↔ (∀ k ∈ l, 2 ≤ k) ∧ l.Pairwise (fun a b ↦ a + 2 ≤ b) := by
  exact Iff.rfl

/-- Decidability instance for `IsAscendingZeckendorf`. -/
instance instDecidablePredIsAscendingZeckendorf : DecidablePred IsAscendingZeckendorf :=
  fun l ↦ inferInstanceAs (Decidable ((∀ k ∈ l, 2 ≤ k) ∧ l.Pairwise (fun a b ↦ a + 2 ≤ b)))

private theorem isZeckendorfRep_of_pairwise :
    ∀ r : List ℕ, (∀ k ∈ r, 2 ≤ k) → r.Pairwise (fun a b ↦ b + 2 ≤ a) → r.IsZeckendorfRep
  | [], _, _ => List.IsZeckendorfRep_nil
  | a :: t, hge, hpw => by
    rw [List.isZeckendorfRep_cons_iff]
    refine ⟨hge a (by simp), fun b hb ↦ ?_, isZeckendorfRep_of_pairwise t
      (fun k hk ↦ hge k (by simp [hk])) (List.pairwise_cons.mp hpw).2⟩
    exact (List.pairwise_cons.mp hpw).1 b (List.mem_of_mem_head? hb)

/-- Equivalence between `IsAscendingZeckendorf l` and `l.reverse.IsZeckendorfRep`. -/
theorem isAscendingZeckendorf_iff_reverse_isZeckendorfRep (l : List ℕ) :
    IsAscendingZeckendorf l ↔ l.reverse.IsZeckendorfRep := by
  constructor
  · rintro ⟨hge, hpw⟩
    exact isZeckendorfRep_of_pairwise l.reverse
      (fun k hk ↦ hge k (List.mem_reverse.mp hk)) (List.pairwise_reverse.mpr hpw)
  · intro hrev
    exact ⟨fun k hk ↦ hrev.two_le_of_mem (List.mem_reverse.mpr hk),
      List.pairwise_reverse.mp hrev.pairwise_add_two_le⟩

/-- The empty list is an ascending Zeckendorf representation. -/
@[simp] theorem isAscendingZeckendorf_nil : IsAscendingZeckendorf [] := by
  simp [isAscendingZeckendorf_iff]

/-- A singleton `[k]` is ascending Zeckendorf iff `2 ≤ k`. -/
@[simp] theorem isAscendingZeckendorf_singleton_iff (k : ℕ) :
    IsAscendingZeckendorf [k] ↔ 2 ≤ k := by
  simp [isAscendingZeckendorf_iff]

/-- Inductive step characterization for `IsAscendingZeckendorf (a :: l)`. -/
theorem isAscendingZeckendorf_cons_iff {a : ℕ} {l : List ℕ} :
    IsAscendingZeckendorf (a :: l) ↔
      2 ≤ a ∧ (∀ b ∈ l.head?, a + 2 ≤ b) ∧ IsAscendingZeckendorf l := by
  constructor
  · rintro ⟨hge, hpw⟩
    refine ⟨hge a (by simp), fun b hb ↦ ?_,
      ⟨fun k hk ↦ hge k (by simp [hk]), (List.pairwise_cons.mp hpw).2⟩⟩
    exact (List.pairwise_cons.mp hpw).1 b (List.mem_of_mem_head? hb)
  · rintro ⟨ha, hhead, ⟨hge, hpw⟩⟩
    refine ⟨fun k hk ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hpw⟩⟩
    · rcases List.mem_cons.mp hk with rfl | hkt
      · exact ha
      · exact hge k hkt
    · cases l with
      | nil => simp at hb
      | cons c t =>
        have hac : a + 2 ≤ c := hhead c (by simp)
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact hac
        · have hcb : c + 2 ≤ b := (List.pairwise_cons.mp hpw).1 b hbt; omega

/-- Reversing a Zeckendorf representation gives an ascending Zeckendorf representation. -/
@[simp] theorem isAscendingZeckendorf_reverse_iff {l : List ℕ} :
    IsAscendingZeckendorf l.reverse ↔ l.IsZeckendorfRep := by
  rw [isAscendingZeckendorf_iff_reverse_isZeckendorfRep, List.reverse_reverse]

/-- Canonical ascending Zeckendorf index list of `n : ℕ`. -/
def ascendingZeckendorf (n : ℕ) : List ℕ := (Nat.zeckendorf n).reverse

/-- Unapplied definitional equation for `ascendingZeckendorf`. -/
theorem ascendingZeckendorf_def :
    ascendingZeckendorf = fun n ↦ (Nat.zeckendorf n).reverse := by rfl

/-- Applied equation for `ascendingZeckendorf`. -/
theorem ascendingZeckendorf_apply (n : ℕ) :
    ascendingZeckendorf n = (Nat.zeckendorf n).reverse := by rfl

/-- Every `ascendingZeckendorf n` satisfies `IsAscendingZeckendorf`. -/
theorem isAscendingZeckendorf_ascendingZeckendorf (n : ℕ) :
    IsAscendingZeckendorf (ascendingZeckendorf n) := by
  rw [ascendingZeckendorf_apply, isAscendingZeckendorf_reverse_iff]
  exact Nat.isZeckendorfRep_zeckendorf n

/-- Summing Fibonacci numbers along `ascendingZeckendorf n` recovers `n`. -/
@[simp] theorem sum_map_fib_ascendingZeckendorf (n : ℕ) :
    ((ascendingZeckendorf n).map Nat.fib).sum = n := by
  rw [ascendingZeckendorf_apply, List.map_reverse, List.sum_reverse]
  exact Nat.sum_zeckendorf_fib n

/-- Recovering an ascending Zeckendorf list from its Fibonacci sum. -/
theorem ascendingZeckendorf_sum_fib {l : List ℕ} (hl : IsAscendingZeckendorf l) :
    ascendingZeckendorf (l.map Nat.fib).sum = l := by
  have hrev : l.reverse.IsZeckendorfRep :=
    (isAscendingZeckendorf_iff_reverse_isZeckendorfRep l).mp hl
  have hsum : (l.reverse.map Nat.fib).sum = (l.map Nat.fib).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [ascendingZeckendorf_apply, ← hsum, Nat.zeckendorf_sum_fib hrev, List.reverse_reverse]

/-- Existence and uniqueness of ascending Zeckendorf representation on `ℕ`. -/
theorem ascendingZeckendorf_existsUnique (n : ℕ) :
    ∃! l : List ℕ, IsAscendingZeckendorf l ∧ (l.map Nat.fib).sum = n := by
  refine ⟨ascendingZeckendorf n,
    ⟨isAscendingZeckendorf_ascendingZeckendorf n, sum_map_fib_ascendingZeckendorf n⟩, ?_⟩
  rintro l ⟨hl, hsum⟩; rw [← ascendingZeckendorf_sum_fib hl, hsum]

/-- Bijection between `ℕ` and ascending Zeckendorf index lists. -/
def ascendingZeckendorfEquiv : ℕ ≃ {l : List ℕ // IsAscendingZeckendorf l} where
  toFun n := ⟨ascendingZeckendorf n, isAscendingZeckendorf_ascendingZeckendorf n⟩
  invFun l := (l.1.map Nat.fib).sum
  left_inv n := sum_map_fib_ascendingZeckendorf n
  right_inv l := Subtype.ext (ascendingZeckendorf_sum_fib l.2)

/-- Forward application of `ascendingZeckendorfEquiv`. -/
@[simp] theorem ascendingZeckendorfEquiv_apply (n : ℕ) :
    (ascendingZeckendorfEquiv n : List ℕ) = ascendingZeckendorf n := by rfl

/-- Inverse application of `ascendingZeckendorfEquiv`. -/
@[simp] theorem ascendingZeckendorfEquiv_symm_apply (l : {l : List ℕ // IsAscendingZeckendorf l}) :
    ascendingZeckendorfEquiv.symm l = (l.1.map Nat.fib).sum := by rfl

/-- Zeckendorf index list of a binary natural number `n : Num`. -/
def numZeckendorf (n : Num) : List ℕ := Nat.zeckendorf (n : ℕ)

/-- Unapplied definitional equation for `numZeckendorf`. -/
theorem numZeckendorf_def : numZeckendorf = fun n : Num ↦ Nat.zeckendorf (n : ℕ) := by rfl

/-- Applied equation for `numZeckendorf`. -/
theorem numZeckendorf_apply (n : Num) : numZeckendorf n = Nat.zeckendorf (n : ℕ) := by rfl

/-- `numZeckendorf 0` is empty. -/
@[simp] theorem numZeckendorf_zero : numZeckendorf 0 = [] := by
  rw [numZeckendorf_apply]; simp

/-- Every `numZeckendorf n` is a valid Zeckendorf representation. -/
theorem isZeckendorfRep_numZeckendorf (n : Num) : (numZeckendorf n).IsZeckendorfRep :=
  Nat.isZeckendorfRep_zeckendorf (n : ℕ)

/-- Evaluating `numZeckendorf n` in `ℕ` recovers `(n : ℕ)`. -/
@[simp] theorem sum_numZeckendorf_fib_nat (n : Num) :
    ((numZeckendorf n).map Nat.fib).sum = (n : ℕ) :=
  Nat.sum_zeckendorf_fib (n : ℕ)

private theorem sum_map_fib_num_to_nat (l : List ℕ) :
    (((l.map fun k ↦ Num.ofNat' (Nat.fib k)).sum : Num) : ℕ) = (l.map Nat.fib).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Num.add_to_nat, ih]
    rw [Num.ofNat'_eq, Num.to_of_nat]

/-- Evaluating `numZeckendorf n` in `Num` recovers `n`. -/
theorem sum_numZeckendorf_fib_num (n : Num) :
    ((numZeckendorf n).map fun k ↦ Num.ofNat' (Nat.fib k)).sum = n := by
  apply Num.to_nat_inj.mp; rw [sum_map_fib_num_to_nat, sum_numZeckendorf_fib_nat]

/-- Existence and uniqueness of Zeckendorf representation evaluated in `Num`. -/
theorem numZeckendorf_existsUnique (n : Num) :
    ∃! l : List ℕ, l.IsZeckendorfRep ∧ ((l.map fun k ↦ Num.ofNat' (Nat.fib k)).sum = n) := by
  refine ⟨numZeckendorf n, ⟨isZeckendorfRep_numZeckendorf n, sum_numZeckendorf_fib_num n⟩, ?_⟩
  rintro l ⟨hl, hsum⟩
  exact zeckendorf_unique hl (by rw [← sum_map_fib_num_to_nat l, hsum])

/-- Lexicographic order isomorphism between `Num` and `numZeckendorf`. -/
theorem numZeckendorf_lt_iff {m n : Num} : numZeckendorf m < numZeckendorf n ↔ m < n := by
  rw [numZeckendorf_apply, numZeckendorf_apply, Nat.zeckendorf_lt_iff, Num.lt_to_nat]

/-- Injectivity of `numZeckendorf`. -/
theorem numZeckendorf_injective : Function.Injective numZeckendorf := by
  intro m n h; apply Num.to_nat_inj.mp; exact Nat.zeckendorf_strictMono.injective h

/-- Positive witness: `Nat.zeckendorf 100 = [11, 6, 4]` (`89 + 8 + 3 = 100`). -/
private theorem zeckendorf_100_witness :
    Nat.zeckendorf 100 = [11, 6, 4] ∧ ([11, 6, 4] : List ℕ).IsZeckendorfRep ∧
      (([11, 6, 4] : List ℕ).map Nat.fib).sum = 100 := by
  have h11 : Nat.fib 11 = 89 := by decide
  have h6 : Nat.fib 6 = 8 := by decide
  have h4 : Nat.fib 4 = 3 := by decide
  have hsum : (([11, 6, 4] : List ℕ).map Nat.fib).sum = 100 := by simp [h11, h6, h4]
  have hrep : ([11, 6, 4] : List ℕ).IsZeckendorfRep := by
    rw [List.isZeckendorfRep_cons_iff]
    refine ⟨by omega, fun b hb ↦ by simp at hb; omega, ?_⟩
    rw [List.isZeckendorfRep_cons_iff]
    exact ⟨by omega, fun b hb ↦ by simp at hb; omega,
      List.isZeckendorfRep_singleton_iff.mpr (by omega)⟩
  exact ⟨(zeckendorf_unique hrep hsum).symm, hrep, hsum⟩

/-- Positive witness for ascending Zeckendorf and `Num` evaluation of `100`. -/
private theorem ascendingZeckendorf_100_witness :
    ascendingZeckendorf 100 = [4, 6, 11] ∧ IsAscendingZeckendorf [4, 6, 11] ∧
      numZeckendorf (Num.ofNat' 100) = [11, 6, 4] := by
  have h100 := zeckendorf_100_witness
  refine ⟨by rw [ascendingZeckendorf_apply, h100.1]; rfl, ?_, ?_⟩
  · rw [isAscendingZeckendorf_iff_reverse_isZeckendorfRep]; simpa using h100.2.1
  · rw [numZeckendorf_apply, Num.ofNat'_eq, Num.to_of_nat, h100.1]

/-- Negative sharpness witness: `[4, 3]` and `[5]` both use indices `≥ 2` and sum to `5`,
showing non-uniqueness when the non-consecutiveness constraint is dropped. -/
private theorem zeckendorf_nonUniqueness_without_nonconsecutive_witness :
    ([4, 3] : List ℕ) ≠ [5] ∧ (∀ k ∈ ([4, 3] : List ℕ), 2 ≤ k) ∧
      (∀ k ∈ ([5] : List ℕ), 2 ≤ k) ∧ (([4, 3] : List ℕ).map Nat.fib).sum = 5 ∧
      (([5] : List ℕ).map Nat.fib).sum = 5 ∧
      ¬ ([4, 3] : List ℕ).IsZeckendorfRep ∧ ([5] : List ℕ).IsZeckendorfRep := by
  have h3 : Nat.fib 3 = 2 := by decide
  have h4 : Nat.fib 4 = 3 := by decide
  have h5 : Nat.fib 5 = 5 := by decide
  refine ⟨by decide, fun k hk ↦ by simp at hk; omega, fun k hk ↦ by simp at hk; omega,
    by simp [h4, h3], by simp [h5], fun hrep ↦ ?_,
    List.isZeckendorfRep_singleton_iff.mpr (by omega)⟩
  rw [List.isZeckendorfRep_cons_iff] at hrep
  have hbad : 3 + 2 ≤ 4 := hrep.2.1 3 (by simp); omega

/-- Sharpness witness for the lower bound `2 ≤ k` (`F₁ = F₂ = 1`). -/
private theorem zeckendorf_index_ge_two_sharpness_witness :
    ([1] : List ℕ) ≠ [2] ∧ (([1] : List ℕ).map Nat.fib).sum = 1 ∧
      (([2] : List ℕ).map Nat.fib).sum = 1 ∧
      ¬ ([1] : List ℕ).IsZeckendorfRep ∧ ([2] : List ℕ).IsZeckendorfRep := by
  refine ⟨by decide, by simp [Nat.fib_one], by simp [Nat.fib_two], ?_,
    List.isZeckendorfRep_singleton_iff.mpr (by omega)⟩
  intro hrep; have hbad : 2 ≤ 1 := hrep.two_le_of_mem (by simp); omega

/-! ## Section 2: Canonical Balanced Ternary on `ℤ` and `ZNum` -/

/-- Evaluate an LSB-first balanced-ternary trit list `l : List SignType` in `ℤ`. -/
def balancedTernaryEval : List SignType → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) + 3 * balancedTernaryEval ds

/-- Unapplied definitional equation for `balancedTernaryEval`. -/
theorem balancedTernaryEval_def :
    balancedTernaryEval = List.rec 0 (fun d _ ih ↦ (d : ℤ) + 3 * ih) := by
  funext l
  induction l with
  | nil => rfl
  | cons d ds ih =>
    change (d : ℤ) + 3 * balancedTernaryEval ds = (d : ℤ) + 3 * List.rec 0 _ ds; rw [ih]

/-- Evaluation of the empty balanced-ternary trit list is `0`. -/
@[simp] theorem balancedTernaryEval_nil : balancedTernaryEval [] = 0 := by rfl

/-- Evaluation of a cons cell `d :: ds` in LSB-first balanced ternary. -/
@[simp] theorem balancedTernaryEval_cons (d : SignType) (ds : List SignType) :
    balancedTernaryEval (d :: ds) = (d : ℤ) + 3 * balancedTernaryEval ds := by rfl

/-- Evaluation of concatenated LSB-first balanced-ternary trit lists. -/
theorem balancedTernaryEval_append (l₁ l₂ : List SignType) :
    balancedTernaryEval (l₁ ++ l₂) =
      balancedTernaryEval l₁ + 3 ^ l₁.length * balancedTernaryEval l₂ := by
  induction l₁ with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, balancedTernaryEval_cons, ih, List.length_cons, pow_succ']; ring

/-- Canonicality predicate for LSB-first balanced ternary: no trailing zero
(`getLast? ≠ some 0`). -/
def IsCanonicalBalancedTernary (l : List SignType) : Prop := l.getLast? ≠ some 0

/-- Unapplied definitional equation for `IsCanonicalBalancedTernary`. -/
theorem isCanonicalBalancedTernary_def :
    IsCanonicalBalancedTernary = fun l ↦ l.getLast? ≠ some 0 := by rfl

/-- Applied characterization of `IsCanonicalBalancedTernary` via `getLast?`. -/
theorem isCanonicalBalancedTernary_iff (l : List SignType) :
    IsCanonicalBalancedTernary l ↔ l.getLast? ≠ some 0 := by exact Iff.rfl

/-- Decidability instance for `IsCanonicalBalancedTernary`. -/
instance instDecidablePredIsCanonicalBalancedTernary : DecidablePred IsCanonicalBalancedTernary :=
  fun l ↦ inferInstanceAs (Decidable (l.getLast? ≠ some 0))

/-- The empty list is canonical balanced ternary. -/
@[simp] theorem isCanonicalBalancedTernary_nil : IsCanonicalBalancedTernary [] := by
  simp [isCanonicalBalancedTernary_iff]

/-- A singleton `[d]` is canonical balanced ternary iff `d ≠ 0`. -/
@[simp] theorem isCanonicalBalancedTernary_singleton_iff (d : SignType) :
    IsCanonicalBalancedTernary [d] ↔ d ≠ 0 := by
  simp [isCanonicalBalancedTernary_iff]

/-- Prepending a lower-order trit preserves canonicality of a nonempty trit list. -/
@[simp] theorem isCanonicalBalancedTernary_cons_cons (d₁ d₂ : SignType) (l : List SignType) :
    IsCanonicalBalancedTernary (d₁ :: d₂ :: l) ↔ IsCanonicalBalancedTernary (d₂ :: l) := by
  simp [isCanonicalBalancedTernary_iff, List.getLast?_cons_cons]

/-- Prepending any trit to a nonempty list preserves `IsCanonicalBalancedTernary`. -/
theorem isCanonicalBalancedTernary_cons_of_ne_nil {d : SignType} {l : List SignType}
    (hl : l ≠ []) : IsCanonicalBalancedTernary (d :: l) ↔ IsCanonicalBalancedTernary l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons d' t => exact isCanonicalBalancedTernary_cons_cons d d' t

/-- Digitwise negation on balanced-ternary trit lists. -/
def balancedTernaryNeg (l : List SignType) : List SignType := l.map (- ·)

/-- Unapplied definitional equation for `balancedTernaryNeg`. -/
theorem balancedTernaryNeg_def : balancedTernaryNeg = List.map (- ·) := by rfl

/-- Digitwise negation of the empty list is empty. -/
@[simp] theorem balancedTernaryNeg_nil : balancedTernaryNeg [] = [] := by rfl

/-- Digitwise negation commutes with `cons`. -/
@[simp] theorem balancedTernaryNeg_cons (d : SignType) (ds : List SignType) :
    balancedTernaryNeg (d :: ds) = (-d) :: balancedTernaryNeg ds := by rfl

/-- Digitwise negation is an involution. -/
@[simp] theorem balancedTernaryNeg_involutive (l : List SignType) :
    balancedTernaryNeg (balancedTernaryNeg l) = l := by
  induction l with | nil => rfl | cons d ds ih => simp [ih]

/-- Evaluating a digitwise-negated trit list negates its integer value. -/
@[simp] theorem balancedTernaryEval_neg (l : List SignType) :
    balancedTernaryEval (balancedTernaryNeg l) = -balancedTernaryEval l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [balancedTernaryNeg_cons, balancedTernaryEval_cons, SignType.coe_neg, ih]; ring

/-- Digitwise negation preserves `IsCanonicalBalancedTernary`. -/
@[simp] theorem isCanonicalBalancedTernary_neg_iff (l : List SignType) :
    IsCanonicalBalancedTernary (balancedTernaryNeg l) ↔ IsCanonicalBalancedTernary l := by
  simp only [isCanonicalBalancedTernary_iff, balancedTernaryNeg, List.getLast?_map]
  cases h : l.getLast? with
  | none => simp
  | some d => simp only [Option.map_some, ne_eq, Option.some.injEq, SignType.neg_eq_zero_iff]

private theorem centered_step_spec (z : ℤ) :
    let r : ℤ := (z + 1) % 3 - 1
    let q : ℤ := (z + 1) / 3
    (-1 ≤ r ∧ r ≤ 1) ∧ z = 3 * q + r := by
  have hmod_nonneg : 0 ≤ (z + 1) % 3 := Int.emod_nonneg (z + 1) (by decide)
  have hmod_lt : (z + 1) % 3 < 3 := Int.emod_lt_of_pos (z + 1) (by decide)
  have hdiv : 3 * ((z + 1) / 3) + (z + 1) % 3 = z + 1 := Int.mul_ediv_add_emod (z + 1) 3
  omega

private theorem signType_cast_eq_of_bounds {r : ℤ} (hlo : -1 ≤ r) (hhi : r ≤ 1) :
    ((SignType.sign r : SignType) : ℤ) = r := by
  have hcases : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> simp

private theorem centered_quot_natAbs_lt {z : ℤ} (hz : z ≠ 0) :
    ((z + 1) / 3).natAbs < z.natAbs := by
  have hspec := centered_step_spec z; dsimp only at hspec; omega

private theorem centered_neg_step (z : ℤ) :
    ((-z + 1) % 3 - 1) = -((z + 1) % 3 - 1) ∧ (-z + 1) / 3 = -((z + 1) / 3) := by
  have hspec := centered_step_spec z; dsimp only at hspec
  set r : ℤ := (z + 1) % 3 - 1; set q : ℤ := (z + 1) / 3
  have hr : -1 ≤ r ∧ r ≤ 1 := hspec.1
  have hneg : -z + 1 = (1 - r) + 3 * (-q) := by linarith [hspec.2]
  have h1r_nonneg : 0 ≤ 1 - r := by omega
  have h1r_lt : 1 - r < 3 := by omega
  have hmod : (-z + 1) % 3 = 1 - r := by
    rw [hneg, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1r_nonneg h1r_lt]
  have hdiv : (-z + 1) / 3 = -q := by
    rw [hneg, Int.add_mul_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt h1r_nonneg h1r_lt,
      zero_add]
  exact ⟨by omega, hdiv⟩

/-- Encode `z : ℤ` in LSB-first canonical balanced ternary by centered mod-`3` recursion. -/
def toBalancedTernary (z : ℤ) : List SignType :=
  if hz : z = 0 then []
  else SignType.sign ((z + 1) % 3 - 1) :: toBalancedTernary ((z + 1) / 3)
termination_by z.natAbs
decreasing_by exact centered_quot_natAbs_lt hz

/-- The balanced-ternary encoding of `0` is empty. -/
@[simp] theorem toBalancedTernary_zero : toBalancedTernary 0 = [] := by
  rw [toBalancedTernary]; simp

/-- Recursive step for `toBalancedTernary z` when `z ≠ 0`. -/
theorem toBalancedTernary_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    toBalancedTernary z = SignType.sign ((z + 1) % 3 - 1) :: toBalancedTernary ((z + 1) / 3) := by
  rw [toBalancedTernary]; simp [hz]

/-- Evaluating `toBalancedTernary z` recovers `z` for every integer `z`. -/
@[simp] theorem balancedTernaryEval_toBalancedTernary (z : ℤ) :
    balancedTernaryEval (toBalancedTernary z) = z := by
  induction hzabs : z.natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [toBalancedTernary_of_ne_zero hz, balancedTernaryEval_cons]
      rw [ih ((z + 1) / 3).natAbs (hzabs ▸ centered_quot_natAbs_lt hz) _ rfl]
      have hspec := centered_step_spec z; dsimp only at hspec
      rw [signType_cast_eq_of_bounds hspec.1.1 hspec.1.2]; linarith [hspec.2]

/-- `toBalancedTernary z = []` if and only if `z = 0`. -/
@[simp] theorem toBalancedTernary_eq_nil_iff {z : ℤ} : toBalancedTernary z = [] ↔ z = 0 := by
  constructor
  · intro h; have hev := congrArg balancedTernaryEval h; simpa using hev
  · rintro rfl; exact toBalancedTernary_zero

/-- Every `toBalancedTernary z` satisfies `IsCanonicalBalancedTernary`. -/
theorem isCanonicalBalancedTernary_toBalancedTernary (z : ℤ) :
    IsCanonicalBalancedTernary (toBalancedTernary z) := by
  induction hzabs : z.natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [toBalancedTernary_of_ne_zero hz]
      set q : ℤ := (z + 1) / 3
      by_cases hq : q = 0
      · have hq_nil : toBalancedTernary q = [] := by simp [hq]
        rw [hq_nil, isCanonicalBalancedTernary_singleton_iff]
        have hspec := centered_step_spec z; dsimp only at hspec
        have hzq : z = (z + 1) % 3 - 1 := by
          have : q = (z + 1) / 3 := rfl; linarith [hspec.2]
        intro hzero
        have hcast : ((SignType.sign ((z + 1) % 3 - 1) : SignType) : ℤ) = 0 := by
          rw [hzero]; rfl
        rw [signType_cast_eq_of_bounds hspec.1.1 hspec.1.2] at hcast; exact hz (by omega)
      · have hne : toBalancedTernary q ≠ [] :=
          fun hnil ↦ hq (toBalancedTernary_eq_nil_iff.mp hnil)
        rw [isCanonicalBalancedTernary_cons_of_ne_nil hne]
        exact ih q.natAbs (hzabs ▸ centered_quot_natAbs_lt hz) q rfl

/-- Integer negation corresponds to digitwise negation on `toBalancedTernary`. -/
@[simp] theorem toBalancedTernary_neg (z : ℤ) :
    toBalancedTernary (-z) = balancedTernaryNeg (toBalancedTernary z) := by
  induction hzabs : z.natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      rw [toBalancedTernary_of_ne_zero hnz, toBalancedTernary_of_ne_zero hz,
        balancedTernaryNeg_cons]
      have hstep := centered_neg_step z
      have ihq := ih ((z + 1) / 3).natAbs (hzabs ▸ centered_quot_natAbs_lt hz) ((z + 1) / 3) rfl
      rw [hstep.1, hstep.2, ihq, Left.sign_neg]

/-- Sharp upper bound `2 * |balancedTernaryEval l| < 3 ^ l.length`. -/
theorem balancedTernary_two_mul_abs_lt_pow (l : List SignType) :
    2 * |balancedTernaryEval l| < 3 ^ l.length := by
  induction l with
  | nil => norm_num
  | cons d ds ih =>
    rw [balancedTernaryEval_cons, List.length_cons, pow_succ']
    have hd : |(d : ℤ)| ≤ 1 := by
      rcases SignType.trichotomy d with rfl | rfl | rfl <;> norm_num
    have htri : |(d : ℤ) + 3 * balancedTernaryEval ds| ≤
        |(d : ℤ)| + 3 * |balancedTernaryEval ds| := by
      have h := abs_add_le (d : ℤ) (3 * balancedTernaryEval ds)
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at h
    linarith

/-- Sharp lower bound `3 ^ (l.length - 1) + 1 ≤ 2 * |balancedTernaryEval l|` for nonempty
canonical balanced-ternary trit lists. -/
theorem balancedTernary_pow_pred_succ_le_of_canonical {l : List SignType}
    (hl : IsCanonicalBalancedTernary l) (hne : l ≠ []) :
    3 ^ (l.length - 1) + 1 ≤ 2 * |balancedTernaryEval l| := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons d ds ih =>
    cases ds with
    | nil =>
      have hd : d ≠ 0 := (isCanonicalBalancedTernary_singleton_iff d).mp hl
      have habs : |(d : ℤ)| = 1 := by
        rcases SignType.trichotomy d with rfl | rfl | rfl
        · norm_num
        · exact (hd rfl).elim
        · norm_num
      simp [habs]
    | cons d' t =>
      have hcanon : IsCanonicalBalancedTernary (d' :: t) :=
        (isCanonicalBalancedTernary_cons_cons d d' t).mp hl
      have ih' := ih hcanon (List.cons_ne_nil d' t)
      have hd : |(d : ℤ)| ≤ 1 := by
        rcases SignType.trichotomy d with rfl | rfl | rfl <;> norm_num
      have hval : balancedTernaryEval (d :: d' :: t) =
          (d : ℤ) + 3 * balancedTernaryEval (d' :: t) := balancedTernaryEval_cons d (d' :: t)
      have htri : 3 * |balancedTernaryEval (d' :: t)| - |(d : ℤ)| ≤
          |balancedTernaryEval (d :: d' :: t)| := by
        rw [hval]
        have hsub := abs_sub_abs_le_abs_add (3 * balancedTernaryEval (d' :: t)) (d : ℤ)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3), add_comm] at hsub; linarith
      have hlen : (d :: d' :: t).length - 1 = (d' :: t).length := by simp
      have hpow : (3 : ℤ) ^ (d' :: t).length = 3 * 3 ^ ((d' :: t).length - 1) := by
        simp [pow_succ']
      rw [hlen]; linarith

/-- Any nonempty canonical balanced-ternary list has nonzero evaluation. -/
theorem balancedTernaryEval_ne_zero_of_canonical_ne_nil {l : List SignType}
    (hl : IsCanonicalBalancedTernary l) (hne : l ≠ []) :
    balancedTernaryEval l ≠ 0 := by
  have hlo := balancedTernary_pow_pred_succ_le_of_canonical hl hne
  have hpos : (0 : ℤ) < 3 ^ (l.length - 1) + 1 := by positivity
  intro hz; rw [hz, abs_zero] at hlo; linarith

/-- A canonical balanced-ternary list evaluates to `0` if and only if it is empty. -/
theorem isCanonicalBalancedTernary_eq_zero_iff {l : List SignType}
    (hl : IsCanonicalBalancedTernary l) : balancedTernaryEval l = 0 ↔ l = [] := by
  constructor
  · intro hz; by_contra hne; exact balancedTernaryEval_ne_zero_of_canonical_ne_nil hl hne hz
  · rintro rfl; exact balancedTernaryEval_nil

/-- Round-trip: encoding the evaluation of a canonical balanced-ternary list recovers it. -/
theorem toBalancedTernary_balancedTernaryEval {l : List SignType}
    (hl : IsCanonicalBalancedTernary l) : toBalancedTernary (balancedTernaryEval l) = l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    cases ds with
    | nil =>
      have hd : d ≠ 0 := (isCanonicalBalancedTernary_singleton_iff d).mp hl
      rcases SignType.trichotomy d with rfl | rfl | rfl
      · rw [balancedTernaryEval_cons, balancedTernaryEval_nil,
          toBalancedTernary_of_ne_zero (by decide)]; norm_num
      · exact (hd rfl).elim
      · rw [balancedTernaryEval_cons, balancedTernaryEval_nil,
          toBalancedTernary_of_ne_zero (by decide)]; norm_num
    | cons d' t =>
      have hcanon : IsCanonicalBalancedTernary (d' :: t) :=
        (isCanonicalBalancedTernary_cons_cons d d' t).mp hl
      have hne : balancedTernaryEval (d :: d' :: t) ≠ 0 :=
        balancedTernaryEval_ne_zero_of_canonical_ne_nil hl (List.cons_ne_nil d (d' :: t))
      rw [toBalancedTernary_of_ne_zero hne, balancedTernaryEval_cons]
      have hd_bounds : 0 ≤ (d : ℤ) + 1 ∧ (d : ℤ) + 1 < 3 := by
        rcases SignType.trichotomy d with rfl | rfl | rfl <;> norm_num
      have hsum : (d : ℤ) + 3 * balancedTernaryEval (d' :: t) + 1 =
          ((d : ℤ) + 1) + 3 * balancedTernaryEval (d' :: t) := by ring
      have hmod : ((d : ℤ) + 3 * balancedTernaryEval (d' :: t) + 1) % 3 = (d : ℤ) + 1 := by
        rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hd_bounds.1 hd_bounds.2]
      have hdiv : ((d : ℤ) + 3 * balancedTernaryEval (d' :: t) + 1) / 3 =
          balancedTernaryEval (d' :: t) := by
        rw [hsum, Int.add_mul_ediv_left _ _ (by decide),
          Int.ediv_eq_zero_of_lt hd_bounds.1 hd_bounds.2, zero_add]
      have hsign : SignType.sign ((d : ℤ) + 1 - 1) = d := by
        rcases SignType.trichotomy d with rfl | rfl | rfl <;> simp
      rw [hmod, hdiv, hsign, ih hcanon]

/-- Subtype `simp` round-trip for `toBalancedTernary` and `balancedTernaryEval`. -/
@[simp] theorem toBalancedTernary_balancedTernaryEval_subtype
    (l : {l : List SignType // IsCanonicalBalancedTernary l}) :
    toBalancedTernary (balancedTernaryEval l.1) = l.1 :=
  toBalancedTernary_balancedTernaryEval l.2

/-- Equivalence between `ℤ` and canonical LSB-first balanced-ternary trit lists. -/
def balancedTernaryEquiv :
    ℤ ≃ {l : List SignType // IsCanonicalBalancedTernary l} where
  toFun z := ⟨toBalancedTernary z, isCanonicalBalancedTernary_toBalancedTernary z⟩
  invFun l := balancedTernaryEval l.1
  left_inv z := balancedTernaryEval_toBalancedTernary z
  right_inv l := Subtype.ext (toBalancedTernary_balancedTernaryEval l.2)

/-- Forward application of `balancedTernaryEquiv`. -/
@[simp] theorem balancedTernaryEquiv_apply (z : ℤ) :
    (balancedTernaryEquiv z : List SignType) = toBalancedTernary z := by rfl

/-- Inverse application of `balancedTernaryEquiv`. -/
@[simp] theorem balancedTernaryEquiv_symm_apply
    (l : {l : List SignType // IsCanonicalBalancedTernary l}) :
    balancedTernaryEquiv.symm l = balancedTernaryEval l.1 := by rfl

/-- Unique bijection between `ℤ` and canonical LSB-first balanced-ternary trit lists:
`balancedTernaryEval` restricts to a bijection on `{l // IsCanonicalBalancedTernary l}` whose
inverse is `toBalancedTernary`, with unique existence for every `z : ℤ`. -/
theorem balancedTernary_signedInt_uniqueBijection :
    Function.Bijective (fun l : {l : List SignType // IsCanonicalBalancedTernary l} ↦
      balancedTernaryEval l.1) ∧
      (∀ z : ℤ, ∃! l : List SignType, IsCanonicalBalancedTernary l ∧
        balancedTernaryEval l = z) ∧
      Nonempty (ℤ ≃ {l : List SignType // IsCanonicalBalancedTernary l}) := by
  refine ⟨balancedTernaryEquiv.symm.bijective, fun z ↦ ?_, ⟨balancedTernaryEquiv⟩⟩
  refine ⟨toBalancedTernary z,
    ⟨isCanonicalBalancedTernary_toBalancedTernary z, balancedTernaryEval_toBalancedTernary z⟩, ?_⟩
  rintro l ⟨hl, hev⟩; rw [← toBalancedTernary_balancedTernaryEval hl, hev]

/-- Existence and uniqueness of canonical balanced-ternary representation for every `z : ℤ`. -/
theorem balancedTernary_existsUnique (z : ℤ) :
    ∃! l : List SignType, IsCanonicalBalancedTernary l ∧ balancedTernaryEval l = z :=
  balancedTernary_signedInt_uniqueBijection.2.1 z

/-- Encode a binary signed integer `z : ZNum` into canonical balanced ternary. -/
def znumToBalancedTernary (z : ZNum) : List SignType := toBalancedTernary (z : ℤ)

/-- Unapplied definitional equation for `znumToBalancedTernary`. -/
theorem znumToBalancedTernary_def :
    znumToBalancedTernary = fun z : ZNum ↦ toBalancedTernary (z : ℤ) := by rfl

/-- Applied equation for `znumToBalancedTernary`. -/
theorem znumToBalancedTernary_apply (z : ZNum) :
    znumToBalancedTernary z = toBalancedTernary (z : ℤ) := by rfl

/-- Decode an LSB-first balanced-ternary trit list to `ZNum`. -/
def balancedTernaryToZNum (l : List SignType) : ZNum := ZNum.ofInt' (balancedTernaryEval l)

/-- Unapplied definitional equation for `balancedTernaryToZNum`. -/
theorem balancedTernaryToZNum_def :
    balancedTernaryToZNum = fun l ↦ ZNum.ofInt' (balancedTernaryEval l) := by rfl

/-- Integer cast of `balancedTernaryToZNum l`. -/
@[simp] theorem balancedTernaryToZNum_to_int (l : List SignType) :
    ((balancedTernaryToZNum l : ZNum) : ℤ) = balancedTernaryEval l := by
  rw [balancedTernaryToZNum, ZNum.ofInt'_eq, ZNum.to_of_int]

/-- Round-trip decoding of `znumToBalancedTernary z`. -/
@[simp] theorem balancedTernaryToZNum_znumToBalancedTernary (z : ZNum) :
    balancedTernaryToZNum (znumToBalancedTernary z) = z := by
  apply ZNum.to_int_inj.mp
  rw [balancedTernaryToZNum_to_int, znumToBalancedTernary_apply,
    balancedTernaryEval_toBalancedTernary]

/-- Negating `z : ZNum` negates its balanced-ternary digits. -/
@[simp] theorem znumToBalancedTernary_neg (z : ZNum) :
    znumToBalancedTernary (-z) = balancedTernaryNeg (znumToBalancedTernary z) := by
  rw [znumToBalancedTernary_apply, ZNum.cast_zneg, toBalancedTernary_neg,
    znumToBalancedTernary_apply]

/-- Equivalence between `ZNum` and canonical balanced-ternary trit lists. -/
def znumBalancedTernaryEquiv :
    ZNum ≃ {l : List SignType // IsCanonicalBalancedTernary l} where
  toFun z := ⟨znumToBalancedTernary z, isCanonicalBalancedTernary_toBalancedTernary (z : ℤ)⟩
  invFun l := balancedTernaryToZNum l.1
  left_inv z := balancedTernaryToZNum_znumToBalancedTernary z
  right_inv l := by
    apply Subtype.ext; dsimp only
    rw [znumToBalancedTernary_apply, balancedTernaryToZNum_to_int,
      toBalancedTernary_balancedTernaryEval l.2]

/-- Forward application of `znumBalancedTernaryEquiv`. -/
@[simp] theorem znumBalancedTernaryEquiv_apply (z : ZNum) :
    (znumBalancedTernaryEquiv z : List SignType) = znumToBalancedTernary z := by rfl

/-- Inverse application of `znumBalancedTernaryEquiv`. -/
@[simp] theorem znumBalancedTernaryEquiv_symm_apply
    (l : {l : List SignType // IsCanonicalBalancedTernary l}) :
    znumBalancedTernaryEquiv.symm l = balancedTernaryToZNum l.1 := by rfl

/-- Positive balanced-ternary witnesses for `5`, `-5`, `42`, and `ZNum` conversion. -/
private theorem balancedTernary_positive_witnesses :
    toBalancedTernary 5 = [SignType.neg, SignType.neg, SignType.pos] ∧
      toBalancedTernary (-5) = [SignType.pos, SignType.pos, SignType.neg] ∧
      toBalancedTernary 42 =
        [SignType.zero, SignType.neg, SignType.neg, SignType.neg, SignType.pos] ∧
      znumToBalancedTernary (ZNum.ofInt' (-5)) = [SignType.pos, SignType.pos, SignType.neg] := by
  have h5 : toBalancedTernary 5 = [SignType.neg, SignType.neg, SignType.pos] := by
    have hc : IsCanonicalBalancedTernary [SignType.neg, SignType.neg, SignType.pos] := by decide
    have hev : balancedTernaryEval [SignType.neg, SignType.neg, SignType.pos] = 5 := by decide
    exact hev ▸ toBalancedTernary_balancedTernaryEval hc
  have hm5 : toBalancedTernary (-5) = [SignType.pos, SignType.pos, SignType.neg] := by
    rw [toBalancedTernary_neg, h5]; decide
  have h42 : toBalancedTernary 42 =
      [SignType.zero, SignType.neg, SignType.neg, SignType.neg, SignType.pos] := by
    have hc : IsCanonicalBalancedTernary
        [SignType.zero, SignType.neg, SignType.neg, SignType.neg, SignType.pos] := by decide
    have hev : balancedTernaryEval
        [SignType.zero, SignType.neg, SignType.neg, SignType.neg, SignType.pos] = 42 := by decide
    exact hev ▸ toBalancedTernary_balancedTernaryEval hc
  have hz5 : znumToBalancedTernary (ZNum.ofInt' (-5)) =
      [SignType.pos, SignType.pos, SignType.neg] := by
    rw [znumToBalancedTernary_apply, ZNum.ofInt'_eq, ZNum.to_of_int, hm5]
  exact ⟨h5, hm5, h42, hz5⟩

/-- Negative sharpness witness: trailing zeros in LSB-first break uniqueness (`[1, 0]` vs `[1]`). -/
private theorem balancedTernary_trailing_zero_sharpness_witness :
    [SignType.pos, SignType.zero] ≠ [SignType.pos] ∧
      balancedTernaryEval [SignType.pos, SignType.zero] = 1 ∧
      balancedTernaryEval [SignType.pos] = 1 ∧
      ¬ IsCanonicalBalancedTernary [SignType.pos, SignType.zero] ∧
      IsCanonicalBalancedTernary [SignType.pos] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 3: Binary Karatsuba Limb Splitting and `O(n^{\log_2 3})` Recurrence -/

/-- Left binary shift `x <<< k` on `Num`. -/
def numShiftLeft (x : Num) (k : ℕ) : Num := x <<< k

/-- Right binary shift `x >>> k` on `Num`. -/
def numShiftRight (x : Num) (k : ℕ) : Num := x >>> k

/-- Power-of-two binary number `2 ^ k` constructed as `(1 : Num) <<< k`. -/
def numPow2 (k : ℕ) : Num := (1 : Num) <<< k

/-- `ℕ` value of `numShiftLeft x k`. -/
@[simp] theorem numShiftLeft_to_nat (x : Num) (k : ℕ) :
    ((numShiftLeft x k : Num) : ℕ) = (x : ℕ) * 2 ^ k := by
  rw [numShiftLeft, Num.castNum_shiftLeft, Nat.shiftLeft_eq_mul_pow]

/-- `ℕ` value of `numShiftRight x k`. -/
@[simp] theorem numShiftRight_to_nat (x : Num) (k : ℕ) :
    ((numShiftRight x k : Num) : ℕ) = (x : ℕ) / 2 ^ k := by
  rw [numShiftRight, Num.castNum_shiftRight, Nat.shiftRight_eq_div_pow]

/-- `ℕ` value of `numPow2 k`. -/
@[simp] theorem numPow2_to_nat (k : ℕ) : ((numPow2 k : Num) : ℕ) = 2 ^ k := by
  rw [numPow2, Num.castNum_shiftLeft, Num.cast_one, Nat.shiftLeft_eq_mul_pow, one_mul]

/-- Definitional characterization of `numShiftLeft x k`. -/
theorem numShiftLeft_def (x : Num) (k : ℕ) : numShiftLeft x k = x <<< k := by rfl

/-- Definitional characterization of `numShiftRight x k`. -/
theorem numShiftRight_def (x : Num) (k : ℕ) : numShiftRight x k = x >>> k := by rfl

/-- Definitional characterization of `numPow2 k` in terms of `numShiftLeft`. -/
theorem numPow2_def (k : ℕ) : numPow2 k = numShiftLeft 1 k := by rfl

/-- Shifting `x : Num` left by `0` bits returns `x`. -/
@[simp] theorem numShiftLeft_zero (x : Num) : numShiftLeft x 0 = x := by
  apply Num.to_nat_inj.mp; simp

/-- Recursive equation `numShiftLeft x (k + 1) = Num.bit0 (numShiftLeft x k)`. -/
theorem numShiftLeft_succ (x : Num) (k : ℕ) :
    numShiftLeft x (k + 1) = Num.bit0 (numShiftLeft x k) := by
  apply Num.to_nat_inj.mp
  rw [numShiftLeft_to_nat, Num.cast_bit0, numShiftLeft_to_nat, pow_succ']
  ring

/-- Shifting `x : Num` right by `0` bits returns `x`. -/
@[simp] theorem numShiftRight_zero (x : Num) : numShiftRight x 0 = x := by
  apply Num.to_nat_inj.mp; simp

/-- Recursive equation `numShiftRight x (k + 1) = numShiftRight x k / Num.bit0 1`. -/
theorem numShiftRight_succ (x : Num) (k : ℕ) :
    numShiftRight x (k + 1) = numShiftRight x k / Num.bit0 1 := by
  apply Num.to_nat_inj.mp
  rw [numShiftRight_to_nat, Num.div_to_nat, numShiftRight_to_nat, Num.cast_bit0, Num.cast_one,
    pow_succ, Nat.div_div_eq_div_mul, mul_one]

/-- Recursive bit-level limb splitting `numSplit k x = (lo, hi)` of `x : Num` at bit width `k`,
satisfying `lo < 2^k` and `x = lo + 2^k * hi`. -/
def numSplit : ℕ → Num → Num × Num
  | 0, x => (0, x)
  | k + 1, x =>
    match x with
    | 0 => (0, 0)
    | Num.pos PosNum.one => (1, 0)
    | Num.pos (PosNum.bit0 p) =>
      let r := numSplit k (Num.pos p); (Num.bit0 r.1, r.2)
    | Num.pos (PosNum.bit1 p) =>
      let r := numSplit k (Num.pos p); (Num.bit1 r.1, r.2)

/-- Splitting at `0` puts all of `x` in the high limb. -/
@[simp] theorem numSplit_zero (x : Num) : numSplit 0 x = (0, x) := by rfl

/-- Splitting `0` at any bit width `k` yields `(0, 0)`. -/
@[simp] theorem numSplit_zero_right (k : ℕ) : numSplit k 0 = (0, 0) := by cases k <;> rfl

/-- Splitting `1` (`Num.pos PosNum.one`) at `k + 1` yields `(1, 0)`. -/
@[simp] theorem numSplit_succ_one (k : ℕ) :
    numSplit (k + 1) (Num.pos PosNum.one) = (1, 0) := by rfl

/-- Splitting `Num.pos (PosNum.bit0 p)` at `k + 1`. -/
@[simp] theorem numSplit_succ_bit0 (k : ℕ) (p : PosNum) :
    numSplit (k + 1) (Num.pos (PosNum.bit0 p)) =
      let r := numSplit k (Num.pos p); (Num.bit0 r.1, r.2) := by rfl

/-- Splitting `Num.pos (PosNum.bit1 p)` at `k + 1`. -/
@[simp] theorem numSplit_succ_bit1 (k : ℕ) (p : PosNum) :
    numSplit (k + 1) (Num.pos (PosNum.bit1 p)) =
      let r := numSplit k (Num.pos p); (Num.bit1 r.1, r.2) := by rfl

/-- Low-limb strict bound `((numSplit k x).1 : ℕ) < 2 ^ k`. -/
theorem numSplit_fst_lt (k : ℕ) (x : Num) : ((numSplit k x).1 : ℕ) < 2 ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | zero =>
      have hx0 : Num.zero = (0 : Num) := rfl; rw [hx0, numSplit_zero_right]; simp
    | pos p =>
      cases p with
      | one =>
        change ((1 : Num) : ℕ) < 2 ^ (k + 1)
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Num.cast_one, pow_succ]; omega
      | bit0 q =>
        rw [numSplit_succ_bit0]; dsimp only; rw [Num.cast_bit0, pow_succ']
        have hlt := ih (Num.pos q); omega
      | bit1 q =>
        rw [numSplit_succ_bit1]; dsimp only; rw [Num.cast_bit1, pow_succ']
        have hlt := ih (Num.pos q); omega

/-- Reconstruction identity in `ℕ` for `numSplit k x`. -/
theorem numSplit_reconstruct_nat (k : ℕ) (x : Num) :
    ((numSplit k x).1 : ℕ) + 2 ^ k * ((numSplit k x).2 : ℕ) = (x : ℕ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | zero => have hx0 : Num.zero = (0 : Num) := rfl; rw [hx0, numSplit_zero_right]; simp
    | pos p =>
      cases p with
      | one =>
        change ((1 : Num) : ℕ) + 2 ^ (k + 1) * ((0 : Num) : ℕ) = ((Num.pos PosNum.one : Num) : ℕ)
        simp
      | bit0 q =>
        rw [numSplit_succ_bit0]; dsimp only; rw [Num.cast_bit0, pow_succ']
        have hq := ih (Num.pos q)
        change 2 * ((numSplit k (Num.pos q)).1 : ℕ) + 2 * 2 ^ k * ((numSplit k (Num.pos q)).2 : ℕ) =
          ((PosNum.bit0 q : PosNum) : ℕ)
        rw [PosNum.cast_bit0]; linarith [show ((Num.pos q : Num) : ℕ) = (q : ℕ) from rfl]
      | bit1 q =>
        rw [numSplit_succ_bit1]; dsimp only; rw [Num.cast_bit1, pow_succ']
        have hq := ih (Num.pos q)
        change 2 * ((numSplit k (Num.pos q)).1 : ℕ) + 1 +
          2 * 2 ^ k * ((numSplit k (Num.pos q)).2 : ℕ) = ((PosNum.bit1 q : PosNum) : ℕ)
        rw [PosNum.cast_bit1]; linarith [show ((Num.pos q : Num) : ℕ) = (q : ℕ) from rfl]

/-- Reconstruction identity in `Num` using `numShiftLeft`. -/
theorem numSplit_reconstruct_num (k : ℕ) (x : Num) :
    (numSplit k x).1 + numShiftLeft (numSplit k x).2 k = x := by
  apply Num.to_nat_inj.mp
  rw [Num.add_to_nat, numShiftLeft_to_nat, mul_comm, numSplit_reconstruct_nat]

/-- Exact characterization of the low limb as `(x : ℕ) % 2 ^ k`. -/
theorem numSplit_fst_eq_mod (k : ℕ) (x : Num) : ((numSplit k x).1 : ℕ) = (x : ℕ) % 2 ^ k := by
  have hrec := numSplit_reconstruct_nat k x; have hlt := numSplit_fst_lt k x
  rw [← hrec, add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Exact characterization of the high limb as `(x : ℕ) / 2 ^ k`. -/
theorem numSplit_snd_eq_div (k : ℕ) (x : Num) : ((numSplit k x).2 : ℕ) = (x : ℕ) / 2 ^ k := by
  have hrec := numSplit_reconstruct_nat k x; have hlt := numSplit_fst_lt k x
  rw [← hrec, add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, add_zero]

/-- High limb equals `numShiftRight x k`. -/
theorem numSplit_snd_eq_shiftRight (k : ℕ) (x : Num) :
    (numSplit k x).2 = numShiftRight x k := by
  apply Num.to_nat_inj.mp; rw [numSplit_snd_eq_div, numShiftRight_to_nat]

/-- Low limb `natSize` is at most `k`. -/
theorem numSplit_fst_natSize_le (k : ℕ) (x : Num) : (numSplit k x).1.natSize ≤ k := by
  rw [Num.natSize_to_nat, Nat.size_le]; exact numSplit_fst_lt k x

/-- If `(x : ℕ) < 2 ^ (k + m)`, then the high limb `((numSplit k x).2 : ℕ) < 2 ^ m`. -/
theorem numSplit_snd_lt_of_lt_pow {k m : ℕ} {x : Num} (hx : (x : ℕ) < 2 ^ (k + m)) :
    ((numSplit k x).2 : ℕ) < 2 ^ m := by
  rw [numSplit_snd_eq_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
  simpa [pow_add, mul_comm] using hx

/-- Single-level Karatsuba multiplication step on `Num` using three sub-products
`p0 = a0 * b0`, `p1 = a1 * b1`, and `p2 = (a0 + a1) * (b0 + b1)`. -/
def karatsubaSplitStep (k : ℕ) (x y : Num) : Num :=
  let a := numSplit k x; let b := numSplit k y
  let p0 := a.1 * b.1; let p1 := a.2 * b.2; let p2 := (a.1 + a.2) * (b.1 + b.2)
  p0 + ((p2 - (p0 + p1)) <<< k) + (p1 <<< (2 * k))

/-- Definitional equation for `karatsubaSplitStep` using `numShiftLeft`. -/
theorem karatsubaSplitStep_def (k : ℕ) (x y : Num) :
    karatsubaSplitStep k x y =
      let a := numSplit k x; let b := numSplit k y
      let p0 := a.1 * b.1; let p1 := a.2 * b.2; let p2 := (a.1 + a.2) * (b.1 + b.2)
      p0 + numShiftLeft (p2 - (p0 + p1)) k + numShiftLeft p1 (2 * k) := by rfl

/-- Non-clamping lemma: `p0 + p1 ≤ p2` in `Num` so Karatsuba middle subtraction is exact. -/
theorem karatsubaSplitStep_nonclamping (k : ℕ) (x y : Num) :
    let a := numSplit k x; let b := numSplit k y
    a.1 * b.1 + a.2 * b.2 ≤ (a.1 + a.2) * (b.1 + b.2) := by
  dsimp only
  rw [← Num.le_to_nat, Num.add_to_nat, Num.mul_to_nat, Num.mul_to_nat, Num.mul_to_nat,
    Num.add_to_nat, Num.add_to_nat]
  nlinarith [Nat.zero_le (((numSplit k x).1 : ℕ) * ((numSplit k y).2 : ℕ) +
    ((numSplit k x).2 : ℕ) * ((numSplit k y).1 : ℕ))]

/-- Exactness of the non-clamping middle term in `ℕ`. -/
theorem karatsubaSplitStep_mid_nat (k : ℕ) (x y : Num) :
    let a := numSplit k x; let b := numSplit k y
    (((a.1 + a.2) * (b.1 + b.2) - (a.1 * b.1 + a.2 * b.2) : Num) : ℕ) =
      (a.1 : ℕ) * (b.2 : ℕ) + (a.2 : ℕ) * (b.1 : ℕ) := by
  dsimp only
  rw [Num.sub_to_nat, Num.mul_to_nat, Num.add_to_nat, Num.add_to_nat, Num.add_to_nat,
    Num.mul_to_nat, Num.mul_to_nat]
  have hEq : (((numSplit k x).1 : ℕ) + ((numSplit k x).2 : ℕ)) *
      (((numSplit k y).1 : ℕ) + ((numSplit k y).2 : ℕ)) =
      ((numSplit k x).1 : ℕ) * ((numSplit k y).1 : ℕ) +
        ((numSplit k x).2 : ℕ) * ((numSplit k y).2 : ℕ) +
      (((numSplit k x).1 : ℕ) * ((numSplit k y).2 : ℕ) +
        ((numSplit k x).2 : ℕ) * ((numSplit k y).1 : ℕ)) := by ring
  omega

/-- Required exact evaluation theorem: `karatsubaSplitStep k x y` evaluates to `(x : ℕ) * (y : ℕ)`.
-/
theorem karatsubaSplit_threeMuls_exactEval (k : ℕ) (x y : Num) :
    (karatsubaSplitStep k x y : ℕ) = (x : ℕ) * (y : ℕ) := by
  unfold karatsubaSplitStep; dsimp only
  rw [Num.add_to_nat, Num.add_to_nat, Num.castNum_shiftLeft, Num.castNum_shiftLeft,
    Nat.shiftLeft_eq_mul_pow, Nat.shiftLeft_eq_mul_pow, karatsubaSplitStep_mid_nat,
    Num.mul_to_nat, Num.mul_to_nat]
  have hx := numSplit_reconstruct_nat k x; have hy := numSplit_reconstruct_nat k y
  have hpow2 : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [← hx, ← hy, hpow2]; ring

/-- `Num`-valued equality `karatsubaSplitStep k x y = x * y`. -/
@[simp] theorem karatsubaSplitStep_eq_mul (k : ℕ) (x y : Num) :
    karatsubaSplitStep k x y = x * y := by
  apply Num.to_nat_inj.mp; rw [karatsubaSplit_threeMuls_exactEval, Num.mul_to_nat]

/-- `CommRing` algebraic Karatsuba bridge via `PaperLib.Int.karatsuba_mul`. -/
theorem karatsubaSplitStep_cast_commRing {R : Type*} [CommRing R] (k : ℕ) (x y : Num) :
    let a := numSplit k x; let b := numSplit k y
    ((karatsubaSplitStep k x y : ℕ) : R) = (a.1 : R) * (b.1 : R) +
      (2 : R) ^ k * (((a.1 : R) + (a.2 : R)) * ((b.1 : R) + (b.2 : R)) -
        (a.1 : R) * (b.1 : R) - (a.2 : R) * (b.2 : R)) +
      ((2 : R) ^ k) ^ 2 * ((a.2 : R) * (b.2 : R)) := by
  dsimp only; rw [karatsubaSplit_threeMuls_exactEval]
  have hx : (x : R) = (numSplit k x).1 + (2 : R) ^ k * (numSplit k x).2 := by
    have hR := congrArg (Nat.cast (R := R)) (numSplit_reconstruct_nat k x)
    push_cast at hR; simpa [Num.cast_to_nat] using hR.symm
  have hy : (y : R) = (numSplit k y).1 + (2 : R) ^ k * (numSplit k y).2 := by
    have hR := congrArg (Nat.cast (R := R)) (numSplit_reconstruct_nat k y)
    push_cast at hR; simpa [Num.cast_to_nat] using hR.symm
  push_cast; rw [hx, hy]; exact PaperLib.Int.karatsuba_mul ((2 : R) ^ k) _ _ _ _

/-- Bit-width bound `W(k) = 2 ^ k + 2` maintained at recursion level `k`. -/
def karatsubaWidth (k : ℕ) : ℕ := 2 ^ k + 2

/-- Definitional equation for `karatsubaWidth`. -/
@[simp] theorem karatsubaWidth_apply (k : ℕ) : karatsubaWidth k = 2 ^ k + 2 := by rfl

private theorem posNum_lt_two_pow_natSize (p : PosNum) : (p : ℕ) < 2 ^ p.natSize := by
  rw [← PaperLib.PosNum.log_add_one_eq_natSize]; exact PaperLib.PosNum.lt_two_pow_log_succ p

/-- Width preservation theorem: splitting `x, y < 2 ^ (2 ^ (k + 1) + 2)` at `s = 2 ^ k + 1`
keeps all six subproblem operands `a0, a1, b0, b1, a0 + a1, b0 + b1` strictly `< 2 ^ (2 ^ k +
  2)`. -/
theorem karatsuba_subproblems_lt (k : ℕ) {x y : Num}
    (hx : (x : ℕ) < 2 ^ karatsubaWidth (k + 1))
    (hy : (y : ℕ) < 2 ^ karatsubaWidth (k + 1)) :
    let s := 2 ^ k + 1
    let a := numSplit s x
    let b := numSplit s y
    (a.1 : ℕ) < 2 ^ karatsubaWidth k ∧ (a.2 : ℕ) < 2 ^ karatsubaWidth k ∧
      (b.1 : ℕ) < 2 ^ karatsubaWidth k ∧ (b.2 : ℕ) < 2 ^ karatsubaWidth k ∧
      ((a.1 + a.2 : Num) : ℕ) < 2 ^ karatsubaWidth k ∧
      ((b.1 + b.2 : Num) : ℕ) < 2 ^ karatsubaWidth k := by
  dsimp only; set s := 2 ^ k + 1
  have hW : karatsubaWidth (k + 1) = s + s := by
    simp only [karatsubaWidth_apply, s, pow_succ']; ring
  have hW' : karatsubaWidth k = s + 1 := by simp only [karatsubaWidth_apply, s]
  have ha0 := numSplit_fst_lt s x; have hb0 := numSplit_fst_lt s y
  have ha1 := numSplit_snd_lt_of_lt_pow (hW ▸ hx)
  have hb1 := numSplit_snd_lt_of_lt_pow (hW ▸ hy)
  have h2pow : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self s)
  have hpow_succ : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := by
    calc 2 ^ s + 2 ^ s = 2 ^ s * 2 := by ring
      _ = 2 ^ (s + 1) := (pow_succ 2 s).symm
  rw [hW', Num.add_to_nat, Num.add_to_nat]
  exact ⟨lt_trans ha0 h2pow, lt_trans ha1 h2pow, lt_trans hb0 h2pow, lt_trans hb1 h2pow,
    lt_of_lt_of_eq (Nat.add_lt_add ha0 ha1) hpow_succ,
    lt_of_lt_of_eq (Nat.add_lt_add hb0 hb1) hpow_succ⟩

/-- Equivalent `natSize` width invariant for `karatsubaMul`. -/
theorem karatsuba_subproblems_natSize_le (k : ℕ) {x y : Num}
    (hx : x.natSize ≤ karatsubaWidth (k + 1)) (hy : y.natSize ≤ karatsubaWidth (k + 1)) :
    let s := 2 ^ k + 1
    let a := numSplit s x
    let b := numSplit s y
    a.1.natSize ≤ karatsubaWidth k ∧ a.2.natSize ≤ karatsubaWidth k ∧
      b.1.natSize ≤ karatsubaWidth k ∧ b.2.natSize ≤ karatsubaWidth k ∧
      (a.1 + a.2).natSize ≤ karatsubaWidth k ∧ (b.1 + b.2).natSize ≤ karatsubaWidth k := by
  have hx' : (x : ℕ) < 2 ^ karatsubaWidth (k + 1) := by
    rw [← Nat.size_le, ← Num.natSize_to_nat]; exact hx
  have hy' : (y : ℕ) < 2 ^ karatsubaWidth (k + 1) := by
    rw [← Nat.size_le, ← Num.natSize_to_nat]; exact hy
  have hsub := karatsuba_subproblems_lt k hx' hy'
  dsimp only at hsub ⊢; simp only [Num.natSize_to_nat, Nat.size_le]; exact hsub

/-- Full recursive binary Karatsuba multiplier on `Num`, splitting at `2 ^ k + 1`. -/
def karatsubaMul : ℕ → Num → Num → Num
  | 0, x, y => x * y
  | k + 1, x, y =>
    let s := 2 ^ k + 1
    let a := numSplit s x
    let b := numSplit s y
    let p0 := karatsubaMul k a.1 b.1
    let p1 := karatsubaMul k a.2 b.2
    let p2 := karatsubaMul k (a.1 + a.2) (b.1 + b.2)
    p0 + ((p2 - (p0 + p1)) <<< s) + (p1 <<< (2 * s))

/-- Base case `k = 0` for `karatsubaMul`. -/
theorem karatsubaMul_zero (x y : Num) : karatsubaMul 0 x y = x * y := by rfl

/-- Recursive step `k + 1` for `karatsubaMul`. -/
theorem karatsubaMul_succ (k : ℕ) (x y : Num) :
    karatsubaMul (k + 1) x y =
      let s := 2 ^ k + 1
      let a := numSplit s x
      let b := numSplit s y
      let p0 := karatsubaMul k a.1 b.1
      let p1 := karatsubaMul k a.2 b.2
      let p2 := karatsubaMul k (a.1 + a.2) (b.1 + b.2)
      p0 + numShiftLeft (p2 - (p0 + p1)) s + numShiftLeft p1 (2 * s) := by rfl

/-- Unconditional correctness of `karatsubaMul k x y = x * y`. -/
@[simp] theorem karatsubaMul_eq_mul (k : ℕ) (x y : Num) : karatsubaMul k x y = x * y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [karatsubaMul, ih]; exact karatsubaSplitStep_eq_mul (2 ^ k + 1) x y

/-- Exact base-case operation count (`3 × 3 = 9` 1-bit scalar steps for `W(0) = 3`-bit words). -/
def karatsubaBaseOps : ℕ := 9

/-- Definitional equation `karatsubaBaseOps = 9`. -/
theorem karatsubaBaseOps_def : karatsubaBaseOps = 9 := by rfl

/-- Linear combination factor `c₁ = 8` for `2 ^ k`-bit slice additions, subtractions, and shifts. -/
def karatsubaLinearFactor : ℕ := 8

/-- Definitional equation `karatsubaLinearFactor = 8`. -/
theorem karatsubaLinearFactor_def : karatsubaLinearFactor = 8 := by rfl

/-- Exact recurrence `T(0) = 9`, `T(k + 1) = 3 * T(k) + 8 * 2 ^ k` for Karatsuba work. -/
def karatsubaLevelCost : ℕ → ℕ
  | 0 => karatsubaBaseOps
  | k + 1 => 3 * karatsubaLevelCost k + karatsubaLinearFactor * 2 ^ k

/-- Base-case cost `karatsubaLevelCost 0 = 9`. -/
@[simp] theorem karatsubaLevelCost_zero : karatsubaLevelCost 0 = 9 := by rfl

/-- Exact recurrence equation `T(k + 1) = 3 * T(k) + 8 * 2 ^ k`. -/
@[simp] theorem karatsubaLevelCost_succ (k : ℕ) :
    karatsubaLevelCost (k + 1) = 3 * karatsubaLevelCost k + 8 * 2 ^ k := by rfl

/-- Exact telescoping closed-form identity `T(k) + 8 * 2 ^ k = 17 * 3 ^ k`. -/
theorem karatsubaLevelCost_telescoping (k : ℕ) :
    karatsubaLevelCost k + 8 * 2 ^ k = 17 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [karatsubaLevelCost_succ, pow_succ', pow_succ']; linarith

/-- Closed-form inequality `T(k) ≤ (c₀ + c₁) * 3 ^ k = 17 * 3 ^ k`. -/
theorem karatsubaLevelCost_le (k : ℕ) : karatsubaLevelCost k ≤ 17 * 3 ^ k := by
  have h := karatsubaLevelCost_telescoping k; omega

/-- Instrumented Karatsuba multiplier returning `(x * y, opCount)`. -/
def karatsubaMulWithOps : ℕ → Num → Num → Num × ℕ
  | 0, x, y => (x * y, karatsubaBaseOps)
  | k + 1, x, y =>
    let s := 2 ^ k + 1; let a := numSplit s x; let b := numSplit s y
    let r0 := karatsubaMulWithOps k a.1 b.1
    let r1 := karatsubaMulWithOps k a.2 b.2
    let r2 := karatsubaMulWithOps k (a.1 + a.2) (b.1 + b.2)
    (r0.1 + ((r2.1 - (r0.1 + r1.1)) <<< s) + (r1.1 <<< (2 * s)),
      r0.2 + r1.2 + r2.2 + karatsubaLinearFactor * 2 ^ k)

/-- Base case `k = 0` for `karatsubaMulWithOps`. -/
theorem karatsubaMulWithOps_zero (x y : Num) :
    karatsubaMulWithOps 0 x y = (x * y, karatsubaBaseOps) := by rfl

/-- Recursive step `k + 1` for `karatsubaMulWithOps`. -/
theorem karatsubaMulWithOps_succ (k : ℕ) (x y : Num) :
    karatsubaMulWithOps (k + 1) x y =
      let s := 2 ^ k + 1; let a := numSplit s x; let b := numSplit s y
      let r0 := karatsubaMulWithOps k a.1 b.1
      let r1 := karatsubaMulWithOps k a.2 b.2
      let r2 := karatsubaMulWithOps k (a.1 + a.2) (b.1 + b.2)
      (r0.1 + numShiftLeft (r2.1 - (r0.1 + r1.1)) s + numShiftLeft r1.1 (2 * s),
        r0.2 + r1.2 + r2.2 + karatsubaLinearFactor * 2 ^ k) := by rfl

/-- First component of `karatsubaMulWithOps` agrees with `karatsubaMul`. -/
@[simp] theorem karatsubaMulWithOps_fst (k : ℕ) (x y : Num) :
    (karatsubaMulWithOps k x y).1 = karatsubaMul k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [karatsubaMulWithOps, karatsubaMul, ih]

/-- First component of `karatsubaMulWithOps` equals `x * y`. -/
theorem karatsubaMulWithOps_eq_mul (k : ℕ) (x y : Num) :
    (karatsubaMulWithOps k x y).1 = x * y := by
  rw [karatsubaMulWithOps_fst, karatsubaMul_eq_mul]

/-- Second component of `karatsubaMulWithOps` equals `karatsubaLevelCost k`. -/
@[simp] theorem karatsubaMulWithOps_snd (k : ℕ) (x y : Num) :
    (karatsubaMulWithOps k x y).2 = karatsubaLevelCost k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [karatsubaMulWithOps, karatsubaLevelCost, ih, karatsubaLinearFactor]; ring

/-- Scalar base-multiplication count in `karatsubaMulWithOps k` equals `3 ^ k`. -/
def karatsubaScalarMults : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * karatsubaScalarMults k

/-- Base case `karatsubaScalarMults 0 = 1`. -/
theorem karatsubaScalarMults_zero : karatsubaScalarMults 0 = 1 := by rfl

/-- Recursive step `karatsubaScalarMults (k + 1) = 3 * karatsubaScalarMults k`. -/
theorem karatsubaScalarMults_succ (k : ℕ) :
    karatsubaScalarMults (k + 1) = 3 * karatsubaScalarMults k := by rfl

/-- Closed form `karatsubaScalarMults k = 3 ^ k`. -/
@[simp] theorem karatsubaScalarMults_eq_pow (k : ℕ) : karatsubaScalarMults k = 3 ^ k := by
  induction k with | zero => rfl | succ k ih => simp only [karatsubaScalarMults, ih, pow_succ']

/-- Minimal Karatsuba recursion depth `k` satisfying `m ≤ karatsubaWidth k = 2 ^ k + 2`. -/
def karatsubaLevel (m : ℕ) : ℕ := Nat.clog 2 (m - 2)

/-- Unapplied definitional equation for `karatsubaLevel`. -/
theorem karatsubaLevel_def : karatsubaLevel = fun m ↦ Nat.clog 2 (m - 2) := by rfl

/-- Width sufficiency: `m ≤ karatsubaWidth (karatsubaLevel m)` for every `m : ℕ`. -/
theorem le_karatsubaWidth_karatsubaLevel (m : ℕ) : m ≤ karatsubaWidth (karatsubaLevel m) := by
  have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (m - 2)
  change m - 2 ≤ 2 ^ karatsubaLevel m at hclog; rw [karatsubaWidth_apply]; omega

/-- Monotonicity of `karatsubaLevel`. -/
theorem karatsubaLevel_mono : Monotone karatsubaLevel := by
  intro m n hmn; exact Nat.clog_mono_right 2 (Nat.sub_le_sub_right hmn 2)

/-- Total Karatsuba operation count for multiplying `x, y : Num` at depth
`karatsubaLevel (max x.natSize y.natSize)`. -/
def karatsubaMulOps (x y : Num) : ℕ :=
  (karatsubaMulWithOps (karatsubaLevel (max x.natSize y.natSize)) x y).2

/-- Unapplied definitional equation for `karatsubaMulOps`. -/
theorem karatsubaMulOps_def :
    karatsubaMulOps = fun x y ↦
      (karatsubaMulWithOps (karatsubaLevel (max x.natSize y.natSize)) x y).2 := by rfl

/-- Closed expression for `karatsubaMulOps x y`. -/
@[simp] theorem karatsubaMulOps_eq (x y : Num) :
    karatsubaMulOps x y = karatsubaLevelCost (karatsubaLevel (max x.natSize y.natSize)) :=
  karatsubaMulWithOps_snd _ x y

/-- Adaptive Karatsuba maintains the width invariant and returns `x * y`. -/
theorem karatsubaMul_adaptive_spec (x y : Num) :
    let k := karatsubaLevel (max x.natSize y.natSize)
    (karatsubaMulWithOps k x y).1 = x * y ∧
      x.natSize ≤ karatsubaWidth k ∧ y.natSize ≤ karatsubaWidth k := by
  have hm := le_karatsubaWidth_karatsubaLevel (max x.natSize y.natSize)
  refine ⟨karatsubaMulWithOps_eq_mul _ x y, le_trans (le_max_left _ _) hm,
    le_trans (le_max_right _ _) hm⟩

/-- `PosNum` operands satisfy the adaptive Karatsuba power-of-two width bound. -/
theorem posNum_karatsubaWidth_bound (p : PosNum) :
    (p : ℕ) < 2 ^ karatsubaWidth (karatsubaLevel p.natSize) :=
  lt_of_lt_of_le (posNum_lt_two_pow_natSize p)
    (Nat.pow_le_pow_right (by norm_num) (le_karatsubaWidth_karatsubaLevel p.natSize))

private theorem two_pow_karatsubaLevel_le {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    2 ^ karatsubaLevel m ≤ 2 * n := by
  by_cases hm : m ≤ 3
  · rw [show karatsubaLevel m = 0 from Nat.clog_of_right_le_one (by omega) 2, pow_zero]; omega
  · have hm1 : 1 < m - 2 := by omega
    have hpos : 0 < karatsubaLevel m := Nat.clog_pos (by norm_num) hm1
    have hpred : 2 ^ (karatsubaLevel m).pred < m - 2 := Nat.pow_pred_clog_lt_self 2 hm1
    have hpow : 2 ^ karatsubaLevel m = 2 * 2 ^ (karatsubaLevel m).pred := by
      have hsucc : (karatsubaLevel m).pred + 1 = karatsubaLevel m := Nat.succ_pred_eq_of_pos hpos
      conv_lhs => rw [← hsucc, pow_succ']
    omega

/-- Explicit `O(n^{\log_2 3})` asymptotic bound with constructive constant `C = 51`. -/
theorem karatsubaMulOps_le_const_mul_rpow (n : ℕ) (hn : 1 ≤ n) (x y : Num)
    (hx : x.natSize ≤ n) (hy : y.natSize ≤ n) :
    (karatsubaMulOps x y : ℝ) ≤ 51 * (n : ℝ) ^ Real.logb 2 3 := by
  set k := karatsubaLevel (max x.natSize y.natSize)
  have hcost : (karatsubaMulOps x y : ℝ) ≤ 17 * (3 : ℝ) ^ k := by
    rw [karatsubaMulOps_eq]; exact_mod_cast karatsubaLevelCost_le k
  have h2powReal : (2 : ℝ) ^ k ≤ 2 * (n : ℝ) := by
    exact_mod_cast two_pow_karatsubaLevel_le hn (max_le hx hy)
  have he_nonneg : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hrpow23 : (2 : ℝ) ^ Real.logb 2 3 = 3 := by apply Real.rpow_logb <;> norm_num
  have h3pow : (3 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 3 := by
    calc (3 : ℝ) ^ k = (3 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 3 k).symm
      _ = ((2 : ℝ) ^ Real.logb 2 3) ^ (k : ℝ) := by rw [hrpow23]
      _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 3) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ = ((2 : ℝ) ^ k) ^ Real.logb 2 3 := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hrpow_mono : ((2 : ℝ) ^ k) ^ Real.logb 2 3 ≤ (2 * (n : ℝ)) ^ Real.logb 2 3 :=
    Real.rpow_le_rpow (by positivity) h2powReal he_nonneg
  have hrpow_mul : (2 * (n : ℝ)) ^ Real.logb 2 3 = 3 * (n : ℝ) ^ Real.logb 2 3 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), hrpow23]
  calc (karatsubaMulOps x y : ℝ) ≤ 17 * (3 : ℝ) ^ k := hcost
    _ = 17 * ((2 : ℝ) ^ k) ^ Real.logb 2 3 := by rw [h3pow]
    _ ≤ 17 * (2 * (n : ℝ)) ^ Real.logb 2 3 := by gcongr
    _ = 51 * (n : ℝ) ^ Real.logb 2 3 := by rw [hrpow_mul]; ring

/-- Genuine existential `O(n^{\log_2 3})` asymptotic bound for `karatsubaMulOps`. -/
theorem karatsubaMulOps_asymptotic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (x y : Num), x.natSize ≤ n → y.natSize ≤ n →
      (karatsubaMulOps x y : ℝ) ≤ C * (n : ℝ) ^ Real.logb 2 3 :=
  ⟨51, by norm_num, fun n hn x y hx hy ↦ karatsubaMulOps_le_const_mul_rpow n hn x y hx hy⟩

/-- Positive computational witnesses on `PosNum` and `Num` for splitting and Karatsuba. -/
private theorem karatsuba_posNum_num_witnesses :
    numSplit 2 (Num.ofNat' 13) = (1, Num.ofNat' 3) ∧
      karatsubaSplitStep 2 (Num.ofNat' 13) (Num.ofNat' 11) = Num.ofNat' 143 ∧
      karatsubaMul 2 (Num.ofNat' 45) (Num.ofNat' 53) = Num.ofNat' 2385 ∧
      karatsubaMul 2 (Num.pos (PosNum.ofNat 13)) (Num.pos (PosNum.ofNat 11)) =
        Num.pos (PosNum.ofNat 13 * PosNum.ofNat 11) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [karatsubaSplitStep_eq_mul]; decide
  · rw [karatsubaMul_eq_mul]; decide
  · rw [karatsubaMul_eq_mul]; rfl

/-- Negative non-clamping and width-invariant sharpness witnesses. -/
private theorem karatsuba_sharpness_witnesses :
    (let a := numSplit 2 (Num.ofNat' 12); let b := numSplit 2 (Num.ofNat' 13)
     a.1 * b.1 + a.2 * b.2 = Num.ofNat' 9 ∧ (a.1 + a.2) * (b.1 + b.2) = Num.ofNat' 12 ∧
       (a.1 * b.1 + a.2 * b.2) - (a.1 + a.2) * (b.1 + b.2) = 0 ∧
       (a.1 + a.2) * (b.1 + b.2) - (a.1 * b.1 + a.2 * b.2) = Num.ofNat' 3) ∧
      (let a := numSplit 2 (Num.ofNat' 31)
       ((Num.ofNat' 31 : Num) : ℕ) = 31 ∧ 2 ^ karatsubaWidth 1 ≤ ((Num.ofNat' 31 : Num) : ℕ) ∧
         2 ^ karatsubaWidth 0 ≤ ((a.1 + a.2 : Num) : ℕ)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- Separation witness comparing Karatsuba `O(n^{\log_2 3})` against quadratic `n^2` at
`n = 1026` (`x = y = numPow2 1025`), where `karatsubaMulOps x y = 995641 < 1052676 = n^2`. -/
private theorem karatsuba_beats_naive_quadratic_witness :
    let x : Num := numPow2 1025
    x.natSize = 1026 ∧ karatsubaMulOps x x = 995641 ∧
      x.natSize ^ 2 = 1052676 ∧ karatsubaMulOps x x < x.natSize ^ 2 := by
  dsimp only; set x : Num := numPow2 1025
  have hsize : x.natSize = 1026 := by rw [Num.natSize_to_nat, numPow2_to_nat 1025, Nat.size_pow]
  have hlevel : karatsubaLevel (max x.natSize x.natSize) = 10 := by
    rw [hsize, max_self, karatsubaLevel_def]; dsimp only
    rw [show (1026 - 2 : ℕ) = 2 ^ 10 by norm_num, Nat.clog_pow _ _ (by norm_num : 1 < 2)]
  have hcost10 : karatsubaLevelCost 10 = 995641 := by
    have htel := karatsubaLevelCost_telescoping 10
    have h8 : 8 * 2 ^ 10 = (8192 : ℕ) := by norm_num
    have h17 : 17 * 3 ^ 10 = (1003833 : ℕ) := by norm_num
    linarith
  have hops : karatsubaMulOps x x = 995641 := by rw [karatsubaMulOps_eq, hlevel, hcost10]
  have hsq : x.natSize ^ 2 = 1052676 := by rw [hsize]; norm_num
  exact ⟨hsize, hops, hsq, by omega⟩

end PaperLib.Data.Num.ZeckendorfBalancedTernary

end
