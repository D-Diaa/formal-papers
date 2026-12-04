module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meet-in-the-Middle Subset-Sum Decompositions and Kronecker Substitution

This module develops reusable additive-combinatorial and algorithmic foundations for exact
subset-sum decompositions under standard Lean axioms:

1. **Masked subset sums and partition decompositions**: for any additive commutative monoid `G`
   and Boolean mask `P : Fin n → Bool`, `PaperLib.AdditiveCombinatorics.maskedSubsetSums` and
   `PaperLib.AdditiveCombinatorics.allSubsetSums` enumerate masked and unrestricted subset sums.
   Over an additive commutative group, complementary masks split every subset sum so that target
   membership reduces to nonempty intersection `(b - S_{¬P}) ∩ S_P ≠ ∅`, with worst-case list-size
   sum `2 ^ k + 2 ^ (n - k)` minimized precisely at the balanced split `k ∈ {n / 2, (n + 1) / 2}`.
2. **Ascending two-pointer list intersection**: `PaperLib.AdditiveCombinatorics.twoPointerMatch`
   decides whether two ascending sorted lists share an element in at most `|xs| + |ys|`
   comparisons (`PaperLib.AdditiveCombinatorics.twoPointerSteps`).
3. **Powers-of-two injectivity and Kronecker substitution**: geometric weights `2 ^ i` realize
   the maximal cardinality `2 ^ n` within `(-2 ^ n, 2 ^ n)`, signed subset-sum instances reduce
   bijectively to nonnegative instances via `PaperLib.AdditiveCombinatorics.negPartSum`, and
   evaluating `∏ i, (1 + B ^ c_i)` at any radix `B > 2 ^ n` encodes subset-sum multiplicities in
   its base-`B` digits (`PaperLib.AdditiveCombinatorics.kronecker_digit_eq_card`). We also prove
   carry-free bit extraction for packed radix-`2 ^ W` words
   (`PaperLib.AdditiveCombinatorics.testBit_bitSlotSum`).

## Main definitions

* `PaperLib.AdditiveCombinatorics.subsetDot`
* `PaperLib.AdditiveCombinatorics.maskedSubsetSums`
* `PaperLib.AdditiveCombinatorics.allSubsetSums`
* `PaperLib.AdditiveCombinatorics.twoPointerMatch`
* `PaperLib.AdditiveCombinatorics.twoPointerSteps`
* `PaperLib.AdditiveCombinatorics.powTwoVec`
* `PaperLib.AdditiveCombinatorics.negPartSum`
* `PaperLib.AdditiveCombinatorics.kroneckerEval`
* `PaperLib.AdditiveCombinatorics.bitSlotSum`

## Main results

* `PaperLib.AdditiveCombinatorics.mem_allSubsetSums_iff_inter_nonempty`
* `PaperLib.AdditiveCombinatorics.two_pow_balanced_split_le`
* `PaperLib.AdditiveCombinatorics.two_pow_balanced_split_eq_iff`
* `PaperLib.AdditiveCombinatorics.twoPointerMatch_eq_true_iff`
* `PaperLib.AdditiveCombinatorics.twoPointerSteps_le_add_length`
* `PaperLib.AdditiveCombinatorics.card_allSubsetSums_powTwoVec`
* `PaperLib.AdditiveCombinatorics.exists_subsetDot_eq_iff_natAbs`
* `PaperLib.AdditiveCombinatorics.kronecker_digit_eq_card`
* `PaperLib.AdditiveCombinatorics.testBit_bitSlotSum`

## References

* Ellis Horowitz and Sartaj Sahni, "Computing partitions with applications to the knapsack
  problem," *Journal of the ACM* **21** (1974), no. 2, 277–292, `doi:10.1145/321812.321823`.
* Gerhard J. Woeginger, "Exact algorithms for NP-hard problems: A survey," in *Combinatorial
  Optimization — Eureka, You Shrink!*, Lecture Notes in Computer Science **2570**, Springer
  (2003), 185–207, `doi:10.1007/3-540-36478-1_17`.
* Adi Shamir, "Factoring numbers in `O(log n)` arithmetic steps," *Information Processing Letters*
  **8** (1979), no. 1, 28–31, `doi:10.1016/0020-0190(79)90087-5`.
-/

public section

namespace PaperLib

namespace AdditiveCombinatorics

open Finset

/-! ### Masked and full subset sums -/

/-- Subset sum of an indexed tuple `a : Fin n → G` selected by a Boolean indicator vector
`x : Fin n → Bool`. -/
def subsetDot {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin n → G) (x : Fin n → Bool) : G :=
  ∑ i : Fin n, if x i then a i else 0

/-- The identically false indicator vector has subset sum `0`. -/
@[simp]
theorem subsetDot_zero {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin n → G) :
    subsetDot a (fun _ ↦ false) = 0 := by
  simp [subsetDot]

/-- On an empty index type `Fin 0`, every subset sum vanishes. -/
@[simp]
theorem subsetDot_empty {G : Type*} [AddCommMonoid G] (a : Fin 0 → G) (x : Fin 0 → Bool) :
    subsetDot a x = 0 := by
  simp [subsetDot]

/-- Peeling off coordinate `0` splits `subsetDot` into head and `Fin.tail`. -/
theorem subsetDot_succ {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin (n + 1) → G)
    (x : Fin (n + 1) → Bool) :
    subsetDot a x = (if x 0 then a 0 else 0) + subsetDot (Fin.tail a) (Fin.tail x) := by
  rw [subsetDot, subsetDot, Fin.sum_univ_succ]
  rfl

/-- Peeling off the final coordinate splits `subsetDot` on `Fin.snoc a w`. -/
theorem subsetDot_snoc {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin n → G) (w : G)
    (x : Fin (n + 1) → Bool) :
    subsetDot (Fin.snoc a w) x =
      subsetDot a (fun i ↦ x i.castSucc) + if x (Fin.last n) then w else 0 := by
  simp [subsetDot, Fin.sum_univ_castSucc]

/-- Peeling off the final coordinate splits `subsetDot` on `Fin (n + 1)`. -/
theorem subsetDot_castSucc {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin (n + 1) → G)
    (x : Fin (n + 1) → Bool) :
    subsetDot a x =
      subsetDot (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ x i.castSucc) +
        if x (Fin.last n) then a (Fin.last n) else 0 := by
  simp [subsetDot, Fin.sum_univ_castSucc]

/-- Combining two indicator vectors supported on complementary regions of `P` adds their subset
sums. -/
theorem subsetDot_ite_mask {G : Type*} [AddCommMonoid G] {n : ℕ} (P : Fin n → Bool)
    (a : Fin n → G) {xPos xNeg : Fin n → Bool}
    (hPos : ∀ i, P i = false → xPos i = false)
    (hNeg : ∀ i, P i = true → xNeg i = false) :
    subsetDot a (fun i ↦ if P i then xPos i else xNeg i) =
      subsetDot a xPos + subsetDot a xNeg := by
  simp only [subsetDot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hP : P i = true
  · have h0 : xNeg i = false := hNeg i hP
    simp [hP, h0]
  · simp only [Bool.not_eq_true] at hP
    have h0 : xPos i = false := hPos i hP
    simp [hP, h0]

/-- Setting an unselected coordinate `idx` (`x idx = false`) to `true` adds `a idx` to `subsetDot`.
-/
theorem subsetDot_update_true {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin n → G)
    {x : Fin n → Bool} {idx : Fin n} (hx : x idx = false) :
    subsetDot a (Function.update x idx true) = subsetDot a x + a idx := by
  simp only [subsetDot]
  rw [← Finset.sum_erase_add univ (fun i ↦ if Function.update x idx true i then a i else 0)
      (mem_univ idx),
    ← Finset.sum_erase_add univ (fun i ↦ if x i then a i else 0) (mem_univ idx)]
  have hsum_eq :
      (∑ i ∈ univ.erase idx, if Function.update x idx true i then a i else 0) =
        ∑ i ∈ univ.erase idx, if x i then a i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ idx := (mem_erase.mp hi).1
    simp [hne]
  rw [hsum_eq]
  simp only [Function.update_self, ↓reduceIte, hx, Bool.false_eq_true, add_zero]

/-- Clearing a selected coordinate `idx` (`x idx = true`) decomposes `subsetDot a x` as
`subsetDot a (Function.update x idx false) + a idx`. -/
theorem subsetDot_eq_update_false_add {G : Type*} [AddCommMonoid G] {n : ℕ} (a : Fin n → G)
    {x : Fin n → Bool} {idx : Fin n} (hx : x idx = true) :
    subsetDot a x = subsetDot a (Function.update x idx false) + a idx := by
  have hup : x = Function.update (Function.update x idx false) idx true := by
    ext i
    by_cases h : i = idx
    · subst h
      simp [hx]
    · simp [h]
  conv_lhs => rw [hup]
  exact subsetDot_update_true a (by simp)

/-- For nonnegative integer weights `c : Fin n → ℕ`, every subset sum is at most `∑ i, c i`. -/
theorem subsetDot_nat_le_sum {n : ℕ} (c : Fin n → ℕ) (x : Fin n → Bool) :
    subsetDot c x ≤ ∑ i : Fin n, c i := by
  simp only [subsetDot]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases x i <;> simp

private theorem subsetDot_split_mask {G : Type*} [AddCommMonoid G] {n : ℕ} (P : Fin n → Bool)
    (a : Fin n → G) (x : Fin n → Bool) :
    subsetDot a x =
      subsetDot a (fun i ↦ x i && P i) + subsetDot a (fun i ↦ x i && !P i) := by
  simp only [subsetDot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = true <;> by_cases hPi : P i = true <;> simp [hxi, hPi]

/-- Finite set of subset sums of `a : Fin n → G` over indicator vectors supported inside the
coordinates where `P i = true`. -/
def maskedSubsetSums {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    (P : Fin n → Bool) (a : Fin n → G) : Finset G :=
  (Finset.univ.filter fun x : Fin n → Bool ↦ ∀ i, P i = false → x i = false).image (subsetDot a)

/-- Finite set of all `2 ^ n` subset sums of `a : Fin n → G`. -/
def allSubsetSums {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    (a : Fin n → G) : Finset G :=
  Finset.univ.image (subsetDot a)

/-- Membership in `allSubsetSums a` characterizes existence of a 0–1 selection vector with dot
product `b`. -/
theorem mem_allSubsetSums_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    {a : Fin n → G} {b : G} :
    b ∈ allSubsetSums a ↔ ∃ x : Fin n → Bool, subsetDot a x = b := by
  simp [allSubsetSums]

/-- Membership in `maskedSubsetSums P a` characterizes existence of a 0–1 selection vector
vanishing outside `P` with dot product `s`. -/
theorem mem_maskedSubsetSums_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    {P : Fin n → Bool} {a : Fin n → G} {s : G} :
    s ∈ maskedSubsetSums P a ↔
      ∃ x : Fin n → Bool, (∀ i, P i = false → x i = false) ∧ subsetDot a x = s := by
  simp [maskedSubsetSums]

/-- The number of distinct masked subset sums is at most `2 ^ #{i | P i = true}`. -/
theorem card_maskedSubsetSums_le {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    (P : Fin n → Bool) (a : Fin n → G) :
    #(maskedSubsetSums P a) ≤ 2 ^ #{i : Fin n | P i = true} := by
  classical
  refine card_image_le.trans ?_
  let S : Finset (Fin n) := {i : Fin n | P i = true}
  let T : Finset (Fin n → Bool) := {x : Fin n → Bool | ∀ i, P i = false → x i = false}
  let φ : T → (S → Bool) := fun x i ↦ x.1 i.1
  have hφ : Function.Injective φ := by
    intro x y hxy
    ext i
    by_cases hP : P i = true
    · exact congrFun hxy ⟨i, by simpa [S] using hP⟩
    · simp only [Bool.not_eq_true] at hP
      have hx0 : x.1 i = false := (mem_filter.mp x.2).2 i hP
      have hy0 : y.1 i = false := (mem_filter.mp y.2).2 i hP
      rw [hx0, hy0]
  have hcard := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact hcard

/-- The number of distinct subset sums of `n` elements is at most `2 ^ n`. -/
theorem card_allSubsetSums_le {G : Type*} [AddCommMonoid G] [DecidableEq G] {n : ℕ}
    (a : Fin n → G) :
    #(allSubsetSums a) ≤ 2 ^ n := by
  refine card_image_le.trans ?_
  simp

/-- Appending an element `w` reduces target membership `b ∈ allSubsetSums (Fin.snoc a w)` to the
two subproblems `b - w ∈ allSubsetSums a` and `b ∈ allSubsetSums a`. -/
theorem mem_allSubsetSums_snoc_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (a : Fin n → G) (w b : G) :
    b ∈ allSubsetSums (Fin.snoc a w) ↔ b - w ∈ allSubsetSums a ∨ b ∈ allSubsetSums a := by
  simp only [mem_allSubsetSums_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [subsetDot_snoc]
    rcases hx : x (Fin.last n)
    · exact Or.inr ⟨fun i ↦ x i.castSucc, by simp⟩
    · exact Or.inl ⟨fun i ↦ x i.castSucc, by simp⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · refine ⟨Fin.snoc y true, ?_⟩
      rw [subsetDot_snoc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hy]
    · refine ⟨Fin.snoc y false, ?_⟩
      rw [subsetDot_snoc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hy]

/-- **Meet-in-the-middle partition criterion**: for any Boolean mask `P : Fin n → Bool`, `b` is a
subset sum of `a` if and only if `(b - S_{¬P}) ∩ S_P` is nonempty. -/
theorem mem_allSubsetSums_iff_inter_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (P : Fin n → Bool) (a : Fin n → G) (b : G) :
    b ∈ allSubsetSums a ↔
      (((maskedSubsetSums (fun i ↦ !P i) a).image (b - ·)) ∩ maskedSubsetSums P a).Nonempty := by
  constructor
  · rw [mem_allSubsetSums_iff]
    rintro ⟨x, rfl⟩
    refine ⟨subsetDot a (fun i ↦ x i && P i), mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_image]
      refine ⟨subsetDot a (fun i ↦ x i && !P i), ?_, ?_⟩
      · rw [mem_maskedSubsetSums_iff]
        refine ⟨fun i ↦ x i && !P i, fun i hi ↦ ?_, rfl⟩
        rcases hPi : P i <;> simp_all
      · rw [subsetDot_split_mask P a x]
        abel
    · rw [mem_maskedSubsetSums_iff]
      refine ⟨fun i ↦ x i && P i, fun i hi ↦ by simp [hi], rfl⟩
  · rintro ⟨z, hz⟩
    rw [mem_inter, mem_image] at hz
    rcases hz with ⟨⟨sNeg, hsNeg, hsub⟩, hsPos⟩
    rw [mem_maskedSubsetSums_iff] at hsNeg hsPos
    rcases hsNeg with ⟨xNeg, hxNeg, rfl⟩
    rcases hsPos with ⟨xPos, hxPos, rfl⟩
    rw [mem_allSubsetSums_iff]
    refine ⟨fun i ↦ if P i then xPos i else xNeg i, ?_⟩
    have hNeg' : ∀ i, P i = true → xNeg i = false := fun i hP ↦ hxNeg i (by simp [hP])
    rw [subsetDot_ite_mask P a hxPos hNeg', ← hsub]
    abel

/-! ### Convex optimality of the balanced half-split -/

private theorem two_pow_pair_step {a b : ℕ} (hab : a + 2 ≤ b) :
    2 ^ (a + 1) + 2 ^ (b - 1) < 2 ^ a + 2 ^ b := by
  have hlt : 2 ^ a < 2 ^ (b - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [show b = b - 1 + 1 by omega, pow_succ']
  have ha : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
  omega

/-- Among all complementary splits `k + (n - k) = n`, the worst-case subset-sum list-size sum
`2 ^ k + 2 ^ (n - k)` is bounded below by the balanced split `2 ^ (n / 2) + 2 ^ ((n + 1) / 2)`. -/
theorem two_pow_balanced_split_le {n k : ℕ} (hk : k ≤ n) :
    2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ k + 2 ^ (n - k) := by
  by_cases hlow : k ≤ n / 2
  · obtain ⟨d, rfl⟩ : ∃ d, k = n / 2 - d := ⟨n / 2 - k, by omega⟩
    clear hk hlow
    induction d with
    | zero =>
      have h1 : n - n / 2 = (n + 1) / 2 := by omega
      simp [h1]
    | succ d ih =>
      by_cases hd : d < n / 2
      · have hstep := two_pow_pair_step (a := n / 2 - (d + 1)) (b := n - (n / 2 - (d + 1)))
          (by omega)
        have heq1 : n / 2 - (d + 1) + 1 = n / 2 - d := by omega
        have heq2 : n - (n / 2 - (d + 1)) - 1 = n - (n / 2 - d) := by omega
        rw [heq1, heq2] at hstep
        exact ih.trans hstep.le
      · have h1 : n / 2 - (d + 1) = n / 2 - d := by omega
        simpa [h1] using ih
  · push Not at hlow
    let k' := n - k
    have hk' : k' ≤ n / 2 := by omega
    obtain ⟨d, hkd⟩ : ∃ d, k' = n / 2 - d := ⟨n / 2 - k', by omega⟩
    have hsym : 2 ^ k + 2 ^ (n - k) = 2 ^ k' + 2 ^ (n - k') := by
      have hnk' : n - k' = k := by omega
      rw [hnk', add_comm]
    rw [hsym, hkd]
    clear hlow hk hk' hsym hkd k'
    induction d with
    | zero =>
      have h1 : n - n / 2 = (n + 1) / 2 := by omega
      simp [h1]
    | succ d ih =>
      by_cases hd : d < n / 2
      · have hstep := two_pow_pair_step (a := n / 2 - (d + 1)) (b := n - (n / 2 - (d + 1)))
          (by omega)
        have heq1 : n / 2 - (d + 1) + 1 = n / 2 - d := by omega
        have heq2 : n - (n / 2 - (d + 1)) - 1 = n - (n / 2 - d) := by omega
        rw [heq1, heq2] at hstep
        exact ih.trans hstep.le
      · have h1 : n / 2 - (d + 1) = n / 2 - d := by omega
        simpa [h1] using ih

/-- The worst-case list-size sum `2 ^ k + 2 ^ (n - k)` attains its minimum
`2 ^ (n / 2) + 2 ^ ((n + 1) / 2)` if and only if `k ∈ {n / 2, (n + 1) / 2}`. -/
theorem two_pow_balanced_split_eq_iff {n k : ℕ} (hk : k ≤ n) :
    2 ^ k + 2 ^ (n - k) = 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ↔
      k = n / 2 ∨ k = (n + 1) / 2 := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    rcases hne with ⟨hne1, hne2⟩
    by_cases hlt : k < n / 2
    · have hstep := two_pow_pair_step (a := k) (b := n - k) (by omega)
      have hmin := two_pow_balanced_split_le (n := n) (k := k + 1) (by omega)
      have hsub : n - (k + 1) = n - k - 1 := by omega
      rw [hsub] at hmin
      omega
    · have hgt : (n + 1) / 2 < k := by omega
      have hstep := two_pow_pair_step (a := n - k) (b := k) (by omega)
      have hmin := two_pow_balanced_split_le (n := n) (k := n - k + 1) (by omega)
      have hsub : n - (n - k + 1) = k - 1 := by omega
      rw [hsub] at hmin
      omega
  · rintro (rfl | rfl)
    · have h1 : n - n / 2 = (n + 1) / 2 := by omega
      rw [h1]
    · have h1 : n - (n + 1) / 2 = n / 2 := by omega
      rw [h1, add_comm]

/-! ### Ascending two-pointer list intersection -/

/-- Two-pointer intersection test on two ascending sorted lists: compares heads, stops on a match,
and otherwise keeps the greater element while advancing past the smaller head on the other list. -/
def twoPointerMatch {α : Type*} [LinearOrder α] : List α → List α → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys =>
    if x = y then true
    else if x < y then twoPointerMatch xs (y :: ys)
    else twoPointerMatch (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Number of head comparisons performed by `twoPointerMatch`. -/
def twoPointerSteps {α : Type*} [LinearOrder α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x = y then 1
    else if x < y then 1 + twoPointerSteps xs (y :: ys)
    else 1 + twoPointerSteps (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- `twoPointerMatch` returns `false` when its first argument is empty. -/
@[simp]
theorem twoPointerMatch_nil_left {α : Type*} [LinearOrder α] (ys : List α) :
    twoPointerMatch ([] : List α) ys = false := by
  unfold twoPointerMatch
  rfl

/-- `twoPointerMatch` returns `false` when its second argument is empty. -/
@[simp]
theorem twoPointerMatch_nil_right {α : Type*} [LinearOrder α] (xs : List α) :
    twoPointerMatch xs ([] : List α) = false := by
  cases xs <;> unfold twoPointerMatch <;> rfl

/-- `twoPointerSteps` performs `0` comparisons when its first argument is empty. -/
@[simp]
theorem twoPointerSteps_nil_left {α : Type*} [LinearOrder α] (ys : List α) :
    twoPointerSteps ([] : List α) ys = 0 := by
  unfold twoPointerSteps
  rfl

/-- `twoPointerSteps` performs `0` comparisons when its second argument is empty. -/
@[simp]
theorem twoPointerSteps_nil_right {α : Type*} [LinearOrder α] (xs : List α) :
    twoPointerSteps xs ([] : List α) = 0 := by
  cases xs <;> unfold twoPointerSteps <;> rfl

/-- On ascending sorted lists `xs` and `ys`, `twoPointerMatch xs ys` returns `true` if and only if
`xs` and `ys` share a common element. -/
theorem twoPointerMatch_eq_true_iff {α : Type*} [LinearOrder α] :
    ∀ {xs ys : List α}, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      (twoPointerMatch xs ys = true ↔ ∃ z, z ∈ xs ∧ z ∈ ys)
  | [], ys, _, _ => by simp
  | x :: xs, [], _, _ => by simp
  | x :: xs, y :: ys, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    unfold twoPointerMatch
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, true_iff]
      exact ⟨x, List.mem_cons_self, List.mem_cons_self⟩
    · simp only [hxy, ↓reduceIte]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]
        rw [twoPointerMatch_eq_true_iff hxs.2 (List.pairwise_cons.mpr hys)]
        constructor
        · rintro ⟨z, hz1, hz2⟩
          exact ⟨z, List.mem_cons_of_mem x hz1, hz2⟩
        · rintro ⟨z, hz1, hz2⟩
          rcases List.mem_cons.mp hz1 with rfl | hz1'
          · rcases List.mem_cons.mp hz2 with rfl | hz2'
            · exact (lt_irrefl z hlt).elim
            · exact (not_le_of_gt (hlt.trans_le (hys.1 z hz2')) le_rfl).elim
          · exact ⟨z, hz1', hz2⟩
      · simp only [hlt, ↓reduceIte]
        have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
        rw [twoPointerMatch_eq_true_iff (List.pairwise_cons.mpr hxs) hys.2]
        constructor
        · rintro ⟨z, hz1, hz2⟩
          exact ⟨z, hz1, List.mem_cons_of_mem y hz2⟩
        · rintro ⟨z, hz1, hz2⟩
          rcases List.mem_cons.mp hz2 with rfl | hz2'
          · rcases List.mem_cons.mp hz1 with rfl | hz1'
            · exact (lt_irrefl z hyx).elim
            · exact (not_le_of_gt (hyx.trans_le (hxs.1 z hz1')) le_rfl).elim
          · exact ⟨z, hz1, hz2'⟩
termination_by xs ys => xs.length + ys.length

/-- `twoPointerSteps xs ys` never exceeds `xs.length + ys.length`. -/
theorem twoPointerSteps_le_add_length {α : Type*} [LinearOrder α] :
    ∀ (xs ys : List α), twoPointerSteps xs ys ≤ xs.length + ys.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    unfold twoPointerSteps
    split_ifs with hxy hlt
    · simp only [List.length_cons]
      omega
    · have ih := twoPointerSteps_le_add_length xs (y :: ys)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := twoPointerSteps_le_add_length (x :: xs) ys
      simp only [List.length_cons] at ih ⊢
      omega
termination_by xs ys => xs.length + ys.length

/-- When `xs` is nonempty and every element of `ys` is strictly smaller than every element of
`xs`, `twoPointerSteps xs ys` inspects every element of `ys`, performing at least `ys.length`
comparisons. -/
theorem length_le_twoPointerSteps_of_forall_lt {α : Type*} [LinearOrder α] :
    ∀ {xs ys : List α}, xs ≠ [] → (∀ y ∈ ys, ∀ x ∈ xs, y < x) →
      ys.length ≤ twoPointerSteps xs ys
  | [], _, hne, _ => (hne rfl).elim
  | _ :: _, [], _, _ => by simp
  | x :: xs, y :: ys, _, hlt => by
    have hyx : y < x := hlt y List.mem_cons_self x List.mem_cons_self
    have hne_xy : x ≠ y := ne_of_gt hyx
    have hnot_lt : ¬ x < y := not_lt_of_gt hyx
    unfold twoPointerSteps
    simp only [hne_xy, ↓reduceIte, hnot_lt]
    have ih := length_le_twoPointerSteps_of_forall_lt (xs := x :: xs) (ys := ys)
      (List.cons_ne_nil x xs) (fun y' hy' x' hx' ↦ hlt y' (List.mem_cons_of_mem y hy') x' hx')
    simp only [List.length_cons]
    omega

/-! ### Geometric power-of-two weights and maximal subset-sum cardinality -/

/-- Geometric weight vector `(1, 2, 4, ..., 2 ^ (n - 1))` in `ℤ ^ n`. -/
def powTwoVec (n : ℕ) : Fin n → ℤ := fun i ↦ (2 : ℤ) ^ i.val

/-- Every entry of `powTwoVec n` has absolute value strictly less than `2 ^ n`. -/
theorem abs_powTwoVec_lt {n : ℕ} (i : Fin n) : |powTwoVec n i| < (2 : ℤ) ^ n := by
  dsimp only [powTwoVec]
  rw [abs_of_nonneg (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) i.isLt

/-- Every subset sum of `powTwoVec n` lies in `[0, 2 ^ n)`. -/
theorem subsetDot_powTwoVec_bounds {n : ℕ} (x : Fin n → Bool) :
    0 ≤ subsetDot (powTwoVec n) x ∧ subsetDot (powTwoVec n) x < (2 : ℤ) ^ n := by
  induction n with
  | zero =>
    simp [subsetDot]
  | succ n ih =>
    have hsnoc : powTwoVec (n + 1) = Fin.snoc (powTwoVec n) ((2 : ℤ) ^ n) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [powTwoVec]
      · intro j
        simp [powTwoVec]
    rw [hsnoc, subsetDot_snoc]
    obtain ⟨h0, hlt⟩ := ih (fun i ↦ x i.castSucc)
    have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    rcases hx : x (Fin.last n) <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

/-- Selecting all `n` entries of `powTwoVec n` yields `2 ^ n - 1`. -/
theorem subsetDot_powTwoVec_all_true :
    ∀ n : ℕ, subsetDot (powTwoVec n) (fun _ ↦ true) = (2 : ℤ) ^ n - 1
  | 0 => by simp
  | n + 1 => by
    have hsnoc : powTwoVec (n + 1) = Fin.snoc (powTwoVec n) ((2 : ℤ) ^ n) := by
      ext i
      refine Fin.lastCases (by simp [powTwoVec]) (fun j ↦ by simp [powTwoVec]) i
    rw [hsnoc, subsetDot_snoc, subsetDot_powTwoVec_all_true n]
    simp only [↓reduceIte]
    ring

/-- Binary subset sums of `powTwoVec n` are injective across all `2 ^ n` indicator vectors. -/
theorem subsetDot_powTwoVec_injective (n : ℕ) :
    Function.Injective (subsetDot (powTwoVec n)) := by
  induction n with
  | zero =>
    intro x y _
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y hxy
    have hsnoc : powTwoVec (n + 1) = Fin.snoc (powTwoVec n) ((2 : ℤ) ^ n) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [powTwoVec]
      · intro j
        simp [powTwoVec]
    rw [hsnoc, subsetDot_snoc, subsetDot_snoc] at hxy
    obtain ⟨hx0, hxlt⟩ := subsetDot_powTwoVec_bounds (fun i : Fin n ↦ x i.castSucc)
    obtain ⟨hy0, hylt⟩ := subsetDot_powTwoVec_bounds (fun i : Fin n ↦ y i.castSucc)
    have hlast : x (Fin.last n) = y (Fin.last n) := by
      rcases hx : x (Fin.last n) <;> rcases hy : y (Fin.last n)
      · rfl
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hxy
        linarith
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hxy
        linarith
      · rfl
    have hinit : (fun i : Fin n ↦ x i.castSucc) = (fun i : Fin n ↦ y i.castSucc) := by
      apply ih
      rw [hlast] at hxy
      rcases hy : y (Fin.last n) <;>
        simp only [hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hxy <;> linarith
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j
      exact congrFun hinit j

/-- The subset sums of `powTwoVec n` achieve the full upper bound `#(allSubsetSums _) = 2 ^ n`. -/
theorem card_allSubsetSums_powTwoVec (n : ℕ) :
    #(allSubsetSums (powTwoVec n)) = 2 ^ n := by
  rw [allSubsetSums, card_image_of_injective _ (subsetDot_powTwoVec_injective n)]
  simp

/-! ### Signed-to-nonnegative bijection and Kronecker substitution -/

/-- Sum of all strictly negative entries of `a : Fin n → ℤ`. -/
def negPartSum {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, if a i < 0 then a i else 0

/-- On `Fin 0`, `negPartSum` vanishes. -/
@[simp]
theorem negPartSum_empty (a : Fin 0 → ℤ) : negPartSum a = 0 := by
  simp [negPartSum]

/-- Peeling off `Fin.last n` splits `negPartSum` on `Fin (n + 1)`. -/
theorem negPartSum_castSucc {n : ℕ} (a : Fin (n + 1) → ℤ) :
    negPartSum a =
      negPartSum (fun i : Fin n ↦ a i.castSucc) +
        if a (Fin.last n) < 0 then a (Fin.last n) else 0 := by
  simp [negPartSum, Fin.sum_univ_castSucc]

private theorem negPartSum_le_subsetDot {n : ℕ} (a : Fin n → ℤ) (x : Fin n → Bool) :
    negPartSum a ≤ subsetDot a x := by
  simp only [negPartSum, subsetDot]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hneg : a i < 0 <;> rcases hxi : x i <;> simp [hneg] <;> omega

private theorem cast_subsetDot_nat {n : ℕ} (c : Fin n → ℕ) (y : Fin n → Bool) :
    ((subsetDot c y : ℕ) : ℤ) = subsetDot (fun i ↦ (c i : ℤ)) y := by
  simp only [subsetDot, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases y i <;> simp

/-- Flipping indicator bits on negative coordinates reduces signed subset sum on `a : Fin n → ℤ`
with target `b : ℤ` to nonnegative subset sum on `fun i ↦ (a i).natAbs` with shifted target
`(b - negPartSum a).toNat`. -/
theorem exists_subsetDot_eq_iff_natAbs {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    (∃ x : Fin n → Bool, subsetDot a x = b) ↔
      0 ≤ b - negPartSum a ∧
        ∃ y : Fin n → Bool,
          subsetDot (fun i ↦ (a i).natAbs) y = (b - negPartSum a).toNat := by
  constructor
  · rintro ⟨x, rfl⟩
    have hnonneg : 0 ≤ subsetDot a x - negPartSum a :=
      sub_nonneg.mpr (negPartSum_le_subsetDot a x)
    refine ⟨hnonneg, fun i ↦ if a i < 0 then !x i else x i, ?_⟩
    apply Nat.cast_inj (R := ℤ).mp
    rw [Int.toNat_of_nonneg hnonneg, cast_subsetDot_nat]
    simp only [subsetDot, negPartSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hneg : a i < 0
    · have habs : ((a i).natAbs : ℤ) = -a i := Int.ofNat_natAbs_of_nonpos hneg.le
      by_cases hxi : x i = true <;> simp [hneg, habs, hxi]
    · have habs : ((a i).natAbs : ℤ) = a i := Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)
      by_cases hxi : x i = true <;> simp [hneg, habs, hxi]
  · rintro ⟨hnonneg, y, hy⟩
    refine ⟨fun i ↦ if a i < 0 then !y i else y i, ?_⟩
    have hyZ : subsetDot (fun i ↦ ((a i).natAbs : ℤ)) y = b - negPartSum a := by
      rw [← cast_subsetDot_nat, hy, Int.toNat_of_nonneg hnonneg]
    have hshift :
        subsetDot a (fun i ↦ if a i < 0 then !y i else y i) - negPartSum a =
          subsetDot (fun i ↦ ((a i).natAbs : ℤ)) y := by
      simp only [subsetDot, negPartSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hneg : a i < 0
      · have habs : ((a i).natAbs : ℤ) = -a i := Int.ofNat_natAbs_of_nonpos hneg.le
        by_cases hyi : y i = true <;> simp [hneg, habs, hyi]
      · have habs : ((a i).natAbs : ℤ) = a i := Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)
        by_cases hyi : y i = true <;> simp [hneg, habs, hyi]
    linarith

/-- Evaluation of the subset-sum generating polynomial `∏ i, (1 + X ^ c_i)` at an integer radix
`B : ℕ` (Kronecker substitution). -/
def kroneckerEval (B : ℕ) {n : ℕ} (c : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (1 + B ^ c i)

/-- On `Fin 0`, `kroneckerEval` evaluates to `1`. -/
@[simp]
theorem kroneckerEval_empty (B : ℕ) (c : Fin 0 → ℕ) : kroneckerEval B c = 1 := by
  simp [kroneckerEval]

/-- Peeling off `Fin.last n` factors `kroneckerEval` on `Fin (n + 1)`. -/
theorem kroneckerEval_castSucc (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℕ) :
    kroneckerEval B c =
      kroneckerEval B (fun i : Fin n ↦ c i.castSucc) * (1 + B ^ c (Fin.last n)) := by
  simp [kroneckerEval, Fin.prod_univ_castSucc]

/-- Expanding `kroneckerEval B c` yields the sum of `B ^ (subsetDot c x)` over all `2 ^ n` binary
selection vectors `x : Fin n → Bool`. -/
theorem kroneckerEval_eq_sum (B : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    kroneckerEval B c = ∑ x : Fin n → Bool, B ^ subsetDot c x := by
  induction n with
  | zero =>
    simp [kroneckerEval, subsetDot]
  | succ n ih =>
    rw [kroneckerEval_castSucc, ih (fun i : Fin n ↦ c i.castSucc)]
    have hsplit :
        (∑ x : Fin (n + 1) → Bool, B ^ subsetDot c x) =
          (∑ y : Fin n → Bool, B ^ subsetDot c (Fin.snoc y false)) +
            (∑ y : Fin n → Bool, B ^ subsetDot c (Fin.snoc y true)) := by
      let S0 : Finset (Fin (n + 1) → Bool) := {x | x (Fin.last n) = false}
      let S1 : Finset (Fin (n + 1) → Bool) := {x | x (Fin.last n) = true}
      have huniv : (Finset.univ : Finset (Fin (n + 1) → Bool)) = S0 ∪ S1 := by
        ext x
        simp only [S0, S1, mem_univ, mem_union, mem_filter, true_and, true_iff]
        cases x (Fin.last n) <;> simp
      have hdisj : Disjoint S0 S1 := by
        rw [disjoint_left]
        intro x hx0 hx1
        simp only [S0, S1, mem_filter] at hx0 hx1
        rw [hx0.2] at hx1
        exact Bool.false_ne_true hx1.2
      rw [huniv, sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_bij (fun y _ ↦ Fin.snoc y false) ?_ ?_ ?_ ?_
        · intro y _
          simp [S0, Fin.snoc_last]
        · intro y₁ _ y₂ _ h
          ext i
          simpa [Fin.snoc_castSucc] using congrFun h i.castSucc
        · intro x hx
          simp only [S0, mem_filter, mem_univ, true_and] at hx
          refine ⟨fun i ↦ x i.castSucc, mem_univ _, ?_⟩
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last, hx]
          · intro j
            simp [Fin.snoc_castSucc]
        · intro y _
          rfl
      · symm
        refine Finset.sum_bij (fun y _ ↦ Fin.snoc y true) ?_ ?_ ?_ ?_
        · intro y _
          simp [S1, Fin.snoc_last]
        · intro y₁ _ y₂ _ h
          ext i
          simpa [Fin.snoc_castSucc] using congrFun h i.castSucc
        · intro x hx
          simp only [S1, mem_filter, mem_univ, true_and] at hx
          refine ⟨fun i ↦ x i.castSucc, mem_univ _, ?_⟩
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last, hx]
          · intro j
            simp [Fin.snoc_castSucc]
        · intro y _
          rfl
    rw [hsplit, mul_add, mul_one, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hc : c = Fin.snoc (fun i : Fin n ↦ c i.castSucc) (c (Fin.last n)) := by
        ext i
        refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      conv_rhs => rw [hc, subsetDot_snoc]
      simp
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hc : c = Fin.snoc (fun i : Fin n ↦ c i.castSucc) (c (Fin.last n)) := by
        ext i
        refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      conv_rhs => rw [hc, subsetDot_snoc]
      simp [pow_add]

/-- **Kronecker digit extraction theorem**: whenever `2 ^ n < B`, the base-`B` digit at position
`t` of `kroneckerEval B c` equals the exact number of subsets of `c` summing to `t`. -/
theorem kronecker_digit_eq_card {B n : ℕ} (hB : 2 ^ n < B) (c : Fin n → ℕ) (t : ℕ) :
    (kroneckerEval B c / B ^ t) % B = #{x : Fin n → Bool | subsetDot c x = t} := by
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have hBtpos : 0 < B ^ t := pow_pos hBpos t
  let Slt : Finset (Fin n → Bool) := {x | subsetDot c x < t}
  let Seq : Finset (Fin n → Bool) := {x | subsetDot c x = t}
  let Sgt : Finset (Fin n → Bool) := {x | t < subsetDot c x}
  have huniv : (Finset.univ : Finset (Fin n → Bool)) = Slt ∪ (Seq ∪ Sgt) := by
    ext x
    simp only [Slt, Seq, Sgt, mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  have hdisj1 : Disjoint Slt (Seq ∪ Sgt) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [Slt, Seq, Sgt, mem_union, mem_filter] at hx1 hx2
    omega
  have hdisj2 : Disjoint Seq Sgt := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [Seq, Sgt, mem_filter] at hx1 hx2
    omega
  have hsum :
      kroneckerEval B c =
        (∑ x ∈ Slt, B ^ subsetDot c x) + #Seq * B ^ t + (∑ x ∈ Sgt, B ^ subsetDot c x) := by
    rw [kroneckerEval_eq_sum, huniv, sum_union hdisj1, sum_union hdisj2]
    have hSeq : (∑ x ∈ Seq, B ^ subsetDot c x) = #Seq * B ^ t := by
      calc
        (∑ x ∈ Seq, B ^ subsetDot c x) = ∑ _x ∈ Seq, B ^ t := by
          refine sum_congr rfl fun x hx ↦ ?_
          simp only [Seq, mem_filter] at hx
          rw [hx.2]
        _ = #Seq * B ^ t := by simp
    rw [hSeq, add_assoc]
  have hlt_bound : (∑ x ∈ Slt, B ^ subsetDot c x) < B ^ t := by
    rcases t with _ | t'
    · have hempty : Slt = ∅ := by
        ext x
        simp [Slt]
      simp [hempty]
    · have hle : (∑ x ∈ Slt, B ^ subsetDot c x) ≤ ∑ _x ∈ Slt, B ^ t' := by
        refine sum_le_sum fun x hx ↦ ?_
        simp only [Slt, mem_filter] at hx
        exact Nat.pow_le_pow_right hBpos (by omega)
      have hcard : #Slt ≤ 2 ^ n := by
        calc
          #Slt ≤ #(Finset.univ : Finset (Fin n → Bool)) := card_le_univ Slt
          _ = 2 ^ n := by simp
      calc
        (∑ x ∈ Slt, B ^ subsetDot c x) ≤ #Slt * B ^ t' := by simpa using hle
        _ ≤ 2 ^ n * B ^ t' := Nat.mul_le_mul_right _ hcard
        _ < B * B ^ t' := Nat.mul_lt_mul_of_pos_right hB (pow_pos hBpos t')
        _ = B ^ (t' + 1) := by rw [pow_succ']
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (∑ x ∈ Sgt, B ^ subsetDot c x) = (Q * B) * B ^ t := by
    have hdvd : B ^ (t + 1) ∣ ∑ x ∈ Sgt, B ^ subsetDot c x := by
      refine dvd_sum fun x hx ↦ ?_
      simp only [Sgt, mem_filter] at hx
      exact pow_dvd_pow B (by omega)
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [hQ, pow_succ']
    ring
  have hSeq_lt : #Seq < B := by
    refine lt_of_le_of_lt ?_ hB
    calc
      #Seq ≤ #(Finset.univ : Finset (Fin n → Bool)) := card_le_univ Seq
      _ = 2 ^ n := by simp
  have htotal :
      kroneckerEval B c =
        (∑ x ∈ Slt, B ^ subsetDot c x) + (#Seq + Q * B) * B ^ t := by
    rw [hsum, hQ]
    ring
  rw [htotal, Nat.add_mul_div_right _ _ hBtpos, Nat.div_eq_of_lt hlt_bound, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSeq_lt]

/-- Whenever `2 ^ n < B`, target `t` is a subset sum of `c` if and only if the `t`-th base-`B`
digit of `kroneckerEval B c` is positive. -/
theorem kronecker_digit_pos_iff {B n : ℕ} (hB : 2 ^ n < B) (c : Fin n → ℕ) (t : ℕ) :
    0 < (kroneckerEval B c / B ^ t) % B ↔ ∃ x : Fin n → Bool, subsetDot c x = t := by
  rw [kronecker_digit_eq_card hB c t, card_pos, Finset.Nonempty]
  simp

/-! ### Packed radix-`2 ^ W` slot words and carry-free bit extraction -/

/-- Packs `K` nonnegative slot integers `c 0, ..., c (K - 1)` into a single natural number in radix
`2 ^ W`. -/
def bitSlotSum (W K : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, c j * (2 ^ W) ^ j

private theorem bitSlotSum_lt_pow {W K : ℕ} {c : ℕ → ℕ} (hc : ∀ i < K, c i < 2 ^ W) :
    bitSlotSum W K c < (2 ^ W) ^ K := by
  induction K with
  | zero =>
    simp [bitSlotSum]
  | succ K ih =>
    rw [bitSlotSum, Finset.sum_range_succ, pow_succ]
    have ih' := ih (fun i hi ↦ hc i (Nat.lt_succ_of_lt hi))
    have hcK : c K + 1 ≤ 2 ^ W := hc K (Nat.lt_succ_self K)
    calc
      bitSlotSum W K c + c K * (2 ^ W) ^ K < (2 ^ W) ^ K + c K * (2 ^ W) ^ K := by omega
      _ = (c K + 1) * (2 ^ W) ^ K := by ring
      _ ≤ 2 ^ W * (2 ^ W) ^ K := Nat.mul_le_mul_right _ hcK
      _ = (2 ^ W) ^ K * 2 ^ W := by ring

/-- **Carry-free packed bit extraction**: when every slot satisfies `c i < 2 ^ W`, bit `j * W + r`
(`r < W`, `j < K`) of `bitSlotSum W K c` equals bit `r` of slot `c j`. -/
theorem testBit_bitSlotSum {W K j r : ℕ} {c : ℕ → ℕ} (hc : ∀ i < K, c i < 2 ^ W)
    (hj : j < K) (hr : r < W) :
    Nat.testBit (bitSlotSum W K c) (j * W + r) = Nat.testBit (c j) r := by
  have hsplit :
      bitSlotSum W K c =
        bitSlotSum W j c +
          (c j + (∑ t ∈ Finset.range (K - (j + 1)), c (j + 1 + t) * (2 ^ W) ^ t) * 2 ^ W) *
            (2 ^ W) ^ j := by
    have h1 : K = j + (K - j) := by omega
    have h2 : K - j = 1 + (K - (j + 1)) := by omega
    conv_lhs =>
      rw [bitSlotSum, h1, Finset.sum_range_add, h2, Finset.sum_range_add, Finset.sum_range_one]
    change bitSlotSum W j c +
      (c j * (2 ^ W) ^ (j + 0) +
        ∑ x ∈ Finset.range (K - (j + 1)), c (j + (1 + x)) * (2 ^ W) ^ (j + (1 + x))) = _
    congr 1
    have htail :
        (∑ x ∈ Finset.range (K - (j + 1)), c (j + (1 + x)) * (2 ^ W) ^ (j + (1 + x))) =
          (∑ x ∈ Finset.range (K - (j + 1)), c (j + 1 + x) * (2 ^ W) ^ x) * 2 ^ W *
            (2 ^ W) ^ j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show j + (1 + x) = j + 1 + x by omega, pow_add, pow_add, pow_one]
      ring
    rw [add_zero, htail]
    ring
  have hlow : bitSlotSum W j c < 2 ^ (j * W) := by
    have hpow : (2 ^ W) ^ j = 2 ^ (j * W) := by rw [← pow_mul, mul_comm]
    rw [← hpow]
    exact bitSlotSum_lt_pow fun i hi ↦ hc i (hi.trans hj)
  have hpowj : (2 ^ W) ^ j = 2 ^ (j * W) := by rw [← pow_mul, mul_comm]
  have hdiv1 :
      bitSlotSum W K c / 2 ^ (j * W) =
        c j + (∑ t ∈ Finset.range (K - (j + 1)), c (j + 1 + t) * (2 ^ W) ^ t) * 2 ^ W := by
    rw [hsplit, hpowj, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  have hc_lt : c j < 2 ^ W := hc j hj
  have hmodW : (bitSlotSum W K c / 2 ^ (j * W)) % 2 ^ W = c j := by
    rw [hdiv1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_add,
    ← Nat.div_div_eq_div_mul]
  have hdiv_mod :
      (bitSlotSum W K c / 2 ^ (j * W)) / 2 ^ r % 2 =
        ((bitSlotSum W K c / 2 ^ (j * W)) % 2 ^ W) / 2 ^ r % 2 := by
    set X := bitSlotSum W K c / 2 ^ (j * W)
    have hW : W = r + 1 + (W - (r + 1)) := by omega
    have hexp : 2 ^ W = 2 ^ r * 2 * 2 ^ (W - (r + 1)) := by
      conv_lhs => rw [hW]
      rw [pow_add, pow_succ]
    conv_lhs => rw [← Nat.mod_add_div X (2 ^ W)]
    rw [hexp]
    have hmul :
        (X % (2 ^ r * 2 * 2 ^ (W - (r + 1))) +
            2 ^ r * 2 * 2 ^ (W - (r + 1)) * (X / (2 ^ r * 2 * 2 ^ (W - (r + 1))))) / 2 ^ r =
          X % (2 ^ r * 2 * 2 ^ (W - (r + 1))) / 2 ^ r +
            (2 ^ (W - (r + 1)) * (X / (2 ^ r * 2 * 2 ^ (W - (r + 1))))) * 2 := by
      have hrew :
          2 ^ r * 2 * 2 ^ (W - (r + 1)) * (X / (2 ^ r * 2 * 2 ^ (W - (r + 1)))) =
            ((2 ^ (W - (r + 1)) * (X / (2 ^ r * 2 * 2 ^ (W - (r + 1))))) * 2) * 2 ^ r := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hmul, Nat.add_mul_mod_self_right]
  rw [hdiv_mod, hmodW]

-- Private sanity witnesses verifying non-vacuity of definitions on nontrivial instances.
example : #(allSubsetSums (powTwoVec 3)) = 8 :=
  card_allSubsetSums_powTwoVec 3

example : twoPointerMatch [1, 4, 7] [2, 4, 9] = true :=
  (twoPointerMatch_eq_true_iff (by decide) (by decide)).mpr ⟨4, by simp, by simp⟩

end AdditiveCombinatorics

end PaperLib
