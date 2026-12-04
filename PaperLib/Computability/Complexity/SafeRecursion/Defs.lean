module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.Nat.Size

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bellantoni-Cook Safe-Normal Function Algebra and Multivariate Polynomial Time

This module defines the canonical two-sorted (normal/safe) function algebra of Bellantoni and Cook
(`Computability.BellantoniCook`), binary notation primitives (`Computability.bcSucc`,
`Computability.bcPred`, `Computability.bcCond`, `Computability.safeRecOnNotation`), vector
operations (`Computability.vecSnoc`, `Computability.vecInit`, `Computability.vecLast`,
`Computability.vecSwap`), binary length measures (`Computability.vecBitLengthSum`,
`Computability.vecBitLengthMax`), canonical multivariate binary tuple encoding
(`Computability.encodeBinaryNatVec`), and multivariate polynomial-time computability
(`Computability.FPTime`, `Computability.FPTimeTwoSorted`) over
`Computability.ComputableInPolyTime`.

## Main declarations

- **Vector helpers**: `Computability.vecSnoc`, `Computability.vecInit`, `Computability.vecLast`,
  `Computability.vecSwap`, with `_def` and `@[simp]` lemmas.
- **Binary notation primitives**: `Computability.bcSucc`, `Computability.bcPred`,
  `Computability.bcCond`, `Computability.safeRecOnNotation`, with exact recursion equations.
- **Binary length measures and multivariate `FPTime`**: `Computability.vecBitLengthSum`,
  `Computability.vecBitLengthMax`, `Computability.encodeBinaryNatVec`,
  `Computability.encodeBinaryNatVec_injective`, `Computability.length_encodeBinaryNatVec`,
  `Computability.FPTime`, `Computability.FPTimeTwoSorted`.
- **Bellantoni-Cook algebra**: `Computability.BellantoniCook` (with simultaneous safe composition
  and safe recursion on notation), plus derived single-variable safe composition, weakening,
  argument exchange, and extensionality closures.
-/

public section

namespace Computability

/-! ### Section 1: Vector Helpers -/

/-- Append an element `a` at the end of a `List.Vector α n`. -/
def vecSnoc {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) : List.Vector α (n + 1) :=
  ⟨v.toList ++ [a], by simp⟩

/-- Definitional unfolding of `Computability.vecSnoc`. -/
lemma vecSnoc_def {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) :
    vecSnoc v a = ⟨v.toList ++ [a], by simp⟩ := by rfl

@[simp]
lemma vecSnoc_toList {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) :
    (vecSnoc v a).toList = v.toList ++ [a] := by rfl

@[simp]
lemma vecSnoc_get_castSucc {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) (i : Fin n) :
    (vecSnoc v a).get i.castSucc = v.get i := by
  have hi : i.1 < v.toList.length := by simp [v.toList_length]
  change (v.toList ++ [a])[i.1] = v.toList[i.1]
  exact List.getElem_append_left hi

@[simp]
lemma vecSnoc_get_last {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) :
    (vecSnoc v a).get (Fin.last n) = a := by
  change (v.toList ++ [a])[n] = a
  simp

/-- Drop the last element of a non-empty `List.Vector α (n + 1)`. -/
def vecInit {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) : List.Vector α n :=
  List.Vector.ofFn fun i : Fin n ↦ v.get i.castSucc

/-- Definitional unfolding of `Computability.vecInit`. -/
lemma vecInit_def {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) :
    vecInit v = List.Vector.ofFn fun i : Fin n ↦ v.get i.castSucc := by rfl

@[simp]
lemma vecInit_get {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) (i : Fin n) :
    (vecInit v).get i = v.get i.castSucc := by
  simp [vecInit_def]

/-- Last element of a non-empty `List.Vector α (n + 1)`. -/
def vecLast {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) : α :=
  v.get (Fin.last n)

/-- Definitional unfolding of `Computability.vecLast`. -/
lemma vecLast_def {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) :
    vecLast v = v.get (Fin.last n) := by rfl

@[simp]
lemma vecInit_vecSnoc {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) :
    vecInit (vecSnoc v a) = v := by
  ext i
  simp

@[simp]
lemma vecLast_vecSnoc {α : Type*} {n : ℕ} (v : List.Vector α n) (a : α) :
    vecLast (vecSnoc v a) = a := by
  simp [vecLast_def]

@[simp]
lemma vecSnoc_init_last {α : Type*} {n : ℕ} (v : List.Vector α (n + 1)) :
    vecSnoc (vecInit v) (vecLast v) = v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [vecLast_def]
  · intro j
    simp

/-- Swap adjacent entries at positions `k` and `k + 1` in a `List.Vector α n`. -/
def vecSwap {α : Type*} {n : ℕ} (k : ℕ) (hk : k + 1 < n) (v : List.Vector α n) :
    List.Vector α n :=
  List.Vector.ofFn fun i : Fin n ↦
    if i.1 = k then v.get ⟨k + 1, hk⟩
    else if i.1 = k + 1 then v.get ⟨k, by omega⟩
    else v.get i

/-- Definitional unfolding of `Computability.vecSwap`. -/
lemma vecSwap_def {α : Type*} {n : ℕ} (k : ℕ) (hk : k + 1 < n) (v : List.Vector α n) :
    vecSwap k hk v = List.Vector.ofFn (fun i : Fin n ↦
      if i.1 = k then v.get ⟨k + 1, hk⟩
      else if i.1 = k + 1 then v.get ⟨k, by omega⟩
      else v.get i) := by rfl

@[simp]
lemma vecSwap_get {α : Type*} {n : ℕ} (k : ℕ) (hk : k + 1 < n) (v : List.Vector α n)
    (i : Fin n) :
    (vecSwap k hk v).get i =
      if i.1 = k then v.get ⟨k + 1, hk⟩
      else if i.1 = k + 1 then v.get ⟨k, by omega⟩
      else v.get i := by
  simp [vecSwap_def]

@[simp]
lemma vecSwap_vecSwap {α : Type*} {n : ℕ} (k : ℕ) (hk : k + 1 < n) (v : List.Vector α n) :
    vecSwap k hk (vecSwap k hk v) = v := by
  ext i
  simp only [vecSwap_get]
  by_cases h1 : i.1 = k
  · have hne : k + 1 ≠ k := by omega
    simp only [h1, ↓reduceIte, hne]
    congr 1
    exact Fin.ext h1.symm
  · by_cases h2 : i.1 = k + 1
    · have hne : k + 1 ≠ k := by omega
      simp only [h2, ↓reduceIte, hne]
      congr 1
      exact Fin.ext h2.symm
    · simp only [h1, h2, ↓reduceIte]

/-! ### Section 2: Binary Notation Primitives and Safe Recursion on Notation -/

/-- Binary successor `s_b(x) = 2 * x + b.toNat`, where `false ↦ 0` and `true ↦ 1`. -/
def bcSucc (b : Bool) (x : ℕ) : ℕ := 2 * x + b.toNat

/-- Definitional unfolding of `Computability.bcSucc`. -/
lemma bcSucc_def (b : Bool) (x : ℕ) : bcSucc b x = 2 * x + b.toNat := by rfl

@[simp]
lemma bcSucc_false (x : ℕ) : bcSucc false x = 2 * x := by
  simp [bcSucc_def]

@[simp]
lemma bcSucc_true (x : ℕ) : bcSucc true x = 2 * x + 1 := by
  simp [bcSucc_def]

/-- Binary predecessor `p(x) = ⌊x / 2⌋`. -/
def bcPred (x : ℕ) : ℕ := x / 2

/-- Definitional unfolding of `Computability.bcPred`. -/
lemma bcPred_def (x : ℕ) : bcPred x = x / 2 := by rfl

@[simp]
lemma bcPred_zero : bcPred 0 = 0 := by rfl

@[simp]
lemma bcPred_bcSucc (b : Bool) (x : ℕ) : bcPred (bcSucc b x) = x := by
  cases b
  · simp [bcPred_def, bcSucc_def]
  · simp [bcPred_def, bcSucc_def]; omega

/-- Three-way binary conditional `cond(w, x, y, z)`: returns `x` if `w = 0`, `y` if `w > 0` is
even, and `z` if `w` is odd. -/
def bcCond (w x y z : ℕ) : ℕ :=
  if w = 0 then x else if w % 2 = 0 then y else z

/-- Definitional unfolding of `Computability.bcCond`. -/
lemma bcCond_def (w x y z : ℕ) :
    bcCond w x y z = if w = 0 then x else if w % 2 = 0 then y else z := by rfl

@[simp]
lemma bcCond_zero (x y z : ℕ) : bcCond 0 x y z = x := by
  simp [bcCond_def]

@[simp]
lemma bcCond_two_mul {w : ℕ} (hw : w ≠ 0) (x y z : ℕ) : bcCond (2 * w) x y z = y := by
  have h1 : 2 * w ≠ 0 := by omega
  have h2 : (2 * w) % 2 = 0 := by omega
  simp [bcCond_def, h1, h2]

@[simp]
lemma bcCond_two_mul_add_one (w x y z : ℕ) : bcCond (2 * w + 1) x y z = z := by
  simp [bcCond_def]

/-- Auxiliary kernel for safe recursion on notation by well-founded recursion on `x : ℕ`. -/
private def safeRecOnNotationAux {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) : ℕ → ℕ
  | 0 => g xs ys
  | x + 1 =>
    let half := (x + 1) / 2
    have hlt : half < x + 1 := Nat.div_lt_self (Nat.succ_pos x) (by decide)
    let recVal := safeRecOnNotationAux g h₀ h₁ xs ys half
    if (x + 1) % 2 = 0 then h₀ (half ::ᵥ xs) (vecSnoc ys recVal)
    else h₁ (half ::ᵥ xs) (vecSnoc ys recVal)

/-- Safe recursion on notation: defines `f(x, xs; ys)` from base `g(xs; ys)` and step functions
`h₀, h₁(x, xs; ys, r)` by `f(0, xs; ys) = g(xs; ys)`,
`f(2x, xs; ys) = h₀(x, xs; ys, f(x, xs; ys))` for `x ≠ 0`, and
`f(2x + 1, xs; ys) = h₁(x, xs; ys, f(x, xs; ys))`. -/
def safeRecOnNotation {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) : ℕ :=
  safeRecOnNotationAux g h₀ h₁ xs.tail ys xs.head

/-- Definitional unfolding of `Computability.safeRecOnNotation`. -/
lemma safeRecOnNotation_def {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    safeRecOnNotation g h₀ h₁ xs ys =
      if xs.head = 0 then g xs.tail ys
      else if xs.head % 2 = 0 then
        h₀ ((xs.head / 2) ::ᵥ xs.tail)
          (vecSnoc ys (safeRecOnNotation g h₀ h₁ ((xs.head / 2) ::ᵥ xs.tail) ys))
      else
        h₁ ((xs.head / 2) ::ᵥ xs.tail)
          (vecSnoc ys (safeRecOnNotation g h₀ h₁ ((xs.head / 2) ::ᵥ xs.tail) ys)) := by
  unfold safeRecOnNotation
  rcases h : xs.head with _ | k
  · simp [safeRecOnNotationAux]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      List.Vector.head_cons, List.Vector.tail_cons]
    conv_lhs => rw [safeRecOnNotationAux]

@[simp]
lemma safeRecOnNotation_zero {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    safeRecOnNotation g h₀ h₁ (0 ::ᵥ xs) ys = g xs ys := by
  rw [safeRecOnNotation_def]
  simp

@[simp]
lemma safeRecOnNotation_two_mul {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    {x : ℕ} (hx : x ≠ 0) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    safeRecOnNotation g h₀ h₁ ((2 * x) ::ᵥ xs) ys =
      h₀ (x ::ᵥ xs) (vecSnoc ys (safeRecOnNotation g h₀ h₁ (x ::ᵥ xs) ys)) := by
  rw [safeRecOnNotation_def]
  have h1 : 2 * x ≠ 0 := by omega
  have h2 : (2 * x) % 2 = 0 := by omega
  have h3 : (2 * x) / 2 = x := by omega
  simp [h1, h2, h3]

@[simp]
lemma safeRecOnNotation_two_mul_add_one {m n : ℕ}
    (g : List.Vector ℕ m → List.Vector ℕ n → ℕ)
    (h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ)
    (x : ℕ) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    safeRecOnNotation g h₀ h₁ ((2 * x + 1) ::ᵥ xs) ys =
      h₁ (x ::ᵥ xs) (vecSnoc ys (safeRecOnNotation g h₀ h₁ (x ::ᵥ xs) ys)) := by
  rw [safeRecOnNotation_def]
  have h3 : (2 * x + 1) / 2 = x := by omega
  simp [h3]

/-- Extensional congruence for `Computability.safeRecOnNotation`. -/
lemma safeRecOnNotation_congr {m n : ℕ}
    {g g' : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    {h₀ h₀' h₁ h₁' : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ}
    (hg : ∀ xs ys, g xs ys = g' xs ys)
    (hh₀ : ∀ xs ys, h₀ xs ys = h₀' xs ys)
    (hh₁ : ∀ xs ys, h₁ xs ys = h₁' xs ys)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    safeRecOnNotation g h₀ h₁ xs ys = safeRecOnNotation g' h₀' h₁' xs ys := by
  obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x ::ᵥ xs' :=
    ⟨xs.head, xs.tail, (List.Vector.cons_head_tail xs).symm⟩
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hg]
    · rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        rw [safeRecOnNotation_two_mul _ _ _ hk, safeRecOnNotation_two_mul _ _ _ hk,
          ih k (by omega), hh₀]
      · rw [safeRecOnNotation_two_mul_add_one, safeRecOnNotation_two_mul_add_one,
          ih k (by omega), hh₁]

/-! ### Section 3: Binary Length Measures and Multivariate `FPTime` -/

/-- Sum of binary lengths `∑ i, |v_i|` of a vector of natural numbers (`‖v‖` in binary notation,
using `Nat.size` where `Nat.size 0 = 0`). -/
def vecBitLengthSum {m : ℕ} (v : List.Vector ℕ m) : ℕ :=
  ∑ i : Fin m, (v.get i).size

/-- Definitional unfolding of `Computability.vecBitLengthSum`. -/
lemma vecBitLengthSum_def {m : ℕ} (v : List.Vector ℕ m) :
    vecBitLengthSum v = ∑ i : Fin m, (v.get i).size := by rfl

@[simp]
lemma vecBitLengthSum_nil : vecBitLengthSum (List.Vector.nil : List.Vector ℕ 0) = 0 := by
  simp [vecBitLengthSum_def]

@[simp]
lemma vecBitLengthSum_cons {m : ℕ} (x : ℕ) (v : List.Vector ℕ m) :
    vecBitLengthSum (x ::ᵥ v) = x.size + vecBitLengthSum v := by
  simp [vecBitLengthSum_def, Fin.sum_univ_succ]

@[simp]
lemma vecBitLengthSum_snoc {m : ℕ} (v : List.Vector ℕ m) (x : ℕ) :
    vecBitLengthSum (vecSnoc v x) = vecBitLengthSum v + x.size := by
  simp [vecBitLengthSum_def, Fin.sum_univ_castSucc]

/-- Each entry's binary length is bounded by `Computability.vecBitLengthSum`. -/
lemma get_size_le_vecBitLengthSum {m : ℕ} (v : List.Vector ℕ m) (i : Fin m) :
    (v.get i).size ≤ vecBitLengthSum v := by
  rw [vecBitLengthSum_def]
  exact Finset.single_le_sum (f := fun j : Fin m ↦ (v.get j).size)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Maximum of binary lengths `max_i |v_i|` of a vector of natural numbers (`0` if empty). -/
def vecBitLengthMax {m : ℕ} (v : List.Vector ℕ m) : ℕ :=
  v.toList.foldr (fun x acc ↦ max x.size acc) 0

/-- Definitional unfolding of `Computability.vecBitLengthMax`. -/
lemma vecBitLengthMax_def {m : ℕ} (v : List.Vector ℕ m) :
    vecBitLengthMax v = v.toList.foldr (fun x acc ↦ max x.size acc) 0 := by rfl

@[simp]
lemma vecBitLengthMax_nil : vecBitLengthMax (List.Vector.nil : List.Vector ℕ 0) = 0 := by rfl

@[simp]
lemma vecBitLengthMax_cons {m : ℕ} (x : ℕ) (v : List.Vector ℕ m) :
    vecBitLengthMax (x ::ᵥ v) = max x.size (vecBitLengthMax v) := by rfl

@[simp]
lemma vecBitLengthMax_snoc {m : ℕ} (v : List.Vector ℕ m) (x : ℕ) :
    vecBitLengthMax (vecSnoc v x) = max (vecBitLengthMax v) x.size := by
  simp only [vecBitLengthMax_def, vecSnoc_toList]
  induction v.toList with
  | nil => simp
  | cons a l ih => simp [ih, Nat.max_assoc]

private lemma list_foldr_max_size_ge {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x.size ≤ l.foldr (fun y acc ↦ max y.size acc) 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

private lemma list_foldr_max_size_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x.size ≤ b) :
    l.foldr (fun y acc ↦ max y.size acc) 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

/-- Each entry's binary length is bounded by `Computability.vecBitLengthMax`. -/
lemma get_size_le_vecBitLengthMax {m : ℕ} (v : List.Vector ℕ m) (i : Fin m) :
    (v.get i).size ≤ vecBitLengthMax v := by
  rw [vecBitLengthMax_def]
  have hi : i.1 < v.toList.length := by simp [v.toList_length]
  have hmem : v.get i ∈ v.toList := List.getElem_mem hi
  exact list_foldr_max_size_ge hmem

/-- Upper-bound characterization of `Computability.vecBitLengthMax`. -/
lemma vecBitLengthMax_le_iff {m : ℕ} (v : List.Vector ℕ m) (b : ℕ) :
    vecBitLengthMax v ≤ b ↔ ∀ i : Fin m, (v.get i).size ≤ b := by
  constructor
  · intro h i
    exact le_trans (get_size_le_vecBitLengthMax v i) h
  · intro h
    rw [vecBitLengthMax_def]
    refine list_foldr_max_size_le fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < m := by simpa [v.toList_length] using hk
    exact h ⟨k, hk'⟩

/-- The maximum binary length is bounded by the sum of binary lengths. -/
lemma vecBitLengthMax_le_vecBitLengthSum {m : ℕ} (v : List.Vector ℕ m) :
    vecBitLengthMax v ≤ vecBitLengthSum v := by
  rw [vecBitLengthMax_le_iff]
  exact get_size_le_vecBitLengthSum v

@[simp]
lemma length_encodeBinaryNat (n : ℕ) : (encodeBinaryNat n).length = n.size := by
  rw [encodeBinaryNat_def, Nat.size_eq_bits_len]

/-- Canonical prefix-free binary encoding of an `m`-tuple of natural numbers. -/
def encodeBinaryNatVec (m : ℕ) (v : List.Vector ℕ m) : List Bool :=
  encodeBinaryNatList v.toList

/-- Definitional unfolding of `Computability.encodeBinaryNatVec`. -/
lemma encodeBinaryNatVec_def (m : ℕ) (v : List.Vector ℕ m) :
    encodeBinaryNatVec m v = encodeBinaryNatList v.toList := by rfl

/-- The prefix-free binary encoding `Computability.encodeBinaryNatVec` of `m`-tuples of natural
numbers is injective. -/
theorem encodeBinaryNatVec_injective (m : ℕ) : Function.Injective (encodeBinaryNatVec m) := by
  intro v₁ v₂ h
  exact List.Vector.toList_injective (encodeBinaryNatList_injective h)

private lemma length_encodeBinaryNatList (l : List ℕ) :
    (encodeBinaryNatList l).length = 2 * (l.map Nat.size).sum + 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, List.length_flatMap,
      ih, List.map_cons, List.sum_cons, List.length_cons]
    have hmap : ((encodeBinaryNat a).map fun b ↦ ([true, b] : List Bool).length).sum =
        2 * a.size := by
      have hfn : (fun b : Bool ↦ ([true, b] : List Bool).length) = fun _ ↦ 2 := by
        funext b; rfl
      rw [hfn, List.map_const', List.sum_replicate, smul_eq_mul, length_encodeBinaryNat]
      ring
    rw [hmap]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Exact bit length of `Computability.encodeBinaryNatVec m v`: `2 * vecBitLengthSum v + 2 * m`. -/
theorem length_encodeBinaryNatVec {m : ℕ} (v : List.Vector ℕ m) :
    (encodeBinaryNatVec m v).length = 2 * vecBitLengthSum v + 2 * m := by
  rw [encodeBinaryNatVec_def, length_encodeBinaryNatList, v.toList_length]
  have hsum : (v.toList.map Nat.size).sum = vecBitLengthSum v := by
    rw [vecBitLengthSum_def]
    induction m with
    | zero =>
      cases v using List.Vector.casesOn
      simp
    | succ k ih =>
      cases v using List.Vector.casesOn with
      | cons a w =>
        simp [Fin.sum_univ_succ, ih w]
  rw [hsum]

/-- Multivariate polynomial-time computable functions `FP` on `List.Vector ℕ m → ℕ`, via the
canonical binary encodings `Computability.encodeBinaryNatVec` and
`Computability.encodeBinaryNat`. -/
def FPTime {m : ℕ} (f : List.Vector ℕ m → ℕ) : Prop :=
  ComputableInPolyTime (encodeBinaryNatVec m) encodeBinaryNat f

/-- Definitional unfolding of `Computability.FPTime`. -/
lemma fpTime_def {m : ℕ} (f : List.Vector ℕ m → ℕ) :
    FPTime f = ComputableInPolyTime (encodeBinaryNatVec m) encodeBinaryNat f := by rfl

/-- Characterization of `Computability.FPTime`. -/
@[simp]
lemma fpTime_iff {m : ℕ} {f : List.Vector ℕ m → ℕ} :
    FPTime f ↔ ComputableInPolyTime (encodeBinaryNatVec m) encodeBinaryNat f := Iff.rfl

/-- Two-sorted polynomial-time computability for functions `f(xs; ys)` of normal and safe
natural-number vectors. -/
def FPTimeTwoSorted {m n : ℕ} (f : List.Vector ℕ m → List.Vector ℕ n → ℕ) : Prop :=
  ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) (encodeBinaryNatVec n))
    encodeBinaryNat (fun p ↦ f p.1 p.2)

/-- Definitional unfolding of `Computability.FPTimeTwoSorted`. -/
lemma fpTimeTwoSorted_def {m n : ℕ} (f : List.Vector ℕ m → List.Vector ℕ n → ℕ) :
    FPTimeTwoSorted f =
      ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) (encodeBinaryNatVec n))
        encodeBinaryNat (fun p ↦ f p.1 p.2) := by rfl

/-- Characterization of `Computability.FPTimeTwoSorted`. -/
@[simp]
lemma fpTimeTwoSorted_iff {m n : ℕ} {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} :
    FPTimeTwoSorted f ↔
      ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) (encodeBinaryNatVec n))
        encodeBinaryNat (fun p ↦ f p.1 p.2) := Iff.rfl

/-! ### Section 4: The Bellantoni-Cook Safe-Normal Function Algebra -/

/-- Bellantoni and Cook's two-sorted function algebra `B` generated by initial functions (`0`,
normal and safe projections, binary successors `s₀, s₁`, binary predecessor `p`, and three-way
conditional `cond`) and closed under simultaneous safe composition and safe recursion on
notation. -/
inductive BellantoniCook :
    ∀ {m n : ℕ}, (List.Vector ℕ m → List.Vector ℕ n → ℕ) → Prop
  | zero :
      BellantoniCook (m := 0) (n := 0) (fun _ _ ↦ 0)
  | projNormal {m n : ℕ} (j : Fin m) :
      BellantoniCook (m := m) (n := n) (fun xs _ ↦ xs.get j)
  | projSafe {m n : ℕ} (j : Fin n) :
      BellantoniCook (m := m) (n := n) (fun _ ys ↦ ys.get j)
  | succ (b : Bool) :
      BellantoniCook (m := 0) (n := 1) (fun _ ys ↦ bcSucc b ys.head)
  | pred :
      BellantoniCook (m := 0) (n := 1) (fun _ ys ↦ bcPred ys.head)
  | cond :
      BellantoniCook (m := 0) (n := 4)
        (fun _ ys ↦ bcCond (ys.get 0) (ys.get 1) (ys.get 2) (ys.get 3))
  | comp {r s m n : ℕ}
      {h : List.Vector ℕ r → List.Vector ℕ s → ℕ}
      {gs : Fin r → List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
      {ts : Fin s → List.Vector ℕ m → List.Vector ℕ n → ℕ}
      (hh : BellantoniCook h)
      (hgs : ∀ i, BellantoniCook (gs i))
      (hts : ∀ j, BellantoniCook (ts j)) :
      BellantoniCook (fun xs ys ↦
        h (List.Vector.ofFn fun i ↦ gs i xs List.Vector.nil)
          (List.Vector.ofFn fun j ↦ ts j xs ys))
  | srec {m n : ℕ}
      {g : List.Vector ℕ m → List.Vector ℕ n → ℕ}
      {h₀ h₁ : List.Vector ℕ (m + 1) → List.Vector ℕ (n + 1) → ℕ}
      (hg : BellantoniCook g)
      (hh₀ : BellantoniCook h₀)
      (hh₁ : BellantoniCook h₁) :
      BellantoniCook (safeRecOnNotation g h₀ h₁)

namespace BellantoniCook

/-- Extensionality for `Computability.BellantoniCook`. -/
theorem of_eq {m n : ℕ} {f g : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) (h : ∀ xs ys, f xs ys = g xs ys) : BellantoniCook g := by
  have hfg : f = g := funext fun xs ↦ funext fun ys ↦ h xs ys
  exact hfg ▸ hf

/-- Constant zero function at arbitrary arity `(m; n)`. -/
theorem constZero (m n : ℕ) :
    BellantoniCook (m := m) (n := n) (fun _ _ ↦ 0) := by
  refine (BellantoniCook.comp BellantoniCook.zero
    (gs := fun i : Fin 0 ↦ i.elim0) (ts := fun j : Fin 0 ↦ j.elim0)
    (fun i ↦ i.elim0) (fun j ↦ j.elim0)).of_eq ?_
  intro xs ys
  rfl

/-- Single-argument safe composition along the last normal parameter. -/
theorem compNormal {m n : ℕ}
    {f : List.Vector ℕ (m + 1) → List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    (hf : BellantoniCook f) (hg : BellantoniCook g) :
    BellantoniCook (fun xs ys ↦ f (vecSnoc xs (g xs List.Vector.nil)) ys) := by
  let gs : Fin (m + 1) → List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    Fin.lastCases g (fun i xs _ ↦ xs.get i)
  have hgs : ∀ i, BellantoniCook (gs i) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [gs] using hg
    · intro j
      simpa [gs] using (BellantoniCook.projNormal (m := m) (n := 0) j)
  refine (BellantoniCook.comp hf hgs
    (ts := fun j _ ys ↦ ys.get j) (fun j ↦ BellantoniCook.projSafe j)).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i ↦ gs i xs List.Vector.nil) =
      vecSnoc xs (g xs List.Vector.nil) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [gs]
    · intro j
      simp [gs]
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get j) = ys := by
    ext j
    simp
  rw [h1, h2]

/-- Single-argument safe composition along the first normal parameter (`cut_□`). -/
theorem compNormalHead {m n : ℕ}
    {f : List.Vector ℕ (m + 1) → List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    (hf : BellantoniCook f) (hg : BellantoniCook g) :
    BellantoniCook (fun xs ys ↦ f (g xs List.Vector.nil ::ᵥ xs) ys) := by
  let gs : Fin (m + 1) → List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    Fin.cases g (fun i xs _ ↦ xs.get i)
  have hgs : ∀ i, BellantoniCook (gs i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [gs] using hg
    · intro j
      simpa [gs] using (BellantoniCook.projNormal (m := m) (n := 0) j)
  refine (BellantoniCook.comp hf hgs
    (ts := fun j _ ys ↦ ys.get j) (fun j ↦ BellantoniCook.projSafe j)).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i ↦ gs i xs List.Vector.nil) =
      g xs List.Vector.nil ::ᵥ xs := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [gs]
    · intro j
      simp [gs]
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get j) = ys := by
    ext j
    simp
  rw [h1, h2]

/-- Single-argument safe composition along the last safe parameter (`cut_N`). -/
theorem compSafe {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ}
    {g : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) (hg : BellantoniCook g) :
    BellantoniCook (fun xs ys ↦ f xs (vecSnoc ys (g xs ys))) := by
  let ts : Fin (n + 1) → List.Vector ℕ m → List.Vector ℕ n → ℕ :=
    Fin.lastCases g (fun j _ ys ↦ ys.get j)
  have hts : ∀ j, BellantoniCook (ts j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [ts] using hg
    · intro i
      simpa [ts] using (BellantoniCook.projSafe (m := m) (n := n) i)
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i) (fun i ↦ BellantoniCook.projNormal i) hts).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i) = xs := by
    ext i
    simp
  have h2 : List.Vector.ofFn (fun j ↦ ts j xs ys) = vecSnoc ys (g xs ys) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [ts]
    · intro i
      simp [ts]
  rw [h1, h2]

/-- Closure under normal weakening (`wk_□`). -/
theorem weakenNormal {m n : ℕ} {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) ys ↦ f xs.tail ys) := by
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i.succ)
    (fun i ↦ BellantoniCook.projNormal i.succ)
    (ts := fun j _ ys ↦ ys.get j)
    (fun j ↦ BellantoniCook.projSafe j)).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i.succ) = xs.tail := by
    ext i
    simp
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get j) = ys := by
    ext j
    simp
  rw [h1, h2]

/-- Closure under safe weakening (`wk_N`). -/
theorem weakenSafe {m n : ℕ} {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun xs (ys : List.Vector ℕ (n + 1)) ↦ f xs (vecInit ys)) := by
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i)
    (fun i ↦ BellantoniCook.projNormal i)
    (ts := fun j _ ys ↦ ys.get j.castSucc)
    (fun j ↦ BellantoniCook.projSafe j.castSucc)).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i) = xs := by
    ext i
    simp
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get j.castSucc) = vecInit ys := by
    ext j
    simp
  rw [h1, h2]

/-- Closure under swapping adjacent normal parameters (`exch_□`). -/
theorem swapNormal {m n : ℕ} (k : ℕ) (hk : k + 1 < m)
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ f (vecSwap k hk xs) ys) := by
  let idx : Fin m → Fin m := fun i ↦
    if i.1 = k then ⟨k + 1, hk⟩
    else if i.1 = k + 1 then ⟨k, by omega⟩
    else i
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get (idx i))
    (fun i ↦ BellantoniCook.projNormal (idx i))
    (ts := fun j _ ys ↦ ys.get j)
    (fun j ↦ BellantoniCook.projSafe j)).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get (idx i)) = vecSwap k hk xs := by
    ext i
    simp only [List.Vector.get_ofFn, vecSwap_get, idx]
    split_ifs <;> rfl
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get j) = ys := by
    ext j
    simp
  rw [h1, h2]

/-- Closure under swapping adjacent safe parameters (`exch_N`). -/
theorem swapSafe {m n : ℕ} (k : ℕ) (hk : k + 1 < n)
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ f xs (vecSwap k hk ys)) := by
  let idx : Fin n → Fin n := fun i ↦
    if i.1 = k then ⟨k + 1, hk⟩
    else if i.1 = k + 1 then ⟨k, by omega⟩
    else i
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i)
    (fun i ↦ BellantoniCook.projNormal i)
    (ts := fun j _ ys ↦ ys.get (idx j))
    (fun j ↦ BellantoniCook.projSafe (idx j))).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i) = xs := by
    ext i
    simp
  have h2 : List.Vector.ofFn (fun j : Fin n ↦ ys.get (idx j)) = vecSwap k hk ys := by
    ext j
    simp only [List.Vector.get_ofFn, vecSwap_get, idx]
    split_ifs <;> rfl
  rw [h1, h2]

/-- Moving a normal argument into safe position (`□_l`). -/
theorem boxLeft {m n : ℕ} {f : List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) ys ↦ f xs.tail (vecSnoc ys xs.head)) := by
  let ts : Fin (n + 1) → List.Vector ℕ (m + 1) → List.Vector ℕ n → ℕ :=
    Fin.lastCases (fun xs _ ↦ xs.get 0) (fun j _ ys ↦ ys.get j)
  have hts : ∀ j, BellantoniCook (ts j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [ts] using (BellantoniCook.projNormal (m := m + 1) (n := n) 0)
    · intro i
      simpa [ts] using (BellantoniCook.projSafe (m := m + 1) (n := n) i)
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i.succ)
    (fun i ↦ BellantoniCook.projNormal i.succ) hts).of_eq ?_
  intro xs ys
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i.succ) = xs.tail := by
    ext i
    simp
  have h2 : List.Vector.ofFn (fun j ↦ ts j xs ys) = vecSnoc ys xs.head := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [ts, List.Vector.get_zero]
    · intro i
      simp [ts]
  rw [h1, h2]

/-- Closure under composing with `bcSucc b` on the output. -/
theorem comp_bcSucc {m n : ℕ} (b : Bool) {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ bcSucc b (f xs ys)) := by
  refine (BellantoniCook.comp (BellantoniCook.succ b)
    (gs := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)
    (ts := fun _ ↦ f) (fun _ ↦ hf)).of_eq ?_
  intro xs ys
  simp

/-- Closure under composing with `bcPred` on the output. -/
theorem comp_bcPred {m n : ℕ} {f : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ bcPred (f xs ys)) := by
  refine (BellantoniCook.comp BellantoniCook.pred
    (gs := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)
    (ts := fun _ ↦ f) (fun _ ↦ hf)).of_eq ?_
  intro xs ys
  simp

/-- Closure under three-way conditional `bcCond` applied to four `BellantoniCook` functions. -/
theorem comp_bcCond {m n : ℕ} {w f₀ f₁ f₂ : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hw : BellantoniCook w) (hf₀ : BellantoniCook f₀)
    (hf₁ : BellantoniCook f₁) (hf₂ : BellantoniCook f₂) :
    BellantoniCook (fun xs ys ↦ bcCond (w xs ys) (f₀ xs ys) (f₁ xs ys) (f₂ xs ys)) := by
  let ts : Fin 4 → List.Vector ℕ m → List.Vector ℕ n → ℕ
    | ⟨0, _⟩ => w
    | ⟨1, _⟩ => f₀
    | ⟨2, _⟩ => f₁
    | ⟨3, _⟩ => f₂
  have hts : ∀ j, BellantoniCook (ts j) := by
    intro j
    fin_cases j
    · exact hw
    · exact hf₀
    · exact hf₁
    · exact hf₂
  refine (BellantoniCook.comp BellantoniCook.cond
    (gs := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0) hts).of_eq ?_
  intro xs ys
  rfl

end BellantoniCook

end Computability
