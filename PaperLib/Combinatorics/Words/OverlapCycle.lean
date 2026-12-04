module

public import PaperLib.Combinatorics.Quiver.Eulerian
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic

/-!
# Overlap Cycles on Fixed-Length Words and Transition Quivers

This module develops fixed-length word slicing (`wordPrefix`, `wordSuffix`, `wordTail`,
`wordSplice`), left cyclic rotation (`wordRotateLeft`) and its greatest-common-divisor block
decomposition, $s$-overlap cycles (`IsOverlapCycle`, `HasOverlapCycle`), and the transition
quiver `OverlapTransitionVertex C s hs` reducing the existence of $s$-overlap cycles to Eulerian
circuits in finite directed multigraphs:

1. **Word slicing and cyclic rotation**: `wordPrefix`, `wordSuffix`, `wordTail`, `wordSplice`,
   `wordRotateLeft`, their algebraic simplification API, and the block-rotation lemma
   `wordRotateLeft_mul_gcd_eq`.
2. **Overlap cycles and transition quivers**: `IsOverlapCycle`, `HasOverlapCycle`,
   `OverlapTransitionVertex`, `isBalanced_overlapTransition_of_rotate_closed`, and
   `exists_closed_isEulerianTrail_overlapTransition_iff`.
3. **Rotation-cycle reachability**: `reachable_vertexOfPrefix_wordRotateLeft_sub`,
   `reachable_vertexOfPrefix_of_block_modify`, `reachable_vertexOfPrefix_update_single`, and
   `reachable_vertexOfPrefix_swap_adjacent`.
4. **Benchmark witnesses**: positive witnesses on `{01, 10}` (`s = 1`) and `Fin 3 → Fin 2`
   (`s = 2`), and a negative witness on permutations of `Fin 3` (`s = 2`).

## Main declarations

* `wordPrefix`, `wordSuffix`, `wordTail`, `wordSplice`, `wordRotateLeft`,
  `wordRotateLeft_mul_gcd_eq`
* `IsOverlapCycle`, `HasOverlapCycle`, `OverlapTransitionVertex`,
  `isBalanced_overlapTransition_of_rotate_closed`,
  `exists_closed_isEulerianTrail_overlapTransition_iff`
* `reachable_vertexOfPrefix_of_block_modify`, `reachable_vertexOfPrefix_update_single`,
  `reachable_vertexOfPrefix_swap_adjacent`
-/

@[expose] public section

open Finset
open scoped Quiver

namespace OverlapCycle

section WordSlicingAndRotation

variable {α : Type*}

/-- The `s`-prefix of a length-`n` word `X : Fin n → α` for `s ≤ n`. -/
def wordPrefix {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α) : Fin s → α :=
  fun i ↦ X ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩

/-- Unfolding equation for `wordPrefix`. -/
lemma wordPrefix_def {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α) :
    wordPrefix s hs X = fun i ↦ X ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ := rfl

/-- Coordinate evaluation of `wordPrefix`. -/
@[simp, grind =] theorem wordPrefix_apply {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α)
    (i : Fin s) : wordPrefix s hs X i = X ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ := rfl

/-- The `s`-suffix of a length-`n` word `X : Fin n → α` for `s ≤ n`. -/
def wordSuffix {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α) : Fin s → α :=
  fun i ↦ X ⟨n - s + i.1, by omega⟩

/-- Unfolding equation for `wordSuffix`. -/
lemma wordSuffix_def {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α) :
    wordSuffix s hs X = fun i ↦ X ⟨n - s + i.1, by omega⟩ := rfl

/-- Coordinate evaluation of `wordSuffix`. -/
@[simp, grind =] theorem wordSuffix_apply {n : ℕ} (s : ℕ) (hs : s ≤ n) (X : Fin n → α)
    (i : Fin s) : wordSuffix s hs X i = X ⟨n - s + i.1, by omega⟩ := rfl

/-- The `(n - s)`-tail of a length-`n` word `X : Fin n → α`. -/
def wordTail {n : ℕ} (s : ℕ) (X : Fin n → α) : Fin (n - s) → α :=
  fun i ↦ X ⟨s + i.1, by omega⟩

/-- Coordinate evaluation of `wordTail`. -/
@[simp, grind =] theorem wordTail_apply {n : ℕ} (s : ℕ) (X : Fin n → α) (i : Fin (n - s)) :
    wordTail s X i = X ⟨s + i.1, by omega⟩ := rfl

/-- Splicing an `s`-prefix `u` and an `(n - s)`-tail `w` into a length-`n` word for `s ≤ n`. -/
def wordSplice {n s : ℕ} (hs : s ≤ n) (u : Fin s → α) (w : Fin (n - s) → α) : Fin n → α :=
  fun i ↦ if h : i.1 < s then u ⟨i.1, h⟩ else w ⟨i.1 - s, by omega⟩

/-- The `s`-prefix of `wordSplice hs u w` is `u`. -/
@[simp] theorem wordPrefix_wordSplice {n s : ℕ} (hs : s ≤ n) (u : Fin s → α)
    (w : Fin (n - s) → α) : wordPrefix s hs (wordSplice hs u w) = u := by
  ext i
  simp [wordSplice, i.2]

/-- The `(n - s)`-tail of `wordSplice hs u w` is `w`. -/
@[simp] theorem wordTail_wordSplice {n s : ℕ} (hs : s ≤ n) (u : Fin s → α)
    (w : Fin (n - s) → α) : wordTail s (wordSplice hs u w) = w := by
  ext i
  have hnot : ¬ (s + i.1 < s) := by omega
  simp [wordSplice, hnot]

/-- Splicing the `s`-prefix and `(n - s)`-tail of `X` recovers `X`. -/
@[simp] theorem wordSplice_wordPrefix_wordTail {n s : ℕ} (hs : s ≤ n) (X : Fin n → α) :
    wordSplice hs (wordPrefix s hs X) (wordTail s X) = X := by
  ext i
  dsimp [wordSplice]
  split_ifs with h
  · rfl
  · have hi : s + (i.1 - s) = i.1 := by omega
    exact congrArg X (Fin.ext hi)

/-- Left cyclic rotation of a length-`n` word `X` by `k` steps, sending `i` to
`X ((i + k) mod n)`. -/
def wordRotateLeft (n k : ℕ) (X : Fin n → α) : Fin n → α :=
  fun i ↦ X ⟨(i.1 + k) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Unfolding equation for `wordRotateLeft`. -/
lemma wordRotateLeft_def (n k : ℕ) (X : Fin n → α) :
    wordRotateLeft n k X = fun i ↦ X ⟨(i.1 + k) % n, Nat.mod_lt _ (Fin.pos i)⟩ := rfl

/-- Coordinate evaluation of `wordRotateLeft`. -/
@[simp, grind =] theorem wordRotateLeft_apply (n k : ℕ) (X : Fin n → α) (i : Fin n) :
    wordRotateLeft n k X i = X ⟨(i.1 + k) % n, Nat.mod_lt _ (Fin.pos i)⟩ := rfl

/-- Rotating left by `0` steps leaves any word unchanged. -/
@[simp] theorem wordRotateLeft_zero (n : ℕ) (X : Fin n → α) : wordRotateLeft n 0 X = X := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- Rotating left by `a + b` steps equals rotating by `b` steps and then `a` steps. -/
theorem wordRotateLeft_add (n a b : ℕ) (X : Fin n → α) :
    wordRotateLeft n (a + b) X = wordRotateLeft n a (wordRotateLeft n b X) := by
  ext i
  simp [Nat.mod_add_mod, Nat.add_assoc]

/-- Rotating left by `n` steps leaves any length-`n` word unchanged. -/
@[simp] theorem wordRotateLeft_self (n : ℕ) (X : Fin n → α) : wordRotateLeft n n X = X := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- Rotating left by `q * n` steps leaves any length-`n` word unchanged. -/
@[simp] theorem wordRotateLeft_mul_self (n q : ℕ) (X : Fin n → α) :
    wordRotateLeft n (q * n) X = X := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, wordRotateLeft_add, wordRotateLeft_self, ih]

/-- Rotating left depends only on the shift count modulo `n`. -/
theorem wordRotateLeft_mod (n k : ℕ) (X : Fin n → α) :
    wordRotateLeft n (k % n) X = wordRotateLeft n k X := by
  conv_rhs => rw [← Nat.mod_add_div k n, Nat.mul_comm n (k / n)]
  rw [wordRotateLeft_add, wordRotateLeft_mul_self]

/-- Congruent shift counts modulo `n` induce equal left rotations. -/
theorem wordRotateLeft_congr_modEq {n a b : ℕ} (h : a ≡ b [MOD n]) (X : Fin n → α) :
    wordRotateLeft n a X = wordRotateLeft n b X := by
  rw [← wordRotateLeft_mod n a X, h, wordRotateLeft_mod]

/-- The `s`-prefix of `wordRotateLeft n (n - s) X` equals the `s`-suffix of `X`. -/
@[simp] theorem wordPrefix_wordRotateLeft_sub {n s : ℕ} (hs : s ≤ n) (X : Fin n → α) :
    wordPrefix s hs (wordRotateLeft n (n - s) X) = wordSuffix s hs X := by
  ext i
  have hn : 0 < n := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le i.2 hs)
  have hlt : i.1 + (n - s) < n := by omega
  have hfin : (⟨(i.1 + (n - s)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨n - s + i.1, by omega⟩ := by
    ext
    dsimp only
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  simpa only [wordPrefix_apply, wordRotateLeft_apply, wordSuffix_apply] using congrArg X hfin

/-- The `s`-suffix of `wordRotateLeft n s X` equals the `s`-prefix of `X`. -/
@[simp] theorem wordSuffix_wordRotateLeft {n s : ℕ} (hs : s ≤ n) (X : Fin n → α) :
    wordSuffix s hs (wordRotateLeft n s X) = wordPrefix s hs X := by
  ext i
  have hi : i.1 < n := Nat.lt_of_lt_of_le i.2 hs
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have heq : n - s + i.1 + s = i.1 + 1 * n := by omega
  have hfin : (⟨(n - s + i.1 + s) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.1, hi⟩ := by
    ext
    dsimp only
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simpa only [wordSuffix_apply, wordRotateLeft_apply, wordPrefix_apply] using congrArg X hfin

/-- Rotating left by `n - s` and then by `s` returns `X` for `s ≤ n`. -/
@[simp] theorem wordRotateLeft_add_sub_cancel {n s : ℕ} (hs : s ≤ n) (X : Fin n → α) :
    wordRotateLeft n s (wordRotateLeft n (n - s) X) = X := by
  rw [← wordRotateLeft_add, Nat.add_sub_cancel' hs, wordRotateLeft_self]

/-- Rotating left by `s` and then by `n - s` returns `X` for `s ≤ n`. -/
@[simp] theorem wordRotateLeft_sub_add_cancel {n s : ℕ} (hs : s ≤ n) (X : Fin n → α) :
    wordRotateLeft n (n - s) (wordRotateLeft n s X) = X := by
  rw [← wordRotateLeft_add, Nat.sub_add_cancel hs, wordRotateLeft_self]

/-- Left cyclic rotation by `k` is induced by a coordinate permutation of `Fin n`. -/
def rotateLeftPerm (n k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + k) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨(i.1 + (n - k % n)) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    ext
    have hlt : k % n < n := Nat.mod_lt k (Fin.pos i)
    have h1 : (i.1 + k) % n + (n - k % n) ≡ (i.1 + k) + (n - k % n) [MOD n] :=
      (Nat.mod_modEq (i.1 + k) n).add_right _
    have h2 : (i.1 + k) + (n - k % n) ≡ (i.1 + k % n) + (n - k % n) [MOD n] :=
      ((Nat.mod_modEq k n).symm.add_left i.1).add_right _
    have h3 : (i.1 + k % n) + (n - k % n) = i.1 + n := by omega
    have heq : (i.1 + k) % n + (n - k % n) ≡ i.1 + n [MOD n] := h1.trans (h3 ▸ h2)
    change ((i.1 + k) % n + (n - k % n)) % n = i.1
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    have hlt : k % n < n := Nat.mod_lt k (Fin.pos i)
    have h1 : (i.1 + (n - k % n)) % n + k ≡ (i.1 + (n - k % n)) + k % n [MOD n] :=
      (Nat.mod_modEq _ n).add (Nat.mod_modEq k n).symm
    have h2 : (i.1 + (n - k % n)) + k % n = i.1 + n := by omega
    have heq : (i.1 + (n - k % n)) % n + k ≡ i.1 + n [MOD n] := h2 ▸ h1
    change ((i.1 + (n - k % n)) % n + k) % n = i.1
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Left cyclic rotation preserves the multiset of letters of a word. -/
@[simp] theorem multiset_ofFn_wordRotateLeft (n k : ℕ) (X : Fin n → α) :
    Multiset.ofList (List.ofFn (wordRotateLeft n k X)) = Multiset.ofList (List.ofFn X) := by
  change Multiset.ofList (List.ofFn (X ∘ rotateLeftPerm n k)) = Multiset.ofList (List.ofFn X)
  exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm (rotateLeftPerm n k) X)

/-- Left cyclic rotation preserves the range (alphabet support) of a word. -/
@[simp] theorem range_wordRotateLeft (n k : ℕ) (X : Fin n → α) :
    Set.range (wordRotateLeft n k X) = Set.range X :=
  (rotateLeftPerm n k).surjective.range_comp X

/-- Left cyclic rotation preserves the sum of natural-number entries of a word. -/
theorem sum_wordRotateLeft (n k : ℕ) (X : Fin n → ℕ) :
    ∑ i : Fin n, wordRotateLeft n k X i = ∑ i : Fin n, X i :=
  Fintype.sum_equiv (rotateLeftPerm n k) _ X (fun _ ↦ rfl)

/-- **Block-rotation lemma**: for `0 < n` and `d = Nat.gcd n s`, partitioning a length-`n` word
`X` into `m = n / d` blocks of size `d`, any block shift `i * d` is realized by `j * s` for some
`j < m`. -/
theorem wordRotateLeft_mul_gcd_eq {n s : ℕ} (hn : 0 < n) (X : Fin n → α) (i : ℕ) :
    ∃ j < n / Nat.gcd n s,
      wordRotateLeft n (j * s) X = wordRotateLeft n (i * Nat.gcd n s) X := by
  set d := Nat.gcd n s
  set m := n / d
  set k := s / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n s)) hd_pos
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n s)
  have hkd : k * d = s := Nat.div_mul_cancel (Nat.gcd_dvd_right n s)
  have hbez : (d : ℤ) = (m : ℤ) * d * Nat.gcdA n s + (k : ℤ) * d * Nat.gcdB n s := by
    have hg := Nat.gcd_eq_gcd_ab n s
    have hmn : (n : ℤ) = m * d := by exact_mod_cast hmd.symm
    have hks : (s : ℤ) = k * d := by exact_mod_cast hkd.symm
    rw [hmn, hks] at hg
    exact hg
  have hcop : (1 : ℤ) = (m : ℤ) * Nat.gcdA n s + (k : ℤ) * Nat.gcdB n s := by
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
    apply mul_right_cancel₀ hd_ne
    calc (1 : ℤ) * d = d := one_mul _
      _ = (m : ℤ) * d * Nat.gcdA n s + (k : ℤ) * d * Nat.gcdB n s := hbez
      _ = ((m : ℤ) * Nat.gcdA n s + (k : ℤ) * Nat.gcdB n s) * d := by
          rw [add_mul, mul_right_comm (m : ℤ) d, mul_right_comm (k : ℤ) d]
  let j : ℕ := ((i : ℤ) * Nat.gcdB n s).natMod m
  have hj_lt : j < m := Int.natMod_lt hm_pos.ne'
  refine ⟨j, hj_lt, wordRotateLeft_congr_modEq ?_ X⟩
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
  have hj_eq : (j : ℤ) = ((i : ℤ) * Nat.gcdB n s) % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm_ne)
  have hj_mod : (j : ℤ) ≡ (i : ℤ) * Nat.gcdB n s [ZMOD m] := by
    rw [Int.ModEq, hj_eq, Int.emod_emod]
  have hk_mul : (k : ℤ) * Nat.gcdB n s = 1 - (m : ℤ) * Nat.gcdA n s := by
    rw [hcop, add_sub_cancel_left]
  have hjk_mod : ((j * k : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD m] := by
    push_cast
    calc (j : ℤ) * k
        ≡ ((i : ℤ) * Nat.gcdB n s) * k [ZMOD m] := hj_mod.mul_right k
      _ = (i : ℤ) * ((k : ℤ) * Nat.gcdB n s) := by rw [mul_assoc, mul_comm (Nat.gcdB n s) k]
      _ = (i : ℤ) * (1 - (m : ℤ) * Nat.gcdA n s) := by rw [hk_mul]
      _ = (i : ℤ) + (m : ℤ) * (-(i * Nat.gcdA n s)) := by
          rw [mul_sub, mul_one, sub_eq_add_neg, mul_neg, ← mul_assoc, mul_comm (i : ℤ) m, mul_assoc]
      _ ≡ (i : ℤ) [ZMOD m] := Int.modEq_add_fac_self
  have hjk_nat : j * k ≡ i [MOD m] := Int.natCast_modEq_iff.mp hjk_mod
  have hjkd_nat : j * k * d ≡ i * d [MOD n] := by
    rw [Nat.ModEq, ← hmd, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * d) hjk_nat
  calc j * s = (j * k) * d := by rw [← hkd, Nat.mul_assoc]
    _ ≡ i * d [MOD n] := hjkd_nat

end WordSlicingAndRotation

section OverlapCyclesAndTransitionQuiver

variable {α : Type*} {n : ℕ}

/-- A bijection `f : Fin C.card ≃ C` is an `$s$-overlap cycle` on `C : Finset (Fin n → α)` if
for every cyclic index `i : Fin C.card`, the `s`-suffix of `f i` equals the `s`-prefix of the
cyclic successor `f ((i + 1) mod C.card)`. -/
def IsOverlapCycle (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (f : Fin C.card ≃ C) : Prop :=
  ∀ i : Fin C.card,
    wordSuffix s hs (f i).1 = wordPrefix s hs (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩).1

/-- Unfolding characterization of `IsOverlapCycle`. -/
lemma isOverlapCycle_def (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (f : Fin C.card ≃ C) :
    IsOverlapCycle C s hs f =
      ∀ i : Fin C.card,
        wordSuffix s hs (f i).1 =
          wordPrefix s hs (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩).1 := rfl

/-- `C : Finset (Fin n → α)` admits an `$s$-overlap cycle` if there exists a cyclic ordering of
`C` satisfying `IsOverlapCycle`. -/
def HasOverlapCycle (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) : Prop :=
  Nonempty { f : Fin C.card ≃ C // IsOverlapCycle C s hs f }

/-- Unfolding characterization of `HasOverlapCycle`. -/
lemma hasOverlapCycle_def (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) :
    HasOverlapCycle C s hs = Nonempty { f : Fin C.card ≃ C // IsOverlapCycle C s hs f } := rfl

/-- An empty collection of words vacuously admits an `$s$-overlap cycle`. -/
@[simp] theorem hasOverlapCycle_empty (s : ℕ) (hs : s ≤ n) :
    HasOverlapCycle (∅ : Finset (Fin n → α)) s hs :=
  ⟨⟨⟨fun i ↦ Fin.elim0 i, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
    fun i ↦ Fin.elim0 i, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩,
    fun i ↦ Fin.elim0 i⟩⟩

/-- Transferring `HasOverlapCycle` from a `Finset` of words to any equivalent type `β`. -/
theorem hasOverlapCycle_iff_exists_equiv {β : Type*} [Fintype β]
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) (e : β ≃ C) :
    HasOverlapCycle C s hs ↔
      ∃ g : Fin (Fintype.card β) ≃ β,
        ∀ i : Fin (Fintype.card β),
          wordSuffix s hs (e (g i)).1 =
            wordPrefix s hs (e (g ⟨(i.1 + 1) % Fintype.card β, Nat.mod_lt _ i.pos⟩)).1 := by
  have hcard : Fintype.card β = C.card := (Fintype.card_congr e).trans (Fintype.card_coe C)
  constructor
  · rintro ⟨⟨f, hf⟩⟩
    let g : Fin (Fintype.card β) ≃ β :=
      (Fin.castOrderIso hcard).toEquiv.trans (f.trans e.symm)
    refine ⟨g, fun i ↦ ?_⟩
    have hi : (Fin.castOrderIso hcard).toEquiv
        ⟨(i.1 + 1) % Fintype.card β, Nat.mod_lt _ i.pos⟩ =
        ⟨(((Fin.castOrderIso hcard).toEquiv i).1 + 1) % C.card,
          Nat.mod_lt _ ((Fin.castOrderIso hcard).toEquiv i).pos⟩ := by
      ext
      simp [hcard]
    simpa [g, hi] using hf ((Fin.castOrderIso hcard).toEquiv i)
  · rintro ⟨g, hg⟩
    let f : Fin C.card ≃ C :=
      (Fin.castOrderIso hcard.symm).toEquiv.trans (g.trans e)
    refine ⟨⟨f, fun i ↦ ?_⟩⟩
    have hi : (Fin.castOrderIso hcard.symm).toEquiv
        ⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩ =
        ⟨(((Fin.castOrderIso hcard.symm).toEquiv i).1 + 1) % Fintype.card β,
          Nat.mod_lt _ ((Fin.castOrderIso hcard.symm).toEquiv i).pos⟩ := by
      ext
      simp [hcard]
    simpa [f, hi] using hg ((Fin.castOrderIso hcard.symm).toEquiv i)

/-- Vertex type of the `$s$-overlap transition quiver` of `C`: length-`s` words appearing as
an `s`-prefix or `s`-suffix of some word in `C`. -/
def OverlapTransitionVertex (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) : Type _ :=
  { u : Fin s → α // ∃ X ∈ C, wordPrefix s hs X = u ∨ wordSuffix s hs X = u }

/-- Extensionality for `OverlapTransitionVertex`. -/
@[ext] theorem OverlapTransitionVertex.ext {C : Finset (Fin n → α)} {s : ℕ} {hs : s ≤ n}
    {u v : OverlapTransitionVertex C s hs} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Decidable equality on `OverlapTransitionVertex C s hs`. -/
instance instDecidableEqOverlapTransitionVertex [DecidableEq α]
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) :
    DecidableEq (OverlapTransitionVertex C s hs) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) ⟨OverlapTransitionVertex.ext, fun h ↦ h ▸ rfl⟩

/-- Quiver structure on `OverlapTransitionVertex C s hs`: arrows from `u` to `v` are words
`X ∈ C` with `s`-prefix `u` and `s`-suffix `v`. -/
instance instQuiverOverlapTransitionVertex (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) :
    Quiver (OverlapTransitionVertex C s hs) where
  Hom u v := { X : Fin n → α // X ∈ C ∧ wordPrefix s hs X = u.1 ∧ wordSuffix s hs X = v.1 }

/-- Finite enumeration of `OverlapTransitionVertex C s hs`. -/
instance instFintypeOverlapTransitionVertex [DecidableEq α]
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) :
    Fintype (OverlapTransitionVertex C s hs) := by
  let S : Finset (Fin s → α) := C.image (wordPrefix s hs) ∪ C.image (wordSuffix s hs)
  have e : OverlapTransitionVertex C s hs ≃ S :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, by
        simp only [S, mem_union, mem_image]
        rcases hu with ⟨X, hX, rfl | rfl⟩
        · exact .inl ⟨X, hX, rfl⟩
        · exact .inr ⟨X, hX, rfl⟩⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, by
        simp only [S, mem_union, mem_image] at hu
        rcases hu with ⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩
        · exact ⟨X, hX, .inl rfl⟩
        · exact ⟨X, hX, .inr rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.ofEquiv S e.symm

/-- Finite enumeration of arrows `u ⟶ v` in `OverlapTransitionVertex C s hs`. -/
instance instFintypeHomOverlapTransitionVertex [DecidableEq α]
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (u v : OverlapTransitionVertex C s hs) :
    Fintype (u ⟶ v) := by
  let S : Finset (Fin n → α) :=
    C.filter fun X ↦ wordPrefix s hs X = u.1 ∧ wordSuffix s hs X = v.1
  have e : (u ⟶ v) ≃ S :=
    { toFun := fun ⟨X, hX, hu, hv⟩ ↦ ⟨X, mem_filter.mpr ⟨hX, hu, hv⟩⟩
      invFun := fun ⟨X, hX⟩ ↦
        let h := mem_filter.mp hX
        ⟨X, h.1, h.2.1, h.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.ofEquiv S e.symm

/-- The transition vertex given by the `s`-prefix of `X ∈ C`. -/
def vertexOfPrefix (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (X : Fin n → α) (hX : X ∈ C) : OverlapTransitionVertex C s hs :=
  ⟨wordPrefix s hs X, X, hX, .inl rfl⟩

/-- Underlying length-`s` word of `vertexOfPrefix C s hs X hX`. -/
@[simp, grind =] theorem val_vertexOfPrefix (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (X : Fin n → α) (hX : X ∈ C) :
    (vertexOfPrefix C s hs X hX).1 = wordPrefix s hs X := rfl

/-- The transition vertex given by the `s`-suffix of `X ∈ C`. -/
def vertexOfSuffix (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (X : Fin n → α) (hX : X ∈ C) : OverlapTransitionVertex C s hs :=
  ⟨wordSuffix s hs X, X, hX, .inr rfl⟩

/-- Underlying length-`s` word of `vertexOfSuffix C s hs X hX`. -/
@[simp, grind =] theorem val_vertexOfSuffix (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (X : Fin n → α) (hX : X ∈ C) :
    (vertexOfSuffix C s hs X hX).1 = wordSuffix s hs X := rfl

/-- Every word `X ∈ C` defines a directed arrow from `vertexOfPrefix C s hs X hX` to
`vertexOfSuffix C s hs X hX`. -/
def arrowOfWord (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (X : Fin n → α) (hX : X ∈ C) :
    vertexOfPrefix C s hs X hX ⟶ vertexOfSuffix C s hs X hX :=
  ⟨X, hX, rfl, rfl⟩

/-- Every vertex of `OverlapTransitionVertex C s hs` is active. -/
theorem isActive_overlapTransitionVertex (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (u : OverlapTransitionVertex C s hs) : Quiver.IsActive u := by
  rcases u with ⟨u, X, hX, rfl | rfl⟩
  · exact .of_hom_left (arrowOfWord C s hs X hX)
  · exact .of_hom_right (arrowOfWord C s hs X hX)

private lemma wordRotateLeft_sub_mem_of_rotate_closed
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (hrot : ∀ Y ∈ C, wordRotateLeft n s Y ∈ C) (X : Fin n → α) (hX : X ∈ C) :
    wordRotateLeft n (n - s) X ∈ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hX
  · have hiter : ∀ k : ℕ, ∀ Y ∈ C, wordRotateLeft n (k * s) Y ∈ C := by
      intro k
      induction k with
      | zero => intro Y hY; simpa using hY
      | succ k ih =>
        intro Y hY
        rw [Nat.succ_mul, Nat.add_comm, wordRotateLeft_add]
        exact hrot _ (ih Y hY)
    have hmod : (n - 1) * s ≡ n - s [MOD n] := by
      apply Nat.ModEq.add_right_cancel' s
      rw [Nat.ModEq, ← Nat.add_one_mul, Nat.sub_add_cancel hn, Nat.sub_add_cancel hs,
        Nat.mul_mod_right, Nat.mod_self]
    rw [← wordRotateLeft_congr_modEq hmod X]
    exact hiter (n - 1) X hX

/-- If `C` is closed under `wordRotateLeft n s`, then its transition quiver is balanced. -/
theorem isBalanced_overlapTransition_of_rotate_closed
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (hrot : ∀ X ∈ C, wordRotateLeft n s X ∈ C) :
    Quiver.IsBalanced (OverlapTransitionVertex C s hs) := by
  classical
  have hrot_sub : ∀ X ∈ C, wordRotateLeft n (n - s) X ∈ C :=
    wordRotateLeft_sub_mem_of_rotate_closed C s hs hrot
  rw [Quiver.isBalanced_iff]
  intro u
  rw [Quiver.inDegree_eq_sum_card, Quiver.outDegree_eq_sum_card, ← Fintype.card_sigma,
    ← Fintype.card_sigma]
  let eIn : (Σ v : OverlapTransitionVertex C s hs, v ⟶ u) ≃
      { X : Fin n → α // X ∈ C ∧ wordSuffix s hs X = u.1 } :=
    { toFun := fun ⟨_, X, hX, _, hu⟩ ↦ ⟨X, hX, hu⟩
      invFun := fun ⟨X, hX, hu⟩ ↦ ⟨vertexOfPrefix C s hs X hX, ⟨X, hX, rfl, hu⟩⟩
      left_inv := fun ⟨v, X, hX, hv, hu⟩ ↦ by
        have hv' : vertexOfPrefix C s hs X hX = v := OverlapTransitionVertex.ext hv
        subst hv'
        rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eOut : (Σ v : OverlapTransitionVertex C s hs, u ⟶ v) ≃
      { Y : Fin n → α // Y ∈ C ∧ wordPrefix s hs Y = u.1 } :=
    { toFun := fun ⟨_, Y, hY, hu, _⟩ ↦ ⟨Y, hY, hu⟩
      invFun := fun ⟨Y, hY, hu⟩ ↦ ⟨vertexOfSuffix C s hs Y hY, ⟨Y, hY, hu, rfl⟩⟩
      left_inv := fun ⟨v, Y, hY, hu, hv⟩ ↦ by
        have hv' : vertexOfSuffix C s hs Y hY = v := OverlapTransitionVertex.ext hv
        subst hv'
        rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eRot : { X : Fin n → α // X ∈ C ∧ wordSuffix s hs X = u.1 } ≃
      { Y : Fin n → α // Y ∈ C ∧ wordPrefix s hs Y = u.1 } :=
    { toFun := fun ⟨X, hX, hu⟩ ↦
        ⟨wordRotateLeft n (n - s) X, hrot_sub X hX, (wordPrefix_wordRotateLeft_sub hs X).trans hu⟩
      invFun := fun ⟨Y, hY, hu⟩ ↦
        ⟨wordRotateLeft n s Y, hrot Y hY, (wordSuffix_wordRotateLeft hs Y).trans hu⟩
      left_inv := fun ⟨X, _, _⟩ ↦ Subtype.ext (wordRotateLeft_add_sub_cancel hs X)
      right_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (wordRotateLeft_sub_add_cancel hs Y) }
  exact Fintype.card_congr ((eIn.trans eRot).trans eOut.symm)

private def totalOverlapEquiv (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) :
    Quiver.Total (OverlapTransitionVertex C s hs) ≃ C where
  toFun a := ⟨a.hom.1, a.hom.2.1⟩
  invFun c := ⟨vertexOfPrefix C s hs c.1 c.2, vertexOfSuffix C s hs c.1 c.2,
    arrowOfWord C s hs c.1 c.2⟩
  left_inv a := by
    rcases a with ⟨u, v, ⟨X, hX, hu, hv⟩⟩
    have hu' : vertexOfPrefix C s hs X hX = u := OverlapTransitionVertex.ext hu
    have hv' : vertexOfSuffix C s hs X hX = v := OverlapTransitionVertex.ext hv
    subst hu' hv'
    rfl
  right_inv c := rfl

private lemma right_getElem_last_toTotalList {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) (hp : 0 < p.toTotalList.length),
      (p.toTotalList[p.toTotalList.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one)).right = b
  | _, _, .nil, hp => by simp at hp
  | _, _, .cons _ _, _ => by simp [Quiver.Path.toTotalList_cons]

private lemma chain_toTotalList {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) (k : ℕ)
      (hk : k + 1 < p.toTotalList.length),
      (p.toTotalList[k]'(by omega)).right = (p.toTotalList[k + 1]'hk).left
  | a, _, .nil, k, hk => by simp at hk
  | a, c, @Quiver.Path.cons _ _ _ b _ p e, k, hk => by
    have hk_app : k + 1 < (p.toTotalList ++ [Quiver.Total.mk b c e]).length := by
      simpa [Quiver.Path.toTotalList_cons] using hk
    rw [List.length_append, List.length_singleton] at hk_app
    by_cases hk' : k + 1 < p.toTotalList.length
    · simp only [Quiver.Path.toTotalList_cons]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
      exact chain_toTotalList p k hk'
    · have hk_lt : k < p.toTotalList.length := by omega
      have hkeq : k + 1 = p.toTotalList.length := by omega
      have hright : (p.toTotalList[k]'hk_lt).right = b := by
        have hk_sub : k = p.toTotalList.length - 1 := by omega
        subst hk_sub
        exact right_getElem_last_toTotalList p (Nat.zero_lt_of_lt hk_lt)
      simp only [Quiver.Path.toTotalList_cons]
      rw [List.getElem_append_left hk_lt, hright]
      simp [hkeq]

private lemma left_getElem_zero_append {V : Type*} [Quiver V] (L₁ L₂ : List (Quiver.Total V))
    (h1 : 0 < L₁.length) (h12 : 0 < (L₁ ++ L₂).length) :
    ((L₁ ++ L₂)[0]'h12).left = (L₁[0]'h1).left := by
  cases L₁ with
  | nil => simp at h1
  | cons a t => rfl

private lemma left_getElem_zero_toTotalList {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) (hp : 0 < p.toTotalList.length),
      (p.toTotalList[0]'hp).left = a
  | _, _, .nil, hp => by simp at hp
  | _, _, .cons .nil f, _ => by simp
  | _, _, .cons (.cons p'' g) f, hp => by
    have h0 : 0 < (p''.cons g).toTotalList.length := by simp
    have ih := left_getElem_zero_toTotalList (p''.cons g) h0
    have h0' : 0 < ((p''.cons g).toTotalList ++ [Quiver.Total.mk _ _ f]).length := by
      simp [Quiver.Path.toTotalList_cons]
    have happ := left_getElem_zero_append (p''.cons g).toTotalList [Quiver.Total.mk _ _ f] h0 h0'
    simpa [Quiver.Path.toTotalList_cons] using happ.trans ih

private lemma head_and_last_toTotalList {V : Type*} [Quiver V]
    {a b : V} (p : Quiver.Path a b) (hp : 0 < p.toTotalList.length) :
    (p.toTotalList[0]'hp).left = a ∧
    (p.toTotalList[p.toTotalList.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one)).right = b :=
  ⟨left_getElem_zero_toTotalList p hp, right_getElem_last_toTotalList p hp⟩

private def castPath {V : Type*} [Quiver V] {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) : Quiver.Path a' b' := by
  subst ha hb
  exact p

@[simp] private lemma toTotalList_castPath {V : Type*} [Quiver V] {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (castPath ha hb p).toTotalList = p.toTotalList := by
  subst ha hb
  rfl

private lemma mem_vertices_left_of_mem_toTotalList {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) {e : Quiver.Total V},
      e ∈ p.toTotalList → e.left ∈ p.vertices
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons p' g, e, he => by
    rw [Quiver.Path.toTotalList_cons, List.mem_append, List.mem_singleton] at he
    rw [Quiver.Path.mem_vertices_cons]
    rcases he with he | rfl
    · exact .inl (mem_vertices_left_of_mem_toTotalList p' he)
    · exact .inl p'.end_mem_vertices

private def pathOfChain {V : Type*} [Quiver V] :
    ∀ (L : List (Quiver.Total V)) (hL : L ≠ [])
      (_hchain : ∀ k (hk : k + 1 < L.length), (L[k]'(by omega)).right = (L[k + 1]'hk).left),
      Quiver.Path (L[0]'(List.length_pos_of_ne_nil hL)).left
        (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.zero_lt_one)).right
  | [], hL, _ => False.elim (hL rfl)
  | [a], _, _ => a.hom.toPath
  | a :: b :: t, _, hchain => by
    have h01 : a.right = b.left := hchain 0 (by simp)
    have hne : b :: t ≠ [] := List.cons_ne_nil b t
    have hchain' : ∀ k (hk : k + 1 < (b :: t).length),
        ((b :: t)[k]'(by omega)).right = ((b :: t)[k + 1]'hk).left := by
      intro k hk
      have h1 : (a :: b :: t)[k + 1]'(by simp only [List.length_cons] at hk ⊢; omega) =
          (b :: t)[k]'(by omega) := List.getElem_cons_succ ..
      have h2 : (a :: b :: t)[k + 1 + 1]'(by simp only [List.length_cons] at hk ⊢; omega) =
          (b :: t)[k + 1]'hk := List.getElem_cons_succ ..
      rw [← h1, ← h2]
      exact hchain (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
    let p_tail := pathOfChain (b :: t) hne hchain'
    exact (castPath rfl h01 a.hom.toPath).comp p_tail

private lemma toTotalList_pathOfChain {V : Type*} [Quiver V] :
    ∀ (L : List (Quiver.Total V)) (hL : L ≠ [])
      (hchain : ∀ k (hk : k + 1 < L.length), (L[k]'(by omega)).right = (L[k + 1]'hk).left),
      (pathOfChain L hL hchain).toTotalList = L
  | [], hL, _ => False.elim (hL rfl)
  | [a], _, _ => by simp [pathOfChain]
  | a :: b :: u, _, hchain => by
    have h01 : a.right = b.left := hchain 0 (by simp)
    have hchain' : ∀ k (hk : k + 1 < (b :: u).length),
        ((b :: u)[k]'(by omega)).right = ((b :: u)[k + 1]'hk).left := by
      intro k hk
      have h1 : (a :: b :: u)[k + 1]'(by simp only [List.length_cons] at hk ⊢; omega) =
          (b :: u)[k]'(by omega) := List.getElem_cons_succ ..
      have h2 : (a :: b :: u)[k + 1 + 1]'(by simp only [List.length_cons] at hk ⊢; omega) =
          (b :: u)[k + 1]'hk := List.getElem_cons_succ ..
      rw [← h1, ← h2]
      exact hchain (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
    change ((castPath rfl h01 a.hom.toPath).comp
      (pathOfChain (b :: u) (List.cons_ne_nil b u) hchain')).toTotalList = a :: b :: u
    rw [Quiver.Path.toTotalList_comp, toTotalList_castPath,
      toTotalList_pathOfChain (b :: u) (List.cons_ne_nil b u) hchain']
    rcases a with ⟨x, y, f⟩
    simp

/-- For a nonempty `C : Finset (Fin n → α)` and `X₀ ∈ C`, `C` admits an `$s$-overlap cycle` if and
only if its transition quiver admits a closed Eulerian trail based at
`vertexOfPrefix C s hs X₀ hX₀`. -/
theorem exists_closed_isEulerianTrail_overlapTransition_iff
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) (X₀ : Fin n → α) (hX₀ : X₀ ∈ C) :
    HasOverlapCycle C s hs ↔
      ∃ p : Quiver.Path (vertexOfPrefix C s hs X₀ hX₀) (vertexOfPrefix C s hs X₀ hX₀),
        Quiver.IsEulerianTrail p := by
  classical
  let e := totalOverlapEquiv C s hs
  have hcard : Fintype.card (Quiver.Total (OverlapTransitionVertex C s hs)) = C.card :=
    (Fintype.card_congr e).trans (Fintype.card_coe C)
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨X₀, hX₀⟩
  constructor
  · rintro ⟨⟨f, hf⟩⟩
    let L : List (Quiver.Total (OverlapTransitionVertex C s hs)) :=
      List.ofFn fun i : Fin C.card ↦ e.symm (f i)
    have hL_ne : L ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
      exact hpos
    have hL_len : L.length = C.card := List.length_ofFn
    have hchain : ∀ k (hk : k + 1 < L.length), (L[k]'(by omega)).right = (L[k + 1]'hk).left := by
      intro k hk
      rw [hL_len] at hk
      simp only [L, List.getElem_ofFn, e, totalOverlapEquiv, Equiv.coe_fn_symm_mk,
        vertexOfSuffix, vertexOfPrefix]
      have hfin : (⟨((⟨k, by omega⟩ : Fin C.card).1 + 1) % C.card,
          Nat.mod_lt _ (⟨k, by omega⟩ : Fin C.card).pos⟩ : Fin C.card) = ⟨k + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      have hstep := hf ⟨k, by omega⟩
      rw [hfin] at hstep
      exact OverlapTransitionVertex.ext hstep
    let p₀ := pathOfChain L hL_ne hchain
    have hhead : (L[0]'(List.length_pos_of_ne_nil hL_ne)).left =
        vertexOfPrefix C s hs (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).2 := by
      simp only [L, List.getElem_ofFn, e, totalOverlapEquiv, Equiv.coe_fn_symm_mk,
        vertexOfPrefix]
      rfl
    have hlast : (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL_ne)
        Nat.zero_lt_one)).right =
        vertexOfPrefix C s hs (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).2 := by
      have hsub : L.length - 1 < C.card := by omega
      simp only [L, List.getElem_ofFn, e, totalOverlapEquiv, Equiv.coe_fn_symm_mk,
        vertexOfSuffix, vertexOfPrefix]
      apply OverlapTransitionVertex.ext
      have hwrap : ((⟨L.length - 1, hsub⟩ : Fin C.card).1 + 1) % C.card = 0 := by
        have h1 : L.length - 1 + 1 = C.card := by omega
        rw [h1, Nat.mod_self]
      have hfin : (⟨((⟨L.length - 1, hsub⟩ : Fin C.card).1 + 1) % C.card,
          Nat.mod_lt _ (⟨L.length - 1, hsub⟩ : Fin C.card).pos⟩ : Fin C.card) =
          ⟨0, hpos⟩ := Fin.ext hwrap
      rw [← hfin]
      exact hf ⟨L.length - 1, hsub⟩
    let p₁ : Quiver.Path (vertexOfPrefix C s hs (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).2)
        (vertexOfPrefix C s hs (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).2) :=
      castPath hhead hlast p₀
    have hp₁_list : p₁.toTotalList = L :=
      (toTotalList_castPath hhead hlast p₀).trans (toTotalList_pathOfChain L hL_ne hchain)
    have hp₁_nodup : p₁.toTotalList.Nodup := by
      rw [hp₁_list]
      exact (List.nodup_ofFn).mpr fun i j hij ↦ f.injective (e.symm.injective hij)
    have hp₁_all : ∀ a, a ∈ p₁.toTotalList := by
      intro a
      rw [hp₁_list, List.mem_ofFn]
      exact ⟨f.symm (e a), by simp⟩
    obtain ⟨q₁, q₂, hcomp⟩ := p₁.exists_eq_comp_of_mem_vertices
      (mem_vertices_left_of_mem_toTotalList p₁ (hp₁_all (e.symm ⟨X₀, hX₀⟩)))
    have hperm : List.Perm (q₂.comp q₁).toTotalList p₁.toTotalList := by
      rw [hcomp, Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_comp]
      exact List.perm_append_comm
    exact ⟨q₂.comp q₁, hperm.symm.nodup hp₁_nodup, fun a ↦ hperm.mem_iff.mpr (hp₁_all a)⟩
  · rintro ⟨p, hp_nodup, hp_all⟩
    have hlen : p.toTotalList.length = C.card := by
      have huniv : p.toTotalList.toFinset = univ := by
        ext a
        simp [hp_all a]
      rw [← hcard, ← card_univ, ← huniv, List.toFinset_card_of_nodup hp_nodup]
    let fFun : Fin C.card → C := fun i ↦ e (p.toTotalList[i.1]'(by omega))
    have hinj : Function.Injective fFun := by
      intro i j hij
      ext
      exact hp_nodup.getElem_inj_iff.mp (e.injective hij)
    let f : Fin C.card ≃ C :=
      Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hinj, by simp⟩)
    refine ⟨⟨f, fun i ↦ ?_⟩⟩
    have hp_pos : 0 < p.toTotalList.length := by omega
    obtain ⟨hhead, hlast⟩ := head_and_last_toTotalList p hp_pos
    by_cases hi : i.1 + 1 < C.card
    · have hchain := chain_toTotalList p i.1 (by omega)
      have hsucc : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩ : Fin C.card) =
          ⟨i.1 + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      have h1 : wordSuffix s hs (f i).1 = (p.toTotalList[i.1]'(by omega)).right.1 :=
        (p.toTotalList[i.1]'(by omega)).hom.2.2.2
      have h2 : wordPrefix s hs (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩).1 =
          (p.toTotalList[i.1 + 1]'(by omega)).left.1 := by
        rw [hsucc]
        exact (p.toTotalList[i.1 + 1]'(by omega)).hom.2.2.1
      rw [h1, h2, hchain]
    · have hilast : i.1 = C.card - 1 := by omega
      have hwrap : (i.1 + 1) % C.card = 0 := by
        have h1 : i.1 + 1 = C.card := by omega
        rw [h1, Nat.mod_self]
      have hsucc : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩ : Fin C.card) =
          ⟨0, hpos⟩ := Fin.ext hwrap
      have hidx : (⟨i.1, i.2⟩ : Fin C.card) = ⟨p.toTotalList.length - 1, by omega⟩ :=
        Fin.ext (hilast.trans (congrArg (· - 1) hlen.symm))
      have hp_sub : p.toTotalList.length - 1 < p.toTotalList.length :=
        Nat.sub_lt hp_pos Nat.zero_lt_one
      have h1 : wordSuffix s hs (f i).1 =
          (p.toTotalList[p.toTotalList.length - 1]'hp_sub).right.1 := by
        have hi' : (⟨p.toTotalList.length - 1, by omega⟩ : Fin C.card) = i := hidx.symm
        rw [← hi']
        exact (p.toTotalList[p.toTotalList.length - 1]'hp_sub).hom.2.2.2
      have h2 : wordPrefix s hs (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ i.pos⟩).1 =
          (p.toTotalList[0]'hp_pos).left.1 := by
        rw [hsucc]
        exact (p.toTotalList[0]'hp_pos).hom.2.2.1
      rw [h1, h2, hlast, hhead]

/-- Sufficient condition for `HasOverlapCycle`: if `C` is nonempty, its transition quiver is
balanced, and `vertexOfPrefix C s hs X hX` is weakly reachable from `vertexOfPrefix C s hs X₀ hX₀`
for every `X ∈ C`, then `C` admits an `$s$-overlap cycle`. -/
theorem hasOverlapCycle_of_isBalanced_of_reachable
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) (X₀ : Fin n → α) (hX₀ : X₀ ∈ C)
    (hbal : Quiver.IsBalanced (OverlapTransitionVertex C s hs))
    (hreach : ∀ X ∈ C, ∀ hX : X ∈ C,
      (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
        (vertexOfPrefix C s hs X₀ hX₀) (vertexOfPrefix C s hs X hX)) :
    HasOverlapCycle C s hs := by
  classical
  rw [exists_closed_isEulerianTrail_overlapTransition_iff C s hs X₀ hX₀,
    Quiver.exists_closed_isEulerianTrail_iff]
  refine ⟨hbal, fun u _ ↦ ?_⟩
  rcases u with ⟨u, X, hX, rfl | rfl⟩
  · exact hreach X hX hX
  · exact (hreach X hX hX).trans
      (Quiver.underlyingGraph_reachable_of_hom (arrowOfWord C s hs X hX))

/-- Necessity of weak connectivity for `HasOverlapCycle`: if `C` admits an `$s$-overlap cycle`,
then `vertexOfPrefix C s hs X hX` is weakly reachable from `vertexOfPrefix C s hs X₀ hX₀` for
every `X ∈ C`. -/
theorem reachable_of_hasOverlapCycle
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) (X₀ : Fin n → α) (hX₀ : X₀ ∈ C)
    (hoc : HasOverlapCycle C s hs) (X : Fin n → α) (hX : X ∈ C) :
    (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
      (vertexOfPrefix C s hs X₀ hX₀) (vertexOfPrefix C s hs X hX) := by
  rw [exists_closed_isEulerianTrail_overlapTransition_iff C s hs X₀ hX₀] at hoc
  obtain ⟨p, hp⟩ := hoc
  exact hp.underlyingGraph_reachable_of_isActive
    (.of_hom_left (arrowOfWord C s hs X hX))

/-- For a nonempty `C : Finset (Fin n → α)`, `C` admits an `$s$-overlap cycle` if and only if
its transition quiver admits an Eulerian circuit. -/
theorem hasOverlapCycle_iff_hasEulerianCircuit
    (C : Finset (Fin n → α)) (hC : C.Nonempty) (s : ℕ) (hs : s ≤ n) :
    HasOverlapCycle C s hs ↔ Quiver.HasEulerianCircuit (OverlapTransitionVertex C s hs) := by
  classical
  obtain ⟨X₀, hX₀⟩ := hC
  rw [exists_closed_isEulerianTrail_overlapTransition_iff C s hs X₀ hX₀,
    Quiver.hasEulerianCircuit_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨vertexOfPrefix C s hs X₀ hX₀, p, hp⟩, ?_⟩
  rintro ⟨v, p, hp⟩
  have hreach := (Quiver.exists_closed_isEulerianTrail_iff _ v).mp ⟨p, hp⟩
  exact (Quiver.exists_closed_isEulerianTrail_iff _ (vertexOfPrefix C s hs X₀ hX₀)).mpr
    ⟨hreach.1, fun u hu ↦
      (hreach.2 _ (.of_hom_left (arrowOfWord C s hs X₀ hX₀))).symm.trans (hreach.2 u hu)⟩

end OverlapCyclesAndTransitionQuiver

section RotationReachability

variable {α : Type*} {n : ℕ}

private lemma underlyingGraph_reachable_of_path {V : Type*} [Quiver V] :
    ∀ {a b : V}, Quiver.Path a b → (TauCeti.Quiver.underlyingGraph V).Reachable a b
  | a, _, .nil => SimpleGraph.Reachable.refl a
  | _, _, .cons p e =>
    (underlyingGraph_reachable_of_path p).trans (Quiver.underlyingGraph_reachable_of_hom e)

/-- Every step by `wordRotateLeft n (n - s)` corresponds to a directed arrow in the transition
quiver `OverlapTransitionVertex C s hs`. -/
theorem reachable_vertexOfPrefix_wordRotateLeft_sub
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n) (X : Fin n → α) (hX : X ∈ C)
    (hX' : wordRotateLeft n (n - s) X ∈ C) :
    Quiver.Reachable (vertexOfPrefix C s hs X hX)
      (vertexOfPrefix C s hs (wordRotateLeft n (n - s) X) hX') := by
  have e : vertexOfPrefix C s hs X hX ⟶
      vertexOfPrefix C s hs (wordRotateLeft n (n - s) X) hX' :=
    ⟨X, hX, rfl, (wordPrefix_wordRotateLeft_sub hs X).symm⟩
  exact e.reachable

private lemma wordRotateLeft_mul_mem_of_rotate_closed
    (C : Finset (Fin n → α)) (s : ℕ)
    (hrot : ∀ Y ∈ C, wordRotateLeft n s Y ∈ C) (X : Fin n → α) (hX : X ∈ C) :
    ∀ k : ℕ, wordRotateLeft n (k * s) X ∈ C
  | 0 => by simpa using hX
  | k + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, wordRotateLeft_add]
    exact hrot _ (wordRotateLeft_mul_mem_of_rotate_closed C s hrot X hX k)

/-- If `C` is closed under `wordRotateLeft n s`, then every `k * s` left rotation of `X ∈ C` is
weakly reachable from `X` in `OverlapTransitionVertex C s hs`. -/
theorem reachable_vertexOfPrefix_wordRotateLeft_mul
    (C : Finset (Fin n → α)) (s : ℕ) (hs : s ≤ n)
    (hrot : ∀ Y ∈ C, wordRotateLeft n s Y ∈ C) (X : Fin n → α) (hX : X ∈ C) (k : ℕ)
    (hk : wordRotateLeft n (k * s) X ∈ C) :
    (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
      (vertexOfPrefix C s hs X hX)
      (vertexOfPrefix C s hs (wordRotateLeft n (k * s) X) hk) := by
  induction k with
  | zero =>
    have h0 : wordRotateLeft n (0 * s) X = X := by simp
    have hv : vertexOfPrefix C s hs (wordRotateLeft n (0 * s) X) hk =
        vertexOfPrefix C s hs X hX :=
      OverlapTransitionVertex.ext (congrArg (wordPrefix s hs) h0)
    rw [hv]
  | succ k ih =>
    have hk_mem : wordRotateLeft n (k * s) X ∈ C :=
      wordRotateLeft_mul_mem_of_rotate_closed C s hrot X hX k
    have hstep : (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
        (vertexOfPrefix C s hs (wordRotateLeft n (k * s) X) hk_mem)
        (vertexOfPrefix C s hs (wordRotateLeft n ((k + 1) * s) X) hk) := by
      have hsub_mem : wordRotateLeft n (n - s) (wordRotateLeft n ((k + 1) * s) X) ∈ C :=
        wordRotateLeft_sub_mem_of_rotate_closed C s hs hrot _ hk
      have harr := reachable_vertexOfPrefix_wordRotateLeft_sub C s hs
        (wordRotateLeft n ((k + 1) * s) X) hk hsub_mem
      have hback : wordRotateLeft n (n - s) (wordRotateLeft n ((k + 1) * s) X) =
          wordRotateLeft n (k * s) X := by
        rw [Nat.succ_mul, Nat.add_comm, wordRotateLeft_add, wordRotateLeft_sub_add_cancel hs]
      have hv : vertexOfPrefix C s hs
          (wordRotateLeft n (n - s) (wordRotateLeft n ((k + 1) * s) X)) hsub_mem =
          vertexOfPrefix C s hs (wordRotateLeft n (k * s) X) hk_mem :=
        OverlapTransitionVertex.ext (congrArg (wordPrefix s hs) hback)
      obtain ⟨p⟩ := harr
      rw [hv] at p
      exact (underlyingGraph_reachable_of_path p).symm
    exact (ih hk_mem).trans hstep

/-- If `0 < n` and `C` is closed under `wordRotateLeft n s`, then every block rotation
`wordRotateLeft n (i * Nat.gcd n s) X` lies in `C` and is weakly reachable from `X`. -/
theorem reachable_vertexOfPrefix_wordRotateLeft_mul_gcd
    (C : Finset (Fin n → α)) (hn : 0 < n) (s : ℕ) (hs : s ≤ n)
    (hrot : ∀ Y ∈ C, wordRotateLeft n s Y ∈ C) (X : Fin n → α) (hX : X ∈ C) (i : ℕ) :
    ∃ hi : wordRotateLeft n (i * Nat.gcd n s) X ∈ C,
      (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
        (vertexOfPrefix C s hs X hX)
        (vertexOfPrefix C s hs (wordRotateLeft n (i * Nat.gcd n s) X) hi) := by
  obtain ⟨j, _, hj_eq⟩ := wordRotateLeft_mul_gcd_eq hn X i
  have hj_mem : wordRotateLeft n (j * s) X ∈ C :=
    wordRotateLeft_mul_mem_of_rotate_closed C s hrot X hX j
  have hi_mem : wordRotateLeft n (i * Nat.gcd n s) X ∈ C := hj_eq ▸ hj_mem
  refine ⟨hi_mem, ?_⟩
  have hv : vertexOfPrefix C s hs (wordRotateLeft n (j * s) X) hj_mem =
      vertexOfPrefix C s hs (wordRotateLeft n (i * Nat.gcd n s) X) hi_mem :=
    OverlapTransitionVertex.ext (congrArg (wordPrefix s hs) hj_eq)
  rw [← hv]
  exact reachable_vertexOfPrefix_wordRotateLeft_mul C s hs hrot X hX j hj_mem

/-- Coordinate predicate testing whether index `j : Fin n` lies inside the `(n - s) / gcd(n, s)`
consecutive blocks of length `gcd(n, s)` starting at cyclic block `a`. -/
def InConsecutiveBlocks (n s a : ℕ) (j : Fin n) : Prop :=
  (j.1 + (n / Nat.gcd n s - a % (n / Nat.gcd n s)) * Nat.gcd n s) % n < n - s

/-- Unfolding equation for `InConsecutiveBlocks`. -/
lemma inConsecutiveBlocks_def (n s a : ℕ) (j : Fin n) :
    InConsecutiveBlocks n s a j =
      ((j.1 + (n / Nat.gcd n s - a % (n / Nat.gcd n s)) * Nat.gcd n s) % n < n - s) := rfl

private lemma not_inConsecutiveBlocks_prefix_shift {n s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (a : ℕ) (i : Fin s) :
    ¬ InConsecutiveBlocks n s a
      ⟨(i.1 + (a % (n / Nat.gcd n s) + (n - s) / Nat.gcd n s) * Nat.gcd n s) % n,
        Nat.mod_lt _ hn⟩ := by
  rw [InConsecutiveBlocks]
  set d := Nat.gcd n s
  set m := n / d
  set k := (n - s) / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n s)) hd_pos
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n s)
  have hkd : k * d = n - s :=
    Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_left n s) (Nat.gcd_dvd_right n s))
  set t := a % m
  have ht_le : t ≤ m := (Nat.mod_lt a hm_pos).le
  have hmod1 : ((i.1 + (t + k) * d) % n + (m - t) * d) % n =
      (i.1 + (t + k) * d + (m - t) * d) % n := by
    rw [Nat.mod_add_mod]
  have halg : i.1 + (t + k) * d + (m - t) * d = (i.1 + (n - s)) + 1 * n := by
    have hsum : (t + k) + (m - t) = m + k := by omega
    rw [Nat.add_assoc i.1, ← Nat.add_mul, hsum, Nat.add_mul, hmd, hkd, Nat.add_comm n (n - s),
      Nat.add_assoc, Nat.one_mul]
  have hlt : i.1 + (n - s) < n := by omega
  dsimp only
  rw [hmod1, halg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  omega

/-- **Block-modification reachability**: if `C` is closed under `wordRotateLeft n s` and `X, Y ∈ C`
differ only on indices inside `InConsecutiveBlocks n s a` for some block `a`, then `X` and `Y` are
weakly reachable in `OverlapTransitionVertex C s hs`. -/
theorem reachable_vertexOfPrefix_of_block_modify
    (C : Finset (Fin n → α)) (hn : 0 < n) (s : ℕ) (hs : s ≤ n)
    (hrot : ∀ Z ∈ C, wordRotateLeft n s Z ∈ C) (X Y : Fin n → α) (hX : X ∈ C) (hY : Y ∈ C)
    (a : ℕ) (hagree : ∀ j : Fin n, ¬ InConsecutiveBlocks n s a j → X j = Y j) :
    (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
      (vertexOfPrefix C s hs X hX) (vertexOfPrefix C s hs Y hY) := by
  set b := a % (n / Nat.gcd n s) + (n - s) / Nat.gcd n s
  obtain ⟨hXb, hreachX⟩ :=
    reachable_vertexOfPrefix_wordRotateLeft_mul_gcd C hn s hs hrot X hX b
  obtain ⟨hYb, hreachY⟩ :=
    reachable_vertexOfPrefix_wordRotateLeft_mul_gcd C hn s hs hrot Y hY b
  have hpref : wordPrefix s hs (wordRotateLeft n (b * Nat.gcd n s) X) =
      wordPrefix s hs (wordRotateLeft n (b * Nat.gcd n s) Y) := by
    ext i
    simp only [wordPrefix_apply, wordRotateLeft_apply]
    exact hagree _ (not_inConsecutiveBlocks_prefix_shift hn hs a i)
  have hv : vertexOfPrefix C s hs (wordRotateLeft n (b * Nat.gcd n s) X) hXb =
      vertexOfPrefix C s hs (wordRotateLeft n (b * Nat.gcd n s) Y) hYb :=
    OverlapTransitionVertex.ext hpref
  exact hreachX.trans (hv ▸ hreachY.symm)

private lemma inConsecutiveBlocks_self_div_gcd {n s : ℕ} (hn : 0 < n) (hs : s < n) (i : Fin n) :
    InConsecutiveBlocks n s (i.1 / Nat.gcd n s) i := by
  rw [InConsecutiveBlocks]
  set d := Nat.gcd n s
  set m := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hn
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n s)
  have hidm : i.1 < d * m := by rw [Nat.mul_comm d m, hmd]; exact i.2
  have hi_lt_m : i.1 / d < m := Nat.div_lt_of_lt_mul hidm
  rw [Nat.mod_eq_of_lt hi_lt_m]
  have halg : i.1 + (m - i.1 / d) * d = i.1 % d + 1 * n := by
    have hdiv := Nat.div_add_mod i.1 d
    have hsub : i.1 / d + (m - i.1 / d) = m := by omega
    calc i.1 + (m - i.1 / d) * d
        = (d * (i.1 / d) + i.1 % d) + (m - i.1 / d) * d := by rw [hdiv]
      _ = (i.1 / d * d + (m - i.1 / d) * d) + i.1 % d := by
          rw [Nat.mul_comm d (i.1 / d), Nat.add_right_comm]
      _ = (i.1 / d + (m - i.1 / d)) * d + i.1 % d := by rw [Nat.add_mul]
      _ = m * d + i.1 % d := by rw [hsub]
      _ = i.1 % d + 1 * n := by rw [hmd, Nat.one_mul, Nat.add_comm]
  have hd_le_sub : d ≤ n - s :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_left n s) (Nat.gcd_dvd_right n s))
  have hmod_lt_n : i.1 % d < n := lt_of_lt_of_le (Nat.mod_lt i.1 hd_pos) (by omega)
  rw [halg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt_n]
  exact lt_of_lt_of_le (Nat.mod_lt i.1 hd_pos) hd_le_sub

/-- **Single-coordinate update reachability**: if `0 < n`, `s < n`, `C` is closed under
`wordRotateLeft n s`, `X ∈ C`, and `Function.update X i c ∈ C`, then `X` and
`Function.update X i c` are weakly reachable in `OverlapTransitionVertex C s hs`. -/
theorem reachable_vertexOfPrefix_update_single
    (C : Finset (Fin n → α)) (hn : 0 < n) (s : ℕ) (hs : s < n)
    (hrot : ∀ Z ∈ C, wordRotateLeft n s Z ∈ C) (X : Fin n → α) (hX : X ∈ C)
    (i : Fin n) (c : α) (hY : Function.update X i c ∈ C) :
    (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs.le)).Reachable
      (vertexOfPrefix C s hs.le X hX)
      (vertexOfPrefix C s hs.le (Function.update X i c) hY) := by
  classical
  refine reachable_vertexOfPrefix_of_block_modify C hn s hs.le hrot X
    (Function.update X i c) hX hY (i.1 / Nat.gcd n s) fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hj (h ▸ inConsecutiveBlocks_self_div_gcd hn hs i)
  rw [Function.update_of_ne hji]

private lemma inConsecutiveBlocks_pair_of_sub_lt {n s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (u v : Fin n) (huv : u.1 ≤ v.1)
    (hblk : v.1 / Nat.gcd n s - u.1 / Nat.gcd n s < (n - s) / Nat.gcd n s) :
    InConsecutiveBlocks n s (u.1 / Nat.gcd n s) u ∧
      InConsecutiveBlocks n s (u.1 / Nat.gcd n s) v := by
  set d := Nat.gcd n s
  set m := n / d
  set k := (n - s) / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hn
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n s)
  have hkd : k * d = n - s :=
    Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_left n s) (Nat.gcd_dvd_right n s))
  have hs_lt : s < n := by
    have hk_pos : 0 < k := by omega
    have hpos : 0 < n - s := hkd ▸ Nat.mul_pos hk_pos hd_pos
    omega
  refine ⟨inConsecutiveBlocks_self_div_gcd hn hs_lt u, ?_⟩
  rw [InConsecutiveBlocks]
  have hudm : u.1 < d * m := by rw [Nat.mul_comm d m, hmd]; exact u.2
  have hu_lt_m : u.1 / d < m := Nat.div_lt_of_lt_mul hudm
  have huv_div : u.1 / d ≤ v.1 / d := Nat.div_le_div_right huv
  rw [Nat.mod_eq_of_lt hu_lt_m]
  have halg : v.1 + (m - u.1 / d) * d = ((v.1 / d - u.1 / d) * d + v.1 % d) + 1 * n := by
    have hdiv := Nat.div_add_mod v.1 d
    have hsub : v.1 / d + (m - u.1 / d) = m + (v.1 / d - u.1 / d) := by omega
    calc v.1 + (m - u.1 / d) * d
        = (d * (v.1 / d) + v.1 % d) + (m - u.1 / d) * d := by rw [hdiv]
      _ = (v.1 / d * d + (m - u.1 / d) * d) + v.1 % d := by
          rw [Nat.mul_comm d (v.1 / d), Nat.add_right_comm]
      _ = (v.1 / d + (m - u.1 / d)) * d + v.1 % d := by rw [Nat.add_mul]
      _ = (m + (v.1 / d - u.1 / d)) * d + v.1 % d := by rw [hsub]
      _ = (m * d + (v.1 / d - u.1 / d) * d) + v.1 % d := by rw [Nat.add_mul]
      _ = ((v.1 / d - u.1 / d) * d + v.1 % d) + 1 * n := by
          rw [hmd, Nat.one_mul, Nat.add_assoc, Nat.add_comm ((v.1 / d - u.1 / d) * d + v.1 % d) n]
  have hlt_sub : (v.1 / d - u.1 / d) * d + v.1 % d < n - s := by
    have h1 : v.1 / d - u.1 / d + 1 ≤ k := hblk
    have h2 : (v.1 / d - u.1 / d + 1) * d ≤ k * d := Nat.mul_le_mul_right d h1
    have h3 : v.1 % d < d := Nat.mod_lt v.1 hd_pos
    rw [Nat.add_mul, Nat.one_mul, hkd] at h2
    omega
  have hlt_n : (v.1 / d - u.1 / d) * d + v.1 % d < n := lt_of_lt_of_le hlt_sub (Nat.sub_le n s)
  rw [halg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_n]
  exact hlt_sub

/-- **Adjacent transposition reachability**: when `Nat.gcd n s < n - s` and `C` is closed under
`wordRotateLeft n s`, swapping adjacent coordinates `u` and `v` (`u.1 + 1 = v.1`) stays in the same
weakly connected component of `OverlapTransitionVertex C s hs`. -/
theorem reachable_vertexOfPrefix_swap_adjacent
    (C : Finset (Fin n → α)) (hn : 0 < n) (s : ℕ) (hs : s ≤ n)
    (hgcd : Nat.gcd n s < n - s) (hrot : ∀ Z ∈ C, wordRotateLeft n s Z ∈ C)
    (X : Fin n → α) (hX : X ∈ C) (u v : Fin n) (huv : u.1 + 1 = v.1)
    (hY : X ∘ Equiv.swap u v ∈ C) :
    (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C s hs)).Reachable
      (vertexOfPrefix C s hs X hX)
      (vertexOfPrefix C s hs (X ∘ Equiv.swap u v) hY) := by
  set d := Nat.gcd n s
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hn
  have hkd : ((n - s) / d) * d = n - s :=
    Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_left n s) (Nat.gcd_dvd_right n s))
  have hk_ge : 2 ≤ (n - s) / d := by
    by_contra hk_lt
    have hk_le : (n - s) / d ≤ 1 := by omega
    have hle : ((n - s) / d) * d ≤ 1 * d := Nat.mul_le_mul_right d hk_le
    rw [hkd, Nat.one_mul] at hle
    omega
  have hdiv_step : v.1 / d - u.1 / d ≤ 1 := by
    have hle1 : v.1 ≤ u.1 + d := by omega
    have hle2 : v.1 / d ≤ (u.1 + d) / d := Nat.div_le_div_right hle1
    rw [Nat.add_div_right u.1 hd_pos] at hle2
    omega
  have hblk : v.1 / Nat.gcd n s - u.1 / Nat.gcd n s < (n - s) / Nat.gcd n s := by
    dsimp only [d] at hk_ge hdiv_step
    omega
  obtain ⟨hu_blk, hv_blk⟩ := inConsecutiveBlocks_pair_of_sub_lt hn hs u v (by omega) hblk
  refine reachable_vertexOfPrefix_of_block_modify C hn s hs hrot X
    (X ∘ Equiv.swap u v) hX hY (u.1 / d) fun j hj ↦ ?_
  have hju : j ≠ u := fun h ↦ hj (h ▸ hu_blk)
  have hjv : j ≠ v := fun h ↦ hj (h ▸ hv_blk)
  simp [Equiv.swap_apply_of_ne_of_ne hju hjv]

end RotationReachability

section BenchmarkWitnesses

/-- The pair of distinct binary words `{01, 10}` admits a `1`-overlap cycle. -/
theorem exists_overlapCycle_binarySwap :
    HasOverlapCycle ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) 1 (by decide) := by
  let C : Finset (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}
  let f : Fin C.card ≃ C :=
    { toFun := fun i ↦ if i.1 = 0 then ⟨![0, 1], by decide⟩ else ⟨![1, 0], by decide⟩
      invFun := fun x ↦ if x.1 = ![0, 1] then ⟨0, by decide⟩ else ⟨1, by decide⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rfl }
  refine ⟨⟨f, fun i ↦ ?_⟩⟩
  fin_cases i <;> decide

/-- All `2^3 = 8` binary words of length `3` admit a `2`-overlap cycle (de Bruijn cycle). -/
theorem exists_overlapCycle_binaryThree :
    HasOverlapCycle (Finset.univ : Finset (Fin 3 → Fin 2)) 2 (by decide) := by
  let C : Finset (Fin 3 → Fin 2) := Finset.univ
  have hrot : ∀ X ∈ C, wordRotateLeft 3 2 X ∈ C := fun _ _ ↦ Finset.mem_univ _
  refine hasOverlapCycle_of_isBalanced_of_reachable C 2 (by decide) ![0, 0, 0]
    (Finset.mem_univ _) (isBalanced_overlapTransition_of_rotate_closed C 2 (by decide) hrot)
    fun X _ hX ↦ ?_
  have h0 : (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C 2 (by decide))).Reachable
      (vertexOfPrefix C 2 (by decide) ![0, 0, 0] (Finset.mem_univ _))
      (vertexOfPrefix C 2 (by decide) (Function.update ![0, 0, 0] 0 (X 0))
        (Finset.mem_univ _)) :=
    reachable_vertexOfPrefix_update_single C (by decide) 2 (by decide) hrot ![0, 0, 0]
      (Finset.mem_univ _) 0 (X 0) (Finset.mem_univ _)
  have h1 : (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C 2 (by decide))).Reachable
      (vertexOfPrefix C 2 (by decide) (Function.update ![0, 0, 0] 0 (X 0)) (Finset.mem_univ _))
      (vertexOfPrefix C 2 (by decide)
        (Function.update (Function.update ![0, 0, 0] 0 (X 0)) 1 (X 1))
        (Finset.mem_univ _)) :=
    reachable_vertexOfPrefix_update_single C (by decide) 2 (by decide) hrot
      (Function.update ![0, 0, 0] 0 (X 0)) (Finset.mem_univ _) 1 (X 1) (Finset.mem_univ _)
  have hpref : wordPrefix 2 (by decide)
      (Function.update (Function.update ![0, 0, 0] 0 (X 0)) 1 (X 1)) =
      wordPrefix 2 (by decide) X := by
    ext i
    fin_cases i <;> rfl
  have hv : vertexOfPrefix C 2 (by decide)
      (Function.update (Function.update ![0, 0, 0] 0 (X 0)) 1 (X 1)) (Finset.mem_univ _) =
      vertexOfPrefix C 2 (by decide) X hX :=
    OverlapTransitionVertex.ext hpref
  exact h0.trans (hv ▸ h1)

private def permThreeClass (u : Fin 2 → Fin 3) : Bool :=
  (u 0 == 0 && u 1 == 1) || (u 0 == 1 && u 1 == 2) || (u 0 == 2 && u 1 == 0)

/-- The `6` permutations of `Fin 3` admit no `2`-overlap cycle (`3 - 2 = gcd(3, 2) = 1`). -/
theorem not_hasOverlapCycle_permThree :
    ¬ HasOverlapCycle
      (Finset.univ.filter (fun X : Fin 3 → Fin 3 ↦ Function.Injective X))
      2 (by decide) := by
  let C : Finset (Fin 3 → Fin 3) :=
    Finset.univ.filter (fun X : Fin 3 → Fin 3 ↦ Function.Injective X)
  have hX0 : ![0, 1, 2] ∈ C := by decide
  have hX1 : ![0, 2, 1] ∈ C := by decide
  intro hoc
  have hreach := reachable_of_hasOverlapCycle C 2 (by decide) ![0, 1, 2] hX0 hoc ![0, 2, 1] hX1
  obtain ⟨w⟩ := hreach
  have hstep : ∀ Z ∈ C,
      permThreeClass (wordPrefix 2 (by decide) Z) =
        permThreeClass (wordSuffix 2 (by decide) Z) := by
    decide
  have hadj : ∀ x y : OverlapTransitionVertex C 2 (by decide),
      (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C 2 (by decide))).Adj x y →
      permThreeClass x.1 = permThreeClass y.1 := by
    intro x y h
    rw [TauCeti.Quiver.underlyingGraph_adj] at h
    rcases h.2 with ⟨⟨Z, hZ, hu, hv⟩⟩ | ⟨⟨Z, hZ, hv, hu⟩⟩
    · rw [← hu, ← hv]
      exact hstep Z hZ
    · rw [← hu, ← hv]
      exact (hstep Z hZ).symm
  have hwalk : ∀ {x y : OverlapTransitionVertex C 2 (by decide)}
      (q : (TauCeti.Quiver.underlyingGraph (OverlapTransitionVertex C 2 (by decide))).Walk x y),
      permThreeClass x.1 = permThreeClass y.1 := by
    intro x y q
    induction q with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  have heq : permThreeClass (wordPrefix 2 (by decide) ![0, 1, 2]) =
      permThreeClass (wordPrefix 2 (by decide) ![0, 2, 1]) := hwalk w
  exact absurd heq (by decide)

end BenchmarkWitnesses

end OverlapCycle
