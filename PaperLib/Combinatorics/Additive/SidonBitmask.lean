module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Data.Nat.BitIndices

import Mathlib.Algebra.BigOperators.Field
import TauCeti.Data.Nat.BitField
import TauCeti.Data.Nat.BitIndices

/-!
# Bitmask Reflection Certifiers for Sidon Sets and Greedy Sidon Prefixes

Pure-kernel reflection engine in namespace `Nat` for certifying large finite additive Sidon sets
(`Set.IsAddSidon`), exact positive difference bitmasks, greedy Sidon minimality (single-pass
prefix automaton and bucketed sliding-window certifier), and scaled integer reciprocal-sum
enclosures. Balanced trees with tail-recursive leaf loops keep kernel evaluation depth logarithmic.

## Main declarations

* `Nat.SidonGapTree`, `evalE`, `evalEsq`, `evalR`: gap trees and generating bitmask evaluators.
* `Nat.bitPopcount`, `Nat.swarPopcountMod`, `Nat.swarPopcountMod_eq`,
  `Nat.SidonGapTree.checkSidon`, `isAddSidon_of_checkSidon`, `ordered_add_eq_of_checkSidon`,
  `testBit_diffMask_iff`: SWAR popcount, `E * E` Sidon certifier, and difference bitmask.
* `Nat.SidonStep`, `Nat.SidonStepTree`, `Nat.SidonBitState`, `Nat.runSidonStepTree`,
  `Nat.runSidonStepTree_sound`: single-pass prefix greediness certifier.
* `Nat.checkGreedyWindow`, `Nat.checkGreedyWindow_sound`: bucketed sliding-window certifier.
* `Nat.SidonGapTree.scaledRecipFloorSum`, `scaledRecipCeilSum`, `scaledRecipFloorSum_div_le`,
  `sum_inv_le_scaledRecipCeilSum_div`: scaled integer reciprocal-sum enclosures.
-/

@[expose] public section

namespace Nat

/-! ### Gap trees, prefix sums, and generating bitmask evaluators -/

/-- Balanced binary tree storing lists of consecutive gaps (or chunk offsets) so that recursive
kernel evaluation has logarithmic depth. -/
inductive SidonGapTree where
  /-- A leaf storing a list of natural numbers. -/
  | leaf (xs : List ℕ)
  /-- An internal node joining left and right subtrees. -/
  | node (l r : SidonGapTree)
  deriving Repr, DecidableEq

namespace SidonGapTree

/-- Flatten a `SidonGapTree` into its in-order list of entries. -/
def toList : SidonGapTree → List ℕ | .leaf xs => xs | .node l r => l.toList ++ r.toList
/-- Check whether every entry in a `SidonGapTree` is strictly positive. -/
def allPos : SidonGapTree → Bool | .leaf xs => xs.all (0 < ·) | .node l r => l.allPos && r.allPos
/-- Number of entries stored in a `SidonGapTree`. -/
def count : SidonGapTree → ℕ | .leaf xs => xs.length | .node l r => l.count + r.count
/-- Sum of all entries stored in a `SidonGapTree` (the final prefix sum when entries are gaps). -/
def totalSum : SidonGapTree → ℕ | .leaf xs => xs.sum | .node l r => l.totalSum + r.totalSum

/-- Compute running prefix sums of a gap list starting from `base`. -/
def prefixSumsAux (base : ℕ) : List ℕ → List ℕ
  | [] => [] | g :: gs => (base + g) :: prefixSumsAux (base + g) gs

/-- List of prefix sums `[a_0, a_1, ..., a_{K-1}]` determined by the gaps of `t`. -/
def toValues (t : SidonGapTree) : List ℕ := prefixSumsAux 0 t.toList
/-- The `i`-th prefix sum encoded by `t` (defaulting to `0` for `i ≥ t.count`). -/
def valAt (t : SidonGapTree) (i : ℕ) : ℕ := t.toValues.getD i 0
/-- Definitional unfolding of `SidonGapTree.toValues`. -/
theorem toValues_def (t : SidonGapTree) : t.toValues = prefixSumsAux 0 t.toList := rfl
/-- Definitional unfolding of `SidonGapTree.valAt`. -/
theorem valAt_def (t : SidonGapTree) (i : ℕ) : t.valAt i = t.toValues.getD i 0 := rfl

@[simp] theorem length_toList (t : SidonGapTree) : t.toList.length = t.count := by
  induction t with | leaf _ => rfl | node _ _ ihl ihr => simp [toList, count, ihl, ihr]
@[simp] theorem sum_toList (t : SidonGapTree) : t.toList.sum = t.totalSum := by
  induction t with | leaf _ => rfl | node _ _ ihl ihr => simp [toList, totalSum, ihl, ihr]

/-- A gap tree has `allPos = true` if and only if every gap in `t.toList` is positive. -/
theorem allPos_iff (t : SidonGapTree) : t.allPos = true ↔ ∀ g ∈ t.toList, 0 < g := by
  induction t with
  | leaf _ => simp [allPos, toList]
  | node _ _ ihl ihr => simp [allPos, toList, ihl, ihr, or_imp, forall_and]

@[simp] theorem length_prefixSumsAux (base : ℕ) (xs : List ℕ) :
    (prefixSumsAux base xs).length = xs.length := by
  induction xs generalizing base with | nil => rfl | cons _ _ ih => simp [prefixSumsAux, ih]

/-- The number of prefix-sum values equals `t.count`. -/
@[simp] theorem length_toValues (t : SidonGapTree) : t.toValues.length = t.count := by
  rw [toValues_def, length_prefixSumsAux, length_toList]

private theorem prefixSumsAux_shift (base d : ℕ) (xs : List ℕ) :
    prefixSumsAux (base + d) xs = (prefixSumsAux base xs).map (· + d) := by
  induction xs generalizing base with
  | nil => rfl
  | cons g gs ih =>
    simp only [prefixSumsAux, List.map_cons, show base + d + g = base + g + d by omega, ih]

private theorem getD_prefixSumsAux_shift (base d : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (prefixSumsAux (base + d) xs).getD i 0 = (prefixSumsAux base xs).getD i 0 + d := by
  rw [prefixSumsAux_shift, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (by rw [length_prefixSumsAux]; exact hi)]; rfl

private theorem prefixSumsAux_append (base : ℕ) (xs ys : List ℕ) :
    prefixSumsAux base (xs ++ ys) = prefixSumsAux base xs ++ prefixSumsAux (base + xs.sum) ys := by
  induction xs generalizing base with
  | nil => simp [prefixSumsAux]
  | cons g gs ih => simp only [List.cons_append, prefixSumsAux, List.sum_cons, ih, Nat.add_assoc]

/-- Prefix sums of a node split into left values followed by right values shifted by
`l.totalSum`. -/
theorem toValues_node (l r : SidonGapTree) :
    (node l r).toValues = l.toValues ++ r.toValues.map (· + l.totalSum) := by
  rw [toValues_def, toList, prefixSumsAux_append, sum_toList, prefixSumsAux_shift,
    ← toValues_def, ← toValues_def]

/-- On a node, `valAt` at an index in the left subtree agrees with the left subtree. -/
theorem valAt_node_left (l r : SidonGapTree) {i : ℕ} (hi : i < l.count) :
    (node l r).valAt i = l.valAt i := by
  have hil : i < l.toValues.length := by rw [length_toValues]; exact hi
  simp [valAt_def, toValues_node, List.getD_eq_getElem?_getD, List.getElem?_append_left hil]

/-- On a node, `valAt` at a shifted right index equals the right value plus `l.totalSum`. -/
theorem valAt_node_right (l r : SidonGapTree) {j : ℕ} (hj : j < r.count) :
    (node l r).valAt (l.count + j) = r.valAt j + l.totalSum := by
  simp [valAt_def, toValues_node, List.getD_eq_getElem?_getD, length_toValues, hj]

private theorem getD_prefixSumsAux_bounds {base : ℕ} {xs : List ℕ} :
    (∀ {i : ℕ}, i < xs.length → (prefixSumsAux base xs).getD i 0 ≤ base + xs.sum ∧
      ((∀ g ∈ xs, 0 < g) → base < (prefixSumsAux base xs).getD i 0)) ∧
    ((∀ g ∈ xs, 0 < g) → ∀ {i j : ℕ}, i < j → j < xs.length →
      (prefixSumsAux base xs).getD i 0 < (prefixSumsAux base xs).getD j 0) ∧
    (0 < xs.length → (prefixSumsAux base xs).getD (xs.length - 1) 0 = base + xs.sum) := by
  induction xs generalizing base with
  | nil => simp [prefixSumsAux]
  | cons g gs ih =>
    obtain ⟨hb, hm, hl⟩ := @ih (base + g)
    refine ⟨fun {i} hi ↦ ?_, fun hpos {i j} hij hj ↦ ?_, fun _ ↦ ?_⟩
    · cases i with
      | zero =>
        simp only [prefixSumsAux, List.getD_cons_zero, List.sum_cons]
        exact ⟨by omega, fun h ↦ by have := h g List.mem_cons_self; omega⟩
      | succ i' =>
        obtain ⟨h1, h2⟩ := hb (by simpa using hi)
        simp only [prefixSumsAux, List.getD_cons_succ, List.sum_cons]
        exact ⟨by omega, fun h ↦ by
          have := h g List.mem_cons_self
          have := h2 fun x hx ↦ h x (List.mem_cons_of_mem g hx); omega⟩
    · have hgs : ∀ x ∈ gs, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem g hx)
      cases j with
      | zero => omega
      | succ j' =>
        cases i with
        | zero =>
          simp only [prefixSumsAux, List.getD_cons_zero, List.getD_cons_succ]
          exact (hb (by simpa using hj)).2 hgs
        | succ i' =>
          simp only [prefixSumsAux, List.getD_cons_succ]
          exact hm hgs (by omega) (by simpa using hj)
    · cases gs with
      | nil => simp [prefixSumsAux]
      | cons g' gs' =>
        have hlast := hl (by simp)
        simp only [List.length_cons, Nat.add_sub_cancel, prefixSumsAux, List.getD_cons_succ,
          List.sum_cons] at hlast ⊢
        omega

/-- Every in-range prefix sum of a positive gap tree is strictly positive. -/
theorem valAt_pos {t : SidonGapTree} (hpos : t.allPos = true) {i : ℕ} (hi : i < t.count) :
    0 < t.valAt i :=
  (getD_prefixSumsAux_bounds.1 (by rw [length_toList]; exact hi)).2 ((allPos_iff t).mp hpos)

/-- Prefix sums of a positive gap tree are strictly increasing on `[0, t.count)`. -/
theorem valAt_strictMono {t : SidonGapTree} (hpos : t.allPos = true) {i j : ℕ}
    (hij : i < j) (hj : j < t.count) : t.valAt i < t.valAt j :=
  getD_prefixSumsAux_bounds.2.1 ((allPos_iff t).mp hpos) hij (by rw [length_toList]; exact hj)

/-- Every in-range prefix sum of a gap tree is bounded above by `t.totalSum`. -/
theorem valAt_le_totalSum {t : SidonGapTree} {i : ℕ} (hi : i < t.count) :
    t.valAt i ≤ t.totalSum := by
  simpa [valAt_def, toValues_def, sum_toList] using
    ((getD_prefixSumsAux_bounds (base := 0) (xs := t.toList)).1
      (by rw [length_toList]; exact hi)).1

/-- The last prefix sum of a nonempty gap tree equals `t.totalSum`. -/
theorem valAt_last {t : SidonGapTree} (hpos : 0 < t.count) :
    t.valAt (t.count - 1) = t.totalSum := by
  simpa [valAt_def, toValues_def, length_toList, sum_toList] using
    (getD_prefixSumsAux_bounds (base := 0) (xs := t.toList)).2.2
      (by rw [length_toList]; exact hpos)

private theorem valAt_injective {t : SidonGapTree} (hpos : t.allPos = true) :
    Function.Injective (fun i : Fin t.count ↦ t.valAt i) := fun a b hab ↦ by
  rcases lt_trichotomy a b with h | rfl | h
  · exact (ne_of_lt (valAt_strictMono hpos h b.2) hab).elim
  · rfl
  · exact (ne_of_gt (valAt_strictMono hpos h a.2) hab).elim

/-- Tail-recursive leaf evaluator for `∑ 2 ^ a_i` and the running prefix sum. -/
def evalListE (acc s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, s) | g :: gs => let s' := s + g; evalListE (acc + (1 <<< s')) s' gs
/-- Fast tree evaluator returning `(∑ i : Fin t.count, 2 ^ t.valAt i, t.totalSum)`. -/
def evalE : SidonGapTree → ℕ × ℕ
  | .leaf xs => evalListE 0 0 xs
  | .node l r => let (el, sl) := l.evalE; let (er, sr) := r.evalE; (el + (er <<< sl), sl + sr)
/-- Tail-recursive leaf evaluator for `∑ 2 ^ (2 * a_i)` and twice the running prefix sum. -/
def evalListEsq (acc s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, s) | g :: gs => let s' := s + 2 * g; evalListEsq (acc + (1 <<< s')) s' gs
/-- Fast tree evaluator returning `(∑ i : Fin t.count, 2 ^ (2 * t.valAt i), 2 * t.totalSum)`. -/
def evalEsq : SidonGapTree → ℕ × ℕ
  | .leaf xs => evalListEsq 0 0 xs
  | .node l r => let (el, sl) := l.evalEsq; let (er, sr) := r.evalEsq; (el + (er <<< sl), sl + sr)
/-- Tail-recursive leaf evaluator for `∑ 2 ^ (totalSum - a_i)` and the running prefix sum. -/
def evalListR (acc s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, s) | g :: gs => evalListR ((acc <<< g) + 1) (s + g) gs
/-- Fast tree evaluator returning
`(∑ i : Fin t.count, 2 ^ (t.totalSum - t.valAt i), t.totalSum)`. -/
def evalR : SidonGapTree → ℕ × ℕ
  | .leaf xs => evalListR 0 0 xs
  | .node l r => let (rl, sl) := l.evalR; let (rr, sr) := r.evalR; ((rl <<< sr) + rr, sl + sr)

private theorem evalShift_spec {c : ℕ}
    {flist : ℕ → ℕ → List ℕ → ℕ × ℕ} {ftree : SidonGapTree → ℕ × ℕ}
    (hlnil : ∀ acc s, flist acc s [] = (acc, s))
    (hlcons : ∀ acc s g gs,
      flist acc s (g :: gs) = flist (acc + (1 <<< (s + c * g))) (s + c * g) gs)
    (htleaf : ∀ xs, ftree (.leaf xs) = flist 0 0 xs)
    (htnode : ∀ l r, ftree (.node l r) =
      let (el, sl) := ftree l; let (er, sr) := ftree r; (el + (er <<< sl), sl + sr))
    (t : SidonGapTree) :
    ftree t = (∑ i : Fin t.count, 2 ^ (c * t.valAt i), c * t.totalSum) := by
  have hlist : ∀ acc s (xs : List ℕ), flist acc s xs =
      (acc + ∑ i : Fin xs.length, 2 ^ (s + c * (prefixSumsAux 0 xs).getD i.1 0),
        s + c * xs.sum) := by
    intro acc s xs; induction xs generalizing acc s with
    | nil => simp [hlnil]
    | cons g gs ih =>
      rw [hlcons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, prefixSumsAux,
        List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, Nat.shiftLeft_eq, one_mul,
        Nat.zero_add, mul_add]
      refine Prod.ext ?_ (by omega); dsimp only; rw [Nat.add_assoc]
      refine congrArg (acc + ·) (congrArg (2 ^ (s + c * g) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
      have hsh := getD_prefixSumsAux_shift 0 g gs i.2; rw [Nat.zero_add] at hsh; rw [hsh]; congr 1
      ring
  induction t with
  | leaf xs =>
    rw [htleaf, hlist]; refine Prod.ext ?_ (by simp [totalSum])
    dsimp only; simp only [Nat.zero_add]; rfl
  | node l r ihl ihr =>
    simp only [htnode, ihl, ihr, Nat.shiftLeft_eq, Finset.sum_mul, ← pow_add, totalSum, mul_add]
    refine Prod.ext ?_ rfl; dsimp only
    rw [show (node l r).count = l.count + r.count from rfl, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castAdd, valAt_node_left l r i.2])
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.val_natAdd, valAt_node_right l r j.2]; congr 1; ring)

private theorem evalE_spec (t : SidonGapTree) :
    t.evalE = (∑ i : Fin t.count, 2 ^ t.valAt i, t.totalSum) := by
  simpa [one_mul] using evalShift_spec (c := 1) (flist := evalListE) (ftree := evalE)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp [evalListE]) (fun _ ↦ rfl) (fun _ _ ↦ rfl) t
/-- The second component of `t.evalE` equals `t.totalSum`. -/
@[simp] theorem evalE_snd (t : SidonGapTree) : t.evalE.2 = t.totalSum :=
  congrArg Prod.snd (evalE_spec t)
/-- The first component of `t.evalE` equals `∑ i : Fin t.count, 2 ^ t.valAt i`. -/
theorem evalE_fst (t : SidonGapTree) : t.evalE.1 = ∑ i : Fin t.count, 2 ^ t.valAt i :=
  congrArg Prod.fst (evalE_spec t)

private theorem evalEsq_spec (t : SidonGapTree) :
    t.evalEsq = (∑ i : Fin t.count, 2 ^ (2 * t.valAt i), 2 * t.totalSum) :=
  evalShift_spec (c := 2) (flist := evalListEsq) (ftree := evalEsq)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) t
/-- The second component of `t.evalEsq` equals `2 * t.totalSum`. -/
@[simp] theorem evalEsq_snd (t : SidonGapTree) : t.evalEsq.2 = 2 * t.totalSum :=
  congrArg Prod.snd (evalEsq_spec t)
/-- The first component of `t.evalEsq` equals `∑ i : Fin t.count, 2 ^ (2 * t.valAt i)`. -/
theorem evalEsq_fst (t : SidonGapTree) :
    t.evalEsq.1 = ∑ i : Fin t.count, 2 ^ (2 * t.valAt i) :=
  congrArg Prod.fst (evalEsq_spec t)

private theorem evalListR_spec (acc s : ℕ) (xs : List ℕ) :
    evalListR acc s xs =
      (acc * 2 ^ xs.sum + ∑ i : Fin xs.length, 2 ^ (xs.sum - (prefixSumsAux 0 xs).getD i.1 0),
        s + xs.sum) := by
  induction xs generalizing acc s with
  | nil => simp [evalListR]
  | cons g gs ih =>
    rw [evalListR, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, prefixSumsAux,
      List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, Nat.shiftLeft_eq, Nat.zero_add,
      Nat.add_sub_cancel_left]
    refine Prod.ext ?_ (by omega); dsimp only
    rw [add_mul, one_mul, mul_assoc, ← pow_add, add_comm g gs.sum, Nat.add_assoc]
    refine congrArg (acc * 2 ^ (gs.sum + g) + ·)
      (congrArg (2 ^ gs.sum + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hsh := getD_prefixSumsAux_shift 0 g gs i.2; rw [Nat.zero_add] at hsh; rw [hsh]; congr 1
    omega

/-- The second component of `t.evalR` equals `t.totalSum`. -/
@[simp] theorem evalR_snd (t : SidonGapTree) : t.evalR.2 = t.totalSum := by
  induction t with | leaf _ => simp [evalR, evalListR_spec, totalSum]
                   | node _ _ ihl ihr => simp [evalR, totalSum, ihl, ihr]

/-- The first component of `t.evalR` equals `∑ i : Fin t.count, 2 ^ (t.totalSum - t.valAt i)`. -/
theorem evalR_fst (t : SidonGapTree) :
    t.evalR.1 = ∑ i : Fin t.count, 2 ^ (t.totalSum - t.valAt i) := by
  induction t with
  | leaf _ => rw [evalR, evalListR_spec]; simp only [Nat.zero_mul, Nat.zero_add]; rfl
  | node l r ihl ihr =>
    simp only [evalR, evalR_snd, Nat.shiftLeft_eq, ihl, ihr, Finset.sum_mul, ← pow_add]
    rw [show (node l r).count = l.count + r.count from rfl, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by
        have := valAt_le_totalSum i.2
        rw [Fin.val_castAdd, valAt_node_left l r i.2, totalSum]; congr 1; omega)
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.val_natAdd, valAt_node_right l r j.2, totalSum]; congr 1; omega)

end SidonGapTree

/-! ### Binary popcount, SWAR parallel popcount, and `E * E` Sidon certification -/

/-- Binary Hamming weight (number of `1`-bits) of a natural number. -/
def bitPopcount (n : ℕ) : ℕ := n.bitIndices.length
/-- Definitional unfolding of `Nat.bitPopcount`. -/
theorem bitPopcount_def (n : ℕ) : bitPopcount n = n.bitIndices.length := rfl
@[simp] theorem bitPopcount_zero : bitPopcount 0 = 0 := by simp [bitPopcount_def]
@[simp] theorem bitPopcount_two_mul (n : ℕ) : bitPopcount (2 * n) = bitPopcount n := by
  simp [bitPopcount_def]
@[simp] theorem bitPopcount_two_mul_add_one (n : ℕ) :
    bitPopcount (2 * n + 1) = bitPopcount n + 1 := by simp [bitPopcount_def]

private theorem bitPopcount_succ_le (x : ℕ) : bitPopcount (x + 1) ≤ bitPopcount x + 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [bitPopcount_def]
  | bit b q ih =>
    cases b
    · simp only [Nat.bit_false, bitPopcount_two_mul_add_one, bitPopcount_two_mul, le_refl]
    · rw [Nat.bit_true, show 2 * q + 1 + 1 = 2 * (q + 1) by omega, bitPopcount_two_mul,
        bitPopcount_two_mul_add_one]; omega

/-- Adding `2 ^ k` increases `Nat.bitPopcount` by at most `1`. -/
theorem bitPopcount_add_two_pow_le (x k : ℕ) : bitPopcount (x + 2 ^ k) ≤ bitPopcount x + 1 := by
  induction k generalizing x with
  | zero => simpa using bitPopcount_succ_le x
  | succ k ih =>
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · rw [show 2 * q + 2 ^ (k + 1) = 2 * (q + 2 ^ k) by ring, bitPopcount_two_mul,
        bitPopcount_two_mul]; exact ih q
    · rw [show 2 * q + 1 + 2 ^ (k + 1) = 2 * (q + 2 ^ k) + 1 by ring,
        bitPopcount_two_mul_add_one, bitPopcount_two_mul_add_one]; have := ih q; omega

/-- Adding `2 ^ k` increases `Nat.bitPopcount` by `1` iff bit `k` of `x` is `false`. -/
theorem bitPopcount_add_two_pow_eq_iff (x k : ℕ) :
    bitPopcount (x + 2 ^ k) = bitPopcount x + 1 ↔ x.testBit k = false := by
  induction k generalizing x with
  | zero =>
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · simp [Nat.testBit_zero]
    · have := bitPopcount_succ_le q
      rw [pow_zero, show 2 * q + 1 + 1 = 2 * (q + 1) by omega, bitPopcount_two_mul,
        bitPopcount_two_mul_add_one, Nat.testBit_zero, show (2 * q + 1) % 2 = 1 by omega]
      simp only [decide_true, Bool.true_eq_false, iff_false]; omega
  | succ k ih =>
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · rw [show 2 * q + 2 ^ (k + 1) = 2 * (q + 2 ^ k) by ring, bitPopcount_two_mul,
        bitPopcount_two_mul, Nat.testBit_succ, Nat.mul_div_right q (by omega)]; exact ih q
    · rw [show 2 * q + 1 + 2 ^ (k + 1) = 2 * (q + 2 ^ k) + 1 by ring,
        bitPopcount_two_mul_add_one, bitPopcount_two_mul_add_one, Nat.testBit_succ,
        show (2 * q + 1) / 2 = q by omega]; simpa using ih q

/-- The binary popcount of a sum of `s.card` powers of two is at most `s.card`. -/
theorem bitPopcount_sum_two_pow_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    bitPopcount (∑ i ∈ s, 2 ^ f i) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (bitPopcount_add_two_pow_le _ _).trans (Nat.add_le_add_right ih 1)

/-- If a sum of powers of two over `s` achieves maximum popcount `s.card`, then the exponent map
`f` is injective on `s`. -/
theorem injOn_of_bitPopcount_sum_two_pow_eq {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : bitPopcount (∑ i ∈ s, 2 ^ f i) = s.card) : Set.InjOn f (s : Set α) := by
  classical
  intro a ha b hb hab; by_contra hne
  have ha' : a ∈ s := Finset.mem_coe.mp ha
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_coe.mp hb⟩
  let s' := (s.erase a).erase b
  have hsum : ∑ i ∈ s, 2 ^ f i = (∑ i ∈ s', 2 ^ f i) + 2 ^ (f a + 1) := by
    rw [← Finset.add_sum_erase s _ ha', ← Finset.add_sum_erase (s.erase a) _ hb', hab]; ring
  have h1 := Finset.card_erase_add_one ha'
  have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hb'
  have := bitPopcount_add_two_pow_le (∑ i ∈ s', 2 ^ f i) (f a + 1)
  have := bitPopcount_sum_two_pow_le s' f; rw [hsum] at h; omega

/-- Five-stage SWAR parallel popcount modulo `2 ^ 32 - 1` on a `bits`-bit natural number. -/
def swarPopcountMod (bits x : ℕ) : ℕ :=
  let full := (1 <<< bits) - 1
  let m0 := full / 3; let x1 := (x &&& m0) + ((x >>> 1) &&& m0)
  let m1 := full / 5; let x2 := (x1 &&& m1) + ((x1 >>> 2) &&& m1)
  let m2 := full / 17; let x3 := (x2 &&& m2) + ((x2 >>> 4) &&& m2)
  let m3 := full / 257; let x4 := (x3 &&& m3) + ((x3 >>> 8) &&& m3)
  let m4 := full / 65537; let x5 := (x4 &&& m4) + ((x4 >>> 16) &&& m4)
  x5 % ((1 <<< 32) - 1)

private theorem sum_mul_two_pow_lt {b L : ℕ} {f : ℕ → ℕ} (hf : ∀ j < L, f j < 2 ^ b) :
    ∑ j ∈ Finset.range L, f j * 2 ^ (b * j) < 2 ^ (b * L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, mul_one, pow_add]
    have hlt := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hfl : f L + 1 ≤ 2 ^ b := hf L (Nat.lt_succ_self L)
    calc _ < 2 ^ (b * L) + f L * 2 ^ (b * L) := Nat.add_lt_add_right hlt _
      _ = (f L + 1) * 2 ^ (b * L) := by ring
      _ ≤ 2 ^ b * 2 ^ (b * L) := Nat.mul_le_mul_right _ hfl
      _ = 2 ^ (b * L) * 2 ^ b := mul_comm _ _

private theorem testBit_add_mul_two_pow {a c m k : ℕ} (ha : a < 2 ^ m) :
    (a + c * 2 ^ m).testBit k = if k < m then a.testBit k else c.testBit (k - m) := by
  split_ifs with hk <;> rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  · have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add]; congr 1; omega
    have hdiv : (a + c * 2 ^ m) / 2 ^ k = a / 2 ^ k + c * 2 ^ (m - k) := by
      rw [hpow, ← mul_assoc, mul_comm c (2 ^ k), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
    rw [hdiv, hd, pow_succ, show c * (2 ^ d * 2) = 2 * (c * 2 ^ d) by ring,
      Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_sum_mul_two_pow {b L : ℕ} (hb : 0 < b) {f : ℕ → ℕ}
    (hf : ∀ j < L, f j < 2 ^ b) (k : ℕ) :
    (∑ j ∈ Finset.range L, f j * 2 ^ (b * j)).testBit k =
      (decide (k / b < L) && (f (k / b)).testBit (k % b)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,
      testBit_add_mul_two_pow (sum_mul_two_pow_lt fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))]
    by_cases hk : k < b * L
    · have hdiv : k / b < L := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using hk)
      simp only [hk, ↓reduceIte, ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj), hdiv,
        Nat.lt_succ_of_lt hdiv, decide_true, Bool.true_and]
    · simp only [hk, ↓reduceIte]
      have hge : L ≤ k / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; omega)
      by_cases hlt : k / b < L + 1
      · have heq : k / b = L := by omega
        have hsub : k - b * L = k % b := by have := Nat.div_add_mod k b; rw [heq] at this; omega
        simp [heq, hsub]
      · have hge' : b ≤ k - b * L := by
          have : (L + 1) * b ≤ k := (Nat.le_div_iff_mul_le hb).mp (by omega)
          rw [add_mul, one_mul, mul_comm] at this; omega
        simp only [hlt, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow ((hf L (Nat.lt_succ_self L)).trans_le
          (Nat.pow_le_pow_right (by omega) hge'))

private theorem eq_sum_bitField_mul_two_pow {b L y : ℕ} (hb : 0 < b) (hy : y < 2 ^ (b * L)) :
    y = ∑ j ∈ Finset.range L, bitField b y j * 2 ^ (b * j) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_sum_mul_two_pow hb (fun j _ ↦ bitField_lt b y j), testBit_bitField,
    Nat.div_add_mod k b, decide_eq_true (Nat.mod_lt k hb), Bool.true_and]
  by_cases hk : k / b < L
  · simp [hk]
  · simp only [hk, decide_false, Bool.false_and]
    have hge : b * L ≤ k := by linarith [(Nat.le_div_iff_mul_le hb).mp (show L ≤ k / b by omega)]
    exact Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by omega) hge))

private theorem bitField_sum_mul_two_pow {b L : ℕ} (hb : 0 < b) {f : ℕ → ℕ}
    (hf : ∀ j < L, f j < 2 ^ b) {j : ℕ} (hj : j < L) :
    bitField b (∑ i ∈ Finset.range L, f i * 2 ^ (b * i)) j = f j := by
  apply Nat.eq_of_testBit_eq; intro k; rw [testBit_bitField, testBit_sum_mul_two_pow hb hf]
  by_cases hk : k < b
  · simp [hk, hj, Nat.mul_add_div hb, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  · simp only [hk, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow ((hf j hj).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))).symm

private theorem swar_mask_eq (w L : ℕ) :
    (2 ^ (2 * w * L) - 1) / (2 ^ w + 1) =
      ∑ j ∈ Finset.range L, (2 ^ w - 1) * 2 ^ (2 * w * j) := by
  have hmul : (2 ^ w + 1) * (∑ j ∈ Finset.range L, (2 ^ w - 1) * 2 ^ (2 * w * j)) =
      2 ^ (2 * w * L) - 1 := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, mul_add, ih, ← mul_assoc]
      have hdiff : (2 ^ w + 1) * (2 ^ w - 1) = 2 ^ (2 * w) - 1 := by
        zify [Nat.one_le_two_pow (n := w), Nat.one_le_two_pow (n := 2 * w)]
        rw [mul_comm 2 w, pow_mul]; ring
      rw [hdiff]
      zify [Nat.one_le_two_pow (n := 2 * w * L), Nat.one_le_two_pow (n := 2 * w),
        Nat.one_le_two_pow (n := 2 * w * (L + 1))]
      rw [mul_add, mul_one, pow_add]; ring
  rw [← hmul, Nat.mul_div_right _ (by positivity)]

private theorem and_swar_mask_eq {w L : ℕ} (hw : 0 < w) (z : ℕ) :
    z &&& ((2 ^ (2 * w * L) - 1) / (2 ^ w + 1)) =
      ∑ j ∈ Finset.range L, bitField w z (2 * j) * 2 ^ (2 * w * j) := by
  have h2w : 0 < 2 * w := by omega
  have hpow : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w ≤ 2 * w)
    have := Nat.one_le_two_pow (n := w); omega
  have hbf_lt : ∀ i, bitField w z i < 2 ^ (2 * w) := fun i ↦
    (bitField_lt w z i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, swar_mask_eq, testBit_sum_mul_two_pow h2w (fun _ _ ↦ hpow),
    Nat.testBit_two_pow_sub_one, testBit_sum_mul_two_pow h2w (fun j _ ↦ hbf_lt (2 * j)),
    testBit_bitField]
  by_cases h1 : k / (2 * w) < L <;> by_cases h2 : k % (2 * w) < w <;>
    simp [h1, h2, show w * (2 * (k / (2 * w))) + k % (2 * w) = k by
      linarith [Nat.div_add_mod k (2 * w)]]

private theorem swar_step {w L y : ℕ} (hw : 0 < w) :
    let m := (2 ^ (2 * w * L) - 1) / (2 ^ w + 1)
    let y' := (y &&& m) + ((y >>> w) &&& m)
    y' < 2 ^ (2 * w * L) ∧
      ∑ j ∈ Finset.range L, bitField (2 * w) y' j = ∑ i ∈ Finset.range (2 * L), bitField w y i := by
  intro m y'
  have hbf_shift : ∀ j, bitField w (y >>> w) (2 * j) = bitField w y (2 * j + 1) := fun j ↦ by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_bitField, testBit_bitField, Nat.testBit_shiftRight]; congr 2; ring
  have hy'_eq : y' = ∑ j ∈ Finset.range L,
      (bitField w y (2 * j) + bitField w y (2 * j + 1)) * 2 ^ (2 * w * j) := by
    simp only [y', m, and_swar_mask_eq hw y, and_swar_mask_eq hw (y >>> w), hbf_shift,
      ← Finset.sum_add_distrib, ← add_mul]
  have hsum_lt : ∀ j, bitField w y (2 * j) + bitField w y (2 * j + 1) < 2 ^ (2 * w) := fun j ↦ by
    have := bitField_lt w y (2 * j); have := bitField_lt w y (2 * j + 1)
    have : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨hy'_eq ▸ sum_mul_two_pow_lt (fun j _ ↦ hsum_lt j), ?_⟩
  rw [Finset.sum_congr rfl fun j hj ↦
    hy'_eq ▸ bitField_sum_mul_two_pow (by omega) (fun j _ ↦ hsum_lt j) (Finset.mem_range.mp hj)]
  clear hy'_eq hsum_lt hbf_shift m y'
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (L + 1) = 2 * L + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_assoc]

private theorem sum_bitField_one_eq_bitPopcount {bits x : ℕ} (hx : x < 2 ^ bits) :
    ∑ i ∈ Finset.range bits, bitField 1 x i = bitPopcount x := by
  have hterm : ∀ i, bitField 1 x i = if x.testBit i then 1 else 0 := fun i ↦ by
    apply Nat.eq_of_testBit_eq; intro k; rw [testBit_bitField]
    cases k with
    | zero => cases h : x.testBit i <;> simp [h]
    | succ k =>
      have h1 : (1 : ℕ).testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases x.testBit i <;> simp [h1]
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
  have hset : (Finset.range bits).filter (fun i ↦ x.testBit i = true) =
      Finset.equivBitIndices x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.equivBitIndices_apply,
      List.mem_toFinset, Nat.mem_bitIndices, and_iff_right_iff_imp]
    intro hi; by_contra hge
    rw [Nat.testBit_lt_two_pow (hx.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))] at hi; cases hi
  rw [hset, Finset.equivBitIndices_apply, List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    bitPopcount_def]

/-- Exact correctness of `Nat.swarPopcountMod`: when `32 ∣ bits` and `x < 2 ^ bits`,
`swarPopcountMod bits x` equals `bitPopcount x % (2 ^ 32 - 1)`. -/
theorem swarPopcountMod_eq {bits x : ℕ} (hbits : 32 ∣ bits) (hx : x < 2 ^ bits) :
    swarPopcountMod bits x = bitPopcount x % (2 ^ 32 - 1) := by
  rcases hbits with ⟨k, rfl⟩
  unfold swarPopcountMod
  rw [show (1 <<< (32 * k)) - 1 = 2 ^ (32 * k) - 1 by simp [Nat.shiftLeft_eq],
    show (1 <<< 32) - 1 = 2 ^ 32 - 1 by decide]; dsimp only
  set full := 2 ^ (32 * k) - 1
  set x1 := (x &&& full / 3) + ((x >>> 1) &&& full / 3)
  set x2 := (x1 &&& full / 5) + ((x1 >>> 2) &&& full / 5)
  set x3 := (x2 &&& full / 17) + ((x2 >>> 4) &&& full / 17)
  set x4 := (x3 &&& full / 257) + ((x3 >>> 8) &&& full / 257)
  set x5 := (x4 &&& full / 65537) + ((x4 >>> 16) &&& full / 65537)
  have hst := fun w L y (hw : 0 < w) (he : 2 * w * L = 32 * k) ↦
    he ▸ swar_step (w := w) (L := L) (y := y) hw
  have h1 := hst 1 (16 * k) x (by omega) (by ring); have h2 := hst 2 (8 * k) x1 (by omega) (by ring)
  have h3 := hst 4 (4 * k) x2 (by omega) (by ring); have h4 := hst 8 (2 * k) x3 (by omega) (by ring)
  have h5 := hst 16 k x4 (by omega) (by ring)
  have hsum : ∑ j ∈ Finset.range k, bitField 32 x5 j = bitPopcount x := by
    calc ∑ j ∈ Finset.range k, bitField 32 x5 j
        = ∑ i ∈ Finset.range (2 * k), bitField 16 x4 i := h5.2
      _ = ∑ i ∈ Finset.range (4 * k), bitField 8 x3 i := by
          simpa [show 2 * (2 * k) = 4 * k by ring] using h4.2
      _ = ∑ i ∈ Finset.range (8 * k), bitField 4 x2 i := by
          simpa [show 2 * (4 * k) = 8 * k by ring] using h3.2
      _ = ∑ i ∈ Finset.range (16 * k), bitField 2 x1 i := by
          simpa [show 2 * (8 * k) = 16 * k by ring] using h2.2
      _ = ∑ i ∈ Finset.range (32 * k), bitField 1 x i := by
          simpa [show 2 * (16 * k) = 32 * k by ring] using h1.2
      _ = bitPopcount x := sum_bitField_one_eq_bitPopcount hx
  have hx5_lt : x5 < 2 ^ (32 * k) := h5.1
  have hmod : x5 ≡ ∑ j ∈ Finset.range k, bitField 32 x5 j [MOD 2 ^ 32 - 1] := by
    conv_lhs => rw [eq_sum_bitField_mul_two_pow (b := 32) (L := k) (by omega) hx5_lt]
    have hsm : ∀ n, ∑ j ∈ Finset.range n, bitField 32 x5 j * 2 ^ (32 * j) ≡
        ∑ j ∈ Finset.range n, bitField 32 x5 j [MOD 2 ^ 32 - 1] := fun n ↦ by
      induction n with
      | zero => simp [Nat.ModEq]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hbase : 2 ^ 32 ≡ 1 [MOD 2 ^ 32 - 1] := by rw [Nat.ModEq]; decide
        exact ih.add (by simpa [pow_mul] using (hbase.pow n).mul_left (bitField 32 x5 n))
    exact hsm k
  rwa [hsum] at hmod

namespace SidonGapTree

/-- Pure-kernel `E * E` bitmask certifier for whether the sequence encoded by `t` is a Sidon
set. -/
def checkSidon (t : SidonGapTree) (bits : ℕ) : Bool :=
  let (e, s) := t.evalE; let (esq, _) := t.evalEsq
  let k := t.count; let pairs := k * (k + 1) / 2
  t.allPos && (bits % 32 == 0) && (2 * s + 1 < bits) && (pairs < (1 <<< 32) - 1) &&
    (swarPopcountMod bits ((e * e + esq) >>> 1) == pairs)

private def upperPairs (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≤ p.2

private theorem card_upperPairs (k : ℕ) : (upperPairs k).card = k * (k + 1) / 2 := by
  have hsum : (upperPairs k).card = ∑ j : Fin k, (j.1 + 1) := by
    rw [upperPairs, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_filter, ← Finset.card_range (j.1 + 1)]
    refine Finset.card_nbij (fun i ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr <|
        Nat.lt_succ_of_le (by simpa using hi)) (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_
    have hxj : x ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact ⟨⟨x, lt_of_le_of_lt hxj j.2⟩,
      by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxj, rfl⟩
  rw [hsum]; clear hsum; induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
    rw [hm, show (k + 1) * (k + 1 + 1) = 2 * (m + k + 1) by linarith]; omega

private theorem sum_diag_fin {k : ℕ} (f : Fin k → Fin k → ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 = p.2), f p.1 p.2 =
      ∑ i : Fin k, f i i :=
  Finset.sum_nbij (fun p ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun p hp q hq hpq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.symm.trans (hpq.trans hq.2)))
    (fun i _ ↦ ⟨(i, i), by simp, rfl⟩) (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])

private theorem sum_prod_fin_split {k : ℕ} (f : Fin k → Fin k → ℕ) :
    ∑ i : Fin k, ∑ j : Fin k, f i j =
      (∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2), f p.1 p.2) +
        (∑ i : Fin k, f i i) +
        (∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2), f p.2 p.1) := by
  let ltP := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2
  let eqP := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 = p.2
  let gtP := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.2 < p.1
  have hd1 : Disjoint ltP eqP := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [ltP, eqP, Finset.mem_filter] at h1 h2; exact lt_irrefl _ (h2.2 ▸ h1.2)
  have hd2 : Disjoint (ltP ∪ eqP) gtP := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_union, ltP, eqP, gtP, Finset.mem_filter] at h1 h2
    exact h1.elim (fun h ↦ lt_asymm h.2 h2.2) (fun h ↦ lt_irrefl _ (h.2 ▸ h2.2))
  have hunion : (ltP ∪ eqP) ∪ gtP = Finset.univ := by
    ext p; simp only [Finset.mem_union, ltP, eqP, gtP, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
  have hgt : ∑ p ∈ gtP, f p.1 p.2 = ∑ p ∈ ltP, f p.2 p.1 :=
    Finset.sum_nbij Prod.swap (fun p hp ↦ by simp_all [gtP, ltP])
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simp_all [gtP, ltP], Prod.swap_swap p⟩) (fun _ _ ↦ rfl)
  have hprod : ∑ i : Fin k, ∑ j : Fin k, f i j = ∑ p ∈ (ltP ∪ eqP) ∪ gtP, f p.1 p.2 := by
    rw [hunion, ← Finset.sum_product']; rfl
  rw [hprod, Finset.sum_union hd2, Finset.sum_union hd1, sum_diag_fin, hgt]

private theorem sum_upperPairs_eq (t : SidonGapTree) :
    (t.evalE.1 * t.evalE.1 + t.evalEsq.1) >>> 1 =
      ∑ p ∈ upperPairs t.count, 2 ^ (t.valAt p.1 + t.valAt p.2) := by
  let ltP := (Finset.univ : Finset (Fin t.count × Fin t.count)).filter fun p ↦ p.1 < p.2
  let eqP := (Finset.univ : Finset (Fin t.count × Fin t.count)).filter fun p ↦ p.1 = p.2
  have h2 : t.evalE.1 * t.evalE.1 + t.evalEsq.1 =
      2 * ∑ p ∈ upperPairs t.count, 2 ^ (t.valAt p.1 + t.valAt p.2) := by
    rw [evalE_fst, evalEsq_fst, Finset.sum_mul_sum]
    simp_rw [← pow_add, show ∀ a, 2 * a = a + a by intro a; omega]
    rw [sum_prod_fin_split (fun i j ↦ 2 ^ (t.valAt i + t.valAt j))]
    have hcomm : ∑ p ∈ ltP, 2 ^ (t.valAt p.2 + t.valAt p.1) =
        ∑ p ∈ ltP, 2 ^ (t.valAt p.1 + t.valAt p.2) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
    have hup : upperPairs t.count = ltP ∪ eqP := by
      ext p; simp [upperPairs, ltP, eqP, le_iff_lt_or_eq]
    have hd1 : Disjoint ltP eqP := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [ltP, eqP, Finset.mem_filter] at h1 h2; exact lt_irrefl _ (h2.2 ▸ h1.2)
    rw [hcomm, hup, Finset.sum_union hd1, sum_diag_fin (fun i j ↦ 2 ^ (t.valAt i + t.valAt j))]
    ring
  rw [Nat.shiftRight_eq_div_pow, pow_one, h2, Nat.mul_div_right _ (by omega)]

private theorem sum_two_pow_image_lt {α : Type*} {s : Finset α} {f : α → ℕ} {M : ℕ}
    (hinj : Set.InjOn f (s : Set α)) (hbound : ∀ x ∈ s, f x < M) : ∑ x ∈ s, 2 ^ f x < 2 ^ M := by
  have hsub : s.image f ⊆ Finset.range M := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact Finset.mem_range.mpr (hbound x hx)
  have hgeom : ∀ n, ∑ y ∈ Finset.range n, 2 ^ y + 1 = 2 ^ n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  calc ∑ x ∈ s, 2 ^ f x = ∑ y ∈ s.image f, 2 ^ y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Finset.range M, 2 ^ y := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ M := by have := hgeom M; omega

/-- If `t.checkSidon bits = true`, then ordered pairs `(i, j)` with `i ≤ j` have distinct
pairwise sums `t.valAt i + t.valAt j`. -/
theorem ordered_add_eq_of_checkSidon {t : SidonGapTree} {bits : ℕ}
    (h : t.checkSidon bits = true) {i j k l : Fin t.count}
    (hij : i ≤ j) (hkl : k ≤ l) (hsum : t.valAt i + t.valAt j = t.valAt k + t.valAt l) :
    i = k ∧ j = l := by
  unfold checkSidon at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, evalE_snd] at h
  rcases h with ⟨⟨⟨⟨hpos, hmod⟩, hbits⟩, hlt32⟩, hswar⟩
  have hinjVal := valAt_injective hpos
  have he : t.evalE.1 < 2 ^ (t.totalSum + 1) := evalE_fst t ▸ sum_two_pow_image_lt
    (fun a _ b _ h ↦ hinjVal h) fun a _ ↦ Nat.lt_succ_of_le (valAt_le_totalSum a.2)
  have hesq : t.evalEsq.1 < 2 ^ (2 * t.totalSum + 1) := evalEsq_fst t ▸ sum_two_pow_image_lt
    (fun a _ b _ h ↦ hinjVal (Nat.eq_of_mul_eq_mul_left (by omega) h))
    fun a _ ↦ Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (valAt_le_totalSum a.2))
  have hX_lt : (t.evalE.1 * t.evalE.1 + t.evalEsq.1) >>> 1 < 2 ^ bits := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hsq : t.evalE.1 * t.evalE.1 < 2 ^ (2 * t.totalSum + 2) :=
      (Nat.mul_lt_mul'' he he).trans_eq (by rw [← pow_add]; congr 1; omega)
    have hesq' : t.evalEsq.1 < 2 ^ (2 * t.totalSum + 2) :=
      hesq.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    exact (show (t.evalE.1 * t.evalE.1 + t.evalEsq.1) / 2 < 2 ^ (2 * t.totalSum + 2) by
      omega).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  rw [swarPopcountMod_eq (Nat.dvd_of_mod_eq_zero hmod) hX_lt, sum_upperPairs_eq] at hswar
  have hbp_le : bitPopcount (∑ p ∈ upperPairs t.count, 2 ^ (t.valAt p.1 + t.valAt p.2)) ≤
      t.count * (t.count + 1) / 2 := card_upperPairs t.count ▸ bitPopcount_sum_two_pow_le _ _
  rw [show (1 <<< 32) - 1 = 2 ^ 32 - 1 by decide] at hlt32
  have hbp_eq : bitPopcount (∑ p ∈ upperPairs t.count, 2 ^ (t.valAt p.1 + t.valAt p.2)) =
      (upperPairs t.count).card := by
    rw [Nat.mod_eq_of_lt (hbp_le.trans_lt hlt32)] at hswar; rw [card_upperPairs]; exact hswar
  exact Prod.mk.inj (injOn_of_bitPopcount_sum_two_pow_eq hbp_eq
    (by simp [upperPairs, hij]) (by simp [upperPairs, hkl]) hsum)

/-- Main Sidon certification theorem: if `t.checkSidon bits = true`, then the range of `t.valAt`
over `Fin t.count` is an additive Sidon set (`Set.IsAddSidon`). -/
theorem isAddSidon_of_checkSidon {t : SidonGapTree} {bits : ℕ} (h : t.checkSidon bits = true) :
    Set.IsAddSidon (Set.range fun i : Fin t.count ↦ t.valAt i) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hsum
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · obtain ⟨rfl, rfl⟩ := ordered_add_eq_of_checkSidon h hij hkl hsum; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ordered_add_eq_of_checkSidon h hij hlk (hsum.trans (add_comm _ _))
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ordered_add_eq_of_checkSidon h hji hkl ((add_comm _ _).trans hsum)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ordered_add_eq_of_checkSidon h hji hlk
      ((add_comm _ _).trans (hsum.trans (add_comm _ _)))
    exact Or.inl ⟨rfl, rfl⟩

/-- Exact positive difference bitmask characterization: when `t` has positive gaps and encodes an
additive Sidon set, bit `δ` of `((t.evalE.1 * t.evalR.1) >>> t.totalSum) - t.count` is `true` if
and only if `δ = t.valAt i - t.valAt j` for some `j < i` in `Fin t.count`. -/
theorem testBit_diffMask_iff {t : SidonGapTree} (hpos : t.allPos = true)
    (hsid : Set.IsAddSidon (Set.range fun i : Fin t.count ↦ t.valAt i)) (δ : ℕ) :
    (((t.evalE.1 * t.evalR.1) >>> t.totalSum) - t.count).testBit δ = true ↔
      ∃ (j i : Fin t.count), j < i ∧ t.valAt i - t.valAt j = δ := by
  let ltP := (Finset.univ : Finset (Fin t.count × Fin t.count)).filter fun p ↦ p.1 < p.2
  have hinjVal := valAt_injective hpos
  have hdiff_inj : Set.InjOn (fun p : Fin t.count × Fin t.count ↦ t.valAt p.2 - t.valAt p.1)
      (ltP : Set (Fin t.count × Fin t.count)) := fun p hp q hq hpq ↦ by
    simp only [ltP, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hltp := valAt_strictMono hpos hp p.2.2; have := valAt_strictMono hpos hq q.2.2
    rcases hsid ⟨p.2, rfl⟩ ⟨q.1, rfl⟩ ⟨q.2, rfl⟩ ⟨p.1, rfl⟩ (by dsimp only at hpq ⊢; omega) with
      ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (hinjVal h2.symm) (hinjVal h1)
    · exact (ne_of_lt hltp h1.symm).elim
  have hprod : t.evalE.1 * t.evalR.1 =
      ((∑ p ∈ ltP, 2 ^ (t.valAt p.2 - t.valAt p.1)) + t.count) * 2 ^ t.totalSum +
        ∑ p ∈ ltP, 2 ^ (t.totalSum - (t.valAt p.2 - t.valAt p.1)) := by
    rw [evalE_fst, evalR_fst, Finset.sum_mul_sum]; simp_rw [← pow_add]
    rw [sum_prod_fin_split (fun i j ↦ 2 ^ (t.valAt i + (t.totalSum - t.valAt j)))]
    have heq_s : ∑ i : Fin t.count, 2 ^ (t.valAt i + (t.totalSum - t.valAt i)) =
        t.count * 2 ^ t.totalSum := by
      simp [show ∀ i : Fin t.count, 2 ^ (t.valAt i + (t.totalSum - t.valAt i)) = 2 ^ t.totalSum from
        fun i ↦ by have := valAt_le_totalSum i.2; congr 1; omega]
    have hlt_s : ∑ p ∈ ltP, 2 ^ (t.valAt p.1 + (t.totalSum - t.valAt p.2)) =
        ∑ p ∈ ltP, 2 ^ (t.totalSum - (t.valAt p.2 - t.valAt p.1)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have := valAt_strictMono hpos (Finset.mem_filter.mp hp).2 p.2.2
        have := valAt_le_totalSum p.2.2; congr 1; omega
    have hgt_s : ∑ p ∈ ltP, 2 ^ (t.valAt p.2 + (t.totalSum - t.valAt p.1)) =
        (∑ p ∈ ltP, 2 ^ (t.valAt p.2 - t.valAt p.1)) * 2 ^ t.totalSum := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have := valAt_strictMono hpos (Finset.mem_filter.mp hp).2 p.2.2
      have := valAt_le_totalSum p.2.2; rw [← pow_add]; congr 1; omega
    rw [heq_s, hlt_s, hgt_s, add_mul]; ring
  have hlo_lt : ∑ p ∈ ltP, 2 ^ (t.totalSum - (t.valAt p.2 - t.valAt p.1)) < 2 ^ t.totalSum :=
    sum_two_pow_image_lt (fun p hp q hq hgpq ↦ by
      have := valAt_strictMono hpos (Finset.mem_filter.mp hp).2 p.2.2
      have := valAt_strictMono hpos (Finset.mem_filter.mp hq).2 q.2.2
      have := valAt_le_totalSum p.2.2; have := valAt_le_totalSum q.2.2
      exact hdiff_inj hp hq (by dsimp only at hgpq ⊢; omega)) (fun p hp ↦ by
      have := valAt_strictMono hpos (Finset.mem_filter.mp hp).2 p.2.2
      have := valAt_le_totalSum p.2.2; omega)
  have hd_eq : ((t.evalE.1 * t.evalR.1) >>> t.totalSum) - t.count =
      ∑ x ∈ ltP.image (fun p ↦ t.valAt p.2 - t.valAt p.1), 2 ^ x := by
    rw [Nat.shiftRight_eq_div_pow, hprod, add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos t.totalSum), Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_sub_cancel, Finset.sum_image hdiff_inj]
  rw [hd_eq, Nat.testBit_sum_two_pow, decide_eq_true_iff, Finset.mem_image]
  exact ⟨fun ⟨⟨j, i⟩, hp, hδ⟩ ↦ ⟨j, i, (Finset.mem_filter.mp hp).2, hδ⟩,
    fun ⟨j, i, hji, hδ⟩ ↦ ⟨(j, i), by simp [ltP, hji], hδ⟩⟩

end SidonGapTree

/-! ### Shared bitmask test helpers -/

private theorem testBit_of_and_mask_eq {x g t : ℕ}
    (h : ((x >>> 1) &&& ((1 <<< (g - 1)) - 1)) = (1 <<< (g - 1)) - 1)
    (ht1 : 0 < t) (ht2 : t < g) : x.testBit t = true := by
  have hbit := congrArg (fun n ↦ n.testBit (t - 1)) h
  rw [show (1 <<< (g - 1)) - 1 = 2 ^ (g - 1) - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega),
    Bool.and_true] at hbit
  rwa [show 1 + (t - 1) = t by omega] at hbit

private theorem testBit_eq_true_of_shiftRight_mod_two {x k : ℕ} (h : (x >>> k) % 2 = 1) :
    x.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h]; rfl

private theorem testBit_eq_false_of_shiftRight_mod_two {x k : ℕ} (h : (x >>> k) % 2 = 0) :
    x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h]; rfl

/-! ### Single-pass prefix greediness certifier -/

/-- A single step in a prefix Sidon certificate: either a greedy step (certifying minimality of
the gap) or an override step (certifying only the Sidon property). -/
inductive SidonStep where
  /-- Certify that `gap` is the smallest positive Sidon-compatible gap. -/
  | greedy (gap : ℕ)
  /-- Certify only that `gap` is positive and Sidon-compatible. -/
  | override (gap : ℕ)
  deriving Repr, DecidableEq

/-- Extract the positive gap of a `SidonStep`. -/
def SidonStep.gap : SidonStep → ℕ | .greedy g => g | .override g => g
/-- Whether a `SidonStep` enforces greedy minimality. -/
def SidonStep.isGreedy : SidonStep → Bool | .greedy _ => true | .override _ => false

/-- Balanced binary tree of `SidonStep` lists for low-depth kernel execution. -/
inductive SidonStepTree where
  /-- A leaf storing a list of steps. -/
  | leaf (xs : List SidonStep)
  /-- An internal node joining left and right subtrees. -/
  | node (l r : SidonStepTree)
  deriving Repr, DecidableEq

/-- Flatten a `SidonStepTree` into its in-order list of steps. -/
def SidonStepTree.toList : SidonStepTree → List SidonStep
  | .leaf xs => xs | .node l r => l.toList ++ r.toList
/-- List of consecutive gaps encoded by a `SidonStepTree`. -/
def SidonStepTree.gaps (st : SidonStepTree) : List ℕ := st.toList.map SidonStep.gap

/-- Bitmask state maintained by the single-pass prefix Sidon automaton. -/
structure SidonBitState where
  /-- Most recently appended sequence element `a_{n-1}`. -/
  last : ℕ
  /-- Reverse-shift bitmask `∑_{i < n} 2 ^ (a_{n-1} - a_i)`. -/
  revMask : ℕ
  /-- Positive difference bitmask `∑_{i < j < n} 2 ^ (a_j - a_i)`. -/
  diffMask : ℕ
  /-- Forbidden future offset bitmask relative to `last`. -/
  forbidMask : ℕ
  deriving Repr, DecidableEq

/-- Update a `SidonBitState` after appending a new element at positive offset `g`. -/
def SidonBitState.advance (s : SidonBitState) (g : ℕ) : SidonBitState :=
  let newDiffs := s.revMask <<< g; let diffMask' := s.diffMask ||| newDiffs
  { last := s.last + g, revMask := newDiffs ||| 1,
    diffMask := diffMask', forbidMask := (s.forbidMask >>> g) ||| diffMask' }

/-- Advance a `SidonBitState` by one `SidonStep`, returning `none` if any check fails. -/
def SidonBitState.step (s : SidonBitState) : SidonStep → Option SidonBitState
  | .greedy g =>
    let m := (1 <<< (g - 1)) - 1
    if 0 < g && (((s.forbidMask >>> 1) &&& m) == m) && ((s.forbidMask >>> g) % 2 == 0) then
      some (s.advance g)
    else none
  | .override g =>
    if 0 < g && ((s.forbidMask >>> g) % 2 == 0) then some (s.advance g) else none

/-- Execute a list of `SidonStep`s sequentially from an initial `SidonBitState`. -/
def runSidonStepList : SidonBitState → List SidonStep → Option SidonBitState
  | s, [] => some s
  | s, st :: rest => match s.step st with | none => none | some s' => runSidonStepList s' rest

/-- Execute a balanced `SidonStepTree` from an initial `SidonBitState`. -/
def runSidonStepTree : SidonBitState → SidonStepTree → Option SidonBitState
  | s, .leaf xs => runSidonStepList s xs
  | s, .node l r =>
    match runSidonStepTree s l with | none => none | some s' => runSidonStepTree s' r

private theorem runSidonStepList_append (s : SidonBitState) (xs ys : List SidonStep) :
    runSidonStepList s (xs ++ ys) =
      match runSidonStepList s xs with | none => none | some s' => runSidonStepList s' ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.cons_append, runSidonStepList]
    cases s.step st with | none => rfl | some s' => exact ih s'

private theorem runSidonStepTree_eq_list (s : SidonBitState) (st : SidonStepTree) :
    runSidonStepTree s st = runSidonStepList s st.toList := by
  induction st generalizing s with
  | leaf _ => rfl
  | node l r ihl ihr =>
    rw [runSidonStepTree, SidonStepTree.toList, runSidonStepList_append, ihl]
    cases runSidonStepList s l.toList with | none => rfl | some s' => exact ihr s'

private theorem range_fin_congr {f : ℕ → ℕ} {m n : ℕ} (h : m = n) :
    (Set.range fun i : Fin m ↦ f i) = Set.range fun i : Fin n ↦ f i := by subst h; rfl

private structure StepInv (f : ℕ → ℕ) (n : ℕ) (s : SidonBitState) : Prop where
  pos_n : 0 < n
  last_eq : s.last = f (n - 1)
  all_pos : ∀ i < n, 0 < f i
  mono : ∀ i j, i < j → j < n → f i < f j
  sidon : Set.IsAddSidon (Set.range fun i : Fin n ↦ f i)
  rev : ∀ d, s.revMask.testBit d = true ↔ ∃ i < n, f (n - 1) - f i = d
  diff : ∀ δ, s.diffMask.testBit δ = true ↔ ∃ i < n, ∃ j < n, i < j ∧ f j - f i = δ
  forb : ∀ δ, 0 < δ → (s.forbidMask.testBit δ = true ↔
    ∃ i < n, ∃ j < n, ∃ k < n, f i + f j = f k + (f (n - 1) + δ))

private theorem isAddSidon_fin_succ {f : ℕ → ℕ} {n : ℕ}
    (hsid : Set.IsAddSidon (Set.range fun i : Fin n ↦ f i)) (hmono : ∀ i < n, f i < f n)
    (hno : ∀ i < n, ∀ j < n, ∀ k < n, f i + f j ≠ f k + f n) :
    Set.IsAddSidon (Set.range fun i : Fin (n + 1) ↦ f i) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hsum; dsimp only at hsum ⊢
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | hi <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk | hk <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l.2) with hl | hl
  · exact hsid ⟨⟨i.1, hi⟩, rfl⟩ ⟨⟨j.1, hj⟩, rfl⟩ ⟨⟨k.1, hk⟩, rfl⟩ ⟨⟨l.1, hl⟩, rfl⟩ hsum
  · exact (hno i.1 hi j.1 hj k.1 hk (by simpa [hl] using hsum)).elim
  · exact (hno i.1 hi j.1 hj l.1 hl (by simpa [hk, add_comm] using hsum)).elim
  · have := hmono i.1 hi; have := hmono j.1 hj; simp only [hk, hl] at hsum; omega
  · exact (hno k.1 hk l.1 hl i.1 hi (by simpa [hj] using hsum.symm)).elim
  · simp only [hj, hl] at hsum; exact Or.inl ⟨by omega, by rw [hj, hl]⟩
  · simp only [hj, hk] at hsum; exact Or.inr ⟨by omega, by rw [hj, hk]⟩
  · have := hmono i.1 hi; simp only [hj, hk, hl] at hsum; omega
  · exact (hno k.1 hk l.1 hl j.1 hj (by simpa [hi, add_comm] using hsum.symm)).elim
  · simp only [hi, hl] at hsum; exact Or.inr ⟨by rw [hi, hl], by omega⟩
  · simp only [hi, hk] at hsum; exact Or.inl ⟨by rw [hi, hk], by omega⟩
  · have := hmono j.1 hj; simp only [hi, hk, hl] at hsum; omega
  · have := hmono k.1 hk; have := hmono l.1 hl; simp only [hi, hj] at hsum; omega
  · have := hmono k.1 hk; simp only [hi, hj, hl] at hsum; omega
  · have := hmono l.1 hl; simp only [hi, hj, hk] at hsum; omega
  · exact Or.inl ⟨by rw [hi, hk], by rw [hj, hl]⟩

private theorem stepInv_step {f : ℕ → ℕ} {n : ℕ} {s s' : SidonBitState} {st : SidonStep}
    (hinv : StepInv f n s) (hfn : f n = f (n - 1) + st.gap) (hstep : s.step st = some s') :
    StepInv f (n + 1) s' ∧ (st.isGreedy = true → ∀ x, f (n - 1) < x → x < f n →
      ∃ i < n, ∃ j < n, ∃ k < n, f i + f j = f k + x) := by
  have hunpack : 0 < st.gap ∧ s.forbidMask.testBit st.gap = false ∧ s' = s.advance st.gap ∧
      (st.isGreedy = true →
        ((s.forbidMask >>> 1) &&& ((1 <<< (st.gap - 1)) - 1)) = (1 <<< (st.gap - 1)) - 1) := by
    cases st <;> simp only [SidonBitState.step, SidonStep.gap, SidonStep.isGreedy] at hstep ⊢ <;>
      split_ifs at hstep with hc <;> simp only [Option.some.injEq] at hstep <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    · exact ⟨hc.1.1, testBit_eq_false_of_shiftRight_mod_two hc.2, hstep.symm, fun _ ↦ hc.1.2⟩
    · exact ⟨hc.1, testBit_eq_false_of_shiftRight_mod_two hc.2, hstep.symm, fun h ↦ by cases h⟩
  rcases hunpack with ⟨hg, hnotforb, hs', hgreedy⟩; subst hs'; have hn1 := hinv.pos_n
  have hle_last : ∀ i < n, f i ≤ f (n - 1) := fun i hi ↦
    if h : i = n - 1 then by rw [h] else (hinv.mono i (n - 1) (by omega) (by omega)).le
  have hmono' : ∀ i j, i < j → j < n + 1 → f i < f j := fun i j hij hj ↦ by
    by_cases hjn : j < n
    · exact hinv.mono i j hij hjn
    · have := hle_last i (by omega); rw [show j = n by omega]; omega
  have hpos' : ∀ i < n + 1, 0 < f i := fun i hi ↦ by
    by_cases hin : i < n
    · exact hinv.all_pos i hin
    · have := hinv.all_pos (n - 1) (by omega); rw [show i = n by omega]; omega
  have hno : ∀ i < n, ∀ j < n, ∀ k < n, f i + f j ≠ f k + f n := fun i hi j hj k hk heq ↦ by
    have htb := (hinv.forb st.gap hg).mpr ⟨i, hi, j, hj, k, hk, by rw [← hfn]; exact heq⟩
    rw [hnotforb] at htb; cases htb
  have hnew : ∀ d, (s.revMask <<< st.gap).testBit d = true ↔ ∃ i < n, f n - f i = d := fun d ↦ by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hinv.rev]
    exact ⟨fun ⟨hle, i, hi, heq⟩ ↦ ⟨i, hi, by have := hle_last i hi; omega⟩,
      fun ⟨i, hi, heq⟩ ↦ ⟨by have := hle_last i hi; omega, i, hi, by have := hle_last i hi; omega⟩⟩
  have hrev' : ∀ d, ((s.revMask <<< st.gap) ||| 1).testBit d = true ↔
      ∃ i < n + 1, f n - f i = d := fun d ↦ by
    rw [Nat.testBit_or, Bool.or_eq_true, hnew, show (1 : ℕ) = 2 ^ 0 from rfl,
      Nat.testBit_two_pow, decide_eq_true_eq]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi, heq⟩ ↦ ⟨i, by omega, heq⟩)
      (fun h0 ↦ ⟨n, by omega, by omega⟩), fun ⟨i, hi, heq⟩ ↦ ?_⟩
    by_cases hin : i < n
    · exact Or.inl ⟨i, hin, heq⟩
    · exact Or.inr (by rw [show i = n by omega] at heq; omega)
  have hdiff' : ∀ δ, (s.diffMask ||| (s.revMask <<< st.gap)).testBit δ = true ↔
      ∃ i < n + 1, ∃ j < n + 1, i < j ∧ f j - f i = δ := fun δ ↦ by
    rw [Nat.testBit_or, Bool.or_eq_true, hinv.diff, hnew]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi, j, hj, hij, heq⟩ ↦ ⟨i, by omega, j, by omega, hij, heq⟩)
      (fun ⟨i, hi, heq⟩ ↦ ⟨i, by omega, n, by omega, hi, heq⟩), fun ⟨i, hi, j, hj, hij, heq⟩ ↦ ?_⟩
    by_cases hjn : j < n
    · exact Or.inl ⟨i, by omega, j, hjn, hij, heq⟩
    · exact Or.inr ⟨i, by omega, by rwa [show j = n by omega] at heq⟩
  have hforb' : ∀ δ, 0 < δ →
      (((s.forbidMask >>> st.gap) ||| (s.diffMask ||| (s.revMask <<< st.gap))).testBit δ = true ↔
        ∃ i < n + 1, ∃ j < n + 1, ∃ k < n + 1, f i + f j = f k + (f n + δ)) := fun δ hδ ↦ by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, hinv.forb (st.gap + δ) (by omega),
      hdiff']
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi, j, hj, k, hk, heq⟩ ↦
      ⟨i, by omega, j, by omega, k, by omega, by omega⟩) (fun ⟨k, hk, j, hj, hkj, heq⟩ ↦
      ⟨n, by omega, j, hj, k, hk, by have := hmono' k j hkj hj; omega⟩),
      fun ⟨i, hi, j, hj, k, hk, heq⟩ ↦ ?_⟩
    have hle_n : ∀ u < n + 1, f u ≤ f n := fun u hu ↦
      if h : u = n then by rw [h] else (hmono' u n (by omega) (by omega)).le
    have hkn : k < n := by
      by_contra hge; have := hle_n i hi; have := hle_n j hj
      rw [show k = n by omega] at heq; omega
    have hdiff_of_eq : ∀ u < n + 1, f u + f n = f k + (f n + δ) →
        ∃ a < n + 1, ∃ b < n + 1, a < b ∧ f b - f a = δ := fun u hu hequ ↦ by
      have hku : k < u := by
        by_contra hge
        have : f u ≤ f k := if h : u = k then by rw [h] else (hmono' u k (by omega) (by omega)).le
        omega
      exact ⟨k, by omega, u, hu, hku, by omega⟩
    by_cases hin : i < n <;> by_cases hjn : j < n
    · exact Or.inl ⟨i, hin, j, hjn, k, hkn, by omega⟩
    · exact Or.inr (hdiff_of_eq i hi (by rwa [show j = n by omega] at heq))
    · exact Or.inr (hdiff_of_eq j hj (by rw [show i = n by omega] at heq; omega))
    · exact Or.inr (hdiff_of_eq n (by omega)
        (by rw [show i = n by omega, show j = n by omega] at heq; omega))
  refine ⟨⟨by omega, by simp [SidonBitState.advance, hinv.last_eq, hfn], hpos', hmono',
    isAddSidon_fin_succ hinv.sidon (fun i hi ↦ hmono' i n hi (by omega)) hno,
    by simpa [SidonBitState.advance] using hrev', hdiff',
    by simpa [SidonBitState.advance] using hforb'⟩, fun hgr x hx1 hx2 ↦ ?_⟩
  obtain ⟨i, hi, j, hj, k, hk, heq⟩ := (hinv.forb (x - f (n - 1)) (by omega)).mp
    (testBit_of_and_mask_eq (hgreedy hgr) (t := x - f (n - 1)) (by omega) (by omega))
  exact ⟨i, hi, j, hj, k, hk, by omega⟩

private theorem runSidonStepList_sound {f : ℕ → ℕ} {xs : List SidonStep} {n : ℕ}
    {s sEnd : SidonBitState} (hinv : StepInv f n s)
    (hf : ∀ (r : ℕ) (hr : r < xs.length), f (n + r) = f (n + r - 1) + xs[r].gap)
    (hrun : runSidonStepList s xs = some sEnd) :
    (∀ i < n + xs.length, 0 < f i) ∧ (∀ i j, i < j → j < n + xs.length → f i < f j) ∧
    Set.IsAddSidon (Set.range fun i : Fin (n + xs.length) ↦ f i) ∧
    (∀ (r : ℕ) (hr : r < xs.length), xs[r].isGreedy = true →
      ∀ x, f (n + r - 1) < x → x < f (n + r) →
        ∃ i < n + r, ∃ j < n + r, ∃ k < n + r, f i + f j = f k + x) := by
  induction xs generalizing n s with
  | nil => exact ⟨hinv.all_pos, hinv.mono, hinv.sidon, fun _ hr ↦ by simp at hr⟩
  | cons st rest ih =>
    simp only [runSidonStepList] at hrun
    cases hst : s.step st with
    | none => rw [hst] at hrun; cases hrun
    | some s' =>
      rw [hst] at hrun
      have hfn := hf 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at hfn
      obtain ⟨hinv', hgr0⟩ := stepInv_step hinv hfn hst
      obtain ⟨hpos, hmono, hsid, hgr⟩ := ih hinv' (fun r hr ↦ by
        have h := hf (r + 1) (by simpa using Nat.succ_lt_succ hr)
        simp only [List.getElem_cons_succ, show n + (r + 1) = n + 1 + r by omega] at h; exact h)
        hrun
      refine ⟨fun i hi ↦ hpos i (by simp at hi; omega),
        fun i j hij hj ↦ hmono i j hij (by simp at hj; omega),
        range_fin_congr (show n + (st :: rest).length = n + 1 + rest.length by simp; omega) ▸ hsid,
        fun r hr hgrr x hx1 hx2 ↦ ?_⟩
      cases r with
      | zero => exact hgr0 (by simpa using hgrr) x (by simpa using hx1) (by simpa using hx2)
      | succ r' =>
        simpa [show n + 1 + r' = n + (r' + 1) by omega] using
          hgr r' (by simpa using hr) (by simpa using hgrr) x
            (by simpa [show n + 1 + r' - 1 = n + (r' + 1) - 1 by omega] using hx1)
            (by simpa [show n + 1 + r' = n + (r' + 1) by omega] using hx2)

/-- Soundness of the single-pass prefix greediness certifier: if `runSidonStepTree` succeeds from
the initial singleton state `{ last := 1, revMask := 1, diffMask := 0, forbidMask := 0 }`, then
the corresponding sequence starting at `1` with gaps `st.gaps` is positive, strictly increasing,
additive Sidon, and satisfies the greedy minimality property at every `.greedy` step. -/
theorem runSidonStepTree_sound {f : ℕ → ℕ} {st : SidonStepTree} {sEnd : SidonBitState}
    (hf0 : f 0 = 1)
    (hf : ∀ (i : ℕ) (hi : i < st.toList.length), f (i + 1) = f i + st.toList[i].gap)
    (hrun : runSidonStepTree { last := 1, revMask := 1, diffMask := 0, forbidMask := 0 } st =
      some sEnd) :
    (∀ i ≤ st.toList.length, 0 < f i) ∧ (∀ i j, i < j → j ≤ st.toList.length → f i < f j) ∧
    Set.IsAddSidon (Set.range fun i : Fin (st.toList.length + 1) ↦ f i) ∧
    (∀ (i : ℕ) (hi : i < st.toList.length), st.toList[i].isGreedy = true →
      ∀ x, f i < x → x < f (i + 1) →
        ∃ p < i + 1, ∃ q < i + 1, ∃ r < i + 1, f p + f q = f r + x) := by
  rw [runSidonStepTree_eq_list] at hrun
  have hinv0 : StepInv f 1 { last := 1, revMask := 1, diffMask := 0, forbidMask := 0 } := by
    refine ⟨by omega, hf0.symm, fun i hi ↦ by rw [show i = 0 by omega, hf0]; omega,
      fun _ _ _ _ ↦ by omega, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _
      exact Or.inl ⟨congrArg f (show i.1 = k.1 by omega), congrArg f (show j.1 = l.1 by omega)⟩
    · intro d; rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨0, by omega, by simp [← h]⟩,
        fun ⟨i, hi, heq⟩ ↦ by rw [show i = 0 by omega] at heq; simpa using heq⟩
    · intro δ; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro _ _ _ _ _; omega
    · intro δ hδ; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro i hi j hj k hk heq
      rw [show i = 0 by omega, show j = 0 by omega, show k = 0 by omega, Nat.sub_self] at heq
      omega
  obtain ⟨hpos, hmono, hsid, hgr⟩ := runSidonStepList_sound hinv0
    (fun r hr ↦ by simpa [Nat.add_comm 1 r] using hf r hr) hrun
  refine ⟨fun i hi ↦ hpos i (by omega), fun i j hij hj ↦ hmono i j hij (by omega),
    range_fin_congr (show st.toList.length + 1 = 1 + st.toList.length by omega) ▸ hsid,
    fun i hi hgi x hx1 hx2 ↦ ?_⟩
  simpa [Nat.add_comm 1 i] using
    hgr i hi hgi x (by simpa using hx1) (by simpa [Nat.add_comm 1 i] using hx2)

/-! ### Bucketed sliding-window greediness certifier -/

/-- Fold a list of chunk offsets `off < C` into the window forbidden-offset bitmask `acc`,
verifying each offset is present in the chunk `r0` of the reverse-shift mask. -/
def foldBucketList (C W maskW d0 d1 r0 : ℕ) (acc : ℕ) : List ℕ → Option ℕ
  | [] => some acc
  | off :: offs =>
    if off < C && ((r0 >>> off) % 2 == 1) then
      let sl := if off + W ≤ C then (d0 >>> off) &&& maskW
        else ((d0 >>> off) ||| (d1 <<< (C - off))) &&& maskW
      foldBucketList C W maskW d0 d1 r0 (acc ||| sl) offs
    else none
/-- Fold a balanced `SidonGapTree` of chunk offsets into `acc`. -/
def foldBucketTree (C W maskW d0 d1 r0 : ℕ) (acc : ℕ) : SidonGapTree → Option ℕ
  | .leaf xs => foldBucketList C W maskW d0 d1 r0 acc xs
  | .node l r =>
    match foldBucketTree C W maskW d0 d1 r0 acc l with
    | none => none | some acc' => foldBucketTree C W maskW d0 d1 r0 acc' r
/-- Stream `C`-bit chunks of both the difference bitmask `d` and the reverse-shift bitmask `r`,
accumulating the `W`-bit window of forbidden offsets relative to `base`. -/
def processChunks (C maskC W maskW d r acc : ℕ) : List SidonGapTree → Option ℕ
  | [] => some acc
  | b :: bs =>
    let d0 := d &&& maskC; let d' := d >>> C; let d1 := d' &&& maskC
    let r0 := r &&& maskC; let r' := r >>> C
    match foldBucketTree C W maskW d0 d1 r0 acc b with
    | none => none | some acc' => processChunks C maskC W maskW d' r' acc' bs
/-- Step the sliding `W`-bit window across `wgaps`, checking that every intermediate offset in
each gap is forbidden. -/
def runWin (maskW revLo diffLo forb : ℕ) : List ℕ → Bool
  | [] => true
  | g :: gs =>
    let m := (1 <<< (g - 1)) - 1
    if 0 < g && (((forb >>> 1) &&& m) == m) then
      let newDiffs := (revLo <<< g) &&& maskW; let diffLo' := diffLo ||| newDiffs
      runWin maskW (newDiffs ||| 1) diffLo' ((forb >>> g) ||| diffLo') gs
    else false
/-- Bucketed sliding-window certifier for greedy minimality of the `wgaps.length` steps following
a certified Sidon prefix `ptree`. -/
def checkGreedyWindow (ptree : SidonGapTree) (C W : ℕ) (buckets : List SidonGapTree)
    (wgaps : List ℕ) : Bool :=
  if !(0 < C && W ≤ C) then false
  else
    let (e, base) := ptree.evalE; let (r, _) := ptree.evalR
    let d := ((e * r) >>> base) - ptree.count
    let maskC := (1 <<< C) - 1; let maskW := (1 <<< W) - 1
    match processChunks C maskC W maskW d r 0 buckets with
    | none => false | some winForb => runWin maskW (r &&& maskW) (d &&& maskW) winForb wgaps

private theorem testBit_chunk_iff {x s m k : ℕ} :
    ((x >>> s) &&& ((1 <<< m) - 1)).testBit k = true ↔ x.testBit (s + k) = true ∧ k < m := by
  rw [show (1 <<< m) - 1 = 2 ^ m - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]

private theorem foldBucketList_sound {C W d r c d0 d1 r0 acc acc' : ℕ} {offs : List ℕ}
    (hd0 : d0 = (d >>> (c * C)) &&& ((1 <<< C) - 1))
    (hd1 : d1 = (d >>> ((c + 1) * C)) &&& ((1 <<< C) - 1))
    (hr0 : r0 = (r >>> (c * C)) &&& ((1 <<< C) - 1))
    (hacc : ∀ t, acc.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true)
    (hfold : foldBucketList C W ((1 <<< W) - 1) d0 d1 r0 acc offs = some acc') :
    ∀ t, acc'.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true := by
  have hmaskW : (1 <<< W) - 1 = 2 ^ W - 1 := by simp [Nat.shiftLeft_eq]
  induction offs generalizing acc with
  | nil => simp only [foldBucketList, Option.some.injEq] at hfold; subst hfold; exact hacc
  | cons off rest ih =>
    simp only [foldBucketList] at hfold; split_ifs at hfold with hc hle
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hrbit : r.testBit (c * C + off) = true :=
        (testBit_chunk_iff.mp (hr0 ▸ testBit_eq_true_of_shiftRight_mod_two hc.2)).1
      refine ih (fun t ht ↦ ?_) hfold
      rw [Nat.testBit_or, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact hacc t ht
      · refine ⟨c * C + off, hrbit, ?_⟩
        have h2 := (testBit_chunk_iff.mp (hd0 ▸ (testBit_chunk_iff.mp ht).1)).1
        rwa [← Nat.add_assoc] at h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hrbit : r.testBit (c * C + off) = true :=
        (testBit_chunk_iff.mp (hr0 ▸ testBit_eq_true_of_shiftRight_mod_two hc.2)).1
      refine ih (fun t ht ↦ ?_) hfold
      rw [Nat.testBit_or, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact hacc t ht
      · refine ⟨c * C + off, hrbit, ?_⟩
        simp only [hmaskW, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
          Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at ht
        rcases ht with ⟨hd0b | ⟨hge, hb⟩, _⟩
        · have h2 := (testBit_chunk_iff.mp (hd0 ▸ hd0b)).1; rwa [← Nat.add_assoc] at h2
        · have h2 := (testBit_chunk_iff.mp (hd1 ▸ hb)).1
          rwa [show (c + 1) * C + (t - (C - off)) = c * C + off + t by
            have : (c + 1) * C = c * C + C := by ring
            omega] at h2

private theorem foldBucketTree_sound {C W d r c d0 d1 r0 acc acc' : ℕ} {b : SidonGapTree}
    (hd0 : d0 = (d >>> (c * C)) &&& ((1 <<< C) - 1))
    (hd1 : d1 = (d >>> ((c + 1) * C)) &&& ((1 <<< C) - 1))
    (hr0 : r0 = (r >>> (c * C)) &&& ((1 <<< C) - 1))
    (hacc : ∀ t, acc.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true)
    (hfold : foldBucketTree C W ((1 <<< W) - 1) d0 d1 r0 acc b = some acc') :
    ∀ t, acc'.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true := by
  induction b generalizing acc acc' with
  | leaf _ => exact foldBucketList_sound hd0 hd1 hr0 hacc hfold
  | node l _ ihl ihr =>
    simp only [foldBucketTree] at hfold
    cases hl : foldBucketTree C W ((1 <<< W) - 1) d0 d1 r0 acc l with
    | none => rw [hl] at hfold; cases hfold
    | some acc1 => rw [hl] at hfold; exact ihr (ihl hacc hl) hfold

private theorem processChunks_sound {C W d r c acc acc' : ℕ} {bs : List SidonGapTree}
    (hacc : ∀ t, acc.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true)
    (hproc : processChunks C ((1 <<< C) - 1) W ((1 <<< W) - 1)
      (d >>> (c * C)) (r >>> (c * C)) acc bs = some acc') :
    ∀ t, acc'.testBit t = true → ∃ s, r.testBit s = true ∧ d.testBit (s + t) = true := by
  induction bs generalizing c acc with
  | nil => simp only [processChunks, Option.some.injEq] at hproc; subst hproc; exact hacc
  | cons b rest ih =>
    simp only [processChunks] at hproc
    have hsh : ∀ x, (x >>> (c * C)) >>> C = x >>> ((c + 1) * C) := fun x ↦ by
      rw [← Nat.shiftRight_add]; congr 1; ring
    rw [hsh d, hsh r] at hproc
    cases hb : foldBucketTree C W ((1 <<< W) - 1) ((d >>> (c * C)) &&& ((1 <<< C) - 1))
        ((d >>> ((c + 1) * C)) &&& ((1 <<< C) - 1)) ((r >>> (c * C)) &&& ((1 <<< C) - 1)) acc b with
    | none => rw [hb] at hproc; cases hproc
    | some acc1 => rw [hb] at hproc; exact ih (foldBucketTree_sound rfl rfl rfl hacc hb) hproc

private theorem runWin_sound {a : ℕ → ℕ} {maskW : ℕ} {wgaps : List ℕ} {n revLo diffLo forb : ℕ}
    (hn : 0 < n)
    (hrev : ∀ s, revLo.testBit s = true → ∃ i < n, a i ≤ a (n - 1) ∧ a (n - 1) - a i = s)
    (hdiff : ∀ δ, diffLo.testBit δ = true → ∃ k < n, ∃ j < n, a k ≤ a j ∧ a j - a k = δ)
    (hforb : ∀ t, forb.testBit t = true →
      ∃ i < n, ∃ j < n, ∃ k < n, a i + a j = a k + (a (n - 1) + t))
    (ha : ∀ (r : ℕ) (hr : r < wgaps.length), a (n + r) = a (n + r - 1) + wgaps[r])
    (hrun : runWin maskW revLo diffLo forb wgaps = true) :
    ∀ r < wgaps.length, ∀ x, a (n + r - 1) < x → x < a (n + r) →
      ∃ i < n + r, ∃ j < n + r, ∃ k < n + r, a i + a j = a k + x := by
  induction wgaps generalizing n revLo diffLo forb with
  | nil => intro _ hr; simp at hr
  | cons g gs ih =>
    simp only [runWin] at hrun; split_ifs at hrun with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hg : 0 < g := hc.1
    have han := ha 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at han
    have hnew : ∀ s, ((revLo <<< g) &&& maskW).testBit s = true →
        ∃ i < n, a i ≤ a n ∧ a n - a i = s := fun s hs ↦ by
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hs
      obtain ⟨i, hi, hle, heq⟩ := hrev (s - g) hs.1.2; exact ⟨i, hi, by omega, by omega⟩
    have hrev' : ∀ s, (((revLo <<< g) &&& maskW) ||| 1).testBit s = true →
        ∃ i < n + 1, a i ≤ a n ∧ a n - a i = s := fun s hs ↦ by
      rw [Nat.testBit_or, Bool.or_eq_true, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow,
        decide_eq_true_eq] at hs
      exact hs.elim (fun h ↦ let ⟨i, hi, hle, heq⟩ := hnew s h; ⟨i, by omega, hle, heq⟩)
        (fun h0 ↦ ⟨n, by omega, le_rfl, by omega⟩)
    have hdiff' : ∀ δ, (diffLo ||| ((revLo <<< g) &&& maskW)).testBit δ = true →
        ∃ k < n + 1, ∃ j < n + 1, a k ≤ a j ∧ a j - a k = δ := fun δ hδ ↦ by
      rw [Nat.testBit_or, Bool.or_eq_true] at hδ
      exact hδ.elim (fun h ↦ let ⟨k, hk, j, hj, hle, heq⟩ := hdiff δ h
          ⟨k, by omega, j, by omega, hle, heq⟩)
        (fun h ↦ let ⟨i, hi, hle, heq⟩ := hnew δ h; ⟨i, by omega, n, by omega, hle, heq⟩)
    have hforb' : ∀ t, ((forb >>> g) ||| (diffLo ||| ((revLo <<< g) &&& maskW))).testBit t = true →
        ∃ i < n + 1, ∃ j < n + 1, ∃ k < n + 1, a i + a j = a k + (a n + t) := fun t ht ↦ by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at ht
      exact ht.elim (fun h ↦ let ⟨i, hi, j, hj, k, hk, heq⟩ := hforb (g + t) h
          ⟨i, by omega, j, by omega, k, by omega, by omega⟩)
        (fun h ↦ let ⟨k, hk, j, hj, hle, heq⟩ := hdiff' t h; ⟨n, by omega, j, hj, k, hk, by omega⟩)
    have hrest := ih (n := n + 1) (by omega) (by simpa using hrev') hdiff' (by simpa using hforb')
      (fun r hr ↦ by
        have h := ha (r + 1) (by simpa using Nat.succ_lt_succ hr)
        simp only [List.getElem_cons_succ, show n + (r + 1) = n + 1 + r by omega] at h; exact h)
      hrun
    rintro (_ | r') hr x hx1 hx2
    · simp only [Nat.add_zero] at hx1 hx2 ⊢
      obtain ⟨i, hi, j, hj, k, hk, heq⟩ :=
        hforb (x - a (n - 1)) (testBit_of_and_mask_eq hc.2 (by omega) (by omega))
      exact ⟨i, hi, j, hj, k, hk, by omega⟩
    · simpa [show n + 1 + r' = n + (r' + 1) by omega] using
        hrest r' (by simpa using hr) x
          (by simpa [show n + 1 + r' - 1 = n + (r' + 1) - 1 by omega] using hx1)
          (by simpa [show n + 1 + r' = n + (r' + 1) by omega] using hx2)

/-- Main bucketed-window greediness soundness theorem: if `checkGreedyWindow` succeeds on a
certified Sidon prefix `ptree`, then every intermediate integer in every window gap `wgaps[r]`
is forbidden by a triple from the preceding elements of `a`. -/
theorem checkGreedyWindow_sound {ptree : SidonGapTree} {C W : ℕ}
    {buckets : List SidonGapTree} {wgaps : List ℕ} {a : ℕ → ℕ}
    (hpos : ptree.allPos = true) (hcnt : 0 < ptree.count)
    (hpref : ∀ i < ptree.count, a i = ptree.valAt i)
    (hsid : Set.IsAddSidon (Set.range fun i : Fin ptree.count ↦ a i))
    (hstep : ∀ (r : ℕ) (hr : r < wgaps.length),
      a (ptree.count + r) = a (ptree.count + r - 1) + wgaps[r])
    (hchk : checkGreedyWindow ptree C W buckets wgaps = true) :
    ∀ r < wgaps.length, ∀ x, a (ptree.count + r - 1) < x → x < a (ptree.count + r) →
      ∃ i < ptree.count + r, ∃ j < ptree.count + r, ∃ k < ptree.count + r,
        a i + a j = a k + x := by
  unfold checkGreedyWindow at hchk; simp only [SidonGapTree.evalE_snd] at hchk
  split_ifs at hchk with hCW
  set e := ptree.evalE.1; set r := ptree.evalR.1
  set d := ((e * r) >>> ptree.totalSum) - ptree.count
  cases hproc : processChunks C ((1 <<< C) - 1) W ((1 <<< W) - 1) d r 0 buckets with
  | none => rw [hproc] at hchk; cases hchk
  | some winForb =>
    rw [hproc] at hchk
    have hsid_val : Set.IsAddSidon (Set.range fun i : Fin ptree.count ↦ ptree.valAt i) := by
      rwa [show (fun i : Fin ptree.count ↦ ptree.valAt i) = fun i : Fin ptree.count ↦ a i from
        funext fun i ↦ (hpref i.1 i.2).symm]
    have hlast : a (ptree.count - 1) = ptree.totalSum := by
      rw [hpref (ptree.count - 1) (by omega), SidonGapTree.valAt_last hcnt]
    have hr_iff : ∀ s, r.testBit s = true ↔
        ∃ i : Fin ptree.count, ptree.totalSum - ptree.valAt i = s := fun s ↦ by
      have hinj : Function.Injective (fun i : Fin ptree.count ↦ ptree.totalSum - ptree.valAt i) :=
        fun i j hij ↦ by
          have := SidonGapTree.valAt_le_totalSum i.2; have := SidonGapTree.valAt_le_totalSum j.2
          exact SidonGapTree.valAt_injective hpos (by dsimp only at hij ⊢; omega)
      have hr_eq : r = ∑ x ∈ Finset.univ.image
          (fun i : Fin ptree.count ↦ ptree.totalSum - ptree.valAt i), 2 ^ x := by
        rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)]; exact ptree.evalR_fst
      rw [hr_eq, Nat.testBit_sum_two_pow, decide_eq_true_iff, Finset.mem_image]; simp
    have hwin := processChunks_sound (d := d) (r := r) (c := 0) (acc := 0)
      (fun t ht ↦ by simp at ht)
      (by rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftRight_zero]; exact hproc)
    refine runWin_sound hcnt ?_ ?_ ?_ hstep hchk
    · intro s hs; rw [Nat.testBit_and, Bool.and_eq_true] at hs
      obtain ⟨i, hi⟩ := (hr_iff s).mp hs.1
      exact ⟨i.1, i.2, by rw [hpref i.1 i.2, hlast]; exact SidonGapTree.valAt_le_totalSum i.2,
        by rw [hpref i.1 i.2, hlast]; exact hi⟩
    · intro δ hδ; rw [Nat.testBit_and, Bool.and_eq_true] at hδ
      obtain ⟨k, j, hkj, heq⟩ := (SidonGapTree.testBit_diffMask_iff hpos hsid_val δ).mp hδ.1
      exact ⟨k.1, k.2, j.1, j.2,
        by rw [hpref k.1 k.2, hpref j.1 j.2]; exact (SidonGapTree.valAt_strictMono hpos hkj j.2).le,
        by rw [hpref k.1 k.2, hpref j.1 j.2]; exact heq⟩
    · intro t ht
      obtain ⟨s, hrs, hds⟩ := hwin t ht; obtain ⟨i, hi⟩ := (hr_iff s).mp hrs
      obtain ⟨k, j, hkj, hjk⟩ := (SidonGapTree.testBit_diffMask_iff hpos hsid_val (s + t)).mp hds
      have := SidonGapTree.valAt_le_totalSum i.2; have := SidonGapTree.valAt_strictMono hpos hkj j.2
      exact ⟨i.1, i.2, j.1, j.2, k.1, k.2, by
        rw [hpref i.1 i.2, hpref j.1 j.2, hpref k.1 k.2, hlast]; omega⟩

/-! ### Scaled integer reciprocal-sum enclosures -/

namespace SidonGapTree

/-- Tail-recursive leaf accumulator for `∑ scale / a_i`. -/
def scaledRecipFloorList (scale acc s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, s)
  | g :: gs => let s' := s + g; scaledRecipFloorList scale (acc + scale / s') s' gs
/-- Tree accumulator returning `(∑ i, scale / (base + a_i), base + t.totalSum)`. -/
def scaledRecipFloorAux (scale base : ℕ) : SidonGapTree → ℕ × ℕ
  | .leaf xs => scaledRecipFloorList scale 0 base xs
  | .node l r =>
    let (fl, sl) := l.scaledRecipFloorAux scale base
    let (fr, sr) := r.scaledRecipFloorAux scale sl; (fl + fr, sr)
/-- Scaled integer lower-bound accumulator `∑ i ∈ range t.count, scale / t.valAt i`. -/
def scaledRecipFloorSum (scale : ℕ) (t : SidonGapTree) : ℕ := (t.scaledRecipFloorAux scale 0).1
/-- Tail-recursive leaf accumulator for `∑ (scale + a_i - 1) / a_i`. -/
def scaledRecipCeilList (scale acc s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, s)
  | g :: gs => let s' := s + g; scaledRecipCeilList scale (acc + (scale + s' - 1) / s') s' gs
/-- Tree accumulator returning
`(∑ i, (scale + (base + a_i) - 1) / (base + a_i), base + t.totalSum)`. -/
def scaledRecipCeilAux (scale base : ℕ) : SidonGapTree → ℕ × ℕ
  | .leaf xs => scaledRecipCeilList scale 0 base xs
  | .node l r =>
    let (fl, sl) := l.scaledRecipCeilAux scale base
    let (fr, sr) := r.scaledRecipCeilAux scale sl; (fl + fr, sr)
/-- Scaled integer upper-bound accumulator
`∑ i ∈ range t.count, (scale + t.valAt i - 1) / t.valAt i`. -/
def scaledRecipCeilSum (scale : ℕ) (t : SidonGapTree) : ℕ := (t.scaledRecipCeilAux scale 0).1

private theorem recip_tree_spec {F : ℕ → ℕ}
    {flist : ℕ → ℕ → List ℕ → ℕ × ℕ} {ftree : ℕ → SidonGapTree → ℕ × ℕ}
    (hlnil : ∀ acc s, flist acc s [] = (acc, s))
    (hlcons : ∀ acc s g gs, flist acc s (g :: gs) = flist (acc + F (s + g)) (s + g) gs)
    (htleaf : ∀ base xs, ftree base (.leaf xs) = flist 0 base xs)
    (htnode : ∀ base l r, ftree base (.node l r) =
      let (fl, sl) := ftree base l; let (fr, sr) := ftree sl r; (fl + fr, sr))
    (base : ℕ) (t : SidonGapTree) :
    ftree base t = (∑ i ∈ Finset.range t.count, F (base + t.valAt i), base + t.totalSum) := by
  have hlist : ∀ acc s (xs : List ℕ), flist acc s xs =
      (acc + ∑ i ∈ Finset.range xs.length, F ((prefixSumsAux s xs).getD i 0), s + xs.sum) := by
    intro acc s xs; induction xs generalizing acc s with
    | nil => simp [hlnil]
    | cons g gs ih =>
      rw [hlcons, ih]
      simp only [List.length_cons, Finset.sum_range_succ', prefixSumsAux, List.getD_cons_zero,
        List.getD_cons_succ, List.sum_cons]
      refine Prod.ext ?_ (by omega); dsimp only; omega
  induction t generalizing base with
  | leaf xs =>
    rw [htleaf, hlist]; refine Prod.ext ?_ rfl; dsimp only; rw [Nat.zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsh := getD_prefixSumsAux_shift 0 base xs (Finset.mem_range.mp hi)
    rw [Nat.zero_add] at hsh; rw [valAt_def, toValues_def, toList, hsh, add_comm]
  | node l r ihl ihr =>
    simp only [htnode, ihl, ihr, count, totalSum, Finset.sum_range_add]
    refine Prod.ext ?_ (by omega); dsimp only
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ by rw [valAt_node_left l r (Finset.mem_range.mp hi)])
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [valAt_node_right l r (Finset.mem_range.mp hj)]; congr 1; omega)

/-- Exact formula for `SidonGapTree.scaledRecipFloorSum`. -/
theorem scaledRecipFloorSum_eq (scale : ℕ) (t : SidonGapTree) :
    t.scaledRecipFloorSum scale = ∑ i ∈ Finset.range t.count, scale / t.valAt i := by
  simpa [scaledRecipFloorSum] using congrArg Prod.fst <|
    recip_tree_spec (F := (scale / ·)) (flist := scaledRecipFloorList scale)
      (ftree := fun b x ↦ x.scaledRecipFloorAux scale b)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 0 t
/-- Exact formula for `SidonGapTree.scaledRecipCeilSum`. -/
theorem scaledRecipCeilSum_eq (scale : ℕ) (t : SidonGapTree) :
    t.scaledRecipCeilSum scale =
      ∑ i ∈ Finset.range t.count, (scale + t.valAt i - 1) / t.valAt i := by
  simpa [scaledRecipCeilSum] using congrArg Prod.fst <|
    recip_tree_spec (F := fun v ↦ (scale + v - 1) / v) (flist := scaledRecipCeilList scale)
      (ftree := fun b x ↦ x.scaledRecipCeilAux scale b)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 0 t

/-- Lower enclosure for the reciprocal sum of a positive gap tree via `scaledRecipFloorSum`. -/
theorem scaledRecipFloorSum_div_le {scale : ℕ} {t : SidonGapTree}
    (hscale : 0 < scale) (hpos : t.allPos = true) :
    (t.scaledRecipFloorSum scale : ℝ) / (scale : ℝ) ≤
      ∑ i ∈ Finset.range t.count, (1 : ℝ) / (t.valAt i : ℝ) := by
  rw [scaledRecipFloorSum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have ha : 0 < t.valAt i := valAt_pos hpos (Finset.mem_range.mp hi)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hscale) (Nat.cast_pos.mpr ha), one_mul]
  exact_mod_cast Nat.div_mul_le_self scale (t.valAt i)
/-- Upper enclosure for the reciprocal sum of a positive gap tree via `scaledRecipCeilSum`. -/
theorem sum_inv_le_scaledRecipCeilSum_div {scale : ℕ} {t : SidonGapTree}
    (hscale : 0 < scale) (hpos : t.allPos = true) :
    ∑ i ∈ Finset.range t.count, (1 : ℝ) / (t.valAt i : ℝ) ≤
      (t.scaledRecipCeilSum scale : ℝ) / (scale : ℝ) := by
  rw [scaledRecipCeilSum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have ha : 0 < t.valAt i := valAt_pos hpos (Finset.mem_range.mp hi)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hscale), one_mul]
  have hnat : scale ≤ (scale + t.valAt i - 1) / t.valAt i * t.valAt i := by
    have hdm := Nat.div_add_mod (scale + t.valAt i - 1) (t.valAt i)
    have := Nat.mod_lt (scale + t.valAt i - 1) ha; rw [mul_comm] at hdm; omega
  exact_mod_cast hnat

end SidonGapTree

/-! ### Non-vacuity concrete self-tests (`{1, 2, 4, 8, 13}`) -/

/-- Non-vacuity witness: `SidonGapTree.checkSidon` returns `true` on `{1, 2, 4, 8, 13}`
(gaps `[1, 1, 2, 4, 5]`) with `bits = 32`. -/
theorem checkSidon_witness_five : (SidonGapTree.leaf [1, 1, 2, 4, 5]).checkSidon 32 = true := rfl

/-- Non-vacuity witness: `runSidonStepTree` certifies greedy steps `[1, 2, 4, 5]` from `1`
(producing `{1, 2, 4, 8, 13}`). -/
theorem runSidonStepTree_witness_five :
    (runSidonStepTree { last := 1, revMask := 1, diffMask := 0, forbidMask := 0 }
      (SidonStepTree.leaf [.greedy 1, .greedy 2, .greedy 4, .greedy 5])).isSome = true := rfl

/-- Non-vacuity witness: `checkGreedyWindow` certifies the next greedy step (`21`, gap `8`)
after `{1, 2, 4, 8, 13}`. -/
theorem checkGreedyWindow_witness_five :
    checkGreedyWindow (SidonGapTree.leaf [1, 1, 2, 4, 5]) 16 16
      [SidonGapTree.leaf [0, 5, 9, 11, 12]] [8] = true := rfl

end Nat
