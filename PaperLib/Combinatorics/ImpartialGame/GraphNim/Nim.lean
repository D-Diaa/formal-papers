module

public import PaperLib.Combinatorics.ImpartialGame.GraphNim.Basic
public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import Mathlib.Data.LawfulXor.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# The Game of Nim, Nim-Sums, Balanced Configurations, and Bouton's Theorem

This module develops the impartial normal-play theory of classical multi-pile **Nim** inside
the `Digraph` impartial-game framework (`PaperLib.Combinatorics.ImpartialGame.Remoteness`):

1. **Nim move digraph and termination**:
   `Nim.nimAdj`, `Nim.nimDigraph ι`, strict chip-count decrease `Nim.totalChips_lt_of_adj`,
   well-foundedness `Nim.wellFounded_flip_nimDigraph`, out-local finiteness
   `Nim.isOutLocallyFinite_nimDigraph`, `Nim.IsLosing`, `Nim.IsWinning`, and index-bijection
   invariance (`Nim.Equiv.isLosing_iff`, `Nim.Equiv.isWinning_iff`).
2. **Nim-sums and binary balance**:
   `Nim.nimSum`, `Nim.IsBalanced` (even number of `1`-bits at every binary position),
   finite-prefix binary characterization `Nim.isBalanced_iff_forall_le`, and the fundamental
   bitwise equivalence `Nim.isBalanced_iff_nimSum_eq_zero`.
3. **Bouton's theorem and arithmetic XOR bounds**:
   `Nim.isLosing_iff_nimSum_eq_zero`, `Nim.isLosing_iff_isBalanced`,
   `Nim.isWinning_iff_nimSum_ne_zero`, `Nim.xor_le_add`, prefix-shifted XOR cancellation
   `Nim.two_pow_mul_add_xor_eq`, and the three-pile winning criterion
   `Nim.isWinning_fin_three_of_sum_lt`.
4. **Concrete benchmarks**:
   `Nim.exists_fin_three_nim_witnesses` (`![3, 5, 6]` losing vs `![1, 2, 4]` winning).

## Main declarations

- `Nim.nimAdj`, `Nim.nimAdj_def`, `Nim.nimAdj_iff`, `Nim.nimDigraph`, `Nim.nimDigraph_adj`,
  `Nim.totalChips`, `Nim.totalChips_lt_of_adj`, `Nim.wellFounded_flip_nimDigraph`,
  `Nim.isOutLocallyFinite_nimDigraph`
- `Nim.IsLosing`, `Nim.isLosing_def`, `Nim.isLosing_iff`, `Nim.IsWinning`,
  `Nim.isWinning_def`, `Nim.isWinning_iff`, `Nim.isWinning_iff_not_isLosing`,
  `Nim.isLosing_iff_not_isWinning`, `Nim.Equiv.isLosing_iff`, `Nim.Equiv.isWinning_iff`
- `Nim.nimSum`, `Nim.nimSum_def`, `Nim.nimSum_zero`, `Nim.nimSum_update`,
  `Nim.nimSum_fin_succ`, `Nim.nimSum_fin_two`, `Nim.nimSum_fin_three`, `Nim.Equiv.nimSum_eq`
- `Nim.IsBalanced`, `Nim.isBalanced_def`, `Nim.isBalanced_iff`, `Nim.isBalanced_iff_fintype`,
  `Nim.isBalanced_iff_forall_le`, `Nim.isBalanced_iff_nimSum_eq_zero`
- `Nim.isLosing_iff_nimSum_eq_zero`, `Nim.isWinning_iff_nimSum_ne_zero`,
  `Nim.isLosing_iff_isBalanced`, `Nim.isWinning_iff_not_isBalanced`,
  `Nim.xor_le_add`, `Nim.two_pow_mul_add_xor_eq`, `Nim.isWinning_fin_three_of_sum_lt`,
  `Nim.exists_fin_three_nim_witnesses`
-/

@[expose] public section

open Function

namespace Nim

section Moves

variable {ι : Type*}

/-- Legal Nim move from pile configuration `p : ι → ℕ` to `p'`: some pile `i` is strictly
reduced and all other piles remain unchanged. -/
def nimAdj (p p' : ι → ℕ) : Prop :=
  ∃ i : ι, p' i < p i ∧ ∀ j : ι, j ≠ i → p' j = p j

/-- Definitional unfolding of `Nim.nimAdj`. -/
lemma nimAdj_def (p p' : ι → ℕ) :
    nimAdj p p' = ∃ i : ι, p' i < p i ∧ ∀ j : ι, j ≠ i → p' j = p j := rfl

/-- Characterization of a legal Nim move. -/
@[simp, grind =] theorem nimAdj_iff {p p' : ι → ℕ} :
    nimAdj p p' ↔ ∃ i : ι, p' i < p i ∧ ∀ j : ι, j ≠ i → p' j = p j := .rfl

/-- The game digraph of Nim on pile index type `ι`. -/
def nimDigraph (ι : Type*) : Digraph (ι → ℕ) where
  Adj := nimAdj

/-- Adjacency in `Nim.nimDigraph ι` is `Nim.nimAdj`. -/
@[simp, grind =] theorem nimDigraph_adj {p p' : ι → ℕ} :
    (nimDigraph ι).Adj p p' ↔ nimAdj p p' := .rfl

/-- Replacing pile `i` by `k < p i` gives a legal Nim move. -/
theorem nimAdj_update [DecidableEq ι] {p : ι → ℕ} (i : ι) {k : ℕ} (hk : k < p i) :
    nimAdj p (Function.update p i k) :=
  ⟨i, by simpa using hk, fun j hj ↦ Function.update_of_ne hj k p⟩

end Moves

section FiniteNim

variable {ι : Type*} [Finite ι]

/-- Total number of chips across all Nim piles. -/
noncomputable def totalChips (p : ι → ℕ) : ℕ :=
  let _ := Fintype.ofFinite ι
  ∑ i : ι, p i

/-- Definitional unfolding of `Nim.totalChips`. -/
lemma totalChips_def (p : ι → ℕ) :
    totalChips p =
      let _ := Fintype.ofFinite ι
      ∑ i : ι, p i := rfl

/-- A legal Nim move strictly decreases the total number of chips. -/
theorem totalChips_lt_of_adj {p p' : ι → ℕ} (h : nimAdj p p') :
    totalChips p' < totalChips p := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨i, hi, hne⟩ := h
  change ∑ j : ι, p' j < ∑ j : ι, p j
  exact Finset.sum_lt_sum (fun j _ ↦ if hji : j = i then hji ▸ hi.le else (hne j hji).le)
    ⟨i, Finset.mem_univ i, hi⟩

/-- The reverse move relation of finite-pile Nim is well-founded. -/
theorem wellFounded_flip_nimDigraph : WellFounded (flip (nimDigraph ι).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := totalChips) fun h ↦ totalChips_lt_of_adj h

/-- Every finite-pile Nim position has finitely many legal options. -/
theorem isOutLocallyFinite_nimDigraph : (nimDigraph ι).IsOutLocallyFinite := by
  intro p
  refine (Set.Finite.pi' fun i : ι ↦ Set.finite_Iic (p i)).subset fun p' hp' ↦ ?_
  obtain ⟨i, hi, hne⟩ := hp'
  intro j
  by_cases hj : j = i
  · subst hj
    exact hi.le
  · exact (hne j hj).le

/-- A Nim configuration `p : ι → ℕ` is a **losing** position (P-position). -/
def IsLosing (p : ι → ℕ) : Prop :=
  (nimDigraph ι).IsPPosition wellFounded_flip_nimDigraph p

/-- Definitional unfolding of `Nim.IsLosing`. -/
lemma isLosing_def (p : ι → ℕ) :
    IsLosing p = (nimDigraph ι).IsPPosition wellFounded_flip_nimDigraph p := rfl

/-- A Nim configuration `p : ι → ℕ` is a **winning** position (N-position). -/
def IsWinning (p : ι → ℕ) : Prop :=
  (nimDigraph ι).IsNPosition wellFounded_flip_nimDigraph p

/-- Definitional unfolding of `Nim.IsWinning`. -/
lemma isWinning_def (p : ι → ℕ) :
    IsWinning p = (nimDigraph ι).IsNPosition wellFounded_flip_nimDigraph p := rfl

/-- A Nim configuration is losing if and only if no legal move leads to a losing configuration. -/
theorem isLosing_iff {p : ι → ℕ} :
    IsLosing p ↔ ∀ p' : ι → ℕ, nimAdj p p' → ¬ IsLosing p' :=
  Digraph.isPPosition_iff

/-- A Nim configuration is winning if and only if some legal move leads to a losing
configuration. -/
theorem isWinning_iff {p : ι → ℕ} :
    IsWinning p ↔ ∃ p' : ι → ℕ, nimAdj p p' ∧ IsLosing p' :=
  Digraph.isNPosition_iff

/-- A Nim configuration is winning if and only if it is not losing. -/
theorem isWinning_iff_not_isLosing {p : ι → ℕ} : IsWinning p ↔ ¬ IsLosing p :=
  Digraph.isNPosition_iff_not_isPPosition

/-- A Nim configuration is losing if and only if it is not winning. -/
theorem isLosing_iff_not_isWinning {p : ι → ℕ} : IsLosing p ↔ ¬ IsWinning p := by
  rw [isWinning_iff_not_isLosing, not_not]

/-- A Nim configuration with `0` chips in every pile is losing. -/
@[simp] theorem isLosing_zero : IsLosing (0 : ι → ℕ) :=
  Digraph.isPPosition_of_isSink fun _ ⟨_, hi, _⟩ ↦ Nat.not_lt_zero _ hi

/-- A Nim configuration with `0` chips in every pile is not winning. -/
@[simp] theorem not_isWinning_zero : ¬ IsWinning (0 : ι → ℕ) :=
  fun h ↦ (isWinning_iff_not_isLosing.mp h) isLosing_zero

end FiniteNim

section Equiv

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- A bijection between Nim pile index types preserves and reflects losing positions. -/
theorem Equiv.isLosing_iff (e : ι ≃ κ) (p : κ → ℕ) :
    IsLosing (p ∘ e) ↔ IsLosing p := by
  let φ : (nimDigraph ι).Iso (nimDigraph κ) :=
    { toFun := fun f ↦ f ∘ e.symm
      invFun := fun g ↦ g ∘ e
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun g ↦ by ext k; simp
      map_rel_iff' := by
        intro f f'
        constructor
        · rintro ⟨k, hk, hne⟩
          refine ⟨e.symm k, hk, fun j hj ↦ ?_⟩
          simpa using hne (e j) (fun heq ↦ hj (e.symm_apply_eq.mpr heq.symm).symm)
        · rintro ⟨i, hi, hne⟩
          refine ⟨e i, by simpa using hi, fun j hj ↦ ?_⟩
          simpa using hne (e.symm j) (fun heq ↦ hj (e.eq_symm_apply.mp heq.symm).symm) }
  have hcomp : φ (p ∘ e) = p := by
    ext k
    simp [φ]
  have hiso := φ.isPPosition_iff wellFounded_flip_nimDigraph wellFounded_flip_nimDigraph (p ∘ e)
  rw [hcomp] at hiso
  exact hiso.symm

/-- A bijection between Nim pile index types preserves and reflects winning positions. -/
theorem Equiv.isWinning_iff (e : ι ≃ κ) (p : κ → ℕ) :
    IsWinning (p ∘ e) ↔ IsWinning p := by
  rw [isWinning_iff_not_isLosing, isWinning_iff_not_isLosing, Equiv.isLosing_iff e p]

end Equiv

section NimSumAndBalance

/-- The **nim-sum** (bitwise XOR) of a finite family of Nim piles `p : ι → ℕ`. -/
noncomputable def nimSum {ι : Type*} [Finite ι] (p : ι → ℕ) : ℕ :=
  let _ := Fintype.ofFinite ι
  Finset.univ.fold XorOp.xor 0 p

/-- Definitional unfolding of `Nim.nimSum`. -/
lemma nimSum_def {ι : Type*} [Finite ι] (p : ι → ℕ) :
    nimSum p =
      let _ := Fintype.ofFinite ι
      Finset.univ.fold XorOp.xor 0 p := rfl

section NimSumLemmas

variable {ι : Type*} [Finite ι]

/-- The nim-sum of all-zero piles is `0`. -/
@[simp] theorem nimSum_zero : nimSum (0 : ι → ℕ) = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  change Finset.univ.fold XorOp.xor 0 (0 : ι → ℕ) = 0
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi, Pi.zero_apply]
    change 0 ^^^ s.fold XorOp.xor 0 (0 : ι → ℕ) = 0
    rw [Nat.zero_xor]
    exact ih

/-- Updating pile `i` to `k` transforms `nimSum p` into `k ^^^ p i ^^^ nimSum p`. -/
theorem nimSum_update [DecidableEq ι] (p : ι → ℕ) (i : ι) (k : ℕ) :
    nimSum (Function.update p i k) = k ^^^ p i ^^^ nimSum p := by
  classical
  let _ := Fintype.ofFinite ι
  change Finset.univ.fold XorOp.xor 0 (Function.update p i k) =
    k ^^^ p i ^^^ Finset.univ.fold XorOp.xor 0 p
  have hmem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  rw [← Finset.insert_erase hmem]
  have herase : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  rw [Finset.fold_insert herase, Finset.fold_insert herase, Function.update_self]
  have hcongr : (Finset.univ.erase i).fold XorOp.xor 0 (Function.update p i k) =
      (Finset.univ.erase i).fold XorOp.xor 0 p := by
    refine Finset.fold_congr fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) k p
  rw [hcongr]
  set S := (Finset.univ.erase i).fold XorOp.xor 0 p
  change k ^^^ S = k ^^^ p i ^^^ (p i ^^^ S)
  calc
    k ^^^ S = k ^^^ (0 ^^^ S) := by simp
    _ = k ^^^ ((p i ^^^ p i) ^^^ S) := by rw [Nat.xor_self]
    _ = k ^^^ (p i ^^^ (p i ^^^ S)) := by rw [Nat.xor_assoc]
    _ = k ^^^ p i ^^^ (p i ^^^ S) := by rw [Nat.xor_assoc]

/-- Evaluating `nimSum` on `Fin (n + 1)` splits off the head pile `p 0`. -/
theorem nimSum_fin_succ {n : ℕ} (p : Fin (n + 1) → ℕ) :
    nimSum p = p 0 ^^^ nimSum (fun i : Fin n ↦ p i.succ) := by
  classical
  have heq1 : Fintype.ofFinite (Fin (n + 1)) = (inferInstance : Fintype (Fin (n + 1))) :=
    Subsingleton.elim _ _
  have heq2 : Fintype.ofFinite (Fin n) = (inferInstance : Fintype (Fin n)) :=
    Subsingleton.elim _ _
  change (let _ := Fintype.ofFinite (Fin (n + 1)); Finset.univ.fold XorOp.xor 0 p) =
    p 0 ^^^ (let _ := Fintype.ofFinite (Fin n);
      Finset.univ.fold XorOp.xor 0 (fun i : Fin n ↦ p i.succ))
  rw [heq1, heq2, Fin.univ_succ]
  dsimp only
  rw [Finset.fold_cons, Finset.fold_map]
  rfl

/-- Nim-sum of two piles is their bitwise XOR. -/
@[simp] theorem nimSum_fin_two (p : Fin 2 → ℕ) : nimSum p = p 0 ^^^ p 1 := by
  rw [nimSum_fin_succ, nimSum_fin_succ]
  have h0 : nimSum (fun i : Fin 0 ↦ p i.succ.succ) = 0 := by
    convert nimSum_zero (ι := Fin 0)
  simp [h0]

/-- Nim-sum of three piles is their iterated bitwise XOR. -/
@[simp] theorem nimSum_fin_three (p : Fin 3 → ℕ) : nimSum p = p 0 ^^^ p 1 ^^^ p 2 := by
  rw [nimSum_fin_succ, nimSum_fin_two]
  simp [Nat.xor_assoc]

/-- Reindexing Nim piles by an equivalence preserves `nimSum`. -/
theorem Equiv.nimSum_eq {κ : Type*} [Finite κ] (e : ι ≃ κ) (p : κ → ℕ) :
    nimSum (p ∘ e) = nimSum p := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  change Finset.univ.fold XorOp.xor 0 (p ∘ e) = Finset.univ.fold XorOp.xor 0 p
  rw [← Finset.map_univ_equiv e, Finset.fold_map]
  rfl

omit [Finite ι] in
private lemma testBit_fold_xor (s : Finset ι) (p : ι → ℕ) (t : ℕ) :
    (s.fold XorOp.xor 0 p).testBit t =
      decide (Odd (s.filter fun i ↦ (p i).testBit t = true).card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi]
    change ((p i) ^^^ s.fold XorOp.xor 0 p).testBit t = _
    rw [Nat.testBit_xor, ih]
    by_cases hpi : (p i).testBit t = true
    · have hi' : i ∉ s.filter fun j ↦ (p j).testBit t = true :=
        fun h ↦ hi (Finset.mem_filter.mp h).1
      have hfilt : (insert i s).filter (fun j ↦ (p j).testBit t = true) =
          insert i (s.filter fun j ↦ (p j).testBit t = true) := by
        ext j
        by_cases hji : j = i <;> simp [Finset.mem_filter, hji, hpi]
      rw [hfilt, Finset.card_insert_of_notMem hi', hpi, Bool.true_xor]
      by_cases hodd : Odd (s.filter fun j ↦ (p j).testBit t = true).card
      · have hnodd : ¬ Odd ((s.filter fun j ↦ (p j).testBit t = true).card + 1) :=
          Nat.not_odd_iff_even.mpr hodd.add_one
        simp [hodd, hnodd]
      · have hev : Even (s.filter fun j ↦ (p j).testBit t = true).card :=
          Nat.not_odd_iff_even.mp hodd
        have hodd1 : Odd ((s.filter fun j ↦ (p j).testBit t = true).card + 1) := hev.add_one
        simp [hodd, hodd1]
    · have hpf : (p i).testBit t = false := Bool.eq_false_iff.mpr hpi
      have hfilt : (insert i s).filter (fun j ↦ (p j).testBit t = true) =
          s.filter (fun j ↦ (p j).testBit t = true) := by
        ext j
        by_cases hji : j = i <;> simp [Finset.mem_filter, hji, hpi]
      rw [hfilt, hpf, Bool.false_xor]

private lemma testBit_nimSum (p : ι → ℕ) (t : ℕ) :
    (nimSum p).testBit t =
      let _ := Fintype.ofFinite ι
      decide (Odd (Finset.univ.filter fun i ↦ (p i).testBit t = true).card) := by
  classical
  let _ := Fintype.ofFinite ι
  exact testBit_fold_xor Finset.univ p t

/-- A finite Nim configuration `p : ι → ℕ` is **balanced** if at every binary bit position `t`,
the number of piles having `1` in bit `t` is even. -/
def IsBalanced (p : ι → ℕ) : Prop :=
  let _ := Fintype.ofFinite ι
  ∀ t : ℕ, Even (Finset.univ.filter fun i ↦ (p i).testBit t = true).card

/-- Definitional unfolding of `Nim.IsBalanced`. -/
lemma isBalanced_def (p : ι → ℕ) :
    IsBalanced p =
      let _ := Fintype.ofFinite ι
      ∀ t : ℕ, Even (Finset.univ.filter fun i ↦ (p i).testBit t = true).card := rfl

/-- Characterization of binary balance of Nim piles. -/
theorem isBalanced_iff {p : ι → ℕ} :
    IsBalanced p ↔
      let _ := Fintype.ofFinite ι
      ∀ t : ℕ, Even (Finset.univ.filter fun i ↦ (p i).testBit t = true).card := .rfl

/-- A configuration is balanced if and only if for any bit length `s` dominating every pile
(`p i < 2 ^ (s + 1)`), each bit `t ≤ s` has an even count of `1`-bits. -/
theorem isBalanced_iff_forall_le {p : ι → ℕ} {s : ℕ} (hs : ∀ i : ι, p i < 2 ^ (s + 1)) :
    IsBalanced p ↔
      let _ := Fintype.ofFinite ι
      ∀ t ≤ s, Even (Finset.univ.filter fun i ↦ (p i).testBit t = true).card := by
  classical
  let _ := Fintype.ofFinite ι
  change (∀ t : ℕ, Even _) ↔ ∀ t ≤ s, Even _
  constructor
  · intro h t _
    exact h t
  · intro h t
    by_cases ht : t ≤ s
    · exact h t ht
    · have hemp : (Finset.univ.filter fun i : ι ↦ (p i).testBit t = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have hlt : p i < 2 ^ t :=
          lt_of_lt_of_le (hs i) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
      rw [hemp]
      simp

/-- A finite Nim configuration is balanced if and only if its nim-sum equals `0`. -/
theorem isBalanced_iff_nimSum_eq_zero {p : ι → ℕ} : IsBalanced p ↔ nimSum p = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  change (∀ t : ℕ, Even _) ↔ nimSum p = 0
  constructor
  · intro hbal
    refine Nat.eq_of_testBit_eq fun t ↦ ?_
    rw [testBit_nimSum, Nat.zero_testBit]
    simp only [decide_eq_false_iff_not, Nat.not_odd_iff_even]
    exact hbal t
  · intro hzero t
    have hbit := congr_arg (fun x ↦ Nat.testBit x t) hzero
    rw [testBit_nimSum, Nat.zero_testBit] at hbit
    simpa [Nat.not_odd_iff_even] using hbit

end NimSumLemmas

/-- Characterization of binary balance of Nim piles using an explicit `Fintype` instance. -/
theorem isBalanced_iff_fintype {ι : Type*} [Fintype ι] {p : ι → ℕ} :
    IsBalanced p ↔ ∀ t : ℕ, Even (Finset.univ.filter fun i ↦ (p i).testBit t = true).card := by
  classical
  have heq : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  change (let _ := Fintype.ofFinite ι; ∀ t : ℕ, _) ↔ _
  rw [heq]

end NimSumAndBalance

section Bouton

variable {ι : Type*} [Finite ι]

/-- **Bouton's theorem**: a finite-pile Nim configuration is losing if and only if its nim-sum
is `0`. -/
theorem isLosing_iff_nimSum_eq_zero {p : ι → ℕ} : IsLosing p ↔ nimSum p = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  induction hsum : totalChips p using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    subst hsum
    rw [isLosing_iff]
    constructor
    · intro hno
      by_contra hne
      set v : ℕ := nimSum p
      obtain ⟨k, hvk, hkmsb⟩ := Nat.exists_most_significant_bit hne
      have hodd : Odd ((Finset.univ.filter fun i : ι ↦ (p i).testBit k = true).card) := by
        have ht := testBit_nimSum p k
        have htrue : v.testBit k = true := hvk
        rw [htrue] at ht
        simpa using decide_eq_true_eq.mp ht.symm
      have hcard_pos : 0 < (Finset.univ.filter fun i : ι ↦ (p i).testBit k = true).card := by
        rcases hodd with ⟨m, hm⟩
        omega
      obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hcard_pos
      have hpk : (p i).testBit k = true := (Finset.mem_filter.mp hi_mem).2
      let p' : ι → ℕ := Function.update p i (p i ^^^ v)
      have hlt : p' i < p i := by
        simp only [p', Function.update_self]
        refine Nat.lt_of_testBit k ?_ hpk fun j hj ↦ ?_
        · rw [Nat.testBit_xor, hpk, hvk]
          rfl
        · simp [Nat.testBit_xor, hkmsb j hj]
      have hadj : nimAdj p p' := nimAdj_update i (by simpa [p'] using hlt)
      have hsum' : totalChips p' < totalChips p := totalChips_lt_of_adj hadj
      have hnim' : nimSum p' = 0 := by
        simp only [p', nimSum_update]
        change (p i ^^^ v) ^^^ p i ^^^ v = 0
        calc
          (p i ^^^ v) ^^^ p i ^^^ v = (v ^^^ p i) ^^^ p i ^^^ v := by rw [Nat.xor_comm (p i) v]
          _ = (v ^^^ (p i ^^^ p i)) ^^^ v := by rw [Nat.xor_assoc v (p i) (p i)]
          _ = v ^^^ v := by rw [Nat.xor_self, Nat.xor_zero]
          _ = 0 := Nat.xor_self v
      have hnotL : ¬ IsLosing p' := hno p' hadj
      exact hnotL ((ih (totalChips p') hsum' rfl).mpr hnim')
    · intro hzero p' hadj
      obtain ⟨i, hlt, hother⟩ := hadj
      have hp'_eq : p' = Function.update p i (p' i) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hother j hj]
      have hnim' : nimSum p' ≠ 0 := by
        rw [hp'_eq, nimSum_update, hzero, Nat.xor_zero]
        exact mt xor_eq_zero_iff.mp hlt.ne
      have hsum' : totalChips p' < totalChips p := totalChips_lt_of_adj ⟨i, hlt, hother⟩
      exact (ih (totalChips p') hsum' rfl).not.mpr hnim'

/-- A finite-pile Nim configuration is winning if and only if its nim-sum is nonzero. -/
theorem isWinning_iff_nimSum_ne_zero {p : ι → ℕ} : IsWinning p ↔ nimSum p ≠ 0 := by
  rw [isWinning_iff_not_isLosing, isLosing_iff_nimSum_eq_zero]

/-- A finite-pile Nim configuration is losing if and only if it is balanced. -/
theorem isLosing_iff_isBalanced {p : ι → ℕ} : IsLosing p ↔ IsBalanced p :=
  isLosing_iff_nimSum_eq_zero.trans isBalanced_iff_nimSum_eq_zero.symm

/-- A finite-pile Nim configuration is winning if and only if it is not balanced. -/
theorem isWinning_iff_not_isBalanced {p : ι → ℕ} : IsWinning p ↔ ¬ IsBalanced p := by
  rw [isWinning_iff_not_isLosing, isLosing_iff_isBalanced]

end Bouton

section XorBounds

/-- Bitwise XOR never exceeds addition: `a ^^^ b ≤ a + b`. -/
theorem xor_le_add (a b : ℕ) : a ^^^ b ≤ a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit b₀ a ha =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit b₁ b _ =>
      rw [Nat.xor_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have hih := ha b
      cases b₀ <;> cases b₁ <;> simp <;> omega

/-- Adding the same multiple `2 ^ n * m` to two numbers smaller than `2 ^ n` cancels in their
bitwise XOR. -/
theorem two_pow_mul_add_xor_eq {n m a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (2 ^ n * m + a) ^^^ (2 ^ n * m + b) = a ^^^ b := by
  refine Nat.eq_of_testBit_eq fun t ↦ ?_
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_mul_add m ha t,
    Nat.testBit_two_pow_mul_add m hb t]
  by_cases ht : t < n
  · simp [ht]
  · have ha' : a < 2 ^ t := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have hb' : b < 2 ^ t := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
    simp [ht, Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb']

/-- Three-pile Nim winning criterion: piles `2 ^ (r + 1) * m + ℓ₁`, `2 ^ (r + 1) * m + ℓ₂`, and
`k` form a winning configuration whenever `ℓ₁, ℓ₂ < 2 ^ (r + 1)` and `ℓ₁ + ℓ₂ < k`. -/
theorem isWinning_fin_three_of_sum_lt {r m ℓ₁ ℓ₂ k : ℕ} (h1 : ℓ₁ < 2 ^ (r + 1))
    (h2 : ℓ₂ < 2 ^ (r + 1)) (hsum : ℓ₁ + ℓ₂ < k) :
    IsWinning ![2 ^ (r + 1) * m + ℓ₁, 2 ^ (r + 1) * m + ℓ₂, k] := by
  rw [isWinning_iff_nimSum_ne_zero, nimSum_fin_three]
  change (2 ^ (r + 1) * m + ℓ₁) ^^^ (2 ^ (r + 1) * m + ℓ₂) ^^^ k ≠ 0
  rw [two_pow_mul_add_xor_eq h1 h2]
  have hle : ℓ₁ ^^^ ℓ₂ ≤ ℓ₁ + ℓ₂ := xor_le_add ℓ₁ ℓ₂
  exact mt xor_eq_zero_iff.mp (ne_of_lt (lt_of_le_of_lt hle hsum))

end XorBounds

section Witnesses

/-- Concrete `Fin 3` Nim benchmarks: `![3, 5, 6]` is losing (`3 ^^^ 5 ^^^ 6 = 0`) and
`![1, 2, 4]` is winning (`1 ^^^ 2 ^^^ 4 = 7 ≠ 0`). -/
theorem exists_fin_three_nim_witnesses :
    IsLosing ![3, 5, 6] ∧ IsWinning ![1, 2, 4] := by
  refine ⟨?_, ?_⟩
  · rw [isLosing_iff_nimSum_eq_zero, nimSum_fin_three]
    decide
  · rw [isWinning_iff_nimSum_ne_zero, nimSum_fin_three]
    decide

end Witnesses

end Nim
