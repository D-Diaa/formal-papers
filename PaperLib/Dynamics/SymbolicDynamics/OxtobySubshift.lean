module

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.Recurrence

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Minimax
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Oxtoby's Minimal Non-Uniquely Ergodic Aperiodic Subshift

This module constructs Oxtoby's (1952) concrete one-sided binary subshift on `ℕ → Bool` that is
simultaneously **dynamically minimal**, **non-uniquely ergodic**, and **aperiodic**, separating
topological minimality from unique (and strict) ergodicity on one-sided symbolic systems:

1. **Oxtoby blocks and limit sequence**: recursively defines `oxtobyBlockA n` (majority `false`)
   and `oxtobyBlockB n` (majority `true`) via
   `oxtobyBlockA (n + 1) = A_n ^ (2^(n+3) - 1) ++ B_n` and
   `oxtobyBlockB (n + 1) = B_n ^ (2^(n+3) - 1) ++ A_n`, establishing Boolean flip duality
   (`oxtobyBlockB_eq_map_not`), length recurrences (`length_oxtobyBlockA_succ`), prefix nesting
   (`oxtobyBlockA_prefix_succ`), the limit configuration `oxtobySeq : ℕ → Bool`, level-`n`
   block-grid decomposition (`prefixWord_shift_mul_length_oxtobySeq`), and uniform recurrence
   (`isUniformlyRecurrentPt_oxtobySeq`).
2. **Oxtoby subshift, minimality, and surjectivity**: defines
   `oxtobySubshift : Subshift Bool ℕ := Subshift.hull {oxtobySeq}` and deduces topological
   minimality (`isMinimalSubset_oxtobySubshift`) via Gottschalk–Hedlund and surjectivity of the
   restricted shift (`surjective_restrictShift_oxtobySubshift`).
3. **Density separation, non-unique ergodicity, and aperiodicity**: proves the sharp frequency
   bounds `((oxtobyBlockA n).count false : ℝ) / (oxtobyBlockA n).length ≥ 3 / 4` and
   `((oxtobyBlockB n).count false : ℝ) / (oxtobyBlockB n).length ≤ 1 / 4`, extracts two distinct
   `restrictShift 1`-invariant Borel probability measures via Cesàro pushforwards and weak-$*$
   sequential compactness (`exists_two_invariantProbMeasures_oxtobySubshift`), deduces
   `not_isUniquelyErgodic_oxtobySubshift`, and proves aperiodicity (`aperiodic_oxtobySubshift`) and
   infiniteness (`infinite_oxtobySubshift`).

## Main declarations

* `SymbolicDynamics.FullShift.oxtobyBlockA`, `SymbolicDynamics.FullShift.oxtobyBlockB`,
  `SymbolicDynamics.FullShift.oxtobyBlockB_eq_map_not`,
  `SymbolicDynamics.FullShift.length_oxtobyBlockA_eq_length_oxtobyBlockB`,
  `SymbolicDynamics.FullShift.length_oxtobyBlockA_succ`,
  `SymbolicDynamics.FullShift.length_oxtobyBlockA_pos`,
  `SymbolicDynamics.FullShift.oxtobyBlockA_prefix_succ`: Oxtoby substitution blocks and basic API.
* `SymbolicDynamics.FullShift.oxtobySeq`,
  `SymbolicDynamics.FullShift.prefixWord_oxtobySeq_length`,
  `SymbolicDynamics.FullShift.prefixWord_shift_oxtobySeq_blockB`,
  `SymbolicDynamics.FullShift.prefixWord_shift_mul_length_oxtobySeq`,
  `SymbolicDynamics.FullShift.isUniformlyRecurrentPt_oxtobySeq`: canonical limit sequence,
  block-grid decomposition, and uniform recurrence.
* `SymbolicDynamics.FullShift.oxtobySubshift`,
  `SymbolicDynamics.FullShift.oxtobySeq_mem_oxtobySubshift`,
  `SymbolicDynamics.FullShift.nonempty_oxtobySubshift`,
  `SymbolicDynamics.FullShift.isMinimalSubset_oxtobySubshift`,
  `SymbolicDynamics.FullShift.surjective_restrictShift_oxtobySubshift`: minimal surjective one-sided
  Oxtoby subshift.
* `SymbolicDynamics.FullShift.density_false_oxtobyBlockA_ge`,
  `SymbolicDynamics.FullShift.density_false_oxtobyBlockB_le`,
  `SymbolicDynamics.FullShift.oxtobyZeroFalse`,
  `SymbolicDynamics.FullShift.exists_two_invariantProbMeasures_oxtobySubshift`,
  `SymbolicDynamics.FullShift.not_isUniquelyErgodic_oxtobySubshift`,
  `SymbolicDynamics.FullShift.aperiodic_oxtobySubshift`,
  `SymbolicDynamics.FullShift.infinite_oxtobySubshift`: density bounds, non-unique ergodicity,
  aperiodicity, and infiniteness.
-/

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace SymbolicDynamics.FullShift

/-! ### 1. Oxtoby Blocks, Basic Identities, and Block-Grid Decomposition -/

section Blocks

mutual
/-- The level-`n` Oxtoby block `A_n` (majority `false`), defined mutually recursively with
`oxtobyBlockB` by `A_0 = [false]` and `A_{n+1} = A_n ^ (2^(n+3) - 1) ++ B_n`. -/
@[expose] public def oxtobyBlockA : ℕ → List Bool
  | 0 => [false]
  | n + 1 =>
    (List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockA n)).flatten ++ oxtobyBlockB n

/-- The level-`n` Oxtoby block `B_n` (majority `true`), defined mutually recursively with
`oxtobyBlockA` by `B_0 = [true]` and `B_{n+1} = B_n ^ (2^(n+3) - 1) ++ A_n`. -/
@[expose] public def oxtobyBlockB : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
    (List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockB n)).flatten ++ oxtobyBlockA n
end

/-- Base case `oxtobyBlockA 0 = [false]`. -/
@[simp, grind =]
public theorem oxtobyBlockA_zero : oxtobyBlockA 0 = [false] := rfl

/-- Base case `oxtobyBlockB 0 = [true]`. -/
@[simp, grind =]
public theorem oxtobyBlockB_zero : oxtobyBlockB 0 = [true] := rfl

/-- Recursive unfolding of `oxtobyBlockA (n + 1)`. -/
public theorem oxtobyBlockA_succ (n : ℕ) :
    oxtobyBlockA (n + 1) =
      (List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockA n)).flatten ++ oxtobyBlockB n := rfl

/-- Recursive unfolding of `oxtobyBlockB (n + 1)`. -/
public theorem oxtobyBlockB_succ (n : ℕ) :
    oxtobyBlockB (n + 1) =
      (List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockB n)).flatten ++ oxtobyBlockA n := rfl

private lemma eight_le_pow_add_three (n : ℕ) : 8 ≤ 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 3 n)
  simpa using h

private lemma length_flatten_replicate {α : Type*} (m : ℕ) (w : List α) :
    (List.replicate m w).flatten.length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, add_comm]

private lemma map_flatten_replicate {α β : Type*} (f : α → β) (m : ℕ) (w : List α) :
    (List.replicate m w).flatten.map f = (List.replicate m (w.map f)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, ih, List.replicate_succ,
      List.flatten_cons]

private lemma count_flatten_replicate {α : Type*} [BEq α] (m : ℕ) (w : List α) (a : α) :
    (List.replicate m w).flatten.count a = m * w.count a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul, add_comm]

private lemma flatten_flatten_replicate {α : Type*} (m : ℕ) (L : List (List α)) :
    (List.replicate m L).flatten.flatten = (List.replicate m L.flatten).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.flatten_append, ih, List.replicate_succ,
      List.flatten_cons]

private lemma oxtobyBlock_map_not_pair (n : ℕ) :
    oxtobyBlockB n = (oxtobyBlockA n).map (!·) ∧ oxtobyBlockA n = (oxtobyBlockB n).map (!·) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨hBA, hAB⟩
    constructor
    · rw [oxtobyBlockA_succ, oxtobyBlockB_succ, List.map_append, map_flatten_replicate, ← hBA,
        ← hAB]
    · rw [oxtobyBlockA_succ, oxtobyBlockB_succ, List.map_append, map_flatten_replicate, ← hBA,
        ← hAB]

/-- `oxtobyBlockB n` is the bitwise Boolean negation of `oxtobyBlockA n`. -/
public theorem oxtobyBlockB_eq_map_not (n : ℕ) : oxtobyBlockB n = (oxtobyBlockA n).map (!·) :=
  (oxtobyBlock_map_not_pair n).1

/-- `oxtobyBlockA n` is the bitwise Boolean negation of `oxtobyBlockB n`. -/
public theorem oxtobyBlockA_eq_map_not (n : ℕ) : oxtobyBlockA n = (oxtobyBlockB n).map (!·) :=
  (oxtobyBlock_map_not_pair n).2

/-- `oxtobyBlockA n` and `oxtobyBlockB n` have the same length. -/
public theorem length_oxtobyBlockA_eq_length_oxtobyBlockB (n : ℕ) :
    (oxtobyBlockA n).length = (oxtobyBlockB n).length := by
  rw [oxtobyBlockB_eq_map_not, List.length_map]

/-- Simp normal form: `(oxtobyBlockB n).length = (oxtobyBlockA n).length`. -/
@[simp]
public theorem length_oxtobyBlockB (n : ℕ) : (oxtobyBlockB n).length = (oxtobyBlockA n).length :=
  (length_oxtobyBlockA_eq_length_oxtobyBlockB n).symm

/-- Length of the base block `oxtobyBlockA 0`. -/
public theorem length_oxtobyBlockA_zero : (oxtobyBlockA 0).length = 1 := rfl

/-- Exact length recurrence `(oxtobyBlockA (n + 1)).length = 2 ^ (n + 3) * (oxtobyBlockA n).length`.
-/
public theorem length_oxtobyBlockA_succ (n : ℕ) :
    (oxtobyBlockA (n + 1)).length = 2 ^ (n + 3) * (oxtobyBlockA n).length := by
  rw [oxtobyBlockA_succ, List.length_append, length_flatten_replicate, length_oxtobyBlockB]
  have h8 := eight_le_pow_add_three n
  have h1 : (2 ^ (n + 3) - 1) * (oxtobyBlockA n).length + (oxtobyBlockA n).length =
      (2 ^ (n + 3) - 1 + 1) * (oxtobyBlockA n).length := by
    rw [Nat.add_mul, one_mul]
  rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n + 3))]

/-- Every Oxtoby block `oxtobyBlockA n` has strictly positive length. -/
theorem length_oxtobyBlockA_pos (n : ℕ) : 0 < (oxtobyBlockA n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [length_oxtobyBlockA_succ]
    exact Nat.mul_pos (by positivity) ih

/-- Strict linear lower bound `n < (oxtobyBlockA n).length` for all `n : ℕ`. -/
theorem lt_length_oxtobyBlockA (n : ℕ) : n < (oxtobyBlockA n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [length_oxtobyBlockA_succ]
    have h8 := eight_le_pow_add_three n
    nlinarith

/-- Strict monotonicity of the block-length sequence `n ↦ (oxtobyBlockA n).length`. -/
theorem strictMono_length_oxtobyBlockA : StrictMono fun n ↦ (oxtobyBlockA n).length :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [length_oxtobyBlockA_succ]
    have h8 := eight_le_pow_add_three n
    have hpos := length_oxtobyBlockA_pos n
    nlinarith

/-- Monotonicity of the block-length sequence `n ↦ (oxtobyBlockA n).length`. -/
theorem mono_length_oxtobyBlockA : Monotone fun n ↦ (oxtobyBlockA n).length :=
  strictMono_length_oxtobyBlockA.monotone

/-- `oxtobyBlockA n` is a prefix of `oxtobyBlockA (n + 1)`. -/
theorem oxtobyBlockA_prefix_succ (n : ℕ) : oxtobyBlockA n <+: oxtobyBlockA (n + 1) := by
  have hpos : 1 ≤ 2 ^ (n + 3) - 1 := by have := eight_le_pow_add_three n; omega
  rw [oxtobyBlockA_succ, show 2 ^ (n + 3) - 1 = (2 ^ (n + 3) - 2) + 1 by omega,
    List.replicate_succ, List.flatten_cons, List.append_assoc]
  exact List.prefix_append _ _

/-- `oxtobyBlockB n` is a prefix of `oxtobyBlockB (n + 1)`. -/
theorem oxtobyBlockB_prefix_succ (n : ℕ) : oxtobyBlockB n <+: oxtobyBlockB (n + 1) := by
  have hpos : 1 ≤ 2 ^ (n + 3) - 1 := by have := eight_le_pow_add_three n; omega
  rw [oxtobyBlockB_succ, show 2 ^ (n + 3) - 1 = (2 ^ (n + 3) - 2) + 1 by omega,
    List.replicate_succ, List.flatten_cons, List.append_assoc]
  exact List.prefix_append _ _

/-- `oxtobyBlockA m` is a prefix of `oxtobyBlockA n` whenever `m ≤ n`. -/
theorem oxtobyBlockA_prefix_of_le {m n : ℕ} (hmn : m ≤ n) : oxtobyBlockA m <+: oxtobyBlockA n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (oxtobyBlockA_prefix_succ k)

/-- `oxtobyBlockA n` occurs as a subblock of `oxtobyBlockA (n + 1)`. -/
theorem oxtobyBlockA_isInfix_succ_A (n : ℕ) : oxtobyBlockA n <:+: oxtobyBlockA (n + 1) :=
  (oxtobyBlockA_prefix_succ n).isInfix

/-- `oxtobyBlockB n` occurs as a subblock of `oxtobyBlockA (n + 1)`. -/
theorem oxtobyBlockB_isInfix_succ_A (n : ℕ) : oxtobyBlockB n <:+: oxtobyBlockA (n + 1) := by
  rw [oxtobyBlockA_succ]
  exact (List.suffix_append _ _).isInfix

/-- `oxtobyBlockA n` occurs as a subblock of `oxtobyBlockB (n + 1)`. -/
theorem oxtobyBlockA_isInfix_succ_B (n : ℕ) : oxtobyBlockA n <:+: oxtobyBlockB (n + 1) := by
  rw [oxtobyBlockB_succ]
  exact (List.suffix_append _ _).isInfix

/-- `oxtobyBlockB n` occurs as a subblock of `oxtobyBlockB (n + 1)`. -/
theorem oxtobyBlockB_isInfix_succ_B (n : ℕ) : oxtobyBlockB n <:+: oxtobyBlockB (n + 1) :=
  (oxtobyBlockB_prefix_succ n).isInfix

/-- Prefix-index stability: `(oxtobyBlockA n)[k] = (oxtobyBlockA m)[k]` whenever `m ≤ n` and
`k < (oxtobyBlockA m).length`. -/
theorem getElem_oxtobyBlockA_of_le {m n k : ℕ} (hmn : m ≤ n) (hk : k < (oxtobyBlockA m).length) :
    (oxtobyBlockA n)[k]'(hk.trans_le (mono_length_oxtobyBlockA hmn)) = (oxtobyBlockA m)[k]'hk := by
  obtain ⟨t, ht⟩ := oxtobyBlockA_prefix_of_le hmn
  have h1 : (oxtobyBlockA m ++ t)[k]'(by rw [List.length_append]; omega) =
      (oxtobyBlockA n)[k]'(hk.trans_le (mono_length_oxtobyBlockA hmn)) := by congr 1
  rw [← h1, List.getElem_append_left hk]

/-- The canonical Oxtoby limit sequence `oxtobySeq : ℕ → Bool`, defined as the diagonal limit of
the nested prefix blocks `oxtobyBlockA n`. -/
def oxtobySeq (k : ℕ) : Bool :=
  (oxtobyBlockA k)[k]'(lt_length_oxtobyBlockA k)

/-- Definitional expansion of `oxtobySeq`. -/
theorem oxtobySeq_def (k : ℕ) :
    oxtobySeq k = (oxtobyBlockA k)[k]'(lt_length_oxtobyBlockA k) := rfl

/-- For every `n : ℕ` and `k < (oxtobyBlockA n).length`, `oxtobySeq k = (oxtobyBlockA n)[k]`. -/
theorem oxtobySeq_eq_getElem_oxtobyBlockA {n k : ℕ} (hk : k < (oxtobyBlockA n).length) :
    oxtobySeq k = (oxtobyBlockA n)[k]'hk := by
  rw [oxtobySeq_def]
  rcases le_total k n with hkn | hnk
  · exact (getElem_oxtobyBlockA_of_le hkn (lt_length_oxtobyBlockA k)).symm
  · exact getElem_oxtobyBlockA_of_le hnk hk

/-- The prefix of `oxtobySeq` of length `(oxtobyBlockA n).length` equals `oxtobyBlockA n`. -/
@[simp]
theorem prefixWord_oxtobySeq_length (n : ℕ) :
    prefixWord oxtobySeq (oxtobyBlockA n).length = oxtobyBlockA n :=
  prefixWord_eq_iff.mpr ⟨rfl, fun _ hk ↦ oxtobySeq_eq_getElem_oxtobyBlockA hk⟩

/-- Inside `oxtobyBlockA (n + 1)`, the suffix block `oxtobyBlockB n` appears in `oxtobySeq` at
offset `(2 ^ (n + 3) - 1) * (oxtobyBlockA n).length`. -/
theorem prefixWord_shift_oxtobySeq_blockB (n : ℕ) :
    prefixWord (shift ((2 ^ (n + 3) - 1) * (oxtobyBlockA n).length) oxtobySeq)
      (oxtobyBlockA n).length = oxtobyBlockB n := by
  refine prefixWord_eq_iff.mpr ⟨length_oxtobyBlockB n, fun i hi ↦ ?_⟩
  rw [shift_apply]
  have hiA : i < (oxtobyBlockA n).length := by rwa [length_oxtobyBlockB] at hi
  have hpre_len : (List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockA n)).flatten.length =
      (2 ^ (n + 3) - 1) * (oxtobyBlockA n).length := length_flatten_replicate _ _
  have hlt : (2 ^ (n + 3) - 1) * (oxtobyBlockA n).length + i < (oxtobyBlockA (n + 1)).length := by
    rw [oxtobyBlockA_succ, List.length_append, hpre_len, length_oxtobyBlockB]
    omega
  rw [oxtobySeq_eq_getElem_oxtobyBlockA hlt]
  have hget : ((List.replicate (2 ^ (n + 3) - 1) (oxtobyBlockA n)).flatten ++
      oxtobyBlockB n)[(2 ^ (n + 3) - 1) * (oxtobyBlockA n).length + i]'(by
        simpa [oxtobyBlockA_succ] using hlt) = (oxtobyBlockB n)[i]'hi := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  exact hget

mutual
private def oxtobyTilesA (n : ℕ) : ℕ → List (List Bool)
  | 0 => [oxtobyBlockA n]
  | k + 1 =>
    (List.replicate (2 ^ (n + k + 3) - 1) (oxtobyTilesA n k)).flatten ++ oxtobyTilesB n k

private def oxtobyTilesB (n : ℕ) : ℕ → List (List Bool)
  | 0 => [oxtobyBlockB n]
  | k + 1 =>
    (List.replicate (2 ^ (n + k + 3) - 1) (oxtobyTilesB n k)).flatten ++ oxtobyTilesA n k
end

private lemma flatten_oxtobyTiles (n k : ℕ) :
    (oxtobyTilesA n k).flatten = oxtobyBlockA (n + k) ∧
      (oxtobyTilesB n k).flatten = oxtobyBlockB (n + k) := by
  induction k with
  | zero => simp [oxtobyTilesA, oxtobyTilesB]
  | succ k ih =>
    rcases ih with ⟨ihA, ihB⟩
    constructor
    · rw [oxtobyTilesA, List.flatten_append, flatten_flatten_replicate, ihA, ihB]
      conv_rhs => rw [← add_assoc, oxtobyBlockA_succ]
    · rw [oxtobyTilesB, List.flatten_append, flatten_flatten_replicate, ihA, ihB]
      conv_rhs => rw [← add_assoc, oxtobyBlockB_succ]

private lemma mem_oxtobyTiles (n k : ℕ) :
    (∀ w ∈ oxtobyTilesA n k, w = oxtobyBlockA n ∨ w = oxtobyBlockB n) ∧
      (∀ w ∈ oxtobyTilesB n k, w = oxtobyBlockA n ∨ w = oxtobyBlockB n) := by
  induction k with
  | zero => simp [oxtobyTilesA, oxtobyTilesB]
  | succ k ih =>
    rcases ih with ⟨ihA, ihB⟩
    constructor
    · intro w hw
      rw [oxtobyTilesA, List.mem_append, List.mem_flatten] at hw
      rcases hw with ⟨l, hl, hwl⟩ | hwB
      · rw [List.mem_replicate] at hl
        exact ihA w (hl.2 ▸ hwl)
      · exact ihB w hwB
    · intro w hw
      rw [oxtobyTilesB, List.mem_append, List.mem_flatten] at hw
      rcases hw with ⟨l, hl, hwl⟩ | hwA
      · rw [List.mem_replicate] at hl
        exact ihB w (hl.2 ▸ hwl)
      · exact ihA w hwA

private lemma length_oxtobyTiles (n k : ℕ) :
    (oxtobyTilesA n k).length = (oxtobyTilesB n k).length ∧ k < (oxtobyTilesA n k).length := by
  induction k with
  | zero => simp [oxtobyTilesA, oxtobyTilesB]
  | succ k ih =>
    rcases ih with ⟨heq, hlt⟩
    have h8 := eight_le_pow_add_three (n + k)
    have hlenA : (oxtobyTilesA n (k + 1)).length =
        2 ^ (n + k + 3) * (oxtobyTilesA n k).length := by
      rw [oxtobyTilesA, List.length_append, length_flatten_replicate, ← heq]
      have h1 : (2 ^ (n + k + 3) - 1) * (oxtobyTilesA n k).length + (oxtobyTilesA n k).length =
          (2 ^ (n + k + 3) - 1 + 1) * (oxtobyTilesA n k).length := by rw [Nat.add_mul, one_mul]
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n + k + 3))]
    have hlenB : (oxtobyTilesB n (k + 1)).length =
        2 ^ (n + k + 3) * (oxtobyTilesA n k).length := by
      rw [oxtobyTilesB, List.length_append, length_flatten_replicate, ← heq]
      have h1 : (2 ^ (n + k + 3) - 1) * (oxtobyTilesA n k).length + (oxtobyTilesA n k).length =
          (2 ^ (n + k + 3) - 1 + 1) * (oxtobyTilesA n k).length := by rw [Nat.add_mul, one_mul]
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n + k + 3))]
    exact ⟨hlenA.trans hlenB.symm, by rw [hlenA]; nlinarith⟩

private lemma length_flatten_of_forall_length {α : Type*} {L : List (List α)} {d : ℕ}
    (hL : ∀ w ∈ L, w.length = d) : L.flatten.length = L.length * d := by
  induction L with
  | nil => simp
  | cons w rest ih =>
    rw [List.flatten_cons, List.length_append, hL w List.mem_cons_self,
      ih fun u hu ↦ hL u (List.mem_cons_of_mem _ hu), List.length_cons, Nat.succ_mul, add_comm]

private lemma getElem_flatten_of_forall_length {α : Type*} {L : List (List α)} {d : ℕ}
    (hL : ∀ w ∈ L, w.length = d) {q i : ℕ} (hq : q < L.length) (hi : i < d) :
    (L.flatten)[q * d + i]'(by rw [length_flatten_of_forall_length hL]; nlinarith) =
      (L[q]'hq)[i]'(by rw [hL _ (List.getElem_mem hq)]; exact hi) := by
  induction L generalizing q with
  | nil => simp at hq
  | cons w rest ih =>
    have hw : w.length = d := hL w List.mem_cons_self
    cases q with
    | zero =>
      simp only [zero_mul, zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ q' =>
      have hq' : q' < rest.length := by simpa using hq
      have hge : w.length ≤ (q' + 1) * d + i := by nlinarith
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right hge]
      have hidx : (q' + 1) * d + i - w.length = q' * d + i := by
        rw [hw, Nat.add_mul, one_mul]; omega
      have hsub := ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) hq'
      simpa only [hidx] using hsub

/-- **Block-grid decomposition of `oxtobySeq`**: for every level `n` and grid index `q`, the
length-`(oxtobyBlockA n).length` block starting at `q * (oxtobyBlockA n).length` is either
`oxtobyBlockA n` or `oxtobyBlockB n`. -/
theorem prefixWord_shift_mul_length_oxtobySeq (n q : ℕ) :
    prefixWord (shift (q * (oxtobyBlockA n).length) oxtobySeq) (oxtobyBlockA n).length =
        oxtobyBlockA n ∨
      prefixWord (shift (q * (oxtobyBlockA n).length) oxtobySeq) (oxtobyBlockA n).length =
        oxtobyBlockB n := by
  let L := oxtobyTilesA n q
  have hq : q < L.length := (length_oxtobyTiles n q).2
  have hLlen : ∀ u ∈ L, u.length = (oxtobyBlockA n).length := fun u hu ↦ by
    rcases (mem_oxtobyTiles n q).1 u hu with rfl | rfl
    · rfl
    · exact length_oxtobyBlockB n
  let w : List Bool := L[q]'hq
  have hw_cases : w = oxtobyBlockA n ∨ w = oxtobyBlockB n :=
    (mem_oxtobyTiles n q).1 w (List.getElem_mem hq)
  have hw_len : w.length = (oxtobyBlockA n).length := hLlen w (List.getElem_mem hq)
  have hpref : prefixWord (shift (q * (oxtobyBlockA n).length) oxtobySeq) (oxtobyBlockA n).length =
      w := by
    refine prefixWord_eq_iff.mpr ⟨hw_len, fun i hi ↦ ?_⟩
    have hi' : i < (oxtobyBlockA n).length := by rwa [hw_len] at hi
    rw [shift_apply]
    have hflat_len : L.flatten.length = L.length * (oxtobyBlockA n).length :=
      length_flatten_of_forall_length hLlen
    have hlt_flat : q * (oxtobyBlockA n).length + i < L.flatten.length := by
      rw [hflat_len]; nlinarith
    have hflat_eq : L.flatten = oxtobyBlockA (n + q) := (flatten_oxtobyTiles n q).1
    have hltA : q * (oxtobyBlockA n).length + i < (oxtobyBlockA (n + q)).length := by
      rwa [← hflat_eq]
    rw [oxtobySeq_eq_getElem_oxtobyBlockA hltA]
    have hget := getElem_flatten_of_forall_length hLlen hq hi'
    have hcongr : (oxtobyBlockA (n + q))[q * (oxtobyBlockA n).length + i]'hltA =
        (L.flatten)[q * (oxtobyBlockA n).length + i]'hlt_flat := by simp [hflat_eq]
    rw [hcongr]
    exact hget
  rw [hpref]
  exact hw_cases

private lemma shift_one_iterate {A : Type*} (k : ℕ) (x : ℕ → A) :
    (shift (1 : ℕ))^[k] x = shift k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← shift_add]

/-- The Oxtoby limit sequence `oxtobySeq` is uniformly recurrent under the unit shift
`shift (1 : ℕ)` on `ℕ → Bool`. -/
theorem isUniformlyRecurrentPt_oxtobySeq :
    Dynamics.IsUniformlyRecurrentPt (shift (1 : ℕ)) oxtobySeq := by
  rw [Dynamics.isUniformlyRecurrentPt_iff_finset]
  intro U hU
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  obtain ⟨S, u, hu, hpi⟩ := isOpen_pi_iff.mp hVo oxtobySeq hxV
  have hcyl : cylinder S oxtobySeq ⊆ U := fun y hy ↦ hVU <| hpi fun i hi ↦
    (hy i (Finset.mem_coe.mp hi)).symm ▸ (hu i (Finset.mem_coe.mp hi)).2
  let n : ℕ := S.sup id + 1
  have hS_lt : ∀ i ∈ S, i < (oxtobyBlockA n).length := fun i hi ↦
    lt_of_le_of_lt (Finset.le_sup (f := id) hi) (lt_trans (Nat.lt_succ_self _)
      (lt_length_oxtobyBlockA n))
  have hmem_of_prefix : ∀ y : ℕ → Bool,
      prefixWord y (oxtobyBlockA n).length = oxtobyBlockA n → y ∈ U := fun y hy ↦ by
    refine hcyl fun i hi ↦ ?_
    have hilt := hS_lt i hi
    have h1 := (prefixWord_eq_iff.mp hy).2 i hilt
    rw [h1, oxtobySeq_eq_getElem_oxtobyBlockA hilt]
  let L₀ : ℕ := (oxtobyBlockA n).length
  let L₁ : ℕ := (oxtobyBlockA (n + 1)).length
  let K : ℕ := 2 ^ (n + 3) - 1
  have hL₀_pos : 0 < L₀ := length_oxtobyBlockA_pos n
  have hL₁_pos : 0 < L₁ := length_oxtobyBlockA_pos (n + 1)
  have h8 : 8 ≤ 2 ^ (n + 3) := eight_le_pow_add_three n
  have hL₁_eq : L₁ = 2 ^ (n + 3) * L₀ := length_oxtobyBlockA_succ n
  have hKL₀ : K * L₀ + L₀ = L₁ := by
    rw [hL₁_eq]
    have h1 : K * L₀ + L₀ = (K + 1) * L₀ := by rw [Nat.add_mul, one_mul]
    rw [h1, show K + 1 = 2 ^ (n + 3) by omega]
  refine ⟨Finset.range (2 * L₁), fun m ↦ ?_⟩
  let q : ℕ := m / L₁ + 1
  have hmq_lt : m < q * L₁ := by
    have hdm := Nat.div_add_mod' m L₁
    have hmod := Nat.mod_lt m hL₁_pos
    dsimp only [q]
    rw [Nat.add_mul, one_mul]
    omega
  have hmq_le : q * L₁ ≤ m + L₁ := by
    have hdm := Nat.div_add_mod' m L₁
    dsimp only [q]
    rw [Nat.add_mul, one_mul]
    omega
  rcases prefixWord_shift_mul_length_oxtobySeq (n + 1) q with hA | hB
  · refine ⟨q * L₁ - m, Finset.mem_range.mpr (by omega), ?_⟩
    rw [shift_one_iterate, Nat.sub_add_cancel hmq_lt.le]
    refine hmem_of_prefix _ (prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩)
    have hi₁ : i < L₁ := lt_of_lt_of_le hi (by rw [← hKL₀]; omega)
    have hget := (prefixWord_eq_iff.mp hA).2 i hi₁
    rw [hget]
    exact getElem_oxtobyBlockA_of_le (Nat.le_succ n) hi
  · refine ⟨q * L₁ + K * L₀ - m, Finset.mem_range.mpr (by omega), ?_⟩
    rw [shift_one_iterate, Nat.sub_add_cancel (by omega)]
    refine hmem_of_prefix _ (prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩)
    have hki : K * L₀ + i < L₁ := by omega
    have hget := (prefixWord_eq_iff.mp hB).2 (K * L₀ + i) (by simpa [L₁] using hki)
    rw [shift_apply]
    have hget' : oxtobySeq (q * L₁ + (K * L₀ + i)) =
        (oxtobyBlockB (n + 1))[K * L₀ + i]'(by simpa [L₁] using hki) := by
      simpa [shift_apply] using hget
    rw [add_assoc, hget']
    have hpre_len : (List.replicate K (oxtobyBlockB n)).flatten.length = K * L₀ := by
      rw [length_flatten_replicate, length_oxtobyBlockB]
    have hBget : ((List.replicate K (oxtobyBlockB n)).flatten ++ oxtobyBlockA n)[K * L₀ + i]'(by
        rw [List.length_append, hpre_len]; exact Nat.add_lt_add_left hi _) =
        (oxtobyBlockA n)[i]'hi := by
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    exact hBget

end Blocks

/-! ### 2. The Oxtoby Subshift, Minimality, and Surjectivity -/

section SubshiftMinimality

/-- **Oxtoby's minimal non-uniquely ergodic one-sided subshift**: the closed shift-orbit hull
`Subshift.hull {oxtobySeq}` inside `ℕ → Bool`. -/
def oxtobySubshift : Subshift Bool ℕ :=
  Subshift.hull ({oxtobySeq} : Set (ℕ → Bool))

/-- Definitional expansion of `oxtobySubshift`. -/
theorem oxtobySubshift_def :
    oxtobySubshift = Subshift.hull ({oxtobySeq} : Set (ℕ → Bool)) := rfl

/-- The canonical sequence `oxtobySeq` belongs to `oxtobySubshift`. -/
theorem oxtobySeq_mem_oxtobySubshift : oxtobySeq ∈ oxtobySubshift :=
  Subshift.subset_hull ({oxtobySeq} : Set (ℕ → Bool)) rfl

/-- `oxtobySubshift` is nonempty as a set of configurations. -/
theorem oxtobySubshift_carrier_nonempty : (oxtobySubshift : Set (ℕ → Bool)).Nonempty :=
  ⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩

/-- `oxtobySubshift` is nonempty as a subtype. -/
instance nonempty_oxtobySubshift : Nonempty oxtobySubshift :=
  oxtobySubshift_carrier_nonempty.to_subtype

/-- The carrier of `oxtobySubshift` equals the forward-orbit closure of `oxtobySeq` under
`shift (1 : ℕ)`. -/
theorem coe_oxtobySubshift_eq_closure_orbit :
    (oxtobySubshift : Set (ℕ → Bool)) =
      closure (Set.range fun n : ℕ ↦ (shift (1 : ℕ))^[n] oxtobySeq) := by
  rw [oxtobySubshift_def, Subshift.coe_hull]
  congr 1
  ext x
  simp only [mem_iUnion, mem_image, mem_singleton_iff, mem_range, exists_eq_left, shift_one_iterate]

/-- **Dynamical minimality of `oxtobySubshift`**: `Set.univ` is a minimal closed forward-invariant
subset for `oxtobySubshift.restrictShift (1 : ℕ)`. -/
theorem isMinimalSubset_oxtobySubshift :
    Dynamics.IsMinimalSubset (oxtobySubshift.restrictShift (1 : ℕ)) Set.univ := by
  have hmin_amb : Dynamics.IsMinimalSubset (shift (1 : ℕ)) (oxtobySubshift : Set (ℕ → Bool)) := by
    rw [coe_oxtobySubshift_eq_closure_orbit]
    exact isUniformlyRecurrentPt_oxtobySeq.isMinimalSubset_closure_orbit (continuous_shift 1)
  refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _, fun K _ hKne hKcl hKinv ↦ ?_⟩
  let K' : Set (ℕ → Bool) := Subtype.val '' K
  have hK'sub : K' ⊆ (oxtobySubshift : Set (ℕ → Bool)) := Subtype.coe_image_subset _ K
  have hK'ne : K'.Nonempty := hKne.image Subtype.val
  have hK'cl : IsClosed K' :=
    oxtobySubshift.isClosed.isClosedEmbedding_subtypeVal.isClosedMap K hKcl
  have hK'inv : Set.MapsTo (shift (1 : ℕ)) K' K' := by
    rintro _ ⟨x, hxK, rfl⟩
    exact ⟨oxtobySubshift.restrictShift (1 : ℕ) x, hKinv hxK, rfl⟩
  have hK'eq : K' = (oxtobySubshift : Set (ℕ → Bool)) :=
    hmin_amb.eq_of_subset hK'sub hK'ne hK'cl hK'inv
  ext y
  simp only [mem_univ, iff_true]
  have hy : y.1 ∈ K' := hK'eq.symm ▸ y.2
  rcases hy with ⟨z, hzK, hzy⟩
  exact Subtype.ext hzy ▸ hzK

/-- **Surjectivity of the shift on `oxtobySubshift`**: by minimality on the compact Hausdorff space
`oxtobySubshift`, `oxtobySubshift.restrictShift (1 : ℕ)` is surjective. -/
theorem surjective_restrictShift_oxtobySubshift :
    Function.Surjective (oxtobySubshift.restrictShift (1 : ℕ)) := by
  have himg := isMinimalSubset_oxtobySubshift.image_eq_of_isCompact
    (oxtobySubshift.continuous_restrictShift (1 : ℕ)) isCompact_univ
  rwa [Set.image_univ, Set.range_eq_univ] at himg

end SubshiftMinimality

/-! ### 3. Symbol-Density Bounds, Non-Unique Ergodicity, and Aperiodicity -/

section NonUniqueErgodicityAndAperiodicity

private lemma count_false_map_not_add_count_false (w : List Bool) :
    (w.map (!·)).count false + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    cases b <;> simp <;> omega

/-- Complementary `false`-counts in `oxtobyBlockA n` and `oxtobyBlockB n`:
`(oxtobyBlockA n).count false + (oxtobyBlockB n).count false = (oxtobyBlockA n).length`. -/
theorem count_false_oxtobyBlockA_add_oxtobyBlockB (n : ℕ) :
    (oxtobyBlockA n).count false + (oxtobyBlockB n).count false = (oxtobyBlockA n).length := by
  rw [oxtobyBlockB_eq_map_not, add_comm]
  exact count_false_map_not_add_count_false (oxtobyBlockA n)

/-- Inductive bias lower bound:
`2 * d_n - 1 ≥ 1 / 2 + 1 / 2 ^ (n + 1)` where `d_n` is the `false`-density of `oxtobyBlockA n`. -/
theorem two_mul_density_oxtobyBlockA_sub_one_ge (n : ℕ) :
    (1 / 2 : ℝ) + 1 / (2 : ℝ) ^ (n + 1) ≤
      2 * (((oxtobyBlockA n).count false : ℝ) / ((oxtobyBlockA n).length : ℝ)) - 1 := by
  induction n with
  | zero => norm_num [oxtobyBlockA_zero]
  | succ n ih =>
    set a : ℝ := ((oxtobyBlockA n).count false : ℝ)
    set L : ℝ := ((oxtobyBlockA n).length : ℝ)
    set K : ℝ := (2 : ℝ) ^ (n + 3)
    have hL_pos : 0 < L := Nat.cast_pos.mpr (length_oxtobyBlockA_pos n)
    have hK_pos : 0 < K := by positivity
    have h8 : 8 ≤ 2 ^ (n + 3) := eight_le_pow_add_three n
    have hcnt_nat : (oxtobyBlockA (n + 1)).count false =
        (2 ^ (n + 3) - 1) * (oxtobyBlockA n).count false + (oxtobyBlockB n).count false := by
      rw [oxtobyBlockA_succ, List.count_append, count_flatten_replicate]
    have hB_real : ((oxtobyBlockB n).count false : ℝ) = L - a := by
      have h := congrArg (Nat.cast (R := ℝ)) (count_false_oxtobyBlockA_add_oxtobyBlockB n)
      push_cast at h
      linarith
    have hA_succ_real : ((oxtobyBlockA (n + 1)).count false : ℝ) = (K - 2) * a + L := by
      have hsub : ((2 ^ (n + 3) - 1 : ℕ) : ℝ) = K - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (n + 3))]
        push_cast [K]
        rfl
      rw [hcnt_nat]
      push_cast
      rw [hsub, hB_real]
      ring
    have hL_succ_real : ((oxtobyBlockA (n + 1)).length : ℝ) = K * L := by
      rw [length_oxtobyBlockA_succ]
      push_cast [K]
      rfl
    have hrec : 2 * (((oxtobyBlockA (n + 1)).count false : ℝ) /
        ((oxtobyBlockA (n + 1)).length : ℝ)) - 1 =
        (1 - 2 / K) * (2 * (a / L) - 1) := by
      rw [hA_succ_real, hL_succ_real]
      field_simp [hK_pos.ne', hL_pos.ne']
      ring
    set u : ℝ := 1 / (2 : ℝ) ^ (n + 2)
    have hu_eq : 2 / K = u := by
      dsimp only [u, K]
      rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
      field_simp
    have h2u_eq : 1 / (2 : ℝ) ^ (n + 1) = 2 * u := by
      dsimp only [u]
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      field_simp
      ring
    have hu_pos : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 4 := by
      dsimp only [u]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
        have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 n)
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) hpow
    have h1u : 0 ≤ 1 - u := by linarith
    rw [hrec, hu_eq]
    have hstep : (1 - u) * ((1 / 2 : ℝ) + 2 * u) ≤ (1 - u) * (2 * (a / L) - 1) :=
      mul_le_mul_of_nonneg_left (by rwa [← h2u_eq]) h1u
    have halg : (1 / 2 : ℝ) + u ≤ (1 - u) * ((1 / 2 : ℝ) + 2 * u) := by nlinarith
    exact halg.trans hstep

/-- Every block `oxtobyBlockA n` has `false`-density at least `3 / 4`. -/
theorem density_false_oxtobyBlockA_ge (n : ℕ) :
    (3 / 4 : ℝ) ≤ ((oxtobyBlockA n).count false : ℝ) / ((oxtobyBlockA n).length : ℝ) := by
  have h := two_mul_density_oxtobyBlockA_sub_one_ge n
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
  linarith

/-- Every block `oxtobyBlockB n` has `false`-density at most `1 / 4`. -/
theorem density_false_oxtobyBlockB_le (n : ℕ) :
    ((oxtobyBlockB n).count false : ℝ) / ((oxtobyBlockB n).length : ℝ) ≤ (1 / 4 : ℝ) := by
  have hA := density_false_oxtobyBlockA_ge n
  have hL_pos : (0 : ℝ) < ((oxtobyBlockA n).length : ℝ) :=
    Nat.cast_pos.mpr (length_oxtobyBlockA_pos n)
  have hsum : ((oxtobyBlockA n).count false : ℝ) + ((oxtobyBlockB n).count false : ℝ) =
      ((oxtobyBlockA n).length : ℝ) := by
    exact_mod_cast count_false_oxtobyBlockA_add_oxtobyBlockB n
  rw [length_oxtobyBlockB]
  have hdiv : ((oxtobyBlockA n).count false : ℝ) / ((oxtobyBlockA n).length : ℝ) +
      ((oxtobyBlockB n).count false : ℝ) / ((oxtobyBlockA n).length : ℝ) = 1 := by
    rw [← add_div, hsum, div_self hL_pos.ne']
  linarith

/-- Continuous indicator observable `1_{[false]}` on `oxtobySubshift`, evaluating to `1` when
`x.1 0 = false` and `0` otherwise. -/
def oxtobyZeroFalse : C(oxtobySubshift, ℝ) :=
  ⟨fun x ↦ if x.1 0 = false then (1 : ℝ) else 0,
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = false then (1 : ℝ) else 0)).comp
      ((continuous_apply 0).comp continuous_subtype_val)⟩

/-- Evaluation formula for `oxtobyZeroFalse`. -/
@[simp, grind =]
theorem oxtobyZeroFalse_apply (x : oxtobySubshift) :
    oxtobyZeroFalse x = if x.1 0 = false then (1 : ℝ) else 0 := rfl

private lemma coe_restrictShift_iterate_nat (X : Subshift Bool ℕ) (k : ℕ) (x : X) :
    (((X.restrictShift (1 : ℕ))^[k] x : X) : ℕ → Bool) = shift k x.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, ih, ← shift_add]

private lemma sum_oxtobyZeroFalse_eq_count_false (x : oxtobySubshift) (m : ℕ) :
    ∑ i ∈ Finset.range m, oxtobyZeroFalse ((oxtobySubshift.restrictShift (1 : ℕ))^[i] x) =
      ((prefixWord x.1 m).count false : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, prefixWord_succ, List.count_append, Nat.cast_add,
      oxtobyZeroFalse_apply, coe_restrictShift_iterate_nat, shift_apply, add_zero]
    cases x.1 m <;> simp

private lemma mem_invariantProbMeasures_of_tendsto_cesaroPushforward
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {ρ : ℕ → ProbabilityMeasure X} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun i ↦ Dynamics.cesaroPushforward T hT.measurable (ρ i) (m i)) atTop (𝓝 μ)) :
    μ ∈ Dynamics.invariantProbMeasures T := by
  rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq hT]
  intro g
  have ht1 : Tendsto (fun i ↦ ∫ x, g (T x) ∂(Dynamics.cesaroPushforward T hT.measurable (ρ i)
      (m i) : Measure X)) atTop (𝓝 (∫ x, g (T x) ∂(μ : Measure X))) := by
    let gT : X →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ g (T x), g.continuous.comp hT⟩
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gT).tendsto μ |>.comp hμ
  have ht2 : Tendsto (fun i ↦ ∫ x, g x ∂(Dynamics.cesaroPushforward T hT.measurable (ρ i)
      (m i) : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto μ |>.comp hμ
  have hdiff : Tendsto (fun i ↦
      ∫ x, g (T x) ∂(Dynamics.cesaroPushforward T hT.measurable (ρ i) (m i) : Measure X) -
      ∫ x, g x ∂(Dynamics.cesaroPushforward T hT.measurable (ρ i) (m i) : Measure X))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_const_nhds (x := (2 * ‖g‖ : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hm))
    refine (hm.eventually_ge_atTop 1).mono fun i hi ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := Dynamics.integral_cesaroPushforward hT.measurable (ρ i) hi
      (⟨fun x ↦ g (T x), g.continuous.comp hT⟩ : C(X, ℝ))
    have h2 := Dynamics.integral_cesaroPushforward hT.measurable (ρ i) hi g.toContinuousMap
    dsimp only [ContinuousMap.coe_mk, BoundedContinuousFunction.coe_toContinuousMap] at h1 h2
    rw [h1, h2, ← mul_sub]
    have htel : ∑ j ∈ Finset.range (m i), ∫ x, g (T (T^[j] x)) ∂(ρ i : Measure X) -
        ∑ j ∈ Finset.range (m i), ∫ x, g (T^[j] x) ∂(ρ i : Measure X) =
        ∫ x, g (T^[m i] x) ∂(ρ i : Measure X) - ∫ x, g x ∂(ρ i : Measure X) := by
      simp_rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one]
      rw [← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun j ↦ ∫ x, g (T^[j] x) ∂(ρ i : Measure X))]
      simp
    rw [htel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hbd1 : |∫ x, g (T^[m i] x) ∂(ρ i : Measure X)| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
        (ae_of_all (ρ i : Measure X) fun x ↦ g.norm_coe_le_norm (T^[m i] x))
    have hbd2 : |∫ x, g x ∂(ρ i : Measure X)| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
        (ae_of_all (ρ i : Measure X) fun x ↦ g.norm_coe_le_norm x)
    calc |∫ x, g (T^[m i] x) ∂(ρ i : Measure X) - ∫ x, g x ∂(ρ i : Measure X)|
        ≤ |∫ x, g (T^[m i] x) ∂(ρ i : Measure X)| + |∫ x, g x ∂(ρ i : Measure X)| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add hbd1 hbd2
      _ = 2 * ‖g‖ := by ring
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht1.sub ht2) hdiff)

/-- **Existence of two distinct invariant probability measures on `oxtobySubshift`**: weak-$*$
cluster points of Cesàro averages over level-`n` blocks `oxtobyBlockA n` and `oxtobyBlockB n` yield
two distinct `restrictShift 1`-invariant Borel probability measures on `oxtobySubshift`. -/
theorem exists_two_invariantProbMeasures_oxtobySubshift :
    ∃ μ₁ μ₂ : ProbabilityMeasure oxtobySubshift,
      μ₁ ∈ Dynamics.invariantProbMeasures (oxtobySubshift.restrictShift (1 : ℕ)) ∧
      μ₂ ∈ Dynamics.invariantProbMeasures (oxtobySubshift.restrictShift (1 : ℕ)) ∧
      μ₁ ≠ μ₂ := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let T : oxtobySubshift → oxtobySubshift := oxtobySubshift.restrictShift (1 : ℕ)
  have hT : Continuous T := oxtobySubshift.continuous_restrictShift (1 : ℕ)
  let L : ℕ → ℕ := fun n ↦ (oxtobyBlockA n).length
  let xA : oxtobySubshift := ⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩
  let xB : ℕ → oxtobySubshift := fun n ↦
    ⟨shift ((2 ^ (n + 3) - 1) * L n) oxtobySeq,
      oxtobySubshift.mapsTo _ oxtobySeq_mem_oxtobySubshift⟩
  let δA : ProbabilityMeasure oxtobySubshift :=
    ⟨Measure.dirac xA, Measure.dirac.isProbabilityMeasure⟩
  let δB : ℕ → ProbabilityMeasure oxtobySubshift := fun n ↦
    ⟨Measure.dirac (xB n), Measure.dirac.isProbabilityMeasure⟩
  let νA : ℕ → ProbabilityMeasure oxtobySubshift := fun n ↦
    Dynamics.cesaroPushforward T hT.measurable δA (L n)
  let νB : ℕ → ProbabilityMeasure oxtobySubshift := fun n ↦
    Dynamics.cesaroPushforward T hT.measurable (δB n) (L n)
  have hseq := Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
    (X := oxtobySubshift) Dynamics.isCompact_probabilityMeasure_univ
  obtain ⟨μ₁, -, φ₁, hφ₁_mono, hφ₁_tend⟩ := hseq.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun n ↦ Set.mem_univ (νA n))
  obtain ⟨μ₂, -, φ₂, hφ₂_mono, hφ₂_tend⟩ := hseq.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun n ↦ Set.mem_univ (νB n))
  have hL_tend : Tendsto L atTop atTop := strictMono_length_oxtobyBlockA.tendsto_atTop
  have hμ₁_inv : μ₁ ∈ Dynamics.invariantProbMeasures T :=
    mem_invariantProbMeasures_of_tendsto_cesaroPushforward hT
      (hL_tend.comp hφ₁_mono.tendsto_atTop) hφ₁_tend
  have hμ₂_inv : μ₂ ∈ Dynamics.invariantProbMeasures T :=
    mem_invariantProbMeasures_of_tendsto_cesaroPushforward hT
      (hL_tend.comp hφ₂_mono.tendsto_atTop) hφ₂_tend
  let g : oxtobySubshift →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact oxtobyZeroFalse
  have hint_dirac : ∀ (x : oxtobySubshift) (m : ℕ), 1 ≤ m →
      ∫ y, oxtobyZeroFalse y ∂(Dynamics.cesaroPushforward T hT.measurable
        (⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure oxtobySubshift)
        m : Measure oxtobySubshift) =
      ((prefixWord x.1 m).count false : ℝ) / (m : ℝ) := fun x m hm ↦ by
    let δ : ProbabilityMeasure oxtobySubshift :=
      ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
    change ∫ y, oxtobyZeroFalse y ∂(Dynamics.cesaroPushforward T hT.measurable δ m :
      Measure oxtobySubshift) = _
    rw [Dynamics.integral_cesaroPushforward hT.measurable δ hm oxtobyZeroFalse, inv_mul_eq_div]
    congr 1
    calc ∑ i ∈ Finset.range m, ∫ y, oxtobyZeroFalse (T^[i] y) ∂Measure.dirac x
        = ∑ i ∈ Finset.range m, oxtobyZeroFalse (T^[i] x) := Finset.sum_congr rfl fun i _ ↦
            integral_dirac' _ x (oxtobyZeroFalse.continuous.comp (hT.iterate i)).stronglyMeasurable
      _ = ((prefixWord x.1 m).count false : ℝ) := sum_oxtobyZeroFalse_eq_count_false x m
  have hνA_ge : ∀ n : ℕ, (3 / 4 : ℝ) ≤ ∫ y, g y ∂(νA n : Measure oxtobySubshift) := fun n ↦ by
    change (3 / 4 : ℝ) ≤ ∫ y, oxtobyZeroFalse y ∂(νA n : Measure oxtobySubshift)
    rw [hint_dirac xA (L n) (length_oxtobyBlockA_pos n)]
    simpa [xA, L, prefixWord_oxtobySeq_length] using density_false_oxtobyBlockA_ge n
  have hνB_le : ∀ n : ℕ, ∫ y, g y ∂(νB n : Measure oxtobySubshift) ≤ (1 / 4 : ℝ) := fun n ↦ by
    change ∫ y, oxtobyZeroFalse y ∂(νB n : Measure oxtobySubshift) ≤ (1 / 4 : ℝ)
    rw [hint_dirac (xB n) (L n) (length_oxtobyBlockA_pos n)]
    simpa [xB, L, prefixWord_shift_oxtobySeq_blockB] using density_false_oxtobyBlockB_le n
  have hμ₁_ge : (3 / 4 : ℝ) ≤ ∫ y, g y ∂(μ₁ : Measure oxtobySubshift) :=
    ge_of_tendsto'
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto μ₁
        |>.comp hφ₁_tend)
      (fun i ↦ hνA_ge (φ₁ i))
  have hμ₂_le : ∫ y, g y ∂(μ₂ : Measure oxtobySubshift) ≤ (1 / 4 : ℝ) :=
    le_of_tendsto'
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto μ₂
        |>.comp hφ₂_tend)
      (fun i ↦ hνB_le (φ₂ i))
  refine ⟨μ₁, μ₂, hμ₁_inv, hμ₂_inv, fun heq ↦ ?_⟩
  rw [heq] at hμ₁_ge
  linarith

/-- **Non-unique ergodicity of `oxtobySubshift`**: `oxtobySubshift.restrictShift (1 : ℕ)` is not
uniquely ergodic. -/
theorem not_isUniquelyErgodic_oxtobySubshift :
    ¬ MeasureTheory.IsUniquelyErgodic (oxtobySubshift.restrictShift (1 : ℕ)) := by
  intro hue
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne⟩ := exists_two_invariantProbMeasures_oxtobySubshift
  exact hne (ProbabilityMeasure.toMeasure_injective (hue.measure_eq hμ₁ μ₁.prop hμ₂ μ₂.prop))

private lemma count_false_prefixWord_shift_of_periodic {w : ℕ → Bool} {p : ℕ}
    (hw : ∀ i : ℕ, w (p + i) = w i) (s : ℕ) :
    (prefixWord (shift s w) p).count false = (prefixWord w p).count false := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : prefixWord (shift s w) (p + 1) = prefixWord (shift s w) p ++ [w (s + p)] := by
      rw [prefixWord_succ, shift_apply]
    have h2 : prefixWord (shift s w) (p + 1) = [w s] ++ prefixWord (shift (s + 1) w) p := by
      have hadd := prefixWord_add (shift s w) 1 p
      rw [add_comm 1 p] at hadd
      rw [hadd, ← shift_add]
      have h1w : prefixWord (shift s w) 1 = [w s] := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, prefixWord_succ, prefixWord_zero, List.nil_append,
          shift_apply, add_zero]
      rw [h1w]
    have hcnt := congrArg (List.count false) (h1.symm.trans h2)
    simp only [List.count_append] at hcnt
    have hwp : w (s + p) = w s := by rw [add_comm]; exact hw s
    rw [hwp] at hcnt
    omega

private lemma count_false_prefixWord_mul_of_periodic {w : ℕ → Bool} {p : ℕ}
    (hw : ∀ i : ℕ, w (p + i) = w i) (s m : ℕ) :
    (prefixWord (shift s w) (m * p)).count false = m * (prefixWord w p).count false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, prefixWord_add, List.count_append, ih, ← shift_add,
      count_false_prefixWord_shift_of_periodic hw (s + m * p)]
    ring

private lemma count_false_prefixWord_bounds_of_periodic {w : ℕ → Bool} {p : ℕ} (hp : 0 < p)
    (hw : ∀ i : ℕ, w (p + i) = w i) (s L : ℕ) :
    (L / p) * (prefixWord w p).count false ≤ (prefixWord (shift s w) L).count false ∧
      (prefixWord (shift s w) L).count false ≤ (L / p) * (prefixWord w p).count false + p := by
  have hdm : L = (L / p) * p + L % p := (Nat.div_add_mod' L p).symm
  have hmod : L % p < p := Nat.mod_lt L hp
  have hsplit : (prefixWord (shift s w) L).count false =
      (L / p) * (prefixWord w p).count false +
        (prefixWord (shift (s + (L / p) * p) w) (L % p)).count false := by
    conv_lhs => rw [hdm]
    rw [prefixWord_add, List.count_append, count_false_prefixWord_mul_of_periodic hw s (L / p),
      ← shift_add]
  have hrem_le : (prefixWord (shift (s + (L / p) * p) w) (L % p)).count false ≤ L % p := by
    simpa [length_prefixWord] using
      List.count_le_length (a := false) (l := prefixWord (shift (s + (L / p) * p) w) (L % p))
  omega

/-- **Aperiodicity of `oxtobySubshift`**: no configuration in `oxtobySubshift` is periodic under
`shift (1 : ℕ)` with any positive period `p > 0`. -/
theorem aperiodic_oxtobySubshift :
    ∀ x ∈ oxtobySubshift, ∀ p : ℕ, 0 < p → ¬ Function.IsPeriodicPt (shift (1 : ℕ)) p x := by
  intro x hx p hp hper
  let T : oxtobySubshift → oxtobySubshift := oxtobySubshift.restrictShift (1 : ℕ)
  let x₀ : oxtobySubshift := ⟨x, hx⟩
  have hx₀_per : T^[p] x₀ = x₀ := by
    apply Subtype.ext
    rw [coe_restrictShift_iterate_nat, ← shift_one_iterate]
    exact hper
  let O : Set oxtobySubshift := Set.range fun k : Fin p ↦ T^[k.1] x₀
  have hO_ne : O.Nonempty := ⟨x₀, ⟨⟨0, hp⟩, rfl⟩⟩
  have hO_cl : IsClosed O := (Set.finite_range _).isClosed
  have hO_inv : Set.MapsTo T O O := by
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    rw [← Function.iterate_succ_apply' T k x₀, Nat.succ_eq_add_one]
    by_cases hkp : k + 1 < p
    · exact ⟨⟨k + 1, hkp⟩, rfl⟩
    · have hk_eq : k + 1 = p := by omega
      rw [hk_eq, hx₀_per]
      exact ⟨⟨0, hp⟩, rfl⟩
  have hO_univ : O = Set.univ :=
    isMinimalSubset_oxtobySubshift.eq_of_subset (subset_univ O) hO_ne hO_cl hO_inv
  have hseq_mem : (⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩ : oxtobySubshift) ∈ O := by
    rw [hO_univ]; exact mem_univ _
  rcases hseq_mem with ⟨k, hk⟩
  have hseq_per_sub : T^[p] ⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩ =
      ⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩ := by
    rw [← hk, ← Function.iterate_add_apply, add_comm p k.1, Function.iterate_add_apply, hx₀_per]
  have hseq_per : ∀ i : ℕ, oxtobySeq (p + i) = oxtobySeq i := fun i ↦ by
    have hval := congrArg Subtype.val hseq_per_sub
    rw [coe_restrictShift_iterate_nat] at hval
    exact congrFun hval i
  let n : ℕ := 2 * p + 1
  let L : ℕ := (oxtobyBlockA n).length
  have hL_gt : 2 * p < L := by
    have hlt := lt_length_oxtobyBlockA n
    dsimp only [n, L] at *
    omega
  have hA_ub := (count_false_prefixWord_bounds_of_periodic hp hseq_per 0 L).2
  have hB_lb := (count_false_prefixWord_bounds_of_periodic hp hseq_per
    ((2 ^ (n + 3) - 1) * L) L).1
  rw [shift_zero, prefixWord_oxtobySeq_length] at hA_ub
  rw [prefixWord_shift_oxtobySeq_blockB] at hB_lb
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (length_oxtobyBlockA_pos n)
  have hA_lb_real : (3 / 4 : ℝ) * (L : ℝ) ≤ ((oxtobyBlockA n).count false : ℝ) := by
    have h := density_false_oxtobyBlockA_ge n
    exact (le_div_iff₀ hL_pos).mp h
  have hB_ub_real : ((oxtobyBlockB n).count false : ℝ) ≤ (1 / 4 : ℝ) * (L : ℝ) := by
    have h := density_false_oxtobyBlockB_le n
    rw [length_oxtobyBlockB] at h
    exact (div_le_iff₀ hL_pos).mp h
  have hA_ub_real : ((oxtobyBlockA n).count false : ℝ) ≤
      ((L / p : ℕ) : ℝ) * ((prefixWord oxtobySeq p).count false : ℝ) + (p : ℝ) := by
    exact_mod_cast hA_ub
  have hB_lb_real : ((L / p : ℕ) : ℝ) * ((prefixWord oxtobySeq p).count false : ℝ) ≤
      ((oxtobyBlockB n).count false : ℝ) := by
    exact_mod_cast hB_lb
  have hL_gt_real : (2 : ℝ) * (p : ℝ) < (L : ℝ) := by exact_mod_cast hL_gt
  linarith

/-- **Infiniteness of `oxtobySubshift`**: since `oxtobySubshift` is nonempty and aperiodic, the
forward orbit of `oxtobySeq` is injective, so `oxtobySubshift` is infinite. -/
instance infinite_oxtobySubshift : Infinite oxtobySubshift := by
  let T : oxtobySubshift → oxtobySubshift := oxtobySubshift.restrictShift (1 : ℕ)
  let x₀ : oxtobySubshift := ⟨oxtobySeq, oxtobySeq_mem_oxtobySubshift⟩
  refine Infinite.of_injective (fun k : ℕ ↦ T^[k] x₀) ?_
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hba : (b - a) + a = b := Nat.sub_add_cancel hlt.le
    rw [← hba, Function.iterate_add_apply] at hab
    have hper : Function.IsPeriodicPt (shift (1 : ℕ)) (b - a) (T^[a] x₀).1 := by
      change (shift (1 : ℕ))^[b - a] (T^[a] x₀).1 = (T^[a] x₀).1
      rw [shift_one_iterate, ← coe_restrictShift_iterate_nat oxtobySubshift (b - a) (T^[a] x₀)]
      exact congrArg Subtype.val hab.symm
    exact aperiodic_oxtobySubshift (T^[a] x₀).1 (T^[a] x₀).2 (b - a) (Nat.sub_pos_of_lt hlt) hper
  · rfl
  · exfalso
    have hab' : (a - b) + b = a := Nat.sub_add_cancel hgt.le
    rw [← hab', Function.iterate_add_apply] at hab
    have hper : Function.IsPeriodicPt (shift (1 : ℕ)) (a - b) (T^[b] x₀).1 := by
      change (shift (1 : ℕ))^[a - b] (T^[b] x₀).1 = (T^[b] x₀).1
      rw [shift_one_iterate, ← coe_restrictShift_iterate_nat oxtobySubshift (a - b) (T^[b] x₀)]
      exact congrArg Subtype.val hab
    exact aperiodic_oxtobySubshift (T^[b] x₀).1 (T^[b] x₀).2 (a - b) (Nat.sub_pos_of_lt hgt) hper

end NonUniqueErgodicityAndAperiodicity

end SymbolicDynamics.FullShift
