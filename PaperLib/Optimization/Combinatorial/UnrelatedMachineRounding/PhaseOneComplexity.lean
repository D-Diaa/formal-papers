/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseOne

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Bit-Length Bounds and Multi-Tape Polynomial Time for Phase 1

This module proves polynomial bit-length bounds and deterministic multi-tape Turing machine
polynomial-time computability for Phase 1 (`phase1Run` and `phase1Support`) of the
Lenstra–Shmoys–Tardos (1990) LP rounding algorithm under standard Lean axioms.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Run_denom_bound`: intermediate common
  denominator bound `D_t ≤ 2 ^ (n * m * L) * B_p ^ (t * (n * m + 1))` for every step `t`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Run_enc_length_bound`: polynomial binary
  encoding-length bound on every intermediate Phase 1 state `(N^{(t)}, D_t)` for `t ≤ n * m`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Support_computableInPolyTime`:
  deterministic multi-tape polynomial-time certificate for `phase1Support`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Support_instance_poly`:
  projection-composed polynomial-time certificate directly on `RationalRoundingInstance`.

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open Turing.MultiTapeTM ComputableInPolyTime

section Phase1BitBounds

open scoped RationalRoundingInstance Phase1State

private theorem natAbs_num_le_two_pow_of_encList2 {M : List (List ℚ)} {L : ℕ}
    (hM : (encList (encList encRat) M).length ≤ L) (i j : ℕ) :
    let q := (M.getD i []).getD j 0
    q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L := by
  dsimp only
  by_cases hi : i < M.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hrow : (encList encRat M[i]).length ≤ L :=
      (SizedListEncoding.length_elem_le (encA := encList encRat) M _
        (List.getElem_mem hi)).trans hM
    by_cases hj : j < M[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hq : (encRat M[i][j]).length ≤ L :=
        (SizedListEncoding.length_elem_le (encA := encRat) M[i] _
          (List.getElem_mem hj)).trans hrow
      exact ⟨(natAbs_num_lt_two_pow_length_encRat _).le.trans
          (Nat.pow_le_pow_right (by omega) hq),
        (den_lt_two_pow_length_encRat _).le.trans (Nat.pow_le_pow_right (by omega) hq)⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      simp [Nat.one_le_two_pow]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    simp [Nat.one_le_two_pow]

private theorem constraintRatTable_bounds {n m : ℕ} {proc : List (List ℚ)}
    {E : List (ℕ × ℕ)} {L : ℕ}
    (hproc : (encList (encList encRat) proc).length ≤ L)
    (i : Fin (constraintRatTable n m proc E).numRows)
    (r : Fin (constraintRatTable n m proc E).numCols) :
    ((constraintRatTable n m proc E).toMatrix i r).num.natAbs ≤ 2 ^ L ∧
    ((constraintRatTable n m proc E).toMatrix i r).den ≤ 2 ^ L := by
  have hi_lt : i.val < n + m := by simpa using i.isLt
  have hr_lt : r.val < E.length := by simpa using r.isLt
  by_cases hi : i.val < n
  · have heq := constraintRatTable_toMatrix_inl (m := m) (proc := proc) ⟨i.val, hi⟩ ⟨r.val, hr_lt⟩
    change ((constraintRatTable n m proc E).toMatrix ⟨i.val, _⟩ ⟨r.val, _⟩).num.natAbs ≤ _ ∧ _
    rw [heq]
    split_ifs <;> simp [Nat.one_le_two_pow]
  · have hj : i.val - n < m := by omega
    have hsplit : n + (i.val - n) = i.val := by omega
    have heq :=
      constraintRatTable_toMatrix_inr (n := n) (proc := proc) ⟨i.val - n, hj⟩ ⟨r.val, hr_lt⟩
    have heq' : (constraintRatTable n m proc E).toMatrix i r =
        if E[r.val].2 == i.val - n then
          (proc.getD E[r.val].1 []).getD (i.val - n) 0
        else 0 := by
      convert heq using 2; ext; simp [hsplit]
    rw [heq']
    split_ifs
    · exact natAbs_num_le_two_pow_of_encList2 hproc E[r.val].1 (i.val - n)
    · simp [Nat.one_le_two_pow]

private theorem stageEntryBound_mono_cols_and_entry {r c₁ c₂ B₁ B₂ : ℕ}
    (hc : c₁ ≤ c₂) (hB : B₁ ≤ B₂) :
    Cslib.LinearAlgebra.stageEntryBound r c₁ B₁ ≤
      Cslib.LinearAlgebra.stageEntryBound r c₂ B₂ := by
  have h1 : Cslib.LinearAlgebra.stageEntryBound r c₁ B₁ ≤
      Cslib.LinearAlgebra.stageEntryBound r c₂ B₁ :=
    Cslib.LinearAlgebra.stageEntryBound_mono_left hc
  refine h1.trans ?_
  simp only [Cslib.LinearAlgebra.stageEntryBound]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hB 1) _)

private theorem rationalElim_entry_bounds_uniform (n m : ℕ) (proc : List (List ℚ))
    (E : List (ℕ × ℕ)) {L : ℕ}
    (hE : E.length ≤ n * m)
    (hproc : (encList (encList encRat) proc).length ≤ L) :
    let B := Cslib.LinearAlgebra.stageEntryBound (n + m) (n * m) (2 ^ ((n * m + 1) * L))
    ∀ v ∈ Cslib.LinearAlgebra.ratKernelBasis (constraintRatTable n m proc E),
      ∀ q ∈ v, q.num.natAbs ≤ B ∧ q.den ≤ B := by
  intro B v hv q hq
  let M := constraintRatTable n m proc E
  have hM : ∀ i : Fin M.numRows, ∀ r : Fin M.numCols,
      (M.toMatrix i r).num.natAbs ≤ 2 ^ L ∧ (M.toMatrix i r).den ≤ 2 ^ L :=
    fun i r ↦ constraintRatTable_bounds hproc i r
  have hbd := (Cslib.LinearAlgebra.rationalElim_entry_bounds M hM).2 v hv q hq
  have hmono : Cslib.LinearAlgebra.stageEntryBound M.numRows M.numCols
      (2 ^ ((M.numCols + 1) * L)) ≤ B := by
    refine stageEntryBound_mono_cols_and_entry (by simpa [M] using hE) ?_
    refine Nat.pow_le_pow_right (by omega) ?_
    have hcols : M.numCols ≤ n * m := by simpa [M] using hE
    exact Nat.mul_le_mul_right L (Nat.add_le_add_right hcols 1)
  exact ⟨hbd.1.trans hmono, hbd.2.trans hmono⟩

private def Phase1SizeInv (n m L : ℕ) (t : ℕ) (st : Phase1State) : Prop :=
  let Bp := Cslib.LinearAlgebra.stageEntryBound (n + m) (n * m) (2 ^ ((n * m + 1) * L))
  st.numTable.length = n ∧
  (∀ row ∈ st.numTable, row.length = m) ∧
  st.denom ≤ 2 ^ (n * m * L) * Bp ^ (t * (n * m + 1)) ∧
  ∀ row ∈ st.numTable, ∀ a ∈ row, a ≤ 2 ^ ((n * m + 1) * L) * (2 * Bp ^ (n * m + 1)) ^ t

private theorem phase1SizeInv_init {n m L : ℕ} {x : List (List ℚ)}
    (hx : (encList (encList encRat) x).length ≤ L) :
    Phase1SizeInv n m L 0 (initPhase1 n m x) := by
  obtain ⟨hrows, hcols, hd, ha⟩ :=
    initPhase1_size_bounds (n := n) (m := m) (B := 2 ^ L) fun i _ j _ ↦
      natAbs_num_le_two_pow_of_encList2 hx i j
  refine ⟨hrows, hcols, ?_, fun row hrow a ha_mem ↦ ?_⟩
  · simpa only [zero_mul, pow_zero, mul_one, ← pow_mul, Nat.mul_comm L] using hd
  · simpa only [pow_zero, mul_one, ← pow_mul, Nat.mul_comm L] using ha row hrow a ha_mem

private theorem phase1SizeInv_step {n m L t : ℕ} {proc : List (List ℚ)} {st : Phase1State}
    (hproc : (encList (encList encRat) proc).length ≤ L) (hinv : Phase1SizeInv n m L t st) :
    Phase1SizeInv n m L (t + 1) (phase1Step n m proc st) := by
  obtain ⟨hrows, hcols, hd, ha⟩ := phase1Step_size_bounds
    (Cslib.LinearAlgebra.one_le_stageEntryBound (n + m) (n * m) (2 ^ ((n * m + 1) * L)))
    (fun E hE ↦ rationalElim_entry_bounds_uniform n m proc E hE hproc)
    hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
  refine ⟨hrows, hcols, hd.trans_eq ?_, fun row hrow a ha_mem ↦ (ha row hrow a ha_mem).trans_eq ?_⟩
  · rw [mul_assoc, ← pow_add, ← Nat.succ_mul]
  · rw [mul_assoc, ← pow_succ]

private theorem phase1SizeInv_iter (inst : RationalRoundingInstance) (t : ℕ) :
    Phase1SizeInv inst.numJobs inst.numMachines (RationalRoundingInstance.enc inst).length t
      ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
        (initPhase1 inst.numJobs inst.numMachines inst.assignment)) := by
  induction t with
  | zero => exact phase1SizeInv_init (RationalRoundingInstance.enc_assignment_length_le inst)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact phase1SizeInv_step (RationalRoundingInstance.enc_procTimes_length_le inst) ih

private def phase1StateEncBound (n m L : ℕ) : ℕ :=
  let sBp := (min (n + m) (n * m) + 1) *
    ((min (n + m) (n * m) + 1) + ((n * m + 1) * L + 2)) + 2
  let K1 := n * m * L + 1 + (n * m * (n * m + 1) * sBp + 1) + 1
  let K2 := (n * m + 1) * L + 1 + (n * m * (1 + (n * m + 1) * sBp + 2) + 1) + 1
  2 * (n * (2 * (m * (2 * K2 + 1)) + 1)) + 1 + K1

private theorem length_encPhase1State_le {n m K1 K2 : ℕ} {st : Phase1State}
    (hrows : st.numTable.length = n)
    (hcols : ∀ r ∈ st.numTable, r.length = m)
    (hd : st.denom.size ≤ K1)
    (ha : ∀ r ∈ st.numTable, ∀ a ∈ r, a.size ≤ K2) :
    (Phase1State.enc st).length ≤
      2 * (n * (2 * (m * (2 * K2 + 1)) + 1)) + 1 + K1 := by
  have ha_len : ∀ r ∈ st.numTable,
      (encList encNat r).length ≤ m * (2 * K2 + 1) := by
    intro r hr
    refine (length_encList_le encNat r (b := K2) fun a ha_mem ↦ ?_).trans ?_
    · simpa only [encNat_apply, Nat.size_eq_bits_len] using ha r hr a ha_mem
    · rw [hcols r hr]
  have ht_len : (encList (encList encNat) st.numTable).length ≤
      n * (2 * (m * (2 * K2 + 1)) + 1) := by
    refine (length_encList_le (encList encNat) st.numTable ha_len).trans ?_
    rw [hrows]
  rw [Phase1State.enc_apply, length_encPair]
  simp only [encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem phase1SizeInv_enc_length_le {n m L t : ℕ} {st : Phase1State}
    (ht : t ≤ n * m) (hinv : Phase1SizeInv n m L t st) :
    (Phase1State.enc st).length ≤ phase1StateEncBound n m L := by
  set Bp := Cslib.LinearAlgebra.stageEntryBound (n + m) (n * m) (2 ^ ((n * m + 1) * L))
  have hBp_size : Bp.size ≤ (min (n + m) (n * m) + 1) *
      ((min (n + m) (n * m) + 1) + ((n * m + 1) * L + 2)) + 2 := by
    have hs := Cslib.LinearAlgebra.size_stageEntryBound_le (n + m) (n * m) (2 ^ ((n * m + 1) * L))
    have h1 : (min (n + m) (n * m) + 1).size ≤ min (n + m) (n * m) + 1 := Nat.size_le_self _
    have h2 : (2 ^ ((n * m + 1) * L) + 1).size ≤ (n * m + 1) * L + 2 := by
      refine Nat.size_le.mpr ?_
      have : 1 ≤ 2 ^ ((n * m + 1) * L) := Nat.one_le_two_pow
      rw [pow_add]; omega
    exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)) 2)
  set sBp := (min (n + m) (n * m) + 1) *
    ((min (n + m) (n * m) + 1) + ((n * m + 1) * L + 2)) + 2
  have hd_size : st.denom.size ≤ n * m * L + 1 + (n * m * (n * m + 1) * sBp + 1) + 1 := by
    have h1 : st.denom.size ≤ (2 ^ (n * m * L) * Bp ^ (t * (n * m + 1))).size :=
      Nat.size_le_size hinv.2.2.1
    have h2 : (2 ^ (n * m * L) * Bp ^ (t * (n * m + 1))).size ≤
        (2 ^ (n * m * L)).size + (Bp ^ (t * (n * m + 1))).size := Nat.size_mul_le _ _
    have h3 : (2 ^ (n * m * L)).size ≤ n * m * L + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    have h4 : (Bp ^ (t * (n * m + 1))).size ≤ t * (n * m + 1) * Bp.size + 1 :=
      Nat.size_pow_le Bp (t * (n * m + 1))
    have h5 : t * (n * m + 1) * Bp.size ≤ n * m * (n * m + 1) * sBp :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hBp_size
    omega
  have ha_size : ∀ r ∈ st.numTable, ∀ a ∈ r,
      a.size ≤ (n * m + 1) * L + 1 + (n * m * (1 + (n * m + 1) * sBp + 2) + 1) + 1 := by
    intro r hr a ha
    have h1 : a.size ≤ (2 ^ ((n * m + 1) * L) * (2 * Bp ^ (n * m + 1)) ^ t).size :=
      Nat.size_le_size (hinv.2.2.2 r hr a ha)
    have h2 : (2 ^ ((n * m + 1) * L) * (2 * Bp ^ (n * m + 1)) ^ t).size ≤
        (2 ^ ((n * m + 1) * L)).size + ((2 * Bp ^ (n * m + 1)) ^ t).size :=
      Nat.size_mul_le _ _
    have h3 : (2 ^ ((n * m + 1) * L)).size ≤ (n * m + 1) * L + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    have h4 : ((2 * Bp ^ (n * m + 1)) ^ t).size ≤ t * (2 * Bp ^ (n * m + 1)).size + 1 :=
      Nat.size_pow_le _ t
    have h5 : (2 * Bp ^ (n * m + 1)).size ≤ (2 : ℕ).size + (Bp ^ (n * m + 1)).size :=
      Nat.size_mul_le _ _
    have h6 : (Bp ^ (n * m + 1)).size ≤ (n * m + 1) * Bp.size + 1 :=
      Nat.size_pow_le Bp (n * m + 1)
    have h2s : (2 : ℕ).size = 2 := by decide
    have h7 : (2 * Bp ^ (n * m + 1)).size ≤ 1 + (n * m + 1) * sBp + 2 := by
      have := Nat.mul_le_mul_left (n * m + 1) hBp_size
      omega
    have h8 : t * (2 * Bp ^ (n * m + 1)).size ≤ n * m * (1 + (n * m + 1) * sBp + 2) :=
      Nat.mul_le_mul ht h7
    omega
  exact length_encPhase1State_le hinv.1 hinv.2.1 hd_size ha_size

/-- **Polynomial denominator bound for Phase 1**:
for every step `t : ℕ`, `D_t ≤ 2 ^ (n * m * L) * B_p ^ (t * (n * m + 1))`, where
`L = (RationalRoundingInstance.enc inst).length` and `B_p` is the Bareiss–Jordan entry bound. -/
theorem phase1Run_denom_bound (inst : RationalRoundingInstance) (t : ℕ) :
    let L := (RationalRoundingInstance.enc inst).length
    let Bp := Cslib.LinearAlgebra.stageEntryBound
      (inst.numJobs + inst.numMachines) (inst.numJobs * inst.numMachines)
      (2 ^ ((inst.numJobs * inst.numMachines + 1) * L))
    let st := (phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
      (initPhase1 inst.numJobs inst.numMachines inst.assignment)
    st.denom ≤ 2 ^ (inst.numJobs * inst.numMachines * L) *
      Bp ^ (t * (inst.numJobs * inst.numMachines + 1)) :=
  (phase1SizeInv_iter inst t).2.2.1

/-- **Polynomial encoding-length bound for Phase 1 states**:
there exist constants `c, d : ℕ` such that for every instance `inst` and every iterate
`t ≤ inst.numJobs * inst.numMachines`, the binary encoding length of the `t`-th Phase 1 state is at
most `c * ((RationalRoundingInstance.enc inst).length + 1) ^ d`. -/
theorem phase1Run_enc_length_bound :
    ∃ c d : ℕ, ∀ (inst : RationalRoundingInstance) (t : ℕ),
      t ≤ inst.numJobs * inst.numMachines →
      (Phase1State.enc ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
        (initPhase1 inst.numJobs inst.numMachines inst.assignment))).length ≤
        c * ((RationalRoundingInstance.enc inst).length + 1) ^ d := by
  have hpoly : PolyBounded (fun inst : RationalRoundingInstance ↦
        (RationalRoundingInstance.enc inst).length)
      (fun inst ↦ phase1StateEncBound inst.numJobs inst.numMachines
        (RationalRoundingInstance.enc inst).length) := by
    have hn : ∀ inst : RationalRoundingInstance,
        inst.numJobs ≤ (RationalRoundingInstance.enc inst).length := fun inst ↦ by
      simpa [encUnary_apply] using RationalRoundingInstance.enc_numJobs_length_le inst
    have hm : ∀ inst : RationalRoundingInstance,
        inst.numMachines ≤ (RationalRoundingInstance.enc inst).length := fun inst ↦ by
      simpa [encUnary_apply] using RationalRoundingInstance.enc_numMachines_length_le inst
    dsimp only [phase1StateEncBound]
    growth_poly
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  exact ⟨c, d, fun inst t ht ↦
    (phase1SizeInv_enc_length_le ht (phase1SizeInv_iter inst t)).trans (hcd inst)⟩

end Phase1BitBounds

section Phase1PolyTime

open scoped RationalRoundingInstance Phase1State Cslib.LinearAlgebra.RatTable

attribute [local irreducible] encUnary encBool encNat encIntBin encRat
  RationalRoundingInstance.enc Phase1State.enc Cslib.LinearAlgebra.RatTable.enc

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encIn encOut) (h : ∀ a, f a = g a) :
    ComputableInPolyTime f encIn encOut := by
  have hfg : f = g := funext h
  rwa [hfg]

private theorem filterWithPair {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime test (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).filter fun a ↦ test (x, a))
      encIn (encList encA) :=
  filterWithInput (test := fun x a ↦ test (x, a)) hlist htest

private theorem findWithPair {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime test (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).find? fun a ↦ test (x, a))
      encIn (encOption encA) :=
  findWithInput (test := fun x a ↦ test (x, a)) hlist htest

private theorem optionElimWithPair {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime (fun a ↦ (value a).elim (fallback a) fun b ↦ body (a, b))
      encA encC :=
  optionElimWithInput (body := fun a b ↦ body (a, b)) hvalue hfallback hbody

private theorem mapWithPair {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x ↦ (list x).map fun a ↦ f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a ↦ f (x, a)) hlist hf

@[local fun_prop]
private theorem binary_pos' {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (0 < f a)) encIn encBool :=
  binary_pos.comp hf

@[local fun_prop]
private theorem rowDenomProd_poly {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ Cslib.LinearAlgebra.rowDenomProd (r a)) encIn encNat := by
  have hbase : ComputableInPolyTime Cslib.LinearAlgebra.rowDenomProd (encList encRat) encNat := by
    unfold Cslib.LinearAlgebra.rowDenomProd
    refine (foldlWith_spec (encP := encBool) (encA := encRat) (encB := encNat)
      (par := fun _ ↦ false) (list := fun row ↦ row) (init := fun _ ↦ 1)
      (step := fun _ acc q ↦ acc * q.den)
      (.const false) .id' (.const 1) ?_
      (fun _ consumed acc ↦ acc ≤ 2 ^ (encList encRat consumed).length)
      (fun _ ↦ Nat.one_le_two_pow)
      (fun _ consumed state value _ hinv ↦ ?_)
      (size := fun row ↦ (encList encRat row).length + 1)
      (PolyBounded.self.add (.const 1))
      (fun row consumed state hpre hinv ↦ ?_)).1
    · exact binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _))
    · have hval : value.den ≤ 2 ^ (encRat value).length :=
        (den_lt_two_pow_length_encRat value).le
      have hlen : (encList encRat (consumed ++ [value])).length =
          (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
          2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow)
    · have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hlt : state < 2 ^ ((encList encRat row).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList encRat row).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize
  exact hbase.comp hr

@[local fun_prop]
private theorem clearRow_poly {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ Cslib.LinearAlgebra.clearRow (r a))
      encIn (encList encIntBin) := by
  have hbase : ComputableInPolyTime Cslib.LinearAlgebra.clearRow
      (encList encRat) (encList encIntBin) := by
    unfold Cslib.LinearAlgebra.clearRow
    have hdiv : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦ Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den)
        (encPair (encList encRat) encRat) encNat :=
      binary_div' (rowDenomProd_poly (fst (encList encRat) encRat)) (rat_den.comp (snd _ _))
    have hcast : ComputableInPolyTime Int.ofNat encNat encIntBin := intBin_natCast
    have hmul : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦
          p.2.num * Int.ofNat (Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den))
        (encPair (encList encRat) encRat) encIntBin :=
      intBin_mul' (rat_num.comp (snd _ _)) (hcast.comp hdiv)
    exact mapWithInput .id' hmul
  exact hbase.comp hr

@[local fun_prop]
private theorem initPhase1_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) ↦ initPhase1 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat)))
      Phase1State.enc := by
  let encIn := encPair (encPair encUnary encUnary) (encList (encList encRat))
  have hentries : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) ↦ (List.range p.1.1).flatMap fun i ↦
        (List.range p.1.2).map fun j ↦ (p.2.getD i []).getD j 0)
      encIn (encList encRat) := by fun_prop
  have hd0 := rowDenomProd_poly hentries
  have hnum0 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) ↦ (List.range p.1.1).map fun i ↦
        (List.range p.1.2).map fun j ↦
          let q := (p.2.getD i []).getD j 0
          q.num.toNat * (Cslib.LinearAlgebra.rowDenomProd
            ((List.range p.1.1).flatMap fun i ↦
              (List.range p.1.2).map fun j ↦ (p.2.getD i []).getD j 0) / q.den))
      encIn (encList (encList encNat)) := by
    refine mapWithInput (range.comp ((fst encUnary encUnary).comp (fst _ _))) ?_
    refine mapWithInput
      (range.comp (((snd encUnary encUnary).comp (fst _ _)).comp (fst encIn encUnary))) ?_
    have hq : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ ↦
          (s.1.1.2.getD s.1.2 []).getD s.2 0)
        (encPair (encPair encIn encUnary) encUnary) encRat :=
      listGetDWithInput
        (listGetDWithInput ((snd _ _).comp ((fst encIn encUnary).comp (fst _ encUnary)))
          ((snd encIn encUnary).comp (fst _ encUnary)) [])
        (snd _ encUnary) 0
    exact binary_mul' (intBin_toNat.comp (rat_num.comp hq))
      (binary_div' (hd0.comp ((fst encIn encUnary).comp (fst _ encUnary))) (rat_den.comp hq))
  exact Phase1State.enc_mk_polyTime hnum0 hd0

@[local fun_prop]
private theorem supportList_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) ↦ supportList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encNat)))
      (encList (encPair encUnary encUnary)) := by
  change ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (List ℕ) ↦
      ((List.range p.1.1).flatMap fun i ↦ (List.range p.1.2).map fun j ↦ (i, j)).filter
        fun q ↦ decide (0 < (p.2.getD q.1 []).getD q.2 0)) _ _
  fun_prop

@[local fun_prop]
private theorem constraintRatTable_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (ℕ × ℕ) ↦
        constraintRatTable p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat)))
        (encList (encPair encUnary encUnary)))
      Cslib.LinearAlgebra.RatTable.enc := by
  let encDim := encPair encUnary encUnary
  let encInst := encPair encDim (encList (encList encRat))
  let encIn := encPair encInst (encList encDim)
  have hjob : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (ℕ × ℕ) ↦
        (List.range p.1.1.1).map fun i ↦
          p.2.map fun e ↦ if e.1 == i then (1 : ℚ) else 0)
      encIn (encList (encList encRat)) := by
    refine mapWithInput (range.comp ((fst encUnary encUnary).comp ((fst _ _).comp (fst _ _)))) ?_
    refine mapWithInput ((snd encInst (encList encDim)).comp (fst encIn encUnary)) ?_
    exact ite'
      (unary_beq ((fst encUnary encUnary).comp (snd _ encDim))
        ((snd encIn encUnary).comp (fst _ encDim)))
      (.const 1) (.const 0)
  have hmach : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (ℕ × ℕ) ↦
        (List.range p.1.1.2).map fun j ↦
          p.2.map fun e ↦ if e.2 == j then (p.1.2.getD e.1 []).getD j 0 else 0)
      encIn (encList (encList encRat)) := by
    refine mapWithInput (range.comp ((snd encUnary encUnary).comp ((fst _ _).comp (fst _ _)))) ?_
    refine mapWithInput ((snd encInst (encList encDim)).comp (fst encIn encUnary)) ?_
    have hcond := unary_beq ((snd encUnary encUnary).comp (snd _ encDim))
      ((snd encIn encUnary).comp (fst _ encDim))
    have hentry : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List (List ℚ)) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) ↦
          (q.1.1.1.2.getD q.2.1 []).getD q.1.2 0)
        (encPair (encPair encIn encUnary) encDim) encRat :=
      listGetDWithInput
        (listGetDWithInput
          ((snd encDim (encList (encList encRat))).comp
            ((fst encInst (encList encDim)).comp
              ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encDim))))
          ((fst encUnary encUnary).comp (snd (encPair encIn encUnary) encDim)) [])
        ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encDim)) 0
    exact ite' hcond hentry (.const 0)
  have hrows : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (ℕ × ℕ) ↦
        ((List.range p.1.1.1).map fun i ↦
          p.2.map fun e ↦ if e.1 == i then (1 : ℚ) else 0) ++
        ((List.range p.1.1.2).map fun j ↦
          p.2.map fun e ↦ if e.2 == j then (p.1.2.getD e.1 []).getD j 0 else 0))
      encIn (encList (encList encRat)) :=
    (listAppend (encList encRat)).comp (hjob.prod hmach)
  exact Cslib.LinearAlgebra.RatTable.enc_mk_polyTime
    (unary_add.comp ((fst encDim (encList (encList encRat))).comp (fst encInst (encList encDim))))
    ((length_list encDim).comp (snd encInst (encList encDim)))
    hrows

private def phase1RStar (E : List (ℕ × ℕ)) (numTable : List (List ℕ))
    (dInt : List ℤ) (r0 : ℕ) (negIdxs : List ℕ) : ℕ :=
  negIdxs.foldl (fun best r ↦
    let eBest := E.getD best (0, 0)
    let eCur := E.getD r (0, 0)
    let nBest := (numTable.getD eBest.1 []).getD eBest.2 0
    let nCur := (numTable.getD eCur.1 []).getD eCur.2 0
    let qBest := (-dInt.getD best 0).toNat
    let qCur := (-dInt.getD r 0).toNat
    if decide (nCur * qBest < nBest * qCur) then r else best) r0

private theorem phase1RStar_poly :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × (ℕ × List ℕ) ↦
        phase1RStar p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encList (encPair encUnary encUnary)) (encList (encList encNat)))
        (encList encIntBin)) (encPair encUnary (encList encUnary)))
      encUnary := by
  unfold phase1RStar
  let encE := encList (encPair encUnary encUnary)
  let encTbl := encList (encList encNat)
  let encD := encList encIntBin
  let encPar := encPair (encPair encE encTbl) encD
  let encCtx := encPair encPar (encPair encUnary (encList encUnary))
  let encStep := encPair (encPair encPar encUnary) encUnary
  have hpar : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.1.1)
      encStep encPar := (fst encPar encUnary).comp (fst _ encUnary)
  have hE : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.1.1.1.1)
      encStep encE := (fst encE encTbl).comp ((fst _ encD).comp hpar)
  have hTbl : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.1.1.1.2)
      encStep encTbl := (snd encE encTbl).comp ((fst _ encD).comp hpar)
  have hD : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.1.1.2)
      encStep encD := (snd _ encD).comp hpar
  have hbestIdx : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.1.2)
      encStep encUnary := (snd encPar encUnary).comp (fst _ encUnary)
  have hrIdx : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦ q.2)
      encStep encUnary := snd _ encUnary
  have heBest := listGetDWithInput hE hbestIdx (0, 0)
  have heCur := listGetDWithInput hE hrIdx (0, 0)
  have hnBest := listGetDWithInput
    (listGetDWithInput hTbl ((fst encUnary encUnary).comp heBest) [])
    ((snd encUnary encUnary).comp heBest) 0
  have hnCur := listGetDWithInput
    (listGetDWithInput hTbl ((fst encUnary encUnary).comp heCur) [])
    ((snd encUnary encUnary).comp heCur) 0
  have hqBest := intBin_toNat.comp (intBin_neg.comp (listGetDWithInput hD hbestIdx 0))
  have hqCur := intBin_toNat.comp (intBin_neg.comp (listGetDWithInput hD hrIdx 0))
  have hcond := binary_lt' (binary_mul' hnCur hqBest) (binary_mul' hnBest hqCur)
  have hstep : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × ℕ) × ℕ ↦
        let ctx := q.1.1
        let best := q.1.2
        let r := q.2
        let eBest := ctx.1.1.getD best (0, 0)
        let eCur := ctx.1.1.getD r (0, 0)
        let nBest := (ctx.1.2.getD eBest.1 []).getD eBest.2 0
        let nCur := (ctx.1.2.getD eCur.1 []).getD eCur.2 0
        let qBest := (-ctx.2.getD best 0).toNat
        let qCur := (-ctx.2.getD r 0).toNat
        if decide (nCur * qBest < nBest * qCur) then r else best)
      encStep encUnary := ite' hcond hrIdx hbestIdx
  let inv : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × (ℕ × List ℕ)) → List ℕ → ℕ → Prop :=
    fun p _ best ↦ best ≤ (encCtx p).length
  let sz : (((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × (ℕ × List ℕ)) → ℕ :=
    fun p ↦ (encCtx p).length
  refine (foldlWith_spec
    (par := fun p : ((List (ℕ × ℕ) × List (List ℕ)) × List ℤ) × (ℕ × List ℕ) ↦ p.1)
    (list := fun p ↦ p.2.2) (init := fun p ↦ p.2.1)
    (step := fun ctx best r ↦
      let eBest := ctx.1.1.getD best (0, 0)
      let eCur := ctx.1.1.getD r (0, 0)
      let nBest := (ctx.1.2.getD eBest.1 []).getD eBest.2 0
      let nCur := (ctx.1.2.getD eCur.1 []).getD eCur.2 0
      let qBest := (-ctx.2.getD best 0).toNat
      let qCur := (-ctx.2.getD r 0).toNat
      if decide (nCur * qBest < nBest * qCur) then r else best)
    (fst encPar (encPair encUnary (encList encUnary)))
    ((snd encUnary (encList encUnary)).comp (snd encPar (encPair encUnary (encList encUnary))))
    ((fst encUnary (encList encUnary)).comp (snd encPar (encPair encUnary (encList encUnary))))
    hstep inv ?_ ?_ (size := sz) PolyBounded.self ?_).1
  · intro p
    have h1 := length_le_encPair_right encPar (encPair encUnary (encList encUnary)) p
    have h2 := length_le_encPair_left encUnary (encList encUnary) p.2
    simpa only [encUnary_apply, List.length_replicate] using h2.trans h1
  · intro p consumed best r hpre hbest
    dsimp only
    split_ifs
    · have hr_mem : r ∈ p.2.2 := by
        obtain ⟨rest, hrest⟩ := hpre
        rw [← hrest]
        simp
      have hr_len : (encUnary r).length ≤ (encList encUnary p.2.2).length :=
        SizedListEncoding.length_elem_le (encA := encUnary) p.2.2 r hr_mem
      have h1 := length_le_encPair_right encPar (encPair encUnary (encList encUnary)) p
      have h2 := length_le_encPair_right encUnary (encList encUnary) p.2
      simpa only [encUnary_apply, List.length_replicate] using hr_len.trans (h2.trans h1)
    · exact hbest
  · intro p _ best _ h
    simpa only [encUnary_apply, List.length_replicate] using h

private theorem phase1Step_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × Phase1State ↦
        phase1Step p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat)))
        Phase1State.enc)
      Phase1State.enc := by
  let encDim := encPair encUnary encUnary
  let encMat := encList (encList encRat)
  let encInst := encPair encDim encMat
  let encP := encPair encInst Phase1State.enc
  let encPD := encPair encP (encList encRat)
  let encQ := encPair encPD encUnary
  let encQI := encPair encQ encUnary
  let encQIJ := encPair encQI encUnary
  let encEntry := encPair encDim encIntBin
  have hPst := snd encInst Phase1State.enc
  have hPnumTable := Phase1State.enc_numTable_polyTime hPst
  have hPdim := (fst encDim encMat).comp (fst encInst Phase1State.enc)
  have hE := supportList_poly.comp (hPdim.prod hPnumTable)
  have hbasis := Cslib.LinearAlgebra.ratKernelBasis_computableInPolyTime.comp
    (constraintRatTable_poly.comp ((fst encInst Phase1State.enc).prod hE))
  have hbasisHead := (head? (encList encRat)).comp hbasis
  have hpdE := hE.comp (fst encP (encList encRat))
  have hpdDInt := clearRow_poly (snd encP (encList encRat))
  have hnegIdxs := filterWithPair (range.comp ((length_list encDim).comp hpdE))
    (intBin_isNeg.comp (listGetDWithInput (hpdDInt.comp (fst encPD encUnary))
      (snd encPD encUnary) 0))
  have hnegHead := (head? encUnary).comp hnegIdxs
  have hqP := (fst encP (encList encRat)).comp (fst encPD encUnary)
  have hqE := hpdE.comp (fst encPD encUnary)
  have hqNum := hPnumTable.comp hqP
  have hqDInt := hpdDInt.comp (fst encPD encUnary)
  have hqNeg := hnegIdxs.comp (fst encPD encUnary)
  have hrStar := phase1RStar_poly.comp
    (((hqE.prod hqNum).prod hqDInt).prod ((snd encPD encUnary).prod hqNeg))
  have hqStar := intBin_toNat.comp (intBin_neg.comp (listGetDWithInput hqDInt hrStar 0))
  have heStar := listGetDWithInput hqE hrStar (0, 0)
  have hnStar := listGetDWithInput
    (listGetDWithInput hqNum ((fst encUnary encUnary).comp heStar) [])
    ((snd encUnary encUnary).comp heStar) 0
  have hd' := binary_mul' (Phase1State.enc_denom_polyTime (hPst.comp hqP)) hqStar
  have hpairs := (zip encDim encIntBin).comp (hqE.prod hqDInt)
  have hfind := findWithPair (hpairs.comp ((fst encQ encUnary).comp (fst encQI encUnary)))
    (bool_and.comp
      ((unary_beq
          ((fst encUnary encUnary).comp ((fst encDim encIntBin).comp (snd encQIJ encEntry)))
          ((snd encQ encUnary).comp ((fst encQI encUnary).comp (fst encQIJ encEntry)))).prod
        (unary_beq
          ((snd encUnary encUnary).comp ((fst encDim encIntBin).comp (snd encQIJ encEntry)))
          ((snd encQI encUnary).comp (fst encQIJ encEntry)))))
  have hfstQIJ := fst encQIJ encEntry
  have hfstQ := (fst encQ encUnary).comp ((fst encQI encUnary).comp hfstQIJ)
  have htI := (snd encQ encUnary).comp ((fst encQI encUnary).comp hfstQIJ)
  have htJ := (snd encQI encUnary).comp hfstQIJ
  have hnIJ := listGetDWithInput (listGetDWithInput (hqNum.comp hfstQ) htI []) htJ 0
  have hnIJ_q := binary_mul' hnIJ (hqStar.comp hfstQ)
  have hp2 := (snd encDim encIntBin).comp (snd encQIJ encEntry)
  have hnStar_p := intBin_mul' (intBin_natCast.comp (hnStar.comp hfstQ)) hp2
  have hsome := intBin_toNat.comp (intBin_add' (intBin_natCast.comp hnIJ_q) hnStar_p)
  have hcell := optionElimWithPair hfind (.const 0) hsome
  have hrow := mapWithPair
    (range.comp (((snd encUnary encUnary).comp (hPdim.comp hqP)).comp (fst encQ encUnary)))
    hcell
  have hnum' := mapWithPair
    (range.comp ((fst encUnary encUnary).comp (hPdim.comp hqP)))
    hrow
  have hbody := Phase1State.enc_mk_polyTime hnum' hd'
  have hres := optionElimWithPair hbasisHead hPst
    (optionElimWithPair hnegHead (hPst.comp (fst encP (encList encRat))) hbody)
  exact poly_congr hres fun _ ↦ rfl

private theorem phase1Run_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦
        phase1Run p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat)) (encList (encList encRat))))
      Phase1State.enc := by
  let encDim := encPair encUnary encUnary
  let encMat := encList (encList encRat)
  let encMats := encPair encMat encMat
  let encIn := encPair encDim encMats
  let inv : ((ℕ × ℕ) × (List (List ℚ) × List (List ℚ))) → ℕ → Phase1State → Prop :=
    fun p t st ↦ Phase1SizeInv p.1.1 p.1.2 (encIn p).length t st
  let sz : ((ℕ × ℕ) × (List (List ℚ) × List (List ℚ))) → ℕ :=
    fun p ↦ phase1StateEncBound p.1.1 p.1.2 (encIn p).length
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦ (p.1, p.2.1))
      encIn (encPair encDim encMat) :=
    poly_congr ((fst encDim encMats).prod ((fst encMat encMat).comp (snd encDim encMats)))
      fun _ ↦ rfl
  have hcount : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦ p.1.1 * p.1.2)
      encIn encUnary :=
    poly_congr (unary_mul.comp (fst encDim encMats)) fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦ initPhase1 p.1.1 p.1.2 p.2.2)
      encIn Phase1State.enc :=
    poly_congr
      (initPhase1_poly.comp
        ((fst encDim encMats).prod ((snd encMat encMat).comp (snd encDim encMats))))
      fun _ ↦ rfl
  refine (iterateWith_spec
    (par := fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦ (p.1, p.2.1))
    (count := fun p ↦ p.1.1 * p.1.2)
    (init := fun p ↦ initPhase1 p.1.1 p.1.2 p.2.2)
    (step := fun par st ↦ phase1Step par.1.1 par.1.2 par.2 st)
    hpar hcount hinit phase1Step_poly inv ?_ ?_ (size := sz) ?_ ?_).1
  · intro p
    have hx : (encList (encList encRat) p.2.2).length ≤ (encIn p).length := by
      have h1 := length_le_encPair_right encDim encMats p
      have h2 := length_le_encPair_right encMat encMat p.2
      exact h2.trans h1
    exact phase1SizeInv_init hx
  · intro p t st _ h
    have hproc : (encList (encList encRat) p.2.1).length ≤ (encIn p).length := by
      have h1 := length_le_encPair_right encDim encMats p
      have h2 := length_le_encPair_left encMat encMat p.2
      exact h2.trans h1
    exact phase1SizeInv_step hproc h
  · have hn : ∀ p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)),
        p.1.1 ≤ (encIn p).length := fun p ↦ by
      have h2 := length_le_encPair_left encDim encMats p
      have h3 := length_le_encPair_left encUnary encUnary p.1
      simpa only [encUnary_apply, List.length_replicate] using h3.trans h2
    have hm : ∀ p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)),
        p.1.2 ≤ (encIn p).length := fun p ↦ by
      have h2 := length_le_encPair_left encDim encMats p
      have h3 := length_le_encPair_right encUnary encUnary p.1
      simpa only [encUnary_apply, List.length_replicate] using h3.trans h2
    dsimp only [sz, phase1StateEncBound]
    growth_poly
  · intro p t st ht hinv
    exact phase1SizeInv_enc_length_le ht hinv

/-- **Polynomial-time computability of Phase 1**:
`phase1Support` is computable in deterministic polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem phase1Support_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List (List ℚ)) ↦
        phase1Support p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat)) (encList (encList encRat))))
      (encList (encList encBool)) := by
  let encDim := encPair encUnary encUnary
  let encMats := encPair (encList (encList encRat)) (encList (encList encRat))
  let encIn := encPair encDim encMats
  refine mapWithInput (range.comp ((fst encUnary encUnary).comp (fst encDim encMats))) ?_
  refine mapWithInput
    (range.comp (((snd encUnary encUnary).comp (fst encDim encMats)).comp (fst encIn encUnary))) ?_
  have htbl := Phase1State.enc_numTable_polyTime
    (phase1Run_poly.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)))
  exact binary_pos'
    (listGetDWithInput
      (listGetDWithInput htbl
        ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)) [])
      (snd (encPair encIn encUnary) encUnary) 0)

/-- Projection-composed polynomial-time certificate for Phase 1 directly on
`RationalRoundingInstance`. -/
@[fun_prop]
theorem phase1Support_instance_poly :
    ComputableInPolyTime
      (fun inst : RationalRoundingInstance ↦
        phase1Support inst.numJobs inst.numMachines inst.procTimes inst.assignment)
      RationalRoundingInstance.enc (encList (encList encBool)) :=
  poly_congr
    (phase1Support_computableInPolyTime.comp
      (((RationalRoundingInstance.enc_numJobs_polyTime .id').prod
          (RationalRoundingInstance.enc_numMachines_polyTime .id')).prod
        ((RationalRoundingInstance.enc_procTimes_polyTime .id').prod
          (RationalRoundingInstance.enc_assignment_polyTime .id'))))
    fun _ ↦ rfl

end Phase1PolyTime

end PaperLib.Optimization.UnrelatedMachineRounding
