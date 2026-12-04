/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PCP.GapAmplification
public import PaperLib.Computability.ProbabilisticProof.PCPVerifier

import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Constant-Gap 3-SAT NP-Hardness and the Unconditional PCP Theorem

Building on Dinur's combinatorial gap amplification (`PaperLib.Complexity.PCP.dinurGapGraph`) and
the Cook–Levin theorem for multi-stack Turing machines, this module establishes:

1. **Constant-gap `(1, 1 - ε₀)`-Gap-3-SAT NP-hardness with explicit polynomial size blowup**:
   converting Dinur's `128`-symbol constraint graph to a `7`-bit CNF formula, splitting clauses to
   width at most `3`, and compiling to `Computability.ThreeSATInstance` yields a deterministic
   polynomial-time reduction `PaperLib.Complexity.PCP.gapThreeSATReduction` with perfect
   completeness, constant unsatisfiability gap `gapThreeSATConstant = 1 / (3 * 2 ^ 77)`, explicit
   polynomial bounds on variable count, clause count, and encoding length, and promise NP-hardness
   `isPromiseNPHard_gapThreeSAT`.
2. **The unconditional PCP theorem `NP = PCP_{1, 1/2}[O(log n), O(1)]`**:
   repeating an edge-sampling check `pcpRepeatCount = 3 * 2 ^ 78` times over `gapThreeSATReduction`
   yields a non-adaptive `pcpQueryCount`-query polynomial-time Boolean PCP verifier
   `pcpVerifierThreeSAT` with logarithmic randomness, completeness `1`, and soundness `1 / 2`,
   proving `threeSATLanguage_inLogPCP` and `inNP_iff_inLogPCP` for all finite-alphabet encodings.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complexity.PCP.gapThreeSATConstant`, `gapThreeSATReduction`, `GapThreeSATYes`,
  `GapThreeSATNo`.
- `PaperLib.Complexity.PCP.pcpRepeatCount`, `pcpQueryCount`, `pcpVerifierThreeSAT`.

## Main results

- `PaperLib.Complexity.PCP.gapThreeSATConstant_pos`, `gapThreeSATConstant_lt_one`.
- `PaperLib.Complexity.PCP.one_le_numVars_gapThreeSATReduction`,
  `one_le_clauses_gapThreeSATReduction`, `computableInPolyTime_gapThreeSATReduction`,
  `satisfiable_gapThreeSATReduction_iff`, `gapThreeSATConstant_le_unsatVal_gapThreeSATReduction`,
  `maxSatVal_gapThreeSATReduction_le`, `exists_poly_size_gapThreeSATReduction`.
- `PaperLib.Complexity.PCP.isPromiseNPHard_gapThreeSAT`, `exists_isPromiseNPHard_gapThreeSAT`,
  `inP_of_gapThreeSAT_separator`.
- `PaperLib.Complexity.PCP.threeSATLanguage_inLogPCP`, `inNP_iff_inLogPCP`.

## References

- Irit Dinur, *The PCP theorem by gap amplification*, Journal of the ACM **54** (2007), no. 3,
  Article 12, 44 pp., DOI `10.1145/1236457.1236459`.
- Sanjeev Arora, Carsten Lund, Rajeev Motwani, Madhu Sudan, and Mario Szegedy, *Proof verification
  and the hardness of approximation problems*, Journal of the ACM **45** (1998), no. 3, 501–555,
  DOI `10.1145/278298.278306`.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press (2009), DOI `10.1017/CBO9780511804090`, ISBN `978-0-521-42426-4`.
- Stephen A. Cook, *The complexity of theorem-proving procedures*, Proceedings of the 3rd Annual
  ACM Symposium on Theory of Computing (STOC 1971), 151–158, DOI `10.1145/800157.805047`.

## Tags

PCP theorem, Gap-3-SAT, promise NP-hardness, hardness of approximation, Dinur, logarithmic
randomness
-/

public section

namespace PaperLib.Complexity.PCP

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM PaperLib.Computability
open scoped BigOperators

/-! ### Section 1: Constant-Gap `(1, 1 - ε₀)`-Gap-3-SAT NP-Hardness -/

/-- The explicit constant unsatisfiability gap `ε₀ = 1 / (3 * 2 ^ 77)` for Gap-3-SAT. -/
noncomputable def gapThreeSATConstant : ℝ := 1 / (3 * 2 ^ 77)

/-- Definitional unfolding of `PaperLib.Complexity.PCP.gapThreeSATConstant`. -/
lemma gapThreeSATConstant_def : gapThreeSATConstant = 1 / (3 * 2 ^ 77) := by rfl

/-- The Gap-3-SAT soundness constant is strictly positive. -/
theorem gapThreeSATConstant_pos : 0 < gapThreeSATConstant := by
  rw [gapThreeSATConstant_def]; norm_num

/-- The Gap-3-SAT soundness constant is strictly less than `1`. -/
theorem gapThreeSATConstant_lt_one : gapThreeSATConstant < 1 := by
  rw [gapThreeSATConstant_def]; norm_num

private def selectedEquiv : SelectedAlphabet ≃ (Fin 7 → Bool) :=
  Fin.consEquiv fun _ : Fin 7 ↦ Bool

@[irreducible] private def selectedEnum : List SelectedAlphabet :=
  (List.finRange (2 ^ 7)).map fun i ↦
    selectedEquiv.symm ((_root_.Computability.coinVecEquivFinPow 7).symm i)

private lemma length_selectedEnum : selectedEnum.length = 128 := by
  with_unfolding_all simp [selectedEnum]

private lemma mem_selectedEnum (a : SelectedAlphabet) : a ∈ selectedEnum := by
  with_unfolding_all
    rw [selectedEnum, List.mem_map]
    refine ⟨_root_.Computability.coinVecEquivFinPow 7 (selectedEquiv a), List.mem_finRange _, ?_⟩
    simp

@[irreducible] private def selectedPairs : List (SelectedAlphabet × SelectedAlphabet) :=
  selectedEnum.product selectedEnum

private lemma length_selectedPairs : selectedPairs.length = 128 ^ 2 := by
  with_unfolding_all
    simp [selectedPairs, List.product, length_selectedEnum]

private lemma mem_selectedPairs (p : SelectedAlphabet × SelectedAlphabet) : p ∈ selectedPairs := by
  rcases p with ⟨a, b⟩
  with_unfolding_all
    simp [selectedPairs, mem_selectedEnum a, mem_selectedEnum b]

private def rawGapCNF (Φ : _root_.Computability.ThreeSATInstance) : CNF ℕ :=
  Cslib.Complexity.toThreeSAT (Graph.toCNF selectedEquiv selectedPairs (dinurGapGraph Φ))

private lemma splitAux_clause_bounds {W : Type*} (fresh : ℕ → W) :
    ∀ (rest : Clause W) (j : ℕ) (carry : Literal W),
      ∀ d ∈ Clause.splitAux fresh j carry rest, 1 ≤ d.length ∧ d.length ≤ 3
  | [], _, carry, d, hd => by
    simp only [Clause.splitAux, List.mem_singleton] at hd
    subst hd; simp
  | [_], _, carry, d, hd => by
    simp only [Clause.splitAux, List.mem_singleton] at hd
    subst hd; simp
  | [_, _], _, carry, d, hd => by
    simp only [Clause.splitAux, List.mem_singleton] at hd
    subst hd; simp
  | b :: c :: d₀ :: rest, j, carry, e, he => by
    simp only [Clause.splitAux, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · exact splitAux_clause_bounds fresh (c :: d₀ :: rest) (j + 1) (fresh j, false) e he

private lemma mem_of_mem_zipIdx {α : Type*} {l : List α} {x : α} {idx : ℕ}
    (h : (x, idx) ∈ l.zipIdx) : x ∈ l := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
  simp only [List.getElem_zipIdx] at hget
  have hk' : k < l.length := by simpa [List.length_zipIdx] using hk
  have hx : x = l[k]'hk' := (Prod.mk.inj hget).1.symm
  rw [hx]
  exact List.getElem_mem hk'

private lemma rawGapCNF_clause_bounds (Φ : _root_.Computability.ThreeSATInstance) :
    ∀ c ∈ rawGapCNF Φ, 1 ≤ c.length ∧ c.length ≤ 3 := by
  intro c hc
  rw [rawGapCNF, Cslib.Complexity.toThreeSAT, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨d, hd, rfl⟩
  rw [CNF.to3CNF, List.mem_flatMap] at hd
  rcases hd with ⟨⟨cl, idx⟩, hcl, hd⟩
  have hcl_mem : cl ∈ Graph.toCNF selectedEquiv selectedPairs (dinurGapGraph Φ) :=
    mem_of_mem_zipIdx hcl
  have hlen : cl.length = 2 * 7 := Graph.length_of_mem_toCNF selectedEquiv selectedPairs hcl_mem
  have hrel_len : (cl.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ × ℕ)).length = 2 * 7 := by
    simpa [Clause.relabel] using hlen
  cases hcl' : cl.relabel (Sum.inl : ℕ → ℕ ⊕ ℕ × ℕ) with
  | nil => simp [hcl'] at hrel_len
  | cons carry rest =>
    rw [hcl', Clause.split3] at hd
    have hbd := splitAux_clause_bounds (fun j ↦ Sum.inr (idx, j)) rest 0 carry d hd
    simpa [Clause.relabel] using hbd

private lemma rawGapCNF_satisfiable_iff (Φ : _root_.Computability.ThreeSATInstance) :
    (rawGapCNF Φ).Satisfiable ↔ Φ.IsSatisfiable := by
  rw [rawGapCNF, Cslib.Complexity.toThreeSAT,
    CNF.satisfiable_relabel Cslib.Complexity.splitVarToNat_injective,
    CNF.satisfiable_to3CNF,
    Graph.satisfiable_toCNF_iff selectedEquiv selectedPairs mem_selectedPairs,
    satisfiable_dinurGapGraph_iff]

/-- Deterministic polynomial-time constant-gap reduction on `ThreeSATInstance`: converts
`dinurGapGraph Φ` to a `7`-bit CNF formula, splits clauses to width at most `3`, compiles back
to `ThreeSATInstance`, and guards empty clause lists with `Computability.satWitnessThreeSAT` so
that `1 ≤ numVars` and `1 ≤ clauses.length` always hold. -/
def gapThreeSATReduction (Φ : _root_.Computability.ThreeSATInstance) :
    _root_.Computability.ThreeSATInstance :=
  let Ψ := cnfToThreeSAT (rawGapCNF Φ)
  if Ψ.clauses.isEmpty then _root_.Computability.satWitnessThreeSAT else Ψ

/-- `gapThreeSATReduction Φ` always has at least one variable. -/
theorem one_le_numVars_gapThreeSATReduction (Φ : _root_.Computability.ThreeSATInstance) :
    1 ≤ (gapThreeSATReduction Φ).numVars := by
  dsimp only [gapThreeSATReduction]
  split_ifs
  · decide
  · exact one_le_numVars_cnfToThreeSAT _

/-- `gapThreeSATReduction Φ` always has at least one clause. -/
theorem one_le_clauses_gapThreeSATReduction (Φ : _root_.Computability.ThreeSATInstance) :
    1 ≤ (gapThreeSATReduction Φ).clauses.length := by
  dsimp only [gapThreeSATReduction]
  cases h : (cnfToThreeSAT (rawGapCNF Φ)).clauses with
  | nil => simp only [List.isEmpty_nil, ↓dreduceIte]; decide
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓dreduceIte]
    rw [h]; simp only [List.length_cons, Nat.le_add_left]

/-- `gapThreeSATReduction` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_gapThreeSATReduction :
    _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.encodeThreeSAT
      gapThreeSATReduction := by
  have hraw : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT Cslib.Complexity.encCNF rawGapCNF :=
    computableInPolyTime_dinurGapGraph.comp
      (computableInPolyTime_of_multiTape
        (Cslib.Complexity.computableInPolyTime_toThreeSAT.comp
          (Graph.isPolyTime_toCNF selectedEquiv selectedPairs)))
  have hψ : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.encodeThreeSAT
      (fun Φ ↦ cnfToThreeSAT (rawGapCNF Φ)) :=
    hraw.comp computableInPolyTime_cnfToThreeSAT
  have hcnd : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.encodeBool
      (fun Φ ↦ (cnfToThreeSAT (rawGapCNF Φ)).clauses.isEmpty) := by
    have h0 := ((hψ.comp _root_.Computability.computableInPolyTime_numClauses_threeSAT).prodMk
      (_root_.Computability.computableInPolyTime_const _ _ 0)).comp
      _root_.Computability.computableInPolyTime_eq_unary
    exact h0.of_eq fun Φ ↦ by
      dsimp only [Function.comp_apply]
      cases (cnfToThreeSAT (rawGapCNF Φ)).clauses <;> simp
  exact (_root_.Computability.ComputableInPolyTime.ite hcnd
    (_root_.Computability.computableInPolyTime_const _ _
      _root_.Computability.satWitnessThreeSAT) hψ).of_eq fun _ ↦ rfl

/-- Perfect completeness and qualitative soundness of `gapThreeSATReduction`. -/
theorem satisfiable_gapThreeSATReduction_iff (Φ : _root_.Computability.ThreeSATInstance) :
    (gapThreeSATReduction Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  dsimp only [gapThreeSATReduction]
  split_ifs with h
  · have hlen := cnfToThreeSAT_length_eq (fun c hc ↦ (rawGapCNF_clause_bounds Φ c hc).1)
    have hnil : rawGapCNF Φ = [] := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hlen, List.length_eq_zero_iff] at h
      exact h
    have hsat_raw : (rawGapCNF Φ).Satisfiable := ⟨fun _ ↦ false, by simp [hnil, CNF.eval]⟩
    exact ⟨fun _ ↦ (rawGapCNF_satisfiable_iff Φ).mp hsat_raw,
      fun _ ↦ _root_.Computability.satWitnessThreeSAT_mem⟩
  · exact (cnfToThreeSAT_satisfiable_iff (rawGapCNF_clause_bounds Φ)).trans
      (rawGapCNF_satisfiable_iff Φ)

/-- Constant soundness gap: every unsatisfiable 3-SAT instance maps under `gapThreeSATReduction`
to an instance with unsatisfiability value at least `gapThreeSATConstant = 1 / (3 * 2 ^ 77)`. -/
theorem gapThreeSATConstant_le_unsatVal_gapThreeSATReduction
    {Φ : _root_.Computability.ThreeSATInstance} (hΦ : ¬ Φ.IsSatisfiable) :
    gapThreeSATConstant ≤ threeSATUnsatVal (gapThreeSATReduction Φ) := by
  have hunsat_raw : ¬ (rawGapCNF Φ).Satisfiable := fun h ↦
    hΦ ((rawGapCNF_satisfiable_iff Φ).mp h)
  have hne_raw : rawGapCNF Φ ≠ [] := fun h ↦
    hunsat_raw ⟨fun _ ↦ false, by simp [h, CNF.eval]⟩
  have hlen := cnfToThreeSAT_length_eq (fun c hc ↦ (rawGapCNF_clause_bounds Φ c hc).1)
  have hnot_empty : (cnfToThreeSAT (rawGapCNF Φ)).clauses.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hlen, List.length_pos_iff]
    exact hne_raw
  have hred : gapThreeSATReduction Φ = cnfToThreeSAT (rawGapCNF Φ) := by
    dsimp only [gapThreeSATReduction]; simp [hnot_empty]
  rw [hred]
  have hdinur := dinurGap_le_unsatVal_dinurGapGraph hΦ
  have hdiv := Graph.div_le_unsatVal_toThreeSAT_toCNF selectedEquiv selectedPairs mem_selectedPairs
    (dinurGapGraph Φ)
  have hcnf := unsatVal_le_threeSATUnsatVal_cnfToThreeSAT (rawGapCNF_clause_bounds Φ)
  have hconst : gapThreeSATConstant =
      dinurGap / (selectedPairs.length * max 1 (2 * 7 - 2) : ℕ) := by
    rw [gapThreeSATConstant_def, dinurGap_def, ConstraintGraph.Amplification.Arithmetic.gap,
      length_selectedPairs]
    norm_num
  rw [hconst]
  exact ((div_le_div_of_nonneg_right hdinur (Nat.cast_nonneg _)).trans hdiv).trans hcnf

/-- Constant MAX-3-SAT soundness gap: every unsatisfiable 3-SAT instance maps under
`gapThreeSATReduction` to an instance with maximum satisfaction value at most
`1 - gapThreeSATConstant`. -/
theorem maxSatVal_gapThreeSATReduction_le {Φ : _root_.Computability.ThreeSATInstance}
    (hΦ : ¬ Φ.IsSatisfiable) :
    threeSATMaxSatVal (gapThreeSATReduction Φ) ≤ 1 - gapThreeSATConstant := by
  rw [threeSATMaxSatVal_def]
  linarith [gapThreeSATConstant_le_unsatVal_gapThreeSATReduction hΦ]

private lemma exists_poly_bound_nat (B : Polynomial ℕ) :
    ∃ C c : ℕ, ∀ n : ℕ, B.eval n ≤ C * (n + 1) ^ c := by
  refine ⟨B.sum (fun _ a ↦ a) + 1, B.natDegree, fun n ↦ ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc B.sum (fun e a ↦ a * n ^ e)
      ≤ B.sum (fun _ a ↦ a * (n + 1) ^ B.natDegree) := by
        refine Finset.sum_le_sum fun e he ↦ Nat.mul_le_mul_left _ ?_
        have hle : e ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp _ he
        exact (Nat.pow_le_pow_left (Nat.le_succ n) e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) hle)
    _ = (B.sum fun _ a ↦ a) * (n + 1) ^ B.natDegree := by
        rw [Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
    _ ≤ (B.sum (fun _ a ↦ a) + 1) * (n + 1) ^ B.natDegree :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Explicit polynomial size blowup: `gapThreeSATReduction Φ` has variable count, clause count, and
encoded bit-length all bounded by `C * (|encodeThreeSAT Φ| + 1) ^ c` for universal constants
`C, c : ℕ`. -/
theorem exists_poly_size_gapThreeSATReduction :
    ∃ C c : ℕ, ∀ Φ : _root_.Computability.ThreeSATInstance,
      (gapThreeSATReduction Φ).numVars ≤
        C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c ∧
      (gapThreeSATReduction Φ).clauses.length ≤
        C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c ∧
      (_root_.Computability.encodeThreeSAT (gapThreeSATReduction Φ)).length ≤
        C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c := by
  obtain ⟨B, hB⟩ := computableInPolyTime_gapThreeSATReduction.exists_output_length_poly
  obtain ⟨C, c, hC⟩ := exists_poly_bound_nat B
  refine ⟨C, c, fun Φ ↦ ?_⟩
  have henc : (_root_.Computability.encodeThreeSAT (gapThreeSATReduction Φ)).length ≤
      C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c :=
    (hB Φ).trans (hC _)
  have hvars : (gapThreeSATReduction Φ).numVars ≤
      (_root_.Computability.encodeThreeSAT (gapThreeSATReduction Φ)).length :=
    _root_.Computability.le_length_encodeThreeSAT _
  have hclauses : (gapThreeSATReduction Φ).clauses.length ≤
      (_root_.Computability.encodeThreeSAT (gapThreeSATReduction Φ)).length := by
    have h := _root_.Computability.one_add_six_mul_clauses_le_length_encodeThreeSAT
      (gapThreeSATReduction Φ)
    omega
  exact ⟨hvars.trans henc, hclauses.trans henc, henc⟩

/-- The yes-instances of Gap-3-SAT: satisfiable finite-index 3-SAT instances. -/
def GapThreeSATYes : Set _root_.Computability.ThreeSATInstance := {Φ | Φ.IsSatisfiable}

/-- Definitional unfolding of `PaperLib.Complexity.PCP.GapThreeSATYes`. -/
lemma GapThreeSATYes_def :
    GapThreeSATYes = {Φ : _root_.Computability.ThreeSATInstance | Φ.IsSatisfiable} := by rfl

/-- Membership characterization for `PaperLib.Complexity.PCP.GapThreeSATYes`. -/
@[simp, grind =]
lemma mem_GapThreeSATYes_iff {Φ : _root_.Computability.ThreeSATInstance} :
    Φ ∈ GapThreeSATYes ↔ Φ.IsSatisfiable := Iff.rfl

/-- The no-instances of `ε`-Gap-3-SAT: instances with unsatisfiability value at least `ε`. -/
def GapThreeSATNo (ε : ℝ) : Set _root_.Computability.ThreeSATInstance :=
  {Φ | ε ≤ threeSATUnsatVal Φ}

/-- Definitional unfolding of `PaperLib.Complexity.PCP.GapThreeSATNo`. -/
lemma GapThreeSATNo_def (ε : ℝ) :
    GapThreeSATNo ε = {Φ : _root_.Computability.ThreeSATInstance | ε ≤ threeSATUnsatVal Φ} := by
  rfl

/-- Membership characterization for `PaperLib.Complexity.PCP.GapThreeSATNo`. -/
@[simp, grind =]
lemma mem_GapThreeSATNo_iff {ε : ℝ} {Φ : _root_.Computability.ThreeSATInstance} :
    Φ ∈ GapThreeSATNo ε ↔ ε ≤ threeSATUnsatVal Φ := Iff.rfl

/-- **Constant-gap `(1, 1 - ε₀)`-Gap-3-SAT is promise NP-hard**: distinguishing satisfiable 3-SAT
instances from instances with unsatisfiability value at least `gapThreeSATConstant` (equivalently
MAX-3-SAT value at most `1 - gapThreeSATConstant`) is `IsPromiseNPHard`. -/
theorem isPromiseNPHard_gapThreeSAT :
    _root_.Computability.IsPromiseNPHard _root_.Computability.encodeThreeSAT
      GapThreeSATYes (GapThreeSATNo gapThreeSATConstant) := by
  rw [_root_.Computability.isPromiseNPHard_iff_threeSAT_reducible]
  exact ⟨gapThreeSATReduction, computableInPolyTime_gapThreeSATReduction,
    fun Φ hΦ ↦ (satisfiable_gapThreeSATReduction_iff Φ).mpr hΦ,
    fun Φ hΦ ↦ gapThreeSATConstant_le_unsatVal_gapThreeSATReduction hΦ⟩

/-- Existential constant-gap Gap-3-SAT NP-hardness: there exists `ε₀ ∈ (0, 1)` such that
distinguishing `GapThreeSATYes` from `GapThreeSATNo ε₀` is `IsPromiseNPHard`. -/
theorem exists_isPromiseNPHard_gapThreeSAT :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      _root_.Computability.IsPromiseNPHard _root_.Computability.encodeThreeSAT
        GapThreeSATYes (GapThreeSATNo ε₀) :=
  ⟨gapThreeSATConstant, gapThreeSATConstant_pos, gapThreeSATConstant_lt_one,
    isPromiseNPHard_gapThreeSAT⟩

/-- Any polynomial-time decider separating `GapThreeSATYes` from
`GapThreeSATNo gapThreeSATConstant` collapses every `InNP` language into `InP`. -/
theorem inP_of_gapThreeSAT_separator
    {S : Set _root_.Computability.ThreeSATInstance}
    (hS : _root_.Computability.InP _root_.Computability.encodeThreeSAT S)
    (hY : GapThreeSATYes ⊆ S)
    (hN : Disjoint (GapThreeSATNo gapThreeSATConstant) S)
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (hL : _root_.Computability.InNP ea L) :
    _root_.Computability.InP ea L :=
  _root_.Computability.inP_of_isPromiseNPHard_separator
    isPromiseNPHard_gapThreeSAT hS hY hN hL

/-! ### Section 2: Unconditional PCP Theorem `NP = PCP_{1, 1/2}[O(log n), O(1)]` -/

/-- Number of independent clause checks `t = 3 * 2 ^ 78` achieving soundness error `≤ 1 / 2`. -/
@[irreducible] def pcpRepeatCount : ℕ := 3 * 2 ^ 78

/-- Definitional unfolding of `PaperLib.Complexity.PCP.pcpRepeatCount`. -/
lemma pcpRepeatCount_def : pcpRepeatCount = 3 * 2 ^ 78 := by
  with_unfolding_all rfl

/-- Constant number of non-adaptive proof bit queries `q = 3 * pcpRepeatCount` made by
`pcpVerifierThreeSAT`. -/
@[irreducible] def pcpQueryCount : ℕ := 3 * pcpRepeatCount

/-- Definitional unfolding of `PaperLib.Complexity.PCP.pcpQueryCount`. -/
lemma pcpQueryCount_def : pcpQueryCount = 3 * pcpRepeatCount := by
  with_unfolding_all rfl

private def pcpRoundClause (Φ : _root_.Computability.ThreeSATInstance) (w : List Bool)
    (i : ℕ) : ℕ :=
  let Ψ := gapThreeSATReduction Φ
  Cslib.BitString.boundedBinaryValue Ψ.clauses.length
    (Cslib.BitString.listRow (Nat.clog 2 Ψ.clauses.length) i w)

private def pcpQuery (Φ : _root_.Computability.ThreeSATInstance) (w : List Bool)
    (j : Fin pcpQueryCount) : ℕ :=
  let Ψ := gapThreeSATReduction Φ
  let z := pcpRoundClause Φ w (j.val / 3)
  if z < Ψ.clauses.length then
    if j.val % 3 = 0 then _root_.Computability.clauseLit1Var Ψ z
    else if j.val % 3 = 1 then _root_.Computability.clauseLit2Var Ψ z
    else _root_.Computability.clauseLit3Var Ψ z
  else 0

private def pcpRoundAccept (Φ : _root_.Computability.ThreeSATInstance) (w ans : List Bool)
    (i : ℕ) : Bool :=
  let Ψ := gapThreeSATReduction Φ
  let z := pcpRoundClause Φ w i
  if z < Ψ.clauses.length then
    (ans.getD (3 * i) false == _root_.Computability.clauseLit1Pol Ψ z) ||
    (ans.getD (3 * i + 1) false == _root_.Computability.clauseLit2Pol Ψ z) ||
    (ans.getD (3 * i + 2) false == _root_.Computability.clauseLit3Pol Ψ z)
  else true

private def pcpAccept (Φ : _root_.Computability.ThreeSATInstance) (w ans : List Bool) : Bool :=
  (List.range pcpRepeatCount).all (pcpRoundAccept Φ w ans)

private lemma pcpQuery_lt (Φ : _root_.Computability.ThreeSATInstance) (w : List Bool)
    (j : Fin pcpQueryCount) : pcpQuery Φ w j < (gapThreeSATReduction Φ).numVars := by
  dsimp only [pcpQuery]
  split_ifs with hz h0 h1
  · rw [_root_.Computability.clauseLit1Var_of_lt hz]
    exact ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ w (j.val / 3)]'hz).1.1.isLt
  · rw [_root_.Computability.clauseLit2Var_of_lt hz]
    exact ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ w (j.val / 3)]'hz).2.1.1.isLt
  · rw [_root_.Computability.clauseLit3Var_of_lt hz]
    exact ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ w (j.val / 3)]'hz).2.2.1.isLt
  · exact one_le_numVars_gapThreeSATReduction Φ

private lemma poly_clog2_unary :
    _root_.Computability.ComputableInPolyTime
      _root_.Computability.unaryUnit _root_.Computability.unaryUnit (Nat.clog 2) :=
  computableInPolyTime_of_cslib (ComputableInPolyTime.unary_clog_const 2)

private lemma poly_listRow :
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList _root_.Computability.unaryUnit
        (_root_.Computability.encodeProdList _root_.Computability.unaryUnit
          (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p ↦ Cslib.BitString.listRow p.1 p.2.1 p.2.2) :=
  computableInPolyTime_of_cslib (by fun_prop)

private lemma poly_boundedBinaryValue :
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList _root_.Computability.unaryUnit
        (id : List Bool → List Bool))
      _root_.Computability.unaryUnit
      (fun p ↦ Cslib.BitString.boundedBinaryValue p.1 p.2) :=
  computableInPolyTime_of_cslib ComputableInPolyTime.bitsBoundedBinaryValue

private lemma poly_pcpRoundClause :
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList
        (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
          (id : List Bool → List Bool))
        _root_.Computability.unaryUnit)
      _root_.Computability.unaryUnit
      (fun p ↦ pcpRoundClause p.1.1 p.1.2 p.2) := by
  let enc := _root_.Computability.encodeProdList
    (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
      (id : List Bool → List Bool))
    _root_.Computability.unaryUnit
  have hΦ : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeThreeSAT
      (fun p ↦ gapThreeSATReduction p.1.1) :=
    ((_root_.Computability.computableInPolyTime_fst _ _).comp
      (_root_.Computability.computableInPolyTime_fst _ _)).comp
      computableInPolyTime_gapThreeSATReduction
  have hm : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ (gapThreeSATReduction p.1.1).clauses.length) :=
    hΦ.comp _root_.Computability.computableInPolyTime_numClauses_threeSAT
  have hr1 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ Nat.clog 2 (gapThreeSATReduction p.1.1).clauses.length) :=
    hm.comp poly_clog2_unary
  have hi : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ p.2) :=
    _root_.Computability.computableInPolyTime_snd _ _
  have hw : _root_.Computability.ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ p.1.2) :=
    (_root_.Computability.computableInPolyTime_fst _ _).comp
      (_root_.Computability.computableInPolyTime_snd _ _)
  have hrow : _root_.Computability.ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ Cslib.BitString.listRow (Nat.clog 2 (gapThreeSATReduction p.1.1).clauses.length)
        p.2 p.1.2) :=
    (hr1.prodMk (hi.prodMk hw)).comp poly_listRow
  exact (hm.prodMk hrow).comp poly_boundedBinaryValue

private lemma poly_pcpQuery (j : Fin pcpQueryCount) :
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
        (id : List Bool → List Bool))
      _root_.Computability.unaryUnit
      (fun p ↦ pcpQuery p.1 p.2 j) := by
  let enc := _root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
    (id : List Bool → List Bool)
  have hΦ : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeThreeSAT
      (fun p ↦ gapThreeSATReduction p.1) :=
    (_root_.Computability.computableInPolyTime_fst _ _).comp
      computableInPolyTime_gapThreeSATReduction
  have hm : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ (gapThreeSATReduction p.1).clauses.length) :=
    hΦ.comp _root_.Computability.computableInPolyTime_numClauses_threeSAT
  have hz : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ pcpRoundClause p.1 p.2 (j.val / 3)) :=
    ((_root_.Computability.computableInPolyTime_id _).prodMk
      (_root_.Computability.computableInPolyTime_const _ _ (j.val / 3))).comp poly_pcpRoundClause
  have hcnd : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ decide (pcpRoundClause p.1 p.2 (j.val / 3) <
        (gapThreeSATReduction p.1).clauses.length)) :=
    (hz.prodMk hm).comp _root_.Computability.computableInPolyTime_lt_unary
  have hvar : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ if j.val % 3 = 0 then
          _root_.Computability.clauseLit1Var (gapThreeSATReduction p.1)
            (pcpRoundClause p.1 p.2 (j.val / 3))
        else if j.val % 3 = 1 then
          _root_.Computability.clauseLit2Var (gapThreeSATReduction p.1)
            (pcpRoundClause p.1 p.2 (j.val / 3))
        else
          _root_.Computability.clauseLit3Var (gapThreeSATReduction p.1)
            (pcpRoundClause p.1 p.2 (j.val / 3))) := by
    by_cases h0 : j.val % 3 = 0
    · simp only [h0, ite_true]
      exact (hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit1Var
    · by_cases h1 : j.val % 3 = 1
      · simp only [h1, Nat.one_ne_zero, ite_false, ite_true]
        exact (hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit2Var
      · simp only [eq_false h0, eq_false h1, ite_false]
        exact (hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit3Var
  refine (_root_.Computability.ComputableInPolyTime.ite hcnd hvar
    (_root_.Computability.computableInPolyTime_const _ _ 0)).of_eq fun p ↦ ?_
  dsimp only [pcpQuery]; simp

private lemma poly_pcpAccept :
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList
        (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
          (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      _root_.Computability.encodeBool
      (fun p ↦ pcpAccept p.1.1 p.1.2 p.2) := by
  let encBase := _root_.Computability.encodeProdList
    (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
      (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let enc := _root_.Computability.encodeProdList encBase _root_.Computability.unaryUnit
  have hΦw : _root_.Computability.ComputableInPolyTime enc
      (_root_.Computability.encodeProdList _root_.Computability.encodeThreeSAT
        (id : List Bool → List Bool))
      (fun p ↦ p.1.1) :=
    (_root_.Computability.computableInPolyTime_fst _ _).comp
      (_root_.Computability.computableInPolyTime_fst _ _)
  have hi : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ p.2) :=
    _root_.Computability.computableInPolyTime_snd _ _
  have hans : _root_.Computability.ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ p.1.2) :=
    (_root_.Computability.computableInPolyTime_fst _ _).comp
      (_root_.Computability.computableInPolyTime_snd _ _)
  have hΦ : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeThreeSAT
      (fun p ↦ gapThreeSATReduction p.1.1.1) :=
    (hΦw.comp (_root_.Computability.computableInPolyTime_fst _ _)).comp
      computableInPolyTime_gapThreeSATReduction
  have hm : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ (gapThreeSATReduction p.1.1.1).clauses.length) :=
    hΦ.comp _root_.Computability.computableInPolyTime_numClauses_threeSAT
  have hz : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ pcpRoundClause p.1.1.1 p.1.1.2 p.2) :=
    (hΦw.prodMk hi).comp poly_pcpRoundClause
  have hcnd : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ decide (pcpRoundClause p.1.1.1 p.1.1.2 p.2 <
        (gapThreeSATReduction p.1.1.1).clauses.length)) :=
    (hz.prodMk hm).comp _root_.Computability.computableInPolyTime_lt_unary
  have h3i : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ 3 * p.2) :=
    ((_root_.Computability.computableInPolyTime_const _ _ 3).prodMk hi).comp
      _root_.Computability.computableInPolyTime_mul_unary
  have h3i1 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ 3 * p.2 + 1) :=
    (h3i.prodMk (_root_.Computability.computableInPolyTime_const _ _ 1)).comp
      _root_.Computability.computableInPolyTime_add_unary
  have h3i2 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.unaryUnit
      (fun p ↦ 3 * p.2 + 2) :=
    (h3i.prodMk (_root_.Computability.computableInPolyTime_const _ _ 2)).comp
      _root_.Computability.computableInPolyTime_add_unary
  have hb1 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ (p.1.2).getD (3 * p.2) false ==
        _root_.Computability.clauseLit1Pol (gapThreeSATReduction p.1.1.1)
          (pcpRoundClause p.1.1.1 p.1.1.2 p.2)) :=
    ((hans.prodMk h3i).comp _root_.Computability.computableInPolyTime_list_getD).beq_bool
      ((hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit1Pol)
  have hb2 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ (p.1.2).getD (3 * p.2 + 1) false ==
        _root_.Computability.clauseLit2Pol (gapThreeSATReduction p.1.1.1)
          (pcpRoundClause p.1.1.1 p.1.1.2 p.2)) :=
    ((hans.prodMk h3i1).comp _root_.Computability.computableInPolyTime_list_getD).beq_bool
      ((hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit2Pol)
  have hb3 : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ (p.1.2).getD (3 * p.2 + 2) false ==
        _root_.Computability.clauseLit3Pol (gapThreeSATReduction p.1.1.1)
          (pcpRoundClause p.1.1.1 p.1.1.2 p.2)) :=
    ((hans.prodMk h3i2).comp _root_.Computability.computableInPolyTime_list_getD).beq_bool
      ((hΦ.prodMk hz).comp _root_.Computability.computableInPolyTime_clauseLit3Pol)
  have hround : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool
      (fun p ↦ pcpRoundAccept p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    refine (_root_.Computability.ComputableInPolyTime.ite hcnd ((hb1.or hb2).or hb3)
      (_root_.Computability.computableInPolyTime_const _ _ true)).of_eq fun p ↦ ?_
    dsimp only [pcpRoundAccept]; simp
  exact ((_root_.Computability.computableInPolyTime_const _ _ pcpRepeatCount).forall_lt
    hround).of_eq fun _ ↦ rfl

/-- Constant-query logarithmic-randomness polynomial-time Boolean PCP verifier for 3-SAT,
performing `pcpRepeatCount = 3 * 2 ^ 78` independent clause-sampling checks on
`gapThreeSATReduction Φ`. -/
def pcpVerifierThreeSAT :
    _root_.Computability.PCPVerifier _root_.Computability.encodeThreeSAT pcpQueryCount where
  numCoins Φ := pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length
  proofLen Φ := (gapThreeSATReduction Φ).numVars
  query := pcpQuery
  accept := pcpAccept
  query_lt := pcpQuery_lt
  poly_numCoins :=
    ((_root_.Computability.computableInPolyTime_const _ _ pcpRepeatCount).prodMk
      ((computableInPolyTime_gapThreeSATReduction.comp
        _root_.Computability.computableInPolyTime_numClauses_threeSAT).comp
        poly_clog2_unary)).comp _root_.Computability.computableInPolyTime_mul_unary
  poly_proofLen :=
    computableInPolyTime_gapThreeSATReduction.comp
      _root_.Computability.computableInPolyTime_numVars_threeSAT
  poly_query := poly_pcpQuery
  poly_accept := poly_pcpAccept

/-- Number of random coins used by `pcpVerifierThreeSAT` on input `Φ`. -/
theorem pcpVerifierThreeSAT_numCoins (Φ : _root_.Computability.ThreeSATInstance) :
    pcpVerifierThreeSAT.numCoins Φ =
      pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length := by rfl

/-- Proof bit-length queried by `pcpVerifierThreeSAT` on input `Φ`. -/
theorem pcpVerifierThreeSAT_proofLen (Φ : _root_.Computability.ThreeSATInstance) :
    pcpVerifierThreeSAT.proofLen Φ = (gapThreeSATReduction Φ).numVars := by rfl

private def singleRoundCheck (Φ : _root_.Computability.ThreeSATInstance)
    (π : Fin (gapThreeSATReduction Φ).numVars → Bool)
    (u : Fin (Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool) : Bool :=
  let Ψ := gapThreeSATReduction Φ
  let z := Cslib.BitString.binaryValue (List.ofFn u)
  if h : z < Ψ.clauses.length then decide ((Ψ.clauses[z]'h).Satisfies π) else true

private lemma evalOnCoins_pcpVerifierThreeSAT_eq_true_iff
    (Φ : _root_.Computability.ThreeSATInstance)
    (π : Fin (gapThreeSATReduction Φ).numVars → Bool)
    (w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool) :
    pcpAccept Φ (List.ofFn w)
        (List.ofFn fun j : Fin pcpQueryCount ↦
          π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) = true ↔
      ∀ i : Fin pcpRepeatCount,
        singleRoundCheck Φ π (Cslib.BitString.block w i) = true := by
  let r1 := Nat.clog 2 (gapThreeSATReduction Φ).clauses.length
  let ans : List Bool := List.ofFn fun j : Fin pcpQueryCount ↦
    π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩
  change pcpAccept Φ (List.ofFn w) ans = true ↔ _
  simp only [pcpAccept, List.all_eq_true, List.mem_range]
  have hget (i : ℕ) (hi : i < pcpRepeatCount) (s : ℕ) (hs : s < 3) :
      ans.getD (3 * i + s) false =
        π ⟨pcpQuery Φ (List.ofFn w)
            ⟨3 * i + s, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ := by
    dsimp only [ans]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [show 3 * i + s < pcpQueryCount by rw [pcpQueryCount_def]; omega]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
  · have hround := h i.val i.isLt
    dsimp only [pcpRoundAccept] at hround
    have hrow : Cslib.BitString.listRow r1 i.val (List.ofFn w) =
        List.ofFn (Cslib.BitString.block w i) := by
      rw [Cslib.BitString.listRow_eq_ofFn (count := pcpRepeatCount) r1 i (List.ofFn w),
        Cslib.BitString.ofList_ofFn]
    have hrc : pcpRoundClause Φ (List.ofFn w) i.val =
        min (gapThreeSATReduction Φ).clauses.length
          (Cslib.BitString.binaryValue (List.ofFn (Cslib.BitString.block w i))) := by
      dsimp only [pcpRoundClause]
      change Cslib.BitString.boundedBinaryValue (gapThreeSATReduction Φ).clauses.length
        (Cslib.BitString.listRow r1 i.val (List.ofFn w)) = _
      rw [hrow, Cslib.BitString.boundedBinaryValue_eq]
    dsimp only [singleRoundCheck]
    split_ifs with hz
    · have hz' : pcpRoundClause Φ (List.ofFn w) i.val <
          (gapThreeSATReduction Φ).clauses.length := by
        rw [hrc, Nat.min_eq_right hz.le]; exact hz
      have hz_eq : pcpRoundClause Φ (List.ofFn w) i.val =
          Cslib.BitString.binaryValue (List.ofFn (Cslib.BitString.block w i)) := by
        rw [hrc, Nat.min_eq_right hz.le]
      simp only [hz', ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hround
      have hq0 : pcpQuery Φ (List.ofFn w)
          ⟨3 * i.val, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i.val]'hz').1.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i.val) / 3 = i.val := by omega
        have hm0 : (3 * i.val) % 3 = 0 := by omega
        rw [hd]; simp only [hz', hm0, ↓reduceIte, _root_.Computability.clauseLit1Var_of_lt hz']
      have hq1 : pcpQuery Φ (List.ofFn w)
          ⟨3 * i.val + 1, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ
            (List.ofFn w) i.val]'hz').2.1.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i.val + 1) / 3 = i.val := by omega
        rw [hd]
        split_ifs <;> first
          | exact _root_.Computability.clauseLit2Var_of_lt hz'
          | omega
      have hq2 : pcpQuery Φ (List.ofFn w)
          ⟨3 * i.val + 2, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ
            (List.ofFn w) i.val]'hz').2.2.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i.val + 2) / 3 = i.val := by omega
        rw [hd]
        split_ifs <;> first
          | exact _root_.Computability.clauseLit3Var_of_lt hz'
          | omega
      have hf0 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i.val, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i.val]'hz').1.1 :=
        Fin.ext hq0
      have hf1 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i.val + 1, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i.val]'hz').2.1.1 :=
        Fin.ext hq1
      have hf2 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i.val + 2, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i.val]'hz').2.2.1 :=
        Fin.ext hq2
      have hg0 := hget i.val i.isLt 0 (by omega); simp only [Nat.add_zero] at hg0
      rw [hg0, hget i.val i.isLt 1 (by omega), hget i.val i.isLt 2 (by omega)] at hround
      simp only [_root_.Computability.clauseLit1Pol_of_lt hz',
        _root_.Computability.clauseLit2Pol_of_lt hz',
        _root_.Computability.clauseLit3Pol_of_lt hz'] at hround
      have hsat' :
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i.val]'hz').Satisfies
            π := by
        rw [_root_.Computability.ThreeSATClause.satisfies_iff]
        rcases hround with (h1 | h2) | h3
        · left; rwa [hf0] at h1
        · right; left; rwa [hf1] at h2
        · right; right; rwa [hf2] at h3
      exact decide_eq_true (by simp only [hz_eq] at hsat'; exact hsat')
    · rfl
  · let iFin : Fin pcpRepeatCount := ⟨i, hi⟩
    have hround := h iFin
    dsimp only [pcpRoundAccept]
    have hrow : Cslib.BitString.listRow r1 i (List.ofFn w) =
        List.ofFn (Cslib.BitString.block w iFin) := by
      rw [Cslib.BitString.listRow_eq_ofFn (count := pcpRepeatCount) r1 iFin (List.ofFn w),
        Cslib.BitString.ofList_ofFn]
    have hrc : pcpRoundClause Φ (List.ofFn w) i =
        min (gapThreeSATReduction Φ).clauses.length
          (Cslib.BitString.binaryValue (List.ofFn (Cslib.BitString.block w iFin))) := by
      dsimp only [pcpRoundClause]
      change Cslib.BitString.boundedBinaryValue (gapThreeSATReduction Φ).clauses.length
        (Cslib.BitString.listRow r1 i (List.ofFn w)) = _
      rw [hrow, Cslib.BitString.boundedBinaryValue_eq]
    split_ifs with hz
    · have hz_bin : Cslib.BitString.binaryValue (List.ofFn (Cslib.BitString.block w iFin)) <
          (gapThreeSATReduction Φ).clauses.length := by
        rw [hrc] at hz
        by_contra hge
        have hle := Nat.le_of_not_lt hge
        rw [Nat.min_eq_left hle] at hz
        exact (lt_irrefl _) hz
      have hz_eq : pcpRoundClause Φ (List.ofFn w) i =
          Cslib.BitString.binaryValue (List.ofFn (Cslib.BitString.block w iFin)) := by
        rw [hrc, Nat.min_eq_right hz_bin.le]
      dsimp only [singleRoundCheck] at hround
      rw [dite_eq_left_of_eq_true (eq_true hz_bin), decide_eq_true_eq] at hround
      have hsat' :
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).Satisfies π := by
        simp only [hz_eq]; exact hround
      rw [_root_.Computability.ThreeSATClause.satisfies_iff] at hsat'
      have hq0 : pcpQuery Φ (List.ofFn w) ⟨3 * i, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).1.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i) / 3 = i := by omega
        have hm0 : (3 * i) % 3 = 0 := by omega
        rw [hd]; simp only [hz, hm0, ↓reduceIte, _root_.Computability.clauseLit1Var_of_lt hz]
      have hq1 : pcpQuery Φ (List.ofFn w) ⟨3 * i + 1, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).2.1.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i + 1) / 3 = i := by omega
        rw [hd]
        split_ifs <;> first
          | exact _root_.Computability.clauseLit2Var_of_lt hz
          | omega
      have hq2 : pcpQuery Φ (List.ofFn w) ⟨3 * i + 2, by rw [pcpQueryCount_def]; omega⟩ =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).2.2.1.val := by
        dsimp only [pcpQuery]
        have hd : (3 * i + 2) / 3 = i := by omega
        rw [hd]
        split_ifs <;> first
          | exact _root_.Computability.clauseLit3Var_of_lt hz
          | omega
      have hf0 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).1.1 :=
        Fin.ext hq0
      have hf1 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i + 1, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).2.1.1 :=
        Fin.ext hq1
      have hf2 : (⟨pcpQuery Φ (List.ofFn w) ⟨3 * i + 2, by rw [pcpQueryCount_def]; omega⟩,
          pcpQuery_lt Φ (List.ofFn w) _⟩ : Fin (gapThreeSATReduction Φ).numVars) =
          ((gapThreeSATReduction Φ).clauses[pcpRoundClause Φ (List.ofFn w) i]'hz).2.2.1 :=
        Fin.ext hq2
      have hg0 := hget i hi 0 (by omega); simp only [Nat.add_zero] at hg0
      rw [hg0, hget i hi 1 (by omega), hget i hi 2 (by omega)]
      simp only [Bool.or_eq_true, beq_iff_eq,
        _root_.Computability.clauseLit1Pol_of_lt hz,
        _root_.Computability.clauseLit2Pol_of_lt hz,
        _root_.Computability.clauseLit3Pol_of_lt hz]
      rcases hsat' with h1 | h2 | h3
      · left; left; rwa [hf0]
      · left; right; rwa [hf1]
      · right; rwa [hf2]
    · rfl

private lemma expect_prod_eq_pow {α : Type*} [Fintype α] (t : ℕ) (g : α → ℝ) :
    (𝔼 u : (Fin t → α), ∏ i : Fin t, g (u i)) = (𝔼 a : α, g a) ^ t := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_pow]
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 1
  have hps := Finset.prod_univ_sum (fun (_ : Fin t) ↦ (Finset.univ : Finset α)) (fun _ a ↦ g a)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
  rw [hps]
  rfl

private lemma two_pow_clog_two_lt_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm2
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := lt_of_not_ge fun hle ↦ by
      have hclog := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
      omega
    calc 2 ^ Nat.clog 2 m
        = 2 ^ (Nat.clog 2 m - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (Nat.clog 2 m - 1) := by rw [pow_succ']
      _ < 2 * m := by omega

private noncomputable def binaryValueEquivFin (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) :=
  Equiv.ofBijective
    (fun u ↦ ⟨Cslib.BitString.binaryValue (List.ofFn u), by
      simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn u)⟩)
    ⟨fun u v h ↦ by
        have hv : Cslib.BitString.binaryValue (List.ofFn u) =
            Cslib.BitString.binaryValue (List.ofFn v) := congrArg Fin.val h
        have hlen : (List.ofFn u).length = (List.ofFn v).length := by simp
        exact List.ofFn_injective
          (Cslib.BitString.binaryValue_injective_of_length_eq hlen hv),
      fun z ↦ by
        obtain ⟨u, hu⟩ := Cslib.BitString.exists_binaryValue_eq z.isLt
        exact ⟨u, Fin.ext hu⟩⟩

private lemma binaryValueEquivFin_apply (r : ℕ) (u : Fin r → Bool) :
    (binaryValueEquivFin r u).1 = Cslib.BitString.binaryValue (List.ofFn u) := rfl

private lemma singleRound_expect_le (Φ : _root_.Computability.ThreeSATInstance)
    (hΦ : ¬ Φ.IsSatisfiable)
    (π : Fin (gapThreeSATReduction Φ).numVars → Bool) :
    (𝔼 u : (Fin (Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool),
        if singleRoundCheck Φ π u then (1 : ℝ) else 0) ≤
      1 - gapThreeSATConstant / 2 := by
  let Ψ := gapThreeSATReduction Φ
  let m := Ψ.clauses.length
  let r1 := Nat.clog 2 m
  have hm_pos : 1 ≤ m := one_le_clauses_gapThreeSATReduction Φ
  have hm_le : m ≤ 2 ^ r1 := Nat.le_pow_clog (by decide) m
  have hpow_lt : 2 ^ r1 < 2 * m := two_pow_clog_two_lt_two_mul hm_pos
  have hgap : gapThreeSATConstant ≤ (threeSATUnsatCount Ψ π : ℝ) / (m : ℝ) := by
    have h1 := gapThreeSATConstant_le_unsatVal_gapThreeSATReduction hΦ
    have h2 : threeSATUnsatVal Ψ ≤ threeSATUnsatFrac Ψ π := by
      rw [threeSATUnsatVal_def]
      exact Finset.inf'_le (threeSATUnsatFrac Ψ) (Finset.mem_univ π)
    have h3 : threeSATUnsatFrac Ψ π = (threeSATUnsatCount Ψ π : ℝ) / (m : ℝ) := by
      rw [threeSATUnsatFrac_def]
      split_ifs with hm0
      · exact absurd hm0 (by omega)
      · rfl
    exact (h1.trans h2).trans_eq h3
  have hsum_split :
      (∑ u : Fin r1 → Bool, (if singleRoundCheck Φ π u then (1 : ℝ) else 0)) +
        (∑ u : Fin r1 → Bool, (if singleRoundCheck Φ π u then (0 : ℝ) else 1)) =
      (2 ^ r1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ u : Fin r1 → Bool,
        (if singleRoundCheck Φ π u then (1 : ℝ) else 0) +
          (if singleRoundCheck Φ π u then (0 : ℝ) else 1) = (1 : ℝ) := fun u ↦ by
      cases singleRoundCheck Φ π u <;> norm_num
    simp [h1]
  have hcard_false :
      (Finset.univ.filter fun u : Fin r1 → Bool ↦ singleRoundCheck Φ π u = false).card =
        threeSATUnsatCount Ψ π := by
    rw [← Finset.card_map (binaryValueEquivFin r1).toEmbedding]
    have himg : (Finset.univ.filter fun u : Fin r1 → Bool ↦ singleRoundCheck Φ π u = false).map
        (binaryValueEquivFin r1).toEmbedding =
        (Finset.univ.filter fun j : Fin m ↦ !decide ((Ψ.clauses[j.1]'j.isLt).Satisfies π)).map
          (Fin.castLEEmb hm_le) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Fin.castLEEmb_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        dsimp only [singleRoundCheck] at hu
        split_ifs at hu with hz
        · exact ⟨⟨Cslib.BitString.binaryValue (List.ofFn u), hz⟩,
            by simpa using hu, Fin.ext rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨u, hu⟩ := Cslib.BitString.exists_binaryValue_eq (lt_of_lt_of_le j.isLt hm_le)
        refine ⟨u, ?_, Fin.ext (by simp [binaryValueEquivFin_apply, hu])⟩
        dsimp only [singleRoundCheck]
        have hj' : Cslib.BitString.binaryValue (List.ofFn u) < Ψ.clauses.length := by
          rw [hu]; exact j.isLt
        rw [dite_eq_left_of_eq_true (eq_true hj'), decide_eq_false_iff_not]
        intro hsat
        have hsat' : (Ψ.clauses[j.1]'j.isLt).Satisfies π := by
          simpa only [hu] using hsat
        exact absurd hsat' (by simpa [Bool.not_eq_true] using hj)
    rw [himg, Finset.card_map, threeSATUnsatCount_def]
    clear himg hsum_split hgap hpow_lt hm_le hm_pos
    have hcnt : ∀ (l : List (_root_.Computability.ThreeSATClause Ψ.numVars)),
        (Finset.univ.filter fun j : Fin l.length ↦ !decide ((l[j.1]'j.isLt).Satisfies π)).card =
          l.countP (fun c ↦ !decide (c.Satisfies π)) := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ih =>
        rw [List.countP_cons, Finset.card_filter]
        change (∑ j : Fin (cs.length + 1),
          if (!decide (((c :: cs)[j.1]'j.isLt).Satisfies π)) = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          ← Finset.card_filter, ih]
        simp [Nat.add_comm]
    exact hcnt Ψ.clauses
  have hfalse_sum :
      (∑ u : Fin r1 → Bool, (if singleRoundCheck Φ π u then (0 : ℝ) else 1)) =
        (threeSATUnsatCount Ψ π : ℝ) := by
    have : ∀ u : Fin r1 → Bool,
        (if singleRoundCheck Φ π u then (0 : ℝ) else (1 : ℝ)) =
          if singleRoundCheck Φ π u = false then 1 else 0 := fun u ↦ by
      cases singleRoundCheck Φ π u <;> simp
    simp_rw [this, Finset.sum_boole, hcard_false]
  have htrue_sum :
      (∑ u : Fin r1 → Bool, (if singleRoundCheck Φ π u then (1 : ℝ) else 0)) =
        (2 ^ r1 : ℝ) - (threeSATUnsatCount Ψ π : ℝ) := by
    linarith
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, htrue_sum]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r1 := by positivity
  have hdiv_ge : gapThreeSATConstant / 2 ≤ (threeSATUnsatCount Ψ π : ℝ) / (2 : ℝ) ^ r1 := by
    have h2m : (2 : ℝ) ^ r1 ≤ 2 * (m : ℝ) := by exact_mod_cast hpow_lt.le
    calc gapThreeSATConstant / 2
        ≤ ((threeSATUnsatCount Ψ π : ℝ) / (m : ℝ)) / 2 := by gcongr
      _ = (threeSATUnsatCount Ψ π : ℝ) / (2 * (m : ℝ)) := by ring
      _ ≤ (threeSATUnsatCount Ψ π : ℝ) / (2 : ℝ) ^ r1 := by gcongr
  rw [sub_div, div_self hpow_pos.ne']
  linarith

private lemma one_sub_half_gap_pow_le_half :
    (1 - gapThreeSATConstant / 2) ^ pcpRepeatCount ≤ (1 / 2 : ℝ) := by
  let x : ℝ := gapThreeSATConstant / 2
  have hx_pos : 0 < x := by dsimp only [x]; rw [gapThreeSATConstant_def]; norm_num
  have h1mx_nonneg : 0 ≤ 1 - x := by dsimp only [x]; rw [gapThreeSATConstant_def]; norm_num
  have h1px_pos : 0 < 1 + x := by linarith
  have hle_inv : 1 - x ≤ 1 / (1 + x) :=
    (le_div_iff₀ h1px_pos).mpr (by nlinarith [sq_nonneg x])
  have hbern : (2 : ℝ) ≤ (1 + x) ^ pcpRepeatCount := by
    have hmul : (pcpRepeatCount : ℝ) * x = 1 := by
      dsimp only [x]; rw [pcpRepeatCount_def, gapThreeSATConstant_def]; norm_num
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) pcpRepeatCount
    linarith
  calc (1 - x) ^ pcpRepeatCount
      ≤ (1 / (1 + x)) ^ pcpRepeatCount := pow_le_pow_left₀ h1mx_nonneg hle_inv _
    _ = ((1 + x) ^ pcpRepeatCount)⁻¹ := by rw [one_div, inv_pow]
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
    _ = 1 / 2 := by norm_num

/-- Completeness of `pcpVerifierThreeSAT`: whenever `gapThreeSATReduction Φ` is satisfiable,
`pcpVerifierThreeSAT.maxAcceptProb Φ` is at least `1`. -/
theorem maxAcceptProb_pcpVerifierThreeSAT_ge_one
    (Φ : _root_.Computability.ThreeSATInstance)
    (hΦ : (gapThreeSATReduction Φ).IsSatisfiable) :
    1 ≤ pcpVerifierThreeSAT.maxAcceptProb Φ := by
  obtain ⟨π, hπ⟩ := hΦ
  have hle : pcpVerifierThreeSAT.acceptProb Φ π ≤ pcpVerifierThreeSAT.maxAcceptProb Φ :=
    _root_.Computability.PCPVerifier.acceptProb_le_maxAcceptProb pcpVerifierThreeSAT Φ π
  have hdef := _root_.Computability.PCPVerifier.acceptProb_def pcpVerifierThreeSAT Φ π
  change pcpVerifierThreeSAT.acceptProb Φ π =
      (𝔼 w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
        if pcpAccept Φ (List.ofFn w)
            (List.ofFn fun j : Fin pcpQueryCount ↦
              π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) then
          (1 : ℝ)
        else 0) at hdef
  have hev :
      ∀ w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
        (if pcpAccept Φ (List.ofFn w)
            (List.ofFn fun j : Fin pcpQueryCount ↦
              π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) then
          (1 : ℝ)
        else 0) = 1 := by
    intro w
    have htrue : pcpAccept Φ (List.ofFn w)
        (List.ofFn fun j : Fin pcpQueryCount ↦
          π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) = true := by
      rw [evalOnCoins_pcpVerifierThreeSAT_eq_true_iff]
      intro i
      dsimp only [singleRoundCheck]
      split_ifs with hz
      · exact decide_eq_true (hπ _ (List.getElem_mem hz))
      · rfl
    simp [htrue]
  have hone : pcpVerifierThreeSAT.acceptProb Φ π = 1 := by
    rw [hdef]
    simp_rw [hev]
    simp
  exact hone.symm.trans_le hle

/-- Soundness of `pcpVerifierThreeSAT`: whenever `Φ` is unsatisfiable,
`pcpVerifierThreeSAT.maxAcceptProb Φ ≤ 1 / 2`. -/
theorem maxAcceptProb_pcpVerifierThreeSAT_le_half
    (Φ : _root_.Computability.ThreeSATInstance) (hΦ : ¬ Φ.IsSatisfiable) :
    pcpVerifierThreeSAT.maxAcceptProb Φ ≤ 1 / 2 := by
  rw [_root_.Computability.PCPVerifier.maxAcceptProb_le_iff]
  intro π
  have hdef := _root_.Computability.PCPVerifier.acceptProb_def pcpVerifierThreeSAT Φ π
  change pcpVerifierThreeSAT.acceptProb Φ π =
      (𝔼 w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
        if pcpAccept Φ (List.ofFn w)
            (List.ofFn fun j : Fin pcpQueryCount ↦
              π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) then
          (1 : ℝ)
        else 0) at hdef
  rw [hdef]
  have hind :
      ∀ w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
        (if pcpAccept Φ (List.ofFn w)
            (List.ofFn fun j : Fin pcpQueryCount ↦
              π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) then
          (1 : ℝ)
        else 0) =
          ∏ i : Fin pcpRepeatCount,
            (if singleRoundCheck Φ π (Cslib.BitString.block w i) then (1 : ℝ) else 0) := by
    intro w
    by_cases h : pcpAccept Φ (List.ofFn w)
        (List.ofFn fun j : Fin pcpQueryCount ↦
          π ⟨pcpQuery Φ (List.ofFn w) j, pcpQuery_lt Φ (List.ofFn w) j⟩) = true
    · have h' := (evalOnCoins_pcpVerifierThreeSAT_eq_true_iff Φ π w).mp h
      simp [h, h']
    · have h' : ¬ ∀ i : Fin pcpRepeatCount,
          singleRoundCheck Φ π (Cslib.BitString.block w i) = true :=
        fun hall ↦ h ((evalOnCoins_pcpVerifierThreeSAT_eq_true_iff Φ π w).mpr hall)
      push Not at h'
      rcases h' with ⟨i₀, hi₀⟩
      have hfalse : singleRoundCheck Φ π (Cslib.BitString.block w i₀) = false :=
        Bool.eq_false_iff.mpr hi₀
      have hprod : (∏ i : Fin pcpRepeatCount,
          (if singleRoundCheck Φ π (Cslib.BitString.block w i) then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hfalse])
      simp [h, hprod]
  simp_rw [hind]
  have hequiv :
      (𝔼 w : Fin (pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
          ∏ i : Fin pcpRepeatCount,
            (if singleRoundCheck Φ π (Cslib.BitString.block w i) then (1 : ℝ) else 0)) =
        (𝔼 u : Fin pcpRepeatCount →
            (Fin (Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool),
          ∏ i : Fin pcpRepeatCount, (if singleRoundCheck Φ π (u i) then (1 : ℝ) else 0)) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    congr 1
    · have hsum := (Equiv.sum_comp (Cslib.BitString.blocksEquiv (m := pcpRepeatCount)
          (k := Nat.clog 2 (gapThreeSATReduction Φ).clauses.length)).symm
          (fun w ↦ ∏ i : Fin pcpRepeatCount,
            (if singleRoundCheck Φ π (Cslib.BitString.block w i) then (1 : ℝ) else 0))).symm
      simpa only [Cslib.BitString.block_blocksEquiv_symm] using hsum
    · rw [Finset.card_univ, Finset.card_univ,
        Fintype.card_congr (Cslib.BitString.blocksEquiv (m := pcpRepeatCount)
          (k := Nat.clog 2 (gapThreeSATReduction Φ).clauses.length))]
  rw [hequiv, expect_prod_eq_pow pcpRepeatCount
    (fun a ↦ if singleRoundCheck Φ π a then (1 : ℝ) else 0)]
  have hs_nonneg : 0 ≤
      𝔼 a : Fin (Nat.clog 2 (gapThreeSATReduction Φ).clauses.length) → Bool,
        if singleRoundCheck Φ π a then (1 : ℝ) else 0 := by
    rw [Finset.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ hs_nonneg (singleRound_expect_le Φ hΦ π) _).trans
    one_sub_half_gap_pow_le_half

/-- **Unconditional PCP membership for 3-SAT**: `threeSATLanguage` belongs to
$\mathrm{PCP}_{1, 1/2}[O(\log n), q]$ with universal constant query count `pcpQueryCount`. -/
theorem threeSATLanguage_inLogPCP :
    _root_.Computability.InLogPCP _root_.Computability.encodeThreeSAT
      pcpQueryCount 1 (1 / 2) _root_.Computability.threeSATLanguage := by
  obtain ⟨C₀, c₀, hsz⟩ := exists_poly_size_gapThreeSATReduction
  obtain ⟨D, hD⟩ := _root_.Computability.log_poly_le_linear_log
    (Polynomial.C C₀ * (Polynomial.X + 1) ^ c₀)
  refine ⟨pcpRepeatCount * (D + 1), pcpVerifierThreeSAT, fun Φ ↦ ?_, fun Φ hΦ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hm_le : (gapThreeSATReduction Φ).clauses.length ≤
        C₀ * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c₀ := (hsz Φ).2.1
    have hclog_le : Nat.clog 2 (gapThreeSATReduction Φ).clauses.length ≤
        Nat.log 2 (C₀ * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c₀) + 1 := by
      refine (Nat.clog_mono_right 2 hm_le).trans ?_
      rw [Nat.clog_le_iff_le_pow (by decide)]
      exact (Nat.lt_pow_succ_log_self (by decide) _).le
    have hlog_eval :
        Nat.log 2 (C₀ * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c₀) ≤
          D * Nat.log 2 (_root_.Computability.encodeThreeSAT Φ).length + D := by
      simpa using hD (_root_.Computability.encodeThreeSAT Φ).length
    have hr1 : Nat.clog 2 (gapThreeSATReduction Φ).clauses.length ≤
        (D + 1) * Nat.log 2 (_root_.Computability.encodeThreeSAT Φ).length + (D + 1) := by
      nlinarith [Nat.zero_le (Nat.log 2 (_root_.Computability.encodeThreeSAT Φ).length)]
    rw [pcpVerifierThreeSAT_numCoins]
    calc pcpRepeatCount * Nat.clog 2 (gapThreeSATReduction Φ).clauses.length
        ≤ pcpRepeatCount *
            ((D + 1) * Nat.log 2 (_root_.Computability.encodeThreeSAT Φ).length + (D + 1)) :=
          Nat.mul_le_mul_left _ hr1
      _ = pcpRepeatCount * (D + 1) * Nat.log 2 (_root_.Computability.encodeThreeSAT Φ).length +
            pcpRepeatCount * (D + 1) := by ring
  · exact maxAcceptProb_pcpVerifierThreeSAT_ge_one Φ
      ((satisfiable_gapThreeSATReduction_iff Φ).mpr hΦ)
  · exact maxAcceptProb_pcpVerifierThreeSAT_le_half Φ hΦ

/-- **The PCP theorem (`NP = PCP_{1, 1/2}[O(log n), O(1)]`)**: for every finite-alphabet encoding
`ea : α → List αΓ` and every language `L : Set α`, `L` lies in `InNP ea L` if and only if `L`
lies in `InLogPCP ea pcpQueryCount 1 (1 / 2) L`. -/
theorem inNP_iff_inLogPCP {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    _root_.Computability.InNP ea L ↔
      _root_.Computability.InLogPCP ea pcpQueryCount 1 (1 / 2) L :=
  _root_.Computability.inNP_iff_inLogPCP_of_threeSAT (by norm_num) threeSATLanguage_inLogPCP L

/-! ### Non-Vacuity Witnesses -/

example : _root_.Computability.satWitnessThreeSAT ∈ GapThreeSATYes :=
  _root_.Computability.satWitnessThreeSAT_mem

example : gapThreeSATReduction _root_.Computability.satWitnessThreeSAT ∈ GapThreeSATYes :=
  (satisfiable_gapThreeSATReduction_iff _).mpr _root_.Computability.satWitnessThreeSAT_mem

example : gapThreeSATReduction _root_.Computability.unsatWitnessThreeSAT ∈
    GapThreeSATNo gapThreeSATConstant :=
  gapThreeSATConstant_le_unsatVal_gapThreeSATReduction
    _root_.Computability.unsatWitnessThreeSAT_not_mem

example : 1 ≤ (gapThreeSATReduction _root_.Computability.satWitnessThreeSAT).numVars ∧
    1 ≤ (gapThreeSATReduction _root_.Computability.satWitnessThreeSAT).clauses.length :=
  ⟨one_le_numVars_gapThreeSATReduction _, one_le_clauses_gapThreeSATReduction _⟩

example : pcpVerifierThreeSAT.maxAcceptProb _root_.Computability.satWitnessThreeSAT = 1 := by
  have hsat := (satisfiable_gapThreeSATReduction_iff
    _root_.Computability.satWitnessThreeSAT).mpr _root_.Computability.satWitnessThreeSAT_mem
  exact le_antisymm (pcpVerifierThreeSAT.maxAcceptProb_mem_Icc _).2
    (maxAcceptProb_pcpVerifierThreeSAT_ge_one _ hsat)

example : pcpVerifierThreeSAT.maxAcceptProb _root_.Computability.unsatWitnessThreeSAT ≤ 1 / 2 :=
  maxAcceptProb_pcpVerifierThreeSAT_le_half _ _root_.Computability.unsatWitnessThreeSAT_not_mem

end PaperLib.Complexity.PCP
