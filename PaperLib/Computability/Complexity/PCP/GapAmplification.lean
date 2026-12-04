/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ProbabilisticProof.UniqueGames
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
public import CslibFrontier.Computability.PCP.Encoded.Preprocess
public import CslibFrontier.Computability.PCP.Encoded.Power
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal

import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.PCP.Encoded.Size
import CslibFrontier.Computability.PCP.Encoded.Constraints
import CslibFrontier.Computability.PCP.PoweringBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Dinur's Combinatorial Gap Amplification and 3-SAT Constraint Graph Bridge

This module provides a self-contained textbook interface for Dinur's combinatorial gap amplification
proof of the PCP theorem, connecting `PaperLib`'s canonical finite-index 3-SAT instances
(`Computability.ThreeSATInstance`) and multi-stack promise NP-hardness
(`Computability.IsPromiseNPHard`) with the executable arithmetic gap-amplification pipeline in
`CslibFrontier` (`Cslib.PCP.Encoded.gapGraph`). All results are proved under standard Lean axioms.

## Main definitions

- **3-SAT unsatisfiability value**: `PaperLib.Complexity.PCP.threeSATUnsatCount`,
  `threeSATUnsatFrac`, `threeSATUnsatVal`, `threeSATMaxSatVal`.
- **3-SAT ↔ CNF bridge**: `PaperLib.Complexity.PCP.threeSATToCNF`, `cnfToThreeSAT`.
- **Dinur gap amplification parameters and reduction**: `PaperLib.Complexity.PCP.dinurAlphabetSize`,
  `dinurGap`, `dinurGapGraph`.

## Main results

- **Basic unsatisfiability value properties**: `PaperLib.Complexity.PCP.threeSATUnsatVal_mem_Icc`,
  `threeSATUnsatVal_eq_zero_iff`, `inv_length_le_threeSATUnsatVal_of_not_isSatisfiable`.
- **Semantic fidelity, polynomial-time computability, and hardness transfer**:
  `PaperLib.Complexity.PCP.satisfiable_threeSATToCNF_iff`, `unsatVal_threeSATToCNF_eq`,
  `computableInPolyTime_threeSATToCNF`, `cnfToThreeSAT_satisfiable_iff`,
  `unsatVal_le_threeSATUnsatVal_cnfToThreeSAT`, `computableInPolyTime_cnfToThreeSAT`,
  `isPromiseNPHard_of_cslib_npHard`.
- **Four-stage Dinur gap amplification specifications**:
  `PaperLib.Complexity.PCP.dinurDegreeReducePreprocess_spec`, `dinurPowering_spec`,
  `dinurAlphabetReduction_spec`, `dinurRound_spec`.
- **End-to-end constant-gap reduction and polynomial size blowup**:
  `PaperLib.Complexity.PCP.computableInPolyTime_dinurGapGraph`, `wellFormed_dinurGapGraph`,
  `satisfiable_dinurGapGraph_iff`, `dinurGap_le_unsatVal_dinurGapGraph`,
  `exists_poly_size_dinurGapGraph`, `isPromiseNPHard_gapTwoCSP`.

## References

- Irit Dinur, *The PCP theorem by gap amplification*, Journal of the ACM **54** (2007), no. 3,
  Article 12, 44 pp., DOI `10.1145/1236457.1236459`.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press (2009), DOI `10.1017/CBO9780511804090`, ISBN `978-0-521-42426-4`.
- Omer Reingold, Salil Vadhan, and Avi Wigderson, *Entropy waves, the zig-zag graph product, and
  new constant-degree expanders*, Annals of Mathematics **155** (2002), no. 1, 157–187,
  DOI `10.2307/3062153`.
- Stephen A. Cook, *The complexity of theorem-proving procedures*, Proceedings of the 3rd Annual
  ACM Symposium on Theory of Computing (STOC 1971), 151–158, DOI `10.1145/800157.805047`.

## Tags

PCP theorem, gap amplification, Dinur, 3-SAT, constraint graph, MAX-2CSP, promise NP-hardness
-/

public section

namespace PaperLib.Complexity.PCP

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM PaperLib.Computability

/-! ### Section 1: Unsatisfiability Value of Finite-Index 3-SAT -/

/-- The number of clauses of `Φ` falsified by the truth assignment `τ`. -/
def threeSATUnsatCount (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : ℕ :=
  Φ.clauses.countP fun c ↦ !decide (c.Satisfies τ)

/-- Definitional unfolding of `PaperLib.Complexity.PCP.threeSATUnsatCount`. -/
lemma threeSATUnsatCount_def (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    threeSATUnsatCount Φ τ = Φ.clauses.countP fun c ↦ !decide (c.Satisfies τ) := by rfl

/-- The fraction of clauses of `Φ` falsified by `τ`, guarded to `0` when `Φ.clauses` is empty. -/
noncomputable def threeSATUnsatFrac (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : ℝ :=
  if Φ.clauses.length = 0 then 0
  else (threeSATUnsatCount Φ τ : ℝ) / (Φ.clauses.length : ℝ)

/-- Definitional unfolding of `PaperLib.Complexity.PCP.threeSATUnsatFrac`. -/
lemma threeSATUnsatFrac_def (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    threeSATUnsatFrac Φ τ =
      if Φ.clauses.length = 0 then 0
      else (threeSATUnsatCount Φ τ : ℝ) / (Φ.clauses.length : ℝ) := by rfl

/-- The unsatisfiability value of `Φ`: the minimum falsified clause fraction over all assignments
`τ : Fin Φ.numVars → Bool`. -/
noncomputable def threeSATUnsatVal (Φ : _root_.Computability.ThreeSATInstance) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (threeSATUnsatFrac Φ)

/-- Definitional unfolding of `PaperLib.Complexity.PCP.threeSATUnsatVal`. -/
lemma threeSATUnsatVal_def (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATUnsatVal Φ = Finset.univ.inf' Finset.univ_nonempty (threeSATUnsatFrac Φ) := by rfl

/-- The maximum satisfaction value of `Φ`, defined as `1 - threeSATUnsatVal Φ`. -/
noncomputable def threeSATMaxSatVal (Φ : _root_.Computability.ThreeSATInstance) : ℝ :=
  1 - threeSATUnsatVal Φ

/-- Definitional unfolding of `PaperLib.Complexity.PCP.threeSATMaxSatVal`. -/
lemma threeSATMaxSatVal_def (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATMaxSatVal Φ = 1 - threeSATUnsatVal Φ := by rfl

private lemma threeSATUnsatFrac_eq_div (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    threeSATUnsatFrac Φ τ = (threeSATUnsatCount Φ τ : ℝ) / (Φ.clauses.length : ℝ) := by
  rw [threeSATUnsatFrac_def]; split_ifs with h <;> simp [h]

private lemma threeSATUnsatFrac_nonneg (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : 0 ≤ threeSATUnsatFrac Φ τ := by
  rw [threeSATUnsatFrac_def]; split_ifs <;> [exact le_rfl; positivity]

private lemma threeSATUnsatFrac_le_one (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : threeSATUnsatFrac Φ τ ≤ 1 := by
  rw [threeSATUnsatFrac_def]
  split_ifs with h
  · norm_num
  · have hle : threeSATUnsatCount Φ τ ≤ Φ.clauses.length := List.countP_le_length
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr (by exact_mod_cast hle)

private lemma exists_threeSATUnsatFrac_eq_unsatVal (Φ : _root_.Computability.ThreeSATInstance) :
    ∃ τ : Fin Φ.numVars → Bool, threeSATUnsatFrac Φ τ = threeSATUnsatVal Φ := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (threeSATUnsatFrac Φ)
  exact ⟨τ, hτ.symm⟩

private lemma threeSATUnsatCount_eq_zero_iff (Φ : _root_.Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    threeSATUnsatCount Φ τ = 0 ↔ ∀ c ∈ Φ.clauses, c.Satisfies τ := by
  rw [threeSATUnsatCount_def, List.countP_eq_zero]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · by_contra hns
    exact h c hc (by simp only [decide_eq_false_iff_not.mpr hns, Bool.not_false])
  · simp only [decide_eq_true_eq.mpr (h c hc), Bool.not_true, Bool.false_eq_true, not_false_eq_true]

/-- For every 3-SAT instance `Φ`, `threeSATUnsatVal Φ` lies in `[0, 1]`. -/
theorem threeSATUnsatVal_mem_Icc (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATUnsatVal Φ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨τ, hτ⟩ := exists_threeSATUnsatFrac_eq_unsatVal Φ
  rw [← hτ]
  exact ⟨threeSATUnsatFrac_nonneg Φ τ, threeSATUnsatFrac_le_one Φ τ⟩

/-- The unsatisfiability value of a 3-SAT instance vanishes if and only if it is satisfiable. -/
theorem threeSATUnsatVal_eq_zero_iff (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATUnsatVal Φ = 0 ↔ Φ.IsSatisfiable := by
  constructor
  · intro hzero
    obtain ⟨τ, hτ⟩ := exists_threeSATUnsatFrac_eq_unsatVal Φ
    rw [hzero, threeSATUnsatFrac_def] at hτ
    refine ⟨τ, ?_⟩
    by_cases hlen : Φ.clauses.length = 0
    · intro c hc; exact absurd (List.length_eq_zero_iff.mp hlen ▸ hc) (by simp)
    · simp only [hlen, ↓reduceIte] at hτ
      have hpos : (0 : ℝ) < (Φ.clauses.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hlen
      have hcnt : threeSATUnsatCount Φ τ = 0 := by
        exact_mod_cast (div_eq_zero_iff.mp hτ).resolve_right (ne_of_gt hpos)
      exact (threeSATUnsatCount_eq_zero_iff Φ τ).mp hcnt
  · rintro ⟨τ, hτ⟩
    have hle : threeSATUnsatVal Φ ≤ threeSATUnsatFrac Φ τ := by
      rw [threeSATUnsatVal_def]; exact Finset.inf'_le (threeSATUnsatFrac Φ) (Finset.mem_univ τ)
    have hge : 0 ≤ threeSATUnsatVal Φ := (threeSATUnsatVal_mem_Icc Φ).1
    have hcnt : threeSATUnsatCount Φ τ = 0 := (threeSATUnsatCount_eq_zero_iff Φ τ).mpr hτ
    have hfrac : threeSATUnsatFrac Φ τ = 0 := by
      rw [threeSATUnsatFrac_def, hcnt]; split_ifs <;> simp
    linarith

/-- Any unsatisfiable 3-SAT instance has nonempty clause list and unsatisfiability value at least
`1 / Φ.clauses.length`. -/
theorem inv_length_le_threeSATUnsatVal_of_not_isSatisfiable
    {Φ : _root_.Computability.ThreeSATInstance} (hΦ : ¬ Φ.IsSatisfiable) :
    0 < Φ.clauses.length ∧ (Φ.clauses.length : ℝ)⁻¹ ≤ threeSATUnsatVal Φ := by
  have hlen : 0 < Φ.clauses.length := by
    by_contra h
    have hempty : Φ.clauses = [] := List.length_eq_zero_iff.mp (by omega)
    exact hΦ ⟨fun _ ↦ false, fun c hc ↦ by simp [hempty] at hc⟩
  refine ⟨hlen, ?_⟩
  obtain ⟨τ, hτ⟩ := exists_threeSATUnsatFrac_eq_unsatVal Φ
  rw [← hτ, threeSATUnsatFrac_def]
  simp only [Nat.ne_of_gt hlen, ↓reduceIte]
  have hcnt : 1 ≤ threeSATUnsatCount Φ τ := by
    by_contra h
    exact hΦ ⟨τ, (threeSATUnsatCount_eq_zero_iff Φ τ).mp (by omega)⟩
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)

/-! #### Concrete Witnesses for Section 1 -/

example : threeSATUnsatVal _root_.Computability.satWitnessThreeSAT = 0 :=
  (threeSATUnsatVal_eq_zero_iff _).mpr _root_.Computability.satWitnessThreeSAT_mem

example : threeSATUnsatVal _root_.Computability.unsatWitnessThreeSAT = 1 / 2 := by
  have hval : ∀ τ : Fin _root_.Computability.unsatWitnessThreeSAT.numVars → Bool,
      threeSATUnsatFrac _root_.Computability.unsatWitnessThreeSAT τ = 1 / 2 := by
    intro τ
    rw [threeSATUnsatFrac_def, threeSATUnsatCount_def]
    dsimp only [_root_.Computability.unsatWitnessThreeSAT] at τ ⊢
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
      List.countP_cons, List.countP_nil]
    cases h : τ 0 <;> simp [_root_.Computability.ThreeSATClause.satisfies_iff, h]
  obtain ⟨τ, hτ⟩ := exists_threeSATUnsatFrac_eq_unsatVal _root_.Computability.unsatWitnessThreeSAT
  rw [← hτ, hval τ]

/-! ### Section 2: `ThreeSATInstance` ↔ `Cslib.Logic.PL.CNF ℕ` Bridge & Hardness Transfer -/

/-- Translate a finite-index 3-SAT instance `Φ` into an exact 3-CNF formula over `ℕ`. -/
def threeSATToCNF (Φ : _root_.Computability.ThreeSATInstance) : CNF ℕ :=
  Φ.clauses.map fun ((v₁, p₁), (v₂, p₂), (v₃, p₃)) ↦
    [(v₁.val, p₁), (v₂.val, p₂), (v₃.val, p₃)]

/-- Definitional unfolding of `PaperLib.Complexity.PCP.threeSATToCNF`. -/
lemma threeSATToCNF_def (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATToCNF Φ =
      Φ.clauses.map fun ((v₁, p₁), (v₂, p₂), (v₃, p₃)) ↦
        [(v₁.val, p₁), (v₂.val, p₂), (v₃.val, p₃)] := by rfl

private def toFinLit (N : ℕ) (hN : 0 < N) (l : Literal ℕ) :
    _root_.Computability.ThreeSATLiteral N :=
  if h : l.1 < N then (⟨l.1, h⟩, l.2) else (⟨0, hN⟩, l.2)

private def padClauseToThreeSAT (N : ℕ) (hN : 0 < N) (c : Clause ℕ) :
    _root_.Computability.ThreeSATClause N :=
  let l₁ := c.getD 0 (0, true)
  let l₂ := if c.length ≤ 1 then l₁ else c.getD 1 (0, true)
  let l₃ := if c.length ≤ 2 then l₂ else c.getD 2 (0, true)
  (toFinLit N hN l₁, toFinLit N hN l₂, toFinLit N hN l₃)

/-- Translate a propositional CNF formula `φ` over `ℕ` into a finite-index 3-SAT instance by
compacting variables, guarding empty clauses with `Computability.unsatWitnessThreeSAT`, and
padding 1- and 2-literal clauses by repeating the last literal. -/
def cnfToThreeSAT (φ : CNF ℕ) : _root_.Computability.ThreeSATInstance :=
  if φ.any List.isEmpty then
    _root_.Computability.unsatWitnessThreeSAT
  else
    let N := max 1 φ.vars.length
    have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩

/-- `threeSATToCNF` preserves the number of clauses. -/
@[simp, grind =]
theorem threeSATToCNF_length (Φ : _root_.Computability.ThreeSATInstance) :
    (threeSATToCNF Φ).length = Φ.clauses.length := by simp [threeSATToCNF]

/-- Every clause of `threeSATToCNF Φ` has exact length `3`. -/
theorem threeSATToCNF_exact_three (Φ : _root_.Computability.ThreeSATInstance) :
    ∀ c ∈ threeSATToCNF Φ, c.length = 3 := by
  intro c hc
  rw [threeSATToCNF, List.mem_map] at hc
  rcases hc with ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, -, rfl⟩
  rfl

private lemma clause_eval_threeSATToCNF_iff {n : ℕ}
    (c : _root_.Computability.ThreeSATClause n) (σ : ℕ → Bool) :
    Clause.eval σ [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)] = true ↔
      c.Satisfies (fun i ↦ σ i.val) := by
  rcases c with ⟨⟨v₁, p₁⟩, ⟨v₂, p₂⟩, ⟨v₃, p₃⟩⟩
  simp [Clause.eval, Literal.eval, _root_.Computability.ThreeSATClause.Satisfies]

private lemma countUnsat_threeSATToCNF_eq (Φ : _root_.Computability.ThreeSATInstance)
    (σ : ℕ → Bool) :
    (threeSATToCNF Φ).countUnsat σ = threeSATUnsatCount Φ (fun i ↦ σ i.val) := by
  rw [CNF.countUnsat, threeSATToCNF, List.countP_map, threeSATUnsatCount_def]
  congr 1; funext c
  have hiff := clause_eval_threeSATToCNF_iff c σ
  change (!Clause.eval σ [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)]) =
    !decide (c.Satisfies (fun i ↦ σ i.val))
  by_cases h :
      Clause.eval σ [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)] = true
  · rw [h, decide_eq_true_eq.mpr (hiff.mp h)]
  · rw [Bool.eq_false_iff.mpr h, decide_eq_false_iff_not.mpr fun hs ↦ h (hiff.mpr hs)]

/-- `threeSATToCNF` preserves satisfiability. -/
theorem satisfiable_threeSATToCNF_iff (Φ : _root_.Computability.ThreeSATInstance) :
    (threeSATToCNF Φ).Satisfiable ↔ Φ.IsSatisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i ↦ σ i.val, fun c hc ↦ ?_⟩
    have hmem : [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)] ∈
        threeSATToCNF Φ := by
      rw [threeSATToCNF, List.mem_map]
      exact ⟨c, hc, by rcases c with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl⟩
    exact (clause_eval_threeSATToCNF_iff c σ).mp ((CNF.eval_eq_true_iff σ _).mp hσ _ hmem)
  · rintro ⟨τ, hτ⟩
    let σ : ℕ → Bool := fun v ↦ if h : v < Φ.numVars then τ ⟨v, h⟩ else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ _).mpr fun c hc ↦ ?_⟩
    rw [threeSATToCNF, List.mem_map] at hc
    rcases hc with ⟨⟨⟨v₁, p₁⟩, ⟨v₂, p₂⟩, ⟨v₃, p₃⟩⟩, hcmem, rfl⟩
    have hres : (fun i : Fin Φ.numVars ↦ σ i.val) = τ := by funext i; simp [σ, i.isLt]
    exact (clause_eval_threeSATToCNF_iff _ σ).mpr (hres ▸ hτ _ hcmem)

/-- `threeSATToCNF` preserves the exact unsatisfiability value. -/
theorem unsatVal_threeSATToCNF_eq (Φ : _root_.Computability.ThreeSATInstance) :
    (threeSATToCNF Φ).unsatVal = threeSATUnsatVal Φ := by
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := exists_threeSATUnsatFrac_eq_unsatVal Φ
    let σ : ℕ → Bool := fun v ↦ if h : v < Φ.numVars then τ ⟨v, h⟩ else false
    have hres : (fun i : Fin Φ.numVars ↦ σ i.val) = τ := by funext i; simp [σ, i.isLt]
    calc (threeSATToCNF Φ).unsatVal
        ≤ ((threeSATToCNF Φ).countUnsat σ : ℝ) / (threeSATToCNF Φ).length :=
          CNF.unsatVal_le _ σ
      _ = (threeSATUnsatCount Φ τ : ℝ) / (Φ.clauses.length : ℝ) := by
          rw [countUnsat_threeSATToCNF_eq, hres, threeSATToCNF_length]
      _ = threeSATUnsatFrac Φ τ := (threeSATUnsatFrac_eq_div Φ τ).symm
      _ = threeSATUnsatVal Φ := hτ
  · rw [CNF.le_unsatVal_iff]
    intro σ
    rw [countUnsat_threeSATToCNF_eq, threeSATToCNF_length, ← threeSATUnsatFrac_eq_div,
      threeSATUnsatVal_def]
    exact Finset.inf'_le (threeSATUnsatFrac Φ) (Finset.mem_univ (fun i : Fin Φ.numVars ↦ σ i.val))

/-! #### Polynomial-Time Bridge Helpers -/

private def encodeUnaryTokenList (xs : List ℕ) : List Bool :=
  xs.flatMap fun d ↦ List.replicate d true ++ [false]

private lemma hasCslibEncoding_unaryTokenList :
    HasCslibEncoding encodeUnaryTokenList (encList encUnary) :=
  HasCslibEncoding.of_unaryTokenList fun _ ↦ rfl

private def threeSATToTokens (Φ : _root_.Computability.ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap fun ((v₁, p₁), (v₂, p₂), (v₃, p₃)) ↦
    [v₁.val, cond p₁ 1 0, v₂.val, cond p₂ 1 0, v₃.val, cond p₃ 1 0]

private lemma encodeThreeSAT_eq_tokens (Φ : _root_.Computability.ThreeSATInstance) :
    _root_.Computability.encodeThreeSAT Φ = encodeUnaryTokenList (threeSATToTokens Φ) := by
  simp only [_root_.Computability.encodeThreeSAT, encodeUnaryTokenList, threeSATToTokens,
    _root_.Computability.encodeUnaryNat, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro c _
  rcases c with ⟨⟨v₁, p₁⟩, ⟨v₂, p₂⟩, ⟨v₃, p₃⟩⟩
  simp [List.append_assoc]

private def tokensToCNF (ts : List ℕ) : CNF ℕ :=
  let body := ts.tail
  (List.range (body.length / 6)).map fun j ↦
    [(body.getD (6 * j + 0) 0, decide (body.getD (6 * j + 1) 0 = 1)),
     (body.getD (6 * j + 2) 0, decide (body.getD (6 * j + 3) 0 = 1)),
     (body.getD (6 * j + 4) 0, decide (body.getD (6 * j + 5) 0 = 1))]

private lemma threeSATToCNF_eq_tokensToCNF (Φ : _root_.Computability.ThreeSATInstance) :
    threeSATToCNF Φ = tokensToCNF (threeSATToTokens Φ) := by
  let row : _root_.Computability.ThreeSATClause Φ.numVars → List ℕ :=
    fun ((v₁, p₁), (v₂, p₂), (v₃, p₃)) ↦
      [v₁.val, cond p₁ 1 0, v₂.val, cond p₂ 1 0, v₃.val, cond p₃ 1 0]
  have hrowLen : ∀ c, (row c).length = 6 := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  have hdiv : (Φ.clauses.flatMap row).length / 6 = Φ.clauses.length := by
    rw [length_flatMap_const hrowLen]; exact Nat.mul_div_cancel _ (by decide)
  apply List.ext_getElem
  · simp [tokensToCNF, threeSATToTokens]
  · intro j hj₁ hj₂
    have hj : j < Φ.clauses.length := by simpa using hj₁
    simp only [threeSATToCNF, tokensToCNF, threeSATToTokens, List.tail_cons,
      List.getElem_map, List.getElem_range]
    have hget : ∀ r (hr : r < 6),
        (Φ.clauses.flatMap row).getD (6 * j + r) 0 = (row Φ.clauses[j]).getD r 0 := fun r hr ↦ by
      rw [show 6 * j + r = j * 6 + r by ring]; exact getD_flatMap_const hrowLen Φ.clauses 0 hj hr
    have h0 := hget 0 (by decide); have h1 := hget 1 (by decide); have h2 := hget 2 (by decide)
    have h3 := hget 3 (by decide); have h4 := hget 4 (by decide); have h5 := hget 5 (by decide)
    change [(Φ.clauses[j].1.1.val, Φ.clauses[j].1.2),
            (Φ.clauses[j].2.1.1.val, Φ.clauses[j].2.1.2),
            (Φ.clauses[j].2.2.1.val, Φ.clauses[j].2.2.2)] = _
    rcases hc : Φ.clauses[j] with ⟨⟨v₁, p₁⟩, ⟨v₂, p₂⟩, ⟨v₃, p₃⟩⟩
    rw [hc] at h0 h1 h2 h3 h4 h5
    have hb : ∀ b : Bool, decide ((cond b 1 0 : ℕ) = 1) = b := fun b ↦ by cases b <;> rfl
    simp only [row] at h0 h1 h2 h3 h4 h5
    simp only [h0, h1, h2, h3, h4, h5, List.getD_cons_zero, List.getD_cons_succ, hb]

private lemma isPolyTime_div6_unary :
    Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ ↦ n / 6) encUnary encUnary := by
  have hcnt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ ↦ (List.range n).countP fun k ↦ decide (6 * (k + 1) ≤ n)) encUnary encUnary :=
    ComputableInPolyTime.countPWithInput ComputableInPolyTime.range (by fun_prop)
  have heq : (fun n : ℕ ↦ (List.range n).countP fun k ↦ decide (6 * (k + 1) ≤ n)) =
      (fun n : ℕ ↦ n / 6) := by
    funext n
    have hfilt : (List.range n).filter (fun k ↦ decide (6 * (k + 1) ≤ n)) =
        (List.range n).filter (fun k ↦ decide (k < n / 6)) :=
      List.filter_congr fun k _ ↦ by simp only [decide_eq_decide]; omega
    rw [List.countP_eq_length_filter, hfilt, length_filter_range_lt n (n / 6) (Nat.div_le_self n 6)]
  rwa [heq] at hcnt

private lemma isPolyTime_tokenGetD (k : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.getD (6 * p.2 + k) 0)
      (encPair (encList encUnary) encUnary) encUnary :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst (encList encUnary) encUnary)
    (ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 6).prod
        (ComputableInPolyTime.snd (encList encUnary) encUnary))).prod
      (ComputableInPolyTime.const k))) 0

private lemma isPolyTime_tokenLit (k₁ k₂ : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (p.1.getD (6 * p.2 + k₁) 0, decide (p.1.getD (6 * p.2 + k₂) 0 = 1)))
      (encPair (encList encUnary) encUnary) (encPair encNat encBool) := by
  have hpol := ComputableInPolyTime.unary_beq (isPolyTime_tokenGetD k₂)
    (ComputableInPolyTime.const 1)
  have hpol' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ decide (p.1.getD (6 * p.2 + k₂) 0 = 1))
      (encPair (encList encUnary) encUnary) encBool := by
    rwa [show (fun p : List ℕ × ℕ ↦ (p.1.getD (6 * p.2 + k₂) 0 == 1)) =
      (fun p : List ℕ × ℕ ↦ decide (p.1.getD (6 * p.2 + k₂) 0 = 1)) by
        funext p; exact beq_eq_decide _ _] at hpol
  exact (ComputableInPolyTime.unary_to_binary.comp (isPolyTime_tokenGetD k₁)).prod hpol'

private lemma isPolyTime_list3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ : α → β}
    (h₁ : Turing.MultiTapeTM.ComputableInPolyTime f₁ encA encB)
    (h₂ : Turing.MultiTapeTM.ComputableInPolyTime f₂ encA encB)
    (h₃ : Turing.MultiTapeTM.ComputableInPolyTime f₃ encA encB) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ [f₁ x, f₂ x, f₃ x]) encA (encList encB) := by
  have hc := ComputableInPolyTime.cons encB
  exact hc.comp (h₁.prod (hc.comp (h₂.prod (hc.comp (h₃.prod (ComputableInPolyTime.const []))))))

private lemma isPolyTime_tokenClause :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        [(p.1.getD (6 * p.2 + 0) 0, decide (p.1.getD (6 * p.2 + 1) 0 = 1)),
         (p.1.getD (6 * p.2 + 2) 0, decide (p.1.getD (6 * p.2 + 3) 0 = 1)),
         (p.1.getD (6 * p.2 + 4) 0, decide (p.1.getD (6 * p.2 + 5) 0 = 1))])
      (encPair (encList encUnary) encUnary) (encList (encPair encNat encBool)) :=
  isPolyTime_list3 (isPolyTime_tokenLit 0 1) (isPolyTime_tokenLit 2 3) (isPolyTime_tokenLit 4 5)

private lemma isPolyTime_tokensToCNF :
    Turing.MultiTapeTM.ComputableInPolyTime tokensToCNF
      (encList encUnary) Cslib.Complexity.encCNF := by
  have htail := ComputableInPolyTime.listTail (α := ℕ) encUnary
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ts : List ℕ ↦ List.range (ts.tail.length / 6)) (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (isPolyTime_div6_unary.comp ((ComputableInPolyTime.length_list encUnary).comp htail))
  exact ComputableInPolyTime.mapWith isPolyTime_tokenClause htail hrange

/-- `threeSATToCNF` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_threeSATToCNF :
    _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT Cslib.Complexity.encCNF threeSATToCNF := by
  have htok : _root_.Computability.ComputableInPolyTime
      encodeUnaryTokenList Cslib.Complexity.encCNF tokensToCNF :=
    @computableInPolyTime_of_cslib _ _ _ _ _ _ _ _ _
      hasCslibEncoding_unaryTokenList (instHasCslibEncodingEmb Cslib.Complexity.encCNF)
      isPolyTime_tokensToCNF
  exact computableInPolyTime_reencode_along htok threeSATToTokens
    encodeThreeSAT_eq_tokens fun Φ ↦ congrArg Cslib.Complexity.encCNF
      (threeSATToCNF_eq_tokensToCNF Φ)

/-! #### Properties of `cnfToThreeSAT` -/

/-- `cnfToThreeSAT` always produces an instance with at least one variable. -/
theorem one_le_numVars_cnfToThreeSAT (φ : CNF ℕ) : 1 ≤ (cnfToThreeSAT φ).numVars := by
  unfold cnfToThreeSAT; split_ifs <;> [decide; exact Nat.le_max_left 1 _]

/-- Whenever `φ` contains an empty clause, `cnfToThreeSAT φ` returns the fixed unsatisfiable
witness `Computability.unsatWitnessThreeSAT`. -/
theorem cnfToThreeSAT_of_any_isEmpty {φ : CNF ℕ} (h : φ.any List.isEmpty = true) :
    cnfToThreeSAT φ = _root_.Computability.unsatWitnessThreeSAT := by
  simp [cnfToThreeSAT, h]

private lemma any_isEmpty_eq_false_of_nonempty {φ : CNF ℕ} (hne : ∀ c ∈ φ, 1 ≤ c.length) :
    φ.any List.isEmpty = false := by
  rw [List.any_eq_false]; intro c hc
  cases c with | nil => exact absurd (hne [] hc) (by decide) | cons _ _ => simp [List.isEmpty]

private lemma cnfToThreeSAT_compact_props {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) :
    (∀ c ∈ φ.compact, 1 ≤ c.length ∧ c.length ≤ 3) ∧
    (∀ c ∈ φ.compact, ∀ l ∈ c, l.1 < max 1 φ.vars.length) := by
  refine ⟨fun c hc ↦ ?_, fun c hc l hl ↦ ?_⟩
  · rw [CNF.compact, CNF.relabel, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩; simpa [Clause.length_relabel] using hφ c₀ hc₀
  · exact lt_of_lt_of_le (CNF.mem_vars_compact_lt φ (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩))
      (Nat.le_max_right 1 _)

/-- On any CNF formula with no empty clauses, `cnfToThreeSAT` preserves the clause count. -/
theorem cnfToThreeSAT_length_eq {φ : CNF ℕ} (hne : ∀ c ∈ φ, 1 ≤ c.length) :
    (cnfToThreeSAT φ).clauses.length = φ.length := by
  have hnoEmpty := any_isEmpty_eq_false_of_nonempty hne
  have hinst : cnfToThreeSAT φ = ⟨max 1 φ.vars.length,
      φ.compact.map (padClauseToThreeSAT (max 1 φ.vars.length)
        (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)))⟩ := by
    unfold cnfToThreeSAT; simp only [hnoEmpty, Bool.false_eq_true, ↓reduceIte]
  rw [hinst]; simp

private lemma padClauseToThreeSAT_satisfies_iff {N : ℕ} (hN : 0 < N) {c : Clause ℕ}
    (h1 : 1 ≤ c.length) (h3 : c.length ≤ 3) (hvars : ∀ l ∈ c, l.1 < N)
    (τ : Fin N → Bool) :
    (padClauseToThreeSAT N hN c).Satisfies τ ↔
      c.eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) = true := by
  match c with
  | [] => exact absurd h1 (by decide)
  | [a] =>
    have ha : a.1 < N := hvars a (by simp)
    simp [padClauseToThreeSAT, toFinLit, ha, _root_.Computability.ThreeSATClause.Satisfies,
      Clause.eval, Literal.eval]
  | [a, b] =>
    have ha : a.1 < N := hvars a (by simp); have hb : b.1 < N := hvars b (by simp)
    simp [padClauseToThreeSAT, toFinLit, ha, hb, _root_.Computability.ThreeSATClause.Satisfies,
      Clause.eval, Literal.eval]
  | [a, b, d] =>
    have ha : a.1 < N := hvars a (by simp); have hb : b.1 < N := hvars b (by simp)
    have hd : d.1 < N := hvars d (by simp)
    simp [padClauseToThreeSAT, toFinLit, ha, hb, hd, _root_.Computability.ThreeSATClause.Satisfies,
      Clause.eval, Literal.eval]
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h3; omega

/-- On width-`≤ 3` CNF formulas with no empty clauses, `cnfToThreeSAT` preserves satisfiability. -/
theorem cnfToThreeSAT_satisfiable_iff {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) :
    (cnfToThreeSAT φ).IsSatisfiable ↔ φ.Satisfiable := by
  have hnoEmpty := any_isEmpty_eq_false_of_nonempty fun c hc ↦ (hφ c hc).1
  obtain ⟨hcomp_len, hcomp_vars⟩ := cnfToThreeSAT_compact_props hφ
  let N := max 1 φ.vars.length
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  rw [← CNF.satisfiable_compact φ]
  unfold cnfToThreeSAT
  simp only [hnoEmpty, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v ↦ if h : v < N then τ ⟨v, h⟩ else false, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    exact (padClauseToThreeSAT_satisfies_iff hN (hcomp_len c hc).1 (hcomp_len c hc).2
      (hcomp_vars c hc) τ).mp (hτ _ (List.mem_map_of_mem hc))
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i ↦ σ i.val, ?_⟩
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    have hev : c₀.eval σ = true := (CNF.eval_eq_true_iff σ _).mp hσ c₀ hc₀
    have hev' : c₀.eval (fun v ↦ if h : v < N then σ v else false) = true := by
      rw [Clause.eval_eq_true_iff] at hev ⊢
      rcases hev with ⟨l, hl, hval⟩
      have hlt : l.1 < N := hcomp_vars c₀ hc₀ l hl
      exact ⟨l, hl, by simp [hlt, hval]⟩
    exact (padClauseToThreeSAT_satisfies_iff hN (hcomp_len c₀ hc₀).1 (hcomp_len c₀ hc₀).2
      (hcomp_vars c₀ hc₀) (fun i ↦ σ i.val)).mpr hev'

/-- On width-`≤ 3` CNF formulas with no empty clauses, `φ.unsatVal` is bounded above by
`threeSATUnsatVal (cnfToThreeSAT φ)`. -/
theorem unsatVal_le_threeSATUnsatVal_cnfToThreeSAT {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) :
    φ.unsatVal ≤ threeSATUnsatVal (cnfToThreeSAT φ) := by
  have hnoEmpty := any_isEmpty_eq_false_of_nonempty fun c hc ↦ (hφ c hc).1
  obtain ⟨hcomp_len, hcomp_vars⟩ := cnfToThreeSAT_compact_props hφ
  let N := max 1 φ.vars.length
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hinst : cnfToThreeSAT φ = ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ := by
    unfold cnfToThreeSAT; simp only [hnoEmpty, Bool.false_eq_true, ↓reduceIte, N]
  rw [hinst]
  obtain ⟨τ, hτ⟩ :=
    exists_threeSATUnsatFrac_eq_unsatVal ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩
  let σ : ℕ → Bool := fun v ↦ if h : v < N then τ ⟨v, h⟩ else false
  have hcnt_eq :
      φ.compact.countUnsat σ =
        threeSATUnsatCount ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ τ := by
    rw [threeSATUnsatCount_def, CNF.countUnsat, List.countP_map]
    apply List.countP_congr
    intro c hc
    simp only [Function.comp_apply]
    have hiff := padClauseToThreeSAT_satisfies_iff hN (hcomp_len c hc).1 (hcomp_len c hc).2
      (hcomp_vars c hc) τ
    by_cases h : c.eval σ = true
    · rw [h, decide_eq_true_eq.mpr (hiff.mpr h)]
    · rw [Bool.eq_false_iff.mpr h, decide_eq_false_iff_not.mpr fun hs ↦ h (hiff.mp hs)]
  have hrelabel : φ.countUnsat (σ ∘ φ.vars.idxOf) = φ.compact.countUnsat σ :=
    (CNF.countUnsat_relabel φ φ.vars.idxOf σ).symm
  have hlen : (φ.compact.map (padClauseToThreeSAT N hN)).length = φ.length := by simp
  calc φ.unsatVal
      ≤ (φ.countUnsat (σ ∘ φ.vars.idxOf) : ℝ) / φ.length := CNF.unsatVal_le φ _
    _ = (threeSATUnsatCount ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ τ : ℝ) /
          ((⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ :
            _root_.Computability.ThreeSATInstance).clauses.length : ℝ) := by
        rw [hrelabel, hcnt_eq, hlen]
    _ = threeSATUnsatFrac ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ τ :=
        (threeSATUnsatFrac_eq_div _ τ).symm
    _ = threeSATUnsatVal ⟨N, φ.compact.map (padClauseToThreeSAT N hN)⟩ := hτ

private def clauseToTokens (c : Clause ℕ) : List ℕ :=
  let l₁ := c.getD 0 (0, true)
  let l₂ := if c.length ≤ 1 then l₁ else c.getD 1 (0, true)
  let l₃ := if c.length ≤ 2 then l₂ else c.getD 2 (0, true)
  [l₁.1, cond l₁.2 1 0, l₂.1, cond l₂.2 1 0, l₃.1, cond l₃.2 1 0]

private def cnfToTokens (φ : CNF ℕ) : List ℕ :=
  if φ.any List.isEmpty then [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]
  else max 1 φ.vars.length :: φ.compact.flatMap clauseToTokens

private lemma encodeThreeSAT_cnfToThreeSAT_eq (φ : CNF ℕ) :
    _root_.Computability.encodeThreeSAT (cnfToThreeSAT φ) =
      encodeUnaryTokenList (cnfToTokens φ) := by
  rw [encodeThreeSAT_eq_tokens]
  congr 1
  unfold cnfToThreeSAT cnfToTokens
  split_ifs with h
  · rfl
  · simp only [threeSATToTokens, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro c hc
    have hN : 0 < max 1 φ.vars.length := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    have hlt : ∀ l ∈ c, l.1 < max 1 φ.vars.length := fun l hl ↦
      lt_of_lt_of_le (CNF.mem_vars_compact_lt φ (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩))
        (Nat.le_max_right 1 _)
    have hget_lt : ∀ k : ℕ, (c.getD k (0, true)).1 < max 1 φ.vars.length := fun k ↦ by
      by_cases hk : k < c.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hlt _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hN
    have h0 := hget_lt 0; have h1 := hget_lt 1; have h2 := hget_lt 2
    simp only [padClauseToThreeSAT, clauseToTokens]
    split_ifs <;> simp only [toFinLit, h0, h1, h2, ↓reduceDIte]

private lemma isPolyTime_clauseToTokens :
    Turing.MultiTapeTM.ComputableInPolyTime clauseToTokens
      (encClause encUnary) (encList encUnary) := by
  have hget : ∀ k : ℕ, Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : Clause ℕ ↦ c.getD k (0, true))
      (encClause encUnary) (encPair encUnary encBool) := fun k ↦ by fun_prop
  have hle1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : Clause ℕ ↦ decide (c.length ≤ 1)) (encClause encUnary) encBool := by fun_prop
  have hle2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : Clause ℕ ↦ decide (c.length ≤ 2)) (encClause encUnary) encBool := by fun_prop
  have hl2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : Clause ℕ ↦ if c.length ≤ 1 then c.getD 0 (0, true) else c.getD 1 (0, true))
      (encClause encUnary) (encPair encUnary encBool) := by
    have h := ComputableInPolyTime.ite hle1 (hget 0) (hget 1)
    rwa [show (fun c : Clause ℕ ↦ if decide (c.length ≤ 1) = true then c.getD 0 (0, true)
        else c.getD 1 (0, true)) =
      (fun c : Clause ℕ ↦ if c.length ≤ 1 then c.getD 0 (0, true) else c.getD 1 (0, true)) by
        funext c; simp] at h
  have hl3 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : Clause ℕ ↦
        if c.length ≤ 2 then
          (if c.length ≤ 1 then c.getD 0 (0, true) else c.getD 1 (0, true))
        else c.getD 2 (0, true))
      (encClause encUnary) (encPair encUnary encBool) := by
    have h := ComputableInPolyTime.ite hle2 hl2 (hget 2)
    rwa [show (fun c : Clause ℕ ↦ if decide (c.length ≤ 2) = true then
          (if c.length ≤ 1 then c.getD 0 (0, true) else c.getD 1 (0, true))
        else c.getD 2 (0, true)) =
      (fun c : Clause ℕ ↦ if c.length ≤ 2 then
          (if c.length ≤ 1 then c.getD 0 (0, true) else c.getD 1 (0, true))
        else c.getD 2 (0, true)) by funext c; simp] at h
  have hpol : Turing.MultiTapeTM.ComputableInPolyTime
      (fun b : Bool ↦ cond b (1 : ℕ) 0) encBool encUnary := ComputableInPolyTime.of_finite _
  have hfst := ComputableInPolyTime.fst encUnary encBool
  have hsnd := ComputableInPolyTime.snd encUnary encBool
  have hc := ComputableInPolyTime.cons encUnary
  exact hc.comp ((hfst.comp (hget 0)).prod (hc.comp ((hpol.comp (hsnd.comp (hget 0))).prod
    (hc.comp ((hfst.comp hl2).prod (hc.comp ((hpol.comp (hsnd.comp hl2)).prod
      (hc.comp ((hfst.comp hl3).prod (hc.comp ((hpol.comp (hsnd.comp hl3)).prod
        (ComputableInPolyTime.const []))))))))))))

private lemma isPolyTime_cnfToTokens :
    Turing.MultiTapeTM.ComputableInPolyTime cnfToTokens
      Cslib.Complexity.encCNF (encList encUnary) := by
  have hcomp := CNF.isPolyTime_compact (V := ℕ) encNat
  have hflat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.compact.flatMap clauseToTokens)
      Cslib.Complexity.encCNF (encList encUnary) :=
    ComputableInPolyTime.flatMapWith
      (isPolyTime_clauseToTokens.comp (ComputableInPolyTime.snd encBool (encClause encUnary)))
      (ComputableInPolyTime.const true) hcomp
  have hany : Turing.MultiTapeTM.ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.any List.isEmpty) Cslib.Complexity.encCNF encBool :=
    ComputableInPolyTime.anyWith
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encBool (encClause encNat)))
      (ComputableInPolyTime.const true) .id'
  have hmax : Turing.MultiTapeTM.ComputableInPolyTime
      (fun φ : CNF ℕ ↦ max 1 φ.vars.length) Cslib.Complexity.encCNF encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const 1).prod
        (Cslib.Complexity.SAT.computableInPolyTime_vars_length .id'))
  have hcons := (ComputableInPolyTime.cons encUnary).comp (hmax.prod hflat)
  exact ComputableInPolyTime.ite hany
    (ComputableInPolyTime.const [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]) hcons

/-- `cnfToThreeSAT` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_cnfToThreeSAT :
    _root_.Computability.ComputableInPolyTime
      Cslib.Complexity.encCNF _root_.Computability.encodeThreeSAT cnfToThreeSAT := by
  have htok : _root_.Computability.ComputableInPolyTime
      Cslib.Complexity.encCNF encodeUnaryTokenList cnfToTokens :=
    @computableInPolyTime_of_cslib _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb Cslib.Complexity.encCNF) hasCslibEncoding_unaryTokenList
      isPolyTime_cnfToTokens
  exact computableInPolyTime_of_encode_eq htok encodeThreeSAT_cnfToThreeSAT_eq

/-- Transfer promise-problem NP-hardness from `CslibFrontier`'s multi-tape model
(`Cslib.Complexity.PromiseProblem.NPHard`) to `PaperLib`'s multi-stack model
(`Computability.IsPromiseNPHard`). -/
theorem isPromiseNPHard_of_cslib_npHard {β : Type} {encB : β ↪ List Bool}
    {P : Cslib.Complexity.PromiseProblem β}
    (hP : Cslib.Complexity.PromiseProblem.NPHard encB P) :
    _root_.Computability.IsPromiseNPHard encB P.yes P.no := by
  rw [_root_.Computability.isPromiseNPHard_iff_threeSAT_reducible]
  obtain ⟨g, hgP, hgY, hgN⟩ :=
    hP Cslib.Complexity.encCNF Cslib.Complexity.SAT Cslib.Complexity.SAT.mem_NP
  refine ⟨fun Φ ↦ g (threeSATToCNF Φ),
    computableInPolyTime_threeSATToCNF.comp (computableInPolyTime_of_multiTape hgP),
    fun Φ hΦ ↦ hgY ((satisfiable_threeSATToCNF_iff Φ).mpr hΦ),
    fun Φ hΦ ↦ hgN fun hsat ↦ hΦ ((satisfiable_threeSATToCNF_iff Φ).mp hsat)⟩

/-! ### Section 3: Dinur's Four-Stage Gap Amplification & Explicit Polynomial Size Blowup -/

/-- The fixed alphabet size `128 = 2 × 2^6` of Dinur's six-query Hadamard composition stage. -/
def dinurAlphabetSize : ℕ := 128

/-- Definitional unfolding of `PaperLib.Complexity.PCP.dinurAlphabetSize`. -/
lemma dinurAlphabetSize_def : dinurAlphabetSize = 128 := by rfl

/-- The fixed composition alphabet `Cslib.PCP.SelectedAlphabet` has cardinality `128`. -/
theorem card_selectedAlphabet_eq : Fintype.card SelectedAlphabet = dinurAlphabetSize := by
  rw [dinurAlphabetSize_def]; exact ConstraintGraph.card_alphabet_composeSelected

/-- The universal constant soundness gap `2 ^ (-61)` achieved by the executable arithmetic
gap-amplification pipeline. -/
noncomputable def dinurGap : ℝ := ConstraintGraph.Amplification.Arithmetic.gap

/-- Definitional unfolding of `PaperLib.Complexity.PCP.dinurGap`. -/
lemma dinurGap_def : dinurGap = ConstraintGraph.Amplification.Arithmetic.gap := by rfl

/-- The Dinur soundness gap is strictly positive. -/
theorem dinurGap_pos : 0 < dinurGap := ConstraintGraph.Amplification.Arithmetic.gap_pos

/-- The Dinur soundness gap is strictly less than `1`. -/
theorem dinurGap_lt_one : dinurGap < 1 := by
  rw [dinurGap_def, ConstraintGraph.Amplification.Arithmetic.gap]; norm_num

/-- End-to-end Dinur constant-gap constraint graph reduction from finite-index 3-SAT. -/
def dinurGapGraph (Φ : _root_.Computability.ThreeSATInstance) :
    Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  gapGraph (threeSATToCNF Φ)

/-- Definitional unfolding of `PaperLib.Complexity.PCP.dinurGapGraph`. -/
lemma dinurGapGraph_def (Φ : _root_.Computability.ThreeSATInstance) :
    dinurGapGraph Φ = gapGraph (threeSATToCNF Φ) := by rfl

section ArithmeticHelpers

private local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] Cslib.PCP.HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum Graph.SelectedComposeSlot.finEnum

private lemma exists_arithmeticExpanderLabels :
    ∃ labels : List (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257),
      labels.Nodup ∧ (∀ d, d ∈ labels) ∧
      labels.length =
        Nat.card (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257) := by
  let L := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257
  let labels : List L := FinEnum.toList L
  have hnodup : labels.Nodup := FinEnum.nodup_toList
  have hmem : ∀ d : L, d ∈ labels := FinEnum.mem_toList
  have hlen : labels.length = Nat.card L := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have huniv : labels.toFinset = Finset.univ := by ext d; simp [hmem d]
    rw [huniv, Finset.card_univ, Fintype.card_eq_nat_card]
  exact ⟨labels, hnodup, hmem, hlen⟩

private lemma polytime_arithmeticExpanderRotate_exists :
    ∃ labelEnc : Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257 ↪ List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime Cslib.RotationMap.arithmeticExpanderRotate
        (encPair encUnary (encPair encUnary labelEnc)) (encPair encUnary labelEnc) :=
  ⟨encFinEnum _, Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum _)⟩

private lemma dinurRound_spec_aux :
    ∃ (step : Graph (SelectedAlphabet → SelectedAlphabet → Bool) →
        Graph (SelectedAlphabet → SelectedAlphabet → Bool))
      (K_V K_E : ℕ),
      0 < K_V ∧ 0 < K_E ∧
      Turing.MultiTapeTM.ComputableInPolyTime step
        (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) ∧
      (∀ g, (step g).WellFormed) ∧
      (∀ g, (step g).vertices = K_V * g.edges.length) ∧
      (∀ g, (step g).edges.length = K_E * g.edges.length) ∧
      (∀ g, ((step g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable) ∧
      (∀ g, min (2 * (g.toGraph id).unsatVal) dinurGap ≤ ((step g).toGraph id).unsatVal) := by
  let L := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257
  let T := ConstraintGraph.Amplification.Arithmetic.walkLength
  let q := ConstraintGraph.Amplification.Arithmetic.killRate
  let step := Graph.amplify id (fun _ _ : SelectedAlphabet ↦ true)
    Cslib.RotationMap.arithmeticExpanderRotate T q
  let K_V := (2 + 2 * Nat.card (Graph.PowerLabel L T q)) *
    Nat.card (Graph.SelectedComposeSlot (Graph.PowerAlphabet L SelectedAlphabet T))
  let K_E := 2 * Nat.card (Graph.PowerLabel L T q) *
    Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand
      (Graph.PowerAlphabet L SelectedAlphabet T)) * 6
  have hrotPoly := Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum L)
  have heval := Graph.isPolyTime_constraintTableEval (α := SelectedAlphabet)
    (encPair encBool (encPi encBool))
  refine ⟨step, K_V, K_E, Nat.mul_pos (by omega) Nat.card_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Nat.card_pos) Nat.card_pos) (by decide),
    Graph.isPolyTime_amplify (graph := id) (eval := id)
      (alphabet := encPair encBool (encPi encBool)) .id' hrotPoly heval (fun _ _ ↦ true) T q,
    fun g ↦ Graph.wellFormed_amplify g id (fun _ _ ↦ true) Cslib.RotationMap.arithmeticExpander
      Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq T q,
    fun g ↦ by simp only [step, Graph.vertices_amplify, K_V, Fintype.card_eq_nat_card]; ring,
    fun g ↦ by simp only [step, Graph.length_edges_amplify, K_E, Fintype.card_eq_nat_card]; ring,
    fun g ↦ Graph.satisfiable_amplify_iff g id (fun _ _ ↦ true)
      Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
      Cslib.RotationMap.arithmeticExpanderRotate_eq T q (1 - 9 / (400 * (257 : ℝ) ^ 16))
      (fun n ↦ by convert Cslib.RotationMap.spectralExpansion_arithmeticExpander_le n using 2)
      (by norm_num) ConstraintGraph.Amplification.Arithmetic.one_le_walkLength
      ConstraintGraph.Amplification.Arithmetic.two_le_killRate,
    fun g ↦ by
      rw [dinurGap_def]
      exact Graph.min_le_unsatVal_amplify g id (fun _ _ ↦ true)
        Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
        Cslib.RotationMap.arithmeticExpanderRotate_eq T q (1 - 9 / (400 * (257 : ℝ) ^ 16))
        (fun n ↦ by convert Cslib.RotationMap.spectralExpansion_arithmeticExpander_le n using 2)
        (by norm_num) ConstraintGraph.Amplification.Arithmetic.two_le_killRate
        (by simpa only [Fintype.card_eq_nat_card] using
          ConstraintGraph.Amplification.Arithmetic.walkLength_eq)
        ConstraintGraph.Amplification.Arithmetic.gap_pos.le
        (by simpa only [Fintype.card_eq_nat_card] using
          ConstraintGraph.Amplification.Arithmetic.gain)⟩

private lemma two_pow_clog_le_two_mul_succ (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have hlt : 2 ^ k < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    rw [pow_succ']; omega

private lemma iterate_size_le {C : Type} (step : Graph C → Graph C) (factor : ℕ)
    (hgrowth : ∀ g, (step g).vertices + (step g).edges.length ≤
      factor * (g.vertices + g.edges.length))
    (k : ℕ) (g : Graph C) :
    (step^[k] g).vertices + (step^[k] g).edges.length ≤
      factor ^ k * (g.vertices + g.edges.length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hgrowth _).trans (Nat.mul_le_mul_left factor ih)

private lemma exists_poly_size_dinurGapGraph_aux :
    ∃ C c : ℕ, ∀ Φ : _root_.Computability.ThreeSATInstance,
      (dinurGapGraph Φ).vertices ≤ C * (Φ.clauses.length + 1) ^ c ∧
      (dinurGapGraph Φ).edges.length ≤ C * (Φ.clauses.length + 1) ^ c ∧
      (Graph.encoding encConstraintTable (dinurGapGraph Φ)).length ≤
        C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c := by
  let L := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257
  let T := ConstraintGraph.Amplification.Arithmetic.walkLength
  let q := ConstraintGraph.Amplification.Arithmetic.killRate
  let step := Graph.amplify id (fun _ _ : SelectedAlphabet ↦ true)
    Cslib.RotationMap.arithmeticExpanderRotate T q
  let K_V := (2 + 2 * Nat.card (Graph.PowerLabel L T q)) *
    Nat.card (Graph.SelectedComposeSlot (Graph.PowerAlphabet L SelectedAlphabet T))
  let K_E := 2 * Nat.card (Graph.PowerLabel L T q) *
    Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand
      (Graph.PowerAlphabet L SelectedAlphabet T)) * 6
  let factor := max (K_V + K_E) 1
  have hgrowth : ∀ g : Graph (SelectedAlphabet → SelectedAlphabet → Bool),
      (step g).vertices + (step g).edges.length ≤ factor * (g.vertices + g.edges.length) := by
    intro g
    have hv : (step g).vertices = K_V * g.edges.length := by
      simp only [step, Graph.vertices_amplify, K_V, Fintype.card_eq_nat_card]; ring
    have he : (step g).edges.length = K_E * g.edges.length := by
      simp only [step, Graph.length_edges_amplify, K_E, Fintype.card_eq_nat_card]; ring
    rw [hv, he, ← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  let S₁ := Nat.card (Graph.SelectedComposeSlot (Fin 3 → Bool))
  let R₁ := Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand (Fin 3 → Bool))
  let K₀ := 11 * S₁ + 18 * R₁ + 1
  let b := Nat.clog 2 factor
  have hfb : factor ≤ 2 ^ b := Nat.le_pow_clog (by decide) factor
  let A := (2 * K₀) ^ b * K₀
  have hA : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  let B₀ := Fintype.card SelectedAlphabet * (6 * Fintype.card SelectedAlphabet + 1)
  let C := (2 * B₀ + 16) * A ^ 2
  let c := 2 * (b + 1)
  refine ⟨C, c, fun Φ ↦ ?_⟩
  let m := Φ.clauses.length
  let φ := threeSATToCNF Φ
  let g₁ := Graph.ofCompactCNF φ.to3CNF
  let g₀ := g₁.composeSelectedEnumerated
  have hlen3 : φ.to3CNF.length = m := by
    rw [CNF.length_to3CNF]
    have hmap : (φ.map fun cl ↦ max 1 (cl.length - 2)) = List.replicate φ.length 1 :=
      List.eq_replicate_iff.mpr ⟨List.length_map .., fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨cl, hcl, rfl⟩
        simp [threeSATToCNF_exact_three Φ cl hcl]⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, threeSATToCNF_length]
  have hvars3 : φ.to3CNF.vars.length ≤ 3 * m := by
    have h := CNF.length_vars_le_mul_length (k := 3) (φ := φ.to3CNF)
      (fun _ hc ↦ CNF.length_le_three_of_mem_to3CNF hc)
    omega
  have hg₁V : g₁.vertices ≤ 8 * m := by simp only [g₁, Graph.vertices_ofCompactCNF]; omega
  have hg₁E : g₁.edges.length = 3 * m := by
    simp only [g₁, Graph.length_edges_ofCompactCNF, hlen3]; omega
  have hg₀V : g₀.vertices ≤ 11 * S₁ * m := by
    simp only [g₀, Graph.vertices_composeSelectedEnumerated, Fintype.card_eq_nat_card, S₁]
    calc (g₁.vertices + g₁.edges.length) * S₁
        ≤ (8 * m + 3 * m) * S₁ := Nat.mul_le_mul_right _ (by omega)
      _ = 11 * S₁ * m := by ring
  have hg₀E : g₀.edges.length = 18 * R₁ * m := by
    simp only [g₀, Graph.length_edges_composeSelectedEnumerated, hg₁E,
      Fintype.card_eq_nat_card, R₁]; ring
  have hg₀_sum : g₀.vertices + g₀.edges.length ≤ K₀ * (m + 1) := by
    have : 11 * S₁ + 18 * R₁ ≤ K₀ := by omega
    nlinarith
  have hg₀E_succ : g₀.edges.length + 1 ≤ K₀ * (m + 1) := by
    have : 18 * R₁ ≤ K₀ := by omega
    have : 1 ≤ K₀ := by omega
    nlinarith
  have hstep_eq : dinurGapGraph Φ = step^[Nat.clog 2 g₀.edges.length] g₀ := by
    rw [dinurGapGraph, gapGraph, Graph.arithmeticAmplify, Graph.amplifyIter]
  let S := A * (m + 1) ^ (b + 1)
  have hS_pos : 1 ≤ S := Nat.mul_pos hA (Nat.pow_pos (Nat.succ_pos m))
  have hsum_le : (dinurGapGraph Φ).vertices + (dinurGapGraph Φ).edges.length ≤ S := by
    rw [hstep_eq]
    have hpow1 : factor ^ Nat.clog 2 g₀.edges.length ≤ (2 ^ Nat.clog 2 g₀.edges.length) ^ b :=
      (Nat.pow_le_pow_left hfb _).trans_eq (by rw [← pow_mul, mul_comm, pow_mul])
    have hpow2 : (2 ^ Nat.clog 2 g₀.edges.length) ^ b ≤ (2 * K₀ * (m + 1)) ^ b :=
      Nat.pow_le_pow_left ((two_pow_clog_le_two_mul_succ _).trans
        ((Nat.mul_le_mul_left 2 hg₀E_succ).trans_eq (by ring))) b
    calc (step^[Nat.clog 2 g₀.edges.length] g₀).vertices +
          (step^[Nat.clog 2 g₀.edges.length] g₀).edges.length
        ≤ factor ^ Nat.clog 2 g₀.edges.length * (g₀.vertices + g₀.edges.length) :=
          iterate_size_le step factor hgrowth (Nat.clog 2 g₀.edges.length) g₀
      _ ≤ (2 * K₀ * (m + 1)) ^ b * (K₀ * (m + 1)) :=
          Nat.mul_le_mul (hpow1.trans hpow2) hg₀_sum
      _ = A * (m + 1) ^ (b + 1) := by dsimp only [A]; rw [mul_pow, pow_succ]; ring
  have hV_le_S : (dinurGapGraph Φ).vertices ≤ S := le_trans (Nat.le_add_right _ _) hsum_le
  have hE_le_S : (dinurGapGraph Φ).edges.length ≤ S := le_trans (Nat.le_add_left _ _) hsum_le
  have hS_sq : S ^ 2 = A ^ 2 * (m + 1) ^ c := by
    dsimp only [S, c]; rw [mul_pow, ← pow_mul, mul_comm (b + 1) 2]
  have hS_le_S2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have hS_le_C : S ≤ C * (m + 1) ^ c :=
    hS_le_S2.trans (by
      rw [hS_sq]; dsimp only [C]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
  have henc_le : (Graph.encoding encConstraintTable (dinurGapGraph Φ)).length ≤
      C * (m + 1) ^ c := by
    have hsz := (wellFormed_gapGraph (threeSATToCNF Φ)).length_encoding_le encConstraintTable B₀
      (fun edge _ ↦ Graph.length_constraintTable_le edge.constraint)
    have h1 : 2 * (dinurGapGraph Φ).vertices + 1 +
        (dinurGapGraph Φ).edges.length * (8 * (dinurGapGraph Φ).vertices + 2 * B₀ + 5) ≤
        2 * S + 1 + S * (8 * S + 2 * B₀ + 5) := by
      have hb := Nat.mul_le_mul hE_le_S (show 8 * (dinurGapGraph Φ).vertices + 2 * B₀ + 5 ≤
        8 * S + 2 * B₀ + 5 by omega)
      omega
    have h1_le_sq : 1 ≤ S ^ 2 := hS_pos.trans hS_le_S2
    have hB0 : S * (2 * B₀) ≤ 2 * B₀ * S ^ 2 := by
      have := Nat.mul_le_mul_left (2 * B₀) hS_le_S2; linarith
    have h2 : 2 * S + 1 + S * (8 * S + 2 * B₀ + 5) ≤ (2 * B₀ + 16) * S ^ 2 := by
      rw [show S * (8 * S + 2 * B₀ + 5) = 8 * S ^ 2 + S * (2 * B₀) + 5 * S by ring]; linarith
    exact (hsz.trans h1).trans (h2.trans_eq (by rw [hS_sq]; dsimp only [C]; ring))
  have hm_le_enc : m ≤ (_root_.Computability.encodeThreeSAT Φ).length := by
    have h := _root_.Computability.one_add_six_mul_clauses_le_length_encodeThreeSAT Φ; omega
  exact ⟨hV_le_S.trans hS_le_C, hE_le_S.trans hS_le_C, henc_le.trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm_le_enc 1) c))⟩

end ArithmeticHelpers

/-- **Stage 1 (Degree reduction and expanderization)**: using the explicit constant-degree
arithmetic expander family (`Cslib.RotationMap.arithmeticExpander`), preprocessing runs in
polynomial time, emits well-formed graphs with linear vertex and edge counts, achieves spectral
expansion strictly below `1`, preserves satisfiability, and retains a positive constant fraction
of `unsatVal`. -/
theorem dinurDegreeReducePreprocess_spec {C α : Type} [DecidableEq α] [Nonempty α]
    (enc : C ↪ List Bool) (eval : C → α → α → Bool) (fallback truth : C)
    (htruth : ∀ a b, eval truth a b = true) :
    ∃ (μ ρ : ℝ) (f : Graph C → Graph (Option (Bool × C))),
      μ < 1 ∧ 0 < ρ ∧
      Turing.MultiTapeTM.ComputableInPolyTime f
        (Graph.encoding enc) (Graph.encoding (Graph.encDegreeReduceConstraint enc)) ∧
      (∀ g, (f g).WellFormed) ∧
      (∀ g, (f g).vertices = 2 * g.edges.length) ∧
      (∀ g, (f g).edges.length = 2 * g.edges.length *
        (2 + 2 * Fintype.card (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257))) ∧
      (∀ g : Graph C, (g.regularPreprocess eval fallback
          Cslib.RotationMap.arithmeticExpander).graph.spectralExpansion ≤ μ) ∧
      (∀ g, ((f g).toGraph (Graph.degreeReduceEval eval)).Satisfiable ↔
        (g.toGraph eval).Satisfiable) ∧
      (∀ g, ρ * (g.toGraph eval).unsatVal ≤
        ((f g).toGraph (Graph.degreeReduceEval eval)).unsatVal) := by
  let L := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257
  obtain ⟨labels, hnodup, hmem, hlen_nat⟩ := exists_arithmeticExpanderLabels
  have hlen : labels.length = Fintype.card L := by rw [hlen_nat, Fintype.card_eq_nat_card]
  obtain ⟨_, hrotPoly⟩ := polytime_arithmeticExpanderRotate_exists
  let μ₀ : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)
  have hμ₀ : μ₀ < 1 := by norm_num [μ₀]
  have hgap : ∀ n, (Cslib.RotationMap.arithmeticExpander n).spectralExpansion ≤ μ₀ :=
    fun n ↦ Cslib.RotationMap.spectralExpansion_arithmeticExpander_le n
  let μ : ℝ := 1 - (1 - μ₀) * Fintype.card L / (2 * Fintype.card L + 2)
  let ρ : ℝ := min 1 ((1 - μ₀) * Fintype.card L) / (4 * (1 + Fintype.card L))
  have hDpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  have hμ : μ < 1 := by
    have hfrac : 0 < (1 - μ₀) * (Fintype.card L : ℝ) / (2 * (Fintype.card L : ℝ) + 2) :=
      div_pos (mul_pos (sub_pos.mpr hμ₀) hDpos) (by linarith)
    dsimp only [μ]; linarith
  have hρ : 0 < ρ :=
    div_pos (lt_min zero_lt_one (mul_pos (sub_pos.mpr hμ₀) hDpos)) (by linarith)
  refine ⟨μ, ρ, Graph.preprocess fallback truth Cslib.RotationMap.arithmeticExpanderRotate labels,
    hμ, hρ,
    Graph.isPolyTime_preprocess fallback truth
      Cslib.RotationMap.arithmeticExpanderRotate labels hrotPoly,
    fun g ↦ Graph.wellFormed_preprocess g fallback truth Cslib.RotationMap.arithmeticExpander
      Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq _,
    fun g ↦ Graph.vertices_preprocess fallback truth
      Cslib.RotationMap.arithmeticExpanderRotate labels g,
    fun g ↦ by rw [Graph.length_edges_preprocess, hlen],
    fun g ↦ Graph.spectralExpansion_regularPreprocess_le g eval fallback
      Cslib.RotationMap.arithmeticExpander μ₀ hgap,
    fun g ↦ Graph.satisfiable_preprocess_iff g eval fallback truth
      Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
      Cslib.RotationMap.arithmeticExpanderRotate_eq htruth labels hnodup hmem μ₀ hgap hμ₀,
    fun g ↦ Graph.le_unsatVal_preprocess g eval fallback truth
      Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
      Cslib.RotationMap.arithmeticExpanderRotate_eq htruth labels hnodup hmem μ₀ hgap⟩

/-- **Stage 2 (Expander-walk graph powering)**: for fixed walk length `T = 4 |α| (q - 1)` and
killing rate `q ≥ 2` on a preprocessed regular expander family with uniform spectral bound
`μ < 1`, executable killed-walk powering runs in polynomial time, produces well-formed graphs of
linear size, preserves satisfiability, and amplifies `unsatVal` by a constant factor up to
`1 / T ^ 2`. -/
theorem dinurPowering_spec {C α D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (enc : C ↪ List Bool) (alphabet : α ↪ List Bool) (labelEnc : D ↪ List Bool)
    (eval : C → α → α → Bool)
    (heval : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : C × α × α ↦ eval p.1 p.2.1 p.2.2) (encEvalInput enc alphabet) encBool)
    (fallback : C)
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (hrotPoly : Turing.MultiTapeTM.ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary labelEnc)) (encPair encUnary labelEnc))
    (μ : ℝ) (hgap : ∀ n, (family n).spectralExpansion ≤ μ) (hμ : μ < 1)
    (T q : ℕ) [NeZero q] (hq : 2 ≤ q) (hT : T = 4 * Fintype.card α * (q - 1))
    (walks : List (Graph.PowerLabel D T q)) (hwalks : walks.Nodup) (hmem : ∀ w, w ∈ walks) :
    let P := Graph.powerPreprocess eval fallback rotate T q walks
    Turing.MultiTapeTM.ComputableInPolyTime P
      (Graph.encoding enc) (Graph.encoding encConstraintTable) ∧
    (∀ g, (P g).WellFormed) ∧
    (∀ g, (P g).vertices = 2 * g.edges.length) ∧
    (∀ g, (P g).edges.length =
      2 * g.edges.length * Fintype.card (Graph.PowerLabel D T q)) ∧
    (∀ g, ((P g).toGraph id).Satisfiable ↔
      (g.regularPreprocess eval fallback family).toConstraintGraph.Satisfiable) ∧
    (∀ g,
      ((q : ℝ) - 1) / (4 * Fintype.card α ^ 2 + 16 * Fintype.card α ^ 4 +
        128 * Fintype.card α ^ 5 / ((1 - μ) * Fintype.card D / (2 * Fintype.card D + 2))) *
      min (g.regularPreprocess eval fallback family).toConstraintGraph.unsatVal
        (1 / (T : ℝ) ^ 2) ≤
      ((P g).toGraph id).unsatVal) := by
  have hT₁ : 1 ≤ T := by
    rw [hT]; exact Nat.mul_pos (Nat.mul_pos (by decide) Fintype.card_pos) (by omega)
  have hwalksLen : walks.length = Fintype.card (Graph.PowerLabel D T q) := by
    rw [← List.toFinset_card_of_nodup hwalks]
    have huniv : walks.toFinset = Finset.univ := by ext w; simp [hmem w]
    rw [huniv, Finset.card_univ]
  have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  let μ' : ℝ := 1 - (1 - μ) * Fintype.card D / (2 * Fintype.card D + 2)
  have hμ' : μ' < 1 := by
    have hfrac : 0 < (1 - μ) * (Fintype.card D : ℝ) / (2 * (Fintype.card D : ℝ) + 2) :=
      div_pos (mul_pos (sub_pos.mpr hμ) hDpos) (by linarith)
    dsimp only [μ']; linarith
  have hsub : 1 - μ' = (1 - μ) * Fintype.card D / (2 * Fintype.card D + 2) := by simp [μ']
  refine ⟨Graph.isPolyTime_powerPreprocess (graph := id) .id' hrotPoly heval fallback T q walks,
    fun g ↦ Graph.wellFormed_powerPreprocess g eval fallback family rotate hrotate T q walks,
    fun g ↦ Graph.vertices_powerPreprocess eval fallback rotate T q walks g,
    fun g ↦ by rw [Graph.length_edges_powerPreprocess, hwalksLen],
    fun g ↦ by
      rw [Graph.satisfiable_powerPreprocess_iff g eval fallback family rotate hrotate T q
        walks hwalks hmem]
      exact RegularConstraintGraph.satisfiable_power_iff _ T q hT₁ hq,
    fun g ↦ by
      rw [Graph.unsatVal_powerPreprocess g eval fallback family rotate hrotate T q
        walks hwalks hmem]
      have hpow := RegularConstraintGraph.le_unsatVal_power
        (g.regularPreprocess eval fallback family) T q hq hT
        (Graph.spectralExpansion_regularPreprocess_le g eval fallback family μ hgap) hμ'
      rwa [hsub] at hpow⟩

/-- **Stage 3 (Hadamard assignment-tester alphabet reduction)**: composing any fixed-alphabet
constraint graph with the six-query Hadamard assignment tester maps back to `SelectedAlphabet`
(of size `128`) in polynomial time, preserves well-formedness and satisfiability, retains `1/840`
of `unsatVal`, and incurs a linear size blowup. -/
theorem dinurAlphabetReduction_spec {α : Type} [FinEnum α] [Nonempty α]
    (enc : (α → α → Bool) ↪ List Bool) :
    ∃ (K_V K_E : ℕ), 0 < K_V ∧ 0 < K_E ∧
      Turing.MultiTapeTM.ComputableInPolyTime (Graph.composeSelectedEnumerated (α := α))
        (Graph.encoding enc) (Graph.encoding encConstraintTable) ∧
      (∀ g : Graph (α → α → Bool), g.WellFormed → g.composeSelectedEnumerated.WellFormed) ∧
      (∀ g : Graph (α → α → Bool),
        g.composeSelectedEnumerated.vertices = (g.vertices + g.edges.length) * K_V) ∧
      (∀ g : Graph (α → α → Bool),
        g.composeSelectedEnumerated.edges.length = g.edges.length * K_E) ∧
      (∀ g : Graph (α → α → Bool),
        (g.composeSelectedEnumerated.toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable) ∧
      (∀ g : Graph (α → α → Bool),
        (g.toGraph id).unsatVal / 840 ≤ (g.composeSelectedEnumerated.toGraph id).unsatVal) :=
  ⟨Nat.card (Graph.SelectedComposeSlot α),
    Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand α) * 6,
    Nat.card_pos, Nat.mul_pos Nat.card_pos (by decide),
    Graph.isPolyTime_composeSelectedEnumerated (graph := id) .id',
    fun _ hg ↦ hg.composeSelectedEnumerated,
    fun g ↦ by rw [Graph.vertices_composeSelectedEnumerated, Fintype.card_eq_nat_card],
    fun g ↦ by rw [Graph.length_edges_composeSelectedEnumerated, Fintype.card_eq_nat_card,
      mul_assoc],
    fun g ↦ Graph.satisfiable_composeSelectedEnumerated_iff g,
    fun g ↦ Graph.le_unsatVal_composeSelectedEnumerated g⟩

/-- **Stage 4 (Combined Dinur amplification round)**: one normalized amplification round over
`SelectedAlphabet` with the explicit arithmetic expander runs in polynomial time, emits well-formed
graphs with constant vertex and edge blowup factors, preserves satisfiability, and doubles
`unsatVal` up to `dinurGap`. -/
theorem dinurRound_spec :
    ∃ (step : Graph (SelectedAlphabet → SelectedAlphabet → Bool) →
        Graph (SelectedAlphabet → SelectedAlphabet → Bool)) (K_V K_E : ℕ),
      0 < K_V ∧ 0 < K_E ∧
      Turing.MultiTapeTM.ComputableInPolyTime step
        (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) ∧
      (∀ g, (step g).WellFormed) ∧
      (∀ g, (step g).vertices = K_V * g.edges.length) ∧
      (∀ g, (step g).edges.length = K_E * g.edges.length) ∧
      (∀ g, ((step g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable) ∧
      (∀ g, min (2 * (g.toGraph id).unsatVal) dinurGap ≤ ((step g).toGraph id).unsatVal) :=
  dinurRound_spec_aux

/-! #### End-to-End Properties of `dinurGapGraph` -/

/-- `dinurGapGraph` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_dinurGapGraph :
    _root_.Computability.ComputableInPolyTime _root_.Computability.encodeThreeSAT
      (Graph.encoding encConstraintTable) dinurGapGraph :=
  computableInPolyTime_threeSATToCNF.comp (computableInPolyTime_of_multiTape
    (isPolyTime_gapGraph (V := ℕ) (enc := encNat) (formula := id) .id'))

/-- Every graph produced by `dinurGapGraph` has all edge endpoints strictly below `vertices`. -/
theorem wellFormed_dinurGapGraph (Φ : _root_.Computability.ThreeSATInstance) :
    (dinurGapGraph Φ).WellFormed := wellFormed_gapGraph (threeSATToCNF Φ)

/-- Completeness and qualitative soundness: `dinurGapGraph Φ` is satisfiable if and only if `Φ`
is satisfiable. -/
theorem satisfiable_dinurGapGraph_iff (Φ : _root_.Computability.ThreeSATInstance) :
    ((dinurGapGraph Φ).toGraph id).Satisfiable ↔ Φ.IsSatisfiable := by
  rw [dinurGapGraph, satisfiable_gapGraph_iff, satisfiable_threeSATToCNF_iff]

/-- Quantitative constant-gap soundness: every unsatisfiable 3-SAT instance maps to a constraint
graph with unsatisfiability value at least `dinurGap`. -/
theorem dinurGap_le_unsatVal_dinurGapGraph {Φ : _root_.Computability.ThreeSATInstance}
    (hΦ : ¬ Φ.IsSatisfiable) : dinurGap ≤ ((dinurGapGraph Φ).toGraph id).unsatVal := by
  rw [dinurGap_def, dinurGapGraph]
  exact gap_le_unsatVal_gapGraph (threeSATToCNF Φ)
    fun hsat ↦ hΦ ((satisfiable_threeSATToCNF_iff Φ).mp hsat)

/-- Explicit polynomial size blowup: there exist universal constants `C, c : ℕ` such that for
every 3-SAT instance `Φ`, the vertex count, edge count, and encoded bit-length of `dinurGapGraph Φ`
are polynomially bounded in `Φ.clauses.length` and `(encodeThreeSAT Φ).length`. -/
theorem exists_poly_size_dinurGapGraph :
    ∃ C c : ℕ, ∀ Φ : _root_.Computability.ThreeSATInstance,
      (dinurGapGraph Φ).vertices ≤ C * (Φ.clauses.length + 1) ^ c ∧
      (dinurGapGraph Φ).edges.length ≤ C * (Φ.clauses.length + 1) ^ c ∧
      (Graph.encoding encConstraintTable (dinurGapGraph Φ)).length ≤
        C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c :=
  exists_poly_size_dinurGapGraph_aux

/-- **PCP theorem in hardness-of-approximation form**: distinguishing satisfiable binary constraint
graphs over `SelectedAlphabet` (`128` symbols) from those with value at most `1 - dinurGap` is
promise NP-hard under multi-stack polynomial-time reductions. -/
theorem isPromiseNPHard_gapTwoCSP :
    _root_.Computability.IsPromiseNPHard (Graph.encoding encConstraintTable)
      (Cslib.Complexity.GapTwoCSP SelectedAlphabet (1 - dinurGap)).yes
      (Cslib.Complexity.GapTwoCSP SelectedAlphabet (1 - dinurGap)).no :=
  isPromiseNPHard_of_cslib_npHard Cslib.Complexity.GapTwoCSP_npHard

end PaperLib.Complexity.PCP
