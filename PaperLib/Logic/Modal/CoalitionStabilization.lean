/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Lattice.Nat
public import PaperLib.Logic.Modal.CoalitionSemantics

import Mathlib.Data.Fintype.Order

/-!
# Top-Value Semantics, Pointwiseness, MRU Evaporation, and Temporal Stabilization

This module develops top-value (`= .top`) elimination rules, compound spatial and correctness
bridges, pointwiseness closure (`CoalitionLogic.Formula.IsPointwiseIn`), infinite-repetition and
most-recent-value (`mru`) evaporation identities, and uniform temporal stabilization bounds
(`PaperLib.CoalitionLogic.Stabilization.stabilizationTime`) for three-valued coalition modal
fixedpoint logic (`CoalitionLogic.Formula`) over semitopologies. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.CoalitionLogic.Stabilization.stabilizationTime`: first stage at which every formula in
  a finite list is simultaneously synchronous under a valuation.

## Main results

- `PaperLib.CoalitionLogic.Stabilization.validIn_strongImp_elim`,
  `PaperLib.CoalitionLogic.Stabilization.validIn_weakImp_elim`,
  `PaperLib.CoalitionLogic.Stabilization.validIn_everyoneAll_iff`: strong and weak modus ponens
  and global tolerant validity for `∀° □ φ`.
- `PaperLib.CoalitionLogic.Stabilization.denote_conj_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_disj_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_neg_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_exists_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_all_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_someoneAll_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_everyoneAll_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_quorumBox_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_coquorumDia_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_recent_eq_top_iff`,
  `PaperLib.CoalitionLogic.Stabilization.denote_urecent_eq_top_iff`: strict `.top`
  characterizations across connectives, quantifiers, spatial/quorum modalities, and past operators.
- `PaperLib.CoalitionLogic.Stabilization.denote_someoneAll_stage_indep`,
  `PaperLib.CoalitionLogic.Stabilization.denote_everyoneAll_stage_indep`,
  `PaperLib.CoalitionLogic.Stabilization.denote_quorumBox_stage_indep`,
  `PaperLib.CoalitionLogic.Stabilization.denote_coquorumDia_stage_indep`,
  `PaperLib.CoalitionLogic.Stabilization.denote_someoneAll_of_quorumBox_eq_top`,
  `PaperLib.CoalitionLogic.Stabilization.denote_eq_top_of_validIn_and_correct`,
  `PaperLib.CoalitionLogic.Stabilization.denote_exists_eq_top_of_validIn_and_correctUnary`,
  `PaperLib.CoalitionLogic.Stabilization.denote_quorumBox_eq_top_of_correct_and_everyoneAll`,
  `PaperLib.CoalitionLogic.Stabilization.denote_quorumBox_exists_eq_top_of_correctUnary`,
  `PaperLib.CoalitionLogic.Stabilization.exists_quorumBox_unaryPred_of_affineExists_someoneAll`:
  point/neighborhood invariance and correctness-to-consensus bridges.
- `PaperLib.CoalitionLogic.Stabilization.isPointwiseIn_tvF` and syntactic closure theorems:
  pointwiseness closure across atomic formulas, propositional connectives, quantifiers, quorum
  modalities, past modalities, and correctness formulas.
- `PaperLib.CoalitionLogic.Stabilization.validIn_infinitely_iff_infinite`,
  `PaperLib.CoalitionLogic.Stabilization.denote_infinitely_eq_top_iff_infinite`,
  `PaperLib.CoalitionLogic.Stabilization.validIn_infinitely_of_forall_ge`,
  `PaperLib.CoalitionLogic.Stabilization.denote_mru_evaporates_disj_top`,
  `PaperLib.CoalitionLogic.Stabilization.denote_mru_evaporates_disj_pred`: infinite-repetition
  equivalences and witness/predicate evaporation for `mru`.
- `PaperLib.CoalitionLogic.Stabilization.isSynchronousAt_iff_forall_gt`,
  `PaperLib.CoalitionLogic.Stabilization.isSynchronousAt_mono`,
  `PaperLib.CoalitionLogic.Stabilization.exists_isSynchronousAt_of_finally`,
  `PaperLib.CoalitionLogic.Stabilization.stabilizationTime_spec`,
  `PaperLib.CoalitionLogic.Stabilization.validAtStage_of_gt_stabilizationTime`: uniform temporal
  stabilization over finite point spaces.

## References

- Murdoch J. Gabbay (2025), *Declarative distributed algorithms as axiomatic theories in
  three-valued modal logic over semitopologies*, `arXiv:2512.21137`,
  `doi:10.48550/arxiv.2512.21137`.
- Murdoch J. Gabbay (2026), *Semiframes: the algebra of semitopologies and actionable coalitions*,
  *Mathematical Structures in Computer Science*, `doi:10.1017/s096012952510042x`
  (`arXiv:2310.00956`).
-/

public section

namespace PaperLib.CoalitionLogic.Stabilization

open _root_.CoalitionLogic
open PaperLib (Semitopology)

universe u v w

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-! ### Modus ponens and top-value (`= .top`) characterizations -/

section TopCharacterizations

variable {n : ℕ} {p : Point} {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
  {val : Valuation Sig Point Val}

/-- Strong modus ponens: validity of `φ.strongImp ψ` and `φ = .top` force `ψ = .top`. -/
theorem validIn_strongImp_elim {φ ψ : Formula Sig Point Val}
    (himp : Formula.ValidIn n p O val (φ.strongImp ψ)) (hφ : φ.denote n p O val = .top) :
    ψ.denote n p O val = .top :=
  ((Formula.validIn_strongImp_iff n p O val φ ψ).mp himp
    ((Formula.validIn_modT_iff n p O val φ).mpr hφ)) |> (Formula.validIn_modT_iff n p O val ψ).mp

/-- Weak modus ponens: validity of `φ.weakImp ψ` and `φ = .top` force validity of `ψ`. -/
theorem validIn_weakImp_elim {φ ψ : Formula Sig Point Val}
    (himp : Formula.ValidIn n p O val (φ.weakImp ψ)) (hφ : φ.denote n p O val = .top) :
    Formula.ValidIn n p O val ψ :=
  (Formula.validIn_weakImp_iff n p O val φ ψ).mp himp
    ((Formula.validIn_modT_iff n p O val φ).mpr hφ)

/-- Strict truth `.top` characterization for conjunction `φ.conj ψ`. -/
theorem denote_conj_eq_top_iff {φ ψ : Formula Sig Point Val} :
    (φ.conj ψ).denote n p O val = .top ↔
      φ.denote n p O val = .top ∧ ψ.denote n p O val = .top := by
  rw [Formula.denote_conj]; cases φ.denote n p O val <;> cases ψ.denote n p O val <;> decide

/-- Strict truth `.top` characterization for disjunction `φ.disj ψ`. -/
theorem denote_disj_eq_top_iff {φ ψ : Formula Sig Point Val} :
    (φ.disj ψ).denote n p O val = .top ↔
      φ.denote n p O val = .top ∨ ψ.denote n p O val = .top := by
  rw [Formula.denote_disj]; cases φ.denote n p O val <;> cases ψ.denote n p O val <;> decide

/-- Strict truth `.top` characterization for negation `φ.neg`. -/
theorem denote_neg_eq_top_iff {φ : Formula Sig Point Val} :
    φ.neg.denote n p O val = .top ↔ φ.denote n p O val = .bot := by
  rw [Formula.denote_neg, PaperLib.KleeneThreeChain.inv_eq_top_iff]

/-- Strict truth `.top` characterization for existential quantification `Formula.exists a φ`. -/
theorem denote_exists_eq_top_iff {a : VarSymb} {φ : Formula Sig Point Val} :
    (Formula.exists a φ).denote n p O val = .top ↔
      ∃ v : Val, (φ.substVarVal a v).denote n p O val = .top := by
  rw [Formula.denote_exists, KleeneThreeChain.kSup_eq_top_iff, Set.mem_range]

/-- Strict truth `.top` characterization for universal quantification `Formula.all a φ`. -/
theorem denote_all_eq_top_iff {a : VarSymb} {φ : Formula Sig Point Val} :
    (Formula.all a φ).denote n p O val = .top ↔
      ∀ v : Val, (φ.substVarVal a v).denote n p O val = .top := by
  rw [Formula.denote_all, KleeneThreeChain.kInf_eq_top_iff, Set.forall_mem_range]

/-- Strict truth `.top` characterization for the neighborhood existential modality `φ.someone`. -/
theorem denote_someone_eq_top_iff {φ : Formula Sig Point Val} :
    φ.someone.denote n p O val = .top ↔ ∃ p' ∈ O.1, φ.denote n p' O val = .top := by
  rw [Formula.denote_someone, KleeneThreeChain.kSup_eq_top_iff, Set.mem_image]

/-- Strict truth `.top` characterization for the neighborhood universal modality `φ.everyone`. -/
theorem denote_everyone_eq_top_iff {φ : Formula Sig Point Val} :
    φ.everyone.denote n p O val = .top ↔ ∀ p' ∈ O.1, φ.denote n p' O val = .top := by
  rw [Formula.denote_everyone, KleeneThreeChain.kInf_eq_top_iff, Set.forall_mem_image]

/-- Strict truth `.top` characterization for the open-set existential modality `φ.quorum`. -/
theorem denote_quorum_eq_top_iff {φ : Formula Sig Point Val} :
    φ.quorum.denote n p O val = .top ↔
      ∃ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        φ.denote n p O' val = .top := by
  rw [Formula.denote_quorum, KleeneThreeChain.kSup_eq_top_iff, Set.mem_range]

/-- Strict truth `.top` characterization for the open-set universal modality `φ.coquorum`. -/
theorem denote_coquorum_eq_top_iff {φ : Formula Sig Point Val} :
    φ.coquorum.denote n p O val = .top ↔
      ∀ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        φ.denote n p O' val = .top := by
  rw [Formula.denote_coquorum, KleeneThreeChain.kInf_eq_top_iff, Set.forall_mem_range]

/-- Strict truth `.top` characterization for the global existential modality `φ.someoneAll`. -/
theorem denote_someoneAll_eq_top_iff {φ : Formula Sig Point Val} :
    φ.someoneAll.denote n p O val = .top ↔
      ∃ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        ∃ p' ∈ O'.1, φ.denote n p' O' val = .top := by
  rw [Formula.someoneAll_def, denote_quorum_eq_top_iff]
  exact exists_congr fun _ ↦ denote_someone_eq_top_iff

/-- Strict truth `.top` characterization for the global universal modality `φ.everyoneAll`. -/
theorem denote_everyoneAll_eq_top_iff {φ : Formula Sig Point Val} :
    φ.everyoneAll.denote n p O val = .top ↔
      ∀ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        ∀ p' ∈ O'.1, φ.denote n p' O' val = .top := by
  rw [Formula.everyoneAll_def, denote_coquorum_eq_top_iff]
  exact forall_congr' fun _ ↦ denote_everyone_eq_top_iff

/-- Tolerant validity characterization for the global universal modality `φ.everyoneAll`. -/
theorem validIn_everyoneAll_iff {φ : Formula Sig Point Val} :
    Formula.ValidIn n p O val φ.everyoneAll ↔
      ∀ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        ∀ p' ∈ O'.1, Formula.ValidIn n p' O' val φ := by
  rw [Formula.everyoneAll_def, Formula.validIn_coquorum_iff]
  exact forall_congr' fun O' ↦ Formula.validIn_everyone_iff n p O' val φ

/-- Strict truth `.top` characterization for the quorum-box modality `φ.quorumBox`. -/
theorem denote_quorumBox_eq_top_iff {φ : Formula Sig Point Val} :
    φ.quorumBox.denote n p O val = .top ↔
      ∃ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        ∀ p' ∈ O'.1, φ.denote n p' O' val = .top := by
  rw [Formula.quorumBox_def, denote_quorum_eq_top_iff]
  exact exists_congr fun _ ↦ denote_everyone_eq_top_iff

/-- Strict truth `.top` characterization for the coquorum-diamond modality `φ.coquorumDia`. -/
theorem denote_coquorumDia_eq_top_iff {φ : Formula Sig Point Val} :
    φ.coquorumDia.denote n p O val = .top ↔
      ∀ O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
        ∃ p' ∈ O'.1, φ.denote n p' O' val = .top := by
  rw [Formula.coquorumDia_def, denote_coquorum_eq_top_iff]
  exact forall_congr' fun _ ↦ denote_someone_eq_top_iff

/-- Strict truth `.top` characterization for strict past `φ.recent` when `φ` has no free
fixedpoint variable. -/
theorem denote_recent_eq_top_iff {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    φ.recent.denote n p O val = .top ↔ ∃ n' < n, φ.denote n' p O val = .top := by
  rw [Formula.denote_recent hφ, KleeneThreeChain.kSup_eq_top_iff, Set.mem_ofPred_eq]

/-- Strict truth `.top` characterization for weak past `φ.urecent` when `φ` has no free
fixedpoint variable. -/
theorem denote_urecent_eq_top_iff {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    φ.urecent.denote n p O val = .top ↔ ∃ n' ≤ n, φ.denote n' p O val = .top := by
  rw [Formula.denote_urecent hφ, KleeneThreeChain.kSup_eq_top_iff, Set.mem_ofPred_eq]

end TopCharacterizations

/-! ### Stage invariance, compound modalities, and correctness bridges -/

section StageIndependenceAndBridges

variable {n : ℕ} {val : Valuation Sig Point Val}

/-- The denotation of `φ.someoneAll` is independent of the ambient point and nonempty open set. -/
theorem denote_someoneAll_stage_indep {φ : Formula Sig Point Val} {p₁ p₂ : Point}
    {O₁ O₂ : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}} :
    φ.someoneAll.denote n p₁ O₁ val = φ.someoneAll.denote n p₂ O₂ val := by
  simp only [Formula.denote_someoneAll]

/-- The denotation of `φ.everyoneAll` is independent of the ambient point and nonempty open set. -/
theorem denote_everyoneAll_stage_indep {φ : Formula Sig Point Val} {p₁ p₂ : Point}
    {O₁ O₂ : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}} :
    φ.everyoneAll.denote n p₁ O₁ val = φ.everyoneAll.denote n p₂ O₂ val := by
  simp only [Formula.denote_everyoneAll]

/-- The denotation of `φ.quorumBox` is independent of the ambient point and nonempty open set. -/
theorem denote_quorumBox_stage_indep {φ : Formula Sig Point Val} {p₁ p₂ : Point}
    {O₁ O₂ : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}} :
    φ.quorumBox.denote n p₁ O₁ val = φ.quorumBox.denote n p₂ O₂ val := by
  simp only [Formula.denote_quorumBox]

/-- The denotation of `φ.coquorumDia` is independent of the ambient point and nonempty open set.
-/
theorem denote_coquorumDia_stage_indep {φ : Formula Sig Point Val} {p₁ p₂ : Point}
    {O₁ O₂ : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}} :
    φ.coquorumDia.denote n p₁ O₁ val = φ.coquorumDia.denote n p₂ O₂ val := by
  simp only [Formula.denote_coquorumDia]

variable {p : Point} {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}

/-- Because every quorum is nonempty, `quorumBox φ = .top` implies `someoneAll φ = .top`. -/
theorem denote_someoneAll_of_quorumBox_eq_top {φ : Formula Sig Point Val}
    (h : φ.quorumBox.denote n p O val = .top) : φ.someoneAll.denote n p O val = .top := by
  obtain ⟨O', hO'⟩ := denote_quorumBox_eq_top_iff.mp h
  obtain ⟨p', hp'⟩ := (Semitopology.mem_nonemptyOpens_iff.mp O'.2).2
  exact denote_someoneAll_eq_top_iff.mpr ⟨O', p', hp', hO' p' hp'⟩

/-- Tolerant validity together with correctness forces strict truth `.top`. -/
theorem denote_eq_top_of_validIn_and_correct {φ : Formula Sig Point Val}
    (hval : Formula.ValidIn n p O val φ) (hcor : Formula.ValidIn n p O val φ.correct) :
    φ.denote n p O val = .top := by
  rw [Formula.correct_def, Formula.validIn_modTF_iff] at hcor
  exact hcor.resolve_right ((Formula.validIn_iff_ne_bot _ _ _ _ _).mp hval)

/-- Tolerant validity of `∃ a, P a` together with unary correctness forces `.top`. -/
theorem denote_exists_eq_top_of_validIn_and_correctUnary {P : Sig.PredSymb}
    {hP : Sig.arity P = 1} {a : VarSymb}
    (hex : Formula.ValidIn n p O val (Formula.exists a (Formula.unaryPred P hP (.var a))))
    (hcor : Formula.ValidIn n p O val (Formula.correctUnary P hP)) :
    (Formula.exists a (Formula.unaryPred P hP (.var a))).denote n p O val = .top := by
  obtain ⟨v, hv⟩ := (Formula.validIn_exists_iff n p O val _ a).mp hex
  rw [Formula.validIn_def, Formula.denote_correctUnary,
    KleeneThreeChain.kInf_mem_tolerantSet_iff, Set.forall_mem_range] at hcor
  have hcl : PaperLib.KleeneThreeChain.IsBooleanVal (val P n p (fun _ ↦ v)) :=
    (KleeneThreeChain.modTF_mem_tolerantSet_iff_isClassical _).mp (hcor v)
  simp only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
    Formula.validIn_iff_ne_bot, Formula.denote_unaryPred_val] at hv
  rw [denote_exists_eq_top_iff]
  refine ⟨v, ?_⟩
  simp only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
    Formula.denote_unaryPred_val]
  exact hcl.resolve_right hv

/-- Quorum correctness together with global tolerant validity of `φ` yields `quorumBox φ = .top`.
-/
theorem denote_quorumBox_eq_top_of_correct_and_everyoneAll {φ : Formula Sig Point Val}
    (hcor : Formula.ValidIn n p O val φ.correct.quorumBox)
    (hevery : Formula.ValidIn n p O val φ.everyoneAll) :
    φ.quorumBox.denote n p O val = .top := by
  rw [Formula.quorumBox_def, Formula.validIn_quorum_iff] at hcor
  obtain ⟨O', hO'⟩ := hcor
  rw [Formula.validIn_everyone_iff] at hO'
  rw [validIn_everyoneAll_iff] at hevery
  exact denote_quorumBox_eq_top_iff.mpr
    ⟨O', fun p' hp' ↦ denote_eq_top_of_validIn_and_correct (hevery O' p' hp') (hO' p' hp')⟩

/-- Quorum unary correctness together with global tolerant validity of `∃ a, P a` yields
`(∃ a, P a).quorumBox = .top`. -/
theorem denote_quorumBox_exists_eq_top_of_correctUnary {P : Sig.PredSymb}
    {hP : Sig.arity P = 1} {a : VarSymb}
    (hcor : Formula.ValidIn n p O val (Formula.correctUnary P hP).quorumBox)
    (hevery : Formula.ValidIn n p O val
      (Formula.exists a (Formula.unaryPred P hP (.var a))).everyoneAll) :
    (Formula.exists a (Formula.unaryPred P hP (.var a))).quorumBox.denote n p O val = .top := by
  rw [Formula.quorumBox_def, Formula.validIn_quorum_iff] at hcor
  obtain ⟨O', hO'⟩ := hcor
  rw [Formula.validIn_everyone_iff] at hO'
  rw [validIn_everyoneAll_iff] at hevery
  exact denote_quorumBox_eq_top_iff.mpr ⟨O', fun p' hp' ↦
    denote_exists_eq_top_of_validIn_and_correctUnary (hevery O' p' hp') (hO' p' hp')⟩

/-- Consensus bridge: quorum unary correctness, global tolerant validity of `∃ a, P a`, and
`affineExists a (P a).someoneAll` force `∃ a, (P a).quorumBox = .top`. -/
theorem exists_quorumBox_unaryPred_of_affineExists_someoneAll {P : Sig.PredSymb}
    {hP : Sig.arity P = 1} {a : VarSymb}
    (hcor : Formula.ValidIn n p O val (Formula.correctUnary P hP).quorumBox)
    (hevery : Formula.ValidIn n p O val
      (Formula.exists a (Formula.unaryPred P hP (.var a))).everyoneAll)
    (haff : Formula.ValidIn n p O val
      (Formula.affineExists a (Formula.unaryPred P hP (.var a)).someoneAll)) :
    (Formula.exists a (Formula.unaryPred P hP (.var a)).quorumBox).denote n p O val = .top := by
  obtain ⟨O', hO'⟩ := denote_quorumBox_eq_top_iff.mp
    (denote_quorumBox_exists_eq_top_of_correctUnary hcor hevery)
  obtain ⟨p₀, hp₀⟩ := (Semitopology.mem_nonemptyOpens_iff.mp O'.2).2
  obtain ⟨v₀, hv₀⟩ := denote_exists_eq_top_iff.mp (hO' p₀ hp₀)
  simp only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
    Formula.denote_unaryPred_val] at hv₀
  rw [Formula.validIn_def, Formula.denote_affineExists_mem_tolerantSet_iff] at haff
  have hsomeone : ∀ {p' : Point} (_ : p' ∈ O'.1) {v : Val}, val P n p' (fun _ ↦ v) = .top →
      (((Formula.unaryPred P hP (.var a)).someoneAll).substVarVal a v).denote n p O val =
        .top := fun {_} hp' {v} hv ↦ by
    rw [Formula.substVarVal_someoneAll, denote_someoneAll_eq_top_iff]
    refine ⟨O', _, hp', ?_⟩
    simpa only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
      Formula.denote_unaryPred_val] using hv
  refine denote_exists_eq_top_iff.mpr ⟨v₀, ?_⟩
  rw [Formula.substVarVal_quorumBox, denote_quorumBox_eq_top_iff]
  refine ⟨O', fun p' hp' ↦ ?_⟩
  obtain ⟨v', hv'⟩ := denote_exists_eq_top_iff.mp (hO' p' hp')
  simp only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
    Formula.denote_unaryPred_val] at hv'
  have heq : v' = v₀ := haff v' v₀ (hsomeone hp' hv') (hsomeone hp₀ hv₀)
  simpa only [Formula.substVarVal_unaryPred, Term.substVar_var, ↓reduceIte,
    Formula.denote_unaryPred_val, heq] using hv'

end StageIndependenceAndBridges

/-! ### Pointwise closure (`CoalitionLogic.Formula.IsPointwiseIn`) -/

section PointwiseClosure

private lemma pt_iff {φ : Formula Sig Point Val} :
    φ.IsPointwiseIn ↔ ∀ n p O O' val, φ.denote n p O val = φ.denote n p O' val := by
  rw [Formula.isPointwiseIn_def]; simp only [Formula.isPointwiseAt_def]
  exact ⟨fun h n p O O' val ↦ h n val p O O', fun h n val p O O' ↦ h n p O O' val⟩

private lemma pt_of {φ : Formula Sig Point Val}
    (h : ∀ n p O O' val, φ.denote n p O val = φ.denote n p O' val) : φ.IsPointwiseIn :=
  pt_iff.mpr h

private lemma pt_un {φ ψ : Formula Sig Point Val} (f : KleeneThreeChain → KleeneThreeChain)
    (h : ∀ n p O val, ψ.denote n p O val = f (φ.denote n p O val)) (hφ : φ.IsPointwiseIn) :
    ψ.IsPointwiseIn := pt_of fun n p O O' val ↦ by rw [h, h, pt_iff.mp hφ n p O O' val]

private lemma pt_bin {φ ψ χ : Formula Sig Point Val}
    (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (h : ∀ n p O val, χ.denote n p O val = f (φ.denote n p O val) (ψ.denote n p O val))
    (hφ : φ.IsPointwiseIn) (hψ : ψ.IsPointwiseIn) : χ.IsPointwiseIn :=
  pt_of fun n p O O' val ↦ by rw [h, h, pt_iff.mp hφ n p O O' val, pt_iff.mp hψ n p O O' val]

private lemma pt_quant {φ ψ : Formula Sig Point Val} (g : Set KleeneThreeChain → KleeneThreeChain)
    {a : VarSymb} (h : ∀ n p O val, ψ.denote n p O val =
      g (Set.range fun v : Val ↦ (φ.substVarVal a v).denote n p O val))
    (hφ : ∀ v : Val, (φ.substVarVal a v).IsPointwiseIn) : ψ.IsPointwiseIn :=
  pt_of fun n p O O' val ↦ by
    rw [h, h]; refine congrArg g (Set.ext fun c ↦ ?_); simp only [Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [← hv, pt_iff.mp (hφ v) n p O O' val]⟩,
      fun ⟨v, hv⟩ ↦ ⟨v, by rw [← hv, pt_iff.mp (hφ v) n p O O' val]⟩⟩

private lemma pt_past {φ ψ : Formula Sig Point Val} (P : ℕ → ℕ → Prop)
    (h : ∀ n p O val, ψ.denote n p O val =
      KleeneThreeChain.kSup {c | ∃ n', P n' n ∧ φ.denote n' p O val = c})
    (hpt : φ.IsPointwiseIn) : ψ.IsPointwiseIn :=
  pt_of fun n p O O' val ↦ by
    rw [h, h]; refine congrArg KleeneThreeChain.kSup (Set.ext fun c ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨n', hn', hc⟩ ↦ ⟨n', hn', by rw [← hc, pt_iff.mp hpt n' p O O' val]⟩,
      fun ⟨n', hn', hc⟩ ↦ ⟨n', hn', by rw [← hc, pt_iff.mp hpt n' p O O' val]⟩⟩

/-- Falsity constant `Formula.tvF` is pointwise. -/
@[simp] theorem isPointwiseIn_tvF : (Formula.tvF : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_tvF]

/-- Truth constant `Formula.tvT` is pointwise. -/
@[simp] theorem isPointwiseIn_tvT : (Formula.tvT : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_tvT]

/-- Middle truth constant `Formula.tvB` is pointwise. -/
@[simp] theorem isPointwiseIn_tvB : (Formula.tvB : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_tvB]

/-- Atomic term equality `Formula.eq t₁ t₂` is pointwise. -/
@[simp] theorem isPointwiseIn_eq (t₁ t₂ : Term Val) :
    (Formula.eq t₁ t₂ : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_eq]

/-- Atomic term disequality `Formula.neq t₁ t₂` is pointwise. -/
@[simp] theorem isPointwiseIn_neq (t₁ t₂ : Term Val) :
    (Formula.neq t₁ t₂ : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_neq, Formula.denote_eq]

/-- Atomic predicate application `Formula.pred P args` is pointwise. -/
@[simp] theorem isPointwiseIn_pred (P : Sig.PredSymb) (args : Fin (Sig.arity P) → Term Val) :
    (Formula.pred P args : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_pred]

/-- Unary predicate application `Formula.unaryPred P hP t` is pointwise. -/
@[simp] theorem isPointwiseIn_unaryPred (P : Sig.PredSymb) (hP : Sig.arity P = 1)
    (t : Term Val) : (Formula.unaryPred P hP t : Formula Sig Point Val).IsPointwiseIn := by
  rw [Formula.unaryPred_def]; exact isPointwiseIn_pred P (fun _ ↦ t)

/-- Pointwiseness is preserved by negation `Formula.neg`. -/
theorem isPointwiseIn_neg {φ : Formula Sig Point Val} : φ.IsPointwiseIn → φ.neg.IsPointwiseIn :=
  pt_un _ fun _ _ _ _ ↦ Formula.denote_neg _ _ _ _ _

/-- Pointwiseness is preserved by the strict truth modality `Formula.modT`. -/
theorem isPointwiseIn_modT {φ : Formula Sig Point Val} : φ.IsPointwiseIn → φ.modT.IsPointwiseIn :=
  pt_un _ fun _ _ _ _ ↦ Formula.denote_modT _ _ _ _ _

/-- Pointwiseness is preserved by the strict falsity modality `Formula.modF`. -/
theorem isPointwiseIn_modF {φ : Formula Sig Point Val} : φ.IsPointwiseIn → φ.modF.IsPointwiseIn :=
  pt_un _ fun _ _ _ _ ↦ Formula.denote_modF _ _ _ _ _

/-- Pointwiseness is preserved by the middle-value modality `Formula.modB`. -/
theorem isPointwiseIn_modB {φ : Formula Sig Point Val} : φ.IsPointwiseIn → φ.modB.IsPointwiseIn :=
  pt_un _ fun _ _ _ _ ↦ Formula.denote_modB _ _ _ _ _

/-- Pointwiseness is preserved by the tolerant-truth modality `Formula.modTB`. -/
theorem isPointwiseIn_modTB {φ : Formula Sig Point Val} :
    φ.IsPointwiseIn → φ.modTB.IsPointwiseIn := pt_un _ fun _ _ _ _ ↦ Formula.denote_modTB _ _ _ _ _

/-- Pointwiseness is preserved by the classicality modality `Formula.modTF`. -/
theorem isPointwiseIn_modTF {φ : Formula Sig Point Val} :
    φ.IsPointwiseIn → φ.modTF.IsPointwiseIn := pt_un _ fun _ _ _ _ ↦ Formula.denote_modTF _ _ _ _ _

/-- Pointwiseness is preserved by the non-strictness modality `Formula.modFB`. -/
theorem isPointwiseIn_modFB {φ : Formula Sig Point Val} :
    φ.IsPointwiseIn → φ.modFB.IsPointwiseIn := pt_un _ fun _ _ _ _ ↦ Formula.denote_modFB _ _ _ _ _

/-- Pointwiseness is preserved by conjunction `Formula.conj`. -/
theorem isPointwiseIn_conj {φ ψ : Formula Sig Point Val} :
    φ.IsPointwiseIn → ψ.IsPointwiseIn → (φ.conj ψ).IsPointwiseIn :=
  pt_bin _ fun _ _ _ _ ↦ Formula.denote_conj _ _ _ _ _ _

/-- Pointwiseness is preserved by disjunction `Formula.disj`. -/
theorem isPointwiseIn_disj {φ ψ : Formula Sig Point Val} :
    φ.IsPointwiseIn → ψ.IsPointwiseIn → (φ.disj ψ).IsPointwiseIn :=
  pt_bin _ fun _ _ _ _ ↦ Formula.denote_disj _ _ _ _ _ _

/-- Pointwiseness is preserved by weak implication `Formula.weakImp`. -/
theorem isPointwiseIn_weakImp {φ ψ : Formula Sig Point Val} :
    φ.IsPointwiseIn → ψ.IsPointwiseIn → (φ.weakImp ψ).IsPointwiseIn :=
  pt_bin _ fun _ _ _ _ ↦ Formula.denote_weakImp _ _ _ _ _ _

/-- Pointwiseness is preserved by strong implication `Formula.strongImp`. -/
theorem isPointwiseIn_strongImp {φ ψ : Formula Sig Point Val} :
    φ.IsPointwiseIn → ψ.IsPointwiseIn → (φ.strongImp ψ).IsPointwiseIn :=
  pt_bin _ fun _ _ _ _ ↦ Formula.denote_strongImp _ _ _ _ _ _

/-- Pointwiseness is preserved by existential quantification when all value instances are
pointwise. -/
theorem isPointwiseIn_exists {a : VarSymb} {φ : Formula Sig Point Val} :
    (∀ v : Val, (φ.substVarVal a v).IsPointwiseIn) → (Formula.exists a φ).IsPointwiseIn :=
  pt_quant _ fun n p O val ↦ Formula.denote_exists φ n p O val a

/-- Pointwiseness is preserved by universal quantification when all value instances are
pointwise. -/
theorem isPointwiseIn_all {a : VarSymb} {φ : Formula Sig Point Val} :
    (∀ v : Val, (φ.substVarVal a v).IsPointwiseIn) → (Formula.all a φ).IsPointwiseIn :=
  pt_quant _ fun n p O val ↦ Formula.denote_all φ a n p O val

/-- Every global existential formula `φ.someoneAll` is pointwise. -/
@[simp] theorem isPointwiseIn_someoneAll (φ : Formula Sig Point Val) :
    φ.someoneAll.IsPointwiseIn := pt_of fun _ _ _ _ _ ↦ denote_someoneAll_stage_indep

/-- Every global universal formula `φ.everyoneAll` is pointwise. -/
@[simp] theorem isPointwiseIn_everyoneAll (φ : Formula Sig Point Val) :
    φ.everyoneAll.IsPointwiseIn := pt_of fun _ _ _ _ _ ↦ denote_everyoneAll_stage_indep

/-- Every quorum-box formula `φ.quorumBox` is pointwise. -/
@[simp] theorem isPointwiseIn_quorumBox (φ : Formula Sig Point Val) :
    φ.quorumBox.IsPointwiseIn := pt_of fun _ _ _ _ _ ↦ denote_quorumBox_stage_indep

/-- Every coquorum-diamond formula `φ.coquorumDia` is pointwise. -/
@[simp] theorem isPointwiseIn_coquorumDia (φ : Formula Sig Point Val) :
    φ.coquorumDia.IsPointwiseIn := pt_of fun _ _ _ _ _ ↦ denote_coquorumDia_stage_indep

/-- Every quorum formula `φ.quorum` is pointwise. -/
@[simp] theorem isPointwiseIn_quorum (φ : Formula Sig Point Val) : φ.quorum.IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_quorum]

/-- Every coquorum formula `φ.coquorum` is pointwise. -/
@[simp] theorem isPointwiseIn_coquorum (φ : Formula Sig Point Val) : φ.coquorum.IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_coquorum]

/-- Pointwiseness is preserved by strict past `Formula.recent` for fixedpoint-closed formulas. -/
theorem isPointwiseIn_recent {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    φ.IsPointwiseIn → φ.recent.IsPointwiseIn :=
  pt_past (· < ·) fun _ _ _ _ ↦ Formula.denote_recent hφ _ _ _ _

/-- Pointwiseness is preserved by weak past `Formula.urecent` for fixedpoint-closed formulas. -/
theorem isPointwiseIn_urecent {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    φ.IsPointwiseIn → φ.urecent.IsPointwiseIn :=
  pt_past (· ≤ ·) fun _ _ _ _ ↦ Formula.denote_urecent hφ _ _ _ _

/-- Pointwiseness is preserved by the correctness modality `Formula.correct`. -/
theorem isPointwiseIn_correct {φ : Formula Sig Point Val} :
    φ.IsPointwiseIn → φ.correct.IsPointwiseIn :=
  pt_un _ fun _ _ _ _ ↦ Formula.denote_correct _ _ _ _ _

/-- Every unary predicate correctness formula `Formula.correctUnary P hP` is pointwise. -/
@[simp] theorem isPointwiseIn_correctUnary (P : Sig.PredSymb) (hP : Sig.arity P = 1) :
    (Formula.correctUnary P hP : Formula Sig Point Val).IsPointwiseIn :=
  pt_of fun _ _ _ _ _ ↦ by simp only [Formula.denote_correctUnary]

end PointwiseClosure

/-! ### Infinite repetition and MRU disjunction evaporation -/

section InfinitelyAndMru

private lemma forall_gt_exists_gt_iff_infinite (n : ℕ) (P : ℕ → Prop) :
    (∀ n' > n, ∃ n'' > n', P n'') ↔ {m : ℕ | P m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; refine ⟨fun h a ↦ ?_, fun h n' _ ↦ ?_⟩
  · obtain ⟨n'', hn'', hP⟩ := h (max n a + 1) (by omega); exact ⟨n'', hP, by omega⟩
  · obtain ⟨n'', hP, hn''⟩ := h n'; exact ⟨n'', hn'', hP⟩

/-- Tolerant validity of `φ.infinitely` characterizes infinitely many valid stages. -/
theorem validIn_infinitely_iff_infinite {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    Formula.ValidIn n p O val φ.infinitely ↔
      {m : ℕ | Formula.ValidIn m p O val φ}.Infinite := by
  rw [Formula.validIn_infinitely_iff hφ, forall_gt_exists_gt_iff_infinite]

/-- `φ.infinitely` denotes `.top` iff `φ` denotes `.top` at infinitely many stages. -/
theorem denote_infinitely_eq_top_iff_infinite {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    φ.infinitely.denote n p O val = .top ↔ {m : ℕ | φ.denote m p O val = .top}.Infinite := by
  rw [Formula.denote_infinitely hφ, KleeneThreeChain.kInf_eq_top_iff,
    ← forall_gt_exists_gt_iff_infinite n]
  simp only [Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun h n' hn' ↦ ?_, fun h c n' hn' hce ↦ ?_⟩
  · have htop := h _ n' hn' rfl
    rwa [KleeneThreeChain.kSup_eq_top_iff, Set.mem_ofPred_eq] at htop
  · rw [← hce, KleeneThreeChain.kSup_eq_top_iff, Set.mem_ofPred_eq]; exact h n' hn'

/-- If `φ` is tolerantly valid at all stages `m ≥ N`, then `φ.infinitely` is valid at `n`. -/
theorem validIn_infinitely_of_forall_ge {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ∀ N : ℕ, (∀ m ≥ N, Formula.ValidIn m p O val φ) → Formula.ValidIn n p O val φ.infinitely :=
  fun N hN ↦ (Formula.validIn_infinitely_iff hφ).mpr
    fun n' _ ↦ ⟨max (n' + 1) N, by omega, hN _ (le_max_right _ _)⟩

private lemma mru_exists_var_eq_top {a b : VarSymb} {φ : Formula Sig Point Val} {n : ℕ}
    {p : Point} {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} (hφ : φ.hasFreeFVar = false) (hb : b ∉ φ.allVars)
    (hprev : ∃ n' < n, (Formula.exists a φ).denote n' p O val = .top) :
    ∃ v : Val, ((Formula.mru a φ (.var b)).substVarVal b v).denote n p O val = .top := by
  classical
  let S := (Finset.range n).filter fun m ↦ (Formula.exists a φ).denote m p O val = .top
  have hSne : S.Nonempty := by
    obtain ⟨n', hn', hPn'⟩ := hprev
    exact ⟨n', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn', hPn'⟩⟩
  have hmS := Finset.max'_mem S hSne
  rw [Finset.mem_filter, Finset.mem_range] at hmS
  obtain ⟨v, hv⟩ := denote_exists_eq_top_iff.mp hmS.2
  refine ⟨v, ?_⟩; rw [Formula.substVarVal_mru_var hb v, Formula.denote_mru_val_eq_top_iff hφ]
  refine ⟨S.max' hSne, hmS.1, hmS.2, fun k hmk hkn hPk ↦ ?_, hv⟩
  have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hPk⟩); omega

private lemma notMem_freeVars_recent_exists_modT_neg {a b : VarSymb} {φ : Formula Sig Point Val}
    (hb : b ∉ φ.allVars) : b ∉ ((Formula.exists a φ).recent.modT.neg).freeVars := by
  rw [Formula.freeVars_neg, Formula.freeVars_modT, Formula.freeVars_recent, Formula.freeVars_exists,
    Finset.mem_erase]
  exact fun h ↦ hb (Formula.freeVars_subset_allVars φ h.2)

private lemma recent_modT_eq_bot_of_not_prev {a : VarSymb} {φ : Formula Sig Point Val} {n : ℕ}
    {p : Point} {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (hprev : ∀ n' < n, (Formula.exists a φ).denote n' p O val ≠ .top) :
    ((Formula.exists a φ).recent.modT).denote n p O val = .bot := by
  rw [Formula.denote_modT, KleeneThreeChain.modT_eq_bot_iff, ne_eq,
    denote_recent_eq_top_iff (by simp [hφ])]
  rintro ⟨n', hn', htop⟩; exact hprev n' hn' htop

private lemma bot_sup_k3 (x : KleeneThreeChain) : KleeneThreeChain.bot ⊔ x = x := by cases x <;> rfl

private lemma top_inf_k3 (x : KleeneThreeChain) : KleeneThreeChain.top ⊓ x = x := by cases x <;> rfl

/-- Witness evaporation for `mru` with a default value `u : Val`: the existential disjunction
`(∃ b, mru a φ b ∨ (¬ T(recent (∃ a, φ)) ∧ b = u))` always denotes `.top`. -/
theorem denote_mru_evaporates_disj_top {a b : VarSymb}
    {φ : Formula Sig Point Val} {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (hb : b ∉ φ.allVars) (u : Val) :
    (Formula.exists b ((Formula.mru a φ (.var b)).disj
      (((Formula.exists a φ).recent.modT.neg).conj (Formula.eq (.var b) (.val u))))).denote
        n p O val = .top := by
  classical
  rw [denote_exists_eq_top_iff]
  by_cases hprev : ∃ n' < n, (Formula.exists a φ).denote n' p O val = .top
  · obtain ⟨v, hv⟩ := mru_exists_var_eq_top hφ hb hprev
    exact ⟨v, by rw [Formula.substVarVal_disj, denote_disj_eq_top_iff]; exact Or.inl hv⟩
  · push Not at hprev; refine ⟨u, ?_⟩
    rw [Formula.substVarVal_disj, denote_disj_eq_top_iff]; right
    rw [Formula.substVarVal_conj, denote_conj_eq_top_iff]
    refine ⟨?_, ?_⟩
    · rw [Formula.substVarVal_eq_self_of_notMem (notMem_freeVars_recent_exists_modT_neg hb),
        denote_neg_eq_top_iff]
      exact recent_modT_eq_bot_of_not_prev hφ hprev
    · simp only [Formula.substVarVal_eq, Term.substVar_var, ↓reduceIte, Term.substVar_val]
      rw [Formula.denote_eq_val_eq_top_iff]

/-- General predicate evaporation for `mru`: `(∃ b, mru a φ b ∨ (¬ T(recent (∃ a, φ)) ∧ ψ))`
has the same denotation as `T(recent (∃ a, φ)) ∨ ∃ b, ψ`. -/
theorem denote_mru_evaporates_disj_pred {a b : VarSymb} {φ ψ : Formula Sig Point Val}
    {n : ℕ} {p : Point} {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (hbφ : b ∉ φ.allVars) :
    (Formula.exists b ((Formula.mru a φ (.var b)).disj
      (((Formula.exists a φ).recent.modT.neg).conj ψ))).denote n p O val =
      ((Formula.exists a φ).recent.modT.disj (Formula.exists b ψ)).denote n p O val := by
  classical
  by_cases hprev : ∃ n' < n, (Formula.exists a φ).denote n' p O val = .top
  · obtain ⟨v, hv⟩ := mru_exists_var_eq_top hφ hbφ hprev
    have htopL : (Formula.exists b ((Formula.mru a φ (.var b)).disj
        (((Formula.exists a φ).recent.modT.neg).conj ψ))).denote n p O val = .top :=
      denote_exists_eq_top_iff.mpr
        ⟨v, by rw [Formula.substVarVal_disj, denote_disj_eq_top_iff]; exact Or.inl hv⟩
    have htopR : ((Formula.exists a φ).recent.modT.disj (Formula.exists b ψ)).denote
        n p O val = .top := by
      rw [denote_disj_eq_top_iff]; left; rw [Formula.denote_modT, KleeneThreeChain.modT_eq_top_iff]
      exact (denote_recent_eq_top_iff (by simp [hφ])).mpr hprev
    exact htopL.trans htopR.symm
  · push Not at hprev
    have hmodT := recent_modT_eq_bot_of_not_prev hφ hprev
    have hneg : ((Formula.exists a φ).recent.modT.neg).denote n p O val = .top :=
      denote_neg_eq_top_iff.mpr hmodT
    rw [Formula.denote_disj, hmodT, bot_sup_k3, Formula.denote_exists, Formula.denote_exists]
    congr 1; ext c; simp only [Set.mem_range]
    have hvalEq (v : Val) :
        (((Formula.mru a φ (.var b)).disj
          (((Formula.exists a φ).recent.modT.neg).conj ψ)).substVarVal b v).denote
            n p O val = (ψ.substVarVal b v).denote n p O val := by
      rw [Formula.substVarVal_disj, Formula.denote_disj, Formula.substVarVal_mru_var hbφ v,
        Formula.denote_mru_val_eq_bot hφ a v p O val hprev, bot_sup_k3, Formula.substVarVal_conj,
        Formula.denote_conj,
        Formula.substVarVal_eq_self_of_notMem (notMem_freeVars_recent_exists_modT_neg hbφ),
        hneg, top_inf_k3]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [← hv, hvalEq v]⟩, fun ⟨v, hv⟩ ↦ ⟨v, by rw [← hv, hvalEq v]⟩⟩

end InfinitelyAndMru

/-! ### Uniform temporal stabilization -/

section TemporalStabilization

/-- First stage at which every formula in `bodies` is simultaneously synchronous under `val`. -/
noncomputable def stabilizationTime (bodies : List (Formula Sig Point Val))
    (val : Valuation Sig Point Val) : ℕ :=
  sInf {n : ℕ | ∀ φ ∈ bodies, Formula.IsSynchronousAt n val φ}

/-- Definitional unfolding of `stabilizationTime`. -/
theorem stabilizationTime_def (bodies : List (Formula Sig Point Val))
    (val : Valuation Sig Point Val) :
    stabilizationTime bodies val =
      sInf {n : ℕ | ∀ φ ∈ bodies, Formula.IsSynchronousAt n val φ} := by rw [stabilizationTime]

/-- `φ` is synchronous at stage `n` iff `φ` is stage-valid at every strict future stage `n' > n`.
-/
theorem isSynchronousAt_iff_forall_gt {n : ℕ} {val : Valuation Sig Point Val}
    {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    Formula.IsSynchronousAt n val φ ↔ ∀ n' > n, Formula.ValidAtStage n' val φ := by
  rw [Formula.isSynchronousAt_def, Formula.validAtStage_def]
  simp only [Formula.validIn_forever_iff hφ, Formula.validAtStage_def]
  exact ⟨fun h n' hn' p O ↦ h p O n' hn', fun h p O n' hn' ↦ h n' hn' p O⟩

/-- Synchronization is monotone in the stage index. -/
theorem isSynchronousAt_mono {m n : ℕ} {val : Valuation Sig Point Val}
    {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) (hmn : m ≤ n)
    (hm : Formula.IsSynchronousAt m val φ) : Formula.IsSynchronousAt n val φ :=
  (isSynchronousAt_iff_forall_gt hφ).mpr
    fun n' hn' ↦ (isSynchronousAt_iff_forall_gt hφ).mp hm n' (lt_of_le_of_lt hmn hn')

/-- Over a finite point space, global eventual validity `ValidInVal val φ.«finally»` implies the
existence of a uniform synchronization stage `n`. -/
theorem exists_isSynchronousAt_of_finally [Finite Point] {val : Valuation Sig Point Val}
    {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (hfin : Formula.ValidInVal val φ.«finally») : ∃ n : ℕ, Formula.IsSynchronousAt n val φ := by
  classical
  rw [Formula.validInVal_def] at hfin
  have h0 : ∀ x : Point × {O : Set Point // O ∈ Semitopology.nonemptyOpens Point},
      ∃ n' > 0, ∀ n'' > n', Formula.ValidIn n'' x.1 x.2 val φ := fun x ↦
    (Formula.validIn_finally_iff hφ).mp (hfin 0 x.1 x.2)
  let f : Point × {O : Set Point // O ∈ Semitopology.nonemptyOpens Point} → ℕ :=
    fun x ↦ Classical.choose (h0 x)
  have : Finite (Set Point) := Finite.of_injective (fun s : Set Point ↦ (fun x ↦ x ∈ s))
    fun s t h ↦ Set.ext fun x ↦ eq_iff_iff.mp (congrFun h x)
  obtain ⟨N, hN⟩ := Finite.bddAbove_range f
  refine ⟨N, (isSynchronousAt_iff_forall_gt hφ).mpr fun n'' hn'' ↦ ?_⟩
  rw [Formula.validAtStage_def]
  exact fun p O ↦ (Classical.choose_spec (h0 (p, O))).2 n''
    (lt_of_le_of_lt (hN (Set.mem_range_self (p, O))) hn'')

/-- Over a finite point space, every body in `bodies` is synchronous at
`stabilizationTime bodies val`. -/
theorem stabilizationTime_spec [Finite Point] {bodies : List (Formula Sig Point Val)}
    {val : Valuation Sig Point Val} (hfvar : ∀ φ ∈ bodies, φ.hasFreeFVar = false)
    (hfin : ∀ φ ∈ bodies, Formula.ValidInVal val φ.«finally») :
    ∀ φ ∈ bodies, Formula.IsSynchronousAt (stabilizationTime bodies val) val φ := by
  have hne : {n : ℕ | ∀ φ ∈ bodies, Formula.IsSynchronousAt n val φ}.Nonempty := by
    induction bodies with
    | nil => exact ⟨0, fun _ hmem ↦ by cases hmem⟩
    | cons φ rest ih =>
      obtain ⟨n₀, hn₀⟩ := ih (fun ψ hψ ↦ hfvar ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ ↦ hfin ψ (List.mem_cons_of_mem _ hψ))
      obtain ⟨n₁, hn₁⟩ := exists_isSynchronousAt_of_finally
        (hfvar φ List.mem_cons_self) (hfin φ List.mem_cons_self)
      refine ⟨max n₀ n₁, fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact isSynchronousAt_mono (hfvar ψ List.mem_cons_self) (le_max_right _ _) hn₁
      · exact isSynchronousAt_mono (hfvar ψ (List.mem_cons_of_mem _ hmem))
          (le_max_left _ _) (hn₀ ψ hmem)
  exact Nat.sInf_mem hne

/-- Every formula in `bodies` is stage-valid at every stage strictly past
`stabilizationTime bodies val`. -/
theorem validAtStage_of_gt_stabilizationTime [Finite Point]
    {bodies : List (Formula Sig Point Val)} {val : Valuation Sig Point Val}
    (hfvar : ∀ φ ∈ bodies, φ.hasFreeFVar = false)
    (hfin : ∀ φ ∈ bodies, Formula.ValidInVal val φ.«finally») :
    ∀ n > stabilizationTime bodies val, ∀ φ ∈ bodies, Formula.ValidAtStage n val φ :=
  fun n hn φ hφ ↦ (isSynchronousAt_iff_forall_gt (hfvar φ hφ)).mp
    (stabilizationTime_spec hfvar hfin φ hφ) n hn

end TemporalStabilization

end PaperLib.CoalitionLogic.Stabilization
