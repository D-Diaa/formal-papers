module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Basic
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Verified Frege Tautology Schemas and Generic Schema Instantiator

This module provides a generic, kernel-verified propositional Frege proof-schema instantiator
(`SchemaFormula`, `SchemaAxiom`, `SchemaStep`, `checkSchemaB`, `instSchema`), a Hilbert and
deduction-theorem raw-proof builder (`RawSchemaStep`, `RawProof`, `rDeduct`, `finalizeRaw`,
`ProvesRaw`, `checkRawTargetB`) for constructing and certifying closed propositional schemas,
and standard constant-size propositional tautology schemas, all under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.ProofComplexity.ExtendedFrege.SchemaFormula`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.SchemaAxiom`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.SchemaStep`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.instSchema`: parameterized
  propositional Frege proof schemas and their instantiation into `QBF-eFrege`
  (`PaperLib.Computability.ProofComplexity.ExtendedFrege.Basic`).
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.RawSchemaStep`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.RawProof`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rAx`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rHyp`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rMp`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rId`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rLift`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rTrans`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rBotElim`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.shiftRaw`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rDeduct`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.finalizeRaw`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rawOrElimAppend`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.rawAndIntroLast`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.ProvesRaw`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkRawTargetB`: Hilbert-style
  raw-proof builder, deduction-theorem combinator, and symbolic validity predicates.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaIffRefl`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaIffSymm`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaIffTrans`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaConstTrue`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaConstFalse`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaIffMpL`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaIffMpR`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaContraSymm`: kernel-verified
  standard propositional tautology schemas.

## Main results

* `PaperLib.Computability.ProofComplexity.ExtendedFrege.isQBFeFregeDeriv_append_instSchema`:
  generic soundness of schema instantiation into `QBF-eFrege`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.computableInPolyTime_instSchema`:
  polynomial-time computability of instantiating any fixed schema.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkRawTargetB_sound`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.provesRaw_rDeduct`,
  `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB_finalizeRaw`:
  soundness of the raw-proof checker, deduction theorem, and schema finalization.

## References

* S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems",
  *Journal of Symbolic Logic* 44(1):36–50, 1979, doi:10.2307/2273702.
* L. Chew and F. Slivovsky, "Towards uniform certification in QBF",
  *Logical Methods in Computer Science* 20(1), 2024, doi:10.46298/lmcs-20(1:14)2024.
-/

public section

namespace PaperLib
namespace Computability.ProofComplexity.ExtendedFrege

open PrenexQBF
open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Parameterized Frege proof schemas and generic instantiation -/

/-- Parameterized propositional formula over `k` formula placeholders `Fin k`. -/
inductive SchemaFormula (k : ℕ) : Type where
  /-- Placeholder formula `i : Fin k`. -/
  | var (i : Fin k)
  /-- Falsum `⊥`. -/
  | falsum
  /-- Conjunction `a ∧ b`. -/
  | and (a b : SchemaFormula k)
  /-- Disjunction `a ∨ b`. -/
  | or (a b : SchemaFormula k)
  /-- Implication `a → b`. -/
  | imp (a b : SchemaFormula k)

/-- Exposed decidable equality for `SchemaFormula`. -/
@[expose] def SchemaFormula.decEq {k : ℕ} : (a b : SchemaFormula k) → Decidable (a = b)
  | .var i, .var j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse (fun e ↦ h (by cases e; rfl))
  | .falsum, .falsum => isTrue rfl
  | .and a₁ b₁, .and a₂ b₂ =>
    match SchemaFormula.decEq a₁ a₂, SchemaFormula.decEq b₁ b₂ with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h, _ => isFalse (fun e ↦ h (by cases e; rfl))
    | _, isFalse h => isFalse (fun e ↦ h (by cases e; rfl))
  | .or a₁ b₁, .or a₂ b₂ =>
    match SchemaFormula.decEq a₁ a₂, SchemaFormula.decEq b₁ b₂ with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h, _ => isFalse (fun e ↦ h (by cases e; rfl))
    | _, isFalse h => isFalse (fun e ↦ h (by cases e; rfl))
  | .imp a₁ b₁, .imp a₂ b₂ =>
    match SchemaFormula.decEq a₁ a₂, SchemaFormula.decEq b₁ b₂ with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h, _ => isFalse (fun e ↦ h (by cases e; rfl))
    | _, isFalse h => isFalse (fun e ↦ h (by cases e; rfl))
  | .var _, .falsum | .var _, .and _ _ | .var _, .or _ _ | .var _, .imp _ _
  | .falsum, .var _ | .falsum, .and _ _ | .falsum, .or _ _ | .falsum, .imp _ _
  | .and _ _, .var _ | .and _ _, .falsum | .and _ _, .or _ _ | .and _ _, .imp _ _
  | .or _ _, .var _ | .or _ _, .falsum | .or _ _, .and _ _ | .or _ _, .imp _ _
  | .imp _ _, .var _ | .imp _ _, .falsum | .imp _ _, .and _ _ | .imp _ _, .or _ _ =>
    isFalse (fun h ↦ by cases h)

instance instDecidableEqSchemaFormula {k : ℕ} : DecidableEq (SchemaFormula k) :=
  SchemaFormula.decEq

namespace SchemaFormula

/-- Negation `φ → ⊥` on `SchemaFormula k`. -/
@[expose] def neg {k : ℕ} (φ : SchemaFormula k) : SchemaFormula k := .imp φ .falsum

/-- Verum `⊥ → ⊥` on `SchemaFormula k`. -/
@[expose] def verum {k : ℕ} : SchemaFormula k := .imp .falsum .falsum

/-- Boolean constant formula on `SchemaFormula k`. -/
@[expose] def ofBool {k : ℕ} (b : Bool) : SchemaFormula k := if b then verum else .falsum

/-- Biconditional `(a → b) ∧ (b → a)` on `SchemaFormula k`. -/
@[expose] def iff {k : ℕ} (a b : SchemaFormula k) : SchemaFormula k := .and (.imp a b) (.imp b a)

/-- Instantiate a `SchemaFormula k` with concrete formulas `env : Fin k → Formula ℕ`. -/
@[expose] def inst {k : ℕ} (env : Fin k → Formula ℕ) : SchemaFormula k → Formula ℕ
  | .var i => env i
  | .falsum => .falsum
  | .and a b => .and (a.inst env) (b.inst env)
  | .or a b => .or (a.inst env) (b.inst env)
  | .imp a b => .imp (a.inst env) (b.inst env)

/-- `SchemaFormula.inst` on `.var`. -/
@[simp] theorem inst_var {k : ℕ} (env : Fin k → Formula ℕ) (i : Fin k) :
    (var i).inst env = env i := rfl

/-- `SchemaFormula.inst` on `.falsum`. -/
@[simp] theorem inst_falsum {k : ℕ} (env : Fin k → Formula ℕ) :
    (falsum : SchemaFormula k).inst env = .falsum := rfl

/-- `SchemaFormula.inst` on `.and`. -/
@[simp] theorem inst_and {k : ℕ} (env : Fin k → Formula ℕ) (a b : SchemaFormula k) :
    (and a b).inst env = .and (a.inst env) (b.inst env) := rfl

/-- `SchemaFormula.inst` on `.or`. -/
@[simp] theorem inst_or {k : ℕ} (env : Fin k → Formula ℕ) (a b : SchemaFormula k) :
    (or a b).inst env = .or (a.inst env) (b.inst env) := rfl

/-- `SchemaFormula.inst` on `.imp`. -/
@[simp] theorem inst_imp {k : ℕ} (env : Fin k → Formula ℕ) (a b : SchemaFormula k) :
    (imp a b).inst env = .imp (a.inst env) (b.inst env) := rfl

/-- `SchemaFormula.neg` instantiates to `Proposition.neg`. -/
@[simp] theorem inst_neg {k : ℕ} (env : Fin k → Formula ℕ) (a : SchemaFormula k) :
    a.neg.inst env = Proposition.neg (a.inst env) := rfl

/-- `SchemaFormula.verum` instantiates to `Proposition.verum`. -/
@[simp] theorem inst_verum {k : ℕ} (env : Fin k → Formula ℕ) :
    (verum : SchemaFormula k).inst env = Proposition.verum := rfl

/-- `SchemaFormula.ofBool` instantiates to `formulaBool`. -/
@[simp] theorem inst_ofBool {k : ℕ} (env : Fin k → Formula ℕ) (b : Bool) :
    (ofBool b : SchemaFormula k).inst env = formulaBool b := by cases b <;> rfl

/-- `SchemaFormula.iff` instantiates to `formulaIff`. -/
@[simp] theorem inst_iff {k : ℕ} (env : Fin k → Formula ℕ) (a b : SchemaFormula k) :
    (iff a b).inst env = formulaIff (a.inst env) (b.inst env) := rfl

end SchemaFormula

/-- Tagged Frege axiom over `SchemaFormula k`. -/
inductive SchemaAxiom (k : ℕ) : Type where
  /-- `φ → (ψ → φ)`. -/
  | k (φ ψ : SchemaFormula k)
  /-- `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | s (φ ψ χ : SchemaFormula k)
  /-- `¬¬φ → φ`. -/
  | dne (φ : SchemaFormula k)
  /-- `φ ∧ ψ → φ`. -/
  | andElimL (φ ψ : SchemaFormula k)
  /-- `φ ∧ ψ → ψ`. -/
  | andElimR (φ ψ : SchemaFormula k)
  /-- `φ → (ψ → φ ∧ ψ)`. -/
  | andIntro (φ ψ : SchemaFormula k)
  /-- `φ → φ ∨ ψ`. -/
  | orIntroL (φ ψ : SchemaFormula k)
  /-- `ψ → φ ∨ ψ`. -/
  | orIntroR (φ ψ : SchemaFormula k)
  /-- `(φ → χ) → ((ψ → χ) → (φ ∨ ψ → χ))`. -/
  | orElim (φ ψ χ : SchemaFormula k)

/-- Exposed Boolean equality for `SchemaAxiom`. -/
@[expose] def SchemaAxiom.beq {k : ℕ} : SchemaAxiom k → SchemaAxiom k → Bool
  | .k a₁ b₁, .k a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .s a₁ b₁ c₁, .s a₂ b₂ c₂ => a₁ == a₂ && b₁ == b₂ && c₁ == c₂
  | .dne a₁, .dne a₂ => a₁ == a₂
  | .andElimL a₁ b₁, .andElimL a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .andElimR a₁ b₁, .andElimR a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .andIntro a₁ b₁, .andIntro a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .orIntroL a₁ b₁, .orIntroL a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .orIntroR a₁ b₁, .orIntroR a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .orElim a₁ b₁ c₁, .orElim a₂ b₂ c₂ => a₁ == a₂ && b₁ == b₂ && c₁ == c₂
  | _, _ => false

/-- Soundness and completeness of `SchemaAxiom.beq`. -/
theorem SchemaAxiom.beq_iff {k : ℕ} (a b : SchemaAxiom k) :
    a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> simp [SchemaAxiom.beq, and_assoc]

instance instDecidableEqSchemaAxiom {k : ℕ} : DecidableEq (SchemaAxiom k) :=
  fun a b ↦
    if h : a.beq b then isTrue ((SchemaAxiom.beq_iff a b).1 h)
    else isFalse (fun e ↦ h ((SchemaAxiom.beq_iff a b).2 e))

/-- Formula denoted by a `SchemaAxiom`. -/
@[expose] def SchemaAxiom.formula {k : ℕ} : SchemaAxiom k → SchemaFormula k
  | .k φ ψ => .imp φ (.imp ψ φ)
  | .s φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .dne φ => .imp (φ.neg.neg) φ
  | .andElimL φ ψ => .imp (.and φ ψ) φ
  | .andElimR φ ψ => .imp (.and φ ψ) ψ
  | .andIntro φ ψ => .imp φ (.imp ψ (.and φ ψ))
  | .orIntroL φ ψ => .imp φ (.or φ ψ)
  | .orIntroR φ ψ => .imp ψ (.or φ ψ)
  | .orElim φ ψ χ => .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))

/-- Instantiate a `SchemaAxiom` to a `FregeAxiomTag`. -/
@[expose] def SchemaAxiom.inst {k : ℕ} (env : Fin k → Formula ℕ) : SchemaAxiom k → FregeAxiomTag
  | .k φ ψ => .k (φ.inst env) (ψ.inst env)
  | .s φ ψ χ => .s (φ.inst env) (ψ.inst env) (χ.inst env)
  | .dne φ => .dne (φ.inst env)
  | .andElimL φ ψ => .andElimL (φ.inst env) (ψ.inst env)
  | .andElimR φ ψ => .andElimR (φ.inst env) (ψ.inst env)
  | .andIntro φ ψ => .andIntro (φ.inst env) (ψ.inst env)
  | .orIntroL φ ψ => .orIntroL (φ.inst env) (ψ.inst env)
  | .orIntroR φ ψ => .orIntroR (φ.inst env) (ψ.inst env)
  | .orElim φ ψ χ => .orElim (φ.inst env) (ψ.inst env) (χ.inst env)

/-- Instantiating a `SchemaAxiom` commutes with `.formula`. -/
theorem SchemaAxiom.inst_formula {k : ℕ} (env : Fin k → Formula ℕ) (t : SchemaAxiom k) :
    (t.inst env).formula = t.formula.inst env := by
  cases t <;> rfl

/-- Step in a pure propositional Frege schema proof (axioms and modus ponens only). -/
inductive SchemaStep (k : ℕ) : Type where
  /-- Axiom instance. -/
  | ax (t : SchemaAxiom k)
  /-- Modus ponens from earlier schema lines `i` (`φ`) and `j` (`φ → ψ`). -/
  | mp (i j : ℕ)

/-- Exposed Boolean equality for `SchemaStep`. -/
@[expose] def SchemaStep.beq {k : ℕ} : SchemaStep k → SchemaStep k → Bool
  | .ax t₁, .ax t₂ => t₁ == t₂
  | .mp i₁ j₁, .mp i₂ j₂ => i₁ == i₂ && j₁ == j₂
  | _, _ => false

/-- Soundness and completeness of `SchemaStep.beq`. -/
theorem SchemaStep.beq_iff {k : ℕ} (a b : SchemaStep k) :
    a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> simp [SchemaStep.beq]

instance instDecidableEqSchemaStep {k : ℕ} : DecidableEq (SchemaStep k) :=
  fun a b ↦
    if h : a.beq b then isTrue ((SchemaStep.beq_iff a b).1 h)
    else isFalse (fun e ↦ h ((SchemaStep.beq_iff a b).2 e))

/-- Boolean step checker for a Frege schema proof. -/
@[expose] def checkSchemaStepB {k : ℕ} (sc : List (SchemaFormula k × SchemaStep k)) (idx : ℕ)
    (entry : SchemaFormula k × SchemaStep k) : Bool :=
  match entry.2 with
  | .ax t => decide (entry.1 = t.formula)
  | .mp i j =>
    let ψ₁ := (sc.getD i (.falsum, .mp 0 0)).1
    let ψ₂ := (sc.getD j (.falsum, .mp 0 0)).1
    decide (i < idx) && decide (j < idx) && decide (ψ₂ = .imp ψ₁ entry.1)

/-- Boolean verifier that `sc` is a valid non-empty Frege schema proof of `target`. -/
@[expose] def checkSchemaB {k : ℕ} (sc : List (SchemaFormula k × SchemaStep k))
    (target : SchemaFormula k) : Bool :=
  !sc.isEmpty &&
    (sc.zipIdx.all fun p ↦ checkSchemaStepB sc p.2 p.1) &&
    decide ((sc.getD (sc.length - 1) (.falsum, .mp 0 0)).1 = target)

/-- Instantiate a Frege schema proof `sc` at line offset `off` under environment `env`. -/
@[expose] def instSchema {k : ℕ} (sc : List (SchemaFormula k × SchemaStep k))
    (env : Fin k → Formula ℕ) (off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  sc.map fun p ↦
    (p.1.inst env,
      match p.2 with
      | .ax t => .ax (t.inst env)
      | .mp i j => .mp (off + i) (off + j))

/-- Instantiating a schema preserves its length. -/
@[simp] theorem length_instSchema {k : ℕ} (sc : List (SchemaFormula k × SchemaStep k))
    (env : Fin k → Formula ℕ) (off : ℕ) : (instSchema sc env off).length = sc.length := by
  simp [instSchema]

/-- Membership characterization for `instSchema`. -/
theorem mem_instSchema_iff {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {env : Fin k → Formula ℕ} {off : ℕ} {e : Formula ℕ × QBFeFregeStep} :
    e ∈ instSchema sc env off ↔ ∃ p ∈ sc,
      e = (p.1.inst env,
        match p.2 with
        | .ax t => .ax (t.inst env)
        | .mp i j => .mp (off + i) (off + j)) := by
  simp [instSchema, eq_comm]

/-- Every line produced by `instSchema` is purely propositional (no `.univRed` or `.ext`). -/
theorem step_clean_instSchema {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {env : Fin k → Formula ℕ} {off : ℕ} {e : Formula ℕ × QBFeFregeStep}
    (he : e ∈ instSchema sc env off) :
    (∀ i u b, e.2 ≠ .univRed i u b) ∧ (∀ x lv θ, e.2 ≠ .ext x lv θ) := by
  obtain ⟨p, _, rfl⟩ := mem_instSchema_iff.1 he
  cases p.2 <;> exact ⟨by simp, by simp⟩

/-- Any schema passing `checkSchemaB` instantiates to a non-empty derivation chunk. -/
theorem length_pos_instSchema_of_checkSchemaB {k : ℕ}
    {sc : List (SchemaFormula k × SchemaStep k)} {target : SchemaFormula k}
    (hsc : checkSchemaB sc target = true) (env : Fin k → Formula ℕ) (off : ℕ) :
    0 < (instSchema sc env off).length := by
  unfold checkSchemaB at hsc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hsc
  rw [length_instSchema]
  exact List.length_pos_of_ne_nil hsc.1.1

/-- Appending an instantiated valid schema preserves `IsQBFeFregeDeriv` and places `target.inst env`
at the final line. -/
theorem isQBFeFregeDeriv_append_instSchema {k : ℕ} {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)}
    {sc : List (SchemaFormula k × SchemaStep k)} {target : SchemaFormula k}
    (hderiv : IsQBFeFregeDeriv Φ ls) (hsc : checkSchemaB sc target = true)
    (env : Fin k → Formula ℕ) :
    IsQBFeFregeDeriv Φ (ls ++ instSchema sc env ls.length) ∧
      ((ls ++ instSchema sc env ls.length).getD
        ((ls ++ instSchema sc env ls.length).length - 1) (.falsum, .hyp 0)).1 =
        target.inst env := by
  unfold checkSchemaB at hsc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at hsc
  obtain ⟨⟨hne, hall⟩, hlast⟩ := hsc
  have hpref : ∀ m, m ≤ sc.length →
      IsQBFeFregeDeriv Φ (ls ++ instSchema (sc.take m) env ls.length) := by
    intro m hm
    induction m with
    | zero => simpa [instSchema] using hderiv
    | succ m ih =>
      have hmLt : m < sc.length := hm
      have htake : sc.take (m + 1) = sc.take m ++ [sc[m]] := List.take_succ_eq_append_getElem hmLt
      rw [htake, instSchema, List.map_append, List.map_singleton, ← List.append_assoc]
      refine (ih (Nat.le_of_succ_le hm)).append_step ?_
      have hmem : (sc[m], m) ∈ sc.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hmLt]
      have hsm := hall (sc[m], m) hmem
      set cur := ls ++ instSchema (sc.take m) env ls.length
      have hcurLen : cur.length = ls.length + m := by
        simp only [cur, instSchema, List.length_append, List.length_map,
          List.length_take_of_le (Nat.le_of_succ_le hm)]
      unfold checkSchemaStepB at hsm
      rcases hscm : sc[m] with ⟨φ, s⟩
      rw [hscm] at hsm
      cases s with
      | ax t =>
        rw [checkQBFeFregeStepB_ax, decide_eq_true_eq]
        rw [decide_eq_true_eq] at hsm
        rw [hsm, SchemaAxiom.inst_formula]
      | mp i j =>
        rw [checkQBFeFregeStepB_mp]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm ⊢
        obtain ⟨⟨hi, hj⟩, heq⟩ := hsm
        rw [hcurLen]
        have hget : ∀ r (hr : r < m),
            ((cur ++ [(φ.inst env, QBFeFregeStep.mp (ls.length + i) (ls.length + j))]).getD
              (ls.length + r) (.falsum, .hyp 0)).1 = (sc.getD r (.falsum, .mp 0 0)).1.inst env := by
          intro r hr
          have hrSc : r < sc.length := hr.trans hmLt
          have hlt1 : ls.length + r < (cur ++ [(φ.inst env,
              QBFeFregeStep.mp (ls.length + i) (ls.length + j))]).length := by
            simp only [List.length_append, List.length_singleton, hcurLen]; omega
          have hlt2 : ls.length + r < cur.length := by simp only [hcurLen]; omega
          rw [List.getD_eq_getElem _ _ hlt1, List.getElem_append_left hlt2,
            List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, instSchema, List.getElem_map, List.getElem_take]
          rw [List.getD_eq_getElem _ _ hrSc]
        rw [hget i hi, hget j hj, heq]
        exact ⟨⟨by omega, by omega⟩, rfl⟩
  have hfull := hpref sc.length le_rfl
  rw [List.take_length] at hfull
  refine ⟨hfull, ?_⟩
  have hpos : 0 < sc.length := List.length_pos_of_ne_nil hne
  have hidx : (ls ++ instSchema sc env ls.length).length - 1 = ls.length + (sc.length - 1) := by
    simp [instSchema]; omega
  have hltLast : (ls ++ instSchema sc env ls.length).length - 1 <
      (ls ++ instSchema sc env ls.length).length := by
    simp only [List.length_append, instSchema, List.length_map]; omega
  rw [List.getD_eq_getElem _ _ hltLast]
  simp only [hidx]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, instSchema, List.getElem_map]
  rw [← List.getD_eq_getElem _ _ (by omega : sc.length - 1 < sc.length), hlast]

private theorem computableInPolyTime_formulaBin (op : Bool × Bool)
    (f : Formula ℕ → Formula ℕ → Formula ℕ)
    (hf : ∀ a b, formulaToTokens (f a b) = .inr op :: (formulaToTokens a ++ formulaToTokens b)) :
    ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ f p.1 p.2)
      (encPair encFormula encFormula) encFormula :=
  (((cons encFormulaTok).comp ((const (.inr op)).prod
    ((listAppend encFormulaTok).comp ((fst _ _).prod (snd _ _))))).comp
      (((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (fst _ _)).prod
      ((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (snd _ _)))).of_enc_eq fun p ↦ by
    change encList encFormulaTok (formulaToTokens (f p.1 p.2)) = _
    rw [hf]; rfl

/-- Polynomial-time computability of `instSchema` for any fixed schema `sc`. -/
theorem computableInPolyTime_instSchema {k : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    (sc : List (SchemaFormula k × SchemaStep k))
    (env : γ → Fin k → Formula ℕ)
    (henv : ∀ i : Fin k, ComputableInPolyTime (fun x ↦ env x i) encIn encFormula)
    (off : γ → ℕ) (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x ↦ instSchema sc (env x) (off x))
      encIn (encList encQBFeFregeEntry) := by
  have hImp := computableInPolyTime_formulaBin (true, true) Proposition.imp fun _ _ ↦ rfl
  have hAnd := computableInPolyTime_formulaBin (false, true) Proposition.and fun _ _ ↦ rfl
  have hOr := computableInPolyTime_formulaBin (true, false) Proposition.or fun _ _ ↦ rfl
  have hForm : ∀ φ : SchemaFormula k,
      ComputableInPolyTime (fun x ↦ φ.inst (env x)) encIn encFormula := fun φ ↦ by
    induction φ with
    | var i => exact henv i
    | falsum => exact const Proposition.falsum
    | and a b iha ihb => exact hAnd.comp (iha.prod ihb)
    | or a b iha ihb => exact hOr.comp (iha.prod ihb)
    | imp a b iha ihb => exact hImp.comp (iha.prod ihb)
  have hStep : ∀ s : SchemaStep k,
      ComputableInPolyTime
        (fun x ↦ match s with
          | .ax t => QBFeFregeStep.ax (t.inst (env x))
          | .mp i j => QBFeFregeStep.mp (off x + i) (off x + j))
        encIn encQBFeFregeStep := fun s ↦ by
    let eRest2 := encSum (encPair (encPair encNat encNat) encFormula)
      (encPair (encPair encNat encNat) encBool)
    let eRest := encSum (encPair encNat encNat) eRest2
    cases s with
    | ax t =>
      have htag : ComputableInPolyTime (fun x ↦ (t.inst (env x)).toSum)
          encIn encFregeAxiomTagSum := by
        cases t with
        | k a b => exact (sumInl _ _).comp ((hForm a).prod (hForm b))
        | s a b c =>
          exact ((sumInr _ _).comp (sumInl _ _)).comp ((hForm a).prod ((hForm b).prod (hForm c)))
        | dne a => exact ((sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))).comp (hForm a)
        | andElimL a b =>
          exact (sumInr _ _).comp (((sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))).comp
            ((hForm a).prod (hForm b)))
        | andElimR a b =>
          exact (sumInr _ _).comp ((sumInr _ _).comp (((sumInr _ _).comp ((sumInr _ _).comp
            (sumInl _ _))).comp ((hForm a).prod (hForm b))))
        | andIntro a b =>
          exact (sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp (((sumInr _ _).comp
            ((sumInr _ _).comp (sumInl _ _))).comp ((hForm a).prod (hForm b)))))
        | orIntroL a b =>
          exact (sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp
            (((sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))).comp
              ((hForm a).prod (hForm b))))))
        | orIntroR a b =>
          exact (sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp
            ((sumInr _ _).comp (((sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))).comp
              ((hForm a).prod (hForm b)))))))
        | orElim a b c =>
          exact (sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp
            ((sumInr _ _).comp ((sumInr _ _).comp (((sumInr _ _).comp (sumInr _ _)).comp
              ((hForm a).prod ((hForm b).prod (hForm c)))))))))
      have htag' : ComputableInPolyTime (fun x ↦ t.inst (env x)) encIn encFregeAxiomTag :=
        htag.of_enc_eq fun _ ↦ rfl
      exact (((sumInr encNat (encSum encFregeAxiomTag eRest)).comp
        (sumInl encFregeAxiomTag eRest)).comp htag').of_enc_eq fun _ ↦ rfl
    | mp i j =>
      exact (((sumInr encNat (encSum encFregeAxiomTag eRest)).comp
        ((sumInr encFregeAxiomTag eRest).comp (sumInl (encPair encNat encNat) eRest2))).comp
        ((binary_add.comp (hoff.prod (const i))).prod
          (binary_add.comp (hoff.prod (const j))))).of_enc_eq fun _ ↦ rfl
  exact mapConst sc fun p _ ↦ (hForm p.1).prod (hStep p.2)

/-! ### Executable Hilbert and deduction-theorem builder for propositional schemas -/

/-- Raw schema step permitting a temporary `.hyp` tag prior to `rDeduct`. -/
inductive RawSchemaStep (k : ℕ) : Type where
  /-- Temporary hypothesis step. -/
  | hyp
  /-- Axiom instance step. -/
  | ax (t : SchemaAxiom k)
  /-- Modus ponens from earlier raw lines `i` (`φ`) and `j` (`φ → ψ`). -/
  | mp (i j : ℕ)

/-- Exposed Boolean equality for `RawSchemaStep`. -/
@[expose] def RawSchemaStep.beq {k : ℕ} : RawSchemaStep k → RawSchemaStep k → Bool
  | .hyp, .hyp => true
  | .ax t₁, .ax t₂ => t₁ == t₂
  | .mp i₁ j₁, .mp i₂ j₂ => i₁ == i₂ && j₁ == j₂
  | _, _ => false

/-- Soundness and completeness of `RawSchemaStep.beq`. -/
theorem RawSchemaStep.beq_iff {k : ℕ} (a b : RawSchemaStep k) :
    a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> simp [RawSchemaStep.beq]

instance instDecidableEqRawSchemaStep {k : ℕ} : DecidableEq (RawSchemaStep k) :=
  fun a b ↦
    if h : a.beq b then isTrue ((RawSchemaStep.beq_iff a b).1 h)
    else isFalse (fun e ↦ h ((RawSchemaStep.beq_iff a b).2 e))

/-- Raw propositional schema derivation possibly containing `.hyp` steps. -/
abbrev RawProof (k : ℕ) := List (SchemaFormula k × RawSchemaStep k)

/-- Append a schematic axiom step to `st`, returning the updated proof and new line index. -/
@[expose] def rAx {k : ℕ} (st : RawProof k) (t : SchemaAxiom k) : RawProof k × ℕ :=
  (st ++ [(t.formula, .ax t)], st.length)

/-- Append a temporary hypothesis `φ` to `st`, returning the updated proof and new line index. -/
@[expose] def rHyp {k : ℕ} (st : RawProof k) (φ : SchemaFormula k) : RawProof k × ℕ :=
  (st ++ [(φ, .hyp)], st.length)

/-- Append a modus ponens step from lines `i` (`φ`) and `j` (`φ → ψ`) to `st`. -/
@[expose] def rMp {k : ℕ} (st : RawProof k) (i j : ℕ) : RawProof k × ℕ :=
  let ψ := match (st.getD j (.falsum, .hyp)).1 with | .imp _ b => b | _ => .falsum
  (st ++ [(ψ, .mp i j)], st.length)

/-- Append a Hilbert derivation of `φ → φ` to `st`, returning the updated proof and line index. -/
@[expose] def rId {k : ℕ} (st : RawProof k) (φ : SchemaFormula k) : RawProof k × ℕ :=
  let (st, i1) := rAx st (.s φ (.imp φ φ) φ); let (st, i2) := rAx st (.k φ (.imp φ φ))
  let (st, i3) := rMp st i2 i1; let (st, i4) := rAx st (.k φ φ); rMp st i4 i3

/-- Lift line `i` (`φ`) to `a → φ` via axiom `K` and modus ponens. -/
@[expose] def rLift {k : ℕ} (st : RawProof k) (a : SchemaFormula k) (i : ℕ) : RawProof k × ℕ :=
  let (st, ik) := rAx st (.k (st.getD i (.falsum, .hyp)).1 a); rMp st i ik

/-- Derive `P → R` from line `iPQ` (`P → Q`) and line `iQR` (`Q → R`). -/
@[expose] def rTrans {k : ℕ} (st : RawProof k) (iPQ iQR : ℕ) : RawProof k × ℕ :=
  let (P, Q) := match (st.getD iPQ (.falsum, .hyp)).1 with | .imp a b => (a, b) | _ => (.falsum,
    .falsum)
  let R := match (st.getD iQR (.falsum, .hyp)).1 with | .imp _ c => c | _ => .falsum
  let (st, i1) := rLift st P iQR; let (st, i2) := rAx st (.s P Q R)
  let (st, i3) := rMp st i1 i2; rMp st iPQ i3

/-- Derive `⊥ → φ` via `⊥ → ¬¬φ` and double-negation elimination. -/
@[expose] def rBotElim {k : ℕ} (st : RawProof k) (φ : SchemaFormula k) : RawProof k × ℕ :=
  let (st, i1) := rAx st (.k .falsum φ.neg); let (st, i2) := rAx st (.dne φ); rTrans st i1 i2

/-- Shift all modus ponens premise indices in a raw proof by `off`. -/
@[expose] def shiftRaw {k : ℕ} (off : ℕ) (st : RawProof k) : RawProof k :=
  st.map fun p ↦
    (p.1,
      match p.2 with
      | .hyp => .hyp
      | .ax t => .ax t
      | .mp i j => .mp (off + i) (off + j))

/-- Single fold step of the Hilbert deduction theorem discharging hypothesis `h` from `src`. -/
@[expose] def rDeductStep {k : ℕ} (h : SchemaFormula k) (src : RawProof k)
    (acc : RawProof k × List (ℕ × Bool)) (line : SchemaFormula k × RawSchemaStep k) :
    RawProof k × List (ℕ × Bool) :=
  let (out, mpIdx) := acc
  match line.2 with
  | .hyp =>
    if line.1 == h then let (out, idIdx) := rId out h; (out, mpIdx ++ [(idIdx, true)])
    else let (out, ih) := rHyp out line.1; (out, mpIdx ++ [(ih, false)])
  | .ax t => let (out, ia) := rAx out t; (out, mpIdx ++ [(ia, false)])
  | .mp i j =>
    let (ii, di) := mpIdx.getD i (0, false); let (ij, dj) := mpIdx.getD j (0, false)
    if !di && !dj then let (out, im) := rMp out ii ij; (out, mpIdx ++ [(im, false)])
    else
      let (out, ii') := if di then (out, ii) else rLift out h ii
      let (out, ij') := if dj then (out, ij) else rLift out h ij
      let (out, is) := rAx out (.s h (src.getD i (.falsum, .hyp)).1 line.1)
      let (out, im1) := rMp out ij' is; let (out, im2) := rMp out ii' im1
      (out, mpIdx ++ [(im2, true)])

/-- Discharge hypothesis `h` from raw derivation `src`, producing a raw derivation of `h → φ`. -/
@[expose] def rDeduct {k : ℕ} (h : SchemaFormula k) (src : RawProof k) : RawProof k :=
  let (out, mpIdx) := src.foldl (rDeductStep h src) ([], [])
  match mpIdx.getLast? with | some (lastIdx, false) => (rLift out h lastIdx).1 | _ => out

/-- Convert a hypothesis-free raw derivation into a closed `SchemaStep` list. -/
@[expose] def finalizeRaw {k : ℕ} (src : RawProof k) : List (SchemaFormula k × SchemaStep k) :=
  src.map fun p ↦ (p.1, match p.2 with | .ax t => .ax t | .mp i j => .mp i j | .hyp => .mp 0 0)

/-! ### Symbolic soundness of raw-proof combinators and `rDeduct` -/

/-- Line `i` is in bounds of `st` and holds formula `φ`. -/
@[expose] def RawHas {k : ℕ} (st : RawProof k) (i : ℕ) (φ : SchemaFormula k) : Prop :=
  i < st.length ∧ (st.getD i (.falsum, .hyp)).1 = φ

/-- Line `idx` of `st` is valid under hypothesis list `Γ`. -/
@[expose] def ValidRawStep {k : ℕ} (Γ : List (SchemaFormula k)) (st : RawProof k) (idx : ℕ)
    (entry : SchemaFormula k × RawSchemaStep k) : Prop :=
  match entry.2 with
  | .hyp => entry.1 ∈ Γ
  | .ax t => entry.1 = t.formula
  | .mp i j => i < idx ∧ j < idx ∧
      (st.getD j (.falsum, .hyp)).1 = .imp (st.getD i (.falsum, .hyp)).1 entry.1

/-- Every line of raw proof `st` is valid under hypothesis list `Γ`. -/
@[expose] def ValidRaw {k : ℕ} (Γ : List (SchemaFormula k)) (st : RawProof k) : Prop :=
  ∀ idx (hidx : idx < st.length), ValidRawStep Γ st idx st[idx]

/-- Nonempty raw proof `st` is valid under `Γ` and concludes with `target`. -/
@[expose] def ProvesRaw {k : ℕ} (Γ : List (SchemaFormula k)) (st : RawProof k)
    (target : SchemaFormula k) : Prop :=
  ValidRaw Γ st ∧ st ≠ [] ∧ (st.getD (st.length - 1) (.falsum, .hyp)).1 = target

/-- Decidable Boolean step checker for raw proofs under hypothesis list `Γ`. -/
@[expose] def checkRawStepB {k : ℕ} (Γ : List (SchemaFormula k)) (st : RawProof k) (idx : ℕ)
    (entry : SchemaFormula k × RawSchemaStep k) : Bool :=
  match entry.2 with
  | .hyp => decide (entry.1 ∈ Γ)
  | .ax t => decide (entry.1 = t.formula)
  | .mp i j => decide (i < idx) && decide (j < idx) &&
      decide ((st.getD j (.falsum, .hyp)).1 = .imp (st.getD i (.falsum, .hyp)).1 entry.1)

/-- Decidable Boolean verifier that raw proof `st` proves `target` from hypotheses `Γ`. -/
@[expose] def checkRawTargetB {k : ℕ} (Γ : List (SchemaFormula k)) (st : RawProof k)
    (target : SchemaFormula k) : Bool :=
  !st.isEmpty && (st.zipIdx.all fun p ↦ checkRawStepB Γ st p.2 p.1) &&
    decide ((st.getD (st.length - 1) (.falsum, .hyp)).1 = target)

/-- Soundness of the Boolean raw-proof checker `checkRawTargetB`. -/
theorem checkRawTargetB_sound {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {target : SchemaFormula k} (h : checkRawTargetB Γ st target = true) :
    ProvesRaw Γ st target := by
  unfold checkRawTargetB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hne, hall⟩, hlast⟩ := h
  refine ⟨fun idx hidx ↦ ?_, hne, hlast⟩
  have hs := hall (st[idx], idx)
    (by rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hidx])
  unfold checkRawStepB at hs; unfold ValidRawStep
  cases hstep : (st[idx]).2 with
  | hyp | ax _ => rw [hstep] at hs; exact of_decide_eq_true hs
  | mp i j =>
    rw [hstep] at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩

private theorem validRaw_mono {k : ℕ} {Γ₁ Γ₂ : List (SchemaFormula k)} {st : RawProof k}
    (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hv : ValidRaw Γ₁ st) : ValidRaw Γ₂ st := fun idx hidx ↦ by
  have hs := hv idx hidx; unfold ValidRawStep at hs ⊢
  cases hstep : (st[idx]).2 with
  | hyp => rw [hstep] at hs; exact hsub _ hs
  | ax _ | mp _ _ => rw [hstep] at hs; exact hs

/-- Weakening of hypotheses for `ProvesRaw`. -/
theorem provesRaw_mono {k : ℕ} {Γ₁ Γ₂ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hsub : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂) (hp : ProvesRaw Γ₁ st φ) :
    ProvesRaw Γ₂ st φ := ⟨validRaw_mono hsub hp.1, hp.2.1, hp.2.2⟩

/-- Appending on the right preserves `RawHas` for earlier indices. -/
theorem rawHas_append_left {k : ℕ} {st ext : RawProof k} {i : ℕ} {φ : SchemaFormula k}
    (h : RawHas st i φ) : RawHas (st ++ ext) i φ := by
  have hlt : i < (st ++ ext).length := by have := h.1; simp only [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left h.1, ← List.getD_eq_getElem _ _ h.1,
    h.2]

private theorem rawHas_append_last {k : ℕ} {st : RawProof k} {φ : SchemaFormula k}
    {s : RawSchemaStep k} : RawHas (st ++ [(φ, s)]) st.length φ :=
  ⟨by simp, by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp⟩

private theorem validRawStep_append_left {k : ℕ} {Γ : List (SchemaFormula k)}
    {st ext : RawProof k} {idx : ℕ} (hlt : idx < st.length)
    (hs : ValidRawStep Γ st idx st[idx]) : ValidRawStep Γ (st ++ ext) idx st[idx] := by
  unfold ValidRawStep at hs ⊢
  cases hstep : (st[idx]).2 with
  | hyp | ax _ => rw [hstep] at hs; exact hs
  | mp i j =>
    rw [hstep] at hs; obtain ⟨hi, hj, himp⟩ := hs
    exact ⟨hi, hj, by rw [(rawHas_append_left ⟨hj.trans hlt, rfl⟩).2,
      (rawHas_append_left ⟨hi.trans hlt, rfl⟩).2, himp]⟩

private theorem validRaw_append_step {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {e : SchemaFormula k × RawSchemaStep k} (hv : ValidRaw Γ st)
    (he : ValidRawStep Γ st st.length e) : ValidRaw Γ (st ++ [e]) := fun idx hidx ↦ by
  simp only [List.length_append, List.length_singleton] at hidx
  by_cases hlt : idx < st.length
  · rw [List.getElem_append_left hlt]; exact validRawStep_append_left hlt (hv idx hlt)
  · have hEq : idx = st.length := by omega
    subst hEq; rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]; unfold ValidRawStep at he ⊢
    cases hstep : e.2 with
    | hyp | ax _ => rw [hstep] at he; exact he
    | mp i j =>
      rw [hstep] at he; obtain ⟨hi, hj, himp⟩ := he
      exact ⟨hi, hj, by rw [(rawHas_append_left ⟨hj, rfl⟩).2, (rawHas_append_left ⟨hi, rfl⟩).2,
        himp]⟩

/-- The line appended by `rAx` holds `t.formula`. -/
theorem rawHas_rAx_new {k : ℕ} {st : RawProof k} {t : SchemaAxiom k} :
    RawHas (rAx st t).1 (rAx st t).2 t.formula := rawHas_append_last

private theorem rAx_snd_eq {k : ℕ} {st : RawProof k} {t : SchemaAxiom k} :
    (rAx st t).2 = (rAx st t).1.length - 1 := by simp [rAx]

/-- `rAx` preserves `ValidRaw`. -/
theorem validRaw_rAx {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {t : SchemaAxiom k} (hv : ValidRaw Γ st) : ValidRaw Γ (rAx st t).1 :=
  validRaw_append_step hv rfl

/-- The line appended by `rHyp` holds `φ`. -/
theorem rawHas_rHyp_new {k : ℕ} {st : RawProof k} {φ : SchemaFormula k} :
    RawHas (rHyp st φ).1 (rHyp st φ).2 φ := rawHas_append_last

private theorem rHyp_snd_eq {k : ℕ} {st : RawProof k} {φ : SchemaFormula k} :
    (rHyp st φ).2 = (rHyp st φ).1.length - 1 := by simp [rHyp]

/-- `rHyp` preserves `ValidRaw` whenever `φ ∈ Γ`. -/
theorem validRaw_rHyp {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hmem : φ ∈ Γ) (hv : ValidRaw Γ st) : ValidRaw Γ (rHyp st φ).1 :=
  validRaw_append_step hv hmem

/-- The line appended by `rMp` holds `ψ` when line `j` holds `φ → ψ`. -/
theorem rawHas_rMp_new {k : ℕ} {st : RawProof k} {i j : ℕ} {φ ψ : SchemaFormula k}
    (hj : RawHas st j (.imp φ ψ)) : RawHas (rMp st i j).1 (rMp st i j).2 ψ := by
  unfold rMp; dsimp only; rw [hj.2]; exact rawHas_append_last

/-- The line index returned by `rMp` is the last index of the resulting proof. -/
theorem rMp_snd_eq {k : ℕ} {st : RawProof k} {i j : ℕ} :
    (rMp st i j).2 = (rMp st i j).1.length - 1 := by simp [rMp]

/-- `rMp` preserves `ValidRaw` given antecedent line `i` (`φ`) and implication line `j` (`φ → ψ`).
-/
theorem validRaw_rMp {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k} {i j : ℕ}
    {φ ψ : SchemaFormula k} (hv : ValidRaw Γ st) (hi : RawHas st i φ)
    (hj : RawHas st j (.imp φ ψ)) : ValidRaw Γ (rMp st i j).1 := by
  unfold rMp; dsimp only; rw [hj.2]
  exact validRaw_append_step hv ⟨hi.1, hj.1, by rw [hi.2, hj.2]⟩

private theorem rLift_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {a φ : SchemaFormula k} {i : ℕ} (hv : ValidRaw Γ st) (hi : RawHas st i φ) :
    ValidRaw Γ (rLift st a i).1 ∧ RawHas (rLift st a i).1 (rLift st a i).2 (.imp a φ) ∧
      (rLift st a i).2 = (rLift st a i).1.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rLift st a i).1 r χ := by
  unfold rLift; dsimp only; rw [hi.2]
  exact ⟨validRaw_rMp (validRaw_rAx hv) (rawHas_append_left hi) rawHas_rAx_new,
    rawHas_rMp_new (φ := φ) rawHas_rAx_new, rMp_snd_eq,
    fun _ _ h ↦ rawHas_append_left (rawHas_append_left h)⟩

private theorem rId_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hv : ValidRaw Γ st) :
    ValidRaw Γ (rId st φ).1 ∧ RawHas (rId st φ).1 (rId st φ).2 (.imp φ φ) ∧
      (rId st φ).2 = (rId st φ).1.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rId st φ).1 r χ := by
  unfold rId; dsimp only
  set p1 := rAx st (.s φ (.imp φ φ) φ)
  have h1 : RawHas p1.1 p1.2 (SchemaAxiom.s φ (.imp φ φ) φ).formula := rawHas_rAx_new
  set p2 := rAx p1.1 (.k φ (.imp φ φ))
  have h2 : RawHas p2.1 p2.2 (SchemaAxiom.k φ (.imp φ φ)).formula := rawHas_rAx_new
  set p3 := rMp p2.1 p2.2 p1.2
  have h3 : RawHas p3.1 p3.2 (.imp (.imp φ (.imp φ φ)) (.imp φ φ)) :=
    rawHas_rMp_new (rawHas_append_left h1)
  set p4 := rAx p3.1 (.k φ φ)
  have h4 : RawHas p4.1 p4.2 (SchemaAxiom.k φ φ).formula := rawHas_rAx_new
  exact ⟨validRaw_rMp (validRaw_rAx (validRaw_rMp (validRaw_rAx (validRaw_rAx hv)) h2
      (rawHas_append_left h1))) h4 (rawHas_append_left h3),
    rawHas_rMp_new (rawHas_append_left h3), rMp_snd_eq,
    fun _ _ h ↦ rawHas_append_left (rawHas_append_left (rawHas_append_left
      (rawHas_append_left (rawHas_append_left h))))⟩

/-- Specification of `rBotElim`: preserves `ValidRaw`, proves `⊥ → φ`, and keeps earlier lines. -/
theorem rBotElim_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hv : ValidRaw Γ st) :
    ValidRaw Γ (rBotElim st φ).1 ∧ RawHas (rBotElim st φ).1 (rBotElim st φ).2 (.imp .falsum φ) ∧
      ∀ r χ, RawHas st r χ → RawHas (rBotElim st φ).1 r χ := by
  unfold rBotElim rTrans; dsimp only
  set p1 := rAx st (.k .falsum φ.neg)
  have h1 : RawHas p1.1 p1.2 (SchemaAxiom.k .falsum φ.neg).formula := rawHas_rAx_new
  set p2 := rAx p1.1 (.dne φ)
  have h2 : RawHas p2.1 p2.2 (SchemaAxiom.dne φ).formula := rawHas_rAx_new
  have h1' : RawHas p2.1 p1.2 (.imp .falsum (.imp φ.neg .falsum)) := rawHas_append_left h1
  rw [h1'.2, h2.2]; dsimp only
  have hL := rLift_spec (a := .falsum) (validRaw_rAx (validRaw_rAx hv)) h2
  set pL := rLift p2.1 .falsum p2.2
  set p3 := rAx pL.1 (.s .falsum φ.neg.neg φ)
  have hS : RawHas p3.1 p3.2 (SchemaAxiom.s .falsum φ.neg.neg φ).formula := rawHas_rAx_new
  set p4 := rMp p3.1 pL.2 p3.2
  have h4 : RawHas p4.1 p4.2 (.imp (.imp .falsum φ.neg.neg) (.imp .falsum φ)) := rawHas_rMp_new hS
  exact ⟨validRaw_rMp (validRaw_rMp (validRaw_rAx hL.1) (rawHas_append_left hL.2.1) hS)
      (rawHas_append_left (rawHas_append_left (hL.2.2.2 _ _ h1'))) h4,
    rawHas_rMp_new h4, fun _ _ h ↦
      rawHas_append_left (rawHas_append_left (rawHas_append_left
        (hL.2.2.2 _ _ (rawHas_append_left (rawHas_append_left h)))))⟩

/-- Concatenating two valid raw proofs with `shiftRaw` preserves `ValidRaw`. -/
theorem validRaw_append_shift {k : ℕ} {Γ : List (SchemaFormula k)} {st₁ st₂ : RawProof k}
    (hv₁ : ValidRaw Γ st₁) (hv₂ : ValidRaw Γ st₂) :
    ValidRaw Γ (st₁ ++ shiftRaw st₁.length st₂) := by
  intro idx hidx
  simp only [List.length_append, shiftRaw, List.length_map] at hidx
  by_cases hlt : idx < st₁.length
  · rw [List.getElem_append_left hlt]; exact validRawStep_append_left hlt (hv₁ idx hlt)
  · have hsub : idx - st₁.length < st₂.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [shiftRaw, List.getElem_map]
    have hs := hv₂ (idx - st₁.length) hsub
    unfold ValidRawStep at hs ⊢
    cases hstep : (st₂[idx - st₁.length]).2 with
    | hyp => rw [hstep] at hs; exact hs
    | ax t => rw [hstep] at hs; exact hs
    | mp i j =>
      rw [hstep] at hs
      obtain ⟨hi, hj, himp⟩ := hs
      have hget : ∀ r (hr : r < st₂.length),
          ((st₁ ++ shiftRaw st₁.length st₂).getD (st₁.length + r) (.falsum, .hyp)).1 =
            (st₂.getD r (.falsum, .hyp)).1 := fun r hr ↦ by
        have hlt' : st₁.length + r < (st₁ ++ shiftRaw st₁.length st₂).length := by
          simp only [List.length_append, shiftRaw, List.length_map]; omega
        rw [List.getD_eq_getElem _ _ hlt', List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left, shiftRaw, List.getElem_map]
        rw [List.getD_eq_getElem _ _ hr]
      unfold shiftRaw at hget
      exact ⟨by omega, by omega, by rw [hget j (hj.trans hsub), hget i (hi.trans hsub), himp]⟩

/-- The final line of `st₁ ++ shiftRaw st₁.length st₂` holds the formula proved by `st₂`. -/
theorem rawHas_append_shift_last {k : ℕ} {Γ : List (SchemaFormula k)}
    {st₁ st₂ : RawProof k} {φ : SchemaFormula k} (h₂ : ProvesRaw Γ st₂ φ) :
    RawHas (st₁ ++ shiftRaw st₁.length st₂) ((st₁ ++ shiftRaw st₁.length st₂).length - 1) φ := by
  have hpos : 0 < st₂.length := List.length_pos_of_ne_nil h₂.2.1
  have hlen : (st₁ ++ shiftRaw st₁.length st₂).length - 1 = st₁.length + (st₂.length - 1) := by
    simp only [List.length_append, shiftRaw, List.length_map]; omega
  have hlt' : (st₁ ++ shiftRaw st₁.length st₂).length - 1 <
      (st₁ ++ shiftRaw st₁.length st₂).length := by
    simp only [List.length_append, shiftRaw, List.length_map]; omega
  refine ⟨hlt', ?_⟩
  rw [List.getD_eq_getElem _ _ hlt']
  simp only [hlen]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, shiftRaw, List.getElem_map]
  rw [← List.getD_eq_getElem _ _ (by omega : st₂.length - 1 < st₂.length), h₂.2.2]

/-- Extract `RawHas` at the final line from `ProvesRaw`. -/
theorem provesRaw_last_has {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hp : ProvesRaw Γ st φ) : RawHas st (st.length - 1) φ :=
  ⟨Nat.sub_lt (List.length_pos_of_ne_nil hp.2.1) Nat.zero_lt_one, hp.2.2⟩

/-- Assemble `ProvesRaw` from `ValidRaw` and `RawHas` at the last index. -/
theorem provesRaw_of_has {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {φ : SchemaFormula k} (hv : ValidRaw Γ st) (h : RawHas st (st.length - 1) φ) :
    ProvesRaw Γ st φ :=
  ⟨hv, fun he ↦ absurd h.1 (by simp [he]), h.2⟩

/-- Combine raw proofs of `A → C` (`st₁`) and `B → C` (`st₂`) into a raw proof of `A ∨ B → C`. -/
@[expose] def rawOrElimAppend {k : ℕ} (A B C : SchemaFormula k) (st₁ st₂ : RawProof k) :
    RawProof k :=
  let st := st₁ ++ shiftRaw st₁.length st₂
  let (st, ioe) := rAx st (.orElim A B C)
  let (st, j1) := rMp st (st₁.length - 1) ioe
  (rMp st ((st₁ ++ shiftRaw st₁.length st₂).length - 1) j1).1

/-- Soundness of `rawOrElimAppend`. -/
theorem provesRaw_orElim_append {k : ℕ} {Γ : List (SchemaFormula k)}
    {st₁ st₂ : RawProof k} {A B C : SchemaFormula k}
    (h₁ : ProvesRaw Γ st₁ (.imp A C)) (h₂ : ProvesRaw Γ st₂ (.imp B C)) :
    ProvesRaw Γ (rawOrElimAppend A B C st₁ st₂) (.imp (.or A B) C) := by
  unfold rawOrElimAppend; dsimp only
  set st0 := st₁ ++ shiftRaw st₁.length st₂
  have hv0 : ValidRaw Γ st0 := validRaw_append_shift h₁.1 h₂.1
  have hi1 : RawHas st0 (st₁.length - 1) (.imp A C) := rawHas_append_left (provesRaw_last_has h₁)
  have hi2 : RawHas st0 (st0.length - 1) (.imp B C) := rawHas_append_shift_last h₂
  set p1 := rAx st0 (.orElim A B C)
  have h1 : RawHas p1.1 p1.2 (SchemaAxiom.orElim A B C).formula := rawHas_rAx_new
  set p2 := rMp p1.1 (st₁.length - 1) p1.2
  have h2 : RawHas p2.1 p2.2 (.imp (.imp B C) (.imp (.or A B) C)) := rawHas_rMp_new h1
  refine provesRaw_of_has
    (validRaw_rMp (validRaw_rMp (validRaw_rAx hv0) (rawHas_append_left hi1) h1)
      (rawHas_append_left (rawHas_append_left hi2)) h2) ?_
  rw [← rMp_snd_eq]; exact rawHas_rMp_new h2

/-- Append steps introducing `A ∧ B` from earlier lines `iA` (`A`) and `iB` (`B`). -/
@[expose] def rawAndIntroLast {k : ℕ} (A B : SchemaFormula k) (iA iB : ℕ) (st : RawProof k) :
    RawProof k :=
  let (st, iAI) := rAx st (.andIntro A B)
  let (st, i1) := rMp st iA iAI
  (rMp st iB i1).1

/-- Soundness of `rawAndIntroLast`. -/
theorem provesRaw_andIntro_last {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    {iA iB : ℕ} {A B : SchemaFormula k} (hv : ValidRaw Γ st) (hA : RawHas st iA A)
    (hB : RawHas st iB B) :
    ProvesRaw Γ (rawAndIntroLast A B iA iB st) (.and A B) := by
  unfold rawAndIntroLast; dsimp only
  set p1 := rAx st (.andIntro A B)
  have h1 : RawHas p1.1 p1.2 (SchemaAxiom.andIntro A B).formula := rawHas_rAx_new
  set p2 := rMp p1.1 iA p1.2
  have h2 : RawHas p2.1 p2.2 (.imp B (.and A B)) := rawHas_rMp_new h1
  refine provesRaw_of_has
    (validRaw_rMp (validRaw_rMp (validRaw_rAx hv) (rawHas_append_left hA) h1)
      (rawHas_append_left (rawHas_append_left hB)) h2) ?_
  rw [← rMp_snd_eq]; exact rawHas_rMp_new h2

private theorem rLiftIf_spec {k : ℕ} {Γ : List (SchemaFormula k)} {out : RawProof k}
    {h φ : SchemaFormula k} {idx : ℕ} {d : Bool} (hv : ValidRaw Γ out)
    (hidx : RawHas out idx (if d then .imp h φ else φ)) :
    let p := if d then (out, idx) else rLift out h idx
    ValidRaw Γ p.1 ∧ (∀ r χ, RawHas out r χ → RawHas p.1 r χ) ∧ RawHas p.1 p.2 (.imp h φ) := by
  cases d with
  | true => exact ⟨hv, fun _ _ x ↦ x, hidx⟩
  | false =>
    have hL := rLift_spec (a := h) hv hidx
    exact ⟨hL.1, hL.2.2.2, hL.2.1⟩

private theorem rDeductStep_inv {k : ℕ} {Γ : List (SchemaFormula k)} {h : SchemaFormula k}
    {src : RawProof k} {m : ℕ} (hm : m < src.length) (hvSrc : ValidRaw (h :: Γ) src)
    {out : RawProof k} {mpIdx : List (ℕ × Bool)}
    (hv : ValidRaw Γ out) (hlen : mpIdx.length = m)
    (hmap : ∀ r, r < m →
      let p := mpIdx.getD r (0, false)
      RawHas out p.1 (if p.2 then .imp h (src.getD r (.falsum, .hyp)).1
        else (src.getD r (.falsum, .hyp)).1)) :
    let res := rDeductStep h src (out, mpIdx) src[m]
    ValidRaw Γ res.1 ∧ res.2.length = m + 1 ∧
      (∀ r, r < m + 1 →
        let p := res.2.getD r (0, false)
        RawHas res.1 p.1 (if p.2 then .imp h (src.getD r (.falsum, .hyp)).1
          else (src.getD r (.falsum, .hyp)).1)) ∧
      (res.2.getD m (0, false)).1 = res.1.length - 1 := by
  have hstepSrc := hvSrc m hm
  unfold ValidRawStep at hstepSrc
  suffices hcore : ∃ (out' : RawProof k) (idx : ℕ) (dep : Bool),
      rDeductStep h src (out, mpIdx) src[m] = (out', mpIdx ++ [(idx, dep)]) ∧
      ValidRaw Γ out' ∧ (∀ r χ, RawHas out r χ → RawHas out' r χ) ∧
      RawHas out' idx (if dep then .imp h (src[m]).1 else (src[m]).1) ∧
      idx = out'.length - 1 by
    obtain ⟨out', idx, dep, hres, hv', hold, hnew, hlast⟩ := hcore
    have hlen' : (mpIdx ++ [(idx, dep)]).length = m + 1 := by simp [hlen]
    have hgetM : (mpIdx ++ [(idx, dep)]).getD m (0, false) = (idx, dep) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]; simp [hlen]
    simp only [hres, hlen', hgetM]
    refine ⟨hv', trivial, fun r hr ↦ ?_, hlast⟩
    by_cases hlt : r < m
    · have hgd : (mpIdx ++ [(idx, dep)]).getD r (0, false) = mpIdx.getD r (0, false) := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      rw [hgd]; exact hold _ _ (hmap r hlt)
    · have hEq : r = m := by omega
      subst hEq; rw [hgetM, List.getD_eq_getElem _ _ hm]; exact hnew
  unfold rDeductStep; dsimp only
  cases hs : (src[m]).2 with
  | hyp =>
    rw [hs] at hstepSrc
    by_cases heq : (src[m]).1 == h
    · simp only [heq, ↓reduceIte]
      have hId := rId_spec (φ := h) hv
      exact ⟨_, _, true, rfl, hId.1, hId.2.2.2, by rw [beq_iff_eq.1 heq]; exact hId.2.1, hId.2.2.1⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hmem : (src[m]).1 ∈ Γ := by
        cases List.mem_cons.1 hstepSrc with
        | inl hEq => exact absurd (beq_iff_eq.2 hEq) heq
        | inr hIn => exact hIn
      exact ⟨_, _, false, rfl, validRaw_rHyp hmem hv, fun _ _ ↦ rawHas_append_left,
        rawHas_rHyp_new, rHyp_snd_eq⟩
  | ax t =>
    rw [hs] at hstepSrc
    exact ⟨_, _, false, rfl, validRaw_rAx hv, fun _ _ ↦ rawHas_append_left,
      by rw [hstepSrc]; exact rawHas_rAx_new, rAx_snd_eq⟩
  | mp i j =>
    rw [hs] at hstepSrc
    obtain ⟨hi, hj, himp⟩ := hstepSrc
    have hii := hmap i hi; have hij := hmap j hj; dsimp only at hii hij
    by_cases hboth : (!(mpIdx.getD i (0, false)).2 && !(mpIdx.getD j (0, false)).2) = true
    · simp only [hboth, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
      rw [hboth.1] at hii; rw [hboth.2] at hij; rw [himp] at hij
      exact ⟨_, _, false, rfl, validRaw_rMp hv hii hij, fun _ _ ↦ rawHas_append_left,
        rawHas_rMp_new hij, rMp_snd_eq⟩
    · simp only [hboth]
      have hp1 := rLiftIf_spec hv hii
      set p1 := if (mpIdx.getD i (0, false)).2 then (out, (mpIdx.getD i (0, false)).1)
        else rLift out h (mpIdx.getD i (0, false)).1
      have hp2 := rLiftIf_spec hp1.1 (hp1.2.1 _ _ hij)
      set p2 := if (mpIdx.getD j (0, false)).2 then (p1.1, (mpIdx.getD j (0, false)).1)
        else rLift p1.1 h (mpIdx.getD j (0, false)).1
      have hA2 : RawHas p2.1 p1.2 (.imp h (src.getD i (.falsum, .hyp)).1) := hp2.2.1 _ _ hp1.2.2
      have hB2 : RawHas p2.1 p2.2 (.imp h (.imp (src.getD i (.falsum, .hyp)).1 (src[m]).1)) := by
        rw [← himp]; exact hp2.2.2
      set p3 := rAx p2.1 (.s h (src.getD i (.falsum, .hyp)).1 (src[m]).1)
      have hS3 : RawHas p3.1 p3.2
          (.imp (.imp h (.imp (src.getD i (.falsum, .hyp)).1 (src[m]).1))
            (.imp (.imp h (src.getD i (.falsum, .hyp)).1) (.imp h (src[m]).1))) := rawHas_rAx_new
      set p4 := rMp p3.1 p2.2 p3.2
      have hm1 : RawHas p4.1 p4.2
          (.imp (.imp h (src.getD i (.falsum, .hyp)).1) (.imp h (src[m]).1)) :=
        rawHas_rMp_new hS3
      set p5 := rMp p4.1 p1.2 p4.2
      refine ⟨p5.1, p5.2, true, rfl,
        validRaw_rMp (validRaw_rMp (validRaw_rAx hp2.1) (rawHas_append_left hB2) hS3)
          (rawHas_append_left (rawHas_append_left hA2)) hm1,
        fun _ _ hx ↦ rawHas_append_left (rawHas_append_left (rawHas_append_left
          (hp2.2.1 _ _ (hp1.2.1 _ _ hx)))),
        rawHas_rMp_new hm1, rMp_snd_eq⟩

/-- Deduction theorem for `ProvesRaw`: discharging `h` turns a proof under `h :: Γ` into a proof
of `h → φ` under `Γ`. -/
theorem provesRaw_rDeduct {k : ℕ} {Γ : List (SchemaFormula k)} {h : SchemaFormula k}
    {src : RawProof k} {φ : SchemaFormula k} (hsrc : ProvesRaw (h :: Γ) src φ) :
    ProvesRaw Γ (rDeduct h src) (.imp h φ) := by
  have hinv : ∀ m, m ≤ src.length →
      let res := (src.take m).foldl (rDeductStep h src) ([], [])
      ValidRaw Γ res.1 ∧ res.2.length = m ∧
        (∀ r, r < m →
          let p := res.2.getD r (0, false)
          RawHas res.1 p.1 (if p.2 then .imp h (src.getD r (.falsum, .hyp)).1
            else (src.getD r (.falsum, .hyp)).1)) ∧
        (0 < m → (res.2.getD (m - 1) (0, false)).1 = res.1.length - 1) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ h0 ↦ by simp at h0, rfl, fun _ h0 ↦ by omega, fun h0 ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hv, hlen, hmap, _⟩ := ih (Nat.le_of_succ_le hm)
      rw [List.take_succ_eq_append_getElem hm, List.foldl_append]
      obtain ⟨hv', hlen', hmap', hlast'⟩ := rDeductStep_inv hm hsrc.1 hv hlen hmap
      simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel]
      exact ⟨hv', hlen', hmap', fun _ ↦ hlast'⟩
  have hfull := hinv src.length le_rfl
  rw [List.take_length] at hfull
  obtain ⟨hv, hlen, hmap, hlast⟩ := hfull
  unfold rDeduct
  dsimp only
  set res := src.foldl (rDeductStep h src) ([], [])
  have hpos : 0 < src.length := List.length_pos_of_ne_nil hsrc.2.1
  have hgetLast : res.2.getLast? = some (res.2.getD (src.length - 1) (0, false)) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem _ _ (by omega)]
    simp [hlen, List.getElem?_eq_getElem (by omega : src.length - 1 < res.2.length)]
  rw [hgetLast]
  have hrm := hmap (src.length - 1) (by omega)
  dsimp only at hrm
  rw [hsrc.2.2] at hrm
  rcases hp : res.2.getD (src.length - 1) (0, false) with ⟨lastIdx, dep⟩
  have hlast' := hlast hpos
  rw [hp] at hrm hlast'
  cases dep with
  | false =>
    have hL := rLift_spec (a := h) hv hrm
    exact provesRaw_of_has hL.1 (by rw [← hL.2.2.1]; exact hL.2.1)
  | true =>
    dsimp only at hlast' hrm
    rw [hlast'] at hrm
    exact provesRaw_of_has hv hrm

/-- Finalizing a hypothesis-free raw derivation produces a schema accepted by `checkSchemaB`. -/
theorem checkSchemaB_finalizeRaw {k : ℕ} {st : RawProof k} {target : SchemaFormula k}
    (hp : ProvesRaw [] st target) : checkSchemaB (finalizeRaw st) target = true := by
  unfold checkSchemaB
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq]
  have hlen : (finalizeRaw st).length = st.length := by simp [finalizeRaw]
  have hfst : ∀ r (hr : r < st.length),
      ((finalizeRaw st).getD r (.falsum, .mp 0 0)).1 = (st.getD r (.falsum, .hyp)).1 := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hr]
    simp [finalizeRaw]
  refine ⟨⟨by simpa [finalizeRaw] using hp.2.1, ?_⟩, ?_⟩
  · intro p hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hlt : p.2 < st.length := by
      have : p.2 < (finalizeRaw st).length := by
        cases h : (finalizeRaw st)[p.2]? with
        | none => rw [h] at hmem; cases hmem
        | some v => exact (List.getElem?_eq_some_iff.1 h).1
      omega
    rw [List.getElem?_eq_getElem (by omega)] at hmem
    have hpEq : p.1 = (finalizeRaw st)[p.2]'(by omega) := (Option.some.inj hmem).symm
    rw [hpEq]
    have hs := hp.1 p.2 hlt
    unfold ValidRawStep at hs
    unfold checkSchemaStepB
    have hf1 : ((finalizeRaw st)[p.2]'(by omega)).1 = (st[p.2]).1 := by simp [finalizeRaw]
    have hf2 : ((finalizeRaw st)[p.2]'(by omega)).2 =
        match (st[p.2]).2 with
        | .ax t => .ax t | .mp i j => .mp i j | .hyp => .mp 0 0 := by simp [finalizeRaw]
    rw [hf1, hf2]
    cases hst : (st[p.2]).2 with
    | hyp => rw [hst] at hs; simp at hs
    | ax t => rw [hst] at hs; exact decide_eq_true hs
    | mp i j =>
      rw [hst] at hs
      obtain ⟨hi, hj, himp⟩ := hs
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hfst i (hi.trans hlt), hfst j (hj.trans hlt)]
      exact ⟨⟨hi, hj⟩, himp⟩
  · have hpos : 0 < st.length := List.length_pos_of_ne_nil hp.2.1
    rw [hlen, hfst (st.length - 1) (by omega), hp.2.2]

/-! ### Verified constant-size tautology schemas -/

/-- Verified schema for `a ↔ a`. -/
def schemaIffRefl : List (SchemaFormula 1 × SchemaStep 1) :=
  finalizeRaw <|
    let a := SchemaFormula.var (0 : Fin 1)
    let (st, i1) := rId [] a
    let (st, i2) := rAx st (.andIntro (.imp a a) (.imp a a))
    let (st, i3) := rMp st i1 i2
    (rMp st i1 i3).1

/-- Verification of `schemaIffRefl`. -/
theorem checkSchemaB_schemaIffRefl :
    checkSchemaB schemaIffRefl (SchemaFormula.iff (.var 0) (.var 0)) = true := by
  decide

/-- Verified schema for `(a ↔ b) → (b ↔ a)`. -/
def schemaIffSymm : List (SchemaFormula 2 × SchemaStep 2) :=
  let a := SchemaFormula.var (0 : Fin 2)
  let b := SchemaFormula.var (1 : Fin 2)
  let (st, ih) := rHyp [] (SchemaFormula.iff a b)
  let (st, i1) := rAx st (.andElimL (.imp a b) (.imp b a))
  let (st, iab) := rMp st ih i1
  let (st, i2) := rAx st (.andElimR (.imp a b) (.imp b a))
  let (st, iba) := rMp st ih i2
  let (st, i3) := rAx st (.andIntro (.imp b a) (.imp a b))
  let (st, i4) := rMp st iba i3
  let (st, _) := rMp st iab i4
  finalizeRaw (rDeduct (SchemaFormula.iff a b) st)

/-- Verification of `schemaIffSymm`. -/
theorem checkSchemaB_schemaIffSymm :
    checkSchemaB schemaIffSymm
      (.imp (SchemaFormula.iff (.var 0) (.var 1)) (SchemaFormula.iff (.var 1) (.var 0))) =
        true := by
  decide

private def rawIffTrans : RawProof 3 :=
  let (a, b, c) : SchemaFormula 3 × SchemaFormula 3 × SchemaFormula 3 := (.var 0, .var 1, .var 2)
  let (st, h1) := rHyp [] (SchemaFormula.iff a b)
  let (st, h2) := rHyp st (SchemaFormula.iff b c)
  let (st, i1) := rAx st (.andElimL (.imp a b) (.imp b a)); let (st, iab) := rMp st h1 i1
  let (st, i2) := rAx st (.andElimR (.imp a b) (.imp b a)); let (st, iba) := rMp st h1 i2
  let (st, i3) := rAx st (.andElimL (.imp b c) (.imp c b)); let (st, ibc) := rMp st h2 i3
  let (st, i4) := rAx st (.andElimR (.imp b c) (.imp c b)); let (st, icb) := rMp st h2 i4
  let (st, iac) := rTrans st iab ibc; let (st, ica) := rTrans st icb iba
  let (st, i5) := rAx st (.andIntro (.imp a c) (.imp c a))
  let (st, i6) := rMp st iac i5; (rMp st ica i6).1

/-- Verified schema for `(a ↔ b) → (b ↔ c) → (a ↔ c)`. -/
def schemaIffTrans : List (SchemaFormula 3 × SchemaStep 3) :=
  finalizeRaw (rDeduct (SchemaFormula.iff (.var 0) (.var 1))
    (rDeduct (SchemaFormula.iff (.var 1) (.var 2)) rawIffTrans))

/-- Verification of `schemaIffTrans`. -/
theorem checkSchemaB_schemaIffTrans :
    checkSchemaB schemaIffTrans
      (.imp (SchemaFormula.iff (.var 0) (.var 1))
        (.imp (SchemaFormula.iff (.var 1) (.var 2))
          (SchemaFormula.iff (.var 0) (.var 2)))) = true :=
  checkSchemaB_finalizeRaw
    (provesRaw_rDeduct (provesRaw_rDeduct (checkRawTargetB_sound (by decide))))

/-- Verified schema for `(u ↔ s) → (s ↔ ⊤) → u`. -/
def schemaConstTrue : List (SchemaFormula 2 × SchemaStep 2) :=
  let (u, s) : SchemaFormula 2 × SchemaFormula 2 := (.var 0, .var 1)
  let (st, h1) := rHyp [] (SchemaFormula.iff u s)
  let (st, h2) := rHyp st (SchemaFormula.iff s SchemaFormula.verum)
  let (st, i1) := rAx st (.andElimR (.imp u s) (.imp s u)); let (st, isu) := rMp st h1 i1
  let (st, i2) := rAx st (.andElimR (.imp s SchemaFormula.verum) (.imp SchemaFormula.verum s))
  let (st, ivs) := rMp st h2 i2; let (st, iv) := rId st .falsum
  let (st, is) := rMp st iv ivs; let (st, _) := rMp st is isu
  finalizeRaw (rDeduct (SchemaFormula.iff u s)
    (rDeduct (SchemaFormula.iff s SchemaFormula.verum) st))

/-- Verification of `schemaConstTrue`. -/
theorem checkSchemaB_schemaConstTrue :
    checkSchemaB schemaConstTrue
      (.imp (SchemaFormula.iff (.var 0) (.var 1))
        (.imp (SchemaFormula.iff (.var 1) SchemaFormula.verum) (.var 0))) = true := by
  decide

/-- Verified schema for `(u ↔ s) → (s ↔ ⊥) → ¬u`. -/
def schemaConstFalse : List (SchemaFormula 2 × SchemaStep 2) :=
  let (u, s) : SchemaFormula 2 × SchemaFormula 2 := (.var 0, .var 1)
  let (st, h1) := rHyp [] (SchemaFormula.iff u s)
  let (st, h2) := rHyp st (SchemaFormula.iff s .falsum)
  let (st, i1) := rAx st (.andElimL (.imp u s) (.imp s u)); let (st, ius) := rMp st h1 i1
  let (st, i2) := rAx st (.andElimL (.imp s .falsum) (.imp .falsum s))
  let (st, isf) := rMp st h2 i2; let (st, _) := rTrans st ius isf
  finalizeRaw (rDeduct (SchemaFormula.iff u s) (rDeduct (SchemaFormula.iff s .falsum) st))

/-- Verification of `schemaConstFalse`. -/
theorem checkSchemaB_schemaConstFalse :
    checkSchemaB schemaConstFalse
      (.imp (SchemaFormula.iff (.var 0) (.var 1))
        (.imp (SchemaFormula.iff (.var 1) .falsum) (SchemaFormula.neg (.var 0)))) = true := by
  decide

/-- Verified schema for `((a → b) ∧ (b → a)) → (a → b)`. -/
def schemaIffMpL : List (SchemaFormula 2 × SchemaStep 2) :=
  finalizeRaw (rAx [] (.andElimL (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 0)))).1

/-- Verification of `schemaIffMpL`. -/
theorem checkSchemaB_schemaIffMpL :
    checkSchemaB schemaIffMpL (.imp (SchemaFormula.iff (.var 0) (.var 1)) (.imp (.var 0) (.var 1)))
      = true := by decide

/-- Verified schema for `((a → b) ∧ (b → a)) → (b → a)`. -/
def schemaIffMpR : List (SchemaFormula 2 × SchemaStep 2) :=
  finalizeRaw (rAx [] (.andElimR (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 0)))).1

/-- Verification of `schemaIffMpR`. -/
theorem checkSchemaB_schemaIffMpR :
    checkSchemaB schemaIffMpR (.imp (SchemaFormula.iff (.var 0) (.var 1)) (.imp (.var 1) (.var 0)))
      = true := by decide

/-- Verified schema for `(a → b → ⊥) → (b → a → ⊥)` (symmetry of binary contradiction). -/
def schemaContraSymm : List (SchemaFormula 2 × SchemaStep 2) :=
  let (a, b) : SchemaFormula 2 × SchemaFormula 2 := (.var 0, .var 1)
  let (s, h) := rHyp [] (.imp a (.imp b .falsum)); let (s, hb) := rHyp s b
  let (s, ha) := rHyp s a; let (s, i1) := rMp s ha h
  finalizeRaw (rDeduct (.imp a (.imp b .falsum)) (rDeduct b (rDeduct a (rMp s hb i1).1)))

/-- Verification of `schemaContraSymm`. -/
theorem checkSchemaB_schemaContraSymm :
    checkSchemaB schemaContraSymm
      (.imp (.imp (.var 0) (.imp (.var 1) .falsum)) (.imp (.var 1) (.imp (.var 0) .falsum)))
      = true := by decide

end Computability.ProofComplexity.ExtendedFrege
end PaperLib
