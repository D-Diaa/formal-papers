module

public import PaperLib.Logic.Modal.Awareness.Syntax
import Mathlib.Order.Zorn

/-!
# Soundness and Strong Completeness of the Logic of General Awareness

This module formalizes the Hilbert deductive calculi for Fagin and Halpern's Logic of General
Awareness over the implicit-knowledge and awareness language $\mathcal{L}^{KA}$
(`EpistemicAwareness.ImplicitAwarenessFormula`) and establishes their soundness and strong
completeness theorems over Fagin–Halpern syntactic awareness structures
(`EpistemicAwareness.AwarenessStructure`) under standard Lean axioms:

- **Deductive calculi $\Lambda_{\mathrm{LGA}}^{\pm}$ (`EpistemicAwareness.LGATheorem`,
  `EpistemicAwareness.LGAProvable`, `EpistemicAwareness.LGAConsistent`)**: parameterized by Boolean
  switches `(hasA12 hasS5 : Bool)` covering propositional tautologies, epistemic distribution `K`,
  explicit knowledge `X_a φ ↔ (K_a φ ∧ A_a φ)`, propositionally generated awareness axioms `A1`–`A5`
  and `A_a ⊤`, awareness introspection `A11` (`A_a φ → K_a A_a φ`), optional unawareness
  introspection `A12` (`¬ A_a φ → K_a ¬ A_a φ`), optional epistemic $\mathbf{S5}$ axioms `T`, `4`,
  `5`, Modus Ponens, and epistemic necessitation, together with the deduction theorem
  (`LGAProvable.deduction`) and atomic awareness decomposition (`lga_aware_iff_conjList_atoms`).
- **Soundness, consistency, and independence (`EpistemicAwareness.LGATheorem.sound_fh`,
  `EpistemicAwareness.LGAProvable.sound_fh`, `EpistemicAwareness.valid_fh_aware_top`,
  `EpistemicAwareness.lgaConsistent_empty`,
  `EpistemicAwareness.not_lgaTheorem_axA12_of_false`)**: soundness over propositionally generated
  upward-aware (and, when `hasA12 = true`, propositionally determined; when `hasS5 = true`,
  partitional) FH awareness structures, consistency of the empty premise set, and independence of
  unawareness introspection `A12` over $\Lambda_{\mathrm{LGA}}^-$.
- **Canonical FH awareness structure and completeness (`EpistemicAwareness.LGAMCS`,
  `EpistemicAwareness.exists_lgaMCS_of_consistent`, `EpistemicAwareness.canonicalFHStructure`,
  `EpistemicAwareness.canonicalFHStructure_modelsKA_iff`,
  `EpistemicAwareness.lgaProvable_complete_fh_strong`,
  `EpistemicAwareness.LGATheorem.complete_fh_weak`)**: Zorn's Lemma Lindenbaum extension,
  verification of propositional generation, upward awareness, knowing awareness, and equivalence
  accessibility on the canonical FH structure, the canonical Truth Lemma, and strong and weak
  completeness across all four calculus variants.

## Main declarations

- `EpistemicAwareness.ImplicitAwarenessFormula.atomList`,
  `EpistemicAwareness.ImplicitAwarenessFormula.mem_atomList_iff`
- `EpistemicAwareness.LGATheorem`, `EpistemicAwareness.LGAProvable`,
  `EpistemicAwareness.LGAConsistent`, `EpistemicAwareness.LGAProvable.deduction`,
  `EpistemicAwareness.lga_aware_iff_conjList_atoms`
- `EpistemicAwareness.valid_fh_aware_top`, `EpistemicAwareness.LGATheorem.sound_fh`,
  `EpistemicAwareness.LGAProvable.sound_fh`, `EpistemicAwareness.not_lgaTheorem_bot`,
  `EpistemicAwareness.lgaConsistent_empty`, `EpistemicAwareness.not_lgaTheorem_axA12_of_false`
- `EpistemicAwareness.LGAMCS`, `EpistemicAwareness.exists_lgaMCS_of_consistent`,
  `EpistemicAwareness.canonicalFHStructure`,
  `EpistemicAwareness.canonicalFHStructure_isPropGenerated`,
  `EpistemicAwareness.canonicalFHStructure_upwardAware`,
  `EpistemicAwareness.canonicalFHStructure_knowsAwareness`,
  `EpistemicAwareness.canonicalFHStructure_isPropDetermined`,
  `EpistemicAwareness.canonicalFHStructure_isEquiv`,
  `EpistemicAwareness.canonicalFHStructure_modelsKA_iff`,
  `EpistemicAwareness.lgaProvable_complete_fh_strong`,
  `EpistemicAwareness.LGATheorem.complete_fh_weak`

## Source correspondence

- `\label{sec:elga_completeness}`:
  - `\label{def:elga_calculus}`: `EpistemicAwareness.ImplicitAwarenessFormula.atomList`,
    `EpistemicAwareness.LGATheorem`, `EpistemicAwareness.LGAProvable`,
    `EpistemicAwareness.LGAConsistent`.
  - `\label{prop:elga_deduction_and_atoms}`:
    `EpistemicAwareness.ImplicitAwarenessFormula.mem_atomList_iff`,
    `EpistemicAwareness.LGAProvable.hyp`, `EpistemicAwareness.LGAProvable.of_theorem`,
    `EpistemicAwareness.LGAProvable.mp`, `EpistemicAwareness.LGAProvable.mono`,
    `EpistemicAwareness.LGAProvable.deduction`,
    `EpistemicAwareness.lga_aware_iff_conjList_atoms`.
  - `\label{thm:elga_soundness}`: `EpistemicAwareness.valid_fh_aware_top`,
    `EpistemicAwareness.LGATheorem.sound_fh`, `EpistemicAwareness.LGAProvable.sound_fh`,
    `EpistemicAwareness.not_lgaTheorem_bot`, `EpistemicAwareness.lgaConsistent_empty`,
    `EpistemicAwareness.not_lgaTheorem_axA12_of_false`.
  - `\label{thm:elga_completeness}`: `EpistemicAwareness.LGAMCS`,
    `EpistemicAwareness.exists_lgaMCS_of_consistent`,
    `EpistemicAwareness.canonicalFHStructure`,
    `EpistemicAwareness.canonicalFHStructure_isPropGenerated`,
    `EpistemicAwareness.canonicalFHStructure_upwardAware`,
    `EpistemicAwareness.canonicalFHStructure_knowsAwareness`,
    `EpistemicAwareness.canonicalFHStructure_isPropDetermined`,
    `EpistemicAwareness.canonicalFHStructure_isEquiv`,
    `EpistemicAwareness.canonicalFHStructure_modelsKA_iff`,
    `EpistemicAwareness.lgaProvable_complete_fh_strong`,
    `EpistemicAwareness.LGATheorem.complete_fh_weak`.
-/

public section

namespace EpistemicAwareness

universe u v

/-! ### Atomic Occurrence Lists for $\mathcal{L}^{KA}$ -/

namespace ImplicitAwarenessFormula

variable {Ag : Type u} {At : Type v}

/-- Ordered list of atomic proposition occurrences in `φ : ImplicitAwarenessFormula Ag At`. -/
def atomList : ImplicitAwarenessFormula Ag At → List At
  | .top => []
  | .var p => [p]
  | .neg φ => atomList φ
  | .and φ ψ => atomList φ ++ atomList ψ
  | .know _ φ => atomList φ
  | .aware _ φ => atomList φ

/-- Definitional expansion of `ImplicitAwarenessFormula.atomList`. -/
theorem atomList_def (φ : ImplicitAwarenessFormula Ag At) :
    φ.atomList = match φ with
      | .top => []
      | .var p => [p]
      | .neg ψ => ψ.atomList
      | .and ψ χ => ψ.atomList ++ χ.atomList
      | .know _ ψ => ψ.atomList
      | .aware _ ψ => ψ.atomList := by cases φ <;> rfl

/-- Atomic list of `⊤` is empty. -/
@[simp, grind =] theorem atomList_top :
    (top : ImplicitAwarenessFormula Ag At).atomList = [] := by rfl

/-- Atomic list of `var p` is `[p]`. -/
@[simp, grind =] theorem atomList_var (p : At) :
    (var p : ImplicitAwarenessFormula Ag At).atomList = [p] := by rfl

/-- Atomic list of `¬ φ` equals `φ.atomList`. -/
@[simp, grind =] theorem atomList_neg (φ : ImplicitAwarenessFormula Ag At) :
    (neg φ).atomList = φ.atomList := by rfl

/-- Atomic list of `φ ∧ ψ` equals `φ.atomList ++ ψ.atomList`. -/
@[simp, grind =] theorem atomList_and (φ ψ : ImplicitAwarenessFormula Ag At) :
    (and φ ψ).atomList = φ.atomList ++ ψ.atomList := by rfl

/-- Atomic list of `K_a φ` equals `φ.atomList`. -/
@[simp, grind =] theorem atomList_know (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
    (know a φ).atomList = φ.atomList := by rfl

/-- Atomic list of `A_a φ` equals `φ.atomList`. -/
@[simp, grind =] theorem atomList_aware (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
    (aware a φ).atomList = φ.atomList := by rfl

/-- Membership in `φ.atomList` coincides with membership in `φ.atoms`. -/
@[simp, grind =] theorem mem_atomList_iff {p : At} {φ : ImplicitAwarenessFormula Ag At} :
    p ∈ φ.atomList ↔ p ∈ φ.atoms := by
  induction φ with
  | top => simp
  | var q => simp
  | neg ψ ih => simpa using ih
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | know _ ψ ih => simpa using ih
  | aware _ ψ ih => simpa using ih

end ImplicitAwarenessFormula

open ImplicitAwarenessFormula

/-! ### Deductive Calculi $\Lambda_{\mathrm{LGA}}^+$ and $\Lambda_{\mathrm{LGA}}^-$ -/

section LGACalculus

/-- Theoremhood `⊢_{LGA} φ` in the Logic of General Awareness over $\mathcal{L}^{KA}$,
parameterized by `hasA12 : Bool` (`true` when unawareness introspection `A12` is included, `false`
when omitted) and `hasS5 : Bool` (`true` when epistemic $\mathbf{S5}$ axioms `T`, `4`, `5` are
included). -/
inductive LGATheorem {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool) :
    ImplicitAwarenessFormula Ag At → Prop where
  /-- All classical propositional tautologies in $\mathcal{L}^{KA}$. -/
  | taut {φ : ImplicitAwarenessFormula Ag At} : φ.IsTautology → LGATheorem hasA12 hasS5 φ
  /-- Epistemic distribution axiom `K`: `K_a (φ → ψ) → (K_a φ → K_a ψ)`. -/
  | axK (a : Ag) (φ ψ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 (((φ.imp ψ).know a).imp ((φ.know a).imp (ψ.know a)))
  /-- Explicit knowledge definition axiom: `X_a φ ↔ (K_a φ ∧ A_a φ)`. -/
  | axExplicit (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.explicitKnow a).iff ((φ.know a).and (φ.aware a)))
  /-- Awareness distribution `A1`: `A_a (φ ∧ ψ) ↔ (A_a φ ∧ A_a ψ)`. -/
  | axA1 (a : Ag) (φ ψ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 (((φ.and ψ).aware a).iff ((φ.aware a).and (ψ.aware a)))
  /-- Awareness symmetry `A2`: `A_a (¬ φ) ↔ A_a φ`. -/
  | axA2 (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.neg.aware a).iff (φ.aware a))
  /-- Awareness of explicit knowledge `A3`: `A_a (X_b φ) ↔ A_a φ`. -/
  | axA3 (a b : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 (((φ.explicitKnow b).aware a).iff (φ.aware a))
  /-- Awareness reflection `A4`: `A_a (A_b φ) ↔ A_a φ`. -/
  | axA4 (a b : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 (((φ.aware b).aware a).iff (φ.aware a))
  /-- Awareness of implicit knowledge `A5`: `A_a (K_b φ) ↔ A_a φ`. -/
  | axA5 (a b : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 (((φ.know b).aware a).iff (φ.aware a))
  /-- Awareness of verum `A⊤`: `A_a ⊤`. -/
  | axATop (a : Ag) :
      LGATheorem hasA12 hasS5 ((top : ImplicitAwarenessFormula Ag At).aware a)
  /-- Awareness introspection `A11`: `A_a φ → K_a (A_a φ)`. -/
  | axA11 (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.aware a).imp ((φ.aware a).know a))
  /-- Unawareness introspection `A12` (`hasA12 = true`): `¬ A_a φ → K_a (¬ A_a φ)`. -/
  | axA12 (h : hasA12 = true) (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.aware a).neg.imp ((φ.aware a).neg.know a))
  /-- Axiom `T` (`hasS5 = true`): `K_a φ → φ`. -/
  | axT (h : hasS5 = true) (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.know a).imp φ)
  /-- Axiom `4` (`hasS5 = true`): `K_a φ → K_a K_a φ`. -/
  | ax4 (h : hasS5 = true) (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.know a).imp ((φ.know a).know a))
  /-- Axiom `5` (`hasS5 = true`): `¬ K_a φ → K_a ¬ K_a φ`. -/
  | ax5 (h : hasS5 = true) (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
      LGATheorem hasA12 hasS5 ((φ.know a).neg.imp ((φ.know a).neg.know a))
  /-- Modus Ponens: from `⊢ φ → ψ` and `⊢ φ` infer `⊢ ψ`. -/
  | mp {φ ψ : ImplicitAwarenessFormula Ag At} :
      LGATheorem hasA12 hasS5 (φ.imp ψ) → LGATheorem hasA12 hasS5 φ → LGATheorem hasA12 hasS5 ψ
  /-- Epistemic necessitation (`K`-Inference): from `⊢ φ` infer `⊢ K_a φ`. -/
  | nec (a : Ag) {φ : ImplicitAwarenessFormula Ag At} :
      LGATheorem hasA12 hasS5 φ → LGATheorem hasA12 hasS5 (φ.know a)

/-- Finite-premise derivability `Γ ⊢ φ` in `LGATheorem hasA12 hasS5`. -/
def LGAProvable {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ : Set (ImplicitAwarenessFormula Ag At)) (φ : ImplicitAwarenessFormula Ag At) : Prop :=
  ∃ Δ : List (ImplicitAwarenessFormula Ag At),
    (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ LGATheorem hasA12 hasS5 ((conjList Δ).imp φ)

/-- Definitional expansion of `LGAProvable`. -/
theorem lgaProvable_def {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ : Set (ImplicitAwarenessFormula Ag At)) (φ : ImplicitAwarenessFormula Ag At) :
    LGAProvable hasA12 hasS5 Γ φ =
      (∃ Δ : List (ImplicitAwarenessFormula Ag At),
        (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ LGATheorem hasA12 hasS5 ((conjList Δ).imp φ)) := by rfl

/-- Syntactic consistency `Γ ⊬ ⊥` in `LGAProvable hasA12 hasS5`. -/
def LGAConsistent {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ : Set (ImplicitAwarenessFormula Ag At)) : Prop :=
  ¬ LGAProvable hasA12 hasS5 Γ bot

/-- Definitional expansion of `LGAConsistent`. -/
theorem lgaConsistent_def {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ : Set (ImplicitAwarenessFormula Ag At)) :
    LGAConsistent hasA12 hasS5 Γ = ¬ LGAProvable hasA12 hasS5 Γ bot := by rfl

private lemma lga_taut {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ : ImplicitAwarenessFormula Ag At}
    (h : ∀ (vA : At → Bool) (vK vAw : Ag → ImplicitAwarenessFormula Ag At → Bool),
      φ.propEval vA vK vAw = true) :
    LGATheorem hasA12 hasS5 φ :=
  LGATheorem.taut ((isTautology_def φ).mpr h)

private lemma kaPropEval_bot {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK vAw : Ag → ImplicitAwarenessFormula Ag At → Bool) :
    (bot : ImplicitAwarenessFormula Ag At).propEval vA vK vAw = false := by
  rw [bot_def, propEval_neg, propEval_top]
  rfl

private lemma kaPropEval_imp {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK vAw : Ag → ImplicitAwarenessFormula Ag At → Bool)
    (φ ψ : ImplicitAwarenessFormula Ag At) :
    (φ.imp ψ).propEval vA vK vAw = (!(φ.propEval vA vK vAw) || ψ.propEval vA vK vAw) := by
  rw [imp_def, propEval_neg, propEval_and, propEval_neg]
  cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl

private lemma kaPropEval_iff {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK vAw : Ag → ImplicitAwarenessFormula Ag At → Bool)
    (φ ψ : ImplicitAwarenessFormula Ag At) :
    (φ.iff ψ).propEval vA vK vAw = (φ.propEval vA vK vAw == ψ.propEval vA vK vAw) := by
  rw [ImplicitAwarenessFormula.iff_def, propEval_and, kaPropEval_imp, kaPropEval_imp]
  cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl

private lemma lga_imp_trans {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ ψ χ : ImplicitAwarenessFormula Ag At}
    (h₁ : LGATheorem hasA12 hasS5 (φ.imp ψ))
    (h₂ : LGATheorem hasA12 hasS5 (ψ.imp χ)) :
    LGATheorem hasA12 hasS5 (φ.imp χ) := by
  have ht : LGATheorem hasA12 hasS5 ((ψ.imp χ).imp ((φ.imp ψ).imp (φ.imp χ))) :=
    lga_taut fun vA vK vAw ↦ by
      simp only [kaPropEval_imp]
      cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;>
        cases χ.propEval vA vK vAw <;> rfl
  exact LGATheorem.mp (LGATheorem.mp ht h₂) h₁

private lemma lga_iff_mp {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ ψ : ImplicitAwarenessFormula Ag At}
    (h : LGATheorem hasA12 hasS5 (φ.iff ψ)) : LGATheorem hasA12 hasS5 (φ.imp ψ) :=
  LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
    simp only [kaPropEval_imp, kaPropEval_iff]
    cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl) h

private lemma lga_iff_mpr {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ ψ : ImplicitAwarenessFormula Ag At}
    (h : LGATheorem hasA12 hasS5 (φ.iff ψ)) : LGATheorem hasA12 hasS5 (ψ.imp φ) :=
  LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
    simp only [kaPropEval_imp, kaPropEval_iff]
    cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl) h

private lemma lga_iff_intro {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ ψ : ImplicitAwarenessFormula Ag At}
    (h₁ : LGATheorem hasA12 hasS5 (φ.imp ψ))
    (h₂ : LGATheorem hasA12 hasS5 (ψ.imp φ)) :
    LGATheorem hasA12 hasS5 (φ.iff ψ) := by
  have ht : LGATheorem hasA12 hasS5 ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    lga_taut fun vA vK vAw ↦ by
      simp only [kaPropEval_imp, kaPropEval_iff]
      cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl
  exact LGATheorem.mp (LGATheorem.mp ht h₁) h₂

private lemma lga_iff_trans {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ ψ χ : ImplicitAwarenessFormula Ag At}
    (h₁ : LGATheorem hasA12 hasS5 (φ.iff ψ))
    (h₂ : LGATheorem hasA12 hasS5 (ψ.iff χ)) :
    LGATheorem hasA12 hasS5 (φ.iff χ) :=
  lga_iff_intro (lga_imp_trans (lga_iff_mp h₁) (lga_iff_mp h₂))
    (lga_imp_trans (lga_iff_mpr h₂) (lga_iff_mpr h₁))

private lemma lga_and_congr {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ₁ φ₂ ψ₁ ψ₂ : ImplicitAwarenessFormula Ag At}
    (h₁ : LGATheorem hasA12 hasS5 (φ₁.iff φ₂))
    (h₂ : LGATheorem hasA12 hasS5 (ψ₁.iff ψ₂)) :
    LGATheorem hasA12 hasS5 ((φ₁.and ψ₁).iff (φ₂.and ψ₂)) := by
  have ht : LGATheorem hasA12 hasS5
      ((φ₁.iff φ₂).imp ((ψ₁.iff ψ₂).imp ((φ₁.and ψ₁).iff (φ₂.and ψ₂)))) :=
    lga_taut fun vA vK vAw ↦ by
      simp only [kaPropEval_imp, kaPropEval_iff, propEval_and]
      cases φ₁.propEval vA vK vAw <;> cases φ₂.propEval vA vK vAw <;>
        cases ψ₁.propEval vA vK vAw <;> cases ψ₂.propEval vA vK vAw <;> rfl
  exact LGATheorem.mp (LGATheorem.mp ht h₁) h₂

private lemma lga_conjList_append {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    (Δ₁ Δ₂ : List (ImplicitAwarenessFormula Ag At)) :
    LGATheorem hasA12 hasS5 ((conjList (Δ₁ ++ Δ₂)).iff ((conjList Δ₁).and (conjList Δ₂))) := by
  induction Δ₁ with
  | nil =>
      exact lga_taut fun vA vK vAw ↦ by
        simp only [List.nil_append, conjList_nil, kaPropEval_iff, propEval_and, propEval_top]
        cases (conjList Δ₂).propEval vA vK vAw <;> rfl
  | cons ψ rest ih =>
      simp only [List.cons_append, conjList_cons]
      have hcongr := lga_and_congr
        (lga_taut fun vA vK vAw ↦ by
          simp only [kaPropEval_iff]
          cases ψ.propEval vA vK vAw <;> rfl) ih
      have hassoc : LGATheorem hasA12 hasS5
          ((ψ.and ((conjList rest).and (conjList Δ₂))).iff
            ((ψ.and (conjList rest)).and (conjList Δ₂))) :=
        lga_taut fun vA vK vAw ↦ by
          simp only [kaPropEval_iff, propEval_and]
          cases ψ.propEval vA vK vAw <;> cases (conjList rest).propEval vA vK vAw <;>
            cases (conjList Δ₂).propEval vA vK vAw <;> rfl
      exact lga_iff_trans hcongr hassoc

private lemma lga_nec_conjList {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool} (a : Ag)
    (Δ : List (ImplicitAwarenessFormula Ag At)) (φ : ImplicitAwarenessFormula Ag At)
    (h : LGATheorem hasA12 hasS5 ((conjList Δ).imp φ)) :
    LGATheorem hasA12 hasS5 ((conjList (Δ.map (know a))).imp (φ.know a)) := by
  induction Δ generalizing φ with
  | nil =>
      have hφ : LGATheorem hasA12 hasS5 φ :=
        LGATheorem.mp h (lga_taut fun _ _ _ ↦ by simp only [conjList_nil, propEval_top])
      exact LGATheorem.mp
        (lga_taut fun vA vK vAw ↦ by
          simp only [List.map_nil, conjList_nil, kaPropEval_imp, propEval_top]
          cases (φ.know a).propEval vA vK vAw <;> rfl)
        (LGATheorem.nec a hφ)
  | cons ψ rest ih =>
      have hrest : LGATheorem hasA12 hasS5 ((conjList rest).imp (ψ.imp φ)) :=
        LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
          simp only [conjList_cons, kaPropEval_imp, propEval_and]
          cases ψ.propEval vA vK vAw <;> cases (conjList rest).propEval vA vK vAw <;>
            cases φ.propEval vA vK vAw <;> rfl) h
      have ih' := ih (ψ.imp φ) hrest
      have hk := lga_imp_trans ih' (LGATheorem.axK a ψ φ)
      exact LGATheorem.mp
        (lga_taut fun vA vK vAw ↦ by
          simp only [List.map_cons, conjList_cons, kaPropEval_imp, propEval_and]
          cases (conjList (rest.map (know a))).propEval vA vK vAw <;>
            cases (ψ.know a).propEval vA vK vAw <;>
            cases (φ.know a).propEval vA vK vAw <;> rfl)
        hk

/-- Atomic decomposition of awareness in $\Lambda_{\mathrm{LGA}}^{\pm}$:
`⊢ A_a φ ↔ ⋀_{p ∈ φ.atomList} A_a p`. -/
theorem lga_aware_iff_conjList_atoms {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    (a : Ag) (φ : ImplicitAwarenessFormula Ag At) :
    LGATheorem hasA12 hasS5
      ((φ.aware a).iff (conjList (φ.atomList.map fun p ↦ (var p).aware a))) := by
  induction φ with
  | top =>
      have hatop := LGATheorem.axATop (Ag := Ag) (At := At) (hasA12 := hasA12) (hasS5 := hasS5) a
      exact LGATheorem.mp
        (lga_taut fun vA vK vAw ↦ by
          simp only [atomList_top, List.map_nil, conjList_nil, kaPropEval_iff, kaPropEval_imp,
            propEval_top]
          cases ((top : ImplicitAwarenessFormula Ag At).aware a).propEval vA vK vAw <;> rfl)
        hatop
  | var p =>
      exact lga_taut fun vA vK vAw ↦ by
        simp only [atomList_var, List.map_cons, List.map_nil, conjList_cons, conjList_nil,
          kaPropEval_iff, propEval_and, propEval_top]
        cases ((var p).aware a).propEval vA vK vAw <;> rfl
  | neg ψ ih =>
      simpa only [atomList_neg] using lga_iff_trans (LGATheorem.axA2 a ψ) ih
  | and ψ χ ih₁ ih₂ =>
      simp only [atomList_and, List.map_append]
      exact lga_iff_trans (LGATheorem.axA1 a ψ χ)
        (lga_iff_trans (lga_and_congr ih₁ ih₂)
          (lga_iff_intro (lga_iff_mpr (lga_conjList_append _ _))
            (lga_iff_mp (lga_conjList_append _ _))))
  | know b ψ ih =>
      simpa only [atomList_know] using lga_iff_trans (LGATheorem.axA5 a b ψ) ih
  | aware b ψ ih =>
      simpa only [atomList_aware] using lga_iff_trans (LGATheorem.axA4 a b ψ) ih

end LGACalculus

section LGADerivability

/-- A single hypothesis `φ ∈ Γ` is derivable from `Γ` in `LGAProvable`. -/
theorem LGAProvable.hyp {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ : Set (ImplicitAwarenessFormula Ag At)} {φ : ImplicitAwarenessFormula Ag At}
    (hφ : φ ∈ Γ) : LGAProvable hasA12 hasS5 Γ φ :=
  ⟨[φ], fun _ h ↦ (List.mem_singleton.mp h) ▸ hφ,
    lga_taut fun vA vK vAw ↦ by
      simp only [conjList_cons, conjList_nil, kaPropEval_imp, propEval_and, propEval_top]
      cases φ.propEval vA vK vAw <;> rfl⟩

/-- Any theorem of `LGATheorem hasA12 hasS5` is derivable from every premise set `Γ`. -/
theorem LGAProvable.of_theorem {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ : Set (ImplicitAwarenessFormula Ag At)} {φ : ImplicitAwarenessFormula Ag At}
    (hφ : LGATheorem hasA12 hasS5 φ) : LGAProvable hasA12 hasS5 Γ φ :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
    LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
      simp only [conjList_nil, kaPropEval_imp, propEval_top]
      cases φ.propEval vA vK vAw <;> rfl) hφ⟩

/-- Modus Ponens for `LGAProvable`. -/
theorem LGAProvable.mp {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ : Set (ImplicitAwarenessFormula Ag At)} {φ ψ : ImplicitAwarenessFormula Ag At}
    (himp : LGAProvable hasA12 hasS5 Γ (φ.imp ψ)) (hφ : LGAProvable hasA12 hasS5 Γ φ) :
    LGAProvable hasA12 hasS5 Γ ψ := by
  rcases himp with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases hφ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hΔ₁ χ) (hΔ₂ χ), ?_⟩
  have ht : LGATheorem hasA12 hasS5
      (((conjList Δ₁).imp (φ.imp ψ)).imp (((conjList Δ₂).imp φ).imp
        (((conjList Δ₁).and (conjList Δ₂)).imp ψ))) :=
    lga_taut fun vA vK vAw ↦ by
      simp only [kaPropEval_imp, propEval_and]
      cases (conjList Δ₁).propEval vA vK vAw <;> cases (conjList Δ₂).propEval vA vK vAw <;>
        cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl
  exact lga_imp_trans (lga_iff_mp (lga_conjList_append Δ₁ Δ₂))
    (LGATheorem.mp (LGATheorem.mp ht hd₁) hd₂)

/-- Monotonicity of `LGAProvable` in premise inclusion `Γ ⊆ Γ'`. -/
theorem LGAProvable.mono {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ Γ' : Set (ImplicitAwarenessFormula Ag At)} (hsub : Γ ⊆ Γ')
    {φ : ImplicitAwarenessFormula Ag At} (h : LGAProvable hasA12 hasS5 Γ φ) :
    LGAProvable hasA12 hasS5 Γ' φ := by
  rcases h with ⟨Δ, hΔ, hd⟩
  exact ⟨Δ, fun ψ hψ ↦ hsub (hΔ ψ hψ), hd⟩

private lemma exists_kaList_subset_of_insert {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    (Γ : Set (ImplicitAwarenessFormula Ag At)) (ψ : ImplicitAwarenessFormula Ag At)
    (Δ : List (ImplicitAwarenessFormula Ag At)) (hΔ : ∀ χ ∈ Δ, χ ∈ insert ψ Γ) :
    ∃ Δ' : List (ImplicitAwarenessFormula Ag At), (∀ χ ∈ Δ', χ ∈ Γ) ∧
      LGATheorem hasA12 hasS5 ((ψ.and (conjList Δ')).imp (conjList Δ)) := by
  induction Δ with
  | nil =>
      refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      exact lga_taut fun vA vK vAw ↦ by
        simp only [conjList_nil, kaPropEval_imp, propEval_and, propEval_top]
        cases ψ.propEval vA vK vAw <;> rfl
  | cons χ rest ih =>
      obtain ⟨Δ', hΔ', hd⟩ := ih fun η hη ↦ hΔ η (List.mem_cons_of_mem _ hη)
      rcases hΔ χ (List.mem_cons_self ..) with rfl | hχΓ
      · refine ⟨Δ', hΔ', ?_⟩
        exact LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
          simp only [conjList_cons, kaPropEval_imp, propEval_and]
          cases χ.propEval vA vK vAw <;> cases (conjList Δ').propEval vA vK vAw <;>
            cases (conjList rest).propEval vA vK vAw <;> rfl) hd
      · refine ⟨χ :: Δ', fun η hη ↦ (List.mem_cons.mp hη).elim (fun h ↦ h ▸ hχΓ) (hΔ' η), ?_⟩
        exact LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
          simp only [conjList_cons, kaPropEval_imp, propEval_and]
          cases ψ.propEval vA vK vAw <;> cases χ.propEval vA vK vAw <;>
            cases (conjList Δ').propEval vA vK vAw <;>
            cases (conjList rest).propEval vA vK vAw <;> rfl)
          hd

/-- Deduction theorem for `LGAProvable`: `insert ψ Γ ⊢ φ ↔ Γ ⊢ ψ → φ`. -/
theorem LGAProvable.deduction {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ : Set (ImplicitAwarenessFormula Ag At)} {ψ φ : ImplicitAwarenessFormula Ag At} :
    LGAProvable hasA12 hasS5 (insert ψ Γ) φ ↔ LGAProvable hasA12 hasS5 Γ (ψ.imp φ) := by
  constructor
  · rintro ⟨Δ, hΔ, hd⟩
    obtain ⟨Δ', hΔ', hsub⟩ := exists_kaList_subset_of_insert (hasA12 := hasA12)
      (hasS5 := hasS5) Γ ψ Δ hΔ
    refine ⟨Δ', hΔ', ?_⟩
    have hcomp := lga_imp_trans hsub hd
    exact LGATheorem.mp (lga_taut fun vA vK vAw ↦ by
      simp only [kaPropEval_imp, propEval_and]
      cases ψ.propEval vA vK vAw <;> cases (conjList Δ').propEval vA vK vAw <;>
        cases φ.propEval vA vK vAw <;> rfl) hcomp
  · intro h
    exact (h.mono (Set.subset_insert ψ Γ)).mp (LGAProvable.hyp (Set.mem_insert ψ Γ))

end LGADerivability

/-! ### Soundness, Consistency, and Independence Over FH Awareness Structures -/

section LGASoundness

/-- `A_a ⊤` holds at every world of every propositionally generated FH awareness structure. -/
theorem valid_fh_aware_top {Ag : Type u} {At : Type v} {W : Type*} [Nonempty W]
    (S : AwarenessStructure Ag At W (ImplicitAwarenessFormula Ag At))
    (hgen : S.IsPropGenerated var atoms) (a : Ag) (w : W) :
    S.ModelsKA w (top.aware a) := by
  rw [S.isPropGenerated_def] at hgen
  rw [AwarenessStructure.modelsKA_aware, hgen]
  intro p hp
  rw [atoms_top] at hp
  exact False.elim hp

/-- Soundness of `LGATheorem hasA12 hasS5` over Fagin–Halpern awareness structures:
- When `hasA12 = true`, sound on propositionally determined FH structures (`IsPropGenerated` ∧
  `KnowsAwareness`, which implies `UpwardAware`).
- When `hasA12 = false`, sound on propositionally generated, upward-aware FH structures
  (`IsPropGenerated` ∧ `UpwardAware`).
- When `hasS5 = true`, the accessibility relations are additionally equivalence relations. -/
theorem LGATheorem.sound_fh {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {φ : ImplicitAwarenessFormula Ag At} (h : LGATheorem hasA12 hasS5 φ)
    {W : Type*} [Nonempty W]
    (S : AwarenessStructure Ag At W (ImplicitAwarenessFormula Ag At))
    (hgen : S.IsPropGenerated var atoms) (hup : S.UpwardAware)
    (hka : hasA12 = true → S.KnowsAwareness)
    (heq : hasS5 = true → ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
      SetRel.IsTrans (S.rel a))
    (w : W) : S.ModelsKA w φ := by
  have hgen' := (S.isPropGenerated_def var atoms).mp hgen
  have hup' := S.upwardAware_def.mp hup
  induction h generalizing w with
  | taut htaut => exact htaut.fh_modelsKA S w
  | axK a ψ χ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_know]
      intro h1 h2 v hwv
      exact h1 v hwv (h2 v hwv)
  | axExplicit a ψ =>
      simp only [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_explicitKnow,
        AwarenessStructure.modelsKA_and, AwarenessStructure.modelsKA_know,
        AwarenessStructure.modelsKA_aware]
      tauto
  | axA1 a ψ χ =>
      rw [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_and,
        AwarenessStructure.modelsKA_aware, AwarenessStructure.modelsKA_aware,
        AwarenessStructure.modelsKA_aware, hgen', hgen', hgen']
      simp only [atoms_and, Set.mem_union]
      exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
        fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p)⟩
  | axA2 a ψ =>
      rw [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_aware,
        AwarenessStructure.modelsKA_aware, hgen', hgen', atoms_neg]
  | axA3 a b ψ =>
      rw [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_aware,
        AwarenessStructure.modelsKA_aware, hgen', hgen', atoms_explicitKnow]
  | axA4 a b ψ =>
      rw [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_aware,
        AwarenessStructure.modelsKA_aware, hgen', hgen', atoms_aware]
  | axA5 a b ψ =>
      rw [AwarenessStructure.modelsKA_iff, AwarenessStructure.modelsKA_aware,
        AwarenessStructure.modelsKA_aware, hgen', hgen', atoms_know]
  | axATop a =>
      exact valid_fh_aware_top S hgen a w
  | axA11 a ψ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_know,
        AwarenessStructure.modelsKA_aware]
      intro haw v hwv
      exact hup' a w v ψ hwv haw
  | axA12 h12 a ψ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_neg,
        AwarenessStructure.modelsKA_know, AwarenessStructure.modelsKA_aware]
      intro hnot v hwv hawv
      have hka' := S.knowsAwareness_def.mp (hka h12)
      rw [← hka' a w v hwv] at hawv
      exact hnot hawv
  | axT h5 a ψ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_know]
      intro hknow
      exact hknow w ((heq h5 a).1.refl w)
  | ax4 h5 a ψ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_know]
      intro hknow v hwv u hvu
      exact hknow u ((heq h5 a).2.2.trans w v u hwv hvu)
  | ax5 h5 a ψ =>
      simp only [AwarenessStructure.modelsKA_imp, AwarenessStructure.modelsKA_neg,
        AwarenessStructure.modelsKA_know]
      intro hnot v hwv hkv
      apply hnot
      intro u hwu
      exact hkv u ((heq h5 a).2.2.trans v w u ((heq h5 a).2.1.symm w v hwv) hwu)
  | mp _ _ ih₁ ih₂ =>
      exact (S.modelsKA_imp w _ _).mp (ih₁ w) (ih₂ w)
  | nec a _ ih =>
      rw [AwarenessStructure.modelsKA_know]
      intro v _
      exact ih v

/-- Soundness of finite-premise derivability `LGAProvable hasA12 hasS5` over Fagin–Halpern
awareness structures. -/
theorem LGAProvable.sound_fh {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool}
    {Γ : Set (ImplicitAwarenessFormula Ag At)} {φ : ImplicitAwarenessFormula Ag At}
    (h : LGAProvable hasA12 hasS5 Γ φ)
    {W : Type*} [Nonempty W]
    (S : AwarenessStructure Ag At W (ImplicitAwarenessFormula Ag At))
    (hgen : S.IsPropGenerated var atoms) (hup : S.UpwardAware)
    (hka : hasA12 = true → S.KnowsAwareness)
    (heq : hasS5 = true → ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
      SetRel.IsTrans (S.rel a))
    (w : W) (hΓ : ∀ ψ ∈ Γ, S.ModelsKA w ψ) : S.ModelsKA w φ := by
  rcases h with ⟨Δ, hΔ, hd⟩
  have hΔmod : S.ModelsKA w (conjList Δ) :=
    (S.modelsKA_conjList w Δ).mpr fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ)
  exact (S.modelsKA_imp w _ _).mp (hd.sound_fh S hgen hup hka heq w) hΔmod

private def unitFHStructure (Ag : Type u) (At : Type v) :
    AwarenessStructure Ag At Unit (ImplicitAwarenessFormula Ag At) where
  rel _ := Set.univ
  val _ := Set.univ
  aware _ _ := Set.univ

/-- Falsum `⊥` is not a theorem of `LGATheorem hasA12 hasS5` for any `Ag` and `At`. -/
theorem not_lgaTheorem_bot (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) :
    ¬ LGATheorem hasA12 hasS5 (bot : ImplicitAwarenessFormula Ag At) := by
  intro hbot
  have hgen : (unitFHStructure Ag At).IsPropGenerated var atoms := by
    rw [AwarenessStructure.isPropGenerated_def]
    intro _ _ _
    simp [unitFHStructure]
  have hup : (unitFHStructure Ag At).UpwardAware := by
    rw [AwarenessStructure.upwardAware_def]
    intro _ _ _ _ _ _
    exact Set.mem_univ _
  have hka : hasA12 = true → (unitFHStructure Ag At).KnowsAwareness := by
    intro _
    rw [AwarenessStructure.knowsAwareness_def]
    intro _ _ _ _
    rfl
  have hmod := hbot.sound_fh (unitFHStructure Ag At) hgen hup hka
    (fun _ _ ↦ ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩) ()
  exact (unitFHStructure Ag At).modelsKA_bot () hmod

/-- The empty set of formulas is consistent in `LGAProvable hasA12 hasS5`. -/
theorem lgaConsistent_empty (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) :
    LGAConsistent hasA12 hasS5 (∅ : Set (ImplicitAwarenessFormula Ag At)) := by
  rintro ⟨Δ, hΔ, hd⟩
  have hnil : Δ = [] := List.eq_nil_iff_forall_not_mem.mpr hΔ
  subst hnil
  exact not_lgaTheorem_bot Ag At hasA12 hasS5
    (LGATheorem.mp hd (lga_taut fun _ _ _ ↦ by simp only [conjList_nil, propEval_top]))

private def growingAwarenessFH (Ag : Type u) (At : Type v) :
    AwarenessStructure Ag At Bool (ImplicitAwarenessFormula Ag At) where
  rel _ := {q : Bool × Bool | q.1 = false ∨ q.2 = true}
  val _ := Set.univ
  aware _ b := if b then Set.univ else {φ | φ.atoms = ∅}

/-- Unawareness introspection `A12` (`¬ A_a p → K_a ¬ A_a p`) is not derivable in
$\Lambda_{\mathrm{LGA}}^-$ (`hasA12 = false, hasS5 = false`). -/
theorem not_lgaTheorem_axA12_of_false {Ag : Type u} {At : Type v} (a : Ag) (p : At) :
    ¬ LGATheorem false false (((var p).aware a).neg.imp (((var p).aware a).neg.know a)) := by
  intro hthm
  let S := growingAwarenessFH Ag At
  have hgen : S.IsPropGenerated var atoms := by
    rw [S.isPropGenerated_def]
    intro _ b φ
    cases b
    · simp only [S, growingAwarenessFH, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        atoms_var]
      exact ⟨fun h q hq ↦ by rw [h] at hq; exact False.elim hq,
        fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
          Set.singleton_ne_empty q (h q hq)⟩
    · simp [S, growingAwarenessFH]
  have hup : S.UpwardAware := by
    rw [S.upwardAware_def]
    intro _ b₁ b₂ φ hb hφ
    cases b₁ <;> cases b₂
    · exact hφ
    · exact Set.mem_univ _
    · simp [S, growingAwarenessFH] at hb
    · exact Set.mem_univ _
  have hmod := hthm.sound_fh S hgen hup (fun hc ↦ False.elim (Bool.false_ne_true hc))
    (fun hc ↦ False.elim (Bool.false_ne_true hc)) false
  rw [S.modelsKA_imp, S.modelsKA_neg, S.modelsKA_know, S.modelsKA_aware] at hmod
  have hnot_false : (var p : ImplicitAwarenessFormula Ag At) ∉ S.aware a false := by
    simp [S, growingAwarenessFH]
  have hstep := hmod hnot_false true (Or.inl rfl)
  rw [S.modelsKA_neg, S.modelsKA_aware] at hstep
  exact hstep (by simp [S, growingAwarenessFH])

end LGASoundness

/-! ### Canonical FH Awareness Structure and Strong Completeness -/

section LGACompleteness

/-- Maximally consistent set of $\mathcal{L}^{KA}$-formulas for `LGAProvable hasA12 hasS5`. -/
@[ext]
structure LGAMCS (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) where
  /-- Underlying set of $\mathcal{L}^{KA}$-formulas. -/
  formulas : Set (ImplicitAwarenessFormula Ag At)
  /-- Syntactic consistency `formulas ⊬ ⊥`. -/
  consistent : LGAConsistent hasA12 hasS5 formulas
  /-- Negation completeness: `φ ∈ formulas ∨ ¬ φ ∈ formulas`. -/
  neg_or_mem : ∀ φ : ImplicitAwarenessFormula Ag At, φ ∈ formulas ∨ φ.neg ∈ formulas

namespace LGAMCS

variable {Ag : Type u} {At : Type v} {hasA12 hasS5 : Bool} (Γ : LGAMCS Ag At hasA12 hasS5)

/-- Maximally consistent sets are deductively closed under `LGAProvable`. -/
theorem mem_of_provable {φ : ImplicitAwarenessFormula Ag At}
    (hprov : LGAProvable hasA12 hasS5 Γ.formulas φ) : φ ∈ Γ.formulas := by
  rcases Γ.neg_or_mem φ with h | hneg
  · exact h
  · exfalso
    have ht : LGATheorem hasA12 hasS5 (φ.imp (φ.neg.imp bot)) :=
      lga_taut fun vA vK vAw ↦ by
        simp only [kaPropEval_imp, propEval_neg, kaPropEval_bot]
        cases φ.propEval vA vK vAw <;> rfl
    exact Γ.consistent (((LGAProvable.of_theorem ht).mp hprov).mp (LGAProvable.hyp hneg))

/-- Every theorem of `LGATheorem hasA12 hasS5` belongs to `Γ.formulas`. -/
theorem mem_of_theorem {φ : ImplicitAwarenessFormula Ag At}
    (hthm : LGATheorem hasA12 hasS5 φ) : φ ∈ Γ.formulas :=
  Γ.mem_of_provable (LGAProvable.of_theorem hthm)

/-- Membership of `¬ φ` in `Γ.formulas` is equivalent to `φ ∉ Γ.formulas`. -/
@[simp] theorem neg_mem_iff (φ : ImplicitAwarenessFormula Ag At) :
    φ.neg ∈ Γ.formulas ↔ φ ∉ Γ.formulas := by
  constructor
  · intro hneg hmem
    have ht : LGATheorem hasA12 hasS5 (φ.imp (φ.neg.imp bot)) :=
      lga_taut fun vA vK vAw ↦ by
        simp only [kaPropEval_imp, propEval_neg, kaPropEval_bot]
        cases φ.propEval vA vK vAw <;> rfl
    exact Γ.consistent
      (((LGAProvable.of_theorem ht).mp (LGAProvable.hyp hmem)).mp (LGAProvable.hyp hneg))
  · intro hnot
    exact (Γ.neg_or_mem φ).resolve_left hnot

/-- Verum `⊤` belongs to `Γ.formulas`. -/
@[simp] theorem top_mem : (top : ImplicitAwarenessFormula Ag At) ∈ Γ.formulas :=
  Γ.mem_of_theorem (lga_taut fun _ _ _ ↦ propEval_top _ _ _)

/-- Conjunction membership in `Γ.formulas`. -/
@[simp] theorem and_mem_iff (φ ψ : ImplicitAwarenessFormula Ag At) :
    (φ.and ψ) ∈ Γ.formulas ↔ φ ∈ Γ.formulas ∧ ψ ∈ Γ.formulas := by
  constructor
  · intro hand
    have h₁ : LGATheorem hasA12 hasS5 ((φ.and ψ).imp φ) :=
      lga_taut fun vA vK vAw ↦ by
        simp only [kaPropEval_imp, propEval_and]
        cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl
    have h₂ : LGATheorem hasA12 hasS5 ((φ.and ψ).imp ψ) :=
      lga_taut fun vA vK vAw ↦ by
        simp only [kaPropEval_imp, propEval_and]
        cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl
    exact ⟨Γ.mem_of_provable ((LGAProvable.of_theorem h₁).mp (LGAProvable.hyp hand)),
      Γ.mem_of_provable ((LGAProvable.of_theorem h₂).mp (LGAProvable.hyp hand))⟩
  · rintro ⟨h1, h2⟩
    have h₁₂ : LGATheorem hasA12 hasS5 (φ.imp (ψ.imp (φ.and ψ))) :=
      lga_taut fun vA vK vAw ↦ by
        simp only [kaPropEval_imp, propEval_and]
        cases φ.propEval vA vK vAw <;> cases ψ.propEval vA vK vAw <;> rfl
    exact Γ.mem_of_provable
      (((LGAProvable.of_theorem h₁₂).mp (LGAProvable.hyp h1)).mp (LGAProvable.hyp h2))

/-- Finite conjunction membership in `Γ.formulas`. -/
theorem conjList_mem_iff_forall (Δ : List (ImplicitAwarenessFormula Ag At)) :
    conjList Δ ∈ Γ.formulas ↔ ∀ ψ ∈ Δ, ψ ∈ Γ.formulas := by
  induction Δ with
  | nil => simp [Γ.top_mem]
  | cons ψ rest ih => simp [conjList_cons, Γ.and_mem_iff, ih]

end LGAMCS

private lemma exists_ka_mem_chain_of_list {α : Type*} (c : Set (Set α))
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : List α) (hΔ : ∀ x ∈ Δ, x ∈ ⋃₀ c) :
    ∃ s ∈ c, ∀ x ∈ Δ, x ∈ s := by
  induction Δ with
  | nil =>
      obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x rest ih =>
      obtain ⟨s₁, hs₁, hx⟩ := hΔ x (List.mem_cons_self ..)
      obtain ⟨s₂, hs₂, hrest⟩ := ih fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)
      rcases hc.total hs₁ hs₂ with h12 | h21
      · exact ⟨s₂, hs₂, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ h12 hx) (hrest y)⟩
      · exact ⟨s₁, hs₁, fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hx) (fun h ↦ h21 (hrest y h))⟩

/-- Lindenbaum extension lemma for `LGAProvable hasA12 hasS5`: every consistent set `Γ₀` of
$\mathcal{L}^{KA}$-formulas extends to a maximally consistent set. -/
theorem exists_lgaMCS_of_consistent {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ₀ : Set (ImplicitAwarenessFormula Ag At)) (hcon₀ : LGAConsistent hasA12 hasS5 Γ₀) :
    ∃ Γ : LGAMCS Ag At hasA12 hasS5, Γ₀ ⊆ Γ.formulas := by
  let S : Set (Set (ImplicitAwarenessFormula Ag At)) :=
    {Γ | LGAConsistent hasA12 hasS5 Γ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, fun ⟨Δ, hΔ, hd⟩ ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hΔs⟩ := exists_ka_mem_chain_of_list c hc hne Δ hΔ
    exact hcS hs ⟨Δ, hΔs, hd⟩
  obtain ⟨M, hΓ₀M, hMmax⟩ := zorn_subset_nonempty S hchain Γ₀ hcon₀
  refine ⟨⟨M, hMmax.prop, fun φ ↦ ?_⟩, hΓ₀M⟩
  by_cases hmem : φ ∈ M
  · exact Or.inl hmem
  · right
    have hincon : ¬ LGAConsistent hasA12 hasS5 (insert φ M) :=
      fun hcon ↦ hmem (hMmax.le_of_ge hcon (Set.subset_insert φ M) (Set.mem_insert φ M))
    rw [lgaConsistent_def, not_not, LGAProvable.deduction] at hincon
    have hcon_neg : LGAConsistent hasA12 hasS5 (insert φ.neg M) := by
      intro hbot
      rw [LGAProvable.deduction] at hbot
      have ht : LGATheorem hasA12 hasS5 ((φ.imp bot).imp ((φ.neg.imp bot).imp bot)) :=
        lga_taut fun vA vK vAw ↦ by
          simp only [kaPropEval_imp, propEval_neg, kaPropEval_bot]
          cases φ.propEval vA vK vAw <;> rfl
      exact hMmax.prop (((LGAProvable.of_theorem ht).mp hincon).mp hbot)
    exact hMmax.le_of_ge hcon_neg (Set.subset_insert φ.neg M) (Set.mem_insert φ.neg M)

instance instNonemptyLGAMCS {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool) :
    Nonempty (LGAMCS Ag At hasA12 hasS5) :=
  let ⟨Γ, _⟩ := exists_lgaMCS_of_consistent hasA12 hasS5 ∅ (lgaConsistent_empty Ag At hasA12 hasS5)
  ⟨Γ⟩

/-- Canonical Fagin–Halpern awareness structure for `LGAProvable hasA12 hasS5`. -/
def canonicalFHStructure (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) :
    AwarenessStructure Ag At (LGAMCS Ag At hasA12 hasS5)
      (ImplicitAwarenessFormula Ag At) where
  rel a := {p | ∀ φ : ImplicitAwarenessFormula Ag At, φ.know a ∈ p.1.formulas → φ ∈ p.2.formulas}
  val p := {w | var p ∈ w.formulas}
  aware a w := {φ | φ.aware a ∈ w.formulas}

/-- Accessibility characterization for `canonicalFHStructure`. -/
theorem canonicalFHStructure_rel (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool)
    (a : Ag) (w v : LGAMCS Ag At hasA12 hasS5) :
    (w, v) ∈ (canonicalFHStructure Ag At hasA12 hasS5).rel a ↔
      ∀ φ : ImplicitAwarenessFormula Ag At, φ.know a ∈ w.formulas → φ ∈ v.formulas := by rfl

/-- Atomic valuation characterization for `canonicalFHStructure`. -/
@[simp] theorem canonicalFHStructure_val (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool)
    (p : At) (w : LGAMCS Ag At hasA12 hasS5) :
    w ∈ (canonicalFHStructure Ag At hasA12 hasS5).val p ↔ var p ∈ w.formulas := by rfl

/-- Syntactic awareness characterization for `canonicalFHStructure`. -/
@[simp] theorem canonicalFHStructure_aware (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool)
    (a : Ag) (w : LGAMCS Ag At hasA12 hasS5) (φ : ImplicitAwarenessFormula Ag At) :
    φ ∈ (canonicalFHStructure Ag At hasA12 hasS5).aware a w ↔ φ.aware a ∈ w.formulas := by rfl

/-- `canonicalFHStructure` is propositionally generated for all `(hasA12, hasS5)`. -/
theorem canonicalFHStructure_isPropGenerated (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) :
    (canonicalFHStructure Ag At hasA12 hasS5).IsPropGenerated var atoms := by
  rw [AwarenessStructure.isPropGenerated_def]
  intro a w φ
  simp only [canonicalFHStructure_aware]
  have heq := lga_aware_iff_conjList_atoms (hasA12 := hasA12) (hasS5 := hasS5) a φ
  constructor
  · intro haw p hp
    have hconj := w.mem_of_provable
      ((LGAProvable.of_theorem (lga_iff_mp heq)).mp (LGAProvable.hyp haw))
    rw [w.conjList_mem_iff_forall] at hconj
    exact hconj _ (List.mem_map.mpr ⟨p, mem_atomList_iff.mpr hp, rfl⟩)
  · intro hall
    have hconj : conjList (φ.atomList.map fun p ↦ (var p).aware a) ∈ w.formulas := by
      rw [w.conjList_mem_iff_forall]
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨p, hp, rfl⟩
      exact hall p (mem_atomList_iff.mp hp)
    exact w.mem_of_provable
      ((LGAProvable.of_theorem (lga_iff_mpr heq)).mp (LGAProvable.hyp hconj))

/-- `canonicalFHStructure` satisfies upward awareness persistence for all `(hasA12, hasS5)`. -/
theorem canonicalFHStructure_upwardAware (Ag : Type u) (At : Type v) (hasA12 hasS5 : Bool) :
    (canonicalFHStructure Ag At hasA12 hasS5).UpwardAware := by
  rw [AwarenessStructure.upwardAware_def]
  intro a w v φ hwv haw
  exact hwv (φ.aware a)
    (w.mem_of_provable ((LGAProvable.of_theorem (LGATheorem.axA11 a φ)).mp (LGAProvable.hyp haw)))

/-- When `hasA12 = true`, `canonicalFHStructure` satisfies knowing awareness (`KnowsAwareness`). -/
theorem canonicalFHStructure_knowsAwareness (Ag : Type u) (At : Type v) (hasS5 : Bool) :
    (canonicalFHStructure Ag At true hasS5).KnowsAwareness := by
  rw [AwarenessStructure.knowsAwareness_def]
  intro a w v hwv
  have hup := (canonicalFHStructure Ag At true hasS5).upwardAware_def.mp
    (canonicalFHStructure_upwardAware Ag At true hasS5)
  ext φ
  constructor
  · intro haw
    exact hup a w v φ hwv haw
  · intro hawv
    by_contra haw
    have hneg : (φ.aware a).neg ∈ w.formulas := (w.neg_mem_iff _).mpr haw
    have hknow : (φ.aware a).neg.know a ∈ w.formulas :=
      w.mem_of_provable ((LGAProvable.of_theorem (LGATheorem.axA12 rfl a φ)).mp
        (LGAProvable.hyp hneg))
    exact ((v.neg_mem_iff _).mp (hwv _ hknow)) hawv

/-- When `hasA12 = true`, `canonicalFHStructure` is propositionally determined (`PP ∧ KA`). -/
theorem canonicalFHStructure_isPropDetermined (Ag : Type u) (At : Type v) (hasS5 : Bool) :
    (canonicalFHStructure Ag At true hasS5).IsPropDetermined var atoms := by
  rw [AwarenessStructure.isPropDetermined_def]
  exact ⟨canonicalFHStructure_isPropGenerated Ag At true hasS5,
    canonicalFHStructure_knowsAwareness Ag At hasS5⟩

/-- When `hasS5 = true`, every accessibility relation of `canonicalFHStructure` is an equivalence
relation. -/
theorem canonicalFHStructure_isEquiv (Ag : Type u) (At : Type v) (hasA12 : Bool) (a : Ag) :
    SetRel.IsRefl ((canonicalFHStructure Ag At hasA12 true).rel a) ∧
    SetRel.IsSymm ((canonicalFHStructure Ag At hasA12 true).rel a) ∧
    SetRel.IsTrans ((canonicalFHStructure Ag At hasA12 true).rel a) := by
  refine ⟨⟨fun w φ hφ ↦ w.mem_of_provable
    ((LGAProvable.of_theorem (LGATheorem.axT rfl a φ)).mp (LGAProvable.hyp hφ))⟩,
    ⟨fun w v hwv φ hφv ↦ ?_⟩,
    ⟨fun w v u hwv hvu φ hφw ↦ hvu φ (hwv (φ.know a) (w.mem_of_provable
      ((LGAProvable.of_theorem (LGATheorem.ax4 rfl a φ)).mp (LGAProvable.hyp hφw))))⟩⟩
  have hkw : φ.know a ∈ w.formulas := by
    by_contra hnot
    have hneg : (φ.know a).neg ∈ w.formulas := (w.neg_mem_iff _).mpr hnot
    have hkn : (φ.know a).neg.know a ∈ w.formulas :=
      w.mem_of_provable ((LGAProvable.of_theorem (LGATheorem.ax5 rfl a φ)).mp
        (LGAProvable.hyp hneg))
    exact ((v.neg_mem_iff _).mp (hwv _ hkn)) hφv
  exact w.mem_of_provable ((LGAProvable.of_theorem (LGATheorem.axT rfl a φ)).mp
    (LGAProvable.hyp hkw))

/-- Canonical Truth Lemma for `canonicalFHStructure Ag At hasA12 hasS5`. -/
theorem canonicalFHStructure_modelsKA_iff {Ag : Type u} {At : Type v}
    (hasA12 hasS5 : Bool) (w : LGAMCS Ag At hasA12 hasS5)
    (φ : ImplicitAwarenessFormula Ag At) :
    (canonicalFHStructure Ag At hasA12 hasS5).ModelsKA w φ ↔ φ ∈ w.formulas := by
  induction φ generalizing w with
  | top => simp [w.top_mem]
  | var p => rw [AwarenessStructure.modelsKA_var, canonicalFHStructure_val]
  | neg ψ ih =>
      rw [AwarenessStructure.modelsKA_neg, ih, w.neg_mem_iff]
  | and ψ χ ih₁ ih₂ =>
      rw [AwarenessStructure.modelsKA_and, ih₁, ih₂, w.and_mem_iff]
  | aware a ψ =>
      rw [AwarenessStructure.modelsKA_aware, canonicalFHStructure_aware]
  | know a ψ ih =>
      rw [AwarenessStructure.modelsKA_know]
      constructor
      · intro hall
        by_contra hnot
        have hcon : LGAConsistent hasA12 hasS5 (insert ψ.neg {χ | χ.know a ∈ w.formulas}) := by
          intro hbot
          have hbot' : LGAProvable hasA12 hasS5 (insert ψ.neg {χ | χ.know a ∈ w.formulas}) bot :=
            hbot
          rw [LGAProvable.deduction] at hbot'
          rcases hbot' with ⟨Δ, hΔ, hd⟩
          have himp : LGATheorem hasA12 hasS5 ((conjList Δ).imp ψ) :=
            lga_imp_trans hd (lga_taut fun vA vK vAw ↦ by
              simp only [kaPropEval_imp, propEval_neg, kaPropEval_bot]
              cases ψ.propEval vA vK vAw <;> rfl)
          have hrk := lga_nec_conjList a Δ ψ himp
          have hconj : conjList (Δ.map (know a)) ∈ w.formulas :=
            (w.conjList_mem_iff_forall _).mpr fun η hη ↦ by
              rcases List.mem_map.mp hη with ⟨χ, hχ, rfl⟩
              exact hΔ χ hχ
          exact hnot (w.mem_of_provable ((LGAProvable.of_theorem hrk).mp (LGAProvable.hyp hconj)))
        obtain ⟨v, hv⟩ := exists_lgaMCS_of_consistent hasA12 hasS5
          (insert ψ.neg {χ | χ.know a ∈ w.formulas}) hcon
        have hwv : (w, v) ∈ (canonicalFHStructure Ag At hasA12 hasS5).rel a :=
          fun χ hχ ↦ hv (Set.mem_insert_of_mem _ hχ)
        have hmod := hall v hwv
        rw [ih] at hmod
        exact (v.neg_mem_iff ψ).mp (hv (Set.mem_insert ψ.neg _)) hmod
      · intro hknow v hwv
        rw [ih]
        exact hwv ψ hknow

/-- Strong completeness of `LGAProvable hasA12 hasS5` over Fagin–Halpern awareness structures:
every consistent set `Γ` of $\mathcal{L}^{KA}$-formulas is simultaneously satisfied at a world of
`canonicalFHStructure Ag At hasA12 hasS5`. -/
theorem lgaProvable_complete_fh_strong {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (Γ : Set (ImplicitAwarenessFormula Ag At)) (hcon : LGAConsistent hasA12 hasS5 Γ) :
    ∃ w : LGAMCS Ag At hasA12 hasS5,
      ∀ φ ∈ Γ, (canonicalFHStructure Ag At hasA12 hasS5).ModelsKA w φ := by
  obtain ⟨w, hΓw⟩ := exists_lgaMCS_of_consistent hasA12 hasS5 Γ hcon
  exact ⟨w, fun φ hφ ↦ (canonicalFHStructure_modelsKA_iff hasA12 hasS5 w φ).mpr (hΓw hφ)⟩

/-- Weak completeness of `LGATheorem hasA12 hasS5` over the corresponding class of Fagin–Halpern
awareness structures. -/
theorem LGATheorem.complete_fh_weak {Ag : Type u} {At : Type v} (hasA12 hasS5 : Bool)
    (φ : ImplicitAwarenessFormula Ag At)
    (hvalid : ∀ {W : Type (max u v)} [Nonempty W],
      FHValidKAOn
        {S : AwarenessStructure Ag At W (ImplicitAwarenessFormula Ag At) |
          S.IsPropGenerated var atoms ∧ S.UpwardAware ∧
          (hasA12 = true → S.KnowsAwareness) ∧
          (hasS5 = true → ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
            SetRel.IsTrans (S.rel a))} φ) :
    LGATheorem hasA12 hasS5 φ := by
  by_contra hnot
  have hcon : LGAConsistent hasA12 hasS5 ({φ.neg} : Set (ImplicitAwarenessFormula Ag At)) := by
    intro hbot
    have hbot' : LGAProvable hasA12 hasS5 (insert φ.neg ∅) bot := by simpa using hbot
    rw [LGAProvable.deduction] at hbot'
    rcases hbot' with ⟨Δ, hΔ, hd⟩
    have hnil : Δ = [] := List.eq_nil_iff_forall_not_mem.mpr hΔ
    subst hnil
    have himp : LGATheorem hasA12 hasS5 φ :=
      LGATheorem.mp
        (lga_imp_trans
          (lga_taut fun vA vK vAw ↦ by
            simp only [conjList_nil, kaPropEval_imp, propEval_top]
            cases φ.propEval vA vK vAw <;> rfl)
          (lga_imp_trans hd (lga_taut fun vA vK vAw ↦ by
            simp only [kaPropEval_imp, propEval_neg, kaPropEval_bot]
            cases φ.propEval vA vK vAw <;> rfl)))
        (lga_taut fun _ _ _ ↦ propEval_top _ _ _)
    exact hnot himp
  obtain ⟨w, hw⟩ := lgaProvable_complete_fh_strong hasA12 hasS5 {φ.neg} hcon
  have hneg := hw φ.neg (Set.mem_singleton φ.neg)
  rw [AwarenessStructure.modelsKA_neg] at hneg
  have hS : canonicalFHStructure Ag At hasA12 hasS5 ∈
      {S : AwarenessStructure Ag At (LGAMCS Ag At hasA12 hasS5)
        (ImplicitAwarenessFormula Ag At) |
        S.IsPropGenerated var atoms ∧ S.UpwardAware ∧
        (hasA12 = true → S.KnowsAwareness) ∧
        (hasS5 = true → ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
          SetRel.IsTrans (S.rel a))} :=
    ⟨canonicalFHStructure_isPropGenerated Ag At hasA12 hasS5,
      canonicalFHStructure_upwardAware Ag At hasA12 hasS5,
      fun h12 ↦ h12 ▸ canonicalFHStructure_knowsAwareness Ag At hasS5,
      fun h5 ↦ h5 ▸ canonicalFHStructure_isEquiv Ag At hasA12⟩
  exact hneg ((fhValidKAOn_def _ φ).mp hvalid _ hS w)

end LGACompleteness

end EpistemicAwareness
