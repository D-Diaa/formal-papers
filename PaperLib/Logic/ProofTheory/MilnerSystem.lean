module

public import PaperLib.Logic.ProofTheory.CoinductiveEquationalSystem
public import PaperLib.Computability.Automata.AntimirovChart
import PaperLib.Computability.Automata.StarExprBisim

/-!
# Milner's Equational Proof System for Regular Expressions

Formalizes Milner's equational proof system `milnerSystem` (`Mil = Mil^- + RSP*`) and its
fixed-point-free subsystem `milnerMinSystem` (`Mil^-`) over `RegularExpression A` inside the
abstract equational calculus framework of `PaperLib.ProofTheory.EquationalSystem`, together with
one-hole regular-expression contexts, derivability helpers, and soundness for process-semantics
bisimilarity `PaperLib.RegularExpression.ProcSemEq`, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProofTheory.EquationalSystem.IsCompleteFor`: completeness of an equational proof
  calculus for a binary relation.
- `PaperLib.ProofTheory.EquationalSystem.RegularContext`,
  `PaperLib.ProofTheory.EquationalSystem.RegularContext.plug`:
  one-hole regular-expression contexts and context plugging.
- `PaperLib.ProofTheory.EquationalSystem.regularReflRule`,
  `PaperLib.ProofTheory.EquationalSystem.regularSymmRule`,
  `PaperLib.ProofTheory.EquationalSystem.regularTransRule`,
  `PaperLib.ProofTheory.EquationalSystem.regularCxtRule`,
  `PaperLib.ProofTheory.EquationalSystem.regularEqLogicRules`: equational-logic inference rules over
  `RegularExpression A`.
- `PaperLib.ProofTheory.EquationalSystem.milnerMinAxioms`,
  `PaperLib.ProofTheory.EquationalSystem.milnerMinSystem`:
  Milner's eleven axiom schemes and the base equational proof system `Mil^-`.
- `PaperLib.ProofTheory.EquationalSystem.rspStarRule`,
  `PaperLib.ProofTheory.EquationalSystem.milnerSystem`: the guarded unique-fixed-point rule
  `RSP*` and Milner's full proof system `Mil = Mil^- + RSP*`.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.milnerMinSystem_isSubsystem_milnerSystem`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerMinSystem_cxt`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerSystem_rspStar`:
  subsystem embedding, context congruence, and `RSP*` derivability helpers.
- `PaperLib.ProofTheory.EquationalSystem.milnerMinSystem_isSoundFor_procSemEq`,
  `PaperLib.ProofTheory.EquationalSystem.milnerSystem_isSoundFor_procSemEq`: soundness of `Mil^-`
  and `Mil` with respect to process-semantics bisimilarity
  `PaperLib.RegularExpression.ProcSemEq`.

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Clemens Grabmayer, *Milner's Proof System for Regular Expressions Modulo Bisimilarity is Complete
  (Crystallization: Near-Collapsing Process Graph Interpretations of Regular Expressions)*,
  Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS '22), ACM,
  2022, DOI `10.1145/3531130.3532430`.
-/

public section

namespace PaperLib

universe u

namespace ProofTheory.EquationalSystem

section Completeness

/-- An equational proof calculus `S` is complete for a binary relation `Q` if every `Q`-related
pair is derivable in `S`. -/
def IsCompleteFor {E : Type u} (S : EquationalCalculus E) (Q : E → E → Prop) : Prop :=
  ∀ e₁ e₂ : E, Q e₁ e₂ → Derivable S e₁ e₂

lemma isCompleteFor_def {E : Type u} (S : EquationalCalculus E) (Q : E → E → Prop) :
    IsCompleteFor S Q = ∀ e₁ e₂ : E, Q e₁ e₂ → Derivable S e₁ e₂ := by rfl

lemma isCompleteFor_iff {E : Type u} {S : EquationalCalculus E} {Q : E → E → Prop} :
    IsCompleteFor S Q ↔ ∀ e₁ e₂ : E, Q e₁ e₂ → Derivable S e₁ e₂ :=
  Iff.rfl

end Completeness

section RegularContexts

/-- One-hole syntactic contexts over `RegularExpression A`, used to formulate the congruence
inference rule of equational logic. -/
inductive RegularContext (A : Type u) : Type u
  | hole : RegularContext A
  | plusLeft (c : RegularContext A) (e : _root_.RegularExpression A) : RegularContext A
  | plusRight (e : _root_.RegularExpression A) (c : RegularContext A) : RegularContext A
  | compLeft (c : RegularContext A) (e : _root_.RegularExpression A) : RegularContext A
  | compRight (e : _root_.RegularExpression A) (c : RegularContext A) : RegularContext A
  | star (c : RegularContext A) : RegularContext A

/-- Plugging a regular expression `x` into the unique hole of a context `c`. -/
@[expose] def RegularContext.plug {A : Type u} :
    RegularContext A → _root_.RegularExpression A → _root_.RegularExpression A
  | .hole, x => x
  | .plusLeft c e, x => c.plug x + e
  | .plusRight e c, x => e + c.plug x
  | .compLeft c e, x => c.plug x * e
  | .compRight e c, x => e * c.plug x
  | .star c, x => .star (c.plug x)

lemma regularContext_plug_def {A : Type u} (c : RegularContext A)
    (x : _root_.RegularExpression A) :
    c.plug x =
      match c with
      | .hole => x
      | .plusLeft c' e => c'.plug x + e
      | .plusRight e c' => e + c'.plug x
      | .compLeft c' e => c'.plug x * e
      | .compRight e c' => e * c'.plug x
      | .star c' => .star (c'.plug x) := by
  cases c <;> rfl

@[simp] lemma RegularContext.plug_hole {A : Type u} (x : _root_.RegularExpression A) :
    (RegularContext.hole : RegularContext A).plug x = x := by rfl

@[simp] lemma RegularContext.plug_plusLeft {A : Type u}
    (c : RegularContext A) (e x : _root_.RegularExpression A) :
    (RegularContext.plusLeft c e).plug x = c.plug x + e := by rfl

@[simp] lemma RegularContext.plug_plusRight {A : Type u}
    (e : _root_.RegularExpression A) (c : RegularContext A) (x : _root_.RegularExpression A) :
    (RegularContext.plusRight e c).plug x = e + c.plug x := by rfl

@[simp] lemma RegularContext.plug_compLeft {A : Type u}
    (c : RegularContext A) (e x : _root_.RegularExpression A) :
    (RegularContext.compLeft c e).plug x = c.plug x * e := by rfl

@[simp] lemma RegularContext.plug_compRight {A : Type u}
    (e : _root_.RegularExpression A) (c : RegularContext A) (x : _root_.RegularExpression A) :
    (RegularContext.compRight e c).plug x = e * c.plug x := by rfl

@[simp] lemma RegularContext.plug_star {A : Type u}
    (c : RegularContext A) (x : _root_.RegularExpression A) :
    (RegularContext.star c).plug x = .star (c.plug x) := by rfl

end RegularContexts

section RulesAndSystems

/-- The `0`-premise reflexivity rule of equational logic over `RegularExpression A`. -/
def regularReflRule (A : Type u) : Rule (_root_.RegularExpression A) 0 :=
  fun _ concl ↦ ∃ e : _root_.RegularExpression A, concl = (e, e)

lemma regularReflRule_def (A : Type u) :
    regularReflRule A = fun _ concl ↦ ∃ e : _root_.RegularExpression A, concl = (e, e) := by rfl

lemma regularReflRule_iff {A : Type u}
    (prems : Fin 0 → _root_.RegularExpression A × _root_.RegularExpression A)
    (concl : _root_.RegularExpression A × _root_.RegularExpression A) :
    regularReflRule A prems concl ↔ ∃ e : _root_.RegularExpression A, concl = (e, e) :=
  Iff.rfl

/-- The `1`-premise symmetry rule of equational logic over `RegularExpression A`. -/
def regularSymmRule (A : Type u) : Rule (_root_.RegularExpression A) 1 :=
  fun prems concl ↦ ∃ e₁ e₂ : _root_.RegularExpression A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁)

lemma regularSymmRule_def (A : Type u) :
    regularSymmRule A =
      fun prems concl ↦
        ∃ e₁ e₂ : _root_.RegularExpression A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁) := by
  rfl

lemma regularSymmRule_iff {A : Type u}
    (prems : Fin 1 → _root_.RegularExpression A × _root_.RegularExpression A)
    (concl : _root_.RegularExpression A × _root_.RegularExpression A) :
    regularSymmRule A prems concl ↔
      ∃ e₁ e₂ : _root_.RegularExpression A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁) :=
  Iff.rfl

/-- The `2`-premise transitivity rule of equational logic over `RegularExpression A`. -/
def regularTransRule (A : Type u) : Rule (_root_.RegularExpression A) 2 :=
  fun prems concl ↦
    ∃ e₁ e₂ e₃ : _root_.RegularExpression A,
      prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃)

lemma regularTransRule_def (A : Type u) :
    regularTransRule A =
      fun prems concl ↦
        ∃ e₁ e₂ e₃ : _root_.RegularExpression A,
          prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃) := by rfl

lemma regularTransRule_iff {A : Type u}
    (prems : Fin 2 → _root_.RegularExpression A × _root_.RegularExpression A)
    (concl : _root_.RegularExpression A × _root_.RegularExpression A) :
    regularTransRule A prems concl ↔
      ∃ e₁ e₂ e₃ : _root_.RegularExpression A,
        prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃) :=
  Iff.rfl

/-- The `1`-premise context congruence rule of equational logic over `RegularExpression A`. -/
def regularCxtRule (A : Type u) : Rule (_root_.RegularExpression A) 1 :=
  fun prems concl ↦
    ∃ (c : RegularContext A) (e₁ e₂ : _root_.RegularExpression A),
      prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂)

lemma regularCxtRule_def (A : Type u) :
    regularCxtRule A =
      fun prems concl ↦
        ∃ (c : RegularContext A) (e₁ e₂ : _root_.RegularExpression A),
          prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂) := by rfl

lemma regularCxtRule_iff {A : Type u}
    (prems : Fin 1 → _root_.RegularExpression A × _root_.RegularExpression A)
    (concl : _root_.RegularExpression A × _root_.RegularExpression A) :
    regularCxtRule A prems concl ↔
      ∃ (c : RegularContext A) (e₁ e₂ : _root_.RegularExpression A),
        prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂) :=
  Iff.rfl

/-- The standard equational-logic inference rules (reflexivity, symmetry, transitivity, and
context congruence) over `RegularExpression A`. -/
def regularEqLogicRules (A : Type u) : Set ((n : ℕ) × Rule (_root_.RegularExpression A) n) :=
  { ⟨0, regularReflRule A⟩, ⟨1, regularSymmRule A⟩,
    ⟨2, regularTransRule A⟩, ⟨1, regularCxtRule A⟩ }

lemma regularEqLogicRules_def (A : Type u) :
    regularEqLogicRules A =
      { ⟨0, regularReflRule A⟩, ⟨1, regularSymmRule A⟩,
        ⟨2, regularTransRule A⟩, ⟨1, regularCxtRule A⟩ } := by rfl

@[simp] lemma mem_regularEqLogicRules_iff {A : Type u}
    (r : (n : ℕ) × Rule (_root_.RegularExpression A) n) :
    r ∈ regularEqLogicRules A ↔
      r = ⟨0, regularReflRule A⟩ ∨ r = ⟨1, regularSymmRule A⟩ ∨
      r = ⟨2, regularTransRule A⟩ ∨ r = ⟨1, regularCxtRule A⟩ := by
  simp [regularEqLogicRules_def]

/-- Milner's eleven equational axiom schemes `A1`–`A11` for regular expressions modulo
bisimilarity. -/
def milnerMinAxioms (A : Type u) :
    Set (_root_.RegularExpression A × _root_.RegularExpression A) :=
  { φ |
    (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) + e₃, e₁ + (e₂ + e₃))) ∨
    (∃ e : _root_.RegularExpression A, φ = (e + 0, e)) ∨
    (∃ e₁ e₂ : _root_.RegularExpression A, φ = (e₁ + e₂, e₂ + e₁)) ∨
    (∃ e : _root_.RegularExpression A, φ = (e + e, e)) ∨
    (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ * e₂) * e₃, e₁ * (e₂ * e₃))) ∨
    (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) * e₃, e₁ * e₃ + e₂ * e₃)) ∨
    (∃ e : _root_.RegularExpression A, φ = (1 * e, e)) ∨
    (∃ e : _root_.RegularExpression A, φ = (e * 1, e)) ∨
    (∃ e : _root_.RegularExpression A, φ = (0 * e, 0)) ∨
    (∃ e : _root_.RegularExpression A, φ = (.star e, 1 + e * .star e)) ∨
    (∃ e : _root_.RegularExpression A, φ = (.star e, .star (1 + e))) }

lemma milnerMinAxioms_def (A : Type u) :
    milnerMinAxioms A =
      { φ |
        (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) + e₃, e₁ + (e₂ + e₃))) ∨
        (∃ e : _root_.RegularExpression A, φ = (e + 0, e)) ∨
        (∃ e₁ e₂ : _root_.RegularExpression A, φ = (e₁ + e₂, e₂ + e₁)) ∨
        (∃ e : _root_.RegularExpression A, φ = (e + e, e)) ∨
        (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ * e₂) * e₃, e₁ * (e₂ * e₃))) ∨
        (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) * e₃, e₁ * e₃ + e₂ * e₃)) ∨
        (∃ e : _root_.RegularExpression A, φ = (1 * e, e)) ∨
        (∃ e : _root_.RegularExpression A, φ = (e * 1, e)) ∨
        (∃ e : _root_.RegularExpression A, φ = (0 * e, 0)) ∨
        (∃ e : _root_.RegularExpression A, φ = (.star e, 1 + e * .star e)) ∨
        (∃ e : _root_.RegularExpression A, φ = (.star e, .star (1 + e))) } := by rfl

lemma mem_milnerMinAxioms_iff {A : Type u}
    (φ : _root_.RegularExpression A × _root_.RegularExpression A) :
    φ ∈ milnerMinAxioms A ↔
      (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) + e₃, e₁ + (e₂ + e₃))) ∨
      (∃ e : _root_.RegularExpression A, φ = (e + 0, e)) ∨
      (∃ e₁ e₂ : _root_.RegularExpression A, φ = (e₁ + e₂, e₂ + e₁)) ∨
      (∃ e : _root_.RegularExpression A, φ = (e + e, e)) ∨
      (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ * e₂) * e₃, e₁ * (e₂ * e₃))) ∨
      (∃ e₁ e₂ e₃ : _root_.RegularExpression A, φ = ((e₁ + e₂) * e₃, e₁ * e₃ + e₂ * e₃)) ∨
      (∃ e : _root_.RegularExpression A, φ = (1 * e, e)) ∨
      (∃ e : _root_.RegularExpression A, φ = (e * 1, e)) ∨
      (∃ e : _root_.RegularExpression A, φ = (0 * e, 0)) ∨
      (∃ e : _root_.RegularExpression A, φ = (.star e, 1 + e * .star e)) ∨
      (∃ e : _root_.RegularExpression A, φ = (.star e, .star (1 + e))) :=
  Iff.rfl

/-- Milner's fixed-point-free equational proof system `Mil^-` over `RegularExpression A`,
consisting of the eleven axiom schemes `milnerMinAxioms` and equational logic
`regularEqLogicRules`. -/
def milnerMinSystem (A : Type u) : EquationalCalculus (_root_.RegularExpression A) :=
  ⟨milnerMinAxioms A, regularEqLogicRules A⟩

lemma milnerMinSystem_def (A : Type u) :
    milnerMinSystem A = ⟨milnerMinAxioms A, regularEqLogicRules A⟩ := by rfl

@[simp] lemma milnerMinSystem_axioms (A : Type u) :
    (milnerMinSystem A).axioms = milnerMinAxioms A := by rfl

@[simp] lemma milnerMinSystem_rules (A : Type u) :
    (milnerMinSystem A).rules = regularEqLogicRules A := by rfl

/-- Milner's guarded unique-fixed-point rule `RSP*`: from `e = b * e + c` with non-terminating
`b`, infer `e = b* * c`. -/
def rspStarRule (A : Type u) : Rule (_root_.RegularExpression A) 1 :=
  fun prems concl ↦
    ∃ e b c : _root_.RegularExpression A,
      ¬ RegularExpression.ExprTerminates b ∧
      prems 0 = (e, b * e + c) ∧
      concl = (e, .star b * c)

lemma rspStarRule_def (A : Type u) :
    rspStarRule A =
      fun prems concl ↦
        ∃ e b c : _root_.RegularExpression A,
          ¬ RegularExpression.ExprTerminates b ∧
          prems 0 = (e, b * e + c) ∧
          concl = (e, .star b * c) := by rfl

lemma rspStarRule_iff {A : Type u}
    (prems : Fin 1 → _root_.RegularExpression A × _root_.RegularExpression A)
    (concl : _root_.RegularExpression A × _root_.RegularExpression A) :
    rspStarRule A prems concl ↔
      ∃ e b c : _root_.RegularExpression A,
        ¬ RegularExpression.ExprTerminates b ∧
        prems 0 = (e, b * e + c) ∧
        concl = (e, .star b * c) :=
  Iff.rfl

/-- Milner's equational proof system `Mil = Mil^- + RSP*` for regular expressions modulo
process-semantics bisimilarity. -/
def milnerSystem (A : Type u) : EquationalCalculus (_root_.RegularExpression A) :=
  (milnerMinSystem A).addRule (rspStarRule A)

lemma milnerSystem_def (A : Type u) :
    milnerSystem A = (milnerMinSystem A).addRule (rspStarRule A) := by rfl

@[simp] lemma milnerSystem_axioms (A : Type u) :
    (milnerSystem A).axioms = milnerMinAxioms A := by rfl

@[simp] lemma milnerSystem_rules (A : Type u) :
    (milnerSystem A).rules = insert ⟨1, rspStarRule A⟩ (regularEqLogicRules A) := by rfl

/-- `Mil^-` is a subsystem of `Mil`. -/
lemma milnerMinSystem_isSubsystem_milnerSystem (A : Type u) :
    IsSubsystem (milnerMinSystem A) (milnerSystem A) :=
  isSubsystem_addRule (milnerMinSystem A) (rspStarRule A)

end RulesAndSystems

section DerivabilityHelpers

private lemma derivable_refl_of_rules {A : Type u}
    {S : EquationalCalculus (_root_.RegularExpression A)}
    (hR : ⟨0, regularReflRule A⟩ ∈ S.rules) (e : _root_.RegularExpression A) :
    Derivable S e e :=
  Derivable.rule hR (prems := Fin.elim0) ⟨e, rfl⟩ (fun i ↦ Fin.elim0 i)

private lemma derivable_symm_of_rules {A : Type u}
    {S : EquationalCalculus (_root_.RegularExpression A)}
    (hR : ⟨1, regularSymmRule A⟩ ∈ S.rules) {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable S e₁ e₂) : Derivable S e₂ e₁ :=
  Derivable.rule hR (prems := fun _ ↦ (e₁, e₂)) ⟨e₁, e₂, rfl, rfl⟩ (fun _ ↦ h)

private lemma derivable_trans_of_rules {A : Type u}
    {S : EquationalCalculus (_root_.RegularExpression A)}
    (hR : ⟨2, regularTransRule A⟩ ∈ S.rules) {e₁ e₂ e₃ : _root_.RegularExpression A}
    (h₁ : Derivable S e₁ e₂) (h₂ : Derivable S e₂ e₃) : Derivable S e₁ e₃ :=
  Derivable.rule hR (prems := ![((e₁, e₂)), ((e₂, e₃))])
    ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma derivable_cxt_of_rules {A : Type u}
    {S : EquationalCalculus (_root_.RegularExpression A)}
    (hR : ⟨1, regularCxtRule A⟩ ∈ S.rules) (c : RegularContext A)
    {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable S e₁ e₂) : Derivable S (c.plug e₁) (c.plug e₂) :=
  Derivable.rule hR (prems := fun _ ↦ (e₁, e₂)) ⟨c, e₁, e₂, rfl, rfl⟩ (fun _ ↦ h)

/-- Reflexivity is derivable in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_refl {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) e e :=
  derivable_refl_of_rules (by simp) e

/-- Symmetry is derivable in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_symm {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerMinSystem A) e₁ e₂) : Derivable (milnerMinSystem A) e₂ e₁ :=
  derivable_symm_of_rules (by simp) h

/-- Transitivity is derivable in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_trans {A : Type u} {e₁ e₂ e₃ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerMinSystem A) e₁ e₂) (h₂ : Derivable (milnerMinSystem A) e₂ e₃) :
    Derivable (milnerMinSystem A) e₁ e₃ :=
  derivable_trans_of_rules (by simp) h₁ h₂

/-- Context congruence is derivable in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_cxt {A : Type u} (c : RegularContext A)
    {e₁ e₂ : _root_.RegularExpression A} (h : Derivable (milnerMinSystem A) e₁ e₂) :
    Derivable (milnerMinSystem A) (c.plug e₁) (c.plug e₂) :=
  derivable_cxt_of_rules (by simp) c h

/-- Left-congruence of `+` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_add_left {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerMinSystem A) e₁ e₂) (f : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (e₁ + f) (e₂ + f) :=
  derivable_milnerMinSystem_cxt (.plusLeft .hole f) h

/-- Right-congruence of `+` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_add_right {A : Type u} (f : _root_.RegularExpression A)
    {e₁ e₂ : _root_.RegularExpression A} (h : Derivable (milnerMinSystem A) e₁ e₂) :
    Derivable (milnerMinSystem A) (f + e₁) (f + e₂) :=
  derivable_milnerMinSystem_cxt (.plusRight f .hole) h

/-- Congruence of `+` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_add {A : Type u} {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerMinSystem A) e₁ e₂) (h₂ : Derivable (milnerMinSystem A) f₁ f₂) :
    Derivable (milnerMinSystem A) (e₁ + f₁) (e₂ + f₂) :=
  derivable_milnerMinSystem_trans
    (derivable_milnerMinSystem_add_left h₁ f₁)
    (derivable_milnerMinSystem_add_right e₂ h₂)

/-- Left-congruence of `*` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_mul_left {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerMinSystem A) e₁ e₂) (f : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (e₁ * f) (e₂ * f) :=
  derivable_milnerMinSystem_cxt (.compLeft .hole f) h

/-- Right-congruence of `*` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_mul_right {A : Type u} (f : _root_.RegularExpression A)
    {e₁ e₂ : _root_.RegularExpression A} (h : Derivable (milnerMinSystem A) e₁ e₂) :
    Derivable (milnerMinSystem A) (f * e₁) (f * e₂) :=
  derivable_milnerMinSystem_cxt (.compRight f .hole) h

/-- Congruence of `*` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_mul {A : Type u} {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerMinSystem A) e₁ e₂) (h₂ : Derivable (milnerMinSystem A) f₁ f₂) :
    Derivable (milnerMinSystem A) (e₁ * f₁) (e₂ * f₂) :=
  derivable_milnerMinSystem_trans
    (derivable_milnerMinSystem_mul_left h₁ f₁)
    (derivable_milnerMinSystem_mul_right e₂ h₂)

/-- Congruence of `.star` in `milnerMinSystem A`. -/
lemma derivable_milnerMinSystem_star {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerMinSystem A) e₁ e₂) :
    Derivable (milnerMinSystem A) (.star e₁) (.star e₂) :=
  derivable_milnerMinSystem_cxt (.star .hole) h

/-- Every equation derivable in `milnerMinSystem A` is derivable in `milnerSystem A`. -/
lemma derivable_milnerSystem_of_milnerMinSystem {A : Type u}
    {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerMinSystem A) e₁ e₂) : Derivable (milnerSystem A) e₁ e₂ :=
  h.lift_subsystem (milnerMinSystem_isSubsystem_milnerSystem A)

/-- Reflexivity is derivable in `milnerSystem A`. -/
lemma derivable_milnerSystem_refl {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerSystem A) e e :=
  derivable_refl_of_rules (by simp) e

/-- Symmetry is derivable in `milnerSystem A`. -/
lemma derivable_milnerSystem_symm {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerSystem A) e₁ e₂) : Derivable (milnerSystem A) e₂ e₁ :=
  derivable_symm_of_rules (by simp) h

/-- Transitivity is derivable in `milnerSystem A`. -/
lemma derivable_milnerSystem_trans {A : Type u} {e₁ e₂ e₃ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerSystem A) e₁ e₂) (h₂ : Derivable (milnerSystem A) e₂ e₃) :
    Derivable (milnerSystem A) e₁ e₃ :=
  derivable_trans_of_rules (by simp) h₁ h₂

/-- Context congruence is derivable in `milnerSystem A`. -/
lemma derivable_milnerSystem_cxt {A : Type u} (c : RegularContext A)
    {e₁ e₂ : _root_.RegularExpression A} (h : Derivable (milnerSystem A) e₁ e₂) :
    Derivable (milnerSystem A) (c.plug e₁) (c.plug e₂) :=
  derivable_cxt_of_rules (by simp) c h

/-- Congruence of `+` in `milnerSystem A`. -/
lemma derivable_milnerSystem_add {A : Type u} {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerSystem A) e₁ e₂) (h₂ : Derivable (milnerSystem A) f₁ f₂) :
    Derivable (milnerSystem A) (e₁ + f₁) (e₂ + f₂) :=
  derivable_milnerSystem_trans
    (derivable_milnerSystem_cxt (.plusLeft .hole f₁) h₁)
    (derivable_milnerSystem_cxt (.plusRight e₂ .hole) h₂)

/-- Congruence of `*` in `milnerSystem A`. -/
lemma derivable_milnerSystem_mul {A : Type u} {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : Derivable (milnerSystem A) e₁ e₂) (h₂ : Derivable (milnerSystem A) f₁ f₂) :
    Derivable (milnerSystem A) (e₁ * f₁) (e₂ * f₂) :=
  derivable_milnerSystem_trans
    (derivable_milnerSystem_cxt (.compLeft .hole f₁) h₁)
    (derivable_milnerSystem_cxt (.compRight e₂ .hole) h₂)

/-- Congruence of `.star` in `milnerSystem A`. -/
lemma derivable_milnerSystem_star {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : Derivable (milnerSystem A) e₁ e₂) :
    Derivable (milnerSystem A) (.star e₁) (.star e₂) :=
  derivable_milnerSystem_cxt (.star .hole) h

/-- Applying the guarded fixed-point rule `RSP*` in `milnerSystem A`. -/
lemma derivable_milnerSystem_rspStar {A : Type u} {e b c : _root_.RegularExpression A}
    (hnb : ¬ RegularExpression.ExprTerminates b)
    (h : Derivable (milnerSystem A) e (b * e + c)) :
    Derivable (milnerSystem A) e (.star b * c) :=
  Derivable.rule (R := rspStarRule A) (by simp)
    (prems := fun _ ↦ (e, b * e + c)) ⟨e, b, c, hnb, rfl, rfl⟩ (fun _ ↦ h)

end DerivabilityHelpers

section Soundness

private lemma procSemEq_plug {A : Type u} (c : RegularContext A)
    {e₁ e₂ : _root_.RegularExpression A}
    (h : RegularExpression.ProcSemEq e₁ e₂) :
    RegularExpression.ProcSemEq (c.plug e₁) (c.plug e₂) := by
  induction c with
  | hole => exact h
  | plusLeft c e ih => exact ih.add (RegularExpression.ProcSemEq.refl e)
  | plusRight e c ih => exact (RegularExpression.ProcSemEq.refl e).add ih
  | compLeft c e ih => exact ih.mul (RegularExpression.ProcSemEq.refl e)
  | compRight e c ih => exact (RegularExpression.ProcSemEq.refl e).mul ih
  | star c ih => exact ih.star

private lemma procSemEq_of_mem_milnerMinAxioms {A : Type u}
    {φ : _root_.RegularExpression A × _root_.RegularExpression A} (hφ : φ ∈ milnerMinAxioms A) :
    RegularExpression.ProcSemEq φ.1 φ.2 := by
  rcases hφ with
    ⟨e₁, e₂, e₃, rfl⟩ | ⟨e, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e, rfl⟩ |
    ⟨e₁, e₂, e₃, rfl⟩ | ⟨e₁, e₂, e₃, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ |
    ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact RegularExpression.procSemEq_add_assoc e₁ e₂ e₃
  · exact RegularExpression.procSemEq_add_zero e
  · exact RegularExpression.procSemEq_add_comm e₁ e₂
  · exact RegularExpression.procSemEq_add_idem e
  · exact RegularExpression.procSemEq_mul_assoc e₁ e₂ e₃
  · exact RegularExpression.procSemEq_add_mul e₁ e₂ e₃
  · exact RegularExpression.procSemEq_one_mul e
  · exact RegularExpression.procSemEq_mul_one e
  · exact RegularExpression.procSemEq_zero_mul e
  · exact RegularExpression.procSemEq_star_unfold e
  · exact RegularExpression.procSemEq_star_one_add e

private lemma procSemEq_of_mem_regularEqLogicRules {A : Type u}
    {r : (n : ℕ) × Rule (_root_.RegularExpression A) n} (hr : r ∈ regularEqLogicRules A)
    {prems : Fin r.1 → _root_.RegularExpression A × _root_.RegularExpression A}
    {concl : _root_.RegularExpression A × _root_.RegularExpression A}
    (hrule : r.2 prems concl)
    (hprems : ∀ i : Fin r.1, RegularExpression.ProcSemEq (prems i).1 (prems i).2) :
    RegularExpression.ProcSemEq concl.1 concl.2 := by
  rcases (mem_regularEqLogicRules_iff r).1 hr with rfl | rfl | rfl | rfl
  · rcases hrule with ⟨e, rfl⟩
    exact RegularExpression.ProcSemEq.refl e
  · rcases hrule with ⟨e₁, e₂, hp, rfl⟩
    have h0 := hprems 0
    rw [hp] at h0
    exact h0.symm
  · rcases hrule with ⟨e₁, e₂, e₃, hp0, hp1, rfl⟩
    have h0 := hprems 0
    have h1 := hprems 1
    rw [hp0] at h0
    rw [hp1] at h1
    exact h0.trans h1
  · rcases hrule with ⟨c, e₁, e₂, hp, rfl⟩
    have h0 := hprems 0
    rw [hp] at h0
    exact procSemEq_plug c h0

/-- Milner's fixed-point-free system `Mil^-` is sound for process-semantics bisimilarity
`PaperLib.RegularExpression.ProcSemEq`. -/
theorem milnerMinSystem_isSoundFor_procSemEq (A : Type u) :
    IsSoundFor (milnerMinSystem A) (RegularExpression.ProcSemEq (A := A)) := by
  refine isSoundFor_of_axioms_rules ?_ ?_
  · intro φ hφ
    exact procSemEq_of_mem_milnerMinAxioms hφ
  · intro r hr prems concl hrule hprems
    exact procSemEq_of_mem_regularEqLogicRules hr hrule hprems

/-- Milner's proof system `Mil = Mil^- + RSP*` is sound for process-semantics bisimilarity
`PaperLib.RegularExpression.ProcSemEq`. -/
theorem milnerSystem_isSoundFor_procSemEq (A : Type u) :
    IsSoundFor (milnerSystem A) (RegularExpression.ProcSemEq (A := A)) := by
  refine isSoundFor_of_axioms_rules ?_ ?_
  · intro φ hφ
    exact procSemEq_of_mem_milnerMinAxioms hφ
  · intro r hr prems concl hrule hprems
    rcases Set.mem_insert_iff.1 hr with rfl | hr'
    · rcases hrule with ⟨e, b, c, hnb, hp, rfl⟩
      have h0 := hprems 0
      rw [hp] at h0
      exact RegularExpression.procSemEq_rspStar hnb h0
    · exact procSemEq_of_mem_regularEqLogicRules hr' hrule hprems

end Soundness

end ProofTheory.EquationalSystem

end PaperLib

end
