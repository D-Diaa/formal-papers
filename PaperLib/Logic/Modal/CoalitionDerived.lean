module

public import PaperLib.Logic.Modal.CoalitionSyntax

/-!
# Derived Connectives, Polarity, Signature Pushforward, and Guardedness for Coalition Logic

This module builds the syntactic derived layer of three-valued coalition modal fixedpoint logic
over `CoalitionLogic.Formula`:

- Polarity-indexed positivity (`IsPolarPositive`, `IsPositive`, `IsNegative`), recursive fixedpoint
  positivity (`AllMuPositive`), and quorum-guarded spatial syntax (`IsQuorumGuarded`).
- Pushforward `Formula.map` along arity-preserving signature homomorphisms `Signature.Hom`,
  commuting with free-variable renaming and capture-avoiding substitutions.
- Derived propositional connectives (`tvF`, `tvT`, `neq`, `conj`, `modF`, `modB`, `modTB`, `modTF`,
  `modFB`, `weakImp`, `strongImp`, `literalEq`), dual quantifiers and spatial/quorum modalities
  (`all`, `everyone`, `coquorum`, `quorumBox`, `coquorumDia`, `someoneAll`, `everyoneAll`),
  temporal fixedpoint modalities (`sometime`, `forever`, `foreverNaive`, `infinitely`, `finally`,
  `recent`, `urecent`), most-recent-value operator (`mru`), affine and unique existential
  quantifiers (`affineExists`, `uniqueExists`), and syntactic pointwise/correctness modalities
  (`pointwisePred`, `correct`, `unaryPred`, `correctUnary`).

## Main declarations

- `CoalitionLogic.Formula.IsPolarPositive`, `CoalitionLogic.Formula.IsPositive`,
  `CoalitionLogic.Formula.IsNegative`, `CoalitionLogic.Formula.AllMuPositive`,
  `CoalitionLogic.Formula.IsQuorumGuarded`: syntactic positivity and guardedness predicates.
- `CoalitionLogic.Formula.map`: functorial formula translation along `Signature.Hom`.
- `CoalitionLogic.Formula.tvF`, `CoalitionLogic.Formula.tvT`, `CoalitionLogic.Formula.neq`,
  `CoalitionLogic.Formula.conj`, `CoalitionLogic.Formula.modF`, `CoalitionLogic.Formula.modB`,
  `CoalitionLogic.Formula.modTB`, `CoalitionLogic.Formula.modTF`, `CoalitionLogic.Formula.modFB`,
  `CoalitionLogic.Formula.weakImp`, `CoalitionLogic.Formula.strongImp`,
  `CoalitionLogic.Formula.literalEq`, `CoalitionLogic.Formula.all`,
  `CoalitionLogic.Formula.everyone`, `CoalitionLogic.Formula.coquorum`,
  `CoalitionLogic.Formula.quorumBox`, `CoalitionLogic.Formula.coquorumDia`,
  `CoalitionLogic.Formula.someoneAll`, `CoalitionLogic.Formula.everyoneAll`,
  `CoalitionLogic.Formula.sometime`, `CoalitionLogic.Formula.forever`,
  `CoalitionLogic.Formula.foreverNaive`, `CoalitionLogic.Formula.infinitely`,
  `CoalitionLogic.Formula.finally`, `CoalitionLogic.Formula.recent`,
  `CoalitionLogic.Formula.urecent`, `CoalitionLogic.Formula.mru`,
  `CoalitionLogic.Formula.affineExists`, `CoalitionLogic.Formula.uniqueExists`,
  `CoalitionLogic.Formula.pointwisePred`, `CoalitionLogic.Formula.correct`,
  `CoalitionLogic.Formula.unaryPred`, `CoalitionLogic.Formula.correctUnary`: derived syntax.
-/

public section

namespace CoalitionLogic

open PaperLib (Semitopology)

namespace Formula

universe u u₁ u₂ u₃ v w

section PositivityAndGuardedness

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Boolean polarity checker for occurrences of the fixedpoint variable `.fvar`: `pol = true`
checks positive occurrences (under an even number of `.neg`), and `pol = false` checks negative
occurrences (under an odd number of `.neg`). -/
@[expose]
def IsPolarPositive (pol : Bool) : Formula Sig Point Val → Bool
  | .tvB | .eq _ _ | .pred _ _ | .mu _ | .ctxVal _ => true
  | .fvar => pol
  | .neg φ => IsPolarPositive (!pol) φ
  | .modT φ | .someone φ | .quorum φ | .exists _ φ
  | .yesterday φ | .tomorrow φ => IsPolarPositive pol φ
  | .disj φ ψ => IsPolarPositive pol φ && IsPolarPositive pol ψ

@[simp] lemma isPolarPositive_tvB (pol : Bool) :
    (tvB : Formula Sig Point Val).IsPolarPositive pol = true := rfl
@[simp] lemma isPolarPositive_eq (pol : Bool) (t₁ t₂ : Term Val) :
    (eq t₁ t₂ : Formula Sig Point Val).IsPolarPositive pol = true := rfl
@[simp] lemma isPolarPositive_pred (pol : Bool) (P : Sig.PredSymb)
    (args : Fin (Sig.arity P) → Term Val) :
    (pred P args : Formula Sig Point Val).IsPolarPositive pol = true := rfl
@[simp] lemma isPolarPositive_fvar (pol : Bool) :
    (fvar : Formula Sig Point Val).IsPolarPositive pol = pol := rfl
@[simp] lemma isPolarPositive_neg (pol : Bool) (φ : Formula Sig Point Val) :
    φ.neg.IsPolarPositive pol = φ.IsPolarPositive (!pol) := rfl
@[simp] lemma isPolarPositive_modT (pol : Bool) (φ : Formula Sig Point Val) :
    φ.modT.IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_someone (pol : Bool) (φ : Formula Sig Point Val) :
    φ.someone.IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_quorum (pol : Bool) (φ : Formula Sig Point Val) :
    φ.quorum.IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_exists (pol : Bool) (a : VarSymb) (φ : Formula Sig Point Val) :
    (Formula.exists a φ).IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_disj (pol : Bool) (φ ψ : Formula Sig Point Val) :
    (φ.disj ψ).IsPolarPositive pol = (φ.IsPolarPositive pol && ψ.IsPolarPositive pol) := rfl
@[simp] lemma isPolarPositive_yesterday (pol : Bool) (φ : Formula Sig Point Val) :
    φ.yesterday.IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_tomorrow (pol : Bool) (φ : Formula Sig Point Val) :
    φ.tomorrow.IsPolarPositive pol = φ.IsPolarPositive pol := rfl
@[simp] lemma isPolarPositive_mu (pol : Bool) (φ : Formula Sig Point Val) :
    φ.mu.IsPolarPositive pol = true := rfl
@[simp] lemma isPolarPositive_ctxVal (pol : Bool) (κ : CtxValuation Sig Point Val) :
    (ctxVal κ).IsPolarPositive pol = true := rfl

/-- A formula is **positive** when every free occurrence of `.fvar` lies under an even number
of negations. -/
def IsPositive (φ : Formula Sig Point Val) : Prop := φ.IsPolarPositive true = true

/-- A formula is **negative** when every free occurrence of `.fvar` lies under an odd number
of negations. -/
def IsNegative (φ : Formula Sig Point Val) : Prop := φ.IsPolarPositive false = true

lemma isPositive_def (φ : Formula Sig Point Val) :
    φ.IsPositive = (φ.IsPolarPositive true = true) := by rfl

lemma isNegative_def (φ : Formula Sig Point Val) :
    φ.IsNegative = (φ.IsPolarPositive false = true) := by rfl

section PolarityAPI

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp] lemma isPositive_tvB : (tvB : Formula Sig Point Val).IsPositive := by
  rw [isPositive_def]; rfl
@[simp] lemma isNegative_tvB : (tvB : Formula Sig Point Val).IsNegative := by
  rw [isNegative_def]; rfl
@[simp] lemma isPositive_eq : (eq t₁ t₂ : Formula Sig Point Val).IsPositive := by
  rw [isPositive_def]; rfl
@[simp] lemma isNegative_eq : (eq t₁ t₂ : Formula Sig Point Val).IsNegative := by
  rw [isNegative_def]; rfl
@[simp] lemma isPositive_pred : (pred P args : Formula Sig Point Val).IsPositive := by
  rw [isPositive_def]; rfl
@[simp] lemma isNegative_pred : (pred P args : Formula Sig Point Val).IsNegative := by
  rw [isNegative_def]; rfl
@[simp] lemma isPositive_neg : φ.neg.IsPositive ↔ φ.IsNegative := by rfl
@[simp] lemma isNegative_neg : φ.neg.IsNegative ↔ φ.IsPositive := by rfl
@[simp] lemma isPositive_modT : φ.modT.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_modT : φ.modT.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_someone : φ.someone.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_someone : φ.someone.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_quorum : φ.quorum.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_quorum : φ.quorum.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_exists : (Formula.exists a φ).IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_exists : (Formula.exists a φ).IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_disj :
    (φ.disj ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := by
  simp [isPositive_def, IsPolarPositive]
@[simp] lemma isNegative_disj :
    (φ.disj ψ).IsNegative ↔ φ.IsNegative ∧ ψ.IsNegative := by
  simp [isNegative_def, IsPolarPositive]
@[simp] lemma isPositive_yesterday : φ.yesterday.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_yesterday : φ.yesterday.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_tomorrow : φ.tomorrow.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_tomorrow : φ.tomorrow.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_fvar : (fvar : Formula Sig Point Val).IsPositive := by
  rw [isPositive_def]; rfl
@[simp] lemma not_isNegative_fvar : ¬ (fvar : Formula Sig Point Val).IsNegative := by
  simp [isNegative_def, IsPolarPositive]
@[simp] lemma isPositive_mu : φ.mu.IsPositive := by rw [isPositive_def]; rfl
@[simp] lemma isNegative_mu : φ.mu.IsNegative := by rw [isNegative_def]; rfl
@[simp] lemma isPositive_ctxVal : (ctxVal κ).IsPositive := by rw [isPositive_def]; rfl
@[simp] lemma isNegative_ctxVal : (ctxVal κ).IsNegative := by rw [isNegative_def]; rfl

/-- A formula is simultaneously positive and negative if and only if `.fvar` has no free
occurrence in it. -/
theorem isPositive_and_isNegative_iff_hasFreeFVar_eq_false :
    (φ.IsPositive ∧ φ.IsNegative) ↔ φ.hasFreeFVar = false := by
  induction φ with
  | neg _ ih =>
    simp only [isPositive_neg, isNegative_neg, hasFreeFVar_neg, ← ih]
    exact and_comm
  | disj _ _ ih₁ ih₂ =>
    simp only [isPositive_disj, isNegative_disj, hasFreeFVar_disj, Bool.or_eq_false_iff,
      ← ih₁, ← ih₂]
    tauto
  | _ => simp [*]

/-- Any formula without free `.fvar` occurrences is positive. -/
theorem isPositive_of_hasFreeFVar_eq_false {φ : Formula Sig Point Val}
    (h : φ.hasFreeFVar = false) : φ.IsPositive :=
  ((isPositive_and_isNegative_iff_hasFreeFVar_eq_false φ).mpr h).1

/-- Any formula without free `.fvar` occurrences is negative. -/
theorem isNegative_of_hasFreeFVar_eq_false {φ : Formula Sig Point Val}
    (h : φ.hasFreeFVar = false) : φ.IsNegative :=
  ((isPositive_and_isNegative_iff_hasFreeFVar_eq_false φ).mpr h).2

private lemma isPolarPositive_renameFree (pol : Bool) (b : VarSymb) :
    (φ.renameFree a b).IsPolarPositive pol = φ.IsPolarPositive pol := by
  induction φ generalizing pol with
  | neg _ ih => simp only [renameFree_neg]; exact ih (!pol)
  | «exists» _ _ ih => simp only [renameFree_exists]; split_ifs <;> simp [IsPolarPositive, ih]
  | disj _ _ ih₁ ih₂ => simp [IsPolarPositive, ih₁, ih₂]
  | _ => simp [IsPolarPositive, *]

@[simp] theorem isPositive_renameFree (b : VarSymb) :
    (φ.renameFree a b).IsPositive ↔ φ.IsPositive := by
  simp [isPositive_def, isPolarPositive_renameFree]

@[simp] theorem isNegative_renameFree (b : VarSymb) :
    (φ.renameFree a b).IsNegative ↔ φ.IsNegative := by
  simp [isNegative_def, isPolarPositive_renameFree]

private lemma isPolarPositive_substVarTerm (pol : Bool) (a : VarSymb) (t : Term Val)
    (φ : Formula Sig Point Val) :
    (φ.substVarTerm a t).IsPolarPositive pol = φ.IsPolarPositive pol := by
  match φ with
  | .tvB => rw [substVarTerm_tvB]
  | .eq _ _ => rw [substVarTerm_eq]; simp [IsPolarPositive]
  | .pred _ _ => rw [substVarTerm_pred]; simp [IsPolarPositive]
  | .fvar => rw [substVarTerm_fvar]
  | .mu _ => rw [substVarTerm_mu]; simp [IsPolarPositive]
  | .ctxVal _ => rw [substVarTerm_ctxVal]
  | .neg ψ => rw [substVarTerm_neg]; exact isPolarPositive_substVarTerm (!pol) a t ψ
  | .modT ψ => rw [substVarTerm_modT]; exact isPolarPositive_substVarTerm pol a t ψ
  | .someone ψ => rw [substVarTerm_someone]; exact isPolarPositive_substVarTerm pol a t ψ
  | .quorum ψ => rw [substVarTerm_quorum]; exact isPolarPositive_substVarTerm pol a t ψ
  | .yesterday ψ => rw [substVarTerm_yesterday]; exact isPolarPositive_substVarTerm pol a t ψ
  | .tomorrow ψ => rw [substVarTerm_tomorrow]; exact isPolarPositive_substVarTerm pol a t ψ
  | .exists y ψ =>
    rw [substVarTerm_exists]; split_ifs
    · rfl
    · simp only [IsPolarPositive]
      rw [isPolarPositive_substVarTerm pol a t (ψ.renameFree y _), isPolarPositive_renameFree]
    · exact isPolarPositive_substVarTerm pol a t ψ
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm_disj]
    simp [IsPolarPositive, isPolarPositive_substVarTerm pol a t ψ₁,
      isPolarPositive_substVarTerm pol a t ψ₂]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_renameFree]; omega)

@[simp] theorem isPositive_substVarTerm (t : Term Val) :
    (φ.substVarTerm a t).IsPositive ↔ φ.IsPositive := by
  simp [isPositive_def, isPolarPositive_substVarTerm]

@[simp] theorem isNegative_substVarTerm (t : Term Val) :
    (φ.substVarTerm a t).IsNegative ↔ φ.IsNegative := by
  simp [isNegative_def, isPolarPositive_substVarTerm]

theorem isPositive_substVarVal (v : Val) :
    (φ.substVarVal a v).IsPositive ↔ φ.IsPositive := isPositive_substVarTerm φ a (.val v)

theorem isNegative_substVarVal (v : Val) :
    (φ.substVarVal a v).IsNegative ↔ φ.IsNegative := isNegative_substVarTerm φ a (.val v)

@[simp] theorem isPositive_substFVar : (φ.substFVar κ).IsPositive :=
  isPositive_of_hasFreeFVar_eq_false (hasFreeFVar_substFVar_eq_false κ φ)

@[simp] theorem isNegative_substFVar : (φ.substFVar κ).IsNegative :=
  isNegative_of_hasFreeFVar_eq_false (hasFreeFVar_substFVar_eq_false κ φ)

end PolarityAPI

/-- Recursive positivity invariant requiring every `.mu ψ` subformula to have a positive body
`ψ.IsPositive`. -/
def AllMuPositive : Formula Sig Point Val → Prop
  | .tvB | .eq _ _ | .pred _ _ | .fvar | .ctxVal _ => True
  | .neg φ | .modT φ | .someone φ | .quorum φ | .exists _ φ
  | .yesterday φ | .tomorrow φ => φ.AllMuPositive
  | .disj φ ψ => φ.AllMuPositive ∧ ψ.AllMuPositive
  | .mu φ => φ.IsPositive ∧ φ.AllMuPositive

section AllMuPositiveAPI

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp] lemma allMuPositive_tvB : (tvB : Formula Sig Point Val).AllMuPositive := by
  trivial
@[simp] lemma allMuPositive_eq : (eq t₁ t₂ : Formula Sig Point Val).AllMuPositive := by
  trivial
@[simp] lemma allMuPositive_pred : (pred P args : Formula Sig Point Val).AllMuPositive := by
  trivial
@[simp] lemma allMuPositive_neg : φ.neg.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_modT : φ.modT.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_someone : φ.someone.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_quorum : φ.quorum.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_exists : (Formula.exists a φ).AllMuPositive ↔ φ.AllMuPositive := by
  rfl
@[simp] lemma allMuPositive_disj :
    (φ.disj ψ).AllMuPositive ↔ φ.AllMuPositive ∧ ψ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_yesterday : φ.yesterday.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_tomorrow : φ.tomorrow.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_fvar : (fvar : Formula Sig Point Val).AllMuPositive := by trivial
@[simp] lemma allMuPositive_mu : φ.mu.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_ctxVal : (ctxVal κ).AllMuPositive := by trivial

@[simp] theorem allMuPositive_renameFree (b : VarSymb) :
    (φ.renameFree a b).AllMuPositive ↔ φ.AllMuPositive := by
  induction φ with
  | «exists» _ _ ih => simp only [renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

@[simp] theorem allMuPositive_substVarTerm (a : VarSymb) (t : Term Val)
    (φ : Formula Sig Point Val) : (φ.substVarTerm a t).AllMuPositive ↔ φ.AllMuPositive := by
  match φ with
  | .tvB => rw [substVarTerm_tvB]
  | .eq _ _ => rw [substVarTerm_eq]; simp
  | .pred _ _ => rw [substVarTerm_pred]; simp
  | .fvar => rw [substVarTerm_fvar]
  | .ctxVal _ => rw [substVarTerm_ctxVal]
  | .neg ψ => rw [substVarTerm_neg]; simp [allMuPositive_substVarTerm a t ψ]
  | .modT ψ => rw [substVarTerm_modT]; simp [allMuPositive_substVarTerm a t ψ]
  | .someone ψ => rw [substVarTerm_someone]; simp [allMuPositive_substVarTerm a t ψ]
  | .quorum ψ => rw [substVarTerm_quorum]; simp [allMuPositive_substVarTerm a t ψ]
  | .yesterday ψ => rw [substVarTerm_yesterday]; simp [allMuPositive_substVarTerm a t ψ]
  | .tomorrow ψ => rw [substVarTerm_tomorrow]; simp [allMuPositive_substVarTerm a t ψ]
  | .mu ψ => rw [substVarTerm_mu]; simp [allMuPositive_substVarTerm a t ψ]
  | .exists y ψ =>
    rw [substVarTerm_exists]; split_ifs
    · simp
    · simp only [allMuPositive_exists]
      rw [allMuPositive_substVarTerm a t (ψ.renameFree y _), allMuPositive_renameFree]
    · simp [allMuPositive_substVarTerm a t ψ]
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm_disj]
    simp [allMuPositive_substVarTerm a t ψ₁, allMuPositive_substVarTerm a t ψ₂]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_mu, depth_renameFree]; omega)

theorem allMuPositive_substVarVal (v : Val) :
    (φ.substVarVal a v).AllMuPositive ↔ φ.AllMuPositive :=
  allMuPositive_substVarTerm a (.val v) φ

@[simp] theorem allMuPositive_substFVar : (φ.substFVar κ).AllMuPositive ↔ φ.AllMuPositive := by
  induction φ <;> simp [*]

end AllMuPositiveAPI

/-- Syntactic criterion guaranteeing open-set independence: no `.ctxVal` parameter and no
`.someone` modality appears outside the scope of a `.quorum` modality. -/
def IsQuorumGuarded : Formula Sig Point Val → Bool
  | .tvB | .eq _ _ | .pred _ _ | .quorum _ | .fvar => true
  | .someone _ | .ctxVal _ => false
  | .neg φ | .modT φ | .exists _ φ
  | .yesterday φ | .tomorrow φ | .mu φ => φ.IsQuorumGuarded
  | .disj φ ψ => φ.IsQuorumGuarded && ψ.IsQuorumGuarded

section IsQuorumGuardedAPI

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp] lemma isQuorumGuarded_tvB : (tvB : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_eq :
    (eq t₁ t₂ : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_pred :
    (pred P args : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_neg : φ.neg.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_modT : φ.modT.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_someone : φ.someone.IsQuorumGuarded = false := by rfl
@[simp] lemma isQuorumGuarded_quorum : φ.quorum.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_exists :
    (Formula.exists a φ).IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_disj :
    (φ.disj ψ).IsQuorumGuarded = (φ.IsQuorumGuarded && ψ.IsQuorumGuarded) := by rfl
@[simp] lemma isQuorumGuarded_yesterday : φ.yesterday.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_tomorrow : φ.tomorrow.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_fvar : (fvar : Formula Sig Point Val).IsQuorumGuarded = true := by
  rfl
@[simp] lemma isQuorumGuarded_mu : φ.mu.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_ctxVal : (ctxVal κ).IsQuorumGuarded = false := by rfl

@[simp] theorem isQuorumGuarded_renameFree (b : VarSymb) :
    (φ.renameFree a b).IsQuorumGuarded = φ.IsQuorumGuarded := by
  induction φ with
  | «exists» _ _ ih => simp only [renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

@[simp] theorem isQuorumGuarded_substVarTerm (a : VarSymb) (t : Term Val)
    (φ : Formula Sig Point Val) : (φ.substVarTerm a t).IsQuorumGuarded = φ.IsQuorumGuarded := by
  match φ with
  | .tvB => rw [substVarTerm_tvB]
  | .eq _ _ => rw [substVarTerm_eq]; simp
  | .pred _ _ => rw [substVarTerm_pred]; simp
  | .someone _ => rw [substVarTerm_someone]; simp
  | .quorum _ => rw [substVarTerm_quorum]; simp
  | .fvar => rw [substVarTerm_fvar]
  | .ctxVal _ => rw [substVarTerm_ctxVal]
  | .neg ψ => rw [substVarTerm_neg]; simp [isQuorumGuarded_substVarTerm a t ψ]
  | .modT ψ => rw [substVarTerm_modT]; simp [isQuorumGuarded_substVarTerm a t ψ]
  | .yesterday ψ => rw [substVarTerm_yesterday]; simp [isQuorumGuarded_substVarTerm a t ψ]
  | .tomorrow ψ => rw [substVarTerm_tomorrow]; simp [isQuorumGuarded_substVarTerm a t ψ]
  | .mu ψ => rw [substVarTerm_mu]; simp [isQuorumGuarded_substVarTerm a t ψ]
  | .exists y ψ =>
    rw [substVarTerm_exists]; split_ifs
    · rfl
    · simp only [isQuorumGuarded_exists]
      rw [isQuorumGuarded_substVarTerm a t (ψ.renameFree y _), isQuorumGuarded_renameFree]
    · simp [isQuorumGuarded_substVarTerm a t ψ]
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm_disj]
    simp [isQuorumGuarded_substVarTerm a t ψ₁, isQuorumGuarded_substVarTerm a t ψ₂]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_mu, depth_renameFree]; omega)

theorem isQuorumGuarded_substVarVal (v : Val) :
    (φ.substVarVal a v).IsQuorumGuarded = φ.IsQuorumGuarded :=
  isQuorumGuarded_substVarTerm a (.val v) φ

end IsQuorumGuardedAPI

end PositivityAndGuardedness

section SignatureMap

variable {Sig : Signature.{u}} {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
  {Sig₃ : Signature.{u₃}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Translate a formula along an arity-preserving signature homomorphism `h : Sig₁ → Sig₂`,
pulling back embedded context valuations along `Valuation.pullback h`. -/
def map (h : Signature.Hom Sig₁ Sig₂) : Formula Sig₁ Point Val → Formula Sig₂ Point Val
  | .tvB => .tvB
  | .eq t₁ t₂ => .eq t₁ t₂
  | .pred P args => .pred (h P) (fun j ↦ args (Fin.cast (h.arity_map P) j))
  | .neg φ => .neg (map h φ)
  | .modT φ => .modT (map h φ)
  | .someone φ => .someone (map h φ)
  | .quorum φ => .quorum (map h φ)
  | .exists a φ => .exists a (map h φ)
  | .disj φ ψ => .disj (map h φ) (map h ψ)
  | .yesterday φ => .yesterday (map h φ)
  | .tomorrow φ => .tomorrow (map h φ)
  | .fvar => .fvar
  | .mu φ => .mu (map h φ)
  | .ctxVal κ => .ctxVal (fun n p O val ↦ κ n p O (Valuation.pullback h val))

section MapAPI

variable (h : Signature.Hom Sig₁ Sig₂) (φ ψ : Formula Sig₁ Point Val) (a : VarSymb)
  (t₁ t₂ : Term Val) (P : Sig₁.PredSymb) (args : Fin (Sig₁.arity P) → Term Val)
  (κ : CtxValuation Sig₁ Point Val)

@[simp, grind =] lemma map_tvB : (tvB : Formula Sig₁ Point Val).map h = .tvB := by rfl
@[simp, grind =] lemma map_eq : (eq t₁ t₂ : Formula Sig₁ Point Val).map h = .eq t₁ t₂ := by rfl
@[simp, grind =] lemma map_pred : (pred P args : Formula Sig₁ Point Val).map h =
    .pred (h P) (fun j ↦ args (Fin.cast (h.arity_map P) j)) := by rfl
@[simp, grind =] lemma map_neg : φ.neg.map h = (φ.map h).neg := by rfl
@[simp, grind =] lemma map_modT : φ.modT.map h = (φ.map h).modT := by rfl
@[simp, grind =] lemma map_someone : φ.someone.map h = (φ.map h).someone := by rfl
@[simp, grind =] lemma map_quorum : φ.quorum.map h = (φ.map h).quorum := by rfl
@[simp, grind =] lemma map_exists : (Formula.exists a φ).map h = .exists a (φ.map h) := by rfl
@[simp, grind =] lemma map_disj : (φ.disj ψ).map h = (φ.map h).disj (ψ.map h) := by rfl
@[simp, grind =] lemma map_yesterday : φ.yesterday.map h = (φ.map h).yesterday := by rfl
@[simp, grind =] lemma map_tomorrow : φ.tomorrow.map h = (φ.map h).tomorrow := by rfl
@[simp, grind =] lemma map_fvar : (fvar : Formula Sig₁ Point Val).map h = .fvar := by rfl
@[simp, grind =] lemma map_mu : φ.mu.map h = (φ.map h).mu := by rfl
@[simp, grind =] lemma map_ctxVal : (ctxVal κ).map h =
    .ctxVal (fun n p O val ↦ κ n p O (Valuation.pullback h val)) := by rfl

@[simp, grind =] theorem depth_map : (φ.map h).depth = φ.depth := by
  induction φ <;> simp [*]

@[simp, grind =] theorem freeVars_map : (φ.map h).freeVars = φ.freeVars := by
  induction φ with
  | pred P args =>
    ext x; simp only [map_pred, freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (h.arity_map P) j, hj⟩, fun ⟨k, hk⟩ ↦
      ⟨Fin.cast (h.arity_map P).symm k, ?_⟩⟩
    convert hk using 2; exact congrArg args (Fin.ext rfl)
  | _ => simp [*]

@[simp, grind =] theorem allVars_map : (φ.map h).allVars = φ.allVars := by
  induction φ with
  | pred P args =>
    ext x; simp only [map_pred, allVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (h.arity_map P) j, hj⟩, fun ⟨k, hk⟩ ↦
      ⟨Fin.cast (h.arity_map P).symm k, ?_⟩⟩
    convert hk using 2; exact congrArg args (Fin.ext rfl)
  | _ => simp [*]

@[simp, grind =] theorem hasFreeFVar_map : (φ.map h).hasFreeFVar = φ.hasFreeFVar := by
  induction φ <;> simp [*]

@[simp] theorem isClosed_map : (φ.map h).IsClosed ↔ φ.IsClosed := by
  simp [isClosed_iff]

private lemma isPolarPositive_map (pol : Bool) :
    (φ.map h).IsPolarPositive pol = φ.IsPolarPositive pol := by
  induction φ generalizing pol with
  | neg _ ih => simp only [map_neg]; exact ih (!pol)
  | disj _ _ ih₁ ih₂ => simp [IsPolarPositive, ih₁, ih₂]
  | _ => simp [IsPolarPositive, *]

@[simp] theorem isPositive_map : (φ.map h).IsPositive ↔ φ.IsPositive := by
  simp [isPositive_def, isPolarPositive_map]

@[simp] theorem isNegative_map : (φ.map h).IsNegative ↔ φ.IsNegative := by
  simp [isNegative_def, isPolarPositive_map]

@[simp] theorem allMuPositive_map : (φ.map h).AllMuPositive ↔ φ.AllMuPositive := by
  induction φ <;> simp [*]

@[simp] theorem isQuorumGuarded_map : (φ.map h).IsQuorumGuarded = φ.IsQuorumGuarded := by
  induction φ <;> simp [*]

theorem renameFree_map (b : VarSymb) : (φ.map h).renameFree a b = (φ.renameFree a b).map h := by
  induction φ with
  | «exists» _ _ ih => simp only [map_exists, renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

theorem substVarTerm_map (a : VarSymb) (t : Term Val) (φ : Formula Sig₁ Point Val) :
    (φ.map h).substVarTerm a t = (φ.substVarTerm a t).map h := by
  match φ with
  | .tvB => rw [map_tvB, substVarTerm_tvB, substVarTerm_tvB, map_tvB]
  | .eq _ _ => rw [map_eq, substVarTerm_eq, substVarTerm_eq, map_eq]
  | .pred _ _ => rw [map_pred, substVarTerm_pred, substVarTerm_pred, map_pred]
  | .fvar => rw [map_fvar, substVarTerm_fvar, substVarTerm_fvar, map_fvar]
  | .ctxVal _ => rw [map_ctxVal, substVarTerm_ctxVal, substVarTerm_ctxVal, map_ctxVal]
  | .neg ψ => rw [map_neg, substVarTerm_neg, substVarTerm_neg, map_neg, substVarTerm_map a t ψ]
  | .modT ψ =>
    rw [map_modT, substVarTerm_modT, substVarTerm_modT, map_modT, substVarTerm_map a t ψ]
  | .someone ψ =>
    rw [map_someone, substVarTerm_someone, substVarTerm_someone, map_someone,
      substVarTerm_map a t ψ]
  | .quorum ψ =>
    rw [map_quorum, substVarTerm_quorum, substVarTerm_quorum, map_quorum,
      substVarTerm_map a t ψ]
  | .yesterday ψ =>
    rw [map_yesterday, substVarTerm_yesterday, substVarTerm_yesterday, map_yesterday,
      substVarTerm_map a t ψ]
  | .tomorrow ψ =>
    rw [map_tomorrow, substVarTerm_tomorrow, substVarTerm_tomorrow, map_tomorrow,
      substVarTerm_map a t ψ]
  | .mu ψ => rw [map_mu, substVarTerm_mu, substVarTerm_mu, map_mu, substVarTerm_map a t ψ]
  | .exists y ψ =>
    rw [map_exists, substVarTerm_exists, substVarTerm_exists]; split_ifs
    · rw [map_exists]
    · simp only [allVars_map, map_exists, renameFree_map]
      exact congrArg (Formula.exists _) (substVarTerm_map a t (ψ.renameFree y _))
    · rw [map_exists, substVarTerm_map a t ψ]
  | .disj ψ₁ ψ₂ =>
    rw [map_disj, substVarTerm_disj, substVarTerm_disj, map_disj,
      substVarTerm_map a t ψ₁, substVarTerm_map a t ψ₂]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_mu, depth_renameFree]; omega)

theorem substVarVal_map (a : VarSymb) (v : Val) (φ : Formula Sig₁ Point Val) :
    (φ.map h).substVarVal a v = (φ.substVarVal a v).map h :=
  substVarTerm_map h a (.val v) φ

theorem substFVar_map : (φ.map h).substFVar
    (fun n p O val ↦ κ n p O (Valuation.pullback h val)) = (φ.substFVar κ).map h := by
  induction φ <;> simp [*]

@[simp] theorem map_id (φ : Formula Sig Point Val) : φ.map (Signature.Hom.id Sig) = φ := by
  induction φ <;> simp [*]

theorem map_comp (g : Signature.Hom Sig₂ Sig₃) (f : Signature.Hom Sig₁ Sig₂)
    (φ : Formula Sig₁ Point Val) : φ.map (g.comp f) = (φ.map f).map g := by
  induction φ <;> simp [valuation_pullback_comp, *]

end MapAPI

end SignatureMap

section DerivedOperators

variable {Sig : Signature.{u}} {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
  {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Syntactic false truth-value constant (`T b`). -/
def tvF : Formula Sig Point Val := modT tvB

/-- Syntactic true truth-value constant (`¬ F`). -/
def tvT : Formula Sig Point Val := neg tvF

/-- Syntactic term disequality (`¬ (t₁ = t₂)`). -/
def neq (t₁ t₂ : Term Val) : Formula Sig Point Val := neg (eq t₁ t₂)

/-- Strong Kleene conjunction (`¬ (¬ φ ∨ ¬ ψ)`). -/
def conj (φ ψ : Formula Sig Point Val) : Formula Sig Point Val := neg (disj (neg φ) (neg ψ))

/-- Falsity assertion modality (`T ¬ φ`). -/
def modF (φ : Formula Sig Point Val) : Formula Sig Point Val := modT (neg φ)

/-- Undefinedness assertion modality (`¬ T φ ∧ ¬ F φ`). -/
def modB (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  conj (neg (modT φ)) (neg (modF φ))

/-- Tolerant validity modality (`¬ T ¬ φ`). -/
def modTB (φ : Formula Sig Point Val) : Formula Sig Point Val := neg (modT (neg φ))

/-- Classical-truthness modality (`T φ ∨ F φ`). -/
def modTF (φ : Formula Sig Point Val) : Formula Sig Point Val := disj (modT φ) (modF φ)

/-- Non-truthness modality (`F φ ∨ B φ`). -/
def modFB (φ : Formula Sig Point Val) : Formula Sig Point Val := disj (modF φ) (modB φ)

/-- Weak (Kleene) implication (`¬ φ ∨ ψ`). -/
def weakImp (φ ψ : Formula Sig Point Val) : Formula Sig Point Val := disj (neg φ) ψ

/-- Strong implication (`φ → T ψ`). -/
def strongImp (φ ψ : Formula Sig Point Val) : Formula Sig Point Val := weakImp φ (modT ψ)

/-- Syntactic extensional truth-value equality (`(T φ ∧ T ψ) ∨ (B φ ∧ B ψ) ∨ (F φ ∧ F ψ)`). -/
def literalEq (φ ψ : Formula Sig Point Val) : Formula Sig Point Val :=
  disj (disj (conj (modT φ) (modT ψ)) (conj (modB φ) (modB ψ))) (conj (modF φ) (modF ψ))

/-- First-order universal quantifier (`¬ ∃ a, ¬ φ`). -/
def all (a : VarSymb) (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  neg (Formula.exists a (neg φ))

/-- Spatial universal modality over the current open neighborhood (`¬ ◇ ¬ φ`). -/
def everyone (φ : Formula Sig Point Val) : Formula Sig Point Val := neg (someone (neg φ))

/-- Dual universal quorum modality (`¬ ∃° ¬ φ`). -/
def coquorum (φ : Formula Sig Point Val) : Formula Sig Point Val := neg (quorum (neg φ))

/-- Quorum-box modality: there exists a nonempty open quorum on which `φ` holds throughout. -/
def quorumBox (φ : Formula Sig Point Val) : Formula Sig Point Val := quorum (everyone φ)

/-- Coquorum-diamond modality: every nonempty open quorum intersects points satisfying `φ`. -/
def coquorumDia (φ : Formula Sig Point Val) : Formula Sig Point Val := coquorum (someone φ)

/-- Global existential spatial modality: there is a nonempty open quorum with some point `φ`. -/
def someoneAll (φ : Formula Sig Point Val) : Formula Sig Point Val := quorum (someone φ)

/-- Global universal spatial modality: at all nonempty open quorums and all points in them, `φ`. -/
def everyoneAll (φ : Formula Sig Point Val) : Formula Sig Point Val := coquorum (everyone φ)

/-- Strict future existential temporal modality (`μ X, ○ (φ ∨ X)`). -/
def sometime (φ : Formula Sig Point Val) : Formula Sig Point Val := mu (tomorrow (disj φ fvar))

/-- Strict future universal temporal modality (`¬ sometime (¬ φ)`). -/
def forever (φ : Formula Sig Point Val) : Formula Sig Point Val := neg (sometime (neg φ))

/-- Naive syntactic fixedpoint attempt `μ X, ○ (φ ∧ X)`, which evaluates identically to `.bot`. -/
def foreverNaive (φ : Formula Sig Point Val) : Formula Sig Point Val := mu (tomorrow (conj φ fvar))

/-- Infinitely-often temporal modality (`forever (sometime φ)`). -/
def infinitely (φ : Formula Sig Point Val) : Formula Sig Point Val := forever (sometime φ)

/-- Eventual persistence temporal modality (`sometime (forever φ)`). -/
def «finally» (φ : Formula Sig Point Val) : Formula Sig Point Val := sometime (forever φ)

/-- Strict past existential temporal modality (`μ X, ● (φ ∨ X)`). -/
def recent (φ : Formula Sig Point Val) : Formula Sig Point Val := mu (yesterday (disj φ fvar))

/-- Non-strict past or present temporal modality (`μ X, φ ∨ ● X`). -/
def urecent (φ : Formula Sig Point Val) : Formula Sig Point Val := mu (disj φ (yesterday fvar))

/-- Most-recent-value predicate: checks whether `t` is the value at the latest strict past stage
where `∃ a, φ` holds definitively. -/
def mru (a : VarSymb) (φ : Formula Sig Point Val) (t : Term Val) : Formula Sig Point Val :=
  mu (yesterday (disj (modT (φ.substVarTerm a t)) (conj (neg (modT (Formula.exists a φ))) fvar)))

/-- At-most-one (affine) existence quantifier for `a` satisfying `φ`. -/
def affineExists (a : VarSymb) (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  let a' := freshVar (insert a φ.allVars)
  all a (all a' (weakImp (conj φ (φ.substVarTerm a (.var a'))) (eq (.var a) (.var a'))))

/-- Unique existence quantifier (`(∃ a, φ) ∧ (∃₀₁ a, φ)`). -/
def uniqueExists (a : VarSymb) (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  conj (Formula.exists a φ) (affineExists a φ)

/-- Internalized pointwise modality `∀_□ (∃° φ ≡ ∀° φ)`. -/
def pointwisePred (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  everyoneAll (literalEq (quorum φ) (coquorum φ))

/-- Syntactic correctness modality (`modTF φ`, i.e., `φ` takes value `.top` or `.bot`). -/
def correct (φ : Formula Sig Point Val) : Formula Sig Point Val := modTF φ

/-- Application of a unary predicate symbol `P` (`Sig.arity P = 1`) to a term `t`. -/
def unaryPred (P : Sig.PredSymb) (hP : Sig.arity P = 1) (t : Term Val) :
    Formula Sig Point Val :=
  pred P (fun i ↦ Fin.cases t Fin.elim0 (Fin.cast hP i))

/-- Correctness of a unary predicate symbol `P`: `∀ a, modTF (P a)`. -/
def correctUnary (P : Sig.PredSymb) (hP : Sig.arity P = 1) : Formula Sig Point Val :=
  all 0 (correct (unaryPred P hP (.var 0)))

section DerivedDefLemmas

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t t₁ t₂ : Term Val)
  (P : Sig.PredSymb) (hP : Sig.arity P = 1)

lemma tvF_def : (tvF : Formula Sig Point Val) = modT tvB := by rfl
lemma tvT_def : (tvT : Formula Sig Point Val) = neg tvF := by rfl
lemma neq_def : (neq t₁ t₂ : Formula Sig Point Val) = neg (eq t₁ t₂) := by rfl
lemma conj_def : φ.conj ψ = neg (disj (neg φ) (neg ψ)) := by rfl
lemma modF_def : φ.modF = modT (neg φ) := by rfl
lemma modB_def : φ.modB = conj (neg (modT φ)) (neg (modF φ)) := by rfl
lemma modTB_def : φ.modTB = neg (modT (neg φ)) := by rfl
lemma modTF_def : φ.modTF = disj (modT φ) (modF φ) := by rfl
lemma modFB_def : φ.modFB = disj (modF φ) (modB φ) := by rfl
lemma weakImp_def : φ.weakImp ψ = disj (neg φ) ψ := by rfl
lemma strongImp_def : φ.strongImp ψ = weakImp φ (modT ψ) := by rfl
lemma literalEq_def : φ.literalEq ψ =
    disj (disj (conj (modT φ) (modT ψ)) (conj (modB φ) (modB ψ))) (conj (modF φ) (modF ψ)) := by
  rfl
lemma all_def : (all a φ) = neg (Formula.exists a (neg φ)) := by rfl
lemma everyone_def : φ.everyone = neg (someone (neg φ)) := by rfl
lemma coquorum_def : φ.coquorum = neg (quorum (neg φ)) := by rfl
lemma quorumBox_def : φ.quorumBox = quorum (everyone φ) := by rfl
lemma coquorumDia_def : φ.coquorumDia = coquorum (someone φ) := by rfl
lemma someoneAll_def : φ.someoneAll = quorum (someone φ) := by rfl
lemma everyoneAll_def : φ.everyoneAll = coquorum (everyone φ) := by rfl
lemma sometime_def : φ.sometime = mu (tomorrow (disj φ fvar)) := by rfl
lemma forever_def : φ.forever = neg (sometime (neg φ)) := by rfl
lemma foreverNaive_def : φ.foreverNaive = mu (tomorrow (conj φ fvar)) := by rfl
lemma infinitely_def : φ.infinitely = forever (sometime φ) := by rfl
lemma finally_def : φ.«finally» = sometime (forever φ) := by rfl
lemma recent_def : φ.recent = mu (yesterday (disj φ fvar)) := by rfl
lemma urecent_def : φ.urecent = mu (disj φ (yesterday fvar)) := by rfl
lemma mru_def : mru a φ t = mu (yesterday (disj (modT (φ.substVarTerm a t))
    (conj (neg (modT (Formula.exists a φ))) fvar))) := by rfl
lemma affineExists_def : affineExists a φ =
    let a' := freshVar (insert a φ.allVars)
    all a (all a' (weakImp (conj φ (φ.substVarTerm a (.var a'))) (eq (.var a) (.var a')))) := by
  rfl
lemma uniqueExists_def : uniqueExists a φ = conj (Formula.exists a φ) (affineExists a φ) := by rfl
lemma pointwisePred_def : φ.pointwisePred = everyoneAll (literalEq (quorum φ) (coquorum φ)) := by
  rfl
lemma correct_def : φ.correct = modTF φ := by rfl
lemma unaryPred_def : (unaryPred P hP t : Formula Sig Point Val) = pred P (fun _ ↦ t) := by
  rw [unaryPred]
  congr 1
  funext i
  exact congrArg (Fin.cases t Fin.elim0) (Subsingleton.elim (Fin.cast hP i) 0)
lemma correctUnary_def :
    (correctUnary P hP : Formula Sig Point Val) = all 0 (correct (unaryPred P hP (.var 0))) := by
  rfl

end DerivedDefLemmas

section DerivedVariableAPI

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t t₁ t₂ : Term Val)
  (P : Sig.PredSymb) (hP : Sig.arity P = 1)

@[simp] lemma freeVars_tvF : (tvF : Formula Sig Point Val).freeVars = ∅ := by simp [tvF_def]
@[simp] lemma freeVars_tvT : (tvT : Formula Sig Point Val).freeVars = ∅ := by simp [tvT_def]
@[simp] lemma freeVars_neq :
    (neq t₁ t₂ : Formula Sig Point Val).freeVars = t₁.freeVars ∪ t₂.freeVars := by simp [neq_def]
@[simp] lemma freeVars_conj : (φ.conj ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [conj_def]
@[simp] lemma freeVars_modF : φ.modF.freeVars = φ.freeVars := by simp [modF_def]
@[simp] lemma freeVars_modB : φ.modB.freeVars = φ.freeVars := by simp [modB_def, modF_def]
@[simp] lemma freeVars_modTB : φ.modTB.freeVars = φ.freeVars := by simp [modTB_def]
@[simp] lemma freeVars_modTF : φ.modTF.freeVars = φ.freeVars := by simp [modTF_def, modF_def]
@[simp] lemma freeVars_modFB : φ.modFB.freeVars = φ.freeVars := by simp [modFB_def]
@[simp] lemma freeVars_weakImp : (φ.weakImp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [weakImp_def]
@[simp] lemma freeVars_strongImp : (φ.strongImp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [strongImp_def]
@[simp] lemma freeVars_literalEq : (φ.literalEq ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [literalEq_def]
@[simp] lemma freeVars_all : (all a φ).freeVars = φ.freeVars.erase a := by simp [all_def]
@[simp] lemma freeVars_everyone : φ.everyone.freeVars = φ.freeVars := by simp [everyone_def]
@[simp] lemma freeVars_coquorum : φ.coquorum.freeVars = φ.freeVars := by simp [coquorum_def]
@[simp] lemma freeVars_quorumBox : φ.quorumBox.freeVars = φ.freeVars := by simp [quorumBox_def]
@[simp] lemma freeVars_coquorumDia : φ.coquorumDia.freeVars = φ.freeVars := by
  simp [coquorumDia_def]
@[simp] lemma freeVars_someoneAll : φ.someoneAll.freeVars = φ.freeVars := by simp [someoneAll_def]
@[simp] lemma freeVars_everyoneAll : φ.everyoneAll.freeVars = φ.freeVars := by
  simp [everyoneAll_def]
@[simp] lemma freeVars_sometime : φ.sometime.freeVars = φ.freeVars := by simp [sometime_def]
@[simp] lemma freeVars_forever : φ.forever.freeVars = φ.freeVars := by simp [forever_def]
@[simp] lemma freeVars_foreverNaive : φ.foreverNaive.freeVars = φ.freeVars := by
  simp [foreverNaive_def]
@[simp] lemma freeVars_infinitely : φ.infinitely.freeVars = φ.freeVars := by
  simp [infinitely_def]
@[simp] lemma freeVars_finally : φ.«finally».freeVars = φ.freeVars := by simp [finally_def]
@[simp] lemma freeVars_recent : φ.recent.freeVars = φ.freeVars := by simp [recent_def]
@[simp] lemma freeVars_urecent : φ.urecent.freeVars = φ.freeVars := by simp [urecent_def]
lemma freeVars_mru_subset : (mru a φ t).freeVars ⊆ φ.freeVars.erase a ∪ t.freeVars := by
  rw [mru_def]; simp only [freeVars_mu, freeVars_yesterday, freeVars_disj, freeVars_modT,
    freeVars_conj, freeVars_neg, freeVars_exists, freeVars_fvar, Finset.union_empty]
  exact Finset.union_subset (freeVars_substVarTerm_subset a t φ) Finset.subset_union_left
@[simp] lemma freeVars_mru_val (v : Val) : (mru a φ (.val v)).freeVars = φ.freeVars.erase a := by
  rw [mru_def]; simp
@[simp] lemma freeVars_affineExists : (affineExists a φ).freeVars = φ.freeVars.erase a := by
  rw [affineExists_def]; dsimp only
  set a' := freshVar (insert a φ.allVars)
  have ha'_notMem : a' ∉ insert a φ.allVars := notMem_freshVar (insert a φ.allVars)
  have ha'_all : a' ∉ φ.allVars := fun h ↦ ha'_notMem (Finset.mem_insert_of_mem h)
  have hne : a' ≠ a := fun h ↦ ha'_notMem (h ▸ Finset.mem_insert_self a φ.allVars)
  simp only [freeVars_all, freeVars_weakImp, freeVars_conj, freeVars_eq, Term.freeVars_var]
  ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hxa, hxa', hx⟩
    rcases hx with (h | h) | rfl | rfl
    · exact ⟨hxa, h⟩
    · have := freeVars_substVarTerm_var_subset a a' φ h
      rcases Finset.mem_insert.mp this with rfl | h'
      · exact False.elim (hxa' rfl)
      · exact ⟨hxa, Finset.erase_subset _ _ h'⟩
    · exact False.elim (hxa rfl)
    · exact False.elim (hxa' rfl)
  · rintro ⟨hxa, hx⟩
    have hxa' : x ≠ a' := fun h ↦ ha'_all (h ▸ freeVars_subset_allVars φ hx)
    exact ⟨hxa, hxa', Or.inl (Or.inl hx)⟩
@[simp] lemma freeVars_uniqueExists : (uniqueExists a φ).freeVars = φ.freeVars.erase a := by
  simp [uniqueExists_def]
@[simp] lemma freeVars_pointwisePred : φ.pointwisePred.freeVars = φ.freeVars := by
  simp [pointwisePred_def]
@[simp] lemma freeVars_correct : φ.correct.freeVars = φ.freeVars := by simp [correct_def]
@[simp] lemma freeVars_unaryPred : (unaryPred P hP t : Formula Sig Point Val).freeVars =
    t.freeVars := by
  rw [unaryPred_def, freeVars_pred]
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.Subset.rfl) ?_
  have hpos : 0 < Sig.arity P := by omega
  exact Finset.subset_biUnion_of_mem (fun _ : Fin (Sig.arity P) ↦ t.freeVars)
    (Finset.mem_univ (⟨0, hpos⟩ : Fin (Sig.arity P)))
@[simp] lemma freeVars_correctUnary : (correctUnary P hP : Formula Sig Point Val).freeVars = ∅ := by
  simp [correctUnary_def]

@[simp] lemma hasFreeFVar_tvF : (tvF : Formula Sig Point Val).hasFreeFVar = false := by
  simp [tvF_def]
@[simp] lemma hasFreeFVar_tvT : (tvT : Formula Sig Point Val).hasFreeFVar = false := by
  simp [tvT_def]
@[simp] lemma hasFreeFVar_neq : (neq t₁ t₂ : Formula Sig Point Val).hasFreeFVar = false := by
  simp [neq_def]
@[simp] lemma hasFreeFVar_conj :
    (φ.conj ψ).hasFreeFVar = (φ.hasFreeFVar || ψ.hasFreeFVar) := by
  simp [conj_def]
@[simp] lemma hasFreeFVar_modF : φ.modF.hasFreeFVar = φ.hasFreeFVar := by simp [modF_def]
@[simp] lemma hasFreeFVar_modB : φ.modB.hasFreeFVar = φ.hasFreeFVar := by
  simp [modB_def, modF_def]
@[simp] lemma hasFreeFVar_modTB : φ.modTB.hasFreeFVar = φ.hasFreeFVar := by simp [modTB_def]
@[simp] lemma hasFreeFVar_modTF : φ.modTF.hasFreeFVar = φ.hasFreeFVar := by
  simp [modTF_def, modF_def]
@[simp] lemma hasFreeFVar_modFB : φ.modFB.hasFreeFVar = φ.hasFreeFVar := by simp [modFB_def]
@[simp] lemma hasFreeFVar_weakImp :
    (φ.weakImp ψ).hasFreeFVar = (φ.hasFreeFVar || ψ.hasFreeFVar) := by
  simp [weakImp_def]
@[simp] lemma hasFreeFVar_strongImp :
    (φ.strongImp ψ).hasFreeFVar = (φ.hasFreeFVar || ψ.hasFreeFVar) := by
  simp [strongImp_def]
@[simp] lemma hasFreeFVar_literalEq :
    (φ.literalEq ψ).hasFreeFVar = (φ.hasFreeFVar || ψ.hasFreeFVar) := by
  simp only [literalEq_def, hasFreeFVar_disj, hasFreeFVar_conj, hasFreeFVar_modT, hasFreeFVar_modB,
    hasFreeFVar_modF]
  cases φ.hasFreeFVar <;> cases ψ.hasFreeFVar <;> rfl
@[simp] lemma hasFreeFVar_all : (all a φ).hasFreeFVar = φ.hasFreeFVar := by simp [all_def]
@[simp] lemma hasFreeFVar_everyone : φ.everyone.hasFreeFVar = φ.hasFreeFVar := by
  simp [everyone_def]
@[simp] lemma hasFreeFVar_coquorum : φ.coquorum.hasFreeFVar = φ.hasFreeFVar := by
  simp [coquorum_def]
@[simp] lemma hasFreeFVar_quorumBox : φ.quorumBox.hasFreeFVar = φ.hasFreeFVar := by
  simp [quorumBox_def]
@[simp] lemma hasFreeFVar_coquorumDia : φ.coquorumDia.hasFreeFVar = φ.hasFreeFVar := by
  simp [coquorumDia_def]
@[simp] lemma hasFreeFVar_someoneAll : φ.someoneAll.hasFreeFVar = φ.hasFreeFVar := by
  simp [someoneAll_def]
@[simp] lemma hasFreeFVar_everyoneAll : φ.everyoneAll.hasFreeFVar = φ.hasFreeFVar := by
  simp [everyoneAll_def]
@[simp] lemma hasFreeFVar_sometime : φ.sometime.hasFreeFVar = false := by simp [sometime_def]
@[simp] lemma hasFreeFVar_forever : φ.forever.hasFreeFVar = false := by simp [forever_def]
@[simp] lemma hasFreeFVar_foreverNaive : φ.foreverNaive.hasFreeFVar = false := by
  simp [foreverNaive_def]
@[simp] lemma hasFreeFVar_infinitely : φ.infinitely.hasFreeFVar = false := by
  simp [infinitely_def]
@[simp] lemma hasFreeFVar_finally : φ.«finally».hasFreeFVar = false := by simp [finally_def]
@[simp] lemma hasFreeFVar_recent : φ.recent.hasFreeFVar = false := by simp [recent_def]
@[simp] lemma hasFreeFVar_urecent : φ.urecent.hasFreeFVar = false := by simp [urecent_def]
@[simp] lemma hasFreeFVar_mru : (mru a φ t).hasFreeFVar = false := by simp [mru_def]
@[simp] lemma hasFreeFVar_affineExists : (affineExists a φ).hasFreeFVar = φ.hasFreeFVar := by
  rw [affineExists_def]; simp
@[simp] lemma hasFreeFVar_uniqueExists : (uniqueExists a φ).hasFreeFVar = φ.hasFreeFVar := by
  simp [uniqueExists_def]
@[simp] lemma hasFreeFVar_pointwisePred : φ.pointwisePred.hasFreeFVar = φ.hasFreeFVar := by
  simp [pointwisePred_def]
@[simp] lemma hasFreeFVar_correct : φ.correct.hasFreeFVar = φ.hasFreeFVar := by
  simp [correct_def]
@[simp] lemma hasFreeFVar_unaryPred :
    (unaryPred P hP t : Formula Sig Point Val).hasFreeFVar = false := by simp [unaryPred_def]
@[simp] lemma hasFreeFVar_correctUnary :
    (correctUnary P hP : Formula Sig Point Val).hasFreeFVar = false := by simp [correctUnary_def]

@[simp] lemma isClosed_tvF : (tvF : Formula Sig Point Val).IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_tvT : (tvT : Formula Sig Point Val).IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_neq :
    (neq t₁ t₂ : Formula Sig Point Val).IsClosed ↔ t₁.freeVars = ∅ ∧ t₂.freeVars = ∅ := by
  simp [isClosed_iff, Finset.union_eq_empty]
@[simp] lemma isClosed_conj : (φ.conj ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by
  simp [isClosed_iff]; tauto
@[simp] lemma isClosed_modF : φ.modF.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_modB : φ.modB.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_modTB : φ.modTB.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_modTF : φ.modTF.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_modFB : φ.modFB.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_weakImp : (φ.weakImp ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by
  simp [isClosed_iff]; tauto
@[simp] lemma isClosed_strongImp : (φ.strongImp ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by
  simp [isClosed_iff]; tauto
@[simp] lemma isClosed_literalEq : (φ.literalEq ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by
  simp [isClosed_iff]; tauto
@[simp] lemma isClosed_all :
    (all a φ).IsClosed ↔ φ.freeVars ⊆ {a} ∧ φ.hasFreeFVar = false := by
  simp [all_def]
@[simp] lemma isClosed_everyone : φ.everyone.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_coquorum : φ.coquorum.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_quorumBox : φ.quorumBox.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_coquorumDia : φ.coquorumDia.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_someoneAll : φ.someoneAll.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_everyoneAll : φ.everyoneAll.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_sometime : φ.sometime.IsClosed ↔ φ.freeVars = ∅ := by simp [isClosed_iff]
@[simp] lemma isClosed_forever : φ.forever.IsClosed ↔ φ.freeVars = ∅ := by simp [isClosed_iff]
@[simp] lemma isClosed_foreverNaive : φ.foreverNaive.IsClosed ↔ φ.freeVars = ∅ := by
  simp [isClosed_iff]
@[simp] lemma isClosed_infinitely : φ.infinitely.IsClosed ↔ φ.freeVars = ∅ := by
  simp [isClosed_iff]
@[simp] lemma isClosed_finally : φ.«finally».IsClosed ↔ φ.freeVars = ∅ := by
  simp [isClosed_iff]
@[simp] lemma isClosed_recent : φ.recent.IsClosed ↔ φ.freeVars = ∅ := by simp [isClosed_iff]
@[simp] lemma isClosed_urecent : φ.urecent.IsClosed ↔ φ.freeVars = ∅ := by simp [isClosed_iff]
@[simp] lemma isClosed_mru_val (v : Val) : (mru a φ (.val v)).IsClosed ↔ φ.freeVars ⊆ {a} := by
  simp [isClosed_iff, Finset.erase_eq_empty_iff, Finset.subset_singleton_iff]
@[simp] lemma isClosed_affineExists :
    (affineExists a φ).IsClosed ↔ φ.freeVars ⊆ {a} ∧ φ.hasFreeFVar = false := by
  simp [isClosed_iff, Finset.erase_eq_empty_iff, Finset.subset_singleton_iff]
@[simp] lemma isClosed_uniqueExists :
    (uniqueExists a φ).IsClosed ↔ φ.freeVars ⊆ {a} ∧ φ.hasFreeFVar = false := by
  simp [uniqueExists_def]
@[simp] lemma isClosed_pointwisePred : φ.pointwisePred.IsClosed ↔ φ.IsClosed := by
  simp [isClosed_iff]
@[simp] lemma isClosed_correct : φ.correct.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]
@[simp] lemma isClosed_unaryPred :
    (unaryPred P hP t : Formula Sig Point Val).IsClosed ↔ t.freeVars = ∅ := by
  simp [isClosed_iff]
@[simp] lemma isClosed_correctUnary : (correctUnary P hP : Formula Sig Point Val).IsClosed := by
  simp [isClosed_iff]

end DerivedVariableAPI

section DerivedPolarityAndGuardedness

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t t₁ t₂ : Term Val)
  (P : Sig.PredSymb) (hP : Sig.arity P = 1)

@[simp] lemma isPositive_tvF : (tvF : Formula Sig Point Val).IsPositive := by simp [tvF_def]
@[simp] lemma isNegative_tvF : (tvF : Formula Sig Point Val).IsNegative := by simp [tvF_def]
@[simp] lemma isPositive_tvT : (tvT : Formula Sig Point Val).IsPositive := by simp [tvT_def]
@[simp] lemma isNegative_tvT : (tvT : Formula Sig Point Val).IsNegative := by simp [tvT_def]
@[simp] lemma isPositive_neq : (neq t₁ t₂ : Formula Sig Point Val).IsPositive := by simp [neq_def]
@[simp] lemma isNegative_neq : (neq t₁ t₂ : Formula Sig Point Val).IsNegative := by simp [neq_def]
@[simp] lemma isPositive_conj : (φ.conj ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := by
  simp [conj_def]
@[simp] lemma isNegative_conj : (φ.conj ψ).IsNegative ↔ φ.IsNegative ∧ ψ.IsNegative := by
  simp [conj_def]
@[simp] lemma isPositive_modF : φ.modF.IsPositive ↔ φ.IsNegative := by rfl
@[simp] lemma isNegative_modF : φ.modF.IsNegative ↔ φ.IsPositive := by rfl
@[simp] lemma isPositive_modB : φ.modB.IsPositive ↔ φ.hasFreeFVar = false := by
  rw [modB_def]
  simp only [isPositive_conj, isPositive_neg, isNegative_modT, isNegative_modF]
  rw [and_comm]
  exact isPositive_and_isNegative_iff_hasFreeFVar_eq_false φ
@[simp] lemma isNegative_modB : φ.modB.IsNegative ↔ φ.hasFreeFVar = false := by
  simp [modB_def, isPositive_and_isNegative_iff_hasFreeFVar_eq_false]
@[simp] lemma isPositive_modTB : φ.modTB.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_modTB : φ.modTB.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_modTF : φ.modTF.IsPositive ↔ φ.hasFreeFVar = false := by
  simp [modTF_def, isPositive_and_isNegative_iff_hasFreeFVar_eq_false]
@[simp] lemma isNegative_modTF : φ.modTF.IsNegative ↔ φ.hasFreeFVar = false := by
  rw [modTF_def]
  simp only [isNegative_disj, isNegative_modT, isNegative_modF]
  rw [and_comm]
  exact isPositive_and_isNegative_iff_hasFreeFVar_eq_false φ
@[simp] lemma isPositive_modFB : φ.modFB.IsPositive ↔ φ.hasFreeFVar = false := by
  simp only [modFB_def, isPositive_disj, isPositive_modF, isPositive_modB,
    ← isPositive_and_isNegative_iff_hasFreeFVar_eq_false]
  tauto
@[simp] lemma isNegative_modFB : φ.modFB.IsNegative ↔ φ.hasFreeFVar = false := by
  simp only [modFB_def, isNegative_disj, isNegative_modF, isNegative_modB,
    ← isPositive_and_isNegative_iff_hasFreeFVar_eq_false]
  tauto
@[simp] lemma isPositive_weakImp : (φ.weakImp ψ).IsPositive ↔ φ.IsNegative ∧ ψ.IsPositive := by
  simp [weakImp_def]
@[simp] lemma isNegative_weakImp : (φ.weakImp ψ).IsNegative ↔ φ.IsPositive ∧ ψ.IsNegative := by
  simp [weakImp_def]
@[simp] lemma isPositive_strongImp :
    (φ.strongImp ψ).IsPositive ↔ φ.IsNegative ∧ ψ.IsPositive := by
  simp [strongImp_def]
@[simp] lemma isNegative_strongImp :
    (φ.strongImp ψ).IsNegative ↔ φ.IsPositive ∧ ψ.IsNegative := by
  simp [strongImp_def]
@[simp] lemma isPositive_all : (all a φ).IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_all : (all a φ).IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_everyone : φ.everyone.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_everyone : φ.everyone.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_coquorum : φ.coquorum.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_coquorum : φ.coquorum.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_quorumBox : φ.quorumBox.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_quorumBox : φ.quorumBox.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_coquorumDia : φ.coquorumDia.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_coquorumDia : φ.coquorumDia.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_someoneAll : φ.someoneAll.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_someoneAll : φ.someoneAll.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_everyoneAll : φ.everyoneAll.IsPositive ↔ φ.IsPositive := by rfl
@[simp] lemma isNegative_everyoneAll : φ.everyoneAll.IsNegative ↔ φ.IsNegative := by rfl
@[simp] lemma isPositive_sometime : φ.sometime.IsPositive := by simp [sometime_def]
@[simp] lemma isNegative_sometime : φ.sometime.IsNegative := by simp [sometime_def]
@[simp] lemma isPositive_forever : φ.forever.IsPositive := by simp [forever_def]
@[simp] lemma isNegative_forever : φ.forever.IsNegative := by simp [forever_def]
@[simp] lemma isPositive_foreverNaive : φ.foreverNaive.IsPositive := by simp [foreverNaive_def]
@[simp] lemma isNegative_foreverNaive : φ.foreverNaive.IsNegative := by simp [foreverNaive_def]
@[simp] lemma isPositive_infinitely : φ.infinitely.IsPositive := by simp [infinitely_def]
@[simp] lemma isNegative_infinitely : φ.infinitely.IsNegative := by simp [infinitely_def]
@[simp] lemma isPositive_finally : φ.«finally».IsPositive := by simp [finally_def]
@[simp] lemma isNegative_finally : φ.«finally».IsNegative := by simp [finally_def]
@[simp] lemma isPositive_recent : φ.recent.IsPositive := by simp [recent_def]
@[simp] lemma isNegative_recent : φ.recent.IsNegative := by simp [recent_def]
@[simp] lemma isPositive_urecent : φ.urecent.IsPositive := by simp [urecent_def]
@[simp] lemma isNegative_urecent : φ.urecent.IsNegative := by simp [urecent_def]
@[simp] lemma isPositive_mru : (mru a φ t).IsPositive := by simp [mru_def]
@[simp] lemma isNegative_mru : (mru a φ t).IsNegative := by simp [mru_def]

@[simp] lemma allMuPositive_tvF : (tvF : Formula Sig Point Val).AllMuPositive := by trivial
@[simp] lemma allMuPositive_tvT : (tvT : Formula Sig Point Val).AllMuPositive := by trivial
@[simp] lemma allMuPositive_neq : (neq t₁ t₂ : Formula Sig Point Val).AllMuPositive := by trivial
@[simp] lemma allMuPositive_conj :
    (φ.conj ψ).AllMuPositive ↔ φ.AllMuPositive ∧ ψ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_modF : φ.modF.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_modB : φ.modB.AllMuPositive ↔ φ.AllMuPositive := by
  simp [modB_def]
@[simp] lemma allMuPositive_modTB : φ.modTB.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_modTF : φ.modTF.AllMuPositive ↔ φ.AllMuPositive := by
  simp [modTF_def]
@[simp] lemma allMuPositive_modFB : φ.modFB.AllMuPositive ↔ φ.AllMuPositive := by
  simp [modFB_def]
@[simp] lemma allMuPositive_weakImp :
    (φ.weakImp ψ).AllMuPositive ↔ φ.AllMuPositive ∧ ψ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_strongImp :
    (φ.strongImp ψ).AllMuPositive ↔ φ.AllMuPositive ∧ ψ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_literalEq :
    (φ.literalEq ψ).AllMuPositive ↔ φ.AllMuPositive ∧ ψ.AllMuPositive := by
  simp only [literalEq_def, allMuPositive_disj, allMuPositive_conj, allMuPositive_modT,
    allMuPositive_modB, allMuPositive_modF]; tauto
@[simp] lemma allMuPositive_all : (all a φ).AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_everyone : φ.everyone.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_coquorum : φ.coquorum.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_quorumBox : φ.quorumBox.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_coquorumDia : φ.coquorumDia.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_someoneAll : φ.someoneAll.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_everyoneAll : φ.everyoneAll.AllMuPositive ↔ φ.AllMuPositive := by rfl
@[simp] lemma allMuPositive_sometime :
    φ.sometime.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by
  simp [sometime_def]
@[simp] lemma allMuPositive_forever :
    φ.forever.AllMuPositive ↔ φ.IsNegative ∧ φ.AllMuPositive := by
  simp [forever_def]
@[simp] lemma allMuPositive_foreverNaive :
    φ.foreverNaive.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by
  simp [foreverNaive_def]
@[simp] lemma allMuPositive_infinitely :
    φ.infinitely.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by
  simp [infinitely_def]
@[simp] lemma allMuPositive_finally :
    φ.«finally».AllMuPositive ↔ φ.IsNegative ∧ φ.AllMuPositive := by
  simp [finally_def]
@[simp] lemma allMuPositive_recent :
    φ.recent.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by
  simp [recent_def]
@[simp] lemma allMuPositive_urecent :
    φ.urecent.AllMuPositive ↔ φ.IsPositive ∧ φ.AllMuPositive := by
  simp [urecent_def]
@[simp] lemma allMuPositive_mru :
    (mru a φ t).AllMuPositive ↔ φ.hasFreeFVar = false ∧ φ.AllMuPositive := by
  simp [mru_def, isPositive_and_isNegative_iff_hasFreeFVar_eq_false]
@[simp] lemma allMuPositive_affineExists : (affineExists a φ).AllMuPositive ↔ φ.AllMuPositive := by
  rw [affineExists_def]; simp [and_self]
@[simp] lemma allMuPositive_uniqueExists : (uniqueExists a φ).AllMuPositive ↔ φ.AllMuPositive := by
  simp [uniqueExists_def]
@[simp] lemma allMuPositive_pointwisePred : φ.pointwisePred.AllMuPositive ↔ φ.AllMuPositive := by
  simp [pointwisePred_def, and_self]
@[simp] lemma allMuPositive_correct : φ.correct.AllMuPositive ↔ φ.AllMuPositive := by
  simp [correct_def]
@[simp] lemma allMuPositive_unaryPred :
    (unaryPred P hP t : Formula Sig Point Val).AllMuPositive := by
  rw [unaryPred_def]; trivial
@[simp] lemma allMuPositive_correctUnary :
    (correctUnary P hP : Formula Sig Point Val).AllMuPositive := by
  simp [correctUnary_def]

@[simp] lemma isQuorumGuarded_tvF : (tvF : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_tvT : (tvT : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_neq :
    (neq t₁ t₂ : Formula Sig Point Val).IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_conj :
    (φ.conj ψ).IsQuorumGuarded = (φ.IsQuorumGuarded && ψ.IsQuorumGuarded) := by rfl
@[simp] lemma isQuorumGuarded_modF : φ.modF.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_modB : φ.modB.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [modB_def, Bool.and_self]
@[simp] lemma isQuorumGuarded_modTB : φ.modTB.IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_modTF : φ.modTF.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [modTF_def, Bool.and_self]
@[simp] lemma isQuorumGuarded_modFB : φ.modFB.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [modFB_def, Bool.and_self]
@[simp] lemma isQuorumGuarded_weakImp :
    (φ.weakImp ψ).IsQuorumGuarded = (φ.IsQuorumGuarded && ψ.IsQuorumGuarded) := by rfl
@[simp] lemma isQuorumGuarded_strongImp :
    (φ.strongImp ψ).IsQuorumGuarded = (φ.IsQuorumGuarded && ψ.IsQuorumGuarded) := by rfl
@[simp] lemma isQuorumGuarded_literalEq :
    (φ.literalEq ψ).IsQuorumGuarded = (φ.IsQuorumGuarded && ψ.IsQuorumGuarded) := by
  simp only [literalEq_def, isQuorumGuarded_disj, isQuorumGuarded_conj, isQuorumGuarded_modT,
    isQuorumGuarded_modB, isQuorumGuarded_modF]
  cases φ.IsQuorumGuarded <;> cases ψ.IsQuorumGuarded <;> rfl
@[simp] lemma isQuorumGuarded_all : (all a φ).IsQuorumGuarded = φ.IsQuorumGuarded := by rfl
@[simp] lemma isQuorumGuarded_everyone : φ.everyone.IsQuorumGuarded = false := by rfl
@[simp] lemma isQuorumGuarded_coquorum : φ.coquorum.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_quorumBox : φ.quorumBox.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_coquorumDia : φ.coquorumDia.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_someoneAll : φ.someoneAll.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_everyoneAll : φ.everyoneAll.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_sometime : φ.sometime.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [sometime_def]
@[simp] lemma isQuorumGuarded_forever : φ.forever.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [forever_def]
@[simp] lemma isQuorumGuarded_foreverNaive :
    φ.foreverNaive.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [foreverNaive_def]
@[simp] lemma isQuorumGuarded_infinitely : φ.infinitely.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [infinitely_def]
@[simp] lemma isQuorumGuarded_finally : φ.«finally».IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [finally_def]
@[simp] lemma isQuorumGuarded_recent : φ.recent.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [recent_def]
@[simp] lemma isQuorumGuarded_urecent : φ.urecent.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [urecent_def]
@[simp] lemma isQuorumGuarded_mru : (mru a φ t).IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [mru_def, Bool.and_self]
@[simp] lemma isQuorumGuarded_affineExists :
    (affineExists a φ).IsQuorumGuarded = φ.IsQuorumGuarded := by
  rw [affineExists_def]; simp [Bool.and_self]
@[simp] lemma isQuorumGuarded_uniqueExists :
    (uniqueExists a φ).IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [uniqueExists_def, Bool.and_self]
@[simp] lemma isQuorumGuarded_pointwisePred : φ.pointwisePred.IsQuorumGuarded = true := by rfl
@[simp] lemma isQuorumGuarded_correct : φ.correct.IsQuorumGuarded = φ.IsQuorumGuarded := by
  simp [correct_def]
@[simp] lemma isQuorumGuarded_unaryPred :
    (unaryPred P hP t : Formula Sig Point Val).IsQuorumGuarded = true := by
  rw [unaryPred_def]; rfl
@[simp] lemma isQuorumGuarded_correctUnary :
    (correctUnary P hP : Formula Sig Point Val).IsQuorumGuarded = true := by rfl

end DerivedPolarityAndGuardedness

section DerivedSubstAndMap

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (v : Val) (t₁ t₂ : Term Val)
  (P : Sig.PredSymb) (hP : Sig.arity P = 1) (h : Signature.Hom Sig₁ Sig₂)

@[simp] lemma substVarVal_tvF : (tvF : Formula Sig Point Val).substVarVal a v = .tvF := by
  simp [tvF_def]
@[simp] lemma substVarVal_tvT : (tvT : Formula Sig Point Val).substVarVal a v = .tvT := by
  simp [tvT_def]
@[simp] lemma substVarVal_neq : (neq t₁ t₂ : Formula Sig Point Val).substVarVal a v =
    neq (t₁.substVar a (.val v)) (t₂.substVar a (.val v)) := by
  simp [neq_def]
@[simp] lemma substVarVal_conj :
    (φ.conj ψ).substVarVal a v = (φ.substVarVal a v).conj (ψ.substVarVal a v) := by
  simp [conj_def]
@[simp] lemma substVarVal_modF : φ.modF.substVarVal a v = (φ.substVarVal a v).modF := by
  simp [modF_def]
@[simp] lemma substVarVal_modB : φ.modB.substVarVal a v = (φ.substVarVal a v).modB := by
  simp [modB_def]
@[simp] lemma substVarVal_modTB : φ.modTB.substVarVal a v = (φ.substVarVal a v).modTB := by
  simp [modTB_def]
@[simp] lemma substVarVal_modTF : φ.modTF.substVarVal a v = (φ.substVarVal a v).modTF := by
  simp [modTF_def]
@[simp] lemma substVarVal_modFB : φ.modFB.substVarVal a v = (φ.substVarVal a v).modFB := by
  simp [modFB_def]
@[simp] lemma substVarVal_weakImp :
    (φ.weakImp ψ).substVarVal a v = (φ.substVarVal a v).weakImp (ψ.substVarVal a v) := by
  simp [weakImp_def]
@[simp] lemma substVarVal_strongImp :
    (φ.strongImp ψ).substVarVal a v = (φ.substVarVal a v).strongImp (ψ.substVarVal a v) := by
  simp [strongImp_def]
@[simp] lemma substVarVal_literalEq :
    (φ.literalEq ψ).substVarVal a v = (φ.substVarVal a v).literalEq (ψ.substVarVal a v) := by
  simp [literalEq_def]
@[simp] lemma substVarVal_all (y : VarSymb) : (all y φ).substVarVal a v =
    if y = a then all y φ else all y (φ.substVarVal a v) := by
  rw [all_def, substVarVal_neg, substVarVal_exists]; split_ifs <;> simp [all_def]
@[simp] lemma substVarVal_everyone :
    φ.everyone.substVarVal a v = (φ.substVarVal a v).everyone := by
  simp [everyone_def]
@[simp] lemma substVarVal_coquorum :
    φ.coquorum.substVarVal a v = (φ.substVarVal a v).coquorum := by
  simp [coquorum_def]
@[simp] lemma substVarVal_quorumBox :
    φ.quorumBox.substVarVal a v = (φ.substVarVal a v).quorumBox := by
  simp [quorumBox_def]
@[simp] lemma substVarVal_coquorumDia :
    φ.coquorumDia.substVarVal a v = (φ.substVarVal a v).coquorumDia := by
  simp [coquorumDia_def]
@[simp] lemma substVarVal_someoneAll :
    φ.someoneAll.substVarVal a v = (φ.substVarVal a v).someoneAll := by
  simp [someoneAll_def]
@[simp] lemma substVarVal_everyoneAll :
    φ.everyoneAll.substVarVal a v = (φ.substVarVal a v).everyoneAll := by
  simp [everyoneAll_def]
@[simp] lemma substVarVal_sometime :
    φ.sometime.substVarVal a v = (φ.substVarVal a v).sometime := by
  simp [sometime_def]
@[simp] lemma substVarVal_forever :
    φ.forever.substVarVal a v = (φ.substVarVal a v).forever := by
  simp [forever_def]
@[simp] lemma substVarVal_foreverNaive :
    φ.foreverNaive.substVarVal a v = (φ.substVarVal a v).foreverNaive := by
  simp [foreverNaive_def]
@[simp] lemma substVarVal_infinitely :
    φ.infinitely.substVarVal a v = (φ.substVarVal a v).infinitely := by
  simp [infinitely_def]
@[simp] lemma substVarVal_finally :
    φ.«finally».substVarVal a v = (φ.substVarVal a v).«finally» := by
  simp [finally_def]
@[simp] lemma substVarVal_recent :
    φ.recent.substVarVal a v = (φ.substVarVal a v).recent := by
  simp [recent_def]
@[simp] lemma substVarVal_urecent :
    φ.urecent.substVarVal a v = (φ.substVarVal a v).urecent := by
  simp [urecent_def]
@[simp] lemma substVarVal_pointwisePred :
    φ.pointwisePred.substVarVal a v = (φ.substVarVal a v).pointwisePred := by
  simp [pointwisePred_def]
@[simp] lemma substVarVal_correct :
    φ.correct.substVarVal a v = (φ.substVarVal a v).correct := by
  simp [correct_def]
@[simp] lemma substVarVal_unaryPred (t : Term Val) :
    (unaryPred P hP t : Formula Sig Point Val).substVarVal a v =
      unaryPred P hP (t.substVar a (.val v)) := by
  simp [unaryPred_def]

/-- Value substitution into `mru a φ t` at an outer variable `b` disjoint from `φ.allVars`
reduces to substituting `b ↦ v` into the target term `t`. -/
theorem substVarVal_mru_of_disjoint {a b : VarSymb} {φ : Formula Sig Point Val} {t : Term Val}
    (hb : b ∉ φ.allVars) (hdisj : Disjoint φ.allVars t.freeVars) (v : Val) :
    (mru a φ t).substVarVal b v = mru a φ (t.substVar b (.val v)) := by
  rw [mru_def, mru_def, substVarVal_mu, substVarVal_yesterday, substVarVal_disj, substVarVal_modT,
    substVarVal_conj, substVarVal_neg, substVarVal_modT, substVarVal_fvar,
    substVarTerm_substVarVal_of_disjoint hb hdisj v]
  congr 4
  by_cases hba : a = b
  · subst hba; simp
  · rw [substVarVal_exists_ne b v φ hba,
      substVarVal_eq_self_of_notMem (fun hm ↦ hb (freeVars_subset_allVars φ hm)) v]

/-- Specialization of `substVarVal_mru_of_disjoint` when the target term is the single variable
`Term.var b` not occurring in `φ.allVars`. -/
theorem substVarVal_mru_var {a b : VarSymb} {φ : Formula Sig Point Val} (hb : b ∉ φ.allVars)
    (v : Val) : (mru a φ (.var b)).substVarVal b v = mru a φ (.val v) := by
  have hdisj : Disjoint φ.allVars (Term.var b : Term Val).freeVars := by simp [hb]
  simpa using substVarVal_mru_of_disjoint hb hdisj v

@[simp] lemma map_tvF : (tvF : Formula Sig₁ Point Val).map h = .tvF := by rfl
@[simp] lemma map_tvT : (tvT : Formula Sig₁ Point Val).map h = .tvT := by rfl
@[simp] lemma map_neq : (neq t₁ t₂ : Formula Sig₁ Point Val).map h = neq t₁ t₂ := by rfl
@[simp] lemma map_conj (φ₁ φ₂ : Formula Sig₁ Point Val) :
    (φ₁.conj φ₂).map h = (φ₁.map h).conj (φ₂.map h) := by rfl
@[simp] lemma map_modF (φ₁ : Formula Sig₁ Point Val) : φ₁.modF.map h = (φ₁.map h).modF := by rfl
@[simp] lemma map_modB (φ₁ : Formula Sig₁ Point Val) : φ₁.modB.map h = (φ₁.map h).modB := by rfl
@[simp] lemma map_modTB (φ₁ : Formula Sig₁ Point Val) :
    φ₁.modTB.map h = (φ₁.map h).modTB := by rfl
@[simp] lemma map_modTF (φ₁ : Formula Sig₁ Point Val) :
    φ₁.modTF.map h = (φ₁.map h).modTF := by rfl
@[simp] lemma map_modFB (φ₁ : Formula Sig₁ Point Val) :
    φ₁.modFB.map h = (φ₁.map h).modFB := by rfl
@[simp] lemma map_weakImp (φ₁ φ₂ : Formula Sig₁ Point Val) :
    (φ₁.weakImp φ₂).map h = (φ₁.map h).weakImp (φ₂.map h) := by rfl
@[simp] lemma map_strongImp (φ₁ φ₂ : Formula Sig₁ Point Val) :
    (φ₁.strongImp φ₂).map h = (φ₁.map h).strongImp (φ₂.map h) := by rfl
@[simp] lemma map_literalEq (φ₁ φ₂ : Formula Sig₁ Point Val) :
    (φ₁.literalEq φ₂).map h = (φ₁.map h).literalEq (φ₂.map h) := by rfl
@[simp] lemma map_all (φ₁ : Formula Sig₁ Point Val) : (all a φ₁).map h = all a (φ₁.map h) := by rfl
@[simp] lemma map_everyone (φ₁ : Formula Sig₁ Point Val) :
    φ₁.everyone.map h = (φ₁.map h).everyone := by rfl
@[simp] lemma map_coquorum (φ₁ : Formula Sig₁ Point Val) :
    φ₁.coquorum.map h = (φ₁.map h).coquorum := by rfl
@[simp] lemma map_quorumBox (φ₁ : Formula Sig₁ Point Val) :
    φ₁.quorumBox.map h = (φ₁.map h).quorumBox := by rfl
@[simp] lemma map_coquorumDia (φ₁ : Formula Sig₁ Point Val) :
    φ₁.coquorumDia.map h = (φ₁.map h).coquorumDia := by rfl
@[simp] lemma map_someoneAll (φ₁ : Formula Sig₁ Point Val) :
    φ₁.someoneAll.map h = (φ₁.map h).someoneAll := by rfl
@[simp] lemma map_everyoneAll (φ₁ : Formula Sig₁ Point Val) :
    φ₁.everyoneAll.map h = (φ₁.map h).everyoneAll := by rfl
@[simp] lemma map_sometime (φ₁ : Formula Sig₁ Point Val) :
    φ₁.sometime.map h = (φ₁.map h).sometime := by rfl
@[simp] lemma map_forever (φ₁ : Formula Sig₁ Point Val) :
    φ₁.forever.map h = (φ₁.map h).forever := by rfl
@[simp] lemma map_foreverNaive (φ₁ : Formula Sig₁ Point Val) :
    φ₁.foreverNaive.map h = (φ₁.map h).foreverNaive := by rfl
@[simp] lemma map_infinitely (φ₁ : Formula Sig₁ Point Val) :
    φ₁.infinitely.map h = (φ₁.map h).infinitely := by rfl
@[simp] lemma map_finally (φ₁ : Formula Sig₁ Point Val) :
    φ₁.«finally».map h = (φ₁.map h).«finally» := by rfl
@[simp] lemma map_recent (φ₁ : Formula Sig₁ Point Val) :
    φ₁.recent.map h = (φ₁.map h).recent := by rfl
@[simp] lemma map_urecent (φ₁ : Formula Sig₁ Point Val) :
    φ₁.urecent.map h = (φ₁.map h).urecent := by rfl
@[simp] lemma map_mru (φ₁ : Formula Sig₁ Point Val) (t : Term Val) :
    (mru a φ₁ t).map h = mru a (φ₁.map h) t := by
  simp [mru_def, substVarTerm_map]
@[simp] lemma map_affineExists (φ₁ : Formula Sig₁ Point Val) :
    (affineExists a φ₁).map h = affineExists a (φ₁.map h) := by
  simp [affineExists_def, allVars_map, substVarTerm_map]
@[simp] lemma map_uniqueExists (φ₁ : Formula Sig₁ Point Val) :
    (uniqueExists a φ₁).map h = uniqueExists a (φ₁.map h) := by
  simp [uniqueExists_def]
@[simp] lemma map_pointwisePred (φ₁ : Formula Sig₁ Point Val) :
    φ₁.pointwisePred.map h = (φ₁.map h).pointwisePred := by rfl
@[simp] lemma map_correct (φ₁ : Formula Sig₁ Point Val) :
    φ₁.correct.map h = (φ₁.map h).correct := by rfl
@[simp] lemma map_unaryPred (P : Sig₁.PredSymb) (hP : Sig₁.arity P = 1) (t : Term Val) :
    (unaryPred P hP t : Formula Sig₁ Point Val).map h =
      unaryPred (h P) ((h.arity_map P).trans hP) t := by
  simp [unaryPred_def]
@[simp] lemma map_correctUnary (P : Sig₁.PredSymb) (hP : Sig₁.arity P = 1) :
    (correctUnary P hP : Formula Sig₁ Point Val).map h =
      correctUnary (h P) ((h.arity_map P).trans hP) := by
  simp [correctUnary_def]

end DerivedSubstAndMap

end DerivedOperators

end Formula

end CoalitionLogic
