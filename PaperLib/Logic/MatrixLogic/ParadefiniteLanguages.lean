module

public import PaperLib.Logic.MatrixLogic.Calculi
public import PaperLib.Logic.MatrixLogic.LeibnizCongruence
public import PaperLib.Order.Lattice.InvolutiveStone
public import PaperLib.Order.Lattice.InvolutiveStoneFinite
public import PaperLib.Order.Heyting.DeMorganHeyting.Models

/-!
# Propositional Signatures, Structures, and Matrices for Paradefinite Logics

Algebraic propositional signatures (`FirstOrder.Language.{0, 0}`), term constructors, canonical
language homomorphisms, algebraic `Language.Structure` interpretations, logical matrices over
four-valued De Morgan and six-valued perfect paradefinite algebras, and monadicity separator
witnesses under standard Lean axioms.

## Main declarations

- **Signatures, constructors, and embeddings**:
  `MatrixLogic.boundedLatticeLang`, `MatrixLogic.deMorganLang`,
  `MatrixLogic.involutiveStoneLang`, `MatrixLogic.ppLang`,
  `MatrixLogic.deMorganImpLang`, `MatrixLogic.ppImpLang`,
  `MatrixLogic.bLToDM`, `MatrixLogic.dmToIS`, `MatrixLogic.dmToPP`,
  `MatrixLogic.dmToDMImp`, `MatrixLogic.dmImpToPPImp`, `MatrixLogic.ppToPPImp`,
  `MatrixLogic.SetSetRule.mapLanguage`.
- **Canonical structures**:
  `MatrixLogic.instBoundedLatticeLangStructure`, `MatrixLogic.instDeMorganLangStructure`,
  `MatrixLogic.instInvolutiveStoneLangStructure`, `MatrixLogic.instPPLangStructure`,
  `MatrixLogic.instDeMorganImpLangStructure`, `MatrixLogic.instPPImpLangStructure`.
- **Logical matrices and monadicity**:
  `MatrixLogic.fdeMatrix`, `MatrixLogic.clMatrix`, `MatrixLogic.ppSixMatrix`,
  `MatrixLogic.ppThreeTopMatrix`, `MatrixLogic.fdeMatrix_isMonadic`,
  `MatrixLogic.ppSixMatrix_isMonadic`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic


section Signatures

/-- Nullary constant symbols $\{\bot, \top\}$ for bounded lattice signatures. -/
inductive BLNullOp : Type
  /-- Falsum constant $\bot$. -/
  | bot : BLNullOp
  /-- Verum constant $\top$. -/
  | top : BLNullOp
  deriving DecidableEq, Repr

/-- Unary connective symbol $\{\sim\}$ for De Morgan signatures. -/
inductive DMUnaryOp : Type
  /-- De Morgan negation $\sim$. -/
  | neg : DMUnaryOp
  deriving DecidableEq, Repr

/-- Unary connective symbols $\{\sim, \nabla\}$ for involutive Stone signatures. -/
inductive ISUnaryOp : Type
  /-- De Morgan negation $\sim$. -/
  | neg : ISUnaryOp
  /-- Possibility / Stone modality $\nabla$. -/
  | nabla : ISUnaryOp
  deriving DecidableEq, Repr

/-- Unary connective symbols $\{\sim, \circ\}$ for perfect paradefinite signatures. -/
inductive PPUnaryOp : Type
  /-- De Morgan negation $\sim$. -/
  | neg : PPUnaryOp
  /-- Perfection / consistency connective $\circ$. -/
  | cons : PPUnaryOp
  deriving DecidableEq, Repr

/-- Binary connective symbols $\{\land, \lor\}$ for bounded lattice signatures. -/
inductive BLBinOp : Type
  /-- Conjunction $\land$. -/
  | and : BLBinOp
  /-- Disjunction $\lor$. -/
  | or : BLBinOp
  deriving DecidableEq, Repr

/-- Binary connective symbols $\{\land, \lor, \Rightarrow\}$ for implicative signatures. -/
inductive DMImpBinOp : Type
  /-- Conjunction $\land$. -/
  | and : DMImpBinOp
  /-- Disjunction $\lor$. -/
  | or : DMImpBinOp
  /-- Implication $\Rightarrow$. -/
  | imp : DMImpBinOp
  deriving DecidableEq, Repr

/-- Propositional signature $\{\land, \lor, \bot, \top\}$ of bounded lattices. -/
@[expose] def boundedLatticeLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 2 => BLBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem boundedLatticeLang_def : boundedLatticeLang =
    ⟨fun | 0 => BLNullOp | 2 => BLBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

/-- Propositional signature $\{\land, \lor, \sim, \bot, \top\}$ of De Morgan algebras. -/
@[expose] def deMorganLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 1 => DMUnaryOp | 2 => BLBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem deMorganLang_def : deMorganLang =
    ⟨fun | 0 => BLNullOp | 1 => DMUnaryOp | 2 => BLBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

/-- Propositional signature $\{\land, \lor, \sim, \nabla, \bot, \top\}$ of involutive Stone
algebras. -/
@[expose] def involutiveStoneLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 1 => ISUnaryOp | 2 => BLBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem involutiveStoneLang_def : involutiveStoneLang =
    ⟨fun | 0 => BLNullOp | 1 => ISUnaryOp | 2 => BLBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

/-- Propositional signature $\{\land, \lor, \sim, \circ, \bot, \top\}$ of perfect paradefinite
algebras. -/
@[expose] def ppLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 1 => PPUnaryOp | 2 => BLBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem ppLang_def : ppLang =
    ⟨fun | 0 => BLNullOp | 1 => PPUnaryOp | 2 => BLBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

/-- Propositional signature $\{\land, \lor, \sim, \Rightarrow, \bot, \top\}$ of implicative
De Morgan algebras. -/
@[expose] def deMorganImpLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 1 => DMUnaryOp | 2 => DMImpBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem deMorganImpLang_def : deMorganImpLang =
    ⟨fun | 0 => BLNullOp | 1 => DMUnaryOp | 2 => DMImpBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

/-- Propositional signature $\{\land, \lor, \sim, \circ, \Rightarrow, \bot, \top\}$ of implicative
perfect paradefinite algebras. -/
@[expose] def ppImpLang : Language.{0, 0} where
  Functions | 0 => BLNullOp | 1 => PPUnaryOp | 2 => DMImpBinOp | _ => PEmpty
  Relations _ := PEmpty

theorem ppImpLang_def : ppImpLang =
    ⟨fun | 0 => BLNullOp | 1 => PPUnaryOp | 2 => DMImpBinOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := rfl

variable {P Q : Type*}

private theorem subst_func_zero {L : Language.{0, 0}} (f : L.Functions 0) (σ : P → L.Term Q) :
    (Term.func (l := 0) f ![]).subst σ = Term.func (l := 0) f ![] :=
  congrArg (Term.func (l := 0) f) (Matrix.empty_eq _)

private theorem subst_func_one {L : Language.{0, 0}} (f : L.Functions 1)
    (φ : L.Term P) (σ : P → L.Term Q) :
    (Term.func (l := 1) f ![φ]).subst σ = Term.func (l := 1) f ![φ.subst σ] :=
  congrArg (Term.func (l := 1) f) (funext fun i ↦ by fin_cases i; rfl)

private theorem subst_func_two {L : Language.{0, 0}} (f : L.Functions 2)
    (φ ψ : L.Term P) (σ : P → L.Term Q) :
    (Term.func (l := 2) f ![φ, ψ]).subst σ = Term.func (l := 2) f ![φ.subst σ, ψ.subst σ] :=
  congrArg (Term.func (l := 2) f) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem onTerm_func_zero {L₁ L₂ : Language.{0, 0}} (F : L₁ →ᴸ L₂) (f : L₁.Functions 0) :
    F.onTerm (Term.func (l := 0) f ![] : L₁.Term P) = Term.func (l := 0) (F.onFunction f) ![] :=
  congrArg (Term.func (l := 0) (F.onFunction f)) (Matrix.empty_eq _)

private theorem onTerm_func_one {L₁ L₂ : Language.{0, 0}} (F : L₁ →ᴸ L₂)
    (f : L₁.Functions 1) (φ : L₁.Term P) :
    F.onTerm (Term.func (l := 1) f ![φ]) = Term.func (l := 1) (F.onFunction f) ![F.onTerm φ] :=
  congrArg (Term.func (l := 1) (F.onFunction f)) (funext fun i ↦ by fin_cases i; rfl)

private theorem onTerm_func_two {L₁ L₂ : Language.{0, 0}} (F : L₁ →ᴸ L₂)
    (f : L₁.Functions 2) (φ ψ : L₁.Term P) :
    F.onTerm (Term.func (l := 2) f ![φ, ψ]) =
      Term.func (l := 2) (F.onFunction f) ![F.onTerm φ, F.onTerm ψ] :=
  congrArg (Term.func (l := 2) (F.onFunction f)) (funext fun i ↦ by fin_cases i <;> rfl)

/-! #### Term Constructors -/

/-- Constant $\bot$ in `boundedLatticeLang`. -/
@[expose] def blBot : boundedLatticeLang.Term P :=
  Term.func (L := boundedLatticeLang) (l := 0) BLNullOp.bot ![]

theorem blBot_def : (blBot : boundedLatticeLang.Term P) =
    Term.func (L := boundedLatticeLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem blBot_subst (σ : P → boundedLatticeLang.Term Q) :
    (blBot : boundedLatticeLang.Term P).subst σ = blBot := subst_func_zero _ σ

/-- Constant $\top$ in `boundedLatticeLang`. -/
@[expose] def blTop : boundedLatticeLang.Term P :=
  Term.func (L := boundedLatticeLang) (l := 0) BLNullOp.top ![]

theorem blTop_def : (blTop : boundedLatticeLang.Term P) =
    Term.func (L := boundedLatticeLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem blTop_subst (σ : P → boundedLatticeLang.Term Q) :
    (blTop : boundedLatticeLang.Term P).subst σ = blTop := subst_func_zero _ σ

/-- Conjunction $\varphi \land \psi$ in `boundedLatticeLang`. -/
@[expose] def blAnd (φ ψ : boundedLatticeLang.Term P) : boundedLatticeLang.Term P :=
  Term.func (L := boundedLatticeLang) (l := 2) BLBinOp.and ![φ, ψ]

theorem blAnd_def (φ ψ : boundedLatticeLang.Term P) :
    blAnd φ ψ = Term.func (L := boundedLatticeLang) (l := 2) BLBinOp.and ![φ, ψ] := rfl

@[simp] theorem blAnd_subst (φ ψ : boundedLatticeLang.Term P) (σ : P → boundedLatticeLang.Term Q) :
    (blAnd φ ψ).subst σ = blAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `boundedLatticeLang`. -/
@[expose] def blOr (φ ψ : boundedLatticeLang.Term P) : boundedLatticeLang.Term P :=
  Term.func (L := boundedLatticeLang) (l := 2) BLBinOp.or ![φ, ψ]

theorem blOr_def (φ ψ : boundedLatticeLang.Term P) :
    blOr φ ψ = Term.func (L := boundedLatticeLang) (l := 2) BLBinOp.or ![φ, ψ] := rfl

@[simp] theorem blOr_subst (φ ψ : boundedLatticeLang.Term P) (σ : P → boundedLatticeLang.Term Q) :
    (blOr φ ψ).subst σ = blOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Constant $\bot$ in `deMorganLang`. -/
@[expose] def dmBot : deMorganLang.Term P :=
  Term.func (L := deMorganLang) (l := 0) BLNullOp.bot ![]

theorem dmBot_def : (dmBot : deMorganLang.Term P) =
    Term.func (L := deMorganLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem dmBot_subst (σ : P → deMorganLang.Term Q) :
    (dmBot : deMorganLang.Term P).subst σ = dmBot := subst_func_zero _ σ

/-- Constant $\top$ in `deMorganLang`. -/
@[expose] def dmTop : deMorganLang.Term P :=
  Term.func (L := deMorganLang) (l := 0) BLNullOp.top ![]

theorem dmTop_def : (dmTop : deMorganLang.Term P) =
    Term.func (L := deMorganLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem dmTop_subst (σ : P → deMorganLang.Term Q) :
    (dmTop : deMorganLang.Term P).subst σ = dmTop := subst_func_zero _ σ

/-- De Morgan negation ${\sim}\varphi$ in `deMorganLang`. -/
@[expose] def dmNeg (φ : deMorganLang.Term P) : deMorganLang.Term P :=
  Term.func (L := deMorganLang) (l := 1) DMUnaryOp.neg ![φ]

theorem dmNeg_def (φ : deMorganLang.Term P) :
    dmNeg φ = Term.func (L := deMorganLang) (l := 1) DMUnaryOp.neg ![φ] := rfl

@[simp] theorem dmNeg_subst (φ : deMorganLang.Term P) (σ : P → deMorganLang.Term Q) :
    (dmNeg φ).subst σ = dmNeg (φ.subst σ) := subst_func_one _ φ σ

/-- Conjunction $\varphi \land \psi$ in `deMorganLang`. -/
@[expose] def dmAnd (φ ψ : deMorganLang.Term P) : deMorganLang.Term P :=
  Term.func (L := deMorganLang) (l := 2) BLBinOp.and ![φ, ψ]

theorem dmAnd_def (φ ψ : deMorganLang.Term P) :
    dmAnd φ ψ = Term.func (L := deMorganLang) (l := 2) BLBinOp.and ![φ, ψ] := rfl

@[simp] theorem dmAnd_subst (φ ψ : deMorganLang.Term P) (σ : P → deMorganLang.Term Q) :
    (dmAnd φ ψ).subst σ = dmAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `deMorganLang`. -/
@[expose] def dmOr (φ ψ : deMorganLang.Term P) : deMorganLang.Term P :=
  Term.func (L := deMorganLang) (l := 2) BLBinOp.or ![φ, ψ]

theorem dmOr_def (φ ψ : deMorganLang.Term P) :
    dmOr φ ψ = Term.func (L := deMorganLang) (l := 2) BLBinOp.or ![φ, ψ] := rfl

@[simp] theorem dmOr_subst (φ ψ : deMorganLang.Term P) (σ : P → deMorganLang.Term Q) :
    (dmOr φ ψ).subst σ = dmOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Constant $\bot$ in `involutiveStoneLang`. -/
@[expose] def isBot : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 0) BLNullOp.bot ![]

theorem isBot_def : (isBot : involutiveStoneLang.Term P) =
    Term.func (L := involutiveStoneLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem isBot_subst (σ : P → involutiveStoneLang.Term Q) :
    (isBot : involutiveStoneLang.Term P).subst σ = isBot := subst_func_zero _ σ

/-- Constant $\top$ in `involutiveStoneLang`. -/
@[expose] def isTop : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 0) BLNullOp.top ![]

theorem isTop_def : (isTop : involutiveStoneLang.Term P) =
    Term.func (L := involutiveStoneLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem isTop_subst (σ : P → involutiveStoneLang.Term Q) :
    (isTop : involutiveStoneLang.Term P).subst σ = isTop := subst_func_zero _ σ

/-- De Morgan negation ${\sim}\varphi$ in `involutiveStoneLang`. -/
@[expose] def isNeg (φ : involutiveStoneLang.Term P) : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 1) ISUnaryOp.neg ![φ]

theorem isNeg_def (φ : involutiveStoneLang.Term P) :
    isNeg φ = Term.func (L := involutiveStoneLang) (l := 1) ISUnaryOp.neg ![φ] := rfl

@[simp] theorem isNeg_subst (φ : involutiveStoneLang.Term P) (σ : P → involutiveStoneLang.Term Q) :
    (isNeg φ).subst σ = isNeg (φ.subst σ) := subst_func_one _ φ σ

/-- Stone modality $\nabla \varphi$ in `involutiveStoneLang`. -/
@[expose] def isNabla (φ : involutiveStoneLang.Term P) : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 1) ISUnaryOp.nabla ![φ]

theorem isNabla_def (φ : involutiveStoneLang.Term P) :
    isNabla φ = Term.func (L := involutiveStoneLang) (l := 1) ISUnaryOp.nabla ![φ] := rfl

@[simp] theorem isNabla_subst (φ : involutiveStoneLang.Term P) (σ : P →
  involutiveStoneLang.Term Q) :
    (isNabla φ).subst σ = isNabla (φ.subst σ) := subst_func_one _ φ σ

/-- Conjunction $\varphi \land \psi$ in `involutiveStoneLang`. -/
@[expose] def isAnd (φ ψ : involutiveStoneLang.Term P) : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 2) BLBinOp.and ![φ, ψ]

theorem isAnd_def (φ ψ : involutiveStoneLang.Term P) :
    isAnd φ ψ = Term.func (L := involutiveStoneLang) (l := 2) BLBinOp.and ![φ, ψ] := rfl

@[simp] theorem isAnd_subst (φ ψ : involutiveStoneLang.Term P) (σ : P →
  involutiveStoneLang.Term Q) :
    (isAnd φ ψ).subst σ = isAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `involutiveStoneLang`. -/
@[expose] def isOr (φ ψ : involutiveStoneLang.Term P) : involutiveStoneLang.Term P :=
  Term.func (L := involutiveStoneLang) (l := 2) BLBinOp.or ![φ, ψ]

theorem isOr_def (φ ψ : involutiveStoneLang.Term P) :
    isOr φ ψ = Term.func (L := involutiveStoneLang) (l := 2) BLBinOp.or ![φ, ψ] := rfl

@[simp] theorem isOr_subst (φ ψ : involutiveStoneLang.Term P) (σ : P → involutiveStoneLang.Term Q) :
    (isOr φ ψ).subst σ = isOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Constant $\bot$ in `ppLang`. -/
@[expose] def ppBot : ppLang.Term P := Term.func (L := ppLang) (l := 0) BLNullOp.bot ![]

theorem ppBot_def : (ppBot : ppLang.Term P) =
    Term.func (L := ppLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem ppBot_subst (σ : P → ppLang.Term Q) :
    (ppBot : ppLang.Term P).subst σ = ppBot := subst_func_zero _ σ

/-- Constant $\top$ in `ppLang`. -/
@[expose] def ppTop : ppLang.Term P := Term.func (L := ppLang) (l := 0) BLNullOp.top ![]

theorem ppTop_def : (ppTop : ppLang.Term P) =
    Term.func (L := ppLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem ppTop_subst (σ : P → ppLang.Term Q) :
    (ppTop : ppLang.Term P).subst σ = ppTop := subst_func_zero _ σ

/-- De Morgan negation ${\sim}\varphi$ in `ppLang`. -/
@[expose] def ppNeg (φ : ppLang.Term P) : ppLang.Term P :=
  Term.func (L := ppLang) (l := 1) PPUnaryOp.neg ![φ]

theorem ppNeg_def (φ : ppLang.Term P) :
    ppNeg φ = Term.func (L := ppLang) (l := 1) PPUnaryOp.neg ![φ] := rfl

@[simp] theorem ppNeg_subst (φ : ppLang.Term P) (σ : P → ppLang.Term Q) :
    (ppNeg φ).subst σ = ppNeg (φ.subst σ) := subst_func_one _ φ σ

/-- Perfection connective ${\circ}\varphi$ in `ppLang`. -/
@[expose] def ppCons (φ : ppLang.Term P) : ppLang.Term P :=
  Term.func (L := ppLang) (l := 1) PPUnaryOp.cons ![φ]

theorem ppCons_def (φ : ppLang.Term P) :
    ppCons φ = Term.func (L := ppLang) (l := 1) PPUnaryOp.cons ![φ] := rfl

@[simp] theorem ppCons_subst (φ : ppLang.Term P) (σ : P → ppLang.Term Q) :
    (ppCons φ).subst σ = ppCons (φ.subst σ) := subst_func_one _ φ σ

/-- Conjunction $\varphi \land \psi$ in `ppLang`. -/
@[expose] def ppAnd (φ ψ : ppLang.Term P) : ppLang.Term P :=
  Term.func (L := ppLang) (l := 2) BLBinOp.and ![φ, ψ]

theorem ppAnd_def (φ ψ : ppLang.Term P) :
    ppAnd φ ψ = Term.func (L := ppLang) (l := 2) BLBinOp.and ![φ, ψ] := rfl

@[simp] theorem ppAnd_subst (φ ψ : ppLang.Term P) (σ : P → ppLang.Term Q) :
    (ppAnd φ ψ).subst σ = ppAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `ppLang`. -/
@[expose] def ppOr (φ ψ : ppLang.Term P) : ppLang.Term P :=
  Term.func (L := ppLang) (l := 2) BLBinOp.or ![φ, ψ]

theorem ppOr_def (φ ψ : ppLang.Term P) :
    ppOr φ ψ = Term.func (L := ppLang) (l := 2) BLBinOp.or ![φ, ψ] := rfl

@[simp] theorem ppOr_subst (φ ψ : ppLang.Term P) (σ : P → ppLang.Term Q) :
    (ppOr φ ψ).subst σ = ppOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Constant $\bot$ in `deMorganImpLang`. -/
@[expose] def dmImpBot : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 0) BLNullOp.bot ![]

theorem dmImpBot_def : (dmImpBot : deMorganImpLang.Term P) =
    Term.func (L := deMorganImpLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem dmImpBot_subst (σ : P → deMorganImpLang.Term Q) :
    (dmImpBot : deMorganImpLang.Term P).subst σ = dmImpBot := subst_func_zero _ σ

/-- Constant $\top$ in `deMorganImpLang`. -/
@[expose] def dmImpTop : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 0) BLNullOp.top ![]

theorem dmImpTop_def : (dmImpTop : deMorganImpLang.Term P) =
    Term.func (L := deMorganImpLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem dmImpTop_subst (σ : P → deMorganImpLang.Term Q) :
    (dmImpTop : deMorganImpLang.Term P).subst σ = dmImpTop := subst_func_zero _ σ

/-- De Morgan negation ${\sim}\varphi$ in `deMorganImpLang`. -/
@[expose] def dmImpNeg (φ : deMorganImpLang.Term P) : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 1) DMUnaryOp.neg ![φ]

theorem dmImpNeg_def (φ : deMorganImpLang.Term P) :
    dmImpNeg φ = Term.func (L := deMorganImpLang) (l := 1) DMUnaryOp.neg ![φ] := rfl

@[simp] theorem dmImpNeg_subst (φ : deMorganImpLang.Term P) (σ : P → deMorganImpLang.Term Q) :
    (dmImpNeg φ).subst σ = dmImpNeg (φ.subst σ) := subst_func_one _ φ σ

/-- Conjunction $\varphi \land \psi$ in `deMorganImpLang`. -/
@[expose] def dmImpAnd (φ ψ : deMorganImpLang.Term P) : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.and ![φ, ψ]

theorem dmImpAnd_def (φ ψ : deMorganImpLang.Term P) :
    dmImpAnd φ ψ = Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.and ![φ, ψ] := rfl

@[simp] theorem dmImpAnd_subst (φ ψ : deMorganImpLang.Term P) (σ : P → deMorganImpLang.Term Q) :
    (dmImpAnd φ ψ).subst σ = dmImpAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `deMorganImpLang`. -/
@[expose] def dmImpOr (φ ψ : deMorganImpLang.Term P) : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.or ![φ, ψ]

theorem dmImpOr_def (φ ψ : deMorganImpLang.Term P) :
    dmImpOr φ ψ = Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.or ![φ, ψ] := rfl

@[simp] theorem dmImpOr_subst (φ ψ : deMorganImpLang.Term P) (σ : P → deMorganImpLang.Term Q) :
    (dmImpOr φ ψ).subst σ = dmImpOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Implication $\varphi \Rightarrow \psi$ in `deMorganImpLang`. -/
@[expose] def dmImpImp (φ ψ : deMorganImpLang.Term P) : deMorganImpLang.Term P :=
  Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.imp ![φ, ψ]

theorem dmImpImp_def (φ ψ : deMorganImpLang.Term P) :
    dmImpImp φ ψ = Term.func (L := deMorganImpLang) (l := 2) DMImpBinOp.imp ![φ, ψ] := rfl

@[simp] theorem dmImpImp_subst (φ ψ : deMorganImpLang.Term P) (σ : P → deMorganImpLang.Term Q) :
    (dmImpImp φ ψ).subst σ = dmImpImp (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Constant $\bot$ in `ppImpLang`. -/
@[expose] def ppImpBot : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 0) BLNullOp.bot ![]

theorem ppImpBot_def : (ppImpBot : ppImpLang.Term P) =
    Term.func (L := ppImpLang) (l := 0) BLNullOp.bot ![] := rfl

@[simp] theorem ppImpBot_subst (σ : P → ppImpLang.Term Q) :
    (ppImpBot : ppImpLang.Term P).subst σ = ppImpBot := subst_func_zero _ σ

/-- Constant $\top$ in `ppImpLang`. -/
@[expose] def ppImpTop : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 0) BLNullOp.top ![]

theorem ppImpTop_def : (ppImpTop : ppImpLang.Term P) =
    Term.func (L := ppImpLang) (l := 0) BLNullOp.top ![] := rfl

@[simp] theorem ppImpTop_subst (σ : P → ppImpLang.Term Q) :
    (ppImpTop : ppImpLang.Term P).subst σ = ppImpTop := subst_func_zero _ σ

/-- De Morgan negation ${\sim}\varphi$ in `ppImpLang`. -/
@[expose] def ppImpNeg (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 1) PPUnaryOp.neg ![φ]

theorem ppImpNeg_def (φ : ppImpLang.Term P) :
    ppImpNeg φ = Term.func (L := ppImpLang) (l := 1) PPUnaryOp.neg ![φ] := rfl

@[simp] theorem ppImpNeg_subst (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpNeg φ).subst σ = ppImpNeg (φ.subst σ) := subst_func_one _ φ σ

/-- Perfection connective ${\circ}\varphi$ in `ppImpLang`. -/
@[expose] def ppImpCons (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 1) PPUnaryOp.cons ![φ]

theorem ppImpCons_def (φ : ppImpLang.Term P) :
    ppImpCons φ = Term.func (L := ppImpLang) (l := 1) PPUnaryOp.cons ![φ] := rfl

@[simp] theorem ppImpCons_subst (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpCons φ).subst σ = ppImpCons (φ.subst σ) := subst_func_one _ φ σ

/-- Conjunction $\varphi \land \psi$ in `ppImpLang`. -/
@[expose] def ppImpAnd (φ ψ : ppImpLang.Term P) : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 2) DMImpBinOp.and ![φ, ψ]

theorem ppImpAnd_def (φ ψ : ppImpLang.Term P) :
    ppImpAnd φ ψ = Term.func (L := ppImpLang) (l := 2) DMImpBinOp.and ![φ, ψ] := rfl

@[simp] theorem ppImpAnd_subst (φ ψ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpAnd φ ψ).subst σ = ppImpAnd (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Disjunction $\varphi \lor \psi$ in `ppImpLang`. -/
@[expose] def ppImpOr (φ ψ : ppImpLang.Term P) : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 2) DMImpBinOp.or ![φ, ψ]

theorem ppImpOr_def (φ ψ : ppImpLang.Term P) :
    ppImpOr φ ψ = Term.func (L := ppImpLang) (l := 2) DMImpBinOp.or ![φ, ψ] := rfl

@[simp] theorem ppImpOr_subst (φ ψ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpOr φ ψ).subst σ = ppImpOr (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-- Implication $\varphi \Rightarrow \psi$ in `ppImpLang`. -/
@[expose] def ppImpImp (φ ψ : ppImpLang.Term P) : ppImpLang.Term P :=
  Term.func (L := ppImpLang) (l := 2) DMImpBinOp.imp ![φ, ψ]

theorem ppImpImp_def (φ ψ : ppImpLang.Term P) :
    ppImpImp φ ψ = Term.func (L := ppImpLang) (l := 2) DMImpBinOp.imp ![φ, ψ] := rfl

@[simp] theorem ppImpImp_subst (φ ψ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpImp φ ψ).subst σ = ppImpImp (φ.subst σ) (ψ.subst σ) := subst_func_two _ φ ψ σ

/-! #### Canonical Signature Embeddings (`LHom`) -/

/-- Canonical embedding `boundedLatticeLang →ᴸ deMorganLang`. -/
@[expose] def bLToDM : boundedLatticeLang →ᴸ deMorganLang where
  onFunction {n} f := match n, f with | 0, f => f | 2, f => f
  onRelation {_} r := PEmpty.elim r

@[simp] theorem bLToDM_onTerm_blBot : bLToDM.onTerm (blBot : boundedLatticeLang.Term P) = dmBot :=
  onTerm_func_zero _ _

@[simp] theorem bLToDM_onTerm_blTop : bLToDM.onTerm (blTop : boundedLatticeLang.Term P) = dmTop :=
  onTerm_func_zero _ _

@[simp] theorem bLToDM_onTerm_blAnd (φ ψ : boundedLatticeLang.Term P) :
    bLToDM.onTerm (blAnd φ ψ) = dmAnd (bLToDM.onTerm φ) (bLToDM.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

@[simp] theorem bLToDM_onTerm_blOr (φ ψ : boundedLatticeLang.Term P) :
    bLToDM.onTerm (blOr φ ψ) = dmOr (bLToDM.onTerm φ) (bLToDM.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

/-- Canonical embedding `deMorganLang →ᴸ involutiveStoneLang`. -/
@[expose] def dmToIS : deMorganLang →ᴸ involutiveStoneLang where
  onFunction {n} f :=
    match n, f with | 0, f => f | 1, DMUnaryOp.neg => ISUnaryOp.neg | 2, f => f
  onRelation {_} r := PEmpty.elim r

@[simp] theorem dmToIS_onTerm_dmBot : dmToIS.onTerm (dmBot : deMorganLang.Term P) = isBot :=
  onTerm_func_zero _ _

@[simp] theorem dmToIS_onTerm_dmTop : dmToIS.onTerm (dmTop : deMorganLang.Term P) = isTop :=
  onTerm_func_zero _ _

@[simp] theorem dmToIS_onTerm_dmNeg (φ : deMorganLang.Term P) :
    dmToIS.onTerm (dmNeg φ) = isNeg (dmToIS.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem dmToIS_onTerm_dmAnd (φ ψ : deMorganLang.Term P) :
    dmToIS.onTerm (dmAnd φ ψ) = isAnd (dmToIS.onTerm φ) (dmToIS.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

@[simp] theorem dmToIS_onTerm_dmOr (φ ψ : deMorganLang.Term P) :
    dmToIS.onTerm (dmOr φ ψ) = isOr (dmToIS.onTerm φ) (dmToIS.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

/-- Canonical embedding `deMorganLang →ᴸ ppLang`. -/
@[expose] def dmToPP : deMorganLang →ᴸ ppLang where
  onFunction {n} f :=
    match n, f with | 0, f => f | 1, DMUnaryOp.neg => PPUnaryOp.neg | 2, f => f
  onRelation {_} r := PEmpty.elim r

@[simp] theorem dmToPP_onTerm_dmBot : dmToPP.onTerm (dmBot : deMorganLang.Term P) = ppBot :=
  onTerm_func_zero _ _

@[simp] theorem dmToPP_onTerm_dmTop : dmToPP.onTerm (dmTop : deMorganLang.Term P) = ppTop :=
  onTerm_func_zero _ _

@[simp] theorem dmToPP_onTerm_dmNeg (φ : deMorganLang.Term P) :
    dmToPP.onTerm (dmNeg φ) = ppNeg (dmToPP.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem dmToPP_onTerm_dmAnd (φ ψ : deMorganLang.Term P) :
    dmToPP.onTerm (dmAnd φ ψ) = ppAnd (dmToPP.onTerm φ) (dmToPP.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

@[simp] theorem dmToPP_onTerm_dmOr (φ ψ : deMorganLang.Term P) :
    dmToPP.onTerm (dmOr φ ψ) = ppOr (dmToPP.onTerm φ) (dmToPP.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

/-- Canonical embedding `deMorganLang →ᴸ deMorganImpLang`. -/
@[expose] def dmToDMImp : deMorganLang →ᴸ deMorganImpLang where
  onFunction {n} f :=
    match n, f with
    | 0, f => f | 1, f => f | 2, BLBinOp.and => DMImpBinOp.and | 2, BLBinOp.or => DMImpBinOp.or
  onRelation {_} r := PEmpty.elim r

@[simp] theorem dmToDMImp_onTerm_dmBot :
    dmToDMImp.onTerm (dmBot : deMorganLang.Term P) = dmImpBot := onTerm_func_zero _ _

@[simp] theorem dmToDMImp_onTerm_dmTop :
    dmToDMImp.onTerm (dmTop : deMorganLang.Term P) = dmImpTop := onTerm_func_zero _ _

@[simp] theorem dmToDMImp_onTerm_dmNeg (φ : deMorganLang.Term P) :
    dmToDMImp.onTerm (dmNeg φ) = dmImpNeg (dmToDMImp.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem dmToDMImp_onTerm_dmAnd (φ ψ : deMorganLang.Term P) :
    dmToDMImp.onTerm (dmAnd φ ψ) = dmImpAnd (dmToDMImp.onTerm φ) (dmToDMImp.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

@[simp] theorem dmToDMImp_onTerm_dmOr (φ ψ : deMorganLang.Term P) :
    dmToDMImp.onTerm (dmOr φ ψ) = dmImpOr (dmToDMImp.onTerm φ) (dmToDMImp.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

/-- Canonical embedding `deMorganImpLang →ᴸ ppImpLang`. -/
@[expose] def dmImpToPPImp : deMorganImpLang →ᴸ ppImpLang where
  onFunction {n} f :=
    match n, f with | 0, f => f | 1, DMUnaryOp.neg => PPUnaryOp.neg | 2, f => f
  onRelation {_} r := PEmpty.elim r

@[simp] theorem dmImpToPPImp_onTerm_dmImpBot :
    dmImpToPPImp.onTerm (dmImpBot : deMorganImpLang.Term P) = ppImpBot := onTerm_func_zero _ _

@[simp] theorem dmImpToPPImp_onTerm_dmImpTop :
    dmImpToPPImp.onTerm (dmImpTop : deMorganImpLang.Term P) = ppImpTop := onTerm_func_zero _ _

@[simp] theorem dmImpToPPImp_onTerm_dmImpNeg (φ : deMorganImpLang.Term P) :
    dmImpToPPImp.onTerm (dmImpNeg φ) = ppImpNeg (dmImpToPPImp.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem dmImpToPPImp_onTerm_dmImpAnd (φ ψ : deMorganImpLang.Term P) :
    dmImpToPPImp.onTerm (dmImpAnd φ ψ) =
      ppImpAnd (dmImpToPPImp.onTerm φ) (dmImpToPPImp.onTerm ψ) := onTerm_func_two _ _ φ ψ

@[simp] theorem dmImpToPPImp_onTerm_dmImpOr (φ ψ : deMorganImpLang.Term P) :
    dmImpToPPImp.onTerm (dmImpOr φ ψ) =
      ppImpOr (dmImpToPPImp.onTerm φ) (dmImpToPPImp.onTerm ψ) := onTerm_func_two _ _ φ ψ

@[simp] theorem dmImpToPPImp_onTerm_dmImpImp (φ ψ : deMorganImpLang.Term P) :
    dmImpToPPImp.onTerm (dmImpImp φ ψ) =
      ppImpImp (dmImpToPPImp.onTerm φ) (dmImpToPPImp.onTerm ψ) := onTerm_func_two _ _ φ ψ

/-- Canonical embedding `ppLang →ᴸ ppImpLang`. -/
@[expose] def ppToPPImp : ppLang →ᴸ ppImpLang where
  onFunction {n} f :=
    match n, f with
    | 0, f => f | 1, f => f | 2, BLBinOp.and => DMImpBinOp.and | 2, BLBinOp.or => DMImpBinOp.or
  onRelation {_} r := PEmpty.elim r

@[simp] theorem ppToPPImp_onTerm_ppBot :
    ppToPPImp.onTerm (ppBot : ppLang.Term P) = ppImpBot := onTerm_func_zero _ _

@[simp] theorem ppToPPImp_onTerm_ppTop :
    ppToPPImp.onTerm (ppTop : ppLang.Term P) = ppImpTop := onTerm_func_zero _ _

@[simp] theorem ppToPPImp_onTerm_ppNeg (φ : ppLang.Term P) :
    ppToPPImp.onTerm (ppNeg φ) = ppImpNeg (ppToPPImp.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem ppToPPImp_onTerm_ppCons (φ : ppLang.Term P) :
    ppToPPImp.onTerm (ppCons φ) = ppImpCons (ppToPPImp.onTerm φ) := onTerm_func_one _ _ φ

@[simp] theorem ppToPPImp_onTerm_ppAnd (φ ψ : ppLang.Term P) :
    ppToPPImp.onTerm (ppAnd φ ψ) = ppImpAnd (ppToPPImp.onTerm φ) (ppToPPImp.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

@[simp] theorem ppToPPImp_onTerm_ppOr (φ ψ : ppLang.Term P) :
    ppToPPImp.onTerm (ppOr φ ψ) = ppImpOr (ppToPPImp.onTerm φ) (ppToPPImp.onTerm ψ) :=
  onTerm_func_two _ _ φ ψ

end Signatures

/-! ### 2. Canonical Algebraic `Language.Structure` Instances -/

section Structures

variable {L : Type*} {P : Type*}

/-- Canonical `boundedLatticeLang.Structure` on any bounded lattice. -/
instance instBoundedLatticeLangStructure [Lattice L] [BoundedOrder L] :
    boundedLatticeLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 2, BLBinOp.and => a 0 ⊓ a 1 | 2, BLBinOp.or => a 0 ⊔ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_blBot [Lattice L] [BoundedOrder L] (v : P → L) :
    (blBot : boundedLatticeLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_blTop [Lattice L] [BoundedOrder L] (v : P → L) :
    (blTop : boundedLatticeLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_blAnd [Lattice L] [BoundedOrder L] (φ ψ : boundedLatticeLang.Term P)
    (v : P → L) : (blAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_blOr [Lattice L] [BoundedOrder L] (φ ψ : boundedLatticeLang.Term P)
    (v : P → L) : (blOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

/-- Canonical `deMorganLang.Structure` on any De Morgan algebra. -/
instance instDeMorganLangStructure [InvolutionLattice.DeMorganAlgebra L] :
    deMorganLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 1, DMUnaryOp.neg => InvolutionLattice.inv (a 0)
    | 2, BLBinOp.and => a 0 ⊓ a 1 | 2, BLBinOp.or => a 0 ⊔ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_dmBot [InvolutionLattice.DeMorganAlgebra L] (v : P → L) :
    (dmBot : deMorganLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_dmTop [InvolutionLattice.DeMorganAlgebra L] (v : P → L) :
    (dmTop : deMorganLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_dmNeg [InvolutionLattice.DeMorganAlgebra L] (φ : deMorganLang.Term P)
    (v : P → L) : (dmNeg φ).realize v = InvolutionLattice.inv (φ.realize v) := rfl

@[simp] theorem realize_dmAnd [InvolutionLattice.DeMorganAlgebra L] (φ ψ : deMorganLang.Term P)
    (v : P → L) : (dmAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_dmOr [InvolutionLattice.DeMorganAlgebra L] (φ ψ : deMorganLang.Term P)
    (v : P → L) : (dmOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

/-- Canonical `involutiveStoneLang.Structure` on any involutive Stone algebra. -/
instance instInvolutiveStoneLangStructure [Order.InvolutiveStoneAlgebra L] :
    involutiveStoneLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 1, ISUnaryOp.neg => InvolutionLattice.inv (a 0)
    | 1, ISUnaryOp.nabla => Order.InvolutiveStoneAlgebra.nabla (a 0)
    | 2, BLBinOp.and => a 0 ⊓ a 1 | 2, BLBinOp.or => a 0 ⊔ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_isBot [Order.InvolutiveStoneAlgebra L] (v : P → L) :
    (isBot : involutiveStoneLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_isTop [Order.InvolutiveStoneAlgebra L] (v : P → L) :
    (isTop : involutiveStoneLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_isNeg [Order.InvolutiveStoneAlgebra L] (φ : involutiveStoneLang.Term P)
    (v : P → L) : (isNeg φ).realize v = InvolutionLattice.inv (φ.realize v) := rfl

@[simp] theorem realize_isNabla [Order.InvolutiveStoneAlgebra L] (φ : involutiveStoneLang.Term P)
    (v : P → L) : (isNabla φ).realize v = Order.InvolutiveStoneAlgebra.nabla (φ.realize v) := rfl

@[simp] theorem realize_isAnd [Order.InvolutiveStoneAlgebra L] (φ ψ : involutiveStoneLang.Term P)
    (v : P → L) : (isAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_isOr [Order.InvolutiveStoneAlgebra L] (φ ψ : involutiveStoneLang.Term P)
    (v : P → L) : (isOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

/-- Canonical `ppLang.Structure` on any perfect paradefinite algebra. -/
instance instPPLangStructure [Order.PerfectParadefiniteAlgebra L] : ppLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 1, PPUnaryOp.neg => InvolutionLattice.inv (a 0)
    | 1, PPUnaryOp.cons => Order.PerfectParadefiniteAlgebra.cons (a 0)
    | 2, BLBinOp.and => a 0 ⊓ a 1 | 2, BLBinOp.or => a 0 ⊔ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_ppBot [Order.PerfectParadefiniteAlgebra L] (v : P → L) :
    (ppBot : ppLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_ppTop [Order.PerfectParadefiniteAlgebra L] (v : P → L) :
    (ppTop : ppLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_ppNeg [Order.PerfectParadefiniteAlgebra L] (φ : ppLang.Term P)
    (v : P → L) : (ppNeg φ).realize v = InvolutionLattice.inv (φ.realize v) := rfl

@[simp] theorem realize_ppCons [Order.PerfectParadefiniteAlgebra L] (φ : ppLang.Term P)
    (v : P → L) : (ppCons φ).realize v = Order.PerfectParadefiniteAlgebra.cons (φ.realize v) := rfl

@[simp] theorem realize_ppAnd [Order.PerfectParadefiniteAlgebra L] (φ ψ : ppLang.Term P)
    (v : P → L) : (ppAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_ppOr [Order.PerfectParadefiniteAlgebra L] (φ ψ : ppLang.Term P)
    (v : P → L) : (ppOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

/-- Canonical `deMorganImpLang.Structure` on any De Morgan Heyting algebra, interpreting
`⇒` as Heyting implication `⇨`. -/
instance instDeMorganImpLangStructure [PaperLib.DeMorganHeytingAlgebra L] :
    deMorganImpLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 1, DMUnaryOp.neg => InvolutionLattice.inv (a 0)
    | 2, DMImpBinOp.and => a 0 ⊓ a 1 | 2, DMImpBinOp.or => a 0 ⊔ a 1
    | 2, DMImpBinOp.imp => a 0 ⇨ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_dmImpBot [PaperLib.DeMorganHeytingAlgebra L] (v : P → L) :
    (dmImpBot : deMorganImpLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_dmImpTop [PaperLib.DeMorganHeytingAlgebra L] (v : P → L) :
    (dmImpTop : deMorganImpLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_dmImpNeg [PaperLib.DeMorganHeytingAlgebra L] (φ : deMorganImpLang.Term P)
    (v : P → L) : (dmImpNeg φ).realize v = InvolutionLattice.inv (φ.realize v) := rfl

@[simp] theorem realize_dmImpAnd [PaperLib.DeMorganHeytingAlgebra L] (φ ψ : deMorganImpLang.Term P)
    (v : P → L) : (dmImpAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_dmImpOr [PaperLib.DeMorganHeytingAlgebra L] (φ ψ : deMorganImpLang.Term P)
    (v : P → L) : (dmImpOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

@[simp] theorem realize_dmImpImp [PaperLib.DeMorganHeytingAlgebra L] (φ ψ : deMorganImpLang.Term P)
    (v : P → L) : (dmImpImp φ ψ).realize v = φ.realize v ⇨ ψ.realize v := rfl

/-- Canonical `ppImpLang.Structure` on any perfect paradefinite algebra equipped with an
implication operation `⇨` (in particular, any `PerfectParadefiniteAlgebra` that is also a
`HeytingAlgebra`). -/
instance instPPImpLangStructure [Order.PerfectParadefiniteAlgebra L] [HImp L] :
    ppImpLang.Structure L where
  funMap {n} f a := match n, f with
    | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
    | 1, PPUnaryOp.neg => InvolutionLattice.inv (a 0)
    | 1, PPUnaryOp.cons => Order.PerfectParadefiniteAlgebra.cons (a 0)
    | 2, DMImpBinOp.and => a 0 ⊓ a 1 | 2, DMImpBinOp.or => a 0 ⊔ a 1
    | 2, DMImpBinOp.imp => a 0 ⇨ a 1
  RelMap {_} r _ := PEmpty.elim r

@[simp] theorem realize_ppImpBot [Order.PerfectParadefiniteAlgebra L] [HImp L] (v : P → L) :
    (ppImpBot : ppImpLang.Term P).realize v = ⊥ := rfl

@[simp] theorem realize_ppImpTop [Order.PerfectParadefiniteAlgebra L] [HImp L] (v : P → L) :
    (ppImpTop : ppImpLang.Term P).realize v = ⊤ := rfl

@[simp] theorem realize_ppImpNeg [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpNeg φ).realize v = InvolutionLattice.inv (φ.realize v) := rfl

@[simp] theorem realize_ppImpCons [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpCons φ).realize v = Order.PerfectParadefiniteAlgebra.cons (φ.realize v) := rfl

@[simp] theorem realize_ppImpAnd [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ ψ : ppImpLang.Term P) (v : P → L) :
    (ppImpAnd φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

@[simp] theorem realize_ppImpOr [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ ψ : ppImpLang.Term P) (v : P → L) :
    (ppImpOr φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

@[simp] theorem realize_ppImpImp [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ ψ : ppImpLang.Term P) (v : P → L) :
    (ppImpImp φ ψ).realize v = φ.realize v ⇨ ψ.realize v := rfl

end Structures

/-! ### 3. Canonical Logical Matrices and Monadicity Witnesses -/

section Matrices

/-- The four-valued Dunn–Belnap FDE logical matrix $\langle \mathbf{DM}_4, \{b, \top\} \rangle$
over `deMorganLang`. -/
@[expose] def fdeMatrix : LogicalMatrix deMorganLang DeMorganDiamond where
  designated := {PaperLib.DeMorganDiamond.atomB, ⊤}

theorem fdeMatrix_def : fdeMatrix = ⟨{PaperLib.DeMorganDiamond.atomB, ⊤}⟩ := rfl

@[simp] theorem fdeMatrix_designated :
    fdeMatrix.designated = {PaperLib.DeMorganDiamond.atomB, ⊤} := rfl

/-- Membership in `fdeMatrix.designated` is equivalent to `x.snd = true`. -/
theorem mem_fdeMatrix_designated_iff (x : DeMorganDiamond) :
    x ∈ fdeMatrix.designated ↔ x.snd = true := by
  rcases x with ⟨x1, x2⟩
  simp only [fdeMatrix_designated, Set.mem_insert_iff, Set.mem_singleton_iff,
    PaperLib.DeMorganDiamond.atomB_def]
  cases x1 <;> cases x2 <;> decide

/-- The classical two-valued logical matrix $\langle \mathbf{2}, \{\mathrm{true}\} \rangle$
over `deMorganLang`. -/
@[expose] def clMatrix : LogicalMatrix deMorganLang Bool where designated := {true}

/-- Definitional expansion of `clMatrix`. -/
theorem clMatrix_def : clMatrix = ⟨{true}⟩ := rfl

/-- Designated set of `clMatrix`. -/
@[simp] theorem clMatrix_designated : clMatrix.designated = {true} := rfl

/-- Membership in `clMatrix.designated` is equivalent to `b = true`. -/
theorem mem_clMatrix_designated_iff (b : Bool) : b ∈ clMatrix.designated ↔ b = true :=
  Set.mem_singleton_iff

/-- The six-valued perfect paradefinite logical matrix
$\langle \mathbf{PP}_6, {\uparrow}b \rangle$ over `ppLang`. -/
@[expose] def ppSixMatrix : LogicalMatrix ppLang Order.ParadefiniteSix where
  designated := Order.ParadefiniteSix.upsetB

/-- Definitional expansion of `ppSixMatrix`. -/
theorem ppSixMatrix_def : ppSixMatrix = ⟨Order.ParadefiniteSix.upsetB⟩ := rfl

/-- Designated set of `ppSixMatrix`. -/
@[simp] theorem ppSixMatrix_designated :
    ppSixMatrix.designated = Order.ParadefiniteSix.upsetB := rfl

/-- Membership in `ppSixMatrix.designated`. -/
theorem mem_ppSixMatrix_designated_iff (x : Order.ParadefiniteSix) :
    x ∈ ppSixMatrix.designated ↔ x = .b ∨ x = .t ∨ x = .et :=
  Order.ParadefiniteSix.mem_upsetB_iff x

/-- The three-valued $\top$-assertional paradefinite logical matrix
$\langle \mathbf{PP}_3, \{\mathbf{t}\} \rangle$ over `ppLang`. -/
@[expose] def ppThreeTopMatrix : LogicalMatrix ppLang Order.ParadefiniteThree where
  designated := {Order.ParadefiniteThree.et}

/-- Definitional expansion of `ppThreeTopMatrix`. -/
theorem ppThreeTopMatrix_def : ppThreeTopMatrix = ⟨{Order.ParadefiniteThree.et}⟩ := rfl

/-- Designated set of `ppThreeTopMatrix`. -/
@[simp] theorem ppThreeTopMatrix_designated :
    ppThreeTopMatrix.designated = {Order.ParadefiniteThree.et} := rfl

/-- Membership in `ppThreeTopMatrix.designated`. -/
theorem mem_ppThreeTopMatrix_designated_iff (x : Order.ParadefiniteThree) :
    x ∈ ppThreeTopMatrix.designated ↔ x = .et := Set.mem_singleton_iff

private theorem isSeparator_of_realize_iff {L : Language.{0, 0}} {A : Type*}
    [L.Structure A] [Nonempty A] {M : LogicalMatrix L A}
    {θ : L.Term Unit} {x y : A}
    (hθ : θ.realize (fun _ ↦ x) ∈ M.designated ↔ θ.realize (fun _ ↦ y) ∉ M.designated) :
    @PNMatrix.IsSeparator L A (MultiStructure.ofStructure _ _) _
      (PNMatrix.ofLogicalMatrix M) θ x y := by
  rw [@PNMatrix.isSeparator_iff_valuations L A (MultiStructure.ofStructure _ _) _]
  simp only [PNMatrix.designated_ofLogicalMatrix]
  have hval : ∀ z : A, ∀ v : L.Term Unit → A,
      @MultiStructure.IsValuation L A Unit (MultiStructure.ofStructure _ _) v →
      v (Term.var ()) = z → v θ = θ.realize (fun _ ↦ z) := by
    intro z v hv hvz
    rw [@MultiStructure.isValuation_ofStructure_iff L A Unit _ v] at hv
    rw [congrFun hv θ]
    refine Term.realize_congr_vars fun u _ ↦ ?_
    cases u; exact hvz
  by_cases hx : θ.realize (fun _ ↦ x) ∈ M.designated
  · left
    exact ⟨fun v hv hvx ↦ (hval x v hv hvx) ▸ hx, fun v hv hvy ↦ (hval y v hv hvy) ▸ hθ.mp hx⟩
  · right
    refine ⟨fun v hv hvx ↦ (hval x v hv hvx) ▸ hx, fun v hv hvy ↦ ?_⟩
    rw [hval y v hv hvy]
    by_contra hny
    exact hx (hθ.mpr hny)

/-- The separator set `{var (), dmNeg (var ())}` separates every pair of distinct elements in
`PNMatrix.ofLogicalMatrix fdeMatrix`. -/
theorem fdeMatrix_separators_separates {x y : DeMorganDiamond} (hxy : x ≠ y) :
    @PNMatrix.Separates deMorganLang DeMorganDiamond (MultiStructure.ofStructure _ _) _
      (PNMatrix.ofLogicalMatrix fdeMatrix) {Term.var (), dmNeg (Term.var ())} x y := by
  rw [@PNMatrix.separates_iff deMorganLang DeMorganDiamond (MultiStructure.ofStructure _ _) _
    (PNMatrix.ofLogicalMatrix fdeMatrix)]
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  by_cases h2 : x2 = y2
  · subst h2
    have h1 : x1 ≠ y1 := fun h1 ↦ hxy (by cases h1; rfl)
    refine ⟨dmNeg (Term.var ()), Or.inr rfl, isSeparator_of_realize_iff ?_⟩
    simp only [realize_dmNeg, Term.realize_var, mem_fdeMatrix_designated_iff]
    cases x1 <;> cases y1 <;> cases x2 <;> first | exact absurd rfl h1 | decide
  · refine ⟨Term.var (), Or.inl rfl, isSeparator_of_realize_iff ?_⟩
    simp only [Term.realize_var, mem_fdeMatrix_designated_iff]
    cases x2 <;> cases y2 <;> first | exact absurd rfl h2 | decide

/-- The Dunn–Belnap FDE matrix is monadic. -/
theorem fdeMatrix_isMonadic :
    @PNMatrix.IsMonadic deMorganLang DeMorganDiamond (MultiStructure.ofStructure _ _) _
      (PNMatrix.ofLogicalMatrix fdeMatrix) := by
  rw [@PNMatrix.isMonadic_iff deMorganLang DeMorganDiamond (MultiStructure.ofStructure _ _) _]
  intro x y hxy
  have hsep := fdeMatrix_separators_separates hxy
  rw [@PNMatrix.separates_iff deMorganLang DeMorganDiamond (MultiStructure.ofStructure _ _) _
    (PNMatrix.ofLogicalMatrix fdeMatrix)] at hsep
  rcases hsep with ⟨θ, _, hθ⟩
  exact ⟨θ, hθ⟩

/-- The separator set `{var (), ppNeg (var ()), ppCons (var ())}` separates every pair of distinct
elements in `PNMatrix.ofLogicalMatrix ppSixMatrix`. -/
theorem ppSixMatrix_separators_separates {x y : Order.ParadefiniteSix} (hxy : x ≠ y) :
    @PNMatrix.Separates ppLang Order.ParadefiniteSix (MultiStructure.ofStructure _ _) _
      (PNMatrix.ofLogicalMatrix ppSixMatrix)
      {Term.var (), ppNeg (Term.var ()), ppCons (Term.var ())} x y := by
  rw [@PNMatrix.separates_iff ppLang Order.ParadefiniteSix (MultiStructure.ofStructure _ _) _
    (PNMatrix.ofLogicalMatrix ppSixMatrix)]
  by_cases h0 : (x ∈ ppSixMatrix.designated) ↔ (y ∈ ppSixMatrix.designated)
  · by_cases h1 : (InvolutionLattice.inv x ∈ ppSixMatrix.designated) ↔
        (InvolutionLattice.inv y ∈ ppSixMatrix.designated)
    · refine ⟨ppCons (Term.var ()), Or.inr (Or.inr rfl), isSeparator_of_realize_iff ?_⟩
      simp only [realize_ppCons, Term.realize_var]
      cases x <;> cases y <;> simp_all
    · refine ⟨ppNeg (Term.var ()), Or.inr (Or.inl rfl), isSeparator_of_realize_iff ?_⟩
      simp only [realize_ppNeg, Term.realize_var]
      cases x <;> cases y <;> simp_all
  · refine ⟨Term.var (), Or.inl rfl, isSeparator_of_realize_iff ?_⟩
    simp only [Term.realize_var]
    cases x <;> cases y <;> simp_all

/-- The six-valued perfect paradefinite matrix is monadic. -/
theorem ppSixMatrix_isMonadic :
    @PNMatrix.IsMonadic ppLang Order.ParadefiniteSix (MultiStructure.ofStructure _ _) _
      (PNMatrix.ofLogicalMatrix ppSixMatrix) := by
  rw [@PNMatrix.isMonadic_iff ppLang Order.ParadefiniteSix (MultiStructure.ofStructure _ _) _]
  intro x y hxy
  have hsep := ppSixMatrix_separators_separates hxy
  rw [@PNMatrix.separates_iff ppLang Order.ParadefiniteSix (MultiStructure.ofStructure _ _) _
    (PNMatrix.ofLogicalMatrix ppSixMatrix)] at hsep
  rcases hsep with ⟨θ, _, hθ⟩
  exact ⟨θ, hθ⟩

end Matrices


/-- Image of a $\textsc{Set-Set}$ rule schema under a language homomorphism `F : L₁ →ᴸ L₂`. -/
@[expose]
def SetSetRule.mapLanguage {L₁ L₂ : Language.{u, v}} {P : Type w}
    (F : L₁ →ᴸ L₂) (r : SetSetRule L₁ P) : SetSetRule L₂ P where
  premises := F.onTerm '' r.premises
  conclusions := F.onTerm '' r.conclusions

theorem SetSetRule.mapLanguage_def {L₁ L₂ : Language.{u, v}} {P : Type w}
    (F : L₁ →ᴸ L₂) (r : SetSetRule L₁ P) :
    r.mapLanguage F = ⟨F.onTerm '' r.premises, F.onTerm '' r.conclusions⟩ := rfl

@[simp] theorem SetSetRule.mapLanguage_premises {L₁ L₂ : Language.{u, v}} {P : Type w}
    (F : L₁ →ᴸ L₂) (r : SetSetRule L₁ P) :
    (r.mapLanguage F).premises = F.onTerm '' r.premises := rfl

@[simp] theorem SetSetRule.mapLanguage_conclusions {L₁ L₂ : Language.{u, v}} {P : Type w}
    (F : L₁ →ᴸ L₂) (r : SetSetRule L₁ P) :
    (r.mapLanguage F).conclusions = F.onTerm '' r.conclusions := rfl


end MatrixLogic
