module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Context

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proper Display Calculi for Basic Normal LE-Logics: Rules and Derivations

Metastructures, analytic structural rules, the basic normal lattice-expansion logic
($\mathbf{L}_{\mathrm{LE}}$), cut-free and full derivations for proper display calculi
($\mathbf{D.LE}$) extended with arbitrary sets of analytic structural rules, and basic
proof-theoretic metatheory (derived identity for all formulas, closure under display equivalence,
uniform substitution, rule-set monotonicity, derivation size, and translation of
$\mathbf{L}_{\mathrm{LE}}$ into $\mathbf{D.LE}$).

All constructions are universe-polymorphic over arbitrary LE-signatures `LESig.{u}` and atomic
proposition types `α : Type w`. All theorems are proved under standard Lean axioms.

## Main declarations

- `DisplayCalculus.MStruct`, `DisplayCalculus.MSequent`, `DisplayCalculus.MStruct.inst`,
  `DisplayCalculus.MSequent.inst`, `DisplayCalculus.MStruct.inst_subst`,
  `DisplayCalculus.MSequent.inst_subst`, `DisplayCalculus.MStruct.occCount`,
  `DisplayCalculus.MSequent.occCount`, `DisplayCalculus.MStruct.AllPrim`,
  `DisplayCalculus.MSequent.AllPrim`, `DisplayCalculus.MStruct.toFormula`.
- `DisplayCalculus.AnalyticStructuralRule`, `DisplayCalculus.AnalyticStructuralRule.AllPrimConcl`.
- `DisplayCalculus.orientedFormulaDeriv`, `DisplayCalculus.LELogicDeriv`.
- `DisplayCalculus.CutFreeDeriv`, `DisplayCalculus.DisplayDeriv`,
  `DisplayCalculus.CutFreeProvable`, `DisplayCalculus.Provable`.
- `DisplayCalculus.CutFreeDeriv.toDisplayDeriv`, `DisplayCalculus.CutFreeDeriv.ofDisplayEquiv`,
  `DisplayCalculus.DisplayDeriv.ofDisplayEquiv`, `DisplayCalculus.CutFreeDeriv.idFormula`,
  `DisplayCalculus.DisplayDeriv.idFormula`, `DisplayCalculus.CutFreeDeriv.subst`,
  `DisplayCalculus.DisplayDeriv.subst`, `DisplayCalculus.CutFreeDeriv.mono`,
  `DisplayCalculus.DisplayDeriv.mono`, `DisplayCalculus.CutFreeDeriv.size`,
  `DisplayCalculus.CutFreeDeriv.size_pos`, `DisplayCalculus.LELogicDeriv.toDisplayDeriv`.
-/

public section

universe u w

namespace DisplayCalculus

/-! ### Metastructures and Analytic Structural Rules -/

/-- Sorted structural metastructures built from indexed structural metavariables and structural
connectives of `sig`. -/
inductive MStruct (sig : LESig.{u}) : SortTag → Type u
  /-- Structural metavariable of sort `s` and index `id`. -/
  | mvar (s : SortTag) (id : ℕ) : MStruct sig s
  /-- Application of a structural connective `o : StructOp sig s` to argument metastructures. -/
  | op {s : SortTag} (o : StructOp sig s)
      (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) : MStruct sig s

/-- A metasequent $\Phi \vdash \Psi$ pairing an $\mathcal{F}$-metastructure with a
$\mathcal{G}$-metastructure. -/
abbrev MSequent (sig : LESig.{u}) : Type u :=
  MStruct sig .fSort × MStruct sig .gSort

namespace MStruct

variable {sig : LESig.{u}} {α β : Type w}

/-- Instantiate a metastructure under a sort-preserving structural valuation `ρ`. -/
def inst (ρ : (t : SortTag) → ℕ → Struct sig α t) :
    {s : SortTag} → MStruct sig s → Struct sig α s
  | s, .mvar _ id => ρ s id
  | _, .op o args => .op o (fun i => (args i).inst ρ)

@[simp] theorem inst_mvar (ρ : (t : SortTag) → ℕ → Struct sig α t) (s : SortTag) (id : ℕ) :
    (MStruct.mvar (sig := sig) s id).inst ρ = ρ s id := by rfl

@[simp] theorem inst_op (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag}
    (o : StructOp sig s) (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) :
    (MStruct.op o args).inst ρ = .op o (fun i => (args i).inst ρ) := by rfl

/-- Uniform formula substitution commutes with metastructure instantiation. -/
@[simp] theorem inst_subst (σ : α → Formula sig β) (ρ : (t : SortTag) → ℕ → Struct sig α t)
    {s : SortTag} (M : MStruct sig s) :
    (M.inst ρ).subst σ = M.inst (fun t id => (ρ t id).subst σ) := by
  induction M with
  | mvar s id => rfl
  | op o args ih =>
    simp only [inst_op, Struct.subst_op]
    congr 1; funext i; exact ih i

/-- Number of occurrences of structural metavariable `(t, id)` in a metastructure. -/
def occCount (t : SortTag) (id : ℕ) : {s : SortTag} → MStruct sig s → ℕ
  | s, .mvar _ j => if s = t ∧ j = id then 1 else 0
  | _, .op _ args => ∑ i, (args i).occCount t id

@[simp] theorem occCount_mvar (t : SortTag) (id : ℕ) (s : SortTag) (j : ℕ) :
    (MStruct.mvar (sig := sig) s j).occCount t id = if s = t ∧ j = id then 1 else 0 := by rfl

@[simp] theorem occCount_op (t : SortTag) (id : ℕ) {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) :
    (MStruct.op o args).occCount t id = ∑ i, (args i).occCount t id := by rfl

/-- Predicate holding when every structural connective in a metastructure is a primitive proxy. -/
def AllPrim : {s : SortTag} → MStruct sig s → Prop
  | _, .mvar _ _ => True
  | _, .op o args => o.isPrim ∧ ∀ i, (args i).AllPrim

@[simp] theorem allPrim_mvar (s : SortTag) (id : ℕ) :
    (MStruct.mvar (sig := sig) s id).AllPrim := by trivial

@[simp] theorem allPrim_op {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) :
    (MStruct.op o args).AllPrim ↔ o.isPrim ∧ ∀ i, (args i).AllPrim := by rfl

/-- Convert a primitive-only metastructure into a formula under a formula valuation `ρ`. -/
def toFormula {s : SortTag} :
    (M : MStruct sig s) → M.AllPrim → ((t : SortTag) → ℕ → Formula sig α) → Formula sig α
  | .mvar s id, _, ρ => ρ s id
  | .op (.prim o) args, h, ρ =>
    .app o (fun i => (args i).toFormula (((allPrim_op (.prim o) args).mp h).2 i) ρ)
  | .op (.res o k hnone) args, h, _ =>
    False.elim (StructOp.isPrim_res o k hnone ((allPrim_op (.res o k hnone) args).mp h).1)

@[simp] theorem toFormula_mvar (s : SortTag) (id : ℕ)
    (h : (MStruct.mvar (sig := sig) s id).AllPrim)
    (ρ : (t : SortTag) → ℕ → Formula sig α) :
    (MStruct.mvar s id).toFormula h ρ = ρ s id := by rfl

@[simp] theorem toFormula_op_prim {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (sig.arity o)) → MStruct sig (s.act (sig.ot o i)))
    (h : (MStruct.op (.prim o) args).AllPrim)
    (ρ : (t : SortTag) → ℕ → Formula sig α) :
    (MStruct.op (.prim o) args).toFormula h ρ =
      .app o (fun i => (args i).toFormula (((allPrim_op (.prim o) args).mp h).2 i) ρ) := by rfl

end MStruct

namespace MSequent

variable {sig : LESig.{u}} {α β : Type w}

/-- Instantiate a metasequent under a structural valuation `ρ`. -/
def inst (ρ : (t : SortTag) → ℕ → Struct sig α t) (M : MSequent sig) : Sequent sig α :=
  (M.1.inst ρ, M.2.inst ρ)

@[simp] theorem inst_mk (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (Φ : MStruct sig .fSort) (Ψ : MStruct sig .gSort) :
    MSequent.inst ρ (Φ, Ψ) = (Φ.inst ρ, Ψ.inst ρ) := by rfl

/-- Uniform formula substitution commutes with metasequent instantiation. -/
@[simp] theorem inst_subst (σ : α → Formula sig β) (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (M : MSequent sig) :
    Sequent.subst σ (M.inst ρ) = M.inst (fun t id => (ρ t id).subst σ) := by
  rcases M with ⟨Φ, Ψ⟩
  simp [MSequent.inst]

/-- Total number of occurrences of structural metavariable `(t, id)` in a metasequent. -/
def occCount (t : SortTag) (id : ℕ) (M : MSequent sig) : ℕ :=
  M.1.occCount t id + M.2.occCount t id

@[simp] theorem occCount_mk (t : SortTag) (id : ℕ)
    (Φ : MStruct sig .fSort) (Ψ : MStruct sig .gSort) :
    MSequent.occCount t id (Φ, Ψ) = Φ.occCount t id + Ψ.occCount t id := by rfl

/-- Predicate holding when both sides of a metasequent use only primitive structural proxies. -/
def AllPrim (M : MSequent sig) : Prop :=
  M.1.AllPrim ∧ M.2.AllPrim

@[simp] theorem allPrim_mk (Φ : MStruct sig .fSort) (Ψ : MStruct sig .gSort) :
    MSequent.AllPrim (Φ, Ψ) ↔ Φ.AllPrim ∧ Ψ.AllPrim := by rfl

end MSequent

/-- An analytic structural rule of a display calculus over `sig`: each structural metavariable
occurs at most once in the conclusion, and every metavariable in a premise occurs in the
conclusion. -/
structure AnalyticStructuralRule (sig : LESig.{u}) : Type u where
  /-- Number of premises of the rule. -/
  numPrem : ℕ
  /-- Family of premise metasequents. -/
  premises : Fin numPrem → MSequent sig
  /-- Conclusion metasequent. -/
  concl : MSequent sig
  /-- Each structural metavariable occurs at most once in the conclusion. -/
  concl_linear : ∀ (s : SortTag) (id : ℕ), concl.occCount s id ≤ 1
  /-- Every structural metavariable occurring in a premise occurs in the conclusion. -/
  prem_subset_concl : ∀ (i : Fin numPrem) (s : SortTag) (id : ℕ),
    0 < (premises i).occCount s id → 0 < concl.occCount s id

/-- Predicate expressing that every structural connective occurring in the conclusion of an
analytic structural rule is a primitive proxy. -/
def AnalyticStructuralRule.AllPrimConcl {sig : LESig.{u}}
    (r : AnalyticStructuralRule sig) : Prop :=
  r.concl.AllPrim

@[simp] theorem AnalyticStructuralRule.allPrimConcl_iff {sig : LESig.{u}}
    (r : AnalyticStructuralRule sig) :
    r.AllPrimConcl ↔ r.concl.AllPrim := by rfl

/-! ### Basic Normal LE-Logic $\mathbf{L}_{\mathrm{LE}}$ -/

/-- Left endpoint of a sort-oriented pair of formulas: `φ` for `fSort`, `ψ` for `gSort`. -/
@[expose] def orientedLeft {sig : LESig.{u}} {α : Type w}
    (s : SortTag) (φ ψ : Formula sig α) : Formula sig α :=
  match s with
  | .fSort => φ
  | .gSort => ψ

/-- Right endpoint of a sort-oriented pair of formulas: `ψ` for `fSort`, `φ` for `gSort`. -/
@[expose] def orientedRight {sig : LESig.{u}} {α : Type w}
    (s : SortTag) (φ ψ : Formula sig α) : Formula sig α :=
  match s with
  | .fSort => ψ
  | .gSort => φ

/-- Orient a binary formula relation `R` by a sort tag: `R φ ψ` for `fSort` and `R ψ φ` for
`gSort`. -/
@[expose] def orientedFormulaDeriv {sig : LESig.{u}} {α : Type w}
    (R : Formula sig α → Formula sig α → Prop) (s : SortTag)
    (φ ψ : Formula sig α) : Prop :=
  R (orientedLeft s φ ψ) (orientedRight s φ ψ)

@[simp] theorem orientedLeft_fSort {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) :
    orientedLeft .fSort φ ψ = φ := rfl

@[simp] theorem orientedLeft_gSort {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) :
    orientedLeft .gSort φ ψ = ψ := rfl

@[simp] theorem orientedRight_fSort {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) :
    orientedRight .fSort φ ψ = ψ := rfl

@[simp] theorem orientedRight_gSort {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) :
    orientedRight .gSort φ ψ = φ := rfl

@[simp] theorem orientedFormulaDeriv_fSort {sig : LESig.{u}} {α : Type w}
    (R : Formula sig α → Formula sig α → Prop) (φ ψ : Formula sig α) :
    orientedFormulaDeriv R .fSort φ ψ = R φ ψ := rfl

@[simp] theorem orientedFormulaDeriv_gSort {sig : LESig.{u}} {α : Type w}
    (R : Formula sig α → Formula sig α → Prop) (φ ψ : Formula sig α) :
    orientedFormulaDeriv R .gSort φ ψ = R ψ φ := rfl

/-- Sequent derivability $\varphi \vdash \psi$ in the normal lattice-expansion logic
$\mathbf{L}_{\mathrm{LE}}$ over `sig` generated by additional axiom sequents `ax`. -/
inductive LELogicDeriv (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) :
    Formula sig α → Formula sig α → Prop
  /-- Axiom membership. -/
  | axMem {φ ψ : Formula sig α} (h : (φ, ψ) ∈ ax) : LELogicDeriv sig ax φ ψ
  /-- Closure under uniform substitution. -/
  | subst (σ : α → Formula sig α) {φ ψ : Formula sig α} :
      LELogicDeriv sig ax φ ψ → LELogicDeriv sig ax (φ.subst σ) (ψ.subst σ)
  /-- Reflexivity $\varphi \vdash \varphi$. -/
  | refl (φ : Formula sig α) : LELogicDeriv sig ax φ φ
  /-- Transitivity (cut) on formula sequents. -/
  | trans {φ χ ψ : Formula sig α} :
      LELogicDeriv sig ax φ χ → LELogicDeriv sig ax χ ψ → LELogicDeriv sig ax φ ψ
  /-- Bottom axiom $\bot \vdash \varphi$. -/
  | botL (φ : Formula sig α) : LELogicDeriv sig ax .bot φ
  /-- Top axiom $\varphi \vdash \top$. -/
  | topR (φ : Formula sig α) : LELogicDeriv sig ax φ .top
  /-- Left meet projection $\varphi \wedge \psi \vdash \varphi$. -/
  | andL₁ (φ ψ : Formula sig α) : LELogicDeriv sig ax (.and φ ψ) φ
  /-- Right meet projection $\varphi \wedge \psi \vdash \psi$. -/
  | andL₂ (φ ψ : Formula sig α) : LELogicDeriv sig ax (.and φ ψ) ψ
  /-- Meet introduction rule. -/
  | andR {χ φ ψ : Formula sig α} :
      LELogicDeriv sig ax χ φ → LELogicDeriv sig ax χ ψ → LELogicDeriv sig ax χ (.and φ ψ)
  /-- Left join injection $\varphi \vdash \varphi \vee \psi$. -/
  | orR₁ (φ ψ : Formula sig α) : LELogicDeriv sig ax φ (.or φ ψ)
  /-- Right join injection $\psi \vdash \varphi \vee \psi$. -/
  | orR₂ (φ ψ : Formula sig α) : LELogicDeriv sig ax ψ (.or φ ψ)
  /-- Join elimination rule. -/
  | orL {φ ψ χ : Formula sig α} :
      LELogicDeriv sig ax φ χ → LELogicDeriv sig ax ψ χ → LELogicDeriv sig ax (.or φ ψ) χ
  /-- Normality of $\mathcal{F}$-connectives on bottom. -/
  | appBot (f : sig.Op .fSort) (k : Fin (sig.arity f))
      (args : Fin (sig.arity f) → Formula sig α) :
      LELogicDeriv sig ax
        (.app f (fun i => if i = k then Formula.botOT (sig.ot f k) else args i)) .bot
  /-- Distribution of $\mathcal{F}$-connectives over joins. -/
  | appOr (f : sig.Op .fSort) (k : Fin (sig.arity f))
      (args : Fin (sig.arity f) → Formula sig α) (φ ψ : Formula sig α) :
      LELogicDeriv sig ax
        (.app f (fun i => if i = k then Formula.orOT (sig.ot f k) φ ψ else args i))
        (.or (.app f (fun i => if i = k then φ else args i))
             (.app f (fun i => if i = k then ψ else args i)))
  /-- Normality of $\mathcal{G}$-connectives on top. -/
  | appTop (g : sig.Op .gSort) (k : Fin (sig.arity g))
      (args : Fin (sig.arity g) → Formula sig α) :
      LELogicDeriv sig ax .top
        (.app g (fun i => if i = k then Formula.topOT (sig.ot g k) else args i))
  /-- Distribution of $\mathcal{G}$-connectives over meets. -/
  | appAnd (g : sig.Op .gSort) (k : Fin (sig.arity g))
      (args : Fin (sig.arity g) → Formula sig α) (φ ψ : Formula sig α) :
      LELogicDeriv sig ax
        (.and (.app g (fun i => if i = k then φ else args i))
              (.app g (fun i => if i = k then ψ else args i)))
        (.app g (fun i => if i = k then Formula.andOT (sig.ot g k) φ ψ else args i))
  /-- Coordinatewise monotonicity/antitonicity of primitive connectives. -/
  | appMono {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      (args : Fin (sig.arity o) → Formula sig α) {φ ψ : Formula sig α} :
      orientedFormulaDeriv (LELogicDeriv sig ax) (SortTag.fSort.act (sig.ot o k)) φ ψ →
      LELogicDeriv sig ax
        (.app o (fun i => if i = k then φ else args i))
        (.app o (fun i => if i = k then ψ else args i))
  /-- Forward primitive residuation rule when `sig.primRes o k = some o'`. -/
  | resFwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
      (h : sig.primRes o k = some o')
      (args : Fin (sig.arity o) → Formula sig α) (ψ : Formula sig α) :
      orientedFormulaDeriv (LELogicDeriv sig ax) s (.app o args) ψ →
      LELogicDeriv sig ax
        (orientedLeft (s.act (sig.ot o k)) (args k)
          (.app o' (fun i =>
            let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
            if j = k then ψ else args j)))
        (orientedRight (s.act (sig.ot o k)) (args k)
          (.app o' (fun i =>
            let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
            if j = k then ψ else args j)))
  /-- Backward primitive residuation rule when `sig.primRes o k = some o'`. -/
  | resBwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
      (h : sig.primRes o k = some o')
      (args : Fin (sig.arity o) → Formula sig α) (ψ : Formula sig α) :
      orientedFormulaDeriv (LELogicDeriv sig ax) (s.act (sig.ot o k)) (args k)
        (.app o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then ψ else args j)) →
      LELogicDeriv sig ax
        (orientedLeft s (.app o args) ψ) (orientedRight s (.app o args) ψ)

/-! ### Proper Display Calculus Derivations -/

/-- Cut-free derivations in the proper display calculus $\mathbf{D.LE}$ over `sig` extended with
analytic structural rules `RSet`. -/
inductive CutFreeDeriv (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig)) (α : Type w) :
    Sequent sig α → Type (max u w)
  /-- Atomic identity axiom $p \vdash p$. -/
  | idAtom (a : α) : CutFreeDeriv sig RSet α (.form .fSort (.atom a), .form .gSort (.atom a))
  /-- Single bidirectional display rule step. -/
  | display {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
      CutFreeDeriv sig RSet α S₁ → CutFreeDeriv sig RSet α S₂
  /-- Structural left weakening $\hat{\top}_W$. -/
  | topHatW (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α (.topHat, Δ) → CutFreeDeriv sig RSet α (Γ, Δ)
  /-- Structural right weakening $\check{\bot}_W$. -/
  | botCheckW {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort) :
      CutFreeDeriv sig RSet α (Γ, .botCheck) → CutFreeDeriv sig RSet α (Γ, Δ)
  /-- Left introduction rule $\top_L$. -/
  | topL {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α (.topHat, Δ) → CutFreeDeriv sig RSet α (.form .fSort .top, Δ)
  /-- Right introduction axiom $\top_R$. -/
  | topR (Γ : Struct sig α .fSort) : CutFreeDeriv sig RSet α (Γ, .form .gSort .top)
  /-- Left introduction axiom $\bot_L$. -/
  | botL (Δ : Struct sig α .gSort) : CutFreeDeriv sig RSet α (.form .fSort .bot, Δ)
  /-- Right introduction rule $\bot_R$. -/
  | botR {Γ : Struct sig α .fSort} :
      CutFreeDeriv sig RSet α (Γ, .botCheck) → CutFreeDeriv sig RSet α (Γ, .form .gSort .bot)
  /-- First left conjunction rule $\wedge_{L1}$. -/
  | andL₁ {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α (.form .fSort A, Δ) →
      CutFreeDeriv sig RSet α (.form .fSort (.and A B), Δ)
  /-- Second left conjunction rule $\wedge_{L2}$. -/
  | andL₂ (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α (.form .fSort B, Δ) →
      CutFreeDeriv sig RSet α (.form .fSort (.and A B), Δ)
  /-- Right conjunction rule $\wedge_R$. -/
  | andR {Γ : Struct sig α .fSort} {A B : Formula sig α} :
      CutFreeDeriv sig RSet α (Γ, .form .gSort A) →
      CutFreeDeriv sig RSet α (Γ, .form .gSort B) →
      CutFreeDeriv sig RSet α (Γ, .form .gSort (.and A B))
  /-- Left disjunction rule $\vee_L$. -/
  | orL {A B : Formula sig α} {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α (.form .fSort A, Δ) →
      CutFreeDeriv sig RSet α (.form .fSort B, Δ) →
      CutFreeDeriv sig RSet α (.form .fSort (.or A B), Δ)
  /-- First right disjunction rule $\vee_{R1}$. -/
  | orR₁ {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α) :
      CutFreeDeriv sig RSet α (Γ, .form .gSort A) →
      CutFreeDeriv sig RSet α (Γ, .form .gSort (.or A B))
  /-- Second right disjunction rule $\vee_{R2}$. -/
  | orR₂ {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α} :
      CutFreeDeriv sig RSet α (Γ, .form .gSort B) →
      CutFreeDeriv sig RSet α (Γ, .form .gSort (.or A B))
  /-- Left introduction rule $f_L$ for $f \in \mathcal{F}$. -/
  | fL (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α) {Δ : Struct sig α .gSort} :
      CutFreeDeriv sig RSet α
        (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ) →
      CutFreeDeriv sig RSet α (.form .fSort (.app f A), Δ)
  /-- Right introduction rule $f_R$ for $f \in \mathcal{F}$. -/
  | fR (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
      (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i))) :
      ((i : Fin (sig.arity f)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) →
      CutFreeDeriv sig RSet α (.op (.prim f) Ξ, .form .gSort (.app f A))
  /-- Left introduction rule $g_L$ for $g \in \mathcal{G}$. -/
  | gL (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
      (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i))) :
      ((i : Fin (sig.arity g)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) →
      CutFreeDeriv sig RSet α (.form .fSort (.app g A), .op (.prim g) Ξ)
  /-- Right introduction rule $g_R$ for $g \in \mathcal{G}$. -/
  | gR (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α) {Γ : Struct sig α .fSort} :
      CutFreeDeriv sig RSet α
        (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i))) →
      CutFreeDeriv sig RSet α (Γ, .form .gSort (.app g A))
  /-- Instance of an analytic structural rule `r ∈ RSet`. -/
  | rule (r : AnalyticStructuralRule sig) (hr : r ∈ RSet)
      (ρ : (s : SortTag) → ℕ → Struct sig α s) :
      ((i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) →
      CutFreeDeriv sig RSet α (r.concl.inst ρ)

/-- Derivations (with cut) in the proper display calculus $\mathbf{D.LE}$ over `sig` extended with
analytic structural rules `RSet`. -/
inductive DisplayDeriv (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig)) (α : Type w) :
    Sequent sig α → Type (max u w)
  /-- Atomic identity axiom $p \vdash p$. -/
  | idAtom (a : α) : DisplayDeriv sig RSet α (.form .fSort (.atom a), .form .gSort (.atom a))
  /-- Single bidirectional display rule step. -/
  | display {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
      DisplayDeriv sig RSet α S₁ → DisplayDeriv sig RSet α S₂
  /-- Structural left weakening $\hat{\top}_W$. -/
  | topHatW (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (.topHat, Δ) → DisplayDeriv sig RSet α (Γ, Δ)
  /-- Structural right weakening $\check{\bot}_W$. -/
  | botCheckW {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort) :
      DisplayDeriv sig RSet α (Γ, .botCheck) → DisplayDeriv sig RSet α (Γ, Δ)
  /-- Left introduction rule $\top_L$. -/
  | topL {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (.topHat, Δ) → DisplayDeriv sig RSet α (.form .fSort .top, Δ)
  /-- Right introduction axiom $\top_R$. -/
  | topR (Γ : Struct sig α .fSort) : DisplayDeriv sig RSet α (Γ, .form .gSort .top)
  /-- Left introduction axiom $\bot_L$. -/
  | botL (Δ : Struct sig α .gSort) : DisplayDeriv sig RSet α (.form .fSort .bot, Δ)
  /-- Right introduction rule $\bot_R$. -/
  | botR {Γ : Struct sig α .fSort} :
      DisplayDeriv sig RSet α (Γ, .botCheck) → DisplayDeriv sig RSet α (Γ, .form .gSort .bot)
  /-- First left conjunction rule $\wedge_{L1}$. -/
  | andL₁ {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (.form .fSort A, Δ) →
      DisplayDeriv sig RSet α (.form .fSort (.and A B), Δ)
  /-- Second left conjunction rule $\wedge_{L2}$. -/
  | andL₂ (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (.form .fSort B, Δ) →
      DisplayDeriv sig RSet α (.form .fSort (.and A B), Δ)
  /-- Right conjunction rule $\wedge_R$. -/
  | andR {Γ : Struct sig α .fSort} {A B : Formula sig α} :
      DisplayDeriv sig RSet α (Γ, .form .gSort A) →
      DisplayDeriv sig RSet α (Γ, .form .gSort B) →
      DisplayDeriv sig RSet α (Γ, .form .gSort (.and A B))
  /-- Left disjunction rule $\vee_L$. -/
  | orL {A B : Formula sig α} {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (.form .fSort A, Δ) →
      DisplayDeriv sig RSet α (.form .fSort B, Δ) →
      DisplayDeriv sig RSet α (.form .fSort (.or A B), Δ)
  /-- First right disjunction rule $\vee_{R1}$. -/
  | orR₁ {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α) :
      DisplayDeriv sig RSet α (Γ, .form .gSort A) →
      DisplayDeriv sig RSet α (Γ, .form .gSort (.or A B))
  /-- Second right disjunction rule $\vee_{R2}$. -/
  | orR₂ {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α} :
      DisplayDeriv sig RSet α (Γ, .form .gSort B) →
      DisplayDeriv sig RSet α (Γ, .form .gSort (.or A B))
  /-- Left introduction rule $f_L$ for $f \in \mathcal{F}$. -/
  | fL (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α) {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α
        (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ) →
      DisplayDeriv sig RSet α (.form .fSort (.app f A), Δ)
  /-- Right introduction rule $f_R$ for $f \in \mathcal{F}$. -/
  | fR (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
      (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i))) :
      ((i : Fin (sig.arity f)) → DisplayDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) →
      DisplayDeriv sig RSet α (.op (.prim f) Ξ, .form .gSort (.app f A))
  /-- Left introduction rule $g_L$ for $g \in \mathcal{G}$. -/
  | gL (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
      (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i))) :
      ((i : Fin (sig.arity g)) → DisplayDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) →
      DisplayDeriv sig RSet α (.form .fSort (.app g A), .op (.prim g) Ξ)
  /-- Right introduction rule $g_R$ for $g \in \mathcal{G}$. -/
  | gR (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α) {Γ : Struct sig α .fSort} :
      DisplayDeriv sig RSet α
        (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i))) →
      DisplayDeriv sig RSet α (Γ, .form .gSort (.app g A))
  /-- Instance of an analytic structural rule `r ∈ RSet`. -/
  | rule (r : AnalyticStructuralRule sig) (hr : r ∈ RSet)
      (ρ : (s : SortTag) → ℕ → Struct sig α s) :
      ((i : Fin r.numPrem) → DisplayDeriv sig RSet α ((r.premises i).inst ρ)) →
      DisplayDeriv sig RSet α (r.concl.inst ρ)
  /-- Cut rule $\mathrm{Cut}_A$. -/
  | cut (A : Formula sig α) {Γ : Struct sig α .fSort} {Δ : Struct sig α .gSort} :
      DisplayDeriv sig RSet α (Γ, .form .gSort A) →
      DisplayDeriv sig RSet α (.form .fSort A, Δ) →
      DisplayDeriv sig RSet α (Γ, Δ)

/-- Provability (with cut) in $\mathbf{D.LE} + R$. -/
abbrev Provable (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig)) (α : Type w)
    (S : Sequent sig α) : Prop :=
  Nonempty (DisplayDeriv sig RSet α S)

/-- Cut-free provability in $\mathbf{D.LE} + R$. -/
abbrev CutFreeProvable (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig)) (α : Type w)
    (S : Sequent sig α) : Prop :=
  Nonempty (CutFreeDeriv sig RSet α S)

/-! ### Basic Metatheory of $\mathbf{D.LE}$ -/

private theorem mkFormulaSeq_form_self {sig : LESig.{u}} {α : Type w} (s : SortTag)
    (A : Formula sig α) :
    mkFormulaSeq (.form s A) A = (.form .fSort A, .form .gSort A) := by
  cases s <;> rfl

private theorem subst_op_prim {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i))) :
    (Struct.op (.prim o) args).subst σ = .op (.prim o) (fun i => (args i).subst σ) :=
  Struct.subst_op σ (.prim o) args

namespace CutFreeDeriv

variable {sig : LESig.{u}} {RSet R₁ R₂ : Set (AnalyticStructuralRule sig)} {α β : Type w}

/-- Every cut-free derivation embeds into a full derivation. -/
def toDisplayDeriv : {S : Sequent sig α} → CutFreeDeriv sig RSet α S → DisplayDeriv sig RSet α S
  | _, .idAtom a => .idAtom a
  | _, .display h d => .display h d.toDisplayDeriv
  | _, .topHatW Γ d => .topHatW Γ d.toDisplayDeriv
  | _, .botCheckW Δ d => .botCheckW Δ d.toDisplayDeriv
  | _, .topL d => .topL d.toDisplayDeriv
  | _, .topR Γ => .topR Γ
  | _, .botL Δ => .botL Δ
  | _, .botR d => .botR d.toDisplayDeriv
  | _, .andL₁ B d => .andL₁ B d.toDisplayDeriv
  | _, .andL₂ A d => .andL₂ A d.toDisplayDeriv
  | _, .andR d₁ d₂ => .andR d₁.toDisplayDeriv d₂.toDisplayDeriv
  | _, .orL d₁ d₂ => .orL d₁.toDisplayDeriv d₂.toDisplayDeriv
  | _, .orR₁ B d => .orR₁ B d.toDisplayDeriv
  | _, .orR₂ A d => .orR₂ A d.toDisplayDeriv
  | _, .fL f A d => .fL f A d.toDisplayDeriv
  | _, .fR f A Ξ ds => .fR f A Ξ (fun i => (ds i).toDisplayDeriv)
  | _, .gL g A Ξ ds => .gL g A Ξ (fun i => (ds i).toDisplayDeriv)
  | _, .gR g A d => .gR g A d.toDisplayDeriv
  | _, .rule r hr ρ ds => .rule r hr ρ (fun i => (ds i).toDisplayDeriv)

/-- Cut-free provability is closed under display equivalence. -/
theorem provable_ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂)
    (hd : CutFreeProvable sig RSet α S₁) : CutFreeProvable sig RSet α S₂ := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => exact hd
  | tail _ hstep ih =>
    rcases ih with ⟨d⟩
    exact ⟨.display hstep d⟩

/-- Display-equivalent sequents are equiderivable without cut. -/
theorem provable_iff_ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    CutFreeProvable sig RSet α S₁ ↔ CutFreeProvable sig RSet α S₂ :=
  ⟨provable_ofDisplayEquiv h, provable_ofDisplayEquiv h.symm⟩

/-- Transport a cut-free derivation along display equivalence. -/
noncomputable def ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂)
    (d : CutFreeDeriv sig RSet α S₁) : CutFreeDeriv sig RSet α S₂ := by
  classical
  exact if heq : S₁ = S₂ then heq ▸ d else (provable_ofDisplayEquiv h ⟨d⟩).some

@[simp] theorem ofDisplayEquiv_refl {S : Sequent sig α} (d : CutFreeDeriv sig RSet α S) :
    d.ofDisplayEquiv (DisplayEquiv.refl S) = d := by
  classical
  simp [ofDisplayEquiv]

/-- General identity sequent $A \vdash A$ is cut-free derivable for every formula `A`. -/
def idFormula : (A : Formula sig α) → CutFreeDeriv sig RSet α (.form .fSort A, .form .gSort A)
  | .atom a => .idAtom a
  | .bot => .botL (.form .gSort .bot)
  | .top => .topR (.form .fSort .top)
  | .and φ ψ => .andR (.andL₁ ψ (idFormula φ)) (.andL₂ φ (idFormula ψ))
  | .or φ ψ => .orL (.orR₁ ψ (idFormula φ)) (.orR₂ φ (idFormula ψ))
  | .app (s := .fSort) f args =>
    .fL f args (.fR f args (fun i => .form (SortTag.fSort.act (sig.ot f i)) (args i))
      (fun i => (mkFormulaSeq_form_self _ (args i)).symm ▸ idFormula (args i)))
  | .app (s := .gSort) g args =>
    .gR g args (.gL g args (fun i => .form (SortTag.gSort.act (sig.ot g i)) (args i))
      (fun i => (mkFormulaSeq_form_self _ (args i)).symm ▸ idFormula (args i)))

/-- Cut-free derivations are closed under uniform formula substitution. -/
def subst (σ : α → Formula sig β) :
    {S : Sequent sig α} → CutFreeDeriv sig RSet α S →
      CutFreeDeriv sig RSet β (Sequent.subst σ S)
  | _, .idAtom a => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_atom]
    exact idFormula (σ a)
  | _, .display h d => .display (h.subst σ) (d.subst σ)
  | _, .topHatW Γ d => by
    simp only [Sequent.subst_mk]
    exact .topHatW (Γ.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_topHat] using d.subst σ)
  | _, .botCheckW Δ d => by
    simp only [Sequent.subst_mk]
    exact .botCheckW (Δ.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_botCheck] using d.subst σ)
  | _, .topL d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_top]
    exact .topL (by simpa only [Sequent.subst_mk, Struct.subst_topHat] using d.subst σ)
  | _, .topR Γ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_top]
    exact .topR (Γ.subst σ)
  | _, .botL Δ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_bot]
    exact .botL (Δ.subst σ)
  | _, .botR d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_bot]
    exact .botR (by simpa only [Sequent.subst_mk, Struct.subst_botCheck] using d.subst σ)
  | _, .andL₁ B d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andL₁ (B.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .andL₂ A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andL₂ (A.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .andR d₁ d₂ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andR
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₁.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₂.subst σ)
  | _, .orL d₁ d₂ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orL
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₁.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₂.subst σ)
  | _, .orR₁ B d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orR₁ (B.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .orR₂ A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orR₂ (A.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .fL f A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app]
    exact .fL f (fun i => (A i).subst σ) (by simpa [subst_op_prim] using d.subst σ)
  | _, .fR f A Ξ ds => by
    simp only [Sequent.subst_mk, subst_op_prim, Struct.subst_form, Formula.subst_app]
    exact .fR f (fun i => (A i).subst σ) (fun i => (Ξ i).subst σ)
      (fun i => by simpa [mkFormulaSeq] using (ds i).subst σ)
  | _, .gL g A Ξ ds => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app, subst_op_prim]
    exact .gL g (fun i => (A i).subst σ) (fun i => (Ξ i).subst σ)
      (fun i => by simpa [mkFormulaSeq] using (ds i).subst σ)
  | _, .gR g A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app]
    exact .gR g (fun i => (A i).subst σ) (by simpa [subst_op_prim] using d.subst σ)
  | _, .rule r hr ρ ds => by
    rw [MSequent.inst_subst]
    exact .rule r hr (fun t id => (ρ t id).subst σ)
      (fun i => by simpa [MSequent.inst_subst] using (ds i).subst σ)

/-- Cut-free derivations are monotone in the set of analytic structural rules. -/
def mono (hR : R₁ ⊆ R₂) :
    {S : Sequent sig α} → CutFreeDeriv sig R₁ α S → CutFreeDeriv sig R₂ α S
  | _, .idAtom a => .idAtom a
  | _, .display h d => .display h (d.mono hR)
  | _, .topHatW Γ d => .topHatW Γ (d.mono hR)
  | _, .botCheckW Δ d => .botCheckW Δ (d.mono hR)
  | _, .topL d => .topL (d.mono hR)
  | _, .topR Γ => .topR Γ
  | _, .botL Δ => .botL Δ
  | _, .botR d => .botR (d.mono hR)
  | _, .andL₁ B d => .andL₁ B (d.mono hR)
  | _, .andL₂ A d => .andL₂ A (d.mono hR)
  | _, .andR d₁ d₂ => .andR (d₁.mono hR) (d₂.mono hR)
  | _, .orL d₁ d₂ => .orL (d₁.mono hR) (d₂.mono hR)
  | _, .orR₁ B d => .orR₁ B (d.mono hR)
  | _, .orR₂ A d => .orR₂ A (d.mono hR)
  | _, .fL f A d => .fL f A (d.mono hR)
  | _, .fR f A Ξ ds => .fR f A Ξ (fun i => (ds i).mono hR)
  | _, .gL g A Ξ ds => .gL g A Ξ (fun i => (ds i).mono hR)
  | _, .gR g A d => .gR g A (d.mono hR)
  | _, .rule r hr ρ ds => .rule r (hR hr) ρ (fun i => (ds i).mono hR)

/-- Number of inference nodes in a cut-free derivation (strictly positive, strictly larger than
the size of every immediate premise subderivation). -/
def size : {S : Sequent sig α} → CutFreeDeriv sig RSet α S → ℕ
  | _, .idAtom _ => 1
  | _, .display _ d => d.size + 1
  | _, .topHatW _ d => d.size + 1
  | _, .botCheckW _ d => d.size + 1
  | _, .topL d => d.size + 1
  | _, .topR _ => 1
  | _, .botL _ => 1
  | _, .botR d => d.size + 1
  | _, .andL₁ _ d => d.size + 1
  | _, .andL₂ _ d => d.size + 1
  | _, .andR d₁ d₂ => d₁.size + d₂.size + 1
  | _, .orL d₁ d₂ => d₁.size + d₂.size + 1
  | _, .orR₁ _ d => d.size + 1
  | _, .orR₂ _ d => d.size + 1
  | _, .fL _ _ d => d.size + 1
  | _, .fR _ _ _ ds => 1 + ∑ i, (ds i).size
  | _, .gL _ _ _ ds => 1 + ∑ i, (ds i).size
  | _, .gR _ _ d => d.size + 1
  | _, .rule _ _ _ ds => 1 + ∑ i, (ds i).size

@[simp] theorem size_idAtom (a : α) :
    (CutFreeDeriv.idAtom (sig := sig) (RSet := RSet) a).size = 1 := by rfl

@[simp] theorem size_display {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂)
    (d : CutFreeDeriv sig RSet α S₁) : (CutFreeDeriv.display h d).size = d.size + 1 := by rfl

@[simp] theorem size_topHatW (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.topHat, Δ)) :
    (CutFreeDeriv.topHatW Γ d).size = d.size + 1 := by rfl

@[simp] theorem size_botCheckW {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort)
    (d : CutFreeDeriv sig RSet α (Γ, .botCheck)) :
    (CutFreeDeriv.botCheckW Δ d).size = d.size + 1 := by rfl

@[simp] theorem size_topL {Δ : Struct sig α .gSort} (d : CutFreeDeriv sig RSet α (.topHat, Δ)) :
    (CutFreeDeriv.topL d).size = d.size + 1 := by rfl

@[simp] theorem size_topR (Γ : Struct sig α .fSort) :
    (CutFreeDeriv.topR (RSet := RSet) Γ).size = 1 := by rfl

@[simp] theorem size_botL (Δ : Struct sig α .gSort) :
    (CutFreeDeriv.botL (RSet := RSet) Δ).size = 1 := by rfl

@[simp] theorem size_botR {Γ : Struct sig α .fSort} (d : CutFreeDeriv sig RSet α (Γ, .botCheck)) :
    (CutFreeDeriv.botR d).size = d.size + 1 := by rfl

@[simp] theorem size_andL₁ {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.form .fSort A, Δ)) :
    (CutFreeDeriv.andL₁ B d).size = d.size + 1 := by rfl

@[simp] theorem size_andL₂ (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.form .fSort B, Δ)) :
    (CutFreeDeriv.andL₂ A d).size = d.size + 1 := by rfl

@[simp] theorem size_andR {Γ : Struct sig α .fSort} {A B : Formula sig α}
    (d₁ : CutFreeDeriv sig RSet α (Γ, .form .gSort A))
    (d₂ : CutFreeDeriv sig RSet α (Γ, .form .gSort B)) :
    (CutFreeDeriv.andR d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl

@[simp] theorem size_orL {A B : Formula sig α} {Δ : Struct sig α .gSort}
    (d₁ : CutFreeDeriv sig RSet α (.form .fSort A, Δ))
    (d₂ : CutFreeDeriv sig RSet α (.form .fSort B, Δ)) :
    (CutFreeDeriv.orL d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl

@[simp] theorem size_orR₁ {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α)
    (d : CutFreeDeriv sig RSet α (Γ, .form .gSort A)) :
    (CutFreeDeriv.orR₁ B d).size = d.size + 1 := by rfl

@[simp] theorem size_orR₂ {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α}
    (d : CutFreeDeriv sig RSet α (Γ, .form .gSort B)) :
    (CutFreeDeriv.orR₂ A d).size = d.size + 1 := by rfl

@[simp] theorem size_fL (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α
      (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ)) :
    (CutFreeDeriv.fL f A d).size = d.size + 1 := by rfl

@[simp] theorem size_fR (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)))
    (ds : (i : Fin (sig.arity f)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) :
    (CutFreeDeriv.fR f A Ξ ds).size = 1 + ∑ i, (ds i).size := by rfl

@[simp] theorem size_gL (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)))
    (ds : (i : Fin (sig.arity g)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i))) :
    (CutFreeDeriv.gL g A Ξ ds).size = 1 + ∑ i, (ds i).size := by rfl

@[simp] theorem size_gR (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    {Γ : Struct sig α .fSort}
    (d : CutFreeDeriv sig RSet α
      (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i)))) :
    (CutFreeDeriv.gR g A d).size = d.size + 1 := by rfl

@[simp] theorem size_rule (r : AnalyticStructuralRule sig) (hr : r ∈ RSet)
    (ρ : (s : SortTag) → ℕ → Struct sig α s)
    (ds : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) :
    (CutFreeDeriv.rule r hr ρ ds).size = 1 + ∑ i, (ds i).size := by rfl

/-- Every cut-free derivation has strictly positive size. -/
theorem size_pos {S : Sequent sig α} (d : CutFreeDeriv sig RSet α S) : 0 < d.size := by
  cases d <;> simp

/-- Premise size inequality for `display`. -/
theorem size_display_lt {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂)
    (d : CutFreeDeriv sig RSet α S₁) : d.size < (CutFreeDeriv.display h d).size := by simp

/-- Premise size inequality for `topHatW`. -/
theorem size_topHatW_lt (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.topHat, Δ)) :
    d.size < (CutFreeDeriv.topHatW Γ d).size := by simp

/-- Premise size inequality for `botCheckW`. -/
theorem size_botCheckW_lt {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort)
    (d : CutFreeDeriv sig RSet α (Γ, .botCheck)) :
    d.size < (CutFreeDeriv.botCheckW Δ d).size := by simp

/-- Premise size inequality for `topL`. -/
theorem size_topL_lt {Δ : Struct sig α .gSort} (d : CutFreeDeriv sig RSet α (.topHat, Δ)) :
    d.size < (CutFreeDeriv.topL d).size := by simp

/-- Premise size inequality for `botR`. -/
theorem size_botR_lt {Γ : Struct sig α .fSort} (d : CutFreeDeriv sig RSet α (Γ, .botCheck)) :
    d.size < (CutFreeDeriv.botR d).size := by simp

/-- Premise size inequality for `andL₁`. -/
theorem size_andL₁_lt {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.form .fSort A, Δ)) :
    d.size < (CutFreeDeriv.andL₁ B d).size := by simp

/-- Premise size inequality for `andL₂`. -/
theorem size_andL₂_lt (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α (.form .fSort B, Δ)) :
    d.size < (CutFreeDeriv.andL₂ A d).size := by simp

/-- Left premise size inequality for `andR`. -/
theorem size_andR_left_lt {Γ : Struct sig α .fSort} {A B : Formula sig α}
    (d₁ : CutFreeDeriv sig RSet α (Γ, .form .gSort A))
    (d₂ : CutFreeDeriv sig RSet α (Γ, .form .gSort B)) :
    d₁.size < (CutFreeDeriv.andR d₁ d₂).size := by simp; omega

/-- Right premise size inequality for `andR`. -/
theorem size_andR_right_lt {Γ : Struct sig α .fSort} {A B : Formula sig α}
    (d₁ : CutFreeDeriv sig RSet α (Γ, .form .gSort A))
    (d₂ : CutFreeDeriv sig RSet α (Γ, .form .gSort B)) :
    d₂.size < (CutFreeDeriv.andR d₁ d₂).size := by simp; omega

/-- Left premise size inequality for `orL`. -/
theorem size_orL_left_lt {A B : Formula sig α} {Δ : Struct sig α .gSort}
    (d₁ : CutFreeDeriv sig RSet α (.form .fSort A, Δ))
    (d₂ : CutFreeDeriv sig RSet α (.form .fSort B, Δ)) :
    d₁.size < (CutFreeDeriv.orL d₁ d₂).size := by simp; omega

/-- Right premise size inequality for `orL`. -/
theorem size_orL_right_lt {A B : Formula sig α} {Δ : Struct sig α .gSort}
    (d₁ : CutFreeDeriv sig RSet α (.form .fSort A, Δ))
    (d₂ : CutFreeDeriv sig RSet α (.form .fSort B, Δ)) :
    d₂.size < (CutFreeDeriv.orL d₁ d₂).size := by simp; omega

/-- Premise size inequality for `orR₁`. -/
theorem size_orR₁_lt {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α)
    (d : CutFreeDeriv sig RSet α (Γ, .form .gSort A)) :
    d.size < (CutFreeDeriv.orR₁ B d).size := by simp

/-- Premise size inequality for `orR₂`. -/
theorem size_orR₂_lt {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α}
    (d : CutFreeDeriv sig RSet α (Γ, .form .gSort B)) :
    d.size < (CutFreeDeriv.orR₂ A d).size := by simp

/-- Premise size inequality for `fL`. -/
theorem size_fL_lt (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    {Δ : Struct sig α .gSort}
    (d : CutFreeDeriv sig RSet α
      (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ)) :
    d.size < (CutFreeDeriv.fL f A d).size := by simp

/-- Premise size inequality for each premise of `fR`. -/
theorem size_fR_lt (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)))
    (ds : (i : Fin (sig.arity f)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i)))
    (i : Fin (sig.arity f)) :
    (ds i).size < (CutFreeDeriv.fR f A Ξ ds).size := by
  rw [size_fR]
  have hle : (ds i).size ≤ ∑ j, (ds j).size :=
    Finset.single_le_sum (f := fun j => (ds j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Premise size inequality for each premise of `gL`. -/
theorem size_gL_lt (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)))
    (ds : (i : Fin (sig.arity g)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i)))
    (i : Fin (sig.arity g)) :
    (ds i).size < (CutFreeDeriv.gL g A Ξ ds).size := by
  rw [size_gL]
  have hle : (ds i).size ≤ ∑ j, (ds j).size :=
    Finset.single_le_sum (f := fun j => (ds j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Premise size inequality for `gR`. -/
theorem size_gR_lt (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    {Γ : Struct sig α .fSort}
    (d : CutFreeDeriv sig RSet α
      (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i)))) :
    d.size < (CutFreeDeriv.gR g A d).size := by simp

/-- Premise size inequality for each premise of `rule`. -/
theorem size_rule_lt (r : AnalyticStructuralRule sig) (hr : r ∈ RSet)
    (ρ : (s : SortTag) → ℕ → Struct sig α s)
    (ds : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ))
    (i : Fin r.numPrem) :
    (ds i).size < (CutFreeDeriv.rule r hr ρ ds).size := by
  rw [size_rule]
  have hle : (ds i).size ≤ ∑ j, (ds j).size :=
    Finset.single_le_sum (f := fun j => (ds j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end CutFreeDeriv

namespace DisplayDeriv

variable {sig : LESig.{u}} {RSet R₁ R₂ : Set (AnalyticStructuralRule sig)} {α β : Type w}

/-- Provability with cut is closed under display equivalence. -/
theorem provable_ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂)
    (hd : Provable sig RSet α S₁) : Provable sig RSet α S₂ := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => exact hd
  | tail _ hstep ih =>
    rcases ih with ⟨d⟩
    exact ⟨.display hstep d⟩

/-- Display-equivalent sequents are equiderivable with cut. -/
theorem provable_iff_ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    Provable sig RSet α S₁ ↔ Provable sig RSet α S₂ :=
  ⟨provable_ofDisplayEquiv h, provable_ofDisplayEquiv h.symm⟩

/-- Transport a full derivation along display equivalence. -/
noncomputable def ofDisplayEquiv {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂)
    (d : DisplayDeriv sig RSet α S₁) : DisplayDeriv sig RSet α S₂ := by
  classical
  exact if heq : S₁ = S₂ then heq ▸ d else (provable_ofDisplayEquiv h ⟨d⟩).some

@[simp] theorem ofDisplayEquiv_refl {S : Sequent sig α} (d : DisplayDeriv sig RSet α S) :
    d.ofDisplayEquiv (DisplayEquiv.refl S) = d := by
  classical
  simp [ofDisplayEquiv]

/-- General identity sequent $A \vdash A$ is derivable in $\mathbf{D.LE}$ for every formula `A`. -/
def idFormula (A : Formula sig α) :
    DisplayDeriv sig RSet α (.form .fSort A, .form .gSort A) :=
  (CutFreeDeriv.idFormula A).toDisplayDeriv

/-- Full derivations are closed under uniform formula substitution. -/
def subst (σ : α → Formula sig β) :
    {S : Sequent sig α} → DisplayDeriv sig RSet α S →
      DisplayDeriv sig RSet β (Sequent.subst σ S)
  | _, .idAtom a => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_atom]
    exact idFormula (σ a)
  | _, .display h d => .display (h.subst σ) (d.subst σ)
  | _, .topHatW Γ d => by
    simp only [Sequent.subst_mk]
    exact .topHatW (Γ.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_topHat] using d.subst σ)
  | _, .botCheckW Δ d => by
    simp only [Sequent.subst_mk]
    exact .botCheckW (Δ.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_botCheck] using d.subst σ)
  | _, .topL d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_top]
    exact .topL (by simpa only [Sequent.subst_mk, Struct.subst_topHat] using d.subst σ)
  | _, .topR Γ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_top]
    exact .topR (Γ.subst σ)
  | _, .botL Δ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_bot]
    exact .botL (Δ.subst σ)
  | _, .botR d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_bot]
    exact .botR (by simpa only [Sequent.subst_mk, Struct.subst_botCheck] using d.subst σ)
  | _, .andL₁ B d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andL₁ (B.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .andL₂ A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andL₂ (A.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .andR d₁ d₂ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_and]
    exact .andR
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₁.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₂.subst σ)
  | _, .orL d₁ d₂ => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orL
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₁.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₂.subst σ)
  | _, .orR₁ B d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orR₁ (B.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .orR₂ A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_or]
    exact .orR₂ (A.subst σ) (by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ)
  | _, .fL f A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app]
    exact .fL f (fun i => (A i).subst σ) (by simpa [subst_op_prim] using d.subst σ)
  | _, .fR f A Ξ ds => by
    simp only [Sequent.subst_mk, subst_op_prim, Struct.subst_form, Formula.subst_app]
    exact .fR f (fun i => (A i).subst σ) (fun i => (Ξ i).subst σ)
      (fun i => by simpa [mkFormulaSeq] using (ds i).subst σ)
  | _, .gL g A Ξ ds => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app, subst_op_prim]
    exact .gL g (fun i => (A i).subst σ) (fun i => (Ξ i).subst σ)
      (fun i => by simpa [mkFormulaSeq] using (ds i).subst σ)
  | _, .gR g A d => by
    simp only [Sequent.subst_mk, Struct.subst_form, Formula.subst_app]
    exact .gR g (fun i => (A i).subst σ) (by simpa [subst_op_prim] using d.subst σ)
  | _, .rule r hr ρ ds => by
    rw [MSequent.inst_subst]
    exact .rule r hr (fun t id => (ρ t id).subst σ)
      (fun i => by simpa [MSequent.inst_subst] using (ds i).subst σ)
  | _, .cut A d₁ d₂ => by
    simp only [Sequent.subst_mk]
    exact .cut (A.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₁.subst σ)
      (by simpa only [Sequent.subst_mk, Struct.subst_form] using d₂.subst σ)

/-- Full derivations are monotone in the set of analytic structural rules. -/
def mono (hR : R₁ ⊆ R₂) :
    {S : Sequent sig α} → DisplayDeriv sig R₁ α S → DisplayDeriv sig R₂ α S
  | _, .idAtom a => .idAtom a
  | _, .display h d => .display h (d.mono hR)
  | _, .topHatW Γ d => .topHatW Γ (d.mono hR)
  | _, .botCheckW Δ d => .botCheckW Δ (d.mono hR)
  | _, .topL d => .topL (d.mono hR)
  | _, .topR Γ => .topR Γ
  | _, .botL Δ => .botL Δ
  | _, .botR d => .botR (d.mono hR)
  | _, .andL₁ B d => .andL₁ B (d.mono hR)
  | _, .andL₂ A d => .andL₂ A (d.mono hR)
  | _, .andR d₁ d₂ => .andR (d₁.mono hR) (d₂.mono hR)
  | _, .orL d₁ d₂ => .orL (d₁.mono hR) (d₂.mono hR)
  | _, .orR₁ B d => .orR₁ B (d.mono hR)
  | _, .orR₂ A d => .orR₂ A (d.mono hR)
  | _, .fL f A d => .fL f A (d.mono hR)
  | _, .fR f A Ξ ds => .fR f A Ξ (fun i => (ds i).mono hR)
  | _, .gL g A Ξ ds => .gL g A Ξ (fun i => (ds i).mono hR)
  | _, .gR g A d => .gR g A (d.mono hR)
  | _, .rule r hr ρ ds => .rule r (hR hr) ρ (fun i => (ds i).mono hR)
  | _, .cut A d₁ d₂ => .cut A (d₁.mono hR) (d₂.mono hR)

end DisplayDeriv

/-! ### Translation from $\mathbf{L}_{\mathrm{LE}}$ to $\mathbf{D.LE}$ -/

private def opToFormApp {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α)
    (Y : Struct sig α s.flip)
    (d : DisplayDeriv sig RSet α
      (mkOrientedSeq (.op (.prim o) (fun i => .form (s.act (sig.ot o i)) (args i))) Y)) :
    DisplayDeriv sig RSet α (mkOrientedSeq (.form s (.app o args)) Y) :=
  match s, o, args, Y, d with
  | .fSort, f, args, _, d => .fL f args d
  | .gSort, g, args, _, d => .gR g args d

private def formAppToOp {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α)
    (Y : Struct sig α s.flip)
    (d : DisplayDeriv sig RSet α (mkOrientedSeq (.form s (.app o args)) Y)) :
    DisplayDeriv sig RSet α
      (mkOrientedSeq (.op (.prim o) (fun i => .form (s.act (sig.ot o i)) (args i))) Y) :=
  match s, o, args, Y, d with
  | .fSort, f, args, _, d =>
    .cut (.app f args)
      (.fR f args (fun i => .form (SortTag.fSort.act (sig.ot f i)) (args i))
        (fun i => (mkFormulaSeq_form_self _ (args i)).symm ▸ DisplayDeriv.idFormula (args i)))
      d
  | .gSort, g, args, _, d =>
    .cut (.app g args) d
      (.gL g args (fun i => .form (SortTag.gSort.act (sig.ot g i)) (args i))
        (fun i => (mkFormulaSeq_form_self _ (args i)).symm ▸ DisplayDeriv.idFormula (args i)))

private theorem op_resStructOp_form_eq {sig : LESig.{u}} {α : Type w} {s : SortTag}
    (o : sig.Op s) (k : Fin (sig.arity o))
    {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
    (h : sig.primRes o k = some o')
    (args : Fin (sig.arity o) → Formula sig α) (ψ : Formula sig α) :
    Struct.op (sig.resStructOp o k)
        (resArgs o k (fun i => .form (s.act (sig.ot o i)) (args i)) (.form s.flip ψ)) =
      Struct.op (.prim o') (fun i =>
        .form ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i))
          (let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
           if j = k then ψ else args j)) := by
  refine Struct.op_congr (sig.resStructOp_of_some o k h) fun i i' hi => ?_
  let j : Fin (sig.arity o) := i'.cast (sig.primRes_arity o k o' h)
  by_cases hjk : j = k
  · have h1 := resArgs_heq_self o k (fun m => .form _ (args m)) (.form s.flip ψ) i
      (hi.trans (congrArg Fin.val hjk))
    have hs : s.flip = (OrderType.resSort s (sig.ot o k)).act (sig.ot o' i') := by
      have hot := sig.primRes_ot o k o' h j
      have hjc : j.cast (sig.primRes_arity o k o' h).symm = i' := Fin.ext rfl
      rw [hjc] at hot; rw [hot, hjk, OrderType.act_resOT_self]
    exact h1.trans (Struct.form_heq hs (by simp [j, hjk]))
  · have hne : i.val ≠ k.val := fun heq => hjk (Fin.ext (hi.symm.trans heq))
    have h1 := resArgs_heq_ne o k (fun m => .form _ (args m)) (.form s.flip ψ) i hne
    have hij : i.cast (sig.resStructOp_arity o k) = j := Fin.ext hi
    rw [hij] at h1
    have hs : s.act (sig.ot o j) = (OrderType.resSort s (sig.ot o k)).act (sig.ot o' i') := by
      have hot := sig.primRes_ot o k o' h j
      have hjc : j.cast (sig.primRes_arity o k o' h).symm = i' := Fin.ext rfl
      rw [hjc] at hot; rw [hot, OrderType.act_resOT_ne s (sig.ot o) hjk]
    exact h1.trans (Struct.form_heq hs (by simp [j, hjk]))

private theorem oriented_mkOrientedSeq_eq {sig : LESig.{u}} {α : Type w} (s : SortTag)
    (φ ψ : Formula sig α) :
    mkOrientedSeq (.form s φ) (.form s.flip ψ) =
      (.form .fSort (orientedLeft s φ ψ), .form .gSort (orientedRight s φ ψ)) := by
  cases s <;> rfl

private def deriv_botOT {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (ot : OrderType) (R : Struct sig α (SortTag.fSort.act ot).flip) :
    DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (SortTag.fSort.act ot) (Formula.botOT ot)) R) :=
  match ot, R with
  | .pos, R => .botL R
  | .dual, R => .topR R

private def deriv_topOT {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (ot : OrderType) (R : Struct sig α (SortTag.gSort.act ot).flip) :
    DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (SortTag.gSort.act ot) (Formula.topOT ot)) R) :=
  match ot, R with
  | .pos, R => .topR R
  | .dual, R => .botL R

private def deriv_orOT {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (ot : OrderType) (φ ψ : Formula sig α) (R : Struct sig α (SortTag.fSort.act ot).flip)
    (dL : DisplayDeriv sig RSet α (mkOrientedSeq (.form (SortTag.fSort.act ot) φ) R))
    (dR : DisplayDeriv sig RSet α (mkOrientedSeq (.form (SortTag.fSort.act ot) ψ) R)) :
    DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (SortTag.fSort.act ot) (Formula.orOT ot φ ψ)) R) :=
  match ot, R, dL, dR with
  | .pos, _, dL, dR => .orL dL dR
  | .dual, _, dL, dR => .andR dL dR

private def deriv_andOT {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (ot : OrderType) (φ ψ : Formula sig α) (R : Struct sig α (SortTag.gSort.act ot).flip)
    (dL : DisplayDeriv sig RSet α (mkOrientedSeq (.form (SortTag.gSort.act ot) φ) R))
    (dR : DisplayDeriv sig RSet α (mkOrientedSeq (.form (SortTag.gSort.act ot) ψ) R)) :
    DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (SortTag.gSort.act ot) (Formula.andOT ot φ ψ)) R) :=
  match ot, R, dL, dR with
  | .pos, _, dL, dR => .andR dL dR
  | .dual, _, dL, dR => .orL dL dR

private theorem provable_appBot {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (f : sig.Op .fSort) (k : Fin (sig.arity f))
    (args : Fin (sig.arity f) → Formula sig α) :
    Provable sig RSet α
      (.form .fSort (.app f (fun i => if i = k then Formula.botOT (sig.ot f k) else args i)),
       .form .gSort .bot) := by
  let args' := fun i => if i = k then Formula.botOT (sig.ot f k) else args i
  let sargs : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)) :=
    fun i => .form _ (args' i)
  have hbase : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargs k)
        (.op (sig.resStructOp f k) (resArgs f k sargs (.form .gSort .bot)))) := by
    have hk : sargs k = .form (SortTag.fSort.act (sig.ot f k)) (Formula.botOT (sig.ot f k)) := by
      simp [sargs, args']
    rw [hk]
    exact deriv_botOT (sig.ot f k)
      (.op (sig.resStructOp f k) (resArgs f k sargs (.form .gSort .bot)))
  exact ⟨.fL f args' (.display (.bwd f k sargs (.form .gSort .bot)) hbase)⟩

private theorem provable_appTop {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (g : sig.Op .gSort) (k : Fin (sig.arity g))
    (args : Fin (sig.arity g) → Formula sig α) :
    Provable sig RSet α
      (.form .fSort .top,
       .form .gSort (.app g (fun i => if i = k then Formula.topOT (sig.ot g k) else args i))) := by
  let args' := fun i => if i = k then Formula.topOT (sig.ot g k) else args i
  let sargs : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)) :=
    fun i => .form _ (args' i)
  have hbase : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargs k)
        (.op (sig.resStructOp g k) (resArgs g k sargs (.form .fSort .top)))) := by
    have hk : sargs k = .form (SortTag.gSort.act (sig.ot g k)) (Formula.topOT (sig.ot g k)) := by
      simp [sargs, args']
    rw [hk]
    exact deriv_topOT (sig.ot g k)
      (.op (sig.resStructOp g k) (resArgs g k sargs (.form .fSort .top)))
  exact ⟨.gR g args' (.display (.bwd g k sargs (.form .fSort .top)) hbase)⟩

private theorem provable_appOr {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (f : sig.Op .fSort) (k : Fin (sig.arity f))
    (args : Fin (sig.arity f) → Formula sig α) (φ ψ : Formula sig α) :
    Provable sig RSet α
      (.form .fSort (.app f (fun i => if i = k then Formula.orOT (sig.ot f k) φ ψ else args i)),
       .form .gSort (.or (.app f (fun i => if i = k then φ else args i))
                         (.app f (fun i => if i = k then ψ else args i)))) := by
  let argsOr := fun i => if i = k then Formula.orOT (sig.ot f k) φ ψ else args i
  let argsL := fun i => if i = k then φ else args i
  let argsR := fun i => if i = k then ψ else args i
  let sargsOr : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)) :=
    fun i => .form _ (argsOr i)
  let sargsL : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)) :=
    fun i => .form _ (argsL i)
  let sargsR : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)) :=
    fun i => .form _ (argsR i)
  let Δ : Struct sig α .gSort := .form .gSort (.or (.app f argsL) (.app f argsR))
  have dL : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsL k) (.op (sig.resStructOp f k) (resArgs f k sargsOr Δ))) := by
    rw [resArgs_congr f k (args₂ := sargsL)
      (fun i hi => by simp [sargsOr, sargsL, argsOr, argsL, hi]) Δ]
    exact .display (.fwd f k sargsL Δ) (.orR₁ (.app f argsR) (.fR f argsL sargsL
      (fun i => (mkFormulaSeq_form_self _ (argsL i)).symm ▸ DisplayDeriv.idFormula (argsL i))))
  have dR : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsR k) (.op (sig.resStructOp f k) (resArgs f k sargsOr Δ))) := by
    rw [resArgs_congr f k (args₂ := sargsR)
      (fun i hi => by simp [sargsOr, sargsR, argsOr, argsR, hi]) Δ]
    exact .display (.fwd f k sargsR Δ) (.orR₂ (.app f argsL) (.fR f argsR sargsR
      (fun i => (mkFormulaSeq_form_self _ (argsR i)).symm ▸ DisplayDeriv.idFormula (argsR i))))
  have hOr : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsOr k) (.op (sig.resStructOp f k) (resArgs f k sargsOr Δ))) := by
    have hkOr : sargsOr k =
        .form (SortTag.fSort.act (sig.ot f k)) (Formula.orOT (sig.ot f k) φ ψ) := by
      simp [sargsOr, argsOr]
    have hkL : sargsL k = .form (SortTag.fSort.act (sig.ot f k)) φ := by simp [sargsL, argsL]
    have hkR : sargsR k = .form (SortTag.fSort.act (sig.ot f k)) ψ := by simp [sargsR, argsR]
    rw [hkOr]; rw [hkL] at dL; rw [hkR] at dR
    exact deriv_orOT (sig.ot f k) φ ψ (.op (sig.resStructOp f k) (resArgs f k sargsOr Δ)) dL dR
  exact ⟨.fL f argsOr (.display (.bwd f k sargsOr Δ) hOr)⟩

private theorem provable_appAnd {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (g : sig.Op .gSort) (k : Fin (sig.arity g))
    (args : Fin (sig.arity g) → Formula sig α) (φ ψ : Formula sig α) :
    Provable sig RSet α
      (.form .fSort (.and (.app g (fun i => if i = k then φ else args i))
                          (.app g (fun i => if i = k then ψ else args i))),
       .form .gSort
         (.app g (fun i => if i = k then Formula.andOT (sig.ot g k) φ ψ else args i))) := by
  let argsAnd := fun i => if i = k then Formula.andOT (sig.ot g k) φ ψ else args i
  let argsL := fun i => if i = k then φ else args i
  let argsR := fun i => if i = k then ψ else args i
  let sargsAnd : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)) :=
    fun i => .form _ (argsAnd i)
  let sargsL : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)) :=
    fun i => .form _ (argsL i)
  let sargsR : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)) :=
    fun i => .form _ (argsR i)
  let Γ : Struct sig α .fSort := .form .fSort (.and (.app g argsL) (.app g argsR))
  have dL : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsL k) (.op (sig.resStructOp g k) (resArgs g k sargsAnd Γ))) := by
    rw [resArgs_congr g k (args₂ := sargsL)
      (fun i hi => by simp [sargsAnd, sargsL, argsAnd, argsL, hi]) Γ]
    exact .display (.fwd g k sargsL Γ) (.andL₁ (.app g argsR) (.gL g argsL sargsL
      (fun i => (mkFormulaSeq_form_self _ (argsL i)).symm ▸ DisplayDeriv.idFormula (argsL i))))
  have dR : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsR k) (.op (sig.resStructOp g k) (resArgs g k sargsAnd Γ))) := by
    rw [resArgs_congr g k (args₂ := sargsR)
      (fun i hi => by simp [sargsAnd, sargsR, argsAnd, argsR, hi]) Γ]
    exact .display (.fwd g k sargsR Γ) (.andL₂ (.app g argsL) (.gL g argsR sargsR
      (fun i => (mkFormulaSeq_form_self _ (argsR i)).symm ▸ DisplayDeriv.idFormula (argsR i))))
  have hAnd : DisplayDeriv sig RSet α
      (mkOrientedSeq (sargsAnd k) (.op (sig.resStructOp g k) (resArgs g k sargsAnd Γ))) := by
    have hkAnd : sargsAnd k =
        .form (SortTag.gSort.act (sig.ot g k)) (Formula.andOT (sig.ot g k) φ ψ) := by
      simp [sargsAnd, argsAnd]
    have hkL : sargsL k = .form (SortTag.gSort.act (sig.ot g k)) φ := by simp [sargsL, argsL]
    have hkR : sargsR k = .form (SortTag.gSort.act (sig.ot g k)) ψ := by simp [sargsR, argsR]
    rw [hkAnd]; rw [hkL] at dL; rw [hkR] at dR
    exact deriv_andOT (sig.ot g k) φ ψ (.op (sig.resStructOp g k) (resArgs g k sargsAnd Γ)) dL dR
  exact ⟨.gR g argsAnd (.display (.bwd g k sargsAnd Γ) hAnd)⟩

private theorem provable_appMono {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : Fin (sig.arity o) → Formula sig α) {φ ψ : Formula sig α}
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft (SortTag.fSort.act (sig.ot o k)) φ ψ),
       .form .gSort (orientedRight (SortTag.fSort.act (sig.ot o k)) φ ψ))) :
    Provable sig RSet α
      (.form .fSort (.app o (fun i => if i = k then φ else args i)),
       .form .gSort (.app o (fun i => if i = k then ψ else args i))) := by
  rcases ih with ⟨d⟩
  cases s with
  | fSort =>
    refine ⟨.fL o (fun i => if i = k then φ else args i)
      (.fR o (fun i => if i = k then ψ else args i)
        (fun i => .form (SortTag.fSort.act (sig.ot o i)) (if i = k then φ else args i))
        (fun i => ?_))⟩
    by_cases hik : i = k
    · subst hik; simp only [ite_true]
      cases hot : sig.ot o i with
      | pos => revert d; rw [hot]; intro d; exact d
      | dual => revert d; rw [hot]; intro d; exact d
    · simp only [hik, ite_false]
      exact (mkFormulaSeq_form_self _ (args i)).symm ▸ DisplayDeriv.idFormula (args i)
  | gSort =>
    refine ⟨.gR o (fun i => if i = k then ψ else args i)
      (.gL o (fun i => if i = k then φ else args i)
        (fun i => .form (SortTag.gSort.act (sig.ot o i)) (if i = k then ψ else args i))
        (fun i => ?_))⟩
    by_cases hik : i = k
    · subst hik; simp only [ite_true]
      cases hot : sig.ot o i with
      | pos => revert d; rw [hot]; intro d; exact d
      | dual => revert d; rw [hot]; intro d; exact d
    · simp only [hik, ite_false]
      exact (mkFormulaSeq_form_self _ (args i)).symm ▸ DisplayDeriv.idFormula (args i)

private theorem provable_resFwd {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    {o' : sig.Op (OrderType.resSort s (sig.ot o k))} (h : sig.primRes o k = some o')
    (args : Fin (sig.arity o) → Formula sig α) (ψ : Formula sig α)
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft s (.app o args) ψ),
       .form .gSort (orientedRight s (.app o args) ψ))) :
    Provable sig RSet α
      (.form .fSort (orientedLeft (s.act (sig.ot o k)) (args k)
        (.app o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then ψ else args j))),
       .form .gSort (orientedRight (s.act (sig.ot o k)) (args k)
        (.app o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then ψ else args j)))) := by
  let resFArgs : Fin (sig.arity o') → Formula sig α := fun i =>
    let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
    if j = k then ψ else args j
  rcases ih with ⟨d⟩
  rw [← oriented_mkOrientedSeq_eq s (.app o args) ψ] at d
  have d2 := DisplayDeriv.display
    (.fwd o k (fun i => .form (s.act (sig.ot o i)) (args i)) (.form s.flip ψ))
    (formAppToOp o args (.form s.flip ψ) d)
  have d3 : DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (s.act (sig.ot o k)) (args k))
        (.op (.prim o') (fun i =>
          .form ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i)) (resFArgs i)))) :=
    (congrArg (mkOrientedSeq (.form (s.act (sig.ot o k)) (args k)))
      (op_resStructOp_form_eq o k h args ψ)) ▸ d2
  have hsymm1 := mkOrientedSeq_symm
    (.form (s.act (sig.ot o k)) (args k))
    (.op (.prim o') (fun i => .form ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i))
      (resFArgs i)))
  have d4 := opToFormApp o' resFArgs _ (hsymm1.symm ▸ d3)
  have hsymm2 := mkOrientedSeq_symm
    (.form (s.act (sig.ot o k)) (args k))
    (.form (OrderType.resSort s (sig.ot o k)) (.app o' resFArgs))
  have d5 : DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (s.act (sig.ot o k)) (args k))
        (.form (s.act (sig.ot o k)).flip (.app o' resFArgs))) := hsymm2 ▸ d4
  rw [oriented_mkOrientedSeq_eq] at d5
  exact ⟨d5⟩

private theorem provable_resBwd {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    {o' : sig.Op (OrderType.resSort s (sig.ot o k))} (h : sig.primRes o k = some o')
    (args : Fin (sig.arity o) → Formula sig α) (ψ : Formula sig α)
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft (s.act (sig.ot o k)) (args k)
        (.app o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then ψ else args j))),
       .form .gSort (orientedRight (s.act (sig.ot o k)) (args k)
        (.app o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then ψ else args j))))) :
    Provable sig RSet α
      (.form .fSort (orientedLeft s (.app o args) ψ),
       .form .gSort (orientedRight s (.app o args) ψ)) := by
  let resFArgs : Fin (sig.arity o') → Formula sig α := fun i =>
    let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
    if j = k then ψ else args j
  rcases ih with ⟨d⟩
  rw [← oriented_mkOrientedSeq_eq (s.act (sig.ot o k)) (args k) (.app o' resFArgs)] at d
  have hsymm2 := mkOrientedSeq_symm
    (.form (s.act (sig.ot o k)) (args k))
    (.form (OrderType.resSort s (sig.ot o k)) (.app o' resFArgs))
  have d2 := formAppToOp o' resFArgs _ (hsymm2.symm ▸ d)
  have hsymm1 := mkOrientedSeq_symm
    (.form (s.act (sig.ot o k)) (args k))
    (.op (.prim o') (fun i => .form ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i))
      (resFArgs i)))
  have d3 : DisplayDeriv sig RSet α
      (mkOrientedSeq (.form (s.act (sig.ot o k)) (args k))
        (.op (sig.resStructOp o k)
          (resArgs o k (fun i => .form (s.act (sig.ot o i)) (args i)) (.form s.flip ψ)))) :=
    (congrArg (mkOrientedSeq (.form (s.act (sig.ot o k)) (args k)))
      (op_resStructOp_form_eq o k h args ψ)).symm ▸ (hsymm1 ▸ d2)
  have d5 := opToFormApp o args (.form s.flip ψ)
    (DisplayDeriv.display
      (.bwd o k (fun i => .form (s.act (sig.ot o i)) (args i)) (.form s.flip ψ)) d3)
  rw [oriented_mkOrientedSeq_eq] at d5
  exact ⟨d5⟩

/-- Every sequent derivable in the basic normal LE-logic $\mathbf{L}_{\mathrm{LE}}$ is provable
in the proper display calculus $\mathbf{D.LE}$ (with arbitrary analytic structural rules `RSet`). -/
theorem LELogicDeriv.toDisplayDeriv {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {φ ψ : Formula sig α}
    (h : LELogicDeriv sig ∅ φ ψ) :
    Provable sig RSet α (.form .fSort φ, .form .gSort ψ) := by
  induction h with
  | axMem hmem => exact False.elim hmem
  | subst σ _ ih =>
    rcases ih with ⟨d⟩
    exact ⟨by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ⟩
  | refl φ => exact ⟨DisplayDeriv.idFormula φ⟩
  | trans _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.cut _ d₁ d₂⟩
  | botL φ => exact ⟨.botL _⟩
  | topR φ => exact ⟨.topR _⟩
  | andL₁ φ ψ => exact ⟨.andL₁ ψ (DisplayDeriv.idFormula φ)⟩
  | andL₂ φ ψ => exact ⟨.andL₂ φ (DisplayDeriv.idFormula ψ)⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
  | orR₁ φ ψ => exact ⟨.orR₁ ψ (DisplayDeriv.idFormula φ)⟩
  | orR₂ φ ψ => exact ⟨.orR₂ φ (DisplayDeriv.idFormula ψ)⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.orL d₁ d₂⟩
  | appBot f k args => exact provable_appBot f k args
  | appOr f k args φ ψ => exact provable_appOr f k args φ ψ
  | appTop g k args => exact provable_appTop g k args
  | appAnd g k args φ ψ => exact provable_appAnd g k args φ ψ
  | appMono o k args _ ih => exact provable_appMono o k args ih
  | resFwd o k hres args ψ _ ih => exact provable_resFwd o k hres args ψ ih
  | resBwd o k hres args ψ _ ih => exact provable_resBwd o k hres args ψ ih

end DisplayCalculus

end
