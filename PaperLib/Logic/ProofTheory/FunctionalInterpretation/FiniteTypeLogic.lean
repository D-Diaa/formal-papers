module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.StarTypes

/-!
# Multi-Sorted Finite-Type Intuitionistic Logic and Sequent Calculus

This module develops the syntactic, proof-theoretic, and applicative-model foundations for
multi-sorted intuitionistic logic in all finite types:

- `FunctionalInterpretation.FiniteTypeLang`: multi-sorted finite-type signatures specifying ground
  sorts, typed constants, relation symbols, and their argument-type arities.
- `FunctionalInterpretation.SrcVar`, `FunctionalInterpretation.SrcTerm`,
  `FunctionalInterpretation.SrcTermTuple`: intrinsically-typed de Bruijn variables, combinatory
  terms (with distinguished ground constants $e_X$ and combinators $\Pi, \Sigma$), default terms
  at every finite type, term tuples, renaming, weakening, and simultaneous/head substitution.
- `FunctionalInterpretation.SrcFormula`: intuitionistic finite-type formulas without primitive
  disjunction, derived connectives (`neg`, `iff`, `top`), quantifier-free predicate
  `IsQuantifierFree`, renaming, substitution, and universal closure `forAllList`.
- `FunctionalInterpretation.SeqDeriv`: intuitionistic Gentzen sequent calculus with cut,
  quantifier-free equality substitution, and combinator equations, together with axiom
  monotonicity, list weakening, and modus ponens.
- `FunctionalInterpretation.TypeStructure`: applicative structures interpreting finite-type
  languages, full set-theoretic models `TypeStructure.full`, environments `SrcEnv`, and term
  evaluation commuting with renaming, weakening, and substitution.
- `FunctionalInterpretation.FiniteTypeLang.withTypePreds`: conservative language extension by
  unary type-informative predicates $I_\sigma$, together with embeddings of models, terms,
  tuples, and formulas, and context predicate lists `SrcFormula.typePredCtx`.

## Main declarations

- `FunctionalInterpretation.FiniteTypeLang`, `FunctionalInterpretation.SrcVar`,
  `FunctionalInterpretation.SrcTerm`, `FunctionalInterpretation.SrcTerm.defaultTerm`,
  `FunctionalInterpretation.SrcTermTuple`.
- `FunctionalInterpretation.SrcRen`, `FunctionalInterpretation.SrcSubst`,
  `FunctionalInterpretation.SrcTerm.rename`, `FunctionalInterpretation.SrcTerm.weaken`,
  `FunctionalInterpretation.SrcTerm.subst`, `FunctionalInterpretation.SrcTerm.subst0`.
- `FunctionalInterpretation.SrcFormula`, `FunctionalInterpretation.SrcFormula.IsQuantifierFree`,
  `FunctionalInterpretation.SrcFormula.forAllList`.
- `FunctionalInterpretation.SeqDeriv`, `FunctionalInterpretation.SeqDeriv.mono`,
  `FunctionalInterpretation.SeqDeriv.weakL_append`, `FunctionalInterpretation.SeqDeriv.mp`.
- `FunctionalInterpretation.TypeStructure`, `FunctionalInterpretation.TypeStructure.full`,
  `FunctionalInterpretation.SrcTupleVal`, `FunctionalInterpretation.SrcEnv`,
  `FunctionalInterpretation.SrcTerm.eval`, `FunctionalInterpretation.SrcTerm.eval_rename`,
  `FunctionalInterpretation.SrcTerm.eval_subst`, `FunctionalInterpretation.SrcTerm.eval_subst0`.
- `FunctionalInterpretation.FiniteTypeLang.withTypePreds`,
  `FunctionalInterpretation.TypeStructure.toWithTypePreds`,
  `FunctionalInterpretation.SrcTerm.toWithTypePreds`,
  `FunctionalInterpretation.SrcFormula.toWithTypePreds`,
  `FunctionalInterpretation.SrcFormula.typePred`,
  `FunctionalInterpretation.SrcFormula.typePredCtx`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z

/-! ### Multi-sorted finite-type languages -/

/-- A multi-sorted finite-type language specifying ground sorts, typed constants, relation
symbols, and relation arities. -/
structure FiniteTypeLang where
  /-- Collection of ground sorts. -/
  Ground : Type u
  /-- Typed constant symbols indexed by finite types over `Ground`. -/
  Const : FiniteType Ground → Type v
  /-- Collection of relation symbols. -/
  Rel : Type w
  /-- Argument-type list for each relation symbol. -/
  relArity : Rel → List (FiniteType Ground)

/-! ### Intrinsically-typed source terms and tuples -/

/-- Intrinsically-typed de Bruijn index into a context of finite types. -/
inductive SrcVar {S : Type u} : List (FiniteType S) → FiniteType S → Type u
  /-- The head variable of a non-empty context. -/
  | here {Γ : List (FiniteType S)} {σ : FiniteType S} : SrcVar (σ :: Γ) σ
  /-- Shift a variable index past one head binding. -/
  | there {Γ : List (FiniteType S)} {σ τ : FiniteType S} : SrcVar Γ τ → SrcVar (σ :: Γ) τ

/-- Intrinsically-typed combinatory terms over a multi-sorted finite-type language `L`, equipped
with distinguished ground constants and the combinators `K` and `S`. -/
inductive SrcTerm (L : FiniteTypeLang.{u, v, w}) (Γ : List (FiniteType L.Ground)) :
    FiniteType L.Ground → Type (max u v)
  /-- A context variable. -/
  | var {σ : FiniteType L.Ground} : SrcVar Γ σ → SrcTerm L Γ σ
  /-- A language constant. -/
  | const {σ : FiniteType L.Ground} : L.Const σ → SrcTerm L Γ σ
  /-- Distinguished default constant at a ground sort. -/
  | defaultGround : (X : L.Ground) → SrcTerm L Γ (.ground X)
  /-- The constant combinator $\Pi_{\rho,\sigma} : \rho \to (\sigma \to \rho)$. -/
  | combK {ρ σ : FiniteType L.Ground} : SrcTerm L Γ (.arrow ρ (.arrow σ ρ))
  /-- The substitution combinator $\Sigma_{\rho,\sigma,\gamma}$. -/
  | combS {ρ σ γ : FiniteType L.Ground} :
      SrcTerm L Γ (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
  /-- Function application. -/
  | app {σ τ : FiniteType L.Ground} :
      SrcTerm L Γ (.arrow σ τ) → SrcTerm L Γ σ → SrcTerm L Γ τ

/-- Intrinsically-typed tuple of terms matching a list of finite types. -/
inductive SrcTermTuple (L : FiniteTypeLang.{u, v, w}) (Γ : List (FiniteType L.Ground)) :
    List (FiniteType L.Ground) → Type (max u v)
  /-- Empty tuple of terms. -/
  | nil : SrcTermTuple L Γ []
  /-- Cons a term onto a tuple of terms. -/
  | cons {σ : FiniteType L.Ground} {σs : List (FiniteType L.Ground)} :
      SrcTerm L Γ σ → SrcTermTuple L Γ σs → SrcTermTuple L Γ (σ :: σs)

/-! ### Renaming and substitution for terms and tuples -/

/-- Type-preserving variable renaming between finite-type contexts. -/
abbrev SrcRen {S : Type u} (Γ Δ : List (FiniteType S)) : Type u :=
  ∀ {σ : FiniteType S}, SrcVar Γ σ → SrcVar Δ σ

namespace SrcRen

section
variable {S : Type u} {Γ Δ : List (FiniteType S)} {σ τ : FiniteType S}

/-- Identity variable renaming. -/
def id : SrcRen Γ Γ := fun v ↦ v

@[simp] lemma id_apply (v : SrcVar Γ σ) : SrcRen.id v = v := rfl

/-- Weakening renaming shifting all variables by one binder. -/
def shift : SrcRen Γ (σ :: Γ) := fun v ↦ .there v

@[simp] lemma shift_apply (v : SrcVar Γ τ) : (SrcRen.shift (σ := σ)) v = .there v := rfl

/-- Lift a variable renaming under one additional bound variable. -/
def lift (ρ : SrcRen Γ Δ) : SrcRen (σ :: Γ) (σ :: Δ)
  | _, .here => .here
  | _, .there v => .there (ρ v)

@[simp] lemma lift_here (ρ : SrcRen Γ Δ) : ρ.lift (σ := σ) .here = .here := rfl

@[simp] lemma lift_there (ρ : SrcRen Γ Δ) (v : SrcVar Γ τ) :
    ρ.lift (σ := σ) (.there v) = .there (ρ v) := rfl

end

end SrcRen

/-- Type-preserving simultaneous substitution from context `Γ` to context `Δ`. -/
abbrev SrcSubst (L : FiniteTypeLang.{u, v, w}) (Γ Δ : List (FiniteType L.Ground)) :
    Type (max u v) :=
  ∀ {σ : FiniteType L.Ground}, SrcVar Γ σ → SrcTerm L Δ σ

namespace SrcTerm

section
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {ρt σ τ γ : FiniteType L.Ground}

/-- Canonical closed default term at every finite type, built from `defaultGround` and `combK`. -/
def defaultTerm : (σ : FiniteType L.Ground) → SrcTerm L Γ σ
  | .ground X => .defaultGround X
  | .arrow _ τ => .app .combK (defaultTerm τ)

@[simp] lemma defaultTerm_ground (X : L.Ground) :
    (defaultTerm (.ground X) : SrcTerm L Γ (.ground X)) = .defaultGround X := rfl

@[simp] lemma defaultTerm_arrow (σ τ : FiniteType L.Ground) :
    (defaultTerm (.arrow σ τ) : SrcTerm L Γ (.arrow σ τ)) = .app .combK (defaultTerm τ) := rfl

/-- Apply a variable renaming to a source term. -/
def rename (ρ : SrcRen Γ Δ) : {σ : FiniteType L.Ground} → SrcTerm L Γ σ → SrcTerm L Δ σ
  | _, .var v => .var (ρ v)
  | _, .const c => .const c
  | _, .defaultGround X => .defaultGround X
  | _, .combK => .combK
  | _, .combS => .combS
  | _, .app t u => .app (t.rename ρ) (u.rename ρ)

@[simp] lemma rename_var (ρ : SrcRen Γ Δ) (v : SrcVar Γ σ) :
    (SrcTerm.var v : SrcTerm L Γ σ).rename ρ = .var (ρ v) := rfl

@[simp] lemma rename_const (ρ : SrcRen Γ Δ) (c : L.Const σ) :
    (SrcTerm.const c : SrcTerm L Γ σ).rename ρ = .const c := rfl

@[simp] lemma rename_defaultGround (ρ : SrcRen Γ Δ) (X : L.Ground) :
    (SrcTerm.defaultGround X : SrcTerm L Γ (.ground X)).rename ρ = .defaultGround X := rfl

@[simp] lemma rename_combK (ρ : SrcRen Γ Δ) :
    (SrcTerm.combK : SrcTerm L Γ (.arrow ρt (.arrow σ ρt))).rename ρ = .combK := rfl

@[simp] lemma rename_combS (ρ : SrcRen Γ Δ) :
    (SrcTerm.combS :
      SrcTerm L Γ (.arrow (.arrow γ (.arrow σ ρt)) (.arrow (.arrow γ σ) (.arrow γ ρt)))).rename ρ =
      .combS := rfl

@[simp] lemma rename_app (ρ : SrcRen Γ Δ) (t : SrcTerm L Γ (.arrow σ τ)) (u : SrcTerm L Γ σ) :
    (t.app u).rename ρ = (t.rename ρ).app (u.rename ρ) := rfl

/-- Weaken a source term into a context extended by one head variable. -/
def weaken (t : SrcTerm L Γ τ) : SrcTerm L (σ :: Γ) τ := t.rename SrcRen.shift

lemma weaken_def (t : SrcTerm L Γ τ) : t.weaken (σ := σ) = t.rename SrcRen.shift := rfl

end

end SrcTerm

namespace SrcSubst

section
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {σ τ : FiniteType L.Ground}

/-- Lift a substitution under one additional bound variable. -/
def lift (θ : SrcSubst L Γ Δ) : SrcSubst L (σ :: Γ) (σ :: Δ)
  | _, .here => .var .here
  | _, .there v => (θ v).weaken

@[simp] lemma lift_here (θ : SrcSubst L Γ Δ) : θ.lift (σ := σ) .here = .var .here := rfl

@[simp] lemma lift_there (θ : SrcSubst L Γ Δ) (v : SrcVar Γ τ) :
    θ.lift (σ := σ) (.there v) = (θ v).weaken := rfl

/-- Substitute the head variable of `σ :: Γ` by `t` while keeping remaining variables fixed. -/
def single (t : SrcTerm L Γ σ) : SrcSubst L (σ :: Γ) Γ
  | _, .here => t
  | _, .there v => .var v

@[simp] lemma single_here (t : SrcTerm L Γ σ) : SrcSubst.single t .here = t := rfl

@[simp] lemma single_there (t : SrcTerm L Γ σ) (v : SrcVar Γ τ) :
    SrcSubst.single t (.there v) = .var v := rfl

end

end SrcSubst

namespace SrcTerm

section
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {ρt σ τ γ : FiniteType L.Ground}

/-- Apply a simultaneous substitution to a source term. -/
def subst (θ : SrcSubst L Γ Δ) : {σ : FiniteType L.Ground} → SrcTerm L Γ σ → SrcTerm L Δ σ
  | _, .var v => θ v
  | _, .const c => .const c
  | _, .defaultGround X => .defaultGround X
  | _, .combK => .combK
  | _, .combS => .combS
  | _, .app t u => .app (t.subst θ) (u.subst θ)

@[simp] lemma subst_var (θ : SrcSubst L Γ Δ) (v : SrcVar Γ σ) :
    (SrcTerm.var v).subst θ = θ v := rfl

@[simp] lemma subst_const (θ : SrcSubst L Γ Δ) (c : L.Const σ) :
    (SrcTerm.const c : SrcTerm L Γ σ).subst θ = .const c := rfl

@[simp] lemma subst_defaultGround (θ : SrcSubst L Γ Δ) (X : L.Ground) :
    (SrcTerm.defaultGround X : SrcTerm L Γ (.ground X)).subst θ = .defaultGround X := rfl

@[simp] lemma subst_combK (θ : SrcSubst L Γ Δ) :
    (SrcTerm.combK : SrcTerm L Γ (.arrow ρt (.arrow σ ρt))).subst θ = .combK := rfl

@[simp] lemma subst_combS (θ : SrcSubst L Γ Δ) :
    (SrcTerm.combS :
      SrcTerm L Γ (.arrow (.arrow γ (.arrow σ ρt)) (.arrow (.arrow γ σ) (.arrow γ ρt)))).subst θ =
      .combS := rfl

@[simp] lemma subst_app (θ : SrcSubst L Γ Δ) (t : SrcTerm L Γ (.arrow σ τ)) (u : SrcTerm L Γ σ) :
    (t.app u).subst θ = (t.subst θ).app (u.subst θ) := rfl

/-- Substitute a term `t` for the head variable of `u`. -/
def subst0 (u : SrcTerm L (σ :: Γ) τ) (t : SrcTerm L Γ σ) : SrcTerm L Γ τ :=
  u.subst (SrcSubst.single t)

lemma subst0_def (u : SrcTerm L (σ :: Γ) τ) (t : SrcTerm L Γ σ) :
    u.subst0 t = u.subst (SrcSubst.single t) := rfl

end

end SrcTerm

namespace SrcTermTuple

section
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {σ : FiniteType L.Ground} {σs : List (FiniteType L.Ground)}

/-- Apply a variable renaming component-wise to a tuple of source terms. -/
def rename (ρ : SrcRen Γ Δ) : {σs : List (FiniteType L.Ground)} →
    SrcTermTuple L Γ σs → SrcTermTuple L Δ σs
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (t.rename ρ) (ts.rename ρ)

@[simp] lemma rename_nil (ρ : SrcRen Γ Δ) :
    (SrcTermTuple.nil : SrcTermTuple L Γ []).rename ρ = .nil := rfl

@[simp] lemma rename_cons (ρ : SrcRen Γ Δ) (t : SrcTerm L Γ σ) (ts : SrcTermTuple L Γ σs) :
    (SrcTermTuple.cons t ts).rename ρ = .cons (t.rename ρ) (ts.rename ρ) := rfl

/-- Weaken a tuple of source terms into a context extended by one head variable. -/
def weaken (ts : SrcTermTuple L Γ σs) : SrcTermTuple L (σ :: Γ) σs := ts.rename SrcRen.shift

lemma weaken_def (ts : SrcTermTuple L Γ σs) :
    ts.weaken (σ := σ) = ts.rename SrcRen.shift := rfl

/-- Apply a simultaneous substitution component-wise to a tuple of source terms. -/
def subst (θ : SrcSubst L Γ Δ) : {σs : List (FiniteType L.Ground)} →
    SrcTermTuple L Γ σs → SrcTermTuple L Δ σs
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (t.subst θ) (ts.subst θ)

@[simp] lemma subst_nil (θ : SrcSubst L Γ Δ) :
    (SrcTermTuple.nil : SrcTermTuple L Γ []).subst θ = .nil := rfl

@[simp] lemma subst_cons (θ : SrcSubst L Γ Δ) (t : SrcTerm L Γ σ) (ts : SrcTermTuple L Γ σs) :
    (SrcTermTuple.cons t ts).subst θ = .cons (t.subst θ) (ts.subst θ) := rfl

/-- Substitute a term `t` for the head variable of a tuple of source terms. -/
def subst0 (ts : SrcTermTuple L (σ :: Γ) σs) (t : SrcTerm L Γ σ) : SrcTermTuple L Γ σs :=
  ts.subst (SrcSubst.single t)

lemma subst0_def (ts : SrcTermTuple L (σ :: Γ) σs) (t : SrcTerm L Γ σ) :
    ts.subst0 t = ts.subst (SrcSubst.single t) := rfl

end

end SrcTermTuple

/-! ### Intuitionistic finite-type formulas -/

/-- Formulas of intuitionistic finite-type logic over `L` (without primitive disjunction),
indexed by the finite-type context of free variables. -/
inductive SrcFormula (L : FiniteTypeLang.{u, v, w}) :
    List (FiniteType L.Ground) → Type (max u v w)
  /-- Falsum $\bot$. -/
  | bot {Γ : List (FiniteType L.Ground)} : SrcFormula L Γ
  /-- Equality $t =_\sigma u$ at a finite type $\sigma$. -/
  | eq {Γ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} :
      SrcTerm L Γ σ → SrcTerm L Γ σ → SrcFormula L Γ
  /-- Atomic relation application $R(t_1, \dots, t_k)$. -/
  | rel {Γ : List (FiniteType L.Ground)} (r : L.Rel)
      (args : SrcTermTuple L Γ (L.relArity r)) : SrcFormula L Γ
  /-- Conjunction $\varphi \land \psi$. -/
  | and {Γ : List (FiniteType L.Ground)} : SrcFormula L Γ → SrcFormula L Γ → SrcFormula L Γ
  /-- Implication $\varphi \to \psi$. -/
  | imp {Γ : List (FiniteType L.Ground)} : SrcFormula L Γ → SrcFormula L Γ → SrcFormula L Γ
  /-- Universal quantification $\forall x^\sigma\, \varphi$. -/
  | all {Γ : List (FiniteType L.Ground)} (σ : FiniteType L.Ground) :
      SrcFormula L (σ :: Γ) → SrcFormula L Γ
  /-- Existential quantification $\exists x^\sigma\, \varphi$. -/
  | ex {Γ : List (FiniteType L.Ground)} (σ : FiniteType L.Ground) :
      SrcFormula L (σ :: Γ) → SrcFormula L Γ

namespace SrcFormula

section
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {σ : FiniteType L.Ground}

/-- Derived negation $\neg \varphi := (\varphi \to \bot)$. -/
def neg (φ : SrcFormula L Γ) : SrcFormula L Γ := φ.imp .bot

lemma neg_def (φ : SrcFormula L Γ) : φ.neg = φ.imp .bot := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi :=
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : SrcFormula L Γ) : SrcFormula L Γ := (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : SrcFormula L Γ) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Derived truth $\top := (\bot \to \bot)$. -/
def top : SrcFormula L Γ := .imp .bot .bot

lemma top_def : (SrcFormula.top : SrcFormula L Γ) = .imp .bot .bot := rfl

/-- Predicate identifying quantifier-free formulas. -/
def IsQuantifierFree : {Γ : List (FiniteType L.Ground)} → SrcFormula L Γ → Prop
  | _, .bot => True
  | _, .eq _ _ => True
  | _, .rel _ _ => True
  | _, .and φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | _, .imp φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | _, .all _ _ => False
  | _, .ex _ _ => False

@[simp] lemma isQuantifierFree_bot : (SrcFormula.bot : SrcFormula L Γ).IsQuantifierFree := trivial

@[simp] lemma isQuantifierFree_eq (t u : SrcTerm L Γ σ) :
    (SrcFormula.eq t u).IsQuantifierFree := trivial

@[simp] lemma isQuantifierFree_rel (r : L.Rel) (args : SrcTermTuple L Γ (L.relArity r)) :
    (SrcFormula.rel r args).IsQuantifierFree := trivial

@[simp] lemma isQuantifierFree_and (φ ψ : SrcFormula L Γ) :
    (φ.and ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl

@[simp] lemma isQuantifierFree_imp (φ ψ : SrcFormula L Γ) :
    (φ.imp ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl

@[simp] lemma isQuantifierFree_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.all σ φ).IsQuantifierFree ↔ False := Iff.rfl

@[simp] lemma isQuantifierFree_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.ex σ φ).IsQuantifierFree ↔ False := Iff.rfl

@[simp] lemma isQuantifierFree_neg (φ : SrcFormula L Γ) :
    φ.neg.IsQuantifierFree ↔ φ.IsQuantifierFree := by simp [neg_def]

@[simp] lemma isQuantifierFree_iff (φ ψ : SrcFormula L Γ) :
    (φ.iff ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := by
  simp [iff_def, and_comm]

@[simp] lemma isQuantifierFree_top :
    (SrcFormula.top : SrcFormula L Γ).IsQuantifierFree := by simp [top_def]

/-- Apply a variable renaming to a source formula. -/
def rename : {Γ Δ : List (FiniteType L.Ground)} → SrcRen Γ Δ → SrcFormula L Γ → SrcFormula L Δ
  | _, _, _, .bot => .bot
  | _, _, ρ, .eq t u => .eq (t.rename ρ) (u.rename ρ)
  | _, _, ρ, .rel r args => .rel r (args.rename ρ)
  | _, _, ρ, .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .all σ φ => .all σ (φ.rename ρ.lift)
  | _, _, ρ, .ex σ φ => .ex σ (φ.rename ρ.lift)

@[simp] lemma rename_bot (ρ : SrcRen Γ Δ) :
    (SrcFormula.bot : SrcFormula L Γ).rename ρ = .bot := rfl

@[simp] lemma rename_eq (ρ : SrcRen Γ Δ) (t u : SrcTerm L Γ σ) :
    (SrcFormula.eq t u).rename ρ = .eq (t.rename ρ) (u.rename ρ) := rfl

@[simp] lemma rename_rel (ρ : SrcRen Γ Δ) (r : L.Rel) (args : SrcTermTuple L Γ (L.relArity r)) :
    (SrcFormula.rel r args).rename ρ = .rel r (args.rename ρ) := rfl

@[simp] lemma rename_and (ρ : SrcRen Γ Δ) (φ ψ : SrcFormula L Γ) :
    (φ.and ψ).rename ρ = (φ.rename ρ).and (ψ.rename ρ) := rfl

@[simp] lemma rename_imp (ρ : SrcRen Γ Δ) (φ ψ : SrcFormula L Γ) :
    (φ.imp ψ).rename ρ = (φ.rename ρ).imp (ψ.rename ρ) := rfl

@[simp] lemma rename_all (ρ : SrcRen Γ Δ) (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.all σ φ).rename ρ = .all σ (φ.rename ρ.lift) := rfl

@[simp] lemma rename_ex (ρ : SrcRen Γ Δ) (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.ex σ φ).rename ρ = .ex σ (φ.rename ρ.lift) := rfl

/-- Weaken a source formula into a context extended by one head variable. -/
def weaken (φ : SrcFormula L Γ) : SrcFormula L (σ :: Γ) := φ.rename SrcRen.shift

lemma weaken_def (φ : SrcFormula L Γ) : φ.weaken (σ := σ) = φ.rename SrcRen.shift := rfl

/-- Apply a simultaneous substitution to a source formula. -/
def subst : {Γ Δ : List (FiniteType L.Ground)} →
    SrcSubst L Γ Δ → SrcFormula L Γ → SrcFormula L Δ
  | _, _, _, .bot => .bot
  | _, _, θ, .eq t u => .eq (t.subst θ) (u.subst θ)
  | _, _, θ, .rel r args => .rel r (args.subst θ)
  | _, _, θ, .and φ ψ => .and (φ.subst θ) (ψ.subst θ)
  | _, _, θ, .imp φ ψ => .imp (φ.subst θ) (ψ.subst θ)
  | _, _, θ, .all σ φ => .all σ (φ.subst θ.lift)
  | _, _, θ, .ex σ φ => .ex σ (φ.subst θ.lift)

@[simp] lemma subst_bot (θ : SrcSubst L Γ Δ) :
    (SrcFormula.bot : SrcFormula L Γ).subst θ = .bot := rfl

@[simp] lemma subst_eq (θ : SrcSubst L Γ Δ) (t u : SrcTerm L Γ σ) :
    (SrcFormula.eq t u).subst θ = .eq (t.subst θ) (u.subst θ) := rfl

@[simp] lemma subst_rel (θ : SrcSubst L Γ Δ) (r : L.Rel) (args : SrcTermTuple L Γ (L.relArity r)) :
    (SrcFormula.rel r args).subst θ = .rel r (args.subst θ) := rfl

@[simp] lemma subst_and (θ : SrcSubst L Γ Δ) (φ ψ : SrcFormula L Γ) :
    (φ.and ψ).subst θ = (φ.subst θ).and (ψ.subst θ) := rfl

@[simp] lemma subst_imp (θ : SrcSubst L Γ Δ) (φ ψ : SrcFormula L Γ) :
    (φ.imp ψ).subst θ = (φ.subst θ).imp (ψ.subst θ) := rfl

@[simp] lemma subst_all (θ : SrcSubst L Γ Δ) (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.all σ φ).subst θ = .all σ (φ.subst θ.lift) := rfl

@[simp] lemma subst_ex (θ : SrcSubst L Γ Δ) (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.ex σ φ).subst θ = .ex σ (φ.subst θ.lift) := rfl

/-- Substitute a term `t` for the head variable of a formula `φ`. -/
def subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) : SrcFormula L Γ :=
  φ.subst (SrcSubst.single t)

lemma subst0_def (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    φ.subst0 t = φ.subst (SrcSubst.single t) := rfl

/-- Universal closure of a formula over its entire free-variable context `Δ`. -/
def forAllList : {Δ : List (FiniteType L.Ground)} → SrcFormula L Δ → SrcFormula L []
  | [], φ => φ
  | σ :: _, φ => forAllList (.all σ φ)

@[simp] lemma forAllList_nil (φ : SrcFormula L []) : forAllList φ = φ := rfl

@[simp] lemma forAllList_cons (φ : SrcFormula L (σ :: Δ)) :
    forAllList φ = forAllList (.all σ φ) := rfl

/-- Renaming preserves quantifier-freeness. -/
@[simp]
theorem isQuantifierFree_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    (φ.rename ρ).IsQuantifierFree ↔ φ.IsQuantifierFree := by
  induction φ generalizing Δ with
  | bot | eq _ _ | rel _ _ | all _ _ _ | ex _ _ _ => simp
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]

/-- Substitution preserves quantifier-freeness. -/
@[simp]
theorem isQuantifierFree_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    (φ.subst θ).IsQuantifierFree ↔ φ.IsQuantifierFree := by
  induction φ generalizing Δ with
  | bot | eq _ _ | rel _ _ | all _ _ _ | ex _ _ _ => simp
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]

end

end SrcFormula

/-! ### Intuitionistic Gentzen sequent calculus -/

/-- Intuitionistic Gentzen sequent calculus over a multi-sorted finite-type language `L` with
non-logical axioms `Ax`, cut, equality reflexivity and quantifier-free substitution, and
combinator axioms for `K` and `S`. -/
inductive SeqDeriv {L : FiniteTypeLang.{u, v, w}}
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) :
    ∀ {Δ : List (FiniteType L.Ground)}, List (SrcFormula L Δ) → SrcFormula L Δ → Prop
  /-- Non-logical axiom introduction. -/
  | ax {Δ} {φ : SrcFormula L Δ} : Ax φ → SeqDeriv Ax [] φ
  /-- Identity axiom $\varphi \vdash \varphi$. -/
  | id {Δ} (φ : SrcFormula L Δ) : SeqDeriv Ax [φ] φ
  /-- Left weakening. -/
  | weakL {Δ} {A C : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax Γ C → SeqDeriv Ax (A :: Γ) C
  /-- Left contraction. -/
  | contrL {Δ} {A B : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (A :: A :: Γ) B → SeqDeriv Ax (A :: Γ) B
  /-- Left exchange of adjacent antecedent formulas. -/
  | exchL {Δ} {A B C : SrcFormula L Δ} {Γ₁ Γ₂ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (Γ₁ ++ A :: B :: Γ₂) C → SeqDeriv Ax (Γ₁ ++ B :: A :: Γ₂) C
  /-- Cut rule. -/
  | cut {Δ} {B C : SrcFormula L Δ} {Γ Γ' : List (SrcFormula L Δ)} :
      SeqDeriv Ax Γ B → SeqDeriv Ax (B :: Γ') C → SeqDeriv Ax (Γ ++ Γ') C
  /-- Falsum elimination $\bot \vdash C$. -/
  | botL {Δ} {C : SrcFormula L Δ} : SeqDeriv Ax [.bot] C
  /-- Left conjunction elimination (first conjunct). -/
  | andL₁ {Δ} {A B C : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (A :: Γ) C → SeqDeriv Ax (.and A B :: Γ) C
  /-- Left conjunction elimination (second conjunct). -/
  | andL₂ {Δ} {A B C : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (B :: Γ) C → SeqDeriv Ax (.and A B :: Γ) C
  /-- Right conjunction introduction. -/
  | andR {Δ} {A B : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax Γ A → SeqDeriv Ax Γ B → SeqDeriv Ax Γ (.and A B)
  /-- Left implication elimination. -/
  | impL {Δ} {A B C : SrcFormula L Δ} {Γ Γ' : List (SrcFormula L Δ)} :
      SeqDeriv Ax Γ A → SeqDeriv Ax (B :: Γ') C → SeqDeriv Ax (.imp A B :: (Γ ++ Γ')) C
  /-- Right implication introduction. -/
  | impR {Δ} {A B : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (A :: Γ) B → SeqDeriv Ax Γ (.imp A B)
  /-- Left universal quantifier elimination. -/
  | allL {Δ} {σ : FiniteType L.Ground} {A : SrcFormula L (σ :: Δ)} {B : SrcFormula L Δ}
      {Γ : List (SrcFormula L Δ)} (t : SrcTerm L Δ σ) :
      SeqDeriv Ax (A.subst0 t :: Γ) B → SeqDeriv Ax (.all σ A :: Γ) B
  /-- Right universal quantifier introduction. -/
  | allR {Δ} {σ : FiniteType L.Ground} {A : SrcFormula L (σ :: Δ)}
      {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (Γ.map SrcFormula.weaken) A → SeqDeriv Ax Γ (.all σ A)
  /-- Left existential quantifier elimination. -/
  | exL {Δ} {σ : FiniteType L.Ground} {A : SrcFormula L (σ :: Δ)} {B : SrcFormula L Δ}
      {Γ : List (SrcFormula L Δ)} :
      SeqDeriv Ax (A :: Γ.map SrcFormula.weaken) B.weaken → SeqDeriv Ax (.ex σ A :: Γ) B
  /-- Right existential quantifier introduction. -/
  | exR {Δ} {σ : FiniteType L.Ground} {A : SrcFormula L (σ :: Δ)}
      {Γ : List (SrcFormula L Δ)} (t : SrcTerm L Δ σ) :
      SeqDeriv Ax Γ (A.subst0 t) → SeqDeriv Ax Γ (.ex σ A)
  /-- Equality reflexivity $\vdash t =_\sigma t$. -/
  | eqRefl {Δ} {σ : FiniteType L.Ground} (t : SrcTerm L Δ σ) : SeqDeriv Ax [] (.eq t t)
  /-- Quantifier-free equality substitution $\varphi(t), t =_\sigma u \vdash \varphi(u)$. -/
  | eqSubst {Δ} {σ : FiniteType L.Ground} (φ : SrcFormula L (σ :: Δ))
      (hqf : φ.IsQuantifierFree) (t u : SrcTerm L Δ σ) :
      SeqDeriv Ax [φ.subst0 t, .eq t u] (φ.subst0 u)
  /-- Constant combinator axiom $\vdash \Pi t u =_\rho t$. -/
  | combKAx {Δ} {ρ σ : FiniteType L.Ground} (t : SrcTerm L Δ ρ) (u : SrcTerm L Δ σ) :
      SeqDeriv Ax [] (.eq (.app (.app .combK t) u) t)
  /-- Substitution combinator axiom $\vdash \Sigma f g x =_\rho (f x)(g x)$. -/
  | combSAx {Δ} {ρ σ γ : FiniteType L.Ground}
      (f : SrcTerm L Δ (.arrow γ (.arrow σ ρ)))
      (g : SrcTerm L Δ (.arrow γ σ)) (x : SrcTerm L Δ γ) :
      SeqDeriv Ax [] (.eq (.app (.app (.app .combS f) g) x) (.app (.app f x) (.app g x)))

namespace SeqDeriv

/-- Monotonicity of sequent derivability with respect to the non-logical axiom set. -/
theorem mono {L : FiniteTypeLang.{u, v, w}}
    {Ax₁ Ax₂ : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hAx : ∀ {Δ} {φ : SrcFormula L Δ}, Ax₁ φ → Ax₂ φ)
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {C : SrcFormula L Δ}
    (h : SeqDeriv Ax₁ Γ C) : SeqDeriv Ax₂ Γ C := by
  induction h with
  | ax hφ => exact .ax (hAx hφ)
  | id φ => exact .id φ
  | weakL _ ih => exact .weakL ih
  | contrL _ ih => exact .contrL ih
  | exchL _ ih => exact .exchL ih
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | botL => exact .botL
  | andL₁ _ ih => exact .andL₁ ih
  | andL₂ _ ih => exact .andL₂ ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | allL t _ ih => exact .allL t ih
  | allR _ ih => exact .allR ih
  | exL _ ih => exact .exL ih
  | exR t _ ih => exact .exR t ih
  | eqRefl t => exact .eqRefl t
  | eqSubst φ hqf t u => exact .eqSubst φ hqf t u
  | combKAx t u => exact .combKAx t u
  | combSAx f g x => exact .combSAx f g x

/-- Iterated left weakening prepending a list of antecedent formulas. -/
theorem weakL_append {L : FiniteTypeLang.{u, v, w}}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    {Δ : List (FiniteType L.Ground)} (Γ₁ : List (SrcFormula L Δ))
    {Γ₂ : List (SrcFormula L Δ)} {C : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ₂ C) : SeqDeriv Ax (Γ₁ ++ Γ₂) C := by
  induction Γ₁ with
  | nil => exact h
  | cons _ _ ih => exact .weakL ih

/-- Admissible modus ponens rule: from `Γ ⊢ A → B` and `Γ' ⊢ A`, derive `Γ ++ Γ' ⊢ B`. -/
theorem mp {L : FiniteTypeLang.{u, v, w}}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    {Δ : List (FiniteType L.Ground)} {Γ Γ' : List (SrcFormula L Δ)} {A B : SrcFormula L Δ}
    (h₁ : SeqDeriv Ax Γ (.imp A B)) (h₂ : SeqDeriv Ax Γ' A) :
    SeqDeriv Ax (Γ ++ Γ') B := by
  have h₃ : SeqDeriv Ax (.imp A B :: Γ') B := by
    simpa only [List.append_nil] using SeqDeriv.impL h₂ (.id B)
  exact .cut h₁ h₃

end SeqDeriv

/-! ### Applicative structures and source term evaluation -/

/-- An applicative structure interpreting a multi-sorted finite-type language `L`. -/
structure TypeStructure (L : FiniteTypeLang.{u, v, w}) : Type (max u v (z + 1)) where
  /-- Type-indexed carrier family. -/
  carrier : FiniteType L.Ground → Type z
  /-- Applicative binary operation at every arrow type. -/
  app : {σ τ : FiniteType L.Ground} → carrier (.arrow σ τ) → carrier σ → carrier τ
  /-- Interpretation of typed constants. -/
  constVal : {σ : FiniteType L.Ground} → L.Const σ → carrier σ
  /-- Interpretation of distinguished ground defaults. -/
  defaultGroundVal : (X : L.Ground) → carrier (.ground X)
  /-- Interpretation of the constant combinator `K`. -/
  combKVal : {ρ σ : FiniteType L.Ground} → carrier (.arrow ρ (.arrow σ ρ))
  /-- Interpretation of the substitution combinator `S`. -/
  combSVal : {ρ σ γ : FiniteType L.Ground} →
    carrier (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
  /-- Combinator equation `K x y = x`. -/
  app_combKVal : ∀ {ρ σ : FiniteType L.Ground} (x : carrier ρ) (y : carrier σ),
    app (app combKVal x) y = x
  /-- Combinator equation `S f g x = (f x) (g x)`. -/
  app_combSVal : ∀ {ρ σ γ : FiniteType L.Ground}
    (f : carrier (.arrow γ (.arrow σ ρ))) (g : carrier (.arrow γ σ)) (x : carrier γ),
    app (app (app combSVal f) g) x = app (app f x) (app g x)

attribute [simp] TypeStructure.app_combKVal TypeStructure.app_combSVal

namespace TypeStructure

/-- The full set-theoretic applicative model over ground carriers `G`, ground inhabitants `e`,
and constant interpretations `c`. -/
def full (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z) (e : ∀ X, G X)
    (c : ∀ {σ}, L.Const σ → σ.eval G) : TypeStructure.{u, v, w, z} L where
  carrier σ := σ.eval G
  app f x := f x
  constVal := c
  defaultGroundVal := e
  combKVal := fun x _ ↦ x
  combSVal := fun f g x ↦ f x (g x)
  app_combKVal _ _ := rfl
  app_combSVal _ _ _ := rfl

section
variable (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
variable (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)

@[simp] lemma full_carrier (σ : FiniteType L.Ground) :
    (full L G e c).carrier σ = σ.eval G := rfl

@[simp] lemma full_app {σ τ : FiniteType L.Ground} (f : σ.eval G → τ.eval G) (x : σ.eval G) :
    (full L G e c).app f x = f x := rfl

@[simp] lemma full_constVal {σ : FiniteType L.Ground} (k : L.Const σ) :
    (full L G e c).constVal k = c k := rfl

@[simp] lemma full_defaultGroundVal (X : L.Ground) :
    (full L G e c).defaultGroundVal X = e X := rfl

@[simp] lemma full_combKVal {ρ σ : FiniteType L.Ground} :
    (full L G e c).combKVal (ρ := ρ) (σ := σ) = fun x _ ↦ x := rfl

@[simp] lemma full_combSVal {ρ σ γ : FiniteType L.Ground} :
    (full L G e c).combSVal (ρ := ρ) (σ := σ) (γ := γ) = fun f g x ↦ f x (g x) := rfl

end

end TypeStructure

/-- Right-nested heterogeneous product interpreting a list of finite types in a type-indexed
carrier family `C`. -/
def SrcTupleVal {S : Type u} (C : FiniteType S → Type z) : List (FiniteType S) → Type z
  | [] => PUnit
  | σ :: σs => C σ × SrcTupleVal C σs

namespace SrcTupleVal

@[simp] lemma nil_eq {S : Type u} (C : FiniteType S → Type z) :
    SrcTupleVal C [] = PUnit := rfl

@[simp] lemma cons_eq {S : Type u} (C : FiniteType S → Type z)
    (σ : FiniteType S) (σs : List (FiniteType S)) :
    SrcTupleVal C (σ :: σs) = (C σ × SrcTupleVal C σs) := rfl

end SrcTupleVal

/-- Variable environment assigning a model element to every variable in context `Δ`. -/
abbrev SrcEnv {L : FiniteTypeLang.{u, v, w}} (M : TypeStructure.{u, v, w, z} L)
    (Δ : List (FiniteType L.Ground)) : Type z :=
  SrcTupleVal M.carrier Δ

section Eval
variable {L : FiniteTypeLang.{u, v, w}} (M : TypeStructure.{u, v, w, z} L)
variable {Γ Δ : List (FiniteType L.Ground)} {ρt σ τ γ : FiniteType L.Ground}
variable {σs : List (FiniteType L.Ground)}

/-- Evaluate a de Bruijn variable in an environment `env`. -/
def SrcVar.eval : {Δ : List (FiniteType L.Ground)} → {σ : FiniteType L.Ground} →
    SrcVar Δ σ → SrcEnv M Δ → M.carrier σ
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, env) => v.eval env

@[simp] lemma SrcVar.eval_here (x : M.carrier σ) (env : SrcEnv M Δ) :
    (SrcVar.here : SrcVar (σ :: Δ) σ).eval M (x, env) = x := rfl

@[simp] lemma SrcVar.eval_there (v : SrcVar Δ τ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    (SrcVar.there (σ := σ) v).eval M (x, env) = v.eval M env := rfl

/-- Evaluate a source term in an applicative model `M` under an environment `env`. -/
def SrcTerm.eval {Δ : List (FiniteType L.Ground)} :
    {σ : FiniteType L.Ground} → SrcTerm L Δ σ → SrcEnv M Δ → M.carrier σ
  | _, .var v, env => v.eval M env
  | _, .const c, _ => M.constVal c
  | _, .defaultGround X, _ => M.defaultGroundVal X
  | _, .combK, _ => M.combKVal
  | _, .combS, _ => M.combSVal
  | _, .app t u, env => M.app (t.eval env) (u.eval env)

@[simp] lemma SrcTerm.eval_var (v : SrcVar Δ σ) (env : SrcEnv M Δ) :
    (SrcTerm.var v).eval M env = v.eval M env := rfl

@[simp] lemma SrcTerm.eval_const (c : L.Const σ) (env : SrcEnv M Δ) :
    (SrcTerm.const c : SrcTerm L Δ σ).eval M env = M.constVal c := rfl

@[simp] lemma SrcTerm.eval_defaultGround (X : L.Ground) (env : SrcEnv M Δ) :
    (SrcTerm.defaultGround X : SrcTerm L Δ (.ground X)).eval M env = M.defaultGroundVal X := rfl

@[simp] lemma SrcTerm.eval_combK (env : SrcEnv M Δ) :
    (SrcTerm.combK : SrcTerm L Δ (.arrow ρt (.arrow σ ρt))).eval M env = M.combKVal := rfl

@[simp] lemma SrcTerm.eval_combS (env : SrcEnv M Δ) :
    (SrcTerm.combS :
      SrcTerm L Δ (.arrow (.arrow γ (.arrow σ ρt)) (.arrow (.arrow γ σ) (.arrow γ ρt)))).eval M
      env = M.combSVal := rfl

@[simp] lemma SrcTerm.eval_app (t : SrcTerm L Δ (.arrow σ τ)) (u : SrcTerm L Δ σ)
    (env : SrcEnv M Δ) : (t.app u).eval M env = M.app (t.eval M env) (u.eval M env) := rfl

/-- Evaluate a tuple of source terms component-wise in an applicative model `M`. -/
def SrcTermTuple.eval {Δ : List (FiniteType L.Ground)} :
    {σs : List (FiniteType L.Ground)} → SrcTermTuple L Δ σs → SrcEnv M Δ → SrcTupleVal M.carrier σs
  | [], .nil, _ => PUnit.unit
  | _ :: _, .cons t ts, env => (t.eval M env, ts.eval env)

@[simp] lemma SrcTermTuple.eval_nil (env : SrcEnv M Δ) :
    (SrcTermTuple.nil : SrcTermTuple L Δ []).eval M env = PUnit.unit := rfl

@[simp] lemma SrcTermTuple.eval_cons (t : SrcTerm L Δ σ) (ts : SrcTermTuple L Δ σs)
    (env : SrcEnv M Δ) : (SrcTermTuple.cons t ts).eval M env = (t.eval M env, ts.eval M env) := rfl

/-- Pull back an environment along a variable renaming `ρ : SrcRen Γ Δ`. -/
def SrcEnv.compRen : {Γ Δ : List (FiniteType L.Ground)} →
    SrcRen Γ Δ → SrcEnv M Δ → SrcEnv M Γ
  | [], _, _, _ => PUnit.unit
  | _ :: _, _, ρ, env => ((ρ .here).eval M env, compRen (fun v ↦ ρ (.there v)) env)

/-- Pull back an environment along a simultaneous substitution `θ : SrcSubst L Γ Δ`. -/
def SrcEnv.compSubst : {Γ Δ : List (FiniteType L.Ground)} →
    SrcSubst L Γ Δ → SrcEnv M Δ → SrcEnv M Γ
  | [], _, _, _ => PUnit.unit
  | _ :: _, _, θ, env => ((θ .here).eval M env, compSubst (fun v ↦ θ (.there v)) env)

@[simp] lemma SrcEnv.compRen_nil (ρ : SrcRen [] Δ) (env : SrcEnv M Δ) :
    SrcEnv.compRen M ρ env = PUnit.unit := rfl

@[simp] lemma SrcEnv.compRen_cons (ρ : SrcRen (σ :: Γ) Δ) (env : SrcEnv M Δ) :
    SrcEnv.compRen M ρ env = ((ρ .here).eval M env, SrcEnv.compRen M (fun v ↦ ρ (.there v)) env) :=
  rfl

@[simp] lemma SrcEnv.compSubst_nil (θ : SrcSubst L [] Δ) (env : SrcEnv M Δ) :
    SrcEnv.compSubst M θ env = PUnit.unit := rfl

@[simp] lemma SrcEnv.compSubst_cons (θ : SrcSubst L (σ :: Γ) Δ) (env : SrcEnv M Δ) :
    SrcEnv.compSubst M θ env =
      ((θ .here).eval M env, SrcEnv.compSubst M (fun v ↦ θ (.there v)) env) := rfl

private lemma SrcEnv.compRen_comp_there (ρ : SrcRen Γ Δ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    SrcEnv.compRen M (fun v ↦ .there (ρ v)) (x, env) = SrcEnv.compRen M ρ env := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Prod.mk ((ρ .here).eval M env)) (ih (fun v ↦ ρ (.there v)))

@[simp] theorem SrcEnv.compRen_id (env : SrcEnv M Γ) : SrcEnv.compRen M SrcRen.id env = env := by
  induction Γ with
  | nil => cases env; rfl
  | cons σ _ ih =>
    rcases env with ⟨x, env⟩
    exact congrArg (Prod.mk x) ((SrcEnv.compRen_comp_there M SrcRen.id x env).trans (ih env))

@[simp] theorem SrcEnv.compRen_shift (x : M.carrier σ) (env : SrcEnv M Γ) :
    SrcEnv.compRen M (SrcRen.shift (σ := σ)) (x, env) = env :=
  (SrcEnv.compRen_comp_there M SrcRen.id x env).trans (SrcEnv.compRen_id M env)

private lemma SrcEnv.compSubst_comp_there (ρ : SrcRen Γ Δ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    SrcEnv.compSubst M (fun v ↦ .var (.there (ρ v))) (x, env) =
      SrcEnv.compSubst M (fun v ↦ .var (ρ v)) env := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Prod.mk ((ρ .here).eval M env)) (ih (fun v ↦ ρ (.there v)))

private lemma SrcEnv.compSubst_var (env : SrcEnv M Γ) :
    SrcEnv.compSubst M (fun v ↦ .var v) env = env := by
  induction Γ with
  | nil => cases env; rfl
  | cons σ _ ih =>
    rcases env with ⟨x, env⟩
    exact congrArg (Prod.mk x) ((SrcEnv.compSubst_comp_there M SrcRen.id x env).trans (ih env))

theorem SrcEnv.compSubst_single (t : SrcTerm L Γ σ) (env : SrcEnv M Γ) :
    SrcEnv.compSubst M (SrcSubst.single t) env = (t.eval M env, env) :=
  congrArg (Prod.mk (t.eval M env)) (SrcEnv.compSubst_var M env)

@[simp] theorem SrcVar.eval_compRen (ρ : SrcRen Γ Δ) (v : SrcVar Γ σ) (env : SrcEnv M Δ) :
    v.eval M (SrcEnv.compRen M ρ env) = (ρ v).eval M env := by
  induction v with
  | here => rfl
  | there _ ih => exact ih (fun w ↦ ρ (.there w))

@[simp] theorem SrcVar.eval_compSubst (θ : SrcSubst L Γ Δ) (v : SrcVar Γ σ) (env : SrcEnv M Δ) :
    v.eval M (SrcEnv.compSubst M θ env) = (θ v).eval M env := by
  induction v with
  | here => rfl
  | there _ ih => exact ih (fun w ↦ θ (.there w))

@[simp] theorem SrcTerm.eval_rename (ρ : SrcRen Γ Δ) (t : SrcTerm L Γ σ) (env : SrcEnv M Δ) :
    (t.rename ρ).eval M env = t.eval M (SrcEnv.compRen M ρ env) := by
  induction t with
  | var _ => simp
  | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp [iht, ihu]

@[simp] theorem SrcTerm.eval_weaken (t : SrcTerm L Γ τ) (x : M.carrier σ) (env : SrcEnv M Γ) :
    (t.weaken (σ := σ)).eval M (x, env) = t.eval M env :=
  (eval_rename M SrcRen.shift t (x, env)).trans
    (congrArg (t.eval M) (SrcEnv.compRen_shift M x env))

@[simp] theorem SrcTerm.eval_subst (θ : SrcSubst L Γ Δ) (t : SrcTerm L Γ σ) (env : SrcEnv M Δ) :
    (t.subst θ).eval M env = t.eval M (SrcEnv.compSubst M θ env) := by
  induction t with
  | var _ => simp
  | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp [iht, ihu]

@[simp] theorem SrcTerm.eval_subst0 (u : SrcTerm L (σ :: Γ) τ) (t : SrcTerm L Γ σ)
    (env : SrcEnv M Γ) : (u.subst0 t).eval M env = u.eval M (t.eval M env, env) := by
  rw [subst0_def, eval_subst, SrcEnv.compSubst_single]

@[simp] theorem SrcTermTuple.eval_rename (ρ : SrcRen Γ Δ) (ts : SrcTermTuple L Γ σs)
    (env : SrcEnv M Δ) : (ts.rename ρ).eval M env = ts.eval M (SrcEnv.compRen M ρ env) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem SrcTermTuple.eval_weaken (ts : SrcTermTuple L Γ σs) (x : M.carrier σ)
    (env : SrcEnv M Γ) : (ts.weaken (σ := σ)).eval M (x, env) = ts.eval M env :=
  (eval_rename M SrcRen.shift ts (x, env)).trans
    (congrArg (ts.eval M) (SrcEnv.compRen_shift M x env))

@[simp] theorem SrcTermTuple.eval_subst (θ : SrcSubst L Γ Δ) (ts : SrcTermTuple L Γ σs)
    (env : SrcEnv M Δ) : (ts.subst θ).eval M env = ts.eval M (SrcEnv.compSubst M θ env) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem SrcTermTuple.eval_subst0 (ts : SrcTermTuple L (σ :: Γ) σs) (t : SrcTerm L Γ σ)
    (env : SrcEnv M Γ) : (ts.subst0 t).eval M env = ts.eval M (t.eval M env, env) := by
  rw [subst0_def, eval_subst, SrcEnv.compSubst_single]

end Eval

/-! ### Type-informative predicate language extension -/

/-- Extend a multi-sorted finite-type language `L` with a fresh unary predicate symbol
`I_σ` for every finite type `σ`. -/
@[reducible]
def FiniteTypeLang.withTypePreds (L : FiniteTypeLang.{u, v, w}) :
    FiniteTypeLang.{u, v, max u w} where
  Ground := L.Ground
  Const := L.Const
  Rel := Sum L.Rel (FiniteType L.Ground)
  relArity := Sum.elim L.relArity (fun σ ↦ [σ])

/-- View an applicative model of `L` as an applicative model of `L.withTypePreds` with the
exact same carriers, application, constants, and combinators. -/
@[reducible]
def TypeStructure.toWithTypePreds {L : FiniteTypeLang.{u, v, w}}
    (M : TypeStructure.{u, v, w, z} L) :
    TypeStructure.{u, v, max u w, z} L.withTypePreds where
  carrier := M.carrier
  app := M.app
  constVal := M.constVal
  defaultGroundVal := M.defaultGroundVal
  combKVal := M.combKVal
  combSVal := M.combSVal
  app_combKVal := M.app_combKVal
  app_combSVal := M.app_combSVal

section WithTypePreds
variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {ρt σ τ γ : FiniteType L.Ground} {σs : List (FiniteType L.Ground)}

/-- Embed a source term of `L` into `L.withTypePreds`. -/
def SrcTerm.toWithTypePreds : {σ : FiniteType L.Ground} →
    SrcTerm L Γ σ → SrcTerm L.withTypePreds Γ σ
  | _, .var v => .var v
  | _, .const c => .const c
  | _, .defaultGround X => SrcTerm.defaultGround (L := L.withTypePreds) X
  | _, .combK => .combK
  | _, .combS => .combS
  | _, .app t u => .app t.toWithTypePreds u.toWithTypePreds

@[simp] lemma SrcTerm.toWithTypePreds_var (v : SrcVar Γ σ) :
    (SrcTerm.var v : SrcTerm L Γ σ).toWithTypePreds = .var v := rfl

@[simp] lemma SrcTerm.toWithTypePreds_const (c : L.Const σ) :
    (SrcTerm.const c : SrcTerm L Γ σ).toWithTypePreds = .const c := rfl

@[simp] lemma SrcTerm.toWithTypePreds_defaultGround (X : L.Ground) :
    (SrcTerm.defaultGround X : SrcTerm L Γ (.ground X)).toWithTypePreds =
      SrcTerm.defaultGround (L := L.withTypePreds) X := rfl

@[simp] lemma SrcTerm.toWithTypePreds_combK :
    (SrcTerm.combK : SrcTerm L Γ (.arrow ρt (.arrow σ ρt))).toWithTypePreds = .combK := rfl

@[simp] lemma SrcTerm.toWithTypePreds_combS :
    SrcTerm.toWithTypePreds
      (SrcTerm.combS :
        SrcTerm L Γ (.arrow (.arrow γ (.arrow σ ρt)) (.arrow (.arrow γ σ) (.arrow γ ρt)))) =
      .combS := rfl

@[simp] lemma SrcTerm.toWithTypePreds_app (t : SrcTerm L Γ (.arrow σ τ)) (u : SrcTerm L Γ σ) :
    (t.app u).toWithTypePreds = t.toWithTypePreds.app u.toWithTypePreds := rfl

/-- Lift a substitution along the language extension `withTypePreds`. -/
def SrcSubst.toWithTypePreds (θ : SrcSubst L Γ Δ) : SrcSubst L.withTypePreds Γ Δ :=
  fun v ↦ (θ v).toWithTypePreds

@[simp] lemma SrcSubst.toWithTypePreds_apply (θ : SrcSubst L Γ Δ) (v : SrcVar Γ σ) :
    SrcSubst.toWithTypePreds θ v = (θ v).toWithTypePreds := rfl

@[simp] theorem SrcVar.eval_toWithTypePreds (M : TypeStructure.{u, v, w, z} L)
    (v : SrcVar Γ σ) (env : SrcEnv M Γ) :
    v.eval M.toWithTypePreds env = v.eval M env := by
  induction v with
  | here => rfl
  | there _ ih => exact ih env.2

@[simp] theorem SrcTerm.eval_toWithTypePreds (M : TypeStructure.{u, v, w, z} L)
    (t : SrcTerm L Γ σ) (env : SrcEnv M Γ) :
    t.toWithTypePreds.eval M.toWithTypePreds env = t.eval M env := by
  induction t with
  | var v => exact v.eval_toWithTypePreds M env
  | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp [iht, ihu]

@[simp] theorem SrcTerm.toWithTypePreds_rename (ρ : SrcRen Γ Δ) (t : SrcTerm L Γ σ) :
    (t.rename ρ).toWithTypePreds = SrcTerm.rename (L := L.withTypePreds) ρ t.toWithTypePreds := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp [iht, ihu]

@[simp] theorem SrcTerm.toWithTypePreds_weaken (t : SrcTerm L Γ τ) :
    (t.weaken (σ := σ)).toWithTypePreds =
      SrcTerm.weaken (L := L.withTypePreds) (σ := σ) t.toWithTypePreds :=
  toWithTypePreds_rename SrcRen.shift t

theorem SrcSubst.toWithTypePreds_lift (θ : SrcSubst L Γ Δ) (v : SrcVar (σ :: Γ) τ) :
    SrcSubst.toWithTypePreds (SrcSubst.lift (σ := σ) θ) v =
      SrcSubst.lift (L := L.withTypePreds) (σ := σ) (SrcSubst.toWithTypePreds θ) v := by
  cases v <;> simp

theorem SrcSubst.toWithTypePreds_single (t : SrcTerm L Γ σ) (v : SrcVar (σ :: Γ) τ) :
    SrcSubst.toWithTypePreds (SrcSubst.single t) v =
      SrcSubst.single (L := L.withTypePreds) t.toWithTypePreds v := by
  cases v <;> rfl

@[simp] theorem SrcTerm.toWithTypePreds_subst (θ : SrcSubst L Γ Δ) (t : SrcTerm L Γ σ) :
    (t.subst θ).toWithTypePreds =
      SrcTerm.subst (L := L.withTypePreds) (SrcSubst.toWithTypePreds θ) t.toWithTypePreds := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp [iht, ihu]

@[simp] theorem SrcTerm.toWithTypePreds_subst0 (u : SrcTerm L (σ :: Γ) τ) (t : SrcTerm L Γ σ) :
    (u.subst0 t).toWithTypePreds =
      SrcTerm.subst0 (L := L.withTypePreds) u.toWithTypePreds t.toWithTypePreds := by
  rw [subst0_def, subst0_def, toWithTypePreds_subst]
  congr 1
  funext _ v
  exact SrcSubst.toWithTypePreds_single t v

/-- Embed a tuple of source terms of `L` into `L.withTypePreds`. -/
def SrcTermTuple.toWithTypePreds : {σs : List (FiniteType L.Ground)} →
    SrcTermTuple L Γ σs → SrcTermTuple L.withTypePreds Γ σs
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons t.toWithTypePreds ts.toWithTypePreds

@[simp] lemma SrcTermTuple.toWithTypePreds_nil :
    (SrcTermTuple.nil : SrcTermTuple L Γ []).toWithTypePreds = .nil := rfl

@[simp] lemma SrcTermTuple.toWithTypePreds_cons (t : SrcTerm L Γ σ) (ts : SrcTermTuple L Γ σs) :
    (SrcTermTuple.cons t ts).toWithTypePreds = .cons t.toWithTypePreds ts.toWithTypePreds := rfl

@[simp] theorem SrcTermTuple.eval_toWithTypePreds (M : TypeStructure.{u, v, w, z} L)
    (ts : SrcTermTuple L Γ σs) (env : SrcEnv M Γ) :
    ts.toWithTypePreds.eval M.toWithTypePreds env = ts.eval M env := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem SrcTermTuple.toWithTypePreds_rename (ρ : SrcRen Γ Δ) (ts : SrcTermTuple L Γ σs) :
    (ts.rename ρ).toWithTypePreds =
      SrcTermTuple.rename (L := L.withTypePreds) ρ ts.toWithTypePreds := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem SrcTermTuple.toWithTypePreds_weaken (ts : SrcTermTuple L Γ σs) :
    (ts.weaken (σ := σ)).toWithTypePreds =
      SrcTermTuple.weaken (L := L.withTypePreds) (σ := σ) ts.toWithTypePreds :=
  toWithTypePreds_rename SrcRen.shift ts

@[simp] theorem SrcTermTuple.toWithTypePreds_subst (θ : SrcSubst L Γ Δ)
    (ts : SrcTermTuple L Γ σs) :
    (ts.subst θ).toWithTypePreds =
      SrcTermTuple.subst (L := L.withTypePreds)
        (SrcSubst.toWithTypePreds θ) ts.toWithTypePreds := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem SrcTermTuple.toWithTypePreds_subst0 (ts : SrcTermTuple L (σ :: Γ) σs)
    (t : SrcTerm L Γ σ) :
    (ts.subst0 t).toWithTypePreds =
      SrcTermTuple.subst0 (L := L.withTypePreds) ts.toWithTypePreds t.toWithTypePreds := by
  rw [subst0_def, subst0_def, toWithTypePreds_subst]
  congr 1
  funext _ v
  exact SrcSubst.toWithTypePreds_single t v

/-- Embed a source formula of `L` into `L.withTypePreds`. -/
def SrcFormula.toWithTypePreds : {Γ : List (FiniteType L.Ground)} →
    SrcFormula L Γ → SrcFormula L.withTypePreds Γ
  | _, .bot => .bot
  | _, .eq t u => .eq t.toWithTypePreds u.toWithTypePreds
  | _, .rel r args => .rel (.inl r) args.toWithTypePreds
  | _, .and φ ψ => .and φ.toWithTypePreds ψ.toWithTypePreds
  | _, .imp φ ψ => .imp φ.toWithTypePreds ψ.toWithTypePreds
  | _, .all σ φ => .all σ φ.toWithTypePreds
  | _, .ex σ φ => .ex σ φ.toWithTypePreds

@[simp] lemma SrcFormula.toWithTypePreds_bot :
    (SrcFormula.bot : SrcFormula L Γ).toWithTypePreds = .bot := rfl

@[simp] lemma SrcFormula.toWithTypePreds_eq (t u : SrcTerm L Γ σ) :
    (SrcFormula.eq t u).toWithTypePreds = .eq t.toWithTypePreds u.toWithTypePreds := rfl

@[simp] lemma SrcFormula.toWithTypePreds_rel (r : L.Rel)
    (args : SrcTermTuple L Γ (L.relArity r)) :
    (SrcFormula.rel r args).toWithTypePreds = .rel (.inl r) args.toWithTypePreds := rfl

@[simp] lemma SrcFormula.toWithTypePreds_and (φ ψ : SrcFormula L Γ) :
    (φ.and ψ).toWithTypePreds = φ.toWithTypePreds.and ψ.toWithTypePreds := rfl

@[simp] lemma SrcFormula.toWithTypePreds_imp (φ ψ : SrcFormula L Γ) :
    (φ.imp ψ).toWithTypePreds = φ.toWithTypePreds.imp ψ.toWithTypePreds := rfl

@[simp] lemma SrcFormula.toWithTypePreds_all (σ : FiniteType L.Ground)
    (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.all σ φ).toWithTypePreds = .all σ φ.toWithTypePreds := rfl

@[simp] lemma SrcFormula.toWithTypePreds_ex (σ : FiniteType L.Ground)
    (φ : SrcFormula L (σ :: Γ)) :
    (SrcFormula.ex σ φ).toWithTypePreds = .ex σ φ.toWithTypePreds := rfl

@[simp] theorem SrcFormula.isQuantifierFree_toWithTypePreds (φ : SrcFormula L Γ) :
    φ.toWithTypePreds.IsQuantifierFree ↔ φ.IsQuantifierFree := by
  induction φ with
  | bot | eq _ _ | rel _ _ | all _ _ _ | ex _ _ _ => simp [IsQuantifierFree]
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]

@[simp] theorem SrcFormula.toWithTypePreds_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    (φ.rename ρ).toWithTypePreds =
      SrcFormula.rename (L := L.withTypePreds) ρ φ.toWithTypePreds := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq _ _ | rel _ _ => simp [SrcFormula.rename]
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [SrcFormula.rename, ihφ, ihψ]
  | all _ _ ih | ex _ _ ih => simp [SrcFormula.rename, ih]

@[simp] theorem SrcFormula.toWithTypePreds_weaken (φ : SrcFormula L Γ) :
    (φ.weaken (σ := σ)).toWithTypePreds =
      SrcFormula.weaken (L := L.withTypePreds) (σ := σ) φ.toWithTypePreds :=
  toWithTypePreds_rename SrcRen.shift φ

@[simp] theorem SrcFormula.toWithTypePreds_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    (φ.subst θ).toWithTypePreds =
      SrcFormula.subst (L := L.withTypePreds) (SrcSubst.toWithTypePreds θ) φ.toWithTypePreds := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq _ _ | rel _ _ => simp [SrcFormula.subst]
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [SrcFormula.subst, ihφ, ihψ]
  | all σ _ ih | ex σ _ ih =>
    simp only [SrcFormula.subst, SrcFormula.toWithTypePreds, ih]
    congr 2
    funext _ v
    exact SrcSubst.toWithTypePreds_lift (σ := σ) θ v

@[simp] theorem SrcFormula.toWithTypePreds_subst0 (φ : SrcFormula L (σ :: Γ))
    (t : SrcTerm L Γ σ) :
    (φ.subst0 t).toWithTypePreds =
      SrcFormula.subst0 (L := L.withTypePreds) φ.toWithTypePreds t.toWithTypePreds := by
  rw [subst0_def, subst0_def, toWithTypePreds_subst]
  congr 1
  funext _ v
  exact SrcSubst.toWithTypePreds_single t v

/-- The unary type-informative atomic formula $I_\sigma(t)$ in `L.withTypePreds`. -/
def SrcFormula.typePred (σ : FiniteType L.Ground) (t : SrcTerm L.withTypePreds Γ σ) :
    SrcFormula L.withTypePreds Γ :=
  .rel (.inr σ) (.cons t .nil)

lemma SrcFormula.typePred_def (σ : FiniteType L.Ground) (t : SrcTerm L.withTypePreds Γ σ) :
    SrcFormula.typePred σ t = .rel (.inr σ) (.cons t .nil) := rfl

@[simp] lemma SrcFormula.isQuantifierFree_typePred (σ : FiniteType L.Ground)
    (t : SrcTerm L.withTypePreds Γ σ) : (SrcFormula.typePred σ t).IsQuantifierFree := trivial

@[simp] lemma SrcFormula.rename_typePred (ρ : SrcRen Γ Δ) (σ : FiniteType L.Ground)
    (t : SrcTerm L.withTypePreds Γ σ) :
    SrcFormula.rename (L := L.withTypePreds) ρ (SrcFormula.typePred σ t) =
      SrcFormula.typePred σ (SrcTerm.rename (L := L.withTypePreds) ρ t) := rfl

@[simp] lemma SrcFormula.weaken_typePred (σ : FiniteType L.Ground)
    (t : SrcTerm L.withTypePreds Γ σ) :
    SrcFormula.weaken (L := L.withTypePreds) (σ := τ) (SrcFormula.typePred σ t) =
      SrcFormula.typePred σ (SrcTerm.weaken (L := L.withTypePreds) (σ := τ) t) := rfl

@[simp] lemma SrcFormula.subst_typePred (θ : SrcSubst L.withTypePreds Γ Δ)
    (σ : FiniteType L.Ground) (t : SrcTerm L.withTypePreds Γ σ) :
    SrcFormula.subst (L := L.withTypePreds) θ (SrcFormula.typePred σ t) =
      SrcFormula.typePred σ (SrcTerm.subst (L := L.withTypePreds) θ t) := rfl

@[simp] lemma SrcFormula.subst0_typePred (σ : FiniteType L.Ground)
    (u : SrcTerm L.withTypePreds (τ :: Γ) σ) (t : SrcTerm L.withTypePreds Γ τ) :
    SrcFormula.subst0 (L := L.withTypePreds) (SrcFormula.typePred σ u) t =
      SrcFormula.typePred σ (SrcTerm.subst0 (L := L.withTypePreds) u t) := rfl

/-- The list `[I_{σ_0}(v_0), ..., I_{σ_{k-1}}(v_{k-1})]` asserting the type-informative
predicate for every free variable in the context `Δ`. -/
def SrcFormula.typePredCtx : (Δ : List (FiniteType L.Ground)) →
    List (SrcFormula L.withTypePreds Δ)
  | [] => []
  | σ :: Δ =>
    SrcFormula.typePred σ (.var .here) ::
      (typePredCtx Δ).map (SrcFormula.weaken (L := L.withTypePreds))

@[simp] lemma SrcFormula.typePredCtx_nil :
    (SrcFormula.typePredCtx [] : List (SrcFormula L.withTypePreds [])) = [] := rfl

@[simp] lemma SrcFormula.typePredCtx_cons (σ : FiniteType L.Ground)
    (Δ : List (FiniteType L.Ground)) :
    (SrcFormula.typePredCtx (σ :: Δ) : List (SrcFormula L.withTypePreds (σ :: Δ))) =
      SrcFormula.typePred σ (.var .here) ::
        (SrcFormula.typePredCtx Δ).map (SrcFormula.weaken (L := L.withTypePreds)) := rfl

end WithTypePreds

end FunctionalInterpretation
