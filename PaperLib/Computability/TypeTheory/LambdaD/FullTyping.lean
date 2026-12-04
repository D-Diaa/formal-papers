/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.EnvAlpha

import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Notation

/-!
# Full $\lambda D$ Dependent Typing, Legal Contexts, and Legal Environments

This module defines the full dependent type system $\lambda D$ (`FullDeriv`, exposed via
`FullDerivable`, `IsLegalCtx`, and `IsLegalEnv`) — extending
`PaperLib.Computability.TypeTheory.LambdaD.Syntax` with full dependent $\Pi$-elimination (`appl`:
$\Delta; \Gamma \vdash M\,N : B[x := N]$), $\beta\delta\alpha$-conversion (`conv`), arity- and
type-checked parameterized descriptive and primitive constant instantiation (`defInst`, `primInst`),
and $\alpha$-conversion (`alpha`) — together with legal environments (`IsLegalEnv` in the sense of
Nederpelt and Geuvers, *Type Theory and Formal Proof*, Definition 10.4), prefix-closed parameter
invariants (`ParamsPrefixClosed`, `Def.ParamsPrefixClosed`, `CtxFreeVarsInSuffix`), free-variable
containment, and inversion lemmas. All declarations live in `namespace PaperLib.LambdaD` and are
proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.LambdaD.JudgKind`, `PaperLib.LambdaD.FullDeriv`, `PaperLib.LambdaD.FullDerivable`,
  `PaperLib.LambdaD.IsLegalCtx`, `PaperLib.LambdaD.IsLegalEnv`: unified inductive judgement system
  for full $\lambda D$ typing $\Delta; \Gamma \vdash_{\lambda D} M : A$, legal contexts, and legal
  environments (`[NedGeu]` Def. 10.4), with full constructor wrappers (`FullDerivable.sort`,
  `FullDerivable.var`, `FullDerivable.form`, `FullDerivable.abst`, `FullDerivable.appl`,
  `FullDerivable.conv`, `FullDerivable.defInst`, `FullDerivable.primInst`, `FullDerivable.alpha`,
  `IsLegalCtx.nil`, `IsLegalCtx.cons`, `IsLegalEnv.nil`, `IsLegalEnv.cons_desc`,
  `IsLegalEnv.cons_prim`).
- `PaperLib.LambdaD.ParamsPrefixClosed`, `PaperLib.LambdaD.Def.ParamsPrefixClosed`,
  `PaperLib.LambdaD.CtxFreeVarsInSuffix`: prefix closure of parameter lists and suffix closure of
  declaration contexts.
- `PaperLib.LambdaD.FullDerivable.isLegalCtx`, `PaperLib.LambdaD.IsLegalCtx.isLegalEnv`,
  `PaperLib.LambdaD.IsLegalCtx.nodup`, `PaperLib.LambdaD.IsLegalEnv.const_nodup`,
  `PaperLib.LambdaD.FullDerivable.freeVars_subset`, `PaperLib.LambdaD.IsLegalCtx.freeVars_suffix`,
  `PaperLib.LambdaD.IsLegalCtx.freeVars_subset`, `PaperLib.LambdaD.IsLegalEnv.isClosedParams`,
  `PaperLib.LambdaD.IsLegalEnv.paramsPrefixClosed`: core legality, freshness, and free-variable
  containment invariants.
- `PaperLib.LambdaD.IsLegalCtx.cons_inv`, `PaperLib.LambdaD.IsLegalCtx.drop`,
  `PaperLib.LambdaD.IsLegalEnv.desc_inv`, `PaperLib.LambdaD.IsLegalEnv.prim_inv`,
  `PaperLib.LambdaD.IsLegalEnv.tail`: structural inversion lemmas for legal contexts and legal
  environments.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
  Elsevier, 2006, ISBN 978-0-444-52077-7, Zbl 1183.03004.
-/

public section

namespace PaperLib.LambdaD

section FullTypingAndLegality

/-- Judgement tag indexing the unified full $\lambda D$ derivation relation (`FullDeriv`):
typing statements `term Δ Γ M A`, context legality `ctx Δ Γ`, and environment legality `env Δ`.
Environments `Δ` and contexts `Γ` are stored newest-first (`d :: Δ`, `⟨x, A⟩ :: Γ`), while
definition parameter lists `params` are stored outermost-first (`[x₁ : A₁, ..., xₙ : Aₙ]`). -/
inductive JudgKind : Type
  /-- Typing judgement $\Delta; \Gamma \vdash M : A$. -/
  | term : List Def → List Decl → Expr → Expr → JudgKind
  /-- Context legality judgement $\Delta; \Gamma \vdash \mathrm{ok}$. -/
  | ctx : List Def → List Decl → JudgKind
  /-- Environment legality judgement $\Delta \vdash \mathrm{ok}$. -/
  | env : List Def → JudgKind
  deriving Repr, Inhabited

/-- Unified inductive derivation relation for full $\lambda D$ typing judgements, legal contexts,
and legal environments (`[NedGeu]` Def. 10.4). -/
inductive FullDeriv : JudgKind → Prop
  /-- Sort rule: $*$ has kind $\square$ in any legal context. -/
  | sort {Δ : List Def} {Γ : List Decl} :
      FullDeriv (.ctx Δ Γ) → FullDeriv (.term Δ Γ .star .box)
  /-- Variable lookup rule in a legal context. -/
  | var {Δ : List Def} {Γ : List Decl} {x : ℕ} {A : Expr} :
      FullDeriv (.ctx Δ Γ) → ⟨x, A⟩ ∈ Γ → FullDeriv (.term Δ Γ (.var x) A)
  /-- Dependent product formation rule across all sort pairs $(s_1, s_2)$. -/
  | form {Δ : List Def} {Γ : List Decl} {x : ℕ} {A B s₁ s₂ : Expr} :
      IsSort s₁ → IsSort s₂ →
      FullDeriv (.term Δ Γ A s₁) →
      FullDeriv (.term Δ (⟨x, A⟩ :: Γ) B s₂) →
      FullDeriv (.term Δ Γ (.pi x A B) s₂)
  /-- $\lambda$-abstraction rule across all sort pairs $(s_1, s_2)$. -/
  | abst {Δ : List Def} {Γ : List Decl} {x : ℕ} {A M B s₁ s₂ : Expr} :
      IsSort s₁ → IsSort s₂ →
      FullDeriv (.term Δ Γ A s₁) →
      FullDeriv (.term Δ (⟨x, A⟩ :: Γ) B s₂) →
      FullDeriv (.term Δ (⟨x, A⟩ :: Γ) M B) →
      FullDeriv (.term Δ Γ (.lam x A M) (.pi x A B))
  /-- Full dependent $\Pi$-elimination rule yielding $M\,N : B[x := N]$. -/
  | appl {Δ : List Def} {Γ : List Decl} {x : ℕ} {M N A B : Expr} :
      FullDeriv (.term Δ Γ M (.pi x A B)) →
      FullDeriv (.term Δ Γ N A) →
      FullDeriv (.term Δ Γ (.app M N) (subst x N B))
  /-- Type conversion rule modulo $\beta\delta\alpha$-convertibility. -/
  | conv {Δ : List Def} {Γ : List Decl} {M A B s : Expr} :
      IsSort s →
      FullDeriv (.term Δ Γ M A) →
      FullDeriv (.term Δ Γ B s) →
      BetaDeltaConv Δ A B →
      FullDeriv (.term Δ Γ M B)
  /-- Instantiation of a descriptive definition with sequentially type-checked arguments. -/
  | defInst {Δ : List Def} {Γ : List Decl} {d : DescriptiveDef} {args : List Expr} :
      FullDeriv (.ctx Δ Γ) →
      Def.descriptive d ∈ Δ →
      ∀ (hlen : d.params.length = args.length),
      (∀ i : Fin d.params.length,
        FullDeriv (.term Δ Γ (args[i]'(hlen ▸ i.isLt))
          (substEnv ((d.params.take i).map Decl.var |>.zip (args.take i)) (d.params[i].ty)))) →
      FullDeriv (.term Δ Γ (.constApp d.const args)
        (substEnv ((d.params.map Decl.var).zip args) d.ty))
  /-- Instantiation of a primitive definition with sequentially type-checked arguments. -/
  | primInst {Δ : List Def} {Γ : List Decl} {p : PrimitiveDef} {args : List Expr} :
      FullDeriv (.ctx Δ Γ) →
      Def.primitive p ∈ Δ →
      ∀ (hlen : p.params.length = args.length),
      (∀ i : Fin p.params.length,
        FullDeriv (.term Δ Γ (args[i]'(hlen ▸ i.isLt))
          (substEnv ((p.params.take i).map Decl.var |>.zip (args.take i)) (p.params[i].ty)))) →
      FullDeriv (.term Δ Γ (.constApp p.const args)
        (substEnv ((p.params.map Decl.var).zip args) p.ty))
  /-- Explicit $\alpha$-equivalence rule on subject and type. -/
  | alpha {Δ : List Def} {Γ : List Decl} {M₁ M₂ A₁ A₂ : Expr} :
      FullDeriv (.term Δ Γ M₁ A₁) →
      AlphaEq M₁ M₂ →
      AlphaEq A₁ A₂ →
      FullDeriv (.term Δ Γ M₂ A₂)
  /-- Empty context rule over any legal environment. -/
  | ctxNil {Δ : List Def} :
      FullDeriv (.env Δ) → FullDeriv (.ctx Δ [])
  /-- Fresh well-sorted declaration extension of a context. -/
  | ctxCons {Δ : List Def} {Γ : List Decl} {x : ℕ} {A s : Expr} :
      IsSort s →
      FullDeriv (.term Δ Γ A s) →
      x ∉ Γ.map Decl.var →
      FullDeriv (.ctx Δ (⟨x, A⟩ :: Γ))
  /-- Empty environment rule. -/
  | envNil :
      FullDeriv (.env [])
  /-- Descriptive definition extension of a legal environment with fresh constant identifier. -/
  | envDesc {Δ : List Def} {d : DescriptiveDef} :
      FullDeriv (.env Δ) →
      d.const ∉ Δ.map Def.const →
      FullDeriv (.ctx Δ d.params.reverse) →
      FullDeriv (.term Δ d.params.reverse d.definiens d.ty) →
      FullDeriv (.env (.descriptive d :: Δ))
  /-- Primitive definition extension of a legal environment with fresh constant identifier. -/
  | envPrim {Δ : List Def} {p : PrimitiveDef} {s : Expr} :
      FullDeriv (.env Δ) →
      p.const ∉ Δ.map Def.const →
      FullDeriv (.ctx Δ p.params.reverse) →
      IsSort s →
      FullDeriv (.term Δ p.params.reverse p.ty s) →
      FullDeriv (.env (.primitive p :: Δ))

/-- Full $\lambda D$ derivability judgement $\Delta; \Gamma \vdash_{\lambda D} M : A$. -/
@[expose]
def FullDerivable (Δ : List Def) (Γ : List Decl) (M A : Expr) : Prop :=
  FullDeriv (.term Δ Γ M A)

/-- Definitional unfolding of `PaperLib.LambdaD.FullDerivable`. -/
lemma fullDerivable_def (Δ : List Def) (Γ : List Decl) (M A : Expr) :
    FullDerivable Δ Γ M A = FullDeriv (.term Δ Γ M A) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.FullDerivable`. -/
@[simp, grind =]
lemma fullDerivable_iff {Δ : List Def} {Γ : List Decl} {M A : Expr} :
    FullDerivable Δ Γ M A ↔ FullDeriv (.term Δ Γ M A) := Iff.rfl

/-- Legal context relation in full $\lambda D$: every declared variable is fresh for its suffix
and has a well-sorted type in a legal environment. -/
@[expose]
def IsLegalCtx (Δ : List Def) (Γ : List Decl) : Prop :=
  FullDeriv (.ctx Δ Γ)

/-- Definitional unfolding of `PaperLib.LambdaD.IsLegalCtx`. -/
lemma isLegalCtx_def (Δ : List Def) (Γ : List Decl) :
    IsLegalCtx Δ Γ = FullDeriv (.ctx Δ Γ) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.IsLegalCtx`. -/
@[simp, grind =]
lemma isLegalCtx_iff {Δ : List Def} {Γ : List Decl} :
    IsLegalCtx Δ Γ ↔ FullDeriv (.ctx Δ Γ) := Iff.rfl

/-- Legal environment relation in full $\lambda D$ (`[NedGeu]` Def. 10.4). -/
@[expose]
def IsLegalEnv (Δ : List Def) : Prop :=
  FullDeriv (.env Δ)

/-- Definitional unfolding of `PaperLib.LambdaD.IsLegalEnv`. -/
lemma isLegalEnv_def (Δ : List Def) :
    IsLegalEnv Δ = FullDeriv (.env Δ) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.IsLegalEnv`. -/
@[simp, grind =]
lemma isLegalEnv_iff {Δ : List Def} :
    IsLegalEnv Δ ↔ FullDeriv (.env Δ) := Iff.rfl

/-- A parameter declaration list is prefix-closed when every free variable of the $i$-th
parameter type belongs to the preceding $i$ parameter variable names. -/
@[expose]
def ParamsPrefixClosed (params : List Decl) : Prop :=
  ∀ (i : ℕ) (hi : i < params.length),
    ∀ z ∈ (params[i]'hi).ty.freeVars, z ∈ (params.take i).map Decl.var

/-- Definitional unfolding of `PaperLib.LambdaD.ParamsPrefixClosed`. -/
lemma paramsPrefixClosed_def (params : List Decl) :
    ParamsPrefixClosed params =
      ∀ (i : ℕ) (hi : i < params.length),
        ∀ z ∈ (params[i]'hi).ty.freeVars, z ∈ (params.take i).map Decl.var := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.ParamsPrefixClosed`. -/
lemma paramsPrefixClosed_iff {params : List Decl} :
    ParamsPrefixClosed params ↔
      ∀ (i : ℕ) (hi : i < params.length),
        ∀ z ∈ (params[i]'hi).ty.freeVars, z ∈ (params.take i).map Decl.var := Iff.rfl

/-- Parameter-prefix closure for an arbitrary definition entry. -/
@[expose]
def Def.ParamsPrefixClosed : Def → Prop
  | .descriptive d => LambdaD.ParamsPrefixClosed d.params
  | .primitive p => LambdaD.ParamsPrefixClosed p.params

/-- Parameter-prefix closure for a descriptive definition entry. -/
@[simp, grind =]
lemma Def.paramsPrefixClosed_descriptive (d : DescriptiveDef) :
    (Def.descriptive d).ParamsPrefixClosed ↔ LambdaD.ParamsPrefixClosed d.params := Iff.rfl

/-- Parameter-prefix closure for a primitive definition entry. -/
@[simp, grind =]
lemma Def.paramsPrefixClosed_primitive (p : PrimitiveDef) :
    (Def.primitive p).ParamsPrefixClosed ↔ LambdaD.ParamsPrefixClosed p.params := Iff.rfl

/-- A newest-first context has suffix-closed free variables when every declaration's free type
variables appear among the declarations strictly following it. -/
@[expose]
def CtxFreeVarsInSuffix (Γ : List Decl) : Prop :=
  ∀ (k : ℕ) (hk : k < Γ.length),
    ∀ z ∈ (Γ[k]'hk).ty.freeVars, z ∈ (Γ.drop (k + 1)).map Decl.var

/-- Definitional unfolding of `PaperLib.LambdaD.CtxFreeVarsInSuffix`. -/
lemma ctxFreeVarsInSuffix_def (Γ : List Decl) :
    CtxFreeVarsInSuffix Γ =
      ∀ (k : ℕ) (hk : k < Γ.length),
        ∀ z ∈ (Γ[k]'hk).ty.freeVars, z ∈ (Γ.drop (k + 1)).map Decl.var := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.CtxFreeVarsInSuffix`. -/
lemma ctxFreeVarsInSuffix_iff {Γ : List Decl} :
    CtxFreeVarsInSuffix Γ ↔
      ∀ (k : ℕ) (hk : k < Γ.length),
        ∀ z ∈ (Γ[k]'hk).ty.freeVars, z ∈ (Γ.drop (k + 1)).map Decl.var := Iff.rfl

namespace FullDerivable

/-- Sort rule for `FullDerivable`: `* : □` in any legal context. -/
lemma sort {Δ : List Def} {Γ : List Decl} (h : IsLegalCtx Δ Γ) : FullDerivable Δ Γ .star .box :=
  FullDeriv.sort h

/-- Variable lookup rule for `FullDerivable`. -/
lemma var {Δ : List Def} {Γ : List Decl} {x : ℕ} {A : Expr}
    (hctx : IsLegalCtx Δ Γ) (hmem : ⟨x, A⟩ ∈ Γ) : FullDerivable Δ Γ (.var x) A :=
  FullDeriv.var hctx hmem

/-- Dependent product formation rule for `FullDerivable`. -/
lemma form {Δ : List Def} {Γ : List Decl} {x : ℕ} {A B s₁ s₂ : Expr}
    (hs₁ : IsSort s₁) (hs₂ : IsSort s₂)
    (hA : FullDerivable Δ Γ A s₁) (hB : FullDerivable Δ (⟨x, A⟩ :: Γ) B s₂) :
    FullDerivable Δ Γ (.pi x A B) s₂ :=
  FullDeriv.form hs₁ hs₂ hA hB

/-- $\lambda$-abstraction rule for `FullDerivable`. -/
lemma abst {Δ : List Def} {Γ : List Decl} {x : ℕ} {A M B s₁ s₂ : Expr}
    (hs₁ : IsSort s₁) (hs₂ : IsSort s₂)
    (hA : FullDerivable Δ Γ A s₁) (hB : FullDerivable Δ (⟨x, A⟩ :: Γ) B s₂)
    (hM : FullDerivable Δ (⟨x, A⟩ :: Γ) M B) :
    FullDerivable Δ Γ (.lam x A M) (.pi x A B) :=
  FullDeriv.abst hs₁ hs₂ hA hB hM

/-- Full dependent $\Pi$-elimination rule for `FullDerivable`. -/
lemma appl {Δ : List Def} {Γ : List Decl} {x : ℕ} {M N A B : Expr}
    (hM : FullDerivable Δ Γ M (.pi x A B)) (hN : FullDerivable Δ Γ N A) :
    FullDerivable Δ Γ (.app M N) (subst x N B) :=
  FullDeriv.appl hM hN

/-- $\beta\delta\alpha$-conversion rule for `FullDerivable`. -/
lemma conv {Δ : List Def} {Γ : List Decl} {M A B s : Expr}
    (hs : IsSort s) (hM : FullDerivable Δ Γ M A) (hB : FullDerivable Δ Γ B s)
    (hconv : BetaDeltaConv Δ A B) : FullDerivable Δ Γ M B :=
  FullDeriv.conv hs hM hB hconv

/-- Descriptive constant instantiation rule for `FullDerivable`. -/
lemma defInst {Δ : List Def} {Γ : List Decl} {d : DescriptiveDef} {args : List Expr}
    (hctx : IsLegalCtx Δ Γ) (hmem : Def.descriptive d ∈ Δ)
    (hlen : d.params.length = args.length)
    (hargs : ∀ i : Fin d.params.length,
      FullDerivable Δ Γ (args[i]'(hlen ▸ i.isLt))
        (substEnv ((d.params.take i).map Decl.var |>.zip (args.take i)) (d.params[i].ty))) :
    FullDerivable Δ Γ (.constApp d.const args)
      (substEnv ((d.params.map Decl.var).zip args) d.ty) :=
  FullDeriv.defInst hctx hmem hlen hargs

/-- Primitive constant instantiation rule for `FullDerivable`. -/
lemma primInst {Δ : List Def} {Γ : List Decl} {p : PrimitiveDef} {args : List Expr}
    (hctx : IsLegalCtx Δ Γ) (hmem : Def.primitive p ∈ Δ)
    (hlen : p.params.length = args.length)
    (hargs : ∀ i : Fin p.params.length,
      FullDerivable Δ Γ (args[i]'(hlen ▸ i.isLt))
        (substEnv ((p.params.take i).map Decl.var |>.zip (args.take i)) (p.params[i].ty))) :
    FullDerivable Δ Γ (.constApp p.const args)
      (substEnv ((p.params.map Decl.var).zip args) p.ty) :=
  FullDeriv.primInst hctx hmem hlen hargs

/-- Explicit $\alpha$-equivalence rule for `FullDerivable`. -/
lemma alpha {Δ : List Def} {Γ : List Decl} {M₁ M₂ A₁ A₂ : Expr}
    (h : FullDerivable Δ Γ M₁ A₁) (hM : AlphaEq M₁ M₂) (hA : AlphaEq A₁ A₂) :
    FullDerivable Δ Γ M₂ A₂ :=
  FullDeriv.alpha h hM hA

end FullDerivable

namespace IsLegalCtx

/-- Empty context constructor over a legal environment. -/
lemma nil {Δ : List Def} (h : IsLegalEnv Δ) : IsLegalCtx Δ [] :=
  FullDeriv.ctxNil h

/-- Context extension constructor with a fresh well-sorted declaration. -/
lemma cons {Δ : List Def} {Γ : List Decl} {x : ℕ} {A s : Expr}
    (hs : IsSort s) (hA : FullDerivable Δ Γ A s) (hfresh : x ∉ Γ.map Decl.var) :
    IsLegalCtx Δ (⟨x, A⟩ :: Γ) :=
  FullDeriv.ctxCons hs hA hfresh

end IsLegalCtx

namespace IsLegalEnv

/-- Empty environment constructor. -/
lemma nil : IsLegalEnv [] :=
  FullDeriv.envNil

/-- Descriptive definition extension constructor for legal environments. -/
lemma cons_desc {Δ : List Def} {d : DescriptiveDef}
    (hΔ : IsLegalEnv Δ) (hfresh : d.const ∉ Δ.map Def.const)
    (hctx : IsLegalCtx Δ d.params.reverse)
    (hbody : FullDerivable Δ d.params.reverse d.definiens d.ty) :
    IsLegalEnv (.descriptive d :: Δ) :=
  FullDeriv.envDesc hΔ hfresh hctx hbody

/-- Primitive definition extension constructor for legal environments. -/
lemma cons_prim {Δ : List Def} {p : PrimitiveDef} {s : Expr}
    (hΔ : IsLegalEnv Δ) (hfresh : p.const ∉ Δ.map Def.const)
    (hctx : IsLegalCtx Δ p.params.reverse) (hs : IsSort s)
    (hty : FullDerivable Δ p.params.reverse p.ty s) :
    IsLegalEnv (.primitive p :: Δ) :=
  FullDeriv.envPrim hΔ hfresh hctx hs hty

end IsLegalEnv

section LegalityAndInvariants

private lemma isLegalCtx_of_fullDeriv {k : JudgKind} (h : FullDeriv k) :
    match k with
    | .term Δ Γ _ _ => IsLegalCtx Δ Γ
    | .ctx Δ Γ => IsLegalCtx Δ Γ
    | .env Δ => IsLegalEnv Δ := by
  induction h with
  | sort hctx => exact hctx
  | var hctx _ => exact hctx
  | form _ _ _ _ ihA _ => exact ihA
  | abst _ _ _ _ _ ihA _ _ => exact ihA
  | appl _ _ ihM _ => exact ihM
  | conv _ _ _ _ ihM _ => exact ihM
  | defInst hctx _ _ _ => exact hctx
  | primInst hctx _ _ _ => exact hctx
  | alpha _ _ _ ih => exact ih
  | ctxNil henv => exact .nil henv
  | @ctxCons Δ Γ x A s hs hA hfresh _ => exact .cons hs hA hfresh
  | envNil => exact .nil
  | envDesc _ hc hctx hbody ih _ _ => exact .cons_desc ih hc hctx hbody
  | envPrim _ hc hctx hs hty ih _ _ => exact .cons_prim ih hc hctx hs hty

/-- Every derivable judgement in `FullDerivable` has a legal context. -/
theorem FullDerivable.isLegalCtx {Δ : List Def} {Γ : List Decl} {M A : Expr}
    (h : FullDerivable Δ Γ M A) : IsLegalCtx Δ Γ :=
  isLegalCtx_of_fullDeriv h

private lemma isLegalEnv_of_fullDeriv {k : JudgKind} (h : FullDeriv k) :
    match k with
    | .term Δ _ _ _ => IsLegalEnv Δ
    | .ctx Δ _ => IsLegalEnv Δ
    | .env Δ => IsLegalEnv Δ := by
  induction h with
  | sort _ ih => exact ih
  | var _ _ ih => exact ih
  | form _ _ _ _ ihA _ => exact ihA
  | abst _ _ _ _ _ ihA _ _ => exact ihA
  | appl _ _ ihM _ => exact ihM
  | conv _ _ _ _ ihM _ => exact ihM
  | defInst _ _ _ _ ih _ => exact ih
  | primInst _ _ _ _ ih _ => exact ih
  | alpha _ _ _ ih => exact ih
  | ctxNil _ ih => exact ih
  | ctxCons _ _ _ ih => exact ih
  | envNil => exact .nil
  | envDesc hΔ hc hctx hbody _ _ _ => exact .cons_desc hΔ hc hctx hbody
  | envPrim hΔ hc hctx hs hty _ _ _ => exact .cons_prim hΔ hc hctx hs hty

/-- Every legal context has a legal underlying environment. -/
theorem IsLegalCtx.isLegalEnv {Δ : List Def} {Γ : List Decl} (h : IsLegalCtx Δ Γ) :
    IsLegalEnv Δ :=
  isLegalEnv_of_fullDeriv h

private lemma nodup_ctx_const_of_fullDeriv {k : JudgKind} (h : FullDeriv k) :
    match k with
    | .term _ Γ _ _ => (Γ.map Decl.var).Nodup
    | .ctx _ Γ => (Γ.map Decl.var).Nodup
    | .env Δ => (Δ.map Def.const).Nodup := by
  induction h with
  | sort _ ih => exact ih
  | var _ _ ih => exact ih
  | form _ _ _ _ ihA _ => exact ihA
  | abst _ _ _ _ _ ihA _ _ => exact ihA
  | appl _ _ ihM _ => exact ihM
  | conv _ _ _ _ ihM _ => exact ihM
  | defInst _ _ _ _ ih _ => exact ih
  | primInst _ _ _ _ ih _ => exact ih
  | alpha _ _ _ ih => exact ih
  | ctxNil _ => simp
  | ctxCons _ _ hfresh ih => exact List.nodup_cons.mpr ⟨hfresh, ih⟩
  | envNil => simp
  | envDesc _ hc _ _ ih _ _ =>
    simpa only [List.map_cons, Def.const_descriptive] using List.nodup_cons.mpr ⟨hc, ih⟩
  | envPrim _ hc _ _ _ ih _ _ =>
    simpa only [List.map_cons, Def.const_primitive] using List.nodup_cons.mpr ⟨hc, ih⟩

/-- Every legal context has duplicate-free variable names. -/
theorem IsLegalCtx.nodup {Δ : List Def} {Γ : List Decl} (h : IsLegalCtx Δ Γ) :
    (Γ.map Decl.var).Nodup :=
  nodup_ctx_const_of_fullDeriv h

/-- Every legal environment has duplicate-free constant identifiers. -/
theorem IsLegalEnv.const_nodup {Δ : List Def} (h : IsLegalEnv Δ) :
    (Δ.map Def.const).Nodup :=
  nodup_ctx_const_of_fullDeriv h

private lemma freeVars_substEnv_zip_subset {L : List ℕ} {xs : List ℕ} {args : List Expr}
    (hlen : xs.length = args.length)
    (hargs : ∀ j (hj : j < args.length), ∀ z ∈ (args[j]'hj).freeVars, z ∈ L)
    (e : Expr) (he : ∀ z ∈ e.freeVars, z ∈ xs) :
    ∀ z ∈ (substEnv (xs.zip args) e).freeVars, z ∈ L := by
  intro z hz
  change (substEnv _ e).FreeVar z at hz
  rw [freeVar_substEnv_iff] at hz
  rcases hz with ⟨x, hx, hxz⟩
  cases hlook : (xs.zip args).lookup x with
  | none =>
    exfalso
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (he x hx)
    rw [← hj_eq] at hlook
    have hmem : (xs[j]'hj, args[j]'(hlen ▸ hj)) ∈ xs.zip args := by
      have hm := List.getElem_mem (n := j) (l := xs.zip args) (by simp [← hlen, hj])
      simpa [List.getElem_zip] using hm
    clear he hx hargs hj_eq hxz
    generalize xs.zip args = σ at hlook hmem
    induction σ with
    | nil => cases hmem
    | cons p ps ih =>
      rcases p with ⟨k, v⟩
      simp only [List.mem_cons] at hmem
      simp only [List.lookup_cons] at hlook
      split at hlook
      · cases hlook
      · rename_i hne
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        rcases hmem with hhead | htail
        · exact hne (congrArg Prod.fst hhead)
        · exact ih hlook htail
  | some v =>
    have hmem : (x, v) ∈ xs.zip args := by
      clear he hx hargs hlen hxz
      generalize xs.zip args = σ at hlook ⊢
      induction σ with
      | nil => cases hlook
      | cons p ps ih =>
        rcases p with ⟨k, w⟩
        simp only [List.lookup_cons] at hlook
        split at hlook
        · rename_i heq; simp only [beq_iff_eq] at heq; cases hlook; subst heq
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hlook)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
    simp only [List.length_zip, hlen, Nat.min_self] at hj_lt
    simp only [List.getElem_zip] at hj_eq
    have hv_eq : v = args[j]'hj_lt := (congrArg Prod.snd hj_eq).symm
    subst hv_eq
    simp only [substLookup_def, hlook, Option.getD_some, Expr.freeVar_iff] at hxz
    exact hargs j hj_lt z hxz

private lemma freeVars_subst_subset {x : ℕ} {N B : Expr} {z : ℕ}
    (hz : (subst x N B).FreeVar z) : (B.FreeVar z ∧ z ≠ x) ∨ N.FreeVar z := by
  rw [subst_def, freeVar_substEnv_iff] at hz
  rcases hz with ⟨u, hu, huz⟩
  by_cases hux : u = x
  · subst hux; rw [substLookup_cons_eq] at huz; exact Or.inr huz
  · rw [substLookup_cons_ne hux, substLookup_nil, Expr.freeVar_var_iff] at huz
    subst huz
    exact Or.inl ⟨hu, hux⟩

private lemma mem_ty_freeVars_of_ctxFreeVarsInSuffix {Γ : List Decl} (h : CtxFreeVarsInSuffix Γ)
    {d : Decl} (hd : d ∈ Γ) {z : ℕ} (hz : z ∈ d.ty.freeVars) : z ∈ Γ.map Decl.var := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have hz' := h k hk z hz
  rw [List.mem_map] at hz' ⊢
  rcases hz' with ⟨d', hd', rfl⟩
  exact ⟨d', List.mem_of_mem_drop hd', rfl⟩

private lemma fullDeriv_freeVars_aux :
    ∀ {k : JudgKind}, FullDeriv k →
      (match k with
      | .term Δ Γ M A =>
        EnvIsClosedParams Δ ∧
        (∀ d ∈ Δ, Def.ParamsPrefixClosed d) ∧
        CtxFreeVarsInSuffix Γ ∧
        (∀ z ∈ M.freeVars, z ∈ Γ.map Decl.var) ∧
        (∀ z ∈ A.freeVars, z ∈ Γ.map Decl.var)
      | .ctx Δ Γ =>
        EnvIsClosedParams Δ ∧
        (∀ d ∈ Δ, Def.ParamsPrefixClosed d) ∧
        CtxFreeVarsInSuffix Γ
      | .env Δ =>
        EnvIsClosedParams Δ ∧
        (∀ d ∈ Δ, Def.ParamsPrefixClosed d)) := by
  intro k h
  induction h with
  | sort _ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2, (fun _ hz ↦ by simp at hz), (fun _ hz ↦ by simp at hz)⟩
  | @var Δ Γ x A _ hmem ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_var, List.mem_singleton] at hz
      subst hz
      exact List.mem_map.mpr ⟨⟨z, A⟩, hmem, rfl⟩
    · exact mem_ty_freeVars_of_ctxFreeVarsInSuffix ih.2.2 hmem hz
  | @form Δ Γ x A B s₁ s₂ _ hs₂ _ _ ihA ihB =>
    refine ⟨ihA.1, ihA.2.1, ihA.2.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_pi, List.mem_append, List.mem_filter, bne_iff_ne] at hz
      rcases hz with hzA | ⟨hzB, hzx⟩
      · exact ihA.2.2.2.1 z hzA
      · have hzmem := ihB.2.2.2.1 z hzB
        simp only [List.map_cons, List.mem_cons] at hzmem
        exact hzmem.resolve_left hzx
    · rcases hs₂ with rfl | rfl <;> simp at hz
  | @abst Δ Γ x A M B s₁ s₂ _ _ _ _ _ ihA ihB ihM =>
    refine ⟨ihA.1, ihA.2.1, ihA.2.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_lam, List.mem_append, List.mem_filter, bne_iff_ne] at hz
      rcases hz with hzA | ⟨hzM, hzx⟩
      · exact ihA.2.2.2.1 z hzA
      · have hzmem := ihM.2.2.2.1 z hzM
        simp only [List.map_cons, List.mem_cons] at hzmem
        exact hzmem.resolve_left hzx
    · simp only [Expr.freeVars_pi, List.mem_append, List.mem_filter, bne_iff_ne] at hz
      rcases hz with hzA | ⟨hzB, hzx⟩
      · exact ihA.2.2.2.1 z hzA
      · have hzmem := ihB.2.2.2.1 z hzB
        simp only [List.map_cons, List.mem_cons] at hzmem
        exact hzmem.resolve_left hzx
  | @appl Δ Γ x M N A B _ _ ihM ihN =>
    refine ⟨ihM.1, ihM.2.1, ihM.2.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_app, List.mem_append] at hz
      exact hz.elim (fun h ↦ ihM.2.2.2.1 z h) (fun h ↦ ihN.2.2.2.1 z h)
    · rcases freeVars_subst_subset hz with ⟨hzB, hzx⟩ | hzN
      · have hpi := ihM.2.2.2.2 z
        simp only [Expr.freeVars_pi, List.mem_append, List.mem_filter, bne_iff_ne] at hpi
        exact hpi (Or.inr ⟨hzB, hzx⟩)
      · exact ihN.2.2.2.1 z hzN
  | conv _ _ _ _ ihM ihB =>
    exact ⟨ihM.1, ihM.2.1, ihM.2.2.1, ihM.2.2.2.1, ihB.2.2.2.1⟩
  | @defInst Δ Γ d args _ hmem hlen hargs ihctx ihargs =>
    refine ⟨ihctx.1, ihctx.2.1, ihctx.2.2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_constApp, List.mem_flatten, List.mem_map] at hz
      rcases hz with ⟨_, ⟨a, ha, rfl⟩, hza⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < d.params.length := hlen ▸ hj
      exact (ihargs ⟨j, hj'⟩).2.2.2.1 z hza
    · have hd := ihctx.1 (.descriptive d) hmem
      simp only [Def.isClosedParams_descriptive, DescriptiveDef.isClosedParams_iff] at hd
      refine freeVars_substEnv_zip_subset (xs := d.params.map Decl.var) (args := args)
        (by simp [hlen]) (fun j hj u hu ↦ ?_) d.ty hd.2.2 z hz
      exact (ihargs ⟨j, hlen ▸ hj⟩).2.2.2.1 u hu
  | @primInst Δ Γ p args _ hmem hlen hargs ihctx ihargs =>
    refine ⟨ihctx.1, ihctx.2.1, ihctx.2.2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Expr.freeVars_constApp, List.mem_flatten, List.mem_map] at hz
      rcases hz with ⟨_, ⟨a, ha, rfl⟩, hza⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < p.params.length := hlen ▸ hj
      exact (ihargs ⟨j, hj'⟩).2.2.2.1 z hza
    · have hp := ihctx.1 (.primitive p) hmem
      simp only [Def.isClosedParams_primitive, PrimitiveDef.isClosedParams_iff] at hp
      refine freeVars_substEnv_zip_subset (xs := p.params.map Decl.var) (args := args)
        (by simp [hlen]) (fun j hj u hu ↦ ?_) p.ty hp.2 z hz
      exact (ihargs ⟨j, hlen ▸ hj⟩).2.2.2.1 u hu
  | alpha _ hM hA ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact ih.2.2.2.1 z ((hM.freeVar_iff z).mpr hz)
    · exact ih.2.2.2.2 z ((hA.freeVar_iff z).mpr hz)
  | ctxNil _ ih =>
    refine ⟨ih.1, ih.2, fun _ hk ↦ by cases hk⟩
  | @ctxCons Δ Γ x A s _ _ _ ihA =>
    refine ⟨ihA.1, ihA.2.1, fun k hk z hz ↦ ?_⟩
    cases k with
    | zero => simpa using ihA.2.2.2.1 z hz
    | succ m =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      exact ihA.2.2.1 m hk z hz
  | envNil =>
    exact ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  | @envDesc Δ d hΔ _ hctx hbody ihΔ ihctx ihbody =>
    have hnd : (d.params.map Decl.var).Nodup := by
      have hnd' := IsLegalCtx.nodup hctx
      rwa [List.map_reverse, List.nodup_reverse] at hnd'
    have hdef : ∀ z ∈ d.definiens.freeVars, z ∈ d.params.map Decl.var := by
      intro z hz
      have hmem := ihbody.2.2.2.1 z hz
      rwa [List.map_reverse, List.mem_reverse] at hmem
    have hty : ∀ z ∈ d.ty.freeVars, z ∈ d.params.map Decl.var := by
      intro z hz
      have hmem := ihbody.2.2.2.2 z hz
      rwa [List.map_reverse, List.mem_reverse] at hmem
    have hpp_d : ParamsPrefixClosed d.params := by
      intro i hi z hz
      set k := d.params.length - 1 - i
      have hk : k < d.params.reverse.length := by simp [k]; omega
      have hrev_eq : d.params.reverse[k]'hk = d.params[i]'hi := by
        simp only [k, List.getElem_reverse]
        congr 1; omega
      have hz' := ihctx.2.2 k hk z (hrev_eq ▸ hz)
      have hdrop : d.params.reverse.drop (k + 1) = (d.params.take i).reverse := by
        have hidx : d.params.length - (k + 1) = i := by simp only [k]; omega
        rw [List.drop_reverse, hidx]
      rw [hdrop, List.map_reverse, List.mem_reverse] at hz'
      exact hz'
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨hnd, hdef, hty⟩
      · exact ihΔ.1 e he'
    · simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact hpp_d
      · exact ihΔ.2 e he'
  | @envPrim Δ p s hΔ _ hctx hs hty ihΔ ihctx ihty =>
    have hnd : (p.params.map Decl.var).Nodup := by
      have hnd' := IsLegalCtx.nodup hctx
      rwa [List.map_reverse, List.nodup_reverse] at hnd'
    have hty_fv : ∀ z ∈ p.ty.freeVars, z ∈ p.params.map Decl.var := by
      intro z hz
      have hmem := ihty.2.2.2.1 z hz
      rwa [List.map_reverse, List.mem_reverse] at hmem
    have hpp_p : ParamsPrefixClosed p.params := by
      intro i hi z hz
      set k := p.params.length - 1 - i
      have hk : k < p.params.reverse.length := by simp [k]; omega
      have hrev_eq : p.params.reverse[k]'hk = p.params[i]'hi := by
        simp only [k, List.getElem_reverse]
        congr 1; omega
      have hz' := ihctx.2.2 k hk z (hrev_eq ▸ hz)
      have hdrop : p.params.reverse.drop (k + 1) = (p.params.take i).reverse := by
        have hidx : p.params.length - (k + 1) = i := by simp only [k]; omega
        rw [List.drop_reverse, hidx]
      rw [hdrop, List.map_reverse, List.mem_reverse] at hz'
      exact hz'
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨hnd, hty_fv⟩
      · exact ihΔ.1 e he'
    · simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact hpp_p
      · exact ihΔ.2 e he'

/-- Every derivable judgement in `FullDerivable` has all free variables of its subject and type
contained in the active context variables. -/
theorem FullDerivable.freeVars_subset {Δ : List Def} {Γ : List Decl} {M A : Expr}
    (h : FullDerivable Δ Γ M A) :
    (∀ z ∈ M.freeVars, z ∈ Γ.map Decl.var) ∧ (∀ z ∈ A.freeVars, z ∈ Γ.map Decl.var) :=
  ⟨(fullDeriv_freeVars_aux h).2.2.2.1, (fullDeriv_freeVars_aux h).2.2.2.2⟩

/-- Every declaration in a legal context has all free variables of its type contained in the strict
suffix of the context following that declaration. -/
theorem IsLegalCtx.freeVars_suffix {Δ : List Def} {Γ : List Decl} (h : IsLegalCtx Δ Γ) :
    ∀ (k : ℕ) (hk : k < Γ.length), ∀ z ∈ (Γ[k]'hk).ty.freeVars, z ∈ (Γ.drop (k + 1)).map Decl.var :=
  (fullDeriv_freeVars_aux h).2.2

/-- Every declaration in a legal context has all free variables of its type contained in `Γ`. -/
theorem IsLegalCtx.freeVars_subset {Δ : List Def} {Γ : List Decl} (h : IsLegalCtx Δ Γ) :
    ∀ d ∈ Γ, ∀ z ∈ d.ty.freeVars, z ∈ Γ.map Decl.var := by
  intro d hd z hz
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have hz' := h.freeVars_suffix k hk z hz
  rw [List.mem_map] at hz' ⊢
  rcases hz' with ⟨d', hd', rfl⟩
  exact ⟨d', List.mem_of_mem_drop hd', rfl⟩

/-- Every legal environment satisfies parameter closure for all of its definitions. -/
theorem IsLegalEnv.isClosedParams {Δ : List Def} (h : IsLegalEnv Δ) : EnvIsClosedParams Δ :=
  (fullDeriv_freeVars_aux h).1

/-- Every entry of a legal environment has prefix-closed parameter types. -/
theorem IsLegalEnv.paramsPrefixClosed {Δ : List Def} (h : IsLegalEnv Δ) :
    ∀ d ∈ Δ, Def.ParamsPrefixClosed d :=
  (fullDeriv_freeVars_aux h).2

/-- Inversion of `IsLegalCtx` on a non-empty context `⟨x, A⟩ :: Γ`: extracts the suffix legality,
the type sort witness, and variable freshness. -/
theorem IsLegalCtx.cons_inv {Δ : List Def} {Γ : List Decl} {x : ℕ} {A : Expr}
    (h : IsLegalCtx Δ (⟨x, A⟩ :: Γ)) :
    IsLegalCtx Δ Γ ∧ (∃ s : Expr, IsSort s ∧ FullDerivable Δ Γ A s) ∧ x ∉ Γ.map Decl.var := by
  cases h with
  | ctxCons hs hA hfresh => exact ⟨FullDerivable.isLegalCtx hA, ⟨_, hs, hA⟩, hfresh⟩

/-- Dropping any leading prefix from a legal context preserves context legality. -/
theorem IsLegalCtx.drop {Δ : List Def} {Γ : List Decl} (k : ℕ) (h : IsLegalCtx Δ Γ) :
    IsLegalCtx Δ (Γ.drop k) := by
  induction k generalizing Γ with
  | zero => simpa using h
  | succ m ih =>
    cases Γ with
    | nil => simpa using h
    | cons d ds =>
      rcases d with ⟨x, A⟩
      exact ih h.cons_inv.1

/-- Inversion of `IsLegalEnv` on a descriptive definition entry. -/
theorem IsLegalEnv.desc_inv {Δ : List Def} {d : DescriptiveDef}
    (h : IsLegalEnv (.descriptive d :: Δ)) :
    IsLegalEnv Δ ∧ d.const ∉ Δ.map Def.const ∧ IsLegalCtx Δ d.params.reverse ∧
      FullDerivable Δ d.params.reverse d.definiens d.ty := by
  cases h with
  | envDesc hΔ hc hctx hbody => exact ⟨hΔ, hc, hctx, hbody⟩

/-- Inversion of `IsLegalEnv` on a primitive definition entry. -/
theorem IsLegalEnv.prim_inv {Δ : List Def} {p : PrimitiveDef}
    (h : IsLegalEnv (.primitive p :: Δ)) :
    IsLegalEnv Δ ∧ p.const ∉ Δ.map Def.const ∧ IsLegalCtx Δ p.params.reverse ∧
      ∃ s : Expr, IsSort s ∧ FullDerivable Δ p.params.reverse p.ty s := by
  cases h with
  | envPrim hΔ hc hctx hs hty => exact ⟨hΔ, hc, hctx, _, hs, hty⟩

/-- Any tail of a legal environment is a legal environment. -/
theorem IsLegalEnv.tail {Δ : List Def} {d : Def} (h : IsLegalEnv (d :: Δ)) : IsLegalEnv Δ := by
  cases d with
  | descriptive d => exact h.desc_inv.1
  | primitive p => exact h.prim_inv.1

end LegalityAndInvariants

end FullTypingAndLegality

end PaperLib.LambdaD
