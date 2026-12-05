module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.TupleCombinators
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.FiniteTypeLogic

/-!
# Uniform Functional Interpretation and Type-Informative Relativization Definitions

This module defines the core semantic framework for the uniform functional interpretation
($\mathcal{U}$-interpretation), relativization to type-informative predicates, and
type-informative functional interpretations ($\mathcal{I}$-interpretations) over multi-sorted
finite-type languages:

- `FunctionalInterpretation.BaseInterp`: base interpretations assigning positive and negative
  witnessing star-type tuples and information relations to every relation symbol of a finite-type
  language `L`, together with `BaseInterp.restrict` from `L.withTypePreds` to `L`.
- `FunctionalInterpretation.BaseInterp.posTypesF`, `FunctionalInterpretation.BaseInterp.negTypesF`,
  and `FunctionalInterpretation.BaseInterp.uInterp`: the $\mathcal{U}$-interpretation
  $\langle A \rangle^{\boldsymbol{a}}_{\boldsymbol{b}}$ of arbitrary disjunction-free formulas via
  Diller–Nahm finite-set counter-witnesses and uniform quantifier clauses, together with renaming
  and substitution invariance laws (`uInterp_rename`, `uInterp_subst`, `uInterp_subst0`).
- `FunctionalInterpretation.BaseInterp.uCtxPosTypes`,
  `FunctionalInterpretation.BaseInterp.uCtxNegTypes`,
  `FunctionalInterpretation.BaseInterp.uCtxInterp`,
  `FunctionalInterpretation.BaseInterp.IsUInterpretable`,
  `FunctionalInterpretation.BaseInterp.IsSoundBaseInterp`, and
  `FunctionalInterpretation.BaseInterp.IsUSequentWitnessed`: context witnessing, formula
  $\mathcal{U}$-interpretability, sound base interpretations, and sequent-level uniform witnessing.
- `FunctionalInterpretation.SrcFormula.relativize` and
  `FunctionalInterpretation.SrcFormula.andList`: relativization of source formulas to
  type-informative predicates $I_\sigma$, commuting with renaming and substitution and acting as
  the plain language embedding on quantifier-free formulas.
- `FunctionalInterpretation.BaseInterp.iPosTypes`, `FunctionalInterpretation.BaseInterp.iNegTypes`,
  `FunctionalInterpretation.BaseInterp.iInterp`,
  `FunctionalInterpretation.BaseInterp.IsTypeInformativeBaseInterp`,
  `FunctionalInterpretation.BaseInterp.IsIInterpretable`, and
  `FunctionalInterpretation.BaseInterp.IsISoundBaseInterp`: the type-informative
  $\mathcal{I}$-interpretation $|A|^{\boldsymbol{a}}_{\boldsymbol{b}} :=
  \langle A^{\mathcal{I}} \rangle^{\boldsymbol{a}}_{\boldsymbol{b}}$ and its soundness predicates.

## Main declarations

- `FunctionalInterpretation.BaseInterp`, `FunctionalInterpretation.BaseInterp.restrict`.
- `FunctionalInterpretation.BaseInterp.posTypesF`, `FunctionalInterpretation.BaseInterp.negTypesF`,
  `FunctionalInterpretation.BaseInterp.uInterp`,
  `FunctionalInterpretation.BaseInterp.posTypesF_rename`,
  `FunctionalInterpretation.BaseInterp.negTypesF_rename`,
  `FunctionalInterpretation.BaseInterp.posTypesF_subst`,
  `FunctionalInterpretation.BaseInterp.negTypesF_subst`,
  `FunctionalInterpretation.BaseInterp.uInterp_rename`,
  `FunctionalInterpretation.BaseInterp.uInterp_subst`,
  `FunctionalInterpretation.BaseInterp.uInterp_subst0`.
- `FunctionalInterpretation.BaseInterp.HasNoPosUWit`,
  `FunctionalInterpretation.BaseInterp.HasNoNegUWit`,
  `FunctionalInterpretation.BaseInterp.IsUWitFree`.
- `FunctionalInterpretation.BaseInterp.uCtxPosTypes`,
  `FunctionalInterpretation.BaseInterp.uCtxNegTypes`,
  `FunctionalInterpretation.BaseInterp.uCtxInterp`,
  `FunctionalInterpretation.BaseInterp.IsUInterpretable`,
  `FunctionalInterpretation.BaseInterp.IsSoundBaseInterp`,
  `FunctionalInterpretation.BaseInterp.IsUSequentWitnessed`.
- `FunctionalInterpretation.SrcFormula.andList`,
  `FunctionalInterpretation.SrcFormula.relativize`,
  `FunctionalInterpretation.SrcFormula.relativize_rename`,
  `FunctionalInterpretation.SrcFormula.relativize_subst`,
  `FunctionalInterpretation.SrcFormula.relativize_of_isQuantifierFree`.
- `FunctionalInterpretation.BaseInterp.typePosTypes`,
  `FunctionalInterpretation.BaseInterp.typeNegTypes`,
  `FunctionalInterpretation.BaseInterp.typeRel`,
  `FunctionalInterpretation.BaseInterp.TypeHasNoPosWit`,
  `FunctionalInterpretation.BaseInterp.TypeHasNoNegWit`,
  `FunctionalInterpretation.BaseInterp.TypeIsWitFree`,
  `FunctionalInterpretation.BaseInterp.iPosTypes`,
  `FunctionalInterpretation.BaseInterp.iNegTypes`,
  `FunctionalInterpretation.BaseInterp.iInterp`,
  `FunctionalInterpretation.BaseInterp.HasNoPosIWit`,
  `FunctionalInterpretation.BaseInterp.HasNoNegIWit`,
  `FunctionalInterpretation.BaseInterp.IsIWitFree`,
  `FunctionalInterpretation.BaseInterp.IsTypeInformativeBaseInterp`,
  `FunctionalInterpretation.BaseInterp.IsIInterpretable`,
  `FunctionalInterpretation.BaseInterp.IsISoundBaseInterp`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z a b c

/-! ### Base interpretations and uniform ($\mathcal{U}$-)interpretation -/

/-- A base interpretation of a multi-sorted finite-type language `L` (evaluated in a type
structure `M`) into witnessing star types over ground sorts `W` with semantic carriers `G`.
Logical equality is handled separately as a fixed witness-free identity relation. -/
structure BaseInterp (L : FiniteTypeLang.{u, v, w}) (M : TypeStructure.{u, v, w, z} L)
    (W : Type a) (G : W → Type b) : Type (max u w z a b) where
  /-- Positive witnessing star-type tuple $\boldsymbol{\tau}_R^+$ for each relation symbol. -/
  posTypes : L.Rel → List (StarType W)
  /-- Negative witnessing star-type tuple $\boldsymbol{\tau}_R^-$ for each relation symbol. -/
  negTypes : L.Rel → List (StarType W)
  /-- Information relation $\langle R(\boldsymbol{x}) \rangle^{\boldsymbol{c}}_{\boldsymbol{d}}$. -/
  relInterp : ∀ (r : L.Rel), SrcTupleVal M.carrier (L.relArity r) →
    TupleVal G (posTypes r) → TupleVal G (negTypes r) → Prop

namespace BaseInterp

section UniformCore

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- Restrict a base interpretation of `L.withTypePreds` to the underlying language `L`. -/
def restrict (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) : BaseInterp L M W G where
  posTypes r := B.posTypes (.inl r)
  negTypes r := B.negTypes (.inl r)
  relInterp r xs a d := B.relInterp (.inl r) xs a d

@[simp] lemma restrict_posTypes (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (r : L.Rel) :
    B.restrict.posTypes r = B.posTypes (.inl r) := rfl

@[simp] lemma restrict_negTypes (B : BaseInterp L.withTypePreds M.toWithTypePreds W G) (r : L.Rel) :
    B.restrict.negTypes r = B.negTypes (.inl r) := rfl

@[simp] lemma restrict_relInterp (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    (r : L.Rel) (xs : SrcTupleVal M.carrier (L.relArity r))
    (p : TupleVal G (B.posTypes (.inl r))) (q : TupleVal G (B.negTypes (.inl r))) :
    B.restrict.relInterp r xs p q = B.relInterp (.inl r) xs p q := rfl

/-- Pair `(posTypesF φ, negTypesF φ)` of positive and negative witnessing star-type tuples of a
formula under the $\mathcal{U}$-interpretation. -/
def witTypesF (B : BaseInterp L M W G) :
    {Δ : List (FiniteType L.Ground)} → SrcFormula L Δ → List (StarType W) × List (StarType W)
  | _, .bot => ([], [])
  | _, .eq _ _ => ([], [])
  | _, .rel r _ => (B.posTypes r, B.negTypes r)
  | _, .and φ ψ =>
      let pn₁ := B.witTypesF φ
      let pn₂ := B.witTypesF ψ
      (pn₁.1 ++ pn₂.1, pn₁.2 ++ pn₂.2)
  | _, .imp φ ψ =>
      let pn₁ := B.witTypesF φ
      let pn₂ := B.witTypesF ψ
      (funTuple pn₁.1 pn₂.1 ++ funTuple (pn₁.1 ++ pn₂.2) (starTuple pn₁.2), pn₁.1 ++ pn₂.2)
  | _, .all _ φ => B.witTypesF φ
  | _, .ex _ φ =>
      let pn := B.witTypesF φ
      (pn.1, starTuple pn.2)

/-- Positive witnessing star-type tuple of a formula under the $\mathcal{U}$-interpretation. -/
abbrev posTypesF (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) : List (StarType W) :=
  (B.witTypesF φ).1

/-- Negative witnessing star-type tuple of a formula under the $\mathcal{U}$-interpretation. -/
abbrev negTypesF (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) : List (StarType W) :=
  (B.witTypesF φ).2

variable (B : BaseInterp L M W G) {Γ Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}

@[simp] lemma posTypesF_bot : B.posTypesF (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma posTypesF_eq (t u : SrcTerm L Δ σ) : B.posTypesF (.eq t u) = [] := rfl

@[simp] lemma posTypesF_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) :
    B.posTypesF (.rel r args) = B.posTypes r := rfl

@[simp] lemma posTypesF_and (φ ψ : SrcFormula L Δ) :
    B.posTypesF (.and φ ψ) = B.posTypesF φ ++ B.posTypesF ψ := rfl

@[simp] lemma posTypesF_imp (φ ψ : SrcFormula L Δ) :
    B.posTypesF (.imp φ ψ) =
      funTuple (B.posTypesF φ) (B.posTypesF ψ) ++
        funTuple (B.posTypesF φ ++ B.negTypesF ψ) (starTuple (B.negTypesF φ)) := rfl

@[simp] lemma posTypesF_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.posTypesF (.all σ φ) = B.posTypesF φ := rfl

@[simp] lemma posTypesF_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.posTypesF (.ex σ φ) = B.posTypesF φ := rfl

@[simp] lemma posTypesF_top : B.posTypesF (SrcFormula.top : SrcFormula L Δ) = [] := rfl

@[simp] lemma negTypesF_bot : B.negTypesF (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma negTypesF_eq (t u : SrcTerm L Δ σ) : B.negTypesF (.eq t u) = [] := rfl

@[simp] lemma negTypesF_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) :
    B.negTypesF (.rel r args) = B.negTypes r := rfl

@[simp] lemma negTypesF_and (φ ψ : SrcFormula L Δ) :
    B.negTypesF (.and φ ψ) = B.negTypesF φ ++ B.negTypesF ψ := rfl

@[simp] lemma negTypesF_imp (φ ψ : SrcFormula L Δ) :
    B.negTypesF (.imp φ ψ) = B.posTypesF φ ++ B.negTypesF ψ := rfl

@[simp] lemma negTypesF_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.negTypesF (.all σ φ) = B.negTypesF φ := rfl

@[simp] lemma negTypesF_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.negTypesF (.ex σ φ) = starTuple (B.negTypesF φ) := rfl

@[simp] lemma negTypesF_top : B.negTypesF (SrcFormula.top : SrcFormula L Δ) = [] := rfl

private theorem posNegTypesF_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.posTypesF (φ.rename ρ) = B.posTypesF φ ∧
      B.negTypesF (φ.rename ρ) = B.negTypesF φ := by
  induction φ generalizing Δ with
  | bot | eq _ _ | rel _ _ => exact ⟨rfl, rfl⟩
  | and _ _ ihφ ihψ =>
    rcases ihφ ρ with ⟨hφp, hφn⟩
    rcases ihψ ρ with ⟨hψp, hψn⟩
    simp [hφp, hφn, hψp, hψn]
  | imp _ _ ihφ ihψ =>
    rcases ihφ ρ with ⟨hφp, hφn⟩
    rcases ihψ ρ with ⟨hψp, hψn⟩
    simp [hφp, hφn, hψp, hψn]
  | all σ _ ih | ex σ _ ih =>
    rcases ih (ρ.lift (σ := σ)) with ⟨hp, hn⟩
    simp [hp, hn]

/-- Positive $\mathcal{U}$-witnessing types are invariant under variable renaming. -/
@[simp] theorem posTypesF_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.posTypesF (φ.rename ρ) = B.posTypesF φ :=
  (B.posNegTypesF_rename ρ φ).1

/-- Negative $\mathcal{U}$-witnessing types are invariant under variable renaming. -/
@[simp] theorem negTypesF_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.negTypesF (φ.rename ρ) = B.negTypesF φ :=
  (B.posNegTypesF_rename ρ φ).2

@[simp] theorem posTypesF_weaken (φ : SrcFormula L Γ) :
    B.posTypesF (φ.weaken (σ := σ)) = B.posTypesF φ :=
  B.posTypesF_rename SrcRen.shift φ

@[simp] theorem negTypesF_weaken (φ : SrcFormula L Γ) :
    B.negTypesF (φ.weaken (σ := σ)) = B.negTypesF φ :=
  B.negTypesF_rename SrcRen.shift φ

private theorem posNegTypesF_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    B.posTypesF (φ.subst θ) = B.posTypesF φ ∧
      B.negTypesF (φ.subst θ) = B.negTypesF φ := by
  induction φ generalizing Δ with
  | bot | eq _ _ | rel _ _ => exact ⟨rfl, rfl⟩
  | and _ _ ihφ ihψ =>
    rcases ihφ θ with ⟨hφp, hφn⟩
    rcases ihψ θ with ⟨hψp, hψn⟩
    simp [hφp, hφn, hψp, hψn]
  | imp _ _ ihφ ihψ =>
    rcases ihφ θ with ⟨hφp, hφn⟩
    rcases ihψ θ with ⟨hψp, hψn⟩
    simp [hφp, hφn, hψp, hψn]
  | all σ _ ih | ex σ _ ih =>
    rcases ih (SrcSubst.lift (σ := σ) θ) with ⟨hp, hn⟩
    simp [hp, hn]

/-- Positive $\mathcal{U}$-witnessing types are invariant under simultaneous substitution. -/
@[simp] theorem posTypesF_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    B.posTypesF (φ.subst θ) = B.posTypesF φ :=
  (B.posNegTypesF_subst θ φ).1

/-- Negative $\mathcal{U}$-witnessing types are invariant under simultaneous substitution. -/
@[simp] theorem negTypesF_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    B.negTypesF (φ.subst θ) = B.negTypesF φ :=
  (B.posNegTypesF_subst θ φ).2

@[simp] theorem posTypesF_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    B.posTypesF (φ.subst0 t) = B.posTypesF φ :=
  B.posTypesF_subst (SrcSubst.single t) φ

@[simp] theorem negTypesF_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    B.negTypesF (φ.subst0 t) = B.negTypesF φ :=
  B.negTypesF_subst (SrcSubst.single t) φ

/-- The uniform ($\mathcal{U}$-)interpretation
$\langle \varphi \rangle^{\boldsymbol{p}}_{\boldsymbol{q}}$ of a source formula `φ` in environment
`env` with positive witness tuple `p` and negative counter-witness tuple `q`. -/
def uInterp (B : BaseInterp L M W G) :
    {Δ : List (FiniteType L.Ground)} → (φ : SrcFormula L Δ) → SrcEnv M Δ →
    TupleVal G (B.posTypesF φ) → TupleVal G (B.negTypesF φ) → Prop
  | _, .bot, _, _, _ => False
  | _, .eq t u, env, _, _ => t.eval M env = u.eval M env
  | _, .rel r args, env, p, q => B.relInterp r (args.eval M env) p q
  | _, .and φ ψ, env, pq, rs =>
      B.uInterp φ env (TupleVal.splitLeft pq) (TupleVal.splitLeft rs) ∧
        B.uInterp ψ env (TupleVal.splitRight pq) (TupleVal.splitRight rs)
  | _, .imp φ ψ, env, fg, ad =>
      let f := TupleVal.splitLeft fg
      let g := TupleVal.splitRight fg
      let pa := TupleVal.splitLeft ad
      let pd := TupleVal.splitRight ad
      (∀ pb : TupleVal G (B.negTypesF φ),
        TupleVal.mem pb (TupleVal.applyTuple g ad) → B.uInterp φ env pa pb) →
        B.uInterp ψ env (TupleVal.applyTuple f pa) pd
  | _, .all σ φ, env, p, q => ∀ x : M.carrier σ, B.uInterp φ (x, env) p q
  | _, .ex σ φ, env, p, Q =>
      ∃ x : M.carrier σ, ∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q Q → B.uInterp φ (x, env) p q

@[simp] lemma uInterp_bot (env : SrcEnv M Δ) (p : TupleVal G []) (q : TupleVal G []) :
    B.uInterp .bot env p q = False := rfl

@[simp] lemma uInterp_eq (t u : SrcTerm L Δ σ) (env : SrcEnv M Δ)
    (p : TupleVal G []) (q : TupleVal G []) :
    B.uInterp (.eq t u) env p q = (t.eval M env = u.eval M env) := rfl

@[simp] lemma uInterp_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypes r)) (q : TupleVal G (B.negTypes r)) :
    B.uInterp (.rel r args) env p q = B.relInterp r (args.eval M env) p q := rfl

@[simp] lemma uInterp_and (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF φ ++ B.posTypesF ψ))
    (q : TupleVal G (B.negTypesF φ ++ B.negTypesF ψ)) :
    B.uInterp (.and φ ψ) env p q =
      (B.uInterp φ env (TupleVal.splitLeft p) (TupleVal.splitLeft q) ∧
        B.uInterp ψ env (TupleVal.splitRight p) (TupleVal.splitRight q)) := rfl

@[simp] lemma uInterp_imp (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.posTypesF (.imp φ ψ)))
    (ad : TupleVal G (B.negTypesF (.imp φ ψ))) :
    B.uInterp (.imp φ ψ) env fg ad =
      ((∀ pb : TupleVal G (B.negTypesF φ),
        TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
          B.uInterp φ env (TupleVal.splitLeft ad) pb) →
        B.uInterp ψ env (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad)) := rfl

@[simp] lemma uInterp_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF φ)) (q : TupleVal G (B.negTypesF φ)) :
    B.uInterp (.all σ φ) env p q = (∀ x : M.carrier σ, B.uInterp φ (x, env) p q) := rfl

@[simp] lemma uInterp_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF φ)) (Q : TupleVal G (starTuple (B.negTypesF φ))) :
    B.uInterp (.ex σ φ) env p Q =
      (∃ x : M.carrier σ, ∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q Q → B.uInterp φ (x, env) p q) := rfl

@[simp] lemma uInterp_top (env : SrcEnv M Δ) (p : TupleVal G []) (q : TupleVal G []) :
    B.uInterp SrcFormula.top env p q ↔ True :=
  ⟨fun _ ↦ trivial, fun _ h ↦ h PUnit.unit trivial⟩

private theorem uInterp_heq_congr {φ₁ : SrcFormula L Δ} {φ₂ : SrcFormula L Γ}
    {env₁ : SrcEnv M Δ} {env₂ : SrcEnv M Γ}
    {p₁ : TupleVal G (B.posTypesF φ₁)} {p₂ : TupleVal G (B.posTypesF φ₂)}
    {q₁ : TupleVal G (B.negTypesF φ₁)} {q₂ : TupleVal G (B.negTypesF φ₂)}
    (hΓ : Δ = Γ) (hφ : HEq φ₁ φ₂) (henv : HEq env₁ env₂)
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    B.uInterp φ₁ env₁ p₁ q₁ ↔ B.uInterp φ₂ env₂ p₂ q₂ := by
  subst hΓ; cases hφ; cases henv; cases hp; cases hq; rfl

private lemma splitLeft_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType W)}
    (hσ : σs₁ = σs₂) (hτ : τs₁ = τs₂)
    {x : TupleVal G (σs₁ ++ τs₁)} {y : TupleVal G (σs₂ ++ τs₂)} (hxy : HEq x y) :
    HEq (TupleVal.splitLeft x) (TupleVal.splitLeft y) := by
  subst hσ; subst hτ; cases hxy; exact HEq.rfl

private lemma splitRight_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType W)}
    (hσ : σs₁ = σs₂) (hτ : τs₁ = τs₂)
    {x : TupleVal G (σs₁ ++ τs₁)} {y : TupleVal G (σs₂ ++ τs₂)} (hxy : HEq x y) :
    HEq (TupleVal.splitRight x) (TupleVal.splitRight y) := by
  subst hσ; subst hτ; cases hxy; exact HEq.rfl

private lemma applyTuple_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType W)}
    (hσ : σs₁ = σs₂) (hτ : τs₁ = τs₂)
    {f₁ : TupleVal G (funTuple σs₁ τs₁)} {f₂ : TupleVal G (funTuple σs₂ τs₂)} (hf : HEq f₁ f₂)
    {x₁ : TupleVal G σs₁} {x₂ : TupleVal G σs₂} (hx : HEq x₁ x₂) :
    HEq (TupleVal.applyTuple f₁ x₁) (TupleVal.applyTuple f₂ x₂) := by
  subst hσ; subst hτ; cases hf; cases hx; exact HEq.rfl

private lemma mem_heq {τs₁ τs₂ : List (StarType W)} (hτ : τs₁ = τs₂)
    {x₁ : TupleVal G τs₁} {x₂ : TupleVal G τs₂} (hx : HEq x₁ x₂)
    {S₁ : TupleVal G (starTuple τs₁)} {S₂ : TupleVal G (starTuple τs₂)} (hS : HEq S₁ S₂) :
    TupleVal.mem x₁ S₁ ↔ TupleVal.mem x₂ S₂ := by
  subst hτ; cases hx; cases hS; rfl

private lemma cast_heq_left {α β : Sort _} (h : α = β) (x : α) : HEq (cast h x) x := by
  subst h; exact HEq.rfl

private lemma compRen_lift_cons (ρ : SrcRen Γ Δ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    SrcEnv.compRen M (ρ.lift (σ := σ)) (x, env) = (x, SrcEnv.compRen M ρ env) := by
  have htail : ∀ {Θ : List (FiniteType L.Ground)} (ρ' : SrcRen Θ Δ),
      SrcEnv.compRen M (fun v ↦ SrcVar.there (σ := σ) (ρ' v)) (x, env) =
        SrcEnv.compRen M ρ' env := by
    intro Θ
    induction Θ with
    | nil => intro _; rfl
    | cons _ _ ih =>
      intro ρ'
      exact congrArg (Prod.mk ((ρ' .here).eval M env)) (ih (fun v ↦ ρ' (.there v)))
  exact congrArg (Prod.mk x) (htail ρ)

private lemma compSubst_lift_cons (θ : SrcSubst L Γ Δ) (x : M.carrier σ) (env : SrcEnv M Δ) :
    SrcEnv.compSubst M (SrcSubst.lift (σ := σ) θ) (x, env) = (x, SrcEnv.compSubst M θ env) := by
  have htail : ∀ {Θ : List (FiniteType L.Ground)} (θ' : SrcSubst L Θ Δ),
      SrcEnv.compSubst M (fun v ↦ (θ' v).weaken (σ := σ)) (x, env) =
        SrcEnv.compSubst M θ' env := by
    intro Θ
    induction Θ with
    | nil => intro _; rfl
    | cons _ _ ih =>
      intro θ'
      exact congrArg₂ Prod.mk (SrcTerm.eval_weaken M (θ' .here) x env)
        (ih (fun v ↦ θ' (.there v)))
  exact congrArg (Prod.mk x) (htail θ)

private theorem uInterp_rename_heq (φ : SrcFormula L Γ) (ρ : SrcRen Γ Δ) (env : SrcEnv M Δ)
    (p₁ : TupleVal G (B.posTypesF (φ.rename ρ))) (p₂ : TupleVal G (B.posTypesF φ))
    (hp : HEq p₁ p₂)
    (q₁ : TupleVal G (B.negTypesF (φ.rename ρ))) (q₂ : TupleVal G (B.negTypesF φ))
    (hq : HEq q₁ q₂) :
    B.uInterp (φ.rename ρ) env p₁ q₁ ↔ B.uInterp φ (SrcEnv.compRen M ρ env) p₂ q₂ := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq t u =>
    change (t.rename ρ).eval M env = (u.rename ρ).eval M env ↔
      t.eval M (SrcEnv.compRen M ρ env) = u.eval M (SrcEnv.compRen M ρ env)
    rw [SrcTerm.eval_rename, SrcTerm.eval_rename]
  | rel r args =>
    cases hp; cases hq
    change B.relInterp r ((args.rename ρ).eval M env) p₁ q₁ ↔
      B.relInterp r (args.eval M (SrcEnv.compRen M ρ env)) p₁ q₁
    rw [SrcTermTuple.eval_rename]
  | and φ ψ ihφ ihψ =>
    have hφp := B.posTypesF_rename ρ φ
    have hψp := B.posTypesF_rename ρ ψ
    have hφn := B.negTypesF_rename ρ φ
    have hψn := B.negTypesF_rename ρ ψ
    exact and_congr
      (ihφ ρ env _ _ (splitLeft_heq hφp hψp hp) _ _ (splitLeft_heq hφn hψn hq))
      (ihψ ρ env _ _ (splitRight_heq hφp hψp hp) _ _ (splitRight_heq hφn hψn hq))
  | imp φ ψ ihφ ihψ =>
    have hφp := B.posTypesF_rename ρ φ
    have hψp := B.posTypesF_rename ρ ψ
    have hφn := B.negTypesF_rename ρ φ
    have hψn := B.negTypesF_rename ρ ψ
    have hf : HEq (TupleVal.splitLeft p₁) (TupleVal.splitLeft p₂) :=
      splitLeft_heq (congrArg₂ funTuple hφp hψp)
        (congrArg₂ funTuple (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn)) hp
    have hg : HEq (TupleVal.splitRight p₁) (TupleVal.splitRight p₂) :=
      splitRight_heq (congrArg₂ funTuple hφp hψp)
        (congrArg₂ funTuple (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn)) hp
    have ha : HEq (TupleVal.splitLeft q₁) (TupleVal.splitLeft q₂) :=
      splitLeft_heq hφp hψn hq
    have hd : HEq (TupleVal.splitRight q₁) (TupleVal.splitRight q₂) :=
      splitRight_heq hφp hψn hq
    have hfa : HEq (TupleVal.applyTuple (TupleVal.splitLeft p₁) (TupleVal.splitLeft q₁))
        (TupleVal.applyTuple (TupleVal.splitLeft p₂) (TupleVal.splitLeft q₂)) :=
      applyTuple_heq hφp hψp hf ha
    have hgad : HEq (TupleVal.applyTuple (TupleVal.splitRight p₁) q₁)
        (TupleVal.applyTuple (TupleVal.splitRight p₂) q₂) :=
      applyTuple_heq (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn) hg hq
    simp only [SrcFormula.rename_imp, uInterp_imp]
    refine imp_congr ?_ (ihψ ρ env _ _ hfa _ _ hd)
    constructor
    · intro h pb hpb
      let pb' : TupleVal G (B.negTypesF (φ.rename ρ)) :=
        cast (congrArg (TupleVal G) hφn.symm) pb
      have hpb_heq : HEq pb' pb := cast_heq_left _ pb
      have hmem : TupleVal.mem pb' (TupleVal.applyTuple (TupleVal.splitRight p₁) q₁) :=
        (mem_heq hφn hpb_heq hgad).mpr hpb
      exact (ihφ ρ env _ _ ha _ _ hpb_heq).mp (h pb' hmem)
    · intro h pb' hpb'
      let pb : TupleVal G (B.negTypesF φ) := cast (congrArg (TupleVal G) hφn) pb'
      have hpb_heq : HEq pb' pb := (cast_heq_left _ pb').symm
      have hmem : TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight p₂) q₂) :=
        (mem_heq hφn hpb_heq hgad).mp hpb'
      exact (ihφ ρ env _ _ ha _ _ hpb_heq).mpr (h pb hmem)
  | all σ φ ih =>
    simp only [SrcFormula.rename_all]
    refine forall_congr' fun x ↦ ?_
    simpa only [compRen_lift_cons] using ih (ρ.lift (σ := σ)) (x, env) p₁ p₂ hp q₁ q₂ hq
  | ex σ φ ih =>
    have hφn := B.negTypesF_rename (ρ.lift (σ := σ)) φ
    simp only [SrcFormula.rename_ex]
    refine exists_congr fun x ↦ ?_
    constructor
    · intro h qb hqb
      let qb' : TupleVal G (B.negTypesF (φ.rename (ρ.lift (σ := σ)))) :=
        cast (congrArg (TupleVal G) hφn.symm) qb
      have hqb_heq : HEq qb' qb := cast_heq_left _ qb
      have hmem : TupleVal.mem qb' q₁ := (mem_heq hφn hqb_heq hq).mpr hqb
      have hres := (ih (ρ.lift (σ := σ)) (x, env) p₁ p₂ hp qb' qb hqb_heq).mp (h qb' hmem)
      simpa only [compRen_lift_cons] using hres
    · intro h qb' hqb'
      let qb : TupleVal G (B.negTypesF φ) := cast (congrArg (TupleVal G) hφn) qb'
      have hqb_heq : HEq qb' qb := (cast_heq_left _ qb').symm
      have hmem : TupleVal.mem qb q₂ := (mem_heq hφn hqb_heq hq).mp hqb'
      have hres := h qb hmem
      rw [← compRen_lift_cons] at hres
      exact (ih (ρ.lift (σ := σ)) (x, env) p₁ p₂ hp qb' qb hqb_heq).mpr hres

/-- The $\mathcal{U}$-interpretation commutes with variable renaming (via environment pullback). -/
theorem uInterp_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF (φ.rename ρ))) (q : TupleVal G (B.negTypesF (φ.rename ρ))) :
    B.uInterp (φ.rename ρ) env p q ↔
      B.uInterp φ (SrcEnv.compRen M ρ env)
        (cast (congrArg (TupleVal G) (B.posTypesF_rename ρ φ)) p)
        (cast (congrArg (TupleVal G) (B.negTypesF_rename ρ φ)) q) :=
  B.uInterp_rename_heq φ ρ env p _ (cast_heq_left _ p).symm q _ (cast_heq_left _ q).symm

/-- The $\mathcal{U}$-interpretation commutes with weakening by one bound variable. -/
theorem uInterp_weaken (φ : SrcFormula L Γ) (x : M.carrier σ) (env : SrcEnv M Γ)
    (p : TupleVal G (B.posTypesF (φ.weaken (σ := σ))))
    (q : TupleVal G (B.negTypesF (φ.weaken (σ := σ)))) :
    B.uInterp (φ.weaken (σ := σ)) (x, env) p q ↔
      B.uInterp φ env
        (cast (congrArg (TupleVal G) (B.posTypesF_weaken (σ := σ) φ)) p)
        (cast (congrArg (TupleVal G) (B.negTypesF_weaken (σ := σ) φ)) q) := by
  have h := B.uInterp_rename (SrcRen.shift (σ := σ)) φ (x, env) p q
  rw [SrcEnv.compRen_shift] at h
  exact h

private theorem uInterp_subst_heq (φ : SrcFormula L Γ) (θ : SrcSubst L Γ Δ) (env : SrcEnv M Δ)
    (p₁ : TupleVal G (B.posTypesF (φ.subst θ))) (p₂ : TupleVal G (B.posTypesF φ))
    (hp : HEq p₁ p₂)
    (q₁ : TupleVal G (B.negTypesF (φ.subst θ))) (q₂ : TupleVal G (B.negTypesF φ))
    (hq : HEq q₁ q₂) :
    B.uInterp (φ.subst θ) env p₁ q₁ ↔ B.uInterp φ (SrcEnv.compSubst M θ env) p₂ q₂ := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq t u =>
    change (t.subst θ).eval M env = (u.subst θ).eval M env ↔
      t.eval M (SrcEnv.compSubst M θ env) = u.eval M (SrcEnv.compSubst M θ env)
    rw [SrcTerm.eval_subst, SrcTerm.eval_subst]
  | rel r args =>
    cases hp; cases hq
    change B.relInterp r ((args.subst θ).eval M env) p₁ q₁ ↔
      B.relInterp r (args.eval M (SrcEnv.compSubst M θ env)) p₁ q₁
    rw [SrcTermTuple.eval_subst]
  | and φ ψ ihφ ihψ =>
    have hφp := B.posTypesF_subst θ φ
    have hψp := B.posTypesF_subst θ ψ
    have hφn := B.negTypesF_subst θ φ
    have hψn := B.negTypesF_subst θ ψ
    exact and_congr
      (ihφ θ env _ _ (splitLeft_heq hφp hψp hp) _ _ (splitLeft_heq hφn hψn hq))
      (ihψ θ env _ _ (splitRight_heq hφp hψp hp) _ _ (splitRight_heq hφn hψn hq))
  | imp φ ψ ihφ ihψ =>
    have hφp := B.posTypesF_subst θ φ
    have hψp := B.posTypesF_subst θ ψ
    have hφn := B.negTypesF_subst θ φ
    have hψn := B.negTypesF_subst θ ψ
    have hf : HEq (TupleVal.splitLeft p₁) (TupleVal.splitLeft p₂) :=
      splitLeft_heq (congrArg₂ funTuple hφp hψp)
        (congrArg₂ funTuple (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn)) hp
    have hg : HEq (TupleVal.splitRight p₁) (TupleVal.splitRight p₂) :=
      splitRight_heq (congrArg₂ funTuple hφp hψp)
        (congrArg₂ funTuple (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn)) hp
    have ha : HEq (TupleVal.splitLeft q₁) (TupleVal.splitLeft q₂) :=
      splitLeft_heq hφp hψn hq
    have hd : HEq (TupleVal.splitRight q₁) (TupleVal.splitRight q₂) :=
      splitRight_heq hφp hψn hq
    have hfa : HEq (TupleVal.applyTuple (TupleVal.splitLeft p₁) (TupleVal.splitLeft q₁))
        (TupleVal.applyTuple (TupleVal.splitLeft p₂) (TupleVal.splitLeft q₂)) :=
      applyTuple_heq hφp hψp hf ha
    have hgad : HEq (TupleVal.applyTuple (TupleVal.splitRight p₁) q₁)
        (TupleVal.applyTuple (TupleVal.splitRight p₂) q₂) :=
      applyTuple_heq (congrArg₂ (· ++ ·) hφp hψn) (congrArg starTuple hφn) hg hq
    simp only [SrcFormula.subst_imp, uInterp_imp]
    refine imp_congr ?_ (ihψ θ env _ _ hfa _ _ hd)
    constructor
    · intro h pb hpb
      let pb' : TupleVal G (B.negTypesF (φ.subst θ)) :=
        cast (congrArg (TupleVal G) hφn.symm) pb
      have hpb_heq : HEq pb' pb := cast_heq_left _ pb
      have hmem : TupleVal.mem pb' (TupleVal.applyTuple (TupleVal.splitRight p₁) q₁) :=
        (mem_heq hφn hpb_heq hgad).mpr hpb
      exact (ihφ θ env _ _ ha _ _ hpb_heq).mp (h pb' hmem)
    · intro h pb' hpb'
      let pb : TupleVal G (B.negTypesF φ) := cast (congrArg (TupleVal G) hφn) pb'
      have hpb_heq : HEq pb' pb := (cast_heq_left _ pb').symm
      have hmem : TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight p₂) q₂) :=
        (mem_heq hφn hpb_heq hgad).mp hpb'
      exact (ihφ θ env _ _ ha _ _ hpb_heq).mpr (h pb hmem)
  | all σ φ ih =>
    simp only [SrcFormula.subst_all]
    refine forall_congr' fun x ↦ ?_
    simpa only [compSubst_lift_cons] using
      ih (SrcSubst.lift (σ := σ) θ) (x, env) p₁ p₂ hp q₁ q₂ hq
  | ex σ φ ih =>
    have hφn := B.negTypesF_subst (SrcSubst.lift (σ := σ) θ) φ
    simp only [SrcFormula.subst_ex]
    refine exists_congr fun x ↦ ?_
    constructor
    · intro h qb hqb
      let qb' : TupleVal G (B.negTypesF (φ.subst (SrcSubst.lift (σ := σ) θ))) :=
        cast (congrArg (TupleVal G) hφn.symm) qb
      have hqb_heq : HEq qb' qb := cast_heq_left _ qb
      have hmem : TupleVal.mem qb' q₁ := (mem_heq hφn hqb_heq hq).mpr hqb
      have hres :=
        (ih (SrcSubst.lift (σ := σ) θ) (x, env) p₁ p₂ hp qb' qb hqb_heq).mp (h qb' hmem)
      simpa only [compSubst_lift_cons] using hres
    · intro h qb' hqb'
      let qb : TupleVal G (B.negTypesF φ) := cast (congrArg (TupleVal G) hφn) qb'
      have hqb_heq : HEq qb' qb := (cast_heq_left _ qb').symm
      have hmem : TupleVal.mem qb q₂ := (mem_heq hφn hqb_heq hq).mp hqb'
      have hres := h qb hmem
      rw [← compSubst_lift_cons] at hres
      exact (ih (SrcSubst.lift (σ := σ) θ) (x, env) p₁ p₂ hp qb' qb hqb_heq).mpr hres

/-- The $\mathcal{U}$-interpretation commutes with simultaneous substitution. -/
theorem uInterp_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF (φ.subst θ))) (q : TupleVal G (B.negTypesF (φ.subst θ))) :
    B.uInterp (φ.subst θ) env p q ↔
      B.uInterp φ (SrcEnv.compSubst M θ env)
        (cast (congrArg (TupleVal G) (B.posTypesF_subst θ φ)) p)
        (cast (congrArg (TupleVal G) (B.negTypesF_subst θ φ)) q) :=
  B.uInterp_subst_heq φ θ env p _ (cast_heq_left _ p).symm q _ (cast_heq_left _ q).symm

/-- The $\mathcal{U}$-interpretation commutes with head-variable term substitution. -/
theorem uInterp_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) (env : SrcEnv M Γ)
    (p : TupleVal G (B.posTypesF (φ.subst0 t))) (q : TupleVal G (B.negTypesF (φ.subst0 t))) :
    B.uInterp (φ.subst0 t) env p q ↔
      B.uInterp φ (t.eval M env, env)
        (cast (congrArg (TupleVal G) (B.posTypesF_subst0 φ t)) p)
        (cast (congrArg (TupleVal G) (B.negTypesF_subst0 φ t)) q) := by
  have h := B.uInterp_subst (SrcSubst.single t) φ env p q
  rw [SrcEnv.compSubst_single] at h
  exact h

/-! ### Witness-freeness predicates, contexts, and $\mathcal{U}$-interpretability -/

/-- A formula has no positive $\mathcal{U}$-witnesses when its positive tuple is empty. -/
def HasNoPosUWit (φ : SrcFormula L Δ) : Prop := B.posTypesF φ = []

/-- A formula has no negative $\mathcal{U}$-witnesses when its negative tuple is empty. -/
def HasNoNegUWit (φ : SrcFormula L Δ) : Prop := B.negTypesF φ = []

/-- A formula is $\mathcal{U}$-witness-free when it has neither positive nor negative
$\mathcal{U}$-witnesses. -/
def IsUWitFree (φ : SrcFormula L Δ) : Prop := B.HasNoPosUWit φ ∧ B.HasNoNegUWit φ

@[simp] lemma hasNoPosUWit_iff (φ : SrcFormula L Δ) :
    B.HasNoPosUWit φ ↔ B.posTypesF φ = [] := Iff.rfl

@[simp] lemma hasNoNegUWit_iff (φ : SrcFormula L Δ) :
    B.HasNoNegUWit φ ↔ B.negTypesF φ = [] := Iff.rfl

@[simp] lemma isUWitFree_iff (φ : SrcFormula L Δ) :
    B.IsUWitFree φ ↔ B.posTypesF φ = [] ∧ B.negTypesF φ = [] := Iff.rfl

lemma isUWitFree_bot : B.IsUWitFree (.bot : SrcFormula L Δ) := ⟨rfl, rfl⟩

lemma isUWitFree_eq (t u : SrcTerm L Δ σ) : B.IsUWitFree (.eq t u) := ⟨rfl, rfl⟩

/-- Concatenated positive $\mathcal{U}$-witnessing type tuple for an antecedent list `Γ`. -/
def uCtxPosTypes (B : BaseInterp L M W G) : List (SrcFormula L Δ) → List (StarType W)
  | [] => []
  | φ :: Γ => B.posTypesF φ ++ B.uCtxPosTypes Γ

/-- Concatenated negative $\mathcal{U}$-witnessing type tuple for an antecedent list `Γ`. -/
def uCtxNegTypes (B : BaseInterp L M W G) : List (SrcFormula L Δ) → List (StarType W)
  | [] => []
  | φ :: Γ => B.negTypesF φ ++ B.uCtxNegTypes Γ

@[simp] lemma uCtxPosTypes_nil : B.uCtxPosTypes ([] : List (SrcFormula L Δ)) = [] := rfl

@[simp] lemma uCtxPosTypes_cons (φ : SrcFormula L Δ) (Γ : List (SrcFormula L Δ)) :
    B.uCtxPosTypes (φ :: Γ) = B.posTypesF φ ++ B.uCtxPosTypes Γ := rfl

@[simp] lemma uCtxNegTypes_nil : B.uCtxNegTypes ([] : List (SrcFormula L Δ)) = [] := rfl

@[simp] lemma uCtxNegTypes_cons (φ : SrcFormula L Δ) (Γ : List (SrcFormula L Δ)) :
    B.uCtxNegTypes (φ :: Γ) = B.negTypesF φ ++ B.uCtxNegTypes Γ := rfl

@[simp] theorem uCtxPosTypes_append (Γ₁ Γ₂ : List (SrcFormula L Δ)) :
    B.uCtxPosTypes (Γ₁ ++ Γ₂) = B.uCtxPosTypes Γ₁ ++ B.uCtxPosTypes Γ₂ := by
  induction Γ₁ with
  | nil => rfl
  | cons φ Γ₁ ih => simp [ih, List.append_assoc]

@[simp] theorem uCtxNegTypes_append (Γ₁ Γ₂ : List (SrcFormula L Δ)) :
    B.uCtxNegTypes (Γ₁ ++ Γ₂) = B.uCtxNegTypes Γ₁ ++ B.uCtxNegTypes Γ₂ := by
  induction Γ₁ with
  | nil => rfl
  | cons φ Γ₁ ih => simp [ih, List.append_assoc]

/-- Component-wise finite-set antecedent interpretation
$\bigwedge_{i=1}^n \forall \boldsymbol{b}_i \in \boldsymbol{s}_i\,
\langle B_i \rangle^{\boldsymbol{a}_i}_{\boldsymbol{b}_i}$. -/
def uCtxInterp (B : BaseInterp L M W G) : (Γ : List (SrcFormula L Δ)) → SrcEnv M Δ →
    TupleVal G (B.uCtxPosTypes Γ) → TupleVal G (starTuple (B.uCtxNegTypes Γ)) → Prop
  | [], _, _, _ => True
  | φ :: Γ, env, p, s =>
      let s' : TupleVal G (starTuple (B.negTypesF φ) ++ starTuple (B.uCtxNegTypes Γ)) :=
        cast (congrArg (TupleVal G) (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ))) s
      (∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q (TupleVal.splitLeft s') → B.uInterp φ env (TupleVal.splitLeft p) q) ∧
        B.uCtxInterp Γ env (TupleVal.splitRight p) (TupleVal.splitRight s')

@[simp] lemma uCtxInterp_nil (env : SrcEnv M Δ) (p : TupleVal G []) (s : TupleVal G []) :
    B.uCtxInterp [] env p s = True := rfl

@[simp] lemma uCtxInterp_cons (φ : SrcFormula L Δ) (Γ : List (SrcFormula L Δ))
    (env : SrcEnv M Δ) (p : TupleVal G (B.posTypesF φ ++ B.uCtxPosTypes Γ))
    (s : TupleVal G (starTuple (B.negTypesF φ ++ B.uCtxNegTypes Γ))) :
    B.uCtxInterp (φ :: Γ) env p s =
      ((∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q
          (TupleVal.splitLeft
            (cast (congrArg (TupleVal G)
              (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ))) s)) →
          B.uInterp φ env (TupleVal.splitLeft p) q) ∧
        B.uCtxInterp Γ env (TupleVal.splitRight p)
          (TupleVal.splitRight
            (cast (congrArg (TupleVal G)
              (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ))) s))) :=
  rfl

private lemma split_append_assoc {α β γ : List (StarType W)}
    (x : TupleVal G α) (y : TupleVal G β) (z : TupleVal G γ) :
    TupleVal.splitLeft
        (cast (congrArg (TupleVal G) (List.append_assoc α β γ))
          (TupleVal.append (TupleVal.append x y) z)) = x ∧
      TupleVal.splitRight
        (cast (congrArg (TupleVal G) (List.append_assoc α β γ))
          (TupleVal.append (TupleVal.append x y) z)) = TupleVal.append y z := by
  induction α with
  | nil => cases x; exact ⟨rfl, rfl⟩
  | cons τ α ih =>
    rcases x with ⟨t, x⟩
    have hcast : ∀ {α₁ α₂ : List (StarType W)} (h : α₁ = α₂) (u : TupleVal G α₁),
        cast (congrArg (TupleVal G) (congrArg (τ :: ·) h)) (t, u) =
          (t, cast (congrArg (TupleVal G) h) u) := by
      intro α₁ α₂ h u; subst h; rfl
    rw [TupleVal.append_cons, TupleVal.append_cons, hcast (List.append_assoc α β γ)]
    rcases ih x with ⟨hl, hr⟩
    exact ⟨congrArg (Prod.mk t) hl, hr⟩

private lemma cast_append_assoc {α β γ : List (StarType W)}
    (x : TupleVal G α) (y : TupleVal G β) (z : TupleVal G γ) :
    cast (congrArg (TupleVal G) (List.append_assoc α β γ))
        (TupleVal.append (TupleVal.append x y) z) =
      TupleVal.append x (TupleVal.append y z) := by
  have h := split_append_assoc (G := G) x y z
  have hrecon := TupleVal.append_splitLeft_splitRight
    (cast (congrArg (TupleVal G) (List.append_assoc α β γ))
      (TupleVal.append (TupleVal.append x y) z))
  rw [h.1, h.2] at hrecon
  exact hrecon.symm

private lemma splitLeft_cast_right {α β₁ β₂ : List (StarType W)} (h : β₁ = β₂)
    (x : TupleVal G (α ++ β₁)) :
    TupleVal.splitLeft (cast (congrArg (TupleVal G) (congrArg (α ++ ·) h)) x) =
      TupleVal.splitLeft x := by
  subst h; rfl

private lemma splitRight_cast_right {α β₁ β₂ : List (StarType W)} (h : β₁ = β₂)
    (x : TupleVal G (α ++ β₁)) :
    TupleVal.splitRight (cast (congrArg (TupleVal G) (congrArg (α ++ ·) h)) x) =
      cast (congrArg (TupleVal G) h) (TupleVal.splitRight x) := by
  subst h; rfl

private lemma append_cast_left {α₁ α₂ β : List (StarType W)} (h : α₁ = α₂)
    (x : TupleVal G α₁) (y : TupleVal G β) :
    TupleVal.append (cast (congrArg (TupleVal G) h) x) y =
      cast (congrArg (TupleVal G) (congrArg (· ++ β) h)) (TupleVal.append x y) := by
  subst h; rfl

/-- Antecedent context witnessing distributes over list concatenation. -/
theorem uCtxInterp_append (Γ₁ Γ₂ : List (SrcFormula L Δ)) (env : SrcEnv M Δ)
    (p₁ : TupleVal G (B.uCtxPosTypes Γ₁)) (p₂ : TupleVal G (B.uCtxPosTypes Γ₂))
    (s₁ : TupleVal G (starTuple (B.uCtxNegTypes Γ₁)))
    (s₂ : TupleVal G (starTuple (B.uCtxNegTypes Γ₂))) :
    B.uCtxInterp (Γ₁ ++ Γ₂) env
        (cast (by rw [uCtxPosTypes_append]) (TupleVal.append p₁ p₂))
        (cast (by rw [uCtxNegTypes_append, starTuple_append]) (TupleVal.append s₁ s₂)) ↔
      B.uCtxInterp Γ₁ env p₁ s₁ ∧ B.uCtxInterp Γ₂ env p₂ s₂ := by
  induction Γ₁ with
  | nil =>
    cases p₁; cases s₁
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | cons φ Γ₁ ih =>
    let pφ := TupleVal.splitLeft p₁
    let pΓ := TupleVal.splitRight p₁
    let s₁' := cast (congrArg (TupleVal G)
      (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ₁))) s₁
    let sφ := TupleVal.splitLeft s₁'
    let sΓ := TupleVal.splitRight s₁'
    have hp₁_eq : p₁ = TupleVal.append pφ pΓ := (TupleVal.append_splitLeft_splitRight p₁).symm
    have hs₁_eq : s₁ = cast (congrArg (TupleVal G)
        (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ₁)).symm)
        (TupleVal.append sφ sΓ) := by
      have h1 : TupleVal.append sφ sΓ = s₁' := TupleVal.append_splitLeft_splitRight s₁'
      rw [h1]
      exact (cast_cast _ _ s₁).symm
    have hP : cast (congrArg (TupleVal G) (B.uCtxPosTypes_append (φ :: Γ₁) Γ₂).symm)
        (TupleVal.append p₁ p₂) =
        TupleVal.append pφ
          (cast (congrArg (TupleVal G) (B.uCtxPosTypes_append Γ₁ Γ₂).symm)
            (TupleVal.append pΓ p₂)) := by
      rw [hp₁_eq]
      have hmerge :
          cast (congrArg (TupleVal G) (B.uCtxPosTypes_append (φ :: Γ₁) Γ₂).symm)
            (TupleVal.append (TupleVal.append pφ pΓ) p₂) =
            cast (congrArg (TupleVal G)
              (congrArg (B.posTypesF φ ++ ·) (B.uCtxPosTypes_append Γ₁ Γ₂).symm))
              (cast (congrArg (TupleVal G) (List.append_assoc _ _ _))
                (TupleVal.append (TupleVal.append pφ pΓ) p₂)) :=
        eq_of_heq ((cast_heq_left _ _).trans ((cast_heq_left _ _).trans (cast_heq_left _ _)).symm)
      rw [hmerge, cast_append_assoc]
      have hrecon := TupleVal.append_splitLeft_splitRight
        (cast (congrArg (TupleVal G)
          (congrArg (B.posTypesF φ ++ ·) (B.uCtxPosTypes_append Γ₁ Γ₂).symm))
          (TupleVal.append pφ (TupleVal.append pΓ p₂)))
      rw [splitLeft_cast_right (B.uCtxPosTypes_append Γ₁ Γ₂).symm,
        splitRight_cast_right (B.uCtxPosTypes_append Γ₁ Γ₂).symm,
        TupleVal.splitLeft_append, TupleVal.splitRight_append] at hrecon
      exact hrecon.symm
    have hS_eq : starTuple (B.uCtxNegTypes Γ₁) ++ starTuple (B.uCtxNegTypes Γ₂) =
        starTuple (B.uCtxNegTypes (Γ₁ ++ Γ₂)) := by
      rw [uCtxNegTypes_append, starTuple_append]
    have hS_all : starTuple (B.uCtxNegTypes (φ :: Γ₁)) ++ starTuple (B.uCtxNegTypes Γ₂) =
        starTuple (B.negTypesF φ ++ B.uCtxNegTypes (Γ₁ ++ Γ₂)) := by
      rw [uCtxNegTypes_cons, uCtxNegTypes_append, starTuple_append,
        starTuple_append, starTuple_append, List.append_assoc]
    have hS :
        cast (congrArg (TupleVal G) (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes (Γ₁ ++ Γ₂))))
          (cast (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂)) =
        TupleVal.append sφ (cast (congrArg (TupleVal G) hS_eq) (TupleVal.append sΓ s₂)) := by
      have hLHS_heq :
          HEq
            (cast (congrArg (TupleVal G)
              (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes (Γ₁ ++ Γ₂))))
              (cast (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂)))
            (TupleVal.append (TupleVal.append sφ sΓ) s₂) := by
        have h1 := cast_heq_left
          (congrArg (TupleVal G) (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes (Γ₁ ++ Γ₂))))
          (cast (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂))
        have h2 := cast_heq_left (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂)
        have h3 : TupleVal.append s₁ s₂ =
            cast (congrArg (TupleVal G)
              (congrArg (· ++ starTuple (B.uCtxNegTypes Γ₂))
                (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ₁)).symm))
              (TupleVal.append (TupleVal.append sφ sΓ) s₂) := by
          rw [hs₁_eq]
          exact append_cast_left
            (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ₁)).symm
            (TupleVal.append sφ sΓ) s₂
        exact h1.trans (h2.trans ((heq_of_eq h3).trans (cast_heq_left _ _)))
      have hRHS_heq :
          HEq (TupleVal.append sφ (cast (congrArg (TupleVal G) hS_eq) (TupleVal.append sΓ s₂)))
            (TupleVal.append (TupleVal.append sφ sΓ) s₂) := by
        have h1 : TupleVal.append sφ (cast (congrArg (TupleVal G) hS_eq) (TupleVal.append sΓ s₂)) =
            cast (congrArg (TupleVal G) (congrArg (starTuple (B.negTypesF φ) ++ ·) hS_eq))
              (TupleVal.append sφ (TupleVal.append sΓ s₂)) := by
          have hrecon := TupleVal.append_splitLeft_splitRight
            (cast (congrArg (TupleVal G) (congrArg (starTuple (B.negTypesF φ) ++ ·) hS_eq))
              (TupleVal.append sφ (TupleVal.append sΓ s₂)))
          rw [splitLeft_cast_right hS_eq, splitRight_cast_right hS_eq,
            TupleVal.splitLeft_append, TupleVal.splitRight_append] at hrecon
          exact hrecon
        rw [h1, ← cast_append_assoc]
        exact (cast_heq_left _ _).trans (cast_heq_left _ _)
      exact eq_of_heq (hLHS_heq.trans hRHS_heq.symm)
    have hL_p : TupleVal.splitLeft
        (cast (congrArg (TupleVal G) (B.uCtxPosTypes_append (φ :: Γ₁) Γ₂).symm)
          (TupleVal.append p₁ p₂)) = pφ :=
      (congrArg TupleVal.splitLeft hP).trans (TupleVal.splitLeft_append _ _)
    have hR_p : TupleVal.splitRight
        (cast (congrArg (TupleVal G) (B.uCtxPosTypes_append (φ :: Γ₁) Γ₂).symm)
          (TupleVal.append p₁ p₂)) =
        cast (congrArg (TupleVal G) (B.uCtxPosTypes_append Γ₁ Γ₂).symm)
          (TupleVal.append pΓ p₂) :=
      (congrArg TupleVal.splitRight hP).trans (TupleVal.splitRight_append _ _)
    have hL_s : TupleVal.splitLeft
        (cast (congrArg (TupleVal G)
          (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes (Γ₁ ++ Γ₂))))
          (cast (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂))) = sφ :=
      (congrArg TupleVal.splitLeft hS).trans (TupleVal.splitLeft_append _ _)
    have hR_s : TupleVal.splitRight
        (cast (congrArg (TupleVal G)
          (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes (Γ₁ ++ Γ₂))))
          (cast (congrArg (TupleVal G) hS_all) (TupleVal.append s₁ s₂))) =
        cast (congrArg (TupleVal G) hS_eq) (TupleVal.append sΓ s₂) :=
      (congrArg TupleVal.splitRight hS).trans (TupleVal.splitRight_append _ _)
    refine (and_congr ?_ ?_).trans and_assoc.symm
    · exact forall_congr' fun q ↦
        imp_congr (Eq.to_iff (congrArg (TupleVal.mem q) hL_s))
          (Eq.to_iff (congrArg (fun p ↦ B.uInterp φ env p q) hL_p))
    · refine (Eq.to_iff ?_).trans (ih pΓ sΓ)
      exact congr (congrArg (B.uCtxInterp (Γ₁ ++ Γ₂) env) hR_p) hR_s

/-- A formula `φ` is $\mathcal{U}$-interpretable in `(I, D)` if there exists a tuple of closed
star-calculus terms `t` witnessing `B.uInterp φ env (t.eval I) q` for every environment `env` and
every admissible counter-witness tuple `q` in `D`. -/
def IsUInterpretable {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (φ : SrcFormula L Δ) : Prop :=
  ∃ t : ClosedStarTermTuple C (B.posTypesF φ),
    ∀ (env : SrcEnv M Δ) (q : TupleVal G (B.negTypesF φ)),
      D.tupleMem q → B.uInterp φ env (t.eval I) q

lemma isUInterpretable_def {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (φ : SrcFormula L Δ) :
    B.IsUInterpretable I D φ ↔
      ∃ t : ClosedStarTermTuple C (B.posTypesF φ),
        ∀ (env : SrcEnv M Δ) (q : TupleVal G (B.negTypesF φ)),
          D.tupleMem q → B.uInterp φ env (t.eval I) q := Iff.rfl

/-- A base interpretation `B` is sound for an axiom family `Ax` if every axiom in `Ax` is
$\mathcal{U}$-interpretable in `(I, D)`. -/
def IsSoundBaseInterp {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) : Prop :=
  ∀ {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}, Ax φ → B.IsUInterpretable I D φ

lemma isSoundBaseInterp_def {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) :
    B.IsSoundBaseInterp I D Ax ↔
      ∀ {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}, Ax φ → B.IsUInterpretable I D φ :=
  Iff.rfl

/-- Sequent-level uniform witnessing statement asserting closed star-calculus term tuples
`s` and `t` witnessing `Γ ⊢ φ` in `(I, D)`. -/
def IsUSequentWitnessed {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (Γ : List (SrcFormula L Δ)) (φ : SrcFormula L Δ) : Prop :=
  ∃ (s : ClosedStarTermTuple C
        (funTuple (B.uCtxPosTypes Γ ++ B.negTypesF φ) (starTuple (B.uCtxNegTypes Γ))))
    (t : ClosedStarTermTuple C (funTuple (B.uCtxPosTypes Γ) (B.posTypesF φ))),
    ∀ (env : SrcEnv M Δ) (p : TupleVal G (B.uCtxPosTypes Γ)) (d : TupleVal G (B.negTypesF φ)),
      D.tupleMem p → D.tupleMem d →
      B.uCtxInterp Γ env p (TupleVal.applyTuple (s.eval I) (TupleVal.append p d)) →
      B.uInterp φ env (TupleVal.applyTuple (t.eval I) p) d

lemma isUSequentWitnessed_def {C : StarType W → Type c} (I : StarTargetInterp G C)
    (D : WitDomain I) (Γ : List (SrcFormula L Δ)) (φ : SrcFormula L Δ) :
    B.IsUSequentWitnessed I D Γ φ ↔
      ∃ (s : ClosedStarTermTuple C
            (funTuple (B.uCtxPosTypes Γ ++ B.negTypesF φ) (starTuple (B.uCtxNegTypes Γ))))
        (t : ClosedStarTermTuple C (funTuple (B.uCtxPosTypes Γ) (B.posTypesF φ))),
        ∀ (env : SrcEnv M Δ) (p : TupleVal G (B.uCtxPosTypes Γ)) (d : TupleVal G (B.negTypesF φ)),
          D.tupleMem p → D.tupleMem d →
          B.uCtxInterp Γ env p (TupleVal.applyTuple (s.eval I) (TupleVal.append p d)) →
          B.uInterp φ env (TupleVal.applyTuple (t.eval I) p) d := Iff.rfl

private lemma cast_starTermTuple_cons {C : StarType W → Type c} {Γ : List (StarType W)}
    {τ : StarType W} {σs τs : List (StarType W)} (h : σs = τs)
    (u : StarTerm C Γ τ) (ts : StarTermTuple C Γ σs) :
    cast (congrArg (StarTermTuple C Γ) (congrArg (τ :: ·) h)) (StarTermTuple.cons u ts) =
      StarTermTuple.cons u (cast (congrArg (StarTermTuple C Γ) h) ts) := by
  subst h; rfl

private theorem eval_cast_funTuple_nil {C : StarType W → Type c} (I : StarTargetInterp G C)
    (τs : List (StarType W)) (t : ClosedStarTermTuple C (funTuple [] τs)) :
    (cast (congrArg (ClosedStarTermTuple C) (funTuple_nil_left τs)) t).eval I =
      TupleVal.applyTuple (t.eval I) (PUnit.unit : TupleVal G []) := by
  induction τs with
  | nil => cases t; rfl
  | cons τ τs ih =>
    cases t with
    | cons u ts =>
      have hcast :
          cast (congrArg (ClosedStarTermTuple C) (funTuple_nil_left (τ :: τs)))
            (StarTermTuple.cons u ts) =
            StarTermTuple.cons u
              (cast (congrArg (ClosedStarTermTuple C) (funTuple_nil_left τs)) ts) :=
        cast_starTermTuple_cons (funTuple_nil_left τs) u ts
      exact (congrArg (ClosedStarTermTuple.eval I) hcast).trans
        (congrArg (Prod.mk (u.eval I PUnit.unit)) (ih ts))

/-- A sequent with empty antecedent that is uniformly witnessed yields
$\mathcal{U}$-interpretability of its succedent. -/
theorem isUInterpretable_of_sequentWitnessed_nil {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I} {φ : SrcFormula L Δ}
    (h : B.IsUSequentWitnessed I D [] φ) :
    B.IsUInterpretable I D φ := by
  rcases h with ⟨_, t, ht⟩
  have hfun : funTuple ([] : List (StarType W)) (B.posTypesF φ) = B.posTypesF φ :=
    funTuple_nil_left (B.posTypesF φ)
  refine ⟨cast (congrArg (ClosedStarTermTuple C) hfun) t, fun env d hd ↦ ?_⟩
  have hres := ht env PUnit.unit d trivial hd trivial
  rw [eval_cast_funTuple_nil I (B.posTypesF φ) t]
  exact hres

end UniformCore

end BaseInterp

/-! ### Conjunction lists and relativization to type-informative predicates -/

namespace SrcFormula

section Relativize

variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {σ : FiniteType L.Ground}

/-- Right-nested conjunction of a list of source formulas, with empty list interpreted as `top`. -/
def andList : List (SrcFormula L Δ) → SrcFormula L Δ
  | [] => .top
  | φ :: rest => .and φ (andList rest)

@[simp] lemma andList_nil : (SrcFormula.andList [] : SrcFormula L Δ) = .top := rfl

@[simp] lemma andList_cons (φ : SrcFormula L Δ) (rest : List (SrcFormula L Δ)) :
    SrcFormula.andList (φ :: rest) = .and φ (SrcFormula.andList rest) := rfl

/-- Relativization $A^{\mathcal{I}}$ of a formula `A` of `L` to the type-informative predicates
of `L.withTypePreds`. -/
def relativize : {Δ : List (FiniteType L.Ground)} →
    SrcFormula L Δ → SrcFormula L.withTypePreds Δ
  | _, .bot => .bot
  | _, .eq t u => .eq t.toWithTypePreds u.toWithTypePreds
  | _, .rel r args => .rel (.inl r) args.toWithTypePreds
  | _, .and φ ψ => .and φ.relativize ψ.relativize
  | _, .imp φ ψ => .imp φ.relativize ψ.relativize
  | _, .all σ φ => .all σ (.imp (.typePred σ (.var .here)) φ.relativize)
  | _, .ex σ φ => .ex σ (.and (.typePred σ (.var .here)) φ.relativize)

@[simp] lemma relativize_bot : (SrcFormula.bot : SrcFormula L Δ).relativize = .bot := rfl

@[simp] lemma relativize_eq (t u : SrcTerm L Δ σ) :
    (SrcFormula.eq t u).relativize = .eq t.toWithTypePreds u.toWithTypePreds := rfl

@[simp] lemma relativize_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) :
    (SrcFormula.rel r args).relativize = .rel (.inl r) args.toWithTypePreds := rfl

@[simp] lemma relativize_and (φ ψ : SrcFormula L Δ) :
    (φ.and ψ).relativize = φ.relativize.and ψ.relativize := rfl

@[simp] lemma relativize_imp (φ ψ : SrcFormula L Δ) :
    (φ.imp ψ).relativize = φ.relativize.imp ψ.relativize := rfl

@[simp] lemma relativize_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    (SrcFormula.all σ φ).relativize =
      .all σ (.imp (.typePred σ (.var .here)) φ.relativize) := rfl

@[simp] lemma relativize_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    (SrcFormula.ex σ φ).relativize =
      .ex σ (.and (.typePred σ (.var .here)) φ.relativize) := rfl

/-- Relativization commutes with variable renaming. -/
@[simp] theorem relativize_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    (φ.rename ρ).relativize =
      SrcFormula.rename (L := L.withTypePreds) ρ φ.relativize := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq _ _ => simp
  | rel r args =>
    simp only [SrcFormula.rename_rel, relativize_rel, SrcTermTuple.toWithTypePreds_rename]
    exact (SrcFormula.rename_rel (L := L.withTypePreds) ρ (.inl r) args.toWithTypePreds).symm
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all σ _ ih | ex σ _ ih => simp [ih]

/-- Relativization commutes with single-binder weakening. -/
@[simp] theorem relativize_weaken (φ : SrcFormula L Γ) :
    (φ.weaken (σ := σ)).relativize =
      SrcFormula.weaken (L := L.withTypePreds) (σ := σ) φ.relativize :=
  relativize_rename SrcRen.shift φ

/-- Relativization commutes with simultaneous substitution. -/
@[simp] theorem relativize_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    (φ.subst θ).relativize =
      SrcFormula.subst (L := L.withTypePreds) (SrcSubst.toWithTypePreds θ) φ.relativize := by
  induction φ generalizing Δ with
  | bot => rfl
  | eq _ _ => simp
  | rel r args =>
    simp only [SrcFormula.subst_rel, relativize_rel, SrcTermTuple.toWithTypePreds_subst]
    exact (SrcFormula.subst_rel (L := L.withTypePreds)
      (SrcSubst.toWithTypePreds θ) (.inl r) args.toWithTypePreds).symm
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all σ _ ih =>
    simp only [SrcFormula.subst_all, relativize_all, SrcFormula.subst_imp,
      SrcFormula.subst_typePred, SrcTerm.subst_var, SrcSubst.lift_here, ih]
    congr 3
    funext _ v
    exact SrcSubst.toWithTypePreds_lift (σ := σ) θ v
  | ex σ _ ih =>
    simp only [SrcFormula.subst_ex, relativize_ex, SrcFormula.subst_and,
      SrcFormula.subst_typePred, SrcTerm.subst_var, SrcSubst.lift_here, ih]
    congr 3
    funext _ v
    exact SrcSubst.toWithTypePreds_lift (σ := σ) θ v

/-- Relativization commutes with head-variable term substitution. -/
@[simp] theorem relativize_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    (φ.subst0 t).relativize =
      SrcFormula.subst0 (L := L.withTypePreds) φ.relativize t.toWithTypePreds := by
  rw [subst0_def, subst0_def, relativize_subst]
  congr 1
  funext _ v
  exact SrcSubst.toWithTypePreds_single t v

/-- On quantifier-free formulas, relativization coincides with the plain language embedding
`SrcFormula.toWithTypePreds`. -/
theorem relativize_of_isQuantifierFree {φ : SrcFormula L Δ} (hqf : φ.IsQuantifierFree) :
    φ.relativize = φ.toWithTypePreds := by
  induction φ with
  | bot | eq _ _ | rel _ _ => rfl
  | and _ _ ihφ ihψ | imp _ _ ihφ ihψ =>
    simp [ihφ hqf.1, ihψ hqf.2]
  | all _ _ _ | ex _ _ _ => cases hqf

end Relativize

end SrcFormula

namespace BaseInterp

section TypeInformativeCore

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- Positive witnessing types of `SrcFormula.andList Γ` match `uCtxPosTypes Γ`. -/
@[simp] theorem posTypesF_andList {Δ : List (FiniteType L.Ground)} (B : BaseInterp L M W G)
    (Γ : List (SrcFormula L Δ)) :
    B.posTypesF (SrcFormula.andList Γ) = B.uCtxPosTypes Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

/-- Negative witnessing types of `SrcFormula.andList Γ` match `uCtxNegTypes Γ`. -/
@[simp] theorem negTypesF_andList {Δ : List (FiniteType L.Ground)} (B : BaseInterp L M W G)
    (Γ : List (SrcFormula L Δ)) :
    B.negTypesF (SrcFormula.andList Γ) = B.uCtxNegTypes Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

/-- Positive witnessing star-type tuple $\boldsymbol{\tau}_\sigma^+$ of the type-informative
predicate $I_\sigma$. -/
def typePosTypes (σ : FiniteType L.Ground) : List (StarType W) :=
  B.posTypes (.inr σ)

/-- Negative witnessing star-type tuple $\boldsymbol{\tau}_\sigma^-$ of the type-informative
predicate $I_\sigma$. -/
def typeNegTypes (σ : FiniteType L.Ground) : List (StarType W) :=
  B.negTypes (.inr σ)

/-- Information relation $\langle I_\sigma(x) \rangle^{\boldsymbol{p}}_{\boldsymbol{q}}$ for the
type-informative predicate at finite type `σ`. -/
def typeRel (σ : FiniteType L.Ground) (x : M.carrier σ)
    (p : TupleVal G (B.typePosTypes σ)) (q : TupleVal G (B.typeNegTypes σ)) : Prop :=
  B.relInterp (.inr σ) (x, PUnit.unit) p q

@[simp] lemma typePosTypes_def (σ : FiniteType L.Ground) :
    B.typePosTypes σ = B.posTypes (.inr σ) := rfl

@[simp] lemma typeNegTypes_def (σ : FiniteType L.Ground) :
    B.typeNegTypes σ = B.negTypes (.inr σ) := rfl

@[simp] lemma typeRel_def (σ : FiniteType L.Ground) (x : M.carrier σ)
    (p : TupleVal G (B.typePosTypes σ)) (q : TupleVal G (B.typeNegTypes σ)) :
    B.typeRel σ x p q = B.relInterp (.inr σ) (x, PUnit.unit) p q := rfl

/-- Type `σ` carries no positive witnesses under `B`. -/
def TypeHasNoPosWit (σ : FiniteType L.Ground) : Prop := B.typePosTypes σ = []

/-- Type `σ` carries no negative witnesses under `B`. -/
def TypeHasNoNegWit (σ : FiniteType L.Ground) : Prop := B.typeNegTypes σ = []

/-- Type `σ` is witness-free under `B`. -/
def TypeIsWitFree (σ : FiniteType L.Ground) : Prop :=
  B.TypeHasNoPosWit σ ∧ B.TypeHasNoNegWit σ

@[simp] lemma typeHasNoPosWit_iff (σ : FiniteType L.Ground) :
    B.TypeHasNoPosWit σ ↔ B.typePosTypes σ = [] := Iff.rfl

@[simp] lemma typeHasNoNegWit_iff (σ : FiniteType L.Ground) :
    B.TypeHasNoNegWit σ ↔ B.typeNegTypes σ = [] := Iff.rfl

@[simp] lemma typeIsWitFree_iff (σ : FiniteType L.Ground) :
    B.TypeIsWitFree σ ↔ B.typePosTypes σ = [] ∧ B.typeNegTypes σ = [] := Iff.rfl

/-- Positive witnessing star-type tuple of `φ` under the $\mathcal{I}$-interpretation. -/
def iPosTypes {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : List (StarType W) :=
  B.posTypesF φ.relativize

/-- Negative witnessing star-type tuple of `φ` under the $\mathcal{I}$-interpretation. -/
def iNegTypes {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : List (StarType W) :=
  B.negTypesF φ.relativize

/-- The type-informative ($\mathcal{I}$-)interpretation
$|A|^{\boldsymbol{p}}_{\boldsymbol{q}} :=
\langle A^{\mathcal{I}} \rangle^{\boldsymbol{p}}_{\boldsymbol{q}}$. -/
def iInterp {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.iPosTypes φ)) (q : TupleVal G (B.iNegTypes φ)) : Prop :=
  B.uInterp φ.relativize env p q

@[simp] lemma iPosTypes_def {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.iPosTypes φ = B.posTypesF φ.relativize := rfl

@[simp] lemma iNegTypes_def {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.iNegTypes φ = B.negTypesF φ.relativize := rfl

@[simp] lemma iInterp_def {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
    (env : SrcEnv M Δ) (p : TupleVal G (B.iPosTypes φ)) (q : TupleVal G (B.iNegTypes φ)) :
    B.iInterp φ env p q = B.uInterp φ.relativize env p q := rfl

/-- A formula has no positive $\mathcal{I}$-witnesses when `B.iPosTypes φ = []`. -/
def HasNoPosIWit {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : Prop :=
  B.iPosTypes φ = []

/-- A formula has no negative $\mathcal{I}$-witnesses when `B.iNegTypes φ = []`. -/
def HasNoNegIWit {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : Prop :=
  B.iNegTypes φ = []

/-- A formula is $\mathcal{I}$-witness-free when it has neither positive nor negative
$\mathcal{I}$-witnesses. -/
def IsIWitFree {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : Prop :=
  B.HasNoPosIWit φ ∧ B.HasNoNegIWit φ

@[simp] lemma hasNoPosIWit_iff {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.HasNoPosIWit φ ↔ B.iPosTypes φ = [] := Iff.rfl

@[simp] lemma hasNoNegIWit_iff {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.HasNoNegIWit φ ↔ B.iNegTypes φ = [] := Iff.rfl

@[simp] lemma isIWitFree_iff {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.IsIWitFree φ ↔ B.iPosTypes φ = [] ∧ B.iNegTypes φ = [] := Iff.rfl

/-- The closed application-closure sentence
$\forall x^\sigma \forall f^{\sigma \to \tau}
(I_\sigma(x) \land I_{\sigma \to \tau}(f) \to I_\tau(f x))$ in `L.withTypePreds`. -/
def appClosureSentence (L : FiniteTypeLang.{u, v, w}) (σ τ : FiniteType L.Ground) :
    SrcFormula L.withTypePreds [] :=
  .all σ (.all (.arrow σ τ)
    (.imp
      (.and (.typePred σ (.var (.there .here))) (.typePred (.arrow σ τ) (.var .here)))
      (.typePred τ (.app (.var .here) (.var (.there .here))))))

lemma appClosureSentence_def (L : FiniteTypeLang.{u, v, w}) (σ τ : FiniteType L.Ground) :
    appClosureSentence L σ τ =
      .all σ (.all (.arrow σ τ)
        (.imp
          (.and (.typePred σ (.var (.there .here))) (.typePred (.arrow σ τ) (.var .here)))
          (.typePred τ (.app (.var .here) (.var (.there .here)))))) := rfl

/-- A base interpretation of `L.withTypePreds` is type-informative in `(I, D)` if every constant
of `L` (language constants, ground defaults, and combinators `K` and `S`) satisfies its
type-informative predicate $\mathcal{U}$-interpretably, and application preserves type-informative
predicates $\mathcal{U}$-interpretably at every arrow type. -/
structure IsTypeInformativeBaseInterp {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I) : Prop where
  /-- Every language constant `c : L.Const σ` satisfies `I_σ(c)` $\mathcal{U}$-interpretably. -/
  const_interp : ∀ {σ : FiniteType L.Ground} (k : L.Const σ),
    B.IsUInterpretable I D (SrcFormula.typePred σ (SrcTerm.const (Γ := []) k))
  /-- Every distinguished ground default `e_X` satisfies `I_X(e_X)` $\mathcal{U}$-interpretably. -/
  defaultGround_interp : ∀ (X : L.Ground),
    B.IsUInterpretable I D
      (SrcFormula.typePred (.ground X) (SrcTerm.defaultGround (L := L.withTypePreds) (Γ := []) X))
  /-- Every `K`-combinator satisfies its type-informative predicate $\mathcal{U}$-interpretably. -/
  combK_interp : ∀ (ρ σ : FiniteType L.Ground),
    B.IsUInterpretable I D
      (SrcFormula.typePred (.arrow ρ (.arrow σ ρ))
        (SrcTerm.combK (L := L.withTypePreds) (Γ := [])))
  /-- Every `S`-combinator satisfies its type-informative predicate $\mathcal{U}$-interpretably. -/
  combS_interp : ∀ (ρ σ γ : FiniteType L.Ground),
    B.IsUInterpretable I D
      (SrcFormula.typePred (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
        (SrcTerm.combS (L := L.withTypePreds) (Γ := [])))
  /-- Application preserves type-informative predicates $\mathcal{U}$-interpretably. -/
  app_interp : ∀ (σ τ : FiniteType L.Ground),
    B.IsUInterpretable I D (appClosureSentence L σ τ)

/-- The closed sentence $\forall \boldsymbol{x}^{\boldsymbol{\sigma}}
(I_{\boldsymbol{\sigma}}(\boldsymbol{x}) \to A(\boldsymbol{x})^{\mathcal{I}})$ of
`L.withTypePreds` whose $\mathcal{U}$-interpretability defines $\mathcal{I}$-interpretability
of `φ : SrcFormula L Δ`. -/
def iClosureSentence {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    SrcFormula L.withTypePreds [] :=
  SrcFormula.forAllList (L := L.withTypePreds)
    (.imp (SrcFormula.andList (SrcFormula.typePredCtx Δ)) φ.relativize)

lemma iClosureSentence_def {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    iClosureSentence φ =
      SrcFormula.forAllList (L := L.withTypePreds)
        (.imp (SrcFormula.andList (SrcFormula.typePredCtx Δ)) φ.relativize) := rfl

/-- A source formula `φ` of `L` is $\mathcal{I}$-interpretable in `(I, D)` if its type-guarded
relativized universal closure `iClosureSentence φ` is $\mathcal{U}$-interpretable in `(I, D)`. -/
def IsIInterpretable {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) : Prop :=
  B.IsUInterpretable I D (iClosureSentence φ)

lemma isIInterpretable_def {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.IsIInterpretable I D φ ↔ B.IsUInterpretable I D (iClosureSentence φ) := Iff.rfl

/-- A base interpretation of `L.withTypePreds` is a sound type-informative base interpretation for
the axiom family `Ax` if it is type-informative and every axiom in `Ax` is
$\mathcal{I}$-interpretable in `(I, D)`. -/
def IsISoundBaseInterp {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) : Prop :=
  B.IsTypeInformativeBaseInterp I D ∧
    ∀ {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}, Ax φ → B.IsIInterpretable I D φ

lemma isISoundBaseInterp_def {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) :
    B.IsISoundBaseInterp I D Ax ↔
      B.IsTypeInformativeBaseInterp I D ∧
        ∀ {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ}, Ax φ → B.IsIInterpretable I D φ :=
  Iff.rfl

end TypeInformativeCore

end BaseInterp

end FunctionalInterpretation
