module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.BooleanDisjunction

/-!
# Canonical Interpretation of Function Types and Joining of Bounds

This module formalizes Section 5 of the type-informative functional interpretation framework:
canonical extension of ground type-informative interpretations to all finite types, characteristic
equivalence for function types, verification of type-informativeness for application, combinators,
and conditionals, and recursive extension of joining of bounds to canonical function types.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z a b c

/-! ### Canonical interpretation of function types -/

section CanonicalDef

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- Pair `(canonicalTypePos σ, canonicalTypeNeg σ)` of positive and negative witnessing star-type
tuples for the canonical type-informative interpretation extended from ground types. -/
@[reducible]
def canonicalTypePosNeg (tPosG tNegG : L.Ground → List (StarType W)) :
    FiniteType L.Ground → List (StarType W) × List (StarType W)
  | .ground X => (tPosG X, tNegG X)
  | .arrow ρ σ =>
      let pnρ := canonicalTypePosNeg tPosG tNegG ρ
      let pnσ := canonicalTypePosNeg tPosG tNegG σ
      (funTuple pnρ.1 pnσ.1 ++ funTuple (pnρ.1 ++ pnσ.2) (starTuple pnρ.2),
        pnρ.1 ++ pnσ.2)

/-- Positive witnessing star-type tuple $\boldsymbol{\tau}_\sigma^+$ of the canonical
type-informative interpretation. -/
abbrev canonicalTypePos (tPosG tNegG : L.Ground → List (StarType W))
    (σ : FiniteType L.Ground) : List (StarType W) :=
  (canonicalTypePosNeg tPosG tNegG σ).1

/-- Negative witnessing star-type tuple $\boldsymbol{\tau}_\sigma^-$ of the canonical
type-informative interpretation. -/
abbrev canonicalTypeNeg (tPosG tNegG : L.Ground → List (StarType W))
    (σ : FiniteType L.Ground) : List (StarType W) :=
  (canonicalTypePosNeg tPosG tNegG σ).2

lemma canonicalTypePos_ground (tPosG tNegG : L.Ground → List (StarType W)) (X : L.Ground) :
    canonicalTypePos tPosG tNegG (.ground X) = tPosG X := rfl

lemma canonicalTypePos_arrow (tPosG tNegG : L.Ground → List (StarType W))
    (ρ σ : FiniteType L.Ground) :
    canonicalTypePos tPosG tNegG (.arrow ρ σ) =
      funTuple (canonicalTypePos tPosG tNegG ρ) (canonicalTypePos tPosG tNegG σ) ++
        funTuple (canonicalTypePos tPosG tNegG ρ ++ canonicalTypeNeg tPosG tNegG σ)
          (starTuple (canonicalTypeNeg tPosG tNegG ρ)) := rfl

lemma canonicalTypeNeg_ground (tPosG tNegG : L.Ground → List (StarType W)) (X : L.Ground) :
    canonicalTypeNeg tPosG tNegG (.ground X) = tNegG X := rfl

lemma canonicalTypeNeg_arrow (tPosG tNegG : L.Ground → List (StarType W))
    (ρ σ : FiniteType L.Ground) :
    canonicalTypeNeg tPosG tNegG (.arrow ρ σ) =
      canonicalTypePos tPosG tNegG ρ ++ canonicalTypeNeg tPosG tNegG σ := rfl

/-- Canonical information relation
$\langle \mathcal{I}_\sigma(x) \rangle^{\boldsymbol{p}}_{\boldsymbol{q}}$ extended from ground
specifications `tRelG` to all finite types. -/
def canonicalTypeRel (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) :
    (σ : FiniteType L.Ground) → M.carrier σ →
    TupleVal G (canonicalTypePos tPosG tNegG σ) →
    TupleVal G (canonicalTypeNeg tPosG tNegG σ) → Prop
  | .ground X, x, p, q => tRelG X x p q
  | .arrow ρ σ, h, fg, ad =>
      ∀ x : M.carrier ρ,
        (∀ pb : TupleVal G (canonicalTypeNeg tPosG tNegG ρ),
          TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
            canonicalTypeRel tPosG tNegG tRelG ρ x (TupleVal.splitLeft ad) pb) →
        canonicalTypeRel tPosG tNegG tRelG σ (M.app h x)
          (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad)

@[simp] lemma canonicalTypeRel_ground (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (X : L.Ground) (x : M.carrier (.ground X))
    (p : TupleVal G (tPosG X)) (q : TupleVal G (tNegG X)) :
    canonicalTypeRel tPosG tNegG tRelG (.ground X) x p q = tRelG X x p q := rfl

@[simp] lemma canonicalTypeRel_arrow (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (ρ σ : FiniteType L.Ground) (h : M.carrier (.arrow ρ σ))
    (fg : TupleVal G (canonicalTypePos tPosG tNegG (.arrow ρ σ)))
    (ad : TupleVal G (canonicalTypeNeg tPosG tNegG (.arrow ρ σ))) :
    canonicalTypeRel tPosG tNegG tRelG (.arrow ρ σ) h fg ad =
      (∀ x : M.carrier ρ,
        (∀ pb : TupleVal G (canonicalTypeNeg tPosG tNegG ρ),
          TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
            canonicalTypeRel tPosG tNegG tRelG ρ x (TupleVal.splitLeft ad) pb) →
        canonicalTypeRel tPosG tNegG tRelG σ (M.app h x)
          (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad)) := rfl

namespace BaseInterp

/-- The canonical base interpretation of `L.withTypePreds` extending `B₀` on `L` and a ground
type-informative specification `(tPosG, tNegG, tRelG)` to all finite types. -/
def canonicalTypeBase (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) :
    BaseInterp L.withTypePreds M.toWithTypePreds W G where
  posTypes := Sum.elim B₀.posTypes (canonicalTypePos tPosG tNegG)
  negTypes := Sum.elim B₀.negTypes (canonicalTypeNeg tPosG tNegG)
  relInterp
    | .inl r, args, p, q => B₀.relInterp r args p q
    | .inr σ, args, p, q => canonicalTypeRel tPosG tNegG tRelG σ args.1 p q

@[simp] lemma canonicalTypeBase_posTypes_inl (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) (r : L.Rel) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).posTypes (.inl r) = B₀.posTypes r := rfl

@[simp] lemma canonicalTypeBase_negTypes_inl (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) (r : L.Rel) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).negTypes (.inl r) = B₀.negTypes r := rfl

@[simp] lemma canonicalTypeBase_relInterp_inl (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (r : L.Rel) (args : SrcTupleVal M.carrier (L.relArity r))
    (p : TupleVal G (B₀.posTypes r)) (q : TupleVal G (B₀.negTypes r)) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).relInterp (.inl r) args p q =
      B₀.relInterp r args p q := rfl

lemma canonicalTypeBase_typePosTypes (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) (σ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).typePosTypes σ =
      canonicalTypePos tPosG tNegG σ := rfl

lemma canonicalTypeBase_typeNegTypes (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) (σ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).typeNegTypes σ =
      canonicalTypeNeg tPosG tNegG σ := rfl

@[simp] lemma canonicalTypeBase_typeRel (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (σ : FiniteType L.Ground) (x : M.carrier σ)
    (p : TupleVal G (canonicalTypePos tPosG tNegG σ))
    (q : TupleVal G (canonicalTypeNeg tPosG tNegG σ)) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).typeRel σ x p q =
      canonicalTypeRel tPosG tNegG tRelG σ x p q := rfl

@[simp] lemma canonicalTypeBase_typeRel_ground (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (X : L.Ground) (x : M.carrier (.ground X))
    (p : TupleVal G (tPosG X)) (q : TupleVal G (tNegG X)) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).typeRel (.ground X) x p q =
      tRelG X x p q := rfl

lemma canonicalTypeBase_typeRel_arrow (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (ρ σ : FiniteType L.Ground) (h : M.carrier (.arrow ρ σ))
    (fg : TupleVal G (canonicalTypePos tPosG tNegG (.arrow ρ σ)))
    (ad : TupleVal G (canonicalTypeNeg tPosG tNegG (.arrow ρ σ))) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).typeRel (.arrow ρ σ) h fg ad =
      (∀ x : M.carrier ρ,
        (∀ pb : TupleVal G (canonicalTypeNeg tPosG tNegG ρ),
          TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
            (canonicalTypeBase B₀ tPosG tNegG tRelG).typeRel ρ x (TupleVal.splitLeft ad) pb) →
        (canonicalTypeBase B₀ tPosG tNegG tRelG).typeRel σ (M.app h x)
          (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad)) := rfl

@[simp] lemma canonicalTypeBase_restrict (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).restrict = B₀ := by
  cases B₀
  rfl

end BaseInterp

end CanonicalDef

/-! ### Characteristic equivalence for canonical function types -/

section CharacteristicEquiv

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- The characteristic equivalence sentence
$\forall h^{\sigma \to \tau} (\mathcal{I}_{\sigma \to \tau}(h) \leftrightarrow
\forall x^\sigma (\mathcal{I}_\sigma(x) \to \mathcal{I}_\tau(hx)))$. -/
def canonicalEquivSentence (L : FiniteTypeLang.{u, v, w}) (σ τ : FiniteType L.Ground) :
    SrcFormula L.withTypePreds [] :=
  .all (.arrow σ τ)
    (SrcFormula.iff
      (.typePred (.arrow σ τ) (.var .here))
      (.all σ (.imp (.typePred σ (.var .here))
        (.typePred τ (.app (.var (.there .here)) (.var .here))))))

lemma canonicalEquivSentence_def (L : FiniteTypeLang.{u, v, w}) (σ τ : FiniteType L.Ground) :
    canonicalEquivSentence L σ τ =
      .all (.arrow σ τ)
        (SrcFormula.iff
          (.typePred (.arrow σ τ) (.var .here))
          (.all σ (.imp (.typePred σ (.var .here))
            (.typePred τ (.app (.var (.there .here)) (.var .here)))))) := rfl

namespace BaseInterp

private lemma eval_append_splitLeft {C : StarType W → Type c} (I : StarTargetInterp G C)
    {αs βs : List (StarType W)} (x : ClosedStarTermTuple C αs) (y : ClosedStarTermTuple C βs) :
    TupleVal.splitLeft (ClosedStarTermTuple.eval I (StarTermTuple.append x y)) = x.eval I := by
  let γ₀ : TupleVal G [] := PUnit.unit
  change TupleVal.splitLeft (StarTermTuple.eval I (StarTermTuple.append x y) γ₀) =
    StarTermTuple.eval I x γ₀
  rw [StarTermTuple.eval_append, TupleVal.splitLeft_append]

private lemma eval_append_splitRight {C : StarType W → Type c} (I : StarTargetInterp G C)
    {αs βs : List (StarType W)} (x : ClosedStarTermTuple C αs) (y : ClosedStarTermTuple C βs) :
    TupleVal.splitRight (ClosedStarTermTuple.eval I (StarTermTuple.append x y)) = y.eval I := by
  let γ₀ : TupleVal G [] := PUnit.unit
  change TupleVal.splitRight (StarTermTuple.eval I (StarTermTuple.append x y) γ₀) =
    StarTermTuple.eval I y γ₀
  rw [StarTermTuple.eval_append, TupleVal.splitRight_append]

private def emptyTupleVal : TupleVal G ([] : List (StarType W)) := PUnit.unit

private lemma applyTuple_eval_lamsTuple_closed {C : StarType W → Type c}
    (I : StarTargetInterp G C) {σs τs : List (StarType W)}
    (ts : StarTermTuple C (σs.reverseAux []) τs) (a : TupleVal G σs) :
    TupleVal.applyTuple (ClosedStarTermTuple.eval I (StarTermTuple.lamsTuple ts)) a =
      ts.eval I (TupleVal.appendRev a emptyTupleVal) :=
  ClosedStarTermTuple.eval_lamsTuple I ts a

private lemma eval_cast_closed {C : StarType W → Type c} (I : StarTargetInterp G C)
    {σs τs : List (StarType W)} (h : σs = τs) (u : ClosedStarTermTuple C σs) :
    (cast (congrArg (ClosedStarTermTuple C) h) u).eval I =
      cast (congrArg (TupleVal G) h) (u.eval I) := by
  subst h; rfl

private lemma applyTuple_cast_cod {αs βs₁ βs₂ : List (StarType W)} (h : βs₁ = βs₂)
    (fs : TupleVal G (funTuple αs βs₁)) (z : TupleVal G αs) :
    TupleVal.applyTuple (cast (congrArg (fun τs ↦ TupleVal G (funTuple αs τs)) h) fs) z =
      cast (congrArg (TupleVal G) h) (TupleVal.applyTuple fs z) := by
  subst h; rfl

private lemma applyTuple_cast_dom {αs₁ αs₂ βs : List (StarType W)} (h : αs₁ = αs₂)
    (fs : TupleVal G (funTuple αs₁ βs)) (z : TupleVal G αs₂) :
    TupleVal.applyTuple (cast (congrArg (fun τs ↦ TupleVal G (funTuple τs βs)) h) fs) z =
      TupleVal.applyTuple fs (cast (congrArg (TupleVal G) h.symm) z) := by
  subst h; rfl

/-- Under the canonical extension, the characteristic equivalence sentence
`canonicalEquivSentence L σ τ` is $\mathcal{U}$-interpretable in `(I, D)`. -/
theorem canonicalTypeBase_ii_equiv_isUInterpretable (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ τ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (canonicalEquivSentence L σ τ) := by
  let B := canonicalTypeBase B₀ tPosG tNegG tRelG
  let P := canonicalTypePos tPosG tNegG (.arrow σ τ)
  let N := canonicalTypeNeg tPosG tNegG (.arrow σ τ)
  let idDir : ClosedStarTermTuple C (funTuple P P ++ funTuple (P ++ N) (starTuple N)) :=
    StarTermTuple.append (ClosedStarTermTuple.idTuple P)
      (ClosedStarTermTuple.compTuple (ClosedStarTermTuple.singletonFunTuple N)
        (ClosedStarTermTuple.projRightTuple P N))
  let wit : ClosedStarTermTuple C
      ((funTuple P P ++ funTuple (P ++ N) (starTuple N)) ++
        (funTuple P P ++ funTuple (P ++ N) (starTuple N))) :=
    StarTermTuple.append idDir idDir
  have hidL_app : ∀ a : TupleVal G P,
      TupleVal.applyTuple (TupleVal.splitLeft (idDir.eval I)) a = a := by
    intro a; rw [eval_append_splitLeft I, ClosedStarTermTuple.eval_idTuple]
  have hidR_app : ∀ ab : TupleVal G (P ++ N),
      TupleVal.applyTuple (TupleVal.splitRight (idDir.eval I)) ab =
        TupleVal.singletonTuple ab.splitRight := by
    intro ab
    rw [eval_append_splitRight I, ClosedStarTermTuple.eval_compTuple]
    conv_lhs => rw [← TupleVal.append_splitLeft_splitRight ab]
    rw [ClosedStarTermTuple.eval_projRightTuple, ClosedStarTermTuple.eval_singletonFunTuple]
  refine ⟨wit, fun env q _ h ↦ ?_⟩
  have hL : TupleVal.splitLeft (wit.eval I) = idDir.eval I :=
    eval_append_splitLeft I idDir idDir
  have hR : TupleVal.splitRight (wit.eval I) = idDir.eval I :=
    eval_append_splitRight I idDir idDir
  let q₁ : TupleVal G (P ++ N) := q.splitLeft
  let q₂ : TupleVal G (P ++ N) := q.splitRight
  change (B.uInterp (.imp (.typePred (.arrow σ τ) (.var .here))
      (.all σ (.imp (.typePred σ (.var .here))
        (.typePred τ (.app (.var (.there .here)) (.var .here))))))
      (h, env) (TupleVal.splitLeft (wit.eval I)) q₁) ∧
    (B.uInterp (.imp (.all σ (.imp (.typePred σ (.var .here))
        (.typePred τ (.app (.var (.there .here)) (.var .here)))))
      (.typePred (.arrow σ τ) (.var .here)))
      (h, env) (TupleVal.splitRight (wit.eval I)) q₂)
  constructor
  · change (∀ pb : TupleVal G N,
        TupleVal.mem pb
          (TupleVal.applyTuple (TupleVal.splitRight (TupleVal.splitLeft (wit.eval I))) q₁) →
          canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) h q₁.splitLeft pb) →
      canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) h
        (TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.splitLeft (wit.eval I))) q₁.splitLeft)
        q₁.splitRight
    erw [hL, hidL_app, hidR_app]
    intro h1
    exact h1 _ ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  · change (∀ pb : TupleVal G N,
        TupleVal.mem pb
          (TupleVal.applyTuple (TupleVal.splitRight (TupleVal.splitRight (wit.eval I))) q₂) →
          canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) h q₂.splitLeft pb) →
      canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) h
        (TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.splitRight (wit.eval I))) q₂.splitLeft)
        q₂.splitRight
    erw [hR, hidL_app, hidR_app]
    intro h2
    exact h2 _ ((TupleVal.mem_singletonTuple _ _).mpr rfl)

end BaseInterp

end CharacteristicEquiv

/-! ### Type-informativeness of the canonical extension -/

section TypeInformativeProps

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

namespace BaseInterp

/-- Under the canonical extension, application closure (`appClosureSentence L σ τ`) is
unconditionally $\mathcal{U}$-interpretable in `(I, D)`. -/
theorem canonicalTypeBase_app_interp (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ τ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D (appClosureSentence L σ τ) := by
  let Pσ := canonicalTypePos tPosG tNegG σ; let Nσ := canonicalTypeNeg tPosG tNegG σ
  let Pτ := canonicalTypePos tPosG tNegG τ; let Nτ := canonicalTypeNeg tPosG tNegG τ
  let Pf := canonicalTypePos tPosG tNegG (.arrow σ τ)
  let Nf := canonicalTypeNeg tPosG tNegG (.arrow σ τ)
  let v₁ := StarTermTuple.varsRevPrefix (C := C) (Pσ ++ Pf) []
  let t : ClosedStarTermTuple C (funTuple (Pσ ++ Pf) Pτ) :=
    StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple v₁.splitRight.splitLeft v₁.splitLeft)
  let v₂ := StarTermTuple.varsRevPrefix (C := C) ((Pσ ++ Pf) ++ Nτ) []
  let a₂ := v₂.splitLeft.splitLeft; let fg₂ := v₂.splitLeft.splitRight; let d₂ := v₂.splitRight
  let qr' : ClosedStarTermTuple C (funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple Nσ ++ starTuple Nf)) :=
    StarTermTuple.lamsTuple (StarTermTuple.append
      (StarTermTuple.applyTermTuple fg₂.splitRight (StarTermTuple.append a₂ d₂))
      (StarTermTuple.singletonTermTuple (StarTermTuple.append a₂ d₂)))
  have hqrTy : funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple Nσ ++ starTuple Nf) =
      funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple (Nσ ++ Nf)) :=
    congrArg (funTuple ((Pσ ++ Pf) ++ Nτ)) (starTuple_append Nσ Nf).symm
  let qr : ClosedStarTermTuple C (funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple (Nσ ++ Nf))) :=
    cast (congrArg (ClosedStarTermTuple C) hqrTy) qr'
  let wit : ClosedStarTermTuple C
      (funTuple (Pσ ++ Pf) Pτ ++ funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple (Nσ ++ Nf))) :=
    StarTermTuple.append t qr
  refine ⟨wit, fun env q _ x f hAnt ↦ ?_⟩
  let q' : TupleVal G ((Pσ ++ Pf) ++ Nτ) := q
  let a := q'.splitLeft.splitLeft; let fg := q'.splitLeft.splitRight; let d := q'.splitRight
  have hqr_eval :
      TupleVal.applyTuple (TupleVal.splitRight (wit.eval I)) q' =
        cast (congrArg (TupleVal G) (starTuple_append Nσ Nf).symm)
          (TupleVal.append (TupleVal.applyTuple fg.splitRight (TupleVal.append a d))
            (TupleVal.singletonTuple (TupleVal.append a d))) := by
    rw [eval_append_splitRight I t qr, eval_cast_closed I hqrTy qr']
    change TupleVal.applyTuple (cast (congrArg (fun τs ↦ TupleVal G
        (funTuple ((Pσ ++ Pf) ++ Nτ) τs)) (starTuple_append Nσ Nf).symm) (qr'.eval I)) q' = _
    rw [applyTuple_cast_cod (starTuple_append Nσ Nf).symm]
    congr 1
    dsimp only [qr', a₂, fg₂, d₂, v₂]
    rw [applyTuple_eval_lamsTuple_closed,
      ← TupleVal.append_splitLeft_splitRight q',
      ← TupleVal.append_splitLeft_splitRight q'.splitLeft]
    simp only [StarTermTuple.eval_append, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight]
    erw [StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append]; rfl
  have ht_eval :
      TupleVal.applyTuple (TupleVal.splitLeft (wit.eval I)) q'.splitLeft =
        TupleVal.applyTuple fg.splitLeft a := by
    rw [eval_append_splitLeft I t qr]
    dsimp only [t, v₁, Pf]
    rw [applyTuple_eval_lamsTuple_closed, ← TupleVal.append_splitLeft_splitRight q'.splitLeft]
    simp only [StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight]
    erw [StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append]; rfl
  have hAnt2 :
      ∀ bd : TupleVal G (Nσ ++ Nf),
        TupleVal.mem bd (cast (congrArg (TupleVal G) (starTuple_append Nσ Nf).symm)
          (TupleVal.append (TupleVal.applyTuple fg.splitRight (TupleVal.append a d))
            (TupleVal.singletonTuple (TupleVal.append a d)))) →
          canonicalTypeRel tPosG tNegG tRelG σ x a bd.splitLeft ∧
            canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) f fg bd.splitRight := by
    intro bd hbd
    rw [← hqr_eval] at hbd
    exact hAnt bd hbd
  change canonicalTypeRel tPosG tNegG tRelG τ (M.app f x)
    (TupleVal.applyTuple (TupleVal.splitLeft (wit.eval I)) q'.splitLeft) d
  rw [ht_eval]
  obtain ⟨b₀, hb₀⟩ :=
    TupleVal.exists_mem (TupleVal.applyTuple fg.splitRight (TupleVal.append a d))
  have hf_rel :
      canonicalTypeRel tPosG tNegG tRelG (.arrow σ τ) f fg (TupleVal.append a d) := by
    have hmem₀ := (TupleVal.mem_append b₀ (TupleVal.append a d) _ _).mpr
      ⟨hb₀, (TupleVal.mem_singletonTuple _ _).mpr rfl⟩
    simpa only [TupleVal.splitRight_append] using (hAnt2 _ hmem₀).2
  rw [canonicalTypeRel_arrow] at hf_rel
  simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hf_rel
  apply hf_rel x
  intro pb hpb
  have hmem_pb := (TupleVal.mem_append pb (TupleVal.append a d) _ _).mpr
    ⟨hpb, (TupleVal.mem_singletonTuple _ _).mpr rfl⟩
  simpa only [TupleVal.splitLeft_append] using (hAnt2 _ hmem_pb).1

/-- Under the canonical extension, the $\Pi$-combinator (`SrcTerm.combK`) satisfies its
type-informative predicate $\mathcal{U}$-interpretably in `(I, D)`. -/
theorem canonicalTypeBase_combK_interp (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (ρ σ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred (.arrow ρ (.arrow σ ρ))
        (SrcTerm.combK (L := L.withTypePreds) (Γ := []))) := by
  let Pρ := canonicalTypePos tPosG tNegG ρ; let Nρ := canonicalTypeNeg tPosG tNegG ρ
  let Pσ := canonicalTypePos tPosG tNegG σ; let Nσ := canonicalTypeNeg tPosG tNegG σ
  let Γ₁ := Pρ.reverseAux []
  let fInner : StarTermTuple C Γ₁ (funTuple Pσ Pρ) :=
    StarTermTuple.lamsTuple (Γ := Γ₁) (σs := Pσ) ((StarTermTuple.varsRevPrefix Pρ []).weakenRev Pσ)
  let gInner : StarTermTuple C Γ₁ (funTuple (Pσ ++ Nρ) (starTuple Nσ)) :=
    StarTermTuple.defaultTermTuple _
  let fK : ClosedStarTermTuple C (funTuple Pρ (canonicalTypePos tPosG tNegG (.arrow σ ρ))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append fInner gInner)
  let gK : ClosedStarTermTuple C (funTuple (Pρ ++ (Pσ ++ Nρ)) (starTuple Nρ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
      (StarTermTuple.varsRevPrefix (C := C) (Pρ ++ (Pσ ++ Nρ)) []).splitRight.splitRight)
  let wit : ClosedStarTermTuple C (canonicalTypePos tPosG tNegG (.arrow ρ (.arrow σ ρ))) :=
    StarTermTuple.append fK gK
  refine ⟨wit, fun env q _ ↦ ?_⟩
  let q' : TupleVal G (canonicalTypeNeg tPosG tNegG (.arrow ρ (.arrow σ ρ))) := q
  let a := q'.splitLeft; let d' := q'.splitRight.splitRight
  have hK_eval_r :
      TupleVal.applyTuple
          (TupleVal.splitRight (σs := funTuple Pρ (canonicalTypePos tPosG tNegG (.arrow σ ρ)))
            (wit.eval I)) q' =
        TupleVal.singletonTuple d' := by
    rw [eval_append_splitRight I fK gK]
    dsimp only [gK, Pρ, Nρ, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_singletonTermTuple,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_splitRight,
      ← TupleVal.append_splitLeft_splitRight q',
      ← TupleVal.append_splitLeft_splitRight q'.splitRight, StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitRight_append]; rfl
  have hK_eval_l :
      TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple
          (TupleVal.splitLeft (σs := funTuple Pρ (canonicalTypePos tPosG tNegG (.arrow σ ρ)))
            (wit.eval I)) a)) q'.splitRight.splitLeft = a := by
    rw [eval_append_splitLeft I fK gK]
    dsimp only [fK, fInner, gInner, Pρ, Nρ, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]
  change canonicalTypeRel tPosG tNegG tRelG (.arrow ρ (.arrow σ ρ)) M.combKVal (wit.eval I) q'
  rw [canonicalTypeRel_arrow]; intro x hx
  rw [canonicalTypeRel_arrow]; intro y _
  rw [M.app_combKVal, hK_eval_l]
  rw [hK_eval_r] at hx
  exact hx d' ((TupleVal.mem_singletonTuple _ _).mpr rfl)

private def combSF3 {C : StarType W → Type c}
    (P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ : List (StarType W))
    (a₁ : StarTermTuple C (P₂.reverseAux (P₁.reverseAux []))
      (funTuple Pγ (funTuple Pσ Pρ ++ funTuple (Pσ ++ Nρ) (starTuple Nσ)) ++
        funTuple (Pγ ++ (Pσ ++ Nρ)) (starTuple Nγ)))
    (a₂ : StarTermTuple C (P₂.reverseAux (P₁.reverseAux []))
      (funTuple Pγ Pσ ++ funTuple (Pγ ++ Nσ) (starTuple Nγ))) :
    StarTermTuple C (P₂.reverseAux (P₁.reverseAux [])) (funTuple Pγ Pρ) :=
  let a₃ := StarTermTuple.varsRevPrefix (C := C) Pγ (P₂.reverseAux (P₁.reverseAux []))
  let f₁₃ := (StarTermTuple.applyTermTuple (a₁.weakenRev Pγ).splitLeft a₃).splitLeft
  let y₃ := StarTermTuple.applyTermTuple (a₂.weakenRev Pγ).splitLeft a₃
  StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple f₁₃ y₃)

private def combSG3 {C : StarType W → Type c}
    (P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ : List (StarType W))
    (a₁ : StarTermTuple C (P₂.reverseAux (P₁.reverseAux []))
      (funTuple Pγ (funTuple Pσ Pρ ++ funTuple (Pσ ++ Nρ) (starTuple Nσ)) ++
        funTuple (Pγ ++ (Pσ ++ Nρ)) (starTuple Nγ)))
    (a₂ : StarTermTuple C (P₂.reverseAux (P₁.reverseAux []))
      (funTuple Pγ Pσ ++ funTuple (Pγ ++ Nσ) (starTuple Nγ))) :
    StarTermTuple C (P₂.reverseAux (P₁.reverseAux [])) (funTuple (Pγ ++ Nρ) (starTuple Nγ)) :=
  let Γ₂ := P₂.reverseAux (P₁.reverseAux []); let Γ₃ := (Pγ ++ Nρ).reverseAux Γ₂
  let a₁' := a₁.weakenRev (Pγ ++ Nρ); let a₂' := a₂.weakenRev (Pγ ++ Nρ)
  let a₃ := StarTermTuple.varsRevSplitLeft (C := C) Pγ Nρ Γ₂
  let d := StarTermTuple.varsRevSplitRight (C := C) Pγ Nρ Γ₂
  let y₃ := StarTermTuple.applyTermTuple a₂'.splitLeft a₃
  let Sσ := StarTermTuple.applyTermTuple (StarTermTuple.applyTermTuple a₁'.splitLeft a₃).splitRight
    (StarTermTuple.append y₃ d)
  let part₁ := StarTermTuple.applyTermTuple a₁'.splitRight
    (StarTermTuple.append a₃ (StarTermTuple.append y₃ d))
  let fn₂ : StarTermTuple C Γ₃ (funTuple Nσ (starTuple Nγ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple (a₂'.splitRight.weakenRev Nσ)
      (StarTermTuple.append (a₃.weakenRev Nσ) (StarTermTuple.varsRevPrefix Nσ Γ₃)))
  StarTermTuple.lamsTuple
    (StarTermTuple.unionTermTuple part₁ (StarTermTuple.biUnionTermTuple Sσ fn₂))

private def combSG2 {C : StarType W → Type c}
    (P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ : List (StarType W))
    (hP₂ : P₂ = funTuple Pγ Pσ ++ funTuple (Pγ ++ Nσ) (starTuple Nγ))
    (a₁ : StarTermTuple C (P₁.reverseAux [])
      (funTuple Pγ (funTuple Pσ Pρ ++ funTuple (Pσ ++ Nρ) (starTuple Nσ)) ++
        funTuple (Pγ ++ (Pσ ++ Nρ)) (starTuple Nγ))) :
    StarTermTuple C (P₁.reverseAux []) (funTuple (P₂ ++ (Pγ ++ Nρ)) (starTuple (Pγ ++ Nσ))) :=
  let Γ₁ := P₁.reverseAux []; let Γ₂ := (P₂ ++ (Pγ ++ Nρ)).reverseAux Γ₁
  let v := StarTermTuple.varsRevPrefix (C := C) (P₂ ++ (Pγ ++ Nρ)) Γ₁
  let a₁' := a₁.weakenRev (P₂ ++ (Pγ ++ Nρ))
  let a₂ := cast (congrArg (StarTermTuple C Γ₂) hP₂) v.splitLeft
  let a₃ := v.splitRight.splitLeft; let d := v.splitRight.splitRight
  let y₃ := StarTermTuple.applyTermTuple a₂.splitLeft a₃
  let Sσ := StarTermTuple.applyTermTuple (StarTermTuple.applyTermTuple a₁'.splitLeft a₃).splitRight
    (StarTermTuple.append y₃ d)
  StarTermTuple.lamsTuple (cast (congrArg (StarTermTuple C Γ₂) (starTuple_append Pγ Nσ).symm)
    (StarTermTuple.append (StarTermTuple.singletonTermTuple a₃) Sσ))

private def combSG1 {C : StarType W → Type c}
    (P₁ P₂ Pγ Pσ _Pρ Nγ Nσ Nρ : List (StarType W))
    (hP₂ : P₂ = funTuple Pγ Pσ ++ funTuple (Pγ ++ Nσ) (starTuple Nγ)) :
    ClosedStarTermTuple C (funTuple (P₁ ++ (P₂ ++ (Pγ ++ Nρ))) (starTuple (Pγ ++ (Pσ ++ Nρ)))) :=
  let Γ₁ := (P₁ ++ (P₂ ++ (Pγ ++ Nρ))).reverseAux []
  let v := StarTermTuple.varsRevPrefix (C := C) (P₁ ++ (P₂ ++ (Pγ ++ Nρ))) []
  let a₂ := cast (congrArg (StarTermTuple C Γ₁) hP₂) v.splitRight.splitLeft
  let a₃ := v.splitRight.splitRight.splitLeft; let d := v.splitRight.splitRight.splitRight
  let y₃ := StarTermTuple.applyTermTuple a₂.splitLeft a₃
  StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
    (StarTermTuple.append a₃ (StarTermTuple.append y₃ d)))

/-- Under the canonical extension, the $\Sigma$-combinator (`SrcTerm.combS`) satisfies its
type-informative predicate $\mathcal{U}$-interpretably in `(I, D)`. -/
theorem canonicalTypeBase_combS_interp (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (ρ σ γ : FiniteType L.Ground) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred
        (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
        (SrcTerm.combS (L := L.withTypePreds) (Γ := []))) := by
  let Pγ := canonicalTypePos tPosG tNegG γ; let Nγ := canonicalTypeNeg tPosG tNegG γ
  let Pσ := canonicalTypePos tPosG tNegG σ; let Nσ := canonicalTypeNeg tPosG tNegG σ
  let Pρ := canonicalTypePos tPosG tNegG ρ; let Nρ := canonicalTypeNeg tPosG tNegG ρ
  let σ₁ := FiniteType.arrow γ (.arrow σ ρ); let σ₂ := FiniteType.arrow γ σ
  let P₁ := canonicalTypePos tPosG tNegG σ₁; let P₂ := canonicalTypePos tPosG tNegG σ₂
  let P₁_raw := funTuple Pγ (funTuple Pσ Pρ ++ funTuple (Pσ ++ Nρ) (starTuple Nσ)) ++
    funTuple (Pγ ++ (Pσ ++ Nρ)) (starTuple Nγ)
  let P₂_raw := funTuple Pγ Pσ ++ funTuple (Pγ ++ Nσ) (starTuple Nγ)
  have hP₂ : P₂ = P₂_raw := rfl
  let a₁ : StarTermTuple C (P₁.reverseAux []) P₁_raw := StarTermTuple.varsRevPrefix P₁ []
  let a₂ : StarTermTuple C (P₂.reverseAux (P₁.reverseAux [])) P₂_raw :=
    StarTermTuple.varsRevPrefix P₂ (P₁.reverseAux [])
  let a₁₂ := a₁.weakenRev P₂
  let f₂ : StarTermTuple C (P₁.reverseAux [])
      (funTuple P₂ (canonicalTypePos tPosG tNegG (.arrow γ ρ))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append
      (combSF3 P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ a₁₂ a₂) (combSG3 P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ a₁₂ a₂))
  let f₁ : ClosedStarTermTuple C
      (funTuple P₁ (canonicalTypePos tPosG tNegG (.arrow σ₂ (.arrow γ ρ)))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append f₂ (combSG2 P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ hP₂ a₁))
  let g₁ := combSG1 (C := C) P₁ P₂ Pγ Pσ Pρ Nγ Nσ Nρ hP₂
  let wit : ClosedStarTermTuple C
      (canonicalTypePos tPosG tNegG (.arrow σ₁ (.arrow σ₂ (.arrow γ ρ)))) :=
    StarTermTuple.append f₁ g₁
  refine ⟨wit, fun env q _ ↦ ?_⟩
  let q' : TupleVal G (canonicalTypeNeg tPosG tNegG (.arrow σ₁ (.arrow σ₂ (.arrow γ ρ)))) := q
  let x₁a := q'.splitLeft; let x₂a := q'.splitRight.splitLeft
  let x₃a := q'.splitRight.splitRight.splitLeft; let d := q'.splitRight.splitRight.splitRight
  let fg₁₃ := TupleVal.applyTuple x₁a.splitLeft x₃a
  let y₃ := TupleVal.applyTuple x₂a.splitLeft x₃a
  let Sσ := TupleVal.applyTuple fg₁₃.splitRight (TupleVal.append y₃ d)
  have hcast_t : ∀ {Γ : List (StarType W)} {αs βs : List (StarType W)} (h : αs = βs)
      (u : StarTermTuple C Γ αs) (γenv : TupleVal G Γ),
      (cast (congrArg (StarTermTuple C Γ) h) u).eval I γenv =
        cast (congrArg (TupleVal G) h) (u.eval I γenv) := by
    intro Γ αs βs h u γenv; subst h; rfl
  have h_g₁ :
      TupleVal.applyTuple (TupleVal.splitRight
          (σs := funTuple P₁ (canonicalTypePos tPosG tNegG (.arrow σ₂ (.arrow γ ρ))))
          (wit.eval I)) q' =
        TupleVal.singletonTuple (TupleVal.append x₃a (TupleVal.append y₃ d)) := by
    rw [eval_append_splitRight I f₁ g₁]
    dsimp only [g₁, combSG1, P₁, P₂, Pγ, Pσ, Pρ, Nγ, Nσ, Nρ, σ₁, σ₂]
    rw [applyTuple_eval_lamsTuple_closed, ← TupleVal.append_splitLeft_splitRight q',
      ← TupleVal.append_splitLeft_splitRight q'.splitRight,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight]
    simp only [StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight]
    rw [hcast_t hP₂]
    simp only [StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight]
    erw [StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append]; rfl
  have h_g₂ :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
          (σs := funTuple P₁ (canonicalTypePos tPosG tNegG (.arrow σ₂ (.arrow γ ρ))))
          (wit.eval I)) x₁a)) q'.splitRight =
        cast (congrArg (TupleVal G) (starTuple_append Pγ Nσ).symm)
          (TupleVal.append (TupleVal.singletonTuple x₃a) Sσ) := by
    rw [eval_append_splitLeft I f₁ g₁]
    dsimp only [f₁, combSG2, P₁, P₂, Pγ, Pσ, Pρ, Nγ, Nσ, Nρ, σ₁, σ₂, a₁]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, ← TupleVal.append_splitLeft_splitRight q'.splitRight,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight,
      hcast_t (starTuple_append Pγ Nσ).symm]
    congr 1
    simp only [StarTermTuple.eval_append, StarTermTuple.eval_singletonTermTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight]
    rw [hcast_t hP₂]
    simp only [StarTermTuple.eval_splitLeft]
    erw [StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
      StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append]; rfl
  have h_f₃ :
      TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple (TupleVal.splitLeft
          (TupleVal.applyTuple (TupleVal.splitLeft
            (σs := funTuple P₁ (canonicalTypePos tPosG tNegG (.arrow σ₂ (.arrow γ ρ))))
            (wit.eval I)) x₁a)) x₂a)) x₃a =
        TupleVal.applyTuple fg₁₃.splitLeft y₃ := by
    rw [eval_append_splitLeft I f₁ g₁]
    dsimp only [f₁, f₂, combSF3, P₁, P₂, Pγ, Pσ, Pρ, Nγ, Nσ, Nρ, σ₁, σ₂, a₁₂, a₁, a₂]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_weakenRev,
      StarTermTuple.eval_varsRevPrefix, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_splitLeft]
    erw [StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
      StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
      StarTermTuple.eval_varsRevPrefix]
  let fn₂Val : TupleVal G (funTuple Nσ (starTuple Nγ)) :=
    (StarTermTuple.lamsTuple (Γ := (Pγ ++ Nρ).reverseAux (P₂.reverseAux (P₁.reverseAux [])))
      (StarTermTuple.applyTermTuple ((a₂.weakenRev (Pγ ++ Nρ)).splitRight.weakenRev Nσ)
        (StarTermTuple.append ((StarTermTuple.varsRevSplitLeft (C := C) Pγ Nρ _).weakenRev Nσ)
          (StarTermTuple.varsRevPrefix Nσ _)))).eval I
      (TupleVal.appendRev (TupleVal.append x₃a d)
        (TupleVal.appendRev x₂a (TupleVal.appendRev x₁a emptyTupleVal)))
  have h_g₃ :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
          (TupleVal.applyTuple (TupleVal.splitLeft
            (σs := funTuple P₁ (canonicalTypePos tPosG tNegG (.arrow σ₂ (.arrow γ ρ))))
            (wit.eval I)) x₁a)) x₂a)) q'.splitRight.splitRight =
        TupleVal.unionTuple
          (TupleVal.applyTuple x₁a.splitRight (TupleVal.append x₃a (TupleVal.append y₃ d)))
          (TupleVal.biUnionTuple Sσ fn₂Val) := by
    rw [eval_append_splitLeft I f₁ g₁]
    dsimp only [f₁, f₂, combSG3, P₁, P₂, Pγ, Pσ, Pρ, Nγ, Nσ, Nρ, σ₁, σ₂, P₁_raw, P₂_raw]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_unionTermTuple,
      StarTermTuple.eval_biUnionTermTuple, StarTermTuple.eval_applyTermTuple,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight]
    erw [StarTermTuple.eval_splitRight, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_append, StarTermTuple.eval_append,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_weakenRev, StarTermTuple.eval_weakenRev,
      StarTermTuple.eval_varsRevSplitRight]
    have h_a₁ : StarTermTuple.eval I a₁ (TupleVal.appendRev x₁a emptyTupleVal) = x₁a := by
      dsimp only [a₁]; erw [StarTermTuple.eval_varsRevPrefix]
    have h_a₂L :
        StarTermTuple.eval I (StarTermTuple.weakenRev (Pγ ++ Nρ) a₂).splitLeft
          (TupleVal.appendRev (TupleVal.append x₃a d)
            (TupleVal.appendRev x₂a (TupleVal.appendRev x₁a emptyTupleVal))) = x₂a.splitLeft := by
      erw [StarTermTuple.eval_splitLeft, StarTermTuple.eval_weakenRev]
      dsimp only [a₂]; erw [StarTermTuple.eval_varsRevPrefix]
    erw [h_a₁, h_a₂L, StarTermTuple.eval_varsRevPrefix, TupleVal.splitLeft_append]
  change canonicalTypeRel tPosG tNegG tRelG (.arrow σ₁ (.arrow σ₂ (.arrow γ ρ)))
    M.combSVal (wit.eval I) q'
  rw [canonicalTypeRel_arrow]; intro f hf
  rw [canonicalTypeRel_arrow]; intro g hg
  rw [canonicalTypeRel_arrow]; intro x hx
  rw [M.app_combSVal, h_f₃]
  have hf_rel :
      canonicalTypeRel tPosG tNegG tRelG σ₁ f x₁a (TupleVal.append x₃a (TupleVal.append y₃ d)) := by
    rw [h_g₁] at hf; exact hf _ ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  rw [canonicalTypeRel_arrow] at hf_rel
  simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hf_rel
  have hf_fx :
      canonicalTypeRel tPosG tNegG tRelG (.arrow σ ρ) (M.app f x) fg₁₃ (TupleVal.append y₃ d) := by
    apply hf_rel x; intro pb₃ hpb₃
    rw [h_g₃] at hx; exact hx pb₃ (TupleVal.mem_unionTuple_left hpb₃)
  rw [canonicalTypeRel_arrow] at hf_fx
  simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hf_fx
  apply hf_fx (M.app g x); intro bσ hbσ
  have hg_rel :
      canonicalTypeRel tPosG tNegG tRelG σ₂ g x₂a (TupleVal.append x₃a bσ) := by
    rw [h_g₂] at hg
    exact hg (TupleVal.append x₃a bσ)
      ((TupleVal.mem_append x₃a bσ _ _).mpr ⟨(TupleVal.mem_singletonTuple _ _).mpr rfl, hbσ⟩)
  rw [canonicalTypeRel_arrow] at hg_rel
  simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hg_rel
  apply hg_rel x; intro pb₃ hpb₃
  rw [h_g₃] at hx; apply hx pb₃; apply TupleVal.mem_unionTuple_right
  refine TupleVal.mem_biUnionTuple_of_mem hbσ ?_
  have h1 : StarTermTuple.eval I a₂ (x₂a.appendRev (x₁a.appendRev emptyTupleVal)) = x₂a := by
    dsimp only [a₂, P₁, P₂]; erw [StarTermTuple.eval_varsRevPrefix]
  simpa only [fn₂Val, StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
    StarTermTuple.eval_weakenRev, StarTermTuple.eval_append, StarTermTuple.eval_varsRevPrefix,
    StarTermTuple.eval_splitRight, StarTermTuple.eval_varsRevSplitLeft, h1] using hpb₃

/-- Component-wise target conditional term tuple over a single Boolean witness type `bτ`. -/
def targetCondTuple {C : StarType W → Type c} (bτ : StarType W)
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ)))) :
    {Γ : List (StarType W)} → (τs : List (StarType W)) →
    StarTerm C Γ bτ → StarTermTuple C Γ τs → StarTermTuple C Γ τs → StarTermTuple C Γ τs
  | _, [], _, .nil, .nil => .nil
  | _, τ :: _, b, .cons x xs, .cons y ys =>
      .cons (.app (.app (.app (StarTerm.ofClosed (condτ τ)) b) x) y)
        (targetCondTuple bτ condτ _ b xs ys)

@[simp] lemma targetCondTuple_nil {C : StarType W → Type c} (bτ : StarType W)
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ))))
    {Γ : List (StarType W)} (b : StarTerm C Γ bτ) :
    targetCondTuple bτ condτ [] b .nil .nil = .nil := rfl

@[simp] lemma targetCondTuple_cons {C : StarType W → Type c} (bτ : StarType W)
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ))))
    {Γ : List (StarType W)} {τ : StarType W} {τs : List (StarType W)}
    (b : StarTerm C Γ bτ) (x : StarTerm C Γ τ) (xs : StarTermTuple C Γ τs)
    (y : StarTerm C Γ τ) (ys : StarTermTuple C Γ τs) :
    targetCondTuple bτ condτ (τ :: τs) b (.cons x xs) (.cons y ys) =
      .cons (.app (.app (.app (StarTerm.ofClosed (condτ τ)) b) x) y)
        (targetCondTuple bτ condτ τs b xs ys) := rfl

theorem eval_targetCondTuple_left {C : StarType W → Type c} (I : StarTargetInterp G C)
    (bτ : StarType W)
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ))))
    {Γ : List (StarType W)} (τs : List (StarType W))
    (b : StarTerm C Γ bτ) (xs ys : StarTermTuple C Γ τs) (γ : TupleVal G Γ)
    (hb : ∀ {τ : StarType W} (u v : τ.eval G), (condτ τ).eval I (b.eval I γ) u v = u) :
    (targetCondTuple bτ condτ τs b xs ys).eval I γ = xs.eval I γ := by
  induction τs with
  | nil => cases xs; cases ys; rfl
  | cons τ τs ih =>
    cases xs with | cons x xs =>
    cases ys with | cons y ys =>
    simp only [targetCondTuple_cons, StarTermTuple.eval_cons, StarTerm.eval_app,
      StarTerm.eval_ofClosed]
    exact Prod.ext (hb (x.eval I γ) (y.eval I γ)) (ih xs ys)

theorem eval_targetCondTuple_right {C : StarType W → Type c} (I : StarTargetInterp G C)
    (bτ : StarType W)
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ))))
    {Γ : List (StarType W)} (τs : List (StarType W))
    (b : StarTerm C Γ bτ) (xs ys : StarTermTuple C Γ τs) (γ : TupleVal G Γ)
    (hb : ∀ {τ : StarType W} (u v : τ.eval G), (condτ τ).eval I (b.eval I γ) u v = v) :
    (targetCondTuple bτ condτ τs b xs ys).eval I γ = ys.eval I γ := by
  induction τs with
  | nil => cases xs; cases ys; rfl
  | cons τ τs ih =>
    cases xs with | cons x xs =>
    cases ys with | cons y ys =>
    simp only [targetCondTuple_cons, StarTermTuple.eval_cons, StarTerm.eval_app,
      StarTerm.eval_ofClosed]
    exact Prod.ext (hb (x.eval I γ) (y.eval I γ)) (ih xs ys)

/-- Condition (i) for conditional constants `spec.condConst σ` holds whenever `M` has two-valued
Booleans, satisfies the conditional equations, and `σ` has a commutative, positive-monotone joining
operator (in particular covering uniform Booleans). -/
theorem canonicalTypeBase_cond_interp_of_join (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (σ : FiniteType L.Ground)
    (hCond₀ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolZero)) x) y = x)
    (hCond₁ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolOne)) x) y = y)
    (joinσ : ClosedStarTermTuple C
      (funTuple (canonicalTypePos tPosG tNegG σ ++ canonicalTypePos tPosG tNegG σ)
        (canonicalTypePos tPosG tNegG σ)))
    (hJoinComm : ∀ a b : TupleVal G (canonicalTypePos tPosG tNegG σ),
      TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b) =
        TupleVal.applyTuple (joinσ.eval I) (TupleVal.append b a))
    (hJoinMono : ∀ (x : M.carrier σ) (a b : TupleVal G (canonicalTypePos tPosG tNegG σ))
      (d : TupleVal G (canonicalTypeNeg tPosG tNegG σ)),
      canonicalTypeRel tPosG tNegG tRelG σ x a d →
        canonicalTypeRel tPosG tNegG tRelG σ x
          (TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b)) d) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
        (SrcTerm.const (L := L.withTypePreds) (Γ := []) (spec.condConst σ))) := by
  let P𝔹 := canonicalTypePos tPosG tNegG (.ground spec.boolSort)
  let N𝔹 := canonicalTypeNeg tPosG tNegG (.ground spec.boolSort)
  let Pσ := canonicalTypePos tPosG tNegG σ; let Nσ := canonicalTypeNeg tPosG tNegG σ
  let Γb := P𝔹.reverseAux []; let Γx := Pσ.reverseAux Γb
  let f₃ : StarTermTuple C Γx (funTuple Pσ Pσ) :=
    StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed joinσ)
      (StarTermTuple.append ((StarTermTuple.varsRevPrefix Pσ Γb).weakenRev Pσ)
        (StarTermTuple.varsRevPrefix Pσ Γx)))
  let g₃ : StarTermTuple C Γx (funTuple (Pσ ++ Nσ) (starTuple Nσ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
      (StarTermTuple.varsRevSplitRight Pσ Nσ Γx))
  let f₂ : StarTermTuple C Γb (funTuple Pσ (canonicalTypePos tPosG tNegG (.arrow σ σ))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append f₃ g₃)
  let g₂ : StarTermTuple C Γb (funTuple (Pσ ++ (Pσ ++ Nσ)) (starTuple Nσ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
      (StarTermTuple.varsRevPrefix (C := C) (Pσ ++ (Pσ ++ Nσ)) Γb).splitRight.splitRight)
  let fC : ClosedStarTermTuple C
      (funTuple P𝔹 (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ)))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append f₂ g₂)
  let gC : ClosedStarTermTuple C (funTuple (P𝔹 ++ (Pσ ++ (Pσ ++ Nσ))) (starTuple N𝔹)) :=
    StarTermTuple.defaultTermTuple _
  let wit : ClosedStarTermTuple C
      (canonicalTypePos tPosG tNegG (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))) :=
    StarTermTuple.append fC gC
  refine ⟨wit, fun env q _ ↦ ?_⟩
  let q' : TupleVal G
      (canonicalTypeNeg tPosG tNegG (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))) := q
  let aᵢ := q'.splitLeft; let aₓ := q'.splitRight.splitLeft
  let a_y := q'.splitRight.splitRight.splitLeft; let d := q'.splitRight.splitRight.splitRight
  have heval_f :
      TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple
          (TupleVal.splitLeft (TupleVal.applyTuple
            (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
              (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) aₓ)) a_y =
        TupleVal.applyTuple (joinσ.eval I) (TupleVal.append aₓ a_y) := by
    rw [eval_append_splitLeft I fC gC]
    dsimp only [fC, f₂, f₃, P𝔹, N𝔹, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_append, StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
      StarTermTuple.eval_varsRevPrefix]
  have heval_gx :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple
          (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
            (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) q'.splitRight =
        TupleVal.singletonTuple d := by
    rw [eval_append_splitLeft I fC gC]
    dsimp only [fC, g₂, P𝔹, N𝔹, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_singletonTermTuple,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_splitRight,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight,
      StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitRight_append]; rfl
  have heval_gy :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
          (TupleVal.applyTuple (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
            (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) aₓ)) q'.splitRight.splitRight =
        TupleVal.singletonTuple d := by
    rw [eval_append_splitLeft I fC gC]
    dsimp only [fC, f₂, g₃, P𝔹, N𝔹, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_singletonTermTuple,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight,
      StarTermTuple.eval_varsRevSplitRight]
  change canonicalTypeRel tPosG tNegG tRelG
    (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
    (M.constVal (spec.condConst σ)) (wit.eval I) q'
  rw [canonicalTypeRel_arrow]; intro i _
  rw [canonicalTypeRel_arrow]; intro x hx
  rw [canonicalTypeRel_arrow]; intro y hy
  rw [heval_f]
  rw [heval_gx] at hx; rw [heval_gy] at hy
  have hx' : canonicalTypeRel tPosG tNegG tRelG σ x aₓ d :=
    hx d ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  have hy' : canonicalTypeRel tPosG tNegG tRelG σ y a_y d :=
    hy d ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  rcases hBool i with rfl | rfl
  · rw [hCond₀ x y]; exact hJoinMono x aₓ a_y d hx'
  · rw [hCond₁ x y, hJoinComm aₓ a_y]; exact hJoinMono y a_y aₓ d hy'

/-- Condition (i) for conditional constants `spec.condConst σ` holds under a target-level
conditional operator whenever Boolean witnesses uniquely distinguish `boolZero` and `boolOne`
(in particular covering precise Booleans). -/
theorem canonicalTypeBase_cond_interp_of_targetCond (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (σ : FiniteType L.Ground)
    (hCond₀ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolZero)) x) y = x)
    (hCond₁ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolOne)) x) y = y)
    (bτ : StarType W) (hbPos : tPosG spec.boolSort = [bτ]) (hbNeg : tNegG spec.boolSort = [])
    (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ))))
    (hCondZero : ∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
      tRelG spec.boolSort (M.constVal spec.boolZero) a q →
      ∀ {τ : StarType W} (u v : τ.eval G),
        (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = u)
    (hCondOne : ∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
      tRelG spec.boolSort (M.constVal spec.boolOne) a q →
      ∀ {τ : StarType W} (u v : τ.eval G),
        (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = v) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
        (SrcTerm.const (L := L.withTypePreds) (Γ := []) (spec.condConst σ))) := by
  let P𝔹 := canonicalTypePos tPosG tNegG (.ground spec.boolSort)
  let N𝔹 := canonicalTypeNeg tPosG tNegG (.ground spec.boolSort)
  let Pσ := canonicalTypePos tPosG tNegG σ; let Nσ := canonicalTypeNeg tPosG tNegG σ
  let Γb := ([bτ] : List (StarType W)).reverseAux []
  let Γx := Pσ.reverseAux Γb; let Γy := Pσ.reverseAux Γx
  let bTerm : StarTerm C Γb bτ := .var .here
  let bTerm' : StarTerm C Γy bτ := (bTerm.weakenRev Pσ).weakenRev Pσ
  let xTerm : StarTermTuple C Γy Pσ := (StarTermTuple.varsRevPrefix Pσ Γb).weakenRev Pσ
  let yTerm : StarTermTuple C Γy Pσ := StarTermTuple.varsRevPrefix Pσ Γx
  let f₃₀ : StarTermTuple C Γx (funTuple Pσ Pσ) :=
    StarTermTuple.lamsTuple (targetCondTuple bτ condτ Pσ bTerm' xTerm yTerm)
  let g₃₀ : StarTermTuple C Γx (funTuple (Pσ ++ Nσ) (starTuple Nσ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
      (StarTermTuple.varsRevSplitRight Pσ Nσ Γx))
  let f₂₀ : StarTermTuple C Γb (funTuple Pσ (canonicalTypePos tPosG tNegG (.arrow σ σ))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append f₃₀ g₃₀)
  let g₂₀ : StarTermTuple C Γb (funTuple (Pσ ++ (Pσ ++ Nσ)) (starTuple Nσ)) :=
    StarTermTuple.lamsTuple (StarTermTuple.singletonTermTuple
      (StarTermTuple.varsRevPrefix (C := C) (Pσ ++ (Pσ ++ Nσ)) Γb).splitRight.splitRight)
  let f₁₀ : ClosedStarTermTuple C (funTuple [bτ] (funTuple Pσ
      (canonicalTypePos tPosG tNegG (.arrow σ σ)) ++
        funTuple (Pσ ++ (Pσ ++ Nσ)) (starTuple Nσ))) :=
    StarTermTuple.lamsTuple (StarTermTuple.append f₂₀ g₂₀)
  have hfTy : funTuple [bτ] (funTuple Pσ (canonicalTypePos tPosG tNegG (.arrow σ σ)) ++
        funTuple (Pσ ++ (Pσ ++ Nσ)) (starTuple Nσ)) =
      funTuple P𝔹 (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ))) :=
    congrArg (fun ps ↦ funTuple ps (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ))))
      hbPos.symm
  let fC : ClosedStarTermTuple C
      (funTuple P𝔹 (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ)))) :=
    cast (congrArg (ClosedStarTermTuple C) hfTy) f₁₀
  have hgTy : funTuple (P𝔹 ++ (Pσ ++ (Pσ ++ Nσ))) (starTuple ([] : List (StarType W))) =
      funTuple (P𝔹 ++ (Pσ ++ (Pσ ++ Nσ))) (starTuple N𝔹) :=
    congrArg (fun ns ↦ funTuple (P𝔹 ++ (Pσ ++ (Pσ ++ Nσ))) (starTuple ns)) hbNeg.symm
  let gC : ClosedStarTermTuple C (funTuple (P𝔹 ++ (Pσ ++ (Pσ ++ Nσ))) (starTuple N𝔹)) :=
    cast (congrArg (ClosedStarTermTuple C) hgTy) (StarTermTuple.nil : ClosedStarTermTuple C _)
  let wit : ClosedStarTermTuple C
      (canonicalTypePos tPosG tNegG (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))) :=
    StarTermTuple.append fC gC
  refine ⟨wit, fun env q _ ↦ ?_⟩
  let q' : TupleVal G
      (canonicalTypeNeg tPosG tNegG (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))) := q
  let aᵢ := q'.splitLeft; let aₓ := q'.splitRight.splitLeft
  let a_y := q'.splitRight.splitRight.splitLeft; let d := q'.splitRight.splitRight.splitRight
  let aᵢ' := cast (congrArg (TupleVal G) hbPos) aᵢ
  have heval_f :
      TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple
          (TupleVal.splitLeft (TupleVal.applyTuple
            (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
              (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) aₓ)) a_y =
        (targetCondTuple bτ condτ Pσ bTerm' xTerm yTerm).eval I
          (TupleVal.appendRev a_y (TupleVal.appendRev aₓ
            (TupleVal.appendRev aᵢ' emptyTupleVal))) := by
    rw [eval_append_splitLeft I fC gC, eval_cast_closed I hfTy f₁₀]
    change TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple (TupleVal.splitLeft
        (TupleVal.applyTuple (cast (congrArg (fun ps ↦ TupleVal G (funTuple ps
          (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ))))) hbPos.symm)
          (f₁₀.eval I)) aᵢ)) aₓ)) a_y = _
    rw [applyTuple_cast_dom hbPos.symm]
    dsimp only [f₁₀, f₂₀, f₃₀, P𝔹, N𝔹, Pσ, Nσ]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append,
      TupleVal.splitLeft_append, StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append,
      TupleVal.splitLeft_append, StarTermTuple.eval_lamsTuple]
  have heval_gx :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple
          (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
            (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) q'.splitRight =
        TupleVal.singletonTuple d := by
    rw [eval_append_splitLeft I fC gC, eval_cast_closed I hfTy f₁₀]
    change TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (cast (congrArg
        (fun ps ↦ TupleVal G (funTuple ps (canonicalTypePos tPosG tNegG
          (.arrow σ (.arrow σ σ))))) hbPos.symm) (f₁₀.eval I)) aᵢ)) q'.splitRight = _
    rw [applyTuple_cast_dom hbPos.symm]
    dsimp only [f₁₀, g₂₀, P𝔹, N𝔹, Pσ, Nσ, Γb]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append,
      TupleVal.splitRight_append, StarTermTuple.eval_lamsTuple,
      StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_splitRight,
      StarTermTuple.eval_splitRight, ← TupleVal.append_splitLeft_splitRight q'.splitRight,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight,
      StarTermTuple.eval_varsRevPrefix]
    simp only [TupleVal.splitRight_append]; rfl
  have heval_gy :
      TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
          (TupleVal.applyTuple (TupleVal.splitLeft (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
            (.arrow σ (.arrow σ σ)))) (wit.eval I)) aᵢ)) aₓ)) q'.splitRight.splitRight =
        TupleVal.singletonTuple d := by
    rw [eval_append_splitLeft I fC gC, eval_cast_closed I hfTy f₁₀]
    change TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
        (TupleVal.applyTuple (cast (congrArg (fun ps ↦ TupleVal G (funTuple ps
          (canonicalTypePos tPosG tNegG (.arrow σ (.arrow σ σ))))) hbPos.symm)
          (f₁₀.eval I)) aᵢ)) aₓ)) q'.splitRight.splitRight = _
    rw [applyTuple_cast_dom hbPos.symm]
    dsimp only [f₁₀, f₂₀, g₃₀, P𝔹, N𝔹, Pσ, Nσ, Γb, Γx]
    rw [applyTuple_eval_lamsTuple_closed, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_singletonTermTuple,
      ← TupleVal.append_splitLeft_splitRight q'.splitRight.splitRight,
      StarTermTuple.eval_varsRevSplitRight]
  change canonicalTypeRel tPosG tNegG tRelG
    (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
    (M.constVal (spec.condConst σ)) (wit.eval I) q'
  rw [canonicalTypeRel_arrow]; intro i hi
  rw [canonicalTypeRel_arrow]; intro x hx
  rw [canonicalTypeRel_arrow]; intro y hy
  rw [heval_f]
  rw [heval_gx] at hx; rw [heval_gy] at hy
  have hx' : canonicalTypeRel tPosG tNegG tRelG σ x aₓ d :=
    hx d ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  have hy' : canonicalTypeRel tPosG tNegG tRelG σ y a_y d :=
    hy d ((TupleVal.mem_singletonTuple _ _).mpr rfl)
  obtain ⟨pb₀, hpb₀⟩ := TupleVal.exists_mem
    (TupleVal.applyTuple (TupleVal.splitRight (σs := funTuple P𝔹 (canonicalTypePos tPosG tNegG
      (.arrow σ (.arrow σ σ)))) (wit.eval I)) q')
  have hi' : tRelG spec.boolSort i aᵢ pb₀ := hi pb₀ hpb₀
  have hbEval : bTerm'.eval I (TupleVal.appendRev a_y (TupleVal.appendRev aₓ
      (TupleVal.appendRev aᵢ' emptyTupleVal))) = aᵢ'.1 := by
    dsimp only [bTerm', bTerm]
    rw [StarTerm.eval_weakenRev, StarTerm.eval_weakenRev]
    rcases aᵢ' with ⟨b₀, ⟨⟩⟩; rfl
  have hxEval : xTerm.eval I (TupleVal.appendRev a_y (TupleVal.appendRev aₓ
      (TupleVal.appendRev aᵢ' emptyTupleVal))) = aₓ := by
    dsimp only [xTerm, Γb]
    rw [StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]
  have hyEval : yTerm.eval I (TupleVal.appendRev a_y (TupleVal.appendRev aₓ
      (TupleVal.appendRev aᵢ' emptyTupleVal))) = a_y := by
    dsimp only [yTerm, Γx, Γb]
    rw [StarTermTuple.eval_varsRevPrefix]
  rcases hBool i with rfl | rfl
  · rw [hCond₀ x y]
    rw [eval_targetCondTuple_left I bτ condτ Pσ bTerm' xTerm yTerm _
        (fun u v ↦ by rw [hbEval]; exact hCondZero aᵢ pb₀ hi' u v), hxEval]
    exact hx'
  · rw [hCond₁ x y]
    rw [eval_targetCondTuple_right I bτ condτ Pσ bTerm' xTerm yTerm _
        (fun u v ↦ by rw [hbEval]; exact hCondOne aᵢ pb₀ hi' u v), hyEval]
    exact hy'

/-- Condition (i) for conditional constants `spec.condConst σ` holds whenever `M` has two-valued
Booleans, satisfies the conditional equations, and either `σ` admits a joining-of-bounds operator
or the target star-calculus provides a conditional operator distinguishing `boolZero` and
`boolOne`. -/
theorem canonicalTypeBase_cond_interp (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (σ : FiniteType L.Ground)
    (hCond₀ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolZero)) x) y = x)
    (hCond₁ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolOne)) x) y = y)
    (hBranch :
      (∃ joinσ : ClosedStarTermTuple C
          (funTuple (canonicalTypePos tPosG tNegG σ ++ canonicalTypePos tPosG tNegG σ)
            (canonicalTypePos tPosG tNegG σ)),
        (∀ a b : TupleVal G (canonicalTypePos tPosG tNegG σ),
          TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b) =
            TupleVal.applyTuple (joinσ.eval I) (TupleVal.append b a)) ∧
        (∀ (x : M.carrier σ) (a b : TupleVal G (canonicalTypePos tPosG tNegG σ))
          (d : TupleVal G (canonicalTypeNeg tPosG tNegG σ)),
          canonicalTypeRel tPosG tNegG tRelG σ x a d →
            canonicalTypeRel tPosG tNegG tRelG σ x
              (TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b)) d)) ∨
      (∃ (bτ : StarType W) (hbPos : tPosG spec.boolSort = [bτ])
          (_hbNeg : tNegG spec.boolSort = [])
          (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ)))),
        (∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
          tRelG spec.boolSort (M.constVal spec.boolZero) a q →
          ∀ {τ : StarType W} (u v : τ.eval G),
            (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = u) ∧
        (∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
          tRelG spec.boolSort (M.constVal spec.boolOne) a q →
          ∀ {τ : StarType W} (u v : τ.eval G),
            (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = v))) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
        (SrcTerm.const (L := L.withTypePreds) (Γ := []) (spec.condConst σ))) := by
  rcases hBranch with ⟨joinσ, hComm, hMono⟩ | ⟨bτ, hbPos, hbNeg, condτ, hZ, hO⟩
  · exact canonicalTypeBase_cond_interp_of_join B₀ tPosG tNegG tRelG I D spec hBool σ
      hCond₀ hCond₁ joinσ hComm hMono
  · exact canonicalTypeBase_cond_interp_of_targetCond B₀ tPosG tNegG tRelG I D spec hBool σ
      hCond₀ hCond₁ bτ hbPos hbNeg condτ hZ hO

/-- Criterion for `canonicalTypeBase` to be a type-informative base interpretation: since
application closure and the combinators `K`, `S` hold unconditionally, it suffices to verify
$\mathcal{U}$-interpretability of ground defaults and language constants. -/
theorem canonicalTypeBase_isTypeInformative_of_consts (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (hConst : ∀ {σ : FiniteType L.Ground} (k : L.Const σ),
      (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
        (SrcFormula.typePred σ (SrcTerm.const (Γ := []) k)))
    (hDefault : ∀ X : L.Ground,
      (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
        (SrcFormula.typePred (.ground X)
          (SrcTerm.defaultGround (L := L.withTypePreds) (Γ := []) X))) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsTypeInformativeBaseInterp I D where
  const_interp k := hConst k
  defaultGround_interp X := hDefault X
  combK_interp ρ σ := canonicalTypeBase_combK_interp B₀ tPosG tNegG tRelG I D ρ σ
  combS_interp ρ σ γ := canonicalTypeBase_combS_interp B₀ tPosG tNegG tRelG I D ρ σ γ
  app_interp σ τ := canonicalTypeBase_app_interp B₀ tPosG tNegG tRelG I D σ τ

/-- Remark following Proposition 5.2: in a language with Boolean sort specification `spec`,
`canonicalTypeBase` is type-informative once ground defaults, non-conditional constants, and the
conditional hypotheses at each finite type are verified. -/
theorem canonicalTypeBase_isTypeInformative_of_bool_consts (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (hCond₀ : ∀ (σ : FiniteType L.Ground) (x y : M.carrier σ),
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolZero)) x) y = x)
    (hCond₁ : ∀ (σ : FiniteType L.Ground) (x y : M.carrier σ),
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolOne)) x) y = y)
    (hCondBranch : ∀ σ : FiniteType L.Ground,
      (∃ joinσ : ClosedStarTermTuple C
          (funTuple (canonicalTypePos tPosG tNegG σ ++ canonicalTypePos tPosG tNegG σ)
            (canonicalTypePos tPosG tNegG σ)),
        (∀ a b : TupleVal G (canonicalTypePos tPosG tNegG σ),
          TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b) =
            TupleVal.applyTuple (joinσ.eval I) (TupleVal.append b a)) ∧
        (∀ (x : M.carrier σ) (a b : TupleVal G (canonicalTypePos tPosG tNegG σ))
          (d : TupleVal G (canonicalTypeNeg tPosG tNegG σ)),
          canonicalTypeRel tPosG tNegG tRelG σ x a d →
            canonicalTypeRel tPosG tNegG tRelG σ x
              (TupleVal.applyTuple (joinσ.eval I) (TupleVal.append a b)) d)) ∨
      (∃ (bτ : StarType W) (hbPos : tPosG spec.boolSort = [bτ])
          (_hbNeg : tNegG spec.boolSort = [])
          (condτ : ∀ τ : StarType W, ClosedStarTerm C (.arrow bτ (.arrow τ (.arrow τ τ)))),
        (∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
          tRelG spec.boolSort (M.constVal spec.boolZero) a q →
          ∀ {τ : StarType W} (u v : τ.eval G),
            (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = u) ∧
        (∀ (a : TupleVal G (tPosG spec.boolSort)) (q : TupleVal G (tNegG spec.boolSort)),
          tRelG spec.boolSort (M.constVal spec.boolOne) a q →
          ∀ {τ : StarType W} (u v : τ.eval G),
            (condτ τ).eval I (cast (congrArg (TupleVal G) hbPos) a).1 u v = v)))
    (hDefault : ∀ X : L.Ground,
      (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
        (SrcFormula.typePred (.ground X)
          (SrcTerm.defaultGround (L := L.withTypePreds) (Γ := []) X)))
    (hNonCondConst : ∀ {σ : FiniteType L.Ground} (k : L.Const σ),
      (∀ τ : FiniteType L.Ground, (⟨σ, k⟩ : Σ ρ, L.Const ρ) ≠ ⟨_, spec.condConst τ⟩) →
      (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
        (SrcFormula.typePred σ (SrcTerm.const (Γ := []) k))) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsTypeInformativeBaseInterp I D := by
  refine canonicalTypeBase_isTypeInformative_of_consts B₀ tPosG tNegG tRelG I D ?_ hDefault
  intro σ k
  by_cases hk : ∃ τ : FiniteType L.Ground, (⟨σ, k⟩ : Σ ρ, L.Const ρ) = ⟨_, spec.condConst τ⟩
  · rcases hk with ⟨τ, hEq⟩
    cases hEq
    exact canonicalTypeBase_cond_interp B₀ tPosG tNegG tRelG I D spec hBool τ
      (hCond₀ τ) (hCond₁ τ) (hCondBranch τ)
  · push Not at hk
    exact hNonCondConst k hk

end BaseInterp

end TypeInformativeProps

/-! ### Joining of bounds for canonical function types -/

section CanonicalJoin

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

private theorem curryArrowList_applyArrowList_local {σs : List (StarType W)} {τ : StarType W}
    (f : (arrowList σs τ).eval G) : TupleVal.curryArrowList (TupleVal.applyArrowList f) = f := by
  induction σs with | nil => rfl | cons σ σs ih => funext x; exact ih (f x)

private theorem applyArrowList_ext_local {σs : List (StarType W)} {τ : StarType W}
    {f g : (arrowList σs τ).eval G}
    (h : ∀ a : TupleVal G σs, TupleVal.applyArrowList f a = TupleVal.applyArrowList g a) : f =
      g := by
  rw [← curryArrowList_applyArrowList_local f, ← curryArrowList_applyArrowList_local g]
  congr 1; funext a; exact h a

private theorem applyTuple_ext_local {σs τs : List (StarType W)} {f g : TupleVal G (funTuple σs τs)}
    (h : ∀ a : TupleVal G σs, TupleVal.applyTuple f a = TupleVal.applyTuple g a) : f = g := by
  induction τs with
  | nil => cases f; cases g; rfl
  | cons τ τs ih =>
    rcases f with ⟨f₀, fs⟩; rcases g with ⟨g₀, gs⟩
    exact Prod.ext (applyArrowList_ext_local fun a ↦ congrArg Prod.fst (h a))
      (ih fun a ↦ congrArg Prod.snd (h a))

/-- Definition 5.4: recursive extension of ground joining-of-bounds operators `tJoinG` to the
canonical type-informative predicates of all finite types, using `joinImpTuple` at arrow types. -/
def canonicalJoinTypeOp {C : StarType W → Type c}
    (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X))) :
    (σ : FiniteType L.Ground) →
    ClosedStarTermTuple C
      (funTuple (canonicalTypePos tPosG tNegG σ ++ canonicalTypePos tPosG tNegG σ)
        (canonicalTypePos tPosG tNegG σ))
  | .ground X => tJoinG X
  | .arrow ρ σ =>
      joinImpTuple (canonicalTypePos tPosG tNegG ρ) (canonicalTypeNeg tPosG tNegG ρ)
        (canonicalTypePos tPosG tNegG σ) (canonicalTypeNeg tPosG tNegG σ)
        (canonicalJoinTypeOp tPosG tNegG tJoinG σ)

@[simp] lemma canonicalJoinTypeOp_ground {C : StarType W → Type c}
    (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (X : L.Ground) :
    canonicalJoinTypeOp tPosG tNegG tJoinG (.ground X) = tJoinG X := rfl

@[simp] lemma canonicalJoinTypeOp_arrow {C : StarType W → Type c}
    (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (ρ σ : FiniteType L.Ground) :
    canonicalJoinTypeOp tPosG tNegG tJoinG (.arrow ρ σ) =
      joinImpTuple (canonicalTypePos tPosG tNegG ρ) (canonicalTypeNeg tPosG tNegG ρ)
        (canonicalTypePos tPosG tNegG σ) (canonicalTypeNeg tPosG tNegG σ)
        (canonicalJoinTypeOp tPosG tNegG tJoinG σ) := rfl

private lemma eval_canonicalJoinTypeOp_arrow_left {C : StarType W → Type c}
    (I : StarTargetInterp G C) (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (ρ σ : FiniteType L.Ground)
    (a b : TupleVal G (canonicalTypePos tPosG tNegG (.arrow ρ σ)))
    (x : TupleVal G (canonicalTypePos tPosG tNegG ρ)) :
    TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple
        ((canonicalJoinTypeOp tPosG tNegG tJoinG (.arrow ρ σ)).eval I)
        (TupleVal.append a b))) x =
      TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG σ).eval I)
        (TupleVal.append (TupleVal.applyTuple a.splitLeft x) (TupleVal.applyTuple b.splitLeft x))
          := by
  have ha := (TupleVal.append_splitLeft_splitRight a).symm
  have hb := (TupleVal.append_splitLeft_splitRight b).symm
  conv_lhs => rw [ha, hb]
  exact eval_joinImpTuple_left I _ _ _ _ _ a.splitLeft b.splitLeft a.splitRight b.splitRight x

private lemma eval_canonicalJoinTypeOp_arrow_right {C : StarType W → Type c}
    (I : StarTargetInterp G C) (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (ρ σ : FiniteType L.Ground)
    (a b : TupleVal G (canonicalTypePos tPosG tNegG (.arrow ρ σ)))
    (ad : TupleVal G (canonicalTypeNeg tPosG tNegG (.arrow ρ σ))) :
    TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple
        ((canonicalJoinTypeOp tPosG tNegG tJoinG (.arrow ρ σ)).eval I)
        (TupleVal.append a b))) ad =
      TupleVal.unionTuple (TupleVal.applyTuple a.splitRight ad)
        (TupleVal.applyTuple b.splitRight ad) := by
  have ha := (TupleVal.append_splitLeft_splitRight a).symm
  have hb := (TupleVal.append_splitLeft_splitRight b).symm
  conv_lhs => rw [ha, hb]
  exact eval_joinImpTuple_right I _ _ _ _ _ a.splitLeft b.splitLeft a.splitRight b.splitRight ad

/-- Commutativity of the canonical joining-of-bounds operator at every finite type, assuming
commutativity on ground types. -/
theorem canonicalJoinTypeOp_comm {C : StarType W → Type c} (I : StarTargetInterp G C)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (tJoinG_comm : ∀ (X : L.Ground) (a b : TupleVal G (tPosG X)),
      TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b) =
        TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append b a))
    (σ : FiniteType L.Ground) (a b : TupleVal G (canonicalTypePos tPosG tNegG σ)) :
    TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG σ).eval I)
        (TupleVal.append a b) =
      TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG σ).eval I)
        (TupleVal.append b a) := by
  induction σ with
  | ground X => exact tJoinG_comm X a b
  | arrow ρ σ _ ihσ =>
    rw [← TupleVal.append_splitLeft_splitRight
        (TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG (.arrow ρ σ)).eval I)
          (TupleVal.append a b)),
      ← TupleVal.append_splitLeft_splitRight
        (TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG (.arrow ρ σ)).eval I)
          (TupleVal.append b a))]
    congr 1
    · apply applyTuple_ext_local; intro x
      rw [eval_canonicalJoinTypeOp_arrow_left, eval_canonicalJoinTypeOp_arrow_left, ihσ]
    · apply applyTuple_ext_local; intro ad
      rw [eval_canonicalJoinTypeOp_arrow_right, eval_canonicalJoinTypeOp_arrow_right,
        TupleVal.unionTuple_comm]

/-- Monotonicity of the canonical joining-of-bounds operator at every finite type, assuming
monotonicity on ground types. -/
theorem canonicalJoinTypeOp_mono {C : StarType W → Type c} (I : StarTargetInterp G C)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (tJoinG_mono : ∀ (X : L.Ground) (x : M.carrier (.ground X))
      (a b : TupleVal G (tPosG X)) (d : TupleVal G (tNegG X)),
      tRelG X x a d →
        tRelG X x (TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b)) d)
    (σ : FiniteType L.Ground) (x : M.carrier σ)
    (a b : TupleVal G (canonicalTypePos tPosG tNegG σ))
    (d : TupleVal G (canonicalTypeNeg tPosG tNegG σ))
    (h : canonicalTypeRel tPosG tNegG tRelG σ x a d) :
    canonicalTypeRel tPosG tNegG tRelG σ x
      (TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG σ).eval I)
        (TupleVal.append a b)) d := by
  induction σ with
  | ground X => exact tJoinG_mono X x a b d h
  | arrow ρ σ _ ihσ =>
    rw [canonicalTypeRel_arrow] at h ⊢; intro y hy
    rw [eval_canonicalJoinTypeOp_arrow_left]
    apply ihσ; apply h y; intro pb hpb; apply hy pb
    rw [eval_canonicalJoinTypeOp_arrow_right]; exact TupleVal.mem_unionTuple_left hpb

/-- Right monotonicity of the canonical joining-of-bounds operator at every finite type. -/
theorem canonicalJoinTypeOp_mono_right {C : StarType W → Type c} (I : StarTargetInterp G C)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (tJoinG_comm : ∀ (X : L.Ground) (a b : TupleVal G (tPosG X)),
      TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b) =
        TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append b a))
    (tJoinG_mono : ∀ (X : L.Ground) (x : M.carrier (.ground X))
      (a b : TupleVal G (tPosG X)) (d : TupleVal G (tNegG X)),
      tRelG X x a d →
        tRelG X x (TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b)) d)
    (σ : FiniteType L.Ground) (x : M.carrier σ)
    (a b : TupleVal G (canonicalTypePos tPosG tNegG σ))
    (d : TupleVal G (canonicalTypeNeg tPosG tNegG σ))
    (h : canonicalTypeRel tPosG tNegG tRelG σ x b d) :
    canonicalTypeRel tPosG tNegG tRelG σ x
      (TupleVal.applyTuple ((canonicalJoinTypeOp tPosG tNegG tJoinG σ).eval I)
        (TupleVal.append a b)) d := by
  rw [canonicalJoinTypeOp_comm I tPosG tNegG tJoinG tJoinG_comm σ a b]
  exact canonicalJoinTypeOp_mono I tPosG tNegG tRelG tJoinG tJoinG_mono σ x b a d h

/-- Proposition 5.5: if the ground relation symbols of `B₀` and the ground type-informative
predicates `tRelG` admit joining-of-bounds operations, then `canonicalTypeBase B₀ tPosG tNegG tRelG`
has the joining-of-bounds property (`JoiningOfBounds`). -/
def canonicalJoiningOfBounds (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (rJoin : ∀ r : L.Rel,
      ClosedStarTermTuple C (funTuple (B₀.posTypes r ++ B₀.posTypes r) (B₀.posTypes r)))
    (rJoin_comm : ∀ (r : L.Rel) (a b : TupleVal G (B₀.posTypes r)),
      TupleVal.applyTuple ((rJoin r).eval I) (TupleVal.append a b) =
        TupleVal.applyTuple ((rJoin r).eval I) (TupleVal.append b a))
    (rJoin_mono : ∀ (r : L.Rel) (xs : SrcTupleVal M.carrier (L.relArity r))
      (a b : TupleVal G (B₀.posTypes r)) (d : TupleVal G (B₀.negTypes r)),
      B₀.relInterp r xs a d →
        B₀.relInterp r xs (TupleVal.applyTuple ((rJoin r).eval I) (TupleVal.append a b)) d)
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (tJoinG_comm : ∀ (X : L.Ground) (a b : TupleVal G (tPosG X)),
      TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b) =
        TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append b a))
    (tJoinG_mono : ∀ (X : L.Ground) (x : M.carrier (.ground X))
      (a b : TupleVal G (tPosG X)) (d : TupleVal G (tNegG X)),
      tRelG X x a d →
        tRelG X x (TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b)) d) :
    JoiningOfBounds (BaseInterp.canonicalTypeBase B₀ tPosG tNegG tRelG) I D where
  joinOp
    | .inl r => rJoin r
    | .inr σ => canonicalJoinTypeOp tPosG tNegG tJoinG σ
  joinRel_comm
    | .inl r => rJoin_comm r
    | .inr σ => canonicalJoinTypeOp_comm I tPosG tNegG tJoinG tJoinG_comm σ
  joinRel_mono
    | .inl r => rJoin_mono r
    | .inr σ => fun args a b d h ↦
        canonicalJoinTypeOp_mono I tPosG tNegG tRelG tJoinG tJoinG_mono σ args.1 a b d h

/-- Specialization of `canonicalTypeBase_cond_interp_of_join` using ground joining-of-bounds
operations `tJoinG` lifted by `canonicalJoinTypeOp`. -/
theorem BaseInterp.canonicalTypeBase_cond_interp_of_groundJoin (B₀ : BaseInterp L M W G)
    (tPosG tNegG : L.Ground → List (StarType W))
    (tRelG : ∀ X : L.Ground, M.carrier (.ground X) →
      TupleVal G (tPosG X) → TupleVal G (tNegG X) → Prop)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (σ : FiniteType L.Ground)
    (hCond₀ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolZero)) x) y = x)
    (hCond₁ : ∀ x y : M.carrier σ,
      M.app (M.app (M.app (M.constVal (spec.condConst σ)) (M.constVal spec.boolOne)) x) y = y)
    (tJoinG : ∀ X : L.Ground, ClosedStarTermTuple C (funTuple (tPosG X ++ tPosG X) (tPosG X)))
    (tJoinG_comm : ∀ (X : L.Ground) (a b : TupleVal G (tPosG X)),
      TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b) =
        TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append b a))
    (tJoinG_mono : ∀ (X : L.Ground) (x : M.carrier (.ground X))
      (a b : TupleVal G (tPosG X)) (d : TupleVal G (tNegG X)),
      tRelG X x a d →
        tRelG X x (TupleVal.applyTuple ((tJoinG X).eval I) (TupleVal.append a b)) d) :
    (canonicalTypeBase B₀ tPosG tNegG tRelG).IsUInterpretable I D
      (SrcFormula.typePred (.arrow (.ground spec.boolSort) (.arrow σ (.arrow σ σ)))
        (SrcTerm.const (L := L.withTypePreds) (Γ := []) (spec.condConst σ))) :=
  canonicalTypeBase_cond_interp_of_join B₀ tPosG tNegG tRelG I D spec hBool σ hCond₀ hCond₁
    (canonicalJoinTypeOp tPosG tNegG tJoinG σ)
    (canonicalJoinTypeOp_comm I tPosG tNegG tJoinG tJoinG_comm σ)
    (canonicalJoinTypeOp_mono I tPosG tNegG tRelG tJoinG tJoinG_mono σ)

end CanonicalJoin

end FunctionalInterpretation
