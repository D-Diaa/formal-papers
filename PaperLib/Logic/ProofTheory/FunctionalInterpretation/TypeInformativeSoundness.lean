module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformInterpretation

/-!
# Type-Informative Base Interpretations, Relativization, and Soundness

This module develops type-informative base interpretations ($\mathcal{I}$-interpretations),
concrete examples, syntactic relativization of intuitionistic finite-type sequent derivations,
and the Main Soundness Theorem reduction on top of the uniform functional interpretation.

## Main declarations

- `FunctionalInterpretation.BaseInterp.mkTypePredBase`,
  `FunctionalInterpretation.BaseInterp.preciseTypeBase`,
  `FunctionalInterpretation.BaseInterp.finiteSetTypeBase`,
  `FunctionalInterpretation.BaseInterp.uniformTypeBase`.
- `FunctionalInterpretation.BaseInterp.isUInterpretable_appClosureSentence_iff`,
  `FunctionalInterpretation.BaseInterp.preciseTypeBase_isTypeInformative`,
  `FunctionalInterpretation.BaseInterp.uniformTypeBase_isTypeInformative`.
- `FunctionalInterpretation.RelativizedAx`, `FunctionalInterpretation.terms_lemma`,
  `FunctionalInterpretation.relativize_seqDeriv`.
- `FunctionalInterpretation.BaseInterp.isUInterpretable_forAllList_iff`,
  `FunctionalInterpretation.BaseInterp.isUInterpretable_rename`,
  `FunctionalInterpretation.BaseInterp.isIInterpretable_iff`,
  `FunctionalInterpretation.BaseInterp.isIInterpretable_allList_of_hasNoPosIWit`.
- `FunctionalInterpretation.BaseInterp.IsISequentWitnessed`,
  `FunctionalInterpretation.BaseInterp.isSoundBaseInterp_relativizedAx`,
  `FunctionalInterpretation.BaseInterp.isISequentWitnessed_of_uSequentWitnessed_relativize`,
  `FunctionalInterpretation.BaseInterp.isIInterpretable_of_isISequentWitnessed_nil`.
-/

public section

namespace FunctionalInterpretation

universe u v w z a b c

/-! ### Base interpretations of type-informative predicates -/

namespace BaseInterp

section Examples

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- Combine a base interpretation `B₀` of `L` with a family `(tPos, tNeg, tRel)` interpreting
every type-informative predicate $\mathcal{I}_\sigma$ into a base interpretation of
`L.withTypePreds`. -/
@[expose]
def mkTypePredBase (B₀ : BaseInterp L M W G)
    (tPos : FiniteType L.Ground → List (StarType W))
    (tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) :
    BaseInterp L.withTypePreds M.toWithTypePreds W G where
  posTypes := Sum.elim B₀.posTypes tPos
  negTypes := Sum.elim B₀.negTypes tNeg
  relInterp
    | .inl r, args, p, q => B₀.relInterp r args p q
    | .inr σ, args, p, q => tRel σ args.1 p q

@[simp] lemma mkTypePredBase_posTypes_inl (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (r : L.Rel) :
    (mkTypePredBase B₀ tPos tNeg tRel).posTypes (.inl r) = B₀.posTypes r := rfl

@[simp] lemma mkTypePredBase_negTypes_inl (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (r : L.Rel) :
    (mkTypePredBase B₀ tPos tNeg tRel).negTypes (.inl r) = B₀.negTypes r := rfl

@[simp] lemma mkTypePredBase_relInterp_inl (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (r : L.Rel)
    (args : SrcTupleVal M.carrier (L.relArity r))
    (p : TupleVal G (B₀.posTypes r)) (q : TupleVal G (B₀.negTypes r)) :
    (mkTypePredBase B₀ tPos tNeg tRel).relInterp (.inl r) args p q = B₀.relInterp r args p q := rfl

lemma mkTypePredBase_typePosTypes (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (σ : FiniteType L.Ground) :
    (mkTypePredBase B₀ tPos tNeg tRel).typePosTypes σ = tPos σ := rfl

lemma mkTypePredBase_typeNegTypes (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (σ : FiniteType L.Ground) :
    (mkTypePredBase B₀ tPos tNeg tRel).typeNegTypes σ = tNeg σ := rfl

@[simp] lemma mkTypePredBase_typeRel (B₀ : BaseInterp L M W G)
    (tPos tNeg : FiniteType L.Ground → List (StarType W))
    (tRel : (σ : FiniteType L.Ground) → M.carrier σ →
      TupleVal G (tPos σ) → TupleVal G (tNeg σ) → Prop) (σ : FiniteType L.Ground)
    (x : M.carrier σ) (p : TupleVal G (tPos σ)) (q : TupleVal G (tNeg σ)) :
    (mkTypePredBase B₀ tPos tNeg tRel).typeRel σ x p q = tRel σ x p q := rfl

/-- The **precise interpretation** of type-informative predicates: $\boldsymbol{\tau}_\sigma^+ =
[\sigma]$, $\boldsymbol{\tau}_\sigma^- = []$, and
$\langle \mathcal{I}_\sigma(x) \rangle^a \equiv (x = a)$. -/
@[expose]
def preciseTypeBase (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) :
    BaseInterp L.withTypePreds (TypeStructure.full L G e c).toWithTypePreds L.Ground G :=
  mkTypePredBase B₀ (fun σ ↦ [StarType.ofFiniteType σ]) (fun _ ↦ [])
    (fun σ x p _ ↦ x = cast (StarType.eval_ofFiniteType G σ) p.1)

lemma preciseTypeBase_typePosTypes (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (preciseTypeBase L G e c B₀).typePosTypes σ = [StarType.ofFiniteType σ] := rfl

lemma preciseTypeBase_typeNegTypes (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (preciseTypeBase L G e c B₀).typeNegTypes σ = [] := rfl

@[simp] lemma preciseTypeBase_typeRel (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground)
    (x : σ.eval G) (p : TupleVal G [StarType.ofFiniteType σ]) (q : TupleVal G []) :
    (preciseTypeBase L G e c B₀).typeRel σ x p q =
      (x = cast (StarType.eval_ofFiniteType G σ) p.1) := rfl

theorem preciseTypeBase_typeHasNoNegWit (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (preciseTypeBase L G e c B₀).TypeHasNoNegWit σ := rfl

/-- The **finite-set interpretation** of type-informative predicates: $\boldsymbol{\tau}_\sigma^+
= [\sigma^*]$, $\boldsymbol{\tau}_\sigma^- = []$, and
$\langle \mathcal{I}_\sigma(x) \rangle^a \equiv (x \in a)$. -/
@[expose]
def finiteSetTypeBase (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) :
    BaseInterp L.withTypePreds (TypeStructure.full L G e c).toWithTypePreds L.Ground G :=
  mkTypePredBase B₀ (fun σ ↦ [.star (StarType.ofFiniteType σ)]) (fun _ ↦ [])
    (fun σ x p _ ↦
      @Membership.mem ((StarType.ofFiniteType σ).eval G)
        (NonemptyFinSet ((StarType.ofFiniteType σ).eval G)) NonemptyFinSet.instMembership
        p.1 (cast (StarType.eval_ofFiniteType G σ).symm x))

lemma finiteSetTypeBase_typePosTypes (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (finiteSetTypeBase L G e c B₀).typePosTypes σ = [.star (StarType.ofFiniteType σ)] := rfl

lemma finiteSetTypeBase_typeNegTypes (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (finiteSetTypeBase L G e c B₀).typeNegTypes σ = [] := rfl

@[simp] lemma finiteSetTypeBase_typeRel (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground)
    (x : σ.eval G) (p : TupleVal G [.star (StarType.ofFiniteType σ)]) (q : TupleVal G []) :
    (finiteSetTypeBase L G e c B₀).typeRel σ x p q =
      @Membership.mem ((StarType.ofFiniteType σ).eval G)
        (NonemptyFinSet ((StarType.ofFiniteType σ).eval G)) NonemptyFinSet.instMembership
        p.1 (cast (StarType.eval_ofFiniteType G σ).symm x) := rfl

theorem finiteSetTypeBase_typeHasNoNegWit (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G) (σ : FiniteType L.Ground) :
    (finiteSetTypeBase L G e c B₀).TypeHasNoNegWit σ := rfl

/-- The **uniform interpretation** of type-informative predicates: $\boldsymbol{\tau}_\sigma^+ =
\boldsymbol{\tau}_\sigma^- = []$, and $\langle \mathcal{I}_\sigma(x) \rangle \equiv \top$. -/
@[expose]
def uniformTypeBase (B₀ : BaseInterp L M W G) :
    BaseInterp L.withTypePreds M.toWithTypePreds W G :=
  mkTypePredBase B₀ (fun _ ↦ []) (fun _ ↦ []) (fun _ _ _ _ ↦ True)

lemma uniformTypeBase_typePosTypes (B₀ : BaseInterp L M W G) (σ : FiniteType L.Ground) :
    (uniformTypeBase B₀).typePosTypes σ = [] := rfl

lemma uniformTypeBase_typeNegTypes (B₀ : BaseInterp L M W G) (σ : FiniteType L.Ground) :
    (uniformTypeBase B₀).typeNegTypes σ = [] := rfl

@[simp] lemma uniformTypeBase_typeRel (B₀ : BaseInterp L M W G) (σ : FiniteType L.Ground)
    (x : M.carrier σ) (p : TupleVal G []) (q : TupleVal G []) :
    (uniformTypeBase B₀).typeRel σ x p q = True := rfl

theorem uniformTypeBase_typeIsWitFree (B₀ : BaseInterp L M W G) (σ : FiniteType L.Ground) :
    (uniformTypeBase B₀).TypeIsWitFree σ := ⟨rfl, rfl⟩

end Examples

/-! ### Application-closure criterion and type-informativeness of examples -/

section AppClosureCriterion

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

private def castClosed {C : StarType W → Type c} {σs τs : List (StarType W)}
    (h : σs = τs) (ts : ClosedStarTermTuple C σs) : ClosedStarTermTuple C τs :=
  cast (congrArg (ClosedStarTermTuple C) h) ts

private lemma eval_castClosed {C : StarType W → Type c} (I : StarTargetInterp G C)
    {σs τs : List (StarType W)} (h : σs = τs) (ts : ClosedStarTermTuple C σs) :
    (castClosed h ts).eval I = cast (congrArg (TupleVal G) h) (ts.eval I) := by subst h; rfl

private lemma applyTuple_cast_cod {αs βs₁ βs₂ : List (StarType W)} (h : βs₁ = βs₂)
    (fs : TupleVal G (funTuple αs βs₁)) (x : TupleVal G αs) :
    TupleVal.applyTuple (cast (congrArg (TupleVal G) (congrArg (funTuple αs) h)) fs) x =
      cast (congrArg (TupleVal G) h) (TupleVal.applyTuple fs x) := by subst h; rfl

private lemma applyTuple_cast_dom {αs₁ αs₂ βs : List (StarType W)} (h : αs₁ = αs₂)
    (fs : TupleVal G (funTuple αs₁ βs)) (x : TupleVal G αs₂) :
    TupleVal.applyTuple
        (cast (congrArg (TupleVal G) (congrArg (fun τs ↦ funTuple τs βs) h)) fs) x =
      TupleVal.applyTuple fs (cast (congrArg (TupleVal G) h.symm) x) := by subst h; rfl

private lemma appClosure_mp
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ τ : FiniteType L.Ground)
    (h : B.IsUInterpretable I D (appClosureSentence L σ τ)) :
    ∃ (q : ClosedStarTermTuple C
          (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
            (starTuple (B.typeNegTypes σ))))
      (r : ClosedStarTermTuple C
          (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
            (starTuple (B.typeNegTypes (.arrow σ τ)))))
      (t : ClosedStarTermTuple C
          (funTuple (B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) (B.typePosTypes τ))),
      ∀ (a : TupleVal G (B.typePosTypes σ)) (cVal : TupleVal G (B.typePosTypes (.arrow σ τ)))
        (v : TupleVal G (B.typeNegTypes τ)) (x : M.carrier σ) (f : M.carrier (.arrow σ τ)),
        D.tupleMem a → D.tupleMem cVal → D.tupleMem v →
        (∀ b : TupleVal G (B.typeNegTypes σ),
          TupleVal.mem b (TupleVal.applyTuple (q.eval I)
            (TupleVal.append (TupleVal.append a cVal) v)) → B.typeRel σ x a b) →
        (∀ d : TupleVal G (B.typeNegTypes (.arrow σ τ)),
          TupleVal.mem d (TupleVal.applyTuple (r.eval I)
            (TupleVal.append (TupleVal.append a cVal) v)) →
          B.typeRel (.arrow σ τ) f cVal d) →
        B.typeRel τ (M.app f x)
          (TupleVal.applyTuple (t.eval I) (TupleVal.append a cVal)) v := by
  let Pσ := B.typePosTypes σ; let Nσ := B.typeNegTypes σ
  let Pf := B.typePosTypes (.arrow σ τ); let Nf := B.typeNegTypes (.arrow σ τ)
  let Pτ := B.typePosTypes τ; let Nτ := B.typeNegTypes τ
  rcases h with ⟨fg0, hfg⟩
  let fg : ClosedStarTermTuple C
      (funTuple (Pσ ++ Pf) Pτ ++ funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple (Nσ ++ Nf))) := fg0
  let t := fg.splitLeft; let qr := fg.splitRight
  let qr' := castClosed (congrArg (funTuple ((Pσ ++ Pf) ++ Nτ)) (starTuple_append Nσ Nf)) qr
  let q := StarTermTuple.lamsTuple ((StarTermTuple.applyTermTuple (StarTermTuple.ofClosed qr')
    (StarTermTuple.varsRevPrefix ((Pσ ++ Pf) ++ Nτ) [])).splitLeft)
  let r := StarTermTuple.lamsTuple ((StarTermTuple.applyTermTuple (StarTermTuple.ofClosed qr')
    (StarTermTuple.varsRevPrefix ((Pσ ++ Pf) ++ Nτ) [])).splitRight)
  refine ⟨q, r, t, fun a cVal v x f ha hc hv hq hr ↦ ?_⟩
  have h1 := hfg (PUnit.unit : SrcEnv M.toWithTypePreds [])
    (TupleVal.append (TupleVal.append a cVal) v)
    ((D.tupleMem_append _ _).mpr ⟨(D.tupleMem_append _ _).mpr ⟨ha, hc⟩, hv⟩) x f
  have hmain : (∀ bd : TupleVal G (Nσ ++ Nf),
      TupleVal.mem bd (TupleVal.applyTuple (TupleVal.splitRight (ClosedStarTermTuple.eval I fg))
        (TupleVal.append (TupleVal.append a cVal) v)) →
      B.typeRel σ x a (TupleVal.splitLeft bd) ∧
        B.typeRel (.arrow σ τ) f cVal (TupleVal.splitRight bd)) →
      B.typeRel τ (M.app f x) (TupleVal.applyTuple
        (TupleVal.splitLeft (ClosedStarTermTuple.eval I fg)) (TupleVal.append a cVal)) v := by
    intro hAnt
    have hres := h1 (fun pb hpb ↦ by
      rcases hAnt pb hpb with ⟨h1', h2'⟩
      refine ⟨?_, ?_⟩
      · change B.typeRel σ x (TupleVal.splitLeft (TupleVal.splitLeft
          (TupleVal.append (TupleVal.append a cVal) v))) (TupleVal.splitLeft pb)
        rw [TupleVal.splitLeft_append, TupleVal.splitLeft_append]; exact h1'
      · change B.typeRel (.arrow σ τ) f (TupleVal.splitRight (TupleVal.splitLeft
          (TupleVal.append (TupleVal.append a cVal) v))) (TupleVal.splitRight pb)
        rw [TupleVal.splitLeft_append, TupleVal.splitRight_append]; exact h2')
    change B.typeRel τ (M.app f x) (TupleVal.applyTuple (TupleVal.splitLeft
      (ClosedStarTermTuple.eval I fg))
        (TupleVal.splitLeft (TupleVal.append (TupleVal.append a cVal) v)))
      (TupleVal.splitRight (TupleVal.append (TupleVal.append a cVal) v)) at hres
    rwa [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hres
  have hqr'_app : TupleVal.applyTuple (ClosedStarTermTuple.eval I qr')
      (TupleVal.append (TupleVal.append a cVal) v) =
      cast (congrArg (TupleVal G) (starTuple_append Nσ Nf))
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I qr)
          (TupleVal.append (TupleVal.append a cVal) v)) := by
    rw [eval_castClosed, applyTuple_cast_cod (starTuple_append Nσ Nf)]
  have hq_app : TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
      (TupleVal.append (TupleVal.append a cVal) v) = TupleVal.splitLeft
        (cast (congrArg (TupleVal G) (starTuple_append Nσ Nf)) (TupleVal.applyTuple
          (ClosedStarTermTuple.eval I qr) (TupleVal.append (TupleVal.append a cVal) v))) := by
    simp only [q, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed]
    rw [StarTermTuple.eval_varsRevPrefix (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
      hqr'_app]
  have hr_app : TupleVal.applyTuple (ClosedStarTermTuple.eval I r)
      (TupleVal.append (TupleVal.append a cVal) v) = TupleVal.splitRight
        (cast (congrArg (TupleVal G) (starTuple_append Nσ Nf)) (TupleVal.applyTuple
          (ClosedStarTermTuple.eval I qr) (TupleVal.append (TupleVal.append a cVal) v))) := by
    simp only [r, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_splitRight,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed]
    rw [StarTermTuple.eval_varsRevPrefix (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
      hqr'_app]
  have hqr_eval : TupleVal.splitRight (ClosedStarTermTuple.eval I fg) =
      ClosedStarTermTuple.eval I qr :=
    (StarTermTuple.eval_splitRight I fg (PUnit.unit : TupleVal G [])).symm
  rw [ClosedStarTermTuple.eval_def I fg,
    (StarTermTuple.eval_splitLeft I fg (PUnit.unit : TupleVal G [])).symm,
    ← ClosedStarTermTuple.eval_def I t] at hmain
  apply hmain; intro bd hbd
  have hbd' : TupleVal.mem (TupleVal.append (TupleVal.splitLeft bd) (TupleVal.splitRight bd))
      (cast (congrArg (TupleVal G) (starTuple_append Nσ Nf).symm) (TupleVal.append
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
          (TupleVal.append (TupleVal.append a cVal) v))
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I r)
          (TupleVal.append (TupleVal.append a cVal) v)))) := by
    rw [TupleVal.append_splitLeft_splitRight, hq_app, hr_app, TupleVal.append_splitLeft_splitRight,
      cast_cast, cast_eq, ← hqr_eval]
    exact hbd
  rcases (TupleVal.mem_append (TupleVal.splitLeft bd) (TupleVal.splitRight bd) _ _).mp hbd' with
    ⟨hb, hd⟩
  exact ⟨hq _ hb, hr _ hd⟩

private lemma appClosure_mpr
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ τ : FiniteType L.Ground)
    (h : ∃ (q : ClosedStarTermTuple C
          (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
            (starTuple (B.typeNegTypes σ))))
      (r : ClosedStarTermTuple C
          (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
            (starTuple (B.typeNegTypes (.arrow σ τ)))))
      (t : ClosedStarTermTuple C
          (funTuple (B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) (B.typePosTypes τ))),
      ∀ (a : TupleVal G (B.typePosTypes σ)) (cVal : TupleVal G (B.typePosTypes (.arrow σ τ)))
        (v : TupleVal G (B.typeNegTypes τ)) (x : M.carrier σ) (f : M.carrier (.arrow σ τ)),
        D.tupleMem a → D.tupleMem cVal → D.tupleMem v →
        (∀ b : TupleVal G (B.typeNegTypes σ),
          TupleVal.mem b (TupleVal.applyTuple (q.eval I)
            (TupleVal.append (TupleVal.append a cVal) v)) → B.typeRel σ x a b) →
        (∀ d : TupleVal G (B.typeNegTypes (.arrow σ τ)),
          TupleVal.mem d (TupleVal.applyTuple (r.eval I)
            (TupleVal.append (TupleVal.append a cVal) v)) →
          B.typeRel (.arrow σ τ) f cVal d) →
        B.typeRel τ (M.app f x)
          (TupleVal.applyTuple (t.eval I) (TupleVal.append a cVal)) v) :
    B.IsUInterpretable I D (appClosureSentence L σ τ) := by
  let Pσ := B.typePosTypes σ; let Nσ := B.typeNegTypes σ
  let Pf := B.typePosTypes (.arrow σ τ); let Nf := B.typeNegTypes (.arrow σ τ)
  let Nτ := B.typeNegTypes τ
  rcases h with ⟨q, r, t, hqrt⟩
  let qr' : ClosedStarTermTuple C (funTuple ((Pσ ++ Pf) ++ Nτ) (starTuple Nσ ++ starTuple Nf)) :=
    StarTermTuple.lamsTuple (StarTermTuple.append
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed q)
        (StarTermTuple.varsRevPrefix ((Pσ ++ Pf) ++ Nτ) []))
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed r)
        (StarTermTuple.varsRevPrefix ((Pσ ++ Pf) ++ Nτ) [])))
  let qr := castClosed (congrArg (funTuple ((Pσ ++ Pf) ++ Nτ)) (starTuple_append Nσ Nf).symm) qr'
  refine ⟨StarTermTuple.append t qr, fun env acv0 hacv0 x f hAnt ↦ ?_⟩
  let acv : TupleVal G ((Pσ ++ Pf) ++ Nτ) := acv0
  let a := TupleVal.splitLeft (TupleVal.splitLeft acv)
  let cVal := TupleVal.splitRight (TupleVal.splitLeft acv)
  let v := TupleVal.splitRight acv
  have hac : TupleVal.append a cVal = TupleVal.splitLeft acv :=
    TupleVal.append_splitLeft_splitRight (TupleVal.splitLeft acv)
  have hacv_eq : TupleVal.append (TupleVal.append a cVal) v = acv := by
    rw [hac]; exact TupleVal.append_splitLeft_splitRight acv
  have hqr_app : TupleVal.applyTuple (qr.eval I) acv =
      cast (congrArg (TupleVal G) (starTuple_append Nσ Nf).symm)
        (TupleVal.append (TupleVal.applyTuple (q.eval I) acv)
          (TupleVal.applyTuple (r.eval I) acv)) := by
    rw [eval_castClosed, applyTuple_cast_cod (starTuple_append Nσ Nf).symm]; congr 1
    simp only [qr', ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed]
    rw [StarTermTuple.eval_varsRevPrefix (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G []))]
  have hAnt' : ∀ bd : TupleVal G (Nσ ++ Nf),
      TupleVal.mem bd (TupleVal.applyTuple (ClosedStarTermTuple.eval I qr) acv) →
      B.typeRel σ x a (TupleVal.splitLeft bd) ∧
        B.typeRel (.arrow σ τ) f cVal (TupleVal.splitRight bd) := by
    intro bd hbd; apply hAnt bd
    change TupleVal.mem bd (TupleVal.applyTuple
      (TupleVal.splitRight (StarTermTuple.eval I (StarTermTuple.append t qr) PUnit.unit)) acv0)
    rwa [StarTermTuple.eval_append I t qr (PUnit.unit : TupleVal G []), TupleVal.splitRight_append]
  have hgoal := hqrt a cVal v x f
    (D.tupleMem_splitLeft (D.tupleMem_splitLeft hacv0))
    (D.tupleMem_splitRight (D.tupleMem_splitLeft hacv0)) (D.tupleMem_splitRight hacv0)
    (fun b hb ↦ by
      obtain ⟨d₀, hd₀⟩ :=
        TupleVal.exists_mem (TupleVal.applyTuple (ClosedStarTermTuple.eval I r) acv)
      rw [hacv_eq] at hb
      have h1 := (hAnt' (TupleVal.append b d₀)
        (by rw [hqr_app]; exact (TupleVal.mem_append b d₀ _ _).mpr ⟨hb, hd₀⟩)).1
      simpa only [TupleVal.splitLeft_append] using h1)
    (fun d hd ↦ by
      obtain ⟨b₀, hb₀⟩ :=
        TupleVal.exists_mem (TupleVal.applyTuple (ClosedStarTermTuple.eval I q) acv)
      rw [hacv_eq] at hd
      have h2 := (hAnt' (TupleVal.append b₀ d)
        (by rw [hqr_app]; exact (TupleVal.mem_append b₀ d _ _).mpr ⟨hb₀, hd⟩)).2
      simpa only [TupleVal.splitRight_append] using h2)
  change B.typeRel τ (M.app f x) (TupleVal.applyTuple
    (TupleVal.splitLeft (StarTermTuple.eval I (StarTermTuple.append t qr) PUnit.unit))
    (TupleVal.splitLeft acv)) v
  rwa [StarTermTuple.eval_append I t qr (PUnit.unit : TupleVal G []),
    TupleVal.splitLeft_append, ← hac]

/-- Unwinding criterion for $\mathcal{U}$-interpretability of the application-closure sentence
$\forall x^\sigma \forall f^{\sigma \to \tau} (\mathcal{I}_\sigma(x) \land
\mathcal{I}_{\sigma \to \tau}(f) \to \mathcal{I}_\tau(f x))$. -/
theorem isUInterpretable_appClosureSentence_iff
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ τ : FiniteType L.Ground) :
    B.IsUInterpretable I D (appClosureSentence L σ τ) ↔
      ∃ (q : ClosedStarTermTuple C
            (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
              (starTuple (B.typeNegTypes σ))))
        (r : ClosedStarTermTuple C
            (funTuple ((B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) ++ B.typeNegTypes τ)
              (starTuple (B.typeNegTypes (.arrow σ τ)))))
        (t : ClosedStarTermTuple C
            (funTuple (B.typePosTypes σ ++ B.typePosTypes (.arrow σ τ)) (B.typePosTypes τ))),
        ∀ (a : TupleVal G (B.typePosTypes σ)) (cVal : TupleVal G (B.typePosTypes (.arrow σ τ)))
          (v : TupleVal G (B.typeNegTypes τ)) (x : M.carrier σ) (f : M.carrier (.arrow σ τ)),
          D.tupleMem a → D.tupleMem cVal → D.tupleMem v →
          (∀ b : TupleVal G (B.typeNegTypes σ),
            TupleVal.mem b (TupleVal.applyTuple (q.eval I)
              (TupleVal.append (TupleVal.append a cVal) v)) → B.typeRel σ x a b) →
          (∀ d : TupleVal G (B.typeNegTypes (.arrow σ τ)),
            TupleVal.mem d (TupleVal.applyTuple (r.eval I)
              (TupleVal.append (TupleVal.append a cVal) v)) →
            B.typeRel (.arrow σ τ) f cVal d) →
          B.typeRel τ (M.app f x)
            (TupleVal.applyTuple (t.eval I) (TupleVal.append a cVal)) v :=
  ⟨appClosure_mp B I D σ τ, appClosure_mpr B I D σ τ⟩

private lemma cast_arrow_apply {α₁ α₂ β₁ β₂ : Type z} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (f : α₁ → β₁) (x : α₁) :
    cast (congrArg₂ (fun A B ↦ A → B) hα hβ) f (cast hα x) = cast hβ (f x) := by
  subst hα; subst hβ; rfl

private lemma cast_combK_aux {A₁ A₂ B₁ B₂ : Type z} (hA : A₁ = A₂) (hB : B₁ = B₂) :
    cast (congrArg₂ (fun X Y ↦ X → Y → X) hA hB) (fun (x : A₁) (_ : B₁) ↦ x) =
      (fun (x : A₂) (_ : B₂) ↦ x) := by subst hA; subst hB; rfl

private lemma cast_combS_aux {A₁ A₂ B₁ B₂ C₁ C₂ : Type z}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) :
    cast (congrArg₂ (fun X Y ↦ X → Y)
        (congrArg₂ (fun X Y ↦ X → Y) hC (congrArg₂ (fun X Y ↦ X → Y) hB hA))
        (congrArg₂ (fun X Y ↦ X → Y)
          (congrArg₂ (fun X Y ↦ X → Y) hC hB)
          (congrArg₂ (fun X Y ↦ X → Y) hC hA)))
      (fun (f : C₁ → B₁ → A₁) (g : C₁ → B₁) (x : C₁) ↦ f x (g x)) =
      (fun (f : C₂ → B₂ → A₂) (g : C₂ → B₂) (x : C₂) ↦ f x (g x)) := by
  subst hA; subst hB; subst hC; rfl

/-- **Example 3.9**: The precise interpretation is a type-informative base interpretation whenever
the target star-calculus realizes every ground default and source constant of `L`. -/
theorem preciseTypeBase_isTypeInformative (L : FiniteTypeLang.{u, v, w}) (G : L.Ground → Type z)
    (e : ∀ X, G X) (c : ∀ {σ}, L.Const σ → σ.eval G)
    (B₀ : BaseInterp L (TypeStructure.full L G e c) L.Ground G)
    {C : StarType L.Ground → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (hDefault : ∀ X : L.Ground, I.defaultGroundVal X = e X)
    (hConst : ∀ {σ : FiniteType L.Ground} (k : L.Const σ),
      ∃ t : ClosedStarTerm C (StarType.ofFiniteType σ),
        cast (StarType.eval_ofFiniteType G σ) (t.eval I) = c k) :
    (preciseTypeBase L G e c B₀).IsTypeInformativeBaseInterp I D where
  const_interp k := by
    obtain ⟨t, ht⟩ := hConst k
    exact ⟨StarTermTuple.cons t .nil, fun _ _ _ ↦ ht.symm⟩
  defaultGround_interp X :=
    ⟨StarTermTuple.cons (.defaultGround X) .nil, fun _ _ _ ↦ (hDefault X).symm⟩
  combK_interp ρ σ := by
    refine ⟨StarTermTuple.cons StarTerm.combK .nil, fun _ _ _ ↦ ?_⟩
    have hK : (StarTerm.combK (C := C) (Γ := []) (σ := StarType.ofFiniteType ρ)
        (τ := StarType.ofFiniteType σ)).eval I PUnit.unit = fun x _ ↦ x :=
      StarTerm.eval_combK I (Γ := []) PUnit.unit
    change (fun (x : ρ.eval G) (_ : σ.eval G) ↦ x) =
      cast (StarType.eval_ofFiniteType G (.arrow ρ (.arrow σ ρ)))
        ((StarTerm.combK (C := C) (Γ := []) (σ := StarType.ofFiniteType ρ)
          (τ := StarType.ofFiniteType σ)).eval I PUnit.unit)
    rw [hK]
    exact (cast_combK_aux (StarType.eval_ofFiniteType G ρ) (StarType.eval_ofFiniteType G σ)).symm
  combS_interp ρ σ γ := by
    refine ⟨StarTermTuple.cons StarTerm.combS .nil, fun _ _ _ ↦ ?_⟩
    have hS : (StarTerm.combS (C := C) (Γ := []) (σ := StarType.ofFiniteType γ)
        (τ := StarType.ofFiniteType σ) (ρ := StarType.ofFiniteType ρ)).eval I PUnit.unit =
        fun f g x ↦ f x (g x) :=
      StarTerm.eval_combS I (Γ := []) PUnit.unit
    change (fun (f : γ.eval G → σ.eval G → ρ.eval G) (g : γ.eval G → σ.eval G) (x : γ.eval G) ↦
        f x (g x)) =
      cast (StarType.eval_ofFiniteType G
          (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ))))
        ((StarTerm.combS (C := C) (Γ := []) (σ := StarType.ofFiniteType γ)
          (τ := StarType.ofFiniteType σ) (ρ := StarType.ofFiniteType ρ)).eval I PUnit.unit)
    rw [hS]
    exact (cast_combS_aux (StarType.eval_ofFiniteType G ρ) (StarType.eval_ofFiniteType G σ)
      (StarType.eval_ofFiniteType G γ)).symm
  app_interp σ τ := by
    rw [isUInterpretable_appClosureSentence_iff]
    let tApp : ClosedStarTermTuple C
        (funTuple ([StarType.ofFiniteType σ] ++ [StarType.ofFiniteType (.arrow σ τ)])
          [StarType.ofFiniteType τ]) :=
      StarTermTuple.cons (.lam (.lam (.app (.var .here) (.var (.there .here))))) .nil
    refine ⟨.nil, .nil, tApp, fun a cVal _ x f _ _ _ hq hr ↦ ?_⟩
    have hx : x = cast (StarType.eval_ofFiniteType G σ) a.1 := hq PUnit.unit trivial
    have hf : f = cast (StarType.eval_ofFiniteType G (.arrow σ τ)) cVal.1 := hr PUnit.unit trivial
    rcases a with ⟨a₀, ⟨⟩⟩; rcases cVal with ⟨c₀, ⟨⟩⟩; subst hx; subst hf
    exact cast_arrow_apply (StarType.eval_ofFiniteType G σ) (StarType.eval_ofFiniteType G τ) c₀ a₀

/-- **Example 3.10**: The uniform interpretation is always a type-informative base interpretation.
-/
theorem uniformTypeBase_isTypeInformative (B₀ : BaseInterp L M W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I) :
    (uniformTypeBase B₀).IsTypeInformativeBaseInterp I D where
  const_interp _ := ⟨.nil, fun _ _ _ ↦ trivial⟩
  defaultGround_interp _ := ⟨.nil, fun _ _ _ ↦ trivial⟩
  combK_interp _ _ := ⟨.nil, fun _ _ _ ↦ trivial⟩
  combS_interp _ _ _ := ⟨.nil, fun _ _ _ ↦ trivial⟩
  app_interp _ _ := ⟨.nil, fun _ _ _ _ _ _ ↦ trivial⟩

end AppClosureCriterion
end BaseInterp

/-! ### Auxiliary relativized theory and syntactic relativization -/

section Relativization

variable {L : FiniteTypeLang.{u, v, w}}

/-- Empty variable renaming from `[]` into any context `Δ`. -/
def emptySrcRen {S : Type u} (Δ : List (FiniteType S)) : SrcRen [] Δ := fun v ↦ nomatch v

/-- Axioms of the auxiliary theory $\mathbf{S}_{\mathcal{I}}$ over `L.withTypePreds` associated
with a non-logical axiom family `Ax` on `L`: type-informativeness of all constants and combinators,
application closure, and relativized type-guarded source axioms. -/
inductive RelativizedAx
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) :
    ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L.withTypePreds Δ → Prop
  | const_typePred {Δ} {σ : FiniteType L.Ground} (k : L.Const σ) :
      RelativizedAx Ax (SrcFormula.typePred σ (SrcTerm.const (L := L.withTypePreds) (Γ := Δ) k))
  | defaultGround_typePred {Δ} (X : L.Ground) : RelativizedAx Ax
      (SrcFormula.typePred (.ground X) (SrcTerm.defaultGround (L := L.withTypePreds) (Γ := Δ) X))
  | combK_typePred {Δ} (ρ σ : FiniteType L.Ground) : RelativizedAx Ax
      (SrcFormula.typePred (.arrow ρ (.arrow σ ρ)) (SrcTerm.combK (L := L.withTypePreds) (Γ := Δ)))
  | combS_typePred {Δ} (ρ σ γ : FiniteType L.Ground) : RelativizedAx Ax (SrcFormula.typePred
      (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
      (SrcTerm.combS (L := L.withTypePreds) (Γ := Δ)))
  | appClosure {Δ} (σ τ : FiniteType L.Ground) :
      RelativizedAx Ax ((BaseInterp.appClosureSentence L σ τ).rename (emptySrcRen Δ))
  | relativized {Δ} {φ : SrcFormula L Δ} :
      Ax φ → RelativizedAx Ax (.imp (SrcFormula.andList (SrcFormula.typePredCtx Δ)) φ.relativize)

namespace SeqDeriv

variable {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
variable {Δ : List (FiniteType L.Ground)}

private theorem exch_move_right (Θ Γ₁ Γ₂ : List (SrcFormula L Δ)) {A C : SrcFormula L Δ}
    (h : SeqDeriv Ax (Θ ++ A :: (Γ₁ ++ Γ₂)) C) : SeqDeriv Ax (Θ ++ Γ₁ ++ A :: Γ₂) C := by
  induction Γ₁ generalizing Θ with
  | nil => simpa using h
  | cons B Γ₁ ih =>
    simpa [List.append_assoc] using ih (Θ ++ [B])
      (by simpa [List.append_assoc] using SeqDeriv.exchL h)

private theorem exch_move_left (Θ Γ₁ Γ₂ : List (SrcFormula L Δ)) {A C : SrcFormula L Δ}
    (h : SeqDeriv Ax (Θ ++ Γ₁ ++ A :: Γ₂) C) : SeqDeriv Ax (Θ ++ A :: (Γ₁ ++ Γ₂)) C := by
  induction Γ₁ generalizing Θ with
  | nil => simpa using h
  | cons B Γ₁ ih =>
    exact SeqDeriv.exchL (by
      simpa [List.append_assoc] using ih (Θ ++ [B]) (by simpa [List.append_assoc] using h))

private theorem remove_dup {A C : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (hmem : A ∈ Γ) (h : SeqDeriv Ax (A :: Γ) C) : SeqDeriv Ax Γ C := by
  rcases List.append_of_mem hmem with ⟨Γ₁, Γ₂, rfl⟩
  simpa using exch_move_right [] Γ₁ Γ₂
    (by simpa using SeqDeriv.contrL (by simpa using exch_move_left [A] Γ₁ Γ₂ (by simpa using h)))

/-- Structural weakening/contraction/exchange: if every formula in `Γ₁` occurs in `Γ₂`,
then any derivation from `Γ₁` yields a derivation from `Γ₂`. -/
theorem of_subset {Γ₁ Γ₂ : List (SrcFormula L Δ)} {C : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ₁ C) (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂) : SeqDeriv Ax Γ₂ C := by
  have hweakR : ∀ (Ψ : List (SrcFormula L Δ)), SeqDeriv Ax Γ₁ C → SeqDeriv Ax (Γ₁ ++ Ψ) C := by
    intro Ψ h0; induction Ψ with
    | nil => simpa using h0
    | cons B Ψ ihΨ => simpa using exch_move_right [] Γ₁ Ψ (by simpa using SeqDeriv.weakL ihΨ)
  have haux : ∀ (Θ : List (SrcFormula L Δ)),
      (∀ φ ∈ Θ, φ ∈ Γ₂) → SeqDeriv Ax (Θ ++ Γ₂) C → SeqDeriv Ax Γ₂ C := by
    intro Θ; induction Θ with
    | nil => intro _ h0; exact h0
    | cons A Θ ih =>
      intro hΘ hD
      exact ih (fun φ hφ ↦ hΘ φ (List.mem_cons_of_mem A hφ))
        (remove_dup (List.mem_append_right Θ (hΘ A (List.mem_cons_self ..))) hD)
  exact haux Γ₁ hsub (hweakR Γ₂ h)

/-- Membership axiom: any formula appearing in `Γ` is derivable from `Γ`. -/
theorem mem_deriv {Γ : List (SrcFormula L Δ)} {φ : SrcFormula L Δ} (hmem : φ ∈ Γ) :
    SeqDeriv Ax Γ φ :=
  of_subset (.id φ) (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hmem)

/-- Deriving the conjunction list `SrcFormula.andList Γ` from `Γ`. -/
theorem deriv_andList (Γ : List (SrcFormula L Δ)) : SeqDeriv Ax Γ (SrcFormula.andList Γ) := by
  induction Γ with
  | nil => exact .impR (.id .bot)
  | cons φ Γ ih =>
    exact .andR (mem_deriv (List.mem_cons_self ..))
      (of_subset ih (fun ψ hψ ↦ List.mem_cons_of_mem φ hψ))

end SeqDeriv

private lemma mem_typePredCtx_var {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (v : SrcVar Δ σ) : SrcFormula.typePred σ (.var v) ∈ SrcFormula.typePredCtx Δ := by
  induction v with
  | here => exact List.mem_cons_self ..
  | there v ih =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨SrcFormula.typePred _ (.var v), ih, rfl⟩)

/-- **Remark 3.7 (Terms Lemma)**: For every source term $r[\boldsymbol{x}]$ of type $\sigma$,
the auxiliary theory $\mathbf{S}_{\mathcal{I}}$ proves
$\mathcal{I}_{\boldsymbol{\sigma}}(\boldsymbol{x}) \vdash \mathcal{I}_\sigma(r[\boldsymbol{x}])$.
-/
theorem terms_lemma
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (r : SrcTerm L Δ σ) :
    SeqDeriv (RelativizedAx Ax) (SrcFormula.typePredCtx Δ)
      (SrcFormula.typePred σ r.toWithTypePreds) := by
  induction r with
  | var v => exact SeqDeriv.mem_deriv (mem_typePredCtx_var v)
  | const k =>
    simpa only [List.append_nil, SrcTerm.toWithTypePreds_const] using
      SeqDeriv.weakL_append (SrcFormula.typePredCtx Δ)
        (.ax (RelativizedAx.const_typePred (L := L) (Ax := Ax) (Δ := Δ) k))
  | defaultGround X =>
    simpa only [List.append_nil, SrcTerm.toWithTypePreds_defaultGround] using
      SeqDeriv.weakL_append (SrcFormula.typePredCtx Δ)
        (.ax (RelativizedAx.defaultGround_typePred (L := L) (Ax := Ax) (Δ := Δ) X))
  | @combK ρ σ =>
    simpa only [List.append_nil, SrcTerm.toWithTypePreds_combK] using
      SeqDeriv.weakL_append (SrcFormula.typePredCtx Δ)
        (.ax (RelativizedAx.combK_typePred (L := L) (Ax := Ax) (Δ := Δ) ρ σ))
  | @combS ρ σ γ =>
    simpa only [List.append_nil, SrcTerm.toWithTypePreds_combS] using
      SeqDeriv.weakL_append (SrcFormula.typePredCtx Δ)
        (.ax (RelativizedAx.combS_typePred (L := L) (Ax := Ax) (Δ := Δ) ρ σ γ))
  | @app σ τ f x ihf ihx =>
    have hAppAx : SeqDeriv (RelativizedAx Ax) []
        ((BaseInterp.appClosureSentence L σ τ).rename (emptySrcRen Δ)) :=
      .ax (RelativizedAx.appClosure (L := L) (Ax := Ax) (Δ := Δ) σ τ)
    let body₁ : SrcFormula L.withTypePreds (σ :: Δ) := .all (.arrow σ τ) (.imp
      (.and (.typePred σ (.var (.there .here))) (.typePred (.arrow σ τ) (.var .here)))
      (.typePred τ (.app (.var .here) (.var (.there .here)))))
    let xW : SrcTerm L.withTypePreds (.arrow σ τ :: Δ) σ :=
      SrcTerm.weaken (L := L.withTypePreds) (σ := .arrow σ τ) x.toWithTypePreds
    let body₂ : SrcFormula L.withTypePreds (.arrow σ τ :: Δ) := .imp
      (.and (.typePred σ xW) (.typePred (.arrow σ τ) (.var .here)))
        (.typePred τ (.app (.var .here) xW))
    have hsub₁ : SrcFormula.subst0 (L := L.withTypePreds) body₁ x.toWithTypePreds =
        .all (.arrow σ τ) body₂ := by
          simp [body₁, body₂, xW, SrcFormula.subst0_def, SrcTerm.weaken_def]
    have hsub₂ : SrcFormula.subst0 (L := L.withTypePreds) body₂ f.toWithTypePreds =
        .imp (.and (.typePred σ x.toWithTypePreds) (.typePred (.arrow σ τ) f.toWithTypePreds))
          (.typePred τ (.app f.toWithTypePreds x.toWithTypePreds)) := by
      rw [SrcFormula.subst0_def]; dsimp only [body₂]
      rw [SrcFormula.subst_imp, SrcFormula.subst_and, SrcFormula.subst_typePred,
        SrcFormula.subst_typePred, SrcFormula.subst_typePred, SrcTerm.subst_var,
        SrcSubst.single_here, SrcTerm.subst_app, SrcTerm.subst_var, SrcSubst.single_here]
      have hxW : SrcTerm.subst (L := L.withTypePreds)
          (SrcSubst.single (L := L.withTypePreds) f.toWithTypePreds) xW = x.toWithTypePreds := by
        have hren : ∀ {Γ₁ Γ₂ : List (FiniteType L.withTypePreds.Ground)}
            {τ' : FiniteType L.withTypePreds.Ground} (ρ : SrcRen Γ₁ Γ₂)
            (θ : SrcSubst L.withTypePreds Γ₂ Δ) (t : SrcTerm L.withTypePreds Γ₁ τ'),
            (t.rename ρ).subst θ = t.subst (fun v ↦ θ (ρ v)) := by
          intro Γ₁ Γ₂ τ' ρ θ t; induction t generalizing Γ₂ with
          | var _ | const _ | defaultGround _ | combK | combS => rfl
          | app _ _ iht ihu => simp only [SrcTerm.rename_app, SrcTerm.subst_app, iht, ihu]
        have hvar : ∀ {Γ₁ : List (FiniteType L.withTypePreds.Ground)}
            {τ' : FiniteType L.withTypePreds.Ground} (t : SrcTerm L.withTypePreds Γ₁ τ'),
            t.subst (fun v ↦ .var v) = t := by
          intro Γ₁ τ' t; induction t with
          | var _ | const _ | defaultGround _ | combK | combS => rfl
          | app _ _ iht ihu => simp only [SrcTerm.subst_app, iht, ihu]
        exact (hren SrcRen.shift (SrcSubst.single f.toWithTypePreds) x.toWithTypePreds).trans
          (hvar x.toWithTypePreds)
      rw [hxW]
    have hinst₁ : SeqDeriv (RelativizedAx Ax) [body₁.subst0 x.toWithTypePreds]
        (.imp (.and (.typePred σ x.toWithTypePreds) (.typePred (.arrow σ τ) f.toWithTypePreds))
          (.typePred τ (.app f.toWithTypePreds x.toWithTypePreds))) := by
      rw [hsub₁]; exact SeqDeriv.allL f.toWithTypePreds (by rw [hsub₂]; exact .id _)
    have hinst₀ : SeqDeriv (RelativizedAx Ax) []
        (.imp (.and (.typePred σ x.toWithTypePreds) (.typePred (.arrow σ τ) f.toWithTypePreds))
          (.typePred τ (.app f.toWithTypePreds x.toWithTypePreds))) := by
      simpa using SeqDeriv.cut (hAppAx : SeqDeriv (RelativizedAx Ax) [] (.all σ body₁))
        (SeqDeriv.allL x.toWithTypePreds hinst₁)
    have h2 := SeqDeriv.mp (SeqDeriv.weakL_append (SrcFormula.typePredCtx Δ) hinst₀) (.andR ihx ihf)
    exact SeqDeriv.of_subset h2 (fun ψ hψ ↦ by
      simp only [List.append_nil, List.mem_append] at hψ
      rcases hψ with h | h <;> exact h)

private lemma mem_pull_head {α : Type*} {x : α} {xs ys : List α} {z : α}
    (h : z ∈ xs ++ x :: ys) : z ∈ x :: (xs ++ ys) := by
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2')

private lemma mem_push_head {α : Type*} {x : α} {xs ys : List α} {z : α}
    (h : z ∈ x :: (xs ++ ys)) : z ∈ xs ++ x :: ys := by
  rcases List.mem_cons.mp h with rfl | hrest
  · exact List.mem_append_right _ (List.mem_cons_self ..)
  · rcases List.mem_append.mp hrest with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

/-- **Syntactic Relativization Theorem** (Figure 1 and proof of Theorem 3.20): every sequent
derivation $\Gamma(\boldsymbol{x}) \vdash_{\mathrm{Ax}} A(\boldsymbol{x})$ in `L` relativizes
to a derivation $\mathcal{I}_{\boldsymbol{\sigma}}(\boldsymbol{x}),
\Gamma(\boldsymbol{x})^{\mathcal{I}}
\vdash_{\mathrm{RelativizedAx}(\mathrm{Ax})} A(\boldsymbol{x})^{\mathcal{I}}$ in
`L.withTypePreds`. -/
theorem relativize_seqDeriv
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ A) :
    SeqDeriv (RelativizedAx Ax)
      (SrcFormula.typePredCtx Δ ++ Γ.map SrcFormula.relativize) A.relativize := by
  induction h with
  | @ax Δ φ hφ =>
    simpa using SeqDeriv.mp (.ax (.relativized hφ))
      (SeqDeriv.deriv_andList (Ax := RelativizedAx Ax) (SrcFormula.typePredCtx Δ))
  | @id Δ φ => exact SeqDeriv.weakL_append _ (.id φ.relativize)
  | weakL _ ih =>
    exact SeqDeriv.of_subset ih (fun _ hφ ↦ by
      rcases List.mem_append.mp hφ with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
  | contrL _ ih =>
    exact SeqDeriv.of_subset ih (fun _ hφ ↦ by
      rcases List.mem_append.mp hφ with h1 | h2
      · exact List.mem_append_left _ h1
      · simp only [List.map_cons, List.mem_cons] at h2 ⊢
        rcases h2 with rfl | rfl | hrest
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hrest))
  | exchL _ ih =>
    exact SeqDeriv.of_subset ih (fun _ hφ ↦ by
      rcases List.mem_append.mp hφ with h1 | h2
      · exact List.mem_append_left _ h1
      · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h2 ⊢
        rcases h2 with h2a | rfl | rfl | h2b
        · exact Or.inr (Or.inl h2a)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h2b))))
  | cut _ _ ih₁ ih₂ =>
    refine SeqDeriv.of_subset
      (SeqDeriv.cut ih₁ (SeqDeriv.of_subset ih₂ (fun _ ↦ mem_pull_head))) (fun _ hφ ↦ ?_)
    simp only [List.map_append, List.mem_append] at hφ ⊢
    rcases hφ with (h1 | h2) | (h3 | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h3
    · exact Or.inr (Or.inr h4)
  | botL => exact SeqDeriv.weakL_append _ .botL
  | andL₁ _ ih =>
    exact SeqDeriv.of_subset (.andL₁ (SeqDeriv.of_subset ih (fun _ ↦ mem_pull_head)))
      (fun _ ↦ mem_push_head)
  | andL₂ _ ih =>
    exact SeqDeriv.of_subset (.andL₂ (SeqDeriv.of_subset ih (fun _ ↦ mem_pull_head)))
      (fun _ ↦ mem_push_head)
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    refine SeqDeriv.of_subset
      (SeqDeriv.impL ih₁ (SeqDeriv.of_subset ih₂ (fun _ ↦ mem_pull_head))) (fun _ hφ ↦ ?_)
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hφ ⊢
    rcases hφ with rfl | (h1 | h2) | (h3 | h4)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inr h4))
  | impR _ ih => exact .impR (SeqDeriv.of_subset ih (fun _ ↦ mem_pull_head))
  | @allL Δ σ A B Γ t _ ih =>
    have ih' := SeqDeriv.of_subset ih (fun _ hφ ↦ by
      simpa only [SrcFormula.relativize_subst0] using mem_pull_head hφ)
    have hsub : SrcFormula.subst0 (.imp (.typePred σ (.var .here)) A.relativize)
        t.toWithTypePreds = .imp (SrcFormula.typePred σ t.toWithTypePreds)
        (A.relativize.subst0 t.toWithTypePreds) := by simp [SrcFormula.subst0_def]
    refine SeqDeriv.of_subset (SeqDeriv.allL t.toWithTypePreds
      (by rw [hsub]; exact SeqDeriv.impL (terms_lemma (Ax := Ax) t) ih')) (fun _ hφ ↦ ?_)
    simp only [List.map_cons, List.mem_cons, List.mem_append] at hφ ⊢
    rcases hφ with rfl | h1 | h2 | h3
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  | @allR Δ σ A Γ _ ih =>
    refine .allR (.impR (SeqDeriv.of_subset ih (fun _ hφ ↦ ?_)))
    simp only [SrcFormula.typePredCtx_cons, List.map_append, List.map_map,
      List.mem_append, List.mem_cons] at hφ ⊢
    rcases hφ with (rfl | h1) | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)
    · rcases List.mem_map.mp h2 with ⟨ψ, hψ, rfl⟩
      exact Or.inr (Or.inr (List.mem_map.mpr ⟨ψ, hψ, by simp [Function.comp]⟩))
  | @exL Δ σ A B Γ _ ih =>
    have ih' : SeqDeriv (RelativizedAx Ax)
        (A.relativize :: .typePred σ (.var .here) ::
          (SrcFormula.typePredCtx Δ ++ Γ.map SrcFormula.relativize).map
            (SrcFormula.weaken (L := L.withTypePreds) (σ := σ)))
        (SrcFormula.weaken (L := L.withTypePreds) (σ := σ) B.relativize) := by
      rw [← SrcFormula.relativize_weaken]
      refine SeqDeriv.of_subset ih (fun _ hφ ↦ ?_)
      simp only [SrcFormula.typePredCtx_cons, List.map_append, List.map_cons, List.map_map,
        List.mem_append, List.mem_cons] at hφ ⊢
      rcases hφ with (rfl | h1) | (rfl | h2)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inl rfl
      · rcases List.mem_map.mp h2 with ⟨ψ, hψ, rfl⟩
        exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨ψ, hψ, by simp [Function.comp]⟩)))
    exact SeqDeriv.of_subset (SeqDeriv.exL (.contrL (.andL₁ (by
      simpa using SeqDeriv.exchL (Γ₁ := []) (.andL₂ ih'))))) (fun _ ↦ mem_push_head)
  | @exR Δ σ A Γ t _ ih =>
    have ht := SeqDeriv.of_subset (terms_lemma (Ax := Ax) t)
      (fun _ hφ ↦ List.mem_append_left (Γ.map SrcFormula.relativize) hφ)
    have hsub : SrcFormula.subst0 (.and (.typePred σ (.var .here)) A.relativize)
        t.toWithTypePreds = .and (SrcFormula.typePred σ t.toWithTypePreds)
        (A.relativize.subst0 t.toWithTypePreds) := by simp [SrcFormula.subst0_def]
    exact .exR t.toWithTypePreds (by
      rw [hsub]; exact SeqDeriv.andR ht (by simpa [SrcFormula.relativize_subst0] using ih))
  | eqRefl t => exact SeqDeriv.weakL_append _ (.eqRefl t.toWithTypePreds)
  | @eqSubst Δ σ φ hqf t u =>
    have hqf' : φ.relativize.IsQuantifierFree := by
      rw [SrcFormula.relativize_of_isQuantifierFree hqf]
      exact (SrcFormula.isQuantifierFree_toWithTypePreds φ).mpr hqf
    simpa [SrcFormula.relativize_subst0] using SeqDeriv.weakL_append _
      (SeqDeriv.eqSubst (Ax := RelativizedAx Ax) φ.relativize hqf'
        t.toWithTypePreds u.toWithTypePreds)
  | combKAx t u => exact SeqDeriv.weakL_append _ (.combKAx t.toWithTypePreds u.toWithTypePreds)
  | combSAx f g x =>
    exact SeqDeriv.weakL_append _ (.combSAx f.toWithTypePreds g.toWithTypePreds x.toWithTypePreds)

end Relativization

/-! ### Unwinding $\mathcal{I}$-interpretability and Main Soundness reduction -/

namespace BaseInterp

section IInterpretability

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

@[simp] theorem posTypesF_forAllList (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) : B.posTypesF (SrcFormula.forAllList φ) = B.posTypesF φ := by
  induction Δ with | nil => rfl | cons σ Δ ih => exact ih (.all σ φ)

@[simp] theorem negTypesF_forAllList (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) : B.negTypesF (SrcFormula.forAllList φ) = B.negTypesF φ := by
  induction Δ with | nil => rfl | cons σ Δ ih => exact ih (.all σ φ)

private lemma tupleMem_cast {C : StarType W → Type c} {I : StarTargetInterp G C}
    (D : WitDomain I) {σs τs : List (StarType W)} (h : σs = τs)
    {x : TupleVal G σs} (hx : D.tupleMem x) :
    D.tupleMem (cast (congrArg (TupleVal G) h) x) := by subst h; exact hx

private lemma uInterp_forAllList_aux (B : BaseInterp L M W G) :
    ∀ {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
      (p : TupleVal G (B.posTypesF φ)) (q : TupleVal G (B.negTypesF φ)),
      B.uInterp (SrcFormula.forAllList φ) PUnit.unit
        (cast (congrArg (TupleVal G) (B.posTypesF_forAllList φ).symm) p)
        (cast (congrArg (TupleVal G) (B.negTypesF_forAllList φ).symm) q) ↔
      ∀ env : SrcEnv M Δ, B.uInterp φ env p q
  | [], φ, p, q => ⟨fun h env ↦ by cases env; exact h, fun h ↦ h PUnit.unit⟩
  | σ :: Δ, φ, p, q =>
    (uInterp_forAllList_aux B (.all σ φ) p q).trans
      ⟨fun h ⟨x, env⟩ ↦ h env x, fun h env x ↦ h (x, env)⟩

/-- $\mathcal{U}$-interpretability of a formula is invariant under universal closure
`SrcFormula.forAllList`. -/
theorem isUInterpretable_forAllList_iff (B : BaseInterp L M W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.IsUInterpretable I D (SrcFormula.forAllList φ) ↔ B.IsUInterpretable I D φ := by
  constructor
  · rintro ⟨t, ht⟩
    let t' := castClosed (B.posTypesF_forAllList φ) t
    refine ⟨t', fun env q hq ↦ ?_⟩
    have h1 := ht (PUnit.unit : SrcEnv M [])
      (cast (congrArg (TupleVal G) (B.negTypesF_forAllList φ).symm) q)
      (tupleMem_cast D (B.negTypesF_forAllList φ).symm hq)
    rw [← (by rw [eval_castClosed, cast_cast, cast_eq] :
      cast (congrArg (TupleVal G) (B.posTypesF_forAllList φ).symm) (t'.eval I) = t.eval I)] at h1
    exact (uInterp_forAllList_aux B φ (t'.eval I) q).mp h1 env
  · rintro ⟨t, ht⟩
    let t' := castClosed (B.posTypesF_forAllList φ).symm t
    refine ⟨t', fun env q hq ↦ ?_⟩
    cases env
    let q₀ := cast (congrArg (TupleVal G) (B.negTypesF_forAllList φ)) q
    have h1 := (uInterp_forAllList_aux B φ (t.eval I) q₀).mpr
      (fun env' ↦ ht env' q₀ (tupleMem_cast D (B.negTypesF_forAllList φ) hq))
    have hq_eq : cast (congrArg (TupleVal G) (B.negTypesF_forAllList φ).symm) q₀ = q := by
      dsimp [q₀]; rw [cast_cast, cast_eq]
    rw [← eval_castClosed, hq_eq] at h1; exact h1

/-- $\mathcal{U}$-interpretability is preserved under variable renaming. -/
theorem isUInterpretable_rename (B : BaseInterp L M W G)
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) {φ : SrcFormula L Γ}
    (h : B.IsUInterpretable I D φ) : B.IsUInterpretable I D (φ.rename ρ) := by
  rcases h with ⟨t, ht⟩
  refine ⟨castClosed (B.posTypesF_rename ρ φ).symm t, fun env q hq ↦ ?_⟩
  rw [B.uInterp_rename, eval_castClosed, cast_cast, cast_eq]
  exact ht _ _ (tupleMem_cast D (B.negTypesF_rename ρ φ) hq)

variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

/-- Positive witness types for the context of type-informative predicates on `Δ`. -/
abbrev typeCtxPosTypes (Δ : List (FiniteType L.Ground)) : List (StarType W) :=
  B.uCtxPosTypes (SrcFormula.typePredCtx Δ)

/-- Negative witness types for the context of type-informative predicates on `Δ`. -/
abbrev typeCtxNegTypes (Δ : List (FiniteType L.Ground)) : List (StarType W) :=
  B.uCtxNegTypes (SrcFormula.typePredCtx Δ)

/-- Uniform interpretation of the context of type-informative predicates on `Δ`. -/
abbrev typeCtxInterp (Δ : List (FiniteType L.Ground)) (env : SrcEnv M Δ)
    (c : TupleVal G (B.typeCtxPosTypes Δ)) (e : TupleVal G (starTuple (B.typeCtxNegTypes Δ))) :
    Prop := B.uCtxInterp (SrcFormula.typePredCtx Δ) env c e

/-- Positive $\mathcal{I}$-witness types for a context `Γ` of source formulas. -/
abbrev iCtxPosTypes {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ)) :
    List (StarType W) := B.uCtxPosTypes (Γ.map SrcFormula.relativize)

/-- Negative $\mathcal{I}$-witness types for a context `Γ` of source formulas. -/
abbrev iCtxNegTypes {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ)) :
    List (StarType W) := B.uCtxNegTypes (Γ.map SrcFormula.relativize)

/-- Type-informative interpretation of a context `Γ` of source formulas. -/
abbrev iCtxInterp {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ))
    (env : SrcEnv M Δ) (a : TupleVal G (B.iCtxPosTypes Γ))
    (b : TupleVal G (starTuple (B.iCtxNegTypes Γ))) : Prop :=
  B.uCtxInterp (Γ.map SrcFormula.relativize) env a b

private lemma mem_append_cast {W : Type a} {G : W → Type b} (αs βs : List (StarType W))
    (q₁ : TupleVal G αs) (q₂ : TupleVal G βs) (S : TupleVal G (starTuple (αs ++ βs))) :
    TupleVal.mem (TupleVal.append q₁ q₂) S ↔
      TupleVal.mem q₁
        (TupleVal.splitLeft (cast (congrArg (TupleVal G) (starTuple_append αs βs)) S)) ∧
      TupleVal.mem q₂
        (TupleVal.splitRight (cast (congrArg (TupleVal G) (starTuple_append αs βs)) S)) := by
  induction αs with
  | nil =>
    cases q₁
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | cons τ αs ih =>
    rcases q₁ with ⟨x, q₁⟩
    rcases S with ⟨s, S⟩
    have hcast :
        cast (congrArg (TupleVal G) (starTuple_append (τ :: αs) βs)) (s, S) =
          (s, cast (congrArg (TupleVal G) (starTuple_append αs βs)) S) := by
      have hgen : ∀ (δs : List (StarType W)) (h : starTuple (αs ++ βs) = δs)
          (u : TupleVal G (starTuple (αs ++ βs))),
          cast (congrArg (TupleVal G) (congrArg (.star τ :: ·) h)) (s, u) =
            (s, cast (congrArg (TupleVal G) h) u) := by
        intro δs h u; subst h; rfl
      exact hgen _ (starTuple_append αs βs) S
    rw [hcast]
    exact (and_congr Iff.rfl (ih q₁ S)).trans and_assoc.symm

private lemma uInterp_andList_forall_iff {Δ : List (FiniteType L.withTypePreds.Ground)}
    (Γ : List (SrcFormula L.withTypePreds Δ)) (env : SrcEnv M.toWithTypePreds Δ)
    (p : TupleVal G (B.posTypesF (SrcFormula.andList Γ)))
    (S : TupleVal G (starTuple (B.negTypesF (SrcFormula.andList Γ)))) :
    (∀ q : TupleVal G (B.negTypesF (SrcFormula.andList Γ)),
      TupleVal.mem q S → B.uInterp (SrcFormula.andList Γ) env p q) ↔
    B.uCtxInterp Γ env
      (cast (congrArg (TupleVal G) (B.posTypesF_andList Γ)) p)
      (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) (B.negTypesF_andList Γ)) S) := by
  induction Γ with
  | nil =>
    cases p; cases S
    refine ⟨fun _ ↦ trivial, fun _ q _ ↦ ?_⟩
    cases q
    exact (B.uInterp_top env PUnit.unit PUnit.unit).mpr trivial
  | cons φ Γ ih =>
    have haux :
        ∀ (F : SrcFormula L.withTypePreds Δ) (hFeq : F = φ.and (SrcFormula.andList Γ))
          (pF : TupleVal G (B.posTypesF F)) (SF : TupleVal G (starTuple (B.negTypesF F)))
          (hpF : B.posTypesF F = B.posTypesF φ ++ B.uCtxPosTypes Γ)
          (hnF : B.negTypesF F = B.negTypesF φ ++ B.uCtxNegTypes Γ),
          (∀ q : TupleVal G (B.negTypesF F), TupleVal.mem q SF → B.uInterp F env pF q) ↔
          B.uCtxInterp (φ :: Γ) env
            (cast (congrArg (TupleVal G) hpF) pF)
            (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hnF) SF) := by
      intro F hFeq pF SF hpF hnF
      subst hFeq
      have hP' := B.posTypesF_andList Γ
      have hN' := B.negTypesF_andList Γ
      let S' := cast (congrArg (TupleVal G)
        (starTuple_append (B.negTypesF φ) (B.negTypesF (SrcFormula.andList Γ)))) SF
      have hstep :
          B.uCtxInterp (φ :: Γ) env
            (cast (congrArg (TupleVal G) hpF) pF)
            (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hnF) SF) ↔
          (∀ q₁ : TupleVal G (B.negTypesF φ),
            TupleVal.mem q₁ (TupleVal.splitLeft S') →
              B.uInterp φ env (TupleVal.splitLeft pF) q₁) ∧
            B.uCtxInterp Γ env
              (cast (congrArg (TupleVal G) hP') (TupleVal.splitRight pF))
              (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hN')
                (TupleVal.splitRight S')) := by
        dsimp only [S']
        have hstep_gen :
            ∀ (P0 N0 : List (StarType W)) (hP0 : B.uCtxPosTypes Γ = P0)
              (hN0 : B.uCtxNegTypes Γ = N0)
              (p0 : TupleVal G (B.posTypesF φ ++ P0))
              (S0 : TupleVal G (starTuple (B.negTypesF φ ++ N0)))
              (hp0 : B.posTypesF φ ++ P0 = B.posTypesF φ ++ B.uCtxPosTypes Γ)
              (hn0 : B.negTypesF φ ++ N0 = B.negTypesF φ ++ B.uCtxNegTypes Γ),
              B.uCtxInterp (φ :: Γ) env
                (cast (congrArg (TupleVal G) hp0) p0)
                (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hn0) S0) ↔
              (∀ q₁ : TupleVal G (B.negTypesF φ),
                TupleVal.mem q₁ (TupleVal.splitLeft (cast (congrArg (TupleVal G)
                  (starTuple_append (B.negTypesF φ) N0)) S0)) →
                  B.uInterp φ env (TupleVal.splitLeft p0) q₁) ∧
                B.uCtxInterp Γ env
                  (cast (congrArg (TupleVal G) hP0.symm) (TupleVal.splitRight p0))
                  (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hN0.symm)
                    (TupleVal.splitRight (cast (congrArg (TupleVal G)
                      (starTuple_append (B.negTypesF φ) N0)) S0))) := by
          intro P0 N0 hP0 hN0 p0 S0 hp0 hn0; subst hP0; subst hN0
          exact (BaseInterp.uCtxInterp_cons B φ Γ env p0 S0).to_iff
        exact hstep_gen (B.posTypesF (SrcFormula.andList Γ)) (B.negTypesF (SrcFormula.andList Γ))
          hP'.symm hN'.symm pF SF hpF hnF
      rw [hstep, ← ih (TupleVal.splitRight pF) (TupleVal.splitRight S')]
      have hmem_iff : ∀ q : TupleVal G (B.negTypesF φ ++ B.negTypesF (SrcFormula.andList Γ)),
          TupleVal.mem q SF ↔ TupleVal.mem (TupleVal.splitLeft q) (TupleVal.splitLeft S') ∧
            TupleVal.mem (TupleVal.splitRight q) (TupleVal.splitRight S') := by
        intro q
        have hres := mem_append_cast (B.negTypesF φ) (B.negTypesF (SrcFormula.andList Γ))
          (TupleVal.splitLeft q) (TupleVal.splitRight q) SF
        rwa [TupleVal.append_splitLeft_splitRight] at hres
      constructor
      · intro h
        refine ⟨fun q₁ hq₁ ↦ ?_, fun q₂ hq₂ ↦ ?_⟩
        · obtain ⟨q₂₀, hq₂₀⟩ := TupleVal.exists_mem (TupleVal.splitRight S')
          have h1 := (h (TupleVal.append q₁ q₂₀) ((hmem_iff _).mpr
            (by rw [TupleVal.splitLeft_append, TupleVal.splitRight_append]; exact ⟨hq₁, hq₂₀⟩))).1
          rwa [TupleVal.splitLeft_append] at h1
        · obtain ⟨q₁₀, hq₁₀⟩ := TupleVal.exists_mem (TupleVal.splitLeft S')
          have h2 := (h (TupleVal.append q₁₀ q₂) ((hmem_iff _).mpr
            (by rw [TupleVal.splitLeft_append, TupleVal.splitRight_append]; exact ⟨hq₁₀, hq₂⟩))).2
          rwa [TupleVal.splitRight_append] at h2
      · rintro ⟨h₁, h₂⟩ q hq
        rcases (hmem_iff q).mp hq with ⟨hq₁, hq₂⟩
        exact ⟨h₁ _ hq₁, h₂ _ hq₂⟩
    exact haux (SrcFormula.andList (φ :: Γ)) (SrcFormula.andList_cons φ Γ) p S
      (B.posTypesF_andList (φ :: Γ)) (B.negTypesF_andList (φ :: Γ))

private lemma isIInterpretable_mp
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
    (h : B.IsUInterpretable I D (.imp (SrcFormula.andList (SrcFormula.typePredCtx Δ)) φ.relativize))
      :
    ∃ (q : ClosedStarTermTuple C
          (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes φ) (starTuple (B.typeCtxNegTypes Δ))))
      (t : ClosedStarTermTuple C (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes φ))),
      ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
        (b : TupleVal G (B.iNegTypes φ)),
        D.tupleMem c → D.tupleMem b →
        B.typeCtxInterp Δ env c
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b)) →
        B.iInterp φ env (TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c) b := by
  have hpos := B.posTypesF_andList (SrcFormula.typePredCtx Δ)
  have hneg := B.negTypesF_andList (SrcFormula.typePredCtx Δ)
  rcases h with ⟨fg0, hfg⟩
  let fg : ClosedStarTermTuple C
      (funTuple (B.posTypesF (SrcFormula.andList (SrcFormula.typePredCtx Δ))) (B.iPosTypes φ) ++
        funTuple (B.posTypesF (SrcFormula.andList (SrcFormula.typePredCtx Δ)) ++ B.iNegTypes φ)
          (starTuple (B.negTypesF (SrcFormula.andList (SrcFormula.typePredCtx Δ))))) := fg0
  let t := castClosed (congrArg (fun τs ↦ funTuple τs (B.iPosTypes φ)) hpos) fg.splitLeft
  let q := castClosed
    (congrArg₂ (fun α β ↦ funTuple (α ++ B.iNegTypes φ) (starTuple β)) hpos hneg) fg.splitRight
  refine ⟨q, t, fun env c b hc hb hctx ↦ ?_⟩
  let c0 := cast (congrArg (TupleVal G) hpos.symm) c
  have hmain := hfg env (TupleVal.append c0 b)
    ((D.tupleMem_append _ _).mpr ⟨tupleMem_cast D hpos.symm hc, hb⟩)
  have ht_eq : TupleVal.applyTuple (TupleVal.splitLeft (ClosedStarTermTuple.eval I fg)) c0 =
      TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c := by
    rw [ClosedStarTermTuple.eval_def I fg,
      (StarTermTuple.eval_splitLeft I fg (PUnit.unit : TupleVal G [])).symm,
      ← ClosedStarTermTuple.eval_def I fg.splitLeft]
    dsimp only [t]
    rw [eval_castClosed I (congrArg (fun τs ↦ funTuple τs (B.iPosTypes φ)) hpos) fg.splitLeft]
    exact (applyTuple_cast_dom hpos (ClosedStarTermTuple.eval I fg.splitLeft) c).symm
  have hq_eq : cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hneg)
      (TupleVal.applyTuple (TupleVal.splitRight (ClosedStarTermTuple.eval I fg))
        (TupleVal.append c0 b)) =
      TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b) := by
    rw [ClosedStarTermTuple.eval_def I fg,
      (StarTermTuple.eval_splitRight I fg (PUnit.unit : TupleVal G [])).symm,
      ← ClosedStarTermTuple.eval_def I fg.splitRight]
    dsimp only [q, c0]
    rw [eval_castClosed I
      (congrArg₂ (fun α β ↦ funTuple (α ++ B.iNegTypes φ) (starTuple β)) hpos hneg) fg.splitRight]
    have hgen : ∀ (P N : List (StarType W)) (hp : P = B.typeCtxPosTypes Δ)
        (hn : N = B.typeCtxNegTypes Δ)
        (f : TupleVal G (funTuple (P ++ B.iNegTypes φ) (starTuple N))),
        cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hn)
          (TupleVal.applyTuple f (TupleVal.append (cast (congrArg (TupleVal G) hp.symm) c) b)) =
        TupleVal.applyTuple (cast (congrArg (TupleVal G)
          (congrArg₂ (fun α β ↦ funTuple (α ++ B.iNegTypes φ) (starTuple β)) hp hn)) f)
          (TupleVal.append c b) := fun P N hp hn f ↦ by subst hp; subst hn; rfl
    exact hgen _ _ hpos hneg (ClosedStarTermTuple.eval I fg.splitRight)
  have hctx' : B.uCtxInterp (SrcFormula.typePredCtx Δ) env
      (cast (congrArg (TupleVal G) hpos) (TupleVal.splitLeft (TupleVal.append c0 b)))
      (cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hneg)
        (TupleVal.applyTuple (TupleVal.splitRight (ClosedStarTermTuple.eval I fg))
          (TupleVal.append c0 b))) := by
    have hc_cast : cast (congrArg (TupleVal G) hpos) c0 = c := by
      dsimp [c0]; rw [cast_cast, cast_eq]
    rw [TupleVal.splitLeft_append, hc_cast, hq_eq]; exact hctx
  have hres := hmain ((B.uInterp_andList_forall_iff (SrcFormula.typePredCtx Δ) env _ _).mpr hctx')
  change B.uInterp φ.relativize env (TupleVal.applyTuple (TupleVal.splitLeft
    (ClosedStarTermTuple.eval I fg)) (TupleVal.append c0 b).splitLeft)
    (TupleVal.append c0 b).splitRight at hres
  rw [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hres
  exact (congrArg (fun p ↦ B.uInterp φ.relativize env p b) ht_eq).mp hres

private lemma isIInterpretable_mpr
    (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
    (h : ∃ (q : ClosedStarTermTuple C
          (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes φ) (starTuple (B.typeCtxNegTypes Δ))))
      (t : ClosedStarTermTuple C (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes φ))),
      ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
        (b : TupleVal G (B.iNegTypes φ)), D.tupleMem c → D.tupleMem b →
        B.typeCtxInterp Δ env c
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b)) →
        B.iInterp φ env (TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c) b) :
    B.IsUInterpretable I D (.imp (SrcFormula.andList (SrcFormula.typePredCtx Δ)) φ.relativize) := by
  have hpos := B.posTypesF_andList (SrcFormula.typePredCtx Δ)
  have hneg := B.negTypesF_andList (SrcFormula.typePredCtx Δ)
  rcases h with ⟨q, t, hqt⟩
  let t0 := castClosed (congrArg (fun τs ↦ funTuple τs (B.iPosTypes φ)) hpos.symm) t
  let q0 := castClosed
    (congrArg₂ (fun α β ↦ funTuple (α ++ B.iNegTypes φ) (starTuple β)) hpos.symm hneg.symm) q
  refine ⟨StarTermTuple.append t0 q0, fun env cb hcb hAnt ↦ ?_⟩
  let c0 := TupleVal.splitLeft cb
  let b : TupleVal G (B.iNegTypes φ) := TupleVal.splitRight cb
  let c := cast (congrArg (TupleVal G) hpos) c0
  have hq_eq : cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hneg)
      (TupleVal.applyTuple
        (TupleVal.splitRight (StarTermTuple.eval I (StarTermTuple.append t0 q0) PUnit.unit)) cb) =
      TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b) := by
    rw [StarTermTuple.eval_append I t0 q0 (PUnit.unit : TupleVal G []),
      TupleVal.splitRight_append, (TupleVal.append_splitLeft_splitRight cb).symm,
      ← ClosedStarTermTuple.eval_def I q0]
    dsimp only [q0, c]; rw [eval_castClosed]
    have hgen : ∀ (P N : List (StarType W)) (hp : B.typeCtxPosTypes Δ = P)
        (hn : B.typeCtxNegTypes Δ = N) (c0' : TupleVal G P)
        (f : TupleVal G (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes φ)
          (starTuple (B.typeCtxNegTypes Δ)))),
        cast (congrArg (fun τs ↦ TupleVal G (starTuple τs)) hn.symm)
          (TupleVal.applyTuple (cast (congrArg (TupleVal G)
            (congrArg₂ (fun α β ↦ funTuple (α ++ B.iNegTypes φ) (starTuple β)) hp hn)) f)
            (TupleVal.append c0' b)) =
        TupleVal.applyTuple f (TupleVal.append (cast (congrArg (TupleVal G) hp.symm) c0') b) :=
      fun P N hp hn c0' f ↦ by subst hp; subst hn; rfl
    exact hgen _ _ hpos.symm hneg.symm c0 (ClosedStarTermTuple.eval I q)
  have hctx : B.typeCtxInterp Δ env c
      (TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b)) := by
    rw [← hq_eq]; exact (B.uInterp_andList_forall_iff (SrcFormula.typePredCtx Δ) env c0 _).mp hAnt
  have hres := hqt env c b (tupleMem_cast D hpos (D.tupleMem_splitLeft hcb))
    (D.tupleMem_splitRight hcb) hctx
  have ht_eq : TupleVal.applyTuple
      (TupleVal.splitLeft (StarTermTuple.eval I (StarTermTuple.append t0 q0) PUnit.unit)) c0 =
      TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c := by
    rw [StarTermTuple.eval_append I t0 q0 (PUnit.unit : TupleVal G []),
      TupleVal.splitLeft_append, ← ClosedStarTermTuple.eval_def I t0, eval_castClosed]
    exact applyTuple_cast_dom hpos.symm (ClosedStarTermTuple.eval I t) c0
  change B.iInterp φ env (TupleVal.applyTuple
    (TupleVal.splitLeft (StarTermTuple.eval I (StarTermTuple.append t0 q0) PUnit.unit)) c0) b
  rw [ht_eq]; exact hres

/-- **Definition 3.16 unwinding**: A formula $A(\boldsymbol{x})$ is $\mathcal{I}$-interpretable
in `(I, D)` if and only if there exist closed star-calculus term tuples $\boldsymbol{q}$ and
$\boldsymbol{t}$ such that for all environments `env` and admissible
$\boldsymbol{c}, \boldsymbol{b}$,
$\forall \boldsymbol{d} \in \boldsymbol{q}\,\boldsymbol{c}\,\boldsymbol{b}\,
\langle \mathcal{I}_{\boldsymbol{\sigma}}(\boldsymbol{x}) \rangle^{\boldsymbol{c}}_{\boldsymbol{d}}$
implies $|A(\boldsymbol{x})|^{\boldsymbol{t}\,\boldsymbol{c}}_{\boldsymbol{b}}$. -/
theorem isIInterpretable_iff {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.IsIInterpretable I D φ ↔
      ∃ (q : ClosedStarTermTuple C
            (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes φ) (starTuple (B.typeCtxNegTypes Δ))))
        (t : ClosedStarTermTuple C (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes φ))),
        ∀ (env : SrcEnv M Δ) (c : TupleVal G (B.typeCtxPosTypes Δ))
          (b : TupleVal G (B.iNegTypes φ)), D.tupleMem c → D.tupleMem b →
          B.typeCtxInterp Δ env c
            (TupleVal.applyTuple (ClosedStarTermTuple.eval I q) (TupleVal.append c b)) →
          B.iInterp φ env (TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c) b := by
  rw [isIInterpretable_def, iClosureSentence_def, isUInterpretable_forAllList_iff]
  exact ⟨isIInterpretable_mp B I D φ, isIInterpretable_mpr B I D φ⟩

/-- **Lemma 3.17 (`universal`)**: If a formula $A(\boldsymbol{x})$ has no positive
$\mathcal{I}$-witnesses (`B.HasNoPosIWit A`) and
$|A(\boldsymbol{x})|^{\boldsymbol{\epsilon}}_{\boldsymbol{b}}$ holds for all environments
$\boldsymbol{x}$ and all admissible $\boldsymbol{b} \in D$, then $A(\boldsymbol{x})$ is
$\mathcal{I}$-interpretable in `(I, D)`. -/
theorem isIInterpretable_allList_of_hasNoPosIWit {C : StarType W → Type c}
    (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (A : SrcFormula L Δ) (hNoPos : B.HasNoPosIWit A)
    (hValid : ∀ (env : SrcEnv M Δ) (b : TupleVal G (B.iNegTypes A)), D.tupleMem b →
      B.iInterp A env (cast (congrArg (TupleVal G) hNoPos.symm) (PUnit.unit : TupleVal G [])) b) :
    B.IsIInterpretable I D A := by
  rw [isIInterpretable_iff]
  let q := StarTermTuple.defaultTermTuple (C := C) (Γ := [])
    (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes A) (starTuple (B.typeCtxNegTypes Δ)))
  let t := ClosedStarTermTuple.constTuple (B.typeCtxPosTypes Δ)
    (castClosed hNoPos.symm (.nil : ClosedStarTermTuple C []))
  refine ⟨q, t, fun env c b _ hb _ ↦ ?_⟩
  have ht_val : TupleVal.applyTuple (ClosedStarTermTuple.eval I t) c =
      cast (congrArg (TupleVal G) hNoPos.symm) (PUnit.unit : TupleVal G []) := by
    rw [ClosedStarTermTuple.eval_constTuple, eval_castClosed]; rfl
  rw [ht_val]; exact hValid env b hb

end IInterpretability

/-! ### Main Soundness Theorem reduction -/

section MainSoundnessReduction

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}
variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)

/-- Sequent-level $\mathcal{I}$-witnessing statement (Theorem 3.20): there exist closed
star-calculus term tuples $\boldsymbol{q}, \boldsymbol{s}, \boldsymbol{t}$ such that for all
$\boldsymbol{x}$ and admissible $\boldsymbol{a}, \boldsymbol{c}, \boldsymbol{d}$,
$\forall \boldsymbol{e} \in \boldsymbol{q}\boldsymbol{a}\boldsymbol{c}\boldsymbol{d}\,
|\mathcal{I}_{\boldsymbol{\sigma}}(\boldsymbol{x})|^{\boldsymbol{c}}_{\boldsymbol{e}}$ and
$\forall \boldsymbol{b} \in \boldsymbol{s}\boldsymbol{a}\boldsymbol{c}\boldsymbol{d}\,
|\Gamma(\boldsymbol{x})|^{\boldsymbol{a}}_{\boldsymbol{b}}$ imply
$|A(\boldsymbol{x})|^{\boldsymbol{t}\boldsymbol{a}\boldsymbol{c}}_{\boldsymbol{d}}$. -/
@[expose]
def IsISequentWitnessed {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    {Δ : List (FiniteType L.Ground)} (Γ : List (SrcFormula L Δ)) (A : SrcFormula L Δ) : Prop :=
  ∃ (q : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypes A)
          (starTuple (B.typeCtxNegTypes Δ))))
    (s : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypes A)
          (starTuple (B.iCtxNegTypes Γ))))
    (t : ClosedStarTermTuple C
        (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ) (B.iPosTypes A))),
    ∀ (env : SrcEnv M Δ) (a : TupleVal G (B.iCtxPosTypes Γ))
      (c : TupleVal G (B.typeCtxPosTypes Δ)) (d : TupleVal G (B.iNegTypes A)),
      D.tupleMem a → D.tupleMem c → D.tupleMem d →
      B.typeCtxInterp Δ env c
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
          (TupleVal.append (TupleVal.append a c) d)) →
      B.iCtxInterp Γ env a
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I s)
          (TupleVal.append (TupleVal.append a c) d)) →
      B.iInterp A env
        (TupleVal.applyTuple (ClosedStarTermTuple.eval I t) (TupleVal.append a c)) d

lemma isISequentWitnessed_def {C : StarType W → Type c} (I : StarTargetInterp G C)
    (D : WitDomain I) {Δ : List (FiniteType L.Ground)}
    (Γ : List (SrcFormula L Δ)) (A : SrcFormula L Δ) :
    B.IsISequentWitnessed I D Γ A ↔
      ∃ (q : ClosedStarTermTuple C
            (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypes A)
              (starTuple (B.typeCtxNegTypes Δ))))
        (s : ClosedStarTermTuple C
            (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ ++ B.iNegTypes A)
              (starTuple (B.iCtxNegTypes Γ))))
        (t : ClosedStarTermTuple C
            (funTuple (B.iCtxPosTypes Γ ++ B.typeCtxPosTypes Δ) (B.iPosTypes A))),
        ∀ (env : SrcEnv M Δ) (a : TupleVal G (B.iCtxPosTypes Γ))
          (c : TupleVal G (B.typeCtxPosTypes Δ)) (d : TupleVal G (B.iNegTypes A)),
          D.tupleMem a → D.tupleMem c → D.tupleMem d →
          B.typeCtxInterp Δ env c
            (TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
              (TupleVal.append (TupleVal.append a c) d)) →
          B.iCtxInterp Γ env a
            (TupleVal.applyTuple (ClosedStarTermTuple.eval I s)
              (TupleVal.append (TupleVal.append a c) d)) →
          B.iInterp A env
            (TupleVal.applyTuple (ClosedStarTermTuple.eval I t) (TupleVal.append a c)) d := Iff.rfl

/-- Every $\mathbf{T}$-sound type-informative base interpretation for `Ax` is a sound base
interpretation for the auxiliary theory `RelativizedAx Ax`. -/
theorem isSoundBaseInterp_relativizedAx {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsISoundBaseInterp I D Ax) : B.IsSoundBaseInterp I D (RelativizedAx Ax) := by
  intro Δ φ hφ; cases hφ with
  | const_typePred k => exact B.isUInterpretable_rename (emptySrcRen Δ) (hB.1.const_interp k)
  | defaultGround_typePred X =>
    exact B.isUInterpretable_rename (emptySrcRen Δ) (hB.1.defaultGround_interp X)
  | combK_typePred ρ σ => exact B.isUInterpretable_rename (emptySrcRen Δ) (hB.1.combK_interp ρ σ)
  | combS_typePred ρ σ γ =>
    exact B.isUInterpretable_rename (emptySrcRen Δ) (hB.1.combS_interp ρ σ γ)
  | appClosure σ τ => exact B.isUInterpretable_rename (emptySrcRen Δ) (hB.1.app_interp σ τ)
  | relativized hAx => exact (B.isUInterpretable_forAllList_iff I D _).mp (hB.2 hAx)

/-- Converting uniform witnessing of the relativized sequent
$\mathcal{I}_{\boldsymbol{\sigma}}(\boldsymbol{x}), \Gamma^{\mathcal{I}} \vdash A^{\mathcal{I}}$
into `IsISequentWitnessed I D Γ A`. -/
theorem isISequentWitnessed_of_uSequentWitnessed_relativize {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {Γ : List (SrcFormula L Δ)} {A : SrcFormula L Δ}
    (h : B.IsUSequentWitnessed I D
      (SrcFormula.typePredCtx Δ ++ Γ.map SrcFormula.relativize) A.relativize) :
    B.IsISequentWitnessed I D Γ A := by
  rcases h with ⟨sU, tU, hU⟩
  let PΔ := B.typeCtxPosTypes Δ; let NΔ := B.typeCtxNegTypes Δ
  let PΓ := B.iCtxPosTypes Γ; let NΓ := B.iCtxNegTypes Γ
  let PA := B.iPosTypes A; let NA := B.iNegTypes A
  have hPapp := B.uCtxPosTypes_append (SrcFormula.typePredCtx Δ) (Γ.map SrcFormula.relativize)
  have hNapp : starTuple (B.uCtxNegTypes
        (SrcFormula.typePredCtx Δ ++ Γ.map SrcFormula.relativize)) =
      starTuple NΔ ++ starTuple NΓ := by rw [B.uCtxNegTypes_append, starTuple_append]
  let tU' := castClosed (congrArg (fun τs ↦ funTuple τs PA) hPapp) tU
  let sU' := castClosed (congrArg₂ (fun α β ↦ funTuple (α ++ NA) β) hPapp hNapp) sU
  let sEval := StarTermTuple.applyTermTuple (StarTermTuple.ofClosed sU')
    (StarTermTuple.append
      (StarTermTuple.append (StarTermTuple.varsRevSplit3₂ (C := C) PΓ PΔ NA [])
        (StarTermTuple.varsRevSplit3₁ (C := C) PΓ PΔ NA []))
      (StarTermTuple.varsRevSplit3₃ (C := C) PΓ PΔ NA []))
  let q : ClosedStarTermTuple C (funTuple (PΓ ++ PΔ ++ NA) (starTuple NΔ)) :=
    StarTermTuple.lamsTuple sEval.splitLeft
  let s : ClosedStarTermTuple C (funTuple (PΓ ++ PΔ ++ NA) (starTuple NΓ)) :=
    StarTermTuple.lamsTuple sEval.splitRight
  let t : ClosedStarTermTuple C (funTuple (PΓ ++ PΔ) PA) :=
    StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed tU')
      (StarTermTuple.append (StarTermTuple.varsRevSplitRight (C := C) PΓ PΔ [])
        (StarTermTuple.varsRevSplitLeft (C := C) PΓ PΔ [])))
  refine ⟨q, s, t, fun env a c d ha hc hd hq hs ↦ ?_⟩
  let ca := cast (congrArg (TupleVal G) hPapp.symm) (TupleVal.append c a)
  have ht_eq : TupleVal.applyTuple (ClosedStarTermTuple.eval I tU) ca =
      TupleVal.applyTuple (ClosedStarTermTuple.eval I t) (TupleVal.append a c) := by
    have ht_eval : TupleVal.applyTuple (ClosedStarTermTuple.eval I t) (TupleVal.append a c) =
        TupleVal.applyTuple (ClosedStarTermTuple.eval I tU') (TupleVal.append c a) := by
      simp only [t, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
        StarTermTuple.eval_ofClosed, StarTermTuple.eval_append]
      rw [StarTermTuple.eval_varsRevSplitRight (I := I) (Γ := []) (γ :=
        (PUnit.unit : TupleVal G [])),
        StarTermTuple.eval_varsRevSplitLeft (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G []))]
    rw [ht_eval]; dsimp only [tU']
    rw [eval_castClosed I (congrArg (fun τs ↦ funTuple τs PA) hPapp) tU]
    exact (applyTuple_cast_dom hPapp (ClosedStarTermTuple.eval I tU) (TupleVal.append c a)).symm
  have hs_eq :
      TupleVal.applyTuple (ClosedStarTermTuple.eval I sU) (TupleVal.append ca d) =
        cast (congrArg (TupleVal G) hNapp.symm) (TupleVal.append
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
            (TupleVal.append (TupleVal.append a c) d))
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I s)
            (TupleVal.append (TupleVal.append a c) d))) := by
    have hqs : TupleVal.append
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I q)
            (TupleVal.append (TupleVal.append a c) d))
          (TupleVal.applyTuple (ClosedStarTermTuple.eval I s)
            (TupleVal.append (TupleVal.append a c) d)) =
        TupleVal.applyTuple (ClosedStarTermTuple.eval I sU')
          (TupleVal.append (TupleVal.append c a) d) := by
      simp only [q, s, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_splitLeft,
        StarTermTuple.eval_splitRight, TupleVal.append_splitLeft_splitRight, sEval,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed, StarTermTuple.eval_append]
      rw [StarTermTuple.eval_varsRevSplit3₂ (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
        StarTermTuple.eval_varsRevSplit3₁ (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
        StarTermTuple.eval_varsRevSplit3₃ (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G []))]
    rw [hqs]; dsimp only [sU', ca]
    rw [eval_castClosed I (congrArg₂ (fun α β ↦ funTuple (α ++ NA) β) hPapp hNapp) sU]
    have hgen : ∀ (X Y : List (StarType W)) (hP : X = PΔ ++ PΓ)
        (hN : Y = starTuple NΔ ++ starTuple NΓ) (f : TupleVal G (funTuple (X ++ NA) Y)),
        TupleVal.applyTuple f
          (TupleVal.append (cast (congrArg (TupleVal G) hP.symm) (TupleVal.append c a)) d) =
          cast (congrArg (TupleVal G) hN.symm) (TupleVal.applyTuple
            (cast (congrArg (TupleVal G) (congrArg₂ (fun α β ↦ funTuple (α ++ NA) β) hP hN)) f)
            (TupleVal.append (TupleVal.append c a) d)) := fun X Y hP hN f ↦ by
      subst hP; subst hN; rfl
    exact hgen _ _ hPapp hNapp (ClosedStarTermTuple.eval I sU)
  have hctx : B.uCtxInterp (SrcFormula.typePredCtx Δ ++ Γ.map SrcFormula.relativize) env ca
      (TupleVal.applyTuple (ClosedStarTermTuple.eval I sU) (TupleVal.append ca d)) := by
    rw [hs_eq]
    exact (B.uCtxInterp_append (SrcFormula.typePredCtx Δ) (Γ.map SrcFormula.relativize) env
      c a _ _).mpr ⟨hq, hs⟩
  have hres := hU env ca d (tupleMem_cast D hPapp.symm ((D.tupleMem_append c a).mpr ⟨hc, ha⟩))
    hd hctx
  exact (congrArg (fun p ↦ B.iInterp A env p d) ht_eq).mp hres

/-- An $\mathcal{I}$-witnessed sequent with empty antecedent yields $\mathcal{I}$-interpretability
of its succedent. -/
theorem isIInterpretable_of_isISequentWitnessed_nil {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A : SrcFormula L Δ}
    (h : B.IsISequentWitnessed I D [] A) : B.IsIInterpretable I D A := by
  rcases h with ⟨q, _, t, hqst⟩; rw [isIInterpretable_iff]
  exact ⟨q, t, fun env c d hc hd hctx ↦ hqst env PUnit.unit c d trivial hc hd hctx trivial⟩

end MainSoundnessReduction
end BaseInterp
end FunctionalInterpretation
