module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.ModelTheory.Infinitary.Syntax

/-!
# Relational $\lambda$-Signatures and Core Syntax of Infinitary Logics $\mathrm{L}_{\kappa\lambda}$

This module defines the core syntax of general infinitary logics $\mathrm{L}_{\kappa\lambda}$
(including $\mathrm{L}_{\infty\omega}$ and $\mathrm{L}_{\infty\infty}$) over relational
$\lambda$-signatures carrying arbitrary relation arities and constant symbols:

- **Relational signatures and morphisms** (`RelSignature`, `RelSignature.IsLambdaSig`,
  `RelSignature.IsOmegaSig`, `RelSignature.Hom`, `RelSignature.withConstants`,
  `RelSignature.withRel`, `RelSignature.ofFirstOrder`).
- **Terms and infinitary formulas** (`InfTerm`, `InfFormula`, `InfSentence`): terms built from
  variables and constants; infinitary formulas built from equality, relational atoms, negation,
  arbitrary `Type u`-indexed conjunctions and disjunctions, and simultaneous universal and
  existential quantification over arbitrary `Type u`-indexed variable blocks `B`.
- **Size classes and atomic predicates** (`InfFormula.IsInL`, `InfFormula.IsInLInfOmega`,
  `InfFormula.IsAtomic`, `InfFormula.IsConjNegAtomic`).
- **Capture-avoiding substitution, renaming, instantiation, and signature morphisms**
  (`InfFormula.subst`, `InfFormula.mapVar`, `InfFormula.inst`, `InfFormula.instConsts`,
  `InfFormula.mapHom`).

## Main declarations

- `InfinitaryLogic.RelSignature`, `InfinitaryLogic.RelSignature.IsLambdaSig`,
  `InfinitaryLogic.RelSignature.IsOmegaSig`, `InfinitaryLogic.RelSignature.withConstants`,
  `InfinitaryLogic.RelSignature.withRel`, `InfinitaryLogic.RelSignature.ofFirstOrder`,
  `InfinitaryLogic.RelSignature.Hom`
- `InfinitaryLogic.InfTerm`, `InfinitaryLogic.InfFormula`, `InfinitaryLogic.InfSentence`
- `InfinitaryLogic.InfFormula.verum`, `InfinitaryLogic.InfFormula.falsum`,
  `InfinitaryLogic.InfFormula.and`, `InfinitaryLogic.InfFormula.or`,
  `InfinitaryLogic.InfFormula.imp`, `InfinitaryLogic.InfFormula.iff`,
  `InfinitaryLogic.InfFormula.conjList`, `InfinitaryLogic.InfFormula.disjList`
- `InfinitaryLogic.InfFormula.IsInL`, `InfinitaryLogic.InfFormula.IsInLInfOmega`,
  `InfinitaryLogic.InfFormula.IsAtomic`, `InfinitaryLogic.InfFormula.IsConjNegAtomic`
- `InfinitaryLogic.InfFormula.subst`, `InfinitaryLogic.InfFormula.mapVar`,
  `InfinitaryLogic.InfFormula.inst`, `InfinitaryLogic.InfFormula.instConsts`,
  `InfinitaryLogic.InfFormula.mapHom`

## Source correspondence

- Literature: Carol R. Karp, *Languages with Expressions of Infinite Length* (North-Holland, 1964);
  Jouko Väänänen, *Models and Games* (Cambridge University Press, 2011).
-/

@[expose] public section

universe u

open scoped Cardinal

namespace InfinitaryLogic

/-! ### Relational $\lambda$-signatures and signature morphisms -/

/-- A relational signature with relation symbols `Rel`, an arity type `arity R` for each
relation symbol `R`, and constant symbols `Const` (no positive-arity function symbols). -/
@[ext]
structure RelSignature where
  /-- The type of relation symbols. -/
  Rel : Type u
  /-- The arity index type of each relation symbol. -/
  arity : Rel → Type u
  /-- The type of constant symbols. -/
  Const : Type u

namespace RelSignature

/-- A relational signature is a **relational $\lambda$-signature** if every relation symbol has
arity of cardinality strictly less than `lam`. -/
def IsLambdaSig (L : RelSignature.{u}) (lam : Cardinal.{u}) : Prop :=
  ∀ R : L.Rel, #(L.arity R) < lam

theorem isLambdaSig_def (L : RelSignature.{u}) (lam : Cardinal.{u}) :
    L.IsLambdaSig lam = ∀ R : L.Rel, #(L.arity R) < lam := rfl

@[grind =]
theorem isLambdaSig_iff {L : RelSignature.{u}} {lam : Cardinal.{u}} :
    L.IsLambdaSig lam ↔ ∀ R : L.Rel, #(L.arity R) < lam := Iff.rfl

/-- A relational signature is a **relational $\omega$-signature** (a first-order relational
signature) if every relation symbol has finite arity. -/
def IsOmegaSig (L : RelSignature.{u}) : Prop :=
  ∀ R : L.Rel, Finite (L.arity R)

theorem isOmegaSig_def (L : RelSignature.{u}) :
    L.IsOmegaSig = ∀ R : L.Rel, Finite (L.arity R) := rfl

@[grind =]
theorem isOmegaSig_iff {L : RelSignature.{u}} :
    L.IsOmegaSig ↔ ∀ R : L.Rel, Finite (L.arity R) := Iff.rfl

/-- Being a relational $\omega$-signature is equivalent to being an $\aleph_0$-signature. -/
theorem isOmegaSig_iff_isLambdaSig_aleph0 {L : RelSignature.{u}} :
    L.IsOmegaSig ↔ L.IsLambdaSig Cardinal.aleph0 := by
  simp only [isOmegaSig_iff, isLambdaSig_iff, Cardinal.lt_aleph0_iff_finite]

/-- Monotonicity of `IsLambdaSig` in the cardinal bound `lam`. -/
theorem IsLambdaSig.mono {L : RelSignature.{u}} {lam₁ lam₂ : Cardinal.{u}}
    (h : L.IsLambdaSig lam₁) (hle : lam₁ ≤ lam₂) : L.IsLambdaSig lam₂ :=
  fun R ↦ (h R).trans_le hle

/-- The empty relational signature (no relations, no constants). -/
def empty : RelSignature.{u} where
  Rel := PEmpty
  arity := PEmpty.elim
  Const := PEmpty

/-- Adjoining a type `C` of fresh constant symbols to a relational signature `L`, forming
`L(C)`. -/
def withConstants (L : RelSignature.{u}) (C : Type u) : RelSignature.{u} where
  Rel := L.Rel
  arity := L.arity
  Const := L.Const ⊕ C

@[simp, grind =] theorem withConstants_rel (L : RelSignature.{u}) (C : Type u) :
    (L.withConstants C).Rel = L.Rel := rfl

@[simp, grind =] theorem withConstants_arity (L : RelSignature.{u}) (C : Type u) :
    (L.withConstants C).arity = L.arity := rfl

@[simp, grind =] theorem withConstants_const (L : RelSignature.{u}) (C : Type u) :
    (L.withConstants C).Const = (L.Const ⊕ C) := rfl

theorem withConstants_isLambdaSig {L : RelSignature.{u}} {lam : Cardinal.{u}}
    (h : L.IsLambdaSig lam) (C : Type u) : (L.withConstants C).IsLambdaSig lam := h

theorem withConstants_isOmegaSig {L : RelSignature.{u}}
    (h : L.IsOmegaSig) (C : Type u) : (L.withConstants C).IsOmegaSig := h

/-- Adjoining a single fresh relation symbol of arity `A` to `L`, forming `L ∪ {R}`. -/
def withRel (L : RelSignature.{u}) (A : Type u) : RelSignature.{u} where
  Rel := Option L.Rel
  arity
    | none => A
    | some R => L.arity R
  Const := L.Const

@[simp, grind =] theorem withRel_rel (L : RelSignature.{u}) (A : Type u) :
    (L.withRel A).Rel = Option L.Rel := rfl

@[simp, grind =] theorem withRel_arity_none (L : RelSignature.{u}) (A : Type u) :
    (L.withRel A).arity none = A := rfl

@[simp, grind =] theorem withRel_arity_some (L : RelSignature.{u}) (A : Type u) (R : L.Rel) :
    (L.withRel A).arity (some R) = L.arity R := rfl

@[simp, grind =] theorem withRel_const (L : RelSignature.{u}) (A : Type u) :
    (L.withRel A).Const = L.Const := rfl

theorem withRel_isOmegaSig {L : RelSignature.{u}} {A : Type u}
    (hL : L.IsOmegaSig) [Finite A] : (L.withRel A).IsOmegaSig := by
  rintro (_ | R)
  · exact ‹Finite A›
  · exact hL R

theorem withRel_isLambdaSig {L : RelSignature.{u}} {A : Type u} {lam : Cardinal.{u}}
    (hL : L.IsLambdaSig lam) (hA : #A < lam) : (L.withRel A).IsLambdaSig lam := by
  rintro (_ | R)
  · exact hA
  · exact hL R

/-- Canonical relational $\omega$-signature extracted from a Mathlib `FirstOrder.Language`. -/
def ofFirstOrder (L : FirstOrder.Language.{u, u}) : RelSignature.{u} where
  Rel := Σ n : ℕ, L.Relations n
  arity R := ULift.{u} (Fin R.1)
  Const := L.Functions 0

theorem isOmegaSig_ofFirstOrder (L : FirstOrder.Language.{u, u}) :
    (ofFirstOrder L).IsOmegaSig :=
  fun _ ↦ Equiv.ulift.finite_iff.mpr inferInstance

/-- A morphism of relational signatures, preserving relation arities via explicit bijections. -/
@[ext]
structure Hom (L L' : RelSignature.{u}) where
  /-- Map on relation symbols. -/
  onRel : L.Rel → L'.Rel
  /-- Arity bijection for each relation symbol. -/
  arityEquiv : ∀ R : L.Rel, L.arity R ≃ L'.arity (onRel R)
  /-- Map on constant symbols. -/
  onConst : L.Const → L'.Const

namespace Hom

/-- The identity morphism on a relational signature. -/
def id (L : RelSignature.{u}) : Hom L L where
  onRel := _root_.id
  arityEquiv _ := Equiv.refl _
  onConst := _root_.id

/-- Composition of morphisms of relational signatures. -/
def comp {L₁ L₂ L₃ : RelSignature.{u}} (g : Hom L₂ L₃) (f : Hom L₁ L₂) : Hom L₁ L₃ where
  onRel := g.onRel ∘ f.onRel
  arityEquiv R := (f.arityEquiv R).trans (g.arityEquiv (f.onRel R))
  onConst := g.onConst ∘ f.onConst

/-- Canonical inclusion `L → L(C)` adjoining fresh constants `C`. -/
def withConstantsInl (L : RelSignature.{u}) (C : Type u) : Hom L (L.withConstants C) where
  onRel := _root_.id
  arityEquiv _ := Equiv.refl _
  onConst := Sum.inl

/-- Canonical inclusion `L → L ∪ {R}` adjoining a fresh relation symbol of arity `A`. -/
def withRelSome (L : RelSignature.{u}) (A : Type u) : Hom L (L.withRel A) where
  onRel := some
  arityEquiv _ := Equiv.refl _
  onConst := _root_.id

/-- Endomorphism of `L` relabelling constants by `f : L.Const → L.Const`. -/
def mapConst {L : RelSignature.{u}} (f : L.Const → L.Const) : Hom L L where
  onRel := _root_.id
  arityEquiv _ := Equiv.refl _
  onConst := f

/-- Involution on `(L.withRel A).withRel A` swapping the two newly adjoined relation symbols. -/
def swapTwoRels (L : RelSignature.{u}) (A : Type u) :
    Hom ((L.withRel A).withRel A) ((L.withRel A).withRel A) where
  onRel
    | none => some none
    | some none => none
    | some (some R) => some (some R)
  arityEquiv
    | none => Equiv.refl A
    | some none => Equiv.refl A
    | some (some R) => Equiv.refl (L.arity R)
  onConst := _root_.id

/-- Collapse `(L.withRel A).withRel A → L.withRel A` sending both extra relations to `none`. -/
def collapseTwoRels (L : RelSignature.{u}) (A : Type u) :
    Hom ((L.withRel A).withRel A) (L.withRel A) where
  onRel
    | none => none
    | some none => none
    | some (some R) => some R
  arityEquiv
    | none => Equiv.refl A
    | some none => Equiv.refl A
    | some (some R) => Equiv.refl (L.arity R)
  onConst := _root_.id

/-- Inclusion `L.withRel A → (L.withRel A).withRel A` sending `none` to `none` (the second copy)
and `some R` to `some (some R)`. -/
def withSecondRel (L : RelSignature.{u}) (A : Type u) :
    Hom (L.withRel A) ((L.withRel A).withRel A) where
  onRel
    | none => none
    | some R => some (some R)
  arityEquiv
    | none => Equiv.refl A
    | some R => Equiv.refl (L.arity R)
  onConst := _root_.id

/-- Lifting a morphism `h : L → L'` along constant expansion `withConstants C`. -/
def mapWithConstants {L L' : RelSignature.{u}} (h : Hom L L') (C : Type u) :
    Hom (L.withConstants C) (L'.withConstants C) where
  onRel := h.onRel
  arityEquiv := h.arityEquiv
  onConst := Sum.map h.onConst _root_.id

@[simp, grind =] theorem id_onRel (L : RelSignature.{u}) (R : L.Rel) : (id L).onRel R = R := rfl

@[simp, grind =] theorem id_onConst (L : RelSignature.{u}) (c : L.Const) :
    (id L).onConst c = c := rfl

@[simp, grind =] theorem comp_onRel {L₁ L₂ L₃ : RelSignature.{u}} (g : Hom L₂ L₃) (f : Hom L₁ L₂)
    (R : L₁.Rel) : (g.comp f).onRel R = g.onRel (f.onRel R) := rfl

@[simp, grind =] theorem comp_onConst {L₁ L₂ L₃ : RelSignature.{u}} (g : Hom L₂ L₃) (f : Hom L₁ L₂)
    (c : L₁.Const) : (g.comp f).onConst c = g.onConst (f.onConst c) := rfl

@[simp, grind =] theorem withConstantsInl_onConst (L : RelSignature.{u}) (C : Type u)
    (c : L.Const) : (withConstantsInl L C).onConst c = Sum.inl c := rfl

@[simp, grind =] theorem withRelSome_onRel (L : RelSignature.{u}) (A : Type u) (R : L.Rel) :
    (withRelSome L A).onRel R = some R := rfl

@[simp, grind =] theorem mapConst_onRel {L : RelSignature.{u}} (f : L.Const → L.Const) (R : L.Rel) :
    (mapConst f).onRel R = R := rfl

@[simp, grind =] theorem mapConst_arityEquiv {L : RelSignature.{u}} (f : L.Const → L.Const)
    (R : L.Rel) : (mapConst f).arityEquiv R = Equiv.refl _ := rfl

@[simp, grind =] theorem mapConst_onConst {L : RelSignature.{u}} (f : L.Const → L.Const)
    (c : L.Const) : (mapConst f).onConst c = f c := rfl

@[simp, grind =]
theorem collapseTwoRels_comp_withRelSome (L : RelSignature.{u}) (A : Type u) :
    (collapseTwoRels L A).comp (withRelSome (L.withRel A) A) = id (L.withRel A) := by
  have honRel : ((collapseTwoRels L A).comp (withRelSome (L.withRel A) A)).onRel =
      (id (L.withRel A)).onRel := by funext R; cases R <;> rfl
  have harity : HEq ((collapseTwoRels L A).comp (withRelSome (L.withRel A) A)).arityEquiv
      (id (L.withRel A)).arityEquiv := by
    refine Function.hfunext rfl fun R₁ R₂ hR ↦ ?_
    cases hR
    cases R₁ <;> exact HEq.rfl
  exact Hom.ext honRel harity rfl

@[simp, grind =]
theorem collapseTwoRels_comp_withSecondRel (L : RelSignature.{u}) (A : Type u) :
    (collapseTwoRels L A).comp (withSecondRel L A) = id (L.withRel A) := by
  have honRel : ((collapseTwoRels L A).comp (withSecondRel L A)).onRel =
      (id (L.withRel A)).onRel := by funext R; cases R <;> rfl
  have harity : HEq ((collapseTwoRels L A).comp (withSecondRel L A)).arityEquiv
      (id (L.withRel A)).arityEquiv := by
    refine Function.hfunext rfl fun R₁ R₂ hR ↦ ?_
    cases hR
    cases R₁ <;> exact HEq.rfl
  exact Hom.ext honRel harity rfl

end Hom

end RelSignature

/-! ### Terms over a relational signature -/

/-- Terms over a relational signature `L` with free variables in `V`: either a variable or a
constant symbol. -/
inductive InfTerm (L : RelSignature.{u}) (V : Type u) : Type u
  /-- A variable. -/
  | var (v : V) : InfTerm L V
  /-- A constant symbol of `L`. -/
  | const (c : L.Const) : InfTerm L V

namespace InfTerm

variable {L L' L'' : RelSignature.{u}} {V W Z : Type u}

/-- Substitute terms `σ : V → InfTerm L W` for variables in a term. -/
def subst (σ : V → InfTerm L W) : InfTerm L V → InfTerm L W
  | .var v => σ v
  | .const c => .const c

/-- Rename variables in a term along `f : V → W`. -/
def mapVar (f : V → W) : InfTerm L V → InfTerm L W
  | .var v => .var (f v)
  | .const c => .const c

/-- Translate a term along a signature morphism `h : L → L'`. -/
def mapHom (h : L.Hom L') : InfTerm L V → InfTerm L' V
  | .var v => .var v
  | .const c => .const (h.onConst c)

/-- Abstract fresh constants `C` in `L(C)` into free variables `V ⊕ C`. -/
def abstractExtraConsts {C : Type u} : InfTerm (L.withConstants C) V → InfTerm L (V ⊕ C)
  | .var v => .var (Sum.inl v)
  | .const (Sum.inl d) => .const d
  | .const (Sum.inr c) => .var (Sum.inr c)

/-- The set of constant symbols occurring in a term. -/
def constsIn : InfTerm L V → Set L.Const
  | .var _ => ∅
  | .const c => {c}

/-- The set of variables occurring in a term. -/
def varsIn : InfTerm L V → Set V
  | .var v => {v}
  | .const _ => ∅

@[simp, grind =] theorem subst_var (σ : V → InfTerm L W) (v : V) :
    subst σ (.var v) = σ v := rfl

@[simp, grind =] theorem subst_const (σ : V → InfTerm L W) (c : L.Const) :
    subst σ (.const c) = .const c := rfl

@[simp, grind =] theorem mapVar_var (f : V → W) (v : V) :
    mapVar (L := L) f (.var v) = .var (f v) := rfl

@[simp, grind =] theorem mapVar_const (f : V → W) (c : L.Const) :
    mapVar f (.const c) = .const c := rfl

@[simp, grind =] theorem mapHom_var (h : L.Hom L') (v : V) :
    mapHom h (.var v) = .var v := rfl

@[simp, grind =] theorem mapHom_const (h : L.Hom L') (c : L.Const) :
    mapHom (V := V) h (.const c) = .const (h.onConst c) := rfl

@[simp, grind =] theorem constsIn_var (v : V) : constsIn (.var v : InfTerm L V) = ∅ := rfl

@[simp, grind =] theorem constsIn_const (c : L.Const) :
    constsIn (.const c : InfTerm L V) = {c} := rfl

@[simp, grind =] theorem varsIn_var (v : V) : varsIn (.var v : InfTerm L V) = {v} := rfl

@[simp, grind =] theorem varsIn_const (c : L.Const) : varsIn (.const c : InfTerm L V) = ∅ := rfl

@[simp, grind =] theorem abstractExtraConsts_var {C : Type u} (v : V) :
    (InfTerm.var v : InfTerm (L.withConstants C) V).abstractExtraConsts =
      .var (Sum.inl v) := rfl

@[simp, grind =] theorem abstractExtraConsts_const_inl {C : Type u} (d : L.Const) :
    (InfTerm.const (Sum.inl d) : InfTerm (L.withConstants C) V).abstractExtraConsts =
      .const d := rfl

@[simp, grind =] theorem abstractExtraConsts_const_inr {C : Type u} (c : C) :
    (InfTerm.const (Sum.inr c) : InfTerm (L.withConstants C) V).abstractExtraConsts =
      .var (Sum.inr c) := rfl

@[simp, grind =] theorem subst_id (t : InfTerm L V) : t.subst InfTerm.var = t := by
  cases t <;> rfl

theorem subst_comp (τ : W → InfTerm L Z) (σ : V → InfTerm L W) (t : InfTerm L V) :
    (t.subst σ).subst τ = t.subst (fun v ↦ (σ v).subst τ) := by
  cases t <;> rfl

@[grind =] theorem mapVar_eq_subst (f : V → W) (t : InfTerm L V) :
    t.mapVar f = t.subst (InfTerm.var ∘ f) := by
  cases t <;> rfl

@[simp, grind =] theorem mapVar_id (t : InfTerm L V) : t.mapVar id = t := by
  cases t <;> rfl

theorem mapVar_comp (g : W → Z) (f : V → W) (t : InfTerm L V) :
    (t.mapVar f).mapVar g = t.mapVar (g ∘ f) := by
  cases t <;> rfl

@[simp, grind =] theorem mapHom_id (t : InfTerm L V) :
    t.mapHom (RelSignature.Hom.id L) = t := by
  cases t <;> rfl

theorem mapHom_comp (g : L'.Hom L'') (f : L.Hom L') (t : InfTerm L V) :
    (t.mapHom f).mapHom g = t.mapHom (g.comp f) := by
  cases t <;> rfl

theorem mapHom_subst (h : L.Hom L') (σ : V → InfTerm L W) (t : InfTerm L V) :
    (t.subst σ).mapHom h = (t.mapHom h).subst (fun v ↦ (σ v).mapHom h) := by
  cases t <;> rfl

theorem mapHom_mapVar (h : L.Hom L') (f : V → W) (t : InfTerm L V) :
    (t.mapVar f).mapHom h = (t.mapHom h).mapVar f := by
  cases t <;> rfl

theorem subst_congr {σ τ : V → InfTerm L W} {t : InfTerm L V}
    (h : ∀ v ∈ t.varsIn, σ v = τ v) : t.subst σ = t.subst τ := by
  cases t with
  | var v => exact h v (Set.mem_singleton v)
  | const _ => rfl

@[simp] theorem constsIn_mapHom (h : L.Hom L') (t : InfTerm L V) :
    (t.mapHom h).constsIn = h.onConst '' t.constsIn := by
  cases t <;> simp [mapHom]

@[simp] theorem constsIn_mapVar (f : V → W) (t : InfTerm L V) :
    (t.mapVar f).constsIn = t.constsIn := by
  cases t <;> rfl

theorem constsIn_subst_subset (σ : V → InfTerm L W) (t : InfTerm L V) :
    (t.subst σ).constsIn ⊆ t.constsIn ∪ ⋃ v ∈ t.varsIn, (σ v).constsIn := by
  cases t with
  | var v => simp
  | const c => simp

/-- Re-instantiating `abstractExtraConsts t` with `Sum.inr c ↦ .const (Sum.inr c)` recovers `t`. -/
@[simp]
theorem subst_mapHom_abstractExtraConsts {C : Type u} (t : InfTerm (L.withConstants C) V) :
    (t.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
      (Sum.elim InfTerm.var (fun c ↦ .const (Sum.inr c))) = t := by
  cases t with
  | var v => rfl
  | const c => cases c <;> rfl

end InfTerm

/-! ### Infinitary formulas of $\mathrm{L}_{\infty\infty}$ and $\mathrm{L}_{\infty\omega}$ -/

/-- Infinitary formulas over a relational signature `L` with free variables indexed by `V : Type u`.
Conjunctions and disjunctions branch over arbitrary `I : Type u`, and quantifiers bind arbitrary
variable blocks `B : Type u`. -/
inductive InfFormula (L : RelSignature.{u}) : Type u → Type (u + 1)
  /-- Equality between two terms. -/
  | equal {V : Type u} (t₁ t₂ : InfTerm L V) : InfFormula L V
  /-- Relational atom `R(ts)`. -/
  | rel {V : Type u} (R : L.Rel) (ts : L.arity R → InfTerm L V) : InfFormula L V
  /-- Logical negation `¬ φ`. -/
  | neg {V : Type u} (φ : InfFormula L V) : InfFormula L V
  /-- Infinitary conjunction `⋀_{i ∈ I} φs i`. -/
  | conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) : InfFormula L V
  /-- Infinitary disjunction `⋁_{i ∈ I} φs i`. -/
  | disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) : InfFormula L V
  /-- Universal quantification `∀ B, φ` over a block `B` of variables. -/
  | all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) : InfFormula L V
  /-- Existential quantification `∃ B, φ` over a block `B` of variables. -/
  | ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) : InfFormula L V

/-- An infinitary sentence over `L`: a formula with no free variables (`V = PEmpty`). -/
abbrev InfSentence (L : RelSignature.{u}) : Type (u + 1) :=
  InfFormula L PEmpty.{u + 1}

namespace InfFormula

variable {L L' L'' : RelSignature.{u}}

/-! #### Derived connectives and finite/small conjunctions -/

/-- Truth `⊤` as the empty conjunction. -/
def verum {V : Type u} : InfFormula L V := .conj PEmpty PEmpty.elim

/-- Falsity `⊥` as the empty disjunction. -/
def falsum {V : Type u} : InfFormula L V := .disj PEmpty PEmpty.elim

/-- Binary conjunction `φ ∧ ψ`. -/
def and {V : Type u} (φ ψ : InfFormula L V) : InfFormula L V :=
  .conj (ULift.{u} Bool) (fun b ↦ cond b.down φ ψ)

/-- Binary disjunction `φ ∨ ψ`. -/
def or {V : Type u} (φ ψ : InfFormula L V) : InfFormula L V :=
  .disj (ULift.{u} Bool) (fun b ↦ cond b.down φ ψ)

/-- Material implication `φ → ψ := ¬φ ∨ ψ`. -/
def imp {V : Type u} (φ ψ : InfFormula L V) : InfFormula L V := φ.neg.or ψ

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff {V : Type u} (φ ψ : InfFormula L V) : InfFormula L V := (φ.imp ψ).and (ψ.imp φ)

/-- Single-variable universal quantification. -/
def allOne {V : Type u} (φ : InfFormula L (V ⊕ PUnit.{u + 1})) : InfFormula L V := .all PUnit φ

/-- Single-variable existential quantification. -/
def exOne {V : Type u} (φ : InfFormula L (V ⊕ PUnit.{u + 1})) : InfFormula L V := .ex PUnit φ

/-- Conjunction of a list of formulas. -/
def conjList {V : Type u} (l : List (InfFormula L V)) : InfFormula L V :=
  .conj (ULift.{u} (Fin l.length)) (fun i ↦ l[i.down.1]'i.down.2)

/-- Disjunction of a list of formulas. -/
def disjList {V : Type u} (l : List (InfFormula L V)) : InfFormula L V :=
  .disj (ULift.{u} (Fin l.length)) (fun i ↦ l[i.down.1]'i.down.2)

/-- Conjunction of a `Type u`-small set of formulas. -/
noncomputable def conjOfSmall {V : Type u} (S : Set (InfFormula L V)) [Small.{u} S] :
    InfFormula L V :=
  .conj (Shrink.{u} S) (fun i ↦ ((equivShrink S).symm i).1)

/-- Disjunction of a `Type u`-small set of formulas. -/
noncomputable def disjOfSmall {V : Type u} (S : Set (InfFormula L V)) [Small.{u} S] :
    InfFormula L V :=
  .disj (Shrink.{u} S) (fun i ↦ ((equivShrink S).symm i).1)

theorem verum_def {V : Type u} : (verum : InfFormula L V) = .conj PEmpty PEmpty.elim := rfl

theorem falsum_def {V : Type u} : (falsum : InfFormula L V) = .disj PEmpty PEmpty.elim := rfl

theorem and_def {V : Type u} (φ ψ : InfFormula L V) :
    φ.and ψ = .conj (ULift.{u} Bool) (fun b ↦ cond b.down φ ψ) := rfl

theorem or_def {V : Type u} (φ ψ : InfFormula L V) :
    φ.or ψ = .disj (ULift.{u} Bool) (fun b ↦ cond b.down φ ψ) := rfl

theorem imp_def {V : Type u} (φ ψ : InfFormula L V) : φ.imp ψ = φ.neg.or ψ := rfl

theorem iff_def {V : Type u} (φ ψ : InfFormula L V) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-! #### Syntactic predicates: atomic, $\mathrm{L}_{\kappa\lambda}$, $\mathrm{L}_{\infty\omega}$ -/

/-- A formula is **atomic** if it is an equality or a relational atom. -/
def IsAtomic {V : Type u} : InfFormula L V → Prop
  | .equal _ _ => True
  | .rel _ _ => True
  | _ => False

@[simp] theorem isAtomic_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).IsAtomic := trivial

@[simp] theorem isAtomic_rel {V : Type u} (R : L.Rel) (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).IsAtomic := trivial

@[simp] theorem not_isAtomic_neg {V : Type u} (φ : InfFormula L V) :
    ¬ φ.neg.IsAtomic := id

@[simp] theorem not_isAtomic_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    ¬ (InfFormula.conj I φs).IsAtomic := id

@[simp] theorem not_isAtomic_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    ¬ (InfFormula.disj I φs).IsAtomic := id

@[simp] theorem not_isAtomic_all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    ¬ (InfFormula.all B φ).IsAtomic := id

@[simp] theorem not_isAtomic_ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    ¬ (InfFormula.ex B φ).IsAtomic := id

/-- Quantifier-free formulas built from atomic and negated atomic formulas using only `conj`. -/
def IsConjNegAtomic {V : Type u} : InfFormula L V → Prop
  | .equal _ _ => True
  | .rel _ _ => True
  | .neg φ => φ.IsAtomic
  | .conj _ φs => ∀ i, IsConjNegAtomic (φs i)
  | .disj _ _ => False
  | .all _ _ => False
  | .ex _ _ => False

@[simp] theorem isConjNegAtomic_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).IsConjNegAtomic := trivial

@[simp] theorem isConjNegAtomic_rel {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) : (InfFormula.rel R ts).IsConjNegAtomic := trivial

@[simp, grind =] theorem isConjNegAtomic_neg_iff {V : Type u} (φ : InfFormula L V) :
    φ.neg.IsConjNegAtomic ↔ φ.IsAtomic := Iff.rfl

@[simp, grind =] theorem isConjNegAtomic_conj_iff {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).IsConjNegAtomic ↔ ∀ i, (φs i).IsConjNegAtomic := Iff.rfl

/-- Membership in the infinitary logic $\mathrm{L}_{\kappa\lambda}$. -/
def IsInL (κ lam : Cardinal.{u}) : ∀ {V : Type u}, InfFormula L V → Prop
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .neg φ => IsInL κ lam φ
  | _, .conj I φs => #I < κ ∧ ∀ i, IsInL κ lam (φs i)
  | _, .disj I φs => #I < κ ∧ ∀ i, IsInL κ lam (φs i)
  | _, .all B φ => #B < lam ∧ IsInL κ lam φ
  | _, .ex B φ => #B < lam ∧ IsInL κ lam φ

@[simp] theorem isInL_equal {κ lam : Cardinal.{u}} {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).IsInL κ lam := trivial

@[simp] theorem isInL_rel {κ lam : Cardinal.{u}} {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) : (InfFormula.rel R ts).IsInL κ lam := trivial

@[simp, grind =] theorem isInL_neg_iff {κ lam : Cardinal.{u}} {V : Type u} (φ : InfFormula L V) :
    φ.neg.IsInL κ lam ↔ φ.IsInL κ lam := Iff.rfl

@[simp, grind =] theorem isInL_conj_iff {κ lam : Cardinal.{u}} {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).IsInL κ lam ↔ #I < κ ∧ ∀ i, (φs i).IsInL κ lam := Iff.rfl

@[simp, grind =] theorem isInL_disj_iff {κ lam : Cardinal.{u}} {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).IsInL κ lam ↔ #I < κ ∧ ∀ i, (φs i).IsInL κ lam := Iff.rfl

@[simp, grind =] theorem isInL_all_iff {κ lam : Cardinal.{u}} {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).IsInL κ lam ↔ #B < lam ∧ φ.IsInL κ lam := Iff.rfl

@[simp, grind =] theorem isInL_ex_iff {κ lam : Cardinal.{u}} {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).IsInL κ lam ↔ #B < lam ∧ φ.IsInL κ lam := Iff.rfl

/-- Monotonicity of `IsInL` in both cardinal bounds. -/
theorem IsInL.mono {κ₁ κ₂ lam₁ lam₂ : Cardinal.{u}} {V : Type u} {φ : InfFormula L V}
    (h : φ.IsInL κ₁ lam₁) (hκ : κ₁ ≤ κ₂) (hlam : lam₁ ≤ lam₂) : φ.IsInL κ₂ lam₂ := by
  induction φ with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih h
  | conj _ _ ih => exact ⟨h.1.trans_le hκ, fun i ↦ ih i (h.2 i)⟩
  | disj _ _ ih => exact ⟨h.1.trans_le hκ, fun i ↦ ih i (h.2 i)⟩
  | all _ _ ih => exact ⟨h.1.trans_le hlam, ih h.2⟩
  | ex _ _ ih => exact ⟨h.1.trans_le hlam, ih h.2⟩

/-- Membership in $\mathrm{L}_{\infty\omega}$: arbitrary `Type u`-sized conjunctions and
disjunctions, with finite quantifier blocks (`Finite B`). -/
def IsInLInfOmega : ∀ {V : Type u}, InfFormula L V → Prop
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .neg φ => IsInLInfOmega φ
  | _, .conj _ φs => ∀ i, IsInLInfOmega (φs i)
  | _, .disj _ φs => ∀ i, IsInLInfOmega (φs i)
  | _, .all B φ => Finite B ∧ IsInLInfOmega φ
  | _, .ex B φ => Finite B ∧ IsInLInfOmega φ

@[simp] theorem isInLInfOmega_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).IsInLInfOmega := trivial

@[simp] theorem isInLInfOmega_rel {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) : (InfFormula.rel R ts).IsInLInfOmega := trivial

@[simp, grind =] theorem isInLInfOmega_neg_iff {V : Type u} (φ : InfFormula L V) :
    φ.neg.IsInLInfOmega ↔ φ.IsInLInfOmega := Iff.rfl

@[simp, grind =] theorem isInLInfOmega_conj_iff {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).IsInLInfOmega ↔ ∀ i, (φs i).IsInLInfOmega := Iff.rfl

@[simp, grind =] theorem isInLInfOmega_disj_iff {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).IsInLInfOmega ↔ ∀ i, (φs i).IsInLInfOmega := Iff.rfl

@[simp, grind =] theorem isInLInfOmega_all_iff {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).IsInLInfOmega ↔ Finite B ∧ φ.IsInLInfOmega := Iff.rfl

@[simp, grind =] theorem isInLInfOmega_ex_iff {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).IsInLInfOmega ↔ Finite B ∧ φ.IsInLInfOmega := Iff.rfl

/-- Every $\mathrm{L}_{\kappa\omega}$-formula belongs to $\mathrm{L}_{\infty\omega}$. -/
theorem IsInL.isInLInfOmega {κ : Cardinal.{u}} {V : Type u} {φ : InfFormula L V}
    (h : φ.IsInL κ Cardinal.aleph0) : φ.IsInLInfOmega := by
  induction φ with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih h
  | conj _ _ ih => exact fun i ↦ ih i (h.2 i)
  | disj _ _ ih => exact fun i ↦ ih i (h.2 i)
  | all _ _ ih => exact ⟨Cardinal.lt_aleph0_iff_finite.mp h.1, ih h.2⟩
  | ex _ _ ih => exact ⟨Cardinal.lt_aleph0_iff_finite.mp h.1, ih h.2⟩

/-- Every $\mathrm{L}_{\infty\omega}$-formula belongs to $\mathrm{L}_{\kappa\omega}$ for some
cardinal `κ`. -/
theorem isInLInfOmega_iff_exists_isInL {V : Type u} {φ : InfFormula L V} :
    φ.IsInLInfOmega ↔ ∃ κ : Cardinal.{u}, φ.IsInL κ Cardinal.aleph0 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isInLInfOmega⟩
  induction φ with
  | equal _ _ => exact ⟨0, trivial⟩
  | rel _ _ => exact ⟨0, trivial⟩
  | neg _ ih => exact ih h
  | conj I φs ih =>
    choose κ hκ using fun i ↦ ih i (h i)
    refine ⟨Order.succ (max (#I) (⨆ i, κ i)), ?_, fun i ↦ ?_⟩
    · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
    · exact (hκ i).mono ((le_ciSup Cardinal.bddAbove_of_small i).trans
        ((le_max_right _ _).trans (Order.le_succ _))) le_rfl
  | disj I φs ih =>
    choose κ hκ using fun i ↦ ih i (h i)
    refine ⟨Order.succ (max (#I) (⨆ i, κ i)), ?_, fun i ↦ ?_⟩
    · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
    · exact (hκ i).mono ((le_ciSup Cardinal.bddAbove_of_small i).trans
        ((le_max_right _ _).trans (Order.le_succ _))) le_rfl
  | all B φ ih =>
    obtain ⟨κ, hκ⟩ := ih h.2
    exact ⟨κ, Cardinal.lt_aleph0_iff_finite.mpr h.1, hκ⟩
  | ex B φ ih =>
    obtain ⟨κ, hκ⟩ := ih h.2
    exact ⟨κ, Cardinal.lt_aleph0_iff_finite.mpr h.1, hκ⟩

theorem isInLInfOmega_verum {V : Type u} : (verum : InfFormula L V).IsInLInfOmega :=
  fun i ↦ i.elim

theorem isInLInfOmega_falsum {V : Type u} : (falsum : InfFormula L V).IsInLInfOmega :=
  fun i ↦ i.elim

theorem IsInLInfOmega.and {V : Type u} {φ ψ : InfFormula L V}
    (hφ : φ.IsInLInfOmega) (hψ : ψ.IsInLInfOmega) : (φ.and ψ).IsInLInfOmega := by
  rintro ⟨_ | _⟩ <;> assumption

theorem IsInLInfOmega.or {V : Type u} {φ ψ : InfFormula L V}
    (hφ : φ.IsInLInfOmega) (hψ : ψ.IsInLInfOmega) : (φ.or ψ).IsInLInfOmega := by
  rintro ⟨_ | _⟩ <;> assumption

theorem IsInLInfOmega.imp {V : Type u} {φ ψ : InfFormula L V}
    (hφ : φ.IsInLInfOmega) (hψ : ψ.IsInLInfOmega) : (φ.imp ψ).IsInLInfOmega :=
  (isInLInfOmega_neg_iff φ |>.mpr hφ).or hψ

theorem IsInLInfOmega.iff {V : Type u} {φ ψ : InfFormula L V}
    (hφ : φ.IsInLInfOmega) (hψ : ψ.IsInLInfOmega) : (φ.iff ψ).IsInLInfOmega :=
  (hφ.imp hψ).and (hψ.imp hφ)

theorem IsInL.and {κ lam : Cardinal.{u}} {V : Type u} {φ ψ : InfFormula L V}
    (hκ : 2 < κ) (hφ : φ.IsInL κ lam) (hψ : ψ.IsInL κ lam) : (φ.and ψ).IsInL κ lam := by
  refine ⟨by simpa [Cardinal.mk_uLift] using hκ, ?_⟩
  rintro ⟨_ | _⟩ <;> assumption

theorem IsInL.or {κ lam : Cardinal.{u}} {V : Type u} {φ ψ : InfFormula L V}
    (hκ : 2 < κ) (hφ : φ.IsInL κ lam) (hψ : ψ.IsInL κ lam) : (φ.or ψ).IsInL κ lam := by
  refine ⟨by simpa [Cardinal.mk_uLift] using hκ, ?_⟩
  rintro ⟨_ | _⟩ <;> assumption

theorem IsInL.imp {κ lam : Cardinal.{u}} {V : Type u} {φ ψ : InfFormula L V}
    (hκ : 2 < κ) (hφ : φ.IsInL κ lam) (hψ : ψ.IsInL κ lam) : (φ.imp ψ).IsInL κ lam :=
  (isInL_neg_iff φ |>.mpr hφ).or hκ hψ

/-! #### Capture-avoiding substitution, renaming, instantiation, and language maps -/

/-- Lift a term substitution `σ : V → InfTerm L W` past a bound variable block `B`. -/
def liftSubst {V W B : Type u} (σ : V → InfTerm L W) : V ⊕ B → InfTerm L (W ⊕ B)
  | Sum.inl v => (σ v).mapVar Sum.inl
  | Sum.inr b => .var (Sum.inr b)

@[simp, grind =] theorem liftSubst_inl {V W B : Type u} (σ : V → InfTerm L W) (v : V) :
    liftSubst σ (Sum.inl v : V ⊕ B) = (σ v).mapVar Sum.inl := rfl

@[simp, grind =] theorem liftSubst_inr {V W B : Type u} (σ : V → InfTerm L W) (b : B) :
    liftSubst σ (Sum.inr b : V ⊕ B) = .var (Sum.inr b) := rfl

@[simp]
theorem liftSubst_var {V B : Type u} :
    liftSubst (L := L) (B := B) (InfTerm.var : V → InfTerm L V) = InfTerm.var := by
  funext x
  cases x <;> rfl

theorem liftSubst_comp {V W Z B : Type u} (τ : W → InfTerm L Z) (σ : V → InfTerm L W) :
    (fun x : V ⊕ B ↦ (liftSubst σ x).subst (liftSubst τ)) =
      liftSubst (fun v ↦ (σ v).subst τ) := by
  funext x
  cases x with
  | inl v =>
    cases h : σ v with
    | var w => simp [liftSubst, h]
    | const c => simp [liftSubst, h]
  | inr b => simp [liftSubst]

/-- Capture-avoiding simultaneous substitution of terms for free variables. -/
def subst : ∀ {V W : Type u}, (V → InfTerm L W) → InfFormula L V → InfFormula L W
  | _, _, σ, .equal t₁ t₂ => .equal (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .rel R ts => .rel R (fun a ↦ (ts a).subst σ)
  | _, _, σ, .neg φ => (subst σ φ).neg
  | _, _, σ, .conj I φs => .conj I (fun i ↦ subst σ (φs i))
  | _, _, σ, .disj I φs => .disj I (fun i ↦ subst σ (φs i))
  | _, _, σ, .all B φ => .all B (subst (liftSubst σ) φ)
  | _, _, σ, .ex B φ => .ex B (subst (liftSubst σ) φ)

@[simp, grind =] theorem subst_equal {V W : Type u} (σ : V → InfTerm L W)
    (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).subst σ = .equal (t₁.subst σ) (t₂.subst σ) := rfl

@[simp, grind =] theorem subst_rel {V W : Type u} (σ : V → InfTerm L W) (R : L.Rel)
    (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).subst σ = .rel R (fun a ↦ (ts a).subst σ) := rfl

@[simp, grind =] theorem subst_neg {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

@[simp, grind =] theorem subst_conj {V W : Type u} (σ : V → InfTerm L W) (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).subst σ = .conj I (fun i ↦ (φs i).subst σ) := rfl

@[simp, grind =] theorem subst_disj {V W : Type u} (σ : V → InfTerm L W) (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).subst σ = .disj I (fun i ↦ (φs i).subst σ) := rfl

@[simp, grind =] theorem subst_all {V W : Type u} (σ : V → InfTerm L W) (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).subst σ = .all B (φ.subst (liftSubst σ)) := rfl

@[simp, grind =] theorem subst_ex {V W : Type u} (σ : V → InfTerm L W) (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).subst σ = .ex B (φ.subst (liftSubst σ)) := rfl

@[simp]
theorem subst_id {V : Type u} (φ : InfFormula L V) : φ.subst InfTerm.var = φ := by
  induction φ with
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | neg _ ih => simp [ih]
  | conj I φs ih => simp [ih]
  | disj I φs ih => simp [ih]
  | all B φ ih => simp [liftSubst_var, ih]
  | ex B φ ih => simp [liftSubst_var, ih]

theorem subst_comp {V W Z : Type u} (τ : W → InfTerm L Z) (σ : V → InfTerm L W)
    (φ : InfFormula L V) :
    (φ.subst σ).subst τ = φ.subst (fun v ↦ (σ v).subst τ) := by
  induction φ generalizing W Z with
  | equal t₁ t₂ => simp [InfTerm.subst_comp]
  | rel R ts => simp [InfTerm.subst_comp]
  | neg _ ih => simp [ih]
  | conj I φs ih => simp [ih]
  | disj I φs ih => simp [ih]
  | all B φ ih => simp [ih, liftSubst_comp]
  | ex B φ ih => simp [ih, liftSubst_comp]

/-- Variable renaming along `f : V → W`. -/
def mapVar {V W : Type u} (f : V → W) (φ : InfFormula L V) : InfFormula L W :=
  φ.subst (InfTerm.var ∘ f)

theorem mapVar_def {V W : Type u} (f : V → W) (φ : InfFormula L V) :
    φ.mapVar f = φ.subst (InfTerm.var ∘ f) := rfl

@[simp] theorem mapVar_id {V : Type u} (φ : InfFormula L V) : φ.mapVar id = φ := subst_id φ

theorem mapVar_comp {V W Z : Type u} (g : W → Z) (f : V → W) (φ : InfFormula L V) :
    (φ.mapVar f).mapVar g = φ.mapVar (g ∘ f) := by
  simp only [mapVar_def, subst_comp]; rfl

/-- Instantiate the bound variable block `B` of `φ : InfFormula L (V ⊕ B)` with terms `ts`. -/
def inst {V B : Type u} (φ : InfFormula L (V ⊕ B)) (ts : B → InfTerm L V) : InfFormula L V :=
  φ.subst (Sum.elim InfTerm.var ts)

theorem inst_def {V B : Type u} (φ : InfFormula L (V ⊕ B)) (ts : B → InfTerm L V) :
    φ.inst ts = φ.subst (Sum.elim InfTerm.var ts) := rfl

/-- Instantiate a formula `φ : InfFormula L (PEmpty ⊕ B)` with constants `cs`, yielding a
sentence. -/
def instConsts {B : Type u} (φ : InfFormula L (PEmpty.{u + 1} ⊕ B)) (cs : B → L.Const) :
    InfSentence L :=
  φ.inst (fun b ↦ .const (cs b))

theorem instConsts_def {B : Type u} (φ : InfFormula L (PEmpty.{u + 1} ⊕ B)) (cs : B → L.Const) :
    φ.instConsts cs = φ.inst (fun b ↦ .const (cs b)) := rfl

/-- Functorial translation of infinitary formulas along a signature morphism `h : L → L'`. -/
def mapHom (h : L.Hom L') : ∀ {V : Type u}, InfFormula L V → InfFormula L' V
  | _, .equal t₁ t₂ => .equal (t₁.mapHom h) (t₂.mapHom h)
  | _, .rel R ts => .rel (h.onRel R) (fun a ↦ (ts ((h.arityEquiv R).symm a)).mapHom h)
  | _, .neg φ => (mapHom h φ).neg
  | _, .conj I φs => .conj I (fun i ↦ mapHom h (φs i))
  | _, .disj I φs => .disj I (fun i ↦ mapHom h (φs i))
  | _, .all B φ => .all B (mapHom h φ)
  | _, .ex B φ => .ex B (mapHom h φ)

@[simp, grind =] theorem mapHom_equal (h : L.Hom L') {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).mapHom h = .equal (t₁.mapHom h) (t₂.mapHom h) := rfl

@[simp, grind =] theorem mapHom_rel (h : L.Hom L') {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).mapHom h =
      .rel (h.onRel R) (fun a ↦ (ts ((h.arityEquiv R).symm a)).mapHom h) := rfl

@[simp, grind =] theorem mapHom_neg (h : L.Hom L') {V : Type u} (φ : InfFormula L V) :
    φ.neg.mapHom h = (φ.mapHom h).neg := rfl

@[simp, grind =] theorem mapHom_conj (h : L.Hom L') {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).mapHom h = .conj I (fun i ↦ (φs i).mapHom h) := rfl

@[simp, grind =] theorem mapHom_disj (h : L.Hom L') {V : Type u} (I : Type u)
    (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).mapHom h = .disj I (fun i ↦ (φs i).mapHom h) := rfl

@[simp, grind =] theorem mapHom_all (h : L.Hom L') {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).mapHom h = .all B (φ.mapHom h) := rfl

@[simp, grind =] theorem mapHom_ex (h : L.Hom L') {V : Type u} (B : Type u)
    (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).mapHom h = .ex B (φ.mapHom h) := rfl

@[simp]
theorem mapHom_id {V : Type u} (φ : InfFormula L V) :
    φ.mapHom (RelSignature.Hom.id L) = φ := by
  induction φ with
  | equal _ _ => simp
  | rel _ _ =>
    simp only [mapHom_rel, RelSignature.Hom.id_onRel]
    congr 1; funext a; exact InfTerm.mapHom_id _
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]
  | ex _ _ ih => simp [ih]

theorem mapHom_comp (g : L'.Hom L'') (f : L.Hom L') {V : Type u} (φ : InfFormula L V) :
    (φ.mapHom f).mapHom g = φ.mapHom (g.comp f) := by
  induction φ with
  | equal _ _ => simp [InfTerm.mapHom_comp]
  | rel R ts =>
    simp only [mapHom_rel, RelSignature.Hom.comp_onRel]
    congr 1; funext a
    exact InfTerm.mapHom_comp g f _
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]
  | ex _ _ ih => simp [ih]

theorem mapHom_subst (h : L.Hom L') {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.subst σ).mapHom h = (φ.mapHom h).subst (fun v ↦ (σ v).mapHom h) := by
  induction φ generalizing W with
  | equal _ _ => simp [InfTerm.mapHom_subst]
  | rel _ _ => simp [InfTerm.mapHom_subst]
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all B φ ih =>
    simp only [subst_all, mapHom_all, ih]
    congr 1; refine congrArg (fun τ ↦ (φ.mapHom h).subst τ) ?_
    funext x; cases x with
    | inl v => exact InfTerm.mapHom_mapVar h Sum.inl (σ v)
    | inr b => rfl
  | ex B φ ih =>
    simp only [subst_ex, mapHom_ex, ih]
    congr 1; refine congrArg (fun τ ↦ (φ.mapHom h).subst τ) ?_
    funext x; cases x with
    | inl v => exact InfTerm.mapHom_mapVar h Sum.inl (σ v)
    | inr b => rfl

theorem mapHom_inst (h : L.Hom L') {V B : Type u} (φ : InfFormula L (V ⊕ B))
    (ts : B → InfTerm L V) :
    (φ.inst ts).mapHom h = (φ.mapHom h).inst (fun b ↦ (ts b).mapHom h) := by
  rw [inst_def, inst_def, mapHom_subst]
  congr 1; funext x; cases x <;> rfl

/-- Substitution preserves membership in $\mathrm{L}_{\kappa\lambda}$. -/
theorem IsInL.subst {κ lam : Cardinal.{u}} {V W : Type u} (σ : V → InfTerm L W)
    {φ : InfFormula L V} (h : φ.IsInL κ lam) : (φ.subst σ).IsInL κ lam := by
  induction φ generalizing W with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih σ h
  | conj _ _ ih => exact ⟨h.1, fun i ↦ ih i σ (h.2 i)⟩
  | disj _ _ ih => exact ⟨h.1, fun i ↦ ih i σ (h.2 i)⟩
  | all _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩
  | ex _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩

/-- Substitution preserves membership in $\mathrm{L}_{\infty\omega}$. -/
theorem IsInLInfOmega.subst {V W : Type u} (σ : V → InfTerm L W)
    {φ : InfFormula L V} (h : φ.IsInLInfOmega) : (φ.subst σ).IsInLInfOmega := by
  induction φ generalizing W with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih σ h
  | conj _ _ ih => exact fun i ↦ ih i σ (h i)
  | disj _ _ ih => exact fun i ↦ ih i σ (h i)
  | all _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩
  | ex _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩

/-- Signature morphisms preserve membership in $\mathrm{L}_{\kappa\lambda}$. -/
theorem IsInL.mapHom (h : L.Hom L') {κ lam : Cardinal.{u}} {V : Type u} {φ : InfFormula L V}
    (hφ : φ.IsInL κ lam) : (φ.mapHom h).IsInL κ lam := by
  induction φ with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih hφ
  | conj _ _ ih => exact ⟨hφ.1, fun i ↦ ih i (hφ.2 i)⟩
  | disj _ _ ih => exact ⟨hφ.1, fun i ↦ ih i (hφ.2 i)⟩
  | all _ _ ih => exact ⟨hφ.1, ih hφ.2⟩
  | ex _ _ ih => exact ⟨hφ.1, ih hφ.2⟩

/-- Signature morphisms preserve membership in $\mathrm{L}_{\infty\omega}$. -/
theorem IsInLInfOmega.mapHom (h : L.Hom L') {V : Type u} {φ : InfFormula L V}
    (hφ : φ.IsInLInfOmega) : (φ.mapHom h).IsInLInfOmega := by
  induction φ with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih hφ
  | conj _ _ ih => exact fun i ↦ ih i (hφ i)
  | disj _ _ ih => exact fun i ↦ ih i (hφ i)
  | all _ _ ih => exact ⟨hφ.1, ih hφ.2⟩
  | ex _ _ ih => exact ⟨hφ.1, ih hφ.2⟩

/-- Substitution preserves `IsAtomic`. -/
theorem IsAtomic.subst {V W : Type u} (σ : V → InfTerm L W) {φ : InfFormula L V}
    (h : φ.IsAtomic) : (φ.subst σ).IsAtomic := by
  cases φ <;> simp_all

end InfFormula

end InfinitaryLogic
