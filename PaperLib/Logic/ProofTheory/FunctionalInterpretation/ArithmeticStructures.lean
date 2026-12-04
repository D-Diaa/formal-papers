module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformInterpretation

/-!
# Language, Full Model, Realizable Substructures, and Star Majorizability for $\mathbf{HA}^\omega$

This module develops the arithmetical type-theoretic and semantic foundations for Heyting
arithmetic in all finite types ($\mathbf{HA}^\omega$), Gödel's theory $\mathbf{T}$, and Bezem's
strong majorizability extended to star types:

- `FunctionalInterpretation.ArithGround`, `FunctionalInterpretation.ArithType`,
  `FunctionalInterpretation.PureArithType`, `FunctionalInterpretation.FiniteType.toArith`, and
  `FunctionalInterpretation.PureArithType.toArith`: the two-sorted ground sorts $\mathbb{N}$ and
  $\mathbb{B}$ of $\mathbf{HA}^\omega$ and the embedding of pure arithmetical finite types over
  $\mathbb{N}$.
- `FunctionalInterpretation.ArithConst`, `FunctionalInterpretation.arithLang`, and
  `FunctionalInterpretation.HAOmegaAxioms`: the multi-sorted finite-type language
  $\mathcal{L}_{\mathbf{HA}^\omega}$ with constants `zero`, `succ`, `recConst`, `boolZero`,
  `boolOne`, and `condConst`, together with the Peano, recursor, Boolean, conditional, and
  induction axioms of $\mathbf{HA}^\omega$.
- `FunctionalInterpretation.fullArithStructure`: the full set-theoretic applicative structure
  $\mathcal{S}^\omega$ over $\mathbb{N}$ and $\mathrm{Bool}$.
- `FunctionalInterpretation.IsModelOfGodelT`,
  `FunctionalInterpretation.realizableSubstructure`,
  `FunctionalInterpretation.realizableSubstructure_app`,
  `FunctionalInterpretation.realizableSubstructure_const`,
  `FunctionalInterpretation.realizableSubstructure_combK`,
  `FunctionalInterpretation.realizableSubstructure_combS`,
  `FunctionalInterpretation.realizableSubstructure_modelOfGodelT`, and
  `FunctionalInterpretation.realizableSubstructure_nat_eq_univ`: closure of the realizable
  substructure $\mathcal{T}_\sigma \subseteq \mathcal{S}_\sigma$ under application and the
  constants of Gödel's $\mathbf{T}$ for any type-informative base interpretation of
  $\mathbf{HA}^\omega$.
- `FunctionalInterpretation.StarStrongMaj`, `FunctionalInterpretation.StarStrongMaj.self_right`,
  `FunctionalInterpretation.StarStrongMaj.trans`, `FunctionalInterpretation.IsStarMonotone`,
  `FunctionalInterpretation.isStarMonotone_star_iff`,
  `FunctionalInterpretation.IsStarMonotone.app`, and
  `FunctionalInterpretation.star_operations_monotone`: Bezem's strong majorizability relation
  $x \le^*_\sigma y$ extended to arithmetical star types and star-monotonicity of the star
  operations $\mathfrak{s}_\sigma$, $\cup_\sigma$, and $\bigcup_{\sigma,\tau}$, the maximum
  functional $\mathrm{m}$, and the arithmetical combinators.

## Main declarations

- `FunctionalInterpretation.ArithGround`, `FunctionalInterpretation.ArithType`,
  `FunctionalInterpretation.PureArithType`, `FunctionalInterpretation.FiniteType.toArith`,
  `FunctionalInterpretation.PureArithType.toArith`,
  `FunctionalInterpretation.PureArithType.toArith_injective`.
- `FunctionalInterpretation.ArithConst`, `FunctionalInterpretation.arithLang`,
  `FunctionalInterpretation.HAOmegaAxioms`.
- `FunctionalInterpretation.arithGroundCarrier`, `FunctionalInterpretation.arithGroundDefault`,
  `FunctionalInterpretation.arithConstVal`, `FunctionalInterpretation.fullArithStructure`,
  `FunctionalInterpretation.pureArith_carrier_eq`.
- `FunctionalInterpretation.NonemptyFinSet.mem_natMax`.
- `FunctionalInterpretation.IsModelOfGodelT`, `FunctionalInterpretation.realizableSubstructure`,
  `FunctionalInterpretation.mem_realizableSubstructure_iff`,
  `FunctionalInterpretation.realizableSubstructure_app`,
  `FunctionalInterpretation.realizableSubstructure_const`,
  `FunctionalInterpretation.realizableSubstructure_combK`,
  `FunctionalInterpretation.realizableSubstructure_combS`,
  `FunctionalInterpretation.realizableSubstructure_zero`,
  `FunctionalInterpretation.realizableSubstructure_succ`,
  `FunctionalInterpretation.realizableSubstructure_rec`,
  `FunctionalInterpretation.realizableSubstructure_modelOfGodelT`,
  `FunctionalInterpretation.realizableSubstructure_nat_eq_univ`.
- `FunctionalInterpretation.starNatCarrier`, `FunctionalInterpretation.StarStrongMaj`,
  `FunctionalInterpretation.StarStrongMaj.self_right`,
  `FunctionalInterpretation.StarStrongMaj.trans`, `FunctionalInterpretation.IsStarMonotone`,
  `FunctionalInterpretation.isStarMonotone_arrow_iff`,
  `FunctionalInterpretation.isStarMonotone_star_iff`,
  `FunctionalInterpretation.IsStarMonotone.app`,
  `FunctionalInterpretation.isStarMonotone_singleton`,
  `FunctionalInterpretation.isStarMonotone_union`,
  `FunctionalInterpretation.isStarMonotone_biUnion`,
  `FunctionalInterpretation.isStarMonotone_natMax`,
  `FunctionalInterpretation.isStarMonotone_zero`,
  `FunctionalInterpretation.isStarMonotone_succ`,
  `FunctionalInterpretation.isStarMonotone_combK`,
  `FunctionalInterpretation.isStarMonotone_combS`,
  `FunctionalInterpretation.isStarMonotone_natRec_at`,
  `FunctionalInterpretation.star_operations_monotone`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe a b c

/-! ### Ground sorts, finite types, and language of $\mathbf{HA}^\omega$ -/

/-- Ground sorts of Heyting arithmetic in all finite types $\mathbf{HA}^\omega$:
natural numbers $\mathbb{N}$ and Booleans $\mathbb{B}$. -/
inductive ArithGround : Type
  /-- The ground sort $\mathbb{N}$ of natural numbers. -/
  | nat : ArithGround
  /-- The ground sort $\mathbb{B}$ of Booleans. -/
  | bool : ArithGround
  deriving Repr, DecidableEq

/-- Finite types generated from the ground sorts $\mathbb{N}$ and $\mathbb{B}$ of
$\mathbf{HA}^\omega$. -/
abbrev ArithType : Type := FiniteType ArithGround

/-- Pure arithmetical finite types generated from the single ground sort $\mathbb{N}$. -/
abbrev PureArithType : Type := FiniteType Unit

/-- Embed a pure arithmetical finite type into the two-sorted finite types of
$\mathbf{HA}^\omega$. -/
@[reducible]
def FiniteType.toArith : PureArithType → ArithType
  | .ground _ => .ground .nat
  | .arrow σ τ => .arrow σ.toArith τ.toArith

/-- Alias for `FiniteType.toArith`. -/
abbrev PureArithType.toArith : PureArithType → ArithType := FiniteType.toArith

lemma PureArithType.toArith_ground (u : Unit) :
    (FiniteType.ground u : PureArithType).toArith = .ground .nat := rfl

lemma PureArithType.toArith_arrow (σ τ : PureArithType) :
    (FiniteType.arrow σ τ : PureArithType).toArith = .arrow σ.toArith τ.toArith := rfl

/-- The embedding `PureArithType.toArith` is injective. -/
theorem PureArithType.toArith_injective : Function.Injective PureArithType.toArith := by
  intro σ τ h
  induction σ generalizing τ with
  | ground u =>
    cases u
    cases τ with
    | ground v => cases v; rfl
    | arrow _ _ => cases h
  | arrow σ₁ σ₂ ih₁ ih₂ =>
    cases τ with
    | ground _ => cases h
    | arrow τ₁ τ₂ =>
      injection h with h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]

/-- Typed constant symbols of $\mathbf{HA}^\omega$: zero, successor, primitive recursors
$\mathrm{Rec}_\sigma$, Boolean constants $0_{\mathbb{B}}$ and $1_{\mathbb{B}}$, and conditional
constants $\mathrm{Cond}_\sigma$. -/
inductive ArithConst : ArithType → Type
  /-- Arithmetical zero $0 : \mathbb{N}$. -/
  | zero : ArithConst (.ground .nat)
  /-- Arithmetical successor $\mathrm{Succ} : \mathbb{N} \to \mathbb{N}$. -/
  | succ : ArithConst (.arrow (.ground .nat) (.ground .nat))
  /-- Primitive recursor $\mathrm{Rec}_\sigma :
  \mathbb{N} \to \sigma \to (\mathbb{N} \to \sigma \to \sigma) \to \sigma$. -/
  | recConst (σ : ArithType) :
      ArithConst (.arrow (.ground .nat) (.arrow σ (.arrow (.arrow (.ground .nat) (.arrow σ σ)) σ)))
  /-- Boolean constant $0_{\mathbb{B}} : \mathbb{B}$ (representing truth). -/
  | boolZero : ArithConst (.ground .bool)
  /-- Boolean constant $1_{\mathbb{B}} : \mathbb{B}$ (representing falsity). -/
  | boolOne : ArithConst (.ground .bool)
  /-- Conditional constant $\mathrm{Cond}_\sigma : \mathbb{B} \to \sigma \to \sigma \to \sigma$. -/
  | condConst (σ : ArithType) :
      ArithConst (.arrow (.ground .bool) (.arrow σ (.arrow σ σ)))

/-- The multi-sorted finite-type language $\mathcal{L}_{\mathbf{HA}^\omega}$ of Heyting arithmetic
in all finite types, having ground sorts $\mathbb{N}$ and $\mathbb{B}$, the constants of
`ArithConst`, and no primitive relation symbols beyond logical equality. -/
@[reducible]
def arithLang : FiniteTypeLang.{0, 0, 0} where
  Ground := ArithGround
  Const := ArithConst
  Rel := Empty
  relArity e := e.elim

namespace ArithTerm

variable {Γ : List ArithType}

/-- Arithmetical zero term $0$ in context `Γ`. -/
def zero : SrcTerm arithLang Γ (.ground .nat) := .const .zero

/-- Arithmetical successor application $\mathrm{Succ}(n)$ in context `Γ`. -/
def succ (n : SrcTerm arithLang Γ (.ground .nat)) : SrcTerm arithLang Γ (.ground .nat) :=
  .app (.const .succ) n

/-- Primitive recursor application $\mathrm{Rec}_\sigma(n, w, f)$ in context `Γ`. -/
def recApp (σ : ArithType) (n : SrcTerm arithLang Γ (.ground .nat))
    (w : SrcTerm arithLang Γ σ)
    (f : SrcTerm arithLang Γ (.arrow (.ground .nat) (.arrow σ σ))) :
    SrcTerm arithLang Γ σ :=
  .app (.app (.app (.const (.recConst σ)) n) w) f

/-- Boolean constant term $0_{\mathbb{B}}$ in context `Γ`. -/
def boolZero : SrcTerm arithLang Γ (.ground .bool) := .const .boolZero

/-- Boolean constant term $1_{\mathbb{B}}$ in context `Γ`. -/
def boolOne : SrcTerm arithLang Γ (.ground .bool) := .const .boolOne

/-- Conditional application $\mathrm{Cond}_\sigma(b, x, y)$ in context `Γ`. -/
def condApp (σ : ArithType) (b : SrcTerm arithLang Γ (.ground .bool))
    (x y : SrcTerm arithLang Γ σ) : SrcTerm arithLang Γ σ :=
  .app (.app (.app (.const (.condConst σ)) b) x) y

end ArithTerm

/-- Non-logical axioms of Heyting arithmetic in all finite types $\mathbf{HA}^\omega$:
Peano axioms for `zero` and `succ`, defining equations for $\mathrm{Rec}_\sigma$, Boolean axioms
$(D_{\mathbb{B}})$ and $(E_{\mathbb{B}})$, defining equations for $\mathrm{Cond}_\sigma$, and
the induction schema over $\mathbb{N}$ for all formulas of $\mathcal{L}_{\mathbf{HA}^\omega}$. -/
inductive HAOmegaAxioms : {Δ : List ArithType} → SrcFormula arithLang Δ → Prop
  /-- Zero is not a successor:
  $\forall n^{\mathbb{N}}, \neg(\mathrm{Succ}(n) \equiv_{\mathbb{N}} 0)$. -/
  | zero_not_succ :
      HAOmegaAxioms (Δ := [])
        (.all (.ground .nat) ((SrcFormula.eq (ArithTerm.succ (.var .here)) ArithTerm.zero).neg))
  /-- Successor is injective:
  $\forall m^{\mathbb{N}} \forall n^{\mathbb{N}},
  (\mathrm{Succ}(m) \equiv_{\mathbb{N}} \mathrm{Succ}(n) \to m \equiv_{\mathbb{N}} n)$. -/
  | succ_inj :
      HAOmegaAxioms (Δ := [])
        (.all (.ground .nat) (.all (.ground .nat)
          (.imp (.eq (ArithTerm.succ (.var (.there .here))) (ArithTerm.succ (.var .here)))
            (.eq (.var (.there .here)) (.var .here)))))
  /-- Recursor base equation:
  $\forall w^\sigma \forall f^{\mathbb{N} \to \sigma \to \sigma},
  \mathrm{Rec}_\sigma(0, w, f) \equiv_\sigma w$. -/
  | rec_zero (σ : ArithType) :
      HAOmegaAxioms (Δ := [])
        (.all σ (.all (.arrow (.ground .nat) (.arrow σ σ))
          (.eq (ArithTerm.recApp σ ArithTerm.zero (.var (.there .here)) (.var .here))
            (.var (.there .here)))))
  /-- Recursor successor equation:
  $\forall n^{\mathbb{N}} \forall w^\sigma \forall f^{\mathbb{N} \to \sigma \to \sigma},
  \mathrm{Rec}_\sigma(\mathrm{Succ}(n), w, f) \equiv_\sigma f\, n\, (\mathrm{Rec}_\sigma(n, w,
    f))$. -/
  | rec_succ (σ : ArithType) :
      HAOmegaAxioms (Δ := [])
        (.all (.ground .nat) (.all σ (.all (.arrow (.ground .nat) (.arrow σ σ))
          (.eq
            (ArithTerm.recApp σ (ArithTerm.succ (.var (.there (.there .here))))
              (.var (.there .here)) (.var .here))
            (.app (.app (.var .here) (.var (.there (.there .here))))
              (ArithTerm.recApp σ (.var (.there (.there .here)))
                (.var (.there .here)) (.var .here)))))))
  /-- Boolean distinctness axiom $(D_{\mathbb{B}})$:
  $\neg(0_{\mathbb{B}} \equiv_{\mathbb{B}} 1_{\mathbb{B}})$. -/
  | bool_distinct :
      HAOmegaAxioms (Δ := [])
        ((SrcFormula.eq ArithTerm.boolZero ArithTerm.boolOne).neg)
  /-- Boolean induction / case axiom $(E_{\mathbb{B}})$:
  $D(0_{\mathbb{B}}) \land D(1_{\mathbb{B}}) \to \forall i^{\mathbb{B}}\, D(i)$. -/
  | bool_cases {Δ : List ArithType} (D : SrcFormula arithLang (.ground .bool :: Δ)) :
      HAOmegaAxioms (Δ := Δ)
        ((SrcFormula.and (D.subst0 ArithTerm.boolZero) (D.subst0 ArithTerm.boolOne)).imp
          (.all (.ground .bool) D))
  /-- Conditional true equation:
  $\forall x^\sigma \forall y^\sigma, \mathrm{Cond}_\sigma(0_{\mathbb{B}}, x,
    y) \equiv_\sigma x$. -/
  | cond_zero (σ : ArithType) :
      HAOmegaAxioms (Δ := [])
        (.all σ (.all σ
          (.eq (ArithTerm.condApp σ ArithTerm.boolZero (.var (.there .here)) (.var .here))
            (.var (.there .here)))))
  /-- Conditional false equation:
  $\forall x^\sigma \forall y^\sigma, \mathrm{Cond}_\sigma(1_{\mathbb{B}}, x,
    y) \equiv_\sigma y$. -/
  | cond_one (σ : ArithType) :
      HAOmegaAxioms (Δ := [])
        (.all σ (.all σ
          (.eq (ArithTerm.condApp σ ArithTerm.boolOne (.var (.there .here)) (.var .here))
            (.var .here))))
  /-- Mathematical induction schema over $\mathbb{N}$:
  $A(0) \land \forall n^{\mathbb{N}} (A(n) \to A(\mathrm{Succ}(n))) \to \forall n^{\mathbb{N}}\,
    A(n)$. -/
  | nat_ind {Δ : List ArithType} (A : SrcFormula arithLang (.ground .nat :: Δ)) :
      HAOmegaAxioms (Δ := Δ)
        ((SrcFormula.and (A.subst0 ArithTerm.zero)
          (.all (.ground .nat)
            (.imp A
              (A.subst (L := arithLang) (Γ := .ground .nat :: Δ) (Δ := .ground .nat :: Δ)
                (fun {_} v ↦ match v with
                  | .here => ArithTerm.succ (.var .here)
                  | .there w => .var (.there w)))))).imp
          (.all (.ground .nat) A))

/-! ### Full set-theoretic structure $\mathcal{S}^\omega$ and models of Gödel's $\mathbf{T}$ -/

/-- Standard ground carriers $\mathcal{S}_{\mathbb{N}} = \mathbb{N}$ and
$\mathcal{S}_{\mathbb{B}} = \mathrm{Bool}$. -/
@[reducible]
def arithGroundCarrier : ArithGround → Type
  | .nat => ℕ
  | .bool => Bool

/-- Distinguished ground inhabitants $0 : \mathbb{N}$ and `true : Bool` ($0_{\mathbb{B}}$). -/
def arithGroundDefault : (X : ArithGround) → arithGroundCarrier X
  | .nat => (0 : ℕ)
  | .bool => true

/-- Standard set-theoretic interpretation of the constants of $\mathbf{HA}^\omega$. -/
def arithConstVal : {σ : ArithType} → ArithConst σ → σ.eval arithGroundCarrier
  | _, .zero => (0 : ℕ)
  | _, .succ => Nat.succ
  | _, .recConst σ =>
      fun (n : ℕ) (w : σ.eval arithGroundCarrier)
        (f : ℕ → σ.eval arithGroundCarrier → σ.eval arithGroundCarrier) ↦
        Nat.rec (motive := fun _ ↦ σ.eval arithGroundCarrier) w f n
  | _, .boolZero => true
  | _, .boolOne => false
  | _, .condConst _ => fun (b : Bool) x y ↦ if b then x else y

/-- The full set-theoretic applicative structure $\mathcal{S}^\omega$ for
$\mathcal{L}_{\mathbf{HA}^\omega}$. -/
@[reducible]
def fullArithStructure : TypeStructure.{0, 0, 0, 0} arithLang :=
  TypeStructure.full arithLang arithGroundCarrier arithGroundDefault arithConstVal

lemma fullArithStructure_carrier_nat :
    fullArithStructure.carrier (.ground .nat) = ℕ := rfl

lemma fullArithStructure_carrier_bool :
    fullArithStructure.carrier (.ground .bool) = Bool := rfl

@[simp]
lemma fullArithStructure_carrier_arrow (σ τ : ArithType) :
    fullArithStructure.carrier (.arrow σ τ) =
      (fullArithStructure.carrier σ → fullArithStructure.carrier τ) := rfl

lemma fullArithStructure_constVal_zero :
    fullArithStructure.constVal .zero = (0 : ℕ) := rfl

lemma fullArithStructure_constVal_succ :
    fullArithStructure.constVal .succ = Nat.succ := rfl

lemma fullArithStructure_constVal_recConst (σ : ArithType) :
    fullArithStructure.constVal (.recConst σ) =
      fun (n : ℕ) (w : fullArithStructure.carrier σ)
        (f : ℕ → fullArithStructure.carrier σ → fullArithStructure.carrier σ) ↦
        Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ) w f n := rfl

lemma fullArithStructure_constVal_boolZero :
    fullArithStructure.constVal .boolZero = true := rfl

lemma fullArithStructure_constVal_boolOne :
    fullArithStructure.constVal .boolOne = false := rfl

lemma fullArithStructure_constVal_condConst (σ : ArithType) :
    fullArithStructure.constVal (.condConst σ) =
      fun (b : Bool) (x y : fullArithStructure.carrier σ) ↦ if b then x else y := rfl

/-- At every pure arithmetical finite type `σ`, the carrier of `fullArithStructure` at `σ.toArith`
coincides definitionally with `σ.eval (fun _ : Unit ↦ ℕ)`. -/
lemma pureArith_carrier_eq (σ : PureArithType) :
    fullArithStructure.carrier σ.toArith = σ.eval (fun _ : Unit ↦ ℕ) := by
  induction σ with
  | ground u => cases u; rfl
  | arrow σ τ ihσ ihτ =>
    change (fullArithStructure.carrier σ.toArith → fullArithStructure.carrier τ.toArith) =
      (σ.eval (fun _ : Unit ↦ ℕ) → τ.eval (fun _ : Unit ↦ ℕ))
    rw [ihσ, ihτ]

/-- Membership of the maximum functional `NonemptyFinSet.natMax` in its input set. -/
theorem NonemptyFinSet.mem_natMax (s : NonemptyFinSet ℕ) : s.natMax ∈ s :=
  s.natMax_mem

/-- Predicate characterizing sub-structures `T` of the pure arithmetical part of
$\mathcal{S}^\omega$ that form an applicative model of Gödel's theory $\mathbf{T}$, i.e., are
closed under application and contain the combinators $K$ and $S$, $0$, $\mathrm{Succ}$, and the
recursors $\mathrm{Rec}_\sigma$ at all pure arithmetical types. -/
structure IsModelOfGodelT
    (T : (σ : PureArithType) → Set (fullArithStructure.carrier σ.toArith)) : Prop where
  /-- Closure under function application. -/
  app_mem : ∀ {ρ σ : PureArithType}
    {f : fullArithStructure.carrier ρ.toArith → fullArithStructure.carrier σ.toArith}
    {x : fullArithStructure.carrier ρ.toArith},
    (f : fullArithStructure.carrier (FiniteType.arrow ρ σ).toArith) ∈ T (.arrow ρ σ) →
      x ∈ T ρ → f x ∈ T σ
  /-- Containment of the $K$-combinator at every pure arithmetical type. -/
  combK_mem : ∀ (ρ σ : PureArithType),
    ((fun (x : fullArithStructure.carrier ρ.toArith)
      (_ : fullArithStructure.carrier σ.toArith) ↦ x) :
      fullArithStructure.carrier (FiniteType.arrow ρ (.arrow σ ρ)).toArith) ∈
      T (.arrow ρ (.arrow σ ρ))
  /-- Containment of the $S$-combinator at every pure arithmetical type. -/
  combS_mem : ∀ (ρ σ γ : PureArithType),
    ((fun (f : fullArithStructure.carrier γ.toArith →
        fullArithStructure.carrier σ.toArith → fullArithStructure.carrier ρ.toArith)
      (g : fullArithStructure.carrier γ.toArith → fullArithStructure.carrier σ.toArith)
      (x : fullArithStructure.carrier γ.toArith) ↦ f x (g x)) :
      fullArithStructure.carrier
        (FiniteType.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ))).toArith) ∈
      T (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
  /-- Containment of $0 \in \mathcal{T}_{\mathbb{N}}$. -/
  zero_mem : ((0 : ℕ) : fullArithStructure.carrier (FiniteType.ground ()).toArith) ∈
    T (.ground ())
  /-- Containment of $\mathrm{Succ} \in \mathcal{T}_{\mathbb{N} \to \mathbb{N}}$. -/
  succ_mem :
    (Nat.succ : fullArithStructure.carrier (FiniteType.arrow (.ground ()) (.ground ())).toArith) ∈
      T (.arrow (.ground ()) (.ground ()))
  /-- Containment of the primitive recursor $\mathrm{Rec}_\sigma$ at every pure arithmetical
  type $\sigma$. -/
  rec_mem : ∀ (σ : PureArithType),
    ((fun (n : ℕ) (w : fullArithStructure.carrier σ.toArith)
      (f : ℕ → fullArithStructure.carrier σ.toArith → fullArithStructure.carrier σ.toArith) ↦
      Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ.toArith) w f n) :
      fullArithStructure.carrier
        (FiniteType.arrow (.ground ())
          (.arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ))).toArith) ∈
      T (.arrow (.ground ()) (.arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ)))

/-- The realizable substructure
$\mathcal{T}_\sigma := \{ x \in \mathcal{S}_\sigma : \exists \boldsymbol{a} \in D\,
\forall \boldsymbol{b} \in D\, \langle \mathcal{I}_\sigma(x)
\rangle^{\boldsymbol{a}}_{\boldsymbol{b}} \}$
induced by a base interpretation `B` of $\mathbf{HA}^\omega$ in `(I, D)`. -/
def realizableSubstructure {W : Type a} {G : W → Type b}
    (B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (σ : PureArithType) : Set (fullArithStructure.carrier σ.toArith) :=
  { x : fullArithStructure.carrier σ.toArith |
    ∃ a : TupleVal G (B.typePosTypes σ.toArith),
      D.tupleMem a ∧ ∀ b : TupleVal G (B.typeNegTypes σ.toArith),
        D.tupleMem b → B.typeRel σ.toArith x a b }

/-- Characterization of membership in `realizableSubstructure`. -/
@[simp]
theorem mem_realizableSubstructure_iff {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {σ : PureArithType} {x : fullArithStructure.carrier σ.toArith} :
    x ∈ realizableSubstructure B I D σ ↔
      ∃ a : TupleVal G (B.typePosTypes σ.toArith),
        D.tupleMem a ∧ ∀ b : TupleVal G (B.typeNegTypes σ.toArith),
          D.tupleMem b → B.typeRel σ.toArith x a b :=
  Iff.rfl

private theorem appClosure_witness_step {W : Type a} {G : W → Type b}
    (B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I)
    (ρ σ : PureArithType)
    (ht : B.IsUInterpretable I D (BaseInterp.appClosureSentence arithLang ρ.toArith σ.toArith))
    (a : TupleVal G (B.typePosTypes ρ.toArith))
    (c : TupleVal G (B.typePosTypes (.arrow ρ.toArith σ.toArith)))
    (haD : D.tupleMem a) (hcD : D.tupleMem c)
    (x : fullArithStructure.carrier ρ.toArith)
    (f : fullArithStructure.carrier ρ.toArith → fullArithStructure.carrier σ.toArith)
    (ha : ∀ b : TupleVal G (B.typeNegTypes ρ.toArith),
      D.tupleMem b → B.typeRel ρ.toArith x a b)
    (hc : ∀ d : TupleVal G (B.typeNegTypes (.arrow ρ.toArith σ.toArith)),
      D.tupleMem d → B.typeRel (.arrow ρ.toArith σ.toArith) f c d) :
    ∃ a' : TupleVal G (B.typePosTypes σ.toArith),
      D.tupleMem a' ∧ ∀ v : TupleVal G (B.typeNegTypes σ.toArith),
        D.tupleMem v → B.typeRel σ.toArith (f x) a' v := by
  obtain ⟨t, ht⟩ := ht
  have hpos : B.posTypesF (BaseInterp.appClosureSentence arithLang ρ.toArith σ.toArith) =
      funTuple (B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith))
        (B.typePosTypes σ.toArith) ++
        (funTuple
          ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
            B.typeNegTypes σ.toArith)
          (starTuple (B.typeNegTypes ρ.toArith)) ++
        funTuple
          ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
            B.typeNegTypes σ.toArith)
          (starTuple (B.typeNegTypes (.arrow ρ.toArith σ.toArith)))) := by
    simp only [BaseInterp.appClosureSentence_def, BaseInterp.posTypesF_all,
      BaseInterp.posTypesF_imp, BaseInterp.posTypesF_and, BaseInterp.negTypesF_and,
      SrcFormula.typePred_def, BaseInterp.typePosTypes_def, BaseInterp.typeNegTypes_def,
      starTuple_append, funTuple_append_right]
    rfl
  have hneg : B.negTypesF (BaseInterp.appClosureSentence arithLang ρ.toArith σ.toArith) =
      (B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
        B.typeNegTypes σ.toArith := by
    simp only [BaseInterp.appClosureSentence_def, BaseInterp.negTypesF_all,
      BaseInterp.negTypesF_imp, BaseInterp.posTypesF_and, SrcFormula.typePred_def,
      BaseInterp.typePosTypes_def, BaseInterp.typeNegTypes_def]
    rfl
  have hgen :
      ∀ (posL negL : List (StarType W))
        (hp : posL =
          funTuple (B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith))
            (B.typePosTypes σ.toArith) ++
            (funTuple
              ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
                B.typeNegTypes σ.toArith)
              (starTuple (B.typeNegTypes ρ.toArith)) ++
            funTuple
              ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
                B.typeNegTypes σ.toArith)
              (starTuple (B.typeNegTypes (.arrow ρ.toArith σ.toArith)))))
        (hn : negL =
          (B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
            B.typeNegTypes σ.toArith)
        (te : TupleVal G posL),
        D.tupleMem te →
        (∀ q : TupleVal G negL, D.tupleMem q →
          (∀ b : TupleVal G (B.typeNegTypes ρ.toArith),
            TupleVal.mem b
              (TupleVal.applyTuple
                (TupleVal.splitLeft (TupleVal.splitRight (cast (congrArg (TupleVal G) hp) te)))
                (cast (congrArg (TupleVal G) hn) q)) →
            B.typeRel ρ.toArith x
              (TupleVal.splitLeft
                (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn) q)))
              b) →
          (∀ d : TupleVal G (B.typeNegTypes (.arrow ρ.toArith σ.toArith)),
            TupleVal.mem d
              (TupleVal.applyTuple
                (TupleVal.splitRight (TupleVal.splitRight (cast (congrArg (TupleVal G) hp) te)))
                (cast (congrArg (TupleVal G) hn) q)) →
            B.typeRel (.arrow ρ.toArith σ.toArith) f
              (TupleVal.splitRight
                (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn) q)))
              d) →
          B.typeRel σ.toArith (f x)
            (TupleVal.applyTuple (TupleVal.splitLeft (cast (congrArg (TupleVal G) hp) te))
              (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn) q)))
            (TupleVal.splitRight (cast (congrArg (TupleVal G) hn) q))) →
        ∃ a' : TupleVal G (B.typePosTypes σ.toArith),
          D.tupleMem a' ∧ ∀ v : TupleVal G (B.typeNegTypes σ.toArith),
            D.tupleMem v → B.typeRel σ.toArith (f x) a' v := by
    intro posL negL hp hn te hteD hte
    subst hp hn
    let p := TupleVal.splitLeft te
    let teR := TupleVal.splitRight te
    let q := TupleVal.splitLeft teR
    let r := TupleVal.splitRight teR
    have hpD : D.tupleMem p := WitDomain.tupleMem_splitLeft hteD
    have hqrD : D.tupleMem teR := WitDomain.tupleMem_splitRight hteD
    have hqD : D.tupleMem q := WitDomain.tupleMem_splitLeft hqrD
    have hrD : D.tupleMem r := WitDomain.tupleMem_splitRight hqrD
    have hacD : D.tupleMem (TupleVal.append a c) :=
      (D.tupleMem_append a c).mpr ⟨haD, hcD⟩
    refine ⟨TupleVal.applyTuple p (TupleVal.append a c),
      WitDomain.tupleMem_applyTuple hpD hacD, fun v hvD ↦ ?_⟩
    have hacvD : D.tupleMem (TupleVal.append (TupleVal.append a c) v) :=
      (D.tupleMem_append (TupleVal.append a c) v).mpr ⟨hacD, hvD⟩
    have hstep := hte (TupleVal.append (TupleVal.append a c) v) hacvD
    simp only [cast_eq] at hstep
    have h1 : TupleVal.splitLeft (TupleVal.append (TupleVal.append a c) v) =
        TupleVal.append a c :=
      TupleVal.splitLeft_append (TupleVal.append a c) v
    have h2 : TupleVal.splitRight (TupleVal.append (TupleVal.append a c) v) = v :=
      TupleVal.splitRight_append (TupleVal.append a c) v
    have h3 : TupleVal.splitLeft (TupleVal.append a c) = a := TupleVal.splitLeft_append a c
    have h4 : TupleVal.splitRight (TupleVal.append a c) = c := TupleVal.splitRight_append a c
    rw [h1, h2, h3, h4] at hstep
    refine hstep (fun b hb ↦ ha b ?_) (fun d hd ↦ hc d ?_)
    · exact D.tupleMem_of_mem (WitDomain.tupleMem_applyTuple hqD hacvD) hb
    · exact D.tupleMem_of_mem (WitDomain.tupleMem_applyTuple hrD hacvD) hd
  refine hgen _ _ hpos hneg (t.eval I) (D.tupleMem_closedEval t) fun q hqD ↦ ?_
  have hstep := ht PUnit.unit q hqD
  have hq_cast : ∀ (negL : List (StarType W))
      (hn : B.negTypesF (BaseInterp.appClosureSentence arithLang ρ.toArith σ.toArith) = negL)
      (u : TupleVal G negL), D.tupleMem u →
      (∀ b : TupleVal G (B.typeNegTypes ρ.toArith),
        TupleVal.mem b
          (TupleVal.applyTuple
            (TupleVal.splitLeft (TupleVal.splitRight
              (cast (congrArg (TupleVal G) hpos) (t.eval I))))
            (cast (congrArg (TupleVal G) hn.symm) u)) →
        B.typeRel ρ.toArith x
          (TupleVal.splitLeft (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn.symm) u)))
          b) →
      (∀ d : TupleVal G (B.typeNegTypes (.arrow ρ.toArith σ.toArith)),
        TupleVal.mem d
          (TupleVal.applyTuple
            (TupleVal.splitRight (TupleVal.splitRight
              (cast (congrArg (TupleVal G) hpos) (t.eval I))))
            (cast (congrArg (TupleVal G) hn.symm) u)) →
        B.typeRel (.arrow ρ.toArith σ.toArith) f
          (TupleVal.splitRight (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn.symm) u)))
          d) →
      B.typeRel σ.toArith (f x)
        (TupleVal.applyTuple (TupleVal.splitLeft (cast (congrArg (TupleVal G) hpos) (t.eval I)))
          (TupleVal.splitLeft (cast (congrArg (TupleVal G) hn.symm) u)))
        (TupleVal.splitRight (cast (congrArg (TupleVal G) hn.symm) u)) := by
    intro negL hn u hu
    subst hn
    have hstep_app := ht PUnit.unit u hu x f
    have hL_eq :
        TupleVal.splitLeft (cast (congrArg (TupleVal G) hpos) (t.eval I)) =
          TupleVal.splitLeft (t.eval I) := by
      have hgenL : ∀ {A R₁ R₂ : List (StarType W)} (h : R₁ = R₂) (w : TupleVal G (A ++ R₁)),
          TupleVal.splitLeft (cast (congrArg (TupleVal G) (congrArg (A ++ ·) h)) w) =
            TupleVal.splitLeft w := by
        intro A R₁ R₂ h w; subst h; rfl
      have hR : funTuple
            ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
              B.typeNegTypes σ.toArith)
            (starTuple (B.typeNegTypes ρ.toArith ++
              B.typeNegTypes (.arrow ρ.toArith σ.toArith))) =
          funTuple
            ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
              B.typeNegTypes σ.toArith)
            (starTuple (B.typeNegTypes ρ.toArith)) ++
          funTuple
            ((B.typePosTypes ρ.toArith ++ B.typePosTypes (.arrow ρ.toArith σ.toArith)) ++
              B.typeNegTypes σ.toArith)
            (starTuple (B.typeNegTypes (.arrow ρ.toArith σ.toArith))) := by
        rw [starTuple_append, funTuple_append_right]
      exact hgenL hR (t.eval I)
    have hR_eq :
        ∀ (pb : TupleVal G (B.typeNegTypes ρ.toArith ++
            B.typeNegTypes (.arrow ρ.toArith σ.toArith))),
          TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight (t.eval I)) u) ↔
            TupleVal.mem (TupleVal.splitLeft pb)
              (TupleVal.applyTuple
                (TupleVal.splitLeft (TupleVal.splitRight
                  (cast (congrArg (TupleVal G) hpos) (t.eval I)))) u) ∧
            TupleVal.mem (TupleVal.splitRight pb)
              (TupleVal.applyTuple
                (TupleVal.splitRight (TupleVal.splitRight
                  (cast (congrArg (TupleVal G) hpos) (t.eval I)))) u) := by
      intro pb
      have hgenR : ∀ {A X αs βs : List (StarType W)}
          (hR : funTuple X (starTuple (αs ++ βs)) =
            funTuple X (starTuple αs) ++ funTuple X (starTuple βs))
          (w : TupleVal G (A ++ funTuple X (starTuple (αs ++ βs))))
          (u' : TupleVal G X) (z : TupleVal G (αs ++ βs)),
          TupleVal.mem z (TupleVal.applyTuple (TupleVal.splitRight w) u') ↔
            TupleVal.mem (TupleVal.splitLeft z)
              (TupleVal.applyTuple
                (TupleVal.splitLeft (TupleVal.splitRight
                  (cast (congrArg (TupleVal G) (congrArg (A ++ ·) hR)) w))) u') ∧
            TupleVal.mem (TupleVal.splitRight z)
              (TupleVal.applyTuple
                (TupleVal.splitRight (TupleVal.splitRight
                  (cast (congrArg (TupleVal G) (congrArg (A ++ ·) hR)) w))) u') := by
        intro A X αs βs hR w u' z
        have hstep1 : ∀ {R₁ R₂ : List (StarType W)} (h : R₁ = R₂) (v : TupleVal G (A ++ R₁)),
            TupleVal.splitRight (cast (congrArg (TupleVal G) (congrArg (A ++ ·) h)) v) =
              cast (congrArg (TupleVal G) h) (TupleVal.splitRight v) := by
          intro R₁ R₂ h v; subst h; rfl
        rw [hstep1 hR]
        have hstep2 : ∀ {Y₁ Y₂ : List (StarType W)} (h : Y₁ = Y₂)
            (f : TupleVal G (funTuple X Y₁)),
            TupleVal.applyTuple (cast (congrArg (TupleVal G) (congrArg (funTuple X) h)) f) u' =
              cast (congrArg (TupleVal G) h) (TupleVal.applyTuple f u') := by
          intro Y₁ Y₂ h f; subst h; rfl
        have hstep3 : ∀ (f : TupleVal G (funTuple X (starTuple αs ++ starTuple βs))),
            TupleVal.applyTuple (TupleVal.splitLeft
              (cast (congrArg (TupleVal G) (funTuple_append_right X _ _)) f)) u' =
              TupleVal.splitLeft (TupleVal.applyTuple f u') ∧
            TupleVal.applyTuple (TupleVal.splitRight
              (cast (congrArg (TupleVal G) (funTuple_append_right X _ _)) f)) u' =
              TupleVal.splitRight (TupleVal.applyTuple f u') := by
          intro f
          have hgen_app : ∀ (α' β' : List (StarType W))
              (g : TupleVal G (funTuple X (α' ++ β'))),
              TupleVal.applyTuple g u' =
                TupleVal.append
                  (TupleVal.applyTuple (TupleVal.splitLeft
                    (cast (congrArg (TupleVal G) (funTuple_append_right X α' β')) g)) u')
                  (TupleVal.applyTuple (TupleVal.splitRight
                    (cast (congrArg (TupleVal G) (funTuple_append_right X α' β')) g)) u') := by
            intro α' β'
            induction α' with
            | nil => intro g; rfl
            | cons a as ih =>
              rintro ⟨g₀, gs⟩
              have htail := ih gs
              have hcast_c :
                  cast (congrArg (TupleVal G) (funTuple_append_right X (a :: as) β')) (g₀, gs) =
                    (g₀, cast (congrArg (TupleVal G) (funTuple_append_right X as β')) gs) := by
                have hgen_c : ∀ {S₁ S₂ : List (StarType W)} (h : S₁ = S₂)
                    (s₀ : (arrowList X a).eval G) (ss : TupleVal G S₁),
                    cast (congrArg (TupleVal G) (congrArg (arrowList X a :: ·) h)) (s₀, ss) =
                      (s₀, cast (congrArg (TupleVal G) h) ss) := by
                  intro S₁ S₂ h s₀ ss; subst h; rfl
                exact hgen_c (funTuple_append_right X as β') g₀ gs
              rw [hcast_c]
              exact congrArg (TupleVal.applyArrowList g₀ u', ·) htail
          have hfu := hgen_app (starTuple αs) (starTuple βs) f
          rw [hfu, TupleVal.splitLeft_append, TupleVal.splitRight_append]
          exact ⟨rfl, rfl⟩
        have hcomp :
            cast (congrArg (TupleVal G) hR) (TupleVal.splitRight w) =
            cast (congrArg (TupleVal G) (funTuple_append_right X (starTuple αs) (starTuple βs)))
              (cast (congrArg (TupleVal G) (congrArg (funTuple X) (starTuple_append αs βs)))
                (TupleVal.splitRight w)) := by
          rw [cast_cast]
        rw [hcomp, (hstep3 _).1, (hstep3 _).2, hstep2 (starTuple_append αs βs)]
        have hmem_split : ∀ (α' β' : List (StarType W)) (z' : TupleVal G (α' ++ β'))
            (v : TupleVal G (starTuple (α' ++ β'))),
            TupleVal.mem z' v ↔
              TupleVal.mem (TupleVal.splitLeft z')
                (TupleVal.splitLeft (cast (congrArg (TupleVal G) (starTuple_append α' β')) v)) ∧
              TupleVal.mem (TupleVal.splitRight z')
                (TupleVal.splitRight
                  (cast (congrArg (TupleVal G) (starTuple_append α' β')) v)) := by
          intro α' β'
          induction α' with
          | nil =>
            intro z' v; exact ⟨fun hv ↦ ⟨trivial, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
          | cons a as ih =>
            rintro ⟨z₀, zs⟩ ⟨v₀, vs⟩
            have htail := ih zs vs
            have hcast_cons :
                cast (congrArg (TupleVal G) (starTuple_append (a :: as) β')) (v₀, vs) =
                  (v₀, cast (congrArg (TupleVal G) (starTuple_append as β')) vs) := by
              have hgen_c : ∀ {S₁ S₂ : List (StarType W)} (h : S₁ = S₂)
                  (s₀ : (StarType.star a).eval G) (ss : TupleVal G S₁),
                  cast (congrArg (TupleVal G) (congrArg (.star a :: ·) h)) (s₀, ss) =
                    (s₀, cast (congrArg (TupleVal G) h) ss) := by
                intro S₁ S₂ h s₀ ss; subst h; rfl
              exact hgen_c (starTuple_append as β') v₀ vs
            rw [hcast_cons]
            exact ⟨fun ⟨h0, hs⟩ ↦ ⟨⟨h0, (htail.mp hs).1⟩, (htail.mp hs).2⟩,
              fun ⟨⟨h0, hs1⟩, hs2⟩ ↦ ⟨h0, htail.mpr ⟨hs1, hs2⟩⟩⟩
        exact hmem_split αs βs z (TupleVal.applyTuple (TupleVal.splitRight w) u')
      exact hgenR (by rw [starTuple_append, funTuple_append_right]) (t.eval I) u pb
    rw [hL_eq]
    intro hb hd
    refine hstep_app (fun pb hpb ↦ ?_)
    have ⟨h1, h2⟩ := (hR_eq pb).mp hpb
    exact ⟨hb _ h1, hd _ h2⟩
  exact hq_cast _ hneg q hqD

/-- Lemma 6.1: for any type-informative base interpretation of $\mathbf{HA}^\omega$, the
realizable substructure $\mathcal{T}^\omega$ is closed under function application. -/
theorem realizableSubstructure_app {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) {ρ σ : PureArithType}
    {f : fullArithStructure.carrier ρ.toArith → fullArithStructure.carrier σ.toArith}
    {x : fullArithStructure.carrier ρ.toArith}
    (hf : (f : fullArithStructure.carrier (FiniteType.arrow ρ σ).toArith) ∈
      realizableSubstructure B I D (.arrow ρ σ))
    (hx : x ∈ realizableSubstructure B I D ρ) :
    f x ∈ realizableSubstructure B I D σ := by
  obtain ⟨a, haD, ha⟩ := hx
  obtain ⟨c, hcD, hc⟩ := hf
  exact appClosure_witness_step B I D ρ σ (hB.app_interp ρ.toArith σ.toArith) a c haD hcD x f ha hc

/-- Lemma 6.2 (constants): every interpreted language constant at a pure arithmetical type
belongs to the realizable substructure $\mathcal{T}^\omega$. -/
theorem realizableSubstructure_const {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) {σ : PureArithType}
    (k : arithLang.Const σ.toArith) :
    fullArithStructure.constVal k ∈ realizableSubstructure B I D σ := by
  obtain ⟨t, ht⟩ := hB.const_interp k
  exact ⟨t.eval I, D.tupleMem_closedEval t, fun b hb ↦ ht PUnit.unit b hb⟩

/-- Lemma 6.2 ($K$-combinators): the $K$-combinator at every pure arithmetical type belongs to
$\mathcal{T}^\omega$. -/
theorem realizableSubstructure_combK {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) (ρ σ : PureArithType) :
    ((fun (x : fullArithStructure.carrier ρ.toArith)
      (_ : fullArithStructure.carrier σ.toArith) ↦ x) :
      fullArithStructure.carrier (FiniteType.arrow ρ (.arrow σ ρ)).toArith) ∈
      realizableSubstructure B I D (.arrow ρ (.arrow σ ρ)) := by
  obtain ⟨t, ht⟩ := hB.combK_interp ρ.toArith σ.toArith
  exact ⟨t.eval I, D.tupleMem_closedEval t, fun b hb ↦ ht PUnit.unit b hb⟩

/-- Lemma 6.2 ($S$-combinators): the $S$-combinator at every pure arithmetical type belongs to
$\mathcal{T}^\omega$. -/
theorem realizableSubstructure_combS {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) (ρ σ γ : PureArithType) :
    ((fun (f : fullArithStructure.carrier γ.toArith →
        fullArithStructure.carrier σ.toArith → fullArithStructure.carrier ρ.toArith)
      (g : fullArithStructure.carrier γ.toArith → fullArithStructure.carrier σ.toArith)
      (x : fullArithStructure.carrier γ.toArith) ↦ f x (g x)) :
      fullArithStructure.carrier
        (FiniteType.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ))).toArith) ∈
      realizableSubstructure B I D
        (.arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ))) := by
  obtain ⟨t, ht⟩ := hB.combS_interp ρ.toArith σ.toArith γ.toArith
  exact ⟨t.eval I, D.tupleMem_closedEval t, fun b hb ↦ ht PUnit.unit b hb⟩

/-- Lemma 6.2 (zero): $0 \in \mathcal{T}_{\mathbb{N}}$. -/
theorem realizableSubstructure_zero {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) :
    ((0 : ℕ) : fullArithStructure.carrier (FiniteType.ground ()).toArith) ∈
      realizableSubstructure B I D (.ground ()) :=
  realizableSubstructure_const (σ := .ground ()) hB .zero

/-- Lemma 6.2 (successor): $\mathrm{Succ} \in \mathcal{T}_{\mathbb{N} \to \mathbb{N}}$. -/
theorem realizableSubstructure_succ {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) :
    (Nat.succ : fullArithStructure.carrier (FiniteType.arrow (.ground ()) (.ground ())).toArith) ∈
      realizableSubstructure B I D (.arrow (.ground ()) (.ground ())) :=
  realizableSubstructure_const (σ := .arrow (.ground ()) (.ground ())) hB .succ

/-- Lemma 6.2 (recursors): the primitive recursor $\mathrm{Rec}_\sigma$ belongs to
$\mathcal{T}^\omega$ at every pure arithmetical finite type $\sigma$. -/
theorem realizableSubstructure_rec {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) (σ : PureArithType) :
    ((fun (n : ℕ) (w : fullArithStructure.carrier σ.toArith)
      (f : ℕ → fullArithStructure.carrier σ.toArith → fullArithStructure.carrier σ.toArith) ↦
      Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ.toArith) w f n) :
      fullArithStructure.carrier
        (FiniteType.arrow (.ground ())
          (.arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ))).toArith) ∈
      realizableSubstructure B I D
        (.arrow (.ground ()) (.arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ))) :=
  realizableSubstructure_const
    (σ := .arrow (.ground ()) (.arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ)))
    hB (.recConst σ.toArith)

/-- Theorem 6.3 (`models_of_T`): for any type-informative base interpretation `B` of
$\mathbf{HA}^\omega$, the family of realizable substructures $\mathcal{T}^\omega$ is a model of
Gödel's theory $\mathbf{T}$. -/
theorem realizableSubstructure_modelOfGodelT {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) :
    IsModelOfGodelT (realizableSubstructure B I D) where
  app_mem hf hx := realizableSubstructure_app hB hf hx
  combK_mem ρ σ := realizableSubstructure_combK hB ρ σ
  combS_mem ρ σ γ := realizableSubstructure_combS hB ρ σ γ
  zero_mem := realizableSubstructure_zero hB
  succ_mem := realizableSubstructure_succ hB
  rec_mem σ := realizableSubstructure_rec hB σ

/-- Every natural number belongs to $\mathcal{T}_{\mathbb{N}}$ whenever `B` is a
type-informative base interpretation of $\mathbf{HA}^\omega$. -/
theorem realizableSubstructure_nat_eq_univ {W : Type a} {G : W → Type b}
    {B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds W G}
    {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    (hB : B.IsTypeInformativeBaseInterp I D) :
    realizableSubstructure B I D (.ground ()) = Set.univ := by
  ext n
  simp only [Set.mem_univ, iff_true]
  induction n with
  | zero => exact realizableSubstructure_zero hB
  | succ n ih =>
    exact realizableSubstructure_app (ρ := .ground ()) (σ := .ground ()) hB
      (realizableSubstructure_succ hB) ih

/-! ### Bezem strong majorizability on arithmetical star types -/

/-- Reducible arithmetical star-type carrier at type `σ : StarType Unit`, definitionally equal to
`σ.eval (fun _ : Unit ↦ ℕ)`. -/
@[reducible]
def starNatCarrier : StarType Unit → Type
  | .ground _ => ℕ
  | .arrow σ τ => starNatCarrier σ → starNatCarrier τ
  | .star σ => NonemptyFinSet (starNatCarrier σ)

/-- At every arithmetical star type `σ`, `starNatCarrier σ` coincides definitionally with
`σ.eval (fun _ : Unit ↦ ℕ)`. -/
@[simp]
lemma starNatCarrier_eq_eval (σ : StarType Unit) :
    starNatCarrier σ = σ.eval (fun _ : Unit ↦ ℕ) := by
  induction σ with
  | ground u => cases u; rfl
  | arrow σ τ ihσ ihτ => simp only [starNatCarrier, StarType.eval_arrow, ihσ, ihτ]
  | star σ ih => simp only [starNatCarrier, StarType.eval_star, ih]

/-- Bezem's strong majorizability relation $x \le^*_\sigma y$ extended to arithmetical star
types over $\mathbb{N}$:
- $x \le^*_{\mathbb{N}} y \iff x \le y$;
- $f \le^*_{\sigma \to \tau} g \iff \forall x_1, x_2,\,
  (x_1 \le^*_\sigma x_2 \to f(x_1) \le^*_\tau g(x_2) \land g(x_1) \le^*_\tau g(x_2))$;
- $a \le^*_{\sigma^*} b \iff (\forall u \in a\, \exists v \in b,\, u \le^*_\sigma v) \land
  (\forall v \in b,\, v \le^*_\sigma v)$. -/
def StarStrongMaj : {σ : StarType Unit} → starNatCarrier σ → starNatCarrier σ → Prop
  | .ground _ => fun x y ↦ x ≤ y
  | .arrow _ _ => fun f g ↦
      ∀ x₁ x₂, StarStrongMaj x₁ x₂ → StarStrongMaj (f x₁) (g x₂) ∧ StarStrongMaj (g x₁) (g x₂)
  | .star _ => fun a b ↦
      (∀ u ∈ a, ∃ v ∈ b, StarStrongMaj u v) ∧ (∀ v ∈ b, StarStrongMaj v v)

@[simp]
lemma starStrongMaj_ground (x y : ℕ) :
    StarStrongMaj (σ := .ground ()) x y ↔ x ≤ y := Iff.rfl

@[simp]
lemma starStrongMaj_arrow (σ τ : StarType Unit)
    (f g : starNatCarrier σ → starNatCarrier τ) :
    StarStrongMaj (σ := .arrow σ τ) f g ↔
      ∀ x₁ x₂, StarStrongMaj x₁ x₂ → StarStrongMaj (f x₁) (g x₂) ∧ StarStrongMaj (g x₁) (g x₂) :=
  Iff.rfl

@[simp]
lemma starStrongMaj_star {σ : StarType Unit}
    (a b : NonemptyFinSet (starNatCarrier σ)) :
    StarStrongMaj (σ := .star σ) a b ↔
      (∀ u ∈ a, ∃ v ∈ b, StarStrongMaj u v) ∧ (∀ v ∈ b, StarStrongMaj v v) :=
  Iff.rfl

/-- Right self-majorizability: if $x \le^*_\sigma y$, then $y \le^*_\sigma y$. -/
theorem StarStrongMaj.self_right {σ : StarType Unit} {x y : starNatCarrier σ}
    (h : StarStrongMaj x y) : StarStrongMaj y y := by
  induction σ with
  | ground u =>
    cases u
    exact le_refl y
  | arrow σ τ _ _ =>
    rw [starStrongMaj_arrow σ τ] at h ⊢
    intro x₁ x₂ hx
    exact ⟨(h x₁ x₂ hx).2, (h x₁ x₂ hx).2⟩
  | star σ _ =>
    exact ⟨fun v hv ↦ ⟨v, hv, h.2 v hv⟩, h.2⟩

/-- Transitivity of Bezem's strong majorizability relation on arithmetical star types:
if $x \le^*_\sigma y$ and $y \le^*_\sigma z$, then $x \le^*_\sigma z$. -/
theorem StarStrongMaj.trans {σ : StarType Unit} {x y z : starNatCarrier σ}
    (hxy : StarStrongMaj x y) (hyz : StarStrongMaj y z) : StarStrongMaj x z := by
  induction σ with
  | ground u =>
    cases u
    exact Nat.le_trans hxy hyz
  | arrow σ τ _ ihτ =>
    rw [starStrongMaj_arrow σ τ] at hxy hyz ⊢
    intro x₁ x₂ hx
    exact ⟨ihτ (hxy x₁ x₂ hx).1 (hyz x₂ x₂ hx.self_right).1, (hyz x₁ x₂ hx).2⟩
  | star σ ihσ =>
    refine ⟨fun u hu ↦ ?_, hyz.2⟩
    obtain ⟨v, hv, huv⟩ := hxy.1 u hu
    obtain ⟨w, hw, vvw⟩ := hyz.1 v hv
    exact ⟨w, hw, ihσ huv vvw⟩

/-- Definition 6.4 (`star-monotone`): an element $a$ of an arithmetical star type $\sigma$ is
*star-monotone* if $a \le^*_\sigma a$. -/
def IsStarMonotone {σ : StarType Unit} (a : starNatCarrier σ) : Prop :=
  StarStrongMaj a a

@[simp]
lemma isStarMonotone_def {σ : StarType Unit} (a : starNatCarrier σ) :
    IsStarMonotone a ↔ StarStrongMaj a a := Iff.rfl

lemma isStarMonotone_ground (n : ℕ) : IsStarMonotone (σ := .ground ()) n :=
  le_refl n

/-- Characterization of star-monotonicity at function types. -/
theorem isStarMonotone_arrow_iff (σ τ : StarType Unit)
    (f : starNatCarrier σ → starNatCarrier τ) :
    IsStarMonotone (σ := .arrow σ τ) f ↔
      ∀ x₁ x₂, StarStrongMaj x₁ x₂ → StarStrongMaj (f x₁) (f x₂) :=
  ⟨fun h x₁ x₂ hx ↦ (h x₁ x₂ hx).1, fun h x₁ x₂ hx ↦ ⟨h x₁ x₂ hx, h x₁ x₂ hx⟩⟩

/-- Characterization of star-monotonicity at star types: $a$ of type $\sigma^*$ is
star-monotone if and only if every element of $a$ is star-monotone. -/
theorem isStarMonotone_star_iff {σ : StarType Unit}
    (a : NonemptyFinSet (starNatCarrier σ)) :
    IsStarMonotone (σ := .star σ) a ↔ ∀ v ∈ a, IsStarMonotone v :=
  ⟨fun h v hv ↦ h.2 v hv, fun h ↦ ⟨fun u hu ↦ ⟨u, hu, h u hu⟩, h⟩⟩

/-- Star-monotone functionals form an applicative structure: if $f$ and $x$ are star-monotone,
then so is $f(x)$. -/
theorem IsStarMonotone.app {σ τ : StarType Unit}
    {f : starNatCarrier (.arrow σ τ)} {x : starNatCarrier σ}
    (hf : IsStarMonotone f) (hx : IsStarMonotone x) :
    IsStarMonotone (f x) :=
  (hf x x hx).1

/-- Proposition 6.5 (singleton): the singleton operation $\mathfrak{s}_\sigma(x) = \{x\}$ is
star-monotone. -/
theorem isStarMonotone_singleton (σ : StarType Unit) :
    IsStarMonotone (σ := .arrow σ (.star σ)) NonemptyFinSet.singleton := by
  rw [isStarMonotone_arrow_iff σ (.star σ)]
  intro x₁ x₂ hx
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [NonemptyFinSet.mem_singleton] at hu
    subst hu
    exact ⟨x₂, NonemptyFinSet.mem_singleton.mpr rfl, hx⟩
  · rw [NonemptyFinSet.mem_singleton] at hv
    subst hv
    exact hx.self_right

/-- Proposition 6.5 (binary union): the binary union operation $\cup_\sigma(x, y) = x \cup y$ is
star-monotone. -/
theorem isStarMonotone_union (σ : StarType Unit) :
    IsStarMonotone (σ := .arrow (.star σ) (.arrow (.star σ) (.star σ))) NonemptyFinSet.union := by
  rw [isStarMonotone_arrow_iff (.star σ) (.arrow (.star σ) (.star σ))]
  intro x₁ x₂ hx
  rw [starStrongMaj_arrow (.star σ) (.star σ)]
  intro y₁ y₂ hy
  refine ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩⟩
  · rcases NonemptyFinSet.mem_union.mp hu with hux | huy
    · obtain ⟨v, hv, huv⟩ := hx.1 u hux
      exact ⟨v, NonemptyFinSet.mem_union_left hv, huv⟩
    · obtain ⟨v, hv, huv⟩ := hy.1 u huy
      exact ⟨v, NonemptyFinSet.mem_union_right hv, huv⟩
  · rcases NonemptyFinSet.mem_union.mp hv with hvx | hvy
    · exact hx.2 v hvx
    · exact hy.2 v hvy
  · rcases NonemptyFinSet.mem_union.mp hu with hux | huy
    · exact ⟨u, NonemptyFinSet.mem_union_left hux, hx.2 u hux⟩
    · obtain ⟨v, hv, huv⟩ := hy.1 u huy
      exact ⟨v, NonemptyFinSet.mem_union_right hv, huv⟩
  · rcases NonemptyFinSet.mem_union.mp hv with hvx | hvy
    · exact hx.2 v hvx
    · exact hy.2 v hvy

/-- Proposition 6.5 (indexed union): the indexed union operation
$\bigcup_{\sigma,\tau}(x, f) = \bigcup_{w \in x} f(w)$ is star-monotone. -/
theorem isStarMonotone_biUnion (σ τ : StarType Unit) :
    IsStarMonotone (σ := .arrow (.star σ) (.arrow (.arrow σ (.star τ)) (.star τ)))
      NonemptyFinSet.biUnion := by
  rw [isStarMonotone_arrow_iff (.star σ) (.arrow (.arrow σ (.star τ)) (.star τ))]
  intro x₁ x₂ hx
  rw [starStrongMaj_arrow (.arrow σ (.star τ)) (.star τ)]
  intro f₁ f₂ hf
  refine ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩⟩
  · obtain ⟨w₀, hw₀, huw₀⟩ := NonemptyFinSet.mem_biUnion.mp hu
    obtain ⟨z₀, hz₀, hwz₀⟩ := hx.1 w₀ hw₀
    obtain ⟨v, hvz₀, huv⟩ := (hf w₀ z₀ hwz₀).1.1 u huw₀
    exact ⟨v, NonemptyFinSet.mem_biUnion.mpr ⟨z₀, hz₀, hvz₀⟩, huv⟩
  · obtain ⟨z, hz, hvz⟩ := NonemptyFinSet.mem_biUnion.mp hv
    exact ((hf z z (hx.2 z hz)).2).2 v hvz
  · obtain ⟨w₀, hw₀, huw₀⟩ := NonemptyFinSet.mem_biUnion.mp hu
    obtain ⟨v, hvw₀, huv⟩ := (hf w₀ w₀ (hx.2 w₀ hw₀)).1.1 u huw₀
    exact ⟨v, NonemptyFinSet.mem_biUnion.mpr ⟨w₀, hw₀, hvw₀⟩, huv⟩
  · obtain ⟨z, hz, hvz⟩ := NonemptyFinSet.mem_biUnion.mp hv
    exact ((hf z z (hx.2 z hz)).2).2 v hvz

/-- The maximum functional $\mathrm{m} : \mathbb{N}^* \to \mathbb{N}$ is star-monotone. -/
theorem isStarMonotone_natMax :
    IsStarMonotone (σ := .arrow (.star (.ground ())) (.ground ())) NonemptyFinSet.natMax := by
  rw [isStarMonotone_arrow_iff (.star (.ground ())) (.ground ())]
  intro s₁ s₂ hs
  obtain ⟨v, hv, hle⟩ := hs.1 s₁.natMax s₁.natMax_mem
  exact Nat.le_trans hle (NonemptyFinSet.le_natMax hv)

/-- Zero $0 : \mathbb{N}$ is star-monotone. -/
theorem isStarMonotone_zero : IsStarMonotone (σ := .ground ()) (0 : ℕ) :=
  le_refl 0

/-- The successor function $\mathrm{Succ} : \mathbb{N} \to \mathbb{N}$ is star-monotone. -/
theorem isStarMonotone_succ :
    IsStarMonotone (σ := .arrow (.ground ()) (.ground ())) Nat.succ := by
  rw [isStarMonotone_arrow_iff (.ground ()) (.ground ())]
  intro _ _ hn
  exact Nat.succ_le_succ hn

/-- The $K$-combinator at every arithmetical star type is star-monotone. -/
theorem isStarMonotone_combK (ρ σ : StarType Unit) :
    IsStarMonotone (σ := .arrow ρ (.arrow σ ρ)) (fun x _ ↦ x) := by
  rw [isStarMonotone_arrow_iff ρ (.arrow σ ρ)]
  intro _ _ hx
  rw [starStrongMaj_arrow σ ρ]
  intro _ _ _
  exact ⟨hx, hx.self_right⟩

/-- The $S$-combinator at every arithmetical star type is star-monotone. -/
theorem isStarMonotone_combS (ρ σ γ : StarType Unit) :
    IsStarMonotone (σ := .arrow (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ)))
      (fun f g x ↦ f x (g x)) := by
  rw [isStarMonotone_arrow_iff (.arrow γ (.arrow σ ρ)) (.arrow (.arrow γ σ) (.arrow γ ρ))]
  intro _ _ hf
  rw [starStrongMaj_arrow (.arrow γ σ) (.arrow γ ρ)]
  intro _ _ hg
  refine ⟨?_, ?_⟩
  · rw [starStrongMaj_arrow γ ρ]
    intro x₁ x₂ hx
    exact ⟨((hf x₁ x₂ hx).1 _ _ (hg x₁ x₂ hx).1).1, ((hf x₁ x₂ hx).2 _ _ (hg x₁ x₂ hx).2).1⟩
  · rw [starStrongMaj_arrow γ ρ]
    intro x₁ x₂ hx
    exact ⟨((hf x₁ x₂ hx).2 _ _ (hg x₁ x₂ hx).1).1, ((hf x₁ x₂ hx).2 _ _ (hg x₁ x₂ hx).2).1⟩

/-- For every fixed step count $n \in \mathbb{N}$, primitive recursion
$(w, f) \mapsto \mathrm{Rec}_\sigma(n, w, f)$ is star-monotone. -/
theorem isStarMonotone_natRec_at (σ : StarType Unit) (n : ℕ) :
    IsStarMonotone (σ := .arrow σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ))
      (fun (w : starNatCarrier σ) (f : ℕ → starNatCarrier σ → starNatCarrier σ) ↦
        Nat.rec (motive := fun _ ↦ starNatCarrier σ) w f n) := by
  rw [isStarMonotone_arrow_iff σ (.arrow (.arrow (.ground ()) (.arrow σ σ)) σ)]
  intro w₁ w₂ hw
  rw [starStrongMaj_arrow (.arrow (.ground ()) (.arrow σ σ)) σ]
  intro f₁ f₂ hf
  induction n with
  | zero => exact ⟨hw, hw.self_right⟩
  | succ n ih =>
    exact ⟨((hf n n (le_refl n)).1 _ _ ih.1).1, ((hf n n (le_refl n)).1 _ _ ih.2).1⟩

/-- Proposition 6.5 (`star-monotone-prop`): the three star-calculus operations
$\mathfrak{s}_\sigma$, $\cup_\sigma$, and $\bigcup_{\sigma,\tau}$ are star-monotone. -/
theorem star_operations_monotone (σ τ : StarType Unit) :
    IsStarMonotone (σ := .arrow σ (.star σ)) NonemptyFinSet.singleton ∧
      IsStarMonotone (σ := .arrow (.star σ) (.arrow (.star σ) (.star σ)))
        NonemptyFinSet.union ∧
      IsStarMonotone (σ := .arrow (.star σ) (.arrow (.arrow σ (.star τ)) (.star τ)))
        NonemptyFinSet.biUnion :=
  ⟨isStarMonotone_singleton σ, isStarMonotone_union σ, isStarMonotone_biUnion σ τ⟩

end FunctionalInterpretation
