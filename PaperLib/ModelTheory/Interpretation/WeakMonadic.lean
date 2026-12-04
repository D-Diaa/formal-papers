module

public import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
public import PaperLib.ModelTheory.ManySorted.Unification.Syntax
public import TauCeti.ModelTheory.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Denumerable

import Mathlib.Tactic.FinCases

/-!
# Weak Monadic Second-Order Logic and Monoid Unit Interpretations

This module develops two complementary model-theoretic bridges used in automorphism-group
interpretability:

1. **The first-order language of monoids and unit-group interpretations**:
   `FirstOrder.Language.monoid` (`Functions := MonoidFunc` with `MonoidFunc 0` identity and
   `MonoidFunc 2` multiplication, `Relations _ := Empty`), canonical monoid structures
   `FirstOrder.Language.MonoidTerm.structureOfMonoid` with term-realization lemmas, and
   parameter-free first-order interpretations `FirstOrder.Language.Interpretation.ofUnitsIso` of a
   group `G` in a monoid `N` from any group isomorphism `e : G ≃* Units N` (together with
   $\emptyset$-interpretability and interpretability transfer `EmptyInterpretable.ofUnitsIso`,
   `Interpretable.ofUnitsIso`, and transitivity compositions).
2. **Weak Monadic Second-Order Logic (`FirstOrder.Language.WMSO`)**:
   intrinsically scoped syntax `WMSO.BoundedFormula L m₁ m₂ k₁ k₂` with first-order quantification
   over elements and weak second-order quantification over finite subsets (`Finset M`), Boolean
   and quantifier combinators, extensional set equality `setEq`, Tarski semantics
   `BoundedFormula.Realize` and `Sentence.Realize`, and complete WMSO theories
   `WMSO.completeTheory`.
3. **Two-sorted and unified single-sorted reduction with interpretation transfer**:
   translation of `L`-WMSO into a two-sorted multi-sorted language `L.wmsoTwoSorted` over `Bool`
   (element sort `false` and finite-subset sort `true` with membership `memRel`) and into its
   single-sorted relational unification `L.wmsoUnified := L.wmsoTwoSorted.unifySorts` on
   `WMSO.UnifiedCarrier M`, with exact truth preservation `WMSO.Sentence.realize_toUnified_iff`
   and arbitrary first-order interpretation transfer `WMSO.Sentence.realize_translate_iff`,
   illustrated on `(ℚ, ≤)`, `(Fin 2, ≤)`, and `ℚ ≃o ℚ` inside `ℚ →o ℚ`.

## Main declarations

- `FirstOrder.Language.MonoidFunc`, `FirstOrder.Language.monoid`,
  `FirstOrder.Language.monoid.one`, `FirstOrder.Language.monoid.mul`,
  `FirstOrder.Language.MonoidTerm.structureOfMonoid`,
  `FirstOrder.Language.MonoidTerm.realize_one`,
  `FirstOrder.Language.MonoidTerm.realize_mul`.
- `FirstOrder.Language.Interpretation.ofUnitsIso`,
  `FirstOrder.Language.EmptyInterpretable.ofUnitsIso`,
  `FirstOrder.Language.Interpretable.ofUnitsIso`,
  `FirstOrder.Language.EmptyInterpretable.ofUnitsIso_trans`,
  `FirstOrder.Language.Interpretable.ofUnitsIso_trans`,
  `FirstOrder.Language.IsInterpretableIn.ofUnitsIso_trans`.
- `FirstOrder.Language.WMSO.BoundedFormula`, `FirstOrder.Language.WMSO.Formula`,
  `FirstOrder.Language.WMSO.Sentence`, `FirstOrder.Language.WMSO.BoundedFormula.setEq`,
  `FirstOrder.Language.WMSO.BoundedFormula.Realize`,
  `FirstOrder.Language.WMSO.Formula.Realize`, `FirstOrder.Language.WMSO.Sentence.Realize`,
  `FirstOrder.Language.WMSO.completeTheory`.
- `FirstOrder.Language.wmsoTwoSorted`, `FirstOrder.Language.WMSO.memRel`,
  `FirstOrder.Language.WMSO.msStructure`, `FirstOrder.Language.wmsoUnified`,
  `FirstOrder.Language.WMSO.UnifiedCarrier`,
  `FirstOrder.Language.WMSO.BoundedFormula.toMSBoundedFormula`,
  `FirstOrder.Language.WMSO.Sentence.toMSSentence`,
  `FirstOrder.Language.WMSO.Sentence.toUnified`,
  `FirstOrder.Language.WMSO.Sentence.realize_toUnified_iff`,
  `FirstOrder.Language.WMSO.Sentence.realize_translate_iff`.
- `FirstOrder.Language.emptyInterpretable_orderIso_rat`,
  `FirstOrder.Language.WMSO.finiteUniverseSentence`,
  `FirstOrder.Language.WMSO.unboundedFinsetSentence`.
-/

@[expose] public section

/-! ### 1. First-Order Language of Monoids and Unit-Group Interpretations -/

namespace FirstOrder.Language

/-- Function symbols for the identity and multiplication of a monoid. -/
inductive MonoidFunc : ℕ → Type
  /-- The nullary identity symbol `1`. -/
  | one : MonoidFunc 0
  /-- The binary multiplication symbol `*`. -/
  | mul : MonoidFunc 2
  deriving DecidableEq

/-- The first-order language of monoids, with a nullary identity symbol and a binary
multiplication symbol, and no relation symbols. -/
def monoid : Language.{0, 0} where
  Functions := MonoidFunc
  Relations _ := Empty

namespace monoid

/-- The nullary identity symbol `1` of `FirstOrder.Language.monoid`. -/
abbrev one : Language.monoid.Functions 0 := MonoidFunc.one

/-- The binary multiplication symbol `*` of `FirstOrder.Language.monoid`. -/
abbrev mul : Language.monoid.Functions 2 := MonoidFunc.mul

/-- `FirstOrder.Language.monoid` has no relation symbols. -/
instance instIsAlgebraic : Language.monoid.IsAlgebraic :=
  fun _ ↦ ⟨Empty.elim⟩

/-- Explicit bijection between the symbols of `FirstOrder.Language.monoid` and `Fin 2`. -/
def symbolsEquivFinTwo : Language.monoid.Symbols ≃ Fin 2 where
  toFun
    | .inl ⟨_, .one⟩ => 0
    | .inl ⟨_, .mul⟩ => 1
    | .inr ⟨_, r⟩ => Empty.elim r
  invFun
    | 0 => .inl ⟨0, .one⟩
    | 1 => .inl ⟨2, .mul⟩
  left_inv
    | .inl ⟨_, .one⟩ => rfl
    | .inl ⟨_, .mul⟩ => rfl
    | .inr ⟨_, r⟩ => Empty.elim r
  right_inv
    | 0 => rfl
    | 1 => rfl

/-- Finite symbol-type instance for `FirstOrder.Language.monoid`. -/
instance instFintypeSymbols : Fintype Language.monoid.Symbols :=
  Fintype.ofEquiv (Fin 2) symbolsEquivFinTwo.symm

/-- The first-order language `FirstOrder.Language.monoid` has cardinality `2`. -/
@[simp, grind =]
theorem card_monoid : Language.monoid.card = 2 := by
  rw [Language.card, Cardinal.mk_congr symbolsEquivFinTwo, Cardinal.mk_fin]; rfl

end monoid

namespace MonoidTerm

/-- The identity symbol, viewed as a symbol of `Language.monoid`. -/
abbrev oneFunc : Language.monoid.Functions 0 := Language.monoid.one

/-- The multiplication symbol, viewed as a symbol of `Language.monoid`. -/
abbrev mulFunc : Language.monoid.Functions 2 := Language.monoid.mul

/-- Identity constant term `1` in `Language.monoid.Term α`. -/
instance instOneTerm (α : Type*) : One (Language.monoid.Term α) :=
  ⟨Language.Constants.term oneFunc⟩

/-- Binary product term `t * s` in `Language.monoid.Term α`. -/
instance instMulTerm (α : Type*) : Mul (Language.monoid.Term α) :=
  ⟨mulFunc.apply₂⟩

/-- Definitional unfolding of `1 : Language.monoid.Term α`. -/
theorem one_def (α : Type*) :
    (1 : Language.monoid.Term α) = Language.Constants.term oneFunc := rfl

/-- Definitional unfolding of `t * s : Language.monoid.Term α`. -/
theorem mul_def (α : Type*) (t s : Language.monoid.Term α) :
    t * s = mulFunc.apply₂ t s := rfl

/-- Interpret `FirstOrder.Language.monoid` using identity and multiplication operations on `M`. -/
@[instance_reducible]
def structureOfMonoid (M : Type*) [One M] [Mul M] : Language.monoid.Structure M where
  funMap {n} f :=
    match n, f with
    | 0, .one => fun _ ↦ 1
    | 2, .mul => fun xs ↦ xs 0 * xs 1
  RelMap r := Empty.elim r

section MonoidStructure

variable {M : Type*} [One M] [Mul M]

attribute [local instance] structureOfMonoid

/-- The identity symbol denotes `1 : M` under `MonoidTerm.structureOfMonoid`. -/
@[simp]
theorem funMap_one (xs : Fin 0 → M) :
    Language.Structure.funMap oneFunc xs = (1 : M) := rfl

/-- The multiplication symbol denotes `(*)` under `MonoidTerm.structureOfMonoid`. -/
@[simp]
theorem funMap_mul (xs : Fin 2 → M) :
    Language.Structure.funMap mulFunc xs = xs 0 * xs 1 := rfl

/-- Realization of the identity term `1` in `Language.monoid`. -/
@[simp]
theorem realize_one {α : Type*} (v : α → M) :
    Language.Term.realize v (1 : Language.monoid.Term α) = 1 := rfl

/-- Realization of a product term `t * s` in `Language.monoid`. -/
@[simp]
theorem realize_mul {α : Type*} (v : α → M) (t s : Language.monoid.Term α) :
    Language.Term.realize v (t * s) =
      Language.Term.realize v t * Language.Term.realize v s := rfl

end MonoidStructure

/-- Identity as a term in `Language.monoid[[A]]`. -/
instance instOneCoeffTerm (A X : Type*) : One (Language.monoid[[A]].Term X) :=
  ⟨Language.Constants.term (Sum.inl oneFunc)⟩

/-- Multiplication as a term in `Language.monoid[[A]]`. -/
instance instMulCoeffTerm (A X : Type*) : Mul (Language.monoid[[A]].Term X) :=
  ⟨Language.Functions.apply₂ (Sum.inl mulFunc : Language.monoid[[A]].Functions 2)⟩

section Coefficients

variable {M A X : Type*} [One M] [Mul M]
  [(Language.constantsOn A).Structure M] (v : X → M)

attribute [local instance] structureOfMonoid

/-- The identity term evaluates to `1` in `Language.monoid[[A]]`. -/
@[simp]
theorem realize_coeff_one :
    Language.Term.realize v (1 : Language.monoid[[A]].Term X) = 1 := rfl

/-- Multiplication of coefficient terms evaluates by multiplication in `Language.monoid[[A]]`. -/
@[simp]
theorem realize_coeff_mul (t s : Language.monoid[[A]].Term X) :
    Language.Term.realize v (t * s) =
      Language.Term.realize v t * Language.Term.realize v s := rfl

end Coefficients

end MonoidTerm

section UnitsInterpretation

open TauCeti TauCeti.Group MonoidTerm

/-- Parameter-free `Language.monoid`-formula `∃ y, x * y = 1 ∧ y * x = 1` cutting out two-sided
invertible elements of a monoid. -/
def unitsDomainFormula : Language.monoid.Formula (Fin 1) :=
  let x : Language.monoid.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let y : Language.monoid.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  ∃' (((x * y) =' 1) ⊓ ((y * x) =' 1))

/-- Definitional unfolding of `unitsDomainFormula`. -/
theorem unitsDomainFormula_def :
    unitsDomainFormula =
      let x : Language.monoid.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
      let y : Language.monoid.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
      ∃' (((x * y) =' 1) ⊓ ((y * x) =' 1)) := rfl

section
attribute [local instance] MonoidTerm.structureOfMonoid

/-- In `MonoidTerm.structureOfMonoid N`, `unitsDomainFormula` holds on `x` iff `x 0` has a
two-sided multiplicative inverse. -/
@[simp]
theorem realize_unitsDomainFormula_iff {N : Type*} [One N] [Mul N] (x : Fin 1 → N) :
    unitsDomainFormula.Realize x ↔ ∃ y : N, x 0 * y = 1 ∧ y * x 0 = 1 := by
  dsimp only [unitsDomainFormula, Formula.Realize]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
  rfl

end

/-- Graph formulas in `Language.monoid` for the group operations `(1, ⁻¹ , *)` on invertible
elements. -/
def unitsFunFormula :
    ∀ {l : ℕ}, Language.group.Functions l → Language.monoid.Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | 0, .one =>
    let y : Language.monoid.Term ((Fin 0 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
    Term.equal 1 y
  | 1, .inv =>
    let x : Language.monoid.Term ((Fin 1 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (0, 0))
    let y : Language.monoid.Term ((Fin 1 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
    Term.equal (x * y) 1
  | 2, .mul =>
    let x₀ : Language.monoid.Term ((Fin 2 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (0, 0))
    let x₁ : Language.monoid.Term ((Fin 2 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (1, 0))
    let y : Language.monoid.Term ((Fin 2 × Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
    Term.equal (x₀ * x₁) y
  | _ + 3, f => nomatch f

/-- Packages an element `a : N` with a two-sided inverse proof into `Units N`. -/
noncomputable def unitOfExistsInv {N : Type*} [Monoid N] {a : N}
    (h : ∃ y : N, a * y = 1 ∧ y * a = 1) : Units N :=
  ⟨a, Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- Underlying monoid element of `unitOfExistsInv h`. -/
@[simp]
theorem coe_unitOfExistsInv {N : Type*} [Monoid N] {a : N}
    (h : ∃ y : N, a * y = 1 ∧ y * a = 1) :
    ((unitOfExistsInv h : Units N) : N) = a := rfl

section

attribute [local instance] TauCeti.Group.structureOfGroup MonoidTerm.structureOfMonoid

/-- Parameter-free $1$-dimensional first-order interpretation of a group `G` (in `Language.group`)
inside a monoid `N` (in `Language.monoid`) induced by a group isomorphism `e : G ≃* Units N`. -/
noncomputable def Interpretation.ofUnitsIso {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) :
    Interpretation Language.group G Language.monoid N (∅ : Set N) :=
  let toEmpty := Language.monoid.lhomWithConstants (∅ : Set N)
  let dom : Language.monoid[[(∅ : Set N)]].Formula (Fin 1) :=
    toEmpty.onFormula unitsDomainFormula
  let eqFml : Language.monoid[[(∅ : Set N)]].Formula (Fin 1 ⊕ Fin 1) :=
    toEmpty.onFormula (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
  let coord : {x : Fin 1 → N // dom.Realize x} → G := fun x ↦
    e.symm (unitOfExistsInv
      ((realize_unitsDomainFormula_iff x.1).mp ((LHom.realize_onFormula toEmpty _).mp x.2)))
  have hsurj : Function.Surjective coord := by
    intro g
    have hdom : dom.Realize (fun _ : Fin 1 ↦ ((e g : Units N) : N)) :=
      (LHom.realize_onFormula toEmpty _).mpr ((realize_unitsDomainFormula_iff _).mpr
        ⟨((e g)⁻¹ : Units N), (e g).mul_inv, (e g).inv_mul⟩)
    refine ⟨⟨fun _ ↦ ((e g : Units N) : N), hdom⟩, ?_⟩
    have hu : unitOfExistsInv ((realize_unitsDomainFormula_iff _).mp
        ((LHom.realize_onFormula toEmpty _).mp hdom)) = e g := Units.ext rfl
    change e.symm (unitOfExistsInv _) = g
    rw [hu, e.symm_apply_apply]
  have hequiv : ∀ x y : {x : Fin 1 → N // dom.Realize x},
      eqFml.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := by
    intro x y
    simp only [eqFml, LHom.realize_onFormula, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, coord]
    rw [e.symm.injective.eq_iff, Units.ext_iff, coe_unitOfExistsInv, coe_unitOfExistsInv]
  have hfun : ∀ {l : ℕ} (f : Language.group.Functions l)
      (x : Fin l → {v : Fin 1 → N // dom.Realize v}) (y : {v : Fin 1 → N // dom.Realize v}),
      (toEmpty.onFormula (unitsFunFormula f)).Realize
        (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | one =>
      simp only [unitsFunFormula, toEmpty, LHom.realize_onFormula, Formula.realize_equal,
        MonoidTerm.realize_one, Term.realize_var, Sum.elim_inr, TauCeti.Group.funMap_one,
        coord]
      rw [← map_one e.symm, e.symm.injective.eq_iff, Units.ext_iff, Units.val_one,
        coe_unitOfExistsInv, eq_comm]
    | inv =>
      simp only [unitsFunFormula, toEmpty, LHom.realize_onFormula, Formula.realize_equal,
        MonoidTerm.realize_mul, MonoidTerm.realize_one, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, TauCeti.Group.funMap_inv, coord]
      rw [← map_inv, e.symm.injective.eq_iff, inv_eq_iff_mul_eq_one, Units.ext_iff, Units.val_mul,
        Units.val_one, coe_unitOfExistsInv, coe_unitOfExistsInv]
    | mul =>
      simp only [unitsFunFormula, toEmpty, LHom.realize_onFormula, Formula.realize_equal,
        MonoidTerm.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        TauCeti.Group.funMap_mul, coord]
      rw [← map_mul, e.symm.injective.eq_iff, Units.ext_iff, Units.val_mul,
        coe_unitOfExistsInv, coe_unitOfExistsInv, coe_unitOfExistsInv]
  Interpretation.ofAtomic 1 dom eqFml coord hsurj hequiv
    (fun f ↦ toEmpty.onFormula (unitsFunFormula f)) hfun
    (fun R ↦ Empty.elim R) (fun R ↦ Empty.elim R)

/-- The tuple dimension of `Interpretation.ofUnitsIso e` is `1`. -/
@[simp, grind =]
theorem Interpretation.ofUnitsIso_dim {G N : Type*} [Group G] [Monoid N] (e : G ≃* Units N) :
    (Interpretation.ofUnitsIso e).dim = 1 := rfl

/-- The domain formula of `Interpretation.ofUnitsIso e` cuts out invertible elements of `N`. -/
@[simp, grind =]
theorem Interpretation.ofUnitsIso_domainFormula {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) :
    (Interpretation.ofUnitsIso e).domainFormula =
      (Language.monoid.lhomWithConstants (∅ : Set N)).onFormula unitsDomainFormula := rfl

/-- The equivalence formula of `Interpretation.ofUnitsIso e` is equality of first coordinates. -/
@[simp, grind =]
theorem Interpretation.ofUnitsIso_equivFormula {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) :
    (Interpretation.ofUnitsIso e).equivFormula =
      (Language.monoid.lhomWithConstants (∅ : Set N)).onFormula
        (Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1)))) := rfl

/-- The coordinate map of `Interpretation.ofUnitsIso e` applies `e.symm` to the unit represented
by `x.1 0`. -/
@[simp, grind =]
theorem Interpretation.ofUnitsIso_coord {G N : Type*} [Group G] [Monoid N] (e : G ≃* Units N)
    (x : {v : Fin 1 → N // (Interpretation.ofUnitsIso e).domainFormula.Realize v}) :
    (Interpretation.ofUnitsIso e).coord x =
      e.symm (unitOfExistsInv
        ((realize_unitsDomainFormula_iff x.1).mp ((LHom.realize_onFormula _ _).mp x.2))) := rfl

/-- Any group `G` isomorphic to `Units N` is $\emptyset$-interpretable (in `Language.group`)
inside the monoid `N` (in `Language.monoid`). -/
theorem EmptyInterpretable.ofUnitsIso {G N : Type*} [Group G] [Monoid N] (e : G ≃* Units N) :
    EmptyInterpretable Language.group G Language.monoid N :=
  ⟨Interpretation.ofUnitsIso e⟩

/-- Any group `G` isomorphic to `Units N` is interpretable with parameters inside the monoid
`N`. -/
theorem Interpretable.ofUnitsIso {G N : Type*} [Group G] [Monoid N] (e : G ≃* Units N) :
    Interpretable Language.group G Language.monoid N :=
  Interpretable.of_emptyInterpretable_left (EmptyInterpretable.ofUnitsIso e)
    (Interpretable.refl Language.monoid N)

/-- If `G ≃* Units N` and the monoid `N` is $\emptyset$-interpretable in `(L₂, M)`, then `G` is
$\emptyset$-interpretable in `(L₂, M)`. -/
theorem EmptyInterpretable.ofUnitsIso_trans {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) {L₂ : Language} {M : Type*} [L₂.Structure M]
    (hN : EmptyInterpretable Language.monoid N L₂ M) :
    EmptyInterpretable Language.group G L₂ M :=
  EmptyInterpretable.trans (EmptyInterpretable.ofUnitsIso e) hN

/-- If `G ≃* Units N` and the monoid `N` is interpretable with parameters in `(L₂, M)`, then `G`
is interpretable with parameters in `(L₂, M)`. -/
theorem Interpretable.ofUnitsIso_trans {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) {L₂ : Language} {M : Type*} [L₂.Structure M]
    (hN : Interpretable Language.monoid N L₂ M) :
    Interpretable Language.group G L₂ M :=
  Interpretable.of_emptyInterpretable_left (EmptyInterpretable.ofUnitsIso e) hN

/-- If `G ≃* Units N` and the monoid `N` is interpretable in `(L₂, M)` over `A`, then `G` is
interpretable in `(L₂, M)` over `A`. -/
theorem IsInterpretableIn.ofUnitsIso_trans {G N : Type*} [Group G] [Monoid N]
    (e : G ≃* Units N) {L₂ : Language} {M : Type*} [L₂.Structure M] {A : Set M}
    (hN : IsInterpretableIn Language.monoid N L₂ M A) :
    IsInterpretableIn Language.group G L₂ M A :=
  IsInterpretableIn.of_emptyInterpretable_left (EmptyInterpretable.ofUnitsIso e) hN

end

end UnitsInterpretation

end FirstOrder.Language

/-! ### 2. Weak Monadic Second-Order Logic (`FirstOrder.Language.WMSO`) -/

namespace FirstOrder.Language.WMSO

universe u v w

/-- Bounded formulas of Weak Monadic Second-Order Logic over a single-sorted first-order language
`L`, with `m₁` free first-order variables, `m₂` free finite-set variables, `k₁` bound first-order
variables, and `k₂` bound finite-set variables. -/
inductive BoundedFormula (L : Language.{u, v}) (m₁ m₂ : ℕ) : ℕ → ℕ → Type (max u v)
  /-- Logical falsehood `⊥`. -/
  | falsum {k₁ k₂ : ℕ} : BoundedFormula L m₁ m₂ k₁ k₂
  /-- First-order term equality `t₁ =' t₂`. -/
  | equal {k₁ k₂ : ℕ} (t₁ t₂ : L.Term (Fin m₁ ⊕ Fin k₁)) : BoundedFormula L m₁ m₂ k₁ k₂
  /-- Atomic relation application `R(t₀, …, t_{n-1})`. -/
  | rel {k₁ k₂ n : ℕ} (R : L.Relations n)
      (ts : Fin n → L.Term (Fin m₁ ⊕ Fin k₁)) : BoundedFormula L m₁ m₂ k₁ k₂
  /-- Membership atom `t ∈ X` relating a first-order term `t` and a finite-set variable `X`. -/
  | mem {k₁ k₂ : ℕ} (t : L.Term (Fin m₁ ⊕ Fin k₁)) (X : Fin m₂ ⊕ Fin k₂) :
      BoundedFormula L m₁ m₂ k₁ k₂
  /-- Material implication `φ₁ ⟹ φ₂`. -/
  | imp {k₁ k₂ : ℕ} (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) : BoundedFormula L m₁ m₂ k₁ k₂
  /-- First-order universal quantification `∀ x, φ`. -/
  | allFO {k₁ k₂ : ℕ} (φ : BoundedFormula L m₁ m₂ (k₁ + 1) k₂) : BoundedFormula L m₁ m₂ k₁ k₂
  /-- Weak second-order universal quantification `∀ X, φ` over finite subsets. -/
  | allSO {k₁ k₂ : ℕ} (φ : BoundedFormula L m₁ m₂ k₁ (k₂ + 1)) : BoundedFormula L m₁ m₂ k₁ k₂

/-- WMSO formula with `m₁` free element variables and `m₂` free finite-set variables. -/
abbrev Formula (L : Language.{u, v}) (m₁ m₂ : ℕ) : Type (max u v) :=
  BoundedFormula L m₁ m₂ 0 0

/-- Closed WMSO sentence with no free or bound variables. -/
abbrev Sentence (L : Language.{u, v}) : Type (max u v) :=
  Formula L 0 0

namespace BoundedFormula

variable {L : Language.{u, v}} {m₁ m₂ k₁ k₂ : ℕ}

/-- Logical falsehood `⊥` in `WMSO.BoundedFormula`. -/
instance instBot : Bot (BoundedFormula L m₁ m₂ k₁ k₂) :=
  ⟨falsum⟩

/-- `WMSO.BoundedFormula` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (BoundedFormula L m₁ m₂ k₁ k₂) :=
  ⟨⊥⟩

/-- Negation `φ.not` (`φ ⟹ ⊥`). -/
@[match_pattern]
def not (φ : BoundedFormula L m₁ m₂ k₁ k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  φ.imp .falsum

/-- Logical truth `⊤` (`⊥.not`). -/
instance instTop : Top (BoundedFormula L m₁ m₂ k₁ k₂) :=
  ⟨not .falsum⟩

/-- Conjunction `φ₁.and φ₂`. -/
@[match_pattern]
def and (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  (φ₁.imp φ₂.not).not

/-- Lattice-meet notation `φ₁ ⊓ φ₂` for WMSO conjunction. -/
instance instMin : Min (BoundedFormula L m₁ m₂ k₁ k₂) :=
  ⟨and⟩

/-- Disjunction `φ₁.or φ₂`. -/
@[match_pattern]
def or (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  φ₁.not.imp φ₂

/-- Lattice-join notation `φ₁ ⊔ φ₂` for WMSO disjunction. -/
instance instMax : Max (BoundedFormula L m₁ m₂ k₁ k₂) :=
  ⟨or⟩

/-- Bi-implication `φ₁.iff φ₂`. -/
def iff (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  (φ₁.imp φ₂).and (φ₂.imp φ₁)

/-- First-order existential quantification `∃ x, φ`. -/
@[match_pattern]
def exFO (φ : BoundedFormula L m₁ m₂ (k₁ + 1) k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  φ.not.allFO.not

/-- Weak second-order existential quantification `∃ X, φ` over finite subsets. -/
@[match_pattern]
def exSO (φ : BoundedFormula L m₁ m₂ k₁ (k₂ + 1)) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  φ.not.allSO.not

/-- Extensional equality `∀ x, (x ∈ X ↔ x ∈ Y)` between two finite-set variables `X` and `Y`. -/
def setEq (X Y : Fin m₂ ⊕ Fin k₂) : BoundedFormula L m₁ m₂ k₁ k₂ :=
  allFO (iff
    (mem (Term.var (Sum.inr (Fin.last k₁))) X)
    (mem (Term.var (Sum.inr (Fin.last k₁))) Y))

/-- Definitional unfolding of `BoundedFormula.not`. -/
theorem not_def (φ : BoundedFormula L m₁ m₂ k₁ k₂) :
    φ.not = φ.imp .falsum := rfl

/-- Definitional unfolding of `BoundedFormula.and`. -/
theorem and_def (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    φ₁.and φ₂ = (φ₁.imp φ₂.not).not := rfl

/-- Definitional unfolding of `BoundedFormula.or`. -/
theorem or_def (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    φ₁.or φ₂ = φ₁.not.imp φ₂ := rfl

/-- Definitional unfolding of `BoundedFormula.iff`. -/
theorem iff_def (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    φ₁.iff φ₂ = (φ₁.imp φ₂).and (φ₂.imp φ₁) := rfl

/-- Definitional unfolding of `BoundedFormula.exFO`. -/
theorem exFO_def (φ : BoundedFormula L m₁ m₂ (k₁ + 1) k₂) :
    φ.exFO = φ.not.allFO.not := rfl

/-- Definitional unfolding of `BoundedFormula.exSO`. -/
theorem exSO_def (φ : BoundedFormula L m₁ m₂ k₁ (k₂ + 1)) :
    φ.exSO = φ.not.allSO.not := rfl

/-- Definitional unfolding of `BoundedFormula.setEq`. -/
theorem setEq_def (X Y : Fin m₂ ⊕ Fin k₂) :
    (setEq X Y : BoundedFormula L m₁ m₂ k₁ k₂) =
      allFO (iff
        (mem (Term.var (Sum.inr (Fin.last k₁))) X)
        (mem (Term.var (Sum.inr (Fin.last k₁))) Y)) := rfl

/-- Tarski satisfaction of `WMSO.BoundedFormula L m₁ m₂ k₁ k₂` in an `L`-structure `M`,
interpreting `allFO` over elements `M` and `allSO` over finite subsets `Finset M`. -/
def Realize {M : Type w} [L.Structure M] {m₁ m₂ : ℕ} :
    ∀ {k₁ k₂ : ℕ}, BoundedFormula L m₁ m₂ k₁ k₂ →
      (Fin m₁ → M) → (Fin m₂ → Finset M) → (Fin k₁ → M) → (Fin k₂ → Finset M) → Prop
  | _, _, .falsum, _, _, _, _ => False
  | _, _, .equal t₁ t₂, v₁, _, xs₁, _ =>
    t₁.realize (Sum.elim v₁ xs₁) = t₂.realize (Sum.elim v₁ xs₁)
  | _, _, .rel R ts, v₁, _, xs₁, _ =>
    Structure.RelMap R (fun i ↦ (ts i).realize (Sum.elim v₁ xs₁))
  | _, _, .mem t X, v₁, v₂, xs₁, xs₂ =>
    t.realize (Sum.elim v₁ xs₁) ∈ Sum.elim v₂ xs₂ X
  | _, _, .imp φ₁ φ₂, v₁, v₂, xs₁, xs₂ =>
    φ₁.Realize v₁ v₂ xs₁ xs₂ → φ₂.Realize v₁ v₂ xs₁ xs₂
  | _, _, .allFO φ, v₁, v₂, xs₁, xs₂ =>
    ∀ x : M, φ.Realize v₁ v₂ (Fin.snoc xs₁ x) xs₂
  | _, _, .allSO φ, v₁, v₂, xs₁, xs₂ =>
    ∀ X : Finset M, φ.Realize v₁ v₂ xs₁ (Fin.snoc xs₂ X)

section RealizeAPI

variable {M : Type w} [L.Structure M]
  (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → Finset M)

/-- Realization of `BoundedFormula.falsum` is `False`. -/
@[simp]
theorem realize_falsum :
    (BoundedFormula.falsum : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔ False :=
  Iff.rfl

/-- Realization of `BoundedFormula.equal t₁ t₂` is equality of realized terms. -/
@[simp]
theorem realize_equal (t₁ t₂ : L.Term (Fin m₁ ⊕ Fin k₁)) :
    (BoundedFormula.equal t₁ t₂ : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔
      t₁.realize (Sum.elim v₁ xs₁) = t₂.realize (Sum.elim v₁ xs₁) := Iff.rfl

/-- Realization of `BoundedFormula.rel R ts` is `Structure.RelMap R` on realized arguments. -/
@[simp]
theorem realize_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (Fin m₁ ⊕ Fin k₁)) :
    (BoundedFormula.rel R ts : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔
      Structure.RelMap R (fun i ↦ (ts i).realize (Sum.elim v₁ xs₁)) := Iff.rfl

/-- Realization of `BoundedFormula.mem t X` is finite-set membership. -/
@[simp]
theorem realize_mem (t : L.Term (Fin m₁ ⊕ Fin k₁)) (X : Fin m₂ ⊕ Fin k₂) :
    (BoundedFormula.mem t X).Realize v₁ v₂ xs₁ xs₂ ↔
      t.realize (Sum.elim v₁ xs₁) ∈ Sum.elim v₂ xs₂ X := Iff.rfl

/-- Realization of `BoundedFormula.imp φ₁ φ₂` is implication. -/
@[simp]
theorem realize_imp (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁.imp φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      (φ₁.Realize v₁ v₂ xs₁ xs₂ → φ₂.Realize v₁ v₂ xs₁ xs₂) := Iff.rfl

/-- Realization of `BoundedFormula.allFO φ` is universal quantification over `M`. -/
@[simp]
theorem realize_allFO (φ : BoundedFormula L m₁ m₂ (k₁ + 1) k₂) :
    φ.allFO.Realize v₁ v₂ xs₁ xs₂ ↔ ∀ x : M, φ.Realize v₁ v₂ (Fin.snoc xs₁ x) xs₂ := Iff.rfl

/-- Realization of `BoundedFormula.allSO φ` is universal quantification over `Finset M`. -/
@[simp]
theorem realize_allSO (φ : BoundedFormula L m₁ m₂ k₁ (k₂ + 1)) :
    φ.allSO.Realize v₁ v₂ xs₁ xs₂ ↔ ∀ X : Finset M, φ.Realize v₁ v₂ xs₁ (Fin.snoc xs₂ X) :=
  Iff.rfl

/-- Realization of `⊥` is `False`. -/
@[simp]
theorem realize_bot :
    (⊥ : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔ False := Iff.rfl

/-- Realization of `⊤` is `True`. -/
@[simp]
theorem realize_top :
    (⊤ : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔ True := by
  change (False → False) ↔ True; simp

/-- Realization of `φ.not` is `¬ φ.Realize v₁ v₂ xs₁ xs₂`. -/
@[simp]
theorem realize_not (φ : BoundedFormula L m₁ m₂ k₁ k₂) :
    φ.not.Realize v₁ v₂ xs₁ xs₂ ↔ ¬ φ.Realize v₁ v₂ xs₁ xs₂ := Iff.rfl

/-- Realization of `φ₁.and φ₂` is conjunction. -/
@[simp]
theorem realize_and (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁.and φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      φ₁.Realize v₁ v₂ xs₁ xs₂ ∧ φ₂.Realize v₁ v₂ xs₁ xs₂ := by
  dsimp only [and, Realize]; tauto

/-- Realization of `φ₁ ⊓ φ₂` is conjunction. -/
@[simp]
theorem realize_inf (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁ ⊓ φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      φ₁.Realize v₁ v₂ xs₁ xs₂ ∧ φ₂.Realize v₁ v₂ xs₁ xs₂ :=
  realize_and v₁ v₂ xs₁ xs₂ φ₁ φ₂

/-- Realization of `φ₁.or φ₂` is disjunction. -/
@[simp]
theorem realize_or (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁.or φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      φ₁.Realize v₁ v₂ xs₁ xs₂ ∨ φ₂.Realize v₁ v₂ xs₁ xs₂ := by
  dsimp only [or, Realize]; tauto

/-- Realization of `φ₁ ⊔ φ₂` is disjunction. -/
@[simp]
theorem realize_sup (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁ ⊔ φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      φ₁.Realize v₁ v₂ xs₁ xs₂ ∨ φ₂.Realize v₁ v₂ xs₁ xs₂ :=
  realize_or v₁ v₂ xs₁ xs₂ φ₁ φ₂

/-- Realization of `φ₁.iff φ₂` is logical equivalence. -/
@[simp]
theorem realize_iff (φ₁ φ₂ : BoundedFormula L m₁ m₂ k₁ k₂) :
    (φ₁.iff φ₂).Realize v₁ v₂ xs₁ xs₂ ↔
      (φ₁.Realize v₁ v₂ xs₁ xs₂ ↔ φ₂.Realize v₁ v₂ xs₁ xs₂) := by
  simp only [BoundedFormula.iff, realize_and, Realize]; tauto

/-- Realization of `φ.exFO` is existential quantification over `M`. -/
@[simp]
theorem realize_exFO (φ : BoundedFormula L m₁ m₂ (k₁ + 1) k₂) :
    φ.exFO.Realize v₁ v₂ xs₁ xs₂ ↔ ∃ x : M, φ.Realize v₁ v₂ (Fin.snoc xs₁ x) xs₂ := by
  change (¬ ∀ x : M, ¬ φ.Realize v₁ v₂ (Fin.snoc xs₁ x) xs₂) ↔ _
  exact not_forall_not

/-- Realization of `φ.exSO` is existential quantification over `Finset M`. -/
@[simp]
theorem realize_exSO (φ : BoundedFormula L m₁ m₂ k₁ (k₂ + 1)) :
    φ.exSO.Realize v₁ v₂ xs₁ xs₂ ↔ ∃ X : Finset M, φ.Realize v₁ v₂ xs₁ (Fin.snoc xs₂ X) := by
  change (¬ ∀ X : Finset M, ¬ φ.Realize v₁ v₂ xs₁ (Fin.snoc xs₂ X)) ↔ _
  exact not_forall_not

/-- Realization of `BoundedFormula.setEq X Y` is equality of the finite subsets assigned to `X`
and `Y`. -/
@[simp]
theorem realize_setEq (X Y : Fin m₂ ⊕ Fin k₂) :
    (setEq X Y : BoundedFormula L m₁ m₂ k₁ k₂).Realize v₁ v₂ xs₁ xs₂ ↔
      Sum.elim v₂ xs₂ X = Sum.elim v₂ xs₂ Y := by
  simp only [setEq, Realize, realize_iff, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  exact Finset.ext_iff.symm

end RealizeAPI

end BoundedFormula

/-- Realization of an unquantified WMSO formula `φ : Formula L m₁ m₂` at free valuations `v₁` and
`v₂`. -/
def Formula.Realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {m₁ m₂ : ℕ}
    (φ : Formula L m₁ m₂) (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) : Prop :=
  BoundedFormula.Realize φ v₁ v₂ Fin.elim0 Fin.elim0

/-- Definitional unfolding of `Formula.Realize`. -/
theorem Formula.realize_def {L : Language.{u, v}} {M : Type w} [L.Structure M] {m₁ m₂ : ℕ}
    (φ : Formula L m₁ m₂) (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) :
    φ.Realize v₁ v₂ ↔ BoundedFormula.Realize φ v₁ v₂ Fin.elim0 Fin.elim0 := Iff.rfl

/-- Satisfaction of a closed WMSO sentence `σ : Sentence L` in an `L`-structure `M`. -/
def Sentence.Realize {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (σ : Sentence L) : Prop :=
  @Formula.Realize L M _ 0 0 σ Fin.elim0 Fin.elim0

/-- Definitional unfolding of `Sentence.Realize`. -/
theorem Sentence.realize_def {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (σ : Sentence L) :
    Sentence.Realize M σ ↔
      BoundedFormula.Realize (M := M) σ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :=
  Iff.rfl

/-- The complete Weak Monadic Second-Order theory of an `L`-structure `M`. -/
def completeTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] : Set (Sentence L) :=
  {σ : Sentence L | Sentence.Realize M σ}

/-- Definitional unfolding of `WMSO.completeTheory`. -/
theorem completeTheory_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    completeTheory L M = {σ : Sentence L | Sentence.Realize M σ} := rfl

/-- Membership in `WMSO.completeTheory L M` is WMSO sentence satisfaction in `M`. -/
@[simp, grind =]
theorem mem_completeTheory_iff (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (σ : Sentence L) :
    σ ∈ completeTheory L M ↔ Sentence.Realize M σ := Iff.rfl

end FirstOrder.Language.WMSO

/-! ### 3. Two-Sorted and Unified Single-Sorted Reduction + Interpretation Transfer -/

namespace FirstOrder.Language

open FirstOrder.MSLanguage

universe u v w u₂ v₂ w₁ w₂

/-- Function symbols of the two-sorted WMSO language over `Bool`: each `n`-ary function symbol of
`L` acts on the element sort `false`. -/
inductive WMSOFunc (L : Language.{u, v}) : (n : ℕ) → (Fin n → Bool) → Bool → Type u
  /-- Lifting of an `n`-ary `L`-function symbol to sort `false`. -/
  | fo {n : ℕ} (f : L.Functions n) : WMSOFunc L n (fun _ ↦ false) false

/-- Relation symbols of the two-sorted WMSO language over `Bool`: each `n`-ary relation symbol of
`L` acts on sort `false`, together with the binary membership relation `mem` of sort profile
`![false, true]`. -/
inductive WMSORel (L : Language.{u, v}) : (n : ℕ) → (Fin n → Bool) → Type v
  /-- Lifting of an `n`-ary `L`-relation symbol to sort `false`. -/
  | fo {n : ℕ} (R : L.Relations n) : WMSORel L n (fun _ ↦ false)
  /-- Binary element-in-finite-set membership relation of signature `![false, true]`. -/
  | mem : WMSORel L 2 ![false, true]

/-- Two-sorted multi-sorted language `L.wmsoTwoSorted : FirstOrder.MSLanguage Bool` associated to
a single-sorted language `L`: sort `false` carries the functions and relations of `L`, and sort
`true` adds the binary membership relation `memRel : Relations 2 ![false, true]`. -/
def wmsoTwoSorted (L : Language.{u, v}) : FirstOrder.MSLanguage.{u, v, 0} Bool where
  Functions := WMSOFunc L
  Relations := WMSORel L

/-- Single-sorted relational unification `L.wmsoUnified := L.wmsoTwoSorted.unifySorts` of the
two-sorted WMSO language. -/
abbrev wmsoUnified (L : Language.{u, v}) : FirstOrder.Language.{0, max u v} :=
  L.wmsoTwoSorted.unifySorts

/-- Definitional unfolding of `L.wmsoUnified`. -/
theorem wmsoUnified_def (L : Language.{u, v}) :
    L.wmsoUnified = L.wmsoTwoSorted.unifySorts := rfl

namespace WMSO

/-- The binary membership relation symbol `memRel : L.wmsoTwoSorted.Relations 2 ![false, true]`. -/
def memRel (L : Language.{u, v}) : L.wmsoTwoSorted.Relations 2 ![false, true] :=
  WMSORel.mem

/-- Canonical two-sorted `L.wmsoTwoSorted`-structure on `Bool.rec M (Finset M)`: sort `false`
carries the `L`-structure on `M`, and sort `true` carries `Finset M` with set membership. -/
@[instance_reducible]
def msStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.wmsoTwoSorted.MSStructure (Bool.rec M (Finset M)) where
  funMap {n σ s} f :=
    match n, σ, s, f with
    | _, _, _, .fo f => fun xs ↦ Structure.funMap f xs
  relMap {n σ} R :=
    match n, σ, R with
    | _, _, .fo R => {xs | Structure.RelMap R xs}
    | _, _, .mem => {xs | (xs ⟨0, by decide⟩ : M) ∈ (xs ⟨1, by decide⟩ : Finset M)}

/-- Canonical `L.wmsoTwoSorted.MSStructure` instance on `Bool.rec M (Finset M)`. -/
instance instMSStructureWMSO (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.wmsoTwoSorted.MSStructure (Bool.rec M (Finset M)) :=
  msStructure L M

/-- Evaluation of lifted function symbols in `WMSO.msStructure L M`. -/
@[simp]
theorem msStructure_funMap_fo {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    MSStructure.funMap (L := L.wmsoTwoSorted) (M := Bool.rec M (Finset M))
      (WMSOFunc.fo f) xs = Structure.funMap f xs := rfl

/-- Evaluation of lifted relation symbols in `WMSO.msStructure L M`. -/
@[simp]
theorem msStructure_relMap_fo {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (xs ∈ MSStructure.relMap (L := L.wmsoTwoSorted) (M := Bool.rec M (Finset M))
      (WMSORel.fo R)) ↔ Structure.RelMap R xs := Iff.rfl

/-- Evaluation of the binary membership relation `memRel L` in `WMSO.msStructure L M`. -/
@[simp]
theorem msStructure_relMap_mem {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (xs : ∀ i : Fin 2, Bool.rec M (Finset M) (![false, true] i)) :
    (xs ∈ (MSStructure.relMap (L := L.wmsoTwoSorted) (M := Bool.rec M (Finset M))
      (memRel L) : Set (∀ i : Fin 2, Bool.rec M (Finset M) (![false, true] i)))) ↔
      (xs ⟨0, by decide⟩ : M) ∈ (xs ⟨1, by decide⟩ : Finset M) := Iff.rfl

/-- Disjoint-union carrier `Σ b : Bool, Bool.rec M (Finset M) b` of the unified single-sorted
WMSO structure associated to `M`. -/
abbrev UnifiedCarrier (M : Type w) : Type w :=
  Σ b : Bool, Bool.rec M (Finset M) b

/-- Translates a first-order `L`-term over `Fin m₁ ⊕ Fin k₁` into a sort-`false` term in
`L.wmsoTwoSorted` given an embedding `f₁ : Fin k₁ → BVar Γ false` of bound element variables. -/
def toMSTerm {L : Language.{u, v}} {m₁ m₂ k₁ : ℕ} {Γ : List Bool}
    (f₁ : Fin k₁ → BVar Γ false) :
    L.Term (Fin m₁ ⊕ Fin k₁) →
      L.wmsoTwoSorted.MSTerm (fun b ↦ Bool.rec (Fin m₁) (Fin m₂) b ⊕ BVar Γ b) false
  | .var (Sum.inl i) => .var (Sum.inl i)
  | .var (Sum.inr j) => .var (Sum.inr (f₁ j))
  | .func f ts => .func (.fo f) (fun i ↦ toMSTerm f₁ (ts i))

/-- Combines free element and finite-set valuations into a `Bool`-indexed valuation. -/
def elimFree {M : Type w} {m₁ m₂ : ℕ} (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) :
    ∀ b : Bool, Bool.rec (Fin m₁) (Fin m₂) b → Bool.rec M (Finset M) b
  | false => v₁
  | true => v₂

private lemma realize_toMSTerm {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m₁ m₂ k₁ : ℕ} {Γ : List Bool} (f₁ : Fin k₁ → BVar Γ false)
    (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) (xs₁ : Fin k₁ → M)
    (xs : ∀ ⦃b⦄, BVar Γ b → Bool.rec M (Finset M) b)
    (h₁ : ∀ i : Fin k₁, xs (f₁ i) = xs₁ i) (t : L.Term (Fin m₁ ⊕ Fin k₁)) :
    @MSTerm.realize Bool L.wmsoTwoSorted (Bool.rec M (Finset M)) (instMSStructureWMSO L M)
        (fun b ↦ Bool.rec (Fin m₁) (Fin m₂) b ⊕ BVar Γ b)
        (fun b ↦ Sum.elim (elimFree v₁ v₂ b) (@xs b)) false (toMSTerm (m₂ := m₂) f₁ t) =
      t.realize (Sum.elim v₁ xs₁) := by
  induction t with
  | var x =>
    cases x with
    | inl i => rfl
    | inr j => exact h₁ j
  | func f ts ih =>
    simp only [toMSTerm, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext ih)

/-- Translates a WMSO bounded formula into `L.wmsoTwoSorted.MSBoundedFormula` over an arbitrary
two-sorted bound context `Γ : List Bool` equipped with bound-variable embeddings `f₁` and `f₂`. -/
def BoundedFormula.toMSBoundedFormulaAux {L : Language.{u, v}} {m₁ m₂ : ℕ} :
    ∀ {k₁ k₂ : ℕ} {Γ : List Bool},
      (Fin k₁ → BVar Γ false) → (Fin k₂ → BVar Γ true) →
      BoundedFormula L m₁ m₂ k₁ k₂ →
      L.wmsoTwoSorted.MSBoundedFormula (Bool.rec (Fin m₁) (Fin m₂)) Γ
  | _, _, _, _, _, .falsum => .falsum
  | _, _, _, f₁, _, .equal t₁ t₂ => .equal (toMSTerm f₁ t₁) (toMSTerm f₁ t₂)
  | _, _, _, f₁, _, .rel R ts => .rel (.fo R) (fun i ↦ toMSTerm f₁ (ts i))
  | _, _, _, f₁, f₂, .mem t X =>
    let xTerm : L.wmsoTwoSorted.MSTerm _ true :=
      match X with
      | Sum.inl j => .var (Sum.inl j)
      | Sum.inr j => .var (Sum.inr (f₂ j))
    let args : ∀ i : Fin 2,
        L.wmsoTwoSorted.MSTerm (fun b ↦ Bool.rec (Fin m₁) (Fin m₂) b ⊕ BVar _ b)
          (![false, true] i) :=
      fun i ↦ match i with
      | ⟨0, _⟩ => toMSTerm f₁ t
      | ⟨1, _⟩ => xTerm
    .rel (memRel L) args
  | _, _, _, f₁, f₂, .imp φ₁ φ₂ =>
    .imp (φ₁.toMSBoundedFormulaAux f₁ f₂) (φ₂.toMSBoundedFormulaAux f₁ f₂)
  | _, _, _, f₁, f₂, .allFO φ =>
    .all false (φ.toMSBoundedFormulaAux
      (Fin.snoc (fun i ↦ (f₁ i).succ) .zero) (fun j ↦ (f₂ j).succ))
  | _, _, _, f₁, f₂, .allSO φ =>
    .all true (φ.toMSBoundedFormulaAux
      (fun i ↦ (f₁ i).succ) (Fin.snoc (fun j ↦ (f₂ j).succ) .zero))

private lemma realize_msMem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Bool → Type*} {Γ : List Bool}
    (v : ∀ b, α b → Bool.rec M (Finset M) b)
    (xs : ∀ ⦃b⦄, BVar Γ b → Bool.rec M (Finset M) b)
    (t : L.wmsoTwoSorted.MSTerm (fun b ↦ α b ⊕ BVar Γ b) false)
    (X : L.wmsoTwoSorted.MSTerm (fun b ↦ α b ⊕ BVar Γ b) true) :
    @MSBoundedFormula.Realize Bool L.wmsoTwoSorted (Bool.rec M (Finset M))
        (instMSStructureWMSO L M) α Γ
        (.rel (memRel L) (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => X)) v xs ↔
      t.realize (fun b ↦ Sum.elim (v b) (@xs b)) ∈
        X.realize (fun b ↦ Sum.elim (v b) (@xs b)) :=
  Iff.rfl

private lemma realize_toMSBoundedFormulaAux_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m₁ m₂ : ℕ} :
    ∀ {k₁ k₂ : ℕ} {Γ : List Bool}
      (f₁ : Fin k₁ → BVar Γ false) (f₂ : Fin k₂ → BVar Γ true)
      (φ : BoundedFormula L m₁ m₂ k₁ k₂)
      (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M)
      (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → Finset M)
      (xs : ∀ ⦃b⦄, BVar Γ b → Bool.rec M (Finset M) b),
      (∀ i : Fin k₁, xs (f₁ i) = xs₁ i) →
      (∀ j : Fin k₂, xs (f₂ j) = xs₂ j) →
      (φ.Realize v₁ v₂ xs₁ xs₂ ↔
        @MSBoundedFormula.Realize Bool L.wmsoTwoSorted (Bool.rec M (Finset M))
          (instMSStructureWMSO L M) (Bool.rec (Fin m₁) (Fin m₂)) Γ
          (φ.toMSBoundedFormulaAux f₁ f₂) (elimFree v₁ v₂) xs)
  | _, _, _, _, _, .falsum, _, _, _, _, _, _, _ => Iff.rfl
  | _, _, _, f₁, _, .equal t₁ t₂, v₁, v₂, xs₁, _, xs, h₁, _ => by
    simp only [BoundedFormula.Realize, BoundedFormula.toMSBoundedFormulaAux,
      MSBoundedFormula.realize_equal]
    rw [realize_toMSTerm f₁ v₁ v₂ xs₁ xs h₁ t₁, realize_toMSTerm f₁ v₁ v₂ xs₁ xs h₁ t₂]
  | _, _, _, f₁, _, .rel R ts, v₁, v₂, xs₁, _, xs, h₁, _ => by
    change Structure.RelMap R (fun i ↦ (ts i).realize (Sum.elim v₁ xs₁)) ↔
      Structure.RelMap R (fun i ↦
        @MSTerm.realize Bool L.wmsoTwoSorted (Bool.rec M (Finset M)) (instMSStructureWMSO L M)
          _ (fun b ↦ Sum.elim (elimFree v₁ v₂ b) (@xs b)) false (toMSTerm (m₂ := m₂) f₁ (ts i)))
    simp_rw [realize_toMSTerm f₁ v₁ v₂ xs₁ xs h₁]
  | _, _, _, f₁, f₂, .mem t X, v₁, v₂, xs₁, xs₂, xs, h₁, h₂ => by
    dsimp only [BoundedFormula.toMSBoundedFormulaAux]
    rw [realize_msMem, realize_toMSTerm f₁ v₁ v₂ xs₁ xs h₁ t]
    rcases X with j | j
    · rfl
    · exact iff_of_eq (congrArg (_ ∈ ·) (h₂ j).symm)
  | _, _, _, f₁, f₂, .imp φ₁ φ₂, v₁, v₂, xs₁, xs₂, xs, h₁, h₂ =>
    imp_congr
      (realize_toMSBoundedFormulaAux_iff f₁ f₂ φ₁ v₁ v₂ xs₁ xs₂ xs h₁ h₂)
      (realize_toMSBoundedFormulaAux_iff f₁ f₂ φ₂ v₁ v₂ xs₁ xs₂ xs h₁ h₂)
  | k₁, _, _, f₁, f₂, .allFO φ, v₁, v₂, xs₁, xs₂, xs, h₁, h₂ => by
    simp only [BoundedFormula.Realize, BoundedFormula.toMSBoundedFormulaAux,
      MSBoundedFormula.realize_all]
    refine forall_congr' fun x ↦ ?_
    refine realize_toMSBoundedFormulaAux_iff
      (Fin.snoc (fun i ↦ (f₁ i).succ) .zero) (fun j ↦ (f₂ j).succ)
      φ v₁ v₂ (Fin.snoc xs₁ x) xs₂ (BVar.cons x xs) ?_ (fun j ↦ h₂ j)
    intro i
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · simp
    · simp [h₁ i₀]
  | _, k₂, _, f₁, f₂, .allSO φ, v₁, v₂, xs₁, xs₂, xs, h₁, h₂ => by
    simp only [BoundedFormula.Realize, BoundedFormula.toMSBoundedFormulaAux,
      MSBoundedFormula.realize_all]
    refine forall_congr' fun X ↦ ?_
    refine realize_toMSBoundedFormulaAux_iff
      (fun i ↦ (f₁ i).succ) (Fin.snoc (fun j ↦ (f₂ j).succ) .zero)
      φ v₁ v₂ xs₁ (Fin.snoc xs₂ X) (BVar.cons X xs) (fun i ↦ h₁ i) ?_
    intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp
    · simp [h₂ j₀]

/-- Canonical two-sorted bound-variable context `List.replicate k₂ true ++ List.replicate k₁ false`
for translating `WMSO.BoundedFormula L m₁ m₂ k₁ k₂`. -/
abbrev msContext (k₁ k₂ : ℕ) : List Bool :=
  List.replicate k₂ true ++ List.replicate k₁ false

/-- Definitional unfolding of `WMSO.msContext`. -/
theorem msContext_def (k₁ k₂ : ℕ) :
    msContext k₁ k₂ = List.replicate k₂ true ++ List.replicate k₁ false := rfl

/-- Canonical embedding `Fin k → BVar (List.replicate k s) s`. -/
def bvarReplicate : (k : ℕ) → (s : Bool) → Fin k → BVar (List.replicate k s) s
  | 0, _ => Fin.elim0
  | _ + 1, s => Fin.snoc (fun i ↦ (bvarReplicate _ s i).succ) .zero

/-- Weakening of a bound variable along list append on the left. -/
def bvarAppendLeft : ∀ (Γ₁ : List Bool) {Γ₂ : List Bool} {s : Bool},
    BVar Γ₂ s → BVar (Γ₁ ++ Γ₂) s
  | [], _, _, v => v
  | _ :: Γ₁', _, _, v => (bvarAppendLeft Γ₁' v).succ

/-- Weakening of a bound variable along list append on the right. -/
def bvarAppendRight : ∀ {Γ₁ : List Bool} (Γ₂ : List Bool) {s : Bool},
    BVar Γ₁ s → BVar (Γ₁ ++ Γ₂) s
  | _ :: _, _, _, .zero => .zero
  | _ :: _, Γ₂, _, .succ v => (bvarAppendRight Γ₂ v).succ

/-- Translates a WMSO bounded formula `φ : BoundedFormula L m₁ m₂ k₁ k₂` into a two-sorted
multi-sorted bounded formula in `L.wmsoTwoSorted`. -/
def BoundedFormula.toMSBoundedFormula {L : Language.{u, v}} {m₁ m₂ k₁ k₂ : ℕ}
    (φ : BoundedFormula L m₁ m₂ k₁ k₂) :
    L.wmsoTwoSorted.MSBoundedFormula (Bool.rec (Fin m₁) (Fin m₂)) (msContext k₁ k₂) :=
  φ.toMSBoundedFormulaAux
    (fun i ↦ bvarAppendLeft (List.replicate k₂ true) (bvarReplicate k₁ false i))
    (fun j ↦ bvarAppendRight (List.replicate k₁ false) (bvarReplicate k₂ true j))

/-- Free-variable elimination map for closed WMSO sentences. -/
def elimEmptyFree : ∀ b : Bool, Bool.rec (Fin 0) (Fin 0) b → Empty
  | false => Fin.elim0
  | true => Fin.elim0

/-- Translates a closed WMSO sentence `σ : Sentence L` into a two-sorted sentence in
`L.wmsoTwoSorted.MSSentence`. -/
def Sentence.toMSSentence {L : Language.{u, v}} (σ : Sentence L) :
    L.wmsoTwoSorted.MSSentence :=
  σ.toMSBoundedFormula.relabelFree elimEmptyFree

/-- Translates a closed WMSO sentence `σ : Sentence L` into a single-sorted sentence in the
unified relational language `L.wmsoUnified := L.wmsoTwoSorted.unifySorts`. -/
def Sentence.toUnified {L : Language.{u, v}} (σ : Sentence L) :
    L.wmsoUnified.Sentence :=
  FirstOrder.MSLanguage.MSSentence.unifySorts σ.toMSSentence

/-- Definitional unfolding of `WMSO.Sentence.toUnified`. -/
theorem Sentence.toUnified_def {L : Language.{u, v}} (σ : Sentence L) :
    σ.toUnified = FirstOrder.MSLanguage.MSSentence.unifySorts σ.toMSSentence := rfl

/-- Satisfaction equivalence between a WMSO formula `φ : Formula L m₁ m₂` and its two-sorted
translation `φ.toMSBoundedFormula`. -/
theorem Formula.realize_toMSBoundedFormula_iff {L : Language.{u, v}}
    (M : Type w) [L.Structure M] {m₁ m₂ : ℕ}
    (φ : Formula L m₁ m₂) (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) :
    φ.Realize v₁ v₂ ↔
      φ.toMSBoundedFormula.Realize (elimFree v₁ v₂) BVar.elimNil :=
  realize_toMSBoundedFormulaAux_iff _ _ φ v₁ v₂ Fin.elim0 Fin.elim0 BVar.elimNil
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)

/-- Satisfaction equivalence between a WMSO sentence `σ : Sentence L` and its two-sorted
translation `σ.toMSSentence`. -/
theorem Sentence.realize_toMSSentence_iff {L : Language.{u, v}}
    (M : Type w) [L.Structure M] (σ : Sentence L) :
    Sentence.Realize M σ ↔ (Bool.rec M (Finset M) ⊨ σ.toMSSentence) := by
  rw [Sentence.realize_def, MSSentence.realize_iff, Sentence.toMSSentence,
    MSBoundedFormula.realize_relabelFree]
  refine (realize_toMSBoundedFormulaAux_iff _ _ σ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    BVar.elimNil (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)).trans
    (iff_of_eq (congrArg₂ _ ?_ rfl))
  funext b i; cases b <;> exact Fin.elim0 i

/-- Satisfaction equivalence between a WMSO sentence `σ : Sentence L` and its single-sorted
unified translation `σ.toUnified` over `WMSO.UnifiedCarrier M`. -/
@[grind =]
theorem Sentence.realize_toUnified_iff {L : Language.{u, v}}
    (M : Type w) [L.Structure M] (σ : Sentence L) :
    Sentence.Realize M σ ↔ σ.toUnified.Realize (UnifiedCarrier M) :=
  (Sentence.realize_toMSSentence_iff M σ).trans
    (MSSentence.realize_unifySorts_iff σ.toMSSentence).symm

/-- **WMSO Interpretation Transfer**: given any first-order interpretation `I` of the unified
WMSO structure `(L.wmsoUnified, UnifiedCarrier M)` inside an `L₂`-structure `N` over parameters
`A : Set N`, a WMSO sentence `σ : WMSO.Sentence L` holds in `M` if and only if its first-order
translation `I.translateSentence σ.toUnified` holds in `N`. -/
theorem Sentence.realize_translate_iff {L : Language.{u, v}} {L₂ : Language.{u₂, v₂}}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L₂.Structure N] {A : Set N}
    (I : FirstOrder.Language.Interpretation L.wmsoUnified (UnifiedCarrier M) L₂ N A)
    (σ : Sentence L) :
    Sentence.Realize M σ ↔ (I.translateSentence σ.toUnified).Realize N :=
  (Sentence.realize_toUnified_iff M σ).trans (I.realize_translateSentence_iff σ.toUnified).symm

end WMSO

end FirstOrder.Language

/-! ### 4. Concrete Positive and Negative Witnesses -/

private def ratOrderHomUnitsIso : (ℚ ≃o ℚ) ≃* Units (ℚ →o ℚ) where
  toFun e := ⟨⟨e, e.monotone⟩, ⟨e.symm, e.symm.monotone⟩,
    OrderHom.ext _ _ (funext e.apply_symm_apply),
    OrderHom.ext _ _ (funext e.symm_apply_apply)⟩
  invFun u :=
    { toFun := (u : ℚ →o ℚ)
      invFun := (↑u⁻¹ : ℚ →o ℚ)
      left_inv := DFunLike.congr_fun u.inv_val
      right_inv := DFunLike.congr_fun u.val_inv
      map_rel_iff' := by
        intro a b
        refine ⟨fun h ↦ ?_, fun h ↦ (u : ℚ →o ℚ).mono h⟩
        have h' := (↑u⁻¹ : ℚ →o ℚ).mono h
        have ha : (↑u⁻¹ : ℚ →o ℚ) ((u : ℚ →o ℚ) a) = a := DFunLike.congr_fun u.inv_val a
        have hb : (↑u⁻¹ : ℚ →o ℚ) ((u : ℚ →o ℚ) b) = b := DFunLike.congr_fun u.inv_val b
        change (↑u⁻¹ : ℚ →o ℚ) ((u : ℚ →o ℚ) a) ≤ (↑u⁻¹ : ℚ →o ℚ) ((u : ℚ →o ℚ) b) at h'
        rwa [ha, hb] at h' }
  left_inv e := OrderIso.ext rfl
  right_inv u := Units.ext (OrderHom.ext _ _ rfl)
  map_mul' _ _ := Units.ext (OrderHom.ext _ _ rfl)

namespace FirstOrder.Language

section OrderUnitsWitness

attribute [local instance] TauCeti.Group.structureOfGroup MonoidTerm.structureOfMonoid

/-- Positive witness for `EmptyInterpretable.ofUnitsIso`: the order-automorphism group `ℚ ≃o ℚ`
is $\emptyset$-interpretable in `Language.group` inside the monoid `ℚ →o ℚ` in
`Language.monoid`. -/
theorem emptyInterpretable_orderIso_rat :
    EmptyInterpretable Language.group (ℚ ≃o ℚ) Language.monoid (ℚ →o ℚ) :=
  EmptyInterpretable.ofUnitsIso ratOrderHomUnitsIso

/-- Positive witness for `Interpretable.ofUnitsIso`: `ℚ ≃o ℚ` is interpretable with parameters
inside `ℚ →o ℚ`. -/
theorem interpretable_orderIso_rat :
    Interpretable Language.group (ℚ ≃o ℚ) Language.monoid (ℚ →o ℚ) :=
  Interpretable.ofUnitsIso ratOrderHomUnitsIso

end OrderUnitsWitness

namespace WMSO

section OrderSeparationWitnesses

universe u v w

attribute [local instance] Language.orderStructure

/-- WMSO sentence `∃ X, ∀ x, x ∈ X` asserting that there is a finite subset containing all
elements of the structure (which holds iff the carrier is finite). -/
def finiteUniverseSentence (L : Language.{u, v}) : Sentence L :=
  BoundedFormula.exSO (BoundedFormula.allFO
    (BoundedFormula.mem (Term.var (Sum.inr (0 : Fin 1))) (Sum.inr (0 : Fin 1))))

/-- Definitional unfolding of `WMSO.finiteUniverseSentence`. -/
theorem finiteUniverseSentence_def (L : Language.{u, v}) :
    finiteUniverseSentence L =
      BoundedFormula.exSO (BoundedFormula.allFO
        (BoundedFormula.mem (Term.var (Sum.inr (0 : Fin 1))) (Sum.inr (0 : Fin 1)))) :=
  rfl

/-- `WMSO.finiteUniverseSentence L` holds in an `L`-structure `M` iff `M` is finite. -/
@[simp]
theorem realize_finiteUniverseSentence_iff (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Sentence.Realize M (finiteUniverseSentence L) ↔ Finite M := by
  simp only [finiteUniverseSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_exSO, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
  refine ⟨fun ⟨X, hX⟩ ↦ Finite.of_injective (fun x ↦ (⟨x, hX x⟩ : X))
    (fun _ _ h ↦ Subtype.ext_iff.mp h), fun hfin ↦ ?_⟩
  let := Fintype.ofFinite M
  exact ⟨Finset.univ, fun x ↦ Finset.mem_univ x⟩

/-- Positive finiteness witness: `Fin 2` satisfies `finiteUniverseSentence Language.order`. -/
theorem realize_finiteUniverseSentence_fin_two :
    Sentence.Realize (Fin 2) (finiteUniverseSentence Language.order) :=
  (realize_finiteUniverseSentence_iff Language.order (Fin 2)).mpr inferInstance

/-- Negative finiteness witness: `ℚ` does not satisfy `finiteUniverseSentence Language.order`. -/
theorem not_realize_finiteUniverseSentence_rat :
    ¬ Sentence.Realize ℚ (finiteUniverseSentence Language.order) := by
  rw [realize_finiteUniverseSentence_iff]
  exact not_finite_iff_infinite.mpr inferInstance

/-- Strict-inequality formula `t₁ ≤ t₂ ∧ ¬(t₂ ≤ t₁)` in `WMSO.BoundedFormula Language.order`. -/
def ltWM {m₁ m₂ k₁ k₂ : ℕ} (t₁ t₂ : Language.order.Term (Fin m₁ ⊕ Fin k₁)) :
    BoundedFormula Language.order m₁ m₂ k₁ k₂ :=
  (BoundedFormula.rel Language.orderRel.le ![t₁, t₂]).and
    (BoundedFormula.rel Language.orderRel.le ![t₂, t₁]).not

/-- Second-order `Language.order`-WMSO sentence `∀ X, ∃ y, ∀ x, x ∈ X → x < y` expressing that
every finite subset has a strict upper bound. -/
def unboundedFinsetSentence : Sentence Language.order :=
  BoundedFormula.allSO (BoundedFormula.exFO (BoundedFormula.allFO
    ((BoundedFormula.mem (Term.var (Sum.inr (1 : Fin 2))) (Sum.inr (0 : Fin 1))).imp
      (ltWM (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inr (0 : Fin 2)))))))

/-- Definitional unfolding of `WMSO.unboundedFinsetSentence`. -/
theorem unboundedFinsetSentence_def :
    unboundedFinsetSentence =
      BoundedFormula.allSO (BoundedFormula.exFO (BoundedFormula.allFO
        ((BoundedFormula.mem (Term.var (Sum.inr (1 : Fin 2))) (Sum.inr (0 : Fin 1))).imp
          (ltWM (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inr (0 : Fin 2))))))) := rfl

private lemma realize_ltWM {M : Type w} [LinearOrder M] {m₁ m₂ k₁ k₂ : ℕ}
    (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → Finset M) (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → Finset M)
    (t₁ t₂ : Language.order.Term (Fin m₁ ⊕ Fin k₁)) :
    (ltWM (m₂ := m₂) (k₂ := k₂) t₁ t₂).Realize v₁ v₂ xs₁ xs₂ ↔
      t₁.realize (Sum.elim v₁ xs₁) < t₂.realize (Sum.elim v₁ xs₁) := by
  simp only [ltWM, BoundedFormula.realize_and, BoundedFormula.Realize]
  change _ ≤ _ ∧ ¬ (_ ≤ _) ↔ _ < _
  exact lt_iff_le_not_ge.symm

/-- `WMSO.unboundedFinsetSentence` holds in any linear order `M` iff every finite subset `X` of `M`
has a strict upper bound in `M`. -/
theorem realize_unboundedFinsetSentence_iff (M : Type w) [LinearOrder M] :
    Sentence.Realize M unboundedFinsetSentence ↔
      ∀ X : Finset M, ∃ y : M, ∀ x ∈ X, x < y := by
  simp only [unboundedFinsetSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.Realize, realize_ltWM, Term.realize_var, Sum.elim_inr]
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have h02 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h01 : (0 : Fin 1) = Fin.last 0 := rfl
  simp only [h1, h02, h01, Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ X : Finset M, ¬ ∀ y : M, ¬ ∀ x ∈ X, x < y) ↔ _
  simp only [not_forall_not]

/-- Positive witness: `ℚ` satisfies the WMSO sentence `unboundedFinsetSentence`. -/
theorem realize_unboundedFinsetSentence_rat :
    Sentence.Realize ℚ unboundedFinsetSentence := by
  rw [realize_unboundedFinsetSentence_iff]
  intro X
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  · refine ⟨X.max' hne + 1, fun x hx ↦ ?_⟩
    exact lt_of_le_of_lt (X.le_max' x hx) (lt_add_one _)

/-- Negative witness: `Fin 2` does not satisfy `unboundedFinsetSentence` (witnessed by
`Finset.univ`). -/
theorem not_realize_unboundedFinsetSentence_fin_two :
    ¬ Sentence.Realize (Fin 2) unboundedFinsetSentence := by
  rw [realize_unboundedFinsetSentence_iff]
  push Not
  refine ⟨Finset.univ, fun y ↦ ⟨1, Finset.mem_univ _, ?_⟩⟩
  fin_cases y <;> decide

/-- Unified single-sorted positive witness on `WMSO.UnifiedCarrier ℚ`. -/
theorem realize_unboundedFinsetSentence_unified_rat :
    (unboundedFinsetSentence.toUnified).Realize (UnifiedCarrier ℚ) :=
  (Sentence.realize_toUnified_iff ℚ unboundedFinsetSentence).mp
    realize_unboundedFinsetSentence_rat

/-- Unified single-sorted negative witness on `WMSO.UnifiedCarrier (Fin 2)`. -/
theorem not_realize_unboundedFinsetSentence_unified_fin_two :
    ¬ (unboundedFinsetSentence.toUnified).Realize (UnifiedCarrier (Fin 2)) := by
  rw [← Sentence.realize_toUnified_iff]
  exact not_realize_unboundedFinsetSentence_fin_two

/-- The unified single-sorted WMSO structures of `(ℚ, ≤)` and `(Fin 2, ≤)` are not elementarily
equivalent in `Language.order.wmsoUnified`. -/
theorem not_elementarilyEquivalent_rat_fin_two :
    ¬ (UnifiedCarrier ℚ ≅[Language.order.wmsoUnified] UnifiedCarrier (Fin 2)) := by
  intro heq
  exact not_realize_unboundedFinsetSentence_unified_fin_two
    ((heq.realize_sentence unboundedFinsetSentence.toUnified).mp
      realize_unboundedFinsetSentence_unified_rat)

/-- Positive interpretation-transfer witness: `WMSO.Sentence.realize_translate_iff` transfers
`unboundedFinsetSentence` across `Interpretation.refl (∅ : Set (UnifiedCarrier ℚ))`. -/
theorem realize_translate_refl_unboundedFinsetSentence_rat :
    ((Interpretation.refl (L₁ := Language.order.wmsoUnified) (M₁ := UnifiedCarrier ℚ)
        (∅ : Set (UnifiedCarrier ℚ))).translateSentence
      unboundedFinsetSentence.toUnified).Realize (UnifiedCarrier ℚ) :=
  (Sentence.realize_translate_iff
    (Interpretation.refl (L₁ := Language.order.wmsoUnified) (M₁ := UnifiedCarrier ℚ)
      (∅ : Set (UnifiedCarrier ℚ)))
    unboundedFinsetSentence).mp realize_unboundedFinsetSentence_rat

end OrderSeparationWitnesses

end WMSO

end FirstOrder.Language
