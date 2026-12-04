module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Fold

import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Scoped Factors, Commutative Monoid Structure, and Variable Elimination Carriers

This module defines finite-scope assignments (`ProbabilityTheory.ScopeWeb`), scoped factors
(`ProbabilityTheory.Factor`) with values in a type `R` over arbitrary variable index sets `V`
(without `[Fintype V]`), the factor product commutative monoid (`Factor.prod`, `unitFactor`,
`instCommMonoidFactor`), variable marginalization (`Factor.sumOut`), factor degree and alphabet
base bounds (`Factor.degree`, `Factor.base`), factor collections
(`ProbabilityTheory.FactorCollection`), variable elimination (`ProbabilityTheory.varElimStep`,
`ProbabilityTheory.varElim`), and concrete positive and negative carrier witnesses.

## Main declarations

- `ProbabilityTheory.ScopeWeb`, `ProbabilityTheory.ScopeWeb.restrict`,
  `ProbabilityTheory.ScopeWeb.glue`, `ProbabilityTheory.ScopeWeb.cast`,
  `ProbabilityTheory.ScopeWeb.prodEquivOfDisjoint`, `ProbabilityTheory.ScopeWeb.emptyEquiv`.
- `ProbabilityTheory.Factor`, `ProbabilityTheory.Factor.ext`, `ProbabilityTheory.unitFactor`,
  `ProbabilityTheory.Factor.prod`, `ProbabilityTheory.instCommMonoidFactor`,
  `ProbabilityTheory.Factor.prod_assoc`, `ProbabilityTheory.Factor.prod_comm`,
  `ProbabilityTheory.Factor.one_prod`, `ProbabilityTheory.Factor.prod_one`.
- `ProbabilityTheory.Factor.sumOut`, `ProbabilityTheory.Factor.degree`,
  `ProbabilityTheory.Factor.base`, `ProbabilityTheory.Factor.card_scopeWeb_le_base_pow_degree`.
- `ProbabilityTheory.FactorCollection`, `ProbabilityTheory.FactorCollection.vars`,
  `ProbabilityTheory.FactorCollection.withVar`, `ProbabilityTheory.FactorCollection.withoutVar`,
  `ProbabilityTheory.FactorCollection.withVars`, `ProbabilityTheory.FactorCollection.withoutVars`,
  `ProbabilityTheory.FactorCollection.degree`, `ProbabilityTheory.FactorCollection.base`,
  `ProbabilityTheory.FactorCollection.card_scopeWeb_le_base_pow_degree_of_mem`.
- `ProbabilityTheory.varElimStep`, `ProbabilityTheory.varElim`, and concrete `Bool`/`Fin` carrier
  witnesses.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

universe u v w

/-! ### 1. Scope Assignments (`ScopeWeb`) -/

section ScopeWebCore

variable {V : Type u} {W : V → Type v}

/-- An assignment of values in `W v` to every variable `v` in a finite scope `s : Finset V`. -/
abbrev ScopeWeb {V : Type u} (W : V → Type v) (s : Finset V) : Type (max u v) :=
  (x : ↥s) → W x.1

namespace ScopeWeb

/-- Restrict a scope assignment `α : ScopeWeb W t` to a subscope `s ⊆ t`. -/
def restrict {s t : Finset V} (h : s ⊆ t) (α : ScopeWeb W t) : ScopeWeb W s :=
  fun x ↦ α ⟨x.1, h x.2⟩

/-- Definitional unfolding for `ScopeWeb.restrict`. -/
lemma restrict_def {s t : Finset V} (h : s ⊆ t) (α : ScopeWeb W t) :
    α.restrict h = fun (x : ↥s) ↦ α ⟨x.1, h x.2⟩ := by rfl

/-- Evaluation of `ScopeWeb.restrict` at a variable in the subscope. -/
@[simp]
lemma restrict_apply {s t : Finset V} (h : s ⊆ t) (α : ScopeWeb W t) (x : ↥s) :
    α.restrict h x = α ⟨x.1, h x.2⟩ := by rfl

/-- Restricting a scope assignment to its own scope is the identity. -/
@[simp]
lemma restrict_self {s : Finset V} (h : s ⊆ s) (α : ScopeWeb W s) : α.restrict h = α := by rfl

/-- Composition of restrictions along `r ⊆ s ⊆ t`. -/
lemma restrict_restrict {r s t : Finset V} (hrs : r ⊆ s) (hst : s ⊆ t) (α : ScopeWeb W t) :
    (α.restrict hst).restrict hrs = α.restrict (hrs.trans hst) := by rfl

/-- Transport a scope assignment along a scope equality `s = t`. -/
def cast {s t : Finset V} (h : s = t) (α : ScopeWeb W s) : ScopeWeb W t :=
  fun x ↦ α ⟨x.1, h ▸ x.2⟩

/-- Definitional unfolding for `ScopeWeb.cast`. -/
lemma cast_def {s t : Finset V} (h : s = t) (α : ScopeWeb W s) :
    α.cast h = fun (x : ↥t) ↦ α ⟨x.1, h ▸ x.2⟩ := by rfl

/-- Evaluation of `ScopeWeb.cast` along a scope equality `s = t`. -/
@[simp]
lemma cast_apply {s t : Finset V} (h : s = t) (α : ScopeWeb W s) (x : ↥t) :
    α.cast h x = α ⟨x.1, h ▸ x.2⟩ := by rfl

/-- Transporting a scope assignment along a reflexive scope equality is the identity. -/
@[simp]
lemma cast_rfl {s : Finset V} (h : s = s) (α : ScopeWeb W s) : α.cast h = α := by rfl

/-- Composition of scope casts along `r = s = t`. -/
@[simp]
lemma cast_cast {r s t : Finset V} (hrs : r = s) (hst : s = t) (α : ScopeWeb W r) :
    (α.cast hrs).cast hst = α.cast (hrs.trans hst) := by rfl

/-- Glue two scope assignments `α : ScopeWeb W s` and `β : ScopeWeb W t` into an assignment on
`s ∪ t`, taking values from `α` on `s` and from `β` on `t \ s`. -/
def glue [DecidableEq V] {s t : Finset V} (α : ScopeWeb W s) (β : ScopeWeb W t) :
    ScopeWeb W (s ∪ t) :=
  fun x ↦ if hx : x.1 ∈ s then α ⟨x.1, hx⟩
    else β ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩

/-- Definitional unfolding for `ScopeWeb.glue`. -/
lemma glue_def [DecidableEq V] {s t : Finset V} (α : ScopeWeb W s) (β : ScopeWeb W t) :
    α.glue β = fun (x : ↥(s ∪ t)) ↦ if hx : x.1 ∈ s then α ⟨x.1, hx⟩
      else β ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := by rfl

/-- Evaluation of `α.glue β` at a variable belonging to `s`. -/
lemma glue_apply_left [DecidableEq V] {s t : Finset V} (α : ScopeWeb W s) (β : ScopeWeb W t)
    {x : ↥(s ∪ t)} (hx : x.1 ∈ s) : α.glue β x = α ⟨x.1, hx⟩ := by exact dite_eq_left hx

/-- Evaluation of `α.glue β` at a variable outside `s`. -/
lemma glue_apply_right [DecidableEq V] {s t : Finset V} (α : ScopeWeb W s) (β : ScopeWeb W t)
    {x : ↥(s ∪ t)} (hx : x.1 ∉ s) :
    α.glue β x = β ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := by exact dite_eq_right hx

/-- Restricting `α.glue β` back to `s` recovers `α`. -/
@[simp]
lemma restrict_glue_left [DecidableEq V] {s t : Finset V}
    (α : ScopeWeb W s) (β : ScopeWeb W t) :
    (α.glue β).restrict Finset.subset_union_left = α := by
  exact funext fun x ↦ glue_apply_left α β x.2

/-- Restricting `α.glue β` back to `t` recovers `β` whenever `s` and `t` are disjoint. -/
lemma restrict_glue_right_of_disjoint [DecidableEq V] {s t : Finset V} (h : Disjoint s t)
    (α : ScopeWeb W s) (β : ScopeWeb W t) :
    (α.glue β).restrict Finset.subset_union_right = β := by
  exact funext fun x ↦ glue_apply_right α β (Finset.disjoint_right.mp h x.2)

/-- Product equivalence between `ScopeWeb W s × ScopeWeb W t` and `ScopeWeb W (s ∪ t)` when `s`
and `t` are disjoint. -/
def prodEquivOfDisjoint [DecidableEq V] {s t : Finset V} (h : Disjoint s t) :
    ScopeWeb W s × ScopeWeb W t ≃ ScopeWeb W (s ∪ t) where
  toFun p := p.1.glue p.2
  invFun γ := (γ.restrict Finset.subset_union_left, γ.restrict Finset.subset_union_right)
  left_inv p := Prod.ext (restrict_glue_left p.1 p.2) (restrict_glue_right_of_disjoint h p.1 p.2)
  right_inv γ := funext fun x ↦ by
    by_cases hx : x.1 ∈ s
    · simp [glue_apply_left, hx]
    · simp [glue_apply_right, hx]

@[simp]
lemma prodEquivOfDisjoint_apply [DecidableEq V] {s t : Finset V} (h : Disjoint s t)
    (p : ScopeWeb W s × ScopeWeb W t) : prodEquivOfDisjoint h p = p.1.glue p.2 := by rfl

@[simp]
lemma prodEquivOfDisjoint_symm_apply [DecidableEq V] {s t : Finset V} (h : Disjoint s t)
    (γ : ScopeWeb W (s ∪ t)) :
    (prodEquivOfDisjoint h).symm γ =
      (γ.restrict Finset.subset_union_left, γ.restrict Finset.subset_union_right) := by rfl

/-- Equivalence between `ScopeWeb W ∅` and `PUnit`. -/
def emptyEquiv : ScopeWeb W ∅ ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ x := (Finset.notMem_empty x.1 x.2).elim
  left_inv _ := funext fun x ↦ (Finset.notMem_empty x.1 x.2).elim
  right_inv _ := rfl

@[simp]
lemma emptyEquiv_apply (α : ScopeWeb W ∅) : emptyEquiv α = PUnit.unit := by rfl

@[simp]
lemma emptyEquiv_symm_apply (W : V → Type v) (u : PUnit) (x : ↥(∅ : Finset V)) :
    (emptyEquiv (W := W)).symm u x = (Finset.notMem_empty x.1 x.2).elim := by rfl

end ScopeWeb

end ScopeWebCore

/-! ### 2. Factors, Unit Factor, Product, and Commutative Monoid Structure -/

section FactorCore

variable {V : Type u} {W : V → Type v} {R : Type w}

/-- A scoped factor over variable index type `V`, variable alphabets `W`, and value type `R`,
consisting of a finite variable scope `vars : Finset V` and a potential `toFun` on scope
assignments `ScopeWeb W vars`. -/
structure Factor {V : Type u} (W : V → Type v) (R : Type w) : Type (max u v w) where
  /-- The finite scope of variables on which the factor depends. -/
  vars : Finset V
  /-- The potential function evaluated on assignments over `vars`. -/
  toFun : ScopeWeb W vars → R

namespace Factor

/-- Extensionality for `Factor`: two factors are equal if their scopes agree and their potential
functions agree after scope casting. -/
@[ext (iff := false)]
theorem ext {φ ψ : Factor W R} (hvars : φ.vars = ψ.vars)
    (hfun : ∀ α : ScopeWeb W φ.vars, φ.toFun α = ψ.toFun (α.cast hvars)) :
    φ = ψ := by
  rcases φ with ⟨s, f⟩; rcases ψ with ⟨t, g⟩
  dsimp only at hvars hfun; subst hvars; congr 1; exact funext hfun

end Factor

/-- The constant-`1` factor on a given finite scope `s : Finset V`. -/
def unitFactor (W : V → Type v) {R : Type w} [One R] (s : Finset V) : Factor W R where
  vars := s
  toFun _ := 1

/-- Definitional unfolding for `unitFactor`. -/
lemma unitFactor_def (W : V → Type v) {R : Type w} [One R] (s : Finset V) :
    (unitFactor W s : Factor W R) = ⟨s, fun _ ↦ 1⟩ := by rfl

@[simp]
lemma unitFactor_vars (W : V → Type v) {R : Type w} [One R] (s : Finset V) :
    (unitFactor W s (R := R)).vars = s := by rfl

@[simp]
lemma unitFactor_apply (W : V → Type v) {R : Type w} [One R] (s : Finset V)
    (α : ScopeWeb W (unitFactor W s (R := R)).vars) :
    (unitFactor W s (R := R)).toFun α = 1 := by rfl

namespace Factor

/-- Pointwise product of two factors on the union of their scopes. -/
def prod [DecidableEq V] [Mul R] (φ ψ : Factor W R) : Factor W R where
  vars := φ.vars ∪ ψ.vars
  toFun γ :=
    φ.toFun (γ.restrict Finset.subset_union_left) *
      ψ.toFun (γ.restrict Finset.subset_union_right)

/-- Definitional unfolding for `Factor.prod`. -/
lemma prod_def [DecidableEq V] [Mul R] (φ ψ : Factor W R) :
    φ.prod ψ = ⟨φ.vars ∪ ψ.vars, fun γ ↦ φ.toFun (γ.restrict Finset.subset_union_left) *
      ψ.toFun (γ.restrict Finset.subset_union_right)⟩ := by rfl

@[simp]
lemma prod_vars [DecidableEq V] [Mul R] (φ ψ : Factor W R) :
    (φ.prod ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma prod_apply [DecidableEq V] [Mul R] (φ ψ : Factor W R)
    (γ : ScopeWeb W (φ.prod ψ).vars) :
    (φ.prod ψ).toFun γ =
      φ.toFun ((γ.cast (prod_vars φ ψ)).restrict Finset.subset_union_left) *
        ψ.toFun ((γ.cast (prod_vars φ ψ)).restrict Finset.subset_union_right) := by rfl

/-- Associativity of factor multiplication `Factor.prod`. -/
theorem prod_assoc [DecidableEq V] [Semigroup R] (φ ψ χ : Factor W R) :
    (φ.prod ψ).prod χ = φ.prod (ψ.prod χ) := by
  refine Factor.ext (Finset.union_assoc _ _ _) fun α ↦ ?_
  simp only [prod_apply, mul_assoc]; rfl

/-- Commutativity of factor multiplication `Factor.prod`. -/
theorem prod_comm [DecidableEq V] [CommSemigroup R] (φ ψ : Factor W R) :
    φ.prod ψ = ψ.prod φ := by
  refine Factor.ext (Finset.union_comm _ _) fun α ↦ ?_
  simp only [prod_apply, mul_comm]; rfl

/-- Left identity law for `unitFactor W ∅` under `Factor.prod`. -/
theorem one_prod [DecidableEq V] [MulOneClass R] (φ : Factor W R) :
    (unitFactor W ∅).prod φ = φ := by
  refine Factor.ext (Finset.empty_union _) fun α ↦ ?_
  simp only [prod_apply, unitFactor_apply, one_mul]; rfl

/-- Right identity law for `unitFactor W ∅` under `Factor.prod`. -/
theorem prod_one [DecidableEq V] [MulOneClass R] (φ : Factor W R) :
    φ.prod (unitFactor W ∅) = φ := by
  refine Factor.ext (Finset.union_empty _) fun α ↦ ?_
  simp only [prod_apply, unitFactor_apply, mul_one]; rfl

end Factor

/-- Commutative monoid instance on `Factor W R` with identity `unitFactor W ∅` and multiplication
`Factor.prod`. -/
instance instCommMonoidFactor [DecidableEq V] [CommMonoid R] : CommMonoid (Factor W R) where
  one := unitFactor W ∅
  mul := Factor.prod
  mul_assoc := Factor.prod_assoc
  one_mul := Factor.one_prod
  mul_one := Factor.prod_one
  mul_comm := Factor.prod_comm

namespace Factor

/-- Definitional unfolding of `(1 : Factor W R)`. -/
lemma one_def [DecidableEq V] [CommMonoid R] : (1 : Factor W R) = unitFactor W ∅ := by rfl

/-- Definitional unfolding of `(*) : Factor W R → Factor W R → Factor W R`. -/
lemma mul_def [DecidableEq V] [CommMonoid R] (φ ψ : Factor W R) : φ * ψ = φ.prod ψ := by rfl

@[simp]
lemma one_vars [DecidableEq V] [CommMonoid R] : (1 : Factor W R).vars = ∅ := by rfl

@[simp]
lemma one_apply [DecidableEq V] [CommMonoid R] (α : ScopeWeb W (1 : Factor W R).vars) :
    (1 : Factor W R).toFun α = 1 := by rfl

@[simp]
lemma mul_vars [DecidableEq V] [CommMonoid R] (φ ψ : Factor W R) :
    (φ * ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma mul_apply [DecidableEq V] [CommMonoid R] (φ ψ : Factor W R)
    (γ : ScopeWeb W (φ * ψ).vars) :
    (φ * ψ).toFun γ =
      φ.toFun ((γ.cast (mul_vars φ ψ)).restrict Finset.subset_union_left) *
        ψ.toFun ((γ.cast (mul_vars φ ψ)).restrict Finset.subset_union_right) := by rfl

end Factor

end FactorCore

/-! ### 3. Marginalization (`sumOut`), Degree, Base, and Scope Cardinality -/

section SumOutAndDegree

variable {V : Type u} {W : V → Type v} {R : Type w}

namespace Factor

/-- Sum out (marginalize) a finite subset of variables `S : Finset V` from a factor `φ`. -/
def sumOut [DecidableEq V] [∀ v, Fintype (W v)] [AddCommMonoid R]
    (S : Finset V) (φ : Factor W R) : Factor W R where
  vars := φ.vars \ S
  toFun α := ∑ β : ScopeWeb W (φ.vars ∩ S),
    φ.toFun ((α.glue β).cast (Finset.sdiff_union_inter φ.vars S))

/-- Definitional unfolding for `Factor.sumOut`. -/
lemma sumOut_def [DecidableEq V] [∀ v, Fintype (W v)] [AddCommMonoid R]
    (S : Finset V) (φ : Factor W R) :
    φ.sumOut S =
      ⟨φ.vars \ S, fun α ↦ ∑ β : ScopeWeb W (φ.vars ∩ S),
        φ.toFun ((α.glue β).cast (Finset.sdiff_union_inter φ.vars S))⟩ := by rfl

@[simp]
lemma sumOut_vars [DecidableEq V] [∀ v, Fintype (W v)] [AddCommMonoid R]
    (S : Finset V) (φ : Factor W R) : (φ.sumOut S).vars = φ.vars \ S := by rfl

@[simp]
lemma sumOut_apply [DecidableEq V] [∀ v, Fintype (W v)] [AddCommMonoid R]
    (S : Finset V) (φ : Factor W R) (α : ScopeWeb W (φ.sumOut S).vars) :
    (φ.sumOut S).toFun α =
      ∑ β : ScopeWeb W (φ.vars ∩ S),
        φ.toFun (((α.cast (sumOut_vars S φ)).glue β).cast
          (Finset.sdiff_union_inter φ.vars S)) := by rfl

/-- The degree (scope cardinality) of a factor `φ`. -/
def degree (φ : Factor W R) : ℕ := φ.vars.card

/-- Definitional unfolding for `Factor.degree`. -/
lemma degree_def (φ : Factor W R) : φ.degree = φ.vars.card := by rfl

/-- The base (maximum alphabet cardinality over variables in `φ.vars`) of a factor `φ`. -/
def base [∀ v, Fintype (W v)] (φ : Factor W R) : ℕ :=
  φ.vars.sup (fun v ↦ Fintype.card (W v))

/-- Definitional unfolding for `Factor.base`. -/
lemma base_def [∀ v, Fintype (W v)] (φ : Factor W R) :
    φ.base = φ.vars.sup (fun v ↦ Fintype.card (W v)) := by rfl

/-- Upper bound on the number of scope assignments `ScopeWeb W φ.vars` in terms of `φ.base` and
`φ.degree`. -/
theorem card_scopeWeb_le_base_pow_degree [DecidableEq V] [∀ v, Fintype (W v)]
    (φ : Factor W R) :
    Fintype.card (ScopeWeb W φ.vars) ≤ φ.base ^ φ.degree := by
  rw [Fintype.card_pi, Finset.prod_coe_sort φ.vars (fun v ↦ Fintype.card (W v)), degree_def]
  suffices h : ∀ s : Finset V, (∀ v ∈ s, Fintype.card (W v) ≤ φ.base) →
      ∏ v ∈ s, Fintype.card (W v) ≤ φ.base ^ s.card from
    h φ.vars fun v hv ↦ by
      rw [base_def]
      exact Finset.le_sup (f := fun v ↦ Fintype.card (W v)) hv
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
    exact Nat.mul_le_mul (hs a (Finset.mem_insert_self a s))
      (ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv))

end Factor

end SumOutAndDegree

/-! ### 4. Factor Collections and Variable Elimination -/

section FactorCollectionAndElim

variable {V : Type u} {W : V → Type v} {R : Type w}

/-- A multiset collection of scoped factors over `(W, R)`. -/
abbrev FactorCollection {V : Type u} (W : V → Type v) (R : Type w) : Type (max u v w) :=
  Multiset (Factor W R)

namespace FactorCollection

/-- Union of the scopes of all factors in a collection `Γ`. -/
def vars [DecidableEq V] (Γ : FactorCollection W R) : Finset V :=
  (Γ.map Factor.vars).fold (· ∪ ·) ∅

/-- Definitional unfolding for `FactorCollection.vars`. -/
lemma vars_def [DecidableEq V] (Γ : FactorCollection W R) :
    FactorCollection.vars Γ = (Γ.map Factor.vars).fold (· ∪ ·) ∅ := by
  rfl

@[simp]
lemma vars_zero [DecidableEq V] :
    FactorCollection.vars (0 : FactorCollection W R) = ∅ := by simp [vars_def]

@[simp]
lemma vars_cons [DecidableEq V] (φ : Factor W R) (Γ : FactorCollection W R) :
    FactorCollection.vars (φ ::ₘ Γ) = φ.vars ∪ FactorCollection.vars Γ := by simp [vars_def]

@[simp]
lemma vars_add [DecidableEq V] (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.vars (Γ₁ + Γ₂) =
      FactorCollection.vars Γ₁ ∪ FactorCollection.vars Γ₂ := by
  rw [vars_def, vars_def, vars_def, Multiset.map_add, ← Finset.empty_union (∅ : Finset V),
    Multiset.fold_add, Finset.empty_union]

/-- A variable belongs to `Γ.vars` iff it belongs to `φ.vars` for some factor `φ ∈ Γ`. -/
lemma mem_vars_iff [DecidableEq V] {Γ : FactorCollection W R} {v : V} :
    v ∈ FactorCollection.vars Γ ↔ ∃ φ ∈ Γ, v ∈ φ.vars := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | @cons φ Γ ih => simp [ih]

/-- Sub-collection (bucket) of factors in `Γ` whose scope contains `v`. -/
def withVar [DecidableEq V] (v : V) (Γ : FactorCollection W R) : FactorCollection W R :=
  Γ.filter (fun φ ↦ v ∈ φ.vars)

/-- Definitional unfolding for `FactorCollection.withVar`. -/
lemma withVar_def [DecidableEq V] (v : V) (Γ : FactorCollection W R) :
    FactorCollection.withVar v Γ = Γ.filter (fun φ ↦ v ∈ φ.vars) := by rfl

@[simp]
lemma mem_withVar_iff [DecidableEq V] {v : V} {Γ : FactorCollection W R} {φ : Factor W R} :
    φ ∈ FactorCollection.withVar v Γ ↔ φ ∈ Γ ∧ v ∈ φ.vars := by simp [withVar_def]

@[simp]
lemma withVar_zero [DecidableEq V] (v : V) :
    FactorCollection.withVar v (0 : FactorCollection W R) = 0 := by simp [withVar_def]

@[simp]
lemma withVar_cons [DecidableEq V] (v : V) (φ : Factor W R) (Γ : FactorCollection W R) :
    FactorCollection.withVar v (φ ::ₘ Γ) =
      if v ∈ φ.vars then φ ::ₘ FactorCollection.withVar v Γ
      else FactorCollection.withVar v Γ := by
  by_cases h : v ∈ φ.vars <;> simp [withVar_def, h]

@[simp]
lemma withVar_singleton [DecidableEq V] (v : V) (φ : Factor W R) :
    FactorCollection.withVar v ({φ} : FactorCollection W R) =
      if v ∈ φ.vars then {φ} else 0 := by
  by_cases h : v ∈ φ.vars <;> simp [withVar_def, h]

/-- Distributivity of `withVar` over multiset addition. -/
lemma withVar_add [DecidableEq V] (v : V) (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.withVar v (Γ₁ + Γ₂) =
      FactorCollection.withVar v Γ₁ + FactorCollection.withVar v Γ₂ := by simp [withVar_def]

/-- Sub-collection of factors in `Γ` whose scope does not contain `v`. -/
def withoutVar [DecidableEq V] (v : V) (Γ : FactorCollection W R) : FactorCollection W R :=
  Γ.filter (fun φ ↦ v ∉ φ.vars)

/-- Definitional unfolding for `FactorCollection.withoutVar`. -/
lemma withoutVar_def [DecidableEq V] (v : V) (Γ : FactorCollection W R) :
    FactorCollection.withoutVar v Γ = Γ.filter (fun φ ↦ v ∉ φ.vars) := by rfl

@[simp]
lemma mem_withoutVar_iff [DecidableEq V] {v : V} {Γ : FactorCollection W R} {φ : Factor W R} :
    φ ∈ FactorCollection.withoutVar v Γ ↔ φ ∈ Γ ∧ v ∉ φ.vars := by simp [withoutVar_def]

@[simp]
lemma withoutVar_zero [DecidableEq V] (v : V) :
    FactorCollection.withoutVar v (0 : FactorCollection W R) = 0 := by simp [withoutVar_def]

@[simp]
lemma withoutVar_cons [DecidableEq V] (v : V) (φ : Factor W R) (Γ : FactorCollection W R) :
    FactorCollection.withoutVar v (φ ::ₘ Γ) =
      if v ∉ φ.vars then φ ::ₘ FactorCollection.withoutVar v Γ
      else FactorCollection.withoutVar v Γ := by
  by_cases h : v ∉ φ.vars <;> simp [withoutVar_def, h]

@[simp]
lemma withoutVar_singleton [DecidableEq V] (v : V) (φ : Factor W R) :
    FactorCollection.withoutVar v ({φ} : FactorCollection W R) =
      if v ∉ φ.vars then {φ} else 0 := by
  by_cases h : v ∈ φ.vars <;> simp [withoutVar_def, h]

/-- Distributivity of `withoutVar` over multiset addition. -/
lemma withoutVar_add [DecidableEq V] (v : V) (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.withoutVar v (Γ₁ + Γ₂) =
      FactorCollection.withoutVar v Γ₁ + FactorCollection.withoutVar v Γ₂ := by
  simp [withoutVar_def]

/-- Partition of `Γ` into factors mentioning `v` and factors not mentioning `v`. -/
lemma withVar_add_withoutVar [DecidableEq V] (v : V) (Γ : FactorCollection W R) :
    FactorCollection.withVar v Γ + FactorCollection.withoutVar v Γ = Γ := by
  simpa [withVar_def, withoutVar_def] using
    Multiset.filter_add_not (fun φ : Factor W R ↦ v ∈ φ.vars) Γ

/-- Sub-collection of factors in `Γ` whose scope intersects `S`. -/
def withVars [DecidableEq V] (S : Finset V) (Γ : FactorCollection W R) : FactorCollection W R :=
  Γ.filter (fun φ ↦ ¬ Disjoint S φ.vars)

/-- Definitional unfolding for `FactorCollection.withVars`. -/
lemma withVars_def [DecidableEq V] (S : Finset V) (Γ : FactorCollection W R) :
    FactorCollection.withVars S Γ = Γ.filter (fun φ ↦ ¬ Disjoint S φ.vars) := by rfl

@[simp]
lemma mem_withVars_iff [DecidableEq V] {S : Finset V} {Γ : FactorCollection W R}
    {φ : Factor W R} :
    φ ∈ FactorCollection.withVars S Γ ↔ φ ∈ Γ ∧ ∃ v ∈ S, v ∈ φ.vars := by
  simp [withVars_def, Finset.not_disjoint_iff]

/-- Singleton-scope specialization of `FactorCollection.withVars`. -/
lemma withVars_singleton [DecidableEq V] (v : V) (Γ : FactorCollection W R) :
    FactorCollection.withVars {v} Γ = FactorCollection.withVar v Γ := by
  simp [withVars_def, withVar_def]

/-- Distributivity of `withVars` over multiset addition. -/
lemma withVars_add [DecidableEq V] (S : Finset V) (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.withVars S (Γ₁ + Γ₂) =
      FactorCollection.withVars S Γ₁ + FactorCollection.withVars S Γ₂ := by simp [withVars_def]

/-- Sub-collection of factors in `Γ` whose scope is disjoint from `S`. -/
def withoutVars [DecidableEq V] (S : Finset V) (Γ : FactorCollection W R) :
    FactorCollection W R :=
  Γ.filter (fun φ ↦ Disjoint S φ.vars)

/-- Definitional unfolding for `FactorCollection.withoutVars`. -/
lemma withoutVars_def [DecidableEq V] (S : Finset V) (Γ : FactorCollection W R) :
    FactorCollection.withoutVars S Γ = Γ.filter (fun φ ↦ Disjoint S φ.vars) := by rfl

@[simp]
lemma mem_withoutVars_iff [DecidableEq V] {S : Finset V} {Γ : FactorCollection W R}
    {φ : Factor W R} :
    φ ∈ FactorCollection.withoutVars S Γ ↔ φ ∈ Γ ∧ Disjoint S φ.vars := by simp [withoutVars_def]

/-- Singleton-scope specialization of `FactorCollection.withoutVars`. -/
lemma withoutVars_singleton [DecidableEq V] (v : V) (Γ : FactorCollection W R) :
    FactorCollection.withoutVars {v} Γ = FactorCollection.withoutVar v Γ := by
  simp [withoutVars_def, withoutVar_def]

/-- Distributivity of `withoutVars` over multiset addition. -/
lemma withoutVars_add [DecidableEq V] (S : Finset V) (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.withoutVars S (Γ₁ + Γ₂) =
      FactorCollection.withoutVars S Γ₁ + FactorCollection.withoutVars S Γ₂ := by
  simp [withoutVars_def]

/-- Partition of `Γ` into factors intersecting `S` and factors disjoint from `S`. -/
lemma withVars_add_withoutVars [DecidableEq V] (S : Finset V) (Γ : FactorCollection W R) :
    FactorCollection.withVars S Γ + FactorCollection.withoutVars S Γ = Γ := by
  rw [withVars_def, withoutVars_def, add_comm]
  exact Multiset.filter_add_not (fun φ : Factor W R ↦ Disjoint S φ.vars) Γ

/-- Maximum degree across all factors in `Γ` (`0` for the empty collection). -/
def degree (Γ : FactorCollection W R) : ℕ :=
  (Γ.map Factor.degree).fold max 0

/-- Definitional unfolding for `FactorCollection.degree`. -/
lemma degree_def (Γ : FactorCollection W R) :
    FactorCollection.degree Γ = (Γ.map Factor.degree).fold max 0 := by rfl

@[simp]
lemma degree_zero : FactorCollection.degree (0 : FactorCollection W R) = 0 := by simp [degree_def]

@[simp]
lemma degree_cons (φ : Factor W R) (Γ : FactorCollection W R) :
    FactorCollection.degree (φ ::ₘ Γ) = max φ.degree (FactorCollection.degree Γ) := by
  simp [degree_def]

@[simp]
lemma degree_add (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.degree (Γ₁ + Γ₂) =
      max (FactorCollection.degree Γ₁) (FactorCollection.degree Γ₂) := by
  rw [degree_def, degree_def, degree_def, Multiset.map_add, ← Nat.max_zero 0, Multiset.fold_add,
    Nat.max_zero]

/-- Every factor `φ ∈ Γ` has `φ.degree ≤ FactorCollection.degree Γ`. -/
lemma degree_le_of_mem {Γ : FactorCollection W R} {φ : Factor W R} (hφ : φ ∈ Γ) :
    φ.degree ≤ FactorCollection.degree Γ := by
  induction Γ using Multiset.induction_on with
  | empty => simp at hφ
  | @cons ψ Γ ih =>
    rw [Multiset.mem_cons] at hφ; rw [degree_cons]
    rcases hφ with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Maximum alphabet cardinality base across all factors in `Γ` (`0` for the empty collection). -/
def base [∀ v, Fintype (W v)] (Γ : FactorCollection W R) : ℕ :=
  (Γ.map Factor.base).fold max 0

/-- Definitional unfolding for `FactorCollection.base`. -/
lemma base_def [∀ v, Fintype (W v)] (Γ : FactorCollection W R) :
    FactorCollection.base Γ = (Γ.map Factor.base).fold max 0 := by rfl

@[simp]
lemma base_zero [∀ v, Fintype (W v)] :
    FactorCollection.base (0 : FactorCollection W R) = 0 := by simp [base_def]

@[simp]
lemma base_cons [∀ v, Fintype (W v)] (φ : Factor W R) (Γ : FactorCollection W R) :
    FactorCollection.base (φ ::ₘ Γ) = max φ.base (FactorCollection.base Γ) := by simp [base_def]

@[simp]
lemma base_add [∀ v, Fintype (W v)] (Γ₁ Γ₂ : FactorCollection W R) :
    FactorCollection.base (Γ₁ + Γ₂) =
      max (FactorCollection.base Γ₁) (FactorCollection.base Γ₂) := by
  rw [base_def, base_def, base_def, Multiset.map_add, ← Nat.max_zero 0, Multiset.fold_add,
    Nat.max_zero]

/-- Every factor `φ ∈ Γ` has `φ.base ≤ FactorCollection.base Γ`. -/
lemma base_le_of_mem [∀ v, Fintype (W v)] {Γ : FactorCollection W R} {φ : Factor W R}
    (hφ : φ ∈ Γ) : φ.base ≤ FactorCollection.base Γ := by
  induction Γ using Multiset.induction_on with
  | empty => simp at hφ
  | @cons ψ Γ ih =>
    rw [Multiset.mem_cons] at hφ; rw [base_cons]
    rcases hφ with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- `FactorCollection.base Γ` equals the supremum of `Fintype.card (W v)` over `v ∈ Γ.vars`. -/
lemma base_eq_vars_sup [DecidableEq V] [∀ v, Fintype (W v)] (Γ : FactorCollection W R) :
    FactorCollection.base Γ = (FactorCollection.vars Γ).sup (fun v ↦ Fintype.card (W v)) := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | @cons φ Γ ih => rw [base_cons, vars_cons, Finset.sup_union, ← ih, Factor.base_def]

/-- Every factor in `Γ` over nonempty variable alphabets has scope assignment space bounded by
`Γ.base ^ Γ.degree`. -/
theorem card_scopeWeb_le_base_pow_degree_of_mem [DecidableEq V] [∀ v, Fintype (W v)]
    [∀ v, Nonempty (W v)] {Γ : FactorCollection W R} {φ : Factor W R} (hφ : φ ∈ Γ) :
    Fintype.card (ScopeWeb W φ.vars) ≤
      (FactorCollection.base Γ) ^ (FactorCollection.degree Γ) := by
  calc Fintype.card (ScopeWeb W φ.vars)
      ≤ φ.base ^ φ.degree := φ.card_scopeWeb_le_base_pow_degree
    _ ≤ (FactorCollection.base Γ) ^ φ.degree := Nat.pow_le_pow_left (base_le_of_mem hφ) _
    _ ≤ (FactorCollection.base Γ) ^ (FactorCollection.degree Γ) := by
      rcases Nat.eq_zero_or_pos (FactorCollection.base Γ) with hb | hb
      · have hzero : ∀ ψ ∈ Γ, ψ.degree = 0 := fun ψ hψ ↦ by
          by_contra hne
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          have hmem : v ∈ FactorCollection.vars Γ := mem_vars_iff.mpr ⟨ψ, hψ, hv⟩
          have hpos : 0 < Fintype.card (W v) := Fintype.card_pos
          have hsup := Finset.le_sup (f := fun v ↦ Fintype.card (W v)) hmem
          rw [← base_eq_vars_sup, hb] at hsup
          omega
        have hΓdeg0 : ∀ Δ : FactorCollection W R, (∀ ψ ∈ Δ, ψ.degree = 0) →
            FactorCollection.degree Δ = 0 := fun Δ hΔ ↦ by
          induction Δ using Multiset.induction_on with
          | empty => simp
          | @cons ψ Δ ih =>
            rw [degree_cons, hΔ ψ (Multiset.mem_cons_self _ _), zero_max]
            exact ih fun χ hχ ↦ hΔ χ (Multiset.mem_cons_of_mem hχ)
        rw [hb, hzero φ hφ, hΓdeg0 Γ hzero]
      · exact Nat.pow_le_pow_right hb (degree_le_of_mem hφ)

end FactorCollection

/-- One step of variable elimination on `v : V`: multiply all factors mentioning `v`, sum out
`{v}`, and retain all remaining factors not mentioning `v`. -/
def varElimStep [DecidableEq V] [∀ v, Fintype (W v)] [CommSemiring R]
    (v : V) (Γ : FactorCollection W R) : FactorCollection W R :=
  Factor.sumOut {v} (FactorCollection.withVar v Γ).prod ::ₘ FactorCollection.withoutVar v Γ

/-- Definitional unfolding for `varElimStep`. -/
lemma varElimStep_def [DecidableEq V] [∀ v, Fintype (W v)] [CommSemiring R]
    (v : V) (Γ : FactorCollection W R) :
    varElimStep v Γ =
      Factor.sumOut {v} (FactorCollection.withVar v Γ).prod ::ₘ
        FactorCollection.withoutVar v Γ := by rfl

/-- Iterated variable elimination along a variable ordering `List V`. -/
def varElim [DecidableEq V] [∀ v, Fintype (W v)] [CommSemiring R] :
    List V → FactorCollection W R → FactorCollection W R
  | [], Γ => Γ
  | v :: vs, Γ => varElim vs (varElimStep v Γ)

@[simp, grind =]
lemma varElim_nil [DecidableEq V] [∀ v, Fintype (W v)] [CommSemiring R]
    (Γ : FactorCollection W R) : varElim [] Γ = Γ := by rfl

@[simp, grind =]
lemma varElim_cons [DecidableEq V] [∀ v, Fintype (W v)] [CommSemiring R]
    (v : V) (vs : List V) (Γ : FactorCollection W R) :
    varElim (v :: vs) Γ = varElim vs (varElimStep v Γ) := by rfl

end FactorCollectionAndElim

/-! ### 5. Concrete Positive and Negative Carrier Witnesses -/

section ConcreteWitnesses

private def pairBoolFactor (a b : Fin 3) (wEq wNe : ℝ) :
    Factor (fun _ : Fin 3 ↦ Bool) ℝ where
  vars := {a, b}
  toFun α :=
    if α ⟨a, Finset.mem_insert_self a {b}⟩ =
        α ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    then wEq else wNe

private lemma pairBoolFactor_vars (a b : Fin 3) (wEq wNe : ℝ) :
    (pairBoolFactor a b wEq wNe).vars = {a, b} := rfl

private lemma pairBoolFactor_apply (a b : Fin 3) (wEq wNe : ℝ)
    (α : ScopeWeb (fun _ : Fin 3 ↦ Bool) (pairBoolFactor a b wEq wNe).vars) :
    (pairBoolFactor a b wEq wNe).toFun α =
      if α ⟨a, Finset.mem_insert_self a {b}⟩ =
          α ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      then wEq else wNe := rfl

/-- A concrete two-factor chain over `Fin 3 → Bool` coupling `{0, 1}` and `{1, 2}` with positive
asymmetric weights. -/
@[expose] def chainElimWitnessCollection : FactorCollection (fun _ : Fin 3 ↦ Bool) ℝ :=
  ({ vars := {(0 : Fin 3), 1}
     toFun := fun α ↦
       if α ⟨0, Finset.mem_insert_self (0 : Fin 3) {1}⟩ =
           α ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 : Fin 3))⟩
       then 3 else 1 } : Factor (fun _ : Fin 3 ↦ Bool) ℝ) ::ₘ
  ({ vars := {(1 : Fin 3), 2}
     toFun := fun α ↦
       if α ⟨1, Finset.mem_insert_self (1 : Fin 3) {2}⟩ =
           α ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3))⟩
       then 2 else 1 } : Factor (fun _ : Fin 3 ↦ Bool) ℝ) ::ₘ 0

/-- Definitional unfolding of `chainElimWitnessCollection`. -/
lemma chainElimWitnessCollection_def :
    chainElimWitnessCollection =
      ({ vars := {(0 : Fin 3), 1}
         toFun := fun α ↦
           if α ⟨0, Finset.mem_insert_self (0 : Fin 3) {1}⟩ =
               α ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 : Fin 3))⟩
           then 3 else 1 } : Factor (fun _ : Fin 3 ↦ Bool) ℝ) ::ₘ
      ({ vars := {(1 : Fin 3), 2}
         toFun := fun α ↦
           if α ⟨1, Finset.mem_insert_self (1 : Fin 3) {2}⟩ =
               α ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3))⟩
           then 2 else 1 } : Factor (fun _ : Fin 3 ↦ Bool) ℝ) ::ₘ 0 := rfl

private lemma chainElimWitnessCollection_eq_pairBoolFactor :
    chainElimWitnessCollection =
      pairBoolFactor 0 1 3 1 ::ₘ pairBoolFactor 1 2 2 1 ::ₘ 0 := rfl

private lemma sum_scopeWeb_singleton_bool {V : Type*} [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (s : Finset V) (v : V) (hv : v ∈ s)
    (f : ScopeWeb (fun _ ↦ Bool) (s ∩ {v}) → R) :
    ∑ β : ScopeWeb (fun _ ↦ Bool) (s ∩ {v}), f β =
      f (fun _ ↦ false) + f (fun _ ↦ true) := by
  have hinter : s ∩ {v} = {v} := Finset.inter_singleton_of_mem hv
  let e : Bool ≃ ScopeWeb (fun _ ↦ Bool) (s ∩ {v}) :=
    { toFun := fun b _ ↦ b
      invFun := fun β ↦ β ⟨v, hinter.symm ▸ Finset.mem_singleton_self v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun β ↦ funext fun x ↦ by
        have hx : x = ⟨v, hinter.symm ▸ Finset.mem_singleton_self v⟩ :=
          Subtype.ext (Finset.mem_singleton.mp (Finset.mem_inter.mp x.2).2)
        rw [hx] }
  rw [← e.sum_comp, Fintype.sum_bool, add_comm]; rfl

private lemma sum_scopeWeb_finTwo_bool {R : Type*} [AddCommMonoid R]
    (s : Finset (Fin 2)) (hs : s = {0, 1}) (f : ScopeWeb (fun _ ↦ Bool) s → R) :
    ∑ β : ScopeWeb (fun _ ↦ Bool) s, f β =
      f (fun x ↦ if x.1 = 0 then false else false) +
        f (fun x ↦ if x.1 = 0 then false else true) +
        f (fun x ↦ if x.1 = 0 then true else false) +
        f (fun x ↦ if x.1 = 0 then true else true) := by
  let e : (Bool × Bool) ≃ ScopeWeb (fun _ ↦ Bool) s :=
    { toFun := fun p x ↦ if x.1 = 0 then p.1 else p.2
      invFun := fun β ↦ (β ⟨0, hs ▸ by decide⟩, β ⟨1, hs ▸ by decide⟩)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun β ↦ funext fun x ↦ by
        by_cases h0 : x.1 = 0
        · rw [show x = ⟨0, hs ▸ by decide⟩ from Subtype.ext h0]; simp
        · have h1 : x.1 = 1 := by omega
          rw [show x = ⟨1, hs ▸ by decide⟩ from Subtype.ext h1]; simp }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]; rw [add_assoc, add_assoc]; ac_rfl

private lemma chainProd_sumOut_apply
    (α : ScopeWeb (fun _ : Fin 3 ↦ Bool)
      ((pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).sumOut {1}).vars) :
    ((pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).sumOut {1}).toFun α =
      (if α ⟨0, by simp [pairBoolFactor_vars]⟩ = false then (3 : ℝ) else 1) *
          (if (false : Bool) = α ⟨2, by simp [pairBoolFactor_vars]⟩ then 2 else 1) +
        (if α ⟨0, by simp [pairBoolFactor_vars]⟩ = true then (3 : ℝ) else 1) *
          (if (true : Bool) = α ⟨2, by simp [pairBoolFactor_vars]⟩ then 2 else 1) := by
  have h1mem : (1 : Fin 3) ∈ (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).vars := by
    simp [pairBoolFactor_vars]
  have h0s : (0 : Fin 3) ∈ (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).vars \ {1} := by
    simp [pairBoolFactor_vars]
  have h1ns : (1 : Fin 3) ∉ (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).vars \ {1} := by
    simp [pairBoolFactor_vars]
  have h2s : (2 : Fin 3) ∈ (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).vars \ {1} := by
    simp [pairBoolFactor_vars]
  have hsum := sum_scopeWeb_singleton_bool
    (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).vars 1 h1mem
    (fun β ↦ (pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1).toFun
      (((α.cast (Factor.sumOut_vars {1} _)).glue β).cast (Finset.sdiff_union_inter _ {1})))
  rw [Factor.sumOut_apply, hsum]
  simp only [Factor.mul_apply, pairBoolFactor_apply, ScopeWeb.restrict_apply,
    ScopeWeb.cast_apply]
  rw [ScopeWeb.glue_apply_left _ _ h0s, ScopeWeb.glue_apply_right _ _ h1ns,
    ScopeWeb.glue_apply_left _ _ h2s, ScopeWeb.glue_apply_left _ _ h0s,
    ScopeWeb.glue_apply_right _ _ h1ns, ScopeWeb.glue_apply_left _ _ h2s]
  rfl

/-- Positive non-empty evaluation witness: eliminating the middle variable `1` from the `Fin 3`
Boolean chain produces a single factor on scope `{0, 2}` evaluating to `7` on agreeing endpoints
and `5` on disagreeing endpoints. -/
theorem exists_varElimStep_chain_witness :
    Nontrivial (Fin 3) ∧
      FactorCollection.vars chainElimWitnessCollection = ({0, 1, 2} : Finset (Fin 3)) ∧
      FactorCollection.degree chainElimWitnessCollection = 2 ∧
      FactorCollection.base chainElimWitnessCollection = 2 ∧
      varElimStep (1 : Fin 3) chainElimWitnessCollection ≠ 0 ∧
      ∃ ψ ∈ varElimStep (1 : Fin 3) chainElimWitnessCollection,
        ∃ hψ : ψ.vars = ({0, 2} : Finset (Fin 3)),
          ∀ α : ScopeWeb (fun _ : Fin 3 ↦ Bool) ψ.vars,
            (α ⟨0, hψ ▸ by decide⟩ = false → α ⟨2, hψ ▸ by decide⟩ = false →
              ψ.toFun α = 7) ∧
            (α ⟨0, hψ ▸ by decide⟩ = false → α ⟨2, hψ ▸ by decide⟩ = true →
              ψ.toFun α = 5) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [chainElimWitnessCollection_eq_pairBoolFactor, FactorCollection.vars_cons,
      FactorCollection.vars_zero, pairBoolFactor_vars]; decide
  · simp only [chainElimWitnessCollection_eq_pairBoolFactor, FactorCollection.degree_cons,
      FactorCollection.degree_zero, Factor.degree_def, pairBoolFactor_vars]; decide
  · simp only [chainElimWitnessCollection_eq_pairBoolFactor, FactorCollection.base_cons,
      FactorCollection.base_zero, Factor.base_def, pairBoolFactor_vars]; decide
  · rw [varElimStep_def]; exact Multiset.cons_ne_zero
  · have hw : FactorCollection.withVar (1 : Fin 3) chainElimWitnessCollection =
        chainElimWitnessCollection := by
      simp [chainElimWitnessCollection_eq_pairBoolFactor, pairBoolFactor_vars]
    have hprod : (FactorCollection.withVar (1 : Fin 3) chainElimWitnessCollection).prod =
        pairBoolFactor 0 1 3 1 * pairBoolFactor 1 2 2 1 := by
      rw [hw, chainElimWitnessCollection_eq_pairBoolFactor, Multiset.prod_cons, Multiset.prod_cons,
        Multiset.prod_zero, mul_one]
    have hψvars : (Factor.sumOut {1}
          (FactorCollection.withVar (1 : Fin 3) chainElimWitnessCollection).prod).vars =
          ({0, 2} : Finset (Fin 3)) := by
      rw [hprod, Factor.sumOut_vars, Factor.mul_vars, pairBoolFactor_vars, pairBoolFactor_vars]
      decide
    refine ⟨Factor.sumOut {1}
        (FactorCollection.withVar (1 : Fin 3) chainElimWitnessCollection).prod,
      by rw [varElimStep_def]; exact Multiset.mem_cons_self _ _, hψvars, fun α ↦ ?_⟩
    have hcongr : ∀ {ξ₁ ξ₂ : Factor (fun _ : Fin 3 ↦ Bool) ℝ} (h : ξ₁ = ξ₂)
        (β : ScopeWeb (fun _ : Fin 3 ↦ Bool) (ξ₁.sumOut {1}).vars),
        (ξ₁.sumOut {1}).toFun β = (ξ₂.sumOut {1}).toFun (β.cast (by rw [h])) := by
      rintro ξ₁ _ rfl β; rfl
    rw [hcongr hprod α, chainProd_sumOut_apply]
    simp only [ScopeWeb.cast_apply]
    constructor <;> · intro h0 h2; rw [h0, h2]; norm_num

/-- Negative/separation witness: multiplying two factors with overlapping scopes `{0, 1}` and
`{1, 2}` over Boolean variables produces a factor whose degree (`3`) and table dimension (`8`)
strictly differ from the additive degree (`4`) and multiplicative tensor dimension (`16`). -/
theorem exists_overlapping_prod_dimension_witness :
    ∃ φ ψ : Factor (fun _ : Fin 3 ↦ Bool) ℝ,
      φ.vars = ({0, 1} : Finset (Fin 3)) ∧
      ψ.vars = ({1, 2} : Finset (Fin 3)) ∧
      ¬ Disjoint φ.vars ψ.vars ∧
      (φ.prod ψ).degree = 3 ∧
      φ.degree + ψ.degree = 4 ∧
      Fintype.card (ScopeWeb (fun _ : Fin 3 ↦ Bool) (φ.prod ψ).vars) = 8 ∧
      Fintype.card (ScopeWeb (fun _ : Fin 3 ↦ Bool) φ.vars) *
        Fintype.card (ScopeWeb (fun _ : Fin 3 ↦ Bool) ψ.vars) = 16 := by
  refine ⟨pairBoolFactor 0 1 3 1, pairBoolFactor 1 2 2 1, rfl, rfl, by decide, ?_, ?_, ?_, ?_⟩
  · simp [Factor.degree_def, Factor.prod_vars, pairBoolFactor_vars]
  · simp [Factor.degree_def, pairBoolFactor_vars]
  · rw [Fintype.card_pi, Finset.prod_coe_sort _ (fun _ : Fin 3 ↦ Fintype.card Bool)]
    simp only [Factor.prod_vars, pairBoolFactor_vars, Fintype.card_bool, Finset.prod_const]
    decide
  · rw [Fintype.card_pi, Fintype.card_pi,
      Finset.prod_coe_sort _ (fun _ : Fin 3 ↦ Fintype.card Bool),
      Finset.prod_coe_sort _ (fun _ : Fin 3 ↦ Fintype.card Bool)]
    simp only [pairBoolFactor_vars, Fintype.card_bool, Finset.prod_const]; decide

/-- Negative/sharpness witness: `Factor.sumOut` over a non-singleton scope can produce values
strictly greater than `1` even when the input factor is a genuine row-stochastic conditional
probability table (`0 ≤ κ ≤ 1` and summing out variable `0` identically yields `1`). -/
theorem exists_sumOut_stochastic_gt_one_witness :
    ∃ κ : Factor (fun _ : Fin 2 ↦ Bool) ℝ,
      κ.vars = ({0, 1} : Finset (Fin 2)) ∧
      (∀ α, 0 ≤ κ.toFun α ∧ κ.toFun α ≤ 1) ∧
      (∀ β : ScopeWeb (fun _ : Fin 2 ↦ Bool) (κ.sumOut {0}).vars,
        (κ.sumOut {0}).toFun β = 1) ∧
      (∀ γ : ScopeWeb (fun _ : Fin 2 ↦ Bool) (κ.sumOut {0, 1}).vars,
        1 < (κ.sumOut {0, 1}).toFun γ) ∧
      (∃ δ : ScopeWeb (fun _ : Fin 2 ↦ Bool) (κ.sumOut {1}).vars,
        1 < (κ.sumOut {1}).toFun δ) := by
  let κ : Factor (fun _ : Fin 2 ↦ Bool) ℝ :=
    { vars := {0, 1}
      toFun := fun α ↦
        if α ⟨0, by decide⟩ = false then
          if α ⟨1, by decide⟩ = false then (3 / 4 : ℝ) else (1 / 2 : ℝ)
        else
          if α ⟨1, by decide⟩ = false then (1 / 4 : ℝ) else (1 / 2 : ℝ) }
  refine ⟨κ, rfl, ?_, ?_, ?_, ?_⟩
  · intro α; dsimp [κ]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · intro β
    have h0 : (0 : Fin 2) ∈ κ.vars := by decide
    have hsum := sum_scopeWeb_singleton_bool κ.vars 0 h0
      (fun γ ↦ κ.toFun (((β.cast (Factor.sumOut_vars {0} κ)).glue γ).cast
        (Finset.sdiff_union_inter κ.vars {0})))
    rw [Factor.sumOut_apply, hsum]; dsimp [κ]
    have h0_left : (0 : Fin 2) ∉ κ.vars \ {0} := by decide
    have h1_left : (1 : Fin 2) ∈ κ.vars \ {0} := by decide
    simp only [ScopeWeb.cast_apply]
    rw [ScopeWeb.glue_apply_right _ _ h0_left, ScopeWeb.glue_apply_left _ _ h1_left,
      ScopeWeb.glue_apply_right _ _ h0_left, ScopeWeb.glue_apply_left _ _ h1_left]
    simp only [ScopeWeb.cast_apply]
    cases β ⟨1, by decide⟩ <;> norm_num
  · intro γ
    have hinter : κ.vars ∩ {0, 1} = ({0, 1} : Finset (Fin 2)) := by decide
    have hsum := sum_scopeWeb_finTwo_bool (κ.vars ∩ {0, 1}) hinter
      (fun β ↦ κ.toFun (((γ.cast (Factor.sumOut_vars {0, 1} κ)).glue β).cast
        (Finset.sdiff_union_inter κ.vars {0, 1})))
    rw [Factor.sumOut_apply, hsum]; dsimp [κ]
    have h0_left : (0 : Fin 2) ∉ κ.vars \ {0, 1} := by decide
    have h1_left : (1 : Fin 2) ∉ κ.vars \ {0, 1} := by decide
    simp only [ScopeWeb.cast_apply]
    repeat first | rw [ScopeWeb.glue_apply_right _ _ h0_left] |
      rw [ScopeWeb.glue_apply_right _ _ h1_left]
    norm_num
  · let δ : ScopeWeb (fun _ : Fin 2 ↦ Bool) (κ.sumOut {1}).vars := fun _ ↦ false
    refine ⟨δ, ?_⟩
    have h1 : (1 : Fin 2) ∈ κ.vars := by decide
    have hsum := sum_scopeWeb_singleton_bool κ.vars 1 h1
      (fun γ ↦ κ.toFun (((δ.cast (Factor.sumOut_vars {1} κ)).glue γ).cast
        (Finset.sdiff_union_inter κ.vars {1})))
    rw [Factor.sumOut_apply, hsum]; dsimp [κ]
    have h0_left : (0 : Fin 2) ∈ κ.vars \ {1} := by decide
    have h1_left : (1 : Fin 2) ∉ κ.vars \ {1} := by decide
    simp only [ScopeWeb.cast_apply]
    rw [ScopeWeb.glue_apply_left _ _ h0_left, ScopeWeb.glue_apply_right _ _ h1_left,
      ScopeWeb.glue_apply_left _ _ h0_left, ScopeWeb.glue_apply_right _ _ h1_left]
    simp only [ScopeWeb.cast_apply, δ]; norm_num

end ConcreteWitnesses

end ProbabilityTheory

end
