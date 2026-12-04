module

public import PaperLib.Algebra.MonoidAction.Free

import Mathlib.Data.Set.Finite.Lattice

/-!
# Equations over Monoid Acts, Consistency, Universal Quotients, and Retracts

This module develops the equational theory of monoid actions over a general scalar monoid `S`
(specializing directly to right `S`-acts via `Sᵐᵒᵖ` and `MulAction.RightEquation`): retracts of
`S`-acts, formal equations over `A` in variables `X`, variable/scalar/constant supports, solutions
and consistency, the universal congruences `ρ_Σ` (`rhoCon`) and `κ_Σ` (`kappaCon`) with quotients
`C(Σ)` (`varQuot`) and `A(Σ)` (`adjQuot`), consistency TFAE and pushout realization
`A ⊔_{B(Σ)} C(Σ) ≃[S] A(Σ)`, the retract and extension criteria for solvability in `A`,
functoriality and variable-support restriction transfer, and separating witnesses over `ℕ`.

## Main declarations

- `MulAction.IsRetractOf`, `MulAction.IsRetract`: retracts of scalar acts and basic closure API.
- `MulAction.Equation`, `MulAction.RightEquation`, `MulAction.Equation.equivTermPair`: equations
  over `A` in `X` and bijection with `((A ⊕ FreeAct S X) × (A ⊕ FreeAct S X)) \ (A × A)`.
- `MulAction.Equation.vars`, `MulAction.Equation.supportVars`, `MulAction.Equation.varCount`,
  `MulAction.Equation.IsConstantFree`, `MulAction.Equation.scalars`,
  `MulAction.Equation.supportScalars`, `MulAction.Equation.constants`,
  `MulAction.Equation.supportConstants`, `MulAction.Equation.mapConst`,
  `MulAction.Equation.mapVar`: supports, variable count, and covariant functoriality.
- `MulAction.Equation.HoldsIn`, `MulAction.Equation.evalHom`, `MulAction.Equation.IsSolutionIn`,
  `MulAction.Equation.IsSolution`, `MulAction.Equation.HasSolution`,
  `MulAction.Equation.IsConsistent`: satisfaction, solutions, retract transfer, and consistency.
- `MulAction.Equation.varRel`, `MulAction.Equation.constRel`, `MulAction.Equation.rhoCon`,
  `MulAction.Equation.varQuot`, `MulAction.Equation.kappaCon`, `MulAction.Equation.adjQuot`,
  `MulAction.Equation.constSubact`, `MulAction.Equation.tauHom`, `MulAction.Equation.nuHom`,
  `MulAction.Equation.varToAdjHom`, `MulAction.Equation.univSol`, `MulAction.Equation.adjQuotDesc`.
- `MulAction.Equation.thetaHom`, `MulAction.Equation.amalgamEquivAdjQuot`,
  `MulAction.Equation.isConsistent_tfae`, `MulAction.Equation.kappaCon_inr_iff`,
  `MulAction.Equation.hasSolution_iff_isRetractOf_nuHom`, `MulAction.Equation.hasSolution_tfae`,
  `MulAction.Equation.IsConsistent.mapConst`, `MulAction.Equation.restrictSupport`.
- `MulAction.Equation.consistent_and_not_hasSolution_nat_shift`,
  `MulAction.Equation.not_isConsistent_nat_double_shift`,
  `MulAction.Equation.hasSolution_nat_shift_one`,
  `MulAction.exists_nontrivial_isRetract_and_not_isRetract`: separating and non-vacuity witnesses.
-/

@[expose] public section
open PaperLib
open scoped PaperLib.MulActionEquiv

universe u v w

/-! ### 1. Retracts of Monoid Acts -/

namespace MulAction

section Retracts

/-- An `S`-equivariant map `ι : A →[S] B` exhibits `A` as a **retract** of `B` along `ι` if there
exists `r : B →[S] A` satisfying `r (ι a) = a` for all `a : A`. -/
def IsRetractOf (S : Type*) {A B : Type*} [SMul S A] [SMul S B] (ι : A →[S] B) : Prop :=
  ∃ r : B →[S] A, ∀ a : A, r (ι a) = a
/-- Definitional unfolding of `MulAction.IsRetractOf`. -/
theorem isRetractOf_def (S : Type*) {A B : Type*} [SMul S A] [SMul S B] (ι : A →[S] B) :
    IsRetractOf S ι ↔ ∃ r : B →[S] A, ∀ a : A, r (ι a) = a := Iff.rfl
/-- Characterization of `MulAction.IsRetractOf` via `r.comp ι = id`. -/
theorem isRetractOf_iff_comp_eq_id {S A B : Type*} [SMul S A] [SMul S B] {ι : A →[S] B} :
    IsRetractOf S ι ↔ ∃ r : B →[S] A, r.comp ι = MulActionHom.id S :=
  exists_congr fun _ ↦ ⟨fun h ↦ MulActionHom.ext h, fun h a ↦ MulActionHom.congr_fun h a⟩
/-- Every `S`-equivariant section `ι : A →[S] B` admitting a retraction is injective. -/
theorem IsRetractOf.injective {S A B : Type*} [SMul S A] [SMul S B] {ι : A →[S] B}
    (h : IsRetractOf S ι) : Function.Injective ι :=
  let ⟨_, hr⟩ := h; Function.LeftInverse.injective hr
/-- The identity `S`-morphism `MulActionHom.id S : A →[S] A` exhibits `A` as a retract of itself. -/
@[simp] theorem IsRetractOf.id (S A : Type*) [SMul S A] :
    IsRetractOf S (MulActionHom.id S : A →[S] A) := ⟨MulActionHom.id S, fun _ ↦ rfl⟩
/-- Composition of `S`-equivariant section maps preserves `MulAction.IsRetractOf`. -/
theorem IsRetractOf.comp {S A B C : Type*} [SMul S A] [SMul S B] [SMul S C]
    {ι₁ : A →[S] B} {ι₂ : B →[S] C} (h₁ : IsRetractOf S ι₁) (h₂ : IsRetractOf S ι₂) :
    IsRetractOf S (ι₂.comp ι₁) := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
  exact ⟨r₁.comp r₂, fun a ↦ by simp [hr₂ (ι₁ a), hr₁ a]⟩
/-- Every `S`-equivariant bijection `e : A ≃[S] B` satisfies `IsRetractOf S e.toMulActionHom`. -/
theorem IsRetractOf.of_equiv {S A B : Type*} [SMul S A] [SMul S B] (e : A ≃[S] B) :
    IsRetractOf S e.toMulActionHom := ⟨e.symm.toMulActionHom, e.symm_apply_apply⟩
/-- A scalar act `A` is a **retract** of `B` over `S` if there exist `ι : A →[S] B` and
`r : B →[S] A` with `r (ι a) = a` for all `a : A`. -/
def IsRetract (S A B : Type*) [SMul S A] [SMul S B] : Prop :=
  ∃ (ι : A →[S] B) (r : B →[S] A), ∀ a : A, r (ι a) = a
/-- Definitional unfolding of `MulAction.IsRetract`. -/
theorem isRetract_def (S A B : Type*) [SMul S A] [SMul S B] :
    IsRetract S A B ↔ ∃ (ι : A →[S] B) (r : B →[S] A), ∀ a : A, r (ι a) = a := Iff.rfl
/-- `IsRetract S A B` holds iff some `ι : A →[S] B` satisfies `IsRetractOf S ι`. -/
theorem isRetract_iff_exists_isRetractOf {S A B : Type*} [SMul S A] [SMul S B] :
    IsRetract S A B ↔ ∃ ι : A →[S] B, IsRetractOf S ι := Iff.rfl
/-- An `S`-morphism satisfying `IsRetractOf S ι` witnesses `IsRetract S A B`. -/
theorem IsRetractOf.isRetract {S A B : Type*} [SMul S A] [SMul S B] {ι : A →[S] B}
    (h : IsRetractOf S ι) : IsRetract S A B := ⟨ι, h⟩
/-- Reflexivity of `MulAction.IsRetract`. -/
@[simp] theorem IsRetract.refl (S A : Type*) [SMul S A] : IsRetract S A A :=
  (IsRetractOf.id S A).isRetract
/-- Transitivity of `MulAction.IsRetract`. -/
theorem IsRetract.trans {S A B C : Type*} [SMul S A] [SMul S B] [SMul S C]
    (h₁ : IsRetract S A B) (h₂ : IsRetract S B C) : IsRetract S A C := by
  rw [isRetract_iff_exists_isRetractOf] at h₁ h₂
  rcases h₁ with ⟨_, h₁⟩; rcases h₂ with ⟨_, h₂⟩; exact (h₁.comp h₂).isRetract
/-- Every `S`-equivariant bijection `e : A ≃[S] B` witnesses `IsRetract S A B`. -/
theorem IsRetract.of_equiv {S A B : Type*} [SMul S A] [SMul S B] (e : A ≃[S] B) :
    IsRetract S A B := (IsRetractOf.of_equiv e).isRetract
/-- Equivariant bijections on both arguments preserve and reflect `MulAction.IsRetract`. -/
theorem isRetract_congr {S A₁ A₂ B₁ B₂ : Type*} [SMul S A₁] [SMul S A₂] [SMul S B₁] [SMul S B₂]
    (eA : A₁ ≃[S] A₂) (eB : B₁ ≃[S] B₂) : IsRetract S A₁ B₁ ↔ IsRetract S A₂ B₂ :=
  ⟨fun h ↦ (IsRetract.of_equiv eA.symm).trans (h.trans (IsRetract.of_equiv eB)),
   fun h ↦ (IsRetract.of_equiv eA).trans (h.trans (IsRetract.of_equiv eB.symm))⟩

end Retracts

/-! ### 2. Equations over Monoid Acts, Support Sets, and Functoriality -/

/-- A formal **equation over a scalar act `A` in variables `X`** over scalars `S`, representing an
element of `((A ⊕ FreeAct S X) × (A ⊕ FreeAct S X)) \ (A × A)`: either `s • x = t • y`,
`s • x = a`, or `a = s • x`. -/
inductive Equation (S A X : Type*) where
  /-- Variable-variable equation comparing `s • x` and `t • y`. -/
  | varEq (x : X) (s : S) (y : X) (t : S) : Equation S A X
  /-- Variable-constant equation comparing `s • x` with a constant `a : A`. -/
  | varConst (x : X) (s : S) (a : A) : Equation S A X
  /-- Constant-variable equation comparing a constant `a : A` with `s • x`. -/
  | constVar (a : A) (x : X) (s : S) : Equation S A X
  deriving DecidableEq

/-- Formal **equation over a right `S`-act `A`** (`[MulAction Sᵐᵒᵖ A]`) in variables `X`. -/
abbrev RightEquation (S A X : Type*) : Type _ := Equation Sᵐᵒᵖ A X

namespace RightEquation

/-- Smart constructor for a right-act variable-variable equation `xs = yt`. -/
def varEq' {S A X : Type*} (x : X) (s : S) (y : X) (t : S) : RightEquation S A X :=
  Equation.varEq x (MulOpposite.op s) y (MulOpposite.op t)
/-- Definitional unfolding of `RightEquation.varEq'`. -/
theorem varEq'_def {S A X : Type*} (x : X) (s : S) (y : X) (t : S) :
    varEq' (A := A) x s y t = Equation.varEq x (MulOpposite.op s) y (MulOpposite.op t) := rfl
/-- Smart constructor for a right-act variable-constant equation `xs = a`. -/
def varConst' {S A X : Type*} (x : X) (s : S) (a : A) : RightEquation S A X :=
  Equation.varConst x (MulOpposite.op s) a
/-- Definitional unfolding of `RightEquation.varConst'`. -/
theorem varConst'_def {S A X : Type*} (x : X) (s : S) (a : A) :
    varConst' x s a = Equation.varConst x (MulOpposite.op s) a := rfl
/-- Smart constructor for a right-act constant-variable equation `a = xs`. -/
def constVar' {S A X : Type*} (a : A) (x : X) (s : S) : RightEquation S A X :=
  Equation.constVar a x (MulOpposite.op s)
/-- Definitional unfolding of `RightEquation.constVar'`. -/
theorem constVar'_def {S A X : Type*} (a : A) (x : X) (s : S) :
    constVar' a x s = Equation.constVar a x (MulOpposite.op s) := rfl

end RightEquation

namespace Equation

section SyntaxAndSupports

variable {S A B C X Y Z : Type*}

/-- Left-hand term of `e : Equation S A X` in `A ⊕ FreeAct S X`. -/
def lhsTerm : Equation S A X → A ⊕ FreeAct S X
  | .varEq x s _ _ | .varConst x s _ => .inr ⟨x, s⟩ | .constVar a _ _ => .inl a
/-- Definitional unfolding of `Equation.lhsTerm`. -/
theorem lhsTerm_def (e : Equation S A X) : e.lhsTerm = match e with
    | .varEq x s _ _ | .varConst x s _ => .inr ⟨x, s⟩ | .constVar a _ _ => .inl a := rfl
@[simp, grind =] theorem lhsTerm_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).lhsTerm = .inr ⟨x, s⟩ := rfl
@[simp, grind =] theorem lhsTerm_varConst (x : X) (s : S) (a : A) :
    (varConst x s a).lhsTerm = .inr ⟨x, s⟩ := rfl
@[simp, grind =] theorem lhsTerm_constVar (a : A) (x : X) (s : S) :
    (constVar a x s).lhsTerm = .inl a := rfl
/-- Right-hand term of `e : Equation S A X` in `A ⊕ FreeAct S X`. -/
def rhsTerm : Equation S A X → A ⊕ FreeAct S X
  | .varEq _ _ y t => .inr ⟨y, t⟩ | .varConst _ _ a => .inl a | .constVar _ x s => .inr ⟨x, s⟩
/-- Definitional unfolding of `Equation.rhsTerm`. -/
theorem rhsTerm_def (e : Equation S A X) : e.rhsTerm = match e with
    | .varEq _ _ y t => .inr ⟨y, t⟩ | .varConst _ _ a => .inl a | .constVar _ x s => .inr ⟨x, s⟩ :=
  rfl
@[simp, grind =] theorem rhsTerm_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).rhsTerm = .inr ⟨y, t⟩ := rfl
@[simp, grind =] theorem rhsTerm_varConst (x : X) (s : S) (a : A) :
    (varConst x s a).rhsTerm = .inl a := rfl
@[simp, grind =] theorem rhsTerm_constVar (a : A) (x : X) (s : S) :
    (constVar a x s).rhsTerm = .inr ⟨x, s⟩ := rfl
/-- Canonical bijection identifying `Equation S A X` with
`((A ⊕ FreeAct S X) × (A ⊕ FreeAct S X)) \ (A × A)`. -/
def equivTermPair (S A X : Type*) : Equation S A X ≃
    {p : (A ⊕ FreeAct S X) × (A ⊕ FreeAct S X) // ¬ ∃ a₁ a₂ : A, p = (.inl a₁, .inl a₂)} where
  toFun e := ⟨(e.lhsTerm, e.rhsTerm), by cases e <;> rintro ⟨_, _, h⟩ <;> cases h⟩
  invFun
    | ⟨(.inr u, .inr v), _⟩ => .varEq u.var u.scalar v.var v.scalar
    | ⟨(.inr u, .inl a), _⟩ => .varConst u.var u.scalar a
    | ⟨(.inl a, .inr u), _⟩ => .constVar a u.var u.scalar
    | ⟨(.inl a₁, .inl a₂), hp⟩ => (hp ⟨a₁, a₂, rfl⟩).elim
  left_inv e := by cases e <;> rfl
  right_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ by
    cases p₁ <;> cases p₂; · exact (hp ⟨_, _, rfl⟩).elim
    all_goals rfl
/-- Definitional unfolding of `Equation.equivTermPair`. -/
theorem equivTermPair_def (S A X : Type*) (e : Equation S A X) :
    (equivTermPair S A X e).1 = (e.lhsTerm, e.rhsTerm) := rfl
@[simp, grind =] theorem coe_equivTermPair_apply (e : Equation S A X) :
    (equivTermPair S A X e).1 = (e.lhsTerm, e.rhsTerm) := rfl
@[simp, grind =] theorem equivTermPair_symm_inr_inr (u v : FreeAct S X)
    (hp : ¬ ∃ a₁ a₂ : A, (Sum.inr u, Sum.inr v) = (Sum.inl a₁, Sum.inl a₂)) :
    (equivTermPair S A X).symm ⟨(.inr u, .inr v), hp⟩ = .varEq u.var u.scalar v.var v.scalar := rfl
@[simp, grind =] theorem equivTermPair_symm_inr_inl (u : FreeAct S X) (a : A)
    (hp : ¬ ∃ a₁ a₂ : A, (Sum.inr u, Sum.inl a) = (Sum.inl a₁, Sum.inl (β := FreeAct S X) a₂)) :
    (equivTermPair S A X).symm ⟨(.inr u, .inl a), hp⟩ = .varConst u.var u.scalar a := rfl
@[simp, grind =] theorem equivTermPair_symm_inl_inr (a : A) (u : FreeAct S X)
    (hp : ¬ ∃ a₁ a₂ : A, (Sum.inl a, Sum.inr u) = (Sum.inl (β := FreeAct S X) a₁, Sum.inl a₂)) :
    (equivTermPair S A X).symm ⟨(.inl a, .inr u), hp⟩ = .constVar a u.var u.scalar := rfl
/-- Set of variables in `X` occurring in `e : Equation S A X`. -/
def vars : Equation S A X → Set X
  | .varEq x _ y _ => {x, y}
  | .varConst x _ _ | .constVar _ x _ => {x}
/-- Definitional unfolding of `Equation.vars`. -/
theorem vars_def (e : Equation S A X) :
    e.vars = match e with | .varEq x _ y _ => {x, y} | .varConst x _ _ | .constVar _ x _ => {x} :=
  rfl
@[simp, grind =] theorem vars_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).vars = {x, y} := rfl
@[simp, grind =] theorem vars_varConst (x : X) (s : S) (a : A) : (varConst x s a).vars = {x} := rfl
@[simp, grind =] theorem vars_constVar (a : A) (x : X) (s : S) : (constVar a x s).vars = {x} := rfl
/-- Every single equation involves at most two variables, so `e.vars` is finite. -/
theorem vars_finite (e : Equation S A X) : e.vars.Finite := by
  cases e; · exact (Set.finite_singleton _).insert _
  all_goals exact Set.finite_singleton _
/-- Every equation over `A` in `X` involves at least one variable. -/
theorem vars_nonempty (e : Equation S A X) : e.vars.Nonempty := by cases e <;> simp
/-- Support set `c(E)` of variables occurring in a system `E : Set (Equation S A X)`. -/
def supportVars (E : Set (Equation S A X)) : Set X := ⋃ e ∈ E, e.vars
/-- Definitional unfolding of `Equation.supportVars`. -/
theorem supportVars_def (E : Set (Equation S A X)) : supportVars E = ⋃ e ∈ E, e.vars := rfl
@[simp, grind =] theorem mem_supportVars_iff {E : Set (Equation S A X)} {x : X} :
    x ∈ supportVars E ↔ ∃ e ∈ E, x ∈ e.vars := by simp [supportVars_def]
@[simp, grind =] theorem supportVars_empty : supportVars (∅ : Set (Equation S A X)) = ∅ := by
  simp [supportVars_def]
@[simp, grind =] theorem supportVars_singleton (e : Equation S A X) :
    supportVars ({e} : Set (Equation S A X)) = e.vars := by simp [supportVars_def]
@[simp, grind =] theorem supportVars_union (E₁ E₂ : Set (Equation S A X)) :
    supportVars (E₁ ∪ E₂) = supportVars E₁ ∪ supportVars E₂ := Set.biUnion_union _ _ _
/-- Monotonicity of `Equation.supportVars` with respect to inclusion of equation systems. -/
theorem supportVars_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂) :
    supportVars E₁ ⊆ supportVars E₂ := Set.biUnion_mono h fun _ _ ↦ subset_rfl
/-- Every equation `e ∈ E` has its variables contained in `supportVars E`. -/
theorem vars_subset_supportVars {E : Set (Equation S A X)} {e : Equation S A X} (he : e ∈ E) :
    e.vars ⊆ supportVars E := Set.subset_biUnion_of_mem he
/-- Every finite system of equations involves only finitely many variables. -/
theorem supportVars_finite_of_finite {E : Set (Equation S A X)} (hE : E.Finite) :
    (supportVars E).Finite := hE.biUnion fun e _ ↦ e.vars_finite
/-- Number `v(E) = |c(E)|` of distinct variables occurring in `E : Set (Equation S A X)`. -/
noncomputable def varCount (E : Set (Equation S A X)) : ℕ := Nat.card (supportVars E)
/-- Definitional unfolding of `Equation.varCount`. -/
theorem varCount_def (E : Set (Equation S A X)) : varCount E = Nat.card (supportVars E) := rfl
@[simp, grind =] theorem varCount_empty : varCount (∅ : Set (Equation S A X)) = 0 := by
  simp [varCount_def]
/-- Monotonicity of `varCount` under inclusion into a system with finite variable support. -/
theorem varCount_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂)
    (hfin : (supportVars E₂).Finite) : varCount E₁ ≤ varCount E₂ := by
  have _ : Finite (supportVars E₂) := hfin.to_subtype
  exact Nat.card_le_card_of_injective
    (fun x : supportVars E₁ ↦ (⟨x.1, supportVars_mono h x.2⟩ : supportVars E₂))
    fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : supportVars E₂ → X) hxy)
/-- An equation `e : Equation S A X` is **constant-free** if it has the form `varEq x s y t`. -/
def IsConstantFree (e : Equation S A X) : Prop :=
  ∃ (x : X) (s : S) (y : X) (t : S), e = .varEq x s y t
/-- Definitional unfolding of `Equation.IsConstantFree`. -/
theorem isConstantFree_def (e : Equation S A X) :
    e.IsConstantFree ↔ ∃ (x : X) (s : S) (y : X) (t : S), e = .varEq x s y t := Iff.rfl
@[simp] theorem isConstantFree_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).IsConstantFree := ⟨x, s, y, t, rfl⟩
@[simp] theorem not_isConstantFree_varConst (x : X) (s : S) (a : A) :
    ¬ (varConst x s a : Equation S A X).IsConstantFree := by rintro ⟨_, _, _, _, h⟩; cases h
@[simp] theorem not_isConstantFree_constVar (a : A) (x : X) (s : S) :
    ¬ (constVar a x s : Equation S A X).IsConstantFree := by rintro ⟨_, _, _, _, h⟩; cases h
/-- Set of scalars in `S` occurring in `e : Equation S A X`. -/
def scalars : Equation S A X → Set S
  | .varEq _ s _ t => {s, t}
  | .varConst _ s _ | .constVar _ _ s => {s}
/-- Definitional unfolding of `Equation.scalars`. -/
theorem scalars_def (e : Equation S A X) : e.scalars = match e with
    | .varEq _ s _ t => {s, t} | .varConst _ s _ | .constVar _ _ s => {s} := rfl
@[simp, grind =] theorem scalars_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).scalars = {s, t} := rfl
@[simp, grind =] theorem scalars_varConst (x : X) (s : S) (a : A) :
    (varConst x s a).scalars = {s} := rfl
@[simp, grind =] theorem scalars_constVar (a : A) (x : X) (s : S) :
    (constVar a x s).scalars = {s} := rfl
/-- Every single equation involves at most two scalars, so `e.scalars` is finite. -/
theorem scalars_finite (e : Equation S A X) : e.scalars.Finite := by
  cases e; · exact (Set.finite_singleton _).insert _
  all_goals exact Set.finite_singleton _
/-- Support set of scalars in `S` occurring in `E : Set (Equation S A X)`. -/
def supportScalars (E : Set (Equation S A X)) : Set S := ⋃ e ∈ E, e.scalars
/-- Definitional unfolding of `Equation.supportScalars`. -/
theorem supportScalars_def (E : Set (Equation S A X)) : supportScalars E = ⋃ e ∈ E, e.scalars := rfl
@[simp, grind =] theorem mem_supportScalars_iff {E : Set (Equation S A X)} {s : S} :
    s ∈ supportScalars E ↔ ∃ e ∈ E, s ∈ e.scalars := by simp [supportScalars_def]
@[simp, grind =] theorem supportScalars_empty : supportScalars (∅ : Set (Equation S A X)) = ∅ := by
  simp [supportScalars_def]
/-- Monotonicity of `Equation.supportScalars`. -/
theorem supportScalars_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂) :
    supportScalars E₁ ⊆ supportScalars E₂ := Set.biUnion_mono h fun _ _ ↦ subset_rfl
/-- Every equation `e ∈ E` has its scalars contained in `supportScalars E`. -/
theorem scalars_subset_supportScalars {E : Set (Equation S A X)} {e : Equation S A X}
    (he : e ∈ E) : e.scalars ⊆ supportScalars E := Set.subset_biUnion_of_mem he
/-- Every finite system of equations involves only finitely many scalars. -/
theorem supportScalars_finite_of_finite {E : Set (Equation S A X)} (hE : E.Finite) :
    (supportScalars E).Finite := hE.biUnion fun e _ ↦ e.scalars_finite
/-- Set of constants in `A` occurring in `e : Equation S A X`. -/
def constants : Equation S A X → Set A
  | .varEq _ _ _ _ => ∅
  | .varConst _ _ a | .constVar a _ _ => {a}
/-- Definitional unfolding of `Equation.constants`. -/
theorem constants_def (e : Equation S A X) :
    e.constants = match e with | .varEq .. => ∅ | .varConst _ _ a | .constVar a _ _ => {a} := rfl
@[simp, grind =] theorem constants_varEq (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).constants = ∅ := rfl
@[simp, grind =] theorem constants_varConst (x : X) (s : S) (a : A) :
    (varConst x s a : Equation S A X).constants = {a} := rfl
@[simp, grind =] theorem constants_constVar (a : A) (x : X) (s : S) :
    (constVar a x s : Equation S A X).constants = {a} := rfl
/-- Every single equation involves at most one constant, so `e.constants` is finite. -/
theorem constants_finite (e : Equation S A X) : e.constants.Finite := by
  cases e; · exact Set.finite_empty
  all_goals exact Set.finite_singleton _
/-- `e.constants = ∅` holds iff `e.IsConstantFree`. -/
theorem constants_eq_empty_iff {e : Equation S A X} : e.constants = ∅ ↔ e.IsConstantFree := by
  cases e <;> simp
/-- Support set of constants in `A` occurring in `E : Set (Equation S A X)`. -/
def supportConstants (E : Set (Equation S A X)) : Set A := ⋃ e ∈ E, e.constants
/-- Definitional unfolding of `Equation.supportConstants`. -/
theorem supportConstants_def (E : Set (Equation S A X)) :
    supportConstants E = ⋃ e ∈ E, e.constants := rfl
@[simp, grind =] theorem mem_supportConstants_iff {E : Set (Equation S A X)} {a : A} :
    a ∈ supportConstants E ↔ ∃ e ∈ E, a ∈ e.constants := by simp [supportConstants_def]
@[simp, grind =] theorem supportConstants_empty :
    supportConstants (∅ : Set (Equation S A X)) = ∅ := by simp [supportConstants_def]
/-- Monotonicity of `Equation.supportConstants`. -/
theorem supportConstants_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂) :
    supportConstants E₁ ⊆ supportConstants E₂ := Set.biUnion_mono h fun _ _ ↦ subset_rfl
/-- Every equation `e ∈ E` has its constants contained in `supportConstants E`. -/
theorem constants_subset_supportConstants {E : Set (Equation S A X)} {e : Equation S A X}
    (he : e ∈ E) : e.constants ⊆ supportConstants E := Set.subset_biUnion_of_mem he
/-- Every finite system of equations involves only finitely many constants. -/
theorem supportConstants_finite_of_finite {E : Set (Equation S A X)} (hE : E.Finite) :
    (supportConstants E).Finite := hE.biUnion fun e _ ↦ e.constants_finite
/-- `supportConstants E = ∅` holds iff every equation in `E` is constant-free. -/
theorem supportConstants_eq_empty_iff {E : Set (Equation S A X)} :
    supportConstants E = ∅ ↔ ∀ e ∈ E, e.IsConstantFree := by
  simp [supportConstants_def, constants_eq_empty_iff]
/-- Covariant functoriality of `Equation S A X` in the constant type `A`. -/
def mapConst (f : A → B) : Equation S A X → Equation S B X
  | .varEq x s y t => .varEq x s y t
  | .varConst x s a => .varConst x s (f a)
  | .constVar a x s => .constVar (f a) x s
/-- Definitional unfolding of `Equation.mapConst`. -/
theorem mapConst_def (f : A → B) (e : Equation S A X) :
    e.mapConst f = match e with
      | .varEq x s y t => .varEq x s y t | .varConst x s a => .varConst x s (f a)
      | .constVar a x s => .constVar (f a) x s := rfl
@[simp, grind =] theorem mapConst_varEq (f : A → B) (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).mapConst f = .varEq x s y t := rfl
@[simp, grind =] theorem mapConst_varConst (f : A → B) (x : X) (s : S) (a : A) :
    (varConst x s a : Equation S A X).mapConst f = .varConst x s (f a) := rfl
@[simp, grind =] theorem mapConst_constVar (f : A → B) (a : A) (x : X) (s : S) :
    (constVar a x s : Equation S A X).mapConst f = .constVar (f a) x s := rfl
@[simp, grind =] theorem mapConst_id :
    mapConst (id : A → A) (S := S) (X := X) = id := funext fun e ↦ by cases e <;> rfl
/-- `mapConst` commutes with function composition. -/
theorem mapConst_comp (g : B → C) (f : A → B) :
    mapConst (g ∘ f) (S := S) (X := X) = mapConst g ∘ mapConst f :=
  funext fun e ↦ by cases e <;> rfl
@[simp, grind =] theorem mapConst_mapConst (g : B → C) (f : A → B) (e : Equation S A X) :
    (e.mapConst f).mapConst g = e.mapConst (g ∘ f) := by cases e <;> rfl
@[simp, grind =] theorem vars_mapConst (f : A → B) (e : Equation S A X) :
    (e.mapConst f).vars = e.vars := by cases e <;> rfl
@[simp, grind =] theorem scalars_mapConst (f : A → B) (e : Equation S A X) :
    (e.mapConst f).scalars = e.scalars := by cases e <;> rfl
@[simp, grind =] theorem constants_mapConst (f : A → B) (e : Equation S A X) :
    (e.mapConst f).constants = f '' e.constants := by cases e <;> simp
@[simp, grind =] theorem isConstantFree_mapConst (f : A → B) (e : Equation S A X) :
    (e.mapConst f).IsConstantFree ↔ e.IsConstantFree := by cases e <;> simp
@[simp, grind =] theorem supportVars_image_mapConst (f : A → B) (E : Set (Equation S A X)) :
    supportVars (mapConst f '' E) = supportVars E := by ext x; simp
@[simp, grind =] theorem varCount_image_mapConst (f : A → B) (E : Set (Equation S A X)) :
    varCount (mapConst f '' E) = varCount E := by simp [varCount_def]
/-- `mapConst f` is injective whenever `f` is injective. -/
theorem mapConst_injective {f : A → B} (hf : Function.Injective f) :
    Function.Injective (mapConst f (S := S) (X := X)) := fun e₁ e₂ h ↦ match e₁, e₂ with
  | .varEq .., .varEq .. => by injection h with hx hs hy ht; subst hx hs hy ht; rfl
  | .varConst .., .varConst .. => by injection h with hx hs ha; subst hx hs; rw [hf ha]
  | .constVar .., .constVar .. => by injection h with ha hx hs; subst hx hs; rw [hf ha]
/-- Covariant functoriality of `Equation S A X` in the variable type `X`. -/
def mapVar (g : X → Y) : Equation S A X → Equation S A Y
  | .varEq x s y t => .varEq (g x) s (g y) t
  | .varConst x s a => .varConst (g x) s a
  | .constVar a x s => .constVar a (g x) s
/-- Definitional unfolding of `Equation.mapVar`. -/
theorem mapVar_def (g : X → Y) (e : Equation S A X) : e.mapVar g = match e with
    | .varEq x s y t => .varEq (g x) s (g y) t | .varConst x s a => .varConst (g x) s a
    | .constVar a x s => .constVar a (g x) s := rfl
@[simp, grind =] theorem mapVar_varEq (g : X → Y) (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).mapVar g = .varEq (g x) s (g y) t := rfl
@[simp, grind =] theorem mapVar_varConst (g : X → Y) (x : X) (s : S) (a : A) :
    (varConst x s a).mapVar g = .varConst (g x) s a := rfl
@[simp, grind =] theorem mapVar_constVar (g : X → Y) (a : A) (x : X) (s : S) :
    (constVar a x s).mapVar g = .constVar a (g x) s := rfl
@[simp, grind =] theorem mapVar_id : mapVar (id : X → X) (S := S) (A := A) = id :=
  funext fun e ↦ by cases e <;> rfl
/-- `mapVar` commutes with function composition. -/
theorem mapVar_comp (h : Y → Z) (g : X → Y) :
    mapVar (h ∘ g) (S := S) (A := A) = mapVar h ∘ mapVar g := funext fun e ↦ by cases e <;> rfl
@[simp, grind =] theorem mapVar_mapVar (h : Y → Z) (g : X → Y) (e : Equation S A X) :
    (e.mapVar g).mapVar h = e.mapVar (h ∘ g) := by cases e <;> rfl
@[simp, grind =] theorem vars_mapVar (g : X → Y) (e : Equation S A X) :
    (e.mapVar g).vars = g '' e.vars := by cases e <;> simp [Set.image_insert_eq]
@[simp, grind =] theorem scalars_mapVar (g : X → Y) (e : Equation S A X) :
    (e.mapVar g).scalars = e.scalars := by cases e <;> rfl
@[simp, grind =] theorem constants_mapVar (g : X → Y) (e : Equation S A X) :
    (e.mapVar g).constants = e.constants := by cases e <;> rfl
@[simp, grind =] theorem isConstantFree_mapVar (g : X → Y) (e : Equation S A X) :
    (e.mapVar g).IsConstantFree ↔ e.IsConstantFree := by cases e <;> simp
/-- `supportVars` of `mapVar g '' E` equals `g '' supportVars E`. -/
theorem supportVars_image_mapVar (g : X → Y) (E : Set (Equation S A X)) :
    supportVars (mapVar g '' E) = g '' supportVars E := by
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨e, he, rfl⟩, hy'⟩ := mem_supportVars_iff.mp hy
    rw [vars_mapVar] at hy'; rcases hy' with ⟨x, hxe, hxy⟩
    exact ⟨x, mem_supportVars_iff.mpr ⟨e, he, hxe⟩, hxy⟩
  · subst hxy; obtain ⟨e, he, hxe⟩ := mem_supportVars_iff.mp hx
    exact mem_supportVars_iff.mpr ⟨e.mapVar g, ⟨e, he, rfl⟩,
      by rw [vars_mapVar]; exact ⟨x, hxe, rfl⟩⟩
/-- `mapVar g` is injective whenever `g` is injective. -/
theorem mapVar_injective {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (mapVar g (S := S) (A := A)) := fun e₁ e₂ h ↦ match e₁, e₂ with
  | .varEq .., .varEq .. => by injection h with hx hs hy ht; subst hs ht; rw [hg hx, hg hy]
  | .varConst .., .varConst .. => by injection h with hx hs ha; subst hs ha; rw [hg hx]
  | .constVar .., .constVar .. => by injection h with ha hx hs; subst ha hs; rw [hg hx]
/-- `mapConst` and `mapVar` commute on every equation. -/
theorem mapVar_mapConst_comm (f : A → B) (g : X → Y) (e : Equation S A X) :
    (e.mapConst f).mapVar g = (e.mapVar g).mapConst f := by cases e <;> rfl

end SyntaxAndSupports

/-! ### 3. Solutions, Consistency, and Retract Transfer -/

section SolutionsSMul

variable {S A A' B C X Y : Type*} [SMul S B]

/-- Satisfaction of `e : Equation S A X` in an `S`-act `B` with `(ι : A → B, b : X → B)`. -/
def HoldsIn (ι : A → B) (b : X → B) : Equation S A X → Prop
  | .varEq x s y t => s • b x = t • b y
  | .varConst x s a => s • b x = ι a
  | .constVar a x s => ι a = s • b x
/-- Definitional unfolding of `Equation.HoldsIn`. -/
theorem holdsIn_def (ι : A → B) (b : X → B) (e : Equation S A X) :
    e.HoldsIn ι b ↔ match e with
      | .varEq x s y t => s • b x = t • b y | .varConst x s a => s • b x = ι a
      | .constVar a x s => ι a = s • b x := Iff.rfl
@[simp, grind =] theorem holdsIn_varEq (ι : A → B) (b : X → B) (x : X) (s : S) (y : X) (t : S) :
    (varEq x s y t : Equation S A X).HoldsIn ι b ↔ s • b x = t • b y := Iff.rfl
@[simp, grind =] theorem holdsIn_varConst (ι : A → B) (b : X → B) (x : X) (s : S) (a : A) :
    (varConst x s a : Equation S A X).HoldsIn ι b ↔ s • b x = ι a := Iff.rfl
@[simp, grind =] theorem holdsIn_constVar (ι : A → B) (b : X → B) (a : A) (x : X) (s : S) :
    (constVar a x s : Equation S A X).HoldsIn ι b ↔ ι a = s • b x := Iff.rfl
@[simp, grind =] theorem holdsIn_mapConst (f : A → A') (ι : A' → B) (b : X → B)
    (e : Equation S A X) : (e.mapConst f).HoldsIn ι b ↔ e.HoldsIn (ι ∘ f) b := by cases e <;> rfl
@[simp, grind =] theorem holdsIn_mapVar (g : X → Y) (ι : A → B) (b : Y → B)
    (e : Equation S A X) : (e.mapVar g).HoldsIn ι b ↔ e.HoldsIn ι (b ∘ g) := by cases e <;> rfl
/-- `e.HoldsIn ι b` depends on `b` only through `e.vars`. -/
theorem HoldsIn.congr_vars {ι : A → B} {b₁ b₂ : X → B} {e : Equation S A X}
    (h : ∀ x ∈ e.vars, b₁ x = b₂ x) : e.HoldsIn ι b₁ ↔ e.HoldsIn ι b₂ := by
  cases e with
  | varEq x s y t =>
    simp [h x (Set.mem_insert x {y}), h y (Set.mem_insert_of_mem x (Set.mem_singleton y))]
  | varConst x _ _ | constVar _ x _ => simp [h x (Set.mem_singleton x)]
/-- Pushing `e.HoldsIn ι b` forward along an `S`-equivariant map `φ : B →[S] C`. -/
theorem HoldsIn.map_hom [SMul S C] {ι : A → B} {b : X → B} {e : Equation S A X}
    (φ : B →[S] C) (he : e.HoldsIn ι b) : e.HoldsIn (φ ∘ ι) (φ ∘ b) := by
  cases e with
  | varEq x s y t => change s • φ (b x) = t • φ (b y); rw [← φ.map_smul, ← φ.map_smul, he]
  | varConst x s a => change s • φ (b x) = φ (ι a); rw [← φ.map_smul, he]
  | constVar a x s => change φ (ι a) = s • φ (b x); rw [← φ.map_smul, he]
/-- A family `b : X → B` is a **solution of `E` in `(B, ι)`** if every `e ∈ E` holds under
`(ι, b)`. -/
def IsSolutionIn (E : Set (Equation S A X)) (ι : A → B) (b : X → B) : Prop :=
  ∀ e ∈ E, e.HoldsIn ι b
/-- Definitional unfolding of `Equation.IsSolutionIn`. -/
theorem isSolutionIn_def (E : Set (Equation S A X)) (ι : A → B) (b : X → B) :
    IsSolutionIn E ι b ↔ ∀ e ∈ E, e.HoldsIn ι b := Iff.rfl
@[simp] theorem isSolutionIn_empty (ι : A → B) (b : X → B) :
    IsSolutionIn (∅ : Set (Equation S A X)) ι b := fun _ h ↦ h.elim
@[simp, grind =] theorem isSolutionIn_singleton (e : Equation S A X) (ι : A → B) (b : X → B) :
    IsSolutionIn ({e} : Set (Equation S A X)) ι b ↔ e.HoldsIn ι b := by simp [isSolutionIn_def]
@[simp, grind =] theorem isSolutionIn_union (E₁ E₂ : Set (Equation S A X)) (ι : A → B)
    (b : X → B) : IsSolutionIn (E₁ ∪ E₂) ι b ↔ IsSolutionIn E₁ ι b ∧ IsSolutionIn E₂ ι b :=
  ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
   fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩
/-- Antitonicity of `IsSolutionIn` with respect to subsystems. -/
theorem IsSolutionIn.mono {E₁ E₂ : Set (Equation S A X)} {ι : A → B} {b : X → B}
    (hsub : E₁ ⊆ E₂) (h : IsSolutionIn E₂ ι b) : IsSolutionIn E₁ ι b := fun e he ↦ h e (hsub he)
/-- Pushing a solution `IsSolutionIn E ι b` forward along `φ : B →[S] C`. -/
theorem IsSolutionIn.map_hom [SMul S C] {E : Set (Equation S A X)} {ι : A → B} {b : X → B}
    (φ : B →[S] C) (hb : IsSolutionIn E ι b) : IsSolutionIn E (φ ∘ ι) (φ ∘ b) :=
  fun e he ↦ (hb e he).map_hom φ
@[simp, grind =] theorem isSolutionIn_image_mapConst (f : A → A') (E : Set (Equation S A X))
    (ι : A' → B) (b : X → B) :
    IsSolutionIn (mapConst f '' E) ι b ↔ IsSolutionIn E (ι ∘ f) b := by simp [isSolutionIn_def]
@[simp, grind =] theorem isSolutionIn_image_mapVar (g : X → Y) (E : Set (Equation S A X))
    (ι : A → B) (b : Y → B) :
    IsSolutionIn (mapVar g '' E) ι b ↔ IsSolutionIn E ι (b ∘ g) := by simp [isSolutionIn_def]
/-- `IsSolutionIn E ι b` depends on `b` only on `supportVars E`. -/
theorem IsSolutionIn.congr_supportVars {E : Set (Equation S A X)} {ι : A → B} {b₁ b₂ : X → B}
    (h : ∀ x ∈ supportVars E, b₁ x = b₂ x) : IsSolutionIn E ι b₁ ↔ IsSolutionIn E ι b₂ :=
  forall₂_congr fun _ he ↦ HoldsIn.congr_vars fun x hx ↦ h x (vars_subset_supportVars he hx)

end SolutionsSMul

section SolutionsSelf

variable {S A B X Y : Type*} [SMul S A]

/-- A family `b : X → A` is a **solution of `E` in `A`** if it solves `E` in `(A, id)`. -/
def IsSolution (E : Set (Equation S A X)) (b : X → A) : Prop := IsSolutionIn E id b
/-- Definitional unfolding of `Equation.IsSolution`. -/
theorem isSolution_def (E : Set (Equation S A X)) (b : X → A) :
    IsSolution E b ↔ IsSolutionIn E id b := Iff.rfl
/-- Pointwise characterization of `Equation.IsSolution`. -/
theorem isSolution_iff_forall {E : Set (Equation S A X)} {b : X → A} :
    IsSolution E b ↔ ∀ e ∈ E, e.HoldsIn id b := Iff.rfl
@[simp] theorem isSolution_empty (b : X → A) :
    IsSolution (∅ : Set (Equation S A X)) b := isSolutionIn_empty id b
/-- Antitonicity of `IsSolution` under subsystems. -/
theorem IsSolution.mono {E₁ E₂ : Set (Equation S A X)} {b : X → A}
    (hsub : E₁ ⊆ E₂) (h : IsSolution E₂ b) : IsSolution E₁ b := IsSolutionIn.mono hsub h
@[simp, grind =] theorem isSolution_image_mapVar (g : X → Y) (E : Set (Equation S A X))
    (b : Y → A) : IsSolution (mapVar g '' E) b ↔ IsSolution E (b ∘ g) :=
  isSolutionIn_image_mapVar g E id b
/-- A system `E : Set (Equation S A X)` **has a solution in `A`** if some `b : X → A` solves `E`. -/
def HasSolution (E : Set (Equation S A X)) : Prop := ∃ b : X → A, IsSolution E b
/-- Definitional unfolding of `Equation.HasSolution`. -/
theorem hasSolution_def (E : Set (Equation S A X)) :
    HasSolution E ↔ ∃ b : X → A, IsSolution E b := Iff.rfl
/-- Antitonicity of `HasSolution` under subsystems. -/
theorem HasSolution.mono {E₁ E₂ : Set (Equation S A X)} (hsub : E₁ ⊆ E₂) (h : HasSolution E₂) :
    HasSolution E₁ := let ⟨b, hb⟩ := h; ⟨b, hb.mono hsub⟩
/-- Over a nonempty act `A`, the empty system of equations has a solution in `A`. -/
theorem HasSolution.empty_of_nonempty [hA : Nonempty A] :
    HasSolution (∅ : Set (Equation S A X)) := let ⟨a₀⟩ := hA; ⟨fun _ ↦ a₀, isSolution_empty _⟩
/-- **Retract Transfer of Solutions (Pointwise Form)**: if `r : B →[S] A` retracts `ι : A →[S] B`
and `b : X → B` solves `E` in `(B, ι)`, then `fun x ↦ r (b x)` solves `E` in `A`. -/
theorem IsSolution.of_retract [SMul S B] {E : Set (Equation S A X)} {ι : A →[S] B} {r : B →[S] A}
    (hr : ∀ a : A, r (ι a) = a) {b : X → B} (hb : IsSolutionIn E ι b) :
    IsSolution E (fun x ↦ r (b x)) := by
  intro e he; have h := (hb e he).map_hom r
  have hcomp : (r ∘ ι : A → A) = id := funext hr
  rwa [hcomp] at h
/-- **Retract Transfer of Solvability**: if `r : B →[S] A` retracts `ι : A →[S] B` and `E` has a
solution in `(B, ι)`, then `E` has a solution in `A`. -/
theorem HasSolution.of_retract [SMul S B] {E : Set (Equation S A X)} {ι : A →[S] B} {r : B →[S] A}
    (hr : ∀ a : A, r (ι a) = a) {b : X → B} (hb : IsSolutionIn E ι b) : HasSolution E :=
  ⟨fun x ↦ r (b x), IsSolution.of_retract hr hb⟩
/-- Bundled `IsRetractOf` form of `HasSolution.of_retract`. -/
theorem HasSolution.of_isRetractOf [SMul S B] {E : Set (Equation S A X)} {ι : A →[S] B}
    (hret : MulAction.IsRetractOf S ι) {b : X → B} (hb : IsSolutionIn E ι b) : HasSolution E :=
  let ⟨_, hr⟩ := hret; HasSolution.of_retract hr hb

end SolutionsSelf

section SolutionsMonoid

/-- Bundled `S`-equivariant evaluation morphism `A ⊕ FreeAct S X →[S] B` extending `ι : A →[S] B`
on constants and `FreeAct.lift b` on variable terms. -/
def evalHom {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (ι : A →[S] B) (b : X → B) : A ⊕ FreeAct S X →[S] B :=
  MulActionHom.sumElim ι (FreeAct.lift b)
/-- Definitional unfolding of `Equation.evalHom`. -/
theorem evalHom_def {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (ι : A →[S] B) (b : X → B) : evalHom ι b = MulActionHom.sumElim ι (FreeAct.lift b) := rfl
@[simp, grind =] theorem evalHom_inl {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (ι : A →[S] B) (b : X → B) (a : A) : evalHom ι b (.inl a) = ι a := rfl
@[simp, grind =] theorem evalHom_inr {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (ι : A →[S] B) (b : X → B) (u : FreeAct S X) : evalHom ι b (.inr u) = FreeAct.lift b u := rfl
/-- An equation `e` holds under `(ι, b)` iff `evalHom ι b` equates `e.lhsTerm` and `e.rhsTerm`. -/
theorem holdsIn_iff_evalHom {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (ι : A →[S] B) (b : X → B) (e : Equation S A X) :
    e.HoldsIn ι b ↔ evalHom ι b e.lhsTerm = evalHom ι b e.rhsTerm := by cases e <;> rfl
/-- A system `E : Set (Equation S A X)` is **consistent over `A`** if there exists an injective
`S`-act extension `(B, ι : A →[S] B)` (`B : Type (max u v w)`) in which `E` admits a solution. -/
def IsConsistent {S : Type u} {A : Type v} {X : Type w} [Monoid S] [MulAction S A]
    (E : Set (Equation S A X)) : Prop :=
  ∃ (B : Type (max u v w)) (_ : MulAction S B) (ι : A →[S] B) (b : X → B),
    Function.Injective ι ∧ IsSolutionIn E ι b
/-- Definitional unfolding of `Equation.IsConsistent`. -/
theorem isConsistent_def {S : Type u} {A : Type v} {X : Type w} [Monoid S] [MulAction S A]
    (E : Set (Equation S A X)) :
    IsConsistent E ↔ ∃ (B : Type (max u v w)) (_ : MulAction S B) (ι : A →[S] B) (b : X → B),
      Function.Injective ι ∧ IsSolutionIn E ι b := Iff.rfl
/-- **Kernel Characterization of Solutions**: `b : X → A` solves `E` in `A` iff every `e ∈ E` lies
in `SMulCon.ker (evalHom (MulActionHom.id S) b)`. -/
theorem isSolution_iff_ker_evalHom {S A X : Type*} [Monoid S] [MulAction S A]
    {E : Set (Equation S A X)} {b : X → A} :
    IsSolution E b ↔
      ∀ e ∈ E, (SMulCon.ker (evalHom (MulActionHom.id S) b)) e.lhsTerm e.rhsTerm := by
  refine forall₂_congr fun e _ ↦ ?_
  rw [SMulCon.ker_apply, ← holdsIn_iff_evalHom]; rfl

end SolutionsMonoid

/-! ### 4. Universal Congruences `ρ_Σ` and `κ_Σ` and Universal Solution Property -/

section UniversalCongruences

/-- Generating variable-only relation `H(E)` on `FreeAct S X`. -/
def varRel {S A X : Type*} (E : Set (Equation S A X)) (u v : FreeAct S X) : Prop :=
  ∃ (x : X) (s : S) (y : X) (t : S), Equation.varEq x s y t ∈ E ∧ u = ⟨x, s⟩ ∧ v = ⟨y, t⟩
/-- Definitional unfolding of `Equation.varRel`. -/
theorem varRel_def {S A X : Type*} (E : Set (Equation S A X)) (u v : FreeAct S X) :
    varRel E u v ↔ ∃ x s y t, Equation.varEq x s y t ∈ E ∧ u = ⟨x, s⟩ ∧ v = ⟨y, t⟩ := Iff.rfl
@[simp, grind =] theorem varRel_iff {S A X : Type*} {E : Set (Equation S A X)}
    {u v : FreeAct S X} :
    varRel E u v ↔ Equation.varEq u.var u.scalar v.var v.scalar ∈ E := by
  rcases u with ⟨x, s⟩; rcases v with ⟨y, t⟩
  exact ⟨fun ⟨_, _, _, _, h, hu, hv⟩ ↦ by cases hu; cases hv; exact h,
    fun h ↦ ⟨x, s, y, t, h, rfl, rfl⟩⟩
/-- Generating variable-constant relation `K(E)` between `FreeAct S X` and `A`. -/
def constRel {S A X : Type*} (E : Set (Equation S A X)) (u : FreeAct S X) (a : A) : Prop :=
  ∃ (x : X) (s : S), u = ⟨x, s⟩ ∧ (Equation.varConst x s a ∈ E ∨ Equation.constVar a x s ∈ E)
/-- Definitional unfolding of `Equation.constRel`. -/
theorem constRel_def {S A X : Type*} (E : Set (Equation S A X)) (u : FreeAct S X) (a : A) :
    constRel E u a ↔
      ∃ x s, u = ⟨x, s⟩ ∧ (Equation.varConst x s a ∈ E ∨ Equation.constVar a x s ∈ E) := Iff.rfl
@[simp, grind =] theorem constRel_iff {S A X : Type*} {E : Set (Equation S A X)}
    {u : FreeAct S X} {a : A} :
    constRel E u a ↔
      Equation.varConst u.var u.scalar a ∈ E ∨ Equation.constVar a u.var u.scalar ∈ E := by
  rcases u with ⟨x, s⟩
  exact ⟨fun ⟨_, _, hu, h⟩ ↦ by cases hu; exact h, fun h ↦ ⟨x, s, rfl, h⟩⟩

section RhoAndVarQuot

variable {S A X : Type*} [Monoid S] {E : Set (Equation S A X)}

/-- Universal variable congruence `ρ_E = ⟨H(E)⟩` on `FreeAct S X`. -/
def rhoCon (E : Set (Equation S A X)) : SMulCon S (FreeAct S X) := SMulCon.smulConGen (varRel E)
/-- Definitional unfolding of `Equation.rhoCon`. -/
theorem rhoCon_def (E : Set (Equation S A X)) : rhoCon E = SMulCon.smulConGen (varRel E) := rfl
/-- Every pair in `varRel E` is related by `rhoCon E`. -/
theorem rel_rhoCon_of_varRel {u v : FreeAct S X} (h : varRel E u v) : rhoCon E u v :=
  SMulCon.rel_smulConGen_of h
/-- Every `varEq x s y t ∈ E` relates `⟨x, s⟩` and `⟨y, t⟩` under `rhoCon E`. -/
theorem rel_rhoCon_of_mem {x y : X} {s t : S} (h : Equation.varEq x s y t ∈ E) :
    rhoCon E ⟨x, s⟩ ⟨y, t⟩ := rel_rhoCon_of_varRel (varRel_iff.mpr h)
/-- Monotonicity of `rhoCon` in the equation set `E`. -/
theorem rhoCon_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂) : rhoCon E₁ ≤ rhoCon E₂ :=
  SMulCon.smulConGen_mono fun _ _ huv ↦ varRel_iff.mpr (h (varRel_iff.mp huv))
@[simp, grind =] theorem rhoCon_empty : rhoCon (∅ : Set (Equation S A X)) = ⊥ :=
  le_antisymm (SMulCon.smulConGen_le.mpr fun _ _ h ↦ (varRel_iff.mp h).elim) bot_le
/-- If `E` is finite, then `rhoCon E` is finitely generated as an `SMulCon`. -/
theorem rhoCon_fg_of_finite (hE : E.Finite) : (rhoCon E).FG := by
  let fiber : Equation S A X → Set (FreeAct S X × FreeAct S X)
    | .varEq x s y t => {(⟨x, s⟩, ⟨y, t⟩)} | .varConst _ _ _ | .constVar _ _ _ => ∅
  have hfin : (⋃ e ∈ E, fiber e).Finite := hE.biUnion fun e _ ↦ by
    cases e; · exact Set.finite_singleton _
    all_goals exact Set.finite_empty
  refine ⟨⋃ e ∈ E, fiber e, hfin, ?_⟩
  rw [rhoCon_def]; congr with u v; rcases u with ⟨x, s⟩; rcases v with ⟨y, t⟩
  simp only [varRel_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun h ↦ ⟨.varEq x s y t, h, rfl⟩, fun ⟨e, he, hmem⟩ ↦ ?_⟩
  cases e with
  | varEq x' s' y' t' =>
    simp only [fiber, Set.mem_singleton_iff, Prod.mk.injEq, FreeAct.mk.injEq] at hmem
    rcases hmem with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact he
  | varConst _ _ _ | constVar _ _ _ => cases hmem
/-- Universal variable-only quotient act `C(E) = FreeAct S X / ρ_E`. -/
abbrev varQuot (E : Set (Equation S A X)) : Type _ := (rhoCon E).Quotient
/-- When `X` and `E` are finite, `varQuot E` is finitely presented over `S`. -/
theorem varQuot_finitePresentation_of_finite [Finite X] (hE : E.Finite) :
    MulAction.FinitePresentation S (varQuot E) :=
  (MulAction.finitePresentation_quotient_freeAct_iff (rhoCon E)).mpr (rhoCon_fg_of_finite hE)
/-- Sub-act `B(E) ⊆ C(E)` generated by `[u]_{ρ_E}` for `(u, a) ∈ K(E)`. -/
def constSubact (E : Set (Equation S A X)) : SubMulAction S (varQuot E) :=
  SubMulAction.closure S ((rhoCon E).mk' '' {u : FreeAct S X | ∃ a : A, constRel E u a})
/-- Definitional unfolding of `Equation.constSubact`. -/
theorem constSubact_def (E : Set (Equation S A X)) :
    constSubact E =
      SubMulAction.closure S ((rhoCon E).mk' '' {u : FreeAct S X | ∃ a : A, constRel E u a}) := rfl
@[simp, grind =] theorem mem_constSubact_iff {q : varQuot E} :
    q ∈ constSubact E ↔
      ∃ (u : FreeAct S X) (a : A) (s : S), constRel E u a ∧ s • (rhoCon E).mk' u = q := by
  rw [constSubact_def, SubMulAction.mem_closure_iff]
  exact ⟨fun ⟨_, ⟨u, ⟨a, hua⟩, rfl⟩, s, hq⟩ ↦ ⟨u, a, s, hua, hq⟩,
    fun ⟨u, a, s, hua, hq⟩ ↦ ⟨(rhoCon E).mk' u, ⟨u, ⟨a, hua⟩, rfl⟩, s, hq⟩⟩
/-- If `constRel E u a`, then `(rhoCon E).mk' u ∈ constSubact E`. -/
theorem mk'_mem_constSubact_of_constRel {u : FreeAct S X} {a : A} (h : constRel E u a) :
    (rhoCon E).mk' u ∈ constSubact E := mem_constSubact_iff.mpr ⟨u, a, 1, h, one_smul S _⟩
/-- If `constRel E u a`, then `s • (rhoCon E).mk' u ∈ constSubact E` for all `s : S`. -/
theorem smul_mk'_mem_constSubact_of_constRel {u : FreeAct S X} {a : A} (h : constRel E u a)
    (s : S) : s • (rhoCon E).mk' u ∈ constSubact E :=
  (constSubact E).smul_mem s (mk'_mem_constSubact_of_constRel h)
/-- If `E` is finite, then `constSubact E` is a finitely generated `SubMulAction` of `varQuot E`.
-/
theorem constSubact_fg_of_finite (hE : E.Finite) : (constSubact E).FG := by
  let fiber : Equation S A X → Set (FreeAct S X)
    | .varEq _ _ _ _ => ∅ | .varConst x s _ | .constVar _ x s => {⟨x, s⟩}
  have hfin : (⋃ e ∈ E, fiber e).Finite := hE.biUnion fun e _ ↦ by
    cases e; · exact Set.finite_empty
    all_goals exact Set.finite_singleton _
  have heq : {u : FreeAct S X | ∃ a : A, constRel E u a} = ⋃ e ∈ E, fiber e := by
    ext ⟨x, s⟩; change (∃ a : A, constRel E ⟨x, s⟩ a) ↔ ⟨x, s⟩ ∈ ⋃ e ∈ E, fiber e
    simp only [constRel_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨a, h⟩ ↦ h.elim (fun h ↦ ⟨.varConst x s a, h, rfl⟩)
      fun h ↦ ⟨.constVar a x s, h, rfl⟩, fun ⟨e, he, hmem⟩ ↦ ?_⟩
    cases e with
    | varEq _ _ _ _ => cases hmem
    | varConst x' s' a =>
      simp only [fiber, Set.mem_singleton_iff, FreeAct.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨a, Or.inl he⟩
    | constVar a x' s' =>
      simp only [fiber, Set.mem_singleton_iff, FreeAct.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨a, Or.inr he⟩
  refine ⟨(rhoCon E).mk' '' {u : FreeAct S X | ∃ a : A, constRel E u a}, ?_, rfl⟩
  rw [heq]; exact hfin.image _
/-- Extensionality for `S`-morphisms out of `constSubact E`. -/
theorem constSubact_hom_ext {B : Type*} [MulAction S B] {θ₁ θ₂ : constSubact E →[S] B}
    (h : ∀ (u : FreeAct S X) (a : A) (hu : constRel E u a),
      θ₁ ⟨(rhoCon E).mk' u, mk'_mem_constSubact_of_constRel hu⟩ =
        θ₂ ⟨(rhoCon E).mk' u, mk'_mem_constSubact_of_constRel hu⟩) : θ₁ = θ₂ := by
  refine MulActionHom.ext fun q ↦ ?_
  obtain ⟨u, a, s, hu, hq⟩ := mem_constSubact_iff.mp q.2
  rw [show q = s • ⟨(rhoCon E).mk' u, mk'_mem_constSubact_of_constRel hu⟩ from Subtype.ext hq.symm,
    θ₁.map_smul, θ₂.map_smul, h u a hu]
/-- **Universal Solution Property of `ρ_E`**: any solution `b : X → B` of `E` in `(B, ι)` equates
all pairs `(u, v)` related by `rhoCon E` under `FreeAct.lift b`. -/
theorem rhoCon_imp_eq_of_isSolutionIn {B : Type*} [MulAction S B] {ι : A → B} {b : X → B}
    (hb : IsSolutionIn E ι b) {u v : FreeAct S X} (huv : rhoCon E u v) :
    FreeAct.lift b u = FreeAct.lift b v := by
  have hle : rhoCon E ≤ SMulCon.ker (FreeAct.lift b) :=
    SMulCon.smulConGen_le.mpr fun u' v' huv' ↦ by
      rcases u' with ⟨x, s⟩; rcases v' with ⟨y, t⟩
      exact hb (.varEq x s y t) (varRel_iff.mp huv')
  exact hle huv

end RhoAndVarQuot

section KappaAndAdjQuot

variable {S A X B : Type*} [Monoid S] [MulAction S A] [MulAction S B] {E : Set (Equation S A X)}

/-- Universal adjunction congruence `κ_E = ⟨H(E) ∪ K(E)⟩` on `A ⊕ FreeAct S X`. -/
def kappaCon (E : Set (Equation S A X)) : SMulCon S (A ⊕ FreeAct S X) :=
  SMulCon.smulConGen fun p q ↦ ∃ e ∈ E, p = e.lhsTerm ∧ q = e.rhsTerm
/-- Definitional unfolding of `Equation.kappaCon`. -/
theorem kappaCon_def (E : Set (Equation S A X)) :
    kappaCon E = SMulCon.smulConGen fun p q ↦ ∃ e ∈ E, p = e.lhsTerm ∧ q = e.rhsTerm := rfl
/-- Every equation `e ∈ E` relates `e.lhsTerm` and `e.rhsTerm` under `kappaCon E`. -/
theorem rel_kappaCon_of_mem {e : Equation S A X} (he : e ∈ E) :
    kappaCon E e.lhsTerm e.rhsTerm := SMulCon.rel_smulConGen_of ⟨e, he, rfl, rfl⟩
/-- Equivalence of `kappaCon E` with the congruence generated by `varRel E` and `constRel E`. -/
theorem kappaCon_eq_smulConGen_varRel_constRel (E : Set (Equation S A X)) :
    kappaCon E = SMulCon.smulConGen fun p q : A ⊕ FreeAct S X ↦
      (∃ u v, varRel E u v ∧ p = .inr u ∧ q = .inr v) ∨
      (∃ u a, constRel E u a ∧ p = .inr u ∧ q = .inl a) := by
  refine le_antisymm (SMulCon.smulConGen_le.mpr ?_) (SMulCon.smulConGen_le.mpr ?_)
  · rintro _ _ ⟨e, he, rfl, rfl⟩; cases e with
    | varEq x s y t =>
      exact SMulCon.rel_smulConGen_of (Or.inl ⟨⟨x, s⟩, ⟨y, t⟩, varRel_iff.mpr he, rfl, rfl⟩)
    | varConst x s a =>
      exact SMulCon.rel_smulConGen_of (Or.inr ⟨⟨x, s⟩, a, constRel_iff.mpr (Or.inl he), rfl, rfl⟩)
    | constVar a x s =>
      exact (SMulCon.smulConGen _).symm <|
        SMulCon.rel_smulConGen_of (Or.inr ⟨⟨x, s⟩, a, constRel_iff.mpr (Or.inr he), rfl, rfl⟩)
  · rintro _ _ (⟨u, v, huv, rfl, rfl⟩ | ⟨u, a, hua, rfl, rfl⟩)
    · rcases u with ⟨x, s⟩; rcases v with ⟨y, t⟩
      exact rel_kappaCon_of_mem (e := .varEq x s y t) (varRel_iff.mp huv)
    · rcases u with ⟨x, s⟩; rcases constRel_iff.mp hua with h | h
      · exact rel_kappaCon_of_mem (e := .varConst x s a) h
      · exact (kappaCon E).symm (rel_kappaCon_of_mem (e := .constVar a x s) h)
/-- Monotonicity of `kappaCon` in the equation set `E`. -/
theorem kappaCon_mono {E₁ E₂ : Set (Equation S A X)} (h : E₁ ⊆ E₂) : kappaCon E₁ ≤ kappaCon E₂ :=
  SMulCon.smulConGen_mono fun _ _ ⟨e, he, hp, hq⟩ ↦ ⟨e, h he, hp, hq⟩
@[simp, grind =] theorem kappaCon_empty : kappaCon (∅ : Set (Equation S A X)) = ⊥ :=
  le_antisymm (SMulCon.smulConGen_le.mpr fun _ _ ⟨_, h, _⟩ ↦ h.elim) bot_le
/-- If `E` is finite, then `kappaCon E` is finitely generated as an `SMulCon`. -/
theorem kappaCon_fg_of_finite (hE : E.Finite) : (kappaCon E).FG := by
  refine ⟨(fun e : Equation S A X ↦ (e.lhsTerm, e.rhsTerm)) '' E, hE.image _, ?_⟩
  rw [kappaCon_def]; congr with p q; simp [Prod.ext_iff, @eq_comm _ p, @eq_comm _ q]
/-- Universal adjunction act `A(E) = (A ⊕ FreeAct S X) / κ_E`. -/
abbrev adjQuot (E : Set (Equation S A X)) : Type _ := (kappaCon E).Quotient
/-- Canonical surjective `S`-morphism `τ_E : A ⊕ FreeAct S X →[S] adjQuot E`. -/
def tauHom (E : Set (Equation S A X)) : A ⊕ FreeAct S X →[S] adjQuot E := (kappaCon E).mk'
/-- Definitional unfolding of `Equation.tauHom`. -/
theorem tauHom_def (E : Set (Equation S A X)) : tauHom E = (kappaCon E).mk' := rfl
/-- `tauHom E` is surjective. -/
theorem tauHom_surjective (E : Set (Equation S A X)) : Function.Surjective (tauHom E) :=
  (kappaCon E).mk'_surjective
@[simp, grind =] theorem tauHom_eq_iff {p q : A ⊕ FreeAct S X} :
    tauHom E p = tauHom E q ↔ kappaCon E p q := (kappaCon E).eq_iff
/-- `tauHom E` equates `e.lhsTerm` and `e.rhsTerm` for every `e ∈ E`. -/
theorem tauHom_lhsTerm_eq_rhsTerm {e : Equation S A X} (he : e ∈ E) :
    tauHom E e.lhsTerm = tauHom E e.rhsTerm := tauHom_eq_iff.mpr (rel_kappaCon_of_mem he)
/-- Canonical `S`-morphism `ν_E : A →[S] adjQuot E` restricting `tauHom E` to `A`. -/
def nuHom (E : Set (Equation S A X)) : A →[S] adjQuot E :=
  (tauHom E).comp (MulActionHom.inl S A (FreeAct S X))
/-- Definitional unfolding of `Equation.nuHom`. -/
theorem nuHom_def (E : Set (Equation S A X)) :
    nuHom E = (tauHom E).comp (MulActionHom.inl S A (FreeAct S X)) := rfl
/-- Evaluating `nuHom E` at `a : A` gives `tauHom E (.inl a)`. -/
theorem nuHom_apply (E : Set (Equation S A X)) (a : A) : nuHom E a = tauHom E (.inl a) := rfl
/-- Canonical `S`-morphism `C(E) = varQuot E →[S] adjQuot E = A(E)` induced by `.inr`. -/
def varToAdjHom (E : Set (Equation S A X)) : varQuot E →[S] adjQuot E :=
  (rhoCon E).lift ((tauHom E).comp (MulActionHom.inr S A (FreeAct S X))) <|
    SMulCon.smulConGen_le.mpr fun u v huv ↦ by
      rcases u with ⟨x, s⟩; rcases v with ⟨y, t⟩
      exact tauHom_lhsTerm_eq_rhsTerm (e := .varEq x s y t) (varRel_iff.mp huv)
/-- Definitional unfolding of `Equation.varToAdjHom`. -/
theorem varToAdjHom_def (E : Set (Equation S A X)) :
    varToAdjHom E =
      (rhoCon E).lift ((tauHom E).comp (MulActionHom.inr S A (FreeAct S X)))
        (SMulCon.smulConGen_le.mpr fun u v huv ↦ by
          rcases u with ⟨x, s⟩; rcases v with ⟨y, t⟩
          exact tauHom_lhsTerm_eq_rhsTerm (e := .varEq x s y t) (varRel_iff.mp huv)) := rfl
@[simp, grind =] theorem varToAdjHom_mk' (E : Set (Equation S A X)) (u : FreeAct S X) :
    varToAdjHom E ((rhoCon E).mk' u) = tauHom E (.inr u) := rfl
/-- If `constRel E u a`, then `tauHom E (.inr u) = nuHom E a` in `adjQuot E`. -/
theorem tauHom_inr_eq_nuHom_of_constRel {u : FreeAct S X} {a : A} (h : constRel E u a) :
    tauHom E (.inr u) = nuHom E a := by
  rcases u with ⟨x, s⟩; rcases constRel_iff.mp h with hmem | hmem
  · exact tauHom_lhsTerm_eq_rhsTerm (e := .varConst x s a) hmem
  · exact (tauHom_lhsTerm_eq_rhsTerm (e := .constVar a x s) hmem).symm
/-- Universal variable assignment `x ↦ [x]_{κ_E}` in `adjQuot E`. -/
def univSol (E : Set (Equation S A X)) (x : X) : adjQuot E := tauHom E (.inr (FreeAct.of S x))
/-- Definitional unfolding of `Equation.univSol`. -/
theorem univSol_def (E : Set (Equation S A X)) (x : X) :
    univSol E x = tauHom E (.inr (FreeAct.of S x)) := rfl
/-- Acting by `s : S` on `univSol E x` produces `tauHom E (.inr ⟨x, s⟩)`. -/
theorem smul_univSol (E : Set (Equation S A X)) (s : S) (x : X) :
    s • univSol E x = tauHom E (.inr ⟨x, s⟩) := by
  rw [univSol_def, ← (tauHom E).map_smul]
  change tauHom E (.inr (s • FreeAct.of S x)) = tauHom E (.inr ⟨x, s⟩); rw [FreeAct.smul_of]
@[simp, grind =] theorem lift_univSol (E : Set (Equation S A X)) :
    FreeAct.lift (univSol E) = (tauHom E).comp (MulActionHom.inr S A (FreeAct S X)) :=
  FreeAct.hom_ext fun _ ↦ FreeAct.lift_of (univSol E) _
@[simp, grind =] theorem evalHom_nuHom_univSol (E : Set (Equation S A X)) :
    evalHom (nuHom E) (univSol E) = tauHom E :=
  MulActionHom.ext fun | .inl _ => rfl | .inr ⟨x, s⟩ => smul_univSol E s x
/-- **Universal Descent out of `adjQuot E`**: any `ι : A →[S] B` (into `B` in any universe) and
solution `b : X → B` of `E` in `(B, ι)` induce a canonical `Φ : adjQuot E →[S] B`. -/
def adjQuotDesc (ι : A →[S] B) (b : X → B) (hb : IsSolutionIn E ι b) : adjQuot E →[S] B :=
  (kappaCon E).lift (evalHom ι b) <|
    SMulCon.smulConGen_le.mpr fun _ _ ⟨e, he, hp, hq⟩ ↦ by
      subst hp hq; exact (holdsIn_iff_evalHom ι b e).mp (hb e he)
/-- Definitional unfolding of `Equation.adjQuotDesc`. -/
theorem adjQuotDesc_def (ι : A →[S] B) (b : X → B) (hb : IsSolutionIn E ι b) :
    adjQuotDesc ι b hb = (kappaCon E).lift (evalHom ι b)
      (SMulCon.smulConGen_le.mpr fun _ _ ⟨e, he, hp, hq⟩ ↦ by
        subst hp hq; exact (holdsIn_iff_evalHom ι b e).mp (hb e he)) := rfl
@[simp, grind =] theorem adjQuotDesc_tauHom_inl (ι : A →[S] B) (b : X → B)
    (hb : IsSolutionIn E ι b) (a : A) : adjQuotDesc ι b hb (tauHom E (.inl a)) = ι a := rfl
@[simp, grind =] theorem adjQuotDesc_tauHom_inr (ι : A →[S] B) (b : X → B)
    (hb : IsSolutionIn E ι b) (u : FreeAct S X) :
    adjQuotDesc ι b hb (tauHom E (.inr u)) = FreeAct.lift b u := rfl
@[simp, grind =] theorem adjQuotDesc_nuHom (ι : A →[S] B) (b : X → B)
    (hb : IsSolutionIn E ι b) (a : A) : adjQuotDesc ι b hb (nuHom E a) = ι a := rfl
@[simp, grind =] theorem adjQuotDesc_comp_nuHom (ι : A →[S] B) (b : X → B)
    (hb : IsSolutionIn E ι b) : (adjQuotDesc ι b hb).comp (nuHom E) = ι :=
  MulActionHom.ext fun _ ↦ rfl
@[simp, grind =] theorem adjQuotDesc_univSol (ι : A →[S] B) (b : X → B) (hb : IsSolutionIn E ι b)
    (x : X) : adjQuotDesc ι b hb (univSol E x) = b x := one_smul S (b x)
/-- Evaluating `adjQuotDesc ι b hb` on `varToAdjHom E ((rhoCon E).mk' u)` yields `lift b u`. -/
theorem adjQuotDesc_varToAdjHom_mk' (ι : A →[S] B) (b : X → B) (hb : IsSolutionIn E ι b)
    (u : FreeAct S X) :
    adjQuotDesc ι b hb (varToAdjHom E ((rhoCon E).mk' u)) = FreeAct.lift b u := rfl
/-- Two `S`-morphisms out of `adjQuot E` are equal iff they agree on `nuHom E` and `univSol E`. -/
@[ext] theorem adjQuot_hom_ext {Φ₁ Φ₂ : adjQuot E →[S] B}
    (hν : Φ₁.comp (nuHom E) = Φ₂.comp (nuHom E))
    (hx : ∀ x : X, Φ₁ (univSol E x) = Φ₂ (univSol E x)) : Φ₁ = Φ₂ := by
  refine SMulCon.hom_ext (MulActionHom.ext fun z ↦ ?_)
  cases z with
  | inl a => exact MulActionHom.congr_fun hν a
  | inr u =>
    rcases u with ⟨x, s⟩; change Φ₁ (tauHom E (.inr ⟨x, s⟩)) = Φ₂ (tauHom E (.inr ⟨x, s⟩))
    rw [← smul_univSol, Φ₁.map_smul, Φ₂.map_smul, hx x]
/-- **Universal Property of `adjQuot E` (Existence & Uniqueness)**. -/
theorem existsUnique_adjQuot_hom (ι : A →[S] B) (b : X → B) (hb : IsSolutionIn E ι b) :
    ∃! Φ : adjQuot E →[S] B, Φ.comp (nuHom E) = ι ∧ ∀ x : X, Φ (univSol E x) = b x :=
  ⟨adjQuotDesc ι b hb, ⟨adjQuotDesc_comp_nuHom ι b hb, adjQuotDesc_univSol ι b hb⟩,
    fun _ ⟨hν, hx⟩ ↦ adjQuot_hom_ext hν fun x ↦ (hx x).trans (adjQuotDesc_univSol ι b hb x).symm⟩
/-- The canonical variable assignment `univSol E` always solves `E` in `(adjQuot E, nuHom E)`. -/
theorem isSolutionIn_univSol (E : Set (Equation S A X)) : IsSolutionIn E (nuHom E) (univSol E) := by
  intro e he; rw [holdsIn_iff_evalHom, evalHom_nuHom_univSol]; exact tauHom_lhsTerm_eq_rhsTerm he
/-- Any injective extension `(B, ι)` solving `E` forces `nuHom E` to be injective. -/
theorem nuHom_injective_of_extension (ι : A →[S] B) (hι : Function.Injective ι) {b : X → B}
    (hb : IsSolutionIn E ι b) : Function.Injective (nuHom E) := by
  have hcomp : (adjQuotDesc ι b hb) ∘ (nuHom E) = ι :=
    congrArg DFunLike.coe (adjQuotDesc_comp_nuHom ι b hb)
  exact Function.Injective.of_comp (f := adjQuotDesc ι b hb) (hcomp.symm ▸ hι)
/-- Injectivity of `nuHom E` implies `IsConsistent E` via `(adjQuot E, nuHom E, univSol E)`. -/
theorem isConsistent_of_nuHom_injective (hν : Function.Injective (nuHom E)) : IsConsistent E :=
  ⟨adjQuot E, inferInstance, nuHom E, univSol E, hν, isSolutionIn_univSol E⟩
/-- **Universe-Polymorphic Extension Criterion for Consistency**. -/
theorem IsConsistent.of_extension (ι : A →[S] B) (hι : Function.Injective ι) {b : X → B}
    (hb : IsSolutionIn E ι b) : IsConsistent E :=
  isConsistent_of_nuHom_injective (nuHom_injective_of_extension ι hι hb)
/-- **Universal Consistency Criterion (`ν_E` Injectivity)**: `nuHom E : A →[S] adjQuot E` is
injective if and only if `E` is consistent over `A`. -/
theorem nuHom_injective_iff_isConsistent : Function.Injective (nuHom E) ↔ IsConsistent E :=
  ⟨isConsistent_of_nuHom_injective,
   fun ⟨_, _, ι, _, hι, hb⟩ ↦ nuHom_injective_of_extension ι hι hb⟩
/-- Every system solvable in `A` is consistent over `A`. -/
theorem HasSolution.isConsistent (h : HasSolution E) : IsConsistent E :=
  let ⟨_, hb⟩ := h
  IsConsistent.of_extension (MulActionHom.id S : A →[S] A) Function.injective_id hb

end KappaAndAdjQuot
end UniversalCongruences
end Equation
end MulAction
end

/-! ### 5. Consistency Criteria, Pushout Realization, Retract Criterion, and Transfer -/

public section
open PaperLib
open scoped PaperLib.MulActionEquiv

namespace MulAction

namespace Equation

section ConsistencyAndRetractCriteria

variable {S A X : Type*} [Monoid S] [MulAction S A] {E : Set (Equation S A X)}

private theorem compatCond_of_isConsistent (hE : IsConsistent E) :
    ∀ (u : FreeAct S X) (a : A) (v : FreeAct S X) (b : A),
      constRel E u a → constRel E v b → ∀ s t : S, rhoCon E (s • u) (t • v) → s • a = t • b := by
  rcases hE with ⟨B, _, ι, sol, hι, hsol⟩; intro u a v b hua hvb s t hrho
  have heval_u : FreeAct.lift sol u = ι a := by
    rcases u with ⟨x, r⟩; rcases constRel_iff.mp hua with h | h
    · exact hsol (.varConst x r a) h
    · exact (hsol (.constVar a x r) h).symm
  have heval_v : FreeAct.lift sol v = ι b := by
    rcases v with ⟨y, r⟩; rcases constRel_iff.mp hvb with h | h
    · exact hsol (.varConst y r b) h
    · exact (hsol (.constVar b y r) h).symm
  have hlift := rhoCon_imp_eq_of_isSolutionIn hsol hrho
  rw [map_smul, map_smul, heval_u, heval_v, ← ι.map_smul, ← ι.map_smul] at hlift
  exact hι hlift
private noncomputable def thetaOfCompat
    (hcompat : ∀ (u : FreeAct S X) (a : A) (v : FreeAct S X) (b : A),
      constRel E u a → constRel E v b → ∀ s t : S, rhoCon E (s • u) (t • v) → s • a = t • b) :
    constSubact E →[S] A where
  toFun q :=
    let hq := mem_constSubact_iff.mp q.2
    hq.choose_spec.choose_spec.choose • hq.choose_spec.choose
  map_smul' t q := by
    have h₁ := (mem_constSubact_iff.mp q.2).choose_spec.choose_spec.choose_spec
    have h₂ := (mem_constSubact_iff.mp (t • q).2).choose_spec.choose_spec.choose_spec
    dsimp only; rw [← mul_smul]
    refine hcompat _ _ _ _ h₂.1 h₁.1 _ (t * _) ((rhoCon E).eq_iff.mp ?_)
    rw [map_smul, map_smul, h₂.2, mul_smul, h₁.2]; rfl
private theorem thetaOfCompat_eq
    (hcompat : ∀ (u : FreeAct S X) (a : A) (v : FreeAct S X) (b : A),
      constRel E u a → constRel E v b → ∀ s t : S, rhoCon E (s • u) (t • v) → s • a = t • b)
    {q : constSubact E} {u : FreeAct S X} {a : A} {s : S}
    (hu : constRel E u a) (hq : s • (rhoCon E).mk' u = q.1) :
    thetaOfCompat hcompat q = s • a := by
  have h₀ := (mem_constSubact_iff.mp q.2).choose_spec.choose_spec.choose_spec
  refine hcompat _ _ u a h₀.1 hu _ s ((rhoCon E).eq_iff.mp ?_)
  rw [map_smul, map_smul, h₀.2, hq]
/-- Canonical `S`-morphism `θ : B(E) = constSubact E →[S] A` associated to `hE : IsConsistent E`. -/
noncomputable def thetaHom (hE : IsConsistent E) : constSubact E →[S] A :=
  thetaOfCompat (compatCond_of_isConsistent hE)
/-- Definitional unfolding of `Equation.thetaHom` on elements. -/
theorem thetaHom_def (hE : IsConsistent E) (q : constSubact E) : thetaHom hE q =
    let hq := mem_constSubact_iff.mp q.2
    hq.choose_spec.choose_spec.choose • hq.choose_spec.choose := by rfl
/-- Evaluating `thetaHom hE` on `q` represented as `s • (rhoCon E).mk' u` (`constRel E u a`). -/
theorem thetaHom_eq_of_constRel (hE : IsConsistent E) {q : constSubact E} {u : FreeAct S X} {a : A}
    {s : S} (hu : constRel E u a) (hq : s • (rhoCon E).mk' u = q.1) : thetaHom hE q = s • a :=
  thetaOfCompat_eq (compatCond_of_isConsistent hE) hu hq
/-- Evaluating `thetaHom hE` on `⟨s • (rhoCon E).mk' u, ...⟩` yields `s • a`. -/
theorem thetaHom_apply_smul_mk' (hE : IsConsistent E) {u : FreeAct S X} {a : A}
    (hu : constRel E u a) (s : S) :
    thetaHom hE ⟨s • (rhoCon E).mk' u, smul_mk'_mem_constSubact_of_constRel hu s⟩ = s • a :=
  thetaHom_eq_of_constRel hE hu rfl
/-- Evaluating `thetaHom hE` on `⟨(rhoCon E).mk' u, ...⟩` yields `a`. -/
theorem thetaHom_apply_mk' (hE : IsConsistent E) {u : FreeAct S X} {a : A}
    (hu : constRel E u a) :
    thetaHom hE ⟨(rhoCon E).mk' u, mk'_mem_constSubact_of_constRel hu⟩ = a := by
  simpa using thetaHom_eq_of_constRel hE hu (s := 1) (one_smul S _)
/-- `(nuHom E).comp (thetaHom hE)` agrees with `(varToAdjHom E).comp (constSubact E).subtype`. -/
theorem nuHom_comp_thetaHom (hE : IsConsistent E) :
    (nuHom E).comp (thetaHom hE) = (varToAdjHom E).comp (constSubact E).subtype :=
  constSubact_hom_ext fun u a hu ↦ by
    change nuHom E (thetaHom hE ⟨(rhoCon E).mk' u, mk'_mem_constSubact_of_constRel hu⟩) =
      varToAdjHom E ((rhoCon E).mk' u)
    rw [thetaHom_apply_mk' hE hu, varToAdjHom_mk', tauHom_inr_eq_nuHom_of_constRel hu]
/-- Existence and uniqueness of `θ : constSubact E →[S] A` mapping `s • [u]_{ρ_E} ↦ s • a`. -/
theorem existsUnique_thetaHom (hE : IsConsistent E) :
    ∃! θ : constSubact E →[S] A,
      ∀ (u : FreeAct S X) (a : A) (hu : constRel E u a) (s : S),
        θ ⟨s • (rhoCon E).mk' u, smul_mk'_mem_constSubact_of_constRel hu s⟩ = s • a := by
  refine ⟨thetaHom hE, fun u a hu s ↦ thetaHom_apply_smul_mk' hE hu s, fun θ hθ ↦ ?_⟩
  refine constSubact_hom_ext fun u a hu ↦ ?_
  have h1 := hθ u a hu 1; simp only [one_smul] at h1; rw [thetaHom_apply_mk' hE hu]; exact h1
private theorem isSolutionIn_amalgam (θ : constSubact E →[S] A)
    (hθ : ∀ (u : FreeAct S X) (a : A) (hu : constRel E u a) (s : S),
      θ ⟨s • (rhoCon E).mk' u, smul_mk'_mem_constSubact_of_constRel hu s⟩ = s • a) :
    IsSolutionIn E (MulAction.Amalgam.inl θ (constSubact E).subtype)
      (fun x ↦ MulAction.Amalgam.inr θ (constSubact E).subtype
        ((rhoCon E).mk' (FreeAct.of S x))) := by
  let η₁ := MulAction.Amalgam.inl θ (constSubact E).subtype
  let η₂ := MulAction.Amalgam.inr θ (constSubact E).subtype
  have hsmul : ∀ (x : X) (s : S),
      s • η₂ ((rhoCon E).mk' (FreeAct.of S x)) = η₂ ((rhoCon E).mk' ⟨x, s⟩) := fun x s ↦ by
    rw [← η₂.map_smul, ← (rhoCon E).mk'.map_smul, FreeAct.smul_of]
  intro e he; cases e with
  | varEq x s y t =>
    change s • η₂ ((rhoCon E).mk' (FreeAct.of S x)) = t • η₂ ((rhoCon E).mk' (FreeAct.of S y))
    rw [hsmul, hsmul, (rhoCon E).eq_iff.mpr (rel_rhoCon_of_mem he)]
  | varConst x s a =>
    change s • η₂ ((rhoCon E).mk' (FreeAct.of S x)) = η₁ a
    have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inl he)
    let q₀ : constSubact E := ⟨(rhoCon E).mk' ⟨x, s⟩, mk'_mem_constSubact_of_constRel hu⟩
    have h1 := hθ ⟨x, s⟩ a hu 1; simp only [one_smul] at h1; rw [hsmul]
    change η₂ ((constSubact E).subtype q₀) = η₁ a
    rw [← MulAction.Amalgam.inl_apply_eq_inr_apply θ (constSubact E).subtype q₀, h1]
  | constVar a x s =>
    change η₁ a = s • η₂ ((rhoCon E).mk' (FreeAct.of S x))
    have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inr he)
    let q₀ : constSubact E := ⟨(rhoCon E).mk' ⟨x, s⟩, mk'_mem_constSubact_of_constRel hu⟩
    have h1 := hθ ⟨x, s⟩ a hu 1; simp only [one_smul] at h1; rw [hsmul]
    change η₁ a = η₂ ((constSubact E).subtype q₀)
    rw [← MulAction.Amalgam.inl_apply_eq_inr_apply θ (constSubact E).subtype q₀, h1]
private noncomputable def adjToPushoutHom (hE : IsConsistent E) :
    adjQuot E →[S] MulAction.Amalgam (thetaHom hE) (constSubact E).subtype :=
  adjQuotDesc (MulAction.Amalgam.inl (thetaHom hE) (constSubact E).subtype)
    (fun x ↦ MulAction.Amalgam.inr (thetaHom hE) (constSubact E).subtype
      ((rhoCon E).mk' (FreeAct.of S x)))
    (isSolutionIn_amalgam (thetaHom hE) fun _ _ hu s ↦ thetaHom_apply_smul_mk' hE hu s)
/-- **Pushout Realization of `adjQuot E`**: for any consistent system `hE : IsConsistent E`, the
binary amalgam `A ⊔_{B(E)} C(E)` along `thetaHom hE : constSubact E →[S] A` and
`(constSubact E).subtype` is canonically `S`-equivariantly isomorphic to `adjQuot E` over `A`. -/
noncomputable def amalgamEquivAdjQuot (hE : IsConsistent E) :
    MulAction.Amalgam (thetaHom hE) (constSubact E).subtype ≃[S] adjQuot E where
  toFun := MulAction.Amalgam.desc (nuHom E) (varToAdjHom E) (nuHom_comp_thetaHom hE)
  invFun := adjToPushoutHom hE
  left_inv z := by
    have hhom : (adjToPushoutHom hE).comp
        (MulAction.Amalgam.desc (nuHom E) (varToAdjHom E) (nuHom_comp_thetaHom hE)) =
        MulActionHom.id S :=
      MulAction.Amalgam.hom_ext (MulActionHom.ext fun _ ↦ rfl)
        (SMulCon.hom_ext <| FreeAct.hom_ext fun x ↦ by
          change adjToPushoutHom hE (varToAdjHom E ((rhoCon E).mk' (FreeAct.of S x))) = _
          simp [adjToPushoutHom])
    exact MulActionHom.congr_fun hhom z
  right_inv q := by
    have hhom : (MulAction.Amalgam.desc (nuHom E) (varToAdjHom E) (nuHom_comp_thetaHom hE)).comp
        (adjToPushoutHom hE) = MulActionHom.id S :=
      adjQuot_hom_ext (MulActionHom.ext fun _ ↦ rfl) fun x ↦ by simp [adjToPushoutHom, univSol_def]
    exact MulActionHom.congr_fun hhom q
  map_smul' := map_smul (MulAction.Amalgam.desc (nuHom E) (varToAdjHom E) (nuHom_comp_thetaHom hE))
/-- Definitional unfolding of the forward map of `Equation.amalgamEquivAdjQuot`. -/
theorem amalgamEquivAdjQuot_def (hE : IsConsistent E) :
    (amalgamEquivAdjQuot hE).toMulActionHom =
      MulAction.Amalgam.desc (nuHom E) (varToAdjHom E) (nuHom_comp_thetaHom hE) := by rfl
@[simp, grind =] theorem amalgamEquivAdjQuot_inl (hE : IsConsistent E) (a : A) :
    amalgamEquivAdjQuot hE (MulAction.Amalgam.inl (thetaHom hE) (constSubact E).subtype a) =
      nuHom E a := by rfl
@[simp, grind =] theorem amalgamEquivAdjQuot_inr (hE : IsConsistent E) (q : varQuot E) :
    amalgamEquivAdjQuot hE (MulAction.Amalgam.inr (thetaHom hE) (constSubact E).subtype q) =
      varToAdjHom E q := by rfl
@[simp, grind =] theorem amalgamEquivAdjQuot_symm_nuHom (hE : IsConsistent E) (a : A) :
    (amalgamEquivAdjQuot hE).symm (nuHom E a) =
      MulAction.Amalgam.inl (thetaHom hE) (constSubact E).subtype a :=
  (amalgamEquivAdjQuot hE).toEquiv.injective (by simp)
@[simp, grind =] theorem amalgamEquivAdjQuot_symm_varToAdjHom (hE : IsConsistent E)
    (q : varQuot E) :
    (amalgamEquivAdjQuot hE).symm (varToAdjHom E q) =
      MulAction.Amalgam.inr (thetaHom hE) (constSubact E).subtype q :=
  (amalgamEquivAdjQuot hE).toEquiv.injective (by simp)
@[simp, grind =] theorem amalgamEquivAdjQuot_symm_univSol (hE : IsConsistent E) (x : X) :
    (amalgamEquivAdjQuot hE).symm (univSol E x) =
      MulAction.Amalgam.inr (thetaHom hE) (constSubact E).subtype
        ((rhoCon E).mk' (FreeAct.of S x)) :=
  amalgamEquivAdjQuot_symm_varToAdjHom hE ((rhoCon E).mk' (FreeAct.of S x))
/-- **Equivalent Criteria for Consistency over a Monoid Act**:
(1) `IsConsistent E`, (2) compatibility of `constRel E` across `rhoCon E`,
(3) existence of `θ : constSubact E →[S] A` sending `s • [u]_{ρ_E} ↦ s • a`,
(4) injectivity of `nuHom E : A →[S] adjQuot E`. -/
theorem isConsistent_tfae (E : Set (Equation S A X)) :
    List.TFAE
      [IsConsistent E,
       ∀ (u : FreeAct S X) (a : A) (v : FreeAct S X) (b : A),
         constRel E u a → constRel E v b → ∀ s t : S, rhoCon E (s • u) (t • v) → s • a = t • b,
       ∃ θ : constSubact E →[S] A,
         ∀ (u : FreeAct S X) (a : A) (hu : constRel E u a) (s : S),
           θ ⟨s • (rhoCon E).mk' u, smul_mk'_mem_constSubact_of_constRel hu s⟩ = s • a,
       Function.Injective (nuHom E)] := by
  tfae_have 1 → 2 := compatCond_of_isConsistent
  tfae_have 2 → 3 := fun hcompat ↦
    ⟨thetaOfCompat hcompat, fun _ _ hu s ↦ thetaOfCompat_eq hcompat hu rfl⟩
  tfae_have 3 → 4 := fun ⟨θ, hθ⟩ ↦
    nuHom_injective_of_extension (MulAction.Amalgam.inl θ (constSubact E).subtype)
      (MulAction.Amalgam.inl_injective_of_right_injective Subtype.coe_injective)
      (isSolutionIn_amalgam θ hθ)
  tfae_have 4 → 1 := isConsistent_of_nuHom_injective
  tfae_finish
private def kappaNormalRel (hE : IsConsistent E) :
    (A ⊕ FreeAct S X) → (A ⊕ FreeAct S X) → Prop
  | .inl a₁, .inl a₂ => a₁ = a₂
  | .inr w₁, .inr w₂ =>
      rhoCon E w₁ w₂ ∨
        ∃ (hw₁ : (rhoCon E).mk' w₁ ∈ constSubact E) (hw₂ : (rhoCon E).mk' w₂ ∈ constSubact E),
          thetaHom hE ⟨_, hw₁⟩ = thetaHom hE ⟨_, hw₂⟩
  | .inl a, .inr w | .inr w, .inl a =>
      ∃ hw : (rhoCon E).mk' w ∈ constSubact E, thetaHom hE ⟨_, hw⟩ = a
private theorem theta_congr_rho (hE : IsConsistent E) {w₁ w₂ : FreeAct S X}
    (hr : rhoCon E w₁ w₂) (hw₁ : (rhoCon E).mk' w₁ ∈ constSubact E) :
    ∃ hw₂ : (rhoCon E).mk' w₂ ∈ constSubact E, thetaHom hE ⟨_, hw₂⟩ = thetaHom hE ⟨_, hw₁⟩ := by
  have heq := (rhoCon E).eq_iff.mpr hr
  exact ⟨heq ▸ hw₁, congrArg (thetaHom hE) (Subtype.ext heq.symm)⟩
private noncomputable def kappaNormalCon (hE : IsConsistent E) : SMulCon S (A ⊕ FreeAct S X) where
  r := kappaNormalRel hE
  iseqv :=
    ⟨fun | .inl _ => rfl | .inr w => Or.inl ((rhoCon E).refl w),
     fun {p q} h ↦ match p, q with
       | .inl _, .inl _ => h.symm
       | .inr _, .inr _ =>
         h.elim (Or.inl ∘ (rhoCon E).symm) fun ⟨hw₁, hw₂, hθ⟩ ↦ Or.inr ⟨hw₂, hw₁, hθ.symm⟩
       | .inl _, .inr _ | .inr _, .inl _ => h,
     fun {p q r} h₁ h₂ ↦ match p, q, r with
       | .inl _, .inl _, .inl _ => h₁.trans h₂
       | .inl _, .inl _, .inr _ => h₁ ▸ h₂
       | .inl _, .inr _, .inl _ => let ⟨_, ha₁⟩ := h₁; let ⟨_, ha₂⟩ := h₂; ha₁.symm.trans ha₂
       | .inl _, .inr _, .inr _ =>
         let ⟨hw₁, ha⟩ := h₁
         h₂.elim (fun hr ↦ let ⟨hw₂, hθ⟩ := theta_congr_rho hE hr hw₁; ⟨hw₂, hθ.trans ha⟩)
           fun ⟨_, hw₂, hθ⟩ ↦ ⟨hw₂, hθ.symm.trans ha⟩
       | .inr _, .inl _, .inl _ => h₂ ▸ h₁
       | .inr _, .inl _, .inr _ =>
         let ⟨hw₁, ha₁⟩ := h₁; let ⟨hw₂, ha₂⟩ := h₂; Or.inr ⟨hw₁, hw₂, ha₁.trans ha₂.symm⟩
       | .inr _, .inr _, .inl _ =>
         let ⟨hw₂, ha⟩ := h₂
         h₁.elim (fun hr ↦ let ⟨hw₁, hθ⟩ := theta_congr_rho hE hr.symm hw₂; ⟨hw₁, hθ.trans ha⟩)
           fun ⟨hw₁, _, hθ⟩ ↦ ⟨hw₁, hθ.trans ha⟩
       | .inr _, .inr _, .inr _ =>
         h₁.elim (fun hr₁ ↦
           h₂.elim (fun hr₂ ↦ Or.inl ((rhoCon E).trans hr₁ hr₂)) fun ⟨hw₂, hw₃, hθ₂⟩ ↦
             let ⟨hw₁, hθ₁⟩ := theta_congr_rho hE hr₁.symm hw₂; Or.inr ⟨hw₁, hw₃, hθ₁.trans hθ₂⟩)
           fun ⟨hw₁, hw₂, hθ₁⟩ ↦
             h₂.elim (fun hr₂ ↦
               let ⟨hw₃, hθ₂⟩ := theta_congr_rho hE hr₂ hw₂; Or.inr ⟨hw₁, hw₃, hθ₁.trans hθ₂.symm⟩)
               fun ⟨_, hw₃, hθ₂⟩ ↦ Or.inr ⟨hw₁, hw₃, hθ₁.trans hθ₂⟩⟩
  smul s {p q} h := match p, q with
    | .inl _, .inl _ => congrArg (s • ·) h
    | .inl _, .inr w | .inr w, .inl _ => by
      rcases h with ⟨hw, ha⟩
      have hsw : (rhoCon E).mk' (s • w) ∈ constSubact E := by
        rw [(rhoCon E).mk'.map_smul]; exact (constSubact E).smul_mem s hw
      exact ⟨hsw, by
        rw [show (⟨(rhoCon E).mk' (s • w), hsw⟩ : constSubact E) = s • ⟨_, hw⟩ from
          Subtype.ext ((rhoCon E).mk'.map_smul s w), (thetaHom hE).map_smul, ha]⟩
    | .inr w₁, .inr w₂ =>
      h.elim (Or.inl ∘ (rhoCon E).smul s) fun ⟨hw₁, hw₂, hθ⟩ ↦ by
        have hsw₁ : (rhoCon E).mk' (s • w₁) ∈ constSubact E := by
          rw [(rhoCon E).mk'.map_smul]; exact (constSubact E).smul_mem s hw₁
        have hsw₂ : (rhoCon E).mk' (s • w₂) ∈ constSubact E := by
          rw [(rhoCon E).mk'.map_smul]; exact (constSubact E).smul_mem s hw₂
        exact Or.inr ⟨hsw₁, hsw₂, by
          rw [show (⟨(rhoCon E).mk' (s • w₁), hsw₁⟩ : constSubact E) = s • ⟨_, hw₁⟩ from
            Subtype.ext ((rhoCon E).mk'.map_smul s w₁),
            show (⟨(rhoCon E).mk' (s • w₂), hsw₂⟩ : constSubact E) = s • ⟨_, hw₂⟩ from
            Subtype.ext ((rhoCon E).mk'.map_smul s w₂),
            (thetaHom hE).map_smul, (thetaHom hE).map_smul, hθ]⟩
/-- **Normal Form of `κ_E` on Variable Terms**: when `hE : IsConsistent E`, two variable terms
`w, w' : FreeAct S X` satisfy `kappaCon E (.inr w) (.inr w')` iff either `rhoCon E w w'` or there
exist `u₁, u₂ : constSubact E` with `[w]_{ρ_E} = u₁`, `[w']_{ρ_E} = u₂`, and
`thetaHom hE u₁ = thetaHom hE u₂`. -/
theorem kappaCon_inr_iff (hE : IsConsistent E) {w w' : FreeAct S X} :
    kappaCon E (.inr w) (.inr w') ↔
      rhoCon E w w' ∨
        ∃ u₁ u₂ : constSubact E,
          (rhoCon E).mk' w = u₁.1 ∧ (rhoCon E).mk' w' = u₂.1 ∧
          thetaHom hE u₁ = thetaHom hE u₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : kappaCon E ≤ kappaNormalCon hE := by
      refine SMulCon.smulConGen_le.mpr ?_
      rintro _ _ ⟨e, he, rfl, rfl⟩; cases e with
      | varEq x s y t => exact Or.inl (rel_rhoCon_of_mem he)
      | varConst x s a =>
        have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inl he)
        exact ⟨mk'_mem_constSubact_of_constRel hu, thetaHom_apply_mk' hE hu⟩
      | constVar a x s =>
        have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inr he)
        exact ⟨mk'_mem_constSubact_of_constRel hu, thetaHom_apply_mk' hE hu⟩
    rcases hle h with hrho | ⟨hw, hw', hθ⟩
    · exact Or.inl hrho
    · exact Or.inr ⟨⟨_, hw⟩, ⟨_, hw'⟩, rfl, rfl, hθ⟩
  · rw [← tauHom_eq_iff]
    rcases h with hrho | ⟨u₁, u₂, hu₁, hu₂, hθ⟩
    · change varToAdjHom E ((rhoCon E).mk' w) = varToAdjHom E ((rhoCon E).mk' w')
      rw [(rhoCon E).eq_iff.mpr hrho]
    · change varToAdjHom E ((rhoCon E).mk' w) = varToAdjHom E ((rhoCon E).mk' w')
      rw [hu₁, hu₂]
      change ((varToAdjHom E).comp (constSubact E).subtype) u₁ =
        ((varToAdjHom E).comp (constSubact E).subtype) u₂
      rw [← nuHom_comp_thetaHom hE]; exact congrArg (nuHom E) hθ
/-- **Unconditional Retract Characterization of Solvability**: `E` has a solution in `A` iff
`nuHom E : A →[S] adjQuot E` admits an `S`-equivariant retraction. -/
theorem hasSolution_iff_isRetractOf_nuHom : HasSolution E ↔ MulAction.IsRetractOf S (nuHom E) :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨adjQuotDesc (MulActionHom.id S) b hb, fun _ ↦ rfl⟩,
   fun hret ↦ HasSolution.of_isRetractOf hret (isSolutionIn_univSol E)⟩
/-- **Retract & Extension Criteria for Solvability in `A`**: for `hE : IsConsistent E`,
(1) `HasSolution E`, (2) `MulAction.IsRetractOf S (nuHom E)`, and
(3) `∃ ψ : varQuot E →[S] A, ψ.comp (constSubact E).subtype = thetaHom hE` are equivalent. -/
theorem hasSolution_tfae (hE : IsConsistent E) :
    List.TFAE
      [HasSolution E,
       MulAction.IsRetractOf S (nuHom E),
       ∃ ψ : varQuot E →[S] A, ψ.comp (constSubact E).subtype = thetaHom hE] := by
  tfae_have 1 ↔ 2 := hasSolution_iff_isRetractOf_nuHom
  tfae_have 1 → 3 := by
    rintro ⟨b, hb⟩
    let ψ : varQuot E →[S] A :=
      (rhoCon E).lift (FreeAct.lift b) fun _ _ huv ↦ rhoCon_imp_eq_of_isSolutionIn hb huv
    refine ⟨ψ, constSubact_hom_ext fun u a hu ↦ ?_⟩
    rw [thetaHom_apply_mk' hE hu]; change FreeAct.lift b u = a
    rcases u with ⟨x, s⟩; rcases constRel_iff.mp hu with hmem | hmem
    · exact hb (.varConst x s a) hmem
    · exact (hb (.constVar a x s) hmem).symm
  tfae_have 3 → 1 := by
    rintro ⟨ψ, hψ⟩
    refine ⟨fun x ↦ ψ ((rhoCon E).mk' (FreeAct.of S x)), fun e he ↦ ?_⟩
    have hsmul : ∀ (x : X) (s : S),
        s • ψ ((rhoCon E).mk' (FreeAct.of S x)) = ψ ((rhoCon E).mk' ⟨x, s⟩) := fun x s ↦ by
      rw [← ψ.map_smul, ← (rhoCon E).mk'.map_smul, FreeAct.smul_of]
    cases e with
    | varEq x s y t =>
      change s • ψ ((rhoCon E).mk' (FreeAct.of S x)) = t • ψ ((rhoCon E).mk' (FreeAct.of S y))
      rw [hsmul, hsmul, (rhoCon E).eq_iff.mpr (rel_rhoCon_of_mem he)]
    | varConst x s a =>
      change s • ψ ((rhoCon E).mk' (FreeAct.of S x)) = a
      have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inl he); rw [hsmul]
      change (ψ.comp (constSubact E).subtype)
        ⟨(rhoCon E).mk' ⟨x, s⟩, mk'_mem_constSubact_of_constRel hu⟩ = a
      rw [hψ, thetaHom_apply_mk' hE hu]
    | constVar a x s =>
      change a = s • ψ ((rhoCon E).mk' (FreeAct.of S x))
      have hu : constRel E ⟨x, s⟩ a := constRel_iff.mpr (Or.inr he); rw [hsmul]
      change a = (ψ.comp (constSubact E).subtype)
        ⟨(rhoCon E).mk' ⟨x, s⟩, mk'_mem_constSubact_of_constRel hu⟩
      rw [hψ, thetaHom_apply_mk' hE hu]
  tfae_finish
/-- Antitonicity of `IsConsistent` under subsystems `E₁ ⊆ E₂`. -/
theorem IsConsistent.mono {E₁ E₂ : Set (Equation S A X)} (hsub : E₁ ⊆ E₂)
    (h₂ : IsConsistent E₂) : IsConsistent E₁ := by
  rcases h₂ with ⟨B, instB, ι, b, hι, hb⟩; exact ⟨B, instB, ι, b, hι, hb.mono hsub⟩
/-- **Pushforward of Consistency along `S`-Morphisms**: for any `j : A →[S] B`, if `E` is
consistent over `A`, then `Equation.mapConst j '' E` is consistent over `B`. -/
theorem IsConsistent.mapConst {B : Type*} [MulAction S B] (j : A →[S] B) (hE : IsConsistent E) :
    IsConsistent (Equation.mapConst j '' E) := by
  have hν : Function.Injective (nuHom E) := nuHom_injective_iff_isConsistent.mpr hE
  let P := MulAction.Amalgam j (nuHom E)
  let ιB : B →[S] P := MulAction.Amalgam.inl j (nuHom E)
  let η : adjQuot E →[S] P := MulAction.Amalgam.inr j (nuHom E)
  have hιB : Function.Injective ιB := MulAction.Amalgam.inl_injective_of_right_injective hν
  have hsol : IsSolutionIn (Equation.mapConst j '' E) ιB (η ∘ univSol E) := by
    rw [isSolutionIn_image_mapConst]
    have hcomm : (ιB ∘ j : A → P) = η ∘ nuHom E :=
      funext (MulAction.Amalgam.inl_apply_eq_inr_apply j (nuHom E))
    rw [hcomm]; exact (isSolutionIn_univSol E).map_hom η
  exact IsConsistent.of_extension ιB hιB hsol
/-- Along an injective `S`-morphism `j : A →[S] B`, `Equation.mapConst j '' E` is consistent over
`B` if and only if `E` is consistent over `A`. -/
@[simp, grind =] theorem isConsistent_image_mapConst_iff {B : Type*} [MulAction S B]
    {j : A →[S] B} (hj : Function.Injective j) :
    IsConsistent (Equation.mapConst j '' E) ↔ IsConsistent E := by
  refine ⟨fun ⟨D, _, ιD, b, hιD, hb⟩ ↦ ?_, IsConsistent.mapConst j⟩
  rw [isSolutionIn_image_mapConst] at hb
  exact IsConsistent.of_extension (ιD.comp j) (hιD.comp hj) hb
/-- Along any injective variable map `g : X → Y`, `Equation.mapVar g '' E` is consistent over `A`
if and only if `E` is consistent over `A` (with no nonemptiness assumption on `A`). -/
theorem isConsistent_image_mapVar_iff {Y : Type*} {g : X → Y} (hg : Function.Injective g) :
    IsConsistent (Equation.mapVar g '' E) ↔ IsConsistent E := by
  classical
  refine ⟨fun ⟨B, _, ι, b, hι, hb⟩ ↦ ?_, fun ⟨B, _, ι, b, hι, hb⟩ ↦ ?_⟩
  · rw [isSolutionIn_image_mapVar] at hb; exact IsConsistent.of_extension ι hι hb
  · let inlB : B →[S] B ⊕ Unit := MulActionHom.inl S B Unit
    let ι' : A →[S] B ⊕ Unit := inlB.comp ι
    have hι' : Function.Injective ι' := Sum.inl_injective.comp hι
    let b' : Y → B ⊕ Unit := fun y ↦
      if h : ∃ x : X, g x = y then Sum.inl (b h.choose) else Sum.inr ()
    have hb'_comp : b' ∘ g = inlB ∘ b := by
      ext x; simp only [Function.comp_apply, b']
      split_ifs with hex
      · rw [hg hex.choose_spec]; rfl
      · exact (hex ⟨x, rfl⟩).elim
    have hsol' : IsSolutionIn (Equation.mapVar g '' E) ι' b' := by
      rw [isSolutionIn_image_mapVar, hb'_comp]; exact hb.map_hom inlB
    exact IsConsistent.of_extension ι' hι' hsol'
@[simp, grind =] theorem isConsistent_image_mapVar_equiv {Y : Type*} (e : X ≃ Y)
    (E : Set (Equation S A X)) :
    IsConsistent (Equation.mapVar e '' E) ↔ IsConsistent E :=
  isConsistent_image_mapVar_iff e.injective

end ConsistencyAndRetractCriteria

section SolvabilityTransfer

/-- If `r : B →[S] A` retracts `j : A →[S] B` and `Equation.mapConst j '' E` has a solution in `B`,
then `E` has a solution in `A`. -/
theorem HasSolution.of_retract_mapConst {S A B X : Type*} [SMul S A] [SMul S B]
    {j : A →[S] B} {r : B →[S] A} (hr : ∀ a : A, r (j a) = a)
    {E : Set (Equation S A X)} (hsol : HasSolution (Equation.mapConst j '' E)) :
    HasSolution E := by
  rcases hsol with ⟨b, hb⟩
  exact HasSolution.of_retract hr ((isSolutionIn_image_mapConst j E id b).mp hb)
@[simp, grind =] theorem hasSolution_image_mapVar_equiv {S A X Y : Type*} [SMul S A]
    (e : X ≃ Y) (E : Set (Equation S A X)) :
    HasSolution (Equation.mapVar e '' E) ↔ HasSolution E := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b ∘ e, (isSolution_image_mapVar e E b).mp hb⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  refine ⟨b ∘ e.symm, (isSolution_image_mapVar e E (b ∘ e.symm)).mpr ?_⟩
  have hcomp : (b ∘ e.symm) ∘ e = b := funext fun x ↦ congrArg b (e.symm_apply_apply x)
  rwa [hcomp]
/-- Over a nonempty act `A`, any injective variable map `g : X → Y` preserves and reflects
`HasSolution`. -/
theorem hasSolution_image_mapVar_iff_of_nonempty {S A X Y : Type*} [SMul S A] [hA : Nonempty A]
    {g : X → Y} (hg : Function.Injective g) {E : Set (Equation S A X)} :
    HasSolution (Equation.mapVar g '' E) ↔ HasSolution E := by
  classical
  obtain ⟨a₀⟩ := hA
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b ∘ g, (isSolution_image_mapVar g E b).mp hb⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  let b' : Y → A := fun y ↦ if h : ∃ x : X, g x = y then b h.choose else a₀
  have hb'_comp : b' ∘ g = b := by
    ext x; simp only [Function.comp_apply, b']
    split_ifs with hex
    · exact congrArg b (hg hex.choose_spec)
    · exact (hex ⟨x, rfl⟩).elim
  exact ⟨b', (isSolution_image_mapVar g E b').mpr (hb'_comp.symm ▸ hb)⟩
/-- Restriction of `E : Set (Equation S A X)` to its active variable support `supportVars E`. -/
@[expose] def restrictSupport {S A X : Type*} (E : Set (Equation S A X)) :
    Set (Equation S A (supportVars E)) := Equation.mapVar Subtype.val ⁻¹' E
/-- Definitional unfolding of `Equation.restrictSupport`. -/
theorem restrictSupport_def {S A X : Type*} (E : Set (Equation S A X)) :
    restrictSupport E = Equation.mapVar Subtype.val ⁻¹' E := rfl
@[simp, grind =] theorem image_mapVar_restrictSupport {S A X : Type*}
    (E : Set (Equation S A X)) :
    Equation.mapVar (Subtype.val : supportVars E → X) '' restrictSupport E = E := by
  ext e; simp only [restrictSupport_def, Set.mem_image, Set.mem_preimage]
  refine ⟨fun ⟨_, he', hmap⟩ ↦ hmap ▸ he', fun he ↦ ?_⟩
  have hsub : e.vars ⊆ supportVars E := vars_subset_supportVars he
  cases e with
  | varEq x s y t =>
    exact ⟨.varEq ⟨x, hsub (Set.mem_insert x {y})⟩ s
      ⟨y, hsub (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩ t, he, rfl⟩
  | varConst x s a => exact ⟨.varConst ⟨x, hsub (Set.mem_singleton x)⟩ s a, he, rfl⟩
  | constVar a x s => exact ⟨.constVar a ⟨x, hsub (Set.mem_singleton x)⟩ s, he, rfl⟩
/-- If `E` is finite, then `restrictSupport E` is finite. -/
theorem restrictSupport_finite_of_finite {S A X : Type*} {E : Set (Equation S A X)}
    (hE : E.Finite) : (restrictSupport E).Finite :=
  hE.preimage (mapVar_injective Subtype.coe_injective).injOn
@[simp, grind =] theorem isConsistent_restrictSupport_iff {S A X : Type*}
    [Monoid S] [MulAction S A] (E : Set (Equation S A X)) :
    IsConsistent (restrictSupport E) ↔ IsConsistent E := by
  rw [← isConsistent_image_mapVar_iff Subtype.coe_injective, image_mapVar_restrictSupport]
@[simp, grind =] theorem hasSolution_restrictSupport_iff {S A X : Type*} [SMul S A] [Nonempty A]
    (E : Set (Equation S A X)) : HasSolution (restrictSupport E) ↔ HasSolution E := by
  rw [← hasSolution_image_mapVar_iff_of_nonempty Subtype.coe_injective,
    image_mapVar_restrictSupport]

end SolvabilityTransfer

/-! ### 6. Separating and Non-Vacuity Witnesses -/

section Witnesses

@[instance_reducible]
private def natShiftIntAction : MulAction (Multiplicative ℕ) ℤ where
  smul m z := ((Multiplicative.toAdd m : ℕ) : ℤ) + z
  one_smul z := zero_add z
  mul_smul m₁ m₂ z := by
    change (((Multiplicative.toAdd m₁ : ℕ) + (Multiplicative.toAdd m₂ : ℕ) : ℕ) : ℤ) + z =
      ((Multiplicative.toAdd m₁ : ℕ) : ℤ) + (((Multiplicative.toAdd m₂ : ℕ) : ℤ) + z)
    rw [Nat.cast_add, add_assoc]

/-- **Consistent System Unsolvable in `A`**: over `S = Multiplicative ℕ` acting on `A = ℕ`
(`ofAdd m • n = m + n`), `E = {x + 1 = 0}` is finite and consistent (solved by `x = -1` in `ℤ`),
yet admits no solution in `ℕ` (and `nuHom E` is injective yet admits no retraction). -/
theorem consistent_and_not_hasSolution_nat_shift :
    let E : Set (Equation (Multiplicative ℕ) ℕ Unit) :=
      {.varConst () (Multiplicative.ofAdd 1) 0}
    E.Finite ∧ IsConsistent E ∧ ¬ HasSolution E ∧
      Function.Injective (nuHom E) ∧ ¬ MulAction.IsRetractOf (Multiplicative ℕ) (nuHom E) := by
  intro E
  have hfin : E.Finite := Set.finite_singleton _
  have hcons : IsConsistent E := by
    let _ : MulAction (Multiplicative ℕ) ℤ := natShiftIntAction
    let ι : ℕ →[Multiplicative ℕ] ℤ :=
      { toFun := fun n ↦ (n : ℤ)
        map_smul' := fun m n ↦ by
          change (((Multiplicative.toAdd m : ℕ) + n : ℕ) : ℤ) =
            ((Multiplicative.toAdd m : ℕ) : ℤ) + (n : ℤ)
          exact Nat.cast_add _ n }
    refine IsConsistent.of_extension ι Nat.cast_injective (b := fun _ ↦ (-1 : ℤ)) ?_
    rw [isSolutionIn_singleton, holdsIn_varConst]
    change (1 : ℤ) + (-1 : ℤ) = ((0 : ℕ) : ℤ); omega
  have hnotsol : ¬ HasSolution E := by
    rintro ⟨b, hb⟩
    have heq : Multiplicative.ofAdd 1 • b () = (0 : ℕ) :=
      (isSolutionIn_singleton _ id b).mp hb
    change 1 + b () = 0 at heq; omega
  exact ⟨hfin, hcons, hnotsol, nuHom_injective_iff_isConsistent.mpr hcons,
    hasSolution_iff_isRetractOf_nuHom.not.mp hnotsol⟩
/-- **Inconsistent System over `ℕ`**: over `S = Multiplicative ℕ` acting on `A = ℕ`, the system
`E' = {x + 1 = 0, x + 2 = 0}` is finite yet inconsistent over `ℕ` (`nuHom E'` is not injective). -/
theorem not_isConsistent_nat_double_shift :
    let E : Set (Equation (Multiplicative ℕ) ℕ Unit) :=
      {.varConst () (Multiplicative.ofAdd 1) 0, .varConst () (Multiplicative.ofAdd 2) 0}
    E.Finite ∧ ¬ IsConsistent E ∧ ¬ Function.Injective (nuHom E) := by
  intro E
  have hfin : E.Finite := (Set.finite_singleton _).insert _
  have hnotcons : ¬ IsConsistent E := by
    rintro ⟨B, _, ι, b, hι, hb⟩
    have h1 : Multiplicative.ofAdd 1 • b () = ι 0 := hb _ (Set.mem_insert _ _)
    have h2 : Multiplicative.ofAdd 2 • b () = ι 0 :=
      hb _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmul : (Multiplicative.ofAdd 2 : Multiplicative ℕ) =
        Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := rfl
    rw [hmul, mul_smul, h1, ← ι.map_smul] at h2
    have h01 : (0 : ℕ) = Multiplicative.ofAdd 1 • (0 : ℕ) := hι h2.symm
    change 0 = 1 + 0 at h01; omega
  exact ⟨hfin, hnotcons, nuHom_injective_iff_isConsistent.not.mpr hnotcons⟩
/-- Non-vacuity witness on `[Nontrivial]` `Multiplicative ℕ`-act `ℕ`: `{x + 1 = 1, x + 1 = y + 1}`
has a solution in `ℕ` (`x = y = 0`), is consistent, and separates constant-bearing from
constant-free equations. -/
theorem hasSolution_nat_shift_one :
    let e₁ : Equation (Multiplicative ℕ) ℕ Bool := .varConst true (Multiplicative.ofAdd 1) 1
    let e₂ : Equation (Multiplicative ℕ) ℕ Bool :=
      .varEq true (Multiplicative.ofAdd 1) false (Multiplicative.ofAdd 1)
    ¬ e₁.IsConstantFree ∧ e₂.IsConstantFree ∧
      HasSolution ({e₁, e₂} : Set (Equation (Multiplicative ℕ) ℕ Bool)) ∧
      IsConsistent ({e₁, e₂} : Set (Equation (Multiplicative ℕ) ℕ Bool)) := by
  intro e₁ e₂
  have hsol : HasSolution ({e₁, e₂} : Set (Equation (Multiplicative ℕ) ℕ Bool)) := by
    refine ⟨fun _ ↦ 0, fun e he ↦ ?_⟩
    rcases he with rfl | hmem
    · simp [e₁]
    · rw [Set.mem_singleton_iff.mp hmem]; simp [e₂]
  exact ⟨not_isConstantFree_varConst _ _ _, isConstantFree_varEq _ _ _ _, hsol, hsol.isConsistent⟩

end Witnesses

end Equation

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for `MulAction.IsRetract` and
`MulAction.IsRetractOf`: `ℕ` is a retract of `ℕ ⊕ ℕ` over `Multiplicative ℕ` via `inl`, whereas
`Bool ⊕ Unit` is not a retract of `Bool` over `Equiv.Perm Bool`. -/
theorem exists_nontrivial_isRetract_and_not_isRetract :
    IsRetractOf (Multiplicative ℕ) (MulActionHom.inl (Multiplicative ℕ) ℕ ℕ) ∧
      IsRetract (Multiplicative ℕ) ℕ (ℕ ⊕ ℕ) ∧
      ¬ IsRetract (Equiv.Perm Bool) (Bool ⊕ Unit) Bool := by
  have hpos : IsRetractOf (Multiplicative ℕ) (MulActionHom.inl (Multiplicative ℕ) ℕ ℕ) :=
    ⟨MulActionHom.sumElim (MulActionHom.id (Multiplicative ℕ))
      (MulActionHom.id (Multiplicative ℕ)), fun _ ↦ rfl⟩
  refine ⟨hpos, hpos.isRetract, fun ⟨ι, _, hr⟩ ↦ ?_⟩
  have hinj : Function.Injective ι := Function.LeftInverse.injective hr
  have hcard := Nat.card_le_card_of_injective ι hinj
  have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have hsum : Nat.card (Bool ⊕ Unit) = 3 := by
    rw [Nat.card_sum, hbool, Nat.card_unique (α := Unit)]
  omega

end MulAction

end
