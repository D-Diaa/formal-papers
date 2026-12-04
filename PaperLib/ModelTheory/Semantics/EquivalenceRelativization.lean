/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.ModelTheory.Satisfiability

/-!
# Two-Class Equivalence Relativization of Quantified Boolean Formulas

This module formalizes the model-theoretic relativization of quantified Boolean formulas (`QBF`)
into first-order structures, classes, and theories equipped with a definable equivalence relation
admitting at least two inequivalent elements. Given any first-order language `L` and a binary
formula `eqv : L.Formula (Fin 2)` interpreted as an equivalence relation on a structure `M` with two
`eqv`-inequivalent elements `c₀` and `c₁`, restricting quantifiers to the union `[c₀] ∪ [c₁]` of
their two equivalence classes yields a quotient isomorphic to the two-element Boolean algebra
`Bool`. Consequently, truth of closed quantified Boolean formulas reduces equivalently to
satisfaction of relativized sentences in `M` and to semantic consequence in any `eqv`-nontrivial
first-order theory `T` (including the theory of pure equality on nontrivial domains).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.relFormula₂`: binary formula `R(x₀, x₁)` associated with
  `R : L.Relations 2`.
* `PaperLib.ModelTheory.equalFormula`: binary equality formula `x₀ = x₁` in language `L`.
* `PaperLib.ModelTheory.IsFormulaEquiv`: `eqv : L.Formula (Fin 2)` defines an equivalence relation
  on `M`.
* `PaperLib.ModelTheory.IsFormulaNontrivial`: `M` contains two elements not related by `eqv`.
* `PaperLib.ModelTheory.IsClassEquivNontrivial`: every member of a class `K` of `L`-structures
  interprets `eqv` as an equivalence relation, and at least one member is `eqv`-nontrivial.
* `PaperLib.ModelTheory.IsTheoryEquivNontrivial`: every model of `T : L.Theory` interprets `eqv` as
  an equivalence relation, and `T` admits at least one `eqv`-nontrivial model.
* `PaperLib.ModelTheory.bindFreeAll`, `PaperLib.ModelTheory.bindFreeEx`: universal and existential
  quantification of a designated free variable in `L.Formula (Fin 2 ⊕ V)`.
* `PaperLib.ModelTheory.relativizeQBF`: translation of `QBF V` into `L.Formula (Fin 2 ⊕ V)`
  relativized to two equivalence-class parameters.
* `PaperLib.ModelTheory.existsRelativizeQBF`, `PaperLib.ModelTheory.forallRelativizeQBF`:
  existentially and universally parameterized closed `L.Sentence` relativizations of `QBF V`.

## Main results

* `PaperLib.ModelTheory.realize_relativizeQBF_iff`: under an equivalence relation `eqv` with
  `¬eqv(c₀, c₁)`, the relativized formula holds in `M` iff the `QBF` evaluates to `true`.
* `PaperLib.ModelTheory.realize_existsRelativizeQBF_iff`,
  `PaperLib.ModelTheory.realize_forallRelativizeQBF_iff`: on any `eqv`-nontrivial structure where
  `eqv` is an equivalence relation, both closed relativizations agree with `QBF` truth.
* `PaperLib.ModelTheory.models_forallRelativizeQBF_iff`: for any `eqv`-nontrivial theory `T`,
  `T ⊨ᵇ forallRelativizeQBF eqv φ` iff the closed `QBF` `φ` evaluates to `true`.
* `PaperLib.ModelTheory.models_forallRelativizeQBF_equalFormula_iff`: pure-equality specialization
  for any first-order theory admitting a `Nontrivial` model.
* `PaperLib.ModelTheory.realize_forallRelativizeQBF_of_all_equiv`,
  `PaperLib.ModelTheory.not_realize_existsRelativizeQBF_of_all_equiv`: sharpness of the
  `IsFormulaNontrivial` hypothesis when all elements lie in a single `eqv`-class.

## References

* Y. L. Ershov, I. A. Lavrov, A. D. Taimanov, and M. A. Taitslin, *Elementary theories*, Russian
  Mathematical Surveys 20(4), 1965, pp. 35–100, doi:10.1070/RM1965v020n04ABEH001188.
* M. O. Rabin, *Decidable theories*, in Handbook of Mathematical Logic, Studies in Logic and the
  Foundations of Mathematics 90, North-Holland, 1977, ISBN 978-0-7204-2285-6, pp. 595–629.
* N. Immerman, *Descriptive Complexity*, Graduate Texts in Computer Science, Springer, 1999,
  ISBN 978-0-387-98600-5.
-/

public section

universe u v w

open FirstOrder Language Cslib.Logic.PL

namespace PaperLib.ModelTheory

section EquivalencePredicates

variable {L : FirstOrder.Language.{u, v}}

/-- The binary `L`-formula `R(x₀, x₁)` attached to a binary relation symbol `R : L.Relations 2`. -/
def relFormula₂ (r : L.Relations 2) : L.Formula (Fin 2) :=
  Relations.formula₂ r (Term.var 0) (Term.var 1)

@[simp]
theorem realize_relFormula₂ {M : Type w} [L.Structure M] (r : L.Relations 2) (xs : Fin 2 → M) :
    (relFormula₂ r).Realize xs ↔ Structure.RelMap r ![xs 0, xs 1] := by
  simp [relFormula₂]

/-- The binary equality formula `x₀ = x₁` in a first-order language `L`. -/
def equalFormula (L : FirstOrder.Language.{u, v}) : L.Formula (Fin 2) :=
  Term.equal (Term.var 0) (Term.var 1)

@[simp]
theorem realize_equalFormula {M : Type w} [L.Structure M] (xs : Fin 2 → M) :
    (equalFormula L).Realize xs ↔ xs 0 = xs 1 := by
  simp [equalFormula]

/-- A binary formula `eqv : L.Formula (Fin 2)` defines an equivalence relation on an `L`-structure
`M`. -/
def IsFormulaEquiv (eqv : L.Formula (Fin 2)) (M : Type w) [L.Structure M] : Prop :=
  Equivalence fun x y : M ↦ eqv.Realize ![x, y]

/-- Characterization of `IsFormulaEquiv` via reflexivity, symmetry, and transitivity. -/
theorem isFormulaEquiv_iff {eqv : L.Formula (Fin 2)} {M : Type w} [L.Structure M] :
    IsFormulaEquiv eqv M ↔
      (∀ x : M, eqv.Realize ![x, x]) ∧
      (∀ {x y : M}, eqv.Realize ![x, y] → eqv.Realize ![y, x]) ∧
      (∀ {x y z : M}, eqv.Realize ![x, y] → eqv.Realize ![y, z] → eqv.Realize ![x, z]) :=
  ⟨fun h ↦ ⟨h.refl, fun hxy ↦ h.symm hxy, fun hxy hyz ↦ h.trans hxy hyz⟩,
    fun ⟨hrefl, hsymm, htrans⟩ ↦ ⟨hrefl, hsymm, htrans⟩⟩

/-- Equality `equalFormula L` defines an equivalence relation on every `L`-structure `M`. -/
theorem isFormulaEquiv_equalFormula (M : Type w) [L.Structure M] :
    IsFormulaEquiv (equalFormula L) M := by
  refine ⟨fun x ↦ ?_, fun hxy ↦ ?_, fun hxy hyz ↦ ?_⟩ <;>
    simp_all [equalFormula]

/-- An `L`-structure `M` is `eqv`-nontrivial when it contains at least two elements not related by
`eqv`. -/
def IsFormulaNontrivial (eqv : L.Formula (Fin 2)) (M : Type w) [L.Structure M] : Prop :=
  ∃ a b : M, ¬eqv.Realize ![a, b]

/-- Explicit existential characterization of `IsFormulaNontrivial`. -/
theorem isFormulaNontrivial_iff {eqv : L.Formula (Fin 2)} {M : Type w} [L.Structure M] :
    IsFormulaNontrivial eqv M ↔ ∃ a b : M, ¬eqv.Realize ![a, b] :=
  Iff.rfl

/-- For `equalFormula L`, `eqv`-nontriviality coincides with `Nontrivial M`. -/
theorem isFormulaNontrivial_equalFormula_iff {M : Type w} [L.Structure M] :
    IsFormulaNontrivial (equalFormula L) M ↔ Nontrivial M := by
  simp [IsFormulaNontrivial, nontrivial_iff]

/-- Every `eqv`-nontrivial `L`-structure is nonempty. -/
theorem IsFormulaNontrivial.nonempty {eqv : L.Formula (Fin 2)} {M : Type w} [L.Structure M]
    (h : IsFormulaNontrivial eqv M) : Nonempty M :=
  let ⟨a, _, _⟩ := h
  ⟨a⟩

/-- A class `K` of bundled `L`-structures is `eqv`-nontrivial when every member interprets `eqv` as
an equivalence relation and at least one member is `eqv`-nontrivial. -/
def IsClassEquivNontrivial (eqv : L.Formula (Fin 2))
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) : Prop :=
  (∀ S ∈ K, IsFormulaEquiv eqv S) ∧ ∃ S ∈ K, IsFormulaNontrivial eqv S

/-- Characterization of `IsClassEquivNontrivial`. -/
theorem isClassEquivNontrivial_iff {eqv : L.Formula (Fin 2)}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} :
    IsClassEquivNontrivial eqv K ↔
      (∀ S ∈ K, IsFormulaEquiv eqv S) ∧ ∃ S ∈ K, IsFormulaNontrivial eqv S :=
  Iff.rfl

/-- A first-order theory `T : L.Theory` is `eqv`-nontrivial when every model of `T` interprets
`eqv` as an equivalence relation and `T` admits at least one `eqv`-nontrivial model. -/
def IsTheoryEquivNontrivial (eqv : L.Formula (Fin 2)) (T : L.Theory) : Prop :=
  (∀ M : Theory.ModelType.{u, v, max u v} T, IsFormulaEquiv eqv M) ∧
    ∃ M : Theory.ModelType.{u, v, max u v} T, IsFormulaNontrivial eqv M

/-- Characterization of `IsTheoryEquivNontrivial`. -/
theorem isTheoryEquivNontrivial_iff {eqv : L.Formula (Fin 2)} {T : L.Theory} :
    IsTheoryEquivNontrivial eqv T ↔
      (∀ M : Theory.ModelType.{u, v, max u v} T, IsFormulaEquiv eqv M) ∧
        ∃ M : Theory.ModelType.{u, v, max u v} T, IsFormulaNontrivial eqv M :=
  Iff.rfl

end EquivalencePredicates

section Relativization

variable {L : FirstOrder.Language.{u, v}} {V : Type*}

/-- Substitute two free variables `t₁, t₂ : Fin 2 ⊕ V` into a binary formula `eqv`. -/
def pairFormulaAt (eqv : L.Formula (Fin 2)) (t₁ t₂ : Fin 2 ⊕ V) : L.Formula (Fin 2 ⊕ V) :=
  eqv.relabel ![t₁, t₂]

@[simp]
theorem realize_pairFormulaAt {M : Type w} [L.Structure M] (eqv : L.Formula (Fin 2))
    (t₁ t₂ : Fin 2 ⊕ V) (env : Fin 2 ⊕ V → M) :
    (pairFormulaAt eqv t₁ t₂).Realize env ↔ eqv.Realize ![env t₁, env t₂] := by
  rw [pairFormulaAt, Formula.realize_relabel]
  have hfn : env ∘ ![t₁, t₂] = ![env t₁, env t₂] := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  rw [hfn]

/-- Membership of `u` in the union `[c₀] ∪ [c₁]` of the two `eqv`-classes of the parameters
`Sum.inl 0` and `Sum.inl 1`. -/
def inTwoClasses (eqv : L.Formula (Fin 2)) (u : Fin 2 ⊕ V) : L.Formula (Fin 2 ⊕ V) :=
  pairFormulaAt eqv u (Sum.inl 0) ⊔ pairFormulaAt eqv u (Sum.inl 1)

@[simp]
theorem realize_inTwoClasses {M : Type w} [L.Structure M] (eqv : L.Formula (Fin 2))
    (u : Fin 2 ⊕ V) (env : Fin 2 ⊕ V → M) :
    (inTwoClasses eqv u).Realize env ↔
      eqv.Realize ![env u, env (Sum.inl 0)] ∨ eqv.Realize ![env u, env (Sum.inl 1)] := by
  simp [inTwoClasses]

/-- Universally quantify the free variable `Sum.inr x` inside `θ : L.Formula (Fin 2 ⊕ V)`. -/
def bindFreeAll [DecidableEq V] (x : V) (θ : L.Formula (Fin 2 ⊕ V)) : L.Formula (Fin 2 ⊕ V) :=
  (BoundedFormula.relabel
    (fun s : Fin 2 ⊕ V ↦
      match s with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl (Sum.inr y))
    θ).all

/-- Existentially quantify the free variable `Sum.inr x` inside `θ : L.Formula (Fin 2 ⊕ V)`. -/
def bindFreeEx [DecidableEq V] (x : V) (θ : L.Formula (Fin 2 ⊕ V)) : L.Formula (Fin 2 ⊕ V) :=
  (BoundedFormula.relabel
    (fun s : Fin 2 ⊕ V ↦
      match s with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl (Sum.inr y))
    θ).ex

private theorem relabel_bindFree_env [DecidableEq V] {M : Type w} (x : V) (p : Fin 2 → M)
    (v : V → M) (xs : Fin 0 → M) (m : M) :
    (Sum.elim (Sum.elim p v) (Fin.snoc xs m ∘ Fin.castAdd 0) ∘
        fun s : Fin 2 ⊕ V ↦
          match s with
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl (Sum.inr y)) =
      Sum.elim p (Function.update v x m) := by
  ext s
  cases s with
  | inl i => rfl
  | inr y =>
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, Function.comp_apply, Sum.elim_inr, Function.update_self]
      rfl
    · simp [hy]

theorem realize_bindFreeAll [DecidableEq V] {M : Type w} [L.Structure M] (x : V)
    (θ : L.Formula (Fin 2 ⊕ V)) (p : Fin 2 → M) (v : V → M) :
    (bindFreeAll x θ).Realize (Sum.elim p v) ↔
      ∀ m : M, θ.Realize (Sum.elim p (Function.update v x m)) := by
  rw [bindFreeAll, Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun m ↦ ?_
  rw [BoundedFormula.realize_relabel, relabel_bindFree_env]
  have hxs : Fin.snoc (default : Fin 0 → M) m ∘ Fin.natAdd 1 = (default : Fin 0 → M) := by
    ext i
    exact i.elim0
  rw [hxs]
  rfl

theorem realize_bindFreeEx [DecidableEq V] {M : Type w} [L.Structure M] (x : V)
    (θ : L.Formula (Fin 2 ⊕ V)) (p : Fin 2 → M) (v : V → M) :
    (bindFreeEx x θ).Realize (Sum.elim p v) ↔
      ∃ m : M, θ.Realize (Sum.elim p (Function.update v x m)) := by
  rw [bindFreeEx, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun m ↦ ?_
  rw [BoundedFormula.realize_relabel, relabel_bindFree_env]
  have hxs : Fin.snoc (default : Fin 0 → M) m ∘ Fin.natAdd 1 = (default : Fin 0 → M) := by
    ext i
    exact i.elim0
  rw [hxs]
  rfl

/-- Relativize a quantified Boolean formula `φ : QBF V` to the two `eqv`-classes parameterized by
`Sum.inl 0` (representing `false`) and `Sum.inl 1` (representing `true`). -/
def relativizeQBF [DecidableEq V] (eqv : L.Formula (Fin 2)) : QBF V → L.Formula (Fin 2 ⊕ V)
  | .var x => pairFormulaAt eqv (Sum.inr x) (Sum.inl 1)
  | .top => ⊤
  | .bot => ⊥
  | .not φ => (relativizeQBF eqv φ).not
  | .and φ ψ => relativizeQBF eqv φ ⊓ relativizeQBF eqv ψ
  | .or φ ψ => relativizeQBF eqv φ ⊔ relativizeQBF eqv ψ
  | .ex x φ => bindFreeEx x (inTwoClasses eqv (Sum.inr x) ⊓ relativizeQBF eqv φ)
  | .all x φ => bindFreeAll x ((inTwoClasses eqv (Sum.inr x)).imp (relativizeQBF eqv φ))

/-- Under an equivalence relation `eqv` on `M` and two `eqv`-inequivalent elements `c₀, c₁ : M`,
`relativizeQBF eqv φ` holds under an `M`-assignment `v` coupled to a Boolean assignment `σ` on all
free variables of `φ` if and only if `φ.eval σ = true`. -/
theorem realize_relativizeQBF_iff [DecidableEq V] {M : Type w} [L.Structure M]
    {eqv : L.Formula (Fin 2)} (hEqv : IsFormulaEquiv eqv M) {c₀ c₁ : M}
    (hne : ¬eqv.Realize ![c₀, c₁]) (φ : QBF V) {v : V → M} {σ : V → Bool}
    (hcoupl : ∀ x ∈ φ.freeVars, eqv.Realize ![v x, cond (σ x) c₁ c₀]) :
    (relativizeQBF eqv φ).Realize (Sum.elim ![c₀, c₁] v) ↔ φ.eval σ = true := by
  induction φ generalizing v σ with
  | var x =>
    have hx : eqv.Realize ![v x, cond (σ x) c₁ c₀] := hcoupl x (by simp [QBF.freeVars])
    simp only [relativizeQBF, realize_pairFormulaAt, Sum.elim_inr, Sum.elim_inl,
      Matrix.cons_val_one, Matrix.cons_val_zero, QBF.eval_var]
    cases hσ : σ x
    · simp only [hσ, Bool.cond_false] at hx ⊢
      exact ⟨fun h1 ↦ False.elim (hne (hEqv.trans (hEqv.symm hx) h1)), fun h ↦ Bool.noConfusion h⟩
    · simp only [hσ, Bool.cond_true] at hx ⊢
      exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
  | top => simp [relativizeQBF]
  | bot => simp [relativizeQBF]
  | not φ ih =>
    have ih' := ih hcoupl
    simp only [relativizeQBF, Formula.realize_not, QBF.eval_not, Bool.not_eq_true']
    rw [ih']
    cases φ.eval σ <;> simp
  | and φ ψ ihφ ihψ =>
    have hφ := ihφ fun y hy ↦ hcoupl y (by simp [QBF.freeVars, hy])
    have hψ := ihψ fun y hy ↦ hcoupl y (by simp [QBF.freeVars, hy])
    simp [relativizeQBF, hφ, hψ]
  | or φ ψ ihφ ihψ =>
    have hφ := ihφ fun y hy ↦ hcoupl y (by simp [QBF.freeVars, hy])
    have hψ := ihψ fun y hy ↦ hcoupl y (by simp [QBF.freeVars, hy])
    simp [relativizeQBF, hφ, hψ]
  | ex x φ ih =>
    simp only [relativizeQBF, realize_bindFreeEx, Formula.realize_inf, realize_inTwoClasses,
      Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
      QBF.eval_ex_eq_true_iff]
    constructor
    · rintro ⟨m, hm, hreal⟩
      rcases hm with hm0 | hm1
      · refine ⟨false, (ih ?_).mp hreal⟩
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simpa using hm0
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])
      · refine ⟨true, (ih ?_).mp hreal⟩
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simpa using hm1
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])
    · rintro ⟨b, hb⟩
      refine ⟨cond b c₁ c₀, ?_, (ih ?_).mpr hb⟩
      · cases b
        · exact Or.inl (hEqv.refl c₀)
        · exact Or.inr (hEqv.refl c₁)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp [hEqv.refl]
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])
  | all x φ ih =>
    simp only [relativizeQBF, realize_bindFreeAll, Formula.realize_imp, realize_inTwoClasses,
      Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
      QBF.eval_all_eq_true_iff]
    constructor
    · intro hall b
      refine (ih ?_).mp (hall (cond b c₁ c₀) ?_)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp [hEqv.refl]
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])
      · cases b
        · exact Or.inl (hEqv.refl c₀)
        · exact Or.inr (hEqv.refl c₁)
    · intro hall m hm
      rcases hm with hm0 | hm1
      · refine (ih ?_).mpr (hall false)
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simpa using hm0
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])
      · refine (ih ?_).mpr (hall true)
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simpa using hm1
        · simpa [hyx] using hcoupl y (by simp [QBF.freeVars, hy, hyx])

/-- Project `L.Formula (Fin 2 ⊕ V)` to `L.BoundedFormula Empty 2` by mapping `Sum.inl i` to `Fin 2`
and unused free `V`-variables to `0 : Fin 2`. -/
def closeVarsToTwo (θ : L.Formula (Fin 2 ⊕ V)) : L.BoundedFormula Empty 2 :=
  BoundedFormula.relabel
    (fun s : Fin 2 ⊕ V ↦
      match s with
      | Sum.inl i => Sum.inr i
      | Sum.inr _ => Sum.inr 0)
    θ

@[simp]
theorem realize_closeVarsToTwo {M : Type w} [L.Structure M] (θ : L.Formula (Fin 2 ⊕ V))
    (v₀ : Empty → M) (p : Fin 2 → M) :
    (closeVarsToTwo θ).Realize v₀ p ↔ θ.Realize (Sum.elim p fun _ ↦ p 0) := by
  rw [closeVarsToTwo, BoundedFormula.realize_relabel]
  have hfn :
      (Sum.elim v₀ (p ∘ Fin.castAdd 0) ∘ fun s : Fin 2 ⊕ V ↦
          match s with
          | Sum.inl i => Sum.inr i
          | Sum.inr _ => Sum.inr 0) =
        Sum.elim p fun _ ↦ p 0 := by
    ext s
    cases s <;> rfl
  have hxs : p ∘ Fin.natAdd 2 = (default : Fin 0 → M) := by
    ext i
    exact i.elim0
  rw [hfn, hxs]
  rfl

private theorem fin_two_vec_eq {M : Type w} (p : Fin 2 → M) : (![p 0, p 1] : Fin 2 → M) = p := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rfl
  · rfl
  · omega

/-- Existentially parameterized closed sentence `∃ c₀ c₁, ¬eqv(c₀, c₁) ∧ relativizeQBF eqv φ`. -/
def existsRelativizeQBF [DecidableEq V] (eqv : L.Formula (Fin 2)) (φ : QBF V) : L.Sentence :=
  (closeVarsToTwo
    ((pairFormulaAt eqv (Sum.inl 0) (Sum.inl 1)).not ⊓ relativizeQBF eqv φ)).exs

/-- Universally parameterized closed sentence `∀ c₀ c₁, ¬eqv(c₀, c₁) → relativizeQBF eqv φ`. -/
def forallRelativizeQBF [DecidableEq V] (eqv : L.Formula (Fin 2)) (φ : QBF V) : L.Sentence :=
  (closeVarsToTwo
    ((pairFormulaAt eqv (Sum.inl 0) (Sum.inl 1)).not.imp (relativizeQBF eqv φ))).alls

/-- On any `eqv`-nontrivial structure `M` where `eqv` is an equivalence relation, a closed `QBF` `φ`
evaluates to `true` iff `M` models `existsRelativizeQBF eqv φ`. -/
theorem realize_existsRelativizeQBF_iff [DecidableEq V] {M : Type w} [L.Structure M]
    {eqv : L.Formula (Fin 2)} (hEqv : IsFormulaEquiv eqv M) (hNt : IsFormulaNontrivial eqv M)
    {φ : QBF V} (hφ : φ.Closed) :
    M ⊨ existsRelativizeQBF eqv φ ↔ φ.eval (fun _ ↦ false) = true := by
  rw [existsRelativizeQBF, Sentence.Realize, BoundedFormula.realize_exs]
  simp only [realize_closeVarsToTwo, Formula.realize_inf, Formula.realize_not,
    realize_pairFormulaAt, Sum.elim_inl]
  constructor
  · rintro ⟨p, hne, hreal⟩
    have hiff := realize_relativizeQBF_iff (v := fun _ ↦ p 0) (σ := fun _ ↦ false) hEqv hne φ
      (fun x hx ↦ by
        rw [hφ] at hx
        exact absurd hx (Finset.notMem_empty x))
    rw [fin_two_vec_eq p] at hiff
    exact hiff.mp hreal
  · intro heval
    obtain ⟨c₀, c₁, hne⟩ := hNt
    refine ⟨![c₀, c₁], hne, ?_⟩
    exact (realize_relativizeQBF_iff (v := fun _ ↦ c₀) (σ := fun _ ↦ false) hEqv hne φ
      (fun x hx ↦ by
        rw [hφ] at hx
        exact absurd hx (Finset.notMem_empty x))).mpr heval

/-- On any `eqv`-nontrivial structure `M` where `eqv` is an equivalence relation, a closed `QBF` `φ`
evaluates to `true` iff `M` models `forallRelativizeQBF eqv φ`. -/
theorem realize_forallRelativizeQBF_iff [DecidableEq V] {M : Type w} [L.Structure M]
    {eqv : L.Formula (Fin 2)} (hEqv : IsFormulaEquiv eqv M) (hNt : IsFormulaNontrivial eqv M)
    {φ : QBF V} (hφ : φ.Closed) :
    M ⊨ forallRelativizeQBF eqv φ ↔ φ.eval (fun _ ↦ false) = true := by
  rw [forallRelativizeQBF, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [realize_closeVarsToTwo, Formula.realize_imp, Formula.realize_not,
    realize_pairFormulaAt, Sum.elim_inl]
  constructor
  · intro hall
    obtain ⟨c₀, c₁, hne⟩ := hNt
    have hreal := hall ![c₀, c₁] hne
    exact (realize_relativizeQBF_iff (v := fun _ ↦ c₀) (σ := fun _ ↦ false) hEqv hne φ
      (fun x hx ↦ by
        rw [hφ] at hx
        exact absurd hx (Finset.notMem_empty x))).mp hreal
  · intro heval p hne
    have hiff := realize_relativizeQBF_iff (v := fun _ ↦ p 0) (σ := fun _ ↦ false) hEqv hne φ
      (fun x hx ↦ by
        rw [hφ] at hx
        exact absurd hx (Finset.notMem_empty x))
    rw [fin_two_vec_eq p] at hiff
    exact hiff.mpr heval

/-- **Theory-level equivalence relativization**: for any `eqv`-nontrivial theory `T : L.Theory` and
any closed `φ : QBF V`, `T ⊨ᵇ forallRelativizeQBF eqv φ` iff `φ.eval (fun _ ↦ false) = true`. -/
theorem models_forallRelativizeQBF_iff [DecidableEq V] {eqv : L.Formula (Fin 2)} {T : L.Theory}
    (hT : IsTheoryEquivNontrivial eqv T) {φ : QBF V} (hφ : φ.Closed) :
    T ⊨ᵇ forallRelativizeQBF eqv φ ↔ φ.eval (fun _ ↦ false) = true := by
  rw [Theory.models_sentence_iff]
  obtain ⟨hAllEqv, ⟨M₀, hNt₀⟩⟩ := hT
  constructor
  · intro hall
    exact (realize_forallRelativizeQBF_iff (hAllEqv M₀) hNt₀ hφ).mp (hall M₀)
  · intro heval M
    rw [forallRelativizeQBF, Sentence.Realize, BoundedFormula.realize_alls]
    intro p
    rw [realize_closeVarsToTwo, Formula.realize_imp, Formula.realize_not, realize_pairFormulaAt,
      Sum.elim_inl, Sum.elim_inl]
    intro hne
    have hiff := realize_relativizeQBF_iff (v := fun _ ↦ p 0) (σ := fun _ ↦ false) (hAllEqv M)
      hne φ (fun x hx ↦ by
        rw [hφ] at hx
        exact absurd hx (Finset.notMem_empty x))
    rw [fin_two_vec_eq p] at hiff
    exact hiff.mpr heval

/-- **Pure-equality specialization**: for any first-order theory `T : L.Theory` admitting at least
one `Nontrivial` model and any closed `φ : QBF V`, `T ⊨ᵇ forallRelativizeQBF (equalFormula L) φ` iff
`φ.eval (fun _ ↦ false) = true`. -/
theorem models_forallRelativizeQBF_equalFormula_iff [DecidableEq V] {T : L.Theory}
    (hT : ∃ M : Theory.ModelType.{u, v, max u v} T, Nontrivial M) {φ : QBF V} (hφ : φ.Closed) :
    T ⊨ᵇ forallRelativizeQBF (equalFormula L) φ ↔ φ.eval (fun _ ↦ false) = true := by
  refine models_forallRelativizeQBF_iff ⟨fun M ↦ isFormulaEquiv_equalFormula M, ?_⟩ hφ
  obtain ⟨M, hM⟩ := hT
  exact ⟨M, isFormulaNontrivial_equalFormula_iff.mpr hM⟩

/-- Sharpness of `IsFormulaNontrivial` for `forallRelativizeQBF`: if all elements of `M` are
`eqv`-related, then `M` vacuously models `forallRelativizeQBF eqv φ` for every `φ` (including
`QBF.bot`). -/
theorem realize_forallRelativizeQBF_of_all_equiv [DecidableEq V] {M : Type w} [L.Structure M]
    {eqv : L.Formula (Fin 2)} (hall : ∀ a b : M, eqv.Realize ![a, b]) (φ : QBF V) :
    M ⊨ forallRelativizeQBF eqv φ := by
  rw [forallRelativizeQBF, Sentence.Realize, BoundedFormula.realize_alls]
  intro p
  rw [realize_closeVarsToTwo, Formula.realize_imp, Formula.realize_not, realize_pairFormulaAt,
    Sum.elim_inl, Sum.elim_inl]
  intro hne
  exact False.elim (hne (hall (p 0) (p 1)))

/-- Sharpness of `IsFormulaNontrivial` for `existsRelativizeQBF`: if all elements of `M` are
`eqv`-related, then `M` never models `existsRelativizeQBF eqv φ` (even for `QBF.top`). -/
theorem not_realize_existsRelativizeQBF_of_all_equiv [DecidableEq V] {M : Type w} [L.Structure M]
    {eqv : L.Formula (Fin 2)} (hall : ∀ a b : M, eqv.Realize ![a, b]) (φ : QBF V) :
    ¬(M ⊨ existsRelativizeQBF eqv φ) := by
  rw [existsRelativizeQBF, Sentence.Realize, BoundedFormula.realize_exs]
  rintro ⟨p, h⟩
  rw [realize_closeVarsToTwo, Formula.realize_inf, Formula.realize_not, realize_pairFormulaAt,
    Sum.elim_inl, Sum.elim_inl] at h
  exact h.1 (hall (p 0) (p 1))

private theorem nonvacuity_bool_pure_equality :
    @Sentence.Realize Language.empty Bool Language.emptyStructure
        (forallRelativizeQBF (equalFormula Language.empty) (QBF.ex 0 (QBF.var 0))) ∧
      ¬@Sentence.Realize Language.empty Bool Language.emptyStructure
        (forallRelativizeQBF (equalFormula Language.empty) (QBF.all 0 (QBF.var 0))) := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  have hEqv : IsFormulaEquiv (equalFormula Language.empty) Bool :=
    isFormulaEquiv_equalFormula Bool
  have hNt : IsFormulaNontrivial (equalFormula Language.empty) Bool :=
    isFormulaNontrivial_equalFormula_iff.mpr inferInstance
  have hcl₁ : (QBF.ex (0 : ℕ) (QBF.var 0)).Closed := by
    simp [QBF.Closed, QBF.freeVars]
  have hcl₂ : (QBF.all (0 : ℕ) (QBF.var 0)).Closed := by
    simp [QBF.Closed, QBF.freeVars]
  rw [realize_forallRelativizeQBF_iff hEqv hNt hcl₁,
    realize_forallRelativizeQBF_iff hEqv hNt hcl₂]
  decide

end Relativization

end PaperLib.ModelTheory
