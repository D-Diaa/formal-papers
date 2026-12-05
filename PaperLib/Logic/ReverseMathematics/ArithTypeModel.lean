/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Logic.ReverseMathematics.SimpleTypeModel

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Arithmetical Combinator Finite-Type Model for $\mathsf{ACA}_0^\omega + (\mu)$

This module constructs the arithmetical combinator finite-type structure
`PaperLib.TypeStructure.arith` via a partial equivalence relation (PER) quotient on closed
arithmetical combinator terms, proves that it models
$\mathsf{ACA}_0^\omega + (\mu) + \mathsf{QF\text{-}AC}^{1,0}$, and establishes via a
logical-relation finite-jump bound (`PaperLib.ArithFamily`) that every $\omega$-model member is
Turing reducible to a finite Turing jump $\emptyset^{(d)}$, separating
$\mathsf{ACA}_0^\omega + (\mu)$ from `Set.omegaJump ∅`, `Set.univ`, and $\mathsf{MUC}$, all proved
under standard Lean axioms:
- **Closed arithmetical combinator terms and PER quotient**: `PaperLib.ArithCombTerm`, its
  classical evaluator `PaperLib.ArithCombTerm.eval`, the extensional relation
  `PaperLib.ArithCombRel` with symmetry, transitivity, evaluation congruence
  (`PaperLib.arithCombRel_of_eval_eq`), and reflexivity (`PaperLib.arithCombRel_refl`), the
  `Setoid` `PaperLib.arithCombSetoid`, and `PaperLib.TypeStructure.arith` with full simplification
  API;
- **Satisfaction of $\mathsf{ACA}_0^\omega + (\mu)$**:
  `PaperLib.TypeStructure.arith_hasCombinators`, `PaperLib.TypeStructure.arith_hasArithOps`,
  `PaperLib.TypeStructure.arith_modelsQFIA`, `PaperLib.TypeStructure.arith_modelsMu`,
  `PaperLib.TypeStructure.arith_modelsMu0`, `PaperLib.TypeStructure.arith_modelsExists2`,
  `PaperLib.TypeStructure.arith_modelsQFAC10`, `PaperLib.TypeStructure.arith_isRCA0Omega`,
  `PaperLib.TypeStructure.arith_modelsRCA0`, `PaperLib.TypeStructure.arith_isTuringIdeal`,
  primitive-recursive representability (`PaperLib.exists_arithCombTerm_of_natPrimrec`,
  `PaperLib.exists_arithCombTerm_of_primrec`), jump closure
  `PaperLib.TypeStructure.arith_jump_mem_omegaModel`, `PaperLib.TypeStructure.arith_modelsACA0`,
  and `PaperLib.TypeStructure.arith_isACA0Omega`;
- **Finite Turing-jump upper bound and separations**: the logical relation `PaperLib.ArithFamily`,
  its composition closure `PaperLib.ArithFamily.comp_computableIn`, the fundamental evaluation
  theorem `PaperLib.arithFamily_eval`,
  `PaperLib.TypeStructure.exists_computableIn_iterate_jump_of_mem_arith_carrier`,
  `PaperLib.TypeStructure.exists_turingReducible_iterate_jump_of_mem_arith_omegaModel`,
  `PaperLib.TypeStructure.not_omegaJump_mem_arith_omegaModel`,
  `PaperLib.TypeStructure.arith_omegaModel_ne_univ`, and
  `PaperLib.TypeStructure.not_modelsMUC_arith`.

## Main definitions

- `PaperLib.ArithCombTerm`, `PaperLib.ArithCombTerm.constTerm`, `PaperLib.ArithCombTerm.eval`,
  `PaperLib.ArithCombRel`, `PaperLib.arithCombRel_of_eval_eq`, `PaperLib.arithCombRel_refl`,
  `PaperLib.arithCombSetoid`, `PaperLib.instSetoidArithCombTerm`.
- `PaperLib.TypeStructure.arith`, `PaperLib.TypeStructure.arith_natCarrier`,
  `PaperLib.TypeStructure.arith_expArith`, `PaperLib.TypeStructure.arith_carrier`,
  `PaperLib.TypeStructure.arith_ofNat`, `PaperLib.TypeStructure.arith_toNat`,
  `PaperLib.TypeStructure.arith_evalNat`, `PaperLib.TypeStructure.arith_mk_eq_iff`,
  `PaperLib.TypeStructure.arith_app_mk`, `PaperLib.TypeStructure.arith_evalNat1_mk`,
  `PaperLib.TypeStructure.arith_evalApp2_mk`, `PaperLib.TypeStructure.arith_evalApp2Fun_mk`.
- `PaperLib.ArithFamily`.

## Main results

- `PaperLib.TypeStructure.arith_hasCombinators`, `PaperLib.TypeStructure.arith_hasArithOps`,
  `PaperLib.TypeStructure.arith_modelsQFIA`, `PaperLib.TypeStructure.arith_modelsMu`,
  `PaperLib.TypeStructure.arith_modelsMu0`,
  `PaperLib.TypeStructure.arith_isKleeneExists2On_exists2`,
  `PaperLib.TypeStructure.arith_modelsExists2`, `PaperLib.TypeStructure.arith_modelsQFAC10`,
  `PaperLib.TypeStructure.arith_isRCA0Omega`, `PaperLib.TypeStructure.arith_modelsRCA0`,
  `PaperLib.TypeStructure.arith_isTuringIdeal`, `PaperLib.exists_arithCombTerm_of_natPrimrec`,
  `PaperLib.exists_arithCombTerm_of_primrec`, `PaperLib.TypeStructure.arith_jump_mem_omegaModel`,
  `PaperLib.TypeStructure.arith_modelsACA0`, `PaperLib.TypeStructure.arith_isACA0Omega`.
- `PaperLib.ArithFamily.comp_computableIn`, `PaperLib.arithFamily_eval`,
  `PaperLib.TypeStructure.exists_computableIn_iterate_jump_of_mem_arith_carrier`,
  `PaperLib.TypeStructure.exists_turingReducible_iterate_jump_of_mem_arith_omegaModel`,
  `PaperLib.TypeStructure.not_omegaJump_mem_arith_omegaModel`,
  `PaperLib.TypeStructure.arith_omegaModel_ne_univ`,
  `PaperLib.TypeStructure.not_modelsMUC_arith`, `PaperLib.TypeStructure.not_modelsCEnum_arith`.

## References

- K. Gödel, *Über eine bisher noch nicht benützte Erweiterung des finiten Standpunktes*,
  Dialectica 12 (1958), 280–287, doi:10.1111/j.1746-8361.1958.tb01464.x.
- S. Feferman, *Theories of Finite Type Related to Mathematical Practice*, in *Handbook of
  Mathematical Logic*, North-Holland (1977), 913–971, doi:10.1016/s0049-237x(08)71126-1.
- U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*, Lecture Notes
  in Logic 21, ASL / Cambridge University Press (2005/2017), 281–295,
  doi:10.1017/9781316755846.018.
- U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer (2008), doi:10.1007/978-3-540-77533-1.

## Tags

reverse mathematics, finite-type arithmetic, combinator model, Feferman mu, Turing jump
-/

public section

open scoped Computability SimpleType
open Encodable Denumerable TauCeti.Oracle.Single
open TypeStructure

namespace PaperLib

section ArithCombinatorTerms

/-- Closed arithmetical combinator terms over `SimpleType` with Gödel's type-$0$ recursor,
$\mathbf{K}$/$\mathbf{S}$ combinators, Kleene's $(\exists^2)$, and Feferman's $(\mu)$. -/
inductive ArithCombTerm : SimpleType → Type
  /-- Natural number literal $n$ at base type. -/
  | natLit (n : ℕ) : ArithCombTerm .base
  /-- Addition combinator $+$. -/
  | add : ArithCombTerm (.base ⇒ .base ⇒ .base)
  /-- Multiplication combinator $\cdot$. -/
  | mul : ArithCombTerm (.base ⇒ .base ⇒ .base)
  /-- Base-$2$ exponentiation combinator $n \mapsto 2^n$. -/
  | exp2 : ArithCombTerm (.base ⇒ .base)
  /-- Equality indicator combinator $(x, y) \mapsto \mathbf{1}_{x = y}$. -/
  | eqInd : ArithCombTerm (.base ⇒ .base ⇒ .base)
  /-- Inequality indicator combinator $(x, y) \mapsto \mathbf{1}_{x \le y}$. -/
  | leInd : ArithCombTerm (.base ⇒ .base ⇒ .base)
  /-- Primitive recursor $\mathsf{R}_0$ at base type. -/
  | natRec0 : ArithCombTerm (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)
  /-- Constant combinator $\mathbf{K}_{\sigma,\tau}$. -/
  | combK (σ τ : SimpleType) : ArithCombTerm (σ ⇒ τ ⇒ σ)
  /-- Substitution combinator $\mathbf{S}_{\sigma,\tau,\rho}$. -/
  | combS (σ τ ρ : SimpleType) : ArithCombTerm ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ)
  /-- Kleene's existential quantifier functional $(\exists^2)$. -/
  | exists2 : ArithCombTerm ((.base ⇒ .base) ⇒ .base)
  /-- Feferman's least-zero search functional $(\mu)$. -/
  | mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)
  /-- Well-typed application of a term of arrow type. -/
  | app {σ τ : SimpleType} : ArithCombTerm (σ ⇒ τ) → ArithCombTerm σ → ArithCombTerm τ

namespace ArithCombTerm

/-- Embeds a base-type term as a constant term at any simple type $\sigma$. -/
@[expose] def constTerm (c : ArithCombTerm .base) : (σ : SimpleType) → ArithCombTerm σ
  | .base => c
  | τ ⇒ ρ => .app (.combK ρ τ) (constTerm c ρ)

/-- `constTerm c` at base type is `c`. -/
@[simp, grind =] theorem constTerm_base (c : ArithCombTerm .base) :
    constTerm c .base = c := rfl

/-- `constTerm c` at arrow type `τ ⇒ ρ` ignores its argument and returns `constTerm c ρ`. -/
@[simp, grind =] theorem constTerm_arrow (c : ArithCombTerm .base) (τ ρ : SimpleType) :
    constTerm c (τ ⇒ ρ) = .app (.combK ρ τ) (constTerm c ρ) := rfl

/-- Default inhabitant of `ArithCombTerm σ` given by the constant-zero term. -/
instance instInhabited (σ : SimpleType) : Inhabited (ArithCombTerm σ) :=
  ⟨constTerm (.natLit 0) σ⟩

private theorem constTerm_zero_ne_one (σ : SimpleType) :
    constTerm (.natLit 0) σ ≠ constTerm (.natLit 1) σ := by
  induction σ with
  | base => simp
  | arrow τ ρ _ ihρ =>
    intro h
    simp only [constTerm_arrow, app.injEq, heq_eq_eq, true_and] at h
    exact ihρ h

/-- Every `ArithCombTerm σ` is nontrivial. -/
instance instNontrivial (σ : SimpleType) : Nontrivial (ArithCombTerm σ) :=
  ⟨⟨constTerm (.natLit 0) σ, constTerm (.natLit 1) σ, constTerm_zero_ne_one σ⟩⟩

/-- Classical standard-model evaluator `ArithCombTerm.eval` into `σ.carrier`. -/
@[expose] noncomputable def eval : {σ : SimpleType} → ArithCombTerm σ → σ.carrier
  | _, .natLit n => n
  | _, .add => ((· + ·) : ℕ → ℕ → ℕ)
  | _, .mul => ((· * ·) : ℕ → ℕ → ℕ)
  | _, .exp2 => ((2 ^ ·) : ℕ → ℕ)
  | _, .eqInd => (fun x y : ℕ ↦ if x = y then 1 else 0 : ℕ → ℕ → ℕ)
  | _, .leInd => (fun x y : ℕ ↦ if x ≤ y then 1 else 0 : ℕ → ℕ → ℕ)
  | _, .natRec0 => (fun z step n ↦ Nat.rec z (fun k y ↦ step k y) n : ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ)
  | _, .combK _ _ => fun x _ ↦ x
  | _, .combS _ _ _ => fun x y z ↦ x z (y z)
  | _, .exists2 => kleeneExists2
  | _, .mu => (fun f : ℕ → ℕ ↦ by
      classical exact if h : ∃ n : ℕ, f n = 0 then Nat.find h else 0 : (ℕ → ℕ) → ℕ)
  | _, .app f x => (eval f) (eval x)

/-- Evaluation of a literal term `natLit n`. -/
@[simp, grind =] theorem eval_natLit (n : ℕ) : (natLit n).eval = n := rfl

/-- Evaluation of `add`. -/
@[simp, grind =] theorem eval_add (x y : ℕ) :
    (add : ArithCombTerm (.base ⇒ .base ⇒ .base)).eval x y = x + y := rfl

/-- Evaluation of `mul`. -/
@[simp, grind =] theorem eval_mul (x y : ℕ) :
    (mul : ArithCombTerm (.base ⇒ .base ⇒ .base)).eval x y = x * y := rfl

/-- Evaluation of `exp2`. -/
@[simp, grind =] theorem eval_exp2 (x : ℕ) :
    (exp2 : ArithCombTerm (.base ⇒ .base)).eval x = (2 : ℕ) ^ x := rfl

/-- Evaluation of `eqInd`. -/
@[simp, grind =] theorem eval_eqInd (x y : ℕ) :
    (eqInd : ArithCombTerm (.base ⇒ .base ⇒ .base)).eval x y = if x = y then (1 : ℕ) else 0 := rfl

/-- Evaluation of `leInd`. -/
@[simp, grind =] theorem eval_leInd (x y : ℕ) :
    (leInd : ArithCombTerm (.base ⇒ .base ⇒ .base)).eval x y = if x ≤ y then (1 : ℕ) else 0 := rfl

/-- Evaluation of `natRec0`. -/
@[simp, grind =] theorem eval_natRec0 (z : ℕ) (step : ℕ → ℕ → ℕ) (n : ℕ) :
    (natRec0 : ArithCombTerm _).eval z step n = Nat.rec z step n := rfl

/-- Evaluation of `combK`. -/
@[simp, grind =] theorem eval_combK (σ τ : SimpleType) (x : σ.carrier) (y : τ.carrier) :
    (combK σ τ).eval x y = x := rfl

/-- Evaluation of `combS`. -/
@[simp, grind =] theorem eval_combS (σ τ ρ : SimpleType)
    (x : (σ ⇒ τ ⇒ ρ).carrier) (y : (σ ⇒ τ).carrier) (z : σ.carrier) :
    (combS σ τ ρ).eval x y z = x z (y z) := rfl

/-- Evaluation of `exists2`. -/
@[simp, grind =] theorem eval_exists2 :
    (exists2 : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval = kleeneExists2 := rfl

/-- Definitional unfolding of `mu` evaluation. -/
theorem eval_mu_apply (f : ℕ → ℕ) :
    (mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval f =
      @dite ℕ (∃ n : ℕ, f n = 0) (Classical.propDecidable _)
        (fun h ↦ Nat.find h) (fun _ ↦ 0) := rfl

/-- Evaluation of `app`. -/
@[simp, grind =] theorem eval_app {σ τ : SimpleType}
    (f : ArithCombTerm (σ ⇒ τ)) (x : ArithCombTerm σ) :
    (app f x).eval = (f.eval : σ.carrier → τ.carrier) x.eval := rfl

/-- When `∃ n, f n = 0`, `mu.eval f` finds a zero of `f`. -/
theorem eval_mu_spec {f : ℕ → ℕ} (h : ∃ n : ℕ, f n = 0) :
    f ((mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval f) = 0 := by
  rw [eval_mu_apply, dite_eq_left h]
  exact Nat.find_spec h

/-- Every index strictly below `mu.eval f` has nonzero `f`-value. -/
theorem eval_mu_lt_ne_zero {f : ℕ → ℕ} (h : ∃ n : ℕ, f n = 0) {t : ℕ}
    (ht : t < (mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval f) : f t ≠ 0 := by
  rw [eval_mu_apply, dite_eq_left h] at ht
  exact Nat.find_min h ht

/-- When `f` has no zero, `mu.eval f` defaults to `0`. -/
theorem eval_mu_eq_zero_of_forall_ne_zero {f : ℕ → ℕ} (h : ∀ n : ℕ, f n ≠ 0) :
    (mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval f = (0 : ℕ) := by
  rw [eval_mu_apply, dite_eq_right (not_exists.mpr h)]

end ArithCombTerm

/-- Extensional partial equivalence relation `ArithCombRel` on `ArithCombTerm σ`, defined by
equality of `eval` at `.base` and preservation under application at arrow types. -/
@[expose] def ArithCombRel : {σ : SimpleType} → ArithCombTerm σ → ArithCombTerm σ → Prop
  | .base, t₁, t₂ => t₁.eval = t₂.eval
  | _ ⇒ _, t₁, t₂ => ∀ a b, ArithCombRel a b → ArithCombRel (.app t₁ a) (.app t₂ b)

/-- Characterization of `ArithCombRel` at base type. -/
@[simp, grind =] theorem arithCombRel_base_iff {t₁ t₂ : ArithCombTerm .base} :
    ArithCombRel t₁ t₂ ↔ t₁.eval = t₂.eval := Iff.rfl

/-- Characterization of `ArithCombRel` at arrow type. -/
@[grind =] theorem arithCombRel_arrow_iff {σ τ : SimpleType}
    {t₁ t₂ : ArithCombTerm (σ ⇒ τ)} :
    ArithCombRel t₁ t₂ ↔ ∀ a b, ArithCombRel a b → ArithCombRel (.app t₁ a) (.app t₂ b) := Iff.rfl

/-- Symmetry of `ArithCombRel`. -/
theorem arithCombRel_symm : ∀ {σ : SimpleType} {t₁ t₂ : ArithCombTerm σ},
    ArithCombRel t₁ t₂ → ArithCombRel t₂ t₁
  | .base, _, _, h => h.symm
  | _ ⇒ _, _, _, h => fun _ _ hab ↦ arithCombRel_symm (h _ _ (arithCombRel_symm hab))

/-- Transitivity of `ArithCombRel`. -/
theorem arithCombRel_trans : ∀ {σ : SimpleType} {t₁ t₂ t₃ : ArithCombTerm σ},
    ArithCombRel t₁ t₂ → ArithCombRel t₂ t₃ → ArithCombRel t₁ t₃
  | .base, _, _, _, h₁₂, h₂₃ => h₁₂.trans h₂₃
  | _ ⇒ _, _, _, _, h₁₂, h₂₃ => fun a b hab ↦
    have haa : ArithCombRel a a := arithCombRel_trans hab (arithCombRel_symm hab)
    arithCombRel_trans (h₁₂ a a haa) (h₂₃ a b hab)

/-- Congruence of `ArithCombRel` with respect to classical `eval`: if `t₁.eval = t₂.eval` and `t₂`
is self-related, then `ArithCombRel t₁ t₂`. -/
theorem arithCombRel_of_eval_eq : ∀ {σ : SimpleType} {t₁ t₂ : ArithCombTerm σ},
    t₁.eval = t₂.eval → ArithCombRel t₂ t₂ → ArithCombRel t₁ t₂
  | .base, _, _, heq, _ => heq
  | _ ⇒ _, _, _, heq, h₂ => fun a b hab ↦
    have haa : ArithCombRel a a := arithCombRel_trans hab (arithCombRel_symm hab)
    have h₁a : ArithCombRel (.app _ a) (.app _ a) :=
      arithCombRel_of_eval_eq (congrArg (fun f ↦ f a.eval) heq) (h₂ a a haa)
    arithCombRel_trans h₁a (h₂ a b hab)

private theorem arithCombRel_eval_eq_fun1 {f₁ f₂ : ArithCombTerm (.base ⇒ .base)}
    (hf : ArithCombRel f₁ f₂) : f₁.eval = f₂.eval :=
  funext fun n ↦ (arithCombRel_base_iff.mp (hf (.natLit n) (.natLit n) rfl))

private theorem arithCombRel_eval_eq_fun2 {s₁ s₂ : ArithCombTerm (.base ⇒ .base ⇒ .base)}
    (hs : ArithCombRel s₁ s₂) : s₁.eval = s₂.eval :=
  funext fun k ↦ funext fun y ↦
    (arithCombRel_base_iff.mp (hs (.natLit k) (.natLit k) rfl (.natLit y) (.natLit y) rfl))

private theorem arithCombRel_congr_eval {σ : SimpleType} {t₁ t₂ u₁ u₂ : ArithCombTerm σ}
    (hu : ArithCombRel u₁ u₂) (h₁ : t₁.eval = u₁.eval) (h₂ : t₂.eval = u₂.eval) :
    ArithCombRel t₁ t₂ :=
  have hu₁₁ := arithCombRel_trans hu (arithCombRel_symm hu)
  have hu₂₂ := arithCombRel_trans (arithCombRel_symm hu) hu
  arithCombRel_trans (arithCombRel_of_eval_eq h₁ hu₁₁)
    (arithCombRel_trans hu (arithCombRel_symm (arithCombRel_of_eval_eq h₂ hu₂₂)))

/-- Full reflexivity of `ArithCombRel` on all closed arithmetical combinator terms. -/
theorem arithCombRel_refl : ∀ {σ : SimpleType} (t : ArithCombTerm σ), ArithCombRel t t
  | _, .natLit _ => rfl
  | _, .add => fun _ _ ha _ _ hb ↦ congrArg₂ ArithCombTerm.add.eval ha hb
  | _, .mul => fun _ _ ha _ _ hb ↦ congrArg₂ ArithCombTerm.mul.eval ha hb
  | _, .exp2 => fun _ _ ha ↦ congrArg ArithCombTerm.exp2.eval ha
  | _, .eqInd => fun _ _ ha _ _ hb ↦ congrArg₂ ArithCombTerm.eqInd.eval ha hb
  | _, .leInd => fun _ _ ha _ _ hb ↦ congrArg₂ ArithCombTerm.leInd.eval ha hb
  | _, .natRec0 => fun z₁ z₂ hz s₁ s₂ hs n₁ n₂ hn ↦ by
    have hs' := arithCombRel_eval_eq_fun2 hs
    change ArithCombTerm.natRec0.eval z₁.eval s₁.eval n₁.eval =
      ArithCombTerm.natRec0.eval z₂.eval s₂.eval n₂.eval
    rw [hz, hs', hn]
  | _, .combK _ _ => fun _ _ ha _ _ _ ↦ arithCombRel_congr_eval ha rfl rfl
  | _, .combS _ _ _ => fun x₁ x₂ hx y₁ y₂ hy z₁ z₂ hz ↦
    arithCombRel_congr_eval (hx z₁ z₂ hz (.app y₁ z₁) (.app y₂ z₂) (hy z₁ z₂ hz)) rfl rfl
  | _, .exists2 => fun _ _ hf ↦
    congrArg ArithCombTerm.exists2.eval (arithCombRel_eval_eq_fun1 hf)
  | _, .mu => fun _ _ hf ↦
    congrArg ArithCombTerm.mu.eval (arithCombRel_eval_eq_fun1 hf)
  | _, .app f x => arithCombRel_refl f x x (arithCombRel_refl x)

/-- Equivalence relation `ArithCombRel` packaged as a `Setoid (ArithCombTerm σ)`. -/
@[expose] def arithCombSetoid (σ : SimpleType) : Setoid (ArithCombTerm σ) where
  r := @ArithCombRel σ
  iseqv := ⟨arithCombRel_refl, fun h ↦ arithCombRel_symm h, fun h₁ h₂ ↦ arithCombRel_trans h₁ h₂⟩

/-- Canonical `Setoid` instance on `ArithCombTerm σ`. -/
instance instSetoidArithCombTerm (σ : SimpleType) : Setoid (ArithCombTerm σ) :=
  arithCombSetoid σ

/-- The equivalence relation underlying `arithCombSetoid σ` is `ArithCombRel`. -/
@[simp, grind =] theorem arithCombSetoid_r {σ : SimpleType} {t₁ t₂ : ArithCombTerm σ} :
    arithCombSetoid σ t₁ t₂ ↔ ArithCombRel t₁ t₂ := Iff.rfl

end ArithCombinatorTerms

section ArithTypeStructure

namespace TypeStructure

/-- The arithmetical combinator finite-type model `PaperLib.TypeStructure.arith`, formed by
quotienting closed terms `ArithCombTerm σ` by `ArithCombRel`. -/
@[expose] noncomputable def arith : _root_.TypeStructure where
  natCarrier := ℕ
  expArith := instExpArithNat
  carrier σ := Quotient (arithCombSetoid σ)
  natEquiv :=
    { toFun := Quotient.lift ArithCombTerm.eval fun _ _ h ↦ h
      invFun := fun n ↦ ⟦.natLit n⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun t ↦ Quotient.sound (by rfl)
      right_inv := fun _ ↦ rfl }
  app := Quotient.lift₂ (fun f x ↦ ⟦.app f x⟧) fun _ _ _ _ hf hx ↦ Quotient.sound (hf _ _ hx)
  app_injective := @fun _ _ q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h ↦ by
    refine Quotient.sound fun a b hab ↦ ?_
    have ha : ArithCombRel (.app f₁ a) (.app f₂ a) := Quotient.exact (congrFun h ⟦a⟧)
    exact arithCombRel_trans ha (arithCombRel_refl f₂ a b hab)) h

/-- The ground carrier of `TypeStructure.arith` is `ℕ`. -/
@[simp, grind =] theorem arith_natCarrier : arith.natCarrier = ℕ := rfl

/-- The exponential arithmetic instance on `TypeStructure.arith` is `instExpArithNat`. -/
@[simp, grind =] theorem arith_expArith : arith.expArith = instExpArithNat := rfl

/-- The type-`σ` carrier of `TypeStructure.arith` is `Quotient (arithCombSetoid σ)`. -/
theorem arith_carrier (σ : SimpleType) : arith.carrier σ = Quotient (arithCombSetoid σ) := rfl

/-- Two quotient classes `⟦t₁⟧` and `⟦t₂⟧` in `arith.carrier σ` are equal iff
`ArithCombRel t₁ t₂`. -/
theorem arith_mk_eq_iff {σ : SimpleType} {t₁ t₂ : ArithCombTerm σ} :
    (⟦t₁⟧ : arith.carrier σ) = ⟦t₂⟧ ↔ ArithCombRel t₁ t₂ := Quotient.eq

/-- Embedding `n : ℕ` into `arith.carrier .base` gives `⟦.natLit n⟧`. -/
@[simp, grind =] theorem arith_ofNat (n : ℕ) : arith.ofNat n = ⟦.natLit n⟧ := rfl

/-- Projecting `⟦t⟧` from `arith.carrier .base` to `ℕ` returns `t.eval`. -/
@[simp, grind =] theorem arith_toNat (t : ArithCombTerm .base) : arith.toNat ⟦t⟧ = t.eval := rfl

/-- Embedding numeral `n : ℕ` via `evalNat` gives `⟦.natLit n⟧`. -/
@[simp, grind =] theorem arith_evalNat (n : ℕ) : arith.evalNat n = ⟦.natLit n⟧ := rfl

/-- Internal application of quotient classes in `TypeStructure.arith`. -/
@[simp, grind =] theorem arith_app_mk {σ τ : SimpleType}
    (f : ArithCombTerm (σ ⇒ τ)) (x : ArithCombTerm σ) :
    arith.app ⟦f⟧ ⟦x⟧ = ⟦.app f x⟧ := rfl

/-- Evaluating a quotient type-1 function `⟦f⟧` at `x : ℕ` yields `f.eval x`. -/
@[simp, grind =] theorem arith_evalNat1_mk (f : ArithCombTerm (.base ⇒ .base)) (x : ℕ) :
    arith.evalNat1 ⟦f⟧ x = f.eval x := rfl

/-- Evaluating a quotient type-2 functional `⟦G⟧` on `⟦f⟧` yields `G.eval f.eval`. -/
@[simp, grind =] theorem arith_evalApp2_mk (G : ArithCombTerm ((.base ⇒ .base) ⇒ .base))
    (f : ArithCombTerm (.base ⇒ .base)) :
    arith.evalApp2 ⟦G⟧ ⟦f⟧ = G.eval f.eval := rfl

/-- Applying a quotient functional `⟦Y⟧` to `⟦f⟧` yields `⟦.app Y f⟧`. -/
@[simp, grind =] theorem arith_evalApp2Fun_mk
    (Y : ArithCombTerm ((.base ⇒ .base) ⇒ .base ⇒ .base))
    (f : ArithCombTerm (.base ⇒ .base)) :
    arith.evalApp2Fun ⟦Y⟧ ⟦f⟧ = ⟦.app Y f⟧ := rfl

/-- `TypeStructure.arith` satisfies combinatory completeness `HasCombinators`. -/
theorem arith_hasCombinators : arith.HasCombinators := by
  refine ⟨fun σ τ ↦ ⟨⟦.combK σ τ⟧, fun x y ↦ ?_⟩, fun σ τ ρ ↦ ⟨⟦.combS σ τ ρ⟧, fun x y z ↦ ?_⟩⟩
  · induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    refine Quotient.sound ?_
    exact arithCombRel_of_eval_eq rfl (arithCombRel_refl a)
  · induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    induction z using Quotient.inductionOn with | _ c =>
    refine Quotient.sound ?_
    exact arithCombRel_of_eval_eq rfl (arithCombRel_refl (.app (.app a c) (.app b c)))

private theorem ite_one_zero_spec (P : Prop) [Decidable P] :
    (if P then (1 : ℕ) else 0) ≤ 1 ∧ ((if P then (1 : ℕ) else 0) = 1 ↔ P) := by
  split_ifs with h
  · exact ⟨le_rfl, ⟨fun _ ↦ h, fun _ ↦ rfl⟩⟩
  · exact ⟨zero_le, ⟨fun h0 ↦ absurd h0 (by decide), fun hx ↦ absurd hx h⟩⟩

/-- `TypeStructure.arith` satisfies primitive-recursive base arithmetic `HasArithOps`. -/
theorem arith_hasArithOps : arith.HasArithOps := by
  refine ⟨⟨⟦.natLit 0⟧, rfl⟩, ⟨⟦.natLit 1⟧, rfl⟩, ⟨⟦.add⟧, fun _ _ ↦ rfl⟩,
    ⟨⟦.mul⟧, fun _ _ ↦ rfl⟩, ⟨⟦.exp2⟧, fun _ ↦ rfl⟩,
    ⟨⟦.eqInd⟧, fun x y ↦ ite_one_zero_spec ((x : ℕ) = y)⟩,
    ⟨⟦.leInd⟧, fun x y ↦ ite_one_zero_spec ((x : ℕ) ≤ y)⟩,
    ⟨⟦.natRec0⟧, fun z step ↦ ?_⟩⟩
  induction z using Quotient.inductionOn with | _ tz =>
  induction step using Quotient.inductionOn with | _ ts =>
  refine ⟨Quotient.sound rfl, fun n ↦ Quotient.sound rfl⟩

/-- `TypeStructure.arith` models quantifier-free induction $\mathsf{QF\text{-}IA}$. -/
theorem arith_modelsQFIA : arith.ModelsQFIA := fun P h0 hstep n ↦ by
  induction (n : ℕ) with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-- `TypeStructure.arith` models Feferman's search functional $(\mu)$. -/
theorem arith_modelsMu : arith.ModelsMu := by
  refine ⟨⟦.mu⟧, fun f hf ↦ ?_⟩
  induction f using Quotient.inductionOn with | _ tf =>
  change (tf.eval : ℕ → ℕ) ((ArithCombTerm.mu : ArithCombTerm _).eval tf.eval) = (0 : ℕ) ∧
      ∀ t : ℕ, t < ((ArithCombTerm.mu : ArithCombTerm _).eval tf.eval : ℕ) →
        (tf.eval : ℕ → ℕ) t ≠ (0 : ℕ)
  have hf' : ∃ n : ℕ, (tf.eval : ℕ → ℕ) n = (0 : ℕ) := hf
  exact ⟨ArithCombTerm.eval_mu_spec hf', fun t ht ↦ ArithCombTerm.eval_mu_lt_ne_zero hf' ht⟩

/-- `TypeStructure.arith` models weak search $(\mu_0)$. -/
theorem arith_modelsMu0 : arith.ModelsMu0 := arith_modelsMu.modelsMu0

/-- `⟦.exists2⟧` realizes Kleene's $(\exists^2)$ on `TypeStructure.arith`. -/
theorem arith_isKleeneExists2On_exists2 : arith.IsKleeneExists2On ⟦.exists2⟧ := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · induction f using Quotient.inductionOn with | _ tf =>
    change kleeneExists2 tf.eval ≤ (1 : ℕ)
    exact kleeneExists2_le_one tf.eval
  · induction f using Quotient.inductionOn with | _ tf =>
    change kleeneExists2 tf.eval = (0 : ℕ) ↔ ∃ n : ℕ, (tf.eval : ℕ → ℕ) n = (0 : ℕ)
    exact kleeneExists2_eq_zero_iff tf.eval

/-- `TypeStructure.arith` models Kleene's $(\exists^2)$. -/
theorem arith_modelsExists2 : arith.ModelsExists2 :=
  ⟨⟦.exists2⟧, arith_isKleeneExists2On_exists2⟩

/-- `TypeStructure.arith` models quantifier-free choice $\mathsf{QF\text{-}AC}^{1,0}$. -/
theorem arith_modelsQFAC10 : arith.ModelsQFAC10 :=
  arith_modelsMu.modelsQFAC10 arith_hasCombinators

/-- `TypeStructure.arith` models Kohlenbach's base system $\mathsf{RCA}_0^\omega$. -/
theorem arith_isRCA0Omega : arith.IsRCA0Omega :=
  ⟨arith_hasCombinators, arith_hasArithOps, arith_modelsQFIA, arith_modelsQFAC10,
    modelsISigma_nat 1 arith.omegaModel⟩

/-- The second-order $\omega$-model projection `(ℕ, arith.omegaModel)` satisfies $\mathsf{RCA}_0$.
-/
theorem arith_modelsRCA0 : ModelsRCA0 ℕ arith.omegaModel := arith_isRCA0Omega.modelsRCA0

/-- The $\omega$-model `arith.omegaModel` is a Turing ideal. -/
theorem arith_isTuringIdeal : IsTuringIdeal arith.omegaModel :=
  modelsRCA0_nat_iff_isTuringIdeal.mp arith_modelsRCA0

end TypeStructure

end ArithTypeStructure

section PrimrecRepresentabilityAndACA0

namespace ArithCombTerm

private def combI (σ : SimpleType) : ArithCombTerm (σ ⇒ σ) :=
  .app (.app (.combS σ (σ ⇒ σ) σ) (.combK σ (σ ⇒ σ))) (.combK σ σ)

private def combB (σ τ ρ : SimpleType) : ArithCombTerm ((τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  .app (.app (.combS (τ ⇒ ρ) (σ ⇒ τ ⇒ ρ) ((σ ⇒ τ) ⇒ σ ⇒ ρ))
    (.app (.combK ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) (τ ⇒ ρ)) (.combS σ τ ρ)))
    (.combK (τ ⇒ ρ) σ)

private def combC (α β γ : SimpleType) : ArithCombTerm ((α ⇒ β ⇒ γ) ⇒ β ⇒ α ⇒ γ) :=
  let s := combS α β γ
  let b2 := combB β (α ⇒ β) (α ⇒ γ)
  let b1 := combB (α ⇒ β ⇒ γ) ((α ⇒ β) ⇒ α ⇒ γ) ((β ⇒ α ⇒ β) ⇒ β ⇒ α ⇒ γ)
  let kk2 := .app (.combK (β ⇒ α ⇒ β) (α ⇒ β ⇒ γ)) (.combK β α)
  .app (.app (.combS (α ⇒ β ⇒ γ) (β ⇒ α ⇒ β) (β ⇒ α ⇒ γ)) (.app (.app b1 b2) s)) kk2

private def constT (σ : SimpleType) {τ : SimpleType} (c : ArithCombTerm τ) :
    ArithCombTerm (σ ⇒ τ) :=
  .app (.combK τ σ) c

private def appS {σ δ ε : SimpleType} (F : ArithCombTerm (σ ⇒ δ ⇒ ε))
    (x : ArithCombTerm (σ ⇒ δ)) : ArithCombTerm (σ ⇒ ε) :=
  .app (.app (.combS σ δ ε) F) x

private def comp1 {σ τ ρ : SimpleType} (g : ArithCombTerm (τ ⇒ ρ))
    (f : ArithCombTerm (σ ⇒ τ)) : ArithCombTerm (σ ⇒ ρ) :=
  appS (constT σ g) f

private def comp2 {σ : SimpleType} (op : ArithCombTerm (.base ⇒ .base ⇒ .base))
    (f g : ArithCombTerm (σ ⇒ .base)) : ArithCombTerm (σ ⇒ .base) :=
  appS (appS (constT σ op) f) g

private def post1T {α β γ : SimpleType} (g : ArithCombTerm (β ⇒ γ)) :
    ArithCombTerm ((α ⇒ β) ⇒ α ⇒ γ) :=
  .app (combB α β γ) g

private def post2T {α₁ α₂ β γ : SimpleType} (g : ArithCombTerm (β ⇒ γ)) :
    ArithCombTerm ((α₁ ⇒ α₂ ⇒ β) ⇒ α₁ ⇒ α₂ ⇒ γ) :=
  post1T (post1T g)

private def post3T {α₁ α₂ α₃ β γ : SimpleType} (g : ArithCombTerm (β ⇒ γ)) :
    ArithCombTerm ((α₁ ⇒ α₂ ⇒ α₃ ⇒ β) ⇒ α₁ ⇒ α₂ ⇒ α₃ ⇒ γ) :=
  post1T (post2T g)

private def binApp2 (op f g : ArithCombTerm (.base ⇒ .base ⇒ .base)) :
    ArithCombTerm (.base ⇒ .base ⇒ .base) :=
  let m₁ := .app (combB .base .base (.base ⇒ .base)) op
  appS (comp1 (.combS .base .base .base) (comp1 m₁ f)) g

private def fstTerm : ArithCombTerm (.base ⇒ .base ⇒ .base) := .combK .base .base

private def sndTerm : ArithCombTerm (.base ⇒ .base ⇒ .base) := constT .base (combI .base)

private def const2Term (n : ℕ) : ArithCombTerm (.base ⇒ .base ⇒ .base) :=
  constT .base (constT .base (.natLit n))

private def predTerm : ArithCombTerm (.base ⇒ .base) :=
  .app (.app .natRec0 (.natLit 0)) (.combK .base .base)

private def subTerm : ArithCombTerm (.base ⇒ .base ⇒ .base) :=
  .app (.app (combC .base (.base ⇒ .base ⇒ .base) (.base ⇒ .base)) .natRec0)
    (constT .base predTerm)

private def pairTerm : ArithCombTerm (.base ⇒ .base ⇒ .base) :=
  let lt2 := binApp2 .eqInd (.app (combC .base .base .base) .leInd) (const2Term 0)
  let ge2 := .app (combC .base .base .base) .leInd
  let ySqAddX := binApp2 .add (binApp2 .mul sndTerm sndTerm) fstTerm
  let xSqAddXY := binApp2 .add (binApp2 .add (binApp2 .mul fstTerm fstTerm) fstTerm) sndTerm
  binApp2 .add (binApp2 .mul lt2 ySqAddX) (binApp2 .mul ge2 xSqAddXY)

private def sqrtTerm : ArithCombTerm (.base ⇒ .base) :=
  let succSnd := binApp2 .add sndTerm (const2Term 1)
  comp1 .mu (binApp2 .leInd (binApp2 .mul succSnd succSnd) fstTerm)

private def unpair1Term : ArithCombTerm (.base ⇒ .base) :=
  let r := comp2 subTerm (combI .base) (comp2 .mul sqrtTerm sqrtTerm)
  let condLt := comp2 .eqInd (comp2 .leInd sqrtTerm r) (constT .base (.natLit 0))
  let condGe := comp2 .leInd sqrtTerm r
  comp2 .add (comp2 .mul condLt r) (comp2 .mul condGe sqrtTerm)

private def unpair2Term : ArithCombTerm (.base ⇒ .base) :=
  let r := comp2 subTerm (combI .base) (comp2 .mul sqrtTerm sqrtTerm)
  let condLt := comp2 .eqInd (comp2 .leInd sqrtTerm r) (constT .base (.natLit 0))
  let condGe := comp2 .leInd sqrtTerm r
  comp2 .add (comp2 .mul condLt sqrtTerm) (comp2 .mul condGe (comp2 subTerm r sqrtTerm))

private def pair3Term : ArithCombTerm (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let h₂ := comp1 (combB .base (.base ⇒ .base) (.base ⇒ .base))
    (comp1 (combB .base .base .base) pairTerm)
  .app (.app (combC .base (.base ⇒ .base ⇒ .base) (.base ⇒ .base ⇒ .base)) h₂) pairTerm

private noncomputable def fn1 (t : ArithCombTerm (.base ⇒ .base)) (n : ℕ) : ℕ := t.eval n

private noncomputable def fn2 (t : ArithCombTerm (.base ⇒ .base ⇒ .base)) (a b : ℕ) : ℕ :=
  t.eval a b

private noncomputable def fn3 (t : ArithCombTerm (.base ⇒ .base ⇒ .base ⇒ .base))
    (a b c : ℕ) : ℕ := t.eval a b c

private theorem fn1_eq (t : ArithCombTerm (.base ⇒ .base)) : fn1 t = t.eval := rfl

private theorem fn1_comp1 (g f : ArithCombTerm (.base ⇒ .base)) (x : ℕ) :
    fn1 (comp1 g f) x = fn1 g (fn1 f x) := rfl

private theorem fn1_comp2 (op : ArithCombTerm (.base ⇒ .base ⇒ .base))
    (f g : ArithCombTerm (.base ⇒ .base)) (x : ℕ) :
    fn1 (comp2 op f g) x = fn2 op (fn1 f x) (fn1 g x) := rfl

private theorem fn1_constT (c : ArithCombTerm .base) (x : ℕ) :
    fn1 (constT .base c) x = c.eval := rfl

private theorem fn1_combI (x : ℕ) : fn1 (combI .base) x = x := rfl

private theorem fn2_binApp2 (op f g : ArithCombTerm (.base ⇒ .base ⇒ .base)) (x y : ℕ) :
    fn2 (binApp2 op f g) x y = fn2 op (fn2 f x y) (fn2 g x y) := rfl

private theorem fn2_add (x y : ℕ) : fn2 .add x y = x + y := rfl

private theorem fn2_mul (x y : ℕ) : fn2 .mul x y = x * y := rfl

private theorem fn2_eqInd (x y : ℕ) : fn2 .eqInd x y = if x = y then 1 else 0 := rfl

private theorem fn2_leInd (x y : ℕ) : fn2 .leInd x y = if x ≤ y then 1 else 0 := rfl

private theorem fn2_combC_leInd (x y : ℕ) :
    fn2 (.app (combC .base .base .base) .leInd) x y = if y ≤ x then 1 else 0 := rfl

private theorem fn2_fstTerm (x y : ℕ) : fn2 fstTerm x y = x := rfl

private theorem fn2_sndTerm (x y : ℕ) : fn2 sndTerm x y = y := rfl

private theorem fn2_const2Term (n x y : ℕ) : fn2 (const2Term n) x y = n := rfl

private theorem fn1_predTerm (n : ℕ) : fn1 predTerm n = n - 1 := by
  cases n <;> rfl

private theorem fn2_subTerm (a b : ℕ) : fn2 subTerm a b = a - b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change fn1 predTerm (fn2 subTerm a b) = a - (b + 1)
    rw [fn1_predTerm, ih]
    omega

private theorem fn2_pairTerm (a b : ℕ) : fn2 pairTerm a b = Nat.pair a b := by
  dsimp only [pairTerm, Nat.pair]
  simp only [fn2_binApp2, fn2_add, fn2_mul, fn2_eqInd, fn2_combC_leInd,
    fn2_const2Term, fn2_sndTerm, fn2_fstTerm]
  by_cases h : a < b
  · have hle : ¬ (b ≤ a) := not_le_of_gt h
    simp [h, hle]
  · have hle : b ≤ a := not_lt.mp h
    simp [h, hle]

private theorem fn1_sqrtTerm (n : ℕ) : fn1 sqrtTerm n = Nat.sqrt n := by
  let g : ℕ → ℕ := fun k ↦ if (k + 1) * (k + 1) ≤ n then 1 else 0
  have hex : ∃ k : ℕ, g k = 0 :=
    ⟨n, ite_eq_right_iff.mpr fun h ↦ by exfalso; nlinarith⟩
  have hsqrt : fn1 sqrtTerm n = (mu : ArithCombTerm ((.base ⇒ .base) ⇒ .base)).eval g := rfl
  rw [hsqrt, eval_mu_apply, dite_eq_left hex]
  refine Nat.eq_sqrt.mpr ⟨?_, ?_⟩
  · by_contra hgt
    have hlt : n < (Nat.find hex) * (Nat.find hex) := not_le.mp hgt
    have hne : Nat.find hex ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hlt
      exact Nat.not_lt_zero n hlt
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmin := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
    exact hmin (ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [hm] using hlt) (not_lt_of_ge h))
  · have hspec := Nat.find_spec hex
    by_contra hle
    have h1 : g (Nat.find hex) = 1 :=
      ite_eq_left_iff.mpr fun hneg ↦ absurd (not_lt.mp hle) hneg
    rw [h1] at hspec
    exact Nat.one_ne_zero hspec

private theorem fn1_unpair1Term (n : ℕ) : fn1 unpair1Term n = n.unpair.1 := by
  dsimp only [unpair1Term, Nat.unpair]
  simp only [fn1_comp2, fn2_add, fn2_mul, fn2_eqInd, fn2_leInd, fn1_combI, fn1_constT,
    eval_natLit, fn2_subTerm, fn1_sqrtTerm]
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

private theorem fn1_unpair2Term (n : ℕ) : fn1 unpair2Term n = n.unpair.2 := by
  dsimp only [unpair2Term, Nat.unpair]
  simp only [fn1_comp2, fn2_add, fn2_mul, fn2_eqInd, fn2_leInd, fn1_combI, fn1_constT,
    eval_natLit, fn2_subTerm, fn1_sqrtTerm]
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

private theorem fn3_pair3Term (a y IH : ℕ) :
    fn3 pair3Term a y IH = Nat.pair a (Nat.pair y IH) := by
  change fn2 pairTerm a (fn2 pairTerm y IH) = _
  rw [fn2_pairTerm, fn2_pairTerm]

end ArithCombTerm

/-- Every `Nat.Primrec` function `f : ℕ → ℕ` is evaluated identically by some closed term
`t : ArithCombTerm (.base ⇒ .base)`. -/
theorem exists_arithCombTerm_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ t : ArithCombTerm (.base ⇒ .base), t.eval = f := by
  induction hf with
  | zero => exact ⟨ArithCombTerm.constT .base (.natLit 0), funext fun _ ↦ rfl⟩
  | succ => exact ⟨ArithCombTerm.comp2 .add (ArithCombTerm.combI .base)
      (ArithCombTerm.constT .base (.natLit 1)), funext fun _ ↦ rfl⟩
  | left => exact ⟨ArithCombTerm.unpair1Term, funext ArithCombTerm.fn1_unpair1Term⟩
  | right => exact ⟨ArithCombTerm.unpair2Term, funext ArithCombTerm.fn1_unpair2Term⟩
  | pair _ _ ihf ihg =>
    obtain ⟨tf, htf⟩ := ihf
    obtain ⟨tg, htg⟩ := ihg
    refine ⟨ArithCombTerm.comp2 ArithCombTerm.pairTerm tf tg, funext fun (n : ℕ) ↦ ?_⟩
    change ArithCombTerm.fn1 (ArithCombTerm.comp2 ArithCombTerm.pairTerm tf tg) n = _
    rw [ArithCombTerm.fn1_comp2, ArithCombTerm.fn2_pairTerm, ArithCombTerm.fn1_eq,
      ArithCombTerm.fn1_eq, htf, htg]
  | comp _ _ ihf ihg =>
    obtain ⟨tf, htf⟩ := ihf
    obtain ⟨tg, htg⟩ := ihg
    refine ⟨ArithCombTerm.comp1 tf tg, funext fun (n : ℕ) ↦ ?_⟩
    change ArithCombTerm.fn1 (ArithCombTerm.comp1 tf tg) n = _
    rw [ArithCombTerm.fn1_comp1, ArithCombTerm.fn1_eq, ArithCombTerm.fn1_eq, htf, htg]
  | prec _ _ ihf ihg =>
    obtain ⟨tf, htf⟩ := ihf
    obtain ⟨tg, htg⟩ := ihg
    let stepOp : ArithCombTerm (.base ⇒ .base ⇒ .base ⇒ .base) :=
      .app (ArithCombTerm.post3T tg) ArithCombTerm.pair3Term
    let t := ArithCombTerm.appS (ArithCombTerm.appS
        (ArithCombTerm.appS (ArithCombTerm.constT .base .natRec0)
          (ArithCombTerm.comp1 tf ArithCombTerm.unpair1Term))
        (ArithCombTerm.comp1 stepOp ArithCombTerm.unpair1Term))
      ArithCombTerm.unpair2Term
    refine ⟨t, funext fun (n : ℕ) ↦ ?_⟩
    change Nat.rec (motive := fun _ ↦ ℕ)
      (ArithCombTerm.fn1 tf (ArithCombTerm.fn1 ArithCombTerm.unpair1Term n))
      (fun y IH ↦ ArithCombTerm.fn1 tg
        (ArithCombTerm.fn3 ArithCombTerm.pair3Term (ArithCombTerm.fn1 ArithCombTerm.unpair1Term n)
          y IH))
      (ArithCombTerm.fn1 ArithCombTerm.unpair2Term n) = _
    rw [ArithCombTerm.fn1_unpair1Term, ArithCombTerm.fn1_unpair2Term]
    simp_rw [ArithCombTerm.fn3_pair3Term, ArithCombTerm.fn1_eq, htf, htg]

/-- Every `Primrec` function `f : ℕ → ℕ` is evaluated identically by some closed term
`t : ArithCombTerm (.base ⇒ .base)`. -/
theorem exists_arithCombTerm_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ t : ArithCombTerm (.base ⇒ .base), t.eval = f :=
  exists_arithCombTerm_of_natPrimrec (Primrec.nat_iff.mp hf)

namespace TypeStructure

private theorem primrec_bitVal :
    Primrec fun p : ℕ ↦ if p.unpair.1 ∈ Finset.equivBitIndices p.unpair.2 then 1 else 0 :=
  (Primrec.indicator_equivBitIndices.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.fst.comp Primrec.unpair)).of_eq fun p ↦ by simp [Set.indicator_apply]

private theorem primrec_evalnZero :
    Primrec fun q : ℕ ↦
      if (Code.evaln
          (fun z ↦ some (if z ∈ Finset.equivBitIndices q.unpair.2.unpair.2 then 1 else 0))
          q.unpair.2.unpair.1 (Denumerable.ofNat Code q.unpair.1) q.unpair.1).isSome
      then 0 else 1 := by
  have hm : Primrec fun q : ℕ ↦ q.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hk : Primrec fun q : ℕ ↦ q.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have he : Primrec fun q : ℕ ↦ q.unpair.1 := Primrec.fst.comp Primrec.unpair
  have harg : Primrec fun q : ℕ ↦
      (q.unpair.2.unpair.2, q.unpair.2.unpair.1, Denumerable.ofNat Code q.unpair.1, q.unpair.1) :=
    hm.pair (hk.pair (((Primrec.ofNat Code).comp he).pair he))
  refine (Primrec.cond
    (Primrec.option_isSome.comp (Code.primrec_evaln_equivBitIndices.comp harg))
    (Primrec.const 0) (Primrec.const 1)).of_eq fun q ↦ ?_
  cases Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices q.unpair.2.unpair.2 then 1 else 0))
    q.unpair.2.unpair.1 (Denumerable.ofNat Code q.unpair.1) q.unpair.1 <;> rfl

private theorem primrec_ltBound :
    Primrec fun q : ℕ ↦ if q.unpair.2 < q.unpair.1.unpair.1 then 1 else 0 :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
    (Primrec.const 1) (Primrec.const 0)

private theorem primrec_bitQ :
    Primrec fun q : ℕ ↦
      if q.unpair.2 ∈ Finset.equivBitIndices q.unpair.1.unpair.2 then 1 else 0 :=
  (primrec_bitVal.comp (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))).of_eq
    fun q ↦ by simp

/-- The $\omega$-model of `TypeStructure.arith` is closed under the Turing jump $A \mapsto A'$. -/
theorem arith_jump_mem_omegaModel :
    ∀ A : Set ℕ, A ∈ arith.omegaModel → A.jump ∈ arith.omegaModel := by
  intro A hA
  -- Step 1: Extract a term representative for `A` and build primitive-recursive oracle helpers.
  obtain ⟨χ, hχ⟩ := arith.mem_omegaModel_iff.mp hA
  obtain ⟨tA, rfl⟩ := Quotient.exists_rep χ
  have htA : ∀ x : ℕ, x ∈ A ↔ ArithCombTerm.fn1 tA x = 1 := fun x ↦ hχ x
  let indATerm : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd tA (ArithCombTerm.constT .base (.natLit 1))
  have hindA (x : ℕ) : ArithCombTerm.fn1 indATerm x = A.indicator (1 : ℕ → ℕ) x := by
    change (if ArithCombTerm.fn1 tA x = 1 then 1 else 0) = A.indicator (1 : ℕ → ℕ) x
    by_cases hx : x ∈ A
    · simp [hx, (htA x).mp hx]
    · simp [hx, mt (htA x).mpr hx]
  obtain ⟨tBound, htBound⟩ := exists_arithCombTerm_of_primrec primrec_ltBound
  obtain ⟨tBitQ, htBitQ⟩ := exists_arithCombTerm_of_primrec primrec_bitQ
  obtain ⟨tEvaln, htEvaln⟩ := exists_arithCombTerm_of_primrec primrec_evalnZero
  have htBound' : ∀ q, ArithCombTerm.fn1 tBound q = _ := fun q ↦ congrFun htBound q
  have htBitQ' : ∀ q, ArithCombTerm.fn1 tBitQ q = _ := fun q ↦ congrFun htBitQ q
  have htEvaln' : ∀ q, ArithCombTerm.fn1 tEvaln q = _ := fun q ↦ congrFun htEvaln q
  -- Step 2: Use `(∃²)` to test agreement of finite bitmask `m` with `A` below `k`.
  let tIndQ : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp1 indATerm ArithCombTerm.unpair2Term
  let tDiffQ : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd (ArithCombTerm.comp2 .eqInd tBitQ tIndQ)
      (ArithCombTerm.constT .base (.natLit 0))
  let tInnerQ : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd (ArithCombTerm.comp2 .mul tBound tDiffQ)
      (ArithCombTerm.constT .base (.natLit 0))
  let tAgree : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp1 .exists2 (.app (ArithCombTerm.post2T tInnerQ) ArithCombTerm.pairTerm)
  have htAgree_iff (k m : ℕ) :
      ArithCombTerm.fn1 tAgree (Nat.pair k m) = 1 ↔
        ∀ z < k, (if z ∈ Finset.equivBitIndices m then 1 else 0) = A.indicator 1 z := by
    change kleeneExists2 (fun z ↦ ArithCombTerm.fn1 tInnerQ
      (ArithCombTerm.fn2 ArithCombTerm.pairTerm (Nat.pair k m) z)) = 1 ↔ _
    simp_rw [ArithCombTerm.fn2_pairTerm]
    rw [kleeneExists2_eq_one_iff]
    refine forall_congr' fun z ↦ ?_
    change (if (ArithCombTerm.fn1 tBound (Nat.pair (Nat.pair k m) z) *
        (if (if ArithCombTerm.fn1 tBitQ (Nat.pair (Nat.pair k m) z) =
              ArithCombTerm.fn1 indATerm (ArithCombTerm.fn1 ArithCombTerm.unpair2Term
                (Nat.pair (Nat.pair k m) z))
            then 1 else 0) = 0 then 1 else 0)) = 0
        then (1 : ℕ) else 0) ≠ 0 ↔ _
    simp only [htBound', htBitQ', ArithCombTerm.fn1_unpair2Term, hindA, Nat.unpair_pair]
    by_cases hzk : z < k <;> by_cases z ∈ Finset.equivBitIndices m <;>
      by_cases hzA : z ∈ A <;> simp [hzk, hzA]
  -- Step 3: Existentially quantify over `(k, m)` for bounded halting of `e` on `A`.
  let tAgreeQ : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp1 tAgree ArithCombTerm.unpair2Term
  let tAgreeNotZero : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd (ArithCombTerm.comp2 .eqInd tAgreeQ
      (ArithCombTerm.constT .base (.natLit 1))) (ArithCombTerm.constT .base (.natLit 0))
  let tOuterQ : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .add tAgreeNotZero tEvaln
  let tJumpZero : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp1 .exists2 (.app (ArithCombTerm.post2T tOuterQ) ArithCombTerm.pairTerm)
  let tJump : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd tJumpZero (ArithCombTerm.constT .base (.natLit 0))
  refine arith.mem_omegaModel_iff.mpr ⟨⟦tJump⟧, fun (e : ℕ) ↦ ?_⟩
  change e ∈ A.jump ↔ ArithCombTerm.fn1 tJump e = 1
  let fOuter : ℕ → ℕ := fun p ↦ ArithCombTerm.fn1 tOuterQ (Nat.pair e p)
  have hfOuter (p : ℕ) : fOuter p = 0 ↔
      (∀ z < p.unpair.1, (if z ∈ Finset.equivBitIndices p.unpair.2 then 1 else 0) =
          A.indicator 1 z) ∧
        (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices p.unpair.2 then 1 else 0))
          p.unpair.1 (Denumerable.ofNat Code e) e).isSome = true := by
    have h1 : fOuter p =
        (if (if ArithCombTerm.fn1 tAgree p = 1 then (1 : ℕ) else 0) = 0 then 1 else 0) +
          ArithCombTerm.fn1 tEvaln (Nat.pair e p) := by
      change (if (if ArithCombTerm.fn1 tAgree (ArithCombTerm.fn1 ArithCombTerm.unpair2Term
            (Nat.pair e p)) = 1 then (1 : ℕ) else 0) = 0 then (1 : ℕ) else 0) +
          ArithCombTerm.fn1 tEvaln (Nat.pair e p) = _
      rw [ArithCombTerm.fn1_unpair2Term, Nat.unpair_pair]
    rw [h1, htEvaln', Nat.unpair_pair, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨(htAgree_iff p.unpair.1 p.unpair.2).mp ?_, ?_⟩
      · rw [Nat.pair_unpair]
        by_cases ha1 : ArithCombTerm.fn1 tAgree p = 1
        · exact ha1
        · simp only [ha1, ↓reduceIte, Nat.one_ne_zero] at ha
      · by_cases hsome : (Code.evaln
            (fun z ↦ some (if z ∈ Finset.equivBitIndices p.unpair.2 then 1 else 0))
            p.unpair.1 (Denumerable.ofNat Code e) e).isSome = true
        · exact hsome
        · rw [Bool.eq_false_iff.mpr hsome] at hb
          exact absurd hb (by decide)
    · rintro ⟨ha, hb⟩
      have ha' : ArithCombTerm.fn1 tAgree p = 1 := by
        rw [← Nat.pair_unpair p]
        exact (htAgree_iff p.unpair.1 p.unpair.2).mpr ha
      rw [ha', hb]
      simp
  have htJump_iff :
      ArithCombTerm.fn1 tJump e = 1 ↔ ∃ k m : ℕ,
        (∀ z < k, (if z ∈ Finset.equivBitIndices m then 1 else 0) = A.indicator 1 z) ∧
          (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0))
            k (Denumerable.ofNat Code e) e).isSome = true := by
    change (if kleeneExists2 (fun p ↦ ArithCombTerm.fn1 tOuterQ
        (ArithCombTerm.fn2 ArithCombTerm.pairTerm e p)) = 0 then (1 : ℕ) else 0) = 1 ↔ _
    simp_rw [ArithCombTerm.fn2_pairTerm]
    change (if kleeneExists2 fOuter = 0 then (1 : ℕ) else 0) = 1 ↔ _
    have hk_iff : (if kleeneExists2 fOuter = 0 then (1 : ℕ) else 0) = 1 ↔
        kleeneExists2 fOuter = 0 := by
      split_ifs with h <;> simp [h]
    rw [hk_iff, kleeneExists2_eq_zero_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.unpair.1, p.unpair.2, (hfOuter p).mp hp⟩
    · rintro ⟨k, m, hagree, hsome⟩
      refine ⟨Nat.pair k m, (hfOuter (Nat.pair k m)).mpr ?_⟩
      simpa [Nat.unpair_pair] using And.intro hagree hsome
  -- Step 4: Match bounded finite-use `Code.evaln` halting with `e ∈ A.jump`.
  rw [htJump_iff, Set.mem_jump, Part.dom_iff_mem]
  have hanswers : ∀ z y : ℕ, some (A.indicator 1 z) = some y ↔ y ∈ A.oracle z := by
    simp [eq_comm]
  simp only [Code.mem_eval_iff_exists_evaln hanswers]
  constructor
  · rintro ⟨_, k, d, hd, _⟩
    let S : Finset ℕ := by
      classical exact (Finset.range k).filter (· ∈ A)
    let m : ℕ := Finset.equivBitIndices.symm S
    have heq : ∀ z < k, (if z ∈ Finset.equivBitIndices m then 1 else 0) = A.indicator 1 z := by
      intro z hz
      have hmem : z ∈ Finset.equivBitIndices m ↔ z ∈ A := by
        simp [m, S, hz]
      by_cases hzA : z ∈ A
      · rw [Set.indicator_of_mem hzA, Pi.one_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mpr hzA) h]
      · rw [Set.indicator_of_notMem hzA,
          ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) hzA]
    have hd' : Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0))
        k (Denumerable.ofNat Code e) e = some d := by
      refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
      rw [heq z ((Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd))]
    exact ⟨k, m, heq, by rw [hd']; rfl⟩
  · rintro ⟨k, m, heq, hsome⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨d.output, k, d, ?_, rfl⟩
    refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
    rw [heq z ((Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd))]

/-- The $\omega$-model `(ℕ, arith.omegaModel)` satisfies $\mathsf{ACA}_0$. -/
theorem arith_modelsACA0 : ModelsACA0 ℕ arith.omegaModel :=
  modelsACA0_nat_iff_isTuringIdeal_jump.mpr ⟨arith_isTuringIdeal, arith_jump_mem_omegaModel⟩

/-- `TypeStructure.arith` models Kohlenbach's higher-order system $\mathsf{ACA}_0^\omega$. -/
theorem arith_isACA0Omega : arith.IsACA0Omega :=
  ⟨arith_isRCA0Omega, arith_modelsExists2, arith_modelsACA0⟩

end TypeStructure

end PrimrecRepresentabilityAndACA0

section FiniteJumpBound

/-- Logical relation bounding uniform families `ℕ → σ.carrier` by finite Turing jumps
`(Set.jump^[d] (∅ : Set ℕ)).oracle`. -/
@[expose] def ArithFamily : (σ : SimpleType) → (ℕ → σ.carrier) → Prop
  | .base, f => ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} (show ℕ → ℕ from f)
  | σ ⇒ τ, F => ∀ (π : ℕ → ℕ) (x : ℕ → σ.carrier),
      (∃ d₀ : ℕ, ComputableIn {(Set.jump^[d₀] (∅ : Set ℕ)).oracle} π) →
      ArithFamily σ x → ArithFamily τ (fun u ↦ (F (π u) : σ.carrier → τ.carrier) (x u))

/-- Characterization of `ArithFamily` at base type. -/
@[grind =] theorem arithFamily_base_iff {f : ℕ → ℕ} :
    ArithFamily .base f ↔ ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} f := Iff.rfl

/-- Characterization of `ArithFamily` at arrow type. -/
@[grind =] theorem arithFamily_arrow_iff {σ τ : SimpleType} {F : ℕ → (σ ⇒ τ).carrier} :
    ArithFamily (σ ⇒ τ) F ↔
      ∀ (π : ℕ → ℕ) (x : ℕ → σ.carrier),
        (∃ d₀ : ℕ, ComputableIn {(Set.jump^[d₀] (∅ : Set ℕ)).oracle} π) →
        ArithFamily σ x → ArithFamily τ (fun u ↦ F (π u) (x u)) := Iff.rfl

private theorem computableIn_iterate_jump_comp {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] {f : β → γ} {g : α → β}
    (hf : ∃ d₁ : ℕ, ComputableIn {(Set.jump^[d₁] (∅ : Set ℕ)).oracle} f)
    (hg : ∃ d₂ : ℕ, ComputableIn {(Set.jump^[d₂] (∅ : Set ℕ)).oracle} g) :
    ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} (fun a ↦ f (g a)) := by
  obtain ⟨d₁, hf₁⟩ := hf
  obtain ⟨d₂, hg₂⟩ := hg
  refine ⟨max d₁ d₂, ComputableIn.comp ?_ ?_⟩
  · exact hf₁.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (le_max_left d₁ d₂))
  · exact hg₂.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (le_max_right d₁ d₂))

private theorem computableIn_iterate_jump_pair {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] {f : α → β} {g : α → γ}
    (hf : ∃ d₁ : ℕ, ComputableIn {(Set.jump^[d₁] (∅ : Set ℕ)).oracle} f)
    (hg : ∃ d₂ : ℕ, ComputableIn {(Set.jump^[d₂] (∅ : Set ℕ)).oracle} g) :
    ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} (fun a ↦ (f a, g a)) := by
  obtain ⟨d₁, hf₁⟩ := hf
  obtain ⟨d₂, hg₂⟩ := hg
  refine ⟨max d₁ d₂, ComputableIn.pair ?_ ?_⟩
  · exact hf₁.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (le_max_left d₁ d₂))
  · exact hg₂.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (le_max_right d₁ d₂))

/-- Reindexing an `ArithFamily` along a function computable in some finite jump preserves
`ArithFamily`. -/
theorem ArithFamily.comp_computableIn : ∀ {σ : SimpleType} {x : ℕ → σ.carrier} {π : ℕ → ℕ},
    ArithFamily σ x → (∃ d₀ : ℕ, ComputableIn {(Set.jump^[d₀] (∅ : Set ℕ)).oracle} π) →
    ArithFamily σ (x ∘ π)
  | .base, x, π, hx, hπ =>
    computableIn_iterate_jump_comp (f := (show ℕ → ℕ from x)) (g := π) hx hπ
  | _ ⇒ _, _, π, hF, hπ => by
    dsimp only [ArithFamily] at hF ⊢
    intro π' y hπ' hy
    exact hF (fun u ↦ π (π' u)) y (computableIn_iterate_jump_comp hπ hπ') hy

private theorem arithFamily_binPrimrec {op : ℕ → ℕ → ℕ} (hop : Primrec₂ op) :
    ArithFamily (.base ⇒ .base ⇒ .base) (fun _ ↦ op) := by
  dsimp only [ArithFamily]
  intro π₁ x₁ _ hx₁ π₂ x₂ hπ₂ hx₂
  obtain ⟨d, hd⟩ := computableIn_iterate_jump_pair
    (ArithFamily.comp_computableIn (σ := .base) hx₁ hπ₂) hx₂
  exact ⟨d, hop.computableIn.comp hd⟩

private theorem arithFamily_eval_natRec0 :
    ArithFamily (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)
      (fun _ ↦ (ArithCombTerm.natRec0).eval) := by
  dsimp only [ArithFamily]
  intro π₁ z _ hz π₂ step hπ₂ hstep π₃ n hπ₃ hn
  have hstep' : ArithFamily (.base ⇒ .base ⇒ .base) (fun u ↦ step (π₃ u)) :=
    ArithFamily.comp_computableIn (σ := .base ⇒ .base ⇒ .base) hstep hπ₃
  have hstepFlat : ArithFamily .base
      (fun u ↦ step (π₃ u.unpair.1) u.unpair.2.unpair.1 u.unpair.2.unpair.2) := by
    have hfst : ∃ d, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} (fun u : ℕ ↦ u.unpair.1) :=
      ⟨0, (Primrec.fst.comp Primrec.unpair).computableIn⟩
    have hsnd1 : ArithFamily .base (fun u : ℕ ↦ u.unpair.2.unpair.1) :=
      ⟨0, (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).computableIn⟩
    have hsnd2 : ArithFamily .base (fun u : ℕ ↦ u.unpair.2.unpair.2) :=
      ⟨0, (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).computableIn⟩
    exact hstep' (fun u ↦ u.unpair.1) (fun u ↦ u.unpair.2.unpair.1) hfst hsnd1
      id (fun u ↦ u.unpair.2.unpair.2) ⟨0, ComputableIn.id⟩ hsnd2
  obtain ⟨dz, hdz⟩ := ArithFamily.comp_computableIn (σ := .base) hz
    (computableIn_iterate_jump_comp hπ₂ hπ₃)
  obtain ⟨ds, hds⟩ := hstepFlat
  obtain ⟨dn, hdn⟩ := hn
  let d := max (max dz ds) dn
  let zFun : ℕ → ℕ := fun u ↦ z (π₂ (π₃ u))
  let nFun : ℕ → ℕ := n
  let stepFun : ℕ → ℕ × ℕ → ℕ := fun a q ↦ step (π₃ a) q.1 q.2
  have hz' : ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} zFun :=
    hdz.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅
      (le_trans (le_max_left dz ds) (le_max_left _ dn)))
  have hn' : ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} nFun :=
    hdn.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (le_max_right _ dn))
  have hs' : ComputableIn₂ {(Set.jump^[d] (∅ : Set ℕ)).oracle} stepFun := by
    have hpair3 : Primrec (fun p : ℕ × (ℕ × ℕ) ↦ Nat.pair p.1 (Nat.pair p.2.1 p.2.2)) :=
      Primrec₂.natPair.comp Primrec.fst
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    have hs0 := (hds.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅
      (le_trans (le_max_right dz ds) (le_max_left _ dn)))).comp hpair3.computableIn
    exact hs0.of_eq fun p ↦ by
      change Part.some (step (π₃ (Nat.pair p.1 (Nat.pair p.2.1 p.2.2)).unpair.1)
          (Nat.pair p.1 (Nat.pair p.2.1 p.2.2)).unpair.2.unpair.1
          (Nat.pair p.1 (Nat.pair p.2.1 p.2.2)).unpair.2.unpair.2 : ℕ) =
        Part.some (stepFun p.1 p.2)
      simp [Nat.unpair_pair, stepFun]
  exact ⟨d, ComputableIn.nat_rec hn' hz' hs'⟩

private theorem arithFamily_eval_exists2_aux {f : ℕ → ℕ → ℕ}
    (hf : ArithFamily (.base ⇒ .base) f) :
    ∃ d : ℕ,
      ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} (fun p : ℕ ↦ f p.unpair.1 p.unpair.2) ∧
      ComputableIn {(Set.jump^[d + 1] (∅ : Set ℕ)).oracle} (fun u ↦ kleeneExists2 (f u)) := by
  have hflat : ArithFamily .base (fun p ↦ f p.unpair.1 p.unpair.2) :=
    hf (fun p ↦ p.unpair.1) (fun p ↦ p.unpair.2)
      ⟨0, (Primrec.fst.comp Primrec.unpair).computableIn⟩
      ⟨0, (Primrec.snd.comp Primrec.unpair).computableIn⟩
  obtain ⟨d, hd⟩ := hflat
  let Z : Set ℕ := Set.jump^[d] (∅ : Set ℕ)
  let P : ℕ → Prop := fun u ↦ ∃ n : ℕ, f u n = 0
  have hsig : TauCeti.ArithmeticalHierarchy.IsSigma Z 1 P := by
    refine TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr
      ⟨fun q : ℕ × ℕ ↦ f q.1 q.2 == 0, ?_, fun u ↦ by simp [P]⟩
    exact (Primrec.beq.computableIn.comp
      ((hd.comp Primrec₂.natPair.computableIn).pair (ComputableIn.const 0))).of_eq
      fun q ↦ by simp
  have hind : ComputableIn {Z.jump.oracle} ({u : ℕ | P u}.indicator (1 : ℕ → ℕ)) :=
    (Set.turingReducible_iff_computableIn_indicator {u : ℕ | P u} Z.jump.oracle).mp
      hsig.oneOneReducible_jump.to_many_one.turingReducible_oracle
  refine ⟨d, hd, ?_⟩
  have heq : (fun u ↦ kleeneExists2 (f u)) =
      fun u ↦ 1 - ({u : ℕ | P u}.indicator (1 : ℕ → ℕ)) u := by
    funext u
    by_cases hu : P u
    · simp [hu, (kleeneExists2_eq_zero_iff (f u)).mpr hu]
    · simp [hu, (kleeneExists2_eq_one_iff (f u)).mpr (not_exists.mp hu)]
  rw [heq, Function.iterate_succ_apply']
  exact (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).computableIn.comp hind

private theorem arithFamily_eval_mu_aux {f : ℕ → ℕ → ℕ}
    (hf : ArithFamily (.base ⇒ .base) f) :
    ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle}
      (show ℕ → ℕ from fun u ↦ (ArithCombTerm.mu).eval (f u)) := by
  obtain ⟨d, hd, hkleene⟩ := arithFamily_eval_exists2_aux hf
  let Z1 : Set ℕ := Set.jump^[d + 1] (∅ : Set ℕ)
  have hd1 : ComputableIn {Z1.oracle} (fun p : ℕ ↦ f p.unpair.1 p.unpair.2) :=
    hd.mono_oracle (Set.turingReducible_iterate_jump_of_le ∅ (Nat.le_succ d))
  let guard : ℕ → Bool := fun u ↦ kleeneExists2 (f u) == 0
  have hguard : ComputableIn {Z1.oracle} guard :=
    Primrec.beq.computableIn.comp (hkleene.pair (ComputableIn.const 0))
  have hrfind : Nat.RecursiveIn {Z1.oracle}
      (fun u : ℕ ↦ Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> Part.some (f (Nat.pair u n).unpair.1
        (Nat.pair u n).unpair.2)) :=
    (RecursiveIn.iff_nat.mp hd1).rfind
  have hcond := Nat.RecursiveIn.cond hguard hrfind (Nat.RecursiveIn.zero (O := {Z1.oracle}))
  let muF : ℕ → ℕ := fun u ↦ (ArithCombTerm.mu).eval (f u)
  have htot : Nat.RecursiveIn {Z1.oracle} muF := by
    refine hcond.of_eq_tot fun u ↦ ?_
    by_cases hu : ∃ n : ℕ, f u n = 0
    · have hgu : guard u = true := by simp [guard, (kleeneExists2_eq_zero_iff (f u)).mpr hu]
      rw [hgu]
      change muF u ∈
        Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> Part.some (f (Nat.pair u n).unpair.1
          (Nat.pair u n).unpair.2)
      refine Nat.mem_rfind.mpr ⟨?_, fun {t} ht ↦ ?_⟩
      · simpa using ArithCombTerm.eval_mu_spec hu
      · simpa using ArithCombTerm.eval_mu_lt_ne_zero hu ht
    · have hgu : guard u = false := by
        simp [guard, (kleeneExists2_eq_one_iff (f u)).mpr (not_exists.mp hu)]
      rw [hgu]
      change muF u ∈ (Part.some 0 : Part ℕ)
      rw [show muF u = 0 from ArithCombTerm.eval_mu_eq_zero_of_forall_ne_zero (not_exists.mp hu)]
      exact Part.mem_some 0
  exact ⟨d + 1, RecursiveIn.iff_nat.mpr htot⟩

/-- Fundamental theorem of the logical relation `ArithFamily`: every closed term
`t : ArithCombTerm σ` evaluates to a family bounded by `ArithFamily σ`. -/
theorem arithFamily_eval : ∀ {σ : SimpleType} (t : ArithCombTerm σ),
    ArithFamily σ (fun _ ↦ t.eval)
  | _, .natLit n => ⟨0, ComputableIn.const n⟩
  | _, .add => arithFamily_binPrimrec (op := ((· + ·) : ℕ → ℕ → ℕ)) Primrec.nat_add
  | _, .mul => arithFamily_binPrimrec (op := ((· * ·) : ℕ → ℕ → ℕ)) Primrec.nat_mul
  | _, .exp2 => by
    dsimp only [ArithFamily]
    intro _ x _ hx
    have hpow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
      (Primrec.nat_iff.mpr Nat.Primrec.pow).comp
        (Primrec₂.natPair.comp (Primrec.const 2) Primrec.id) |>.of_eq fun n ↦ by simp
    obtain ⟨d, hd⟩ := hx
    exact ⟨d, hpow.computableIn.comp hd⟩
  | _, .eqInd => arithFamily_binPrimrec
      (op := (fun x y : ℕ ↦ if x = y then 1 else 0 : ℕ → ℕ → ℕ))
      ((Primrec.ite Primrec.eq (Primrec.const 1) (Primrec.const 0)).to₂)
  | _, .leInd => arithFamily_binPrimrec
      (op := (fun x y : ℕ ↦ if x ≤ y then 1 else 0 : ℕ → ℕ → ℕ))
      ((Primrec.ite Primrec.nat_le (Primrec.const 1) (Primrec.const 0)).to₂)
  | _, .natRec0 => arithFamily_eval_natRec0
  | _, .combK σ τ => by
    dsimp only [ArithFamily]
    intro _ x _ hx _ _ hπ₂ _
    exact ArithFamily.comp_computableIn (σ := σ) hx hπ₂
  | _, .combS σ τ ρ => by
    dsimp only [ArithFamily]
    intro _ x _ hx π₂ y hπ₂ hy π₃ z hπ₃ hz
    have hx' := ArithFamily.comp_computableIn (σ := σ ⇒ τ ⇒ ρ) hx
      (computableIn_iterate_jump_comp hπ₂ hπ₃)
    have hy' := ArithFamily.comp_computableIn (σ := σ ⇒ τ) hy hπ₃
    have hx'z := hx' id z ⟨0, ComputableIn.id⟩ hz
    have hy'z := hy' id z ⟨0, ComputableIn.id⟩ hz
    exact hx'z id (fun u ↦ y (π₃ u) (z u)) ⟨0, ComputableIn.id⟩ hy'z
  | _, .exists2 => by
    dsimp only [ArithFamily]
    intro _ f _ hf
    obtain ⟨d, _, hk⟩ := arithFamily_eval_exists2_aux (f := (f : ℕ → ℕ → ℕ)) hf
    exact ⟨d + 1, hk⟩
  | _, .mu => by
    dsimp only [ArithFamily]
    intro _ f _ hf
    exact arithFamily_eval_mu_aux (f := (f : ℕ → ℕ → ℕ)) hf
  | _, .app f x => (arithFamily_eval f) id (fun _ ↦ x.eval) ⟨0, ComputableIn.id⟩
      (arithFamily_eval x)

namespace TypeStructure

/-- Every type-$1$ function `f : arith.carrier (.base ⇒ .base)` is computable in some finite
Turing jump $\emptyset^{(d)}$. -/
theorem exists_computableIn_iterate_jump_of_mem_arith_carrier
    (f : arith.carrier (.base ⇒ .base)) :
    ∃ d : ℕ, ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle}
      (show ℕ → ℕ from arith.evalNat1 f) := by
  induction f using Quotient.inductionOn with | _ t =>
  have hev : (arith.evalNat1 ⟦t⟧ : ℕ → ℕ) = t.eval := funext (arith_evalNat1_mk t)
  rw [hev]
  exact (arithFamily_eval t) (fun _ ↦ 0) (fun n : ℕ ↦ (n : SimpleType.base.carrier))
    ⟨0, ComputableIn.const 0⟩ ⟨0, ComputableIn.id⟩

/-- Every set $X \in \mathrm{arith.omegaModel}$ is Turing reducible to some finite Turing jump
$\emptyset^{(d)}$. -/
theorem exists_turingReducible_iterate_jump_of_mem_arith_omegaModel
    {X : Set ℕ} (hX : X ∈ arith.omegaModel) :
    ∃ d : ℕ, X.oracle ≤ᵀ (Set.jump^[d] (∅ : Set ℕ)).oracle := by
  obtain ⟨χ, hχ⟩ := arith.mem_omegaModel_iff.mp hX
  obtain ⟨d, hd⟩ := exists_computableIn_iterate_jump_of_mem_arith_carrier χ
  refine ⟨d, (X.turingReducible_iff_computableIn_indicator _).mpr ?_⟩
  let g : ℕ → ℕ := arith.evalNat1 χ
  have hg : ComputableIn {(Set.jump^[d] (∅ : Set ℕ)).oracle} g := hd
  have hχ' : ∀ n : ℕ, n ∈ X ↔ g n = 1 := fun n ↦ hχ n
  have hind : X.indicator (1 : ℕ → ℕ) = fun n ↦ if g n = 1 then 1 else 0 := by
    funext n
    by_cases hn : n ∈ X
    · simp [hn, (hχ' n).mp hn]
    · simp [hn, mt (hχ' n).mpr hn]
  rw [hind]
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 1)
    (Primrec.const 0)).computableIn.comp hg

/-- The $\omega$-jump $\emptyset^{(\omega)}$ does not belong to `arith.omegaModel`. -/
theorem not_omegaJump_mem_arith_omegaModel : Set.omegaJump (∅ : Set ℕ) ∉ arith.omegaModel := by
  intro hmem
  obtain ⟨d, hd⟩ := exists_turingReducible_iterate_jump_of_mem_arith_omegaModel hmem
  exact Set.not_omegaJump_turingReducible_iterate_jump ∅ d hd

/-- The $\omega$-model `arith.omegaModel` is a proper subset of $\mathcal{P}(\mathbb{N})$. -/
theorem arith_omegaModel_ne_univ : arith.omegaModel ≠ Set.univ := fun h ↦
  not_omegaJump_mem_arith_omegaModel (h.symm ▸ Set.mem_univ _)

/-- `TypeStructure.arith` refutes the uniform modulus of continuity principle ($\mathsf{MUC}$)
since `⟦.exists2⟧` is discontinuous on Cantor space. -/
theorem not_modelsMUC_arith : ¬ arith.ModelsMUC := by
  rintro ⟨Φ, hΦ⟩
  let E : ArithCombTerm ((.base ⇒ .base) ⇒ .base) := .exists2
  let N : ℕ := arith.toNat (arith.app Φ ⟦E⟧)
  let tf : ArithCombTerm (.base ⇒ .base) := ArithCombTerm.constT .base (.natLit 1)
  let tg : ArithCombTerm (.base ⇒ .base) :=
    ArithCombTerm.comp2 .eqInd
      (ArithCombTerm.comp2 .eqInd (ArithCombTerm.combI .base)
        (ArithCombTerm.constT .base (.natLit N)))
      (ArithCombTerm.constT .base (.natLit 0))
  have hf_bin : arith.IsBinSeq ⟦tf⟧ := fun _ ↦ by
    change (1 : ℕ) ≤ 1
    exact le_rfl
  have hg_bin : arith.IsBinSeq ⟦tg⟧ := fun n ↦ by
    change ArithCombTerm.fn1 tg n ≤ 1
    change (if (if (n : ℕ) = N then (1 : ℕ) else 0) = 0 then (1 : ℕ) else 0) ≤ 1
    split_ifs <;> omega
  have hagree : ∀ i < arith.toNat (arith.app Φ ⟦E⟧),
      arith.evalNat1 ⟦tf⟧ i = arith.evalNat1 ⟦tg⟧ i := by
    intro i hi
    let i' : ℕ := i
    have hne : i' ≠ N := ne_of_lt hi
    change ArithCombTerm.fn1 tf i' = ArithCombTerm.fn1 tg i'
    change (1 : ℕ) = if (if i' = N then (1 : ℕ) else 0) = 0 then (1 : ℕ) else 0
    simp [hne]
  have heq := congrArg arith.toNat (hΦ ⟦E⟧ ⟦tf⟧ ⟦tg⟧ hf_bin hg_bin hagree)
  change arith.evalApp2 ⟦E⟧ ⟦tf⟧ = arith.evalApp2 ⟦E⟧ ⟦tg⟧ at heq
  rw [arith_evalApp2_mk, arith_evalApp2_mk] at heq
  have h1 : kleeneExists2 tf.eval = 1 :=
    (kleeneExists2_eq_one_iff tf.eval).mpr fun _ ↦ Nat.one_ne_zero
  have h0 : kleeneExists2 tg.eval = 0 :=
    (kleeneExists2_eq_zero_iff tg.eval).mpr ⟨N, by
      change ArithCombTerm.fn1 tg N = 0
      change (if (if N = N then (1 : ℕ) else 0) = 0 then (1 : ℕ) else 0) = 0
      simp⟩
  change kleeneExists2 tf.eval = kleeneExists2 tg.eval at heq
  rw [h1, h0] at heq
  exact Nat.one_ne_zero heq

/-- `TypeStructure.arith` refutes $\mathsf{C}_{\mathrm{enum}}$ by Cantor diagonalization. -/
theorem not_modelsCEnum_arith : ¬ arith.ModelsCEnum := arith_isRCA0Omega.not_modelsCEnum

end TypeStructure

end FiniteJumpBound

end PaperLib
