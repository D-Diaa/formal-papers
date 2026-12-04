/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.CooperQE
public import PaperLib.ModelTheory.QuantifierElimination.CooperPresburger

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Integer Affine Presburger Term and Quantifier-Free Formula Representations

This module establishes the canonical equivalence
`intAffExprEquivLinTerm : IntAffExpr n ≃ LinTerm n` between the two affine integer term
representations in Presburger arithmetic, defines simultaneous affine substitution `linTermSubst`
for `LinTerm`, and provides evaluation-preserving translations `intQFFormulaToCooper` and
`cooperFormulaToIntQF` (including zero-modulus divisibility) together with agreement of quantifier
elimination (`elimExistsZ` vs. `IntQFFormula.elimLast`).

## Main definitions

- `PaperLib.ModelTheory.QuantifierElimination.intAffExprToLinTerm`,
  `PaperLib.ModelTheory.QuantifierElimination.linTermToIntAffExpr`,
  `PaperLib.ModelTheory.QuantifierElimination.intAffExprEquivLinTerm`: canonical equivalence
  between `IntAffExpr n` and `LinTerm n` (with `_def`, `_const`, `_coeff`, `_apply`, `_symm_apply`,
  and round-trip lemmas).
- `PaperLib.ModelTheory.QuantifierElimination.linTermSubst`: simultaneous affine substitution for
  `LinTerm` (with `linTermSubst_def` and `eval_linTermSubst`).
- `PaperLib.ModelTheory.QuantifierElimination.linIneqToIntAffAtom`,
  `PaperLib.ModelTheory.QuantifierElimination.intAffAtomToCooper`,
  `PaperLib.ModelTheory.QuantifierElimination.intQFFormulaToCooper`,
  `PaperLib.ModelTheory.QuantifierElimination.cooperFormulaToIntQF`: semantic-preserving
  translations between `LinIneq`, `IntAffAtom`, `IntQFFormula`, and `CooperFormula` (with
  definitional equations).

## Main results

- **Term equivalence and operation transport**: `linTermToIntAffExpr_intAffExprToLinTerm`,
  `intAffExprToLinTerm_linTermToIntAffExpr`, `intAffExprToLinTerm_injective`,
  `linTermToIntAffExpr_injective`, `eval_intAffExprToLinTerm`, `eval_linTermToIntAffExpr`,
  `intAffExpr_evalEq_linTerm_iff_coords`, `intAffExpr_equiv_linTerm_evalEq_simp`,
  `intAffExprToLinTerm_zero`, `intAffExprToLinTerm_constExpr`, `intAffExprToLinTerm_var`,
  `intAffExprToLinTerm_add`, `intAffExprToLinTerm_neg`, `intAffExprToLinTerm_sub`,
  `intAffExprToLinTerm_smul`, `intAffExprToLinTerm_dropLast`, `intAffExprToLinTerm_lastCoeff`,
  `intAffExprToLinTerm_substLast`, `linTermToIntAffExpr_zero`, `linTermToIntAffExpr_constTerm`,
  `linTermToIntAffExpr_var`, `linTermToIntAffExpr_add`, `linTermToIntAffExpr_neg`,
  `linTermToIntAffExpr_sub`, `linTermToIntAffExpr_smul`, `linTermToIntAffExpr_addConst`,
  `linTermToIntAffExpr_init`, `linTermToIntAffExpr_lastCoeff`, `linTermToIntAffExpr_substLast`,
  and `intAffExprToLinTerm_ofPresburgerTerm_eq_orderedPresburgerTermToLinTerm`.
- **Substitution and quantifier-free formula translation**:
  `linTerm_subst_matches_intAffExpr_subst`, `intAffExpr_subst_matches_linTerm_subst`,
  `linTermSubst_constTerm`, `linTermSubst_var`, `linTermSubst_smul`, `linTermSubst_add`,
  `linTermSubst_snoc_var_eq_substLast`, `eval_linIneqToIntAffAtom`, `eval_intAffAtomToCooper`,
  `eval_intQFFormulaToCooper`, `eval_cooperFormulaToIntQF`,
  `eval_cooper_elimExistsZ_iff_intQF_elimLast`, `eval_scaleVar_mul_last_iff`, and
  `exists_intAffExpr_ne_linTerm`.

## References

- M. Presburger, *On the completeness of a certain system of arithmetic of whole numbers in which
  addition occurs as the only operation* (1929), English translation in History and Philosophy of
  Logic 12 (1991), 225–233.
- D. C. Cooper, *Theorem proving in arithmetic without multiplication*, Machine Intelligence 7
  (1972), 91–99.
- C. Haase, *A survival guide to Presburger arithmetic*, ACM SIGLOG News 5 (2018), 67–82.

## Tags

Presburger arithmetic, Cooper quantifier elimination, affine expression, linear term
-/

public section

namespace PaperLib.ModelTheory.QuantifierElimination

open Finset _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Presburger
open PaperLib.FirstOrder.Presburger

section ExprEquiv

variable {m n : ℕ}

/-- Converts an `IntAffExpr n` into a `LinTerm n` preserving constant term and coefficients. -/
def intAffExprToLinTerm (e : IntAffExpr n) : LinTerm n where
  const := e.const
  coeff := e.coeff

/-- Definitional unfolding of `intAffExprToLinTerm`. -/
theorem intAffExprToLinTerm_def (e : IntAffExpr n) :
    intAffExprToLinTerm e = ⟨e.const, e.coeff⟩ := by rfl

/-- Constant term of `intAffExprToLinTerm e`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_const (e : IntAffExpr n) :
    (intAffExprToLinTerm e).const = e.const := by rfl

/-- Coefficient function of `intAffExprToLinTerm e`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_coeff (e : IntAffExpr n) :
    (intAffExprToLinTerm e).coeff = e.coeff := by rfl

/-- Converts a `LinTerm n` into an `IntAffExpr n` preserving constant term and coefficients. -/
def linTermToIntAffExpr (t : LinTerm n) : IntAffExpr n where
  const := t.const
  coeff := t.coeff

/-- Definitional unfolding of `linTermToIntAffExpr`. -/
theorem linTermToIntAffExpr_def (t : LinTerm n) :
    linTermToIntAffExpr t = ⟨t.const, t.coeff⟩ := by rfl

/-- Constant term of `linTermToIntAffExpr t`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_const (t : LinTerm n) :
    (linTermToIntAffExpr t).const = t.const := by rfl

/-- Coefficient function of `linTermToIntAffExpr t`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_coeff (t : LinTerm n) :
    (linTermToIntAffExpr t).coeff = t.coeff := by rfl

/-- Left-inverse law `linTermToIntAffExpr (intAffExprToLinTerm e) = e`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_intAffExprToLinTerm (e : IntAffExpr n) :
    linTermToIntAffExpr (intAffExprToLinTerm e) = e := by ext <;> rfl

/-- Right-inverse law `intAffExprToLinTerm (linTermToIntAffExpr t) = t`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_linTermToIntAffExpr (t : LinTerm n) :
    intAffExprToLinTerm (linTermToIntAffExpr t) = t := by ext <;> rfl

/-- Canonical equivalence `IntAffExpr n ≃ LinTerm n`. -/
def intAffExprEquivLinTerm (n : ℕ) : IntAffExpr n ≃ LinTerm n where
  toFun := intAffExprToLinTerm
  invFun := linTermToIntAffExpr
  left_inv := linTermToIntAffExpr_intAffExprToLinTerm
  right_inv := intAffExprToLinTerm_linTermToIntAffExpr

/-- Forward application of `intAffExprEquivLinTerm`. -/
@[simp, grind =]
theorem intAffExprEquivLinTerm_apply (e : IntAffExpr n) :
    intAffExprEquivLinTerm n e = intAffExprToLinTerm e := by rfl

/-- Inverse application of `intAffExprEquivLinTerm`. -/
@[simp, grind =]
theorem intAffExprEquivLinTerm_symm_apply (t : LinTerm n) :
    (intAffExprEquivLinTerm n).symm t = linTermToIntAffExpr t := by rfl

/-- Injectivity of `intAffExprToLinTerm`. -/
theorem intAffExprToLinTerm_injective : Function.Injective (intAffExprToLinTerm (n := n)) :=
  (intAffExprEquivLinTerm n).injective

/-- Injectivity of `linTermToIntAffExpr`. -/
theorem linTermToIntAffExpr_injective : Function.Injective (linTermToIntAffExpr (n := n)) :=
  (intAffExprEquivLinTerm n).symm.injective

/-- `intAffExprToLinTerm` preserves evaluation identically on all integer assignments. -/
@[simp, grind =]
theorem eval_intAffExprToLinTerm (e : IntAffExpr n) (v : Fin n → ℤ) :
    (intAffExprToLinTerm e).eval v = e.eval v := by
  rw [LinTerm.eval_def, IntAffExpr.eval_def, intAffExprToLinTerm_const,
    intAffExprToLinTerm_coeff]

/-- `linTermToIntAffExpr` preserves evaluation identically on all integer assignments. -/
@[simp, grind =]
theorem eval_linTermToIntAffExpr (t : LinTerm n) (v : Fin n → ℤ) :
    (linTermToIntAffExpr t).eval v = t.eval v := by
  rw [IntAffExpr.eval_def, LinTerm.eval_def, linTermToIntAffExpr_const,
    linTermToIntAffExpr_coeff]

/-- Coordinatewise characterization of semantic equivalence between `IntAffExpr n` and `LinTerm n`.
-/
theorem intAffExpr_evalEq_linTerm_iff_coords (e : IntAffExpr n) (t : LinTerm n) :
    (∀ v : Fin n → ℤ, e.eval v = t.eval v) ↔
      e.const = t.const ∧ ∀ i : Fin n, e.coeff i = t.coeff i := by
  constructor
  · intro h
    have h0 : e.const = t.const := by
      have hv := h 0
      simpa [IntAffExpr.eval_def, LinTerm.eval_def] using hv
    refine ⟨h0, fun i ↦ ?_⟩
    have hi := h (fun j : Fin n ↦ if j = i then (1 : ℤ) else 0)
    simp only [IntAffExpr.eval_def, LinTerm.eval_def, h0] at hi
    have hL : ∑ j : Fin n, e.coeff j * (if j = i then (1 : ℤ) else 0) = e.coeff i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
      simp
    have hR : ∑ j : Fin n, t.coeff j * (if j = i then (1 : ℤ) else 0) = t.coeff i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
      simp
    rw [hL, hR] at hi
    linarith
  · rintro ⟨hc, hcoeff⟩ v
    simp only [IntAffExpr.eval_def, LinTerm.eval_def, hc]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

/-- Pointwise evaluation equality between `e : IntAffExpr n` and `t : LinTerm n` holds if and
only if `intAffExprToLinTerm e = t`. -/
@[simp]
theorem intAffExpr_equiv_linTerm_evalEq_simp (e : IntAffExpr n) (t : LinTerm n) :
    (∀ v : Fin n → ℤ, e.eval v = t.eval v) ↔ intAffExprToLinTerm e = t := by
  rw [intAffExpr_evalEq_linTerm_iff_coords]
  constructor
  · rintro ⟨hc, hcoeff⟩
    ext i
    · exact hc
    · exact hcoeff i
  · intro h
    subst h
    exact ⟨rfl, fun _ ↦ rfl⟩

private lemma linTerm_eq_of_eval_eq (t₁ t₂ : LinTerm n)
    (h : ∀ v : Fin n → ℤ, t₁.eval v = t₂.eval v) : t₁ = t₂ := by
  have h' : intAffExprToLinTerm (linTermToIntAffExpr t₁) = t₂ := by
    rw [← intAffExpr_equiv_linTerm_evalEq_simp]
    intro v; rw [eval_linTermToIntAffExpr]; exact h v
  simpa using h'

private lemma linTerm_eq_of_nat_eval_eq (t₁ t₂ : LinTerm n)
    (h : ∀ xs : Fin n → ℕ, t₁.eval (fun i ↦ (xs i : ℤ)) = t₂.eval (fun i ↦ (xs i : ℤ))) :
    t₁ = t₂ := by
  have hc : t₁.const = t₂.const := by
    have h0 := h 0; simpa [LinTerm.eval_def] using h0
  have hcoeff : ∀ i : Fin n, t₁.coeff i = t₂.coeff i := fun i ↦ by
    have hi := h (fun j : Fin n ↦ if j = i then 1 else 0)
    simp only [LinTerm.eval_def, hc] at hi
    have hsum : ∀ (f : Fin n → ℤ),
        ∑ j : Fin n, f j * (((if j = i then (1 : ℕ) else 0 : ℕ) : ℤ)) = f i := fun f ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
      simp
    rw [hsum t₁.coeff, hsum t₂.coeff] at hi
    linarith
  apply linTerm_eq_of_eval_eq
  intro v
  simp only [LinTerm.eval_def, hc]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

/-- Zero expression transports to `LinTerm.zero`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_zero :
    intAffExprToLinTerm (0 : IntAffExpr n) = LinTerm.zero := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Constant expression transports to `LinTerm.constTerm`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_constExpr (c : ℤ) :
    intAffExprToLinTerm (IntAffExpr.constExpr c : IntAffExpr n) = LinTerm.constTerm c := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Coordinate variable expression transports to `LinTerm.var`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_var (i : Fin n) :
    intAffExprToLinTerm (IntAffExpr.var i) = LinTerm.var i := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Addition transports to `LinTerm.add`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_add (e₁ e₂ : IntAffExpr n) :
    intAffExprToLinTerm (e₁ + e₂) =
      (intAffExprToLinTerm e₁).add (intAffExprToLinTerm e₂) := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Negation transports to `LinTerm.neg`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_neg (e : IntAffExpr n) :
    intAffExprToLinTerm (-e) = (intAffExprToLinTerm e).neg := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Subtraction transports to `LinTerm.sub`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_sub (e₁ e₂ : IntAffExpr n) :
    intAffExprToLinTerm (e₁ - e₂) =
      (intAffExprToLinTerm e₁).sub (intAffExprToLinTerm e₂) := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Integer scalar multiplication transports to `LinTerm.smul`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_smul (k : ℤ) (e : IntAffExpr n) :
    intAffExprToLinTerm (k • e) = (intAffExprToLinTerm e).smul k := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Dropping the last coordinate transports `IntAffExpr.dropLast` to `LinTerm.init`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_dropLast (e : IntAffExpr (n + 1)) :
    intAffExprToLinTerm e.dropLast = (intAffExprToLinTerm e).init := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]
  intro v
  have h0 := IntAffExpr.eval_snoc e v 0
  have h1 := LinTerm.eval_snoc (intAffExprToLinTerm e) v 0
  simp only [mul_zero, add_zero, eval_intAffExprToLinTerm] at h0 h1
  linarith

/-- Last-variable coefficient commutes with `intAffExprToLinTerm`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_lastCoeff (e : IntAffExpr (n + 1)) :
    (intAffExprToLinTerm e).lastCoeff = e.lastCoeff := by
  have h0 := IntAffExpr.eval_snoc e 0 0
  have h1 := LinTerm.eval_snoc (intAffExprToLinTerm e) 0 0
  have h2 := IntAffExpr.eval_snoc e 0 1
  have h3 := LinTerm.eval_snoc (intAffExprToLinTerm e) 0 1
  simp only [eval_intAffExprToLinTerm] at h1 h3
  linarith

/-- Last-variable substitution commutes with `intAffExprToLinTerm`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_substLast (e : IntAffExpr (n + 1)) (s : IntAffExpr n) :
    intAffExprToLinTerm (e.substLast s) =
      (intAffExprToLinTerm e).substLast (intAffExprToLinTerm s) := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]
  intro v
  simp [← intAffExprToLinTerm_dropLast]

/-- Inverse transport of `LinTerm.zero`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_zero :
    linTermToIntAffExpr (LinTerm.zero : LinTerm n) = 0 := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.constTerm`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_constTerm (c : ℤ) :
    linTermToIntAffExpr (LinTerm.constTerm c : LinTerm n) = IntAffExpr.constExpr c := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.var`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_var (i : Fin n) :
    linTermToIntAffExpr (LinTerm.var i) = IntAffExpr.var i := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.add`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_add (t₁ t₂ : LinTerm n) :
    linTermToIntAffExpr (t₁.add t₂) = linTermToIntAffExpr t₁ + linTermToIntAffExpr t₂ := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.neg`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_neg (t : LinTerm n) :
    linTermToIntAffExpr t.neg = -linTermToIntAffExpr t := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.sub`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_sub (t₁ t₂ : LinTerm n) :
    linTermToIntAffExpr (t₁.sub t₂) = linTermToIntAffExpr t₁ - linTermToIntAffExpr t₂ := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.smul`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_smul (k : ℤ) (t : LinTerm n) :
    linTermToIntAffExpr (t.smul k) = k • linTermToIntAffExpr t := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.addConst`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_addConst (c : ℤ) (t : LinTerm n) :
    linTermToIntAffExpr (t.addConst c) = linTermToIntAffExpr t + IntAffExpr.constExpr c := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Inverse transport of `LinTerm.init`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_init (t : LinTerm (n + 1)) :
    linTermToIntAffExpr t.init = (linTermToIntAffExpr t).dropLast := by
  apply intAffExprToLinTerm_injective
  rw [intAffExprToLinTerm_linTermToIntAffExpr, intAffExprToLinTerm_dropLast,
    intAffExprToLinTerm_linTermToIntAffExpr]

/-- Inverse transport of `LinTerm.lastCoeff`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_lastCoeff (t : LinTerm (n + 1)) :
    (linTermToIntAffExpr t).lastCoeff = t.lastCoeff := by
  rw [← intAffExprToLinTerm_lastCoeff (linTermToIntAffExpr t),
    intAffExprToLinTerm_linTermToIntAffExpr]

/-- Inverse transport of `LinTerm.substLast`. -/
@[simp, grind =]
theorem linTermToIntAffExpr_substLast (t : LinTerm (n + 1)) (s : LinTerm n) :
    linTermToIntAffExpr (t.substLast s) =
      (linTermToIntAffExpr t).substLast (linTermToIntAffExpr s) := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Translation from `Language.presburger` terms into `LinTerm` matches
`orderedPresburgerTermToLinTerm` along `presburgerToOrderedPresburgerLHom`. -/
@[simp, grind =]
theorem intAffExprToLinTerm_ofPresburgerTerm_eq_orderedPresburgerTermToLinTerm
    (t : Language.presburger.Term (Empty ⊕ Fin n)) :
    intAffExprToLinTerm (IntPresFormula.ofPresburgerTerm t) =
      orderedPresburgerTermToLinTerm (Language.presburgerToOrderedPresburgerLHom.onTerm t) := by
  apply linTerm_eq_of_nat_eval_eq
  intro xs
  rw [eval_intAffExprToLinTerm, eval_orderedPresburgerTermToLinTerm]
  have h1 := IntPresFormula.eval_ofPresburgerTerm t xs
  have h2 := LHom.realize_onTerm (M := ℕ) Language.presburgerToOrderedPresburgerLHom t
    (Sum.elim Empty.elim xs)
  have heq : (Nat.cast ∘ xs : Fin n → ℤ) = fun i ↦ (xs i : ℤ) := rfl
  rw [heq] at h1
  rw [h1, h2]
  congr 2
  ext (a | i)
  · exact Empty.elim a
  · rfl

end ExprEquiv

section SubstAndFormulas

variable {m n : ℕ}

/-- Simultaneous substitution of a family `f : Fin m → LinTerm n` into `t : LinTerm m`. -/
def linTermSubst (t : LinTerm m) (f : Fin m → LinTerm n) : LinTerm n where
  const := t.const + ∑ i : Fin m, t.coeff i * (f i).const
  coeff j := ∑ i : Fin m, t.coeff i * (f i).coeff j

/-- Definitional unfolding of `linTermSubst`. -/
theorem linTermSubst_def (t : LinTerm m) (f : Fin m → LinTerm n) :
    linTermSubst t f =
      ⟨t.const + ∑ i : Fin m, t.coeff i * (f i).const,
        fun j ↦ ∑ i : Fin m, t.coeff i * (f i).coeff j⟩ := by rfl

/-- Evaluation law for simultaneous substitution `linTermSubst`. -/
@[simp, grind =]
theorem eval_linTermSubst (t : LinTerm m) (f : Fin m → LinTerm n) (v : Fin n → ℤ) :
    (linTermSubst t f).eval v = t.eval (fun i ↦ (f i).eval v) := by
  simp only [LinTerm.eval_def, linTermSubst_def, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Simultaneous substitution commutes with `intAffExprToLinTerm`. -/
@[simp, grind =]
theorem linTerm_subst_matches_intAffExpr_subst (e : IntAffExpr m) (f : Fin m → IntAffExpr n) :
    intAffExprToLinTerm (e.subst f) =
      linTermSubst (intAffExprToLinTerm e) (fun i ↦ intAffExprToLinTerm (f i)) := by
  rw [← intAffExpr_equiv_linTerm_evalEq_simp]; intro v; simp

/-- Simultaneous substitution commutes with `linTermToIntAffExpr`. -/
@[simp, grind =]
theorem intAffExpr_subst_matches_linTerm_subst (t : LinTerm m) (f : Fin m → LinTerm n) :
    linTermToIntAffExpr (linTermSubst t f) =
      (linTermToIntAffExpr t).subst (fun i ↦ linTermToIntAffExpr (f i)) := by
  apply intAffExprToLinTerm_injective; apply linTerm_eq_of_eval_eq; intro v; simp

/-- Substituting into `LinTerm.constTerm` leaves it invariant. -/
@[simp, grind =]
theorem linTermSubst_constTerm (c : ℤ) (f : Fin m → LinTerm n) :
    linTermSubst (LinTerm.constTerm c) f = LinTerm.constTerm c := by
  apply linTerm_eq_of_eval_eq; intro v; simp

/-- Substituting into `LinTerm.var i` selects `f i`. -/
@[simp, grind =]
theorem linTermSubst_var (i : Fin m) (f : Fin m → LinTerm n) :
    linTermSubst (LinTerm.var i) f = f i := by
  apply linTerm_eq_of_eval_eq; intro v; simp

/-- `linTermSubst` commutes with `LinTerm.smul`. -/
@[simp, grind =]
theorem linTermSubst_smul (k : ℤ) (t : LinTerm m) (f : Fin m → LinTerm n) :
    linTermSubst (t.smul k) f = (linTermSubst t f).smul k := by
  apply linTerm_eq_of_eval_eq; intro v; simp

/-- `linTermSubst` commutes with `LinTerm.add`. -/
@[simp, grind =]
theorem linTermSubst_add (t₁ t₂ : LinTerm m) (f : Fin m → LinTerm n) :
    linTermSubst (t₁.add t₂) f = (linTermSubst t₁ f).add (linTermSubst t₂ f) := by
  apply linTerm_eq_of_eval_eq; intro v; simp

/-- Substituting `Fin.snoc LinTerm.var s` via `linTermSubst` equals `LinTerm.substLast t s`. -/
theorem linTermSubst_snoc_var_eq_substLast (t : LinTerm (n + 1)) (s : LinTerm n) :
    linTermSubst t (Fin.snoc LinTerm.var s) = t.substLast s := by
  apply linTerm_eq_of_eval_eq
  intro v
  simp only [eval_linTermSubst, LinTerm.eval_substLast]
  have hfun : (fun i : Fin (n + 1) ↦
      LinTerm.eval ((Fin.snoc (α := fun _ ↦ LinTerm n) LinTerm.var s) i) v) =
      Fin.snoc v (s.eval v) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  exact congrArg t.eval hfun

/-- Translates a `LinIneq n` into an `IntAffAtom n`. -/
def linIneqToIntAffAtom (c : LinIneq n) : IntAffAtom n :=
  .nonneg (IntAffExpr.constExpr c.rhs - ⟨0, c.coeff⟩)

/-- Definitional unfolding of `linIneqToIntAffAtom`. -/
theorem linIneqToIntAffAtom_def (c : LinIneq n) :
    linIneqToIntAffAtom c =
      IntAffAtom.nonneg (IntAffExpr.constExpr c.rhs - ⟨0, c.coeff⟩) := by rfl

/-- Evaluation equivalence between `linIneqToIntAffAtom c` and `c.holdsInt`. -/
@[simp, grind =]
theorem eval_linIneqToIntAffAtom (c : LinIneq n) (v : Fin n → ℤ) :
    (linIneqToIntAffAtom c).eval v ↔ c.holdsInt v := by
  rw [linIneqToIntAffAtom_def, IntAffAtom.eval_nonneg, IntAffExpr.eval_sub,
    IntAffExpr.eval_constExpr, IntAffExpr.eval_def, LinIneq.holdsInt_iff]
  dsimp only
  omega

/-- Translates an `IntAffAtom n` into a quantifier-free `CooperFormula n`. -/
def intAffAtomToCooper : IntAffAtom n → CooperFormula n
  | .nonneg e => .lt ((intAffExprToLinTerm e).neg.addConst (-1))
  | .dvd d _ e => .dvd d.toNat (intAffExprToLinTerm e)

/-- Definitional unfolding of `intAffAtomToCooper` on `nonneg`. -/
theorem intAffAtomToCooper_nonneg (e : IntAffExpr n) :
    intAffAtomToCooper (.nonneg e) = .lt ((intAffExprToLinTerm e).neg.addConst (-1)) := by rfl

/-- Definitional unfolding of `intAffAtomToCooper` on `dvd`. -/
theorem intAffAtomToCooper_dvd (d : ℤ) (hd : 0 < d) (e : IntAffExpr n) :
    intAffAtomToCooper (.dvd d hd e) = .dvd d.toNat (intAffExprToLinTerm e) := by rfl

/-- Semantic preservation of `intAffAtomToCooper` over `ℤ^n`. -/
@[simp, grind =]
theorem eval_intAffAtomToCooper (a : IntAffAtom n) (v : Fin n → ℤ) :
    (intAffAtomToCooper a).eval v ↔ a.eval v := by
  cases a with
  | nonneg e =>
    simp only [intAffAtomToCooper_nonneg, CooperFormula.eval_lt, LinTerm.eval_addConst,
      LinTerm.eval_neg, eval_intAffExprToLinTerm, IntAffAtom.eval_nonneg]
    omega
  | dvd d hd e =>
    simp only [intAffAtomToCooper_dvd, CooperFormula.eval_dvd, eval_intAffExprToLinTerm,
      IntAffAtom.eval_dvd, Int.toNat_of_nonneg hd.le]

/-- Translates a quantifier-free NNF formula `IntQFFormula n` into `CooperFormula n`. -/
def intQFFormulaToCooper : IntQFFormula n → CooperFormula n
  | .top => .tt
  | .bot => .ff
  | .atom a => intAffAtomToCooper a
  | .and φ ψ => .and (intQFFormulaToCooper φ) (intQFFormulaToCooper ψ)
  | .or φ ψ => .or (intQFFormulaToCooper φ) (intQFFormulaToCooper ψ)

/-- Definitional equation for `intQFFormulaToCooper` on `top`. -/
@[simp] theorem intQFFormulaToCooper_top :
    (intQFFormulaToCooper (.top : IntQFFormula n)) = .tt := by rfl

/-- Definitional equation for `intQFFormulaToCooper` on `bot`. -/
@[simp] theorem intQFFormulaToCooper_bot :
    (intQFFormulaToCooper (.bot : IntQFFormula n)) = .ff := by rfl

/-- Definitional equation for `intQFFormulaToCooper` on `atom`. -/
@[simp] theorem intQFFormulaToCooper_atom (a : IntAffAtom n) :
    intQFFormulaToCooper (.atom a) = intAffAtomToCooper a := by rfl

/-- Definitional equation for `intQFFormulaToCooper` on `and`. -/
@[simp] theorem intQFFormulaToCooper_and (φ ψ : IntQFFormula n) :
    intQFFormulaToCooper (.and φ ψ) =
      .and (intQFFormulaToCooper φ) (intQFFormulaToCooper ψ) := by rfl

/-- Definitional equation for `intQFFormulaToCooper` on `or`. -/
@[simp] theorem intQFFormulaToCooper_or (φ ψ : IntQFFormula n) :
    intQFFormulaToCooper (.or φ ψ) =
      .or (intQFFormulaToCooper φ) (intQFFormulaToCooper ψ) := by rfl

/-- `intQFFormulaToCooper` preserves evaluation identically on all `v : Fin n → ℤ`. -/
@[simp, grind =]
theorem eval_intQFFormulaToCooper (φ : IntQFFormula n) (v : Fin n → ℤ) :
    (intQFFormulaToCooper φ).eval v ↔ φ.eval v := by
  induction φ with
  | top | bot | atom => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Translates any `CooperFormula n` into an `IntQFFormula n`, encoding `0 ∣ t` as
`0 ≤ t ∧ 0 ≤ -t`. -/
def cooperFormulaToIntQF : CooperFormula n → IntQFFormula n
  | .tt => .top
  | .ff => .bot
  | .lt t => .atom (.nonneg (-linTermToIntAffExpr t - IntAffExpr.constExpr 1))
  | .dvd m t =>
    if hm : 0 < m then
      .atom (.dvd (m : ℤ) (Int.natCast_pos.mpr hm) (linTermToIntAffExpr t))
    else
      let e := linTermToIntAffExpr t
      .and (.atom (.nonneg e)) (.atom (.nonneg (-e)))
  | .and φ ψ => .and (cooperFormulaToIntQF φ) (cooperFormulaToIntQF ψ)
  | .or φ ψ => .or (cooperFormulaToIntQF φ) (cooperFormulaToIntQF ψ)
  | .not φ => (cooperFormulaToIntQF φ).not

/-- Definitional equation for `cooperFormulaToIntQF` on `tt`. -/
@[simp] theorem cooperFormulaToIntQF_tt :
    (cooperFormulaToIntQF (.tt : CooperFormula n)) = .top := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on `ff`. -/
@[simp] theorem cooperFormulaToIntQF_ff :
    (cooperFormulaToIntQF (.ff : CooperFormula n)) = .bot := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on `lt`. -/
@[simp] theorem cooperFormulaToIntQF_lt (t : LinTerm n) :
    cooperFormulaToIntQF (.lt t) =
      .atom (.nonneg (-linTermToIntAffExpr t - IntAffExpr.constExpr 1)) := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on positive-modulus `dvd`. -/
@[simp] theorem cooperFormulaToIntQF_dvd_pos {m : ℕ} (hm : 0 < m) (t : LinTerm n) :
    cooperFormulaToIntQF (.dvd m t) =
      .atom (.dvd (m : ℤ) (Int.natCast_pos.mpr hm) (linTermToIntAffExpr t)) := by
  simp [cooperFormulaToIntQF, hm]

/-- Definitional equation for `cooperFormulaToIntQF` on zero-modulus `dvd`. -/
@[simp] theorem cooperFormulaToIntQF_dvd_zero (t : LinTerm n) :
    cooperFormulaToIntQF (.dvd 0 t) =
      .and (.atom (.nonneg (linTermToIntAffExpr t)))
        (.atom (.nonneg (-linTermToIntAffExpr t))) := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on `and`. -/
@[simp] theorem cooperFormulaToIntQF_and (φ ψ : CooperFormula n) :
    cooperFormulaToIntQF (.and φ ψ) =
      .and (cooperFormulaToIntQF φ) (cooperFormulaToIntQF ψ) := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on `or`. -/
@[simp] theorem cooperFormulaToIntQF_or (φ ψ : CooperFormula n) :
    cooperFormulaToIntQF (.or φ ψ) =
      .or (cooperFormulaToIntQF φ) (cooperFormulaToIntQF ψ) := by rfl

/-- Definitional equation for `cooperFormulaToIntQF` on `not`. -/
@[simp] theorem cooperFormulaToIntQF_not (φ : CooperFormula n) :
    cooperFormulaToIntQF (.not φ) = (cooperFormulaToIntQF φ).not := by rfl

/-- `cooperFormulaToIntQF` preserves evaluation identically on all `v : Fin n → ℤ`. -/
@[simp, grind =]
theorem eval_cooperFormulaToIntQF (φ : CooperFormula n) (v : Fin n → ℤ) :
    (cooperFormulaToIntQF φ).eval v ↔ φ.eval v := by
  induction φ with
  | tt => simp
  | ff => simp
  | lt t =>
    simp only [cooperFormulaToIntQF_lt, IntQFFormula.eval_atom, IntAffAtom.eval_nonneg,
      IntAffExpr.eval_sub, IntAffExpr.eval_neg, eval_linTermToIntAffExpr,
      IntAffExpr.eval_constExpr, CooperFormula.eval_lt]
    omega
  | dvd m t =>
    by_cases hm : 0 < m
    · simp [hm]
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      simp only [cooperFormulaToIntQF_dvd_zero, IntQFFormula.eval_and, IntQFFormula.eval_atom,
        IntAffAtom.eval_nonneg, eval_linTermToIntAffExpr, IntAffExpr.eval_neg,
        CooperFormula.eval_dvd, Nat.cast_zero, zero_dvd_iff]
      omega
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | not φ ih => simp [ih]

/-- Quantifier-elimination agreement: eliminating `∃ z : ℤ` via `elimExistsZ` matches
`IntQFFormula.elimLast` after translating via `cooperFormulaToIntQF`. -/
theorem eval_cooper_elimExistsZ_iff_intQF_elimLast (φ : CooperFormula (n + 1)) (v : Fin n → ℤ) :
    (elimExistsZ φ).eval v ↔ (cooperFormulaToIntQF φ).elimLast.eval v := by
  rw [eval_elimExistsZ, IntQFFormula.eval_elimLast]
  exact exists_congr fun z ↦ (eval_cooperFormulaToIntQF φ (Fin.snoc v z)).symm

/-- Scaling transport on `IntQFFormula.scaleVar` evaluated at `L * z`. -/
theorem eval_scaleVar_mul_last_iff {L : ℤ} (hL : 0 < L) (φ : IntQFFormula (n + 1))
    (hdvd : ∀ c ∈ φ.lastCoeffs, c ≠ 0 → (c : ℤ) ∣ L) (xs : Fin n → ℤ) (z : ℤ) :
    (φ.scaleVar L hL).eval (Fin.snoc xs (L * z)) ↔ φ.eval (Fin.snoc xs z) := by
  rw [IntQFFormula.eval_scaleVar, IntQFFormula.scaleFormula_eval hL hdvd]
  exact and_iff_right (dvd_mul_right L z)

/-- Distinct constant terms separate semantic evaluation of `IntAffExpr` and `LinTerm`. -/
theorem exists_intAffExpr_ne_linTerm :
    ∃ (e : IntAffExpr 1) (t : LinTerm 1), ¬ (∀ v : Fin 1 → ℤ, e.eval v = t.eval v) := by
  refine ⟨IntAffExpr.constExpr 0, LinTerm.constTerm 1, fun h ↦ ?_⟩
  have h0 := h 0
  simp only [IntAffExpr.eval_constExpr, LinTerm.eval_constTerm] at h0
  omega

end SubstAndFormulas

end PaperLib.ModelTheory.QuantifierElimination

end
