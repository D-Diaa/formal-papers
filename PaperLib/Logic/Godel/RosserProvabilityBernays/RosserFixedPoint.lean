/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.ProvabilityCompleteness
public import PaperLib.ModelTheory.Arithmetic.OmegaConsistency

import Aesop
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.Conv
import TauCeti.ModelTheory.Semantics

/-!
# De Jongh–Sambin Fixed-Point Theorem, Hilbert–Bernays–Löb Provability, and Rosser's Trick

This module develops three foundational theorems in provability logic and first-order arithmetic,
proved strictly under standard Lean axioms without `sorry` or external axiomatic pillars:

1. **De Jongh–Sambin Explicit Modal Fixed-Point Theorem** in `UnimodalFormula.DerivesGL`, including
   $\boxdot$-congruence, modalized $\Box$-congruence, uniqueness via `DerivesGL.loeb_rule`,
   Sambin's single-box reduction, the full inductive construction over `boxWeight` via `Option P`,
   Gödel and Henkin specializations, and semantic characterization on finite irreflexive transitive
   trees.
2. **Abstract Hilbert–Bernays–Löb Provability** over an arbitrary first-order language
   `L : Language.{u, v}`, deriving formalized Löb's theorem, Löb's rule, abstract second
   incompleteness, and arithmetical soundness of `UnimodalFormula.DerivesGL ∅`, together with a
   concrete instantiation on any `ArithTheoryPresentation` extending `peanoTheory`.
3. **Rosser's Witness-Comparison Trick and Consistency-Only Incompleteness**, abstracting bounded
   proof/refutation witness predicates to derive semantic independence from syntactic consistency
   alone, then instantiating them concretely via ordered $\Delta_0$-predicates on extensions of
   `peanoTheory` (including the non-$\omega$-consistent theory `PA + ¬Con(PA)`).

## Main definitions

* `PaperLib.Logic.EliasHajekSambin.IsModalizedIn`,
  `PaperLib.Logic.EliasHajekSambin.substVar`, `PaperLib.Logic.EliasHajekSambin.substMap`,
  `PaperLib.Logic.EliasHajekSambin.boxWeight`,
  `PaperLib.Logic.EliasHajekSambin.fixedPointFormula`: modalized variable occurrences, substitution,
  box-weight complexity, and explicit de Jongh–Sambin fixed-point formulas.
* `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability`,
  `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability.realizeModal`,
  `PaperLib.Logic.EliasHajekSambin.arithProvability`,
  `PaperLib.Logic.EliasHajekSambin.peanoHilbertBernaysProvability`: abstract HBL provability
  systems, modal realizations, and concrete arithmetical instances.
* `PaperLib.Logic.EliasHajekSambin.RosserProvability`,
  `PaperLib.Logic.EliasHajekSambin.posPrfDelta0`,
  `PaperLib.Logic.EliasHajekSambin.negProvFormula`,
  `PaperLib.Logic.EliasHajekSambin.negPrfDelta0`,
  `PaperLib.Logic.EliasHajekSambin.rosserProvFormula`,
  `PaperLib.Logic.EliasHajekSambin.arithRosserProvability`: abstract Rosser witness-comparison
  systems and their concrete $\Delta_0$-arithmetization in extensions of `peanoTheory`.

## Main results

* `PaperLib.Logic.EliasHajekSambin.derivesGL_boxdot_iff_substVar`,
  `PaperLib.Logic.EliasHajekSambin.derivesGL_box_iff_substVar_of_isModalizedIn`,
  `PaperLib.Logic.EliasHajekSambin.derivesGL_unique_fixedPoint_of_isModalizedIn`,
  `PaperLib.Logic.EliasHajekSambin.sambin_singleBox_fixedPoint`,
  `PaperLib.Logic.EliasHajekSambin.deJonghSambin_modalizedUniqueFixedPoint`,
  `PaperLib.Logic.EliasHajekSambin.fixedPointFormula_neg_box_iff`,
  `PaperLib.Logic.EliasHajekSambin.fixedPointFormula_box_iff`,
  `PaperLib.Logic.EliasHajekSambin.fixedPointFormula_iff_forall_finite_trans_irrefl_tree`:
  explicit modal fixed-point theorem, uniqueness, specializations, and finite-tree characterization.
* `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability.formalized_loeb`,
  `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability.loeb_rule`,
  `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability.godel2`,
  `PaperLib.Logic.EliasHajekSambin.HilbertBernaysProvability.arithmetical_soundness_GL`,
  `PaperLib.Logic.EliasHajekSambin.peanoHilbertBernaysProvability_consistent`:
  formalized Löb, abstract second incompleteness, arithmetical soundness of $\mathbf{GL}$, and
  consistency of the Peano instance.
* `PaperLib.Logic.EliasHajekSambin.RosserProvability.exists_semanticallyIndependent`,
  `PaperLib.Logic.EliasHajekSambin.rosserSentence_independent_consistentOnly`,
  `PaperLib.Logic.EliasHajekSambin.peano_not_conSentence_rosser_independent`:
  abstract and concrete Rosser first incompleteness without $\omega$-consistency.

## References

* G. Boolos, *The Logic of Provability*, Cambridge University Press (1984),
  `doi:10.1017/cbo9780511625183`.
* C. Smoryński, *Self-Reference and Modal Logic*, Universitext, Springer (1985),
  `doi:10.1007/978-1-4613-8601-8`.
* P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer (1993), `doi:10.1007/978-3-662-22156-3`.
* R. Magari, *The fixed-point theorem for diagonalizable algebras*, Studia Logica (1975),
  `doi:10.1007/bf02125226`.
* C. Bernardi, *The uniqueness of the fixed-point in every diagonalizable algebra*, Studia Logica
  (1976), `doi:10.1007/bf02123401`.
* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics
  (1976), `doi:10.1007/bf02757006`.
* M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic (1955),
  `doi:10.2307/2266895`.
* J. B. Rosser, *Extensions of some theorems of Gödel and Church*, Journal of Symbolic Logic
  (1936), `doi:10.2307/2269028`.
-/

public section

namespace PaperLib.Logic.EliasHajekSambin

universe u v

open _root_.FirstOrder _root_.FirstOrder.Language FirstOrder.Arithmetic
open PaperLib.FirstOrder.Language.Theory (IsSyntacticallyConsistent hilbertProves_iff_models)

/-! ### 1. De Jongh–Sambin Explicit Modal Fixed-Point Theorem in `GL` -/

section DeJonghSambin

open UnimodalFormula

/-- A unimodal formula `A` is *modalized* in propositional variable `p` if `p` does not occur
outside the scope of any `box` modality. -/
def IsModalizedIn {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P) : Prop :=
  p ∉ A.unboxedVars

theorem isModalizedIn_def {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P) :
    IsModalizedIn p A = (p ∉ A.unboxedVars) := by rfl

theorem isModalizedIn_iff {P : Type*} [DecidableEq P] {p : P} {A : UnimodalFormula P} :
    IsModalizedIn p A ↔ p ∉ A.unboxedVars := Iff.rfl

@[simp] theorem isModalizedIn_var {P : Type*} [DecidableEq P] (p q : P) :
    IsModalizedIn p (.var q) ↔ p ≠ q := by simp [isModalizedIn_iff]

@[simp] theorem isModalizedIn_imp {P : Type*} [DecidableEq P] (p : P) (φ ψ : UnimodalFormula P) :
    IsModalizedIn p (φ.imp ψ) ↔ IsModalizedIn p φ ∧ IsModalizedIn p ψ := by
  simp [isModalizedIn_iff, Finset.mem_union, not_or]

@[simp] theorem isModalizedIn_box {P : Type*} [DecidableEq P] (p : P) (φ : UnimodalFormula P) :
    IsModalizedIn p (UnimodalFormula.box φ) := by simp [isModalizedIn_iff]

@[simp] theorem isModalizedIn_neg {P : Type*} [DecidableEq P] (p : P) (φ : UnimodalFormula P) :
    IsModalizedIn p φ.neg ↔ IsModalizedIn p φ := by simp [isModalizedIn_iff]

/-- Substitution of a single propositional variable `p` in `A` by the unimodal formula `X`. -/
def substVar {P : Type*} [DecidableEq P] (A : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) : UnimodalFormula P :=
  A.subst (fun q ↦ if q = p then X else .var q)

theorem substVar_def {P : Type*} [DecidableEq P] (A : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) :
    substVar A p X = A.subst (fun q ↦ if q = p then X else .var q) := by rfl

@[simp] theorem substVar_var_self {P : Type*} [DecidableEq P] (p : P) (X : UnimodalFormula P) :
    substVar (.var p) p X = X := by simp [substVar]

@[simp] theorem substVar_var_of_ne {P : Type*} [DecidableEq P] {p q : P} (h : q ≠ p)
    (X : UnimodalFormula P) : substVar (.var q) p X = .var q := by simp [substVar, h]

@[simp] theorem substVar_imp {P : Type*} [DecidableEq P] (φ ψ : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) :
    substVar (φ.imp ψ) p X = (substVar φ p X).imp (substVar ψ p X) := by rfl

@[simp] theorem substVar_box {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) :
    substVar (UnimodalFormula.box φ) p X = UnimodalFormula.box (substVar φ p X) := by rfl

@[simp] theorem substVar_neg {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) : substVar φ.neg p X = (substVar φ p X).neg := by rfl

@[simp] theorem substVar_self {P : Type*} [DecidableEq P] (A : UnimodalFormula P) (p : P) :
    substVar A p (.var p) = A := by
  have h : (fun q : P ↦ if q = p then (.var p : UnimodalFormula P) else .var q) = .var := by
    funext q; split_ifs with hq <;> simp [hq]
  rw [substVar, h, UnimodalFormula.subst_var_id]

theorem substVar_eq_self_of_notMem_vars {P : Type*} [DecidableEq P] {A : UnimodalFormula P}
    {p : P} (hp : p ∉ A.vars) (X : UnimodalFormula P) : substVar A p X = A := by
  induction A with
  | var q => simp [show q ≠ p from fun h ↦ hp (by simp [h])]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [vars_imp, Finset.mem_union, not_or] at hp; simp [ih₁ hp.1, ih₂ hp.2]
  | box φ ih => simp [ih (by simpa using hp)]

theorem vars_substVar_subset {P : Type*} [DecidableEq P] (A : UnimodalFormula P) (p : P)
    (X : UnimodalFormula P) : (substVar A p X).vars ⊆ A.vars.erase p ∪ X.vars := by
  induction A with
  | var q => by_cases hq : q = p <;> simp [hq, Finset.mem_erase]
  | bot => simp [substVar]
  | imp φ ψ ih₁ ih₂ =>
    intro x hx; simp only [substVar_imp, vars_imp, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases Finset.mem_union.mp (ih₁ hx) with h | h
      · exact Or.inl (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp h).1, Finset.mem_union_left _ (Finset.mem_erase.mp h).2⟩)
      · exact Or.inr h
    · rcases Finset.mem_union.mp (ih₂ hx) with h | h
      · exact Or.inl (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp h).1, Finset.mem_union_right _ (Finset.mem_erase.mp h).2⟩)
      · exact Or.inr h
  | box φ ih => simpa [substVar_box, vars_box] using ih

/-- Cross-type simultaneous substitution along `σ : P → UnimodalFormula Q`. -/
def substMap {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q) :
    UnimodalFormula P → UnimodalFormula Q
  | .var p => σ p
  | .bot => .bot
  | .imp φ ψ => .imp (substMap σ φ) (substMap σ ψ)
  | .box φ => UnimodalFormula.box (substMap σ φ)

theorem substMap_def {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q)
    (φ : UnimodalFormula P) :
    substMap σ φ = UnimodalFormula.casesOn φ σ .bot
      (fun ψ χ ↦ .imp (substMap σ ψ) (substMap σ χ))
      (fun ψ ↦ UnimodalFormula.box (substMap σ ψ)) := by cases φ <;> rfl

@[simp] theorem substMap_var {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q) (p : P) :
    substMap σ (.var p) = σ p := by rfl

@[simp] theorem substMap_bot {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q) :
    substMap σ (.bot : UnimodalFormula P) = .bot := by rfl

@[simp] theorem substMap_imp {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q)
    (φ ψ : UnimodalFormula P) :
    substMap σ (φ.imp ψ) = (substMap σ φ).imp (substMap σ ψ) := by rfl

@[simp] theorem substMap_box {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q)
    (φ : UnimodalFormula P) :
    substMap σ (UnimodalFormula.box φ) = UnimodalFormula.box (substMap σ φ) := by rfl

@[simp] theorem substMap_iff {P : Type*} {Q : Type*} (σ : P → UnimodalFormula Q)
    (φ ψ : UnimodalFormula P) :
    substMap σ (φ.iff ψ) = (substMap σ φ).iff (substMap σ ψ) := by
  rw [UnimodalFormula.iff_def, UnimodalFormula.iff_def, and_def, and_def]; simp [neg_def]

@[simp] theorem substMap_var_id {P : Type*} (φ : UnimodalFormula P) : substMap .var φ = φ := by
  induction φ <;> simp [*]

theorem substMap_eq_subst {P : Type*} (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    substMap σ φ = φ.subst σ := by induction φ <;> simp [*]

theorem substMap_comp {P Q R : Type*} (τ : Q → UnimodalFormula R) (σ : P → UnimodalFormula Q)
    (φ : UnimodalFormula P) :
    substMap τ (substMap σ φ) = substMap (fun p ↦ substMap τ (σ p)) φ := by
  induction φ <;> simp [*]

theorem substMap_congr {P Q : Type*} [DecidableEq P] {σ τ : P → UnimodalFormula Q}
    {φ : UnimodalFormula P} (h : ∀ p ∈ φ.vars, σ p = τ p) :
    substMap σ φ = substMap τ φ := by
  induction φ with
  | var p => exact h p (by simp)
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [vars_imp, Finset.mem_union] at h
    simp [ih₁ fun p hp ↦ h p (Or.inl hp), ih₂ fun p hp ↦ h p (Or.inr hp)]
  | box φ ih => simp [ih (by simpa using h)]

theorem mem_vars_substMap {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (σ : P → UnimodalFormula Q) (φ : UnimodalFormula P) {q : Q}
    (hq : q ∈ (substMap σ φ).vars) : ∃ p ∈ φ.vars, q ∈ (σ p).vars := by
  induction φ with
  | var p => exact ⟨p, by simp, hq⟩
  | bot => simp at hq
  | imp φ ψ ih₁ ih₂ =>
    simp only [substMap_imp, vars_imp, Finset.mem_union] at hq
    rcases hq with hq | hq
    · obtain ⟨p, hp, hqp⟩ := ih₁ hq; exact ⟨p, Finset.mem_union_left _ hp, hqp⟩
    · obtain ⟨p, hp, hqp⟩ := ih₂ hq; exact ⟨p, Finset.mem_union_right _ hp, hqp⟩
  | box φ ih => simpa [substMap_box, vars_box] using ih hq

private lemma mem_vars_substMap_var_iff {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (f : P → Q) (φ : UnimodalFormula P) (q : Q) :
    q ∈ (substMap (fun r ↦ .var (f r)) φ).vars ↔ ∃ p ∈ φ.vars, f p = q := by
  induction φ with
  | var p => simp [eq_comm]
  | bot => simp
  | imp φ ψ ih₁ ih₂ => simp only [substMap_imp, vars_imp, Finset.mem_union, ih₁, ih₂]; aesop
  | box φ ih => simpa using ih

private lemma mem_unboxedVars_substMap_var_iff {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (f : P → Q) (φ : UnimodalFormula P) (q : Q) :
    q ∈ (substMap (fun r ↦ .var (f r)) φ).unboxedVars ↔ ∃ p ∈ φ.unboxedVars, f p = q := by
  induction φ with
  | var p => simp [eq_comm]
  | bot => simp
  | imp φ ψ ih₁ ih₂ =>
    simp only [substMap_imp, unboxedVars_imp, Finset.mem_union, ih₁, ih₂]; aesop
  | box _ => simp

private lemma isModalizedIn_substMap_var {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    {f : P → Q} (hf : Function.Injective f) {p : P} {φ : UnimodalFormula P}
    (hmod : IsModalizedIn p φ) :
    IsModalizedIn (f p) (substMap (fun r ↦ .var (f r)) φ) := by
  rw [isModalizedIn_iff, mem_unboxedVars_substMap_var_iff]
  rintro ⟨r, hr, hfr⟩
  exact hmod (hf hfr ▸ hr)

/-- Number of boxed subformulas of `φ` containing propositional variable `p`. -/
def boxWeight {P : Type*} [DecidableEq P] (p : P) : UnimodalFormula P → ℕ
  | .var _ => 0
  | .bot => 0
  | .imp φ ψ => boxWeight p φ + boxWeight p ψ
  | .box φ => (if p ∈ φ.vars then 1 else 0) + boxWeight p φ

/-- Definitional equation unfolding `boxWeight`. -/
theorem boxWeight_def {P : Type*} [DecidableEq P] (p : P) (φ : UnimodalFormula P) :
    boxWeight p φ = UnimodalFormula.casesOn φ (fun _ ↦ 0) 0
      (fun ψ χ ↦ boxWeight p ψ + boxWeight p χ)
      (fun ψ ↦ (if p ∈ ψ.vars then 1 else 0) + boxWeight p ψ) := by cases φ <;> rfl

@[simp] theorem boxWeight_imp {P : Type*} [DecidableEq P] (p : P) (φ ψ : UnimodalFormula P) :
    boxWeight p (φ.imp ψ) = boxWeight p φ + boxWeight p ψ := by rfl

@[simp] theorem boxWeight_box {P : Type*} [DecidableEq P] (p : P) (φ : UnimodalFormula P) :
    boxWeight p (UnimodalFormula.box φ) =
      (if p ∈ φ.vars then 1 else 0) + boxWeight p φ := by rfl

private lemma boxWeight_substMap_var {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    {f : P → Q} (hf : Function.Injective f) (p : P) (φ : UnimodalFormula P) :
    boxWeight (f p) (substMap (fun r ↦ .var (f r)) φ) = boxWeight p φ := by
  induction φ with
  | var _ | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | box φ ih =>
    have hiff : f p ∈ (substMap (fun r ↦ .var (f r)) φ).vars ↔ p ∈ φ.vars := by
      rw [mem_vars_substMap_var_iff]
      exact ⟨fun ⟨r, hr, hfr⟩ ↦ hf hfr ▸ hr, fun hp ↦ ⟨p, hp, rfl⟩⟩
    simp [hiff, ih]

private lemma propEval_substMap {P Q : Type*} (σ : P → UnimodalFormula Q) (vVar : Q → Bool)
    (vBox : UnimodalFormula Q → Bool) (φ : UnimodalFormula P) :
    propEval vVar vBox (substMap σ φ) =
      propEval (fun p ↦ propEval vVar vBox (σ p)) (fun ψ ↦ vBox (substMap σ ψ)) φ := by
  induction φ <;> simp [*]

private lemma isTautology_substMap {P Q : Type*} (σ : P → UnimodalFormula Q)
    {φ : UnimodalFormula P} (h : IsTautology φ) : IsTautology (substMap σ φ) := by
  rw [isTautology_iff_forall_propEval] at h ⊢
  intro vVar vBox; rw [propEval_substMap]; exact h _ _

private lemma derivesKRule_substMap {P Q : Type*} (σ : P → UnimodalFormula Q)
    {φ : UnimodalFormula P} (h : DerivesKRule φ) : DerivesKRule (substMap σ φ) := by
  induction h with
  | taut ht => exact .taut (isTautology_substMap σ ht)
  | axK α β => exact .axK (substMap σ α) (substMap σ β)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

private lemma derivesK4_substMap {P Q : Type*} (σ : P → UnimodalFormula Q)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesK4 Γ φ) :
    DerivesK4 (substMap σ '' Γ) (substMap σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | ofK hK =>
    exact .ofK (derivesK_empty_iff_derivesKRule.mpr
      (derivesKRule_substMap σ (derivesK_empty_iff_derivesKRule.mp hK)))
  | ax4 α => exact .ax4 (substMap σ α)
  | axBox4 α => exact .axBox4 (substMap σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Cross-type substitution preserves `DerivesGL` derivability. -/
theorem derivesGL_substMap {P Q : Type*} (σ : P → UnimodalFormula Q)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesGL Γ φ) :
    DerivesGL (substMap σ '' Γ) (substMap σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | ofK4 hK4 =>
    have hK4' := derivesK4_substMap σ hK4; rw [Set.image_empty] at hK4'; exact .ofK4 hK4'
  | axLoeb α => exact .axLoeb (substMap σ α)
  | axBoxLoeb α => exact .axBoxLoeb (substMap σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Empty-context cross-type substitution preserves `DerivesGL ∅`. -/
theorem derivesGL_empty_substMap {P Q : Type*} (σ : P → UnimodalFormula Q)
    {φ : UnimodalFormula P} (h : DerivesGL ∅ φ) : DerivesGL ∅ (substMap σ φ) := by
  simpa using derivesGL_substMap σ h

private lemma derivesCL_taut {P : Type*} {φ : UnimodalFormula P}
    (h : ∀ (vVar : P → Bool) (vBox : UnimodalFormula P → Bool), propEval vVar vBox φ = true) :
    DerivesGL ∅ φ :=
  DerivesGL.of_derivesCL (derivesCL_iff_propEval.mpr fun vVar vBox _ ↦ h vVar vBox)

private lemma derivesGL_imp_trans {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ χ : UnimodalFormula P} (h₁ : DerivesGL Γ (φ.imp ψ)) (h₂ : DerivesGL Γ (ψ.imp χ)) :
    DerivesGL Γ (φ.imp χ) := by
  rw [derivesGL_imp_iff] at h₁ ⊢; exact .mp (h₂.mono (Set.subset_insert φ Γ)) h₁

private lemma derivesGL_iff_intro {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h₁ : DerivesGL Γ (φ.imp ψ)) (h₂ : DerivesGL Γ (ψ.imp φ)) :
    DerivesGL Γ (φ.iff ψ) := by
  rw [UnimodalFormula.iff_def]
  have h : DerivesGL ∅ ((φ.imp ψ).imp ((ψ.imp φ).imp ((φ.imp ψ).and (ψ.imp φ)))) :=
    derivesCL_taut fun vVar vBox ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl
  exact .mp (.mp (h.mono (Set.empty_subset _)) h₁) h₂

private lemma derivesGL_iff_mp {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h : DerivesGL Γ (φ.iff ψ)) : DerivesGL Γ (φ.imp ψ) :=
  .mp ((derivesCL_taut fun vVar vBox ↦ by
    simp only [propEval_imp, propEval_iff]
    cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl).mono (Set.empty_subset _)) h

private lemma derivesGL_iff_mpr {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h : DerivesGL Γ (φ.iff ψ)) : DerivesGL Γ (ψ.imp φ) :=
  .mp ((derivesCL_taut fun vVar vBox ↦ by
    simp only [propEval_imp, propEval_iff]
    cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl).mono (Set.empty_subset _)) h

private lemma derivesGL_iff_refl {P : Type*} (Γ : Set (UnimodalFormula P))
    (φ : UnimodalFormula P) : DerivesGL Γ (φ.iff φ) :=
  (derivesCL_taut fun vVar vBox ↦ by simp [propEval_iff]).mono (Set.empty_subset _)

private lemma derivesGL_iff_symm {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h : DerivesGL Γ (φ.iff ψ)) : DerivesGL Γ (ψ.iff φ) :=
  derivesGL_iff_intro (derivesGL_iff_mpr h) (derivesGL_iff_mp h)

private lemma derivesGL_iff_trans {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ ψ χ : UnimodalFormula P} (h₁ : DerivesGL Γ (φ.iff ψ)) (h₂ : DerivesGL Γ (ψ.iff χ)) :
    DerivesGL Γ (φ.iff χ) :=
  derivesGL_iff_intro (derivesGL_imp_trans (derivesGL_iff_mp h₁) (derivesGL_iff_mp h₂))
    (derivesGL_imp_trans (derivesGL_iff_mpr h₂) (derivesGL_iff_mpr h₁))

private lemma derivesGL_box_axK {P : Type*} (φ ψ : UnimodalFormula P) :
    DerivesGL ∅ ((UnimodalFormula.box (φ.imp ψ)).imp
      ((UnimodalFormula.box φ).imp (UnimodalFormula.box ψ))) := by
  simpa only [boxIter_zero] using DerivesGL.of_derivesK4 (Γ := ∅) (.of_derivesK (.axK 0 φ ψ))

private lemma derivesGL_box_iff_imp {P : Type*} (φ ψ : UnimodalFormula P) :
    DerivesGL ∅ ((UnimodalFormula.box (φ.iff ψ)).imp
      ((UnimodalFormula.box φ).iff (UnimodalFormula.box ψ))) := by
  have ht1 : DerivesGL ∅ ((φ.iff ψ).imp (φ.imp ψ)) := by
    rw [derivesGL_imp_iff]; exact derivesGL_iff_mp (.hyp (Set.mem_insert _ _))
  have ht2 : DerivesGL ∅ ((φ.iff ψ).imp (ψ.imp φ)) := by
    rw [derivesGL_imp_iff]; exact derivesGL_iff_mpr (.hyp (Set.mem_insert _ _))
  have h1 := derivesGL_imp_trans (DerivesGL.box_mono ht1) (derivesGL_box_axK φ ψ)
  have h2 := derivesGL_imp_trans (DerivesGL.box_mono ht2) (derivesGL_box_axK ψ φ)
  rw [derivesGL_imp_iff] at h1 h2 ⊢; exact derivesGL_iff_intro h1 h2

private lemma derivesGL_boxdot_intro {P : Type*} {Γ : Set (UnimodalFormula P)}
    {φ : UnimodalFormula P} (h1 : DerivesGL Γ φ) (h2 : DerivesGL Γ (UnimodalFormula.box φ)) :
    DerivesGL Γ φ.boxdot := by
  rw [boxdot_def]
  have ht : DerivesGL ∅ (φ.imp ((UnimodalFormula.box φ).imp (φ.and (UnimodalFormula.box φ)))) :=
    derivesCL_taut fun vVar vBox ↦ by
      simp only [propEval_imp, propEval_and, propEval_box]
      cases propEval vVar vBox φ <;> cases vBox φ <;> rfl
  exact .mp (.mp (ht.mono (Set.empty_subset _)) h1) h2

private lemma derivesGL_pair_box_boxdot {P : Type*} (φ : UnimodalFormula P) :
    DerivesGL ∅ ((UnimodalFormula.box φ).imp (UnimodalFormula.box φ.boxdot)) := by
  have h4 := DerivesGL.of_derivesK4 (Γ := ∅) (.ax4 φ)
  rw [derivesGL_imp_iff] at h4 ⊢
  have ht : DerivesGL ∅ ((UnimodalFormula.box φ).imp
      ((UnimodalFormula.box (UnimodalFormula.box φ)).imp
        ((UnimodalFormula.box φ).and (UnimodalFormula.box (UnimodalFormula.box φ))))) :=
    derivesCL_taut fun vVar vBox ↦ by
      simp only [propEval_imp, propEval_and, propEval_box]
      cases vBox φ <;> cases vBox (UnimodalFormula.box φ) <;> rfl
  have hmid := DerivesGL.mp (.mp (ht.mono (Set.empty_subset _)) (.hyp (Set.mem_insert _ _))) h4
  rw [boxdot_def]
  exact .mp ((DerivesGL.box_and_intro φ (UnimodalFormula.box φ)).mono (Set.empty_subset _)) hmid

private lemma derivesGL_boxdot_imp_box_boxdot {P : Type*} (φ : UnimodalFormula P) :
    DerivesGL ∅ (φ.boxdot.imp (UnimodalFormula.box φ.boxdot)) := by
  have ht : DerivesGL ∅ (φ.boxdot.imp (UnimodalFormula.box φ)) :=
    derivesCL_taut fun vVar vBox ↦ by
      rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_box]
      cases propEval vVar vBox φ <;> cases vBox φ <;> rfl
  exact derivesGL_imp_trans ht (derivesGL_pair_box_boxdot φ)

private lemma derivesGL_substMap_iff_congr_of_box {P Q : Type*}
    {C : UnimodalFormula Q} (hC : DerivesGL ∅ (C.imp (UnimodalFormula.box C)))
    {σ τ : P → UnimodalFormula Q} (hvar : ∀ q, DerivesGL ∅ (C.imp ((σ q).iff (τ q))))
    (B : UnimodalFormula P) :
    DerivesGL ∅ (C.imp ((substMap σ B).iff (substMap τ B))) := by
  induction B with
  | var q => exact hvar q
  | bot => rw [derivesGL_imp_iff]; exact derivesGL_iff_refl (insert C ∅) .bot
  | imp φ ψ ih₁ ih₂ =>
    rw [derivesGL_imp_iff] at ih₁ ih₂ ⊢
    have h1 := derivesGL_iff_mp ih₁; have h1' := derivesGL_iff_mpr ih₁
    have h2 := derivesGL_iff_mp ih₂; have h2' := derivesGL_iff_mpr ih₂
    have ht : DerivesGL ∅ (((substMap σ φ).imp (substMap τ φ)).imp
        (((substMap τ φ).imp (substMap σ φ)).imp
          (((substMap σ ψ).imp (substMap τ ψ)).imp
            (((substMap τ ψ).imp (substMap σ ψ)).imp
              (((substMap σ φ).imp (substMap σ ψ)).iff
                ((substMap τ φ).imp (substMap τ ψ))))))) :=
      derivesCL_taut fun vVar vBox ↦ by
        simp only [propEval_imp, propEval_iff]
        cases propEval vVar vBox (substMap σ φ) <;>
          cases propEval vVar vBox (substMap τ φ) <;>
          cases propEval vVar vBox (substMap σ ψ) <;>
          cases propEval vVar vBox (substMap τ ψ) <;> rfl
    exact .mp (.mp (.mp (.mp (ht.mono (Set.empty_subset _)) h1) h1') h2) h2'
  | box φ ih =>
    exact derivesGL_imp_trans (derivesGL_imp_trans hC (DerivesGL.box_mono ih))
      (derivesGL_box_iff_imp _ _)

/-- **$\boxdot$-Substitution Congruence in $\mathbf{GL}$**: equivalence along `(X.iff Y).boxdot`
implies equivalence of `substVar B p X` and `substVar B p Y`. -/
theorem derivesGL_boxdot_iff_substVar {P : Type*} [DecidableEq P]
    (B : UnimodalFormula P) (p : P) (X Y : UnimodalFormula P) :
    DerivesGL ∅ ((X.iff Y).boxdot.imp ((substVar B p X).iff (substVar B p Y))) := by
  simp only [substVar, ← substMap_eq_subst]
  refine derivesGL_substMap_iff_congr_of_box (derivesGL_boxdot_imp_box_boxdot (X.iff Y)) ?_ B
  intro q
  by_cases hq : q = p
  · subst hq; rw [boxdot_def]
    exact derivesCL_taut fun vVar vBox ↦ by
      simp only [↓reduceIte, propEval_imp, propEval_and, propEval_iff, propEval_box]
      cases propEval vVar vBox X <;> cases propEval vVar vBox Y <;> cases vBox (X.iff Y) <;> rfl
  · simp only [hq, ↓reduceIte]; rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _

/-- **Modalized $\Box$-Congruence in $\mathbf{GL}$**: when `B` is modalized in `p`,
`(X.iff Y).box` already suffices to deduce `(substVar B p X).iff (substVar B p Y)`. -/
theorem derivesGL_box_iff_substVar_of_isModalizedIn {P : Type*} [DecidableEq P]
    {B : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p B) (X Y : UnimodalFormula P) :
    DerivesGL ∅ ((UnimodalFormula.box (X.iff Y)).imp
      ((substVar B p X).iff (substVar B p Y))) := by
  induction B with
  | var q =>
    simp only [substVar_var_of_ne ((isModalizedIn_var p q).mp hmod).symm]
    rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _
  | bot => rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _
  | imp φ ψ ih₁ ih₂ =>
    rw [isModalizedIn_imp] at hmod
    have h1 := ih₁ hmod.1; have h2 := ih₂ hmod.2
    rw [derivesGL_imp_iff] at h1 h2 ⊢
    exact derivesGL_iff_intro
      (by
        rw [derivesGL_imp_iff]
        have h1' := derivesGL_iff_mpr (h1.mono (Set.subset_insert
          ((substVar φ p X).imp (substVar ψ p X)) _))
        have h2' := derivesGL_iff_mp (h2.mono (Set.subset_insert
          ((substVar φ p X).imp (substVar ψ p X)) _))
        exact derivesGL_imp_trans h1' (derivesGL_imp_trans (.hyp (Set.mem_insert _ _)) h2'))
      (by
        rw [derivesGL_imp_iff]
        have h1' := derivesGL_iff_mp (h1.mono (Set.subset_insert
          ((substVar φ p Y).imp (substVar ψ p Y)) _))
        have h2' := derivesGL_iff_mpr (h2.mono (Set.subset_insert
          ((substVar φ p Y).imp (substVar ψ p Y)) _))
        exact derivesGL_imp_trans h1' (derivesGL_imp_trans (.hyp (Set.mem_insert _ _)) h2'))
  | box φ _ =>
    exact derivesGL_imp_trans (derivesGL_pair_box_boxdot (X.iff Y))
      (derivesGL_imp_trans (DerivesGL.box_mono (derivesGL_boxdot_iff_substVar φ p X Y))
        (derivesGL_box_iff_imp _ _))

/-- **Uniqueness of Fixed Points for Modalized Formulas**: any two fixed points `H₁, H₂` of a
`p`-modalized formula `A` are provably equivalent in `DerivesGL ∅` via Löb's rule. -/
theorem derivesGL_unique_fixedPoint_of_isModalizedIn {P : Type*} [DecidableEq P]
    {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A)
    {H₁ H₂ : UnimodalFormula P}
    (h₁ : DerivesGL ∅ (H₁.iff (substVar A p H₁)))
    (h₂ : DerivesGL ∅ (H₂.iff (substVar A p H₂))) :
    DerivesGL ∅ (H₁.iff H₂) := by
  have hcong := derivesGL_box_iff_substVar_of_isModalizedIn hmod H₁ H₂
  have hloeb : DerivesGL ∅ ((UnimodalFormula.box (H₁.iff H₂)).imp (H₁.iff H₂)) := by
    rw [derivesGL_imp_iff] at hcong ⊢
    exact derivesGL_iff_trans (h₁.mono (Set.empty_subset _))
      (derivesGL_iff_trans hcong (derivesGL_iff_symm (h₂.mono (Set.empty_subset _))))
  exact DerivesGL.loeb_rule hloeb

private lemma derivesGL_boxdot_of_iff {P : Type*} {φ ψ : UnimodalFormula P}
    (h : DerivesGL ∅ (φ.iff ψ)) : DerivesGL ∅ (φ.iff ψ).boxdot :=
  derivesGL_boxdot_intro h (DerivesGL.nec h)

/-- **Sambin's Single-Box Fixed-Point Theorem**: for `G : UnimodalFormula (Option P)` (with hole
`none` marking a single outer `□`), inner body `D : UnimodalFormula P`, and `p : P`,
`H := G(□ D(G(⊤)))` satisfies `DerivesGL ∅ (H.iff G(□ D(H)))`. -/
theorem sambin_singleBox_fixedPoint {P : Type*} [DecidableEq P]
    (G : UnimodalFormula (Option P)) (D : UnimodalFormula P) (p : P) :
    let evalG := fun Y : UnimodalFormula P ↦ substMap (fun x ↦ Option.elim x Y .var) G
    let H := evalG (UnimodalFormula.box (substVar D p (evalG .top)))
    DerivesGL ∅ (H.iff (evalG (UnimodalFormula.box (substVar D p H)))) := by
  intro evalG H
  set Gtop : UnimodalFormula P := evalG .top
  set T : UnimodalFormula P := substVar D p Gtop
  set S : UnimodalFormula P := substVar D p H
  have evalG_congr : ∀ X Y : UnimodalFormula P,
      DerivesGL ∅ ((X.iff Y).boxdot.imp ((evalG X).iff (evalG Y))) := by
    intro X Y
    refine derivesGL_substMap_iff_congr_of_box (derivesGL_boxdot_imp_box_boxdot (X.iff Y)) ?_ G
    rintro (_ | q)
    · rw [boxdot_def]
      exact derivesCL_taut fun vVar vBox ↦ by
        simp only [Option.elim_none, propEval_imp, propEval_and, propEval_iff, propEval_box]
        cases propEval vVar vBox X <;> cases propEval vVar vBox Y <;>
          cases vBox (X.iff Y) <;> rfl
    · rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _
  have hBoxT_top :
      DerivesGL ∅ ((UnimodalFormula.box T).imp ((UnimodalFormula.box T).iff .top).boxdot) := by
    have ht1 : DerivesGL ∅ ((UnimodalFormula.box T).imp ((UnimodalFormula.box T).iff .top)) :=
      derivesCL_taut fun vVar vBox ↦ by
        simp only [propEval_imp, propEval_iff, propEval_top, propEval_box]; cases vBox T <;> rfl
    have hbox_top := derivesGL_imp_trans (DerivesGL.of_derivesK4 (Γ := ∅) (.ax4 T))
      (DerivesGL.box_mono ht1)
    rw [derivesGL_imp_iff] at ht1 hbox_top ⊢; exact derivesGL_boxdot_intro ht1 hbox_top
  have hH_Gtop : DerivesGL ∅ ((UnimodalFormula.box T).imp (H.iff Gtop)) :=
    derivesGL_imp_trans hBoxT_top (evalG_congr (UnimodalFormula.box T) .top)
  have hbox_H_Gtop := derivesGL_imp_trans (DerivesGL.of_derivesK4 (Γ := ∅) (.ax4 T))
    (DerivesGL.box_mono hH_Gtop)
  have hbd_H_Gtop : DerivesGL ∅ ((UnimodalFormula.box T).imp (H.iff Gtop).boxdot) := by
    rw [derivesGL_imp_iff] at hH_Gtop hbox_H_Gtop ⊢
    exact derivesGL_boxdot_intro hH_Gtop hbox_H_Gtop
  have hST : DerivesGL ∅ ((UnimodalFormula.box T).imp (S.iff T)) :=
    derivesGL_imp_trans hbd_H_Gtop (derivesGL_boxdot_iff_substVar D p H Gtop)
  have hboxT_imp_S : DerivesGL ∅ ((UnimodalFormula.box T).imp (UnimodalFormula.box S)) := by
    have h1 : DerivesGL ∅ ((UnimodalFormula.box T).imp (T.imp S)) :=
      derivesGL_imp_trans hST (derivesCL_taut fun vVar vBox ↦ by
        simp only [propEval_imp, propEval_iff]
        cases propEval vVar vBox S <;> cases propEval vVar vBox T <;> rfl)
    have hmid := derivesGL_imp_trans
      (derivesGL_imp_trans (DerivesGL.of_derivesK4 (Γ := ∅) (.ax4 T)) (DerivesGL.box_mono h1))
      (derivesGL_box_axK T S)
    exact .mp (derivesCL_taut fun vVar vBox ↦ by
      simp only [propEval_imp, propEval_box]; cases vBox T <;> cases vBox S <;> rfl) hmid
  have hboxS_imp_T : DerivesGL ∅ ((UnimodalFormula.box S).imp (UnimodalFormula.box T)) := by
    have hS_lob : DerivesGL ∅ (S.imp ((UnimodalFormula.box T).imp T)) :=
      .mp (derivesCL_taut fun vVar vBox ↦ by
        simp only [propEval_imp, propEval_iff, propEval_box]
        cases vBox T <;> cases propEval vVar vBox S <;> cases propEval vVar vBox T <;> rfl) hST
    exact derivesGL_imp_trans (DerivesGL.box_mono hS_lob) (DerivesGL.axLoeb T)
  exact .mp (evalG_congr (UnimodalFormula.box T) (UnimodalFormula.box S))
    (derivesGL_boxdot_of_iff (derivesGL_iff_intro hboxT_imp_S hboxS_imp_T))

private def splitBox {P : Type*} [DecidableEq P] (p : P) :
    UnimodalFormula P → Option (UnimodalFormula (Option P) × UnimodalFormula P)
  | .var _ | .bot => none
  | .imp φ ψ =>
    match splitBox p φ with
    | some (G, D) => some (.imp G (substMap (fun q ↦ .var (some q)) ψ), D)
    | none =>
      match splitBox p ψ with
      | some (G, D) => some (.imp (substMap (fun q ↦ .var (some q)) φ) G, D)
      | none => none
  | .box φ => if p ∈ φ.vars then some (.var none, φ) else none

private lemma notMem_vars_of_splitBox_none {P : Type*} [DecidableEq P] {p : P}
    {A : UnimodalFormula P} (hsplit : splitBox p A = none) (hmod : IsModalizedIn p A) :
    p ∉ A.vars := by
  induction A with
  | var q => simpa [vars_var] using (isModalizedIn_var p q).mp hmod
  | bot => simp
  | imp φ ψ ih₁ ih₂ =>
    rw [isModalizedIn_imp] at hmod; simp only [splitBox] at hsplit
    cases h1 : splitBox p φ with
    | some _ => rw [h1] at hsplit; simp at hsplit
    | none =>
      rw [h1] at hsplit
      cases h2 : splitBox p ψ with
      | some _ => rw [h2] at hsplit; simp at hsplit
      | none => simp only [vars_imp, Finset.mem_union, not_or]; exact ⟨ih₁ h1 hmod.1, ih₂ h2 hmod.2⟩
  | box φ =>
    simp only [splitBox] at hsplit; split_ifs at hsplit with hp; simpa [vars_box] using hp

private lemma splitBox_some_spec {P : Type*} [DecidableEq P] {p : P}
    {A : UnimodalFormula P} {G : UnimodalFormula (Option P)} {D : UnimodalFormula P}
    (hsplit : splitBox p A = some (G, D)) :
    A = substMap (fun x ↦ Option.elim x (UnimodalFormula.box D) .var) G ∧ D.vars ⊆ A.vars ∧
      (∀ x ∈ G.vars, x = none ∨ ∃ q ∈ A.vars, x = some q) ∧
      boxWeight (some p) G < boxWeight p A ∧ (IsModalizedIn p A → IsModalizedIn (some p) G) := by
  induction A generalizing G D with
  | var _ | bot => simp [splitBox] at hsplit
  | box φ =>
    simp only [splitBox] at hsplit; split_ifs at hsplit with hp
    rcases Option.some.inj hsplit with ⟨rfl, rfl⟩
    exact ⟨rfl, Finset.Subset.rfl, fun x hx ↦ Or.inl (by simpa using hx),
      by simp [boxWeight, hp], fun _ ↦ by simp⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [splitBox] at hsplit
    cases h1 : splitBox p φ with
    | some gd =>
      rw [h1] at hsplit; rcases gd with ⟨G₁, D₁⟩; rcases Option.some.inj hsplit with ⟨rfl, rfl⟩
      obtain ⟨hA, hD, hG, hW, hM⟩ := ih₁ h1
      refine ⟨?_, Finset.Subset.trans hD Finset.subset_union_left, ?_, ?_, ?_⟩
      · simp only [substMap_imp, substMap_comp, substMap_var, Option.elim_some, substMap_var_id,
        ← hA]
      · intro x hx; simp only [vars_imp, Finset.mem_union, mem_vars_substMap_var_iff] at hx ⊢
        rcases hx with hx | ⟨q, hq, rfl⟩
        · rcases hG x hx with rfl | ⟨q, hq, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q, Or.inl hq, rfl⟩
        · exact Or.inr ⟨q, Or.inr hq, rfl⟩
      · simp only [boxWeight_imp, boxWeight_substMap_var (Option.some_injective P)]; omega
      · intro hmod; rw [isModalizedIn_imp] at hmod ⊢
        exact ⟨hM hmod.1, isModalizedIn_substMap_var (Option.some_injective P) hmod.2⟩
    | none =>
      rw [h1] at hsplit
      cases h2 : splitBox p ψ with
      | none => rw [h2] at hsplit; simp at hsplit
      | some gd =>
        rw [h2] at hsplit; rcases gd with ⟨G₂, D₂⟩; rcases Option.some.inj hsplit with ⟨rfl, rfl⟩
        obtain ⟨hA, hD, hG, hW, hM⟩ := ih₂ h2
        refine ⟨?_, Finset.Subset.trans hD Finset.subset_union_right, ?_, ?_, ?_⟩
        · simp only [substMap_imp, substMap_comp, substMap_var, Option.elim_some, substMap_var_id,
          ← hA]
        · intro x hx; simp only [vars_imp, Finset.mem_union, mem_vars_substMap_var_iff] at hx ⊢
          rcases hx with ⟨q, hq, rfl⟩ | hx
          · exact Or.inr ⟨q, Or.inl hq, rfl⟩
          · rcases hG x hx with rfl | ⟨q, hq, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨q, Or.inr hq, rfl⟩
        · simp only [boxWeight_imp, boxWeight_substMap_var (Option.some_injective P)]; omega
        · intro hmod; rw [isModalizedIn_imp] at hmod ⊢
          exact ⟨isModalizedIn_substMap_var (Option.some_injective P) hmod.1, hM hmod.2⟩

private def fixedPointAux :
    ℕ → ∀ {P : Type u} [DecidableEq P], UnimodalFormula P → P → UnimodalFormula P
  | 0, _, _, A, _ => A
  | n + 1, _, _, A, p =>
    match splitBox p A with
    | none => A
    | some (G, D) =>
      let Gfp := fixedPointAux n G (some p)
      let evalGfp := fun Y : UnimodalFormula _ ↦ substMap (fun x ↦ Option.elim x Y .var) Gfp
      evalGfp (UnimodalFormula.box (substVar D p (evalGfp .top)))

/-- Explicit de Jongh–Sambin modal fixed-point formula for `A` with respect to propositional
variable `p`, constructed inductively over `boxWeight p A` by eliminating one outermost
`p`-containing box via `Option P` at each recursive step. -/
def fixedPointFormula {P : Type u} [DecidableEq P]
    (A : UnimodalFormula P) (p : P) : UnimodalFormula P :=
  fixedPointAux (boxWeight p A) A p

private theorem fixedPointAux_spec :
    ∀ (n : ℕ) {P : Type u} [DecidableEq P] (A : UnimodalFormula P) (p : P),
      boxWeight p A ≤ n → IsModalizedIn p A →
      p ∉ (fixedPointAux n A p).vars ∧ (fixedPointAux n A p).vars ⊆ A.vars.erase p ∧
        DerivesGL ∅ ((fixedPointAux n A p).iff (substVar A p (fixedPointAux n A p)))
  | 0, P, _, A, p, hw, hmod => by
    have hsplit : splitBox p A = none := by
      cases hs : splitBox p A with
      | none => rfl
      | some gd => have hlt := (splitBox_some_spec hs).2.2.2.1; omega
    have hnp : p ∉ A.vars := notMem_vars_of_splitBox_none hsplit hmod
    refine ⟨hnp, fun q hq ↦ Finset.mem_erase.mpr ⟨fun hqp ↦ hnp (hqp ▸ hq), hq⟩, ?_⟩
    rw [fixedPointAux, substVar_eq_self_of_notMem_vars hnp]; exact derivesGL_iff_refl ∅ A
  | n + 1, P, _, A, p, hw, hmod => by
    cases hs : splitBox p A with
    | none =>
      have hnp : p ∉ A.vars := notMem_vars_of_splitBox_none hs hmod
      rw [fixedPointAux]; simp only [hs, substVar_eq_self_of_notMem_vars hnp]
      exact ⟨hnp, fun q hq ↦ Finset.mem_erase.mpr ⟨fun hqp ↦ hnp (hqp ▸ hq), hq⟩,
        derivesGL_iff_refl ∅ A⟩
    | some gd =>
      rcases gd with ⟨G, D⟩
      obtain ⟨hA, hDvars, hGvars, hGw, hGmod⟩ := splitBox_some_spec hs
      obtain ⟨hGfp_np, hGfp_sub, hGfp_fix⟩ :=
        fixedPointAux_spec n G (some p) (by omega) (hGmod hmod)
      set Gfp : UnimodalFormula (Option P) := fixedPointAux n G (some p)
      set evalGfp := fun Y : UnimodalFormula P ↦ substMap (fun x ↦ Option.elim x Y .var) Gfp
      set Gtop : UnimodalFormula P := evalGfp .top
      set H : UnimodalFormula P := evalGfp (UnimodalFormula.box (substVar D p Gtop))
      have heval_vars : ∀ Y : UnimodalFormula P, Y.vars ⊆ A.vars.erase p →
          (evalGfp Y).vars ⊆ A.vars.erase p := by
        intro Y hY q hq
        obtain ⟨x, hx, hqx⟩ := mem_vars_substMap (fun x ↦ Option.elim x Y .var) Gfp hq
        have hxG := hGfp_sub hx; rw [Finset.mem_erase] at hxG
        rcases hGvars x hxG.2 with rfl | ⟨r, hr, rfl⟩
        · exact hY hqx
        · have hrp : r ≠ p := fun h ↦ hxG.1 (by simp [h])
          simp only [Option.elim_some, vars_var, Finset.mem_singleton] at hqx
          subst hqx; exact Finset.mem_erase.mpr ⟨hrp, hr⟩
      have hGtop_sub : Gtop.vars ⊆ A.vars.erase p := heval_vars .top (by simp)
      have hDT_sub : (substVar D p Gtop).vars ⊆ A.vars.erase p :=
        Finset.Subset.trans (vars_substVar_subset D p Gtop)
          (Finset.union_subset (Finset.erase_subset_erase p hDvars) hGtop_sub)
      have hH_sub : H.vars ⊆ A.vars.erase p := by
        simpa [H] using heval_vars (UnimodalFormula.box (substVar D p Gtop))
          (by simpa using hDT_sub)
      have hH_np : p ∉ H.vars := fun hp ↦ (Finset.mem_erase.mp (hH_sub hp)).1 rfl
      have hH_eq : fixedPointAux (n + 1) A p = H := by
        dsimp only [fixedPointAux, H, Gtop, evalGfp, Gfp]; rw [hs]
      rw [hH_eq]; refine ⟨hH_np, hH_sub, ?_⟩
      set Y : UnimodalFormula P := UnimodalFormula.box (substVar D p H)
      have hS : DerivesGL ∅ (H.iff (evalGfp Y)) := by
        simpa [H, Gtop, evalGfp, Y] using sambin_singleBox_fixedPoint Gfp D p
      set σ : Option P → UnimodalFormula P :=
        fun x ↦ Option.elim x Y (fun q ↦ if q = p then H else .var q)
      have hGfp_σ : substMap σ Gfp = evalGfp Y := by
        refine substMap_congr fun x hx ↦ ?_
        cases x with
        | none => rfl
        | some q => simp [σ, show q ≠ p from fun h ↦ hGfp_np (h ▸ hx)]
      have hstep1 : DerivesGL ∅ ((evalGfp Y).iff (substMap σ (substVar G (some p) Gfp))) := by
        simpa [substMap_iff, hGfp_σ] using derivesGL_empty_substMap σ hGfp_fix
      have hsubG_eq : substMap σ (substVar G (some p) Gfp) =
          substMap (fun x ↦ Option.elim x Y (fun q ↦ if q = p then evalGfp Y else .var q)) G := by
        simp only [substVar, ← substMap_eq_subst, substMap_comp]
        refine substMap_congr fun x _ ↦ ?_
        cases x with | none => rfl | some q => by_cases hqp : q = p <;> simp [σ, hqp, hGfp_σ]
      have hsubA_eq : substVar A p H =
          substMap (fun x ↦ Option.elim x Y (fun q ↦ if q = p then H else .var q)) G := by
        conv_lhs => rw [hA]
        simp only [substVar, ← substMap_eq_subst, substMap_comp]
        refine substMap_congr fun x _ ↦ ?_
        cases x with | none => simp [Y, substVar, substMap_eq_subst] | some q => simp
      have hstep2 : DerivesGL ∅ ((substMap σ (substVar G (some p) Gfp)).iff (substVar A p H)) := by
        rw [hsubG_eq, hsubA_eq]
        refine .mp (derivesGL_substMap_iff_congr_of_box
          (derivesGL_boxdot_imp_box_boxdot (H.iff (evalGfp Y))) ?_ G) (derivesGL_boxdot_of_iff hS)
        rintro (_ | q)
        · rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _
        · by_cases hqp : q = p
          · subst hqp; rw [boxdot_def]
            exact derivesCL_taut fun vVar vBox ↦ by
              simp only [Option.elim_some, ↓reduceIte, propEval_imp, propEval_and, propEval_iff,
                propEval_box]
              cases propEval vVar vBox H <;> cases propEval vVar vBox (evalGfp Y) <;>
                cases vBox (H.iff (evalGfp Y)) <;> rfl
          · simp only [Option.elim_some, hqp, ↓reduceIte]
            rw [derivesGL_imp_iff]; exact derivesGL_iff_refl _ _
      exact derivesGL_iff_trans hS (derivesGL_iff_trans hstep1 hstep2)

/-- `p` does not occur in `fixedPointFormula A p` when `A` is modalized in `p`. -/
theorem notMem_vars_fixedPointFormula {P : Type u} [DecidableEq P]
    {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A) :
    p ∉ (fixedPointFormula A p).vars :=
  (fixedPointAux_spec (boxWeight p A) A p le_rfl hmod).1

/-- Every variable of `fixedPointFormula A p` belongs to `A.vars.erase p` when `A` is modalized
in `p`. -/
theorem vars_fixedPointFormula_subset {P : Type u} [DecidableEq P]
    {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A) :
    (fixedPointFormula A p).vars ⊆ A.vars.erase p :=
  (fixedPointAux_spec (boxWeight p A) A p le_rfl hmod).2.1

/-- Explicit `fixedPointFormula A p` solves the fixed-point equivalence in `DerivesGL ∅` when `A`
is modalized in `p`. -/
theorem derivesGL_fixedPointFormula {P : Type u} [DecidableEq P]
    {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A) :
    DerivesGL ∅ ((fixedPointFormula A p).iff (substVar A p (fixedPointFormula A p))) :=
  (fixedPointAux_spec (boxWeight p A) A p le_rfl hmod).2.2

/-- **De Jongh–Sambin Explicit Modal Fixed-Point Theorem**: for every `A : UnimodalFormula P`
modalized in `p : P`, `H := fixedPointFormula A p` avoids `p`, uses only variables in
`A.vars.erase p`, satisfies `DerivesGL ∅ (H.iff (substVar A p H))`, and is unique up to
`DerivesGL ∅`-equivalence among all fixed points of `substVar A p`. -/
theorem deJonghSambin_modalizedUniqueFixedPoint {P : Type u} [DecidableEq P]
    {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A) :
    let H := fixedPointFormula A p
    p ∉ H.vars ∧ H.vars ⊆ A.vars.erase p ∧
      DerivesGL ∅ (H.iff (substVar A p H)) ∧
      ∀ H' : UnimodalFormula P,
        DerivesGL ∅ (H'.iff (substVar A p H')) → DerivesGL ∅ (H'.iff H) :=
  ⟨notMem_vars_fixedPointFormula hmod, vars_fixedPointFormula_subset hmod,
    derivesGL_fixedPointFormula hmod,
      fun _ h' ↦ derivesGL_unique_fixedPoint_of_isModalizedIn hmod h'
      (derivesGL_fixedPointFormula hmod)⟩

/-- **Gödel Sentence Specialization (`¬□p`)**: the fixed point of `(box (var p)).neg` is provably
equivalent in `DerivesGL ∅` to `¬□⊥`. -/
theorem fixedPointFormula_neg_box_iff {P : Type u} [DecidableEq P] (p : P) :
    DerivesGL ∅ ((fixedPointFormula (UnimodalFormula.box (.var p)).neg p).iff
      (UnimodalFormula.box (.bot : UnimodalFormula P)).neg) := by
  have hmod : IsModalizedIn p (UnimodalFormula.box (.var p)).neg := by simp
  set B := UnimodalFormula.box (.bot : UnimodalFormula P)
  have hbox_eq : DerivesGL ∅ ((UnimodalFormula.box B.neg).iff B) :=
    derivesGL_iff_intro (DerivesGL.axLoeb .bot)
      (DerivesGL.box_mono (derivesCL_taut fun vVar vBox ↦ by simp [propEval_imp, propEval_bot]))
  have hcontra : DerivesGL ∅ (((UnimodalFormula.box B.neg).iff B).imp
      (B.neg.iff (UnimodalFormula.box B.neg).neg)) := derivesCL_taut fun vVar vBox ↦ by
    simp only [B, propEval_imp, propEval_iff, propEval_neg, propEval_box]
    cases vBox .bot <;> cases vBox (UnimodalFormula.box .bot).neg <;> rfl
  have h1 : DerivesGL ∅ (B.neg.iff (substVar (UnimodalFormula.box (.var p)).neg p B.neg)) := by
    simpa only [substVar_neg, substVar_box, substVar_var_self] using .mp hcontra hbox_eq
  exact derivesGL_unique_fixedPoint_of_isModalizedIn hmod (derivesGL_fixedPointFormula hmod) h1

/-- **Henkin Sentence Specialization (`□p`)**: the fixed point of `box (var p)` is provably
equivalent in `DerivesGL ∅` to `⊤`. -/
theorem fixedPointFormula_box_iff {P : Type u} [DecidableEq P] (p : P) :
    DerivesGL ∅ ((fixedPointFormula (UnimodalFormula.box (.var p)) p).iff .top) := by
  have hmod : IsModalizedIn p (UnimodalFormula.box (.var p)) := by simp
  have h1 : DerivesGL ∅ ((.top : UnimodalFormula P).iff
      (substVar (UnimodalFormula.box (.var p)) p .top)) := by
    simp only [substVar_box, substVar_var_self]
    have hnec : DerivesGL ∅ (UnimodalFormula.box (.top : UnimodalFormula P)) :=
      DerivesGL.nec (derivesCL_taut fun _ _ ↦ by simp [propEval_top])
    have ht1 : DerivesGL ∅ ((.top : UnimodalFormula P).imp
        (UnimodalFormula.box (.top : UnimodalFormula P))) := by
      rw [derivesGL_imp_iff]; exact hnec.mono (Set.empty_subset _)
    exact derivesGL_iff_intro ht1 (derivesCL_taut fun _ _ ↦ by simp [propEval_imp, propEval_top])
  exact derivesGL_unique_fixedPoint_of_isModalizedIn hmod (derivesGL_fixedPointFormula hmod) h1

/-- **Finite Tree Semantic Characterization of Modal Fixed Points**: for any `A` modalized in `p`,
`H'` satisfies `H' ↔ substVar A p H'` on every finite transitive irreflexive tree iff `H'` is
`DerivesGL ∅`-equivalent to `fixedPointFormula A p` (in universe `v`). -/
theorem fixedPointFormula_iff_forall_finite_trans_irrefl_tree
    {P : Type u} [DecidableEq P] {A : UnimodalFormula P} {p : P} (hmod : IsModalizedIn p A)
    (H' : UnimodalFormula P) :
    (∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
        (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
          (∀ u v z, R u z → R v z → u = v ∨ R u v ∨ R v u) →
            ∀ (V : P → Set W) (w : W),
              satisfies R V w H' ↔ satisfies R V w (substVar A p H')) ↔
      DerivesGL ∅ (H'.iff (fixedPointFormula A p)) := by
  have htree :
      (∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
          (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
            (∀ u v z, R u z → R v z → u = v ∨ R u v ∨ R v u) →
              ∀ (V : P → Set W) (w : W),
                satisfies R V w H' ↔ satisfies R V w (substVar A p H')) ↔
        DerivesGL ∅ (H'.iff (substVar A p H')) := by
    rw [derivesGL_empty_iff_forall_finite_trans_irrefl_tree.{_, v}]
    simp_rw [satisfies_iff_connective]
  rw [htree]
  constructor
  · exact (deJonghSambin_modalizedUniqueFixedPoint hmod).2.2.2 H'
  · intro hHH0
    have hsub : DerivesGL ∅ ((substVar A p H').iff (substVar A p (fixedPointFormula A p))) :=
      .mp (derivesGL_box_iff_substVar_of_isModalizedIn hmod H' (fixedPointFormula A p))
        (DerivesGL.nec hHH0)
    exact derivesGL_iff_trans hHH0
      (derivesGL_iff_trans (derivesGL_fixedPointFormula hmod) (derivesGL_iff_symm hsub))

end DeJonghSambin

/-! ### 2. Abstract Hilbert–Bernays–Löb Provability and Arithmetical Soundness -/

section HilbertBernays

/-- Abstract **Hilbert–Bernays–Löb provability predicate** over a first-order theory `theory`
in language `L`, packaging HBL derivability conditions 1–3 and Löb diagonalization. -/
structure HilbertBernaysProvability (L : Language.{u, v}) where
  /-- The underlying first-order theory. -/
  theory : L.Theory
  /-- Internal provability sentence operator `σ ↦ Prov(⌈σ⌉)`. -/
  prov : L.Sentence → L.Sentence
  /-- **HBL 1** (necessitation): if `theory ⊨ᵇ σ`, then `theory ⊨ᵇ prov σ`. -/
  hbl1 : ∀ {σ : L.Sentence}, theory ⊨ᵇ σ → theory ⊨ᵇ prov σ
  /-- **HBL 2** (internal modus ponens): `theory ⊨ᵇ prov (σ ⟹ τ) ⟹ prov σ ⟹ prov τ`. -/
  hbl2 : ∀ {σ τ : L.Sentence}, theory ⊨ᵇ (prov (σ ⟹ τ) ⟹ prov σ ⟹ prov τ)
  /-- **HBL 3** (internal necessitation): `theory ⊨ᵇ prov σ ⟹ prov (prov σ)`. -/
  hbl3 : ∀ {σ : L.Sentence}, theory ⊨ᵇ (prov σ ⟹ prov (prov σ))
  /-- **Löb diagonalization**: every sentence `σ` admits `ψ ↔ (prov ψ ⟹ σ)` in `theory`. -/
  loeb_diag : ∀ σ : L.Sentence, ∃ ψ : L.Sentence, theory ⊨ᵇ (ψ ⇔ (prov ψ ⟹ σ))

namespace HilbertBernaysProvability

private lemma models_imp_mp {L : Language.{u, v}} {T : L.Theory} {σ τ : L.Sentence}
    (h1 : T ⊨ᵇ (σ ⟹ τ)) (h2 : T ⊨ᵇ σ) : T ⊨ᵇ τ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have hM := h1.realize_sentence M
    rw [Sentence.realize_imp] at hM
    exact hM (h2.realize_sentence M)

/-- **Abstract Formalized Löb's Theorem**: for any `H : HilbertBernaysProvability L` and
`σ : L.Sentence`, `H.theory ⊨ᵇ H.prov (H.prov σ ⟹ σ) ⟹ H.prov σ`. -/
theorem formalized_loeb {L : Language.{u, v}} (H : HilbertBernaysProvability L)
    (σ : L.Sentence) :
    H.theory ⊨ᵇ (H.prov (H.prov σ ⟹ σ) ⟹ H.prov σ) := by
  obtain ⟨ψ, hdiag⟩ := H.loeb_diag σ
  have hψ_imp : H.theory ⊨ᵇ (ψ ⟹ (H.prov ψ ⟹ σ)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hd := hdiag.realize_sentence M; rw [Sentence.realize_iff] at hd; simpa using hd.mp
  have himp_ψ : H.theory ⊨ᵇ ((H.prov ψ ⟹ σ) ⟹ ψ) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hd := hdiag.realize_sentence M; rw [Sentence.realize_iff] at hd; simpa using hd.mpr
  have h1 := models_imp_mp H.hbl2 (H.hbl1 hψ_imp)
  have hψ_σ : H.theory ⊨ᵇ (H.prov ψ ⟹ H.prov σ) := Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_imp]; intro hpψ
    have h3 := (H.hbl3 (σ := ψ)).realize_sentence M; have h1M := h1.realize_sentence M
    have h2M := (H.hbl2 (σ := H.prov ψ) (τ := σ)).realize_sentence M
    simp only [Sentence.realize_imp] at h3 h1M h2M; exact h2M (h1M hpψ) (h3 hpψ)
  have hprop : H.theory ⊨ᵇ ((H.prov ψ ⟹ H.prov σ) ⟹ ((H.prov σ ⟹ σ) ⟹ (H.prov ψ ⟹ σ))) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      simp only [Sentence.realize_imp]; exact fun hab hbc ha ↦ hbc (hab ha)
  have hp_chain := models_imp_mp H.hbl2 (H.hbl1 (models_imp_mp hprop hψ_σ))
  have hp_back := models_imp_mp H.hbl2 (H.hbl1 himp_ψ)
  exact Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_imp]; intro hlob
    have hc := hp_chain.realize_sentence M; have hb := hp_back.realize_sentence M
    have hs := hψ_σ.realize_sentence M; simp only [Sentence.realize_imp] at hc hb hs
    exact hs (hb (hc hlob))

/-- **Abstract Löb's Rule**: if `H.theory ⊨ᵇ H.prov σ ⟹ σ`, then `H.theory ⊨ᵇ σ`. -/
theorem loeb_rule {L : Language.{u, v}} (H : HilbertBernaysProvability L) {σ : L.Sentence}
    (h : H.theory ⊨ᵇ (H.prov σ ⟹ σ)) : H.theory ⊨ᵇ σ :=
  models_imp_mp h (models_imp_mp (H.formalized_loeb σ) (H.hbl1 h))

/-- **Abstract Gödel's Second Incompleteness Theorem**: if `H.theory` is syntactically
consistent, then `¬ (H.theory ⊨ᵇ ∼(H.prov ⊥))`. -/
theorem godel2 {L : Language.{u, v}} (H : HilbertBernaysProvability L)
    (hcons : IsSyntacticallyConsistent H.theory) : ¬ (H.theory ⊨ᵇ ∼(H.prov ⊥)) := by
  intro hcon
  have himp : H.theory ⊨ᵇ (H.prov ⊥ ⟹ ⊥) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hc := hcon.realize_sentence M
    rw [Sentence.realize_not] at hc; rw [Sentence.realize_imp]; exact fun hp ↦ False.elim (hc hp)
  exact hcons ((hilbertProves_iff_models (T := H.theory) (σ := ⊥)).mpr (H.loeb_rule himp))

/-- Arithmetical realization of a unimodal formula `φ` inside `L.Sentence` via `val`. -/
def realizeModal {L : Language.{u, v}} {P : Type*} (H : HilbertBernaysProvability L)
    (val : P → L.Sentence) : UnimodalFormula P → L.Sentence
  | .var p => val p
  | .bot => ⊥
  | .imp φ ψ => H.realizeModal val φ ⟹ H.realizeModal val ψ
  | .box φ => H.prov (H.realizeModal val φ)

/-- Definitional equation unfolding `realizeModal`. -/
theorem realizeModal_def {L : Language.{u, v}} {P : Type*} (H : HilbertBernaysProvability L)
    (val : P → L.Sentence) (φ : UnimodalFormula P) :
    H.realizeModal val φ = UnimodalFormula.casesOn φ val ⊥
      (fun ψ χ ↦ H.realizeModal val ψ ⟹ H.realizeModal val χ)
      (fun ψ ↦ H.prov (H.realizeModal val ψ)) := by
  cases φ <;> rfl

@[simp] theorem realizeModal_var {L : Language.{u, v}} {P : Type*} (H : HilbertBernaysProvability L)
    (val : P → L.Sentence) (p : P) : H.realizeModal val (.var p) = val p := by rfl

@[simp] theorem realizeModal_imp {L : Language.{u, v}} {P : Type*} (H : HilbertBernaysProvability L)
    (val : P → L.Sentence) (φ ψ : UnimodalFormula P) :
    H.realizeModal val (φ.imp ψ) = (H.realizeModal val φ ⟹ H.realizeModal val ψ) := by rfl

@[simp] theorem realizeModal_box {L : Language.{u, v}} {P : Type*} (H : HilbertBernaysProvability L)
    (val : P → L.Sentence) (φ : UnimodalFormula P) :
    H.realizeModal val (UnimodalFormula.box φ) = H.prov (H.realizeModal val φ) := by rfl

private lemma realizeModal_isTautology {L : Language.{u, v}} {P : Type*}
    (H : HilbertBernaysProvability L) (val : P → L.Sentence)
    {φ : UnimodalFormula P} (ht : UnimodalFormula.IsTautology φ) :
    H.theory ⊨ᵇ H.realizeModal val φ := by
  rw [UnimodalFormula.isTautology_iff_forall_propEval] at ht
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  classical
  let vVar : P → Bool := fun p ↦ decide (M ⊨ val p)
  let vBox : UnimodalFormula P → Bool := fun ψ ↦ decide (M ⊨ H.prov (H.realizeModal val ψ))
  have hbool : ∀ ψ : UnimodalFormula P,
      (M ⊨ H.realizeModal val ψ) ↔ UnimodalFormula.propEval vVar vBox ψ = true := by
    intro ψ
    induction ψ with
    | var p => simp [vVar]
    | bot => simp [realizeModal, Sentence.Realize, Formula.Realize]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [realizeModal_imp, Sentence.realize_imp, UnimodalFormula.propEval_imp,
        Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
      rw [ih₁, ih₂]
      cases UnimodalFormula.propEval vVar vBox ψ₁ <;>
        cases UnimodalFormula.propEval vVar vBox ψ₂ <;> simp
    | box ψ => simp [vBox]
  exact (hbool φ).mpr (ht vVar vBox)

private lemma realizeModal_derivesKRule {L : Language.{u, v}} {P : Type*}
    (H : HilbertBernaysProvability L) (val : P → L.Sentence)
    {φ : UnimodalFormula P} (h : UnimodalFormula.DerivesKRule φ) :
    H.theory ⊨ᵇ H.realizeModal val φ := by
  induction h with
  | taut ht => exact H.realizeModal_isTautology val ht
  | axK α β => exact H.hbl2
  | mp _ _ ih₁ ih₂ => exact models_imp_mp ih₁ ih₂
  | nec _ ih => exact H.hbl1 ih

private lemma realizeModal_derivesK4 {L : Language.{u, v}} {P : Type*}
    (H : HilbertBernaysProvability L) (val : P → L.Sentence)
    {φ : UnimodalFormula P} (h : UnimodalFormula.DerivesK4 ∅ φ) :
    H.theory ⊨ᵇ H.realizeModal val φ := by
  induction h with
  | hyp hφ => exact hφ.elim
  | ofK hK =>
    exact H.realizeModal_derivesKRule val (UnimodalFormula.derivesK_empty_iff_derivesKRule.mp hK)
  | ax4 α => exact H.hbl3
  | axBox4 α => exact H.hbl1 H.hbl3
  | mp _ _ ih₁ ih₂ => exact models_imp_mp ih₁ ih₂

/-- **Arithmetical Soundness of $\mathbf{GL}$**: every theorem of `UnimodalFormula.DerivesGL ∅ φ`
holds semantically in `H.theory` under every sentence interpretation `val : P → L.Sentence`. -/
theorem arithmetical_soundness_GL {L : Language.{u, v}} {P : Type*}
    (H : HilbertBernaysProvability L) (val : P → L.Sentence)
    {φ : UnimodalFormula P} (h : UnimodalFormula.DerivesGL ∅ φ) :
    H.theory ⊨ᵇ H.realizeModal val φ := by
  induction h with
  | hyp hφ => exact hφ.elim
  | ofK4 hK4 => exact H.realizeModal_derivesK4 val hK4
  | axLoeb α => exact H.formalized_loeb (H.realizeModal val α)
  | axBoxLoeb α => exact H.hbl1 (H.formalized_loeb (H.realizeModal val α))
  | mp _ _ ih₁ ih₂ => exact models_imp_mp ih₁ ih₂

end HilbertBernaysProvability

private lemma models_mono {T₁ T₂ : Language.arithmetic.Theory} (hsub : T₁ ⊆ T₂)
    {σ : Language.arithmetic.Sentence} (h : T₁ ⊨ᵇ σ) : T₂ ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have : ↑M ⊨ T₁ := (Theory.model_iff T₁).mpr fun τ hτ ↦
      Theory.realize_sentence_of_mem T₂ (hsub hτ)
    exact h.realize_sentence M

private lemma realize_sentence_empty_iff {M : Type*} [Language.arithmetic.Structure M]
    (σ : Language.arithmetic.Sentence) :
    (M ⊨ σ) ↔ BoundedFormula.Realize (M := M) σ Empty.elim ![] := by
  have hε : (default : Empty → M) = Empty.elim := funext (fun x ↦ Empty.elim x)
  have hd : (default : Fin 0 → M) = ![] := funext fun i ↦ Fin.elim0 i
  rw [Sentence.Realize, Formula.Realize, hε, hd]

/-- Concrete `HilbertBernaysProvability Language.arithmetic` instance on any
`P : ArithTheoryPresentation` extending `peanoTheory` (`peanoTheory ⊆ P.theory` and
`peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`). -/
noncomputable def arithProvability (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)) :
    HilbertBernaysProvability Language.arithmetic where
  theory := P.theory
  prov σ := substNumeral P.provFormula (Arithmetic.encodeSentence σ)
  hbl1 h := models_mono hsub (P.models_provFormula_of_models h)
  hbl2 := models_mono hsub P.models_provFormula_mp
  hbl3 := models_mono hsub (P.models_provFormula_provFormula hPA _)
  loeb_diag σ := by
    let ψ : Language.arithmetic.BoundedFormula Empty 1 := P.provFormula ⟹ σ.substBound Fin.elim0
    obtain ⟨θ, hdiag⟩ := exists_pa_diagonal_fixedPoint ψ
    refine ⟨θ, models_mono hsub (Theory.models_sentence_iff.mpr fun M ↦ ?_)⟩
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hd := hdiag.realize_sentence M
    rw [Sentence.realize_iff] at hd ⊢
    refine hd.trans ?_
    rw [realize_substNumeral_iff, Sentence.realize_imp, realize_substNumeral_iff]
    simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_substBound]
    refine imp_congr Iff.rfl ?_
    have h0 : (fun i : Fin 0 ↦ (Fin.elim0 i : Language.arithmetic.Term _).realize
        (Sum.elim Empty.elim ![(Arithmetic.encodeSentence θ : M)])) = ![] :=
      funext fun i ↦ Fin.elim0 i
    rw [h0]
    exact (realize_sentence_empty_iff (M := M) σ).symm

@[simp] theorem arithProvability_prov (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (σ : Language.arithmetic.Sentence) :
    (arithProvability P hsub hPA).prov σ =
      substNumeral P.provFormula (Arithmetic.encodeSentence σ) := by rfl

@[simp] theorem arithProvability_theory (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)) :
    (arithProvability P hsub hPA).theory = P.theory := by rfl

private lemma peanoAxiom_imp_peanoPresentation :
    peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ peanoPresentation.axiomFormula) :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    rw [ArithTheoryPresentation.realize_all1_M]; intro x
    rw [BoundedFormula.realize_imp, peanoPresentation_def]; exact id

/-- Concrete `HilbertBernaysProvability` instance on `peanoPresentation`. -/
noncomputable def peanoHilbertBernaysProvability :
    HilbertBernaysProvability Language.arithmetic :=
  arithProvability peanoPresentation (by rw [peanoPresentation_def])
    peanoAxiom_imp_peanoPresentation

/-- Non-vacuity of `peanoHilbertBernaysProvability`: its theory is `peanoTheory` and is
syntactically consistent. -/
theorem peanoHilbertBernaysProvability_consistent :
    peanoHilbertBernaysProvability.theory = peanoTheory ∧
      IsSyntacticallyConsistent peanoHilbertBernaysProvability.theory := by
  refine ⟨by rw [peanoHilbertBernaysProvability, arithProvability_theory, peanoPresentation_def],
    ?_⟩
  rw [peanoHilbertBernaysProvability, arithProvability_theory, peanoPresentation_def]
  exact peanoTheory_isSyntacticallyConsistent

end HilbertBernays

/-! ### 3. Rosser's Witness-Comparison Trick and Consistency-Only Incompleteness -/

section RosserTrick

/-- Abstract **Rosser witness-comparison system** over a first-order language `L`: positive and
negative proof-witness predicates `witPos`, `witNeg`, bounded Rosser provability `rosserProv`,
completeness, $\Delta_0$-refutability, bounded witness-comparison laws, and a Rosser diagonal
sentence `R ↔ ∼rosserProv R`. -/
structure RosserProvability (L : Language.{u, v}) where
  /-- The underlying first-order theory. -/
  theory : L.Theory
  /-- Bounded predicate asserting that `n` witnesses a proof of `σ`. -/
  witPos : ℕ → L.Sentence → L.Sentence
  /-- Bounded predicate asserting that `n` witnesses a proof of `∼σ`. -/
  witNeg : ℕ → L.Sentence → L.Sentence
  /-- Bounded Rosser provability operator with counterproof comparison. -/
  rosserProv : L.Sentence → L.Sentence
  /-- Completeness for provable sentences. -/
  pos_complete : ∀ {σ : L.Sentence}, theory ⊨ᵇ σ → ∃ n : ℕ, theory ⊨ᵇ witPos n σ
  /-- Completeness for refutable sentences. -/
  neg_complete : ∀ {σ : L.Sentence}, theory ⊨ᵇ ∼σ → ∃ m : ℕ, theory ⊨ᵇ witNeg m σ
  /-- Refutability of every witness when `σ` is unprovable. -/
  pos_refute : ∀ {σ : L.Sentence}, ¬ (theory ⊨ᵇ σ) → ∀ n : ℕ, theory ⊨ᵇ ∼(witPos n σ)
  /-- Refutability of every witness when `∼σ` is unprovable. -/
  neg_refute : ∀ {σ : L.Sentence}, ¬ (theory ⊨ᵇ ∼σ) → ∀ m : ℕ, theory ⊨ᵇ ∼(witNeg m σ)
  /-- Bounded comparison (positive side). -/
  rosser_of_pos : ∀ {σ : L.Sentence} {n : ℕ},
    theory ⊨ᵇ witPos n σ → (∀ i : ℕ, i ≤ n → theory ⊨ᵇ ∼(witNeg i σ)) →
      theory ⊨ᵇ rosserProv σ
  /-- Bounded comparison (negative side). -/
  not_rosser_of_neg : ∀ {σ : L.Sentence} {m : ℕ},
    theory ⊨ᵇ witNeg m σ → (∀ i : ℕ, i ≤ m → theory ⊨ᵇ ∼(witPos i σ)) →
      theory ⊨ᵇ ∼(rosserProv σ)
  /-- Rosser diagonal fixed point `R ↔ ∼rosserProv R`. -/
  rosser_diag : ∃ R : L.Sentence, theory ⊨ᵇ (R ⇔ ∼(rosserProv R))

private lemma not_models_and_not {L : Language.{u, v}} {T : L.Theory}
    (hcons : IsSyntacticallyConsistent T) {σ : L.Sentence}
    (h1 : T ⊨ᵇ σ) (h2 : T ⊨ᵇ ∼σ) : False := by
  have hbot : T ⊨ᵇ (⊥ : L.Sentence) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hM1 := h1.realize_sentence M; have hM2 := h2.realize_sentence M
    rw [Sentence.realize_not] at hM2; exact False.elim (hM2 hM1)
  exact hcons ((hilbertProves_iff_models (T := T) (σ := ⊥)).mpr hbot)

/-- **Abstract Rosser First Incompleteness Theorem**: any `RosserProvability` whose theory is
syntactically consistent admits a semantically independent sentence (without $\omega$-consistency).
-/
theorem RosserProvability.exists_semanticallyIndependent {L : Language.{u, v}}
    (W : RosserProvability L) (hcons : IsSyntacticallyConsistent W.theory) :
    ∃ R : L.Sentence, W.theory.IsSemanticallyIndependent R := by
  obtain ⟨R, hdiag⟩ := W.rosser_diag
  refine ⟨R, ?_, ?_⟩
  · intro hR
    have hnR : ¬ (W.theory ⊨ᵇ ∼R) := fun hnR ↦ not_models_and_not hcons hR hnR
    obtain ⟨n, hwn⟩ := W.pos_complete hR
    have hros := W.rosser_of_pos hwn fun i _ ↦ W.neg_refute hnR i
    have hnros : W.theory ⊨ᵇ ∼(W.rosserProv R) := Theory.models_sentence_iff.mpr fun M ↦ by
      have hd := hdiag.realize_sentence M
      rw [Sentence.realize_iff] at hd; exact hd.mp (hR.realize_sentence M)
    exact not_models_and_not hcons hros hnros
  · intro hnR
    have hR : ¬ (W.theory ⊨ᵇ R) := fun hR ↦ not_models_and_not hcons hR hnR
    obtain ⟨m, hwm⟩ := W.neg_complete hnR
    have hnros := W.not_rosser_of_neg hwm fun i _ ↦ W.pos_refute hR i
    have hR' : W.theory ⊨ᵇ R := Theory.models_sentence_iff.mpr fun M ↦ by
      have hd := hdiag.realize_sentence M
      rw [Sentence.realize_iff] at hd; exact hd.mpr (hnros.realize_sentence M)
    exact not_models_and_not hcons hR' hnR

/-- Concrete `IsOrderDelta0` binary proof-witness predicate (`&0 = ⌈σ⌉, &1 = proof`) extracted
from `P.provFormula` via `isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory`. -/
noncomputable def posPrfDelta0 (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory P.isOrderSigma1_provFormula).choose

theorem posPrfDelta0_def (P : ArithTheoryPresentation) : posPrfDelta0 P =
    (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory P.isOrderSigma1_provFormula).choose :=
  by rfl

theorem isOrderDelta0_posPrfDelta0 (P : ArithTheoryPresentation) :
    (posPrfDelta0 P).IsOrderDelta0 :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provFormula).choose_spec.1

theorem peanoTheory_models_provFormula_iff_posPrfDelta0 (P : ArithTheoryPresentation) :
    peanoTheory ⊨ᵇ BoundedFormula.alls (P.provFormula ⇔ ∃' (posPrfDelta0 P)) :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provFormula).choose_spec.2

/-- Unary `IsOrderSigma1` formula asserting that the negation of `&0` is provable from `P`. -/
noncomputable def negProvFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (negCodeFormula ⊓ P.provFormula.substBound ![&1])

theorem negProvFormula_def (P : ArithTheoryPresentation) :
    negProvFormula P = ∃' (negCodeFormula ⊓ P.provFormula.substBound ![&1]) := by rfl

theorem isOrderSigma1_negProvFormula (P : ArithTheoryPresentation) :
    (negProvFormula P).IsOrderSigma1 :=
  (isOrderDelta0_negCodeFormula.isOrderSigma1.inf (P.isOrderSigma1_provFormula.substBound _)).ex

/-- Concrete `IsOrderDelta0` binary refutation-witness predicate (`&0 = ⌈σ⌉, &1 = proof`)
extracted from `negProvFormula P` via `isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory`. -/
noncomputable def negPrfDelta0 (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory (isOrderSigma1_negProvFormula P)).choose

theorem negPrfDelta0_def (P : ArithTheoryPresentation) : negPrfDelta0 P =
    (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
      (isOrderSigma1_negProvFormula P)).choose := by rfl

theorem isOrderDelta0_negPrfDelta0 (P : ArithTheoryPresentation) :
    (negPrfDelta0 P).IsOrderDelta0 :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    (isOrderSigma1_negProvFormula P)).choose_spec.1

theorem peanoTheory_models_negProvFormula_iff_negPrfDelta0 (P : ArithTheoryPresentation) :
    peanoTheory ⊨ᵇ BoundedFormula.alls (negProvFormula P ⇔ ∃' (negPrfDelta0 P)) :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    (isOrderSigma1_negProvFormula P)).choose_spec.2

/-- Concrete arithmetized Rosser provability predicate `P.rosserProvFormula`:
`∃ x, posPrfDelta0 P (&0, x) ∧ ∀ y ≤ x, ¬ negPrfDelta0 P (&0, y)`. -/
noncomputable def rosserProvFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' ((posPrfDelta0 P).substBound ![&0, &1] ⊓
    BoundedFormula.bdAllLe (&1) (∼((negPrfDelta0 P).substBound ![&0, &2])))

theorem rosserProvFormula_def (P : ArithTheoryPresentation) :
    rosserProvFormula P = ∃' ((posPrfDelta0 P).substBound ![&0, &1] ⊓
      BoundedFormula.bdAllLe (&1) (∼((negPrfDelta0 P).substBound ![&0, &2]))) := by rfl

private theorem realize_posPrfDelta0_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (∃ n : ℕ, (posPrfDelta0 P).Realize Empty.elim ![Arithmetic.encodeSentence σ, n]) ↔
      P.theory ⊨ᵇ σ := by
  have hmod := (Sentence.realize_alls _).mp
    ((peanoTheory_models_provFormula_iff_posPrfDelta0 P).realize_sentence ℕ)
      ![Arithmetic.encodeSentence σ]
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex] at hmod
  simp_rw [ArithTheoryPresentation.fin_snoc_1] at hmod
  exact hmod.symm.trans (P.realize_provFormula_iff_models σ)

private theorem realize_negProvFormula_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (negProvFormula P).Realize Empty.elim ![Arithmetic.encodeSentence σ] ↔ P.theory ⊨ᵇ ∼σ := by
  rw [negProvFormula_def, BoundedFormula.realize_ex]
  simp_rw [ArithTheoryPresentation.fin_snoc_1, BoundedFormula.realize_inf,
    ArithTheoryPresentation.realize_subst1_M, ArithTheoryPresentation.realize_bvar_M]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, realize_negCodeFormula_iff]
  constructor
  · rintro ⟨nc, rfl, hprov⟩
    have hnc : Nat.pair 3 (Nat.pair (Arithmetic.encodeSentence σ) (Nat.pair 0 0)) =
        Arithmetic.encodeSentence (∼σ) := by
      rw [← Arithmetic.negCode_def]; exact negCode_encodeBoundedFormula σ
    rw [hnc] at hprov; exact (P.realize_provFormula_iff_models (∼σ)).mp hprov
  · intro hmod
    refine ⟨Arithmetic.encodeSentence (∼σ), ?_, (P.realize_provFormula_iff_models (∼σ)).mpr hmod⟩
    rw [← Arithmetic.negCode_def]; exact negCode_encodeBoundedFormula σ

private theorem realize_negPrfDelta0_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (∃ m : ℕ, (negPrfDelta0 P).Realize Empty.elim ![Arithmetic.encodeSentence σ, m]) ↔
      P.theory ⊨ᵇ ∼σ := by
  have hmod := (Sentence.realize_alls _).mp
    ((peanoTheory_models_negProvFormula_iff_negPrfDelta0 P).realize_sentence ℕ)
      ![Arithmetic.encodeSentence σ]
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex] at hmod
  simp_rw [ArithTheoryPresentation.fin_snoc_1] at hmod
  exact hmod.symm.trans (realize_negProvFormula_nat_iff P σ)

private noncomputable def witPosSentence (P : ArithTheoryPresentation)
    (n : ℕ) (σ : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  (posPrfDelta0 P).substBound ![((Arithmetic.encodeSentence σ : ℕ) : _), (n : _)]

private noncomputable def witNegSentence (P : ArithTheoryPresentation)
    (n : ℕ) (σ : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  (negPrfDelta0 P).substBound ![((Arithmetic.encodeSentence σ : ℕ) : _), (n : _)]

private lemma realize_witPosSentence_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (n : ℕ)
    (σ : Language.arithmetic.Sentence) :
    (M ⊨ witPosSentence P n σ) ↔
      (posPrfDelta0 P).Realize Empty.elim ![(Arithmetic.encodeSentence σ : M), (n : M)] := by
  rw [witPosSentence, realize_sentence_empty_iff, ArithTheoryPresentation.realize_subst2_M]; simp

private lemma realize_witNegSentence_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (n : ℕ)
    (σ : Language.arithmetic.Sentence) :
    (M ⊨ witNegSentence P n σ) ↔
      (negPrfDelta0 P).Realize Empty.elim ![(Arithmetic.encodeSentence σ : M), (n : M)] := by
  rw [witNegSentence, realize_sentence_empty_iff, ArithTheoryPresentation.realize_subst2_M]; simp

private lemma realize_rosserProvFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (c : M) :
    (rosserProvFormula P).Realize Empty.elim ![c] ↔
      ∃ x : M, (posPrfDelta0 P).Realize Empty.elim ![c, x] ∧
        ∀ y ≤ x, ¬ (negPrfDelta0 P).Realize Empty.elim ![c, y] := by
  rw [rosserProvFormula_def, BoundedFormula.realize_ex]
  simp_rw [ArithTheoryPresentation.fin_snoc_1, BoundedFormula.realize_inf,
    ArithTheoryPresentation.realize_subst2_M, BoundedFormula.realize_bdAllLe,
    BoundedFormula.realize_not, ArithTheoryPresentation.realize_bvar_M]
  refine exists_congr fun x ↦ and_congr Iff.rfl ?_
  refine forall_congr' fun y ↦ imp_congr Iff.rfl ?_
  rw [ArithTheoryPresentation.fin_snoc_2, ArithTheoryPresentation.realize_subst2_M]; simp

private lemma exists_le_natCast_eq_of_le_natCast {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    {b : M} {n : ℕ} (hb : b ≤ (n : M)) : ∃ i ≤ n, b = (i : M) := by
  obtain ⟨i, rfl⟩ := mem_range_natCast_of_le_natCast hb
  exact ⟨i, Nat.cast_le.mp hb, rfl⟩

private lemma models_of_isOrderSigma1_nat {T : Language.arithmetic.Theory}
    (hsub : peanoTheory ⊆ T) {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsOrderSigma1) (hnat : ℕ ⊨ σ) : T ⊨ᵇ σ :=
  models_mono hsub (Theory.models_sentence_iff.mpr fun _ ↦ models_of_isOrderSigma1 hσ hnat)

/-- Concrete `RosserProvability Language.arithmetic` on ANY `P : ArithTheoryPresentation`
satisfying `peanoTheory ⊆ P.theory`, constructed with zero extra axioms via `posPrfDelta0 P`,
`negPrfDelta0 P`, `rosserProvFormula P`, `models_of_isOrderSigma1`, and initial-segment splitting
`exists_le_natCast_eq_of_le_natCast`. -/
noncomputable def arithRosserProvability (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory) : RosserProvability Language.arithmetic where
  theory := P.theory
  witPos := witPosSentence P
  witNeg := witNegSentence P
  rosserProv σ := substNumeral (rosserProvFormula P) (Arithmetic.encodeSentence σ)
  pos_complete {σ} hσ := by
    obtain ⟨n, hn⟩ := (realize_posPrfDelta0_nat_iff P σ).mpr hσ
    exact ⟨n, models_of_isOrderSigma1_nat hsub
      ((isOrderDelta0_posPrfDelta0 P).substBound _).isOrderSigma1
      ((realize_witPosSentence_iff P n σ).mpr (by simpa using hn))⟩
  neg_complete {σ} hnσ := by
    obtain ⟨m, hm⟩ := (realize_negPrfDelta0_nat_iff P σ).mpr hnσ
    exact ⟨m, models_of_isOrderSigma1_nat hsub
      ((isOrderDelta0_negPrfDelta0 P).substBound _).isOrderSigma1
      ((realize_witNegSentence_iff P m σ).mpr (by simpa using hm))⟩
  pos_refute {σ} hnot n :=
    models_of_isOrderSigma1_nat hsub
      ((isOrderDelta0_posPrfDelta0 P).substBound _).not.isOrderSigma1 <| by
      rw [Sentence.realize_not, realize_witPosSentence_iff]
      intro hn; exact hnot ((realize_posPrfDelta0_nat_iff P σ).mp ⟨n, by simpa using hn⟩)
  neg_refute {σ} hnot m :=
    models_of_isOrderSigma1_nat hsub
      ((isOrderDelta0_negPrfDelta0 P).substBound _).not.isOrderSigma1 <| by
      rw [Sentence.realize_not, realize_witNegSentence_iff]
      intro hm; exact hnot ((realize_negPrfDelta0_nat_iff P σ).mp ⟨m, by simpa using hm⟩)
  rosser_of_pos {σ} {n} hwPos hNeg :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      let _ := commSemiringOfPaMinus (↑M); let _ := linearOrderOfPaMinus (↑M)
      let _ := compatibleArithmeticOfPaMinus (↑M); let _ := isStrictOrderedRingOfPaMinus (↑M)
      let _ := canonicallyOrderedAddOfPaMinus (↑M); let _ := succAddOrderOfPaMinus (↑M)
      rw [realize_substNumeral_iff, realize_rosserProvFormula_M]
      refine ⟨(n : M), (realize_witPosSentence_iff P n σ).mp (hwPos.realize_sentence M), ?_⟩
      intro y hy; obtain ⟨i, hi, rfl⟩ := exists_le_natCast_eq_of_le_natCast hy
      have hMi := (hNeg i hi).realize_sentence M
      rw [Sentence.realize_not, realize_witNegSentence_iff] at hMi; exact hMi
  not_rosser_of_neg {σ} {m} hwNeg hPos :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      let _ := commSemiringOfPaMinus (↑M); let _ := linearOrderOfPaMinus (↑M)
      let _ := compatibleArithmeticOfPaMinus (↑M); let _ := isStrictOrderedRingOfPaMinus (↑M)
      let _ := canonicallyOrderedAddOfPaMinus (↑M); let _ := succAddOrderOfPaMinus (↑M)
      rw [Sentence.realize_not, realize_substNumeral_iff, realize_rosserProvFormula_M]
      rintro ⟨x, hxPos, hxNeg⟩
      rcases le_total x (m : M) with hxm | hmx
      · obtain ⟨i, hi, rfl⟩ := exists_le_natCast_eq_of_le_natCast hxm
        have hMi := (hPos i hi).realize_sentence M
        rw [Sentence.realize_not, realize_witPosSentence_iff] at hMi; exact hMi hxPos
      · exact hxNeg (m : M) hmx ((realize_witNegSentence_iff P m σ).mp (hwNeg.realize_sentence M))
  rosser_diag := by
    obtain ⟨R, hdiag⟩ := exists_pa_diagonal_fixedPoint (∼(rosserProvFormula P))
    refine ⟨R, models_mono hsub (Theory.models_sentence_iff.mpr fun M ↦ ?_)⟩
    let _ := commSemiringOfPaMinus (↑M); let _ := linearOrderOfPaMinus (↑M)
    let _ := compatibleArithmeticOfPaMinus (↑M)
    have hd := hdiag.realize_sentence M
    rw [Sentence.realize_iff] at hd ⊢
    refine hd.trans ?_
    rw [realize_substNumeral_iff, BoundedFormula.realize_not, Sentence.realize_not,
      realize_substNumeral_iff]

@[simp] theorem arithRosserProvability_theory (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory) : (arithRosserProvability P hsub).theory = P.theory := by rfl

@[simp] theorem arithRosserProvability_rosserProv (P : ArithTheoryPresentation)
    (hsub : peanoTheory ⊆ P.theory) (σ : Language.arithmetic.Sentence) :
    (arithRosserProvability P hsub).rosserProv σ =
      substNumeral (rosserProvFormula P) (Arithmetic.encodeSentence σ) := by rfl

/-- **Rosser's First Incompleteness Theorem (Consistency-Only)**: ANY `P : ArithTheoryPresentation`
extending `peanoTheory` that is syntactically consistent admits a semantically independent
sentence `R` (without assuming $\omega$-consistency). -/
theorem rosserSentence_independent_consistentOnly {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory) (hcons : IsSyntacticallyConsistent P.theory) :
    ∃ R : Language.arithmetic.Sentence, P.theory.IsSemanticallyIndependent R :=
  (arithRosserProvability P hsub).exists_semanticallyIndependent hcons

/-- **Concrete Non-$\omega$-Consistent Separation Witness**: `PA + ¬Con(PA)` is syntactically
consistent yet not $\omega$-consistent, and `rosserSentence_independent_consistentOnly` constructs
an independent Rosser sentence for it. -/
theorem peano_not_conSentence_rosser_independent :
    let P := peanoPresentation.addSentence (∼peanoPresentation.conSentence)
    IsSyntacticallyConsistent P.theory ∧
      ¬ P.theory.OmegaConsistent ∧
      ∃ R : Language.arithmetic.Sentence, P.theory.IsSemanticallyIndependent R := by
  intro P
  have hPtheory : P.theory = insert (∼peanoPresentation.conSentence) peanoTheory := by
    simp [P, ArithTheoryPresentation.addSentence_def, peanoPresentation_def]
  obtain ⟨hsat, hnω⟩ := not_omegaConsistent_peano_not_conSentence
  have hcons : IsSyntacticallyConsistent P.theory :=
    hPtheory ▸ PaperLib.FirstOrder.Language.Theory.IsSatisfiable.isSyntacticallyConsistent hsat
  have hsub : peanoTheory ⊆ P.theory := by rw [hPtheory]; exact Set.subset_insert _ _
  refine ⟨hcons, hPtheory ▸ hnω, rosserSentence_independent_consistentOnly hsub hcons⟩

end RosserTrick

end PaperLib.Logic.EliasHajekSambin
