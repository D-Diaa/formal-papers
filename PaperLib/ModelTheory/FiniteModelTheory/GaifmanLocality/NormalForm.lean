/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.GaifmanLocality.SeparatedSplit

import Mathlib.Tactic.FinCases

/-!
# Gaifman's Locality Theorem (Syntactic Normal Form)

This module proves Gaifman's locality theorem over any finite relational signature `L` (with no
function symbols), presented by a finite enumeration `rels : List (Σ n, L.Relations n)`:

1. `elimExistsLocal` (`realize_elimExistsLocal_iff`, `isBoolComb_elimExistsLocal`): computable
   elimination of an existential quantifier in front of an `r`-local formula into a Boolean
   combination of `r`-local formulas, `(7r + 3)`-local formulas, and basic local sentences of
   radius `2r + 1` and threshold `1 ≤ q ≤ k + 1`.
2. `gaifmanNormalForm` (`realize_gaifmanNormalForm_iff`, `isBoolComb_gaifmanNormalForm`): computable
   reduction of every `k`-variable formula `φ` of quantifier rank at most `ν` to a logically
   equivalent Boolean combination of `r`-local formulas around `Fin k` and basic local sentences
   with explicit bounds `r ≤ gaifmanRadius ν = (7^ν - 1)/2 ≤ 7^ν` and `1 ≤ q ≤ k + ν`.
3. `gaifmanSentenceNormalForm` (`realize_gaifmanSentenceNormalForm_iff`,
   `isBoolComb_gaifmanSentenceNormalForm`): computable sentence normal form when `L` has no `0`-ary
   relation symbols, reducing `φ : L.Sentence` to a Boolean combination of basic local sentences
   with `r ≤ gaifmanRadius ν` and `1 ≤ q ≤ ν`.

All results hold across all `L`-structures (finite or infinite, and empty when `k = 0`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.FirstOrder.Language.IsBoolComb`: closure of a class of formulas under `⊥`, `⟹`, and
  derived Boolean connectives.
* `PaperLib.FirstOrder.Language.IsGaifmanAtom`: bounded-radius and bounded-threshold Gaifman normal
  form atoms.
* `PaperLib.FirstOrder.Language.gaifmanRadius`: explicit Gaifman locality radius `(7^ν - 1) / 2`.
* `PaperLib.FirstOrder.Language.elimExistsLocal`,
  `PaperLib.FirstOrder.Language.realize_elimExistsLocal_iff`,
  `PaperLib.FirstOrder.Language.isBoolComb_elimExistsLocal`.
* `PaperLib.FirstOrder.Language.gaifmanNormalForm`,
  `PaperLib.FirstOrder.Language.realize_gaifmanNormalForm_iff`,
  `PaperLib.FirstOrder.Language.isBoolComb_gaifmanNormalForm`,
  `PaperLib.FirstOrder.Language.isBoolComb_gaifmanNormalForm_pow`.
* `PaperLib.FirstOrder.Language.evalEmpty`,
  `PaperLib.FirstOrder.Language.realize_evalEmpty`,
  `PaperLib.FirstOrder.Language.IsBasicLocalSentenceAtom`,
  `PaperLib.FirstOrder.Language.gaifmanSentenceNormalForm`,
  `PaperLib.FirstOrder.Language.realize_gaifmanSentenceNormalForm_iff`,
  `PaperLib.FirstOrder.Language.isBoolComb_gaifmanSentenceNormalForm`,
  `PaperLib.FirstOrder.Language.isBoolComb_gaifmanSentenceNormalForm_pow`.

## References

* H. Gaifman (1982), *On local and non-local properties*, in
  *Proceedings of the Herbrand Symposium*, Studies in Logic and the Foundations of Mathematics
  **107**, North-Holland, pp. 105–135, `doi:10.1016/s0049-237x(08)71879-2`.
* L. Libkin (2004), *Elements of Finite Model Theory*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-662-07003-1`, Chapter 4 (Theorem 4.22).
-/

public section

universe u v w u'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Boolean Combinations and Gaifman Normal Form Atoms -/

section BooleanCombinations

/-- The closure of an atomic formula predicate `P : L.Formula α → Prop` under `⊥` and `⟹`
(hence all finite propositional connectives `⊤`, `∼`, `⊓`, `⊔`, `listInf`, `listSup`). -/
inductive IsBoolComb {L : Language.{u, v}} {α : Type u'} (P : L.Formula α → Prop) :
    L.Formula α → Prop
  | atom {φ} : P φ → IsBoolComb P φ
  | falsum : IsBoolComb P ⊥
  | imp {φ₁ φ₂} : IsBoolComb P φ₁ → IsBoolComb P φ₂ → IsBoolComb P (φ₁ ⟹ φ₂)

/-- Monotonicity of `IsBoolComb` in the atom predicate `P`. -/
theorem IsBoolComb.mono {L : Language.{u, v}} {α : Type u'} {P Q : L.Formula α → Prop}
    (hPQ : ∀ φ, P φ → Q φ) {φ : L.Formula α} (h : IsBoolComb P φ) : IsBoolComb Q φ := by
  induction h with
  | atom hp => exact .atom (hPQ _ hp)
  | falsum => exact .falsum
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

/-- `⊤` belongs to `IsBoolComb P`. -/
theorem IsBoolComb.top {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop} :
    IsBoolComb P (⊤ : L.Formula α) :=
  .imp .falsum .falsum

/-- Negation preserves `IsBoolComb P`. -/
theorem IsBoolComb.not {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop}
    {φ : L.Formula α} (h : IsBoolComb P φ) : IsBoolComb P (∼φ) :=
  .imp h .falsum

/-- Conjunction preserves `IsBoolComb P`. -/
theorem IsBoolComb.inf {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop}
    {φ₁ φ₂ : L.Formula α} (h₁ : IsBoolComb P φ₁) (h₂ : IsBoolComb P φ₂) :
    IsBoolComb P (φ₁ ⊓ φ₂) :=
  (h₁.imp h₂.not).not

/-- Disjunction preserves `IsBoolComb P`. -/
theorem IsBoolComb.sup {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop}
    {φ₁ φ₂ : L.Formula α} (h₁ : IsBoolComb P φ₁) (h₂ : IsBoolComb P φ₂) :
    IsBoolComb P (φ₁ ⊔ φ₂) :=
  h₁.not.imp h₂

/-- Finite list conjunction preserves `IsBoolComb P`. -/
theorem IsBoolComb.listInf {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop}
    {l : List (L.Formula α)} (hl : ∀ φ ∈ l, IsBoolComb P φ) :
    IsBoolComb P (BoundedFormula.listInf l) := by
  induction l with
  | nil => exact .top
  | cons φ rest ih =>
    exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

/-- Finite list disjunction preserves `IsBoolComb P`. -/
theorem IsBoolComb.listSup {L : Language.{u, v}} {α : Type u'} {P : L.Formula α → Prop}
    {l : List (L.Formula α)} (hl : ∀ φ ∈ l, IsBoolComb P φ) :
    IsBoolComb P (BoundedFormula.listSup l) := by
  induction l with
  | nil => exact .falsum
  | cons φ rest ih =>
    exact (hl φ List.mem_cons_self).sup (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

/-- An `L.Formula (Fin k)` is a Gaifman normal form atom with radius bound `rBound` and
threshold bound `qBound` if it is either an `r`-local formula around `Fin k` (`r ≤ rBound`) or
the free-variable lift of a basic local sentence of radius `r ≤ rBound` and threshold
`1 ≤ q ≤ qBound`. -/
@[expose] def IsGaifmanAtom {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (k rBound qBound : ℕ) (φ : L.Formula (Fin k)) : Prop :=
  (∃ r ≤ rBound, IsLocalFormula rels k r φ) ∨
    (∃ (r q : ℕ) (σ : L.Sentence), r ≤ rBound ∧ 1 ≤ q ∧ q ≤ qBound ∧
      IsBasicLocalSentence rels r q σ ∧ φ = BoundedFormula.relabel Empty.elim σ)

/-- Monotonicity of `IsGaifmanAtom` in `rBound` and `qBound`. -/
theorem isGaifmanAtom_mono {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    {k r₁ r₂ q₁ q₂ : ℕ} (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) {φ : L.Formula (Fin k)}
    (h : IsGaifmanAtom rels k r₁ q₁ φ) : IsGaifmanAtom rels k r₂ q₂ φ := by
  rcases h with ⟨r, hr1, hloc⟩ | ⟨r, q, σ, hr1, hq1, hq2, hbls, hσ⟩
  · exact Or.inl ⟨r, hr1.trans hr, hloc⟩
  · exact Or.inr ⟨r, q, σ, hr1.trans hr, hq1, hq2.trans hq, hbls, hσ⟩

end BooleanCombinations

/-! ### Internal Abstract Syntax and Computable DNF -/

section InternalDNF

private inductive GaifmanAtom (L : Language.{u, v}) (k : ℕ) where
  | localFormula (r : ℕ) (ψ : L.Formula (Fin k))
  | basicLocal (r q : ℕ) (θ : L.Formula (Fin 1))

private inductive BoolFormula (α : Type*) where
  | atom (a : α)
  | falsum
  | imp (φ ψ : BoolFormula α)

namespace BoolFormula

private def not {α : Type*} (φ : BoolFormula α) : BoolFormula α := .imp φ .falsum

private def top {α : Type*} : BoolFormula α := .imp .falsum .falsum

private def inf {α : Type*} (φ ψ : BoolFormula α) : BoolFormula α := not (.imp φ (not ψ))

private def sup {α : Type*} (φ ψ : BoolFormula α) : BoolFormula α := .imp (not φ) ψ

private def listInf {α : Type*} : List (BoolFormula α) → BoolFormula α
  | [] => top
  | φ :: rest => inf φ (listInf rest)

private def listSup {α : Type*} : List (BoolFormula α) → BoolFormula α
  | [] => .falsum
  | φ :: rest => sup φ (listSup rest)

private def eval {α : Type*} (v : α → Prop) : BoolFormula α → Prop
  | .atom a => v a
  | .falsum => False
  | .imp φ ψ => eval v φ → eval v ψ

@[simp] private theorem eval_not {α : Type*} (v : α → Prop) (φ : BoolFormula α) :
    eval v (not φ) ↔ ¬ eval v φ := by simp [not, eval]

@[simp] private theorem eval_top {α : Type*} (v : α → Prop) :
    eval v top ↔ True := by simp [top, eval]

@[simp] private theorem eval_inf {α : Type*} (v : α → Prop) (φ ψ : BoolFormula α) :
    eval v (inf φ ψ) ↔ eval v φ ∧ eval v ψ := by
  simp only [inf, eval_not, eval]; tauto

@[simp] private theorem eval_sup {α : Type*} (v : α → Prop) (φ ψ : BoolFormula α) :
    eval v (sup φ ψ) ↔ eval v φ ∨ eval v ψ := by
  simp only [sup, eval, eval_not]; tauto

@[simp] private theorem eval_listInf {α : Type*} (v : α → Prop) :
    ∀ l : List (BoolFormula α), eval v (listInf l) ↔ ∀ φ ∈ l, eval v φ
  | [] => by simp [listInf]
  | φ :: rest => by simp [listInf, eval_listInf v rest]

@[simp] private theorem eval_listSup {α : Type*} (v : α → Prop) :
    ∀ l : List (BoolFormula α), eval v (listSup l) ↔ ∃ φ ∈ l, eval v φ
  | [] => by simp [listSup, eval]
  | φ :: rest => by simp [listSup, eval_listSup v rest]

private def allAtoms {α : Type*} (P : α → Prop) : BoolFormula α → Prop
  | .atom a => P a
  | .falsum => True
  | .imp φ ψ => allAtoms P φ ∧ allAtoms P ψ

private theorem allAtoms_mono {α : Type*} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {b : BoolFormula α}, allAtoms P b → allAtoms Q b
  | .atom a, h => hPQ a h
  | .falsum, _ => trivial
  | .imp _ _, h => ⟨allAtoms_mono hPQ h.1, allAtoms_mono hPQ h.2⟩

private theorem allAtoms_not {α : Type*} {P : α → Prop} {φ : BoolFormula α}
    (h : allAtoms P φ) : allAtoms P (not φ) := ⟨h, trivial⟩

private theorem allAtoms_top {α : Type*} {P : α → Prop} : allAtoms P (top : BoolFormula α) :=
  ⟨trivial, trivial⟩

private theorem allAtoms_inf {α : Type*} {P : α → Prop} {φ ψ : BoolFormula α}
    (hφ : allAtoms P φ) (hψ : allAtoms P ψ) : allAtoms P (inf φ ψ) :=
  allAtoms_not ⟨hφ, allAtoms_not hψ⟩

private theorem allAtoms_sup {α : Type*} {P : α → Prop} {φ ψ : BoolFormula α}
    (hφ : allAtoms P φ) (hψ : allAtoms P ψ) : allAtoms P (sup φ ψ) :=
  ⟨allAtoms_not hφ, hψ⟩

private theorem allAtoms_listInf {α : Type*} {P : α → Prop} :
    ∀ {l : List (BoolFormula α)}, (∀ b ∈ l, allAtoms P b) → allAtoms P (listInf l)
  | [], _ => allAtoms_top
  | b :: _, hl =>
    allAtoms_inf (hl b List.mem_cons_self)
      (allAtoms_listInf fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))

private theorem allAtoms_listSup {α : Type*} {P : α → Prop} :
    ∀ {l : List (BoolFormula α)}, (∀ b ∈ l, allAtoms P b) → allAtoms P (listSup l)
  | [], _ => trivial
  | b :: _, hl =>
    allAtoms_sup (hl b List.mem_cons_self)
      (allAtoms_listSup fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))

mutual
private def dnf {α : Type*} : BoolFormula α → List (List α × List α)
  | .atom a => [([a], [])]
  | .falsum => []
  | .imp φ ψ => negDnf φ ++ dnf ψ

private def negDnf {α : Type*} : BoolFormula α → List (List α × List α)
  | .atom a => [([], [a])]
  | .falsum => [([], [])]
  | .imp φ ψ =>
    (dnf φ).flatMap fun c₁ ↦ (negDnf ψ).map fun c₂ ↦ (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2)
end

private def evalClause {α : Type*} (v : α → Prop) (c : List α × List α) : Prop :=
  (∀ a ∈ c.1, v a) ∧ (∀ a ∈ c.2, ¬ v a)

private def evalDNF {α : Type*} (v : α → Prop) (cs : List (List α × List α)) : Prop :=
  ∃ c ∈ cs, evalClause v c

mutual
private theorem evalDNF_dnf {α : Type*} (v : α → Prop) :
    ∀ φ : BoolFormula α, evalDNF v (dnf φ) ↔ eval v φ
  | .atom a => by simp [dnf, evalDNF, evalClause, eval]
  | .falsum => by simp [dnf, evalDNF, eval]
  | .imp φ ψ => by
    have h₁ := evalDNF_negDnf v φ
    have h₂ := evalDNF_dnf v ψ
    simp only [dnf, evalDNF, List.mem_append, eval]
    constructor
    · rintro ⟨c, hc | hc, hcval⟩ hφ
      · exact absurd hφ (h₁.mp ⟨c, hc, hcval⟩)
      · exact h₂.mp ⟨c, hc, hcval⟩
    · intro h
      by_cases hφ : eval v φ
      · obtain ⟨c, hc, hcval⟩ := h₂.mpr (h hφ); exact ⟨c, Or.inr hc, hcval⟩
      · obtain ⟨c, hc, hcval⟩ := h₁.mpr hφ; exact ⟨c, Or.inl hc, hcval⟩

private theorem evalDNF_negDnf {α : Type*} (v : α → Prop) :
    ∀ φ : BoolFormula α, evalDNF v (negDnf φ) ↔ ¬ eval v φ
  | .atom a => by simp [negDnf, evalDNF, evalClause, eval]
  | .falsum => by simp [negDnf, evalDNF, evalClause, eval]
  | .imp φ ψ => by
    have h₁ := evalDNF_dnf v φ
    have h₂ := evalDNF_negDnf v ψ
    simp only [negDnf, evalDNF, List.mem_flatMap, List.mem_map, evalClause, eval]
    constructor
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hpos, hneg⟩ h
      have hc₁v : evalClause v c₁ := ⟨fun a ha ↦ hpos a (List.mem_append_left _ ha),
        fun a ha ↦ hneg a (List.mem_append_left _ ha)⟩
      have hc₂v : evalClause v c₂ := ⟨fun a ha ↦ hpos a (List.mem_append_right _ ha),
        fun a ha ↦ hneg a (List.mem_append_right _ ha)⟩
      exact h₂.mp ⟨c₂, hc₂, hc₂v⟩ (h (h₁.mp ⟨c₁, hc₁, hc₁v⟩))
    · intro h
      have hφ : eval v φ := by by_contra hn; exact h fun h' ↦ absurd h' hn
      obtain ⟨c₁, hc₁, hpos₁, hneg₁⟩ := h₁.mpr hφ
      obtain ⟨c₂, hc₂, hpos₂, hneg₂⟩ := h₂.mpr (fun hψ ↦ h fun _ ↦ hψ)
      refine ⟨(c₁.1 ++ c₂.1, c₁.2 ++ c₂.2), ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha <;> [exact hpos₁ a ha; exact hpos₂ a ha]
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha <;> [exact hneg₁ a ha; exact hneg₂ a ha]
end

mutual
private theorem allAtoms_dnf {α : Type*} {P : α → Prop} :
    ∀ {φ : BoolFormula α}, allAtoms P φ →
      ∀ c ∈ dnf φ, (∀ a ∈ c.1, P a) ∧ (∀ a ∈ c.2, P a)
  | .atom _, h, _, hc => by
    simp only [dnf, List.mem_singleton] at hc; subst hc; simp only [allAtoms] at h
    exact ⟨fun _ hx ↦ (List.mem_singleton.mp hx) ▸ h, fun _ hx ↦ False.elim (List.not_mem_nil hx)⟩
  | .falsum, _, _, hc => by simp [dnf] at hc
  | .imp _ _, h, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact allAtoms_negDnf h.1 c hc
    · exact allAtoms_dnf h.2 c hc

private theorem allAtoms_negDnf {α : Type*} {P : α → Prop} :
    ∀ {φ : BoolFormula α}, allAtoms P φ →
      ∀ c ∈ negDnf φ, (∀ a ∈ c.1, P a) ∧ (∀ a ∈ c.2, P a)
  | .atom _, h, _, hc => by
    simp only [negDnf, List.mem_singleton] at hc; subst hc; simp only [allAtoms] at h
    exact ⟨fun _ hx ↦ False.elim (List.not_mem_nil hx), fun _ hx ↦ (List.mem_singleton.mp hx) ▸ h⟩
  | .falsum, _, _, hc => by
    simp only [negDnf, List.mem_singleton] at hc; subst hc
    exact ⟨fun _ hx ↦ False.elim (List.not_mem_nil hx), fun _ hx ↦ False.elim (List.not_mem_nil hx)⟩
  | .imp _ _, h, _, hc => by
    simp only [negDnf, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    have h₁ := allAtoms_dnf h.1 c₁ hc₁; have h₂ := allAtoms_negDnf h.2 c₂ hc₂
    refine ⟨?_, ?_⟩
    · intro a ha; rcases List.mem_append.mp ha with ha | ha <;> [exact h₁.1 a ha; exact h₂.1 a ha]
    · intro a ha; rcases List.mem_append.mp ha with ha | ha <;> [exact h₁.2 a ha; exact h₂.2 a ha]
end

end BoolFormula

private def GaifmanAtom.toFormula {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    {k : ℕ} : GaifmanAtom L k → L.Formula (Fin k)
  | .localFormula r ψ => ballRelativize rels r ψ
  | .basicLocal r q θ => BoundedFormula.relabel Empty.elim (basicLocalSentence rels r q θ)

private def GaifmanAtom.BoundedBy {L : Language.{u, v}} (rBound qBound : ℕ) {k : ℕ} :
    GaifmanAtom L k → Prop
  | .localFormula r _ => r ≤ rBound
  | .basicLocal r q _ => r ≤ rBound ∧ 1 ≤ q ∧ q ≤ qBound

private theorem GaifmanAtom.boundedBy_mono {L : Language.{u, v}} {r₁ r₂ q₁ q₂ k : ℕ}
    (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) :
    ∀ a : GaifmanAtom L k, a.BoundedBy r₁ q₁ → a.BoundedBy r₂ q₂
  | .localFormula _ _, h => h.trans hr
  | .basicLocal _ _ _, h => ⟨h.1.trans hr, h.2.1, h.2.2.trans hq⟩

private theorem GaifmanAtom.isGaifmanAtom_of_boundedBy {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {rBound qBound k : ℕ} :
    ∀ a : GaifmanAtom L k, a.BoundedBy rBound qBound →
      IsGaifmanAtom rels k rBound qBound (a.toFormula rels)
  | .localFormula r ψ, hr => Or.inl ⟨r, hr, ψ, rfl⟩
  | .basicLocal r q θ, ⟨hr, hq1, hq2⟩ =>
    Or.inr ⟨r, q, basicLocalSentence rels r q θ, hr, hq1, hq2, ⟨hq1, θ, rfl⟩, rfl⟩

private def BoolFormula.toFormula {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    {k : ℕ} : BoolFormula (GaifmanAtom L k) → L.Formula (Fin k)
  | .atom a => a.toFormula rels
  | .falsum => ⊥
  | .imp φ₁ φ₂ => (toFormula rels φ₁).imp (toFormula rels φ₂)

private theorem BoolFormula.realize_toFormula_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (rels : List (Σ n, L.Relations n)) {k : ℕ} (a : Fin k → M) :
    ∀ b : BoolFormula (GaifmanAtom L k),
      Formula.Realize (b.toFormula rels) a ↔
        b.eval (fun g ↦ Formula.Realize (g.toFormula rels) a)
  | .atom g => Iff.rfl
  | .falsum => by simp [BoolFormula.toFormula, BoolFormula.eval]
  | .imp b₁ b₂ => by
    simp only [BoolFormula.toFormula, BoolFormula.eval, Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr (realize_toFormula_iff rels a b₁) (realize_toFormula_iff rels a b₂)

private theorem BoolFormula.isBoolComb_toFormula {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {rBound qBound k : ℕ} :
    ∀ {b : BoolFormula (GaifmanAtom L k)},
      b.allAtoms (GaifmanAtom.BoundedBy rBound qBound) →
      IsBoolComb (IsGaifmanAtom rels k rBound qBound) (b.toFormula rels)
  | .atom g, hg => .atom (GaifmanAtom.isGaifmanAtom_of_boundedBy rels g hg)
  | .falsum, _ => .falsum
  | .imp _ _, h => .imp (isBoolComb_toFormula rels h.1) (isBoolComb_toFormula rels h.2)

@[simp] private theorem realize_relabel_empty_sentence {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (σ : L.Sentence) (a : Fin k → M) :
    Formula.Realize (BoundedFormula.relabel Empty.elim σ) a ↔ M ⊨ σ := by
  simp only [Formula.Realize, Sentence.Realize, BoundedFormula.realize_relabel]
  rw [Subsingleton.elim (Sum.elim a ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ Empty.elim) default,
    Subsingleton.elim ((default : Fin 0 → M) ∘ (Fin.natAdd 0 : Fin 0 → Fin (0 + 0))) default]

end InternalDNF

/-! ### Quantifier-Rank Radius and Existential Elimination -/

section RadiusAndElim

/-- Explicit Gaifman locality radius `r_ν = (7^ν - 1) / 2` for formulas of quantifier rank `ν`.
-/
@[expose] def gaifmanRadius (ν : ℕ) : ℕ :=
  (7 ^ ν - 1) / 2

/-- Base case `gaifmanRadius 0 = 0`. -/
@[simp] theorem gaifmanRadius_zero : gaifmanRadius 0 = 0 := rfl

private theorem pow_seven_mod_two : ∀ ν : ℕ, 7 ^ ν % 2 = 1
  | 0 => rfl
  | ν + 1 => by have := pow_seven_mod_two ν; rw [Nat.pow_succ]; omega

/-- Recurrence `gaifmanRadius (ν + 1) = 7 * gaifmanRadius ν + 3`. -/
@[simp] theorem gaifmanRadius_succ (ν : ℕ) :
    gaifmanRadius (ν + 1) = 7 * gaifmanRadius ν + 3 := by
  have := pow_seven_mod_two ν; have := Nat.one_le_pow ν 7 (by omega)
  simp only [gaifmanRadius]; rw [Nat.pow_succ]; omega

/-- Upper bound `gaifmanRadius ν ≤ 7 ^ ν`. -/
theorem gaifmanRadius_le_pow (ν : ℕ) : gaifmanRadius ν ≤ 7 ^ ν :=
  (Nat.div_le_self (7 ^ ν - 1) 2).trans (Nat.sub_le (7 ^ ν) 1)

/-- Monotonicity of `gaifmanRadius`. -/
theorem gaifmanRadius_mono {ν₁ ν₂ : ℕ} (h : ν₁ ≤ ν₂) :
    gaifmanRadius ν₁ ≤ gaifmanRadius ν₂ :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1)

/-- Nested radius bound `2 * gaifmanRadius ν + 1 ≤ gaifmanRadius (ν + 1)`. -/
theorem two_mul_gaifmanRadius_add_one_le (ν : ℕ) :
    2 * gaifmanRadius ν + 1 ≤ gaifmanRadius (ν + 1) := by rw [gaifmanRadius_succ]; omega

private def toBoundedOne {L : Language.{u, v}} (k : ℕ) (φ : L.Formula (Fin (k + 1))) :
    L.BoundedFormula (Fin k) 1 :=
  BoundedFormula.relabel (n := 1) (Fin.snoc Sum.inl (Sum.inr 0)) φ

private theorem realize_toBoundedOne {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.Formula (Fin (k + 1))) (a : Fin k → M) (b : M) :
    (toBoundedOne k φ).Realize a ![b] ↔ Formula.Realize φ (Fin.snoc a b) := by
  simp only [toBoundedOne, BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : (![b] ∘ (Fin.natAdd 1 : Fin 0 → Fin (1 + 0))) = default := Subsingleton.elim _ _
  have h2 : (Sum.elim a (![b] ∘ Fin.castAdd 0) ∘ Fin.snoc Sum.inl (Sum.inr 0)) =
      Fin.snoc a b := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  rw [h1, h2]

/-- Existentially quantify the last free variable `Fin.last k` of `φ : L.Formula (Fin (k + 1))`. -/
def exLast {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin (k + 1))) :
    L.Formula (Fin k) :=
  (toBoundedOne k φ).ex

/-- Semantic characterization of `exLast`. -/
@[simp, grind =]
theorem realize_exLast {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) (a : Fin k → M) :
    Formula.Realize (exLast φ) a ↔ ∃ b : M, Formula.Realize φ (Fin.snoc a b) := by
  simp only [exLast, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun b ↦ ?_
  have hsnoc : Fin.snoc (α := fun _ ↦ M) (n := 0) default b = ![b] := by
    ext i; fin_cases i; rfl
  rw [hsnoc]; exact realize_toBoundedOne φ a b

private def nearRaw {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (k r : ℕ) (α : L.Formula (Fin (k + 1))) : L.Formula (Fin k) :=
  BoundedFormula.ex
    (gaifmanTupleDistFormula rels k (2 * r + 1) ⊓ toBoundedOne k (ballRelativize rels r α))

private def locRaw {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (k r m : ℕ) (δ : L.Formula (Fin 1)) : L.Formula (Fin k) :=
  let r' := 2 * r + 1
  BoundedFormula.exs
    ((BoundedFormula.listInf ((List.finRange m).map fun i ↦
        gaifmanTupleDistFormulaAt rels k r' (Sum.inr i))) ⊓
      (BoundedFormula.listInf ((List.finRange m).flatMap fun i ↦
        ((List.finRange m).filter (fun j ↦ i < j)).map fun j ↦
          ∼(BoundedFormula.instPair (gaifmanDistFormula rels (2 * r')) (Sum.inr i) (Sum.inr j)))) ⊓
      (BoundedFormula.listInf ((List.finRange m).map fun i ↦
        BoundedFormula.instSingle (ballRelativize rels r δ) (Sum.inr i))))

private def witRaw {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (k r : ℕ) (δ : L.Formula (Fin 1)) : L.Formula (Fin k) :=
  let r' := 2 * r + 1
  BoundedFormula.ex
    (∼(gaifmanTupleDistFormula rels k r') ⊓ gaifmanTupleDistFormula rels k (3 * r') ⊓
      BoundedFormula.instSingle (ballRelativize rels r δ) (Sum.inr 0))

private theorem realize_locRaw {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r m : ℕ} (δ : L.Formula (Fin 1)) (a : Fin k → M) :
    Formula.Realize (locRaw rels k r m δ) a ↔
      ∃ z : Fin m → M,
        (∀ i : Fin m, z i ∈ gaifmanTupleBall L M a (2 * r + 1)) ∧
        (∀ i j : Fin m, i < j →
          (2 * (2 * r + 1) : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
        (∀ i : Fin m, Formula.Realize (ballRelativize rels r δ) ![z i]) := by
  simp only [locRaw, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
    BoundedFormula.realize_listInf, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and, and_assoc]
  refine exists_congr fun z ↦ and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h i
      have h' := h _ ⟨i, rfl⟩
      rw [realize_gaifmanTupleDistFormulaAt rels hrels] at h'
      simpa using h'
    · rintro h _ ⟨i, rfl⟩; rw [realize_gaifmanTupleDistFormulaAt rels hrels]; simpa using h i
  · constructor
    · intro h i j hij
      have h' := h _ ⟨i, j, hij, rfl⟩
      rw [BoundedFormula.realize_not, BoundedFormula.realize_instPair] at h'
      exact lt_of_not_ge
        ((realize_gaifmanDistFormula rels hrels (2 * (2 * r + 1)) (z i) (z j)).not.mp
          (by simpa using h'))
    · rintro h _ ⟨i, j, hij, rfl⟩
      rw [BoundedFormula.realize_not, BoundedFormula.realize_instPair]
      exact (realize_gaifmanDistFormula rels hrels (2 * (2 * r + 1)) (z i) (z j)).not.mpr
        (by simpa using not_le_of_gt (h i j hij))
  · constructor
    · intro h i
      have h' := h _ ⟨i, rfl⟩; rw [BoundedFormula.realize_instSingle] at h'; simpa using h'
    · rintro h _ ⟨i, rfl⟩; rw [BoundedFormula.realize_instSingle]; simpa using h i

private theorem realize_witRaw {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (δ : L.Formula (Fin 1)) (a : Fin k → M) :
    Formula.Realize (witRaw rels k r δ) a ↔
      ∃ b : M, b ∉ gaifmanTupleBall L M a (2 * r + 1) ∧
        b ∈ gaifmanTupleBall L M a (3 * (2 * r + 1)) ∧
        Formula.Realize (ballRelativize rels r δ) ![b] := by
  simp only [witRaw, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_instSingle]
  refine exists_congr fun b ↦ ?_
  have hsnoc : Fin.snoc (α := fun _ ↦ M) (n := 0) default b = ![b] := by
    ext i; fin_cases i; rfl
  rw [hsnoc, realize_gaifmanTupleDistFormula rels hrels, realize_gaifmanTupleDistFormula rels hrels]
  simp only [Sum.elim_inr, Matrix.cons_val_fin_one, and_assoc]

private def elimExistsLocalBool {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) (α : L.Formula (Fin (k + 1))) :
    BoolFormula (GaifmanAtom L k) :=
  let R := 7 * r + 3
  let r' := 2 * r + 1
  let psiNear : BoolFormula (GaifmanAtom L k) := .atom (.localFormula R (nearRaw rels k r α))
  let farDisjuncts : List (BoolFormula (GaifmanAtom L k)) :=
    (farDecomp k α).map fun (γ, δ) ↦
      let θ : L.Formula (Fin 1) := ballRelativize rels r δ
      let β : ℕ → BoolFormula (GaifmanAtom L k) := fun s ↦ .atom (.basicLocal r' s θ)
      let locM : ℕ → BoolFormula (GaifmanAtom L k) :=
        fun m ↦ .atom (.localFormula R (locRaw rels k r m δ))
      let wit : BoolFormula (GaifmanAtom L k) := .atom (.localFormula R (witRaw rels k r δ))
      let mRange : List ℕ := (List.range k).map (· + 1)
      let phiDelta :=
        BoolFormula.sup (β (k + 1))
          (BoolFormula.listSup
            (mRange.map fun m ↦
              BoolFormula.inf (β m)
                (BoolFormula.inf (BoolFormula.not (β (m + 1)))
                  (BoolFormula.sup (BoolFormula.not (locM m)) wit))))
      BoolFormula.inf (.atom (.localFormula r γ)) phiDelta
  BoolFormula.sup psiNear (BoolFormula.listSup farDisjuncts)

/-- Computable elimination of an existential quantifier in front of an `r`-local formula
`α^{x̄ y, r}(x̄, y)`: constructs a Boolean combination of `r`-local formulas around `Fin k`,
`(7r + 3)`-local formulas around `Fin k`, and basic local sentences of radius `2r + 1` and
threshold `1 ≤ q ≤ k + 1`. -/
def elimExistsLocal {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) (α : L.Formula (Fin (k + 1))) :
    L.Formula (Fin k) :=
  (elimExistsLocalBool rels k r α).toFormula rels

private theorem allAtoms_elimExistsLocalBool {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) (α : L.Formula (Fin (k + 1))) :
    (elimExistsLocalBool rels k r α).allAtoms (fun g : GaifmanAtom L k ↦
      match g with
      | .localFormula r₀ _ => r₀ = r ∨ r₀ = 7 * r + 3
      | .basicLocal r₀ q _ => r₀ = 2 * r + 1 ∧ 1 ≤ q ∧ q ≤ k + 1) := by
  simp only [elimExistsLocalBool]
  refine BoolFormula.allAtoms_sup (Or.inr rfl) (BoolFormula.allAtoms_listSup ?_)
  intro b hb
  simp only [List.mem_map, Prod.exists] at hb
  rcases hb with ⟨γ, δ, _, rfl⟩
  refine BoolFormula.allAtoms_inf (Or.inl rfl) ?_
  refine BoolFormula.allAtoms_sup ⟨rfl, Nat.succ_pos k, le_rfl⟩ (BoolFormula.allAtoms_listSup ?_)
  intro b' hb'
  simp only [List.mem_map, List.mem_range] at hb'
  rcases hb' with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  refine BoolFormula.allAtoms_inf ⟨rfl, Nat.succ_pos i, by omega⟩
    (BoolFormula.allAtoms_inf (BoolFormula.allAtoms_not ⟨rfl, Nat.succ_pos (i + 1), by omega⟩)
      (BoolFormula.allAtoms_sup (BoolFormula.allAtoms_not (Or.inr rfl)) (Or.inr rfl)))

/-- Syntactic characterization of `elimExistsLocal`: every atom of `elimExistsLocal rels k r α`
is either `r`-local around `Fin k`, `(7r + 3)`-local around `Fin k`, or a basic local sentence
of radius `2r + 1` and threshold `1 ≤ q ≤ k + 1`. -/
theorem isBoolComb_elimExistsLocal {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) (α : L.Formula (Fin (k + 1))) :
    IsBoolComb (fun φ : L.Formula (Fin k) ↦
      IsLocalFormula rels k r φ ∨ IsLocalFormula rels k (7 * r + 3) φ ∨
        ∃ q, 1 ≤ q ∧ q ≤ k + 1 ∧ ∃ σ, IsBasicLocalSentence rels (2 * r + 1) q σ ∧
          φ = BoundedFormula.relabel Empty.elim σ)
      (elimExistsLocal rels k r α) := by
  have hatoms := allAtoms_elimExistsLocalBool rels k r α
  have hcomb : ∀ {b : BoolFormula (GaifmanAtom L k)},
      b.allAtoms (fun g ↦
        match g with
        | .localFormula r₀ _ => r₀ = r ∨ r₀ = 7 * r + 3
        | .basicLocal r₀ q _ => r₀ = 2 * r + 1 ∧ 1 ≤ q ∧ q ≤ k + 1) →
      IsBoolComb (fun φ : L.Formula (Fin k) ↦
        IsLocalFormula rels k r φ ∨ IsLocalFormula rels k (7 * r + 3) φ ∨
          ∃ q, 1 ≤ q ∧ q ≤ k + 1 ∧ ∃ σ, IsBasicLocalSentence rels (2 * r + 1) q σ ∧
            φ = BoundedFormula.relabel Empty.elim σ)
        (b.toFormula rels) := by
    intro b hb
    induction b with
    | atom g =>
      apply IsBoolComb.atom
      dsimp only [BoolFormula.toFormula, GaifmanAtom.toFormula]
      cases g with
      | localFormula r₀ ψ =>
        rcases hb with rfl | rfl
        · exact Or.inl ⟨ψ, rfl⟩
        · exact Or.inr (Or.inl ⟨ψ, rfl⟩)
      | basicLocal r₀ q θ =>
        rcases hb with ⟨rfl, hq1, hq2⟩
        exact Or.inr (Or.inr ⟨q, hq1, hq2, basicLocalSentence rels (2 * r + 1) q θ,
          ⟨hq1, θ, rfl⟩, rfl⟩)
    | falsum => exact .falsum
    | imp _ _ ih₁ ih₂ => exact .imp (ih₁ hb.1) (ih₂ hb.2)
  exact hcomb hatoms

private def nearBallIso {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    {k r : ℕ} (a : Fin k → M) (b : gaifmanBallSubstructure L M a (7 * r + 3))
    (i₀ : Fin k) (hi₀ : (gaifmanGraph L M).edist (a i₀) b.1 ≤ 2 * r + 1) :
    let R := 7 * r + 3
    let a' : Fin k → gaifmanBallSubstructure L M a R :=
      fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩
    gaifmanBallSubstructure L (gaifmanBallSubstructure L M a R) (Fin.snoc a' b) r ≃[L]
      gaifmanBallSubstructure L M (Fin.snoc a b.1) r :=
  let R := 7 * r + 3
  let N := gaifmanBallSubstructure L M a R
  let a' : Fin k → N := fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩
  { toFun := fun u ↦
      ⟨u.1.1, by
        rw [mem_gaifmanBallSubstructure_iff]
        obtain ⟨idx, hidx⟩ := mem_gaifmanBallSubstructure_iff.mp u.2
        let w : N := Fin.snoc (α := fun _ ↦ N) a' b idx
        have hw : w.1 = Fin.snoc (α := fun _ ↦ M) a b.1 idx := by
          rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl <;> simp [w, a']
        exact ⟨idx, hw ▸ le_trans (edist_le_edist_inducedSubstructure w u.1) hidx⟩⟩
    invFun := fun v ↦
      ⟨⟨v.1, by
          rw [mem_gaifmanBallSubstructure_iff]
          obtain ⟨idx, hidx⟩ := mem_gaifmanBallSubstructure_iff.mp v.2
          rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc] at hidx
            exact ⟨j, le_trans hidx (by norm_cast; omega)⟩
          · simp only [Fin.snoc_last] at hidx
            exact ⟨i₀, le_trans (SimpleGraph.edist_triangle (u := a i₀) (v := b.1) (w := v.1))
              (le_trans (add_le_add hi₀ hidx) (by norm_cast; omega))⟩⟩,
        by
          rw [mem_gaifmanBallSubstructure_iff]
          obtain ⟨idx, hidx⟩ := mem_gaifmanBallSubstructure_iff.mp v.2
          rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc] at hidx
            refine ⟨j.castSucc, ?_⟩
            rw [Fin.snoc_castSucc]
            have hle : (gaifmanGraph L M).edist (a j) v.1 ≤ R :=
              le_trans hidx (by norm_cast; omega)
            have hgeod := edist_gaifmanBallSubstructure_eq a R (a' j)
              ⟨v.1, mem_gaifmanBallSubstructure_iff.mpr ⟨j, hle⟩⟩
              ⟨j, by simpa [a'] using hle⟩
            exact le_of_eq_of_le hgeod hidx
          · simp only [Fin.snoc_last] at hidx
            refine ⟨Fin.last k, ?_⟩
            rw [Fin.snoc_last]
            have hle : (gaifmanGraph L M).edist (a i₀) b.1 +
                (gaifmanGraph L M).edist b.1 v.1 ≤ R :=
              le_trans (add_le_add hi₀ hidx) (by norm_cast; omega)
            have hgeod := edist_gaifmanBallSubstructure_eq a R b
              ⟨v.1, mem_gaifmanBallSubstructure_iff.mpr
                ⟨i₀, le_trans SimpleGraph.edist_triangle hle⟩⟩ ⟨i₀, hle⟩
            exact le_of_eq_of_le hgeod hidx⟩
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl
    map_fun' := fun {_} f _ ↦ isEmptyElim f
    map_rel' := fun {_} _ _ ↦ Iff.rfl }

private theorem realize_nearBallIso_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (a : Fin k → M) (b : gaifmanBallSubstructure L M a (7 * r + 3))
    (i₀ : Fin k) (hi₀ : (gaifmanGraph L M).edist (a i₀) b.1 ≤ 2 * r + 1)
    (α : L.Formula (Fin (k + 1))) :
    let a' : Fin k → gaifmanBallSubstructure L M a (7 * r + 3) :=
      fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a (7 * r + 3) i⟩
    Formula.Realize (ballRelativize rels r α) (Fin.snoc a' b) ↔
      Formula.Realize (ballRelativize rels r α) (Fin.snoc a b.1) := by
  intro a'
  let R := 7 * r + 3
  let N := gaifmanBallSubstructure L M a R
  let e := nearBallIso a b i₀ hi₀
  rw [realize_ballRelativize_formula_iff rels hrels r,
    realize_ballRelativize_formula_iff rels hrels r]
  let t₁ : Fin (k + 1) → gaifmanBallSubstructure L N (Fin.snoc a' b) r := fun i ↦
    ⟨Fin.snoc (α := fun _ ↦ N) a' b i,
      apply_mem_gaifmanBallSubstructure L N (Fin.snoc a' b) r i⟩
  have ht : (⇑e ∘ t₁) = fun i ↦
      ⟨Fin.snoc (α := fun _ ↦ M) a b.1 i,
        apply_mem_gaifmanBallSubstructure L M (Fin.snoc a b.1) r i⟩ := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
      simp [t₁, e, nearBallIso, a'] <;> rfl
  have he : Formula.Realize α (⇑e ∘ t₁) ↔ Formula.Realize α t₁ := by
    simpa [Formula.Realize, Subsingleton.elim (⇑e ∘ (default : Fin 0 → _)) default] using
      (StrongHomClass.realize_boundedFormula e α (v := t₁) (xs := default))
  rw [← ht]; exact he.symm

private theorem realize_near_elim {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (α : L.Formula (Fin (k + 1))) (a : Fin k → M) :
    Formula.Realize (ballRelativize rels (7 * r + 3) (nearRaw rels k r α)) a ↔
      ∃ b : M, b ∈ gaifmanTupleBall L M a (2 * r + 1) ∧
        Formula.Realize (ballRelativize rels r α) (Fin.snoc a b) := by
  let R := 7 * r + 3
  let r' := 2 * r + 1
  let N := gaifmanBallSubstructure L M a R
  let a' : Fin k → N := fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩
  rw [realize_ballRelativize_formula_iff rels hrels R]
  simp only [nearRaw, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  have hsnoc : ∀ b : N, Fin.snoc (α := fun _ ↦ N) (n := 0) default b = ![b] := fun b ↦ by
    ext i; fin_cases i; rfl
  simp_rw [hsnoc, realize_gaifmanTupleDistFormula rels hrels, realize_toBoundedOne]
  constructor
  · rintro ⟨b, hbdist, hα⟩
    have hbM : b.1 ∈ gaifmanTupleBall L M a r' := by
      rcases mem_gaifmanTupleBall_iff.mp hbdist with ⟨i, hi⟩
      exact mem_gaifmanTupleBall_iff.mpr
        ⟨i, le_trans (edist_le_edist_inducedSubstructure (a' i) b) hi⟩
    obtain ⟨i₀, hi₀⟩ := mem_gaifmanTupleBall_iff.mp hbM
    exact ⟨b.1, hbM, (realize_nearBallIso_iff rels hrels a b i₀ hi₀ α).mp hα⟩
  · rintro ⟨b, hbM, hα⟩
    obtain ⟨i₀, hi₀⟩ := mem_gaifmanTupleBall_iff.mp hbM
    let b' : N := ⟨b, mem_gaifmanBallSubstructure_iff.mpr
      ⟨i₀, le_trans hi₀ (by norm_cast; omega)⟩⟩
    have hbdist : b' ∈ gaifmanTupleBall L N a' r' := by
      refine mem_gaifmanTupleBall_iff.mpr ⟨i₀, ?_⟩
      have hgeod := edist_gaifmanBallSubstructure_eq a R (a' i₀) b'
        ⟨i₀, by simpa [a'] using le_trans hi₀ (by norm_cast; omega)⟩
      exact le_of_eq_of_le hgeod hi₀
    exact ⟨b', hbdist, (realize_nearBallIso_iff rels hrels a b' i₀ hi₀ α).mpr hα⟩

private theorem realize_loc_elim {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r m : ℕ} (δ : L.Formula (Fin 1)) (a : Fin k → M) :
    Formula.Realize (ballRelativize rels (7 * r + 3) (locRaw rels k r m δ)) a ↔
      ∃ z : Fin m → M,
        (∀ i : Fin m, z i ∈ gaifmanTupleBall L M a (2 * r + 1)) ∧
        (∀ i j : Fin m, i < j →
          (2 * (2 * r + 1) : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
        (∀ i : Fin m, Formula.Realize (ballRelativize rels r δ) ![z i]) := by
  let R := 7 * r + 3
  let r' := 2 * r + 1
  let N := gaifmanBallSubstructure L M a R
  let a' : Fin k → N := fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩
  rw [realize_ballRelativize_formula_iff rels hrels R, realize_locRaw rels hrels]
  constructor
  · rintro ⟨z, hz1, hz2, hz3⟩
    refine ⟨fun i ↦ (z i).1, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      exact mem_gaifmanTupleBall_iff.mpr
        ⟨l, le_trans (edist_le_edist_inducedSubstructure (a' l) (z i)) hl⟩
    · intro i j hij
      have hgt := hz2 i j hij
      by_contra hle
      have hle' : (gaifmanGraph L M).edist (z i).1 (z j).1 ≤ (2 * r' : ℕ∞) :=
        le_of_not_gt hle
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      have hli : (gaifmanGraph L M).edist (a l) (z i).1 ≤ r' :=
        le_trans (edist_le_edist_inducedSubstructure (a' l) (z i)) hl
      have hbound : (gaifmanGraph L M).edist (a l) (z i).1 +
          (gaifmanGraph L M).edist (z i).1 (z j).1 ≤ R := by
        calc (gaifmanGraph L M).edist (a l) (z i).1 +
              (gaifmanGraph L M).edist (z i).1 (z j).1
          _ ≤ (r' : ℕ∞) + (2 * r' : ℕ∞) := add_le_add hli hle'
          _ ≤ (R : ℕ∞) := by norm_cast; omega
      have hgeod := edist_gaifmanBallSubstructure_eq a R (z i) (z j) ⟨l, hbound⟩
      exact hgt.not_ge (hgeod ▸ hle')
    · intro i
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      have hli : (gaifmanGraph L M).edist (a l) (z i).1 + r ≤ R := by
        have hdist : (gaifmanGraph L M).edist (a l) (z i).1 ≤ (r' : ℕ∞) :=
          le_trans (edist_le_edist_inducedSubstructure (a' l) (z i)) hl
        calc (gaifmanGraph L M).edist (a l) (z i).1 + r
          _ ≤ (r' : ℕ∞) + r := add_le_add hdist le_rfl
          _ ≤ (R : ℕ∞) := by norm_cast; omega
      exact (realize_ballRelativize_gaifmanBallSubstructure_iff rels hrels a (z i)
        ⟨l, hli⟩ δ).mp (hz3 i)
  · rintro ⟨z, hz1, hz2, hz3⟩
    have hzN : ∀ i, z i ∈ N := fun i ↦ by
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      exact mem_gaifmanBallSubstructure_iff.mpr
        ⟨l, le_trans hl (by norm_cast; omega)⟩
    refine ⟨fun i ↦ ⟨z i, hzN i⟩, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      have hgeod := edist_gaifmanBallSubstructure_eq a R (a' l) ⟨z i, hzN i⟩
        ⟨l, by simpa [a'] using le_trans hl (by norm_cast; omega)⟩
      exact mem_gaifmanTupleBall_iff.mpr ⟨l, le_of_eq_of_le hgeod hl⟩
    · intro i j hij
      exact lt_of_lt_of_le (hz2 i j hij)
        (edist_le_edist_inducedSubstructure ⟨z i, hzN i⟩ ⟨z j, hzN j⟩)
    · intro i
      obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
      have hli : (gaifmanGraph L M).edist (a l) (z i) + r ≤ R :=
        le_trans (add_le_add hl le_rfl) (by norm_cast; omega)
      exact (realize_ballRelativize_gaifmanBallSubstructure_iff rels hrels a ⟨z i, hzN i⟩
        ⟨l, hli⟩ δ).mpr (hz3 i)

private theorem realize_wit_elim {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (δ : L.Formula (Fin 1)) (a : Fin k → M) :
    Formula.Realize (ballRelativize rels (7 * r + 3) (witRaw rels k r δ)) a ↔
      ∃ b : M,
        b ∉ gaifmanTupleBall L M a (2 * r + 1) ∧
        b ∈ gaifmanTupleBall L M a (3 * (2 * r + 1)) ∧
        Formula.Realize (ballRelativize rels r δ) ![b] := by
  let R := 7 * r + 3; let r' := 2 * r + 1; let N := gaifmanBallSubstructure L M a R
  let a' : Fin k → N := fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩
  rw [realize_ballRelativize_formula_iff rels hrels R, realize_witRaw rels hrels]
  constructor
  · rintro ⟨b, hnot, hin, hδ⟩
    obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp hin
    have hlb : (gaifmanGraph L M).edist (a l) b.1 ≤ 3 * r' :=
      le_trans (edist_le_edist_inducedSubstructure (a' l) b) hl
    have hbnot : b.1 ∉ gaifmanTupleBall L M a r' := by
      intro hmem
      obtain ⟨l', hl'⟩ := mem_gaifmanTupleBall_iff.mp hmem
      have hgeod := edist_gaifmanBallSubstructure_eq a R (a' l') b
        ⟨l', by simpa [a'] using le_trans hl' (by norm_cast; omega)⟩
      exact hnot (mem_gaifmanTupleBall_iff.mpr ⟨l', le_of_eq_of_le hgeod hl'⟩)
    have hbr : (gaifmanGraph L M).edist (a l) b.1 + r ≤ R :=
      le_trans (add_le_add hlb le_rfl) (by norm_cast; omega)
    exact ⟨b.1, hbnot, mem_gaifmanTupleBall_iff.mpr ⟨l, hlb⟩,
      (realize_ballRelativize_gaifmanBallSubstructure_iff rels hrels a b ⟨l, hbr⟩ δ).mp hδ⟩
  · rintro ⟨b, hnot, hin, hδ⟩
    obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp hin
    have hbN : b ∈ N := mem_gaifmanBallSubstructure_iff.mpr ⟨l, le_trans hl (by norm_cast; omega)⟩
    refine ⟨⟨b, hbN⟩, ?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨l', hl'⟩ := mem_gaifmanTupleBall_iff.mp hmem
      exact hnot (mem_gaifmanTupleBall_iff.mpr
        ⟨l', le_trans (edist_le_edist_inducedSubstructure (a' l') ⟨b, hbN⟩) hl'⟩)
    · have hgeod := edist_gaifmanBallSubstructure_eq a R (a' l) ⟨b, hbN⟩
        ⟨l, by simpa [a'] using le_trans hl (by norm_cast; omega)⟩
      exact mem_gaifmanTupleBall_iff.mpr ⟨l, le_of_eq_of_le hgeod hl⟩
    · have hbr : (gaifmanGraph L M).edist (a l) b + r ≤ R :=
        le_trans (add_le_add hl le_rfl) (by norm_cast; omega)
      exact (realize_ballRelativize_gaifmanBallSubstructure_iff rels hrels a ⟨b, hbN⟩
        ⟨l, hbr⟩ δ).mpr hδ

private theorem realize_far_delta_elim {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (δ : L.Formula (Fin 1)) (a : Fin k → M) :
    (∃ b : M, b ∉ gaifmanTupleBall L M a (2 * r + 1) ∧
        Formula.Realize (ballRelativize rels r δ) ![b]) ↔
      (M ⊨ basicLocalSentence rels (2 * r + 1) (k + 1) (ballRelativize rels r δ)) ∨
        ∃ m ∈ List.range k,
          (M ⊨ basicLocalSentence rels (2 * r + 1) (m + 1) (ballRelativize rels r δ)) ∧
          ¬(M ⊨ basicLocalSentence rels (2 * r + 1) (m + 1 + 1) (ballRelativize rels r δ)) ∧
          (¬ Formula.Realize (ballRelativize rels (7 * r + 3) (locRaw rels k r (m + 1) δ)) a ∨
            Formula.Realize (ballRelativize rels (7 * r + 3) (witRaw rels k r δ)) a) := by
  let r' := 2 * r + 1; let θ := ballRelativize rels r δ
  have hθ : ∀ x : M, Formula.Realize (ballRelativize rels r' θ) ![x] ↔ Formula.Realize θ ![x] :=
    fun x ↦ realize_ballRelativize_ballRelativize_iff rels hrels (by omega) δ ![x]
  let scattered : ℕ → Prop := fun s ↦ ∃ z : Fin s → M,
    (∀ i j : Fin s, i < j → (2 * r' : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
    (∀ i : Fin s, Formula.Realize θ ![z i])
  have hβ : ∀ s, (M ⊨ basicLocalSentence rels (2 * r + 1) s (ballRelativize rels r δ)) ↔
      scattered s := fun s ↦ by
    rw [realize_basicLocalSentence_iff rels hrels]
    exact exists_congr fun z ↦ and_congr Iff.rfl (forall_congr' fun i ↦ hθ (z i))
  have hloc : ∀ m, Formula.Realize (ballRelativize rels (7 * r + 3) (locRaw rels k r m δ)) a ↔
      ∃ z : Fin m → M, (∀ i, z i ∈ gaifmanTupleBall L M a r') ∧
        (∀ i j, i < j → (2 * r' : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
        (∀ i, Formula.Realize θ ![z i]) :=
    fun m ↦ realize_loc_elim (M := M) rels hrels (k := k) (r := r) (m := m) δ a
  have hwit : Formula.Realize (ballRelativize rels (7 * r + 3) (witRaw rels k r δ)) a ↔
      ∃ b : M, b ∉ gaifmanTupleBall L M a r' ∧ b ∈ gaifmanTupleBall L M a (3 * r') ∧
        Formula.Realize θ ![b] :=
    realize_wit_elim (M := M) rels hrels (k := k) (r := r) δ a
  simp only [List.mem_range]; simp_rw [hβ, hloc, hwit]
  constructor
  · rintro ⟨b, hbnot, hδb⟩
    by_cases hfull : scattered (k + 1)
    · exact Or.inl hfull
    · right
      have h1 : scattered 1 := ⟨fun _ ↦ b, fun i j hij ↦ absurd hij (by omega), fun _ ↦ hδb⟩
      suffices hex : ∃ m < k, scattered (m + 1) ∧ ¬ scattered (m + 2) by
        rcases hex with ⟨m, hm, hm1, hm2⟩
        refine ⟨m, hm, hm1, hm2, ?_⟩
        by_cases hmloc : ∃ z : Fin (m + 1) → M,
            (∀ i, z i ∈ gaifmanTupleBall L M a r') ∧
            (∀ i j, i < j → (2 * r' : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
            (∀ i, Formula.Realize θ ![z i])
        · right
          rcases hmloc with ⟨z, hz1, hz2, hz3⟩
          have hclose : ∃ i : Fin (m + 1),
              (gaifmanGraph L M).edist (z i) b ≤ (2 * r' : ℕ∞) := by
            by_contra hfar
            push Not at hfar
            apply hm2
            let z' : Fin (m + 2) → M := Fin.snoc z b
            refine ⟨z', ?_, ?_⟩
            · intro i j hij
              rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
              · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
                · simpa [z'] using hz2 i' j' hij
                · simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
                  omega
              · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
                · simpa [z'] using hfar i'
                · exact absurd hij (lt_irrefl _)
            · intro i
              rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
              · simpa [z'] using hz3 i'
              · simpa [z'] using hδb
          rcases hclose with ⟨i, hi⟩
          obtain ⟨l, hl⟩ := mem_gaifmanTupleBall_iff.mp (hz1 i)
          have htri : (gaifmanGraph L M).edist (a l) b ≤ (3 * r' : ℕ∞) := by
            calc (gaifmanGraph L M).edist (a l) b
              _ ≤ (gaifmanGraph L M).edist (a l) (z i) +
                    (gaifmanGraph L M).edist (z i) b := SimpleGraph.edist_triangle
              _ ≤ (r' : ℕ∞) + (2 * r' : ℕ∞) := add_le_add hl hi
              _ = (3 * r' : ℕ∞) := by norm_cast; omega
          exact ⟨b, hbnot, mem_gaifmanTupleBall_iff.mpr ⟨l, htri⟩, hδb⟩
        · exact Or.inl hmloc
      clear hδb hbnot b hθ hβ hloc hwit a
      induction k with
      | zero => exact absurd h1 hfull
      | succ k' ih =>
        by_cases hk : scattered (k' + 1)
        · exact ⟨k', Nat.lt_succ_self k', hk, hfull⟩
        · obtain ⟨m, hm, hm1, hm2⟩ := ih hk
          exact ⟨m, Nat.lt_succ_of_lt hm, hm1, hm2⟩
  · rintro (hfull | ⟨m, _, hm1, _, hbranch⟩)
    · rcases hfull with ⟨z, hz1, hz2⟩
      by_contra hAllIn
      push Not at hAllIn
      have hchoice : ∀ i : Fin (k + 1), ∃ l : Fin k, (gaifmanGraph L M).edist (a l) (z i) ≤ r' :=
        fun i ↦ mem_gaifmanTupleBall_iff.mp (by
          by_contra hnot
          exact hAllIn (z i) hnot (hz2 i))
      let f : Fin (k + 1) → Fin k := fun i ↦ Classical.choose (hchoice i)
      obtain ⟨i, j, hijne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      wlog hij : i < j generalizing i j
      · exact this j i hijne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hijne.symm)
      · have hi : (gaifmanGraph L M).edist (a (f i)) (z i) ≤ r' :=
          Classical.choose_spec (hchoice i)
        have hj : (gaifmanGraph L M).edist (a (f i)) (z j) ≤ r' :=
          hfij ▸ Classical.choose_spec (hchoice j)
        have htri : (gaifmanGraph L M).edist (z i) (z j) ≤ (2 * r' : ℕ∞) := by
          calc (gaifmanGraph L M).edist (z i) (z j)
            _ ≤ (gaifmanGraph L M).edist (z i) (a (f i)) +
                  (gaifmanGraph L M).edist (a (f i)) (z j) := SimpleGraph.edist_triangle
            _ ≤ (r' : ℕ∞) + (r' : ℕ∞) := by
              rw [SimpleGraph.edist_comm]
              exact add_le_add hi hj
            _ = (2 * r' : ℕ∞) := by norm_cast; omega
        exact (hz1 i j hij).not_ge htri
    · rcases hbranch with hnotloc | ⟨b, hbnot, _, hδb⟩
      · rcases hm1 with ⟨z, hz1, hz2⟩
        by_contra hAllIn
        push Not at hAllIn
        refine hnotloc ⟨z, fun i ↦ ?_, hz1, hz2⟩
        by_contra hnot
        exact hAllIn (z i) hnot (hz2 i)
      · exact ⟨b, hbnot, hδb⟩

/-- Semantic correctness of `elimExistsLocal` across all `L`-structures `M` and tuples `a`. -/
theorem realize_elimExistsLocal_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (α : L.Formula (Fin (k + 1))) (a : Fin k → M) :
    (∃ b : M, Formula.Realize (ballRelativize rels r α) (Fin.snoc a b)) ↔
      Formula.Realize (elimExistsLocal rels k r α) a := by
  let r' := 2 * r + 1
  rw [elimExistsLocal, BoolFormula.realize_toFormula_iff, elimExistsLocalBool]
  simp only [BoolFormula.eval_sup, BoolFormula.eval_listSup, List.mem_map, BoolFormula.eval,
    GaifmanAtom.toFormula]
  rw [realize_near_elim rels hrels]
  have hsplit :
      (∃ b : M, Formula.Realize (ballRelativize rels r α) (Fin.snoc a b)) ↔
        (∃ b : M, b ∈ gaifmanTupleBall L M a r' ∧
          Formula.Realize (ballRelativize rels r α) (Fin.snoc a b)) ∨
        (∃ b : M, b ∉ gaifmanTupleBall L M a r' ∧
          Formula.Realize (ballRelativize rels r α) (Fin.snoc a b)) := by
    constructor
    · rintro ⟨b, hb⟩
      by_cases hmem : b ∈ gaifmanTupleBall L M a r'
      · exact Or.inl ⟨b, hmem, hb⟩
      · exact Or.inr ⟨b, hmem, hb⟩
    · rintro (⟨b, _, hb⟩ | ⟨b, _, hb⟩) <;> exact ⟨b, hb⟩
  rw [hsplit]
  refine or_congr Iff.rfl ?_
  have hfarDecompEq :
      (∃ b : M, b ∉ gaifmanTupleBall L M a r' ∧
          Formula.Realize (ballRelativize rels r α) (Fin.snoc a b)) ↔
        ∃ γ δ, (γ, δ) ∈ farDecomp k α ∧
          Formula.Realize (ballRelativize rels r γ) a ∧
          ∃ b : M, b ∉ gaifmanTupleBall L M a r' ∧
            Formula.Realize (ballRelativize rels r δ) ![b] := by
    constructor
    · rintro ⟨b, hbnot, hα⟩
      have hfar : ∀ i : Fin k, (2 * r + 1 : ℕ∞) < (gaifmanGraph L M).edist (a i) b := by
        intro i
        by_contra hle
        exact hbnot (mem_gaifmanTupleBall_iff.mpr ⟨i, le_of_not_gt hle⟩)
      obtain ⟨⟨γ, δ⟩, hmem, hγ, hδ⟩ := (realize_farDecomp_iff rels hrels α a b hfar).mp hα
      exact ⟨γ, δ, hmem, hγ, b, hbnot, hδ⟩
    · rintro ⟨γ, δ, hmem, hγ, b, hbnot, hδ⟩
      have hfar : ∀ i : Fin k, (2 * r + 1 : ℕ∞) < (gaifmanGraph L M).edist (a i) b := by
        intro i
        by_contra hle
        exact hbnot (mem_gaifmanTupleBall_iff.mpr ⟨i, le_of_not_gt hle⟩)
      exact ⟨b, hbnot,
        (realize_farDecomp_iff rels hrels α a b hfar).mpr ⟨(γ, δ), hmem, hγ, hδ⟩⟩
  rw [hfarDecompEq]
  constructor
  · rintro ⟨γ, δ, hmem, hγ, hfarδ⟩
    refine ⟨_, ⟨(γ, δ), hmem, rfl⟩, ?_⟩
    simp only [BoolFormula.eval_inf, BoolFormula.eval_sup, BoolFormula.eval_listSup,
      List.mem_map, exists_exists_and_eq_and, BoolFormula.eval_not, BoolFormula.eval,
      realize_relabel_empty_sentence]
    exact ⟨hγ, (realize_far_delta_elim rels hrels δ a).mp hfarδ⟩
  · rintro ⟨_, ⟨⟨γ, δ⟩, hmem, rfl⟩, hEval⟩
    simp only [BoolFormula.eval_inf, BoolFormula.eval_sup, BoolFormula.eval_listSup,
      List.mem_map, exists_exists_and_eq_and, BoolFormula.eval_not, BoolFormula.eval,
      realize_relabel_empty_sentence] at hEval
    exact ⟨γ, δ, hmem, hEval.1, (realize_far_delta_elim rels hrels δ a).mpr hEval.2⟩

end RadiusAndElim

/-! ### Gaifman's Locality Theorem (Main Normal Form) -/

section MainTheorem

private def partitionClause {L : Language.{u, v}} {k : ℕ} :
    List (GaifmanAtom L (k + 1)) →
      List (ℕ × ℕ × L.Formula (Fin 1)) × List (ℕ × L.Formula (Fin (k + 1)))
  | [] => ([], [])
  | .basicLocal r q θ :: rest =>
    let (s, l) := partitionClause rest
    ((r, q, θ) :: s, l)
  | .localFormula r ψ :: rest =>
    let (s, l) := partitionClause rest
    (s, (r, ψ) :: l)

private theorem realize_partitionClause {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n)) {k : ℕ} (a : Fin k → M) (b : M) :
    ∀ (xs : List (GaifmanAtom L (k + 1))),
      (∀ g ∈ xs, Formula.Realize (g.toFormula rels) (Fin.snoc a b)) ↔
        (∀ p ∈ (partitionClause xs).1, M ⊨ basicLocalSentence rels p.1 p.2.1 p.2.2) ∧
        (∀ p ∈ (partitionClause xs).2,
          Formula.Realize (ballRelativize rels p.1 p.2) (Fin.snoc a b))
  | [] => by simp [partitionClause]
  | g :: rest => by
    have ih := realize_partitionClause rels a b rest
    cases g with
    | basicLocal =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; rw [ih]
      simp only [GaifmanAtom.toFormula, realize_relabel_empty_sentence]; tauto
    | localFormula =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; rw [ih]
      simp only [GaifmanAtom.toFormula]; tauto

private theorem realize_partitionClause_neg {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n)) {k : ℕ} (a : Fin k → M) (b : M) :
    ∀ (xs : List (GaifmanAtom L (k + 1))),
      (∀ g ∈ xs, ¬ Formula.Realize (g.toFormula rels) (Fin.snoc a b)) ↔
        (∀ p ∈ (partitionClause xs).1, ¬ (M ⊨ basicLocalSentence rels p.1 p.2.1 p.2.2)) ∧
        (∀ p ∈ (partitionClause xs).2,
          ¬ Formula.Realize (ballRelativize rels p.1 p.2) (Fin.snoc a b))
  | [] => by simp [partitionClause]
  | g :: rest => by
    have ih := realize_partitionClause_neg rels a b rest
    cases g with
    | basicLocal =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; rw [ih]
      simp only [GaifmanAtom.toFormula, realize_relabel_empty_sentence]; tauto
    | localFormula =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; rw [ih]
      simp only [GaifmanAtom.toFormula]; tauto

private theorem mem_partitionClause_bounded {L : Language.{u, v}} {k rBound qBound : ℕ} :
    ∀ {xs : List (GaifmanAtom L (k + 1))},
      (∀ g ∈ xs, g.BoundedBy rBound qBound) →
      (∀ p ∈ (partitionClause xs).1, p.1 ≤ rBound ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ qBound) ∧
      (∀ p ∈ (partitionClause xs).2, p.1 ≤ rBound)
  | [], _ => by simp [partitionClause]
  | g :: rest, hxs => by
    have ih := mem_partitionClause_bounded (fun g' hg' ↦ hxs g' (List.mem_cons_of_mem _ hg'))
    have hg := hxs g List.mem_cons_self
    cases g with
    | basicLocal =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; exact ⟨⟨hg, ih.1⟩, ih.2⟩
    | localFormula =>
      simp only [partitionClause, List.mem_cons, forall_eq_or_imp]; exact ⟨ih.1, ⟨hg, ih.2⟩⟩

private def gaifmanNormalFormAux {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → BoolFormula (GaifmanAtom L k)
  | _, .falsum => .falsum
  | _, φ@(.equal _ _) => .atom (.localFormula 0 (BoundedFormula.toFormula φ))
  | _, φ@(.rel _ _) => .atom (.localFormula 0 (BoundedFormula.toFormula φ))
  | _, .imp φ₁ φ₂ => (gaifmanNormalFormAux rels φ₁).imp (gaifmanNormalFormAux rels φ₂)
  | k, .all ψ =>
    let r := gaifmanRadius ψ.quantifierRank
    let disj := (BoolFormula.negDnf (gaifmanNormalFormAux rels ψ)).map fun c ↦
      let (sPos, lPos) := partitionClause c.1
      let (sNeg, lNeg) := partitionClause c.2
      let sBool := BoolFormula.inf
        (BoolFormula.listInf (sPos.map fun (r₀, q, θ) ↦ .atom (.basicLocal r₀ q θ)))
        (BoolFormula.listInf
          (sNeg.map fun (r₀, q, θ) ↦ BoolFormula.not (.atom (.basicLocal r₀ q θ))))
      let α : L.Formula (Fin (k + 1)) :=
        BoundedFormula.listInf (lPos.map fun (s, χ) ↦ ballRelativize rels s χ) ⊓
          BoundedFormula.listInf (lNeg.map fun (s, χ) ↦ ∼(ballRelativize rels s χ))
      BoolFormula.inf sBool (elimExistsLocalBool rels k r α)
    BoolFormula.not (BoolFormula.listSup disj)

private theorem gaifmanNormalFormAux_boundedBy {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      (gaifmanNormalFormAux rels φ).allAtoms
        (GaifmanAtom.BoundedBy (gaifmanRadius φ.quantifierRank) (k + φ.quantifierRank))
  | _, .falsum => trivial
  | _, .equal _ _ => by simp [gaifmanNormalFormAux, BoolFormula.allAtoms, GaifmanAtom.BoundedBy]
  | _, .rel _ _ => by simp [gaifmanNormalFormAux, BoolFormula.allAtoms, GaifmanAtom.BoundedBy]
  | _, .imp φ₁ φ₂ => by
    have hq1 : φ₁.quantifierRank ≤ (φ₁.imp φ₂).quantifierRank := le_max_left _ _
    have hq2 : φ₂.quantifierRank ≤ (φ₁.imp φ₂).quantifierRank := le_max_right _ _
    exact ⟨BoolFormula.allAtoms_mono
        (fun a ha ↦ a.boundedBy_mono (gaifmanRadius_mono hq1) (by omega) ha)
        (gaifmanNormalFormAux_boundedBy rels φ₁),
      BoolFormula.allAtoms_mono
        (fun a ha ↦ a.boundedBy_mono (gaifmanRadius_mono hq2) (by omega) ha)
        (gaifmanNormalFormAux_boundedBy rels φ₂)⟩
  | k, .all ψ => by
    have ih := gaifmanNormalFormAux_boundedBy rels ψ
    rw [gaifmanNormalFormAux]
    apply BoolFormula.allAtoms_not; apply BoolFormula.allAtoms_listSup
    rintro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨c, hc, rfl⟩
    have hcbound := BoolFormula.allAtoms_negDnf ih c hc
    have hpos := mem_partitionClause_bounded hcbound.1
    have hneg := mem_partitionClause_bounded hcbound.2
    have hqeq : (k + (BoundedFormula.all ψ).quantifierRank) = k + 1 + ψ.quantifierRank := by
      simp [BoundedFormula.quantifierRank_all]; omega
    have hrle : gaifmanRadius ψ.quantifierRank ≤
        gaifmanRadius (BoundedFormula.all ψ).quantifierRank :=
      gaifmanRadius_mono (by simp [BoundedFormula.quantifierRank_all])
    refine BoolFormula.allAtoms_inf (BoolFormula.allAtoms_inf ?_ ?_) ?_
    · refine BoolFormula.allAtoms_listInf ?_
      rintro b' hb'; simp only [List.mem_map] at hb'; rcases hb' with ⟨⟨r₀, q, θ⟩, hp, rfl⟩
      rcases hpos.1 (r₀, q, θ) hp with ⟨hr0, hq1, hq2⟩
      exact ⟨hr0.trans hrle, hq1, hq2.trans (le_of_eq hqeq.symm)⟩
    · refine BoolFormula.allAtoms_listInf ?_
      rintro b' hb'; simp only [List.mem_map] at hb'; rcases hb' with ⟨⟨r₀, q, θ⟩, hp, rfl⟩
      rcases hneg.1 (r₀, q, θ) hp with ⟨hr0, hq1, hq2⟩
      exact BoolFormula.allAtoms_not ⟨hr0.trans hrle, hq1, hq2.trans (le_of_eq hqeq.symm)⟩
    · apply BoolFormula.allAtoms_mono _ (allAtoms_elimExistsLocalBool rels k _ _)
      intro g hg
      cases g with
      | localFormula =>
        rcases hg with rfl | rfl
        · exact hrle
        · exact (gaifmanRadius_succ _).ge
      | basicLocal =>
        rcases hg with ⟨rfl, hq1, hq2⟩
        exact ⟨two_mul_gaifmanRadius_add_one_le _, hq1, by omega⟩

private theorem realize_gaifmanNormalFormAux_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (a : Fin k → M),
      φ.Realize Empty.elim a ↔
        Formula.Realize ((gaifmanNormalFormAux rels φ).toFormula rels) a
  | _, .falsum, a => by simp [gaifmanNormalFormAux, BoolFormula.toFormula, BoundedFormula.Realize]
  | _, .equal t₁ t₂, a => by
    change (BoundedFormula.equal t₁ t₂).Realize Empty.elim a ↔
      Formula.Realize (ballRelativize rels 0 (BoundedFormula.toFormula (.equal t₁ t₂))) a
    rw [BoundedFormula.ballRelativize_toFormula_equal, BoundedFormula.realize_toFormula]
  | _, .rel R ts, a => by
    change (BoundedFormula.rel R ts).Realize Empty.elim a ↔
      Formula.Realize (ballRelativize rels 0 (BoundedFormula.toFormula (BoundedFormula.rel R ts))) a
    rw [BoundedFormula.ballRelativize_toFormula_rel, BoundedFormula.realize_toFormula]
  | _, .imp φ₁ φ₂, a => by
    simp only [gaifmanNormalFormAux, BoolFormula.toFormula, BoundedFormula.realize_imp,
      Formula.Realize]
    exact imp_congr (realize_gaifmanNormalFormAux_iff rels hrels φ₁ a)
      (realize_gaifmanNormalFormAux_iff rels hrels φ₂ a)
  | k, .all ψ, a => by
    have hbound := gaifmanNormalFormAux_boundedBy rels ψ
    let r := gaifmanRadius ψ.quantifierRank
    let bψ := gaifmanNormalFormAux rels ψ
    rw [gaifmanNormalFormAux, BoolFormula.realize_toFormula_iff]
    simp only [BoolFormula.eval_not, BoolFormula.eval_listSup, List.mem_map]
    have hnot : (∀ x : M, ψ.Realize Empty.elim (Fin.snoc a x)) ↔
        ¬ ∃ x : M, ¬ Formula.Realize (bψ.toFormula rels) (Fin.snoc a x) := by
      have hih : ∀ x : M, ψ.Realize Empty.elim (Fin.snoc a x) ↔
          Formula.Realize (bψ.toFormula rels) (Fin.snoc a x) :=
        fun x ↦ realize_gaifmanNormalFormAux_iff rels hrels ψ (Fin.snoc a x)
      simp only [hih]; push Not; rfl
    rw [BoundedFormula.realize_all, hnot]
    apply not_congr
    have hdNF : ∀ x : M, ¬ Formula.Realize (bψ.toFormula rels) (Fin.snoc a x) ↔
        BoolFormula.evalDNF (fun g ↦ Formula.Realize (g.toFormula rels) (Fin.snoc a x))
          (BoolFormula.negDnf bψ) := fun x ↦ by
      rw [BoolFormula.realize_toFormula_iff, BoolFormula.evalDNF_negDnf]
    simp_rw [hdNF, BoolFormula.evalDNF]
    constructor
    · rintro ⟨x, c, hc, hpos, hneg⟩
      have hcbound := BoolFormula.allAtoms_negDnf hbound c hc
      have hposB := (mem_partitionClause_bounded hcbound.1).2
      have hnegB := (mem_partitionClause_bounded hcbound.2).2
      have hpos' := (realize_partitionClause rels a x c.1).mp hpos
      have hneg' := (realize_partitionClause_neg rels a x c.2).mp hneg
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      simp only [BoolFormula.eval_inf, BoolFormula.eval_listInf, List.mem_map]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨⟨r₀, q, θ⟩, hp, rfl⟩
        simpa [BoolFormula.eval, GaifmanAtom.toFormula] using hpos'.1 (r₀, q, θ) hp
      · rintro _ ⟨⟨r₀, q, θ⟩, hp, rfl⟩
        simpa [BoolFormula.eval_not, BoolFormula.eval, GaifmanAtom.toFormula] using
          hneg'.1 (r₀, q, θ) hp
      · change BoolFormula.eval (fun g ↦ Formula.Realize (g.toFormula rels) a)
          (elimExistsLocalBool rels k r _)
        rw [← BoolFormula.realize_toFormula_iff, ← elimExistsLocal,
          ← realize_elimExistsLocal_iff rels hrels]
        refine ⟨x, ?_⟩
        simp only [ballRelativize_inf, ballRelativize_listInf, List.mem_map,
          exists_exists_and_eq_and, Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_listInf]
        constructor
        · rintro _ ⟨⟨s, χ⟩, hmem, rfl⟩
          exact (realize_ballRelativize_ballRelativize_iff rels hrels
            (hposB (s, χ) hmem) χ (Fin.snoc a x)).mpr (hpos'.2 (s, χ) hmem)
        · rintro _ ⟨⟨s, χ⟩, hmem, rfl⟩
          simp only [ballRelativize_not, BoundedFormula.realize_not]
          exact (realize_ballRelativize_ballRelativize_iff rels hrels
            (hnegB (s, χ) hmem) χ (Fin.snoc a x)).not.mpr (hneg'.2 (s, χ) hmem)
    · rintro ⟨_, ⟨c, hc, rfl⟩, hEval⟩
      have hcbound := BoolFormula.allAtoms_negDnf hbound c hc
      have hposB := (mem_partitionClause_bounded hcbound.1).2
      have hnegB := (mem_partitionClause_bounded hcbound.2).2
      simp only [BoolFormula.eval_inf, BoolFormula.eval_listInf, List.mem_map] at hEval
      rcases hEval with ⟨⟨hsPos, hsNeg⟩, hEx⟩
      change BoolFormula.eval (fun g ↦ Formula.Realize (g.toFormula rels) a)
        (elimExistsLocalBool rels k r _) at hEx
      rw [← BoolFormula.realize_toFormula_iff, ← elimExistsLocal,
        ← realize_elimExistsLocal_iff rels hrels] at hEx
      obtain ⟨x, hx⟩ := hEx
      simp only [ballRelativize_inf, ballRelativize_listInf, List.mem_map,
        exists_exists_and_eq_and, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_listInf] at hx
      refine ⟨x, c, hc, ?_, ?_⟩
      · rw [realize_partitionClause]
        refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
        · simpa [BoolFormula.eval, GaifmanAtom.toFormula] using hsPos _ ⟨p, hp, rfl⟩
        · exact (realize_ballRelativize_ballRelativize_iff rels hrels
            (hposB p hp) p.2 (Fin.snoc a x)).mp (hx.1 _ ⟨p, hp, rfl⟩)
      · rw [realize_partitionClause_neg]
        refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
        · simpa [BoolFormula.eval_not, BoolFormula.eval, GaifmanAtom.toFormula] using
            hsNeg _ ⟨p, hp, rfl⟩
        · have hx2 := hx.2 _ ⟨p, hp, rfl⟩
          simp only [ballRelativize_not, BoundedFormula.realize_not] at hx2
          exact (realize_ballRelativize_ballRelativize_iff rels hrels
            (hnegB p hp) p.2 (Fin.snoc a x)).not.mp hx2

/-- Computable Gaifman normal form of a `k`-variable formula `φ : L.Formula (Fin k)` over a
finite relational signature `L` given by `rels`. -/
def gaifmanNormalForm {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) {k : ℕ} (φ : L.Formula (Fin k)) : L.Formula (Fin k) :=
  (gaifmanNormalFormAux rels (BoundedFormula.ofFormula φ)).toFormula rels

/-- **Gaifman's Locality Theorem (Semantic Equivalence)**: for every `L`-structure `M` and tuple
`a : Fin k → M`, `gaifmanNormalForm rels φ` holds at `a` if and only if `φ` holds at `a`. -/
theorem realize_gaifmanNormalForm_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k : ℕ} (φ : L.Formula (Fin k)) (a : Fin k → M) :
    Formula.Realize (gaifmanNormalForm rels φ) a ↔ Formula.Realize φ a := by
  rw [gaifmanNormalForm, ← realize_gaifmanNormalFormAux_iff rels hrels,
    BoundedFormula.realize_ofFormula]

/-- **Gaifman's Locality Theorem (Syntactic Bounds)**: for any `ν ≥ φ.quantifierRank`,
`gaifmanNormalForm rels φ` is a Boolean combination of `r`-local formulas around `Fin k` and
basic local sentences with `r ≤ gaifmanRadius ν ≤ 7^ν` and `1 ≤ q ≤ k + ν`. -/
theorem isBoolComb_gaifmanNormalForm {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) {k ν : ℕ} (φ : L.Formula (Fin k))
    (hν : φ.quantifierRank ≤ ν) :
    IsBoolComb (IsGaifmanAtom rels k (gaifmanRadius ν) (k + ν))
      (gaifmanNormalForm rels φ) := by
  have h0 := BoolFormula.isBoolComb_toFormula rels
    (gaifmanNormalFormAux_boundedBy rels (BoundedFormula.ofFormula φ))
  rw [BoundedFormula.quantifierRank_ofFormula] at h0
  exact h0.mono fun _ ha ↦ isGaifmanAtom_mono rels (gaifmanRadius_mono hν) (by omega) ha

/-- **Gaifman's Locality Theorem (Explicit `7^ν` Radius Bound)**: for any `ν ≥ φ.quantifierRank`,
`gaifmanNormalForm rels φ` is a Boolean combination of `r`-local formulas around `Fin k` and
basic local sentences with `r ≤ 7 ^ ν` and `1 ≤ q ≤ k + ν`. -/
theorem isBoolComb_gaifmanNormalForm_pow {L : Language.{u, v}} [L.IsRelational]
    (rels : List (Σ n, L.Relations n)) {k ν : ℕ} (φ : L.Formula (Fin k))
    (hν : φ.quantifierRank ≤ ν) :
    IsBoolComb (IsGaifmanAtom rels k (7 ^ ν) (k + ν)) (gaifmanNormalForm rels φ) :=
  (isBoolComb_gaifmanNormalForm rels φ hν).mono fun _ ha ↦
    isGaifmanAtom_mono rels (gaifmanRadius_le_pow ν) le_rfl ha

end MainTheorem

/-! ### Sentence Normal Form without 0-ary Relations -/

section SentenceNormalForm

private def emptyTermElim {L : Language.{u, v}} [L.IsRelational] {α : Type*} [IsEmpty α] :
    L.Term α → Empty
  | .var a => isEmptyElim a
  | .func f _ => isEmptyElim f

/-- Decidable evaluation of any `0`-variable formula `ψ : L.Formula (Fin 0)` in an empty
`L`-structure when `L` is relational with no `0`-ary relation symbols. -/
def evalEmpty {L : Language.{u, v}} [L.IsRelational] (h0 : IsEmpty (L.Relations 0)) :
    L.Formula (Fin 0) → Bool
  | .falsum => false
  | .equal t₁ _ => isEmptyElim (emptyTermElim t₁)
  | .rel (l := 0) R _ => isEmptyElim (h0.false R)
  | .rel (l := _ + 1) _ ts => isEmptyElim (emptyTermElim (ts 0))
  | .imp φ₁ φ₂ => !(evalEmpty h0 φ₁) || evalEmpty h0 φ₂
  | .all _ => true

private theorem realize_empty_iff {L : Language.{u, v}} {N : Type w} [L.Structure N]
    [L.IsRelational] [IsEmpty N] (h0 : IsEmpty (L.Relations 0)) (v : Fin 0 → N) :
    ∀ ψ : L.Formula (Fin 0), Formula.Realize ψ v ↔ evalEmpty h0 ψ = true
  | .falsum => by simp [evalEmpty, Formula.Realize, BoundedFormula.Realize]
  | .equal t₁ _ => isEmptyElim (emptyTermElim t₁)
  | .rel (l := 0) R _ => isEmptyElim (h0.false R)
  | .rel (l := _ + 1) _ ts => isEmptyElim (emptyTermElim (ts 0))
  | .imp φ₁ φ₂ => by
    have ih₁ := realize_empty_iff h0 v φ₁; have ih₂ := realize_empty_iff h0 v φ₂
    simp only [evalEmpty, Bool.or_eq_true, Bool.not_eq_true']
    rw [Formula.Realize, BoundedFormula.realize_imp]
    change (Formula.Realize φ₁ v → Formula.Realize φ₂ v) ↔ _
    rw [ih₁, ih₂]; cases evalEmpty h0 φ₁ <;> cases evalEmpty h0 φ₂ <;> simp
  | .all _ => by
    simp only [evalEmpty, Formula.Realize, BoundedFormula.realize_all, iff_true]
    exact fun x ↦ isEmptyElim x

/-- Every `0`-variable `r`-local formula `(ballRelativize rels r ψ) : L.Formula (Fin 0)` evaluates
identically across all `L`-structures `M`, matching `evalEmpty h0 ψ = true`. -/
theorem realize_evalEmpty {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    (h0 : IsEmpty (L.Relations 0)) (r : ℕ) (ψ : L.Formula (Fin 0)) (a : Fin 0 → M) :
    Formula.Realize (ballRelativize rels r ψ) a ↔ evalEmpty h0 ψ = true := by
  rw [realize_ballRelativize_formula_iff rels hrels r]
  have : IsEmpty (gaifmanBallSubstructure L M a r) := ⟨fun u ↦ by
    obtain ⟨i, _⟩ := mem_gaifmanBallSubstructure_iff.mp u.2; exact Fin.elim0 i⟩
  exact realize_empty_iff h0 _ ψ

/-- Predicate asserting that an `L`-sentence is a basic local sentence with radius `r ≤ rBound`
and threshold `1 ≤ q ≤ qBound`. -/
@[expose] def IsBasicLocalSentenceAtom {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (rBound qBound : ℕ) (σ : L.Sentence) : Prop :=
  ∃ r q, r ≤ rBound ∧ 1 ≤ q ∧ q ≤ qBound ∧ IsBasicLocalSentence rels r q σ

/-- Monotonicity of `IsBasicLocalSentenceAtom` in the radius and threshold bounds. -/
theorem isBasicLocalSentenceAtom_mono {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    {r₁ r₂ q₁ q₂ : ℕ} (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) {σ : L.Sentence}
    (h : IsBasicLocalSentenceAtom rels r₁ q₁ σ) : IsBasicLocalSentenceAtom rels r₂ q₂ σ := by
  rcases h with ⟨r, q, hr1, hq1, hq2, hbls⟩
  exact ⟨r, q, hr1.trans hr, hq1, hq2.trans hq, hbls⟩

private def gaifmanSentenceFromBool {L : Language.{u, v}} [L.IsRelational]
    (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n)) :
    BoolFormula (GaifmanAtom L 0) → L.Sentence
  | .atom (.localFormula _ ψ) => if evalEmpty h0 ψ then ⊤ else ⊥
  | .atom (.basicLocal r q θ) => basicLocalSentence rels r q θ
  | .falsum => ⊥
  | .imp b₁ b₂ => (gaifmanSentenceFromBool h0 rels b₁).imp (gaifmanSentenceFromBool h0 rels b₂)

/-- Computable Gaifman normal form for sentences over a finite relational signature with no
`0`-ary relation symbols. -/
def gaifmanSentenceNormalForm {L : Language.{u, v}} [L.IsRelational]
    (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n)) (φ : L.Sentence) :
    L.Sentence :=
  gaifmanSentenceFromBool h0 rels (gaifmanNormalFormAux rels φ)

private theorem realize_gaifmanSentenceFromBool {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels) :
    ∀ b : BoolFormula (GaifmanAtom L 0),
      (M ⊨ gaifmanSentenceFromBool h0 rels b) ↔
        Formula.Realize (b.toFormula rels) (default : Fin 0 → M)
  | .atom (.localFormula r₀ ψ) => by
    have hψ := realize_evalEmpty (M := M) rels hrels h0 r₀ ψ (default : Fin 0 → M)
    dsimp only [gaifmanSentenceFromBool, BoolFormula.toFormula, GaifmanAtom.toFormula]
    rw [hψ]; cases evalEmpty h0 ψ <;> simp [Sentence.Realize]
  | .atom (.basicLocal _ _ _) => by
    simp [gaifmanSentenceFromBool, BoolFormula.toFormula, GaifmanAtom.toFormula,
      realize_relabel_empty_sentence]
  | .falsum => by
    simp [gaifmanSentenceFromBool, BoolFormula.toFormula, Sentence.Realize, Formula.Realize]
  | .imp b₁ b₂ => by
    have ih₁ := realize_gaifmanSentenceFromBool (M := M) h0 rels hrels b₁
    have ih₂ := realize_gaifmanSentenceFromBool (M := M) h0 rels hrels b₂
    simp only [gaifmanSentenceFromBool, Sentence.Realize] at ih₁ ih₂ ⊢
    simp only [BoolFormula.toFormula, Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

/-- **Gaifman's Sentence Normal Form (Semantic Equivalence)**: when `L` has no `0`-ary relations,
every `L`-sentence `φ` is semantically equivalent to `gaifmanSentenceNormalForm h0 rels φ`. -/
theorem realize_gaifmanSentenceNormalForm_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels) (φ : L.Sentence) :
    (M ⊨ gaifmanSentenceNormalForm h0 rels φ) ↔ (M ⊨ φ) := by
  rw [gaifmanSentenceNormalForm, realize_gaifmanSentenceFromBool h0 rels hrels,
    ← realize_gaifmanNormalFormAux_iff rels hrels φ (default : Fin 0 → M)]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim]

private theorem isBoolComb_gaifmanSentenceFromBool {L : Language.{u, v}} [L.IsRelational]
    (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n)) {rBound qBound : ℕ} :
    ∀ {b : BoolFormula (GaifmanAtom L 0)},
      b.allAtoms (GaifmanAtom.BoundedBy rBound qBound) →
      IsBoolComb (IsBasicLocalSentenceAtom rels rBound qBound)
        (gaifmanSentenceFromBool h0 rels b)
  | .atom (.localFormula _ ψ), _ => by
    dsimp only [gaifmanSentenceFromBool]
    cases evalEmpty h0 ψ
    · exact .falsum
    · exact .top
  | .atom (.basicLocal r q θ), ⟨hr, hq1, hq2⟩ => by
    dsimp only [gaifmanSentenceFromBool]
    exact .atom ⟨r, q, hr, hq1, hq2, hq1, θ, rfl⟩
  | .falsum, _ => .falsum
  | .imp _ _, h =>
    .imp (isBoolComb_gaifmanSentenceFromBool h0 rels h.1)
      (isBoolComb_gaifmanSentenceFromBool h0 rels h.2)

/-- **Gaifman's Sentence Normal Form (Syntactic Bounds)**: when `L` has no `0`-ary relations and
`φ.quantifierRank ≤ ν`, `gaifmanSentenceNormalForm h0 rels φ` is a Boolean combination of basic
local sentences with `r ≤ gaifmanRadius ν ≤ 7^ν` and `1 ≤ q ≤ ν`. -/
theorem isBoolComb_gaifmanSentenceNormalForm {L : Language.{u, v}} [L.IsRelational]
    (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n)) {ν : ℕ}
    (φ : L.Sentence) (hν : φ.quantifierRank ≤ ν) :
    IsBoolComb (IsBasicLocalSentenceAtom rels (gaifmanRadius ν) ν)
      (gaifmanSentenceNormalForm h0 rels φ) := by
  have h := isBoolComb_gaifmanSentenceFromBool h0 rels
    (gaifmanNormalFormAux_boundedBy rels φ)
  rw [zero_add] at h
  exact h.mono fun _ ha ↦ isBasicLocalSentenceAtom_mono rels (gaifmanRadius_mono hν) hν ha

/-- **Gaifman's Sentence Normal Form (Explicit `7^ν` Radius Bound)**: when `L` has no `0`-ary
relations and `φ.quantifierRank ≤ ν`, `gaifmanSentenceNormalForm h0 rels φ` is a Boolean
combination of basic local sentences with `r ≤ 7 ^ ν` and `1 ≤ q ≤ ν`. -/
theorem isBoolComb_gaifmanSentenceNormalForm_pow {L : Language.{u, v}} [L.IsRelational]
    (h0 : IsEmpty (L.Relations 0)) (rels : List (Σ n, L.Relations n)) {ν : ℕ}
    (φ : L.Sentence) (hν : φ.quantifierRank ≤ ν) :
    IsBoolComb (IsBasicLocalSentenceAtom rels (7 ^ ν) ν)
      (gaifmanSentenceNormalForm h0 rels φ) :=
  (isBoolComb_gaifmanSentenceNormalForm h0 rels φ hν).mono fun _ ha ↦
    isBasicLocalSentenceAtom_mono rels (gaifmanRadius_le_pow ν) le_rfl ha

end SentenceNormalForm

end PaperLib.FirstOrder.Language
