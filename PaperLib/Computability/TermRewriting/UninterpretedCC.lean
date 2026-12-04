module

public import PaperLib.Logic.ProofTheory.Rewriting
public import PaperLib.Logic.ProofTheory.AbstractRewriting
public import PaperLib.Computability.TermRewriting.GroundCongruence
public import Mathlib.Data.Multiset.DershowitzManna

import Mathlib.Data.Finset.Card
import Mathlib.Order.RelClasses

/-!
# Uninterpreted Congruence Closure via Canonical Ground Term Rewriting

This module develops the rewriting-theoretic foundations of uninterpreted congruence closure over
first-order ground terms (`GroundTerm F ar`), including single-step ground term rewriting
(`TermRewriteStep`), equivalence with uninterpreted ground congruence closure, interreduced
systems (`IsReducedTermSystem`), flat and constant rewrite rules (`FlatOrConstRule`), termination
via Dershowitz--Manna multiset orderings, and the diamond property and confluence for reduced
flat-or-constant systems.

## Main declarations

* **General ground term rewriting**: `FirstOrder.Language.TermRewriteStep`,
  `FirstOrder.Language.reflTransGen_func_congr`, `FirstOrder.Language.eqvGen_func_congr`,
  `FirstOrder.Language.eqvGen_termRewriteStep_iff_groundCongruenceClosure`,
  `FirstOrder.Language.IsReducedTermSystem`,
  `FirstOrder.Language.eq_of_eqvGen_of_isNormalForm_of_isConfluent_term`.
* **Flat and constant rewrite rules, termination, and confluence**:
  `FirstOrder.Language.FlatOrConstRule`, `FirstOrder.Language.FlatOrConstRule.lhs`,
  `FirstOrder.Language.FlatOrConstRule.rhsConst`, `FirstOrder.Language.FlatOrConstRule.rhs`,
  `FirstOrder.Language.FlatOrConstRule.toPair`, `FirstOrder.Language.FlatOrConstRule.toPairs`,
  `FirstOrder.Language.FlatOrConstRule.IsOrientedBy`,
  `FirstOrder.Language.IsFlatSystemOrientedBy`, `FirstOrder.Language.constMultiset`,
  `FirstOrder.Language.isTerminating_flatOrConst`,
  `FirstOrder.Language.hasDiamond_of_isReduced_flatOrConst`,
  `FirstOrder.Language.isConfluent_of_isReduced_flatOrConst`.

## Formalization notes

None.
-/

public section

universe u v

namespace FirstOrder.Language

section GeneralGroundRewriting

variable {F : Type u} {ar : F → ℕ}

/-- Single-step ground term rewrite relation `TermRewriteStep R s t` induced by a set of ground
rewrite pairs `R : Set (GroundTerm F ar × GroundTerm F ar)`: either a root step `(s, t) ∈ R` or
rewriting one argument `i : Fin n` of `Term.func f a` while keeping all `j ≠ i` equal. -/
inductive TermRewriteStep (R : Set (GroundTerm F ar × GroundTerm F ar)) :
    GroundTerm F ar → GroundTerm F ar → Prop where
  /-- Root rewrite step `(l, r) ∈ R`. -/
  | root {l r : GroundTerm F ar} (h : (l, r) ∈ R) : TermRewriteStep R l r
  /-- Congruence step under an `n`-ary function symbol `f` at argument index `i`. -/
  | cong {n : ℕ} (f : (ofArity F ar).Functions n) {a b : Fin n → GroundTerm F ar}
      (i : Fin n) (hstep : TermRewriteStep R (a i) (b i))
      (heq : ∀ j : Fin n, j ≠ i → a j = b j) :
      TermRewriteStep R (Term.func f a) (Term.func f b)

/-- Monotonicity of `TermRewriteStep` with respect to rule-set inclusion. -/
theorem TermRewriteStep.mono {R₁ R₂ : Set (GroundTerm F ar × GroundTerm F ar)} (h : R₁ ⊆ R₂)
    {s t : GroundTerm F ar} (hst : TermRewriteStep R₁ s t) : TermRewriteStep R₂ s t := by
  induction hst with
  | root hr => exact .root (h hr)
  | cong f i _ heq ih => exact .cong f i ih heq

/-- No term rewrites under the empty set of ground rewrite rules `∅`. -/
@[simp]
theorem termRewriteStep_empty (s t : GroundTerm F ar) :
    TermRewriteStep (∅ : Set (GroundTerm F ar × GroundTerm F ar)) s t ↔ False := by
  refine ⟨fun h ↦ ?_, False.elim⟩
  induction h with
  | root hr => exact Set.notMem_empty _ hr
  | cong _ _ _ _ ih => exact ih

/-- Characterization of `TermRewriteStep (R₁ ∪ R₂)` as the union of `TermRewriteStep R₁` and
`TermRewriteStep R₂`. -/
theorem termRewriteStep_union_iff {R₁ R₂ : Set (GroundTerm F ar × GroundTerm F ar)}
    {s t : GroundTerm F ar} :
    TermRewriteStep (R₁ ∪ R₂) s t ↔ TermRewriteStep R₁ s t ∨ TermRewriteStep R₂ s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (TermRewriteStep.mono Set.subset_union_left)
    (TermRewriteStep.mono Set.subset_union_right)⟩
  induction h with
  | root hr =>
    rcases hr with hr | hr
    · exact Or.inl (.root hr)
    · exact Or.inr (.root hr)
  | cong f i _ heq ih =>
    rcases ih with ih | ih
    · exact Or.inl (.cong f i ih heq)
    · exact Or.inr (.cong f i ih heq)

/-- Every pair `(l, r) ∈ R` induces a root step `TermRewriteStep R l r`. -/
theorem TermRewriteStep.of_mem {R : Set (GroundTerm F ar × GroundTerm F ar)}
    {l r : GroundTerm F ar} (h : (l, r) ∈ R) : TermRewriteStep R l r :=
  .root h

/-- Single-argument context step for `GroundTerm.func f`. -/
theorem TermRewriteStep.func_arg {R : Set (GroundTerm F ar × GroundTerm F ar)} (f : F)
    {a b : Fin (ar f) → GroundTerm F ar} (i : Fin (ar f))
    (hstep : TermRewriteStep R (a i) (b i)) (heq : ∀ j : Fin (ar f), j ≠ i → a j = b j) :
    TermRewriteStep R (GroundTerm.func f a) (GroundTerm.func f b) :=
  .cong ⟨f, rfl⟩ i hstep heq

private lemma reflTransGen_func_single {R : Set (GroundTerm F ar × GroundTerm F ar)}
    {n : ℕ} (f : (ofArity F ar).Functions n) (a : Fin n → GroundTerm F ar)
    (idx : Fin n) {x y : GroundTerm F ar}
    (h : Relation.ReflTransGen (TermRewriteStep R) x y) :
    Relation.ReflTransGen (TermRewriteStep R)
      (Term.func f fun i ↦ if i = idx then x else a i)
      (Term.func f fun i ↦ if i = idx then y else a i) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.tail (TermRewriteStep.cong f idx ?_ fun j hj ↦ ?_)
    · simp only [↓reduceIte]
      exact hstep
    · simp only [hj, ↓reduceIte]

private lemma eqvGen_func_single {R : Set (GroundTerm F ar × GroundTerm F ar)}
    {n : ℕ} (f : (ofArity F ar).Functions n) (a : Fin n → GroundTerm F ar)
    (idx : Fin n) {x y : GroundTerm F ar}
    (h : Relation.EqvGen (TermRewriteStep R) x y) :
    Relation.EqvGen (TermRewriteStep R)
      (Term.func f fun i ↦ if i = idx then x else a i)
      (Term.func f fun i ↦ if i = idx then y else a i) := by
  induction h with
  | rel _ _ hstep =>
    refine .rel _ _ (TermRewriteStep.cong f idx ?_ fun j hj ↦ ?_)
    · simp only [↓reduceIte]
      exact hstep
    · simp only [hj, ↓reduceIte]
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Multi-step congruence: if `ReflTransGen (TermRewriteStep R) (a i) (b i)` for every `i`, then
`ReflTransGen (TermRewriteStep R) (Term.func f a) (Term.func f b)`. -/
theorem reflTransGen_func_congr {R : Set (GroundTerm F ar × GroundTerm F ar)}
    {n : ℕ} (f : (ofArity F ar).Functions n) {a b : Fin n → GroundTerm F ar}
    (h : ∀ i : Fin n, Relation.ReflTransGen (TermRewriteStep R) (a i) (b i)) :
    Relation.ReflTransGen (TermRewriteStep R) (Term.func f a) (Term.func f b) := by
  classical
  have hprefix : ∀ k : ℕ, k ≤ n → Relation.ReflTransGen (TermRewriteStep R)
      (Term.func f a) (Term.func f fun i : Fin n ↦ if i.val < k then b i else a i) := by
    intro k hk
    induction k with
    | zero =>
      have hfn : (fun i : Fin n ↦ if i.val < 0 then b i else a i) = a := by
        ext i; simp
      rw [hfn]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      have hstep := reflTransGen_func_single f
        (fun i : Fin n ↦ if i.val < k then b i else a i) idx (h idx)
      have h0 : (Term.func f fun i : Fin n ↦ if i = idx then a idx else
          if i.val < k then b i else a i) =
          Term.func f fun i : Fin n ↦ if i.val < k then b i else a i := by
        congr 1; ext i; by_cases hi : i = idx <;> simp [hi, idx]
      have h1 : (Term.func f fun i : Fin n ↦ if i = idx then b idx else
          if i.val < k then b i else a i) =
          Term.func f fun i : Fin n ↦ if i.val < k + 1 then b i else a i := by
        congr 1; ext i
        rcases lt_trichotomy i.val k with hlt | heq | hgt
        · have hne : i ≠ idx := fun h' ↦ Nat.ne_of_lt hlt (congrArg Fin.val h')
          simp [hne, hlt, Nat.lt_succ_of_lt hlt]
        · have hieq : i = idx := Fin.ext heq
          subst hieq; simp [idx]
        · have hne : i ≠ idx := fun h' ↦ Nat.ne_of_gt hgt (congrArg Fin.val h')
          have hn1 : ¬ (i.val < k) := Nat.not_lt_of_gt hgt
          have hn2 : ¬ (i.val < k + 1) := by omega
          simp [hne, hn1, hn2]
      rw [h0, h1] at hstep
      exact hprev.trans hstep
  have hfull := hprefix n le_rfl
  have hfn : (fun i : Fin n ↦ if i.val < n then b i else a i) = b := by
    ext i; simp [i.isLt]
  rwa [hfn] at hfull

/-- Equivalence-closure congruence: if `EqvGen (TermRewriteStep R) (a i) (b i)` for every `i`,
then `EqvGen (TermRewriteStep R) (Term.func f a) (Term.func f b)`. -/
theorem eqvGen_func_congr {R : Set (GroundTerm F ar × GroundTerm F ar)}
    {n : ℕ} (f : (ofArity F ar).Functions n) {a b : Fin n → GroundTerm F ar}
    (h : ∀ i : Fin n, Relation.EqvGen (TermRewriteStep R) (a i) (b i)) :
    Relation.EqvGen (TermRewriteStep R) (Term.func f a) (Term.func f b) := by
  classical
  have hprefix : ∀ k : ℕ, k ≤ n → Relation.EqvGen (TermRewriteStep R)
      (Term.func f a) (Term.func f fun i : Fin n ↦ if i.val < k then b i else a i) := by
    intro k hk
    induction k with
    | zero =>
      have hfn : (fun i : Fin n ↦ if i.val < 0 then b i else a i) = a := by
        ext i; simp
      rw [hfn]
      exact Relation.EqvGen.refl _
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      have hstep := eqvGen_func_single f
        (fun i : Fin n ↦ if i.val < k then b i else a i) idx (h idx)
      have h0 : (Term.func f fun i : Fin n ↦ if i = idx then a idx else
          if i.val < k then b i else a i) =
          Term.func f fun i : Fin n ↦ if i.val < k then b i else a i := by
        congr 1; ext i; by_cases hi : i = idx <;> simp [hi, idx]
      have h1 : (Term.func f fun i : Fin n ↦ if i = idx then b idx else
          if i.val < k then b i else a i) =
          Term.func f fun i : Fin n ↦ if i.val < k + 1 then b i else a i := by
        congr 1; ext i
        rcases lt_trichotomy i.val k with hlt | heq | hgt
        · have hne : i ≠ idx := fun h' ↦ Nat.ne_of_lt hlt (congrArg Fin.val h')
          simp [hne, hlt, Nat.lt_succ_of_lt hlt]
        · have hieq : i = idx := Fin.ext heq
          subst hieq; simp [idx]
        · have hne : i ≠ idx := fun h' ↦ Nat.ne_of_gt hgt (congrArg Fin.val h')
          have hn1 : ¬ (i.val < k) := Nat.not_lt_of_gt hgt
          have hn2 : ¬ (i.val < k + 1) := by omega
          simp [hne, hn1, hn2]
      rw [h0, h1] at hstep
      exact hprev.trans _ _ _ hstep
  have hfull := hprefix n le_rfl
  have hfn : (fun i : Fin n ↦ if i.val < n then b i else a i) = b := by
    ext i; simp [i.isLt]
  rwa [hfn] at hfull

private lemma groundCongruenceClosure_of_termRewriteStep
    {R : Set (GroundTerm F ar × GroundTerm F ar)} {s t : GroundTerm F ar}
    (h : TermRewriteStep R s t) :
    Congruence.groundCongruenceClosure (ofArity F ar) R s t := by
  induction h with
  | root hr => exact Congruence.groundCongruenceClosure_of_mem hr
  | cong f i _ heq ih =>
    refine Congruence.groundCongruenceClosure_fun_equiv f fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; exact ih
    · rw [heq j hji]; exact Congruence.groundCongruenceClosure_refl R _

/-- The symmetric-reflexive-transitive closure `Relation.EqvGen (TermRewriteStep R)` coincides with
the uninterpreted ground congruence closure `Congruence.groundCongruenceClosure (ofArity F ar) R`.
-/
theorem eqvGen_termRewriteStep_iff_groundCongruenceClosure
    {R : Set (GroundTerm F ar × GroundTerm F ar)} {s t : GroundTerm F ar} :
    Relation.EqvGen (TermRewriteStep R) s t ↔
      Congruence.groundCongruenceClosure (ofArity F ar) R s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hr => exact groundCongruenceClosure_of_termRewriteStep hr
    | refl x => exact Congruence.groundCongruenceClosure_refl R x
    | symm _ _ _ ih => exact Congruence.groundCongruenceClosure_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Congruence.groundCongruenceClosure_trans ih₁ ih₂
  · let c : (ofArity F ar).Congruence (GroundTerm F ar) :=
      { toSetoid := ⟨Relation.EqvGen (TermRewriteStep R), Relation.EqvGen.is_equivalence _⟩
        fun_equiv' := fun {_} f {_ _} hf ↦ eqvGen_func_congr f hf }
    have hle : Congruence.groundCongruenceClosure (ofArity F ar) R ≤ c :=
      Congruence.groundCongruenceClosure_le_iff.mpr fun p hp ↦
        Relation.EqvGen.rel p.1 p.2 (TermRewriteStep.of_mem hp)
    exact hle h

/-- A ground rewrite system `R` is *reduced* (interreduced) if for every rule `p = (l, r) ∈ R`,
both `l` and `r` are normal forms with respect to `TermRewriteStep (R \ {p})`. -/
def IsReducedTermSystem (R : Set (GroundTerm F ar × GroundTerm F ar)) : Prop :=
  ∀ p ∈ R, Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.1 ∧
    Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.2

/-- Definitional expansion of `IsReducedTermSystem`. -/
theorem isReducedTermSystem_def (R : Set (GroundTerm F ar × GroundTerm F ar)) :
    IsReducedTermSystem R =
      (∀ p ∈ R, Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.1 ∧
        Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.2) := by
  rw [IsReducedTermSystem]

/-- Characterization of `IsReducedTermSystem R`. -/
@[simp, grind =]
theorem isReducedTermSystem_iff {R : Set (GroundTerm F ar × GroundTerm F ar)} :
    IsReducedTermSystem R ↔
      ∀ p ∈ R, Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.1 ∧
        Relation.IsNormalForm (TermRewriteStep (R \ {p})) p.2 := by
  rw [isReducedTermSystem_def]

/-- Decision criterion for ground congruence via confluent normal forms: if `TermRewriteStep R` is
confluent and `s, t` are normal forms with `groundCongruenceClosure (ofArity F ar) R s t`,
then `s = t`. -/
theorem eq_of_eqvGen_of_isNormalForm_of_isConfluent_term
    {R : Set (GroundTerm F ar × GroundTerm F ar)}
    (hconf : Relation.IsConfluent (TermRewriteStep R))
    {s t : GroundTerm F ar}
    (hcc : Congruence.groundCongruenceClosure (ofArity F ar) R s t)
    (hns : Relation.IsNormalForm (TermRewriteStep R) s)
    (hnt : Relation.IsNormalForm (TermRewriteStep R) t) : s = t :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent hconf
    (eqvGen_termRewriteStep_iff_groundCongruenceClosure.mpr hcc) hns hnt

end GeneralGroundRewriting

section FlatOrConstRules

/-- A flat or constant ground rewrite rule over function signature `(F, ar)` and constants `C`:
either a constant-to-constant rule `c₁ → c₂` or a flat-application-to-constant rule
`f(c₁, ..., c_k) → c`. -/
inductive FlatOrConstRule (F : Type u) (ar : F → ℕ) (C : Type v) : Type (max u v) where
  /-- Constant rewrite rule `lhs → rhs`. -/
  | const (lhs rhs : C) : FlatOrConstRule F ar C
  /-- Flat application rewrite rule `app.toTerm → rhs`. -/
  | flat (app : FlatApp F ar C) (rhs : C) : FlatOrConstRule F ar C
  deriving DecidableEq

namespace FlatOrConstRule

variable {F : Type u} {ar : F → ℕ} {C : Type v}

/-- Left-hand side ground term of a `FlatOrConstRule`. -/
def lhs : FlatOrConstRule F ar C → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))
  | .const l _ => constTerm l
  | .flat a _ => a.toTerm

/-- Definitional expansion of `FlatOrConstRule.lhs`. -/
theorem lhs_def (r : FlatOrConstRule F ar C) :
    r.lhs = match r with
      | .const l _ => constTerm l
      | .flat a _ => a.toTerm := by
  cases r <;> rfl

/-- Left-hand side of `FlatOrConstRule.const l r`. -/
@[simp]
theorem lhs_const (l r : C) :
    (FlatOrConstRule.const l r : FlatOrConstRule F ar C).lhs = constTerm l := by rfl

/-- Left-hand side of `FlatOrConstRule.flat a r`. -/
@[simp]
theorem lhs_flat (a : FlatApp F ar C) (r : C) :
    (FlatOrConstRule.flat a r).lhs = a.toTerm := by rfl

/-- Right-hand side constant of a `FlatOrConstRule`. -/
def rhsConst : FlatOrConstRule F ar C → C
  | .const _ r => r
  | .flat _ r => r

/-- Definitional expansion of `FlatOrConstRule.rhsConst`. -/
theorem rhsConst_def (r : FlatOrConstRule F ar C) :
    r.rhsConst = match r with
      | .const _ rhs => rhs
      | .flat _ rhs => rhs := by
  cases r <;> rfl

/-- Right-hand side constant of `FlatOrConstRule.const l r`. -/
@[simp]
theorem rhsConst_const (l r : C) :
    (FlatOrConstRule.const l r : FlatOrConstRule F ar C).rhsConst = r := by rfl

/-- Right-hand side constant of `FlatOrConstRule.flat a r`. -/
@[simp]
theorem rhsConst_flat (a : FlatApp F ar C) (r : C) :
    (FlatOrConstRule.flat a r).rhsConst = r := by rfl

/-- Right-hand side ground term `constTerm r.rhsConst` of a `FlatOrConstRule`. -/
def rhs (r : FlatOrConstRule F ar C) :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
  constTerm r.rhsConst

/-- Definitional expansion of `FlatOrConstRule.rhs`. -/
theorem rhs_def (r : FlatOrConstRule F ar C) : r.rhs = constTerm r.rhsConst := by rfl

/-- Convert a `FlatOrConstRule` to a ground term pair `(r.lhs, r.rhs)`. -/
def toPair (r : FlatOrConstRule F ar C) :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
  (r.lhs, r.rhs)

/-- Definitional expansion of `FlatOrConstRule.toPair`. -/
theorem toPair_def (r : FlatOrConstRule F ar C) : r.toPair = (r.lhs, r.rhs) := by rfl

/-- First projection of `FlatOrConstRule.toPair`. -/
@[simp]
theorem toPair_fst (r : FlatOrConstRule F ar C) : r.toPair.1 = r.lhs := by rfl

/-- Second projection of `FlatOrConstRule.toPair`. -/
@[simp]
theorem toPair_snd (r : FlatOrConstRule F ar C) : r.toPair.2 = r.rhs := by rfl

/-- `FlatOrConstRule.toPair` is injective. -/
theorem toPair_injective :
    Function.Injective (toPair (F := F) (ar := ar) (C := C)) := by
  intro r₁ r₂ h
  have hl : r₁.lhs = r₂.lhs := congrArg Prod.fst h
  have hr : r₁.rhsConst = r₂.rhsConst := constTerm_injective (congrArg Prod.snd h)
  cases r₁ with
  | const l₁ c₁ =>
    cases r₂ with
    | const l₂ c₂ =>
      simp only [lhs_const, constTerm_inj] at hl
      simp only [rhsConst_const] at hr
      subst hl; subst hr; rfl
    | flat a₂ c₂ =>
      simp only [lhs_const, lhs_flat] at hl
      exact False.elim (FlatApp.toTerm_ne_constTerm a₂ l₁ hl.symm)
  | flat a₁ c₁ =>
    cases r₂ with
    | const l₂ c₂ =>
      simp only [lhs_flat, lhs_const] at hl
      exact False.elim (FlatApp.toTerm_ne_constTerm a₁ l₂ hl)
    | flat a₂ c₂ =>
      simp only [lhs_flat, FlatApp.toTerm_inj] at hl
      simp only [rhsConst_flat] at hr
      subst hl; subst hr; rfl

/-- Two `FlatOrConstRule` values have equal term pairs iff they are equal. -/
@[simp]
theorem toPair_inj (r₁ r₂ : FlatOrConstRule F ar C) : r₁.toPair = r₂.toPair ↔ r₁ = r₂ :=
  toPair_injective.eq_iff

/-- Image of a set of `FlatOrConstRule` rules under `FlatOrConstRule.toPair`. -/
def toPairs (R : Set (FlatOrConstRule F ar C)) :
    Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :=
  toPair '' R

/-- Definitional expansion of `FlatOrConstRule.toPairs`. -/
theorem toPairs_def (R : Set (FlatOrConstRule F ar C)) : toPairs R = toPair '' R := by rfl

/-- Membership characterization for `FlatOrConstRule.toPairs`. -/
@[simp, grind =]
theorem mem_toPairs_iff {R : Set (FlatOrConstRule F ar C)}
    {p : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))} :
    p ∈ toPairs R ↔ ∃ r ∈ R, r.toPair = p := by
  rw [toPairs_def]
  exact Iff.rfl

/-- Orientation predicate on a single `FlatOrConstRule` with respect to `lt : C → C → Prop`:
`lt rhs lhs` on `const` rules and `True` on `flat` rules. -/
def IsOrientedBy (lt : C → C → Prop) : FlatOrConstRule F ar C → Prop
  | .const l r => lt r l
  | .flat _ _ => True

/-- Definitional expansion of `FlatOrConstRule.IsOrientedBy`. -/
theorem isOrientedBy_def (lt : C → C → Prop) (r : FlatOrConstRule F ar C) :
    r.IsOrientedBy lt = match r with
      | .const l rhs => lt rhs l
      | .flat _ _ => True := by
  cases r <;> rfl

/-- Characterization of `FlatOrConstRule.IsOrientedBy` on `const` rules. -/
@[simp]
theorem isOrientedBy_const (lt : C → C → Prop) (l r : C) :
    (FlatOrConstRule.const l r : FlatOrConstRule F ar C).IsOrientedBy lt ↔ lt r l := by
  rw [isOrientedBy_def]

/-- Characterization of `FlatOrConstRule.IsOrientedBy` on `flat` rules. -/
@[simp]
theorem isOrientedBy_flat (lt : C → C → Prop) (a : FlatApp F ar C) (r : C) :
    (FlatOrConstRule.flat a r).IsOrientedBy lt ↔ True := by
  rw [isOrientedBy_def]

end FlatOrConstRule

/-- Orientation predicate for a set of `FlatOrConstRule` rules with respect to `lt : C → C → Prop`.
-/
def IsFlatSystemOrientedBy {F : Type u} {ar : F → ℕ} {C : Type v}
    (lt : C → C → Prop) (R : Set (FlatOrConstRule F ar C)) : Prop :=
  ∀ r ∈ R, r.IsOrientedBy lt

/-- Definitional expansion of `IsFlatSystemOrientedBy`. -/
theorem isFlatSystemOrientedBy_def {F : Type u} {ar : F → ℕ} {C : Type v}
    (lt : C → C → Prop) (R : Set (FlatOrConstRule F ar C)) :
    IsFlatSystemOrientedBy lt R = ∀ r ∈ R, r.IsOrientedBy lt := by rfl

/-- Characterization of `IsFlatSystemOrientedBy`. -/
@[simp, grind =]
theorem isFlatSystemOrientedBy_iff {F : Type u} {ar : F → ℕ} {C : Type v}
    {lt : C → C → Prop} {R : Set (FlatOrConstRule F ar C)} :
    IsFlatSystemOrientedBy lt R ↔ ∀ r ∈ R, r.IsOrientedBy lt := by
  rw [isFlatSystemOrientedBy_def]

section Termination

variable {F : Type u} {ar : F → ℕ} {C : Type v}

private def sumSymMultiset {C : Type v} (tail : Multiset C) : F ⊕ C → Multiset C
  | Sum.inl _ => tail
  | Sum.inr c => c ::ₘ tail

/-- Multiset of all constant symbols `Sum.inr c` occurring in a ground term over `F ⊕ C`. -/
def constMultiset :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) → Multiset C
  | Term.var x => Empty.elim x
  | Term.func f ts =>
    sumSymMultiset ((Finset.univ : Finset (Fin _)).sum fun i ↦ constMultiset (ts i)) f.1

/-- Definitional expansion of `constMultiset` on `Term.func`. -/
@[simp]
theorem constMultiset_func {n : ℕ}
    (f : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    constMultiset (Term.func f ts) =
      let tail : Multiset C := (Finset.univ : Finset (Fin n)).sum fun i ↦ constMultiset (ts i)
      Sum.elim (fun _ ↦ tail) (fun c ↦ c ::ₘ tail) f.1 := by
  rcases f with ⟨x | c, hf⟩ <;> rfl

/-- Constant multiset of `constTerm c` is the singleton `{c}`. -/
@[simp]
theorem constMultiset_constTerm (c : C) :
    constMultiset (constTerm (F := F) (ar := ar) c) = {c} := by
  rw [constTerm_def, constMultiset_func]
  simp

/-- Constant multiset of a function application `Term.func ⟨Sum.inl f, hf⟩ ts`. -/
theorem constMultiset_func_inl {n : ℕ} (f : F) (hf : Sum.elim ar (fun _ ↦ 0) (Sum.inl f) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    constMultiset (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      ⟨Sum.inl f, hf⟩ ts) = ∑ i : Fin n, constMultiset (ts i) := by
  rw [constMultiset_func]
  rfl

/-- Constant multiset of `FlatApp.toTerm a` is the multiset of its constant arguments. -/
@[simp]
theorem constMultiset_flatApp_toTerm (a : FlatApp F ar C) :
    constMultiset a.toTerm = ∑ i : Fin (ar a.sym), ({a.args i} : Multiset C) := by
  rw [FlatApp.toTerm_def]
  have h := constMultiset_func_inl (F := F) (ar := ar) (C := C) a.sym rfl
    (fun i ↦ constTerm (a.args i))
  simp only [constMultiset_constTerm] at h
  exact h

private lemma prod_lex_iff {α : Type*} {β : Type*}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop} {p q : α × β} :
    Prod.Lex r₁ r₂ p q ↔ r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2 q.2) := by
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ hlt

private lemma termRewriteStep_flatOrConst_measure [Preorder C]
    {R : Set (FlatOrConstRule F ar C)}
    (horient : IsFlatSystemOrientedBy (· < ·) R)
    {s t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    (hst : TermRewriteStep (FlatOrConstRule.toPairs R) s t) :
    Prod.Lex (· < ·) (Multiset.IsDershowitzMannaLT (α := C))
      (t.size, constMultiset t) (s.size, constMultiset s) := by
  induction hst with
  | @root l r hr =>
    rcases (FlatOrConstRule.mem_toPairs_iff).mp hr with ⟨rule, hrule, hp⟩
    have h1 : l = rule.lhs := (congrArg Prod.fst hp).symm
    have h2 : r = rule.rhs := (congrArg Prod.snd hp).symm
    rw [h1, h2]
    cases rule with
    | const l' r' =>
      have hlt : r' < l' := horient _ hrule
      simp only [FlatOrConstRule.lhs_const, FlatOrConstRule.rhs_def,
        FlatOrConstRule.rhsConst_const, size_constTerm, constMultiset_constTerm]
      refine Prod.Lex.right _ ?_
      exact ⟨0, {r'}, {l'}, Multiset.singleton_ne_zero l', (zero_add _).symm, (zero_add _).symm,
        fun y hy ↦ ⟨l', Multiset.mem_singleton_self l', (Multiset.mem_singleton.mp hy).symm ▸ hlt⟩⟩
    | flat a r' =>
      simp only [FlatOrConstRule.lhs_flat, FlatOrConstRule.rhs_def,
        FlatOrConstRule.rhsConst_flat, size_constTerm, FlatApp.size_toTerm]
      refine Prod.Lex.left _ _ ?_
      have hp_pos := a.hpos
      omega
  | @cong n f ts us i _ heq ih =>
    rcases f with ⟨f | c, hf⟩
    · have hsum_size :
          (∑ j : Fin n, (us j).size) + (ts i).size = (∑ j : Fin n, (ts j).size) + (us i).size := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (us j).size) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ (ts j).size) (Finset.mem_univ i)]
        have hcongr : ∑ j ∈ Finset.univ.erase i, (us j).size =
            ∑ j ∈ Finset.univ.erase i, (ts j).size := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [heq j (Finset.ne_of_mem_erase hj)]
        omega
      rcases prod_lex_iff.mp ih with hsz | ⟨hsz_i, hcm⟩
      · refine Prod.Lex.left _ _ ?_
        simp only [Term.size_func]
        omega
      · have hsz_eq : (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl f, hf⟩ us).size =
            (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
              ⟨Sum.inl f, hf⟩ ts).size := by
          simp only [Term.size_func]
          omega
        rw [hsz_eq]
        refine Prod.Lex.right _ ?_
        have hcm1 : constMultiset (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl f, hf⟩ us) =
            constMultiset (us i) + ∑ j ∈ Finset.univ.erase i, constMultiset (us j) := by
          rw [constMultiset_func_inl]
          exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        have hcm2 : constMultiset (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl f, hf⟩ ts) =
            constMultiset (ts i) + ∑ j ∈ Finset.univ.erase i, constMultiset (ts j) := by
          rw [constMultiset_func_inl]
          exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        have herase : ∑ j ∈ Finset.univ.erase i, constMultiset (us j) =
            ∑ j ∈ Finset.univ.erase i, constMultiset (ts j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [heq j (Finset.ne_of_mem_erase hj)]
        rw [hcm1, hcm2, herase]
        rcases hcm with ⟨X, Y, Z, hZ, hY, hZ', hYZ⟩
        dsimp only at hY hZ'
        refine ⟨X + ∑ j ∈ Finset.univ.erase i, constMultiset (ts j), Y, Z, hZ, ?_, ?_, hYZ⟩
        · rw [hY, add_right_comm]
        · rw [hZ', add_right_comm]
    · have h0 : (0 : ℕ) = n := hf
      exact False.elim (Nat.not_lt_zero i.val (h0 ▸ i.isLt))

/-- Every `IsFlatSystemOrientedBy (· < ·)` system over a well-founded preorder `[Preorder C]`
`[WellFoundedLT C]` induces a terminating rewrite relation `TermRewriteStep (toPairs R)`. -/
theorem isTerminating_flatOrConst [Preorder C] [WellFoundedLT C]
    {R : Set (FlatOrConstRule F ar C)}
    (horient : IsFlatSystemOrientedBy (· < ·) R) :
    Relation.IsTerminating (TermRewriteStep (FlatOrConstRule.toPairs R)) := by
  let measure : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) → ℕ × Multiset C :=
    fun t ↦ (t.size, constMultiset t)
  have hwf : WellFounded (Prod.Lex (· < ·) (Multiset.IsDershowitzMannaLT (α := C))) :=
    WellFounded.prod_lex (wellFounded_lt (α := ℕ)) Multiset.wellFounded_isDershowitzMannaLT
  exact Subrelation.wf
    (fun h ↦ termRewriteStep_flatOrConst_measure horient h)
    (InvImage.wf measure hwf)

end Termination

section DiamondAndConfluence

variable {F : Type u} {ar : F → ℕ} {C : Type v}

private lemma flatOrConst_root_eq_of_eq_lhs
    {R : Set (FlatOrConstRule F ar C)}
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R))
    {r₁ r₂ : FlatOrConstRule F ar C} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hlhs : r₁.lhs = r₂.lhs) : r₁ = r₂ := by
  by_contra hne
  have hpne : r₁.toPair ≠ r₂.toPair := fun h ↦ hne (FlatOrConstRule.toPair_injective h)
  have hnf := (hred r₁.toPair ⟨r₁, hr₁, rfl⟩).1
  rw [FlatOrConstRule.toPair_fst, hlhs] at hnf
  exact hnf r₂.rhs (TermRewriteStep.root ⟨⟨r₂, hr₂, rfl⟩, hpne.symm⟩)

private lemma flatOrConst_no_proper_subterm_redex
    {R : Set (FlatOrConstRule F ar C)}
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R))
    {a : FlatApp F ar C} {d : C} (ha : FlatOrConstRule.flat a d ∈ R)
    (i : Fin (ar a.sym)) {u : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    (hu : TermRewriteStep (FlatOrConstRule.toPairs R) (constTerm (a.args i)) u) :
    False := by
  have hnf := (hred (FlatOrConstRule.flat a d).toPair ⟨_, ha, rfl⟩).1
  rw [FlatOrConstRule.toPair_fst, FlatOrConstRule.lhs_flat] at hnf
  rw [constTerm_def] at hu
  cases hu with
  | root hr =>
    rcases (FlatOrConstRule.mem_toPairs_iff).mp hr with ⟨r', hr', hp⟩
    rw [← constTerm_def] at hp
    have hpne : (constTerm (a.args i), u) ≠ (FlatOrConstRule.flat a d).toPair := by
      intro heq
      have h1 : constTerm (a.args i) = (FlatOrConstRule.flat a d).lhs := congrArg Prod.fst heq
      rw [FlatOrConstRule.lhs_flat] at h1
      exact FlatApp.toTerm_ne_constTerm a (a.args i) h1.symm
    let b : Fin (ar a.sym) → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
      fun j ↦ if j = i then u else constTerm (a.args j)
    refine hnf (GroundTerm.func (Sum.inl a.sym) b) ?_
    rw [FlatApp.toTerm_def]
    refine TermRewriteStep.cong (⟨Sum.inl a.sym, rfl⟩ :
      (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions (ar a.sym)) i ?_ fun j hj ↦ ?_
    · dsimp only [b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact TermRewriteStep.root ⟨⟨r', hr', hp⟩, hpne⟩
    · dsimp only [b]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  | cong _ j _ _ =>
    exact Fin.elim0 j

private lemma flatApp_func_eq_inv {n : ℕ}
    {f : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions n}
    {ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    {a : FlatApp F ar C}
    (h : Term.func f ts = a.toTerm) :
    ∃ hsym : (⟨n, f⟩ : Σ m, (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions m) =
      ⟨ar a.sym, ⟨Sum.inl a.sym, rfl⟩⟩,
      ∀ i : Fin n, ts i = constTerm (a.args (Fin.cast (congrArg Sigma.fst hsym) i)) := by
  rw [FlatApp.toTerm_def] at h
  simp only [Term.func.injEq] at h
  rcases h with ⟨har, hf, hts⟩
  have hsig : (⟨n, f⟩ : Σ m, (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions m) =
      ⟨ar a.sym, ⟨Sum.inl a.sym, rfl⟩⟩ := Sigma.ext har hf
  refine ⟨hsig, fun i ↦ ?_⟩
  subst har
  have hts' : ts = fun j ↦ constTerm (a.args j) := eq_of_heq hts
  exact congrFun hts' i

private lemma termRewriteStep_func_cases
    {R : Set (FlatOrConstRule F ar C)}
    {n : ℕ} (f : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    {t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))}
    (h : TermRewriteStep (FlatOrConstRule.toPairs R) (Term.func f ts) t) :
    (∃ r ∈ R, r.toPair = (Term.func f ts, t)) ∨
      ∃ us : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)),
        ∃ i : Fin n, t = Term.func f us ∧
          TermRewriteStep (FlatOrConstRule.toPairs R) (ts i) (us i) ∧
          ∀ j : Fin n, j ≠ i → ts j = us j := by
  cases h with
  | root hr =>
    rcases (FlatOrConstRule.mem_toPairs_iff).mp hr with ⟨r, hrR, hp⟩
    exact Or.inl ⟨r, hrR, hp⟩
  | cong _ i hti heq =>
    exact Or.inr ⟨_, i, rfl, hti, heq⟩

/-- Any reduced system `R : Set (FlatOrConstRule F ar C)` (`IsReducedTermSystem (toPairs R)`)
has no critical overlaps and satisfies `Relation.HasDiamond (TermRewriteStep (toPairs R))`. -/
theorem hasDiamond_of_isReduced_flatOrConst
    {R : Set (FlatOrConstRule F ar C)}
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R)) :
    Relation.HasDiamond (TermRewriteStep (FlatOrConstRule.toPairs R)) := by
  rw [Relation.hasDiamond_iff]
  intro s
  induction s with
  | var x => exact Empty.elim x
  | @func n f ts ih =>
    intro t₁ t₂ h₁ h₂ hne
    rcases termRewriteStep_func_cases f ts h₁ with
      ⟨r₁, hr₁, hp₁⟩ | ⟨us₁, i₁, rfl, hi₁, heq₁⟩ <;>
    rcases termRewriteStep_func_cases f ts h₂ with
      ⟨r₂, hr₂, hp₂⟩ | ⟨us₂, i₂, rfl, hi₂, heq₂⟩
    · have hl₁ : r₁.lhs = Term.func f ts := congrArg Prod.fst hp₁
      have hl₂ : r₂.lhs = Term.func f ts := congrArg Prod.fst hp₂
      have hr_eq := flatOrConst_root_eq_of_eq_lhs hred hr₁ hr₂ (hl₁.trans hl₂.symm)
      subst hr_eq
      have hpair := hp₁.symm.trans hp₂
      exact False.elim (hne (congrArg Prod.snd hpair))
    · have hl₁ : r₁.lhs = Term.func f ts := congrArg Prod.fst hp₁
      cases r₁ with
      | const c d =>
        rw [FlatOrConstRule.lhs_const, constTerm_def] at hl₁
        simp only [Term.func.injEq] at hl₁
        have h0 : n = 0 := hl₁.1.symm
        exact False.elim (Nat.not_lt_zero i₂.val (h0 ▸ i₂.isLt))
      | flat a d =>
        rw [FlatOrConstRule.lhs_flat] at hl₁
        obtain ⟨hsig, hts⟩ := flatApp_func_eq_inv hl₁.symm
        let idx : Fin (ar a.sym) := Fin.cast (congrArg Sigma.fst hsig) i₂
        rw [hts i₂] at hi₂
        exact False.elim (flatOrConst_no_proper_subterm_redex hred hr₁ idx hi₂)
    · have hl₂ : r₂.lhs = Term.func f ts := congrArg Prod.fst hp₂
      cases r₂ with
      | const c d =>
        rw [FlatOrConstRule.lhs_const, constTerm_def] at hl₂
        simp only [Term.func.injEq] at hl₂
        have h0 : n = 0 := hl₂.1.symm
        exact False.elim (Nat.not_lt_zero i₁.val (h0 ▸ i₁.isLt))
      | flat a d =>
        rw [FlatOrConstRule.lhs_flat] at hl₂
        obtain ⟨hsig, hts⟩ := flatApp_func_eq_inv hl₂.symm
        let idx : Fin (ar a.sym) := Fin.cast (congrArg Sigma.fst hsig) i₁
        rw [hts i₁] at hi₁
        exact False.elim (flatOrConst_no_proper_subterm_redex hred hr₂ idx hi₁)
    · by_cases hi : i₁ = i₂
      · subst hi
        have hne_i : us₁ i₁ ≠ us₂ i₁ := by
          intro hEq
          apply hne
          congr 1
          funext j
          by_cases hj : j = i₁
          · subst hj; exact hEq
          · exact (heq₁ j hj).symm.trans (heq₂ j hj)
        obtain ⟨w, hw₁, hw₂⟩ := ih i₁ (us₁ i₁) (us₂ i₁) hi₁ hi₂ hne_i
        let merged : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
          fun j ↦ if j = i₁ then w else us₁ j
        refine ⟨Term.func f merged, TermRewriteStep.cong f i₁ ?_ fun j hj ↦ ?_,
          TermRewriteStep.cong f i₁ ?_ fun j hj ↦ ?_⟩
        · dsimp only [merged]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hw₁
        · dsimp only [merged]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        · dsimp only [merged]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hw₂
        · dsimp only [merged]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
          exact (heq₂ j hj).symm.trans (heq₁ j hj)
      · let merged : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) :=
          fun j ↦ if j = i₁ then us₁ i₁ else if j = i₂ then us₂ i₂ else ts j
        refine ⟨Term.func f merged, TermRewriteStep.cong f i₂ ?_ fun j hj ↦ ?_,
          TermRewriteStep.cong f i₁ ?_ fun j hj ↦ ?_⟩
        · dsimp only [merged]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [← heq₁ i₂ (Ne.symm hi)]
          exact hi₂
        · dsimp only [merged]
          by_cases hj1 : j = i₁
          · subst hj1; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hj]
            exact (heq₁ j hj1).symm
        · dsimp only [merged]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [← heq₂ i₁ hi]
          exact hi₁
        · dsimp only [merged]
          by_cases hj2 : j = i₂
          · subst hj2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
              ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
            exact (heq₂ j hj2).symm

/-- Every reduced system `R : Set (FlatOrConstRule F ar C)` induces a confluent rewrite relation
`TermRewriteStep (toPairs R)`. -/
theorem isConfluent_of_isReduced_flatOrConst
    {R : Set (FlatOrConstRule F ar C)}
    (hred : IsReducedTermSystem (FlatOrConstRule.toPairs R)) :
    Relation.IsConfluent (TermRewriteStep (FlatOrConstRule.toPairs R)) :=
  (hasDiamond_of_isReduced_flatOrConst hred).isConfluent

end DiamondAndConfluence

end FlatOrConstRules

end FirstOrder.Language

end
