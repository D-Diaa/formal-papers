module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.FiniteModelTheory.ConjunctiveQuery

import Mathlib.Tactic.FinCases

/-!
# Second-Order Logic Syntax, Universal Second-Order Queries, and Monadic Disjunctive Datalog

This module develops second-order logic over relational signatures and instances
(`RelModelTheory.SO`), universal second-order queries (`RelModelTheory.SO.ForallSO`), semantic
entailment reductions (`RelModelTheory.FOEntails`, `RelModelTheory.FOEntailsForallSO`,
`RelModelTheory.foEntailsForallSO_iff_foEntails_body`), Monadic Disjunctive Datalog queries
(`RelModelTheory.MDDLQuery`) with homomorphism closure via pullback, and the computable language
instance on `relLanguageWithConst sig C`.
-/

@[expose] public section

universe u v w w₁ w₂

namespace PaperLib.RelModelTheory

open FirstOrder FirstOrder.Language

/-! ### 1. Signature and Instance Extensions -/

section Extensions

namespace RelSignature

/-- Adjoin a single fresh `r`-ary relation symbol to a relational signature `sig`. -/
@[reducible] def adjoin (sig : RelSignature.{u}) (r : ℕ) : RelSignature.{u} where
  Pred := sig.Pred ⊕ PUnit.{u + 1}
  arity := fun x ↦ Sum.casesOn x sig.arity (fun _ ↦ r)
/-- Definitional unfolding of `RelSignature.adjoin`. -/
theorem adjoin_def (sig : RelSignature.{u}) (r : ℕ) : sig.adjoin r =
    ⟨sig.Pred ⊕ PUnit.{u + 1}, fun x ↦ Sum.casesOn x sig.arity (fun _ ↦ r)⟩ := rfl
/-- Arity of an original predicate in `sig.adjoin r`. -/
theorem adjoin_arity_inl (sig : RelSignature.{u}) (r : ℕ) (P : sig.Pred) :
    (sig.adjoin r).arity (Sum.inl P) = sig.arity P := rfl
/-- Arity of the adjoined predicate in `sig.adjoin r`. -/
theorem adjoin_arity_inr (sig : RelSignature.{u}) (r : ℕ) (u₀ : PUnit.{u + 1}) :
    (sig.adjoin r).arity (Sum.inr u₀) = r := rfl

/-- Extend a relational signature `sig` by `k` fresh predicates with arities `ar : Fin k → ℕ`. -/
@[reducible] def extend {k : ℕ} (sig : RelSignature.{u}) (ar : Fin k → ℕ) : RelSignature.{u} where
  Pred := sig.Pred ⊕ ULift.{u} (Fin k)
  arity := fun x ↦ Sum.casesOn x sig.arity (fun i ↦ ar i.down)
/-- Definitional unfolding of `RelSignature.extend`. -/
theorem extend_def {k : ℕ} (sig : RelSignature.{u}) (ar : Fin k → ℕ) : sig.extend ar =
    ⟨sig.Pred ⊕ ULift.{u} (Fin k), fun x ↦ Sum.casesOn x sig.arity (fun i ↦ ar i.down)⟩ := rfl
/-- Arity of an original predicate in `sig.extend ar`. -/
theorem extend_arity_inl {k : ℕ} (sig : RelSignature.{u}) (ar : Fin k → ℕ) (P : sig.Pred) :
    (sig.extend ar).arity (Sum.inl P) = sig.arity P := rfl
/-- Arity of a fresh predicate `Sum.inr i` in `sig.extend ar`. -/
theorem extend_arity_inr {k : ℕ} (sig : RelSignature.{u}) (ar : Fin k → ℕ)
    (i : ULift.{u} (Fin k)) : (sig.extend ar).arity (Sum.inr i) = ar i.down := rfl

end RelSignature

namespace RelInstance

variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- Expand `I` to `sig.adjoin r` by interpreting the fresh `r`-ary predicate by `R`. -/
def adjoinRel (I : RelInstance sig C N) {r : ℕ} (R : Set (Fin r → I.domain)) :
    RelInstance (sig.adjoin r) C N where
  facts := {a | (∃ a₀ ∈ I.facts, a = ⟨Sum.inl a₀.pred, a₀.args⟩) ∨
    ∃ t ∈ R, a = ⟨Sum.inr PUnit.unit, fun i ↦ (t i).1⟩}
  domain := I.domain
  mem_domain_of_mem_facts := by
    rintro a (⟨a₀, ha₀, rfl⟩ | ⟨t, _, rfl⟩) i <;>
      [exact I.mem_domain_of_mem_facts ha₀ i; exact (t i).2]
/-- Definitional unfolding of `RelInstance.adjoinRel`. -/
theorem adjoinRel_def (I : RelInstance sig C N) {r : ℕ} (R : Set (Fin r → I.domain)) :
    I.adjoinRel R = ⟨{a | (∃ a₀ ∈ I.facts, a = ⟨Sum.inl a₀.pred, a₀.args⟩) ∨
        ∃ t ∈ R, a = ⟨Sum.inr PUnit.unit, fun i ↦ (t i).1⟩},
      I.domain, (I.adjoinRel R).mem_domain_of_mem_facts⟩ := rfl
/-- The domain of `I.adjoinRel R` equals `I.domain`. -/
@[simp, grind =] theorem adjoinRel_domain (I : RelInstance sig C N) {r : ℕ}
    (R : Set (Fin r → I.domain)) : (I.adjoinRel R).domain = I.domain := rfl

/-- Membership of original `sig`-facts in `I.adjoinRel R`. -/
@[simp] theorem mem_adjoinRel_facts_inl_iff (I : RelInstance sig C N) {r : ℕ}
    (R : Set (Fin r → I.domain)) (P : sig.Pred) (ts : Fin (sig.arity P) → C ⊕ N) :
    (⟨Sum.inl P, ts⟩ : RelAtom (sig.adjoin r) (C ⊕ N)) ∈ (I.adjoinRel R).facts ↔
      ⟨P, ts⟩ ∈ I.facts := by
  refine ⟨?_, fun h ↦ Or.inl ⟨⟨P, ts⟩, h, rfl⟩⟩
  rintro (⟨⟨pa, ta⟩, ha₀, heq⟩ | ⟨_, _, heq⟩)
  · obtain rfl : P = pa := Sum.inl.inj (congrArg RelAtom.pred heq)
    obtain rfl : ts = ta := eq_of_heq (RelAtom.ext_iff.mp heq).2; exact ha₀
  · exact absurd (congrArg RelAtom.pred heq) (by simp)

/-- Membership of the adjoined predicate's facts in `I.adjoinRel R`. -/
@[simp] theorem mem_adjoinRel_facts_inr_iff (I : RelInstance sig C N) {r : ℕ}
    (R : Set (Fin r → I.domain)) (u₀ : PUnit.{u + 1}) (ts : Fin r → C ⊕ N) :
    (⟨Sum.inr u₀, ts⟩ : RelAtom (sig.adjoin r) (C ⊕ N)) ∈ (I.adjoinRel R).facts ↔
      ∃ t ∈ R, ts = fun i ↦ (t i).1 := by
  refine ⟨?_, fun ⟨t, ht, hts⟩ ↦ by cases u₀; exact Or.inr ⟨t, ht, hts ▸ rfl⟩⟩
  rintro (⟨_, _, heq⟩ | ⟨t, ht, heq⟩)
  · exact absurd (congrArg RelAtom.pred heq) (by simp)
  · exact ⟨t, ht, eq_of_heq (RelAtom.ext_iff.mp heq).2⟩

/-- Membership of the adjoined predicate's facts in `I.adjoinRel R` on domain-valued tuples. -/
theorem mem_adjoinRel_facts_inr_of_mem (I : RelInstance sig C N) {r : ℕ}
    (R : Set (Fin r → I.domain)) (u₀ : PUnit.{u + 1}) (t : Fin r → I.domain) :
    (⟨Sum.inr u₀, fun i ↦ (t i).1⟩ : RelAtom (sig.adjoin r) (C ⊕ N)) ∈ (I.adjoinRel R).facts ↔
      t ∈ R := by
  rw [mem_adjoinRel_facts_inr_iff]
  exact ⟨fun ⟨t', ht', heq⟩ ↦ (funext fun i ↦ Subtype.ext (congrFun heq i)) ▸ ht',
    fun ht ↦ ⟨t, ht, rfl⟩⟩

/-- Expand `I` to `sig.extend ar` by interpreting each fresh predicate `i` by `Rs i`. -/
def extendRels (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) : RelInstance (sig.extend ar) C N where
  facts := {a | (∃ a₀ ∈ I.facts, a = ⟨Sum.inl a₀.pred, a₀.args⟩) ∨
    ∃ (j : Fin k) (t : Fin (ar j) → I.domain), t ∈ Rs j ∧ a = ⟨Sum.inr ⟨j⟩, fun i ↦ (t i).1⟩}
  domain := I.domain
  mem_domain_of_mem_facts := by
    rintro a (⟨a₀, ha₀, rfl⟩ | ⟨j, t, _, rfl⟩) i <;>
      [exact I.mem_domain_of_mem_facts ha₀ i; exact (t i).2]
/-- Definitional unfolding of `RelInstance.extendRels`. -/
theorem extendRels_def (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) : I.extendRels Rs =
      ⟨{a | (∃ a₀ ∈ I.facts, a = ⟨Sum.inl a₀.pred, a₀.args⟩) ∨ ∃ (j : Fin k)
        (t : Fin (ar j) → I.domain), t ∈ Rs j ∧ a = ⟨Sum.inr ⟨j⟩, fun i ↦ (t i).1⟩},
      I.domain, (I.extendRels Rs).mem_domain_of_mem_facts⟩ := rfl
/-- The domain of `I.extendRels Rs` equals `I.domain`. -/
@[simp, grind =] theorem extendRels_domain (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) : (I.extendRels Rs).domain = I.domain := rfl

/-- Membership of original `sig`-facts in `I.extendRels Rs`. -/
@[simp] theorem mem_extendRels_facts_inl_iff (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) (P : sig.Pred)
    (ts : Fin (sig.arity P) → C ⊕ N) :
    (⟨Sum.inl P, ts⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ (I.extendRels Rs).facts ↔
      ⟨P, ts⟩ ∈ I.facts := by
  refine ⟨?_, fun h ↦ Or.inl ⟨⟨P, ts⟩, h, rfl⟩⟩
  rintro (⟨⟨pa, ta⟩, ha₀, heq⟩ | ⟨_, _, _, heq⟩)
  · obtain rfl : P = pa := Sum.inl.inj (congrArg RelAtom.pred heq)
    obtain rfl : ts = ta := eq_of_heq (RelAtom.ext_iff.mp heq).2; exact ha₀
  · exact absurd (congrArg RelAtom.pred heq) (by simp)

/-- Membership of fresh predicate facts in `I.extendRels Rs`. -/
@[simp] theorem mem_extendRels_facts_inr_iff (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) (j : Fin k) (ts : Fin (ar j) → C ⊕ N) :
    (⟨Sum.inr ⟨j⟩, ts⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ (I.extendRels Rs).facts ↔
      ∃ t ∈ Rs j, ts = fun i ↦ (t i).1 := by
  refine ⟨?_, fun ⟨t, ht, hts⟩ ↦ Or.inr ⟨j, t, ht, hts ▸ rfl⟩⟩
  rintro (⟨_, _, heq⟩ | ⟨j', t, ht, heq⟩)
  · exact absurd (congrArg RelAtom.pred heq) (by simp)
  · obtain rfl : j = j' := congrArg ULift.down (Sum.inr.inj (congrArg RelAtom.pred heq))
    exact ⟨t, ht, eq_of_heq (RelAtom.ext_iff.mp heq).2⟩

/-- Restrict a `(sig.extend ar)`-instance `J` back to `sig`. -/
def restrictExtend {k : ℕ} {ar : Fin k → ℕ} (J : RelInstance (sig.extend ar) C N) :
    RelInstance sig C N where
  facts := {a : RelAtom sig (C ⊕ N) |
    (⟨Sum.inl a.pred, a.args⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ J.facts}
  domain := J.domain
  mem_domain_of_mem_facts ha i := J.mem_domain_of_mem_facts ha i
/-- Definitional unfolding of `RelInstance.restrictExtend`. -/
theorem restrictExtend_def {k : ℕ} {ar : Fin k → ℕ} (J : RelInstance (sig.extend ar) C N) :
    J.restrictExtend = ⟨{a : RelAtom sig (C ⊕ N) |
        (⟨Sum.inl a.pred, a.args⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ J.facts},
      J.domain, J.restrictExtend.mem_domain_of_mem_facts⟩ := rfl
/-- The domain of `J.restrictExtend` equals `J.domain`. -/
@[simp, grind =] theorem restrictExtend_domain {k : ℕ} {ar : Fin k → ℕ}
    (J : RelInstance (sig.extend ar) C N) : J.restrictExtend.domain = J.domain := rfl
/-- Fact membership in `J.restrictExtend`. -/
@[simp] theorem mem_restrictExtend_facts_iff {k : ℕ} {ar : Fin k → ℕ}
    (J : RelInstance (sig.extend ar) C N) (a : RelAtom sig (C ⊕ N)) : a ∈ J.restrictExtend.facts ↔
      (⟨Sum.inl a.pred, a.args⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ J.facts := Iff.rfl
/-- Restricting an expanded instance `I.extendRels Rs` recovers `I`. -/
@[simp] theorem restrictExtend_extendRels (I : RelInstance sig C N) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)) :
    (I.extendRels Rs).restrictExtend = I := by ext a <;> simp

/-- Every instance `J` over `sig.extend ar` equals `J.restrictExtend.extendRels Rs` for the
extracted interpretation `Rs` of the fresh predicates. -/
theorem eq_extendRels_restrictExtend {k : ℕ} {ar : Fin k → ℕ}
    (J : RelInstance (sig.extend ar) C N) :
    J = J.restrictExtend.extendRels (fun j : Fin k ↦
      {t : Fin (ar j) → J.restrictExtend.domain |
        (⟨Sum.inr ⟨j⟩, fun i ↦ (t i).1⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ J.facts}) := by
  refine RelInstance.ext (Set.ext fun a ↦ ?_) rfl
  rcases a with ⟨P | j, ts⟩
  · change _ ↔ (⟨Sum.inl P, ts⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ _
    rw [mem_extendRels_facts_inl_iff, mem_restrictExtend_facts_iff]
  · rcases j with ⟨j⟩; change _ ↔ (⟨Sum.inr ⟨j⟩, ts⟩ : RelAtom (sig.extend ar) (C ⊕ N)) ∈ _
    rw [mem_extendRels_facts_inr_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ ⟨ts i, J.mem_domain_of_mem_facts h i⟩, h, rfl⟩,
      fun ⟨_, ht, hts⟩ ↦ hts ▸ ht⟩

end RelInstance

end Extensions

end PaperLib.RelModelTheory

/-! ### 2. Second-Order Logic Syntax, Semantics, and First-Order Embedding -/

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

namespace SO

/-- Second-order bounded formulas over constants `C`, free individual variables `α`, relational
signature `sig`, and `n` bound individual variables. -/
inductive BoundedFormula (C : Type v) (α : Type w) :
    RelSignature.{u} → ℕ → Type (max (u + 1) v w)
  /-- Logical falsehood `⊥`. -/
  | falsum {sig : RelSignature.{u}} {n : ℕ} : BoundedFormula C α sig n
  /-- Equality of terms `t₁ = t₂`. -/
  | equal {sig : RelSignature.{u}} {n : ℕ} (t₁ t₂ : C ⊕ (α ⊕ Fin n)) : BoundedFormula C α sig n
  /-- Predicate atom `P(t₁, ..., tₖ)` over `sig`. -/
  | rel {sig : RelSignature.{u}} {n : ℕ} (P : sig.Pred)
      (ts : Fin (sig.arity P) → C ⊕ (α ⊕ Fin n)) : BoundedFormula C α sig n
  /-- Domain membership atom `⊤(t)`. -/
  | top {sig : RelSignature.{u}} {n : ℕ} (t : C ⊕ (α ⊕ Fin n)) : BoundedFormula C α sig n
  /-- Implication `φ → ψ`. -/
  | imp {sig : RelSignature.{u}} {n : ℕ} (φ ψ : BoundedFormula C α sig n) :
      BoundedFormula C α sig n
  /-- First-order universal quantification `∀ x, φ(x)` over `I.domain`. -/
  | all {sig : RelSignature.{u}} {n : ℕ} (φ : BoundedFormula C α sig (n + 1)) :
      BoundedFormula C α sig n
  /-- Second-order universal quantification `∀ R, φ(R)` over `r`-ary relations on `I.domain`. -/
  | allRel {sig : RelSignature.{u}} {n : ℕ} (r : ℕ)
      (φ : BoundedFormula C α (sig.adjoin r) n) : BoundedFormula C α sig n

/-- Open second-order formulas with free individual variables `α` and no bound variables. -/
abbrev Formula (sig : RelSignature.{u}) (C : Type v) (α : Type w) :
    Type (max (u + 1) v w) := BoundedFormula C α sig 0
/-- Closed second-order sentences over `(sig, C)`. -/
abbrev Sentence (sig : RelSignature.{u}) (C : Type v) : Type (max (u + 1) v) :=
  Formula sig C Empty

namespace BoundedFormula

variable {C : Type v} {α : Type w} {sig : RelSignature.{u}} {n : ℕ}

/-- Negation `¬ φ`. -/
def not (φ : BoundedFormula C α sig n) : BoundedFormula C α sig n := φ.imp .falsum
/-- Definitional unfolding of `SO.BoundedFormula.not`. -/
theorem not_def (φ : BoundedFormula C α sig n) : φ.not = φ.imp .falsum := rfl
/-- Logical truth `⊤`. -/
def topForm : BoundedFormula C α sig n := BoundedFormula.falsum.imp .falsum
/-- Definitional unfolding of `SO.BoundedFormula.topForm`. -/
theorem topForm_def :
    (topForm : BoundedFormula C α sig n) = BoundedFormula.falsum.imp .falsum := rfl
/-- Conjunction `φ ∧ ψ`. -/
def and (φ ψ : BoundedFormula C α sig n) : BoundedFormula C α sig n := (φ.imp ψ.not).not
/-- Definitional unfolding of `SO.BoundedFormula.and`. -/
theorem and_def (φ ψ : BoundedFormula C α sig n) : φ.and ψ = (φ.imp ψ.not).not := rfl
/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : BoundedFormula C α sig n) : BoundedFormula C α sig n := φ.not.imp ψ
/-- Definitional unfolding of `SO.BoundedFormula.or`. -/
theorem or_def (φ ψ : BoundedFormula C α sig n) : φ.or ψ = φ.not.imp ψ := rfl
/-- First-order existential quantification `∃ x, φ(x)`. -/
def ex (φ : BoundedFormula C α sig (n + 1)) : BoundedFormula C α sig n := φ.not.all.not
/-- Definitional unfolding of `SO.BoundedFormula.ex`. -/
theorem ex_def (φ : BoundedFormula C α sig (n + 1)) : φ.ex = φ.not.all.not := rfl
/-- Second-order existential quantification `∃ R, φ(R)`. -/
def exRel (r : ℕ) (φ : BoundedFormula C α (sig.adjoin r) n) : BoundedFormula C α sig n :=
  (allRel r φ.not).not
/-- Definitional unfolding of `SO.BoundedFormula.exRel`. -/
theorem exRel_def (r : ℕ) (φ : BoundedFormula C α (sig.adjoin r) n) :
    exRel r φ = (allRel r φ.not).not := rfl

end BoundedFormula

section TermEval

variable {sig : RelSignature.{u}} {C : Type v} {α : Type w} {N : Type w₁}

section TermEvalOps
variable (I : RelInstance sig C N) {n : ℕ} (v : α → I.domain) (xs : Fin n → I.domain)

/-- Evaluate a second-order term in `C ⊕ (α ⊕ Fin n)` to `C ⊕ N`. -/
def evalTermSum : C ⊕ (α ⊕ Fin n) → C ⊕ N
  | .inl c => .inl c | .inr (.inl a) => (v a).1 | .inr (.inr i) => (xs i).1
/-- Definitional unfolding of `SO.evalTermSum`. -/
theorem evalTermSum_def (t : C ⊕ (α ⊕ Fin n)) : evalTermSum I v xs t = match t with
    | .inl c => .inl c | .inr (.inl a) => (v a).1 | .inr (.inr i) => (xs i).1 := by
  rcases t with c | (a | i) <;> rfl
/-- Evaluation of `SO.evalTermSum` on constants. -/
@[simp] theorem evalTermSum_inl (c : C) : evalTermSum I v xs (.inl c) = .inl c := rfl
/-- Evaluation of `SO.evalTermSum` on free variables. -/
@[simp] theorem evalTermSum_inr_inl (a : α) : evalTermSum I v xs (.inr (.inl a)) = (v a).1 := rfl
/-- Evaluation of `SO.evalTermSum` on bound variables. -/
@[simp] theorem evalTermSum_inr_inr (i : Fin n) :
    evalTermSum I v xs (.inr (.inr i)) = (xs i).1 := rfl

/-- Evaluate a second-order term in `C ⊕ (α ⊕ Fin n)` inside `I.Carrier`. -/
def evalTermCarrier : C ⊕ (α ⊕ Fin n) → I.Carrier
  | .inl c => .const c | .inr (.inl a) => I.ofTerm (v a).1 (v a).2
  | .inr (.inr i) => I.ofTerm (xs i).1 (xs i).2
/-- Definitional unfolding of `SO.evalTermCarrier`. -/
theorem evalTermCarrier_def (t : C ⊕ (α ⊕ Fin n)) : evalTermCarrier I v xs t = match t with
    | .inl c => .const c | .inr (.inl a) => I.ofTerm (v a).1 (v a).2
    | .inr (.inr i) => I.ofTerm (xs i).1 (xs i).2 := by rcases t with c | (a | i) <;> rfl
/-- Evaluation of `SO.evalTermCarrier` on constants. -/
@[simp] theorem evalTermCarrier_inl (c : C) : evalTermCarrier I v xs (.inl c) = .const c := rfl
/-- Evaluation of `SO.evalTermCarrier` on free variables. -/
@[simp] theorem evalTermCarrier_inr_inl (a : α) :
    evalTermCarrier I v xs (.inr (.inl a)) = I.ofTerm (v a).1 (v a).2 := rfl
/-- Evaluation of `SO.evalTermCarrier` on bound variables. -/
@[simp] theorem evalTermCarrier_inr_inr (i : Fin n) :
    evalTermCarrier I v xs (.inr (.inr i)) = I.ofTerm (xs i).1 (xs i).2 := rfl
end TermEvalOps

private theorem ofTerm_eq_const_iff (I : RelInstance sig C N) (t : C ⊕ N) (ht : t ∈ I.domain)
    (c : C) : I.ofTerm t ht = .const c ↔ t = Sum.inl c := by rcases t with c' | n' <;> simp

private theorem ofTerm_eq_evalTermCarrier_iff (I : RelInstance sig C N) {n : ℕ}
    (v : α → I.domain) (xs : Fin n → I.domain) (u : C ⊕ N) (hu : u ∈ I.domain)
    (s : C ⊕ (α ⊕ Fin n)) :
    I.ofTerm u hu = evalTermCarrier I v xs s ↔ u = evalTermSum I v xs s := by
  let d : I.domain := ⟨u, hu⟩
  rcases s with c | (a | i)
  · exact ofTerm_eq_const_iff I u hu c
  · exact ⟨fun h ↦ congrArg Subtype.val (I.ofTerm_injective (a₁ := d) (a₂ := v a) h),
      fun h ↦ congrArg (fun x : I.domain ↦ I.ofTerm x.1 x.2) (Subtype.ext (a1 := d) (a2 := v a) h)⟩
  · exact ⟨fun h ↦ congrArg Subtype.val (I.ofTerm_injective (a₁ := d) (a₂ := xs i) h),
      fun h ↦ congrArg (fun x : I.domain ↦ I.ofTerm x.1 x.2)
        (Subtype.ext (a1 := d) (a2 := xs i) h)⟩

private theorem memDomain_evalTermCarrier_iff (I : RelInstance sig C N) {n : ℕ}
    (v : α → I.domain) (xs : Fin n → I.domain) (s : C ⊕ (α ⊕ Fin n)) :
    (evalTermCarrier I v xs s).MemDomain ↔ evalTermSum I v xs s ∈ I.domain := by
  rcases s with c | (a | i)
  · exact Iff.rfl
  · exact iff_of_true ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨_, (v a).2, rfl⟩)
      (v a).2
  · exact iff_of_true ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨_, (xs i).2, rfl⟩)
      (xs i).2

/-- Term equality in `I.Carrier` under `evalTermCarrier` coincides with equality in `C ⊕ N` under
`evalTermSum`. -/
theorem evalTermCarrier_eq_iff (I : RelInstance sig C N) {n : ℕ} (v : α → I.domain)
    (xs : Fin n → I.domain) (t₁ t₂ : C ⊕ (α ⊕ Fin n)) :
    evalTermCarrier I v xs t₁ = evalTermCarrier I v xs t₂ ↔
      evalTermSum I v xs t₁ = evalTermSum I v xs t₂ := by
  rcases t₁ with c₁ | (a₁ | i₁)
  · rcases t₂ with c₂ | (a₂ | i₂)
    · simp
    · simpa [eq_comm] using ofTerm_eq_const_iff I (v a₂).1 (v a₂).2 c₁
    · simpa [eq_comm] using ofTerm_eq_const_iff I (xs i₂).1 (xs i₂).2 c₁
  · exact (ofTerm_eq_evalTermCarrier_iff I v xs (v a₁).1 (v a₁).2 t₂).trans
      (by rw [evalTermSum_inr_inl, eq_comm])
  · exact (ofTerm_eq_evalTermCarrier_iff I v xs (xs i₁).1 (xs i₁).2 t₂).trans
      (by rw [evalTermSum_inr_inr, eq_comm])

end TermEval

namespace BoundedFormula

variable {C : Type v} {α : Type w} {N : Type w₁}

/-- Semantics of a second-order bounded formula on a relational instance `I`. -/
def Realize : ∀ {sig : RelSignature.{u}} {n : ℕ},
    BoundedFormula C α sig n → (I : RelInstance sig C N) →
      (α → I.domain) → (Fin n → I.domain) → Prop
  | _, _, .falsum, _, _, _ => False
  | _, _, .equal t₁ t₂, I, v, xs => evalTermCarrier I v xs t₁ = evalTermCarrier I v xs t₂
  | _, _, .rel P ts, I, v, xs => ⟨P, fun i ↦ evalTermSum I v xs (ts i)⟩ ∈ I.facts
  | _, _, .top t, I, v, xs => evalTermSum I v xs t ∈ I.domain
  | _, _, .imp φ ψ, I, v, xs => φ.Realize I v xs → ψ.Realize I v xs
  | _, _, .all φ, I, v, xs => ∀ x : I.domain, φ.Realize I v (Fin.snoc xs x)
  | _, _, .allRel r φ, I, v, xs => ∀ R : Set (Fin r → I.domain), φ.Realize (I.adjoinRel R) v xs

section RealizeLemmas
variable {sig : RelSignature.{u}} {n : ℕ} (I : RelInstance sig C N)
  (v : α → I.domain) (xs : Fin n → I.domain)

/-- Characterization of `SO.BoundedFormula.Realize` on `falsum`. -/
@[simp] theorem realize_falsum :
    (BoundedFormula.falsum : BoundedFormula C α sig n).Realize I v xs ↔ False := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `equal`. -/
@[simp] theorem realize_equal (t₁ t₂ : C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.equal t₁ t₂ : BoundedFormula C α sig n).Realize I v xs ↔
      evalTermCarrier I v xs t₁ = evalTermCarrier I v xs t₂ := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `rel`. -/
@[simp] theorem realize_rel (P : sig.Pred) (ts : Fin (sig.arity P) → C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.rel P ts).Realize I v xs ↔
      ⟨P, fun i ↦ evalTermSum I v xs (ts i)⟩ ∈ I.facts := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `top`. -/
@[simp] theorem realize_top (t : C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.top t : BoundedFormula C α sig n).Realize I v xs ↔
      evalTermSum I v xs t ∈ I.domain := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `imp`. -/
@[simp] theorem realize_imp (φ ψ : BoundedFormula C α sig n) :
    (φ.imp ψ).Realize I v xs ↔ (φ.Realize I v xs → ψ.Realize I v xs) := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `all`. -/
@[simp] theorem realize_all (φ : BoundedFormula C α sig (n + 1)) :
    φ.all.Realize I v xs ↔ ∀ x : I.domain, φ.Realize I v (Fin.snoc xs x) := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `allRel`. -/
@[simp] theorem realize_allRel (r : ℕ) (φ : BoundedFormula C α (sig.adjoin r) n) :
    (BoundedFormula.allRel r φ).Realize I v xs ↔
      ∀ R : Set (Fin r → I.domain), φ.Realize (I.adjoinRel R) v xs := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `not`. -/
@[simp] theorem realize_not (φ : BoundedFormula C α sig n) :
    φ.not.Realize I v xs ↔ ¬ φ.Realize I v xs := Iff.rfl
/-- Characterization of `SO.BoundedFormula.Realize` on `topForm`. -/
@[simp] theorem realize_topForm : (topForm : BoundedFormula C α sig n).Realize I v xs ↔ True := by
  rw [topForm_def, realize_imp, realize_falsum]; simp
/-- Characterization of `SO.BoundedFormula.Realize` on `and`. -/
@[simp] theorem realize_and (φ ψ : BoundedFormula C α sig n) :
    (φ.and ψ).Realize I v xs ↔ φ.Realize I v xs ∧ ψ.Realize I v xs := by
  rw [and_def, realize_not, realize_imp, realize_not]; tauto
/-- Characterization of `SO.BoundedFormula.Realize` on `or`. -/
@[simp] theorem realize_or (φ ψ : BoundedFormula C α sig n) :
    (φ.or ψ).Realize I v xs ↔ φ.Realize I v xs ∨ ψ.Realize I v xs := by
  rw [or_def, realize_imp, realize_not]; tauto
/-- Characterization of `SO.BoundedFormula.Realize` on `ex`. -/
@[simp] theorem realize_ex (φ : BoundedFormula C α sig (n + 1)) :
    φ.ex.Realize I v xs ↔ ∃ x : I.domain, φ.Realize I v (Fin.snoc xs x) := by
  rw [ex_def, realize_not, realize_all]; exact not_forall_not
/-- Characterization of `SO.BoundedFormula.Realize` on `exRel`. -/
@[simp] theorem realize_exRel (r : ℕ) (φ : BoundedFormula C α (sig.adjoin r) n) :
    (exRel r φ).Realize I v xs ↔
      ∃ R : Set (Fin r → I.domain), φ.Realize (I.adjoinRel R) v xs := by
  rw [exRel_def, realize_not, realize_allRel]; exact not_forall_not
end RealizeLemmas

end BoundedFormula

namespace Sentence

/-- Satisfaction of a second-order sentence `Φ` on a relational instance `I`. -/
def Models {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) : Prop := Φ.Realize I Empty.elim Fin.elim0
/-- Definitional unfolding of `SO.Sentence.Models`. -/
theorem models_def {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) :
    Φ.Models I = Φ.Realize I Empty.elim Fin.elim0 := rfl
/-- Characterization of `SO.Sentence.Models`. -/
@[simp, grind =] theorem models_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) :
    Φ.Models I ↔ Φ.Realize I Empty.elim Fin.elim0 := Iff.rfl

end Sentence

/-- Translate a first-order term over `relLanguageWithConst sig C` into `C ⊕ (α ⊕ Fin n)`. -/
def termOfFOLTerm {sig : RelSignature.{u}} {C : Type v} {α : Type w} {n : ℕ} :
    (relLanguageWithConst sig C).Term (α ⊕ Fin n) → C ⊕ (α ⊕ Fin n)
  | .var (.inl a) => .inr (.inl a) | .var (.inr i) => .inr (.inr i)
  | @Term.func _ _ 0 (.inr c) _ => .inl c | @Term.func _ _ 0 (.inl f) _ => Empty.elim f
  | @Term.func _ _ (_ + 1) (.inl f) _ => Empty.elim f
  | @Term.func _ _ (_ + 1) (.inr c) _ => isEmptyElim c
/-- Definitional unfolding of `SO.termOfFOLTerm` on variables. -/
@[simp] theorem termOfFOLTerm_var {sig : RelSignature.{u}} {C : Type v} {α : Type w} {n : ℕ}
    (x : α ⊕ Fin n) : termOfFOLTerm (sig := sig) (C := C)
      (Term.var x : (relLanguageWithConst sig C).Term (α ⊕ Fin n)) = .inr x := by cases x <;> rfl
/-- Definitional unfolding of `SO.termOfFOLTerm` on constants. -/
@[simp] theorem termOfFOLTerm_con {sig : RelSignature.{u}} {C : Type v} {α : Type w} {n : ℕ}
    (c : C) : termOfFOLTerm (sig := sig) (C := C) (α := α) (n := n)
      (Constants.term (Sum.inr c)) = .inl c := rfl

end SO

end RelModelTheory

namespace FirstOrder.Language

open PaperLib.RelModelTheory RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

/-- Embed a bounded first-order formula over `relLanguageWithConst sig₁ C` into
`SO.BoundedFormula` over `sig₂` along an arity-preserving predicate map `f`. -/
def BoundedFormula.toSOWithMap {sig₁ sig₂ : RelSignature.{u}} {C : Type v} {α : Type w}
    (f : sig₁.Pred → sig₂.Pred) (har : ∀ P, sig₂.arity (f P) = sig₁.arity P) :
    ∀ {n : ℕ}, (relLanguageWithConst sig₁ C).BoundedFormula α n →
      RelModelTheory.SO.BoundedFormula C α sig₂ n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .equal (RelModelTheory.SO.termOfFOLTerm t₁) (RelModelTheory.SO.termOfFOLTerm t₂)
  | _, .rel (.inl (.pred P)) ts =>
    .rel (f P) (fun i ↦ RelModelTheory.SO.termOfFOLTerm (ts (Fin.cast (har P) i)))
  | _, .rel (.inl .top) ts => .top (RelModelTheory.SO.termOfFOLTerm (ts 0))
  | _, .rel (.inr r) _ => Empty.elim r
  | _, .imp φ ψ => (φ.toSOWithMap f har).imp (ψ.toSOWithMap f har)
  | _, .all φ => (φ.toSOWithMap f har).all

section BoundedFormulaToSO
variable {sig : RelSignature.{u}} {C : Type v} {α : Type w} {n : ℕ}

/-- Embed a bounded first-order formula over `relLanguageWithConst sig C` into
`SO.BoundedFormula`. -/
def BoundedFormula.toSO (φ : (relLanguageWithConst sig C).BoundedFormula α n) :
    RelModelTheory.SO.BoundedFormula C α sig n := φ.toSOWithMap id (fun _ ↦ rfl)
/-- Definitional unfolding of `BoundedFormula.toSO` on `falsum`. -/
@[simp] theorem BoundedFormula.toSO_falsum :
    (BoundedFormula.falsum : (relLanguageWithConst sig C).BoundedFormula α n).toSO =
      RelModelTheory.SO.BoundedFormula.falsum := rfl
/-- Definitional unfolding of `BoundedFormula.toSO` on `equal`. -/
@[simp] theorem BoundedFormula.toSO_equal
    (t₁ t₂ : (relLanguageWithConst sig C).Term (α ⊕ Fin n)) :
    (BoundedFormula.equal t₁ t₂).toSO = RelModelTheory.SO.BoundedFormula.equal
      (RelModelTheory.SO.termOfFOLTerm t₁) (RelModelTheory.SO.termOfFOLTerm t₂) := rfl
/-- Definitional unfolding of `BoundedFormula.toSO` on `imp`. -/
@[simp] theorem BoundedFormula.toSO_imp (φ ψ : (relLanguageWithConst sig C).BoundedFormula α n) :
    (φ.imp ψ).toSO = φ.toSO.imp ψ.toSO := rfl
/-- Definitional unfolding of `BoundedFormula.toSO` on `all`. -/
@[simp] theorem BoundedFormula.toSO_all
    (φ : (relLanguageWithConst sig C).BoundedFormula α (n + 1)) :
    φ.all.toSO = φ.toSO.all := rfl
end BoundedFormulaToSO

private theorem realize_termOfFOLTerm {sig : RelSignature.{u}} {C : Type v} {α : Type w}
    {N : Type w₁} (I : RelInstance sig C N) {n : ℕ} (v : α → I.domain)
    (xs : Fin n → I.domain) (t : (relLanguageWithConst sig C).Term (α ⊕ Fin n)) :
    Term.realize (L := relLanguageWithConst sig C)
        (Sum.elim (fun a ↦ I.ofTerm (v a).1 (v a).2) (fun i ↦ I.ofTerm (xs i).1 (xs i).2)) t =
      RelModelTheory.SO.evalTermCarrier I v xs (RelModelTheory.SO.termOfFOLTerm t) := by
  induction t with
  | var x => cases x <;> rfl
  | @func m f _ =>
    cases m with
    | zero => exact match f with | .inl f => Empty.elim f | .inr _ => rfl
    | succ _ => exact match f with | .inl f => Empty.elim f | .inr c => isEmptyElim c

/-- Realization of `φ.toSOWithMap f har` on `I₂` agrees with `⊤`-relativized first-order
realization of `φ` on `I₁` when `I₁` and `I₂` share the same domain and agree on transported
facts. -/
theorem BoundedFormula.realize_toSOWithMap_iff {sig₁ sig₂ : RelSignature.{u}} {C : Type v}
    {α : Type w} {N : Type w₁} (f : sig₁.Pred → sig₂.Pred)
    (har : ∀ P, sig₂.arity (f P) = sig₁.arity P)
    (I₁ : RelInstance sig₁ C N) (I₂ : RelInstance sig₂ C N) (hdom : I₁.domain = I₂.domain)
    (hfact : ∀ P (ts : Fin (sig₁.arity P) → C ⊕ N),
      (⟨f P, fun i ↦ ts (Fin.cast (har P) i)⟩ : RelAtom sig₂ (C ⊕ N)) ∈ I₂.facts ↔
        ⟨P, ts⟩ ∈ I₁.facts) :
    ∀ {n : ℕ} (φ : (relLanguageWithConst sig₁ C).BoundedFormula α n)
      (v₁ : α → I₁.domain) (v₂ : α → I₂.domain) (_hv : ∀ a, (v₁ a).1 = (v₂ a).1)
      (xs₁ : Fin n → I₁.domain) (xs₂ : Fin n → I₂.domain) (_hxs : ∀ i, (xs₁ i).1 = (xs₂ i).1),
      (φ.toSOWithMap f har).Realize I₂ v₂ xs₂ ↔
        (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ).Realize
          (fun a ↦ I₁.ofTerm (v₁ a).1 (v₁ a).2)
          (fun i ↦ I₁.ofTerm (xs₁ i).1 (xs₁ i).2)
  | _, .falsum, _, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v₁, v₂, hv, xs₁, xs₂, hxs => by
    simp only [BoundedFormula.toSOWithMap, SO.BoundedFormula.realize_equal,
      PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_equal,
      BoundedFormula.Realize, realize_termOfFOLTerm, SO.evalTermCarrier_eq_iff]
    have hev : ∀ s, SO.evalTermSum I₂ v₂ xs₂ s = SO.evalTermSum I₁ v₁ xs₁ s := by
      rintro (c | (a | i)) <;> [rfl; exact (hv a).symm; exact (hxs i).symm]
    simp only [hev]
  | _, .rel (.inl (.pred P)) ts, v₁, v₂, hv, xs₁, xs₂, hxs => by
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def]
    erw [PaperLib.RelLanguage.BoundedFormula.relativizeUnary_rel]
    simp only [BoundedFormula.toSOWithMap, SO.BoundedFormula.realize_rel,
      BoundedFormula.Realize, RelInstance.relMap_pred_iff]
    have hev : ∀ s, SO.evalTermSum I₂ v₂ xs₂ s = SO.evalTermSum I₁ v₁ xs₁ s := by
      rintro (c | (a | i)) <;> [rfl; exact (hv a).symm; exact (hxs i).symm]
    let g : Fin (sig₁.arity P) → C ⊕ N :=
      fun j ↦ SO.evalTermSum I₁ v₁ xs₁ (SO.termOfFOLTerm (ts j))
    have hcongr : (⟨f P, fun i ↦ SO.evalTermSum I₂ v₂ xs₂
        (SO.termOfFOLTerm (ts (Fin.cast (har P) i)))⟩ : RelAtom sig₂ (C ⊕ N)) =
        ⟨f P, fun i ↦ g (Fin.cast (har P) i)⟩ := by
      ext1 <;> [rfl; exact heq_of_eq (funext fun i ↦ hev _)]
    rw [hcongr, hfact P g]
    refine ⟨fun hmem ↦ ⟨g, hmem, fun i ↦ ?_⟩, fun ⟨t', hmem, hys⟩ ↦ ?_⟩
    · rw [realize_termOfFOLTerm]
      exact ((SO.ofTerm_eq_evalTermCarrier_iff I₁ v₁ xs₁ (g i)
        (I₁.mem_domain_of_mem_facts hmem i) (SO.termOfFOLTerm (ts i))).mpr rfl).symm
    · have hteq : t' = g := funext fun i ↦ by
        have hy := hys i; rw [realize_termOfFOLTerm] at hy
        exact (SO.ofTerm_eq_evalTermCarrier_iff I₁ v₁ xs₁ (t' i)
          (I₁.mem_domain_of_mem_facts hmem i) (SO.termOfFOLTerm (ts i))).mp hy.symm
      exact (show (⟨P, t'⟩ : RelAtom sig₁ (C ⊕ N)) = ⟨P, g⟩ by
        ext1 <;> [rfl; exact heq_of_eq hteq]) ▸ hmem
  | _, .rel (.inl .top) ts, v₁, v₂, hv, xs₁, xs₂, hxs => by
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def]
    erw [PaperLib.RelLanguage.BoundedFormula.relativizeUnary_rel]
    simp only [BoundedFormula.toSOWithMap, SO.BoundedFormula.realize_top, BoundedFormula.Realize]
    have hev : SO.evalTermSum I₂ v₂ xs₂ (SO.termOfFOLTerm (ts 0)) =
        SO.evalTermSum I₁ v₁ xs₁ (SO.termOfFOLTerm (ts 0)) := by
      rcases SO.termOfFOLTerm (ts 0) with c | (a | i) <;>
        [rfl; exact (hv a).symm; exact (hxs i).symm]
    rw [hev, ← hdom, ← SO.memDomain_evalTermCarrier_iff I₁ v₁ xs₁, ← realize_termOfFOLTerm]
    exact Iff.rfl
  | _, .rel (.inr r) _, _, _, _, _, _, _ => Empty.elim r
  | _, .imp φ ψ, v₁, v₂, hv, xs₁, xs₂, hxs => by
    simp only [BoundedFormula.toSOWithMap, SO.BoundedFormula.realize_imp,
      PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_imp]
    rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      BoundedFormula.realize_imp,
      BoundedFormula.realize_toSOWithMap_iff f har I₁ I₂ hdom hfact φ v₁ v₂ hv xs₁ xs₂ hxs,
      BoundedFormula.realize_toSOWithMap_iff f har I₁ I₂ hdom hfact ψ v₁ v₂ hv xs₁ xs₂ hxs]
  | _, .all φ, v₁, v₂, hv, xs₁, xs₂, hxs => by
    simp only [BoundedFormula.toSOWithMap, SO.BoundedFormula.realize_all,
      PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_all, BoundedFormula.Realize]
    have hsnoc : ∀ d : I₁.domain,
        (fun i ↦ I₁.ofTerm (Fin.snoc (α := fun _ ↦ I₁.domain) xs₁ d i).1
          (Fin.snoc (α := fun _ ↦ I₁.domain) xs₁ d i).2) =
          Fin.snoc (fun i ↦ I₁.ofTerm (xs₁ i).1 (xs₁ i).2) (I₁.ofTerm d.1 d.2) := fun d ↦ by
      funext i; induction i using Fin.lastCases <;> simp
    have hvec : ∀ m : I₁.Carrier,
        (fun i : Fin 1 ↦ Term.realize (L := relLanguageWithConst sig₁ C)
          (Sum.elim (fun a ↦ I₁.ofTerm (v₁ a).1 (v₁ a).2)
            (Fin.snoc (fun i ↦ I₁.ofTerm (xs₁ i).1 (xs₁ i).2) m))
          (![Term.var (Sum.inr (Fin.last _))] i)) = ![m] := fun m ↦ by
      funext i; fin_cases i; simp
    constructor
    · intro hall m hmtop
      rw [hvec m, RelInstance.relMap_top_iff, RelInstance.Carrier.memDomain_iff_exists_ofTerm]
        at hmtop
      rcases hmtop with ⟨t, ht, htm⟩
      let d₁ : I₁.domain := ⟨t, ht⟩; let d₂ : I₂.domain := ⟨t, hdom ▸ ht⟩
      have hsnoc' : ∀ i, (Fin.snoc (α := fun _ ↦ I₁.domain) xs₁ d₁ i).1 =
          (Fin.snoc (α := fun _ ↦ I₂.domain) xs₂ d₂ i).1 := fun i ↦ by
        induction i using Fin.lastCases with | last => simp [d₁, d₂] | cast j => simp [hxs j]
      have hih := (BoundedFormula.realize_toSOWithMap_iff f har I₁ I₂ hdom hfact φ
        v₁ v₂ hv (Fin.snoc xs₁ d₁) (Fin.snoc xs₂ d₂) hsnoc').mp (hall d₂)
      rw [hsnoc d₁, htm] at hih
      rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def]; exact hih
    · intro hall x₂
      let d₁ : I₁.domain := ⟨x₂.1, hdom.symm ▸ x₂.2⟩
      have hreal := hall (I₁.ofTerm d₁.1 d₁.2) (by
        rw [hvec, RelInstance.relMap_top_iff, RelInstance.Carrier.memDomain_iff_exists_ofTerm]
        exact ⟨d₁.1, d₁.2, rfl⟩)
      rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def, ← hsnoc d₁] at hreal
      have hsnoc' : ∀ i, (Fin.snoc (α := fun _ ↦ I₁.domain) xs₁ d₁ i).1 =
          (Fin.snoc (α := fun _ ↦ I₂.domain) xs₂ x₂ i).1 := fun i ↦ by
        induction i using Fin.lastCases with | last => simp [d₁] | cast j => simp [hxs j]
      exact (BoundedFormula.realize_toSOWithMap_iff f har I₁ I₂ hdom hfact φ
        v₁ v₂ hv (Fin.snoc xs₁ d₁) (Fin.snoc xs₂ x₂) hsnoc').mpr hreal

/-- Realization of `φ.toSO` agrees with `⊤`-relativized first-order realization of `φ`. -/
theorem BoundedFormula.realize_toSO_iff {sig : RelSignature.{u}} {C : Type v} {α : Type w}
    {N : Type w₁} (I : RelInstance sig C N) {n : ℕ}
    (φ : (relLanguageWithConst sig C).BoundedFormula α n)
    (v : α → I.domain) (xs : Fin n → I.domain) : φ.toSO.Realize I v xs ↔
      (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ).Realize
        (fun a ↦ I.ofTerm (v a).1 (v a).2)
        (fun i ↦ I.ofTerm (xs i).1 (xs i).2) :=
  BoundedFormula.realize_toSOWithMap_iff id (fun _ ↦ rfl) I I rfl (fun _ _ ↦ Iff.rfl)
    φ v v (fun _ ↦ rfl) xs xs (fun _ ↦ rfl)

/-- Embed a first-order sentence over `relLanguageWithConst sig C` into `SO.Sentence sig C`. -/
def Sentence.toSO {sig : RelSignature.{u}} {C : Type v}
    (Φ : (relLanguageWithConst sig C).Sentence) : RelModelTheory.SO.Sentence sig C :=
  BoundedFormula.toSO Φ
/-- Definitional unfolding of `Sentence.toSO`. -/
theorem Sentence.toSO_def {sig : RelSignature.{u}} {C : Type v}
    (Φ : (relLanguageWithConst sig C).Sentence) : Φ.toSO = BoundedFormula.toSO Φ := rfl

/-- First-order sentence satisfaction on `I` agrees unconditionally with second-order satisfaction
of `Φ.toSO`. -/
theorem Sentence.models_toSO_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w₁}
    (Φ : (relLanguageWithConst sig C).Sentence) (I : RelInstance sig C N) :
    Φ.toSO.Models I ↔ I.ModelsSentence Φ := by
  rw [RelModelTheory.SO.Sentence.models_iff, RelInstance.modelsSentence_iff, Sentence.Realize,
    Formula.Realize, Sentence.toSO_def, BoundedFormula.realize_toSO_iff,
    PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
    PaperLib.RelLanguage.Sentence.relativizeTop_def]
  exact iff_of_eq (by congr 1 <;> exact Subsingleton.elim _ _)

end FirstOrder.Language

/-! ### 3. Universal Second-Order Sentences (`ForallSO`) and Entailment Reduction -/

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

namespace SO

/-- Iterated predicate adjunction adding `k` predicates with arities `ar : Fin k → ℕ`. -/
def adjoinCons (sig : RelSignature.{u}) : ∀ {k : ℕ}, (Fin k → ℕ) → RelSignature.{u}
  | 0, _ => sig | _ + 1, ar => adjoinCons (sig.adjoin (ar 0)) (Fin.tail ar)
/-- Definitional unfolding of `SO.adjoinCons` at `0`. -/
@[simp] theorem adjoinCons_zero (sig : RelSignature.{u}) (ar : Fin 0 → ℕ) :
    adjoinCons sig ar = sig := rfl
/-- Definitional unfolding of `SO.adjoinCons` at `k + 1`. -/
@[simp] theorem adjoinCons_succ (sig : RelSignature.{u}) {k : ℕ} (ar : Fin (k + 1) → ℕ) :
    adjoinCons sig ar = adjoinCons (sig.adjoin (ar 0)) (Fin.tail ar) := rfl

/-- Expand an instance `I` along `adjoinCons sig ar` by predicate interpretations `Rs`. -/
def extendAdjoinCons {C : Type v} {N : Type w} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) (I : RelInstance sig C N),
      (∀ i : Fin k, Set (Fin (ar i) → I.domain)) → RelInstance (adjoinCons sig ar) C N
  | 0, _, _, I, _ => I
  | _ + 1, _, ar, I, Rs => extendAdjoinCons (Fin.tail ar) (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ)

/-- The domain of `extendAdjoinCons ar I Rs` equals `I.domain`. -/
theorem extendAdjoinCons_domain {C : Type v} {N : Type w} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) (I : RelInstance sig C N)
      (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)), (extendAdjoinCons ar I Rs).domain = I.domain
  | 0, _, _, _, _ => rfl
  | _ + 1, _, ar, I, Rs =>
    (extendAdjoinCons_domain (Fin.tail ar) (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ)).trans
      (I.adjoinRel_domain (Rs 0))

/-- Wrap a second-order formula over `adjoinCons sig ar` in `k` universal second-order
quantifiers over `sig`. -/
def wrapAllRel {C : Type v} {α : Type w} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) {n : ℕ},
      BoundedFormula C α (adjoinCons sig ar) n → BoundedFormula C α sig n
  | 0, _, _, _, φ => φ
  | _ + 1, _, ar, _, φ => BoundedFormula.allRel (ar 0) (wrapAllRel (Fin.tail ar) φ)

/-- Semantics of `wrapAllRel` reduces to universal quantification over all predicate expansions
`Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain)`. -/
theorem realize_wrapAllRel_iff {C : Type v} {α : Type w} {N : Type w₁} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) {n : ℕ}
      (φ : BoundedFormula C α (adjoinCons sig ar) n) (I : RelInstance sig C N)
      (v : α → I.domain) (xs : Fin n → I.domain),
      (wrapAllRel ar φ).Realize I v xs ↔
        ∀ Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain),
          φ.Realize (extendAdjoinCons ar I Rs)
            (fun a ↦ ⟨(v a).1, (extendAdjoinCons_domain ar I Rs).symm ▸ (v a).2⟩)
            (fun i ↦ ⟨(xs i).1, (extendAdjoinCons_domain ar I Rs).symm ▸ (xs i).2⟩)
  | 0, _, _, _, _, _, _, _ => by
    simp only [wrapAllRel, extendAdjoinCons]; exact ⟨fun h _ ↦ h, fun h ↦ h (fun i ↦ Fin.elim0 i)⟩
  | _ + 1, _, ar, _, φ, I, v, xs => by
    simp only [wrapAllRel, BoundedFormula.realize_allRel]
    refine ⟨fun h Rs ↦ (realize_wrapAllRel_iff (Fin.tail ar) φ (I.adjoinRel (Rs 0)) v xs).mp
        (h (Rs 0)) (fun j ↦ Rs j.succ),
      fun h R₀ ↦ (realize_wrapAllRel_iff (Fin.tail ar) φ (I.adjoinRel R₀) v xs).mpr
        fun Rs' ↦ h (Fin.cases (motive := fun i ↦ Set (Fin (ar i) → I.domain)) R₀ Rs')⟩

/-- Predicate translation from `sig.extend ar` to `adjoinCons sig ar`. -/
def extendToAdjoinConsPred : ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ),
    (sig.extend ar).Pred → (adjoinCons sig ar).Pred
  | 0, _, _, .inl P => P | 0, _, _, .inr i => Fin.elim0 i.down
  | _ + 1, sig, ar, .inl P =>
    extendToAdjoinConsPred (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inl (.inl P))
  | _ + 1, sig, ar, .inr ⟨i⟩ => Fin.cases
    (extendToAdjoinConsPred (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inl (.inr PUnit.unit)))
    (fun j ↦ extendToAdjoinConsPred (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inr ⟨j⟩)) i

/-- `extendToAdjoinConsPred` preserves predicate arities. -/
theorem extendToAdjoinConsPred_arity :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) (P : (sig.extend ar).Pred),
      (adjoinCons sig ar).arity (extendToAdjoinConsPred ar P) = (sig.extend ar).arity P
  | 0, _, _, .inl _ => rfl | 0, _, _, .inr i => Fin.elim0 i.down
  | _ + 1, sig, ar, .inl P =>
    extendToAdjoinConsPred_arity (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inl (.inl P))
  | _ + 1, sig, ar, .inr ⟨i⟩ => Fin.cases
    (extendToAdjoinConsPred_arity (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inl (.inr PUnit.unit)))
    (fun j ↦ extendToAdjoinConsPred_arity (sig := sig.adjoin (ar 0)) (Fin.tail ar) (.inr ⟨j⟩)) i

/-- `extendAdjoinCons ar I Rs` agrees with `I.extendRels Rs` on transported facts. -/
theorem mem_extendAdjoinCons_iff {C : Type v} {N : Type w} :
    ∀ {k : ℕ} {sig : RelSignature.{u}} (ar : Fin k → ℕ) (I : RelInstance sig C N)
      (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain))
      (P : (sig.extend ar).Pred) (ts : Fin ((sig.extend ar).arity P) → C ⊕ N),
      (⟨extendToAdjoinConsPred ar P, fun i ↦ ts (Fin.cast (extendToAdjoinConsPred_arity ar P) i)⟩ :
          RelAtom (adjoinCons sig ar) (C ⊕ N)) ∈ (extendAdjoinCons ar I Rs).facts ↔
        ⟨P, ts⟩ ∈ (I.extendRels Rs).facts
  | 0, _, _, I, Rs, .inl P, ts => (RelInstance.mem_extendRels_facts_inl_iff I Rs P ts).symm
  | 0, _, _, _, _, .inr i, _ => Fin.elim0 i.down
  | _ + 1, _, ar, I, Rs, .inl P, ts =>
    (mem_extendAdjoinCons_iff (Fin.tail ar) (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ)
      (.inl (.inl P)) ts).trans ((RelInstance.mem_extendRels_facts_inl_iff (I.adjoinRel (Rs 0))
        (fun j ↦ Rs j.succ) (Sum.inl P) ts).trans ((RelInstance.mem_adjoinRel_facts_inl_iff
          I (Rs 0) P ts).trans (RelInstance.mem_extendRels_facts_inl_iff I Rs P ts).symm))
  | _ + 1, _, ar, I, Rs, .inr ⟨i⟩, ts => by
    rcases Fin.cases (motive := fun x ↦ x = 0 ∨ ∃ j : Fin _, x = j.succ)
        (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i with rfl | ⟨j, rfl⟩
    · exact (mem_extendAdjoinCons_iff (Fin.tail ar) (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ)
          (.inl (.inr PUnit.unit)) ts).trans ((RelInstance.mem_extendRels_facts_inl_iff
            (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ) (Sum.inr PUnit.unit) ts).trans
          ((RelInstance.mem_adjoinRel_facts_inr_iff I (Rs 0) PUnit.unit ts).trans
            (RelInstance.mem_extendRels_facts_inr_iff I Rs 0 ts).symm))
    · exact (mem_extendAdjoinCons_iff (Fin.tail ar) (I.adjoinRel (Rs 0)) (fun j ↦ Rs j.succ)
          (.inr ⟨j⟩) ts).trans ((RelInstance.mem_extendRels_facts_inr_iff (I.adjoinRel (Rs 0))
            (fun j ↦ Rs j.succ) j ts).trans (RelInstance.mem_extendRels_facts_inr_iff I Rs j.succ
            ts).symm)

/-- A universal second-order sentence `∀ R₀ ... R_{k-1}, body` over `(sig, C)`. -/
structure ForallSO (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Number of universally quantified relation symbols. -/
  numFresh : ℕ
  /-- Arities of the quantified relation symbols. -/
  arities : Fin numFresh → ℕ
  /-- First-order matrix sentence over the extended signature. -/
  body : (relLanguageWithConst (sig.extend arities) C).Sentence

namespace ForallSO

variable {sig : RelSignature.{u}} {C : Type v}

/-- Direct semantics of a `ForallSO` sentence `Ψ` on a relational instance `I`. -/
def Models {N : Type w} (Ψ : ForallSO sig C) (I : RelInstance sig C N) : Prop :=
  ∀ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
    (I.extendRels Rs).ModelsSentence Ψ.body
/-- Definitional unfolding of `SO.ForallSO.Models`. -/
theorem models_def {N : Type w} (Ψ : ForallSO sig C) (I : RelInstance sig C N) : Ψ.Models I =
    ∀ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
      (I.extendRels Rs).ModelsSentence Ψ.body := rfl
/-- Characterization of `SO.ForallSO.Models`. -/
@[simp, grind =] theorem models_iff {N : Type w} {Ψ : ForallSO sig C} {I : RelInstance sig C N} :
    Ψ.Models I ↔ ∀ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → I.domain),
      (I.extendRels Rs).ModelsSentence Ψ.body := Iff.rfl

/-- Translate `Ψ : ForallSO sig C` into `SO.Sentence sig C`. -/
def toSO (Ψ : ForallSO sig C) : Sentence sig C := wrapAllRel Ψ.arities
  (Ψ.body.toSOWithMap (extendToAdjoinConsPred Ψ.arities) (extendToAdjoinConsPred_arity Ψ.arities))
/-- Definitional unfolding of `SO.ForallSO.toSO`. -/
theorem toSO_def (Ψ : ForallSO sig C) : Ψ.toSO = wrapAllRel Ψ.arities
    (Ψ.body.toSOWithMap (extendToAdjoinConsPred Ψ.arities)
      (extendToAdjoinConsPred_arity Ψ.arities)) := rfl

/-- `Ψ.toSO` agrees semantically with `Ψ.Models I` on every relational instance `I`. -/
theorem models_toSO_iff {N : Type w} (Ψ : ForallSO sig C) (I : RelInstance sig C N) :
    Ψ.toSO.Models I ↔ Ψ.Models I := by
  rw [Sentence.models_iff, toSO_def, realize_wrapAllRel_iff, models_iff]
  refine forall_congr' fun Rs ↦ ?_
  rw [BoundedFormula.realize_toSOWithMap_iff (extendToAdjoinConsPred Ψ.arities)
    (extendToAdjoinConsPred_arity Ψ.arities) (I.extendRels Rs)
    (extendAdjoinCons Ψ.arities I Rs) (by simp [extendAdjoinCons_domain])
    (fun P ts ↦ mem_extendAdjoinCons_iff Ψ.arities I Rs P ts)
    Ψ.body Empty.elim _ (fun e ↦ Empty.elim e) Fin.elim0 _ (fun i ↦ Fin.elim0 i)]
  rw [RelInstance.modelsSentence_iff, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
    PaperLib.RelLanguage.Sentence.relativizeTop_def]
  exact iff_of_eq (by congr 1 <;> exact Subsingleton.elim _ _)

end ForallSO

end SO

end RelModelTheory

/-! ### 4. Lifting Sentences, Entailment, Fragments, and Equivalences -/

namespace PaperLib.RelModelTheory

open FirstOrder FirstOrder.Language
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

section LiftSentence

variable {sig : RelSignature.{u}} {C : Type v}

/-- Language inclusion `relLanguageWithConst sig C →ᴸ relLanguageWithConst (sig.extend ar) C`. -/
def RelSignature.extendLHom {k : ℕ} (sig : RelSignature.{u}) (ar : Fin k → ℕ) (C : Type v) :
    relLanguageWithConst sig C →ᴸ relLanguageWithConst (sig.extend ar) C where
  onFunction _ f := f
  onRelation _ r := match r with
    | .inl (.pred P) => .inl (RelSym.pred (sig := sig.extend ar) (Sum.inl P))
    | .inl .top => .inl .top | .inr r₀ => Empty.elim r₀

/-- Lift a first-order sentence over `sig` to `sig.extend ar`. -/
def RelSignature.liftSentence {k : ℕ} (ar : Fin k → ℕ)
    (Φ : (relLanguageWithConst sig C).Sentence) :
    (relLanguageWithConst (sig.extend ar) C).Sentence :=
  (RelSignature.extendLHom sig ar C).onSentence Φ
/-- Definitional unfolding of `RelSignature.liftSentence`. -/
theorem RelSignature.liftSentence_def {k : ℕ} (ar : Fin k → ℕ)
    (Φ : (relLanguageWithConst sig C).Sentence) :
    RelSignature.liftSentence ar Φ = (RelSignature.extendLHom sig ar C).onSentence Φ := rfl

end LiftSentence

end PaperLib.RelModelTheory

namespace FirstOrder.Language

open PaperLib.RelModelTheory RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

private theorem termOfFOLTerm_extendLHom {sig : RelSignature.{u}} {C : Type v}
    {k : ℕ} {ar : Fin k → ℕ} {α : Type*} {n : ℕ}
    (t : (relLanguageWithConst sig C).Term (α ⊕ Fin n)) :
    SO.termOfFOLTerm ((RelSignature.extendLHom sig ar C).onTerm t) = SO.termOfFOLTerm t := by
  induction t with
  | var x => cases x <;> rfl
  | @func m f _ =>
    cases m with
    | zero => exact match f with | .inl f => Empty.elim f | .inr _ => rfl
    | succ _ => exact match f with | .inl f => Empty.elim f | .inr c => isEmptyElim c

private theorem onBoundedFormula_extendLHom_toSO {sig : RelSignature.{u}} {C : Type v}
    {k : ℕ} {ar : Fin k → ℕ} {α : Type*} :
    ∀ {n : ℕ} (φ : (relLanguageWithConst sig C).BoundedFormula α n),
      ((RelSignature.extendLHom sig ar C).onBoundedFormula φ).toSO =
        φ.toSOWithMap Sum.inl (fun _ ↦ rfl)
  | _, .falsum => rfl
  | _, .equal _ _ => by
    change BoundedFormula.toSO (BoundedFormula.equal _ _) = _
    simp [BoundedFormula.toSOWithMap, termOfFOLTerm_extendLHom]
  | _, .rel (.inl (.pred P)) ts => by
    change BoundedFormula.toSO (BoundedFormula.rel _ _) = _
    dsimp only [RelSignature.extendLHom, BoundedFormula.toSO, BoundedFormula.toSOWithMap]
    congr 1; funext i; exact termOfFOLTerm_extendLHom (ts i)
  | _, .rel (.inl .top) ts => by
    change BoundedFormula.toSO (BoundedFormula.rel _ _) = _
    dsimp only [RelSignature.extendLHom, BoundedFormula.toSO, BoundedFormula.toSOWithMap]
    congr 1; exact termOfFOLTerm_extendLHom (ts 0)
  | _, .rel (.inr r₀) _ => Empty.elim r₀
  | _, .imp φ ψ => by
    simp [LHom.onBoundedFormula, onBoundedFormula_extendLHom_toSO φ,
      onBoundedFormula_extendLHom_toSO ψ, BoundedFormula.toSOWithMap]
  | _, .all φ => by
    simp [LHom.onBoundedFormula, onBoundedFormula_extendLHom_toSO φ, BoundedFormula.toSOWithMap]

private theorem modelsSentence_liftSentence_iff_aux {sig : RelSignature.{u}} {C : Type v}
    {N : Type w} (I : RelInstance sig C N) {k : ℕ} (ar : Fin k → ℕ)
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain))
    (Φ : (relLanguageWithConst sig C).Sentence) :
    (I.extendRels Rs).ModelsSentence (RelSignature.liftSentence ar Φ) ↔ I.ModelsSentence Φ := by
  rw [← FirstOrder.Language.Sentence.models_toSO_iff, SO.Sentence.models_iff,
    FirstOrder.Language.Sentence.toSO_def, RelSignature.liftSentence_def, LHom.onSentence,
    LHom.onFormula, onBoundedFormula_extendLHom_toSO]
  rw [BoundedFormula.realize_toSOWithMap_iff Sum.inl (fun _ ↦ rfl) I (I.extendRels Rs) rfl
    (fun P ts ↦ RelInstance.mem_extendRels_facts_inl_iff I Rs P ts)
    Φ Empty.elim Empty.elim (fun e ↦ Empty.elim e) Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i)]
  rw [RelInstance.modelsSentence_iff, Sentence.Realize, Formula.Realize,
    PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
    PaperLib.RelLanguage.Sentence.relativizeTop_def]
  exact iff_of_eq (by congr 1 <;> exact Subsingleton.elim _ _)

end FirstOrder.Language

namespace PaperLib.RelModelTheory

open FirstOrder FirstOrder.Language
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

/-- Lifting a sentence along `sig.extend ar` preserves satisfaction on every `I.extendRels Rs`. -/
theorem RelInstance.modelsSentence_liftSentence_iff {sig : RelSignature.{u}} {C : Type v}
    {N : Type w} (I : RelInstance sig C N) {k : ℕ} (ar : Fin k → ℕ)
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → I.domain))
    (Φ : (relLanguageWithConst sig C).Sentence) :
    (I.extendRels Rs).ModelsSentence (RelSignature.liftSentence ar Φ) ↔ I.ModelsSentence Φ :=
  FirstOrder.Language.modelsSentence_liftSentence_iff_aux I ar Rs Φ

end PaperLib.RelModelTheory

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

section EntailmentAndFragments

variable {sig : RelSignature.{u}} {C : Type v}

section EntailmentDefs
variable (Φ Φ₁ Φ₂ : (relLanguageWithConst sig C).Sentence)

/-- Semantic entailment between first-order sentences over relational instances in universe `w`. -/
def FOEntails : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ₁ → I.ModelsSentence Φ₂
/-- Definitional unfolding of `FOEntails`. -/
theorem foEntails_def : FOEntails.{u, v, w} Φ₁ Φ₂ =
    ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ₁ → I.ModelsSentence Φ₂ := rfl
/-- Characterization of `FOEntails`. -/
@[simp, grind =] theorem foEntails_iff {Φ₁ Φ₂ : (relLanguageWithConst sig C).Sentence} :
    FOEntails.{u, v, w} Φ₁ Φ₂ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ₁ → I.ModelsSentence Φ₂ := Iff.rfl

/-- Semantic entailment from a first-order sentence `Φ` to a second-order sentence `Ψ`. -/
def SOEntails (Ψ : SO.Sentence sig C) : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I
/-- Definitional unfolding of `SOEntails`. -/
theorem soEntails_def (Ψ : SO.Sentence sig C) : SOEntails.{u, v, w} Φ Ψ =
    ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I := rfl
/-- Characterization of `SOEntails`. -/
@[simp, grind =] theorem soEntails_iff {Φ : (relLanguageWithConst sig C).Sentence}
    {Ψ : SO.Sentence sig C} : SOEntails.{u, v, w} Φ Ψ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I := Iff.rfl

/-- Semantic entailment from a first-order sentence `Φ` to a universal second-order sentence `Ψ`. -/
def FOEntailsForallSO (Ψ : SO.ForallSO sig C) : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I
/-- Definitional unfolding of `FOEntailsForallSO`. -/
theorem foEntailsForallSO_def (Ψ : SO.ForallSO sig C) : FOEntailsForallSO.{u, v, w} Φ Ψ =
    ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I := rfl
/-- Characterization of `FOEntailsForallSO`. -/
@[simp, grind =] theorem foEntailsForallSO_iff {Φ : (relLanguageWithConst sig C).Sentence}
    {Ψ : SO.ForallSO sig C} : FOEntailsForallSO.{u, v, w} Φ Ψ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), I.ModelsSentence Φ → Ψ.Models I := Iff.rfl
end EntailmentDefs

/-- Fundamental reduction from `FO ⊨ ∀SO` to pure first-order entailment over the expanded
signature: `Φ` entails `Ψ` iff lifting `Φ` to `sig.extend Ψ.arities` entails `Ψ.body`. -/
theorem foEntailsForallSO_iff_foEntails_body (Φ : (relLanguageWithConst sig C).Sentence)
    (Ψ : SO.ForallSO sig C) : FOEntailsForallSO.{u, v, w} Φ Ψ ↔
      FOEntails.{u, v, w} (RelSignature.liftSentence Ψ.arities Φ) Ψ.body := by
  refine ⟨fun h N J hJ ↦ ?_, fun h N I hI Rs ↦
    h (I.extendRels Rs) ((I.modelsSentence_liftSentence_iff Ψ.arities Rs Φ).mpr hI)⟩
  have hrest : J.restrictExtend.ModelsSentence Φ := by
    rw [RelInstance.eq_extendRels_restrictExtend J] at hJ
    exact (J.restrictExtend.modelsSentence_liftSentence_iff Ψ.arities _ Φ).mp hJ
  have hΨ := h J.restrictExtend hrest; rw [SO.ForallSO.models_iff] at hΨ
  have hbody := hΨ (fun j ↦ {t : Fin (Ψ.arities j) → J.restrictExtend.domain |
    (⟨Sum.inr ⟨j⟩, fun i ↦ (t i).1⟩ : RelAtom (sig.extend Ψ.arities) (C ⊕ N)) ∈ J.facts})
  rwa [← RelInstance.eq_extendRels_restrictExtend J] at hbody

/-- A fragment of first-order sentences over `(sig, C)`. -/
abbrev FOFragment (sig : RelSignature.{u}) (C : Type v) : Type (max u v) :=
  Set ((relLanguageWithConst sig C).Sentence)
/-- A fragment of second-order sentences over `(sig, C)`. -/
abbrev SOFragment (sig : RelSignature.{u}) (C : Type v) : Type (max (u + 1) v) :=
  Set (SO.Sentence sig C)
/-- A fragment of universal second-order sentences over `(sig, C)`. -/
abbrev ForallSOFragment (sig : RelSignature.{u}) (C : Type v) : Type (max u v) :=
  Set (SO.ForallSO sig C)

/-- Decision problem of entailment between a first-order fragment `F` and a query fragment `G`. -/
def EntailmentProblem {Q : Type w₁} (F : FOFragment sig C) (G : Set Q)
    (Entails : (relLanguageWithConst sig C).Sentence → Q → Prop) :
    Set ((relLanguageWithConst sig C).Sentence × Q) := {p | p.1 ∈ F ∧ p.2 ∈ G ∧ Entails p.1 p.2}
/-- Definitional unfolding of `EntailmentProblem`. -/
theorem entailmentProblem_def {Q : Type w₁} (F : FOFragment sig C) (G : Set Q)
    (Entails : (relLanguageWithConst sig C).Sentence → Q → Prop) :
    EntailmentProblem F G Entails = {p | p.1 ∈ F ∧ p.2 ∈ G ∧ Entails p.1 p.2} := rfl
/-- Membership characterization for `EntailmentProblem`. -/
@[simp, grind =] theorem mem_entailmentProblem_iff {Q : Type w₁} {F : FOFragment sig C}
    {G : Set Q} {Entails : (relLanguageWithConst sig C).Sentence → Q → Prop}
    {Φ : (relLanguageWithConst sig C).Sentence} {Ψ : Q} :
    (Φ, Ψ) ∈ EntailmentProblem F G Entails ↔ Φ ∈ F ∧ Ψ ∈ G ∧ Entails Φ Ψ := Iff.rfl

/-- Semantic equivalence of second-order sentences over relational instances in universe `w`. -/
def SO.Sentence.IsEquiv (Φ₁ Φ₂ : SO.Sentence sig C) : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), Φ₁.Models I ↔ Φ₂.Models I
/-- Definitional unfolding of `SO.Sentence.IsEquiv`. -/
theorem SO.Sentence.isEquiv_def (Φ₁ Φ₂ : SO.Sentence sig C) : SO.Sentence.IsEquiv.{u, v, w} Φ₁ Φ₂ =
    ∀ {N : Type w} (I : RelInstance sig C N), Φ₁.Models I ↔ Φ₂.Models I := rfl
/-- Characterization of `SO.Sentence.IsEquiv`. -/
@[simp, grind =] theorem SO.Sentence.isEquiv_iff {Φ₁ Φ₂ : SO.Sentence sig C} :
    SO.Sentence.IsEquiv.{u, v, w} Φ₁ Φ₂ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), Φ₁.Models I ↔ Φ₂.Models I := Iff.rfl

/-- Semantic equivalence of second-order sentences is reflexive. -/
theorem SO.Sentence.IsEquiv.refl (Φ : SO.Sentence sig C) :
    SO.Sentence.IsEquiv.{u, v, w} Φ Φ :=
  fun _ ↦ Iff.rfl

/-- Semantic equivalence of `ForallSO` sentences over relational instances in universe `w`. -/
def SO.ForallSO.IsEquiv (Ψ₁ Ψ₂ : SO.ForallSO sig C) : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), Ψ₁.Models I ↔ Ψ₂.Models I
/-- Definitional unfolding of `SO.ForallSO.IsEquiv`. -/
theorem SO.ForallSO.isEquiv_def (Ψ₁ Ψ₂ : SO.ForallSO sig C) : SO.ForallSO.IsEquiv.{u, v, w} Ψ₁ Ψ₂ =
    ∀ {N : Type w} (I : RelInstance sig C N), Ψ₁.Models I ↔ Ψ₂.Models I := rfl
/-- Characterization of `SO.ForallSO.IsEquiv`. -/
@[simp, grind =] theorem SO.ForallSO.isEquiv_iff {Ψ₁ Ψ₂ : SO.ForallSO sig C} :
    SO.ForallSO.IsEquiv.{u, v, w} Ψ₁ Ψ₂ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), Ψ₁.Models I ↔ Ψ₂.Models I := Iff.rfl

/-- Semantic equivalence of `ForallSO` sentences is reflexive. -/
theorem SO.ForallSO.IsEquiv.refl (Ψ : SO.ForallSO sig C) :
    SO.ForallSO.IsEquiv.{u, v, w} Ψ Ψ :=
  fun _ ↦ Iff.rfl

end EntailmentAndFragments

/-! ### 5. Monadic Disjunctive Datalog (`MDDLQuery`) and Homomorphism Closure -/

section MDDL

variable {sig : RelSignature.{u}} {C : Type v}

/-- A single Monadic Disjunctive Datalog rule over `(sig, C)` and `numFresh` monadic IDB
predicates. -/
structure MDDLRule (sig : RelSignature.{u}) (C : Type v) (numFresh : ℕ) : Type (max u v) where
  /-- Number of universally quantified variables in the rule. -/
  vars : ℕ
  /-- Body conjunction of atoms over `sig` together with the fresh unary predicates. -/
  body : List (RelAtom (sig.extend (fun _ : Fin numFresh ↦ 1)) (C ⊕ Fin vars))
  /-- Head disjunction of fresh unary atoms. -/
  head : List (Fin numFresh × (C ⊕ Fin vars))

/-- A Boolean Monadic Disjunctive Datalog query, interpreted as `∀ Σ', ¬ ⋀ᵢ ∀ x⃗ᵢ, φᵢ → ψᵢ`. -/
structure MDDLQuery (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Number of fresh monadic IDB predicates. -/
  numFresh : ℕ
  /-- Rules of the MDDL program. -/
  rules : List (MDDLRule sig C numFresh)

namespace MDDLRule

section TermEvalRule
variable {N : Type w} {I : RelInstance sig C N} {vars : ℕ} (α : Fin vars → I.domain)

/-- Evaluate a rule term in `C ⊕ Fin vars` under `α : Fin vars → I.domain`. -/
def termEval : C ⊕ Fin vars → C ⊕ N
  | .inl c => .inl c | .inr j => (α j).1
/-- Definitional unfolding of `MDDLRule.termEval`. -/
theorem termEval_def (t : C ⊕ Fin vars) :
    termEval α t = match t with | .inl c => .inl c | .inr j => (α j).1 := by cases t <;> rfl
/-- Evaluation of `MDDLRule.termEval` on constants. -/
@[simp] theorem termEval_inl (c : C) : termEval α (.inl c) = .inl c := rfl
/-- Evaluation of `MDDLRule.termEval` on rule variables. -/
@[simp] theorem termEval_inr (j : Fin vars) : termEval α (.inr j) = (α j).1 := rfl
end TermEvalRule

/-- Translate a rule term in `C ⊕ Fin vars` into a first-order term over the extended signature. -/
def termToFOLTerm {numFresh vars : ℕ} :
    C ⊕ Fin vars →
      (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).Term (Empty ⊕ Fin vars)
  | .inl c => Constants.term (Sum.inr c) | .inr j => Term.var (Sum.inr j)

/-- Translate a rule body atom into a bounded first-order formula over `sig.extend (fun _ ↦ 1)`. -/
def bodyAtomToFOL {numFresh : ℕ} (r : MDDLRule sig C numFresh)
    (a : RelAtom (sig.extend (fun _ : Fin numFresh ↦ 1)) (C ⊕ Fin r.vars)) :
    (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).BoundedFormula Empty r.vars :=
  BoundedFormula.rel (Sum.inl (RelSym.pred a.pred) :
    (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).Relations _)
    (fun i ↦ termToFOLTerm (a.args i))

/-- Translate a rule head atom `(p, t)` into a bounded first-order formula over
`sig.extend (fun _ ↦ 1)`. -/
def headAtomToFOL {numFresh : ℕ} (r : MDDLRule sig C numFresh)
    (h : Fin numFresh × (C ⊕ Fin r.vars)) :
    (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).BoundedFormula Empty r.vars :=
  BoundedFormula.rel (Sum.inl (RelSym.pred
    (sig := sig.extend (fun _ : Fin numFresh ↦ 1)) (Sum.inr ⟨h.1⟩)) :
    (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).Relations 1)
    ![termToFOLTerm h.2]

/-- Translate an MDDL rule into a closed first-order implication sentence. -/
def toSentence {numFresh : ℕ} (r : MDDLRule sig C numFresh) :
    (relLanguageWithConst (sig.extend (fun _ : Fin numFresh ↦ 1)) C).Sentence :=
  (((r.body.map (bodyAtomToFOL r)).foldr (· ⊓ ·) ⊤).imp
    ((r.head.map (headAtomToFOL r)).foldr (· ⊔ ·) ⊥)).alls

/-- A rule is *constant-safe* if every head constant also appears in some body atom. -/
def IsConstantSafe {numFresh : ℕ} (r : MDDLRule sig C numFresh) : Prop :=
  ∀ p c, (p, Sum.inl c) ∈ r.head → ∃ a ∈ r.body, ∃ i, a.args i = Sum.inl c
/-- Definitional unfolding of `MDDLRule.IsConstantSafe`. -/
theorem isConstantSafe_def {numFresh : ℕ} (r : MDDLRule sig C numFresh) : r.IsConstantSafe =
    (∀ p c, (p, Sum.inl c) ∈ r.head → ∃ a ∈ r.body, ∃ i, a.args i = Sum.inl c) := rfl
/-- Characterization of `MDDLRule.IsConstantSafe`. -/
@[simp, grind =] theorem isConstantSafe_iff {numFresh : ℕ} {r : MDDLRule sig C numFresh} :
    r.IsConstantSafe ↔
      ∀ p c, (p, Sum.inl c) ∈ r.head → ∃ a ∈ r.body, ∃ i, a.args i = Sum.inl c := Iff.rfl

end MDDLRule

namespace MDDLQuery

/-- Translate an MDDL query into `∀ Σ', ¬ ⋀ᵢ ∀ x⃗ᵢ, φᵢ → ψᵢ`. -/
def toForallSO (q : MDDLQuery sig C) : SO.ForallSO sig C where
  numFresh := q.numFresh; arities := fun _ ↦ 1
  body := ∼ ((q.rules.map MDDLRule.toSentence).foldr (· ⊓ ·) ⊤)
/-- Definitional unfolding of `MDDLQuery.toForallSO`. -/
theorem toForallSO_def (q : MDDLQuery sig C) : q.toForallSO =
    ⟨q.numFresh, fun _ ↦ 1, ∼ ((q.rules.map MDDLRule.toSentence).foldr (· ⊓ ·) ⊤)⟩ := rfl
/-- Satisfaction of an MDDL query on a relational instance `I` via `q.toForallSO`. -/
def Models {N : Type w} (q : MDDLQuery sig C) (I : RelInstance sig C N) : Prop :=
  q.toForallSO.Models I
/-- Definitional unfolding of `MDDLQuery.Models`. -/
theorem models_def {N : Type w} (q : MDDLQuery sig C) (I : RelInstance sig C N) :
    q.Models I = q.toForallSO.Models I := rfl
/-- Characterization of `MDDLQuery.Models`. -/
@[simp, grind =] theorem models_iff {N : Type w} {q : MDDLQuery sig C}
    {I : RelInstance sig C N} : q.Models I ↔ q.toForallSO.Models I := Iff.rfl
/-- An MDDL query is *constant-safe* when every rule in it is constant-safe. -/
def IsConstantSafe (q : MDDLQuery sig C) : Prop := ∀ r ∈ q.rules, r.IsConstantSafe
/-- Definitional unfolding of `MDDLQuery.IsConstantSafe`. -/
theorem isConstantSafe_def (q : MDDLQuery sig C) :
    q.IsConstantSafe = ∀ r ∈ q.rules, r.IsConstantSafe := rfl
/-- Characterization of `MDDLQuery.IsConstantSafe`. -/
@[simp, grind =] theorem isConstantSafe_iff {q : MDDLQuery sig C} :
    q.IsConstantSafe ↔ ∀ r ∈ q.rules, r.IsConstantSafe := Iff.rfl
/-- An MDDL query is *homomorphism-closed* if satisfaction transfers along every `f : I.Hom J`. -/
def IsHomClosed (q : MDDLQuery sig C) : Prop :=
  ∀ {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
    I.Hom J → q.Models I → q.Models J
/-- Definitional unfolding of `MDDLQuery.IsHomClosed`. -/
theorem isHomClosed_def (q : MDDLQuery sig C) : q.IsHomClosed.{u, v, w₁, w₂} =
    ∀ {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
      I.Hom J → q.Models I → q.Models J := rfl
/-- Characterization of `MDDLQuery.IsHomClosed`. -/
@[simp, grind =] theorem isHomClosed_iff {q : MDDLQuery sig C} : q.IsHomClosed.{u, v, w₁, w₂} ↔
    ∀ {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
      I.Hom J → q.Models I → q.Models J := Iff.rfl

private theorem realize_alls_toSO_iff {sig' : RelSignature.{u}} {N : Type w}
    (I : RelInstance sig' C N) {α : Type w₁} (v : α → I.domain) :
    ∀ {k : ℕ} (φ : (relLanguageWithConst sig' C).BoundedFormula α k),
      φ.alls.toSO.Realize I v Fin.elim0 ↔ ∀ xs : Fin k → I.domain, φ.toSO.Realize I v xs
  | 0, φ => ⟨fun h xs ↦ (Subsingleton.elim xs Fin.elim0) ▸ h, fun h ↦ h Fin.elim0⟩
  | k + 1, φ => by
    change φ.all.alls.toSO.Realize I v Fin.elim0 ↔ _; rw [realize_alls_toSO_iff I v φ.all]
    exact ⟨fun h ys ↦ (Fin.snoc_init_self ys) ▸ h (Fin.init ys) (ys (Fin.last k)),
      fun h xs x ↦ h (Fin.snoc xs x)⟩

private theorem realize_foldr_inf_toSO {sig' : RelSignature.{u}} {N : Type w}
    (I : RelInstance sig' C N) {k : ℕ} :
    ∀ (l : List ((relLanguageWithConst sig' C).BoundedFormula Empty k)) (xs : Fin k → I.domain),
      (l.foldr (· ⊓ ·) ⊤).toSO.Realize I Empty.elim xs ↔ ∀ φ ∈ l, φ.toSO.Realize I Empty.elim xs
  | [], xs => by change (SO.BoundedFormula.topForm).Realize I Empty.elim xs ↔ _; simp
  | φ :: rest, xs => by
    change (φ.toSO.and (rest.foldr (· ⊓ ·) ⊤).toSO).Realize I Empty.elim xs ↔ _
    simp [realize_foldr_inf_toSO I rest xs]

private theorem realize_foldr_sup_toSO {sig' : RelSignature.{u}} {N : Type w}
    (I : RelInstance sig' C N) {k : ℕ} :
    ∀ (l : List ((relLanguageWithConst sig' C).BoundedFormula Empty k)) (xs : Fin k → I.domain),
      (l.foldr (· ⊔ ·) ⊥).toSO.Realize I Empty.elim xs ↔ ∃ φ ∈ l, φ.toSO.Realize I Empty.elim xs
  | [], xs => by change (SO.BoundedFormula.falsum).Realize I Empty.elim xs ↔ _; simp
  | φ :: rest, xs => by
    change (φ.toSO.or (rest.foldr (· ⊔ ·) ⊥).toSO).Realize I Empty.elim xs ↔ _
    simp [realize_foldr_sup_toSO I rest xs]

private theorem evalTermSum_termToFOLTerm {N : Type w} (I : RelInstance sig C N) {numFresh vars : ℕ}
    (Rs : Fin numFresh → Set (Fin 1 → I.domain))
    (α : Fin vars → (I.extendRels Rs).domain) (t : C ⊕ Fin vars) :
    SO.evalTermSum (I.extendRels Rs) Empty.elim α
        (SO.termOfFOLTerm (MDDLRule.termToFOLTerm (sig := sig) (C := C) (numFresh := numFresh) t)) =
      MDDLRule.termEval (I := I.extendRels Rs) α t := by rcases t with c | j <;> rfl

private theorem realize_ruleToSentence_iff {N : Type w} {I : RelInstance sig C N} {numFresh : ℕ}
    (Rs : Fin numFresh → Set (Fin 1 → I.domain)) (r : MDDLRule sig C numFresh) :
    (I.extendRels Rs).ModelsSentence r.toSentence ↔
      ∀ α : Fin r.vars → I.domain,
        (∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈ (I.extendRels Rs).facts) →
        ∃ h ∈ r.head, ∃ d : I.domain, d.1 = MDDLRule.termEval α h.2 ∧ ![d] ∈ Rs h.1 := by
  rw [← FirstOrder.Language.Sentence.models_toSO_iff, SO.Sentence.models_iff,
    FirstOrder.Language.Sentence.toSO_def, MDDLRule.toSentence,
    realize_alls_toSO_iff, BoundedFormula.toSO_imp]
  simp only [SO.BoundedFormula.realize_imp, realize_foldr_inf_toSO, realize_foldr_sup_toSO,
    List.mem_map]
  refine forall_congr' fun α ↦ imp_congr ⟨fun h a ha ↦ ?_, fun h φ ⟨a, ha, hφ⟩ ↦ ?_⟩ ⟨?_, ?_⟩
  · have h1 := h (r.bodyAtomToFOL a) ⟨a, ha, rfl⟩
    dsimp only [MDDLRule.bodyAtomToFOL, BoundedFormula.toSO, BoundedFormula.toSOWithMap] at h1
    rw [SO.BoundedFormula.realize_rel] at h1
    exact (RelAtom.ext_iff.mpr ⟨rfl, heq_of_eq (funext fun i ↦
      evalTermSum_termToFOLTerm I Rs α (a.args i))⟩ : (⟨a.pred, fun i ↦ SO.evalTermSum
        (I.extendRels Rs) Empty.elim α (SO.termOfFOLTerm (MDDLRule.termToFOLTerm (a.args i)))⟩ :
      RelAtom _ _) = a.map (MDDLRule.termEval (I := I.extendRels Rs) α)) ▸ h1
  · subst hφ; dsimp only [MDDLRule.bodyAtomToFOL, BoundedFormula.toSO, BoundedFormula.toSOWithMap]
    rw [SO.BoundedFormula.realize_rel]
    exact (RelAtom.ext_iff.mpr ⟨rfl, heq_of_eq (funext fun i ↦
      (evalTermSum_termToFOLTerm I Rs α (a.args i)).symm)⟩ :
      a.map (MDDLRule.termEval (I := I.extendRels Rs) α) = (⟨a.pred, fun i ↦ SO.evalTermSum
        (I.extendRels Rs) Empty.elim α (SO.termOfFOLTerm (MDDLRule.termToFOLTerm (a.args i)))⟩ :
      RelAtom _ _)) ▸ h a ha
  · rintro ⟨φ, ⟨h, hh, rfl⟩, hsat⟩
    dsimp only [MDDLRule.headAtomToFOL, BoundedFormula.toSO, BoundedFormula.toSOWithMap,
      id_eq] at hsat
    rw [SO.BoundedFormula.realize_rel, RelInstance.mem_extendRels_facts_inr_iff] at hsat
    rcases hsat with ⟨t, ht, hts⟩
    exact ⟨h, hh, t 0, ((congrFun hts 0).symm).trans (evalTermSum_termToFOLTerm I Rs α h.2),
      (funext fun i ↦ by fin_cases i; rfl : ![t 0] = t) ▸ ht⟩
  · rintro ⟨h, hh, d, hd, hRs⟩; refine ⟨r.headAtomToFOL h, ⟨h, hh, rfl⟩, ?_⟩
    dsimp only [MDDLRule.headAtomToFOL, BoundedFormula.toSO, BoundedFormula.toSOWithMap, id_eq]
    rw [SO.BoundedFormula.realize_rel, RelInstance.mem_extendRels_facts_inr_iff]
    exact ⟨![d], hRs, funext fun i ↦ by
      fin_cases i; exact (evalTermSum_termToFOLTerm I Rs α h.2).trans hd.symm⟩

/-- Direct semantic characterization of `MDDLQuery.Models`. -/
theorem models_iff_rules {N : Type w} (q : MDDLQuery sig C) (I : RelInstance sig C N) :
    q.Models I ↔ ∀ Rs : Fin q.numFresh → Set (Fin 1 → I.domain),
        ¬ (∀ r ∈ q.rules, ∀ α : Fin r.vars → I.domain,
          (∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈ (I.extendRels Rs).facts) →
          ∃ h ∈ r.head, ∃ d : I.domain, d.1 = MDDLRule.termEval α h.2 ∧ ![d] ∈ Rs h.1) := by
  rw [models_iff, SO.ForallSO.models_iff, toForallSO_def]; dsimp only
  refine forall_congr' fun Rs ↦ ?_
  rw [← FirstOrder.Language.Sentence.models_toSO_iff, SO.Sentence.models_iff,
    FirstOrder.Language.Sentence.toSO_def]
  refine not_congr ((realize_foldr_inf_toSO (I.extendRels Rs)
    (q.rules.map MDDLRule.toSentence) Fin.elim0).trans ⟨fun hall r hr ↦ ?_, fun hall φ hφ ↦ ?_⟩)
  · exact (realize_ruleToSentence_iff Rs r).mp ((FirstOrder.Language.Sentence.models_toSO_iff
      r.toSentence (I.extendRels Rs)).mp ((SO.Sentence.models_iff r.toSentence.toSO
      (I.extendRels Rs)).mpr (hall r.toSentence (List.mem_map_of_mem hr))))
  · rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    exact (SO.Sentence.models_iff r.toSentence.toSO (I.extendRels Rs)).mp
      ((FirstOrder.Language.Sentence.models_toSO_iff r.toSentence (I.extendRels Rs)).mpr
        ((realize_ruleToSentence_iff Rs r).mpr (hall r hr)))

private theorem mddl_map_body {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (f : I.Hom J) {numFresh : ℕ}
    (RsJ : Fin numFresh → Set (Fin 1 → J.domain))
    (r : MDDLRule sig C numFresh) (α : Fin r.vars → I.domain)
    (hbodyI : ∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈
      (I.extendRels (fun p ↦ {t : Fin 1 → I.domain | (fun i ↦ f (t i)) ∈ RsJ p})).facts) :
    ∀ a ∈ r.body, a.map (MDDLRule.termEval (f ∘ α)) ∈ (J.extendRels RsJ).facts := by
  intro a ha; have hmemI := hbodyI a ha
  have hpt : ∀ (t : C ⊕ Fin r.vars) (ht : MDDLRule.termEval α t ∈ I.domain),
      (f ⟨MDDLRule.termEval α t, ht⟩).1 = MDDLRule.termEval (f ∘ α) t := by
    rintro (c | j) ht <;> [exact f.map_const c ht; rfl]
  rcases a with ⟨P | ⟨p⟩, ts⟩
  · rw [RelAtom.map_def] at hmemI ⊢; rw [RelInstance.mem_extendRels_facts_inl_iff] at hmemI ⊢
    exact (RelAtom.ext_iff.mpr ⟨rfl, heq_of_eq (funext fun i ↦
      hpt (ts i) (I.mem_domain_of_mem_facts hmemI i))⟩ :
      (⟨P, fun i ↦ (f ⟨MDDLRule.termEval α (ts i), I.mem_domain_of_mem_facts hmemI i⟩).1⟩ :
        RelAtom sig (C ⊕ N₂)) = ⟨P, MDDLRule.termEval (f ∘ α) ∘ ts⟩) ▸ f.map_fact hmemI
  · rw [RelAtom.map_def] at hmemI ⊢; rw [RelInstance.mem_extendRels_facts_inr_iff] at hmemI ⊢
    rcases hmemI with ⟨t, ht, hts⟩; refine ⟨fun i ↦ f (t i), ht, funext fun i ↦ ?_⟩
    have hi := congrFun hts i; dsimp only [Function.comp_apply] at hi ⊢
    rcases hts_i : ts i with c | j <;> rw [hts_i] at hi <;> dsimp only [MDDLRule.termEval] at hi
    · rw [(Subtype.ext hi.symm : t i = ⟨Sum.inl c, hi.symm ▸ (t i).2⟩)]
      exact (f.map_const c (hi.symm ▸ (t i).2)).symm
    · rw [(Subtype.ext hi.symm : t i = α j)]; rfl

private theorem mddl_isHomClosed_aux {N₁ : Type w₁} {N₂ : Type w₂}
    (q : MDDLQuery sig C) {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (f : I.Hom J)
    (hconst : ∀ (RsI : Fin q.numFresh → Set (Fin 1 → I.domain)),
      ∀ r ∈ q.rules, ∀ α : Fin r.vars → I.domain,
        (∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈ (I.extendRels RsI).facts) →
        ∀ p c, (p, Sum.inl c) ∈ r.head → Sum.inl c ∈ I.domain)
    (hI : q.Models I) : q.Models J := by
  rw [models_iff_rules] at hI ⊢; intro RsJ hrulesJ
  let RsI : Fin q.numFresh → Set (Fin 1 → I.domain) := fun p ↦
    {t : Fin 1 → I.domain | (fun i ↦ f (t i)) ∈ RsJ p}
  apply hI RsI; intro r hr α hbodyI
  rcases hrulesJ r hr (f ∘ α) (mddl_map_body f RsJ r α hbodyI) with
    ⟨⟨p, t⟩, hmem_head, dJ, hdJ, hdmem⟩
  dsimp only at hdJ; refine ⟨⟨p, t⟩, hmem_head, ?_⟩
  rcases ht : t with c | j <;> rw [ht] at hdJ
  · have hc_dom : Sum.inl c ∈ I.domain := hconst RsI r hr α hbodyI p c (ht ▸ hmem_head)
    have hvec : (fun i : Fin 1 ↦ f (![⟨Sum.inl c, hc_dom⟩] i)) = ![dJ] :=
      funext fun i ↦ by fin_cases i; exact Subtype.ext ((f.map_const c hc_dom).trans hdJ.symm)
    exact ⟨⟨Sum.inl c, hc_dom⟩, rfl,
      by change (fun i : Fin 1 ↦ f (![⟨Sum.inl c, hc_dom⟩] i)) ∈ RsJ p; rwa [hvec]⟩
  · have hvec : (fun i : Fin 1 ↦ f (![α j] i)) = ![dJ] :=
      funext fun i ↦ by fin_cases i; exact Subtype.ext hdJ.symm
    exact ⟨α j, rfl, by change (fun i : Fin 1 ↦ f (![α j] i)) ∈ RsJ p; rwa [hvec]⟩

/-- Pullback homomorphism closure for MDDL queries when all head constants lie in `I.domain`. -/
theorem isHomClosed_of_headConsts_mem_domain {N₁ : Type w₁} {N₂ : Type w₂}
    (q : MDDLQuery sig C) {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (f : I.Hom J)
    (hdom : ∀ r ∈ q.rules, ∀ p c, (p, Sum.inl c) ∈ r.head → Sum.inl c ∈ I.domain)
    (hI : q.Models I) : q.Models J :=
  mddl_isHomClosed_aux q f (fun _ r hr _ _ p c hc ↦ hdom r hr p c hc) hI

/-- Every constant-safe MDDL query is closed under homomorphisms via pullback along `f : I.Hom J`.
-/
theorem IsConstantSafe.isHomClosed {q : MDDLQuery sig C} (hsafe : q.IsConstantSafe) :
    q.IsHomClosed.{u, v, w₁, w₂} := by
  intro N₁ N₂ I J f hI
  refine mddl_isHomClosed_aux q f (fun RsI r hr α hbodyI p c hc ↦ ?_) hI
  rcases hsafe r hr p c hc with ⟨a, ha_body, i, ha_arg⟩
  exact (show (a.map (MDDLRule.termEval α)).args i = Sum.inl c by simp [ha_arg, MDDLRule.termEval])
    ▸ (I.extendRels RsI).mem_domain_of_mem_facts (hbodyI a ha_body) i

/-- Over an empty constant type `C`, every MDDL query is unconditionally homomorphism-closed. -/
theorem isHomClosed_of_isEmpty [IsEmpty C] (q : MDDLQuery sig C) :
    q.IsHomClosed.{u, v, w₁, w₂} :=
  IsConstantSafe.isHomClosed (fun _ _ _ c _ ↦ isEmptyElim c)

end MDDLQuery

end MDDL

end RelModelTheory

/-! ### 6. Computable Language Instance for `relLanguageWithConst` -/

namespace FirstOrder.Language

open PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

/-- Over a finite relational signature `sig : RelSignature.{0}` and finite constants `C : Type`,
`relLanguageWithConst sig C` is a computable first-order language. -/
noncomputable instance instComputableLanguageRelLanguageWithConst
    (sig : RelSignature.{0}) (C : Type) [Finite sig.Pred] [Finite C] :
    ComputableLanguage (relLanguageWithConst sig C) := by
  let toC : (Σ n : ℕ, (relLanguageWithConst sig C).Functions n) → C := fun
    | ⟨0, .inr c⟩ => c | ⟨_, .inl f⟩ => Empty.elim f | ⟨_ + 1, .inr c⟩ => isEmptyElim c
  let toOpt : (Σ n : ℕ, (relLanguageWithConst sig C).Relations n) → Option sig.Pred := fun
    | ⟨_, .inl (.pred P)⟩ => some P | ⟨_, .inl .top⟩ => none | ⟨_, .inr r⟩ => isEmptyElim r
  have hfinF : Finite (Σ n : ℕ, (relLanguageWithConst sig C).Functions n) := by
    refine Finite.of_injective toC ?_
    rintro ⟨_ | _, f₁ | c₁⟩ ⟨_ | _, f₂ | c₂⟩ h <;>
      first | exact Empty.elim f₁ | exact Empty.elim f₂ | exact isEmptyElim c₁ |
        exact isEmptyElim c₂ | (dsimp [toC] at h; subst h; rfl)
  have hfinR : Finite (Σ n : ℕ, (relLanguageWithConst sig C).Relations n) := by
    refine Finite.of_injective toOpt ?_
    rintro ⟨_, ⟨P₁ | ⟨⟩⟩ | r₁⟩ ⟨_, ⟨P₂ | ⟨⟩⟩ | r₂⟩ h
    · cases h; rfl
    · cases h
    · exact isEmptyElim r₂
    · cases h
    · rfl
    · exact isEmptyElim r₂
    all_goals exact isEmptyElim r₁
  exact ComputableLanguage.ofFinite (relLanguageWithConst sig C)

end FirstOrder.Language

/-! ### 7. Concrete Non-Vacuity Witnesses -/

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory

section Witnesses

/-- An MDDL query detecting the presence of at least one `S`-edge via a single monadic IDB
predicate `U₀`. -/
def chainHasEdgeMDDL : MDDLQuery chainSig Empty where
  numFresh := 1
  rules :=
    [ { vars := 1, body := [], head := [((0 : Fin 1), .inr 0)] },
      { vars := 2, body := [⟨Sum.inl (), ![.inr 0, .inr 1]⟩,
          ⟨Sum.inr ⟨(0 : Fin 1)⟩, ![.inr 0]⟩, ⟨Sum.inr ⟨(0 : Fin 1)⟩, ![.inr 1]⟩], head := [] } ]

/-- `chainHasEdgeMDDL` is constant-safe. -/
theorem chainHasEdgeMDDL_isConstantSafe : chainHasEdgeMDDL.IsConstantSafe :=
  fun _ _ _ c _ ↦ Empty.elim c

/-- `chainInstance` satisfies `chainHasEdgeMDDL`. -/
theorem chainInstance_models_chainHasEdgeMDDL : chainHasEdgeMDDL.Models chainInstance := by
  rw [MDDLQuery.models_iff_rules]
  intro (Rs : Fin 1 → Set (Fin 1 → chainInstance.domain)) hrules
  have hrule1 : ∀ k : ℕ,
      ![(⟨Sum.inr k, sum_inr_mem_chainInstance_domain k⟩ : chainInstance.domain)] ∈ Rs 0 :=
    fun k ↦ by
      rcases hrules { vars := 1, body := [], head := [((0 : Fin 1), .inr 0)] } (.head _)
          (fun _ ↦ ⟨Sum.inr k, sum_inr_mem_chainInstance_domain k⟩) (by simp) with
        ⟨_, hh, d, hd, hdmem⟩
      simp only [List.mem_singleton] at hh; subst hh
      exact (show ![d] = ![(⟨Sum.inr k, sum_inr_mem_chainInstance_domain k⟩ :
        chainInstance.domain)] from funext fun i ↦ by fin_cases i; exact Subtype.ext hd) ▸ hdmem
  rcases hrules
    { vars := 2, body := [⟨Sum.inl (), ![.inr 0, .inr 1]⟩,
        ⟨Sum.inr ⟨(0 : Fin 1)⟩, ![.inr 0]⟩, ⟨Sum.inr ⟨(0 : Fin 1)⟩, ![.inr 1]⟩], head := [] }
    (.tail _ (.head _)) (![⟨Sum.inr 0, sum_inr_mem_chainInstance_domain 0⟩,
       ⟨Sum.inr 1, sum_inr_mem_chainInstance_domain 1⟩]) (by
      intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rw [RelAtom.map_def]
      · erw [RelInstance.mem_extendRels_facts_inl_iff]
        exact ⟨0, by ext1 <;> [rfl; exact heq_of_eq (funext fun i ↦ by fin_cases i <;> rfl)]⟩
      · erw [RelInstance.mem_extendRels_facts_inr_iff]
        exact ⟨_, hrule1 0, funext fun i ↦ by fin_cases i; rfl⟩
      · erw [RelInstance.mem_extendRels_facts_inr_iff]
        exact ⟨_, hrule1 1, funext fun i ↦ by fin_cases i; rfl⟩) with ⟨_, hh, _⟩
  simp at hh

/-- The empty relational instance does not satisfy `chainHasEdgeMDDL`. -/
theorem empty_not_models_chainHasEdgeMDDL :
    ¬ chainHasEdgeMDDL.Models (∅ : RelInstance chainSig Empty Empty) := by
  rw [MDDLQuery.models_iff_rules]; intro h; apply h (fun _ ↦ ∅); intro r hr α _
  cases hr with | head => exact (α 0).2.elim | tail _ hr' =>
    cases hr' with | head => exact (α 0).2.elim | tail _ _ => contradiction

end Witnesses

end RelModelTheory
