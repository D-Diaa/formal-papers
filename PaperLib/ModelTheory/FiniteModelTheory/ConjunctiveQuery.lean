module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# Conjunctive Queries, Unions of Conjunctive Queries, and Homomorphism Semantics

This module formalizes conjunctive queries (`RelModelTheory.CQ`), Boolean conjunctive queries
(`RelModelTheory.BCQ`), unions of conjunctive queries (`RelModelTheory.UCQ`), and Boolean unions
of conjunctive queries (`RelModelTheory.UBCQ`) over arbitrary relational signatures and constants.
It establishes homomorphism preservation of query satisfaction (`CQ.Satisfies.map_hom`,
`UCQ.Satisfies.map_hom`), constructs the canonical instance of a conjunctive query including all
variables in its domain (`CQ.toCanonicalInstance`), proves the unconditional homomorphism theorem
for Boolean conjunctive queries (`BCQ.satisfies_iff_nonempty_hom`), translates queries into
relativized first-order formulas and sentences (`CQ.toFormula`, `BCQ.toSentence`,
`UCQ.toFormula`, `UBCQ.toSentence`), and verifies semantic equivalence
(`BCQ.modelsSentence_iff_satisfies`, `UBCQ.modelsSentence_iff_satisfies`).

## Main declarations

- `RelModelTheory.CQ`, `RelModelTheory.BCQ`, `RelModelTheory.UCQ`, `RelModelTheory.UBCQ`,
  `RelModelTheory.CQ.HasNonemptyAtoms`.
- `RelModelTheory.CQ.termEval`, `RelModelTheory.CQ.Satisfies`, `RelModelTheory.UCQ.Satisfies`,
  `RelModelTheory.CQ.Satisfies.map_hom`, `RelModelTheory.UCQ.Satisfies.map_hom`.
- `RelModelTheory.CQ.toCanonicalInstance`, `RelModelTheory.CQ.toCanonicalInstance_eq_ofFacts`,
  `RelModelTheory.BCQ.hom_of_satisfies`, `RelModelTheory.BCQ.satisfies_of_hom`,
  `RelModelTheory.BCQ.satisfies_iff_nonempty_hom`.
- `RelModelTheory.CQ.toFormula`, `RelModelTheory.BCQ.toSentence`, `RelModelTheory.UCQ.toFormula`,
  `RelModelTheory.UBCQ.toSentence`, `RelModelTheory.CQ.modelsFormula_toFormula_iff`,
  `RelModelTheory.BCQ.modelsSentence_iff_satisfies`,
  `RelModelTheory.UCQ.modelsFormula_toFormula_iff`,
  `RelModelTheory.UBCQ.modelsSentence_iff_satisfies`.
- Witnesses: `RelModelTheory.chainEdgeBCQ`,
  `RelModelTheory.chainInstance_satisfies_chainEdgeBCQ`, `RelModelTheory.chainLoopBCQ`,
  `RelModelTheory.chainInstance_not_satisfies_chainLoopBCQ`.
-/

@[expose] public section

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
open PaperLib.RelLanguage
  (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

universe u v w w₁ w₂

/-! ### 1. Conjunctive Queries, Unions, and Satisfaction -/

section SyntaxAndSemantics

/-- A conjunctive query over signature `sig`, constants `C`, free variables `F`, and existentially
quantified variables `E`, represented by a finite set of relational atoms over `C ⊕ (F ⊕ E)`. -/
@[ext]
structure CQ (sig : RelSignature.{u}) (C : Type v) (F : Type w₁) (E : Type w₂) :
    Type (max u v w₁ w₂) where
  /-- Finite set of atoms forming the body of the conjunctive query. -/
  atoms : Finset (RelAtom sig (C ⊕ (F ⊕ E)))

/-- A Boolean conjunctive query is a conjunctive query with no free variables. -/
abbrev BCQ (sig : RelSignature.{u}) (C : Type v) (E : Type w) : Type (max u v w) :=
  CQ sig C Empty E

/-- A union of conjunctive queries over `(sig, C)` sharing free variables `F` and existential
variables `E`. -/
@[ext]
structure UCQ (sig : RelSignature.{u}) (C : Type v) (F : Type w₁) (E : Type w₂) :
    Type (max u v w₁ w₂) where
  /-- Finite set of disjunct conjunctive queries. -/
  disjuncts : Finset (CQ sig C F E)

/-- A Boolean union of conjunctive queries is a union of Boolean conjunctive queries. -/
abbrev UBCQ (sig : RelSignature.{u}) (C : Type v) (E : Type w) : Type (max u v w) :=
  UCQ sig C Empty E

namespace CQ

variable {sig : RelSignature.{u}} {C : Type v} {F : Type w₁} {E : Type w₂}

/-- A conjunctive query has nonempty atoms when its atom set is nonempty. -/
def HasNonemptyAtoms (q : CQ sig C F E) : Prop :=
  q.atoms.Nonempty

/-- Definitional unfolding of `CQ.HasNonemptyAtoms`. -/
theorem hasNonemptyAtoms_def (q : CQ sig C F E) :
    q.HasNonemptyAtoms = q.atoms.Nonempty := rfl

/-- Characterization of `CQ.HasNonemptyAtoms`. -/
@[simp, grind =]
theorem hasNonemptyAtoms_iff {q : CQ sig C F E} :
    q.HasNonemptyAtoms ↔ q.atoms.Nonempty := Iff.rfl

/-- Evaluate a query term in `C ⊕ (F ⊕ E)` under a free assignment `α : F → I.domain` and an
existential assignment `β : E → I.domain`. Constants map to themselves as `Sum.inl c`. -/
def termEval {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) : C ⊕ (F ⊕ E) → C ⊕ N
  | .inl c => .inl c
  | .inr (.inl f) => (α f).1
  | .inr (.inr e) => (β e).1

/-- Definitional unfolding of `CQ.termEval`. -/
theorem termEval_def {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) (t : C ⊕ (F ⊕ E)) :
    termEval α β t = match t with
      | .inl c => .inl c
      | .inr (.inl f) => (α f).1
      | .inr (.inr e) => (β e).1 := by
  rcases t with c | (f | e) <;> rfl

/-- Evaluation of a constant term under `CQ.termEval`. -/
@[simp]
theorem termEval_inl {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) (c : C) :
    termEval α β (.inl c) = .inl c := rfl

/-- Evaluation of a free variable term under `CQ.termEval`. -/
@[simp]
theorem termEval_inr_inl {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) (f : F) :
    termEval α β (.inr (.inl f)) = (α f).1 := rfl

/-- Evaluation of an existential variable term under `CQ.termEval`. -/
@[simp]
theorem termEval_inr_inr {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) (e : E) :
    termEval α β (.inr (.inr e)) = (β e).1 := rfl

/-- Variable terms always evaluate inside `I.domain`. -/
theorem termEval_inr_mem_domain {N : Type w} {I : RelInstance sig C N}
    (α : F → I.domain) (β : E → I.domain) (x : F ⊕ E) :
    termEval α β (.inr x) ∈ I.domain := by
  cases x with
  | inl f => exact (α f).2
  | inr e => exact (β e).2

/-- Satisfaction of a conjunctive query `q` in relational instance `I` under free-variable
assignment `α : F → I.domain`. -/
def Satisfies {N : Type w} (q : CQ sig C F E) (I : RelInstance sig C N)
    (α : F → I.domain) : Prop :=
  ∃ β : E → I.domain, ∀ a ∈ q.atoms, a.map (termEval α β) ∈ I.facts

/-- Definitional unfolding of `CQ.Satisfies`. -/
theorem satisfies_def {N : Type w} (q : CQ sig C F E) (I : RelInstance sig C N)
    (α : F → I.domain) :
    q.Satisfies I α = (∃ β : E → I.domain, ∀ a ∈ q.atoms, a.map (termEval α β) ∈ I.facts) := rfl

/-- Characterization of `CQ.Satisfies`. -/
@[simp, grind =]
theorem satisfies_iff {N : Type w} {q : CQ sig C F E} {I : RelInstance sig C N}
    {α : F → I.domain} :
    q.Satisfies I α ↔ ∃ β : E → I.domain, ∀ a ∈ q.atoms, a.map (termEval α β) ∈ I.facts :=
  Iff.rfl

/-- Conjunctive query satisfaction is preserved under relational instance homomorphisms. -/
theorem Satisfies.map_hom {N₁ N₂ : Type*} {q : CQ sig C F E}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} {α : F → I.domain}
    (h : I.Hom J) (hsat : q.Satisfies I α) :
    q.Satisfies J (h ∘ α) := by
  rcases hsat with ⟨β, hβ⟩
  have hpt : ∀ (t : C ⊕ (F ⊕ E)) (ht : termEval α β t ∈ I.domain),
      (h ⟨termEval α β t, ht⟩).1 = termEval (h ∘ α) (h ∘ β) t := by
    rintro (c | (f | e)) ht
    · exact h.map_const c ht
    · have hsub : (⟨(α f).1, ht⟩ : I.domain) = α f := Subtype.ext rfl
      simp [hsub]
    · have hsub : (⟨(β e).1, ht⟩ : I.domain) = β e := Subtype.ext rfl
      simp [hsub]
  refine ⟨h ∘ β, fun a ha ↦ ?_⟩
  have hmem : a.map (termEval α β) ∈ I.facts := hβ a ha
  have hmap := h.map_fact hmem
  have heq :
      (⟨(a.map (termEval α β)).pred, fun i ↦
        (h ⟨(a.map (termEval α β)).args i,
          I.mem_domain_of_mem_facts hmem i⟩).1⟩ : RelAtom sig (C ⊕ N₂)) =
        a.map (termEval (h ∘ α) (h ∘ β)) := by
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦
        hpt (a.args i) (I.mem_domain_of_mem_facts hmem i))
  exact heq ▸ hmap

end CQ

namespace UCQ

variable {sig : RelSignature.{u}} {C : Type v} {F : Type w₁} {E : Type w₂}

/-- Satisfaction of a union of conjunctive queries `Q` in `I` under assignment `α`. -/
def Satisfies {N : Type w} (Q : UCQ sig C F E) (I : RelInstance sig C N)
    (α : F → I.domain) : Prop :=
  ∃ q ∈ Q.disjuncts, q.Satisfies I α

/-- Definitional unfolding of `UCQ.Satisfies`. -/
theorem satisfies_def {N : Type w} (Q : UCQ sig C F E) (I : RelInstance sig C N)
    (α : F → I.domain) :
    Q.Satisfies I α = (∃ q ∈ Q.disjuncts, q.Satisfies I α) := rfl

/-- Characterization of `UCQ.Satisfies`. -/
@[simp, grind =]
theorem satisfies_iff {N : Type w} {Q : UCQ sig C F E} {I : RelInstance sig C N}
    {α : F → I.domain} :
    Q.Satisfies I α ↔ ∃ q ∈ Q.disjuncts, q.Satisfies I α := Iff.rfl

/-- Satisfaction of a union of conjunctive queries is preserved under homomorphisms. -/
theorem Satisfies.map_hom {N₁ N₂ : Type*} {Q : UCQ sig C F E}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} {α : F → I.domain}
    (h : I.Hom J) (hsat : Q.Satisfies I α) :
    Q.Satisfies J (h ∘ α) := by
  rcases hsat with ⟨q, hq, hsatq⟩
  exact ⟨q, hq, hsatq.map_hom h⟩

end UCQ

end SyntaxAndSemantics

/-! ### 2. Canonical Instance and the Homomorphism Theorem -/

section CanonicalInstance

namespace CQ

variable {sig : RelSignature.{u}} {C : Type v} {F : Type w₁} {E : Type w₂}

/-- Canonical relational instance of a conjunctive query `q`. Its facts are the atoms of `q`, and
its domain is the active domain of `q.atoms` together with all variable terms `Sum.inr x` so that
unused variables also belong to the domain. -/
def toCanonicalInstance (q : CQ sig C F E) : RelInstance sig C (F ⊕ E) where
  facts := (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E))))
  domain :=
    RelInstance.activeDomainOfFacts (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) ∪
      Set.range Sum.inr
  mem_domain_of_mem_facts ha i := Or.inl ⟨_, ha, i, rfl⟩

/-- Definitional unfolding of `CQ.toCanonicalInstance`. -/
theorem toCanonicalInstance_def (q : CQ sig C F E) :
    q.toCanonicalInstance =
      ⟨(q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))),
        RelInstance.activeDomainOfFacts (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) ∪
          Set.range Sum.inr,
        fun ha i ↦ Or.inl ⟨_, ha, i, rfl⟩⟩ := rfl

/-- Facts of `q.toCanonicalInstance`. -/
@[simp, grind =]
theorem toCanonicalInstance_facts (q : CQ sig C F E) :
    q.toCanonicalInstance.facts = (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) := rfl

/-- Domain of `q.toCanonicalInstance`. -/
@[simp, grind =]
theorem toCanonicalInstance_domain (q : CQ sig C F E) :
    q.toCanonicalInstance.domain =
      RelInstance.activeDomainOfFacts (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) ∪
        Set.range Sum.inr := rfl

/-- Every variable term `Sum.inr x` lies in `q.toCanonicalInstance.domain`. -/
theorem sum_inr_mem_toCanonicalInstance_domain (q : CQ sig C F E) (x : F ⊕ E) :
    Sum.inr x ∈ q.toCanonicalInstance.domain :=
  Or.inr ⟨x, rfl⟩

/-- When `F` and `E` are finite, `q.toCanonicalInstance` is a finite relational instance. -/
theorem toCanonicalInstance_isFinite [Finite F] [Finite E] (q : CQ sig C F E) :
    q.toCanonicalInstance.IsFinite := by
  refine ⟨q.atoms.finite_toSet, ?_⟩
  have hact : (RelInstance.activeDomainOfFacts
      (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E))))).Finite :=
    (RelInstance.isFinite_ofFacts q.atoms.finite_toSet).2
  exact hact.union (Set.finite_range Sum.inr)

/-- `q.toCanonicalInstance` equals `RelInstance.ofFacts (↑q.atoms)` iff every variable in `F ⊕ E`
occurs in some atom of `q`. -/
theorem toCanonicalInstance_eq_ofFacts_iff (q : CQ sig C F E) :
    q.toCanonicalInstance =
        RelInstance.ofFacts (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) ↔
      ∀ x : F ⊕ E,
        Sum.inr x ∈ RelInstance.activeDomainOfFacts
          (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) := by
  constructor
  · intro heq x
    have hmem : Sum.inr x ∈ q.toCanonicalInstance.domain :=
      q.sum_inr_mem_toCanonicalInstance_domain x
    rw [heq] at hmem
    exact hmem
  · intro hall
    refine RelInstance.ext rfl ?_
    refine Set.union_eq_left.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact hall x

/-- If every variable in `F ⊕ E` occurs in `q.atoms`, then `q.toCanonicalInstance` coincides with
`RelInstance.ofFacts (↑q.atoms)`. -/
theorem toCanonicalInstance_eq_ofFacts (q : CQ sig C F E)
    (h : ∀ x : F ⊕ E,
      Sum.inr x ∈ RelInstance.activeDomainOfFacts
        (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E))))) :
    q.toCanonicalInstance = RelInstance.ofFacts (q.atoms : Set (RelAtom sig (C ⊕ (F ⊕ E)))) :=
  (q.toCanonicalInstance_eq_ofFacts_iff).mpr h

/-- Every conjunctive query is satisfied by its own canonical instance under the canonical variable
assignment. -/
theorem self_satisfies_toCanonicalInstance (q : CQ sig C F E) :
    q.Satisfies q.toCanonicalInstance
      (fun f ↦ ⟨.inr (.inl f), q.sum_inr_mem_toCanonicalInstance_domain (.inl f)⟩) := by
  let α₀ : F → q.toCanonicalInstance.domain :=
    fun f ↦ ⟨.inr (.inl f), q.sum_inr_mem_toCanonicalInstance_domain (.inl f)⟩
  let β₀ : E → q.toCanonicalInstance.domain :=
    fun e ↦ ⟨.inr (.inr e), q.sum_inr_mem_toCanonicalInstance_domain (.inr e)⟩
  have hpt : ∀ t : C ⊕ (F ⊕ E), termEval α₀ β₀ t = t := by
    rintro (c | (f | e)) <;> rfl
  refine ⟨β₀, fun a ha ↦ ?_⟩
  have hmap : a.map (termEval α₀ β₀) = a := by
    ext1
    · rfl
    · exact heq_of_eq (funext fun i ↦ hpt (a.args i))
  rw [hmap]
  exact ha

end CQ

namespace BCQ

variable {sig : RelSignature.{u}} {C : Type v} {E : Type w}

/-- Every satisfaction witness of a Boolean conjunctive query `q` in `I` yields a homomorphism from
`q.toCanonicalInstance` to `I`, unconditionally. -/
theorem hom_of_satisfies {N : Type*} (q : BCQ sig C E) (I : RelInstance sig C N)
    (hsat : q.Satisfies I Empty.elim) :
    Nonempty (q.toCanonicalInstance.Hom I) := by
  rcases hsat with ⟨β, hβ⟩
  have hc_dom : ∀ c : C, Sum.inl c ∈ q.toCanonicalInstance.domain → Sum.inl c ∈ I.domain := by
    intro c hc
    rcases hc with ⟨a, ha, i, harg⟩ | ⟨x, hx⟩
    · have hmem : a.map (CQ.termEval Empty.elim β) ∈ I.facts := hβ a ha
      have hterm : CQ.termEval Empty.elim β (a.args i) = Sum.inl c := by
        rw [harg]
        rfl
      exact hterm ▸ I.mem_domain_of_mem_facts hmem i
    · cases hx
  let f : q.toCanonicalInstance.domain → I.domain := fun x ↦
    match x with
    | ⟨.inl c, hx⟩ => ⟨Sum.inl c, hc_dom c hx⟩
    | ⟨.inr (.inl emp), _⟩ => Empty.elim emp
    | ⟨.inr (.inr e), _⟩ => β e
  have hf_val : ∀ (t : C ⊕ (Empty ⊕ E)) (ht : t ∈ q.toCanonicalInstance.domain),
      (f ⟨t, ht⟩).1 = CQ.termEval Empty.elim β t := by
    rintro (c | (emp | e)) ht
    · rfl
    · exact Empty.elim emp
    · rfl
  refine ⟨⟨f, fun c hc ↦ hf_val (.inl c) hc, fun {a} ha ↦ ?_⟩⟩
  have hmem : a.map (CQ.termEval Empty.elim β) ∈ I.facts := hβ a ha
  have heq :
      (⟨a.pred, fun i ↦
        (f ⟨a.args i, q.toCanonicalInstance.mem_domain_of_mem_facts ha i⟩).1⟩ :
          RelAtom sig (C ⊕ N)) =
        a.map (CQ.termEval Empty.elim β) := by
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ hf_val (a.args i)
        (q.toCanonicalInstance.mem_domain_of_mem_facts ha i))
  exact heq ▸ hmem

/-- Every homomorphism from `q.toCanonicalInstance` to `I` yields satisfaction of the Boolean
conjunctive query `q` in `I`, unconditionally. -/
theorem satisfies_of_hom {N : Type*} {q : BCQ sig C E} {I : RelInstance sig C N}
    (h : q.toCanonicalInstance.Hom I) :
    q.Satisfies I Empty.elim := by
  let β : E → I.domain := fun e ↦
    h ⟨Sum.inr (Sum.inr e), q.sum_inr_mem_toCanonicalInstance_domain (Sum.inr e)⟩
  have hpt : ∀ (t : C ⊕ (Empty ⊕ E)) (ht : t ∈ q.toCanonicalInstance.domain),
      (h ⟨t, ht⟩).1 = CQ.termEval Empty.elim β t := by
    rintro (c | (emp | e)) ht
    · exact h.map_const c ht
    · exact Empty.elim emp
    · rfl
  refine ⟨β, fun a ha ↦ ?_⟩
  have hmap := h.map_fact ha
  have heq :
      (⟨a.pred, fun i ↦
        (h ⟨a.args i, q.toCanonicalInstance.mem_domain_of_mem_facts ha i⟩).1⟩ :
          RelAtom sig (C ⊕ N)) =
        a.map (CQ.termEval Empty.elim β) := by
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ hpt (a.args i)
        (q.toCanonicalInstance.mem_domain_of_mem_facts ha i))
  exact heq ▸ hmap

/-- Homomorphism theorem for Boolean conjunctive queries: `q` holds in `I` iff there is a
homomorphism from `q.toCanonicalInstance` to `I` (unconditional for all `E` and `I`). -/
theorem satisfies_iff_nonempty_hom {N : Type*} (q : BCQ sig C E) (I : RelInstance sig C N) :
    q.Satisfies I Empty.elim ↔ Nonempty (q.toCanonicalInstance.Hom I) :=
  ⟨q.hom_of_satisfies I, fun ⟨h⟩ ↦ satisfies_of_hom h⟩

end BCQ

end CanonicalInstance

/-! ### 3. Translation into Relativized First-Order Logic -/

section FirstOrderTranslation

private theorem boundedFormula_relativizeUnary_top {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel
      (⊤ : L.BoundedFormula α n) = ⊤ := rfl

private theorem boundedFormula_relativizeUnary_inf {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) (φ ψ : L.BoundedFormula α n) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel (φ ⊓ ψ) =
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ ⊓
        PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel ψ := rfl

private theorem boundedFormula_relativizeUnary_sup {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) (φ ψ : L.BoundedFormula α n) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel (φ ⊔ ψ) =
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ ⊔
        PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel ψ := rfl

private theorem boundedFormula_realize_relativizeUnary_exs {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L.Structure M] (topRel : L.Relations 1) (v : α → M) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ.exs).Realize v default ↔
        ∃ xs : Fin k → M,
          (∀ i, Structure.RelMap topRel ![xs i]) ∧
            (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize v xs
  | 0, φ => by
    simp only [BoundedFormula.exs]
    constructor
    · intro h
      exact ⟨default, fun i ↦ Fin.elim0 i, h⟩
    · rintro ⟨xs, _, h⟩
      rwa [Subsingleton.elim default xs]
  | k + 1, φ => by
    change (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ.ex.exs).Realize
      v default ↔ _
    rw [boundedFormula_realize_relativizeUnary_exs topRel v φ.ex]
    constructor
    · rintro ⟨xs, htop, hex⟩
      rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex] at hex
      rcases hex with ⟨m, hm, hφ⟩
      refine ⟨Fin.snoc xs m, fun i ↦ ?_, hφ⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using hm
      · simpa [Fin.snoc_castSucc] using htop j
    · rintro ⟨ys, htop, hφ⟩
      refine ⟨Fin.init ys, fun i ↦ htop i.castSucc, ?_⟩
      rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex]
      refine ⟨ys (Fin.last k), htop (Fin.last k), ?_⟩
      rwa [Fin.snoc_init_self]

namespace CQ

variable {sig : RelSignature.{u}} {C : Type v}

/-- Translate a query term in `C ⊕ (F ⊕ Fin k)` into a first-order term in
`(relLanguageWithConst sig C).Term (F ⊕ Fin k)`. -/
def termToFOLTerm {F : Type w₁} {k : ℕ} :
    C ⊕ (F ⊕ Fin k) → (relLanguageWithConst sig C).Term (F ⊕ Fin k)
  | .inl c => Constants.term (Sum.inr c)
  | .inr (.inl f) => Term.var (Sum.inl f)
  | .inr (.inr j) => Term.var (Sum.inr j)

/-- Definitional unfolding of `CQ.termToFOLTerm`. -/
theorem termToFOLTerm_def {F : Type w₁} {k : ℕ} (t : C ⊕ (F ⊕ Fin k)) :
    termToFOLTerm (sig := sig) t = match t with
      | .inl c => Constants.term (Sum.inr c)
      | .inr (.inl f) => Term.var (Sum.inl f)
      | .inr (.inr j) => Term.var (Sum.inr j) := by
  rcases t with c | (f | j) <;> rfl

/-- Evaluation of `CQ.termToFOLTerm` on constants. -/
@[simp]
theorem termToFOLTerm_inl {F : Type w₁} {k : ℕ} (c : C) :
    termToFOLTerm (sig := sig) (F := F) (k := k) (.inl c) = Constants.term (Sum.inr c) := rfl

/-- Evaluation of `CQ.termToFOLTerm` on free variables. -/
@[simp]
theorem termToFOLTerm_inr_inl {F : Type w₁} {k : ℕ} (f : F) :
    termToFOLTerm (sig := sig) (C := C) (F := F) (k := k) (.inr (.inl f)) =
      Term.var (Sum.inl f) := rfl

/-- Evaluation of `CQ.termToFOLTerm` on existential variables. -/
@[simp]
theorem termToFOLTerm_inr_inr {F : Type w₁} {k : ℕ} (j : Fin k) :
    termToFOLTerm (sig := sig) (C := C) (F := F) (k := k) (.inr (.inr j)) =
      Term.var (Sum.inr j) := rfl

/-- Translate a single relational atom into a bounded first-order formula over
`relLanguageWithConst sig C`. -/
def atomToFOLFormula {F : Type w₁} {k : ℕ} (a : RelAtom sig (C ⊕ (F ⊕ Fin k))) :
    (relLanguageWithConst sig C).BoundedFormula F k :=
  BoundedFormula.rel
    (Sum.inl (RelSym.pred a.pred) : (relLanguageWithConst sig C).Relations (sig.arity a.pred))
    (fun i ↦ termToFOLTerm (a.args i))

/-- Definitional unfolding of `CQ.atomToFOLFormula`. -/
theorem atomToFOLFormula_def {F : Type w₁} {k : ℕ} (a : RelAtom sig (C ⊕ (F ⊕ Fin k))) :
    atomToFOLFormula a =
      BoundedFormula.rel
        (Sum.inl (RelSym.pred a.pred) : (relLanguageWithConst sig C).Relations (sig.arity a.pred))
        (fun i ↦ termToFOLTerm (a.args i)) := rfl

/-- Translate a conjunctive query `q : CQ sig C F (Fin k)` into a first-order formula
over `relLanguageWithConst sig C` with free variables `F`. -/
noncomputable def toFormula {F : Type w₁} {k : ℕ} (q : CQ sig C F (Fin k)) :
    (relLanguageWithConst sig C).Formula F :=
  ((q.atoms.toList.map atomToFOLFormula).foldr (· ⊓ ·) ⊤).exs

/-- Definitional unfolding of `CQ.toFormula`. -/
theorem toFormula_def {F : Type w₁} {k : ℕ} (q : CQ sig C F (Fin k)) :
    q.toFormula = ((q.atoms.toList.map atomToFOLFormula).foldr (· ⊓ ·) ⊤).exs := rfl

private theorem realize_termToFOLTerm {N : Type*} {I : RelInstance sig C N} {F : Type w₁} {k : ℕ}
    (α : F → I.domain) (β : Fin k → I.domain) (t : C ⊕ (F ⊕ Fin k)) :
    Term.realize (L := relLanguageWithConst sig C)
      (Sum.elim (fun f ↦ I.ofTerm (α f).1 (α f).2) (fun j ↦ I.ofTerm (β j).1 (β j).2))
      (termToFOLTerm t) =
      match t with
      | .inl c => RelInstance.Carrier.const c
      | .inr (.inl f) => I.ofTerm (α f).1 (α f).2
      | .inr (.inr j) => I.ofTerm (β j).1 (β j).2 := by
  rcases t with c | (f | j)
  · exact RelInstance.realize_con I _ c
  · rfl
  · rfl

private theorem realize_atomToFOLFormula_iff {N : Type*} {I : RelInstance sig C N} {F : Type w₁}
    {k : ℕ} (α : F → I.domain) (β : Fin k → I.domain)
    (a : RelAtom sig (C ⊕ (F ⊕ Fin k))) :
    (PaperLib.RelLanguage.BoundedFormula.relativizeTop (atomToFOLFormula a)).Realize
        (fun f ↦ I.ofTerm (α f).1 (α f).2) (fun j ↦ I.ofTerm (β j).1 (β j).2) ↔
      a.map (termEval α β) ∈ I.facts := by
  rw [PaperLib.RelLanguage.BoundedFormula.relativizeTop_def, atomToFOLFormula_def,
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary_def]
  simp only [BoundedFormula.Realize, RelInstance.relMap_pred_iff]
  have hconst_eq : ∀ (t : C ⊕ N) (ht : t ∈ I.domain) (c : C),
      RelInstance.Carrier.const c = I.ofTerm t ht → t = Sum.inl c := by
    rintro (c' | n') ht c heq
    · rw [RelInstance.ofTerm_inl, RelInstance.Carrier.const.injEq] at heq
      exact congrArg Sum.inl heq.symm
    · rw [RelInstance.ofTerm_inr] at heq
      exact absurd heq (by simp)
  constructor
  · rintro ⟨t', hmem, hxs⟩
    have hpt : ∀ (t : C ⊕ (F ⊕ Fin k)) (u : C ⊕ N) (hu : u ∈ I.domain),
        Term.realize (L := relLanguageWithConst sig C)
          (Sum.elim (fun f ↦ I.ofTerm (α f).1 (α f).2)
            (fun j ↦ I.ofTerm (β j).1 (β j).2))
          (termToFOLTerm t) = I.ofTerm u hu → u = termEval α β t := by
      rintro (c | (fi | ej)) u hu heq
      · rw [realize_termToFOLTerm] at heq
        exact hconst_eq u hu c heq
      · rw [realize_termToFOLTerm] at heq
        have hinj : (⟨u, hu⟩ : I.domain) = α fi := I.ofTerm_injective heq.symm
        exact congrArg Subtype.val hinj
      · rw [realize_termToFOLTerm] at heq
        have hinj : (⟨u, hu⟩ : I.domain) = β ej := I.ofTerm_injective heq.symm
        exact congrArg Subtype.val hinj
    have hteq : t' = fun i ↦ termEval α β (a.args i) :=
      funext fun i ↦ hpt (a.args i) (t' i) (I.mem_domain_of_mem_facts hmem i) (hxs i)
    have haeq : (⟨a.pred, t'⟩ : RelAtom sig (C ⊕ N)) = a.map (termEval α β) := by
      ext1
      · rfl
      · exact heq_of_eq hteq
    exact haeq ▸ hmem
  · intro hmem
    have hpt : ∀ (t : C ⊕ (F ⊕ Fin k)) (ht : termEval α β t ∈ I.domain),
        Term.realize (L := relLanguageWithConst sig C)
          (Sum.elim (fun f ↦ I.ofTerm (α f).1 (α f).2)
            (fun j ↦ I.ofTerm (β j).1 (β j).2))
          (termToFOLTerm t) = I.ofTerm (termEval α β t) ht := by
      rintro (c | (fi | ej)) ht
      · rw [realize_termToFOLTerm]
        exact (RelInstance.ofTerm_inl I c ht).symm
      · rfl
      · rfl
    refine ⟨fun i ↦ termEval α β (a.args i), hmem, fun i ↦ ?_⟩
    exact hpt (a.args i) (I.mem_domain_of_mem_facts hmem i)

private theorem realize_relativizeTop_foldr_inf {N : Type*} {I : RelInstance sig C N} {F : Type w₁}
    {k : ℕ} (l : List ((relLanguageWithConst sig C).BoundedFormula F k))
    (v : F → I.Carrier) (xs : Fin k → I.Carrier) :
    (PaperLib.RelLanguage.BoundedFormula.relativizeTop (l.foldr (· ⊓ ·) ⊤)).Realize v xs ↔
      ∀ φ ∈ l, (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ).Realize v xs := by
  induction l with
  | nil =>
    rw [List.foldr_nil, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      boundedFormula_relativizeUnary_top]
    simp
  | cons φ rest ih =>
    rw [List.foldr_cons, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      boundedFormula_relativizeUnary_inf,
      ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      BoundedFormula.realize_inf, ih]
    simp

/-- A relational instance `I` models `q.toFormula` under free-variable valuation `α` iff `q` is
satisfied in `I` under `α`. -/
theorem modelsFormula_toFormula_iff {N : Type*} {F : Type w₁} {k : ℕ} (q : CQ sig C F (Fin k))
    (I : RelInstance sig C N) (α : F → I.domain) :
    I.ModelsFormula q.toFormula (fun f ↦ I.ofTerm (α f).1 (α f).2) ↔ q.Satisfies I α := by
  rw [RelInstance.modelsFormula_iff, Formula.Realize, toFormula_def,
    PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
    boundedFormula_realize_relativizeUnary_exs]
  constructor
  · rintro ⟨xs, htop, hbody⟩
    have hmem : ∀ j : Fin k, (xs j).MemDomain := fun j ↦
      (RelInstance.relMap_top_iff I (xs j)).mp (htop j)
    let β : Fin k → I.domain := fun j ↦
      ⟨Classical.choose ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I (xs j)).mp (hmem j)),
        Classical.choose (Classical.choose_spec
          ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I (xs j)).mp (hmem j)))⟩
    have hβ : ∀ j, I.ofTerm (β j).1 (β j).2 = xs j := fun j ↦
      Classical.choose_spec (Classical.choose_spec
        ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I (xs j)).mp (hmem j)))
    have hxs : xs = fun j ↦ I.ofTerm (β j).1 (β j).2 := funext fun j ↦ (hβ j).symm
    rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      realize_relativizeTop_foldr_inf, hxs] at hbody
    refine ⟨β, fun a ha ↦ ?_⟩
    have hfa := hbody (atomToFOLFormula a) (List.mem_map_of_mem (Finset.mem_toList.mpr ha))
    exact (realize_atomToFOLFormula_iff α β a).mp hfa
  · rintro ⟨β, hβ⟩
    refine ⟨fun j ↦ I.ofTerm (β j).1 (β j).2, fun j ↦ ?_, ?_⟩
    · rw [RelInstance.relMap_top_iff]
      exact (RelInstance.Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨(β j).1, (β j).2, rfl⟩
    · rw [← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
        realize_relativizeTop_foldr_inf]
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨a, ha, rfl⟩
      rw [Finset.mem_toList] at ha
      exact (realize_atomToFOLFormula_iff α β a).mpr (hβ a ha)

end CQ

namespace BCQ

variable {sig : RelSignature.{u}} {C : Type v}

/-- Translate a Boolean conjunctive query into a first-order sentence over
`relLanguageWithConst sig C`. -/
noncomputable def toSentence {k : ℕ} (q : BCQ sig C (Fin k)) :
    (relLanguageWithConst sig C).Sentence :=
  q.toFormula

/-- Definitional unfolding of `BCQ.toSentence`. -/
theorem toSentence_def {k : ℕ} (q : BCQ sig C (Fin k)) :
    q.toSentence = q.toFormula := rfl

/-- Relativized first-order satisfaction of `q.toSentence` agrees unconditionally with query
satisfaction `q.Satisfies I Empty.elim`. -/
theorem modelsSentence_iff_satisfies {N : Type*} {k : ℕ} (q : BCQ sig C (Fin k))
    (I : RelInstance sig C N) :
    I.ModelsSentence q.toSentence ↔ q.Satisfies I Empty.elim := by
  have h := q.modelsFormula_toFormula_iff I Empty.elim
  have hv : (fun e : Empty ↦ I.ofTerm (Empty.elim (C := I.domain) e).1
      (Empty.elim (C := I.domain) e).2) = (default : Empty → I.Carrier) :=
    funext fun e ↦ Empty.elim e
  rw [RelInstance.modelsSentence_iff, Sentence.Realize, toSentence_def]
  rw [RelInstance.modelsFormula_iff] at h
  rw [hv] at h
  exact h

end BCQ

namespace UCQ

variable {sig : RelSignature.{u}} {C : Type v}

/-- Translate a union of conjunctive queries `Q : UCQ sig C F (Fin k)` into a first-order
formula over `relLanguageWithConst sig C`. -/
noncomputable def toFormula {F : Type w₁} {k : ℕ} (Q : UCQ sig C F (Fin k)) :
    (relLanguageWithConst sig C).Formula F :=
  (Q.disjuncts.toList.map CQ.toFormula).foldr (· ⊔ ·) ⊥

/-- Definitional unfolding of `UCQ.toFormula`. -/
theorem toFormula_def {F : Type w₁} {k : ℕ} (Q : UCQ sig C F (Fin k)) :
    Q.toFormula = (Q.disjuncts.toList.map CQ.toFormula).foldr (· ⊔ ·) ⊥ := rfl

private theorem realize_relativizeTop_foldr_sup {N : Type*} {I : RelInstance sig C N}
    {F : Type w₁} (l : List ((relLanguageWithConst sig C).Formula F)) (v : F → I.Carrier) :
    (PaperLib.RelLanguage.BoundedFormula.relativizeTop (l.foldr (· ⊔ ·) ⊥)).Realize v default ↔
      ∃ φ ∈ l, (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ).Realize v default := by
  induction l with
  | nil =>
    rw [List.foldr_nil, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_bot]
    simp
  | cons φ rest ih =>
    rw [List.foldr_cons, PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      boundedFormula_relativizeUnary_sup,
      ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      ← PaperLib.RelLanguage.BoundedFormula.relativizeTop_def,
      BoundedFormula.realize_sup, ih]
    simp

/-- A relational instance `I` models `Q.toFormula` under `α` iff `Q` is satisfied in `I` under
`α`. -/
theorem modelsFormula_toFormula_iff {N : Type*} {F : Type w₁} {k : ℕ} (Q : UCQ sig C F (Fin k))
    (I : RelInstance sig C N) (α : F → I.domain) :
    I.ModelsFormula Q.toFormula (fun f ↦ I.ofTerm (α f).1 (α f).2) ↔ Q.Satisfies I α := by
  rw [RelInstance.modelsFormula_iff, Formula.Realize, toFormula_def,
    realize_relativizeTop_foldr_sup]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    rw [List.mem_map] at hφ
    rcases hφ with ⟨q, hq, rfl⟩
    rw [Finset.mem_toList] at hq
    exact ⟨q, hq, (q.modelsFormula_toFormula_iff I α).mp hsat⟩
  · rintro ⟨q, hq, hsat⟩
    refine ⟨q.toFormula, List.mem_map_of_mem (Finset.mem_toList.mpr hq), ?_⟩
    exact (q.modelsFormula_toFormula_iff I α).mpr hsat

end UCQ

namespace UBCQ

variable {sig : RelSignature.{u}} {C : Type v}

/-- Translate a Boolean union of conjunctive queries into a first-order sentence over
`relLanguageWithConst sig C`. -/
noncomputable def toSentence {k : ℕ} (Q : UBCQ sig C (Fin k)) :
    (relLanguageWithConst sig C).Sentence :=
  Q.toFormula

/-- Definitional unfolding of `UBCQ.toSentence`. -/
theorem toSentence_def {k : ℕ} (Q : UBCQ sig C (Fin k)) :
    Q.toSentence = Q.toFormula := rfl

/-- Relativized first-order satisfaction of `Q.toSentence` agrees unconditionally with
`Q.Satisfies I Empty.elim`. -/
theorem modelsSentence_iff_satisfies {N : Type*} {k : ℕ} (Q : UBCQ sig C (Fin k))
    (I : RelInstance sig C N) :
    I.ModelsSentence Q.toSentence ↔ Q.Satisfies I Empty.elim := by
  have h := Q.modelsFormula_toFormula_iff I Empty.elim
  have hv : (fun e : Empty ↦ I.ofTerm (Empty.elim (C := I.domain) e).1
      (Empty.elim (C := I.domain) e).2) = (default : Empty → I.Carrier) :=
    funext fun e ↦ Empty.elim e
  rw [RelInstance.modelsSentence_iff, Sentence.Realize, toSentence_def]
  rw [RelInstance.modelsFormula_iff] at h
  rw [hv] at h
  exact h

end UBCQ

end FirstOrderTranslation

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Two-variable edge Boolean conjunctive query `∃ x₀ x₁, S(x₀, x₁)` over `chainSig`. -/
def chainEdgeBCQ : BCQ chainSig Empty (Fin 2) where
  atoms := {⟨(), ![Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)]⟩}

/-- `chainInstance` satisfies `chainEdgeBCQ` via `0 ↦ 0, 1 ↦ 1`. -/
theorem chainInstance_satisfies_chainEdgeBCQ :
    chainEdgeBCQ.Satisfies chainInstance Empty.elim := by
  refine ⟨![⟨Sum.inr 0, sum_inr_mem_chainInstance_domain 0⟩,
      ⟨Sum.inr 1, sum_inr_mem_chainInstance_domain 1⟩], fun a ha ↦ ?_⟩
  rw [chainEdgeBCQ, Finset.mem_singleton] at ha
  subst ha
  refine ⟨0, ?_⟩
  ext1
  · rfl
  · refine heq_of_eq (funext fun i ↦ ?_)
    fin_cases i <;> rfl

/-- Self-loop Boolean conjunctive query `∃ x₀, S(x₀, x₀)` over `chainSig`. -/
def chainLoopBCQ : BCQ chainSig Empty (Fin 1) where
  atoms := {⟨(), ![Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0)]⟩}

/-- `chainInstance` does not satisfy the self-loop query `chainLoopBCQ`. -/
theorem chainInstance_not_satisfies_chainLoopBCQ :
    ¬ chainLoopBCQ.Satisfies chainInstance Empty.elim := by
  rintro ⟨β, hβ⟩
  have ha : (⟨(), ![Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0)]⟩ :
      RelAtom chainSig (Empty ⊕ (Empty ⊕ Fin 1))) ∈ chainLoopBCQ.atoms :=
    Finset.mem_singleton_self _
  rcases hβ _ ha with ⟨n, hmem⟩
  have hargs := eq_of_heq (RelAtom.ext_iff.mp hmem).2
  have h0 : (β 0).1 = Sum.inr n := by
    simpa using congrFun hargs ⟨0, by simp⟩
  have h1 : (β 0).1 = Sum.inr (n + 1) := by
    simpa using congrFun hargs ⟨1, by simp⟩
  have hne : n = n + 1 := Sum.inr.inj (h0.symm.trans h1)
  omega

end Witnesses

end RelModelTheory
