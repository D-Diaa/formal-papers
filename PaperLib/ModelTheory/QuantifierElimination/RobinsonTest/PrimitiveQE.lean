/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.DivisibleGroup

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure

/-!
# Primitive-Existential Quantifier Elimination, Robinson's Test, DLO, and DAG

Syntactic one-quantifier primitive-existential reduction for quantifier elimination,
prime-substructure and no-nullary completeness criteria, Robinson's semantic
substructure-completeness test, and applications to dense linear orders without endpoints
(`FirstOrder.Language.order.dlo`) and computable quantifier elimination and sentence decidability
for nontrivial torsion-free divisible abelian groups (`Theory.torsionFreeDivisibleGroup`). All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.QuantifierElimination.EliminatesPrimitiveExistentials`,
  `PaperLib.ModelTheory.QuantifierElimination.EliminatesOneExistential`: primitive-existential
  and single-existential quantifier-elimination predicates on first-order theories.
* `PaperLib.ModelTheory.QuantifierElimination.toLiteralDNFPair`,
  `PaperLib.ModelTheory.QuantifierElimination.elimExFromLiteralClause`,
  `PaperLib.ModelTheory.QuantifierElimination.elimFormulaFromLiteralClause`: polarized literal DNF
  compilation and recursive clause-driven quantifier elimination.
* `PaperLib.ModelTheory.QuantifierElimination.DAGClausePartition`,
  `PaperLib.ModelTheory.QuantifierElimination.classifyDAGLiteral`,
  `PaperLib.ModelTheory.QuantifierElimination.partitionDAGClause`,
  `PaperLib.ModelTheory.QuantifierElimination.dagElimPartition`,
  `PaperLib.ModelTheory.QuantifierElimination.dagElimClause`: clause partitioning and root-power
  elimination for `FirstOrder.Language.group`.
* `PaperLib.ModelTheory.QuantifierElimination.evalGroupQFSentenceOnUnit`,
  `PaperLib.ModelTheory.QuantifierElimination.dagEffectiveQE`,
  `PaperLib.ModelTheory.QuantifierElimination.dagElimFormula`,
  `PaperLib.ModelTheory.QuantifierElimination.dagDecideSentence`,
  `PaperLib.ModelTheory.QuantifierElimination.decidableModelsDAG`: computable unit-group
  evaluator, sound `EffectiveQE` procedure, and decidable consequence for divisible torsion-free
  abelian groups.

## Main results

* `PaperLib.ModelTheory.QuantifierElimination.eliminatesQuantifiers_iff_primitiveExistential`,
  `PaperLib.ModelTheory.QuantifierElimination.isComplete_of_qe_and_initialSubstructure`,
  `PaperLib.ModelTheory.QuantifierElimination.isComplete_of_qe_of_no_nullary`:
  primitive-existential QE equivalence and prime-substructure / no-nullary completeness criteria.
* `PaperLib.ModelTheory.QuantifierElimination.robinson_substructureCompleteness_test`,
  `PaperLib.ModelTheory.QuantifierElimination.hasQuantifierElimination_imp_isModelComplete`:
  Robinson's four-way substructure-completeness and elementary-extension amalgamation test.
* `PaperLib.ModelTheory.QuantifierElimination.dlo_isSubstructureComplete`,
  `PaperLib.ModelTheory.QuantifierElimination.dlo_isComplete`,
  `PaperLib.ModelTheory.QuantifierElimination.dlo_eliminatesQuantifiers_complete`:
  completeness, $\aleph_0$-categoricity, and decidability of `Language.order.dlo`, with `(ℚ, ℝ)`
  and `ℤ` model examples.
* `PaperLib.ModelTheory.QuantifierElimination.ex_listInf_iff_dagElimClause`,
  `PaperLib.ModelTheory.QuantifierElimination.isSound_dagEffectiveQE`,
  `PaperLib.ModelTheory.QuantifierElimination.models_dag_iff_dagDecideSentence`,
  `PaperLib.ModelTheory.QuantifierElimination.divisibleTorsionFreeAbGroup_eliminatesQuantifiers`:
  soundness of effective quantifier elimination and sentence decidability for
  `Theory.torsionFreeDivisibleGroup`.

## References

* W. Hodges, *Model Theory* (1993), Cambridge University Press, Ch. 8 (Quantifier Elimination and
  Robinson's Model-Completeness Criteria), doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 7-8 (Model
  Completeness, Quantifier Elimination, DLO, and Divisible Abelian Groups), ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 3 (Model Completeness and Quantifier Elimination), doi:10.1017/cbo9781139015417.

## Tags

model theory, quantifier elimination, Robinson test, substructure completeness, dense linear orders,
divisible abelian groups
-/

public section

universe u v w w₁

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace PaperLib.ModelTheory.QuantifierElimination

/-! ### 1. Syntactic One-Quantifier Primitive-Existential Elimination Reduction -/

section PrimitiveExistentialReduction

variable {L : Language.{u, v}}

/-- A theory `T : L.Theory` *eliminates primitive existentials* if every existential
`(listInf l).ex` of a finite literal conjunction is `T`-equivalent to a QF formula. -/
@[expose]
def EliminatesPrimitiveExistentials (T : L.Theory) : Prop :=
  ∀ (α : Type) (n : ℕ) (l : List (L.BoundedFormula α (n + 1))),
    (∀ δ ∈ l, δ.IsLiteral) → ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf l).ex ⇔[T] ψ)

/-- Characterization of `EliminatesPrimitiveExistentials`. -/
theorem eliminatesPrimitiveExistentials_iff {T : L.Theory} :
    EliminatesPrimitiveExistentials T ↔ ∀ (α : Type) (n : ℕ)
      (l : List (L.BoundedFormula α (n + 1))), (∀ δ ∈ l, δ.IsLiteral) →
      ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf l).ex ⇔[T] ψ) :=
  Iff.rfl

/-- Semantic monotonicity of `EliminatesPrimitiveExistentials`. -/
theorem EliminatesPrimitiveExistentials.of_models {T₁ T₂ : L.Theory}
    (h : EliminatesPrimitiveExistentials T₁)
    (hmod : ∀ M : T₂.ModelType.{u, v, max u v}, (M : Type _) ⊨ T₁) :
    EliminatesPrimitiveExistentials T₂ := fun α n l hl ↦
  let ⟨ψ, hQF, hIff⟩ := h α n l hl
  ⟨ψ, hQF, hIff.of_models hmod⟩

/-- Syntactic monotonicity of `EliminatesPrimitiveExistentials` under `T₁ ⊆ T₂`. -/
theorem EliminatesPrimitiveExistentials.mono {T₁ T₂ : L.Theory}
    (h : EliminatesPrimitiveExistentials T₁) (hsub : T₁ ⊆ T₂) :
    EliminatesPrimitiveExistentials T₂ :=
  h.of_models fun M ↦ M.is_model.mono hsub

/-- A theory `T : L.Theory` *eliminates one existential quantifier* if for every QF formula
`φ : L.BoundedFormula α (n + 1)`, `φ.ex` is `T`-equivalent to a quantifier-free formula. -/
@[expose]
def EliminatesOneExistential (T : L.Theory) : Prop :=
  ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α (n + 1)),
    φ.IsQF → ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ.ex ⇔[T] ψ)

/-- Characterization of `EliminatesOneExistential`. -/
theorem eliminatesOneExistential_iff {T : L.Theory} :
    EliminatesOneExistential T ↔ ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α (n + 1)),
      φ.IsQF → ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ.ex ⇔[T] ψ) :=
  Iff.rfl

/-- Semantic monotonicity of `EliminatesOneExistential`. -/
theorem EliminatesOneExistential.of_models {T₁ T₂ : L.Theory} (h : EliminatesOneExistential T₁)
    (hmod : ∀ M : T₂.ModelType.{u, v, max u v}, (M : Type _) ⊨ T₁) :
    EliminatesOneExistential T₂ := fun α n φ hφ ↦
  let ⟨ψ, hQF, hIff⟩ := h α n φ hφ
  ⟨ψ, hQF, hIff.of_models hmod⟩

/-- Syntactic monotonicity of `EliminatesOneExistential` under `T₁ ⊆ T₂`. -/
theorem EliminatesOneExistential.mono {T₁ T₂ : L.Theory} (h : EliminatesOneExistential T₁)
    (hsub : T₁ ⊆ T₂) : EliminatesOneExistential T₂ :=
  h.of_models fun M ↦ M.is_model.mono hsub

/-- Simultaneous positive and negative disjunctive normal form compilation `(pos, neg)` for
quantifier-free bounded formulas. -/
@[expose]
def toLiteralDNFPair {α : Type w} :
    ∀ {n : ℕ}, L.BoundedFormula α n →
      List (List (L.BoundedFormula α n)) × List (List (L.BoundedFormula α n))
  | _, .falsum => ([], [ [] ])
  | _, .equal t₁ t₂ => ([ [t₁ =' t₂] ], [ [∼(t₁ =' t₂)] ])
  | _, .rel R ts => ([ [R.boundedFormula ts] ], [ [∼(R.boundedFormula ts)] ])
  | _, .imp φ₁ φ₂ =>
    let p₁ := toLiteralDNFPair φ₁
    let p₂ := toLiteralDNFPair φ₂
    (p₁.2 ++ p₂.1, p₁.1.flatMap fun c₁ ↦ p₂.2.map fun c₂ ↦ c₁ ++ c₂)
  | _, .all _ => ([], [])

/-- `toLiteralDNFPair` on `BoundedFormula.falsum`. -/
@[simp, grind =]
theorem toLiteralDNFPair_falsum {α : Type w} {n : ℕ} :
    toLiteralDNFPair (BoundedFormula.falsum : L.BoundedFormula α n) = ([], [ [] ]) := rfl

/-- `toLiteralDNFPair` on `⊥`. -/
@[simp, grind =]
theorem toLiteralDNFPair_bot {α : Type w} {n : ℕ} :
    toLiteralDNFPair (⊥ : L.BoundedFormula α n) = ([], [ [] ]) := rfl

/-- `toLiteralDNFPair` on atomic equality `t₁ =' t₂`. -/
@[simp, grind =]
theorem toLiteralDNFPair_equal {α : Type w} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    toLiteralDNFPair (t₁ =' t₂) = ([ [t₁ =' t₂] ], [ [∼(t₁ =' t₂)] ]) := rfl

/-- `toLiteralDNFPair` on atomic relation `R.boundedFormula ts`. -/
@[simp, grind =]
theorem toLiteralDNFPair_rel {α : Type w} {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    toLiteralDNFPair (R.boundedFormula ts) =
      ([ [R.boundedFormula ts] ], [ [∼(R.boundedFormula ts)] ]) := rfl

/-- `toLiteralDNFPair` on implication `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem toLiteralDNFPair_imp {α : Type w} {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n) :
    toLiteralDNFPair (φ₁ ⟹ φ₂) =
      ((toLiteralDNFPair φ₁).2 ++ (toLiteralDNFPair φ₂).1,
        (toLiteralDNFPair φ₁).1.flatMap fun c₁ ↦ (toLiteralDNFPair φ₂).2.map fun c₂ ↦ c₁ ++ c₂) :=
  rfl

/-- `toLiteralDNFPair` on universal quantification `φ.all`. -/
@[simp, grind =]
theorem toLiteralDNFPair_all {α : Type w} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    toLiteralDNFPair φ.all = ([], []) := rfl

/-- Every formula in `(toLiteralDNFPair φ).1` or `(toLiteralDNFPair φ).2` is a literal
whenever `φ` is quantifier-free. -/
theorem isLiteral_toLiteralDNFPair {α : Type w} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) :
    (∀ c ∈ (toLiteralDNFPair φ).1, ∀ δ ∈ c, δ.IsLiteral) ∧
      (∀ c ∈ (toLiteralDNFPair φ).2, ∀ δ ∈ c, δ.IsLiteral) := by
  induction hφ with
  | falsum => simp
  | of_isAtomic hA =>
    cases hA <;>
      simp only [toLiteralDNFPair_equal, toLiteralDNFPair_rel, List.mem_singleton, forall_eq]
    · exact ⟨(IsAtomic.equal _ _).isLiteral, (IsAtomic.equal _ _).isLiteral_not⟩
    · exact ⟨(IsAtomic.rel _ _).isLiteral, (IsAtomic.rel _ _).isLiteral_not⟩
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun c hc δ hδ ↦ (List.mem_append.mp hc).elim (ih₁.2 c · δ hδ) (ih₂.1 c · δ hδ),
      fun c hc δ hδ ↦ ?_⟩
    simp only [toLiteralDNFPair_imp, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    exact (List.mem_append.mp hδ).elim (ih₁.1 c₁ hc₁ δ) (ih₂.2 c₂ hc₂ δ)

/-- Semantic correctness of `toLiteralDNFPair`. -/
theorem realize_toLiteralDNFPair {M : Type w₁} [L.Structure M] {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → M) (xs : Fin n → M) :
    (φ.Realize v xs ↔ (listSup ((toLiteralDNFPair φ).1.map listInf)).Realize v xs) ∧
      ((∼φ).Realize v xs ↔ (listSup ((toLiteralDNFPair φ).2.map listInf)).Realize v xs) := by
  induction hφ with
  | falsum => simp [BoundedFormula.Realize]
  | of_isAtomic hA => cases hA <;> simp [BoundedFormula.Realize]
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    constructor
    · rw [realize_imp, toLiteralDNFPair_imp, List.map_append, realize_listSup_append,
        ← ih₁.2, ← ih₂.1, realize_not, imp_iff_not_or]
    · rw [realize_not, realize_imp, not_imp, toLiteralDNFPair_imp, ih₁.1, ← realize_not, ih₂.2]
      simp only [realize_listSup_map_listInf, List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨⟨c₁, h₁, hc₁⟩, ⟨c₂, h₂, hc₂⟩⟩ ↦ ?_, fun ⟨_, ⟨c₁, h₁, c₂, h₂, rfl⟩, h⟩ ↦ ?_⟩
      · exact ⟨c₁ ++ c₂, ⟨c₁, h₁, c₂, h₂, rfl⟩,
          fun δ d ↦ (List.mem_append.mp d).elim (hc₁ δ) (hc₂ δ)⟩
      · exact ⟨⟨c₁, h₁, fun δ d ↦ h δ (List.mem_append_left _ d)⟩,
          ⟨c₂, h₂, fun δ d ↦ h δ (List.mem_append_right _ d)⟩⟩

/-- Every quantifier-free formula `φ` is `T`-equivalent to a finite disjunction of conjunctions
of literals. -/
theorem exists_literal_dnf_decomposition (T : L.Theory) {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    ∃ clauses : List (List (L.BoundedFormula α n)),
      (∀ c ∈ clauses, ∀ δ ∈ c, δ.IsLiteral) ∧ (φ ⇔[T] listSup (clauses.map listInf)) :=
  BoundedFormula.IsQF.exists_literal_dnf hφ

/-- Existential quantification distributes over finite list disjunction `listSup`. -/
theorem ex_listSup_equiv (T : L.Theory) {α : Type w} {n : ℕ}
    (l : List (L.BoundedFormula α (n + 1))) :
    (listSup l).ex ⇔[T] listSup (l.map BoundedFormula.ex) :=
  BoundedFormula.ex_listSup l

/-- Compiles single existential quantifiers over QF formulas given a clause-level eliminator. -/
@[expose]
def elimExFromLiteralClause
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  listSup ((toLiteralDNFPair ψ).1.map elimClause)

/-- `elimExFromLiteralClause` maps `⊥` to `⊥`. -/
@[simp, grind =]
theorem elimExFromLiteralClause_bot
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} :
    elimExFromLiteralClause elimClause (⊥ : L.BoundedFormula α (n + 1)) = ⊥ := rfl

/-- `elimExFromLiteralClause` maps universal formulas `φ.all` to `⊥`. -/
@[simp, grind =]
theorem elimExFromLiteralClause_all
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α (n + 2)) :
    elimExFromLiteralClause elimClause φ.all = ⊥ := rfl

/-- `elimExFromLiteralClause elimClause ψ` is quantifier-free whenever `elimClause` is. -/
theorem isQF_elimExFromLiteralClause
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hQF : ∀ {α : Type w} {n : ℕ} (c : List (L.BoundedFormula α (n + 1))), (elimClause c).IsQF)
    {α : Type w} {n : ℕ} (ψ : L.BoundedFormula α (n + 1)) :
    (elimExFromLiteralClause elimClause ψ).IsQF :=
  IsQF.listSup fun _ hχ ↦ let ⟨c, _, h⟩ := List.mem_map.mp hχ; h ▸ hQF c

/-- Soundness of `elimExFromLiteralClause` modulo `T`. -/
theorem iff_elimExFromLiteralClause {T : L.Theory}
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hSound : ∀ {α : Type w} {n : ℕ} (c : List (L.BoundedFormula α (n + 1))),
      (∀ δ ∈ c, δ.IsLiteral) → ((listInf c).ex ⇔[T] elimClause c))
    {α : Type w} {n : ℕ} {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ψ.ex ⇔[T] elimExFromLiteralClause elimClause ψ := by
  have hDNF : ψ ⇔[T] listSup ((toLiteralDNFPair ψ).1.map listInf) :=
    fun _ v xs ↦ BoundedFormula.realize_iff.mpr (realize_toLiteralDNFPair hψ v xs).1
  refine hDNF.ex.trans ((BoundedFormula.ex_listSup _).trans ?_)
  dsimp only [elimExFromLiteralClause]
  rw [List.map_map]
  refine BoundedFormula.listSup_congr ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun c hc ↦ hSound c ((isLiteral_toLiteralDNFPair hψ).1 c hc)

/-- Recursive full-formula quantifier-elimination operator induced by `elimClause`. -/
@[expose]
def elimFormulaFromLiteralClause
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} : ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => t₁ =' t₂
  | _, .rel R ts => R.boundedFormula ts
  | _, .imp φ₁ φ₂ =>
    (elimFormulaFromLiteralClause elimClause φ₁) ⟹ (elimFormulaFromLiteralClause elimClause φ₂)
  | _, .all φ =>
    ∼(elimExFromLiteralClause elimClause (∼(elimFormulaFromLiteralClause elimClause φ)))

/-- `elimFormulaFromLiteralClause` fixes `BoundedFormula.falsum`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_falsum
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} :
    elimFormulaFromLiteralClause elimClause (BoundedFormula.falsum : L.BoundedFormula α n) = ⊥ :=
  rfl

/-- `elimFormulaFromLiteralClause` fixes `⊥`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_bot
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} :
    elimFormulaFromLiteralClause elimClause (⊥ : L.BoundedFormula α n) = ⊥ := rfl

/-- `elimFormulaFromLiteralClause` fixes atomic equalities `t₁ =' t₂`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_equal
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    elimFormulaFromLiteralClause elimClause (t₁ =' t₂) = (t₁ =' t₂) := rfl

/-- `elimFormulaFromLiteralClause` fixes atomic relations `R.boundedFormula ts`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_rel
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    elimFormulaFromLiteralClause elimClause (R.boundedFormula ts) = R.boundedFormula ts := rfl

/-- `elimFormulaFromLiteralClause` distributes over implication `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_imp
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n) :
    elimFormulaFromLiteralClause elimClause (φ₁ ⟹ φ₂) =
      (elimFormulaFromLiteralClause elimClause φ₁) ⟹ (elimFormulaFromLiteralClause elimClause φ₂) :=
  rfl

/-- `elimFormulaFromLiteralClause` eliminates universal quantifiers via
`∼(elimExFromLiteralClause elimClause (∼(elimFormulaFromLiteralClause elimClause φ)))`. -/
@[simp, grind =]
theorem elimFormulaFromLiteralClause_all
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    elimFormulaFromLiteralClause elimClause φ.all =
      ∼(elimExFromLiteralClause elimClause (∼(elimFormulaFromLiteralClause elimClause φ))) := rfl

/-- `elimFormulaFromLiteralClause elimClause φ` is quantifier-free whenever `elimClause` is. -/
theorem isQF_elimFormulaFromLiteralClause
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hQF : ∀ {α : Type w} {n : ℕ} (c : List (L.BoundedFormula α (n + 1))), (elimClause c).IsQF)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    (elimFormulaFromLiteralClause elimClause φ).IsQF := by
  induction φ with
  | falsum => exact isQF_bot
  | equal _ _ => exact (IsAtomic.equal _ _).isQF
  | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all _ => exact (isQF_elimExFromLiteralClause elimClause hQF _).not

/-- Soundness of `elimFormulaFromLiteralClause` modulo `T`. -/
theorem iff_elimFormulaFromLiteralClause {T : L.Theory}
    (elimClause : ∀ {α : Type w} {n : ℕ},
      List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hQF : ∀ {α : Type w} {n : ℕ} (c : List (L.BoundedFormula α (n + 1))), (elimClause c).IsQF)
    (hSound : ∀ {α : Type w} {n : ℕ} (c : List (L.BoundedFormula α (n + 1))),
      (∀ δ ∈ c, δ.IsLiteral) → ((listInf c).ex ⇔[T] elimClause c))
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    φ ⇔[T] elimFormulaFromLiteralClause elimClause φ := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => exact Theory.Iff.refl _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all θ ih =>
    have hall : θ.all ⇔[T] ∼((∼θ).ex) := fun _ v xs ↦ by simp [BoundedFormula.realize_iff]
    exact hall.trans (ih.not.ex.trans (iff_elimExFromLiteralClause (T := T) elimClause hSound
      (isQF_elimFormulaFromLiteralClause elimClause hQF θ).not)).not

/-- Eliminating one existential quantifier over quantifier-free formulas is equivalent to
eliminating primitive existentials over literal conjunctions. -/
theorem eliminatesOneExistential_iff_primitiveExistential (T : L.Theory) :
    EliminatesOneExistential T ↔ EliminatesPrimitiveExistentials T := by
  refine ⟨fun hOne α n l hl ↦ hOne α n (listInf l) (IsQF.listInf fun _ h ↦ (hl _ h).isQF),
    fun hPrim α n ψ hψ ↦ ?_⟩
  classical
  have hch : ∀ (β : Type) (m : ℕ) (c : List (L.BoundedFormula β (m + 1))),
      ∃ χ : L.BoundedFormula β m, χ.IsQF ∧ ((∀ δ ∈ c, δ.IsLiteral) → ((listInf c).ex ⇔[T] χ)) :=
    fun β m c ↦ if hc : ∀ δ ∈ c, δ.IsLiteral then
      let ⟨χ, hχ, hIff⟩ := hPrim β m c hc
      ⟨χ, hχ, fun _ ↦ hIff⟩
    else ⟨⊥, isQF_bot, fun h ↦ (hc h).elim⟩
  choose elimC hQF_C hSound_C using hch
  exact ⟨elimExFromLiteralClause.{u, v, 0} (fun {β m} ↦ elimC β m) ψ,
    isQF_elimExFromLiteralClause _ (fun {β m} ↦ hQF_C β m) ψ,
    iff_elimExFromLiteralClause (T := T) _ (fun {β m} ↦ hSound_C β m) hψ⟩

/-- Eliminating one existential quantifier over quantifier-free formulas implies full QE. -/
theorem eliminatesQuantifiers_iff_oneExistential (T : L.Theory) :
    T.HasQuantifierElimination ↔ EliminatesOneExistential T :=
  Theory.hasQuantifierElimination_iff_ex_isQF

/-- **Primitive-Existential Quantifier Elimination Theorem**: `T` admits quantifier elimination
if and only if every existential `(listInf l).ex` of literals is `T`-equivalent to a QF formula. -/
theorem eliminatesQuantifiers_iff_primitiveExistential (T : L.Theory) :
    T.HasQuantifierElimination ↔ EliminatesPrimitiveExistentials T :=
  (eliminatesQuantifiers_iff_oneExistential T).trans
    (eliminatesOneExistential_iff_primitiveExistential T)

/-- Universe-polymorphic one-quantifier elimination: if `T` eliminates one existential
quantifier, then every `φ.ex` with `φ.IsQF` and free variables in any universe `w` is
`T`-equivalent to a quantifier-free formula. -/
theorem EliminatesOneExistential.exists_isQF {T : L.Theory}
    (h : EliminatesOneExistential T) {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (hφ : φ.IsQF) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ.ex ⇔[T] ψ) := by
  classical
  let s := φ.freeVarFinset
  let e := s.equivFin
  obtain ⟨ψ₀, hψ₀, hIff⟩ := h (Fin s.card) n (φ.restrictFreeVar e) (hφ.restrictFreeVar e)
  let g : Fin s.card → α := fun k ↦ (e.symm k).1
  refine ⟨ψ₀.mapFreeVar g, hψ₀.mapFreeVar g, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar]
  have hrest : (φ.restrictFreeVar e).ex.Realize (v ∘ g) xs ↔ φ.ex.Realize v xs := by
    rw [BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    exact exists_congr fun _ ↦ BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])
  exact hrest.symm.trans (hIff.realize_bd_iff (M := M) (v := v ∘ g) (xs := xs))

/-- Universe-polymorphic primitive-existential elimination: if `T` eliminates primitive
existentials, then every `(listInf l).ex` with free variables in any universe `w` is
`T`-equivalent to a quantifier-free formula. -/
theorem EliminatesPrimitiveExistentials.exists_isQF {T : L.Theory}
    (h : EliminatesPrimitiveExistentials T) {α : Type w} {n : ℕ}
    (l : List (L.BoundedFormula α (n + 1))) (hl : ∀ δ ∈ l, δ.IsLiteral) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf l).ex ⇔[T] ψ) :=
  ((eliminatesOneExistential_iff_primitiveExistential T).mpr h).exists_isQF (listInf l)
    (IsQF.listInf fun _ hδ ↦ (hl _ hδ).isQF)

/-- **Prime-Substructure Completeness Criterion**: a satisfiable theory with quantifier elimination
admitting a structure `A` that embeds into every model is complete. -/
theorem isComplete_of_qe_and_initialSubstructure {T : L.Theory}
    (hSat : T.IsSatisfiable) (hQE : T.HasQuantifierElimination) (A : Type w) [L.Structure A]
    (hEmb : ∀ M : T.ModelType.{u, v, max u v}, Nonempty (A ↪[L] M)) : T.IsComplete := by
  refine ⟨hSat, fun φ ↦ ?_⟩
  obtain ⟨ψ, hψ, hIff⟩ := hQE Empty 0 φ
  have hPres : ∀ M : T.ModelType.{u, v, max u v}, (M : Type _) ⊨ ψ ↔ A ⊨ ψ := fun M ↦ by
    obtain ⟨f⟩ := hEmb M
    have hf := hψ.realize_embedding f (v := default) (xs := default)
    rwa [Subsingleton.elim (f ∘ (default : Empty → A)) default,
      Subsingleton.elim (f ∘ (default : Fin 0 → A)) default] at hf
  refine (em (A ⊨ ψ)).imp (fun hA M v xs ↦ ?_) (fun hA M v xs ↦ ?_)
  · rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (hIff.realize_bd_iff (M := M) (v := default) (xs := default)).mpr ((hPres M).mpr hA)
  · rw [Subsingleton.elim v default, Subsingleton.elim xs default, BoundedFormula.realize_not]
    exact mt (hIff.realize_bd_iff (M := M) (v := default) (xs := default)).mp (mt (hPres M).mp hA)

/-- **No-Nullary Completeness Criterion**: if `L` has no constants and no nullary relations, then
every satisfiable `L`-theory with quantifier elimination is complete. -/
theorem isComplete_of_qe_of_no_nullary {T : L.Theory} [IsEmpty L.Constants]
    [IsEmpty (L.Relations 0)] (hSat : T.IsSatisfiable) (hQE : T.HasQuantifierElimination) :
    T.IsComplete :=
  let sEmpty : L.Structure Empty :=
    { funMap := fun {n} f xs ↦ match n with
        | 0 => isEmptyElim f
        | _ + 1 => isEmptyElim (xs 0)
      RelMap := fun {n} r xs ↦ match n with
        | 0 => isEmptyElim r
        | _ + 1 => isEmptyElim (xs 0) }
  @isComplete_of_qe_and_initialSubstructure L T hSat hQE Empty sEmpty fun _ ↦
    ⟨{ toFun := Empty.elim
       inj' := isEmptyElim
       map_fun' := fun {n} f xs ↦ match n with
         | 0 => isEmptyElim f
         | _ + 1 => isEmptyElim (xs 0)
       map_rel' := fun {n} r xs ↦ match n with
         | 0 => isEmptyElim r
         | _ + 1 => isEmptyElim (xs 0) }⟩

end PrimitiveExistentialReduction

/-! ### 2. Robinson's Semantic Substructure-Completeness Test -/

section RobinsonTests

variable {L : Language.{u, v}}

private def qfSuccRelabel {α : Type*} (m : ℕ) : α ⊕ Fin m → (α ⊕ Fin (m - 1)) ⊕ Fin 1 :=
  Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) fun i ↦
    if h : i.1 + 1 = m then Sum.inr 0
    else Sum.inl (Sum.inr ⟨i.1, Nat.lt_pred_iff.mpr (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) h)⟩)

private def qfSuccToBoundOne {α : Type*} :
    ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula (α ⊕ Fin (m - 1)) 1
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (t₁.relabel (qfSuccRelabel _)).bdEqual (t₂.relabel (qfSuccRelabel _))
  | _, .rel R ts => R.boundedFormula fun i ↦ (ts i).relabel (qfSuccRelabel _)
  | _, .imp φ₁ φ₂ => (qfSuccToBoundOne φ₁).imp (qfSuccToBoundOne φ₂)
  | _, .all _ => .falsum

@[simp]
private lemma qfSuccToBoundOne_equal {α : Type*} {m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    qfSuccToBoundOne (t₁ =' t₂) =
      (t₁.relabel (qfSuccRelabel m)).bdEqual (t₂.relabel (qfSuccRelabel m)) := rfl

@[simp]
private lemma qfSuccToBoundOne_rel {α : Type*} {m l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) :
    qfSuccToBoundOne (R.boundedFormula ts) =
      R.boundedFormula fun i ↦ (ts i).relabel (qfSuccRelabel m) := rfl

@[simp]
private lemma qfSuccToBoundOne_imp {α : Type*} {m : ℕ} (φ₁ φ₂ : L.BoundedFormula α m) :
    qfSuccToBoundOne (φ₁ ⟹ φ₂) = (qfSuccToBoundOne φ₁) ⟹ (qfSuccToBoundOne φ₂) := rfl

private lemma isQF_qfSuccToBoundOne {α : Type*} {n : ℕ}
    {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) : (qfSuccToBoundOne ψ).IsQF := by
  suffices h : ∀ {m : ℕ} {θ : L.BoundedFormula α m}, θ.IsQF → (qfSuccToBoundOne θ).IsQF from h hψ
  intro m θ hθ
  induction hθ with
  | falsum => exact isQF_bot
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF

private lemma realize_qfSuccToBoundOne {M : Type*} [L.Structure M]
    {α : Type*} {m : ℕ} {θ : L.BoundedFormula α m} (hθ : θ.IsQF)
    (v : α → M) (y : M) (xs' : Fin (m - 1) → M) (ys : Fin m → M)
    (hy1 : ∀ i : Fin m, i.1 + 1 = m → ys i = y)
    (hy2 : ∀ (i : Fin m) (hi : i.1 + 1 ≠ m),
      ys i = xs' ⟨i.1, Nat.lt_pred_iff.mpr (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi)⟩) :
    (qfSuccToBoundOne θ).Realize (Sum.elim v xs') (fun _ ↦ y) ↔ θ.Realize v ys := by
  have hg : Sum.elim (Sum.elim v xs') (fun _ : Fin 1 ↦ y) ∘ qfSuccRelabel m = Sum.elim v ys := by
    ext (a | i)
    · rfl
    · dsimp only [Function.comp_apply, qfSuccRelabel, Sum.elim_inr]
      split_ifs with h
      · exact (hy1 i h).symm
      · exact (hy2 i h).symm
  induction hθ with
  | falsum => rfl
  | of_isAtomic hA =>
    cases hA <;>
      simp only [qfSuccToBoundOne_equal, qfSuccToBoundOne_rel, realize_bdEqual, realize_rel,
        Term.realize_relabel, hg]
  | imp _ _ ih₁ ih₂ =>
    simp only [qfSuccToBoundOne_imp, realize_imp]
    exact imp_congr ih₁ ih₂

private lemma realize_ex_qfSuccToBoundOne {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    (qfSuccToBoundOne ψ).ex.Realize (Sum.elim v xs) default ↔ ψ.ex.Realize v xs := by
  rw [BoundedFormula.realize_ex, BoundedFormula.realize_ex]
  refine exists_congr fun y ↦ ?_
  rw [show (Fin.snoc (default : Fin 0 → M) y : Fin 1 → M) = fun _ ↦ y from
    funext fun i ↦ by rw [Fin.eq_zero i]; rfl]
  refine realize_qfSuccToBoundOne hψ v y xs (Fin.snoc xs y) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · obtain rfl : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    simp
  · let j : Fin n := ⟨i.1, Nat.lt_pred_iff.mpr (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi)⟩
    conv_lhs => rw [show i = j.castSucc from Fin.ext rfl, Fin.snoc_castSucc]

private lemma hasQuantifierElimination_of_amalgamation {T : L.Theory}
    (hAmalg : ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N),
      ∃ (K : T.ModelType.{u, v, max u v}) (j : N ↪ₑ[L] K) (g : M ↪[L] K),
        ∀ x : S, g x.1 = j (f x)) :
    T.HasQuantifierElimination := by
  rw [eliminatesQuantifiers_iff_oneExistential]
  intro α n ψ hψ
  classical
  let s := ψ.freeVarFinset
  let e := s.equivFin
  let φ₀ : L.Formula (Fin (s.card + n)) :=
    Formula.relabel finSumFinEquiv (qfSuccToBoundOne (ψ.restrictFreeVar e)).ex
  have hφ₀_ex : φ₀.IsExistential :=
    (isQF_qfSuccToBoundOne (hψ.restrictFreeVar e)).isExistential.ex.relabel _
  have hex_Δ : ∃ δ ∈ ({δ | δ.IsQF} : Set L[[Fin (s.card + n)]].Sentence),
      (L.lhomWithConstants (Fin (s.card + n))).onTheory T ⊨ᵇ
        (Formula.equivSentence φ₀).iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := {δ | δ.IsQF}) IsQF.top isQF_bot
      (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) q
    have hqf_eq := Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp hpq
    let S₁ := Substructure.closure L (Set.range a₁)
    let f₁ : S₁ ↪[L] M₂ := (Substructure.subtype _).comp hqf_eq.closureRangeEquiv.toEmbedding
    obtain ⟨K, j, g, hcomm⟩ := hAmalg M₁ M₂ S₁ f₁
    have hcomp : (g : M₁ → K) ∘ a₁ = j ∘ a₂ := funext fun i ↦ by
      simpa [show f₁ ⟨a₁ i, Substructure.subset_closure (Set.mem_range_self i)⟩ = a₂ i from
        congrArg Subtype.val (hqf_eq.closureRangeEquiv_apply_range i)] using
        hcomm ⟨a₁ i, Substructure.subset_closure (Set.mem_range_self i)⟩
    exact Theory.CompleteType.formula_mem_typeOf.mpr ((j.map_formula φ₀ a₂).mp (hcomp ▸
      hφ₀_ex.realize_embedding g (Theory.CompleteType.formula_mem_typeOf.mp hσp)))
  obtain ⟨δ, hδ_qf, hmod⟩ := hex_Δ
  let χ₀ := BoundedFormula.unshiftFormula ((Formula.equivSentence.symm δ).relabel
    finSumFinEquiv.symm)
  have hiff₀ : φ₀ ⇔[T] Formula.equivSentence.symm δ := by
    rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
    exact (Theory.onTheory_models_iff_typesWith_eq _ δ).mp hmod
  let gFree : Fin s.card → α := fun k ↦ (e.symm k).1
  refine ⟨χ₀.mapFreeVar gFree, ((hδ_qf.equivSentence_symm.relabel _).unshiftFormula).mapFreeVar _,
    fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar,
    show χ₀.Realize (v ∘ gFree) xs ↔
      φ₀.Realize (Sum.elim (v ∘ gFree) xs ∘ finSumFinEquiv.symm) from by
      dsimp only [χ₀]
      rw [BoundedFormula.realize_unshiftFormula, Formula.realize_relabel,
        ← hiff₀.realize_iff (M := M) (v := Sum.elim (v ∘ gFree) xs ∘ finSumFinEquiv.symm)],
    Formula.realize_relabel,
    show (Sum.elim (v ∘ gFree) xs ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
      Sum.elim (v ∘ gFree) xs from funext fun x ↦ by simp,
    Formula.Realize, realize_ex_qfSuccToBoundOne (hψ.restrictFreeVar e),
    BoundedFormula.realize_ex, BoundedFormula.realize_ex]
  exact exists_congr fun y ↦ (BoundedFormula.realize_restrictFreeVar (M := M)
    (v := v ∘ gFree) (xs := Fin.snoc xs y) v (fun a ↦ by simp [gFree])).symm

/-- **Robinson's Substructure-Completeness Test** (including elementary-extension
amalgamation). -/
theorem robinson_substructureCompleteness_test (T : L.Theory) :
    List.TFAE
      [T.HasQuantifierElimination, T.IsSubstructureComplete,
       ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N)
         (k : ℕ) (φ : L.Formula (Fin k)) (x : Fin k → S),
         φ.Realize (S.subtype ∘ x) ↔ φ.Realize (f ∘ x),
       ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N),
         ∃ (K : T.ModelType.{u, v, max u v}) (j : N ↪ₑ[L] K) (g : M ↪[L] K),
           ∀ x : S, g x.1 = j (f x)] := by
  -- Step 1: QE implies substructure completeness.
  tfae_have 1 → 2 := fun hQE _ _ _ f ↦ hQE.isPartialElementaryMap f
  -- Step 2: Substructure completeness unpacks to partial elementarity on finite tuples.
  tfae_have 2 → 3 := fun hSC M N S f k φ x ↦ isPartialElementaryMap_iff.mp (hSC M N S f) k φ x
  -- Step 3: Partial elementarity yields amalgamation into an elementary extension.
  tfae_have 3 → 4 := fun hPart M N S f ↦ by
    classical
    obtain ⟨K, _, _, j, g, hcomm⟩ := exists_embedding_into_elementary_extension_of_existential_imp
        (L := L) S.subtype f fun ψ _ hM ↦ by
      let s := ψ.freeVarFinset
      let e := s.equivFin
      have h1 : (ψ.restrictFreeVar e).Realize (fun i ↦ S.subtype (e.symm i).1) default :=
        (BoundedFormula.realize_restrictFreeVar (M := M) (v' := (S.subtype : S → M))
          (fun _ ↦ by simp)).mpr hM
      exact (BoundedFormula.realize_restrictFreeVar (M := N) (v' := (f : S → N))
        (fun _ ↦ by simp)).mp
        ((hPart M N S f s.card (ψ.restrictFreeVar e) (fun i ↦ (e.symm i).1)).mp h1)
    exact ⟨@Theory.ModelType.of L T K _ ((j.theory_model_iff T).mp N.is_model) inferInstance,
      j, g, hcomm⟩
  -- Step 4: Amalgamation gives Stone-space QF separation and hence quantifier elimination.
  tfae_have 4 → 1 := hasQuantifierElimination_of_amalgamation
  tfae_finish

/-- Every theory admitting quantifier elimination is model-complete (`T.IsModelComplete`). -/
theorem hasQuantifierElimination_imp_isModelComplete {T : L.Theory}
    (hQE : T.HasQuantifierElimination) : T.IsModelComplete :=
  (Theory.hasQuantifierElimination_iff_isSubstructureComplete.mp hQE).isModelComplete

end RobinsonTests

/-! ### 3. Dense Linear Orders without Endpoints (`DLO`) -/

section DenseLinearOrders

open _root_.Cardinal

/-- `Language.order.dlo` is substructure-complete. -/
theorem dlo_isSubstructureComplete : Language.order.dlo.IsSubstructureComplete :=
  Theory.hasQuantifierElimination_iff_isSubstructureComplete.mp dlo.hasQuantifierElimination

/-- `Language.order.dlo` is complete (`Language.order.dlo.IsComplete`) via quantifier elimination
and the absence of nullary symbols. -/
theorem dlo_isComplete : Language.order.dlo.IsComplete :=
  isComplete_of_qe_of_no_nullary dlo.isSatisfiable dlo.hasQuantifierElimination

/-- **Main Theorem for `DLO`**: `Language.order.dlo` admits QE, substructure completeness,
model completeness, completeness, $\aleph_0$-categoricity, and decidability. -/
theorem dlo_eliminatesQuantifiers_complete :
    Language.order.dlo.HasQuantifierElimination ∧ Language.order.dlo.IsSubstructureComplete ∧
    Language.order.dlo.IsModelComplete ∧ Language.order.dlo.IsComplete ∧
    (ℵ₀ : Cardinal.{0}).Categorical Language.order.dlo ∧
    Nonempty (DecidablePred (fun φ : Language.order.Sentence ↦ Language.order.dlo ⊨ᵇ φ)) :=
  ⟨dlo.hasQuantifierElimination, dlo_isSubstructureComplete, dlo.isModelComplete, dlo_isComplete,
    FirstOrder.Language.aleph0_categorical_dlo, ⟨dlo.decidableModels⟩⟩

/-- Positive model example: `(ℚ, ≤)` models `Language.order.dlo`. -/
theorem rat_models_dlo :
    @Theory.Model Language.order ℚ (orderStructure ℚ) Language.order.dlo := @Rat.model_dlo_order

/-- Positive model example: `(ℝ, ≤)` models `Language.order.dlo`. -/
theorem real_models_dlo :
    @Theory.Model Language.order ℝ (orderStructure ℝ) Language.order.dlo := @Real.model_dlo_order

/-- Positive model example: `(ℚ, ≤)` and `(ℝ, ≤)` are elementarily equivalent in
`Language.order`. -/
theorem rat_elementarilyEquivalent_real_order :
    @ElementarilyEquivalent Language.order ℚ ℝ (orderStructure ℚ) (orderStructure ℝ) :=
  @PaperLib.FirstOrder.Language.elementarilyEquivalent_order_rat_real

/-- Negative counterexample: `(ℤ, ≤)` fails `Language.order.dlo`. -/
theorem int_not_models_dlo :
    ¬ @Theory.Model Language.order ℤ (orderStructure ℤ) Language.order.dlo := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro _
  obtain ⟨z, hz0, hz1⟩ :=
    (Language.order.denselyOrdered_of_dlo ℤ).dense (0 : ℤ) 1 zero_lt_one
  omega

/-- Negative counterexample: `(ℤ, ≤)` does not admit quantifier elimination in `Language.order`. -/
theorem int_not_hasQuantifierElimination_order :
    ¬ @Structure.HasQuantifierElimination Language.order ℤ (orderStructure ℤ) := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro hQE
  let succFormula : Language.order.BoundedFormula (Fin 2) 0 :=
    (Term.var (Sum.inl 0) : Language.order.Term (Fin 2 ⊕ Fin 0)).lt (Term.var (Sum.inl 1)) ⊓
      ∼(∃' ((Term.var (Sum.inl 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt (Term.var (Sum.inr 0)) ⊓
        (Term.var (Sum.inr 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt (Term.var (Sum.inl 1))))
  obtain ⟨ψ, hψ, hIff⟩ := hQE (Fin 2) 0 succFormula
  let emb : ℤ ↪[Language.order] ℤ := Language.order.embeddingOfOrderEmbedding
    (OrderEmbedding.ofStrictMono (fun z : ℤ ↦ 2 * z) fun a b hab ↦ by dsimp only; omega)
  let v₀ : Fin 2 → ℤ := ![0, 1]
  let v₁ : Fin 2 → ℤ := ![0, 2]
  have hcomp : (emb : ℤ → ℤ) ∘ v₀ = v₁ := by
    ext i
    fin_cases i <;> rfl
  have hQF_eq : ψ.Realize v₀ default ↔ ψ.Realize v₁ default := by
    have h := hψ.realize_embedding (M := ℤ) (N := ℤ) emb (v := v₀) (xs := default)
    rw [hcomp, Subsingleton.elim (emb ∘ (default : Fin 0 → ℤ)) default] at h
    exact h.symm
  have h01 : succFormula.Realize v₀ default := by
    simp only [succFormula, realize_inf, realize_not, realize_ex, Term.realize_lt,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, v₀]
    exact ⟨zero_lt_one, fun ⟨z, hz0, hz1⟩ ↦ by omega⟩
  have h02 : ¬ succFormula.Realize v₁ default := by
    simp only [succFormula, realize_inf, realize_not, realize_ex, Term.realize_lt,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, v₁]
    exact fun ⟨_, hno⟩ ↦ hno ⟨1, zero_lt_one, one_lt_two⟩
  exact h02 ((hIff v₁ default).mpr (hQF_eq.mp ((hIff v₀ default).mp h01)))

end DenseLinearOrders

/-! ### 4. Computable QE and Decidability for Divisible Torsion-Free Abelian Groups (`DAG`) -/

section DivisibleAbelianGroups

open TauCeti

private lemma isQF_listInf_map {L : Language} {α β : Type*} {n : ℕ} (l : List β)
    (f : β → L.BoundedFormula α n) (hf : ∀ x, (f x).IsQF) : (listInf (l.map f)).IsQF :=
  IsQF.listInf fun _ h ↦ let ⟨x, _, hx⟩ := List.mem_map.mp h; hx ▸ hf x

/-- Classification of a conjunction of `Language.group`-literals over `α ⊕ Fin (n + 1)` with
respect to `y = Fin.last n` (`posEqs` `y ^ m = s`, `posNeqs` `y ^ k ≠ u`, and `xFree`). -/
@[ext]
structure DAGClausePartition (α : Type w) (n : ℕ) where
  /-- Positive-exponent equalities `(m, s)` encoding `y ^ m = s` with `m > 0`. -/
  posEqs : List (ℕ × Language.group.Term (α ⊕ Fin n))
  /-- Positive-exponent disequalities `(k, u)` encoding `y ^ k ≠ u` with `k > 0`. -/
  posNeqs : List (ℕ × Language.group.Term (α ⊕ Fin n))
  /-- Subclauses independent of the eliminated variable `y`. -/
  xFree : List (Language.group.BoundedFormula α n)

/-- Canonical empty `DAGClausePartition`. -/
instance instInhabitedDAGClausePartition {α : Type w} {n : ℕ} :
    Inhabited (DAGClausePartition α n) :=
  ⟨⟨[], [], []⟩⟩

/-- Classifies a `Language.group`-formula over `α ⊕ Fin (n + 1)` into a
`DAGClausePartition α n` using `Language.group.normalizeAtom`. -/
@[expose]
def classifyDAGLiteral {α : Type w} {n : ℕ} (δ : Language.group.BoundedFormula α (n + 1))
    (p : DAGClausePartition α n) : DAGClausePartition α n :=
  match δ with
  | .equal t₁ t₂ =>
    let q := Language.group.normalizeAtom t₁ t₂
    if q.1 = 0 then { p with xFree := ((1 : Language.group.Term (α ⊕ Fin n)) =' q.2) :: p.xFree }
    else { p with posEqs := q :: p.posEqs }
  | .imp φ₁ .falsum =>
    match φ₁ with
    | .equal t₁ t₂ =>
      let q := Language.group.normalizeAtom t₁ t₂
      if q.1 = 0 then
        { p with xFree := (∼((1 : Language.group.Term (α ⊕ Fin n)) =' q.2)) :: p.xFree }
      else { p with posNeqs := q :: p.posNeqs }
    | _ => p
  | _ => p

/-- `classifyDAGLiteral` fixes `BoundedFormula.falsum`. -/
@[simp, grind =]
theorem classifyDAGLiteral_falsum {α : Type w} {n : ℕ} (p : DAGClausePartition α n) :
    classifyDAGLiteral (BoundedFormula.falsum : Language.group.BoundedFormula α (n + 1)) p = p :=
  rfl

/-- `classifyDAGLiteral` fixes `⊥`. -/
@[simp, grind =]
theorem classifyDAGLiteral_bot {α : Type w} {n : ℕ} (p : DAGClausePartition α n) :
    classifyDAGLiteral (⊥ : Language.group.BoundedFormula α (n + 1)) p = p := rfl

/-- `classifyDAGLiteral` classifies positive equality atoms `t₁ =' t₂`. -/
@[simp, grind =]
theorem classifyDAGLiteral_bdEqual {α : Type w} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin (n + 1))) (p : DAGClausePartition α n) :
    classifyDAGLiteral (t₁ =' t₂) p =
      let q := Language.group.normalizeAtom t₁ t₂
      if q.1 = 0 then
        { p with xFree := ((1 : Language.group.Term (α ⊕ Fin n)) =' q.2) :: p.xFree }
      else { p with posEqs := q :: p.posEqs } := rfl

/-- `classifyDAGLiteral` classifies negated equality atoms `∼(t₁ =' t₂)`. -/
@[simp, grind =]
theorem classifyDAGLiteral_not_bdEqual {α : Type w} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin (n + 1))) (p : DAGClausePartition α n) :
    classifyDAGLiteral (∼(t₁ =' t₂)) p =
      let q := Language.group.normalizeAtom t₁ t₂
      if q.1 = 0 then
        { p with xFree := (∼((1 : Language.group.Term (α ⊕ Fin n)) =' q.2)) :: p.xFree }
      else { p with posNeqs := q :: p.posNeqs } := rfl

/-- `classifyDAGLiteral` leaves vacuous relation formulas unchanged. -/
@[simp, grind =]
theorem classifyDAGLiteral_rel {α : Type w} {n l : ℕ} (r : Language.group.Relations l)
    (ts : Fin l → Language.group.Term (α ⊕ Fin (n + 1))) (p : DAGClausePartition α n) :
    classifyDAGLiteral (r.boundedFormula ts) p = p := nomatch r

/-- `classifyDAGLiteral` leaves universally quantified formulas unchanged. -/
@[simp, grind =]
theorem classifyDAGLiteral_all {α : Type w} {n : ℕ} (φ : Language.group.BoundedFormula α (n + 2))
    (p : DAGClausePartition α n) :
    classifyDAGLiteral φ.all p = p := rfl

/-- Partitions a list of `Language.group`-literals into a `DAGClausePartition α n`. -/
@[expose]
def partitionDAGClause {α : Type w} {n : ℕ}
    (l : List (Language.group.BoundedFormula α (n + 1))) : DAGClausePartition α n :=
  l.foldr classifyDAGLiteral ⟨[], [], []⟩

/-- `partitionDAGClause` on the empty list. -/
@[simp, grind =]
theorem partitionDAGClause_nil {α : Type w} {n : ℕ} :
    partitionDAGClause ([] : List (Language.group.BoundedFormula α (n + 1))) = ⟨[], [], []⟩ := rfl

/-- `partitionDAGClause` on `δ :: l`. -/
@[simp, grind =]
theorem partitionDAGClause_cons {α : Type w} {n : ℕ}
    (δ : Language.group.BoundedFormula α (n + 1))
    (l : List (Language.group.BoundedFormula α (n + 1))) :
    partitionDAGClause (δ :: l) = classifyDAGLiteral δ (partitionDAGClause l) := rfl

private lemma partitionDAGClause_spec {α : Type w} {n : ℕ}
    (l : List (Language.group.BoundedFormula α (n + 1))) :
    (∀ φ ∈ (partitionDAGClause l).xFree, φ.IsQF) ∧
      (∀ q ∈ (partitionDAGClause l).posEqs, 0 < q.1) ∧
      (∀ q ∈ (partitionDAGClause l).posNeqs, 0 < q.1) := by
  induction l with
  | nil => simp
  | cons δ l ih =>
    rcases ih with ⟨hqf, h1, h2⟩
    cases δ with
    | falsum | all _ => exact ⟨hqf, h1, h2⟩
    | rel r _ => exact nomatch r
    | equal t₁ t₂ =>
      rw [partitionDAGClause_cons]
      dsimp only [classifyDAGLiteral]
      split_ifs with h
      · exact ⟨List.forall_mem_cons.mpr ⟨(IsAtomic.equal _ _).isQF, hqf⟩, h1, h2⟩
      · exact ⟨hqf, List.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero h, h1⟩, h2⟩
    | imp φ₁ φ₂ =>
      cases φ₂ with
      | rel r _ => exact nomatch r
      | equal _ _ | imp _ _ | all _ => exact ⟨hqf, h1, h2⟩
      | falsum =>
        cases φ₁ with
        | rel r _ => exact nomatch r
        | falsum | imp _ _ | all _ => exact ⟨hqf, h1, h2⟩
        | equal t₁ t₂ =>
          rw [partitionDAGClause_cons]
          dsimp only [classifyDAGLiteral]
          split_ifs with h
          · exact ⟨List.forall_mem_cons.mpr ⟨(IsAtomic.equal _ _).isQF.not, hqf⟩, h1, h2⟩
          · exact ⟨hqf, h1, List.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero h, h2⟩⟩

/-- Quantifier-free root-substitution and torsion-free avoidance elimination formula for a
classified `DAGClausePartition α n`. -/
@[expose]
def dagElimPartition {α : Type w} {n : ℕ} (p : DAGClausePartition α n) :
    Language.group.BoundedFormula α n :=
  (match p.posEqs with
  | [] => ⊤
  | (m₀, s₀) :: rest =>
    listInf (rest.map fun q ↦ (s₀ ^ q.1) =' (q.2 ^ m₀)) ⊓
      listInf (p.posNeqs.map fun q ↦ ∼((s₀ ^ q.1) =' (q.2 ^ m₀)))) ⊓
    listInf p.xFree

/-- Evaluation of `dagElimPartition` when `posEqs = []`. -/
@[simp, grind =]
theorem dagElimPartition_mk_nil {α : Type w} {n : ℕ}
    (posNeqs : List (ℕ × Language.group.Term (α ⊕ Fin n)))
    (xFree : List (Language.group.BoundedFormula α n)) :
    dagElimPartition ⟨[], posNeqs, xFree⟩ = ⊤ ⊓ listInf xFree := rfl

/-- Evaluation of `dagElimPartition` with leading positive-exponent equation `(m₀, s₀)`. -/
@[simp, grind =]
theorem dagElimPartition_mk_cons {α : Type w} {n : ℕ}
    (m₀ : ℕ) (s₀ : Language.group.Term (α ⊕ Fin n))
    (rest posNeqs : List (ℕ × Language.group.Term (α ⊕ Fin n)))
    (xFree : List (Language.group.BoundedFormula α n)) :
    dagElimPartition ⟨(m₀, s₀) :: rest, posNeqs, xFree⟩ =
      (listInf (rest.map fun q ↦ (s₀ ^ q.1) =' (q.2 ^ m₀)) ⊓
        listInf (posNeqs.map fun q ↦ ∼((s₀ ^ q.1) =' (q.2 ^ m₀)))) ⊓
        listInf xFree := rfl

/-- Quantifier-free elimination formula for a finite conjunction of `Language.group`-literals
over `α ⊕ Fin (n + 1)` with respect to the last variable. -/
@[expose]
def dagElimClause {α : Type w} {n : ℕ} (l : List (Language.group.BoundedFormula α (n + 1))) :
    Language.group.BoundedFormula α n := dagElimPartition (partitionDAGClause l)

/-- `dagElimClause` on the empty literal list evaluates to `⊤ ⊓ ⊤`. -/
@[simp, grind =]
theorem dagElimClause_nil {α : Type w} {n : ℕ} :
    dagElimClause ([] : List (Language.group.BoundedFormula α (n + 1))) = ⊤ ⊓ ⊤ := rfl

private lemma isQF_dagElimPow_match {α : Type w} {n : ℕ} (p : DAGClausePartition α n) :
    (match p.posEqs with
    | [] => (⊤ : Language.group.BoundedFormula α n)
    | (m₀, s₀) :: rest =>
      listInf (rest.map fun q : ℕ × Language.group.Term (α ⊕ Fin n) ↦
        (s₀ ^ q.1) =' (q.2 ^ m₀)) ⊓
        listInf (p.posNeqs.map fun q : ℕ × Language.group.Term (α ⊕ Fin n) ↦
          ∼((s₀ ^ q.1) =' (q.2 ^ m₀)))).IsQF := by
  rcases p.posEqs with _ | ⟨⟨_, _⟩, _⟩
  · exact IsQF.top
  · exact (isQF_listInf_map _ _ fun _ ↦ (IsAtomic.equal _ _).isQF).inf
      (isQF_listInf_map _ _ fun _ ↦ (IsAtomic.equal _ _).isQF.not)

/-- `dagElimPartition p` is quantifier-free whenever all `p.xFree` formulas are. -/
theorem isQF_dagElimPartition {α : Type w} {n : ℕ} (p : DAGClausePartition α n)
    (hx : ∀ φ ∈ p.xFree, φ.IsQF) : (dagElimPartition p).IsQF :=
  (isQF_dagElimPow_match p).inf (IsQF.listInf hx)

/-- `dagElimClause l` is quantifier-free for every literal list `l`. -/
theorem isQF_dagElimClause {α : Type w} {n : ℕ}
    (l : List (Language.group.BoundedFormula α (n + 1))) : (dagElimClause l).IsQF :=
  isQF_dagElimPartition (partitionDAGClause l) (partitionDAGClause_spec l).1

section CommGroupDAG

/-- Local group-language structure induced by `CommGroup` inside `CommGroupDAG`. -/
local instance instGroupStructureOfCommGroupDAG {G : Type*} [CommGroup G] :
    Language.group.Structure G := TauCeti.Group.structureOfGroup G

private def dagPowAt {G : Type*} [CommGroup G] {α : Type w} {n : ℕ}
    (p : DAGClausePartition α n) (v : α → G) (xs : Fin n → G) (y : G) : Prop :=
  (∀ q ∈ p.posEqs, y ^ q.1 = q.2.realize (Sum.elim v xs)) ∧
    (∀ q ∈ p.posNeqs, y ^ q.1 ≠ q.2.realize (Sum.elim v xs))

private lemma realize_partitionDAGClause {G : Type*} [CommGroup G] {α : Type w} {n : ℕ}
    {l : List (Language.group.BoundedFormula α (n + 1))} (hl : ∀ δ ∈ l, δ.IsLiteral)
    (v : α → G) (xs : Fin n → G) (y : G) :
    (dagPowAt (partitionDAGClause l) v xs y ∧ (listInf (partitionDAGClause l).xFree).Realize v xs) ↔
      (listInf l).Realize v (Fin.snoc xs y) := by
  induction l with
  | nil => simp [dagPowAt]
  | cons δ l ih =>
    have ih' := ih fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ)
    rw [partitionDAGClause_cons, listInf_cons, realize_inf, ← ih']
    rcases hl δ List.mem_cons_self with hA | ⟨φ, hA, rfl⟩ <;> cases hA with
    | rel r _ => exact nomatch r
    | equal t₁ t₂ =>
      try rw [classifyDAGLiteral_bdEqual, realize_bdEqual, Language.group.realize_normalizeAtom]
      try rw [classifyDAGLiteral_not_bdEqual, realize_not, realize_bdEqual,
        Language.group.realize_normalizeAtom]
      dsimp only
      by_cases hm : (Language.group.normalizeAtom t₁ t₂).1 = 0 <;>
        simp only [hm, ↓reduceIte, pow_zero, listInf_cons, realize_inf, realize_not,
          realize_bdEqual, TauCeti.Group.realize_one, dagPowAt, List.mem_cons,
          forall_eq_or_imp] <;> tauto

private lemma exists_dagPowAt_iff {G : Type*} [CommGroup G] [IsMulTorsionFree G] [Infinite G]
    (hdiv : ∀ m > 0, ∀ x : G, ∃ y : G, y ^ m = x) {α : Type w} {n : ℕ} (p : DAGClausePartition α n)
    (hpEq : ∀ q ∈ p.posEqs, 0 < q.1) (hpNeq : ∀ q ∈ p.posNeqs, 0 < q.1)
    (v : α → G) (xs : Fin n → G) :
    (∃ y : G, dagPowAt p v xs y) ↔
      (match p.posEqs with
      | [] => (⊤ : Language.group.BoundedFormula α n)
      | (m₀, s₀) :: rest =>
        listInf (rest.map fun q : ℕ × Language.group.Term (α ⊕ Fin n) ↦
          (s₀ ^ q.1) =' (q.2 ^ m₀)) ⊓
          listInf (p.posNeqs.map fun q : ℕ × Language.group.Term (α ⊕ Fin n) ↦
            ∼((s₀ ^ q.1) =' (q.2 ^ m₀)))).Realize v xs := by
  cases hpos : p.posEqs with
  | nil =>
    -- Step 1: When no positive equations appear, avoid the finite set of disequation roots in `G`.
    simp only [dagPowAt, hpos, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
      realize_top, iff_true]
    have hfin : (⋃ q ∈ p.posNeqs, {y : G | y ^ q.1 = q.2.realize (Sum.elim v xs)}).Finite :=
      (List.finite_toSet p.posNeqs).biUnion fun q hq ↦ Set.Subsingleton.finite fun y₁ hy₁ y₂ hy₂ ↦
        eq_of_pow_eq_pow_of_commute (hpNeq q hq).ne' (Commute.all y₁ y₂) (hy₁.trans hy₂.symm)
    obtain ⟨y, -, hy⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    exact ⟨y, fun q hq heq ↦ hy (Set.mem_iUnion₂.mpr ⟨q, hq, heq⟩)⟩
  | cons q₀ rest =>
    -- Step 2: Eliminate `y` against the unique `m₀`-th root `y₀` of `s₀`.
    rcases q₀ with ⟨m₀, s₀⟩
    have hm₀ : 0 < m₀ := hpEq (m₀, s₀) (hpos ▸ List.mem_cons_self)
    obtain ⟨y₀, hy₀⟩ := hdiv m₀ hm₀ (s₀.realize (Sum.elim v xs))
    have hcross (m : ℕ) (s : Language.group.Term (α ⊕ Fin n)) :
        s₀.realize (Sum.elim v xs) ^ m = s.realize (Sum.elim v xs) ^ m₀ ↔
          y₀ ^ m = s.realize (Sum.elim v xs) := by
      rw [← hy₀, ← pow_mul, mul_comm m₀ m, pow_mul]
      exact ⟨fun h ↦ eq_of_pow_eq_pow_of_commute hm₀.ne' (Commute.all _ _) h, congrArg (· ^ m₀)⟩
    simp only [dagPowAt, hpos, List.mem_cons, forall_eq_or_imp, realize_inf, realize_listInf,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, realize_bdEqual,
      realize_not, Language.group.realize_npow]
    refine ⟨fun ⟨y, ⟨hy_eq, hy_rest⟩, hy_neq⟩ ↦ ?_,
      fun ⟨hrest, hneq⟩ ↦ ⟨y₀, ⟨hy₀, fun q hq ↦ (hcross q.1 q.2).mp (hrest q hq)⟩,
        fun q hq ↦ (not_congr (hcross q.1 q.2)).mp (hneq q hq)⟩⟩
    obtain rfl : y = y₀ :=
      eq_of_pow_eq_pow_of_commute hm₀.ne' (Commute.all y y₀) (hy_eq.trans hy₀.symm)
    exact ⟨fun q hq ↦ (hcross q.1 q.2).mpr (hy_rest q hq),
      fun q hq ↦ (not_congr (hcross q.1 q.2)).mpr (hy_neq q hq)⟩

end CommGroupDAG

/-- Equivalence of `(listInf l).ex` and `dagElimClause l` over `torsionFreeDivisibleGroup`. -/
theorem ex_listInf_iff_dagElimClause {α : Type w} {n : ℕ}
    {l : List (Language.group.BoundedFormula α (n + 1))} (hl : ∀ δ ∈ l, δ.IsLiteral) :
    (listInf l).ex ⇔[Theory.torsionFreeDivisibleGroup] dagElimClause l := by
  intro G v xs
  let cG : CommGroup G := Language.group.commGroupOfModelCommGroup G
  have htf := Language.group.isMulTorsionFree_of_model_torsionFreeDivisibleGroup G
  have hinf := Language.group.infinite_of_model_torsionFreeDivisibleGroup G
  have hdiv m (hm : 0 < m) (x : G) :=
    Language.group.exists_pow_eq_of_model_torsionFreeDivisibleGroup G hm x
  have hS := Language.group.structureOfGroup_commGroupOfModelCommGroup G
  have heq (φ : Language.group.BoundedFormula α n) :
      @BoundedFormula.Realize Language.group G inferInstance α n φ v xs ↔
        @BoundedFormula.Realize Language.group G
          (@TauCeti.Group.structureOfGroup G cG.toOne cG.toInv cG.toMul) α n φ v xs := by
    rw [← hS]
  rw [BoundedFormula.realize_iff, heq, heq]
  let _ : Language.group.Structure G := @TauCeti.Group.structureOfGroup G cG.toOne cG.toInv cG.toMul
  dsimp only [dagElimClause, dagElimPartition]
  rw [BoundedFormula.realize_ex, realize_inf,
    ← @exists_dagPowAt_iff G cG htf hinf hdiv α n (partitionDAGClause l)
      (partitionDAGClause_spec l).2.1 (partitionDAGClause_spec l).2.2 v xs]
  simp_rw [← @realize_partitionDAGClause G cG α n l hl v xs]
  exact exists_and_right

/-- Auxiliary structural evaluator for `Language.group`-formulas with `Empty` free variables
over `Multiplicative PUnit.{1}`. -/
@[expose]
def evalGroupQFAux : ∀ {n : ℕ}, Language.group.BoundedFormula Empty n → Bool
  | _, .falsum => false
  | _, .equal _ _ => true
  | _, .rel _ _ => false
  | _, .imp φ₁ φ₂ => !(evalGroupQFAux φ₁) || evalGroupQFAux φ₂
  | _, .all _ => false

/-- `evalGroupQFAux` sends `BoundedFormula.falsum` to `false`. -/
@[simp, grind =]
theorem evalGroupQFAux_falsum {n : ℕ} :
    evalGroupQFAux (BoundedFormula.falsum : Language.group.BoundedFormula Empty n) = false := rfl

/-- `evalGroupQFAux` sends `⊥` to `false`. -/
@[simp, grind =]
theorem evalGroupQFAux_bot {n : ℕ} :
    evalGroupQFAux (⊥ : Language.group.BoundedFormula Empty n) = false := rfl

/-- `evalGroupQFAux` sends `t₁ =' t₂` to `true`. -/
@[simp, grind =]
theorem evalGroupQFAux_equal {n : ℕ} (t₁ t₂ : Language.group.Term (Empty ⊕ Fin n)) :
    evalGroupQFAux (t₁ =' t₂) = true := rfl

/-- `evalGroupQFAux` sends vacuous relation atoms to `false`. -/
@[simp, grind =]
theorem evalGroupQFAux_rel {n l : ℕ} (r : Language.group.Relations l)
    (ts : Fin l → Language.group.Term (Empty ⊕ Fin n)) :
    evalGroupQFAux (r.boundedFormula ts) = false := rfl

/-- `evalGroupQFAux` distributes truth-functionally over `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem evalGroupQFAux_imp {n : ℕ} (φ₁ φ₂ : Language.group.BoundedFormula Empty n) :
    evalGroupQFAux (φ₁ ⟹ φ₂) = (!(evalGroupQFAux φ₁) || evalGroupQFAux φ₂) := rfl

/-- `evalGroupQFAux` sends `φ.all` to `false`. -/
@[simp, grind =]
theorem evalGroupQFAux_all {n : ℕ} (φ : Language.group.BoundedFormula Empty (n + 1)) :
    evalGroupQFAux φ.all = false := rfl

/-- Computable evaluator for QF `Language.group`-sentences over `Multiplicative PUnit.{1}`. -/
@[expose]
def evalGroupQFSentenceOnUnit (φ : Language.group.Sentence) : Bool := evalGroupQFAux φ

/-- `evalGroupQFSentenceOnUnit` sends `BoundedFormula.falsum` to `false`. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_falsum :
    evalGroupQFSentenceOnUnit (BoundedFormula.falsum : Language.group.Sentence) = false := rfl

/-- `evalGroupQFSentenceOnUnit` sends `⊥` to `false`. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_bot :
    evalGroupQFSentenceOnUnit (⊥ : Language.group.Sentence) = false := rfl

/-- `evalGroupQFSentenceOnUnit` sends any closed atomic equality `t₁ =' t₂` to `true`. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_equal (t₁ t₂ : Language.group.Term (Empty ⊕ Fin 0)) :
    evalGroupQFSentenceOnUnit (t₁ =' t₂) = true := rfl

/-- `evalGroupQFSentenceOnUnit` evaluates vacuous closed relation atoms. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_rel {l : ℕ} (r : Language.group.Relations l)
    (ts : Fin l → Language.group.Term (Empty ⊕ Fin 0)) :
    evalGroupQFSentenceOnUnit (r.boundedFormula ts) = false := rfl

/-- `evalGroupQFSentenceOnUnit` distributes truth-functionally over `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_imp (φ₁ φ₂ : Language.group.Sentence) :
    evalGroupQFSentenceOnUnit (φ₁ ⟹ φ₂) =
      (!(evalGroupQFSentenceOnUnit φ₁) || evalGroupQFSentenceOnUnit φ₂) := rfl

/-- `evalGroupQFSentenceOnUnit` commutes with negation `∼φ`. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_not (φ : Language.group.Sentence) :
    evalGroupQFSentenceOnUnit (∼φ) = !(evalGroupQFSentenceOnUnit φ) := by
  change evalGroupQFSentenceOnUnit (φ ⟹ ⊥) = _
  simp only [evalGroupQFSentenceOnUnit_imp, evalGroupQFSentenceOnUnit_bot, Bool.or_false]

/-- `evalGroupQFSentenceOnUnit` assigns `false` to universally quantified sentences. -/
@[simp, grind =]
theorem evalGroupQFSentenceOnUnit_all (φ : Language.group.BoundedFormula Empty 1) :
    evalGroupQFSentenceOnUnit φ.all = false := rfl

/-- Every QF sentence in `Language.group` evaluates to truth in `Multiplicative PUnit.{1}`. -/
theorem realize_unit_iff_evalGroupQFSentenceOnUnit {ψ : Language.group.Sentence} (hψ : ψ.IsQF) :
    @Sentence.Realize Language.group (Multiplicative PUnit.{1})
      (TauCeti.Group.structureOfGroup (Multiplicative PUnit.{1})) ψ ↔
      evalGroupQFSentenceOnUnit ψ = true := by
  let _ : Language.group.Structure (Multiplicative PUnit.{1}) :=
    TauCeti.Group.structureOfGroup (Multiplicative PUnit.{1})
  induction hψ with
  | falsum => simp [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic hA =>
    cases hA with
    | rel r _ => exact nomatch r
    | equal _ _ =>
      simp only [Sentence.Realize, Formula.Realize, realize_bdEqual,
        evalGroupQFSentenceOnUnit_equal, iff_true]
      exact Subsingleton.elim _ _
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [Sentence.Realize, Formula.Realize] at ih₁ ih₂ ⊢
    rw [realize_imp, evalGroupQFSentenceOnUnit_imp]
    exact (imp_congr ih₁ ih₂).trans
      (by cases evalGroupQFSentenceOnUnit φ₁ <;> cases evalGroupQFSentenceOnUnit φ₂ <;> decide)

/-- Bundled computable quantifier-elimination and sentence-decision procedure for
`Theory.torsionFreeDivisibleGroup`. -/
@[expose]
def dagEffectiveQE : Theory.torsionFreeDivisibleGroup.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx (elimExFromLiteralClause.{0, 0, 0} dagElimClause.{0})
    (fun t₁ t₂ ↦ evalGroupQFSentenceOnUnit ((t₁.relabel Sum.inl) =' (t₂.relabel Sum.inl)))
    (fun r _ ↦ nomatch r)

/-- Single-existential eliminator of `dagEffectiveQE`. -/
@[simp, grind =]
theorem dagEffectiveQE_elimEx {α : Type} {n : ℕ}
    (ψ : Language.group.BoundedFormula α (n + 1)) :
    dagEffectiveQE.elimEx ψ = elimExFromLiteralClause dagElimClause ψ := rfl

/-- Closed term equality decision in `dagEffectiveQE` evaluates to `true`. -/
@[simp, grind =]
theorem dagEffectiveQE_decideEq (t₁ t₂ : Language.group.Term Empty) :
    dagEffectiveQE.decideEq t₁ t₂ = true := rfl

/-- Closed relation decision in `dagEffectiveQE` is vacuous (`Language.group` has no relations). -/
@[simp, grind =]
theorem dagEffectiveQE_decideRel {l : ℕ} (r : Language.group.Relations l)
    (ts : Fin l → Language.group.Term Empty) :
    dagEffectiveQE.decideRel r ts = false := nomatch r

/-- Soundness of `dagEffectiveQE` over `Theory.torsionFreeDivisibleGroup`. -/
theorem isSound_dagEffectiveQE : dagEffectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx _
    (fun {_ _} _ _ ↦ isQF_elimExFromLiteralClause dagElimClause isQF_dagElimClause _)
    (fun {_ _} _ hψ ↦ iff_elimExFromLiteralClause dagElimClause
      (fun _ hl ↦ ex_listInf_iff_dagElimClause hl) hψ) _ _ ?_ (fun r _ _ ↦ nomatch r)
  intro t₁ t₂ G
  let _ : CommGroup G := Language.group.commGroupOfModelCommGroup G
  have htriv (t : Language.group.Term Empty) :
      @Term.realize Language.group G (TauCeti.Group.structureOfGroup G) Empty default t = 1 := by
    let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
    induction t with
    | var e => exact Empty.elim e
    | func f ts ih => cases f <;> simp [Term.realize, ih]
  have hS := Language.group.structureOfGroup_commGroupOfModelCommGroup G
  simp [show t₁.realize (default : Empty → G) = 1 from hS ▸ htriv t₁,
    show t₂.realize (default : Empty → G) = 1 from hS ▸ htriv t₂]

/-- Computable quantifier-elimination procedure for `Theory.torsionFreeDivisibleGroup`. -/
@[expose]
def dagElimFormula {α : Type w} {n : ℕ} (φ : Language.group.BoundedFormula α n) :
    Language.group.BoundedFormula α n := elimFormulaFromLiteralClause dagElimClause φ

/-- `dagElimFormula` fixes `BoundedFormula.falsum`. -/
@[simp, grind =]
theorem dagElimFormula_falsum {α : Type w} {n : ℕ} :
    dagElimFormula (BoundedFormula.falsum : Language.group.BoundedFormula α n) = ⊥ := rfl

/-- `dagElimFormula` fixes `⊥`. -/
@[simp, grind =]
theorem dagElimFormula_bot {α : Type w} {n : ℕ} :
    dagElimFormula (⊥ : Language.group.BoundedFormula α n) = ⊥ := rfl

/-- `dagElimFormula` fixes atomic equalities `t₁ =' t₂`. -/
@[simp, grind =]
theorem dagElimFormula_equal {α : Type w} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin n)) :
    dagElimFormula (t₁ =' t₂) = (t₁ =' t₂) := rfl

/-- `dagElimFormula` fixes vacuous relation formulas. -/
@[simp, grind =]
theorem dagElimFormula_rel {α : Type w} {n l : ℕ} (r : Language.group.Relations l)
    (ts : Fin l → Language.group.Term (α ⊕ Fin n)) :
    dagElimFormula (r.boundedFormula ts) = r.boundedFormula ts := rfl

/-- `dagElimFormula` distributes over implication `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem dagElimFormula_imp {α : Type w} {n : ℕ}
    (φ₁ φ₂ : Language.group.BoundedFormula α n) :
    dagElimFormula (φ₁ ⟹ φ₂) = dagElimFormula φ₁ ⟹ dagElimFormula φ₂ := rfl

/-- `dagElimFormula` eliminates universal quantifiers via single-existential elimination. -/
@[simp, grind =]
theorem dagElimFormula_all {α : Type w} {n : ℕ} (φ : Language.group.BoundedFormula α (n + 1)) :
    dagElimFormula φ.all = ∼(elimExFromLiteralClause dagElimClause (∼(dagElimFormula φ))) := rfl

/-- `dagElimFormula φ` is quantifier-free for every group formula `φ`. -/
theorem isQF_dagElimFormula {α : Type w} {n : ℕ} (φ : Language.group.BoundedFormula α n) :
    (dagElimFormula φ).IsQF :=
  isQF_elimFormulaFromLiteralClause dagElimClause isQF_dagElimClause φ

/-- `dagElimFormula φ` is equivalent to `φ` modulo `Theory.torsionFreeDivisibleGroup`. -/
theorem iff_dagElimFormula {α : Type w} {n : ℕ} (φ : Language.group.BoundedFormula α n) :
    φ ⇔[Theory.torsionFreeDivisibleGroup] dagElimFormula φ :=
  iff_elimFormulaFromLiteralClause dagElimClause isQF_dagElimClause
    (fun _ hl ↦ ex_listInf_iff_dagElimClause hl) φ

/-- Computable decision procedure for sentences in `Theory.torsionFreeDivisibleGroup`. -/
@[expose]
def dagDecideSentence (φ : Language.group.Sentence) : Bool := dagEffectiveQE.decideSentence φ

/-- `dagDecideSentence` evaluates `⊥` to `false`. -/
@[simp, grind =]
theorem dagDecideSentence_bot :
    dagDecideSentence (⊥ : Language.group.Sentence) = false := rfl

/-- `dagDecideSentence` evaluates closed equalities `t₁ =' t₂` to `true`. -/
@[simp, grind =]
theorem dagDecideSentence_equal (t₁ t₂ : Language.group.Term (Empty ⊕ Fin 0)) :
    dagDecideSentence (t₁ =' t₂) = true := rfl

/-- Agreement between `dagDecideSentence` and `evalGroupQFSentenceOnUnit ∘ dagElimFormula`. -/
theorem dagDecideSentence_eq_evalGroupQFSentenceOnUnit (φ : Language.group.Sentence) :
    dagDecideSentence φ = evalGroupQFSentenceOnUnit (dagElimFormula φ) := by
  have helim : ∀ {α : Type} {n : ℕ} (θ : Language.group.BoundedFormula α n),
      dagEffectiveQE.elimFormula θ = dagElimFormula θ := by
    intro α n θ
    induction θ with
    | falsum => rfl
    | equal _ _ => rfl
    | rel r _ => exact nomatch r
    | imp φ₁ φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | all ψ ih => simp [ih]
  have heval : ∀ {ψ : Language.group.Sentence}, ψ.IsQF →
      dagEffectiveQE.evalQFSentence ψ = evalGroupQFSentenceOnUnit ψ := by
    intro ψ hψ
    induction hψ with
    | falsum => rfl
    | of_isAtomic hA =>
      cases hA with
      | equal _ _ => simp
      | rel r _ => exact nomatch r
    | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  exact (heval (dagEffectiveQE.isQF_elimFormula isSound_dagEffectiveQE φ)).trans
    (congrArg evalGroupQFSentenceOnUnit (helim φ))

/-- `dagDecideSentence` commutes with negation `∼φ`. -/
@[simp, grind =]
theorem dagDecideSentence_not (φ : Language.group.Sentence) :
    dagDecideSentence (∼φ) = !(dagDecideSentence φ) := by
  rw [dagDecideSentence_eq_evalGroupQFSentenceOnUnit,
    dagDecideSentence_eq_evalGroupQFSentenceOnUnit]
  change evalGroupQFSentenceOnUnit (dagElimFormula (φ ⟹ ⊥)) = _
  rw [dagElimFormula_imp, dagElimFormula_bot]
  exact evalGroupQFSentenceOnUnit_not (dagElimFormula φ)

/-- Soundness of `dagDecideSentence`: `DAG ⊨ᵇ φ` iff `dagDecideSentence φ = true`. -/
theorem models_dag_iff_dagDecideSentence (φ : Language.group.Sentence) :
    Theory.torsionFreeDivisibleGroup ⊨ᵇ φ ↔ dagDecideSentence φ = true :=
  dagEffectiveQE.models_sentence_iff_decideSentence isSound_dagEffectiveQE
    Theory.isSatisfiable_torsionFreeDivisibleGroup φ

/-- Constructive decidability of `Theory.torsionFreeDivisibleGroup ⊨ᵇ φ`. -/
@[instance_reducible, expose]
def decidableModelsDAG :
    DecidablePred (fun φ : Language.group.Sentence ↦ Theory.torsionFreeDivisibleGroup ⊨ᵇ φ) :=
  fun φ ↦ decidable_of_iff (dagDecideSentence φ = true) (models_dag_iff_dagDecideSentence φ).symm

/-- **Main Theorem for `DAG`**: `Theory.torsionFreeDivisibleGroup` admits QE, substructure
completeness, model completeness, completeness, and computable decidability. -/
theorem divisibleTorsionFreeAbGroup_eliminatesQuantifiers :
    Theory.torsionFreeDivisibleGroup.HasQuantifierElimination ∧
    Theory.torsionFreeDivisibleGroup.IsSubstructureComplete ∧
    Theory.torsionFreeDivisibleGroup.IsModelComplete ∧
    Theory.torsionFreeDivisibleGroup.IsComplete ∧
    Nonempty (DecidablePred (fun φ : Language.group.Sentence ↦
      Theory.torsionFreeDivisibleGroup ⊨ᵇ φ)) :=
  ⟨Theory.hasQuantifierElimination_torsionFreeDivisibleGroup,
    Theory.isSubstructureComplete_torsionFreeDivisibleGroup,
    Theory.isModelComplete_torsionFreeDivisibleGroup,
    Theory.isComplete_torsionFreeDivisibleGroup, ⟨decidableModelsDAG⟩⟩

/-- Negative counterexample: `Multiplicative ℤ` fails quantifier elimination in
`Language.group`. -/
theorem multiplicative_int_not_hasQuantifierElimination : ¬ @Structure.HasQuantifierElimination
    Language.group (Multiplicative ℤ) (TauCeti.Group.structureOfGroup (Multiplicative ℤ)) :=
  Language.group.not_hasQuantifierElimination_multiplicative_int

end DivisibleAbelianGroups

end PaperLib.ModelTheory.QuantifierElimination
