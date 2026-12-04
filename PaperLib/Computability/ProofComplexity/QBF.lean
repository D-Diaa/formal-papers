module

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Logic.Propositional.DRAT

/-!
# Quantified Boolean Formulas (Prenex QCNF), Clauses, Restrictions, and Prefixes

Formalizes quantifier polarities (`PaperLib.ProofComplexity.Quantifier`), propositional clauses
and CNF formulas (`PaperLib.ProofComplexity.Clause`, `PaperLib.ProofComplexity.CNF`), clause
variables, negation, tautologicality, satisfiability and semantic entailment, partial assignments
and clause/CNF restriction (`PaperLib.ProofComplexity.IsPartialAssignment`,
`PaperLib.ProofComplexity.IsAssignmentOn`, `PaperLib.ProofComplexity.Clause.restrict`,
`PaperLib.ProofComplexity.CNF.restrict`), normalized alternating quantifier prefixes
(`PaperLib.ProofComplexity.QuantifierPrefix`), and prenex QCNFs (`PaperLib.ProofComplexity.QCNF`),
under standard Lean axioms. Two-player game semantics, winning strategies, and binary encodings are
formalized in `PaperLib.Computability.ProofComplexity.QBFGame`.
-/

public section

namespace PaperLib.ProofComplexity

/-! ### 1. Quantifiers -/

/-- Quantifier polarity in a prenex quantified Boolean formula. -/
inductive Quantifier | exists | forall deriving DecidableEq, Repr, Inhabited

namespace Quantifier

/-- Canonical `Fintype` instance on `Quantifier` via equivalence with `Bool`. -/
instance instFintypeQuantifier : Fintype Quantifier :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .exists else .forall,
     fun q ↦ match q with | .exists => true | .forall => false,
     fun b ↦ by cases b <;> rfl, fun q ↦ by cases q <;> rfl⟩

/-- Dualizes a quantifier (`exists` to `forall` and `forall` to `exists`). -/
@[expose] def dual : Quantifier → Quantifier | .exists => .forall | .forall => .exists

/-- Definitional unfolding of `PaperLib.ProofComplexity.Quantifier.dual`. -/
theorem dual_def (q : Quantifier) :
    q.dual = match q with | .exists => .forall | .forall => .exists := by cases q <;> rfl

/-- Dualizing `Quantifier.exists` yields `Quantifier.forall`. -/
@[simp, grind =] theorem dual_exists : Quantifier.exists.dual = .forall := rfl

/-- Dualizing `Quantifier.forall` yields `Quantifier.exists`. -/
@[simp, grind =] theorem dual_forall : Quantifier.forall.dual = .exists := rfl

/-- Dualizing a quantifier twice is the identity. -/
@[simp, grind =] theorem dual_dual (q : Quantifier) : q.dual.dual = q := by cases q <;> rfl

end Quantifier

/-! ### 2. Clauses and CNFs -/

/-- A disjunctive propositional clause over `n` Boolean variables. -/
abbrev Clause (n : ℕ) := Finset (BooleanFunction.Literal n)

/-- A Conjunctive Normal Form (CNF) formula over `n` Boolean variables. -/
abbrev CNF (n : ℕ) := Finset (Clause n)

namespace Clause

variable {n : ℕ}

/-- The finite set of variable indices occurring in a clause `C`. -/
@[expose] def vars (C : Clause n) : Finset (Fin n) := C.image BooleanFunction.Literal.var

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.vars`. -/
theorem vars_def (C : Clause n) : C.vars = C.image BooleanFunction.Literal.var := rfl

/-- A variable `v` belongs to `C.vars` iff some literal in `C` has variable `v`. -/
@[grind =] theorem mem_vars {C : Clause n} {v : Fin n} :
    v ∈ C.vars ↔ ∃ l ∈ C, l.var = v := Finset.mem_image

/-- The variable set of the empty clause is empty. -/
@[simp, grind =] theorem vars_empty : (∅ : Clause n).vars = ∅ := by simp [vars]

/-- The variable set of a singleton clause `{l}` is `{l.var}`. -/
@[simp, grind =] theorem vars_singleton (l : BooleanFunction.Literal n) :
    ({l} : Clause n).vars = {l.var} := by simp [vars]

/-- Taking variables distributes over clause union. -/
@[simp, grind =] theorem vars_union (C₁ C₂ : Clause n) :
    (C₁ ∪ C₂).vars = C₁.vars ∪ C₂.vars := by simp [vars, Finset.image_union]

/-- Taking variables distributes over literal insertion into a clause. -/
@[simp, grind =] theorem vars_insert (l : BooleanFunction.Literal n) (C : Clause n) :
    (insert l C).vars = insert l.var C.vars := by simp [vars]

/-- Negates every literal in a clause `C`. -/
@[expose] def negate (C : Clause n) : Clause n := C.image BooleanFunction.Literal.negate

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.negate`. -/
theorem negate_def (C : Clause n) : C.negate = C.image BooleanFunction.Literal.negate := rfl

/-- A literal `l` belongs to `C.negate` iff `l.negate` belongs to `C`. -/
@[simp, grind =] theorem mem_negate {C : Clause n} {l : BooleanFunction.Literal n} :
    l ∈ C.negate ↔ l.negate ∈ C := by
  rw [negate_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨l.negate, h, BooleanFunction.Literal.negate_negate l⟩⟩
  rintro ⟨m, hm, rfl⟩; simpa using hm

/-- Negating the empty clause yields the empty clause. -/
@[simp, grind =] theorem negate_empty : (∅ : Clause n).negate = ∅ := by simp [negate]

/-- Negating a singleton clause `{l}` yields `{l.negate}`. -/
@[simp, grind =] theorem negate_singleton (l : BooleanFunction.Literal n) :
    ({l} : Clause n).negate = {l.negate} := by simp [negate]

/-- Clause negation distributes over union. -/
@[simp, grind =] theorem negate_union (C₁ C₂ : Clause n) :
    (C₁ ∪ C₂).negate = C₁.negate ∪ C₂.negate := by simp [negate, Finset.image_union]

/-- Double negation of a clause is the identity. -/
@[simp, grind =] theorem negate_negate (C : Clause n) : C.negate.negate = C := by ext l; simp

/-- A clause `C` is tautological if it contains complementary literals on some variable. -/
@[expose] def IsTautological (C : Clause n) : Prop :=
  BooleanFunction.Term.HasContradictoryPair C

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.IsTautological`. -/
theorem isTautological_def (C : Clause n) :
    C.IsTautological = BooleanFunction.Term.HasContradictoryPair C := rfl

/-- Characterization of `Clause.IsTautological` via complementary literals on a variable `j`. -/
@[grind =] theorem isTautological_iff {C : Clause n} :
    C.IsTautological ↔
      ∃ j : Fin n, BooleanFunction.Literal.mk j true ∈ C ∧
        BooleanFunction.Literal.mk j false ∈ C := Iff.rfl

/-- A clause is tautological iff it contains some literal `l` together with `l.negate`. -/
theorem isTautological_iff_exists_negate {C : Clause n} :
    C.IsTautological ↔ ∃ l ∈ C, l.negate ∈ C := by
  rw [isTautological_iff]
  refine ⟨fun ⟨j, hp, hn⟩ ↦ ⟨⟨j, true⟩, hp, hn⟩, ?_⟩
  rintro ⟨⟨j, _ | _⟩, hl, hnl⟩ <;> [exact ⟨j, hnl, hl⟩; exact ⟨j, hl, hnl⟩]

/-- Decidability of `Clause.IsTautological`. -/
instance instDecidablePredIsTautological : DecidablePred (IsTautological (n := n)) :=
  fun C ↦ inferInstanceAs (Decidable (BooleanFunction.Term.HasContradictoryPair C))

/-- The empty clause is not tautological. -/
theorem not_isTautological_empty : ¬ (∅ : Clause n).IsTautological := by
  rw [isTautological_iff]; simp

/-- No singleton clause is tautological. -/
theorem not_isTautological_singleton (l : BooleanFunction.Literal n) :
    ¬ ({l} : Clause n).IsTautological := by
  rintro ⟨j, hp, hn⟩; simp only [Finset.mem_singleton] at hp hn
  exact Bool.noConfusion (congrArg BooleanFunction.Literal.polarity (hp.trans hn.symm))

/-- Tautologicality is monotone under clause inclusion. -/
theorem isTautological_mono {C₁ C₂ : Clause n} (hsub : C₁ ⊆ C₂) (h : C₁.IsTautological) :
    C₂.IsTautological := by rcases h with ⟨j, hp, hn⟩; exact ⟨j, hsub hp, hsub hn⟩

end Clause

namespace CNF

variable {n : ℕ}

/-- The finite set of variables occurring in any clause of a CNF formula `φ`. -/
@[expose] def vars (φ : CNF n) : Finset (Fin n) := φ.biUnion Clause.vars

/-- Definitional unfolding of `PaperLib.ProofComplexity.CNF.vars`. -/
theorem vars_def (φ : CNF n) : φ.vars = φ.biUnion Clause.vars := rfl

/-- A variable `v` occurs in `φ.vars` iff `v ∈ C.vars` for some clause `C ∈ φ`. -/
@[grind =] theorem mem_vars {φ : CNF n} {v : Fin n} :
    v ∈ φ.vars ↔ ∃ C ∈ φ, v ∈ C.vars := Finset.mem_biUnion

/-- The empty CNF has no variables. -/
@[simp, grind =] theorem vars_empty : (∅ : CNF n).vars = ∅ := Finset.biUnion_empty

/-- Inserting a clause into a CNF unites its variables with the formula's variables. -/
@[simp, grind =] theorem vars_insert (C : Clause n) (φ : CNF n) :
    (insert C φ).vars = C.vars ∪ φ.vars := Finset.biUnion_insert

/-- Taking variables distributes over CNF union. -/
@[simp, grind =] theorem vars_union (φ₁ φ₂ : CNF n) :
    (φ₁ ∪ φ₂).vars = φ₁.vars ∪ φ₂.vars := Finset.union_biUnion

/-- A Boolean assignment `σ : Fin n → Bool` satisfies `φ` iff every `C ∈ φ` evaluates to `true`. -/
@[expose] def Satisfies (φ : CNF n) (σ : Fin n → Bool) : Prop :=
  ∀ C ∈ φ, BooleanFunction.evalClause C σ = true

/-- Clausewise characterization of `CNF.Satisfies`. -/
@[grind =] theorem satisfies_iff {φ : CNF n} {σ : Fin n → Bool} :
    φ.Satisfies σ ↔ ∀ C ∈ φ, BooleanFunction.evalClause C σ = true := Iff.rfl

/-- Every assignment satisfies the empty CNF. -/
theorem satisfies_empty (σ : Fin n → Bool) : (∅ : CNF n).Satisfies σ := by simp [Satisfies]

/-- Satisfaction of `insert C φ` splits into satisfaction of `C` and `φ`. -/
@[grind =] theorem satisfies_insert {C : Clause n} {φ : CNF n} {σ : Fin n → Bool} :
    (insert C φ).Satisfies σ ↔ BooleanFunction.evalClause C σ = true ∧ φ.Satisfies σ := by
  simp [Satisfies]

/-- Satisfaction of a union `φ₁ ∪ φ₂` splits into satisfaction of `φ₁` and `φ₂`. -/
@[grind =] theorem satisfies_union {φ₁ φ₂ : CNF n} {σ : Fin n → Bool} :
    (φ₁ ∪ φ₂).Satisfies σ ↔ φ₁.Satisfies σ ∧ φ₂.Satisfies σ := by
  simp [Satisfies, or_imp, forall_and]

/-- Antitonicity of `CNF.Satisfies` under clause-set inclusion. -/
theorem satisfies_mono {φ₁ φ₂ : CNF n} {σ : Fin n → Bool} (hsub : φ₁ ⊆ φ₂)
    (h : φ₂.Satisfies σ) : φ₁.Satisfies σ := fun C hC ↦ h C (hsub hC)

/-- Bridge between `PaperLib.ProofComplexity.CNF.Satisfies` and
`PropositionalLogic.SatisfiesClauseSet`. -/
theorem satisfies_iff_propositionalLogic (φ : CNF n) (σ : Fin n → Bool) :
    φ.Satisfies σ ↔
      PropositionalLogic.SatisfiesClauseSet (↑φ : Set (Finset (BooleanFunction.Literal n))) σ :=
  Iff.rfl

/-- A CNF formula `φ` is satisfiable if some Boolean assignment satisfies `φ`. -/
@[expose] def IsSatisfiable (φ : CNF n) : Prop := ∃ σ : Fin n → Bool, φ.Satisfies σ

/-- Characterization of `CNF.IsSatisfiable`. -/
@[grind =] theorem isSatisfiable_iff {φ : CNF n} :
    φ.IsSatisfiable ↔ ∃ σ : Fin n → Bool, φ.Satisfies σ := Iff.rfl

/-- A CNF formula `φ` is unsatisfiable if no Boolean assignment satisfies `φ`. -/
@[expose] def IsUnsatisfiable (φ : CNF n) : Prop := ¬ φ.IsSatisfiable

/-- Characterization of `CNF.IsUnsatisfiable`. -/
@[simp, grind =] theorem isUnsatisfiable_iff {φ : CNF n} :
    φ.IsUnsatisfiable ↔ ¬ φ.IsSatisfiable := Iff.rfl

/-- Any CNF formula containing the empty clause is unsatisfiable. -/
theorem isUnsatisfiable_of_empty_mem {φ : CNF n} (hempty : (∅ : Clause n) ∈ φ) :
    φ.IsUnsatisfiable := by rintro ⟨σ, hσ⟩; have h := hσ ∅ hempty; simp at h

/-- Semantic entailment between two CNF formulas over `n` variables. -/
@[expose] def Entails (φ ψ : CNF n) : Prop := ∀ σ : Fin n → Bool, φ.Satisfies σ → ψ.Satisfies σ

/-- Logical characterization of `PaperLib.ProofComplexity.CNF.Entails`. -/
theorem entails_iff {φ ψ : CNF n} :
    φ.Entails ψ ↔ ∀ σ : Fin n → Bool, φ.Satisfies σ → ψ.Satisfies σ := Iff.rfl

/-- Semantic entailment of a single clause `C` by a CNF formula `φ`. -/
@[expose] def EntailsClause (φ : CNF n) (C : Clause n) : Prop :=
  ∀ σ : Fin n → Bool, φ.Satisfies σ → BooleanFunction.evalClause C σ = true

/-- Logical characterization of `PaperLib.ProofComplexity.CNF.EntailsClause`. -/
theorem entailsClause_iff {φ : CNF n} {C : Clause n} :
    φ.EntailsClause C ↔ ∀ σ : Fin n → Bool, φ.Satisfies σ → BooleanFunction.evalClause C σ = true :=
  Iff.rfl

end CNF

/-! ### 3. Partial Assignments and Clause/CNF Restriction -/

section Restrictions

variable {n : ℕ}

/-- A finite literal set `σ` is a partial assignment if it contains no contradictory pair. -/
@[expose] def IsPartialAssignment (σ : Finset (BooleanFunction.Literal n)) : Prop :=
  ¬ Clause.IsTautological σ

/-- Characterization of `IsPartialAssignment`. -/
@[simp, grind =] theorem isPartialAssignment_iff {σ : Finset (BooleanFunction.Literal n)} :
    IsPartialAssignment σ ↔ ¬ Clause.IsTautological σ := Iff.rfl

/-- A literal set `σ` is an assignment on `X` if it is non-tautological and has support `X`. -/
@[expose] def IsAssignmentOn (σ : Finset (BooleanFunction.Literal n)) (X : Finset (Fin n)) :
    Prop := ¬ Clause.IsTautological σ ∧ Clause.vars σ = X

/-- Characterization of `IsAssignmentOn`. -/
@[grind =] theorem isAssignmentOn_iff
    {σ : Finset (BooleanFunction.Literal n)} {X : Finset (Fin n)} :
    IsAssignmentOn σ X ↔ ¬ Clause.IsTautological σ ∧ Clause.vars σ = X := Iff.rfl

namespace Clause

/-- Restricts clause `C` under literal set `σ`, returning `none` if satisfied and `some` of the
remaining literals otherwise. -/
@[expose] def restrict (C σ : Finset (BooleanFunction.Literal n)) : Option (Clause n) :=
  if (C ∩ σ).Nonempty then none else some (C.filter fun l ↦ l.negate ∉ σ)

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.restrict`. -/
theorem restrict_def (C σ : Finset (BooleanFunction.Literal n)) :
    Clause.restrict C σ =
      if (C ∩ σ).Nonempty then none else some (C.filter fun l ↦ l.negate ∉ σ) := rfl

/-- `Clause.restrict C σ = none` iff `C` shares at least one literal with `σ`. -/
@[simp, grind =] theorem restrict_eq_none_iff {C σ : Finset (BooleanFunction.Literal n)} :
    Clause.restrict C σ = none ↔ (C ∩ σ).Nonempty := by
  rw [restrict_def]; split_ifs with h <;> simp [h]

/-- `Clause.restrict C σ = some C'` iff `C` is disjoint from `σ` and `C'` removes falsified
literals. -/
@[grind =] theorem restrict_eq_some_iff
    {C σ : Finset (BooleanFunction.Literal n)} {C' : Clause n} :
    Clause.restrict C σ = some C' ↔
      Disjoint C σ ∧ C.filter (fun l ↦ l.negate ∉ σ) = C' := by
  rw [restrict_def, Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  split_ifs with h <;> simp [h]

/-- Literals in `C'` when `Clause.restrict C σ = some C'` belong to `C` and avoid `σ` and
`σ.negate`. -/
theorem mem_of_restrict_eq_some {C σ : Finset (BooleanFunction.Literal n)} {C' : Clause n}
    (h : Clause.restrict C σ = some C') {l : BooleanFunction.Literal n} (hl : l ∈ C') :
    l ∈ C ∧ l ∉ σ ∧ l.negate ∉ σ := by
  obtain ⟨hdisj, rfl⟩ := restrict_eq_some_iff.mp h; rw [Finset.mem_filter] at hl
  exact ⟨hl.1, Finset.disjoint_left.mp hdisj hl.1, hl.2⟩

/-- Variables occurring in `C'` when `Clause.restrict C σ = some C'` lie in `C.vars \ σ.vars`. -/
theorem vars_of_restrict_eq_some_subset {C σ : Finset (BooleanFunction.Literal n)} {C' : Clause n}
    (h : Clause.restrict C σ = some C') : C'.vars ⊆ Clause.vars C \ Clause.vars σ := by
  intro v hv; obtain ⟨l, hlC', rfl⟩ := mem_vars.mp hv
  obtain ⟨hlC, hlσ, hnlσ⟩ := mem_of_restrict_eq_some h hlC'
  refine Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨l, hlC, rfl⟩, fun hvσ ↦ ?_⟩
  obtain ⟨m, hmσ, hvar⟩ := mem_vars.mp hvσ
  rcases BooleanFunction.Literal.eq_or_eq_negate_of_var_eq hvar with rfl | rfl
  · exact hlσ hmσ
  · exact hnlσ hmσ

/-- Restricting a non-tautological clause preserves non-tautologicality. -/
theorem not_isTautological_of_restrict_eq_some {C σ : Finset (BooleanFunction.Literal n)}
    {C' : Clause n} (hC : ¬ Clause.IsTautological C) (h : Clause.restrict C σ = some C') :
    ¬ Clause.IsTautological C' := by
  obtain ⟨_, rfl⟩ := restrict_eq_some_iff.mp h
  exact fun htaut ↦ hC (isTautological_mono (Finset.filter_subset _ C) htaut)

/-- Restricting the empty clause yields `some ∅`. -/
@[simp] theorem restrict_empty_clause (σ : Finset (BooleanFunction.Literal n)) :
    Clause.restrict (∅ : Clause n) σ = some ∅ := by simp [restrict_def]

/-- Restricting a clause by the empty literal set leaves the clause unchanged. -/
@[simp] theorem restrict_empty_assign (C : Clause n) :
    Clause.restrict C (∅ : Finset (BooleanFunction.Literal n)) = some C := by simp [restrict_def]

end Clause

namespace CNF

/-- Restricts a CNF formula `φ` by a literal set `σ`. -/
@[expose] def restrict (φ : CNF n) (σ : Finset (BooleanFunction.Literal n)) : CNF n :=
  φ.biUnion fun C ↦ (Clause.restrict C σ).toFinset

/-- Definitional unfolding of `PaperLib.ProofComplexity.CNF.restrict`. -/
theorem restrict_def (φ : CNF n) (σ : Finset (BooleanFunction.Literal n)) :
    φ.restrict σ = φ.biUnion fun C ↦ (Clause.restrict C σ).toFinset := rfl

/-- Membership characterization for `CNF.restrict`. -/
@[grind =] theorem mem_restrict_iff
    {φ : CNF n} {σ : Finset (BooleanFunction.Literal n)} {C' : Clause n} :
    C' ∈ φ.restrict σ ↔ ∃ C ∈ φ, Clause.restrict C σ = some C' := by simp [restrict_def]

/-- Restricting a non-tautological CNF formula preserves non-tautologicality of all clauses. -/
theorem not_isTautological_of_mem_restrict {φ : CNF n}
    (hφ : ∀ C ∈ φ, ¬ C.IsTautological) {σ : Finset (BooleanFunction.Literal n)}
    {C' : Clause n} (hC' : C' ∈ φ.restrict σ) : ¬ C'.IsTautological := by
  obtain ⟨C, hC, hres⟩ := mem_restrict_iff.mp hC'
  exact Clause.not_isTautological_of_restrict_eq_some (hφ C hC) hres

end CNF

end Restrictions

/-! ### 4. Alternating Quantifier Prefixes and Prenex QCNFs -/

/-- A normalized alternating quantifier prefix over `n` Boolean variables partitioned into
non-empty alternating quantifier blocks. -/
@[ext]
structure QuantifierPrefix (n : ℕ) where
  /-- Number of alternating quantifier blocks. -/
  numBlocks : ℕ
  /-- Quantifier polarity of each block. -/
  blockQuant : Fin numBlocks → Quantifier
  /-- Adjacent quantifier blocks have opposite polarities. -/
  alternating : ∀ i : ℕ, (hi : i + 1 < numBlocks) →
    blockQuant ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ blockQuant ⟨i + 1, hi⟩
  /-- Block index assigned to each variable. -/
  blockOf : Fin n → Fin numBlocks
  /-- Every quantifier block contains at least one variable. -/
  block_nonempty : ∀ i : Fin numBlocks, ∃ v : Fin n, blockOf v = i

namespace QuantifierPrefix

variable {n : ℕ}

/-- One-based quantifier level `(Q.blockOf v).1 + 1` of variable `v`. -/
@[expose] def lv (Q : QuantifierPrefix n) (v : Fin n) : ℕ := (Q.blockOf v).1 + 1

/-- Pointwise evaluation of `QuantifierPrefix.lv`. -/
@[simp, grind =] theorem lv_apply (Q : QuantifierPrefix n) (v : Fin n) :
    Q.lv v = (Q.blockOf v).1 + 1 := rfl

/-- Quantifier polarity of variable `v` in `Q`. -/
@[expose] def quant (Q : QuantifierPrefix n) (v : Fin n) : Quantifier :=
  Q.blockQuant (Q.blockOf v)

/-- Pointwise evaluation of `QuantifierPrefix.quant`. -/
@[simp, grind =] theorem quant_apply (Q : QuantifierPrefix n) (v : Fin n) :
    Q.quant v = Q.blockQuant (Q.blockOf v) := rfl

/-- Boolean test whether variable `v` is existentially quantified in `Q`. -/
@[expose] def isExistential (Q : QuantifierPrefix n) (v : Fin n) : Bool := Q.quant v == .exists

/-- Pointwise evaluation of `QuantifierPrefix.isExistential`. -/
@[simp, grind =] theorem isExistential_apply (Q : QuantifierPrefix n) (v : Fin n) :
    Q.isExistential v = (Q.quant v == .exists) := rfl

/-- Boolean test whether variable `v` is universally quantified in `Q`. -/
@[expose] def isUniversal (Q : QuantifierPrefix n) (v : Fin n) : Bool := Q.quant v == .forall

/-- Pointwise evaluation of `QuantifierPrefix.isUniversal`. -/
@[simp, grind =] theorem isUniversal_apply (Q : QuantifierPrefix n) (v : Fin n) :
    Q.isUniversal v = (Q.quant v == .forall) := rfl

/-- The finite set of existentially quantified variables in `Q`. -/
@[expose] def existentialVars (Q : QuantifierPrefix n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ Q.isExistential v

/-- Definitional unfolding of `PaperLib.ProofComplexity.QuantifierPrefix.existentialVars`. -/
theorem existentialVars_def (Q : QuantifierPrefix n) :
    Q.existentialVars = Finset.univ.filter fun v ↦ Q.isExistential v := rfl

/-- A variable belongs to `Q.existentialVars` iff its quantifier is `Quantifier.exists`. -/
@[simp, grind =] theorem mem_existentialVars {Q : QuantifierPrefix n} {v : Fin n} :
    v ∈ Q.existentialVars ↔ Q.quant v = .exists := by simp [existentialVars]

/-- The finite set of universally quantified variables in `Q`. -/
@[expose] def universalVars (Q : QuantifierPrefix n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ Q.isUniversal v

/-- Definitional unfolding of `PaperLib.ProofComplexity.QuantifierPrefix.universalVars`. -/
theorem universalVars_def (Q : QuantifierPrefix n) :
    Q.universalVars = Finset.univ.filter fun v ↦ Q.isUniversal v := rfl

/-- A variable belongs to `Q.universalVars` iff its quantifier is `Quantifier.forall`. -/
@[simp, grind =] theorem mem_universalVars {Q : QuantifierPrefix n} {v : Fin n} :
    v ∈ Q.universalVars ↔ Q.quant v = .forall := by simp [universalVars]

/-- Every variable's quantifier level is strictly positive. -/
theorem lv_pos (Q : QuantifierPrefix n) (v : Fin n) : 0 < Q.lv v := Nat.succ_pos _

/-- Every variable's quantifier level is bounded above by `Q.numBlocks`. -/
theorem lv_le_numBlocks (Q : QuantifierPrefix n) (v : Fin n) : Q.lv v ≤ Q.numBlocks :=
  (Q.blockOf v).2

/-- `Q.isUniversal v` is the Boolean negation of `Q.isExistential v`. -/
theorem isUniversal_eq_not_isExistential (Q : QuantifierPrefix n) (v : Fin n) :
    Q.isUniversal v = !Q.isExistential v := by
  cases h : Q.blockQuant (Q.blockOf v) <;> simp [h]

/-- Variables with distinct quantifiers occupy distinct quantifier levels. -/
theorem lv_ne_of_quant_ne {Q : QuantifierPrefix n} {u v : Fin n} (h : Q.quant u ≠ Q.quant v) :
    Q.lv u ≠ Q.lv v := by
  intro hlv; have hblk : Q.blockOf u = Q.blockOf v := Fin.ext (by simpa [lv] using hlv)
  exact h (by simp [quant, hblk])

/-- Normalizes a block list by dropping empty blocks and merging adjacent equal-quantifier blocks.
-/
@[expose] def normBlocks :
    List (Quantifier × Finset (Fin n)) → List (Quantifier × Finset (Fin n))
  | [] => []
  | (q, S) :: rest =>
    if S = ∅ then normBlocks rest
    else match normBlocks rest with
      | [] => [(q, S)]
      | (q₂, S₂) :: tl => if q = q₂ then (q, S ∪ S₂) :: tl else (q, S) :: (q₂, S₂) :: tl

/-- Definitional unfolding of `PaperLib.ProofComplexity.QuantifierPrefix.normBlocks`. -/
theorem normBlocks_def (L : List (Quantifier × Finset (Fin n))) :
    normBlocks L = match L with
      | [] => []
      | (q, S) :: rest =>
        if S = ∅ then normBlocks rest
        else match normBlocks rest with
          | [] => [(q, S)]
          | (q₂, S₂) :: tl =>
            if q = q₂ then (q, S ∪ S₂) :: tl else (q, S) :: (q₂, S₂) :: tl := by
  cases L <;> rfl

/-- Every block in `normBlocks L` is nonempty. -/
theorem normBlocks_nonempty (L : List (Quantifier × Finset (Fin n))) :
    ∀ b ∈ normBlocks L, b.2.Nonempty := by
  induction L with
  | nil => intro _ h; nomatch h
  | cons hd rest ih =>
    rcases hd with ⟨q, S⟩; dsimp only [normBlocks]; split_ifs with hS
    · exact ih
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      cases h : normBlocks rest with
      | nil => simp [hSne]
      | cons hd₂ tl =>
        rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at ih; dsimp only; split_ifs
        · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
          · exact hSne.mono Finset.subset_union_left
          · exact ih b (by simp [hb])
        · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
          · exact hSne
          · exact ih b hb

private lemma normBlocks_alt_aux :
    ∀ (L L' : List (Quantifier × Finset (Fin n))), normBlocks L = L' →
      ∀ i : ℕ, (hi : i + 1 < L'.length) → L'[i].1 ≠ L'[i + 1].1
  | [], L', hL', i, hi => by rw [normBlocks] at hL'; subst hL'; simp at hi
  | (q, S) :: rest, L', hL', i, hi => by
    dsimp only [normBlocks] at hL'
    split_ifs at hL' with hS
    · exact normBlocks_alt_aux rest L' hL' i hi
    · cases h : normBlocks rest with
      | nil => rw [h] at hL'; subst hL'; simp at hi
      | cons hd₂ tl =>
        rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at hL'; dsimp only at hL'
        have ih := normBlocks_alt_aux rest _ h
        split_ifs at hL' with hq
        · subst hL'; cases i with
          | zero => simpa [hq] using ih 0 (by simpa using hi)
          | succ j => exact ih (j + 1) (by simpa using hi)
        · subst hL'; cases i with | zero => simp [hq] | succ j => exact ih j (by simpa using hi)

/-- Adjacent blocks in `normBlocks L` have distinct quantifiers. -/
theorem normBlocks_alt (L : List (Quantifier × Finset (Fin n))) :
    ∀ i : ℕ, (hi : i + 1 < (normBlocks L).length) →
      (normBlocks L)[i].1 ≠ (normBlocks L)[i + 1].1 :=
  normBlocks_alt_aux L (normBlocks L) rfl

/-- Every variable covered by `L` belongs to a block in `normBlocks L` with the same quantifier. -/
theorem normBlocks_cover (L : List (Quantifier × Finset (Fin n)))
    {b : Quantifier × Finset (Fin n)} (hb : b ∈ L) {v : Fin n} (hv : v ∈ b.2) :
    ∃ b' ∈ normBlocks L, v ∈ b'.2 ∧ b'.1 = b.1 := by
  induction L with
  | nil => nomatch hb
  | cons hd rest ih =>
    rcases hd with ⟨q, S⟩; dsimp only [normBlocks]; split_ifs with hS
    · rcases List.mem_cons.mp hb with rfl | hb
      · simp [hS] at hv
      · exact ih hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · cases h : normBlocks rest with
        | nil => exact ⟨(q, S), by simp, hv, rfl⟩
        | cons hd₂ tl =>
          rcases hd₂ with ⟨q₂, S₂⟩; dsimp only; split_ifs
          · exact ⟨(q, S ∪ S₂), by simp, Finset.mem_union_left S₂ hv, rfl⟩
          · exact ⟨(q, S), by simp, hv, rfl⟩
      · obtain ⟨b', hb', hv', hq'⟩ := ih hb
        cases h : normBlocks rest with
        | nil => rw [h] at hb'; nomatch hb'
        | cons hd₂ tl =>
          rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at hb'; dsimp only
          rcases List.mem_cons.mp hb' with rfl | hb'
          · split_ifs with hq
            · exact ⟨(q, S ∪ S₂), by simp, Finset.mem_union_right S hv', hq.trans hq'⟩
            · exact ⟨(q₂, S₂), by simp, hv', hq'⟩
          · split_ifs <;> exact ⟨b', by simp [hb'], hv', hq'⟩

private lemma normBlocks_mem_union (L : List (Quantifier × Finset (Fin n)))
    {b' : Quantifier × Finset (Fin n)} {v : Fin n} (hb' : b' ∈ normBlocks L) (hv : v ∈ b'.2) :
    ∃ b ∈ L, v ∈ b.2 := by
  induction L generalizing b' with
  | nil => simp [normBlocks] at hb'
  | cons hd rest ih =>
    rcases hd with ⟨q, S⟩; dsimp only [normBlocks] at hb'; split_ifs at hb' with hS
    · obtain ⟨b, hb, hvb⟩ := ih hb' hv; exact ⟨b, by simp [hb], hvb⟩
    · cases h : normBlocks rest with
      | nil => rw [h, List.mem_singleton] at hb'; subst hb'; exact ⟨(q, S), by simp, hv⟩
      | cons hd₂ tl =>
        rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at hb'; dsimp only at hb'; split_ifs at hb'
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · rcases Finset.mem_union.mp hv with h1 | h2
            · exact ⟨(q, S), by simp, h1⟩
            · have hmem2 : (q₂, S₂) ∈ normBlocks rest := h ▸ by simp
              obtain ⟨b, hb, hvb⟩ := @ih (q₂, S₂) hmem2 h2
              exact ⟨b, by simp [hb], hvb⟩
          · obtain ⟨b, hb, hvb⟩ := ih (h ▸ by simp [hb'']) hv; exact ⟨b, by simp [hb], hvb⟩
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact ⟨(q, S), by simp, hv⟩
          · obtain ⟨b, hb, hvb⟩ := ih (h ▸ hb'') hv; exact ⟨b, by simp [hb], hvb⟩

/-- Normalization preserves pairwise disjointness of quantifier blocks. -/
theorem normBlocks_pairwise_disjoint (L : List (Quantifier × Finset (Fin n)))
    (hdisj : L.Pairwise fun a b ↦ Disjoint a.2 b.2) :
    (normBlocks L).Pairwise fun a b ↦ Disjoint a.2 b.2 := by
  induction L with
  | nil => simp [normBlocks]
  | cons hd rest ih =>
    rcases hd with ⟨q, S⟩; rcases List.pairwise_cons.mp hdisj with ⟨hSrest, hrest⟩
    have ih' := ih hrest; dsimp only [normBlocks]; split_ifs with hS
    · exact ih'
    · cases h : normBlocks rest with
      | nil => exact List.pairwise_singleton _ _
      | cons hd₂ tl =>
        rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at ih'
        rcases List.pairwise_cons.mp ih' with ⟨hq2, htl⟩; dsimp only; split_ifs
        · refine List.pairwise_cons.mpr
            ⟨fun b' hb' ↦ Finset.disjoint_union_left.mpr ⟨?_, hq2 b' hb'⟩, htl⟩
          refine Finset.disjoint_left.mpr fun v hvS hvb' ↦ ?_
          obtain ⟨b, hb, hvb⟩ := normBlocks_mem_union rest (h ▸ by simp [hb']) hvb'
          exact Finset.disjoint_left.mp (hSrest b hb) hvS hvb
        · refine List.pairwise_cons.mpr
            ⟨fun b' hb' ↦ Finset.disjoint_left.mpr fun v hvS hvb' ↦ ?_, ih'⟩
          obtain ⟨b, hb, hvb⟩ := normBlocks_mem_union rest (h ▸ hb') hvb'
          exact Finset.disjoint_left.mp (hSrest b hb) hvS hvb

/-- In a pairwise disjoint block list, `List.findIdx` recovers the unique block index of `v`. -/
theorem findIdx_eq_of_pairwise (L : List (Quantifier × Finset (Fin n)))
    (hdisj : L.Pairwise fun a b ↦ Disjoint a.2 b.2) (i : Fin L.length) (v : Fin n)
    (hv : v ∈ L[i].2) : L.findIdx (fun b ↦ decide (v ∈ b.2)) = i.1 := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hb, hbs⟩
    cases i using Fin.cases with
    | zero =>
      have hv0 : v ∈ b.2 := hv
      change (if decide (v ∈ b.2) = true then 0 else _) = 0
      simp [hv0]
    | succ j =>
      have hvj : v ∈ bs[j].2 := hv
      have hnot : v ∉ b.2 :=
        fun hvb ↦ Finset.disjoint_left.mp (hb bs[j] (List.getElem_mem _)) hvb hvj
      rw [List.findIdx_cons, decide_eq_false hnot]
      exact congrArg (· + 1) (ih hbs j hvj)

private lemma normBlocks_findIdx_mono (L : List (Quantifier × Finset (Fin n))) {u v : Fin n}
    (hu : ∃ b ∈ L, u ∈ b.2) (hv : ∃ b ∈ L, v ∈ b.2)
    (hle : L.findIdx (fun b ↦ decide (u ∈ b.2)) ≤ L.findIdx (fun b ↦ decide (v ∈ b.2))) :
    (normBlocks L).findIdx (fun b ↦ decide (u ∈ b.2)) ≤
      (normBlocks L).findIdx (fun b ↦ decide (v ∈ b.2)) := by
  induction L with
  | nil => obtain ⟨_, h, _⟩ := hu; nomatch h
  | cons hd rest ih =>
    rcases hd with ⟨q, S⟩; dsimp only [normBlocks]; split_ifs with hS
    · subst hS
      rcases hu with ⟨bu, hbu, hubu⟩; rcases hv with ⟨bv, hbv, hvbv⟩
      rcases List.mem_cons.mp hbu with rfl | hbu; · simp at hubu
      rcases List.mem_cons.mp hbv with rfl | hbv; · simp at hvbv
      simp only [List.findIdx_cons, Finset.notMem_empty, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hle
      exact ih ⟨bu, hbu, hubu⟩ ⟨bv, hbv, hvbv⟩ (Nat.succ_le_succ_iff.mp hle)
    · by_cases huS : u ∈ S
      · cases h : normBlocks rest with
        | nil => simp [huS]
        | cons hd₂ tl =>
          rcases hd₂ with ⟨q₂, S₂⟩; dsimp only; split_ifs
          · simp only [List.findIdx_cons, decide_eq_true_eq.mpr (Finset.mem_union_left S₂ huS),
              ↓reduceIte, Nat.zero_le]
          · simp only [List.findIdx_cons, decide_eq_true_eq.mpr huS, ↓reduceIte, Nat.zero_le]
      · have hvS : v ∉ S := by
          intro hvS
          simp only [List.findIdx_cons, decide_eq_false huS, decide_eq_true_eq.mpr hvS,
            Bool.false_eq_true, ↓reduceIte] at hle
          omega
        rcases hu with ⟨bu, hbu, hubu⟩; rcases hv with ⟨bv, hbv, hvbv⟩
        rcases List.mem_cons.mp hbu with rfl | hbu; · exact absurd hubu huS
        rcases List.mem_cons.mp hbv with rfl | hbv; · exact absurd hvbv hvS
        simp only [List.findIdx_cons, decide_eq_false huS, decide_eq_false hvS,
          Bool.false_eq_true, ↓reduceIte] at hle
        have hih := ih ⟨bu, hbu, hubu⟩ ⟨bv, hbv, hvbv⟩ (Nat.succ_le_succ_iff.mp hle)
        cases h : normBlocks rest with
        | nil => obtain ⟨b', hb', _⟩ := normBlocks_cover rest hbu hubu; rw [h] at hb'; nomatch hb'
        | cons hd₂ tl =>
          rcases hd₂ with ⟨q₂, S₂⟩; rw [h] at hih; dsimp only; split_ifs
          · have hu2 : decide (u ∈ S ∪ S₂) = decide (u ∈ S₂) := Bool.eq_iff_iff.mpr (by simp [huS])
            have hv2 : decide (v ∈ S ∪ S₂) = decide (v ∈ S₂) := Bool.eq_iff_iff.mpr (by simp [hvS])
            rw [List.findIdx_cons, List.findIdx_cons, hu2, hv2]
            simpa [List.findIdx_cons] using hih
          · simp only [List.findIdx_cons, decide_eq_false huS, decide_eq_false hvS,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.findIdx_cons, List.findIdx_cons] at hih
            exact Nat.succ_le_succ hih

/-- Constructs a normalized `QuantifierPrefix` from a pairwise disjoint covering list of blocks.
-/
@[expose] def ofBlocks (blocks : List (Quantifier × Finset (Fin n)))
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ Disjoint b₁.2 b₂.2)
    (hcover : ∀ v : Fin n, ∃ b ∈ blocks, v ∈ b.2) : QuantifierPrefix n :=
  let L := normBlocks blocks
  { numBlocks := L.length
    blockQuant := fun i ↦ L[i].1
    alternating := normBlocks_alt blocks
    blockOf := fun v ↦ ⟨L.findIdx (fun b ↦ decide (v ∈ b.2)), by
      obtain ⟨b, hb, hv⟩ := hcover v; obtain ⟨b', hb', hv', _⟩ := normBlocks_cover blocks hb hv
      exact List.findIdx_lt_length.mpr ⟨b', hb', by simp [hv']⟩⟩
    block_nonempty := fun i ↦ by
      obtain ⟨v, hv⟩ := normBlocks_nonempty blocks L[i] (List.getElem_mem _)
      exact ⟨v, Fin.ext
        (findIdx_eq_of_pairwise L (normBlocks_pairwise_disjoint blocks hdisj) i v hv)⟩ }

/-- Definitional unfolding of `PaperLib.ProofComplexity.QuantifierPrefix.ofBlocks`. -/
theorem ofBlocks_def (blocks : List (Quantifier × Finset (Fin n)))
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ Disjoint b₁.2 b₂.2)
    (hcover : ∀ v : Fin n, ∃ b ∈ blocks, v ∈ b.2) :
    ofBlocks blocks hdisj hcover =
      let L := normBlocks blocks
      { numBlocks := L.length
        blockQuant := fun i ↦ L[i].1
        alternating := normBlocks_alt blocks
        blockOf := fun v ↦ ⟨L.findIdx (fun b ↦ decide (v ∈ b.2)), by
          obtain ⟨b, hb, hv⟩ := hcover v; obtain ⟨b', hb', hv', _⟩ := normBlocks_cover blocks hb hv
          exact List.findIdx_lt_length.mpr ⟨b', hb', by simp [hv']⟩⟩
        block_nonempty := fun i ↦ by
          obtain ⟨v, hv⟩ := normBlocks_nonempty blocks L[i] (List.getElem_mem _)
          exact ⟨v, Fin.ext
            (findIdx_eq_of_pairwise L (normBlocks_pairwise_disjoint blocks hdisj) i v hv)⟩ } := rfl

/-- Variables in a block of `blocks` inherit that block's quantifier in `ofBlocks`. -/
theorem ofBlocks_quant (blocks : List (Quantifier × Finset (Fin n)))
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ Disjoint b₁.2 b₂.2)
    (hcover : ∀ v : Fin n, ∃ b ∈ blocks, v ∈ b.2)
    {b : Quantifier × Finset (Fin n)} (hb : b ∈ blocks) {v : Fin n} (hv : v ∈ b.2) :
    (ofBlocks blocks hdisj hcover).quant v = b.1 := by
  let L := normBlocks blocks
  have hdisjL := normBlocks_pairwise_disjoint blocks hdisj
  obtain ⟨b', hb', hv', hq'⟩ := normBlocks_cover blocks hb hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb'
  have hidx := findIdx_eq_of_pairwise L hdisjL ⟨i, hi⟩ v hv'
  simp only [ofBlocks, quant, Fin.getElem_fin]
  have hget : ∀ k (_ : k < L.length), k = i → L[k] = L[i] := by rintro k _ rfl; rfl
  rw [hget _ _ hidx, hq']

/-- Block order in `blocks` is monotonically reflected by `ofBlocks.lv`. -/
theorem ofBlocks_lv_le (blocks : List (Quantifier × Finset (Fin n)))
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ Disjoint b₁.2 b₂.2)
    (hcover : ∀ v : Fin n, ∃ b ∈ blocks, v ∈ b.2)
    {i j : Fin blocks.length} (hij : i ≤ j) {u v : Fin n}
    (hu : u ∈ blocks[i].2) (hv : v ∈ blocks[j].2) :
    (ofBlocks blocks hdisj hcover).lv u ≤ (ofBlocks blocks hdisj hcover).lv v := by
  have hle0 : blocks.findIdx (fun b ↦ decide (u ∈ b.2)) ≤
      blocks.findIdx (fun b ↦ decide (v ∈ b.2)) := by
    rw [findIdx_eq_of_pairwise blocks hdisj i u hu, findIdx_eq_of_pairwise blocks hdisj j v hv]
    exact hij
  have hle1 := normBlocks_findIdx_mono blocks ⟨blocks[i], List.getElem_mem _, hu⟩
    ⟨blocks[j], List.getElem_mem _, hv⟩ hle0
  simp only [ofBlocks, lv]
  exact Nat.add_le_add_right hle1 1

/-- Variables in ordered blocks with distinct quantifiers have strictly ordered levels in
`ofBlocks`. -/
theorem ofBlocks_lv_lt_of_quant_ne (blocks : List (Quantifier × Finset (Fin n)))
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ Disjoint b₁.2 b₂.2)
    (hcover : ∀ v : Fin n, ∃ b ∈ blocks, v ∈ b.2)
    {i j : Fin blocks.length} (hij : i ≤ j) {u v : Fin n}
    (hu : u ∈ blocks[i].2) (hv : v ∈ blocks[j].2)
    (hq : (ofBlocks blocks hdisj hcover).quant u ≠
      (ofBlocks blocks hdisj hcover).quant v) :
    (ofBlocks blocks hdisj hcover).lv u < (ofBlocks blocks hdisj hcover).lv v :=
  Nat.lt_of_le_of_ne (ofBlocks_lv_le blocks hdisj hcover hij hu hv) (lv_ne_of_quant_ne hq)

/-- Purely existential quantifier prefix over `n` variables. -/
@[expose] def allExistential (n : ℕ) : QuantifierPrefix n where
  numBlocks := match n with | 0 => 0 | _ + 1 => 1
  blockQuant := fun _ ↦ .exists
  alternating := fun i hi ↦ by cases n <;> simp at hi
  blockOf := fun v ↦
    ⟨0, by cases n with | zero => exact absurd v.isLt (by omega) | succ => exact Nat.zero_lt_one⟩
  block_nonempty := fun i ↦ by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      dsimp only at i
      exact ⟨⟨0, Nat.zero_lt_succ m⟩, Subsingleton.elim _ _⟩

/-- Definitional unfolding of `PaperLib.ProofComplexity.QuantifierPrefix.allExistential`. -/
theorem allExistential_def (n : ℕ) :
    allExistential n =
      { numBlocks := match n with | 0 => 0 | _ + 1 => 1
        blockQuant := fun _ ↦ .exists
        alternating := fun i hi ↦ by cases n <;> simp at hi
        blockOf := fun v ↦ ⟨0, by
          cases n with | zero => exact absurd v.isLt (by omega) | succ => exact Nat.zero_lt_one⟩
        block_nonempty := fun i ↦ by
          cases n with
          | zero => exact Fin.elim0 i
          | succ m =>
            dsimp only at i
            exact ⟨⟨0, Nat.zero_lt_succ m⟩, Subsingleton.elim _ _⟩ } :=
  rfl

/-- Every variable in `allExistential n` is existentially quantified. -/
theorem allExistential_quant (v : Fin n) : (allExistential n).quant v = .exists := rfl

/-- Every variable in `allExistential n` has quantifier level `1`. -/
theorem allExistential_lv (v : Fin n) : (allExistential n).lv v = 1 := rfl

end QuantifierPrefix

/-- A prenex Quantified Boolean Formula in Conjunctive Normal Form (QCNF) with non-tautological
matrix clauses. -/
@[ext]
structure QCNF where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- Normalized alternating quantifier prefix over `numVars` variables. -/
  qprefix : QuantifierPrefix numVars
  /-- CNF matrix over `numVars` variables. -/
  matrix : CNF numVars
  /-- No clause in `matrix` is tautological. -/
  nonTautological : ∀ C ∈ matrix, ¬ C.IsTautological

namespace QCNF

/-- Replaces the matrix of `Φ` with the non-tautological clauses of `ψ`. -/
@[expose] def withMatrix (Φ : QCNF) (ψ : CNF Φ.numVars) : QCNF where
  numVars := Φ.numVars
  qprefix := Φ.qprefix
  matrix := ψ.filter fun C ↦ ¬ C.IsTautological
  nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.withMatrix`. -/
theorem withMatrix_def (Φ : QCNF) (ψ : CNF Φ.numVars) :
    Φ.withMatrix ψ =
      { numVars := Φ.numVars, qprefix := Φ.qprefix,
        matrix := ψ.filter fun C ↦ ¬ C.IsTautological,
        nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2 } := rfl

/-- `withMatrix` preserves `numVars`. -/
@[simp] theorem withMatrix_numVars (Φ : QCNF) (ψ : CNF Φ.numVars) :
    (Φ.withMatrix ψ).numVars = Φ.numVars := rfl

/-- `withMatrix` preserves `qprefix`. -/
@[simp] theorem withMatrix_qprefix (Φ : QCNF) (ψ : CNF Φ.numVars) :
    (Φ.withMatrix ψ).qprefix = Φ.qprefix := rfl

/-- Membership characterization for `(Φ.withMatrix ψ).matrix`. -/
@[simp] theorem mem_withMatrix_matrix {Φ : QCNF} {ψ : CNF Φ.numVars} {C : Clause Φ.numVars} :
    C ∈ (Φ.withMatrix ψ).matrix ↔ C ∈ ψ ∧ ¬ C.IsTautological := by
  change C ∈ ψ.filter (fun C ↦ ¬ C.IsTautological) ↔ _
  exact Finset.mem_filter

/-- Adds all non-tautological clauses of `ψ` to the matrix of `Φ`. -/
@[expose] def addClauses (Φ : QCNF) (ψ : CNF Φ.numVars) : QCNF :=
  Φ.withMatrix (Φ.matrix ∪ ψ)

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.addClauses`. -/
theorem addClauses_def (Φ : QCNF) (ψ : CNF Φ.numVars) :
    Φ.addClauses ψ = Φ.withMatrix (Φ.matrix ∪ ψ) := rfl

/-- `addClauses` preserves `numVars`. -/
@[simp] theorem addClauses_numVars (Φ : QCNF) (ψ : CNF Φ.numVars) :
    (Φ.addClauses ψ).numVars = Φ.numVars := rfl

/-- `addClauses` preserves `qprefix`. -/
@[simp] theorem addClauses_qprefix (Φ : QCNF) (ψ : CNF Φ.numVars) :
    (Φ.addClauses ψ).qprefix = Φ.qprefix := rfl

/-- Membership characterization for `(Φ.addClauses ψ).matrix`. -/
@[simp] theorem mem_addClauses_matrix {Φ : QCNF} {ψ : CNF Φ.numVars} {C : Clause Φ.numVars} :
    C ∈ (Φ.addClauses ψ).matrix ↔ C ∈ Φ.matrix ∨ (C ∈ ψ ∧ ¬ C.IsTautological) := by
  change C ∈ (Φ.matrix ∪ ψ).filter (fun C ↦ ¬ C.IsTautological) ↔ _
  rw [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h ↦ Or.inr ⟨h, h2⟩,
    fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, Φ.nonTautological C h1⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩

/-- Wraps a propositional CNF `φ` on `n` variables as a purely existential QCNF. -/
@[expose] def ofPropCNF (n : ℕ) (φ : CNF n) : QCNF where
  numVars := n
  qprefix := QuantifierPrefix.allExistential n
  matrix := φ.filter fun C ↦ ¬ C.IsTautological
  nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.ofPropCNF`. -/
theorem ofPropCNF_def (n : ℕ) (φ : CNF n) :
    ofPropCNF n φ =
      { numVars := n, qprefix := QuantifierPrefix.allExistential n,
        matrix := φ.filter fun C ↦ ¬ C.IsTautological,
        nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2 } := rfl

/-- `ofPropCNF n φ` has `n` variables. -/
@[simp] theorem ofPropCNF_numVars (n : ℕ) (φ : CNF n) : (ofPropCNF n φ).numVars = n := rfl

/-- `ofPropCNF n φ` has the purely existential prefix `allExistential n`. -/
@[simp] theorem ofPropCNF_qprefix (n : ℕ) (φ : CNF n) :
    (ofPropCNF n φ).qprefix = QuantifierPrefix.allExistential n := rfl

/-- Membership characterization for `(ofPropCNF n φ).matrix`. -/
@[simp] theorem mem_ofPropCNF_matrix {n : ℕ} {φ : CNF n} {C : Clause n} :
    C ∈ (ofPropCNF n φ).matrix ↔ C ∈ φ ∧ ¬ C.IsTautological := by
  change C ∈ φ.filter (fun C ↦ ¬ C.IsTautological) ↔ _
  exact Finset.mem_filter

end QCNF

end PaperLib.ProofComplexity
