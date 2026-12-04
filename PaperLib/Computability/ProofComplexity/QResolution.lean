/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ProofComplexity.QBF

/-!
# Q-Resolution and Long-Distance Q-Resolution

This module formalizes universal reduction, propositional clause resolution, Q-resolution
(`Q-res`), Long-Distance Q-resolution (`LD-Q-res`), and propositional resolution (`resolution`)
on prenex QCNFs and propositional CNFs, proves the embedding of `Q-res` into `LD-Q-res`,
characterizes `Q-res` as tautology-free `LD-Q-res`, proves closure under concatenation and
propositional soundness, and exhibits a counterexample showing why unrestricted universal
tautologies are unsound, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ProofComplexity.Clause.IsUniversallyReducible`,
  `PaperLib.ProofComplexity.Clause.universalReduce`,
  `PaperLib.ProofComplexity.CNF.universalReduce`: universal reduction `red_Q` on clauses
  and CNFs.
* `PaperLib.ProofComplexity.Clause.resolve`, `PaperLib.ProofComplexity.Clause.resolveLit`:
  propositional clause resolution over a variable or directed literal.
* `ProofComplexity.QResStep`, `ProofComplexity.IsQResDerivation`,
  `ProofComplexity.IsQResProof`, `ProofComplexity.IsQResRefutation`: Q-resolution (`Q-res`).
* `ProofComplexity.LDQResStep`, `ProofComplexity.IsLDQResDerivation`,
  `ProofComplexity.IsLDQResProof`, `ProofComplexity.IsLDQResRefutation`: Long-Distance
  Q-resolution (`LD-Q-res`).
* `ProofComplexity.PropResStep`, `ProofComplexity.IsPropResDerivation`,
  `ProofComplexity.IsPropResProof`, `ProofComplexity.IsPropResRefutation`: propositional
  resolution.
* `ProofComplexity.unsoundTautologyCounterexampleQCNF`: two-variable QCNF witness demonstrating
  that unrestricted universal tautologies violate soundness.

## Main results

* `PaperLib.ProofComplexity.Clause.universalReduce_subset`,
  `PaperLib.ProofComplexity.Clause.not_isTautological_universalReduce`,
  `PaperLib.ProofComplexity.Clause.universalReduce_idem`,
  `PaperLib.ProofComplexity.Clause.universalReduce_allExistential`: structural laws of universal
  reduction.
* `PaperLib.ProofComplexity.Clause.evalClause_resolve_of_eval_true`: semantic soundness of clause
  resolution.
* `ProofComplexity.not_isTautological_of_isQResDerivation`,
  `ProofComplexity.QResStep.toLDQResStep`, `ProofComplexity.IsQResDerivation.toLDQResDerivation`,
  `ProofComplexity.isQResDerivation_iff_isLDQResDerivation_nonTaut`: `Q-res` embeds into `LD-Q-res`
  and coincides with tautology-free `LD-Q-res`.
* `ProofComplexity.IsQResDerivation.append`, `ProofComplexity.IsLDQResDerivation.append`: closure
  of derivations under list concatenation.
* `ProofComplexity.IsPropResDerivation.toQResDerivation`,
  `ProofComplexity.IsPropResRefutation.toQResRefutation`,
  `ProofComplexity.IsPropResDerivation.entailsClause`,
  `ProofComplexity.IsPropResRefutation.isUnsatisfiable`: embedding and semantic soundness of
  propositional resolution.
* `ProofComplexity.unsoundTautologyCounterexample_reduction_and_level`: explicit refutation gap
  when the `LD-Q-res` quantifier-level condition is dropped.

## References

* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, J. ACM **12**
  (1965), no. 1, 23--41, `doi:10.1145/321250.321253`, Zbl 0139.12303.
* H. Kleine Büning, M. Karpinski, and A. Flögel, *Resolution for quantified Boolean formulas*,
  Inform. and Comput. **117** (1995), no. 1, 12--18, `doi:10.1006/inco.1995.1025`,
  Zbl 0828.68045.
* V. Balabanov and J.-H. R. Jiang, *Unified QBF certification and its applications*,
  Formal Methods Syst. Des. **41** (2012), no. 1, 45--65, `doi:10.1007/s10703-012-0152-6`,
  Zbl 1284.68516.
* O. Beyersdorff, L. Chew, and M. Janota, *New resolution-based QBF calculi and their proof
  complexity*, ACM Trans. Comput. Theory **11** (2019), no. 4, Art. 26,
  `doi:10.1145/3352155`, Zbl 1496.68362.
* J. Krajíček, *Proof Complexity*, Encyclopedia of Mathematics and its Applications, vol. 170,
  Cambridge University Press, 2019, `doi:10.1017/9781108242066`, ISBN 978-1-108-41684-9,
  Zbl 1532.03002.

## Tags

Q-resolution, long-distance Q-resolution, propositional resolution, QBF, proof complexity
-/

public section

namespace PaperLib.ProofComplexity

open BooleanFunction

/-! ### 1. Universal Reduction and Propositional Clause Resolution -/

namespace Clause

variable {n : ℕ}

/-- A literal `l ∈ C` is universally reducible in `C` relative to `Q` if `l` is universal and
strictly inner to every existential literal in `C`. -/
@[expose] def IsUniversallyReducible (Q : QuantifierPrefix n) (C : Clause n)
    (l : Literal n) : Prop :=
  l ∈ C ∧ Q.isUniversal l.var = true ∧
    ∀ x ∈ C, Q.isExistential x.var = true → Q.lv x.var < Q.lv l.var

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.IsUniversallyReducible`. -/
theorem isUniversallyReducible_def (Q : QuantifierPrefix n) (C : Clause n) (l : Literal n) :
    IsUniversallyReducible Q C l =
      (l ∈ C ∧ Q.isUniversal l.var = true ∧
        ∀ x ∈ C, Q.isExistential x.var = true → Q.lv x.var < Q.lv l.var) := rfl

/-- Characterization of `PaperLib.ProofComplexity.Clause.IsUniversallyReducible`. -/
@[grind =] theorem isUniversallyReducible_iff {Q : QuantifierPrefix n} {C : Clause n}
    {l : Literal n} :
    IsUniversallyReducible Q C l ↔
      l ∈ C ∧ Q.isUniversal l.var = true ∧
        ∀ x ∈ C, Q.isExistential x.var = true → Q.lv x.var < Q.lv l.var := Iff.rfl

/-- Decidability of `Clause.IsUniversallyReducible`. -/
instance instDecidableIsUniversallyReducible (Q : QuantifierPrefix n) (C : Clause n)
    (l : Literal n) : Decidable (IsUniversallyReducible Q C l) :=
  inferInstanceAs (Decidable (l ∈ C ∧ Q.isUniversal l.var = true ∧
    ∀ x ∈ C, Q.isExistential x.var = true → Q.lv x.var < Q.lv l.var))

/-- Universal reduction `red_Q(C)` removes all universally reducible literals from `C`. -/
@[expose] def universalReduce (Q : QuantifierPrefix n) (C : Clause n) : Clause n :=
  C.filter fun l ↦ ¬ IsUniversallyReducible Q C l

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.universalReduce`. -/
theorem universalReduce_def (Q : QuantifierPrefix n) (C : Clause n) :
    universalReduce Q C = C.filter fun l ↦ ¬ IsUniversallyReducible Q C l := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.Clause.universalReduce`. -/
@[grind =] theorem mem_universalReduce_iff {Q : QuantifierPrefix n} {C : Clause n}
    {l : Literal n} :
    l ∈ universalReduce Q C ↔
      l ∈ C ∧ (Q.isExistential l.var = true ∨
        ∃ x ∈ C, Q.isExistential x.var = true ∧ Q.lv l.var ≤ Q.lv x.var) := by
  rw [universalReduce_def, Finset.mem_filter, isUniversallyReducible_iff]
  constructor
  · rintro ⟨hl, hnot⟩
    refine ⟨hl, ?_⟩
    by_cases hex : Q.isExistential l.var = true
    · exact Or.inl hex
    · right
      have huniv : Q.isUniversal l.var = true := by
        rw [QuantifierPrefix.isUniversal_eq_not_isExistential, Bool.eq_false_iff.mpr hex]
        rfl
      push Not at hnot
      exact hnot hl huniv
  · rintro ⟨hl, hex | ⟨x, hxC, hxex, hxle⟩⟩
    · refine ⟨hl, fun ⟨_, huniv, _⟩ ↦ ?_⟩
      rw [QuantifierPrefix.isUniversal_eq_not_isExistential, hex] at huniv
      exact Bool.noConfusion huniv
    · exact ⟨hl, fun ⟨_, _, hlt⟩ ↦ Nat.not_lt_of_ge hxle (hlt x hxC hxex)⟩

/-- Universal reduction produces a subclause of the input clause. -/
theorem universalReduce_subset (Q : QuantifierPrefix n) (C : Clause n) :
    universalReduce Q C ⊆ C :=
  Finset.filter_subset _ C

/-- Universal reduction of the empty clause is empty. -/
@[simp] theorem universalReduce_empty (Q : QuantifierPrefix n) :
    universalReduce Q (∅ : Clause n) = ∅ := by
  simp [universalReduce_def]

/-- Universal reduction preserves existential literals identically. -/
theorem mem_universalReduce_of_isExistential {Q : QuantifierPrefix n} {C : Clause n}
    {l : Literal n} (hex : Q.isExistential l.var = true) :
    l ∈ universalReduce Q C ↔ l ∈ C := by
  rw [mem_universalReduce_iff]
  exact ⟨fun ⟨hl, _⟩ ↦ hl, fun hl ↦ ⟨hl, Or.inl hex⟩⟩

/-- Universal reduction preserves non-tautologicality. -/
theorem not_isTautological_universalReduce {Q : QuantifierPrefix n} {C : Clause n}
    (hC : ¬ C.IsTautological) : ¬ (universalReduce Q C).IsTautological :=
  fun htaut ↦ hC (isTautological_mono (universalReduce_subset Q C) htaut)

/-- Universal reduction is idempotent. -/
@[simp] theorem universalReduce_idem (Q : QuantifierPrefix n) (C : Clause n) :
    universalReduce Q (universalReduce Q C) = universalReduce Q C := by
  ext l
  simp only [mem_universalReduce_iff]
  constructor
  · rintro ⟨h, _⟩; exact h
  · rintro ⟨hl, hex | ⟨x, hxC, hxex, hxle⟩⟩
    · exact ⟨⟨hl, Or.inl hex⟩, Or.inl hex⟩
    · exact ⟨⟨hl, Or.inr ⟨x, hxC, hxex, hxle⟩⟩,
        Or.inr ⟨x, ⟨hxC, Or.inl hxex⟩, hxex, hxle⟩⟩

/-- Under a purely existential prefix, universal reduction is the identity. -/
@[simp] theorem universalReduce_allExistential (C : Clause n) :
    universalReduce (QuantifierPrefix.allExistential n) C = C := by
  ext l
  rw [mem_universalReduce_iff]
  exact ⟨fun ⟨hl, _⟩ ↦ hl, fun hl ↦ ⟨hl, Or.inl (by
    rw [QuantifierPrefix.isExistential_apply, QuantifierPrefix.allExistential_quant]; rfl)⟩⟩

/-- Propositional resolvent `C₁ ⋈_v C₂` removing positive `v` from `C₁` and negative `v` from
`C₂`. -/
@[expose] def resolve (C₁ C₂ : Clause n) (v : Fin n) : Clause n :=
  C₁.erase (Literal.mk v true) ∪ C₂.erase (Literal.mk v false)

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.resolve`. -/
theorem resolve_def (C₁ C₂ : Clause n) (v : Fin n) :
    resolve C₁ C₂ v = C₁.erase (Literal.mk v true) ∪ C₂.erase (Literal.mk v false) := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.Clause.resolve`. -/
@[simp, grind =] theorem mem_resolve_iff {C₁ C₂ : Clause n} {v : Fin n} {l : Literal n} :
    l ∈ resolve C₁ C₂ v ↔
      (l ∈ C₁ ∧ l ≠ Literal.mk v true) ∨ (l ∈ C₂ ∧ l ≠ Literal.mk v false) := by
  simp [resolve_def, Finset.mem_union, Finset.mem_erase, and_comm]

/-- Resolving two clauses over `v` when `v` occurs positively in `C₁` and negatively in `C₂` is
semantically sound with respect to every total Boolean assignment. -/
theorem evalClause_resolve_of_eval_true {C₁ C₂ : Clause n} {v : Fin n}
    (_hv1 : Literal.mk v true ∈ C₁) (_hv2 : Literal.mk v false ∈ C₂) {σ : Fin n → Bool}
    (h1 : evalClause C₁ σ = true) (h2 : evalClause C₂ σ = true) :
    evalClause (resolve C₁ C₂ v) σ = true := by
  obtain ⟨l₁, hl1C, hl1val⟩ := evalClause_eq_true_iff.mp h1
  obtain ⟨l₂, hl2C, hl2val⟩ := evalClause_eq_true_iff.mp h2
  by_cases heq1 : l₁ = Literal.mk v true
  · subst heq1
    have hne2 : l₂ ≠ Literal.mk v false := by
      rintro rfl
      simp only [Literal.eval_mk_true, Literal.eval_mk_false] at hl1val hl2val
      simp [hl1val] at hl2val
    exact evalClause_eq_true_iff.mpr
      ⟨l₂, mem_resolve_iff.mpr (Or.inr ⟨hl2C, hne2⟩), hl2val⟩
  · exact evalClause_eq_true_iff.mpr
      ⟨l₁, mem_resolve_iff.mpr (Or.inl ⟨hl1C, heq1⟩), hl1val⟩

/-- Polarity-directed resolvent removing literal `l` from `C₁` and `l.negate` from `C₂`. -/
@[expose] def resolveLit (C₁ C₂ : Clause n) (l : Literal n) : Clause n :=
  C₁.erase l ∪ C₂.erase l.negate

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.resolveLit`. -/
theorem resolveLit_def (C₁ C₂ : Clause n) (l : Literal n) :
    resolveLit C₁ C₂ l = C₁.erase l ∪ C₂.erase l.negate := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.Clause.resolveLit`. -/
@[simp, grind =] theorem mem_resolveLit_iff {C₁ C₂ : Clause n} {l l' : Literal n} :
    l' ∈ resolveLit C₁ C₂ l ↔ (l' ∈ C₁ ∧ l' ≠ l) ∨ (l' ∈ C₂ ∧ l' ≠ l.negate) := by
  simp [resolveLit_def, Finset.mem_union, Finset.mem_erase, and_comm]

/-- When `l` has positive polarity, `resolveLit C₁ C₂ l` equals `resolve C₁ C₂ l.var`. -/
theorem resolveLit_eq_resolve_true (C₁ C₂ : Clause n) {l : Literal n} (hl : l.polarity = true) :
    resolveLit C₁ C₂ l = resolve C₁ C₂ l.var := by
  rcases l with ⟨v, p⟩; cases p
  · exact Bool.noConfusion hl
  · rfl

/-- When `l` has negative polarity, `resolveLit C₁ C₂ l` equals `resolve C₂ C₁ l.var`. -/
theorem resolveLit_eq_resolve_false (C₁ C₂ : Clause n) {l : Literal n} (hl : l.polarity = false) :
    resolveLit C₁ C₂ l = resolve C₂ C₁ l.var := by
  rcases l with ⟨v, p⟩; cases p
  · exact Finset.union_comm _ _
  · exact Bool.noConfusion hl

end Clause

namespace CNF

variable {n : ℕ}

/-- Applies universal reduction `red_Q` to every clause of a CNF formula `φ`. -/
@[expose] def universalReduce (Q : QuantifierPrefix n) (φ : CNF n) : CNF n :=
  φ.image (Clause.universalReduce Q)

/-- Definitional unfolding of `PaperLib.ProofComplexity.CNF.universalReduce`. -/
theorem universalReduce_def (Q : QuantifierPrefix n) (φ : CNF n) :
    universalReduce Q φ = φ.image (Clause.universalReduce Q) := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.CNF.universalReduce`. -/
@[grind =] theorem mem_universalReduce_iff {Q : QuantifierPrefix n} {φ : CNF n}
    {C : Clause n} :
    C ∈ universalReduce Q φ ↔ ∃ D ∈ φ, Clause.universalReduce Q D = C := by
  rw [universalReduce_def, Finset.mem_image]

end CNF

end PaperLib.ProofComplexity

namespace ProofComplexity

open BooleanFunction PaperLib.ProofComplexity

/-! ### 2. Q-Resolution and Long-Distance Q-Resolution -/

/-- Single inference step in Q-resolution (`Q-res`, Kleine Büning--Karpinski--Flögel 1995). -/
@[expose] def QResStep (Φ : QCNF) (prev : List (Clause Φ.numVars))
    (C : Clause Φ.numVars) : Prop :=
  C ∈ Φ.matrix ∨
    (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
      Φ.qprefix.isExistential v = true ∧
      Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
      C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological) ∨
    (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁)

/-- Definitional unfolding of `ProofComplexity.QResStep`. -/
theorem qResStep_def (Φ : QCNF) (prev : List (Clause Φ.numVars)) (C : Clause Φ.numVars) :
    QResStep Φ prev C =
      (C ∈ Φ.matrix ∨
        (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
          Φ.qprefix.isExistential v = true ∧
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological) ∨
        (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁)) := rfl

/-- Characterization of `ProofComplexity.QResStep`. -/
@[grind =] theorem qResStep_iff {Φ : QCNF} {prev : List (Clause Φ.numVars)}
    {C : Clause Φ.numVars} :
    QResStep Φ prev C ↔
      C ∈ Φ.matrix ∨
        (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
          Φ.qprefix.isExistential v = true ∧
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological) ∨
        (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁) := Iff.rfl

/-- A list of clauses `π` is a valid `Q-res` derivation from `Φ` when every step follows
`QResStep`. -/
@[expose] def IsQResDerivation (Φ : QCNF) (π : List (Clause Φ.numVars)) : Prop :=
  ∀ i : ℕ, (hi : i < π.length) → QResStep Φ (π.take i) π[i]

/-- Definitional unfolding of `ProofComplexity.IsQResDerivation`. -/
theorem isQResDerivation_def (Φ : QCNF) (π : List (Clause Φ.numVars)) :
    IsQResDerivation Φ π =
      ∀ i : ℕ, (hi : i < π.length) → QResStep Φ (π.take i) π[i] := rfl

/-- Characterization of `ProofComplexity.IsQResDerivation`. -/
@[grind =] theorem isQResDerivation_iff {Φ : QCNF} {π : List (Clause Φ.numVars)} :
    IsQResDerivation Φ π ↔
      ∀ i : ℕ, (hi : i < π.length) → QResStep Φ (π.take i) π[i] := Iff.rfl

/-- `π` is a `Q-res` proof of clause `C` from `Φ` if it is a derivation ending with `C`. -/
@[expose] def IsQResProof (Φ : QCNF) (C : Clause Φ.numVars)
    (π : List (Clause Φ.numVars)) : Prop :=
  IsQResDerivation Φ π ∧ π.getLast? = some C

/-- Definitional unfolding of `ProofComplexity.IsQResProof`. -/
theorem isQResProof_def (Φ : QCNF) (C : Clause Φ.numVars) (π : List (Clause Φ.numVars)) :
    IsQResProof Φ C π = (IsQResDerivation Φ π ∧ π.getLast? = some C) := rfl

/-- Characterization of `ProofComplexity.IsQResProof`. -/
@[grind =] theorem isQResProof_iff {Φ : QCNF} {C : Clause Φ.numVars}
    {π : List (Clause Φ.numVars)} :
    IsQResProof Φ C π ↔ IsQResDerivation Φ π ∧ π.getLast? = some C := Iff.rfl

/-- A `Q-res` refutation of `Φ` is a `Q-res` proof of the empty clause `∅`. -/
@[expose] def IsQResRefutation (Φ : QCNF) (π : List (Clause Φ.numVars)) : Prop :=
  IsQResProof Φ ∅ π

/-- Definitional unfolding of `ProofComplexity.IsQResRefutation`. -/
theorem isQResRefutation_def (Φ : QCNF) (π : List (Clause Φ.numVars)) :
    IsQResRefutation Φ π = IsQResProof Φ ∅ π := rfl

/-- Characterization of `ProofComplexity.IsQResRefutation`. -/
@[simp, grind =] theorem isQResRefutation_iff {Φ : QCNF} {π : List (Clause Φ.numVars)} :
    IsQResRefutation Φ π ↔ IsQResProof Φ ∅ π := Iff.rfl

/-- Every clause in a `Q-res` derivation is non-tautological. -/
theorem not_isTautological_of_isQResDerivation {Φ : QCNF} {π : List (Clause Φ.numVars)}
    (hπ : IsQResDerivation Φ π) : ∀ C ∈ π, ¬ C.IsTautological := by
  intro C hC
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases hπ i hi with hax | ⟨C₁, _, C₂, _, v, _, _, _, _, hnt⟩ | ⟨C₁, h1, heq⟩
    · exact Φ.nonTautological _ hax
    · exact hnt
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
      simp only [List.length_take, lt_min_iff] at hj
      rw [heq, List.getElem_take]
      exact Clause.not_isTautological_universalReduce
        (ih j hj.1 hj.2 (List.getElem_mem hj.2))

/-- Single inference step in Long-Distance Q-resolution (`LD-Q-res`, Zhang--Malik 2002;
Balabanov--Jiang 2012). -/
@[expose] def LDQResStep (Φ : QCNF) (prev : List (Clause Φ.numVars))
    (C : Clause Φ.numVars) : Prop :=
  C ∈ Φ.matrix ∨
    (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
      Φ.qprefix.isExistential v = true ∧
      Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
      C = Clause.resolve C₁ C₂ v ∧
      ∀ w : Fin Φ.numVars, Literal.mk w true ∈ C → Literal.mk w false ∈ C →
        Φ.qprefix.isUniversal w = true ∧
          ((w ∈ C₁.vars ∧ w ∈ C₂.vars) → Φ.qprefix.lv v < Φ.qprefix.lv w)) ∨
    (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁)

/-- Definitional unfolding of `ProofComplexity.LDQResStep`. -/
theorem ldqResStep_def (Φ : QCNF) (prev : List (Clause Φ.numVars))
    (C : Clause Φ.numVars) :
    LDQResStep Φ prev C =
      (C ∈ Φ.matrix ∨
        (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
          Φ.qprefix.isExistential v = true ∧
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧
          ∀ w : Fin Φ.numVars, Literal.mk w true ∈ C → Literal.mk w false ∈ C →
            Φ.qprefix.isUniversal w = true ∧
              ((w ∈ C₁.vars ∧ w ∈ C₂.vars) → Φ.qprefix.lv v < Φ.qprefix.lv w)) ∨
        (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁)) := rfl

/-- Characterization of `ProofComplexity.LDQResStep`. -/
@[grind =] theorem ldqResStep_iff {Φ : QCNF} {prev : List (Clause Φ.numVars)}
    {C : Clause Φ.numVars} :
    LDQResStep Φ prev C ↔
      C ∈ Φ.matrix ∨
        (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin Φ.numVars,
          Φ.qprefix.isExistential v = true ∧
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧
          ∀ w : Fin Φ.numVars, Literal.mk w true ∈ C → Literal.mk w false ∈ C →
            Φ.qprefix.isUniversal w = true ∧
              ((w ∈ C₁.vars ∧ w ∈ C₂.vars) → Φ.qprefix.lv v < Φ.qprefix.lv w)) ∨
        (∃ C₁ ∈ prev, C = Clause.universalReduce Φ.qprefix C₁) := Iff.rfl

/-- A list of clauses `π` is a valid `LD-Q-res` derivation from `Φ` when every step follows
`LDQResStep`. -/
@[expose] def IsLDQResDerivation (Φ : QCNF) (π : List (Clause Φ.numVars)) : Prop :=
  ∀ i : ℕ, (hi : i < π.length) → LDQResStep Φ (π.take i) π[i]

/-- Definitional unfolding of `ProofComplexity.IsLDQResDerivation`. -/
theorem isLDQResDerivation_def (Φ : QCNF) (π : List (Clause Φ.numVars)) :
    IsLDQResDerivation Φ π =
      ∀ i : ℕ, (hi : i < π.length) → LDQResStep Φ (π.take i) π[i] := rfl

/-- Characterization of `ProofComplexity.IsLDQResDerivation`. -/
@[grind =] theorem isLDQResDerivation_iff {Φ : QCNF} {π : List (Clause Φ.numVars)} :
    IsLDQResDerivation Φ π ↔
      ∀ i : ℕ, (hi : i < π.length) → LDQResStep Φ (π.take i) π[i] := Iff.rfl

/-- `π` is an `LD-Q-res` proof of clause `C` from `Φ` if it is an `LD-Q-res` derivation ending
with `C`. -/
@[expose] def IsLDQResProof (Φ : QCNF) (C : Clause Φ.numVars)
    (π : List (Clause Φ.numVars)) : Prop :=
  IsLDQResDerivation Φ π ∧ π.getLast? = some C

/-- Definitional unfolding of `ProofComplexity.IsLDQResProof`. -/
theorem isLDQResProof_def (Φ : QCNF) (C : Clause Φ.numVars)
    (π : List (Clause Φ.numVars)) :
    IsLDQResProof Φ C π = (IsLDQResDerivation Φ π ∧ π.getLast? = some C) := rfl

/-- Characterization of `ProofComplexity.IsLDQResProof`. -/
@[grind =] theorem isLDQResProof_iff {Φ : QCNF} {C : Clause Φ.numVars}
    {π : List (Clause Φ.numVars)} :
    IsLDQResProof Φ C π ↔ IsLDQResDerivation Φ π ∧ π.getLast? = some C := Iff.rfl

/-- An `LD-Q-res` refutation of `Φ` is an `LD-Q-res` proof of the empty clause `∅`. -/
@[expose] def IsLDQResRefutation (Φ : QCNF) (π : List (Clause Φ.numVars)) : Prop :=
  IsLDQResProof Φ ∅ π

/-- Definitional unfolding of `ProofComplexity.IsLDQResRefutation`. -/
theorem isLDQResRefutation_def (Φ : QCNF) (π : List (Clause Φ.numVars)) :
    IsLDQResRefutation Φ π = IsLDQResProof Φ ∅ π := rfl

/-- Characterization of `ProofComplexity.IsLDQResRefutation`. -/
@[simp, grind =] theorem isLDQResRefutation_iff {Φ : QCNF} {π : List (Clause Φ.numVars)} :
    IsLDQResRefutation Φ π ↔ IsLDQResProof Φ ∅ π := Iff.rfl

/-- Every `Q-res` step is also a valid `LD-Q-res` step. -/
theorem QResStep.toLDQResStep {Φ : QCNF} {prev : List (Clause Φ.numVars)}
    {C : Clause Φ.numVars} (h : QResStep Φ prev C) : LDQResStep Φ prev C := by
  rcases h with hax | ⟨C₁, h1, C₂, h2, v, hv, hp, hn, rfl, hnt⟩ | ⟨C₁, h1, rfl⟩
  · exact Or.inl hax
  · refine Or.inr (Or.inl ⟨C₁, h1, C₂, h2, v, hv, hp, hn, rfl, fun w hwp hwn ↦ ?_⟩)
    exact absurd ⟨w, hwp, hwn⟩ hnt
  · exact Or.inr (Or.inr ⟨C₁, h1, rfl⟩)

/-- Every `Q-res` derivation is a valid `LD-Q-res` derivation. -/
theorem IsQResDerivation.toLDQResDerivation {Φ : QCNF} {π : List (Clause Φ.numVars)}
    (hπ : IsQResDerivation Φ π) : IsLDQResDerivation Φ π :=
  fun i hi ↦ (hπ i hi).toLDQResStep

/-- Every `Q-res` proof is a valid `LD-Q-res` proof. -/
theorem IsQResProof.toLDQResProof {Φ : QCNF} {C : Clause Φ.numVars}
    {π : List (Clause Φ.numVars)} (hπ : IsQResProof Φ C π) : IsLDQResProof Φ C π :=
  ⟨hπ.1.toLDQResDerivation, hπ.2⟩

/-- Every `Q-res` refutation is a valid `LD-Q-res` refutation. -/
theorem IsQResRefutation.toLDQResRefutation {Φ : QCNF} {π : List (Clause Φ.numVars)}
    (hπ : IsQResRefutation Φ π) : IsLDQResRefutation Φ π :=
  IsQResProof.toLDQResProof hπ

/-- An `LD-Q-res` derivation without tautological clauses is a valid `Q-res` derivation. -/
theorem isQResDerivation_iff_isLDQResDerivation_nonTaut {Φ : QCNF}
    {π : List (Clause Φ.numVars)} :
    IsQResDerivation Φ π ↔ IsLDQResDerivation Φ π ∧ ∀ C ∈ π, ¬ C.IsTautological := by
  constructor
  · intro hπ
    exact ⟨hπ.toLDQResDerivation, not_isTautological_of_isQResDerivation hπ⟩
  · rintro ⟨hπ, hnt⟩ i hi
    rcases hπ i hi with hax | ⟨C₁, h1, C₂, h2, v, hv, hp, hn, heq, _⟩ | ⟨C₁, h1, heq⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl ⟨C₁, h1, C₂, h2, v, hv, hp, hn, heq,
        hnt _ (List.getElem_mem hi)⟩)
    · exact Or.inr (Or.inr ⟨C₁, h1, heq⟩)

private lemma derivation_append {α : Type*} {Step : List α → α → Prop}
    (hmono : ∀ {xs ys : List α}, (∀ w ∈ xs, w ∈ ys) → ∀ {z}, Step xs z → Step ys z)
    {π₁ π₂ : List α}
    (h₁ : ∀ (i : ℕ) (_ : i < π₁.length), Step (π₁.take i) π₁[i])
    (h₂ : ∀ (i : ℕ) (_ : i < π₂.length), Step (π₂.take i) π₂[i]) :
    ∀ (i : ℕ) (_ : i < (π₁ ++ π₂).length), Step ((π₁ ++ π₂).take i) (π₁ ++ π₂)[i] := by
  intro i hi
  by_cases hi1 : i < π₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hi1), List.getElem_append_left hi1]
    exact h₁ i hi1
  · have hle : π₁.length ≤ i := Nat.le_of_not_lt hi1
    have hi2 : i - π₁.length < π₂.length := by rw [List.length_append] at hi; omega
    rw [List.take_append, List.getElem_append_right hle]
    exact hmono (fun _ hw ↦ List.mem_append_right _ hw) (h₂ (i - π₁.length) hi2)

/-- Appending two `Q-res` derivations yields a `Q-res` derivation. -/
theorem IsQResDerivation.append {Φ : QCNF} {π₁ π₂ : List (Clause Φ.numVars)}
    (h₁ : IsQResDerivation Φ π₁) (h₂ : IsQResDerivation Φ π₂) :
    IsQResDerivation Φ (π₁ ++ π₂) := by
  refine derivation_append (fun hsub z hz ↦ ?_) h₁ h₂
  rcases hz with hax | ⟨C₁, h1, C₂, h2, v, hv, hp, hn, heq, hnt⟩ | ⟨C₁, h1, heq⟩
  · exact Or.inl hax
  · exact Or.inr (Or.inl ⟨C₁, hsub C₁ h1, C₂, hsub C₂ h2, v, hv, hp, hn, heq, hnt⟩)
  · exact Or.inr (Or.inr ⟨C₁, hsub C₁ h1, heq⟩)

/-- Appending two `LD-Q-res` derivations yields an `LD-Q-res` derivation. -/
theorem IsLDQResDerivation.append {Φ : QCNF} {π₁ π₂ : List (Clause Φ.numVars)}
    (h₁ : IsLDQResDerivation Φ π₁) (h₂ : IsLDQResDerivation Φ π₂) :
    IsLDQResDerivation Φ (π₁ ++ π₂) := by
  refine derivation_append (fun hsub z hz ↦ ?_) h₁ h₂
  rcases hz with hax | ⟨C₁, h1, C₂, h2, v, hv, hp, hn, heq, hld⟩ | ⟨C₁, h1, heq⟩
  · exact Or.inl hax
  · exact Or.inr (Or.inl ⟨C₁, hsub C₁ h1, C₂, hsub C₂ h2, v, hv, hp, hn, heq, hld⟩)
  · exact Or.inr (Or.inr ⟨C₁, hsub C₁ h1, heq⟩)

/-! ### 3. Propositional Resolution and Embedding -/

/-- Single step in propositional resolution (`resolution`) on a CNF formula `φ`. -/
@[expose] def PropResStep {n : ℕ} (φ : CNF n) (prev : List (Clause n)) (C : Clause n) : Prop :=
  C ∈ φ ∨
    ∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin n,
      Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
      C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological

/-- Definitional unfolding of `ProofComplexity.PropResStep`. -/
theorem propResStep_def {n : ℕ} (φ : CNF n) (prev : List (Clause n)) (C : Clause n) :
    PropResStep φ prev C =
      (C ∈ φ ∨
        ∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin n,
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological) := rfl

/-- Characterization of `ProofComplexity.PropResStep`. -/
@[grind =] theorem propResStep_iff {n : ℕ} {φ : CNF n} {prev : List (Clause n)}
    {C : Clause n} :
    PropResStep φ prev C ↔
      C ∈ φ ∨
        ∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ v : Fin n,
          Literal.mk v true ∈ C₁ ∧ Literal.mk v false ∈ C₂ ∧
          C = Clause.resolve C₁ C₂ v ∧ ¬ C.IsTautological := Iff.rfl

/-- A list of clauses `π` is a propositional resolution derivation from `φ`. -/
@[expose] def IsPropResDerivation {n : ℕ} (φ : CNF n) (π : List (Clause n)) : Prop :=
  ∀ i : ℕ, (hi : i < π.length) → PropResStep φ (π.take i) π[i]

/-- Definitional unfolding of `ProofComplexity.IsPropResDerivation`. -/
theorem isPropResDerivation_def {n : ℕ} (φ : CNF n) (π : List (Clause n)) :
    IsPropResDerivation φ π =
      ∀ i : ℕ, (hi : i < π.length) → PropResStep φ (π.take i) π[i] := rfl

/-- A propositional resolution proof of clause `C` from `φ`. -/
@[expose] def IsPropResProof {n : ℕ} (φ : CNF n) (C : Clause n) (π : List (Clause n)) : Prop :=
  IsPropResDerivation φ π ∧ π.getLast? = some C

/-- Definitional unfolding of `ProofComplexity.IsPropResProof`. -/
theorem isPropResProof_def {n : ℕ} (φ : CNF n) (C : Clause n) (π : List (Clause n)) :
    IsPropResProof φ C π = (IsPropResDerivation φ π ∧ π.getLast? = some C) := rfl

/-- A propositional resolution refutation of `φ`. -/
@[expose] def IsPropResRefutation {n : ℕ} (φ : CNF n) (π : List (Clause n)) : Prop :=
  IsPropResProof φ ∅ π

/-- Definitional unfolding of `ProofComplexity.IsPropResRefutation`. -/
theorem isPropResRefutation_def {n : ℕ} (φ : CNF n) (π : List (Clause n)) :
    IsPropResRefutation φ π = IsPropResProof φ ∅ π := rfl

/-- Every propositional resolution derivation is a `Q-res` derivation on `QCNF.ofPropCNF n φ`. -/
theorem IsPropResDerivation.toQResDerivation {n : ℕ} {φ : CNF n}
    (hφ : ∀ C ∈ φ, ¬ C.IsTautological) {π : List (Clause n)}
    (hπ : IsPropResDerivation φ π) :
    IsQResDerivation (QCNF.ofPropCNF n φ) π := by
  intro i hi
  rcases hπ i hi with hax | ⟨C₁, h1, C₂, h2, v, hp, hn, heq, hnt⟩
  · exact Or.inl (QCNF.mem_ofPropCNF_matrix.mpr ⟨hax, hφ _ hax⟩)
  · refine Or.inr (Or.inl ⟨C₁, h1, C₂, h2, v, ?_, hp, hn, heq, hnt⟩)
    simp only [QuantifierPrefix.isExistential_apply, QCNF.ofPropCNF_def,
      QuantifierPrefix.allExistential_quant]
    rfl

/-- Every propositional resolution refutation yields a `Q-res` refutation of
`QCNF.ofPropCNF n φ`. -/
theorem IsPropResRefutation.toQResRefutation {n : ℕ} {φ : CNF n}
    (hφ : ∀ C ∈ φ, ¬ C.IsTautological) {π : List (Clause n)}
    (hπ : IsPropResRefutation φ π) :
    IsQResRefutation (QCNF.ofPropCNF n φ) π :=
  ⟨hπ.1.toQResDerivation hφ, hπ.2⟩

/-- Soundness of propositional resolution: every derived clause is semantically entailed by `φ`. -/
theorem IsPropResDerivation.entailsClause {n : ℕ} {φ : CNF n} {π : List (Clause n)}
    (hπ : IsPropResDerivation φ π) : ∀ C ∈ π, φ.EntailsClause C := by
  intro C hC
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases hπ i hi with hax | ⟨C₁, h1, C₂, h2, v, hp, hn, heq, _⟩
    · exact fun σ hσ ↦ hσ _ hax
    · obtain ⟨j₁, hj1, hj1eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨j₂, hj2, hj2eq⟩ := List.mem_iff_getElem.mp h2
      simp only [List.length_take, lt_min_iff] at hj1 hj2
      rw [List.getElem_take] at hj1eq hj2eq
      rw [heq]
      intro σ hσ
      have ih1 := ih j₁ hj1.1 hj1.2 (List.getElem_mem hj1.2) σ hσ
      have ih2 := ih j₂ hj2.1 hj2.2 (List.getElem_mem hj2.2) σ hσ
      rw [hj1eq] at ih1
      rw [hj2eq] at ih2
      exact Clause.evalClause_resolve_of_eval_true hp hn ih1 ih2

/-- Any CNF admitting a propositional resolution refutation is unsatisfiable. -/
theorem IsPropResRefutation.isUnsatisfiable {n : ℕ} {φ : CNF n} {π : List (Clause n)}
    (hπ : IsPropResRefutation φ π) : φ.IsUnsatisfiable := by
  have hmem : (∅ : Clause n) ∈ π := List.mem_of_getLast? hπ.2
  have hent := hπ.1.entailsClause ∅ hmem
  rintro ⟨σ, hσ⟩
  have h := hent σ hσ
  simp at h

/-! ### 4. Unsoundness Counterexample for Unrestricted Universal Tautologies -/

/-- Witness QCNF `∀ u ∃ x · (u ∨ ¬x) ∧ (¬u ∨ x)` demonstrating that allowing unrestricted universal
tautologies in resolution is unsound. -/
@[expose] def unsoundTautologyCounterexampleQCNF : QCNF where
  numVars := 2
  qprefix :=
    QuantifierPrefix.ofBlocks [(.forall, {0}), (.exists, {1})]
      (by simp)
      (fun v ↦ by fin_cases v <;> simp)
  matrix :=
    { {Literal.mk 0 true, Literal.mk 1 false},
      {Literal.mk 0 false, Literal.mk 1 true} }
  nonTautological := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      rintro ⟨v, hp, hn⟩ <;>
      fin_cases v <;>
      simp at hp hn

/-- Definitional unfolding of `ProofComplexity.unsoundTautologyCounterexampleQCNF`. -/
theorem unsoundTautologyCounterexampleQCNF_def :
    unsoundTautologyCounterexampleQCNF =
      { numVars := 2
        qprefix :=
          QuantifierPrefix.ofBlocks [(.forall, {0}), (.exists, {1})]
            (by simp)
            (fun v ↦ by fin_cases v <;> simp)
        matrix :=
          { {Literal.mk 0 true, Literal.mk 1 false},
            {Literal.mk 0 false, Literal.mk 1 true} }
        nonTautological := by
          intro C hC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;>
            rintro ⟨v, hp, hn⟩ <;>
            fin_cases v <;>
            simp at hp hn } := rfl

private lemma unsoundCounterexample_qprefix_quant0 :
    unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨0, by decide⟩ = .forall := by
  simpa [unsoundTautologyCounterexampleQCNF] using
    QuantifierPrefix.ofBlocks_quant (n := 2) [(.forall, {0}), (.exists, {1})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.forall, {0})) (by simp) (by simp)

private lemma unsoundCounterexample_qprefix_quant1 :
    unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨1, by decide⟩ = .exists := by
  simpa [unsoundTautologyCounterexampleQCNF] using
    QuantifierPrefix.ofBlocks_quant (n := 2) [(.forall, {0}), (.exists, {1})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.exists, {1})) (by simp) (by simp)

private lemma unsoundCounterexample_qprefix_lv_lt :
    unsoundTautologyCounterexampleQCNF.qprefix.lv ⟨0, by decide⟩ <
      unsoundTautologyCounterexampleQCNF.qprefix.lv ⟨1, by decide⟩ := by
  simpa [unsoundTautologyCounterexampleQCNF] using
    QuantifierPrefix.ofBlocks_lv_lt_of_quant_ne (n := 2) [(.forall, {0}), (.exists, {1})]
      (by simp) (fun v ↦ by fin_cases v <;> simp)
      (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
      (by simp) (by simp) (by
        have hq0 := unsoundCounterexample_qprefix_quant0
        have hq1 := unsoundCounterexample_qprefix_quant1
        change unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨0, by decide⟩ ≠
          unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨1, by decide⟩
        rw [hq0, hq1]; decide)

private lemma unsoundCounterexample_isExistential_iff
    (v : Fin unsoundTautologyCounterexampleQCNF.numVars) :
    unsoundTautologyCounterexampleQCNF.qprefix.isExistential v = true ↔ v = ⟨1, by decide⟩ := by
  rw [QuantifierPrefix.isExistential_apply]
  fin_cases v
  · rw [show unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨0, by decide⟩ = .forall from
      unsoundCounterexample_qprefix_quant0]
    decide
  · rw [show unsoundTautologyCounterexampleQCNF.qprefix.quant ⟨1, by decide⟩ = .exists from
      unsoundCounterexample_qprefix_quant1]
    decide

/-- In `unsoundTautologyCounterexampleQCNF`, resolving `(¬u ∨ x)` and `(u ∨ ¬x)` over `x` and
applying universal reduction yields the empty clause, even though `lv(u) < lv(x)` violates the
Long-Distance Q-resolution side condition. -/
theorem unsoundTautologyCounterexample_reduction_and_level :
    Clause.universalReduce unsoundTautologyCounterexampleQCNF.qprefix
      (Clause.resolve
        {Literal.mk ⟨0, by decide⟩ false, Literal.mk ⟨1, by decide⟩ true}
        {Literal.mk ⟨0, by decide⟩ true, Literal.mk ⟨1, by decide⟩ false}
        ⟨1, by decide⟩) = ∅ ∧
    unsoundTautologyCounterexampleQCNF.qprefix.lv ⟨0, by decide⟩ <
      unsoundTautologyCounterexampleQCNF.qprefix.lv ⟨1, by decide⟩ := by
  refine ⟨?_, unsoundCounterexample_qprefix_lv_lt⟩
  have hres :
      Clause.resolve
        ({Literal.mk ⟨0, by decide⟩ false, Literal.mk ⟨1, by decide⟩ true} :
          Clause unsoundTautologyCounterexampleQCNF.numVars)
        ({Literal.mk ⟨0, by decide⟩ true, Literal.mk ⟨1, by decide⟩ false} :
          Clause unsoundTautologyCounterexampleQCNF.numVars)
        (⟨1, by decide⟩ : Fin unsoundTautologyCounterexampleQCNF.numVars) =
      ({Literal.mk ⟨0, by decide⟩ false, Literal.mk ⟨0, by decide⟩ true} :
        Clause unsoundTautologyCounterexampleQCNF.numVars) := by
    ext ⟨v, p⟩
    rw [Clause.mem_resolve_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> cases p <;> decide
  rw [hres]
  ext l
  rw [Clause.mem_universalReduce_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | rfl) <;>
  · rw [unsoundCounterexample_isExistential_iff]
    rintro (h | ⟨x, hx, hxex, _⟩)
    · exact absurd h (by decide)
    · rw [unsoundCounterexample_isExistential_iff] at hxex
      rcases hx with rfl | rfl <;> exact absurd hxex (by decide)

end ProofComplexity
