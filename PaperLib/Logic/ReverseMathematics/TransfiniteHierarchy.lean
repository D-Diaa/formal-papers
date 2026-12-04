/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.PositiveOperator

import Mathlib.Tactic.FinCases

/-!
# Transfinite Arithmetical Hierarchies, $\mathsf{ATR}_0$, and Avigad's Theorem

This module formalizes restricted hierarchies and hierarchy pre-unions along coded binary relations,
transfinite arithmetical hierarchies, $\omega$-models of arithmetical transfinite recursion
($\mathsf{ATR}_0$), Avigad's theorem ($\mathsf{FP} \implies \mathsf{ATR}_0$), height-$1$ fixed-point
realization, and Bourbaki–Witt stage-hierarchy realization of Knaster–Tarski least fixed points in
$\mathsf{ATR}_0$, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- restricted hierarchies `hierarchyBelow` ($H_{<b}^R$), hierarchy pre-unions `hierarchyPreUnion`
  ($H_{<b}^{R, \cup}$), transfinite arithmetical hierarchies `IsTransfiniteHierarchy` along $R$ for
  binary step formulas $\theta$, base and two-stage witnesses, and $\mathsf{ATR}_0$ $\omega$-models
  `IsATR0Model`;
- polarity-indexed positive/negative approximations `approxFormula`, inductive polarity consistency,
  the multiplexed positive operator `avigadJoinFormula`, Avigad's theorem `IsFPModel.isATR0Model`
  ($\mathsf{FP} \implies \mathsf{ATR}_0$), the stepped operator formula `stepFormula`, and
  height-$1$ fixed-point realization (`IsFPModel.exists_heightOne_stepFormula_hierarchy`);
- evaluation of `stepFormula` hierarchies along the Bourbaki–Witt stage relation `operatorStageRel`
  recovering `operatorPreStage` at odd stages $2x + 1$ and `operatorStageUnion` /
  `PosArithFormula.lfp` at top stage $0$, deducing least-fixed-point membership and
  `IsATR0Model.isFPModel_of_operatorStageRel_mem`, together with nontrivial positive and negative
  $\mathsf{ATR}_0$ $\omega$-model witnesses.

## Main definitions

* `hierarchyBelow`: restricted hierarchy $H_{<b}^R$ below stage $b$ along coded relation $R$.
* `hierarchyPreUnion`: hierarchy pre-union $H_{<b}^{R, \cup} = \bigcup_{a \prec_R b} (H)_a$.
* `IsTransfiniteHierarchy`: transfinite arithmetical hierarchy along $R$ for binary step formula
  $\theta$ and parameters $Y$.
* `twoStageStepFormula`: canonical two-stage arithmetical step formula propagating $\{0\}$ from
  stage $0$ to stage $1$.
* `IsATR0Model`: $\omega$-models $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ satisfying
  arithmetical transfinite recursion ($\mathsf{ATR}_0$).
* `approxFormula`: polarity-indexed $W$-positive negation-normal-form approximation.
* `avigadJoinFormula`: unary $W$-positive formula multiplexing positive and negative approximations.
* `stepFormula`: stepped hierarchy formula realizing positive operator stages.

## Main results

* `hierarchyPreUnion_eq_biUnion_cantorSection`, `IsACA0Model.hierarchyBelow_mem`: pre-union
  representation and $\mathsf{ACA}_0$ closure of restricted hierarchies.
* `isTransfiniteHierarchy_bot_empty`, `not_isTransfiniteHierarchy_bot_univ`,
  `isTransfiniteHierarchy_pair_zero_one`: base and two-stage hierarchy witnesses.
* `IsATR0Model.isACA0Model`, `IsATR0Model.exists_transfiniteHierarchy`: elementary properties of
  $\mathsf{ATR}_0$ $\omega$-models.
* `holds_approxFormula_iff`, `IsFPModel.exists_transfiniteHierarchy`, `IsFPModel.isATR0Model`:
  inductive polarity consistency and Avigad's theorem ($\mathsf{FP} \implies \mathsf{ATR}_0$).
* `IsTransfiniteHierarchy.cantorSection_stepFormula_posEven`,
  `IsTransfiniteHierarchy.cantorSection_stepFormula_of_not_posEven`,
  `IsFPModel.exists_heightOne_stepFormula_hierarchy`: stepped section evaluation and height-$1$
  fixed-point realization.
* `IsTransfiniteHierarchy.hierarchyPreUnion_operatorStageRel_odd`,
  `IsTransfiniteHierarchy.cantorSection_operatorStageRel_odd`,
  `IsTransfiniteHierarchy.hierarchyPreUnion_operatorStageRel_zero`,
  `IsTransfiniteHierarchy.cantorSection_operatorStageRel_zero_eq_lfp`,
  `IsATR0Model.lfp_mem_of_operatorStageRel_mem`,
  `IsATR0Model.isFPModel_of_operatorStageRel_mem`: Bourbaki–Witt stage-hierarchy realization in
  $\mathsf{ATR}_0$.
* `isATR0Model_univ`, `not_isATR0Model_empty`, `not_isATR0Model_singleton_univ`,
  `not_isATR0Model_singleton_empty`, `exists_isATR0Model_nontrivial`,
  `exists_not_isATR0Model_nontrivial`: positive and negative $\mathsf{ATR}_0$ $\omega$-model
  witnesses.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Chapter V, doi:10.1017/cbo9780511581007.
* J. Avigad, *On the relationship between $\mathrm{ATR}_0$ and $\widehat{\mathrm{ID}}_{<\omega}$*,
  Journal of Symbolic Logic 61 (1996), no. 3, 768--779, doi:10.2307/2275783.
* N. Bourbaki, *Sur le théorème de Zorn*, Archiv der Mathematik 2 (1949), 434--437,
  doi:10.1007/bf02036949.

## Tags

reverse mathematics, arithmetical transfinite recursion, ATR0, Avigad theorem, fixed-point schema,
Bourbaki-Witt stages
-/

public section

section HierarchiesAndATR0

/-- Restricted hierarchy $H_{<b}^R = \{z \in H \mid \pi_1(z) \prec_R b\}$ below stage $b$. -/
@[expose] def hierarchyBelow (R H : Set ℕ) (b : ℕ) : Set ℕ :=
  {z ∈ H | codedRel R z.unpair.1 b}

/-- Definitional unfolding of `hierarchyBelow`. -/
theorem hierarchyBelow_def (R H : Set ℕ) (b : ℕ) :
    hierarchyBelow R H b = {z ∈ H | codedRel R z.unpair.1 b} := rfl

/-- Membership characterization of `hierarchyBelow R H b`. -/
@[simp, grind =] theorem mem_hierarchyBelow_iff {R H : Set ℕ} {b z : ℕ} :
    z ∈ hierarchyBelow R H b ↔ z ∈ H ∧ codedRel R z.unpair.1 b := Iff.rfl

/-- Paired membership characterization of `hierarchyBelow R H b`. -/
@[grind =] theorem pair_mem_hierarchyBelow_iff {R H : Set ℕ} {a b n : ℕ} :
    Nat.pair a n ∈ hierarchyBelow R H b ↔ Nat.pair a n ∈ H ∧ codedRel R a b := by simp

/-- The restricted hierarchy `hierarchyBelow R H b` is a subset of $H$. -/
theorem hierarchyBelow_subset (R H : Set ℕ) (b : ℕ) : hierarchyBelow R H b ⊆ H := fun _ h ↦ h.1

/-- Restricting along the empty relation yields the empty set. -/
@[simp, grind =] theorem hierarchyBelow_empty_left (H : Set ℕ) (b : ℕ) :
    hierarchyBelow ∅ H b = ∅ := by ext z; simp

/-- Restricting the empty hierarchy yields the empty set. -/
@[simp, grind =] theorem hierarchyBelow_empty_right (R : Set ℕ) (b : ℕ) :
    hierarchyBelow R ∅ b = ∅ := by ext z; simp

/-- When $a \prec_R b$, the $a$-section of `hierarchyBelow R H b` coincides with $(H)_a$. -/
theorem cantorSection_hierarchyBelow_of_codedRel {R H : Set ℕ} {a b : ℕ} (hab : codedRel R a b) :
    cantorSection (hierarchyBelow R H b) a = cantorSection H a := by
  rw [codedRel_iff] at hab; ext n; simp [hab]

/-- When $\neg(a \prec_R b)$, the $a$-section of `hierarchyBelow R H b` is empty. -/
theorem cantorSection_hierarchyBelow_of_not_codedRel {R H : Set ℕ} {a b : ℕ}
    (hab : ¬ codedRel R a b) : cantorSection (hierarchyBelow R H b) a = ∅ := by
  rw [codedRel_iff] at hab; ext n; simp [hab]

namespace IsACA0Model

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under `hierarchyBelow R H b`. -/
theorem hierarchyBelow_mem {M : Set (Set ℕ)} (hM : IsACA0Model M) {R H : Set ℕ}
    (hR : R ∈ M) (hH : H ∈ M) (b : ℕ) : hierarchyBelow R H b ∈ M :=
  hM.mem_of_arith2 hH hR
    (.and (.mem 0 (.var 0)) (.mem 1 (.pair (.unpair1 (.var 0)) (.const b)))) (fun _ ↦ by simp)

end IsACA0Model

/-- Hierarchy pre-union $H_{<b}^{R, \cup} \coloneqq \{n \in \mathbb{N} \mid \exists a \in
\mathbb{N},\; \langle a, n \rangle \in H_{<b}^R\}$. -/
@[expose] def hierarchyPreUnion (R H : Set ℕ) (b : ℕ) : Set ℕ :=
  {n : ℕ | ∃ a : ℕ, Nat.pair a n ∈ hierarchyBelow R H b}

/-- Definitional unfolding of `hierarchyPreUnion`. -/
theorem hierarchyPreUnion_def (R H : Set ℕ) (b : ℕ) :
    hierarchyPreUnion R H b = {n : ℕ | ∃ a : ℕ, Nat.pair a n ∈ hierarchyBelow R H b} := rfl

/-- Membership characterization of `hierarchyPreUnion R H b`. -/
@[simp, grind =] theorem mem_hierarchyPreUnion_iff {R H : Set ℕ} {b n : ℕ} :
    n ∈ hierarchyPreUnion R H b ↔ ∃ a : ℕ, Nat.pair a n ∈ H ∧ codedRel R a b := by
  simp [hierarchyPreUnion_def]

/-- `hierarchyPreUnion R H b` equals $\bigcup_{a \prec_R b} (H)_a$. -/
theorem hierarchyPreUnion_eq_biUnion_cantorSection (R H : Set ℕ) (b : ℕ) :
    hierarchyPreUnion R H b = ⋃ (a : ℕ) (_ : codedRel R a b), cantorSection H a := by
  ext n; simp [and_comm]

/-- The pre-union along the empty relation is empty. -/
@[simp, grind =] theorem hierarchyPreUnion_empty_left (H : Set ℕ) (b : ℕ) :
    hierarchyPreUnion ∅ H b = ∅ := by ext n; simp

/-- The pre-union of the empty hierarchy is empty. -/
@[simp, grind =] theorem hierarchyPreUnion_empty_right (R : Set ℕ) (b : ℕ) :
    hierarchyPreUnion R ∅ b = ∅ := by ext n; simp

/-- Monotonicity of `hierarchyPreUnion R H` along predecessor inclusion in $R$. -/
theorem hierarchyPreUnion_subset_of_imp_codedRel {R H : Set ℕ} {a b : ℕ}
    (himp : ∀ c : ℕ, codedRel R c a → codedRel R c b) :
    hierarchyPreUnion R H a ⊆ hierarchyPreUnion R H b := by
  intro n hn
  obtain ⟨c, hcH, hca⟩ := mem_hierarchyPreUnion_iff.mp hn
  exact mem_hierarchyPreUnion_iff.mpr ⟨c, hcH, himp c hca⟩

/-- $H \subseteq \mathbb{N}$ is a **transfinite arithmetical hierarchy** along $R$ for binary step
formula $\theta(x_0, x_1; Y_0, Y_1, \dots, Y_k)$ and parameters $Y$ if
$\langle b, n \rangle \in H \iff \mathbb{N} \vDash \theta[n, b, H_{<b}^R, Y]$ for all $b, n$. -/
@[expose] def IsTransfiniteHierarchy (R : Set ℕ) {k : ℕ} (θ : ArithFormula 2 (k + 1))
    (Y : Fin k → Set ℕ) (H : Set ℕ) : Prop :=
  ∀ b n : ℕ, Nat.pair b n ∈ H ↔ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y)

/-- Definitional unfolding of `IsTransfiniteHierarchy`. -/
theorem isTransfiniteHierarchy_def (R : Set ℕ) {k : ℕ} (θ : ArithFormula 2 (k + 1))
    (Y : Fin k → Set ℕ) (H : Set ℕ) :
    IsTransfiniteHierarchy R θ Y H =
      (∀ b n : ℕ,
        Nat.pair b n ∈ H ↔ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y)) := rfl

/-- Equivalence characterization of `IsTransfiniteHierarchy`. -/
@[simp, grind =] theorem isTransfiniteHierarchy_iff {R : Set ℕ} {k : ℕ}
    {θ : ArithFormula 2 (k + 1)} {Y : Fin k → Set ℕ} {H : Set ℕ} :
    IsTransfiniteHierarchy R θ Y H ↔
      ∀ b n : ℕ, Nat.pair b n ∈ H ↔ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y) :=
  Iff.rfl

namespace IsTransfiniteHierarchy

/-- Section-wise characterization of `IsTransfiniteHierarchy`. -/
theorem mem_cantorSection_iff_holds {R : Set ℕ} {k : ℕ}
    {θ : ArithFormula 2 (k + 1)} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy R θ Y H) (b n : ℕ) :
    n ∈ cantorSection H b ↔ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y) :=
  hH b n

end IsTransfiniteHierarchy

/-- For $\theta = \bot$, $\emptyset$ is a transfinite hierarchy along every relation $R$. -/
theorem isTransfiniteHierarchy_bot_empty (R : Set ℕ) {k : ℕ} (Y : Fin k → Set ℕ) :
    IsTransfiniteHierarchy R .bot Y ∅ := fun _ _ ↦ by simp

/-- For $\theta = \bot$, `Set.univ` is not a transfinite hierarchy along any relation $R$. -/
theorem not_isTransfiniteHierarchy_bot_univ (R : Set ℕ) {k : ℕ} (Y : Fin k → Set ℕ) :
    ¬ IsTransfiniteHierarchy R .bot Y Set.univ :=
  fun h ↦ by simpa using (h 0 0).mp (Set.mem_univ _)

/-- Step formula $(x_1 = 0 \land x_0 = 0) \lor (x_1 = 1 \land \langle 0, x_0 \rangle \in Y_0)$
propagating $\{0\}$ from stage $0$ to stage $1$ along $\{\langle 0, 1 \rangle\}$. -/
@[expose] def twoStageStepFormula : ArithFormula 2 1 :=
  .or (.and (.eq (.var 1) (.const 0)) (.eq (.var 0) (.const 0)))
    (.and (.eq (.var 1) (.const 1)) (.mem 0 (.pair (.const 0) (.var 0))))

/-- Definitional unfolding of `twoStageStepFormula`. -/
theorem twoStageStepFormula_def :
    twoStageStepFormula =
      .or (.and (.eq (.var 1) (.const 0)) (.eq (.var 0) (.const 0)))
        (.and (.eq (.var 1) (.const 1)) (.mem 0 (.pair (.const 0) (.var 0)))) := rfl

/-- $\{\langle 0, 0 \rangle, \langle 1, 0 \rangle\}$ is a two-stage transfinite hierarchy along
$\{\langle 0, 1 \rangle\}$ for `twoStageStepFormula`. -/
theorem isTransfiniteHierarchy_pair_zero_one :
    IsTransfiniteHierarchy {Nat.pair 0 1} twoStageStepFormula ![]
      {Nat.pair 0 0, Nat.pair 1 0} := by
  intro b n
  simp only [twoStageStepFormula_def, Set.mem_insert_iff, Set.mem_singleton_iff,
    Nat.pair_eq_pair, ArithFormula.holds_or, ArithFormula.holds_and, ArithFormula.holds_eq,
    ArithFormula.holds_mem, ArithTerm.eval_var, ArithTerm.eval_const, ArithTerm.eval_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one, mem_hierarchyBelow_iff, Nat.unpair_pair,
    codedRel_singleton_pair_iff, true_and]
  tauto

/-- Nontrivial positive witness for `IsTransfiniteHierarchy`. -/
theorem exists_nontrivial_isTransfiniteHierarchy :
    ∃ (R : Set ℕ) (θ : ArithFormula 2 1) (H : Set ℕ),
      H.Nontrivial ∧ IsTransfiniteHierarchy R θ ![] H :=
  ⟨{Nat.pair 0 1}, twoStageStepFormula, {Nat.pair 0 0, Nat.pair 1 0},
    ⟨Nat.pair 0 0, Set.mem_insert _ _, Nat.pair 1 0,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩,
    isTransfiniteHierarchy_pair_zero_one⟩

/-- Nontrivial negative witness for `IsTransfiniteHierarchy`. -/
theorem exists_nontrivial_not_isTransfiniteHierarchy :
    ∃ (R : Set ℕ) (θ : ArithFormula 2 1) (H : Set ℕ),
      H.Nontrivial ∧ ¬ IsTransfiniteHierarchy R θ ![] H :=
  ⟨∅, .bot, Set.univ, ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, Nat.zero_ne_one⟩,
    not_isTransfiniteHierarchy_bot_univ ∅ ![]⟩

/-- An $\omega$-model $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ satisfies **arithmetical
transfinite recursion** ($\mathcal{M} \vDash \mathsf{ATR}_0$) if $\mathcal{M} \vDash \mathsf{ACA}_0$
and every $\mathcal{M}$-well-founded coded relation $R \in \mathcal{M}$ admits a transfinite
arithmetical hierarchy $H \in \mathcal{M}$ for every step formula $\theta$ and parameters in
$\mathcal{M}$. -/
@[expose] def IsATR0Model (M : Set (Set ℕ)) : Prop :=
  IsACA0Model M ∧ ∀ ⦃R : Set ℕ⦄, R ∈ M → IsRelWellFounded M (codedRel R) →
    ∀ {k : ℕ} (θ : ArithFormula 2 (k + 1)) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ M) → ∃ H ∈ M, IsTransfiniteHierarchy R θ Y H

/-- Definitional unfolding of `IsATR0Model`. -/
theorem isATR0Model_def (M : Set (Set ℕ)) :
    IsATR0Model M =
      (IsACA0Model M ∧ ∀ ⦃R : Set ℕ⦄, R ∈ M → IsRelWellFounded M (codedRel R) →
        ∀ {k : ℕ} (θ : ArithFormula 2 (k + 1)) (Y : Fin k → Set ℕ),
          (∀ i, Y i ∈ M) → ∃ H ∈ M, IsTransfiniteHierarchy R θ Y H) := rfl

/-- Equivalence characterization of `IsATR0Model`. -/
@[simp, grind =] theorem isATR0Model_iff {M : Set (Set ℕ)} :
    IsATR0Model M ↔
      IsACA0Model M ∧ ∀ ⦃R : Set ℕ⦄, R ∈ M → IsRelWellFounded M (codedRel R) →
        ∀ {k : ℕ} (θ : ArithFormula 2 (k + 1)) (Y : Fin k → Set ℕ),
          (∀ i, Y i ∈ M) → ∃ H ∈ M, IsTransfiniteHierarchy R θ Y H := Iff.rfl

namespace IsATR0Model

/-- Every $\mathsf{ATR}_0$ $\omega$-model satisfies $\mathsf{ACA}_0$. -/
theorem isACA0Model {M : Set (Set ℕ)} (hM : IsATR0Model M) : IsACA0Model M := hM.1

/-- Hierarchy existence along any $\mathcal{M}$-well-founded $R \in \mathcal{M}$ in an
$\mathsf{ATR}_0$ $\omega$-model. -/
theorem exists_transfiniteHierarchy {M : Set (Set ℕ)} (hM : IsATR0Model M) {R : Set ℕ}
    (hRM : R ∈ M) (hRwf : IsRelWellFounded M (codedRel R)) {k : ℕ}
    (θ : ArithFormula 2 (k + 1)) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) :
    ∃ H ∈ M, IsTransfiniteHierarchy R θ Y H :=
  hM.2 hRM hRwf θ Y hY

/-- Every $\mathsf{ATR}_0$ $\omega$-model contains $\emptyset$. -/
theorem empty_mem {M : Set (Set ℕ)} (hM : IsATR0Model M) : ∅ ∈ M := hM.isACA0Model.empty_mem

/-- Every $\mathsf{ATR}_0$ $\omega$-model contains $\mathbb{N} = \mathrm{Set.univ}$. -/
theorem univ_mem {M : Set (Set ℕ)} (hM : IsATR0Model M) : Set.univ ∈ M := hM.isACA0Model.univ_mem

/-- Every $\mathsf{ATR}_0$ $\omega$-model is nonempty. -/
theorem nonempty {M : Set (Set ℕ)} (hM : IsATR0Model M) : M.Nonempty := hM.isACA0Model.nonempty

/-- Every $\mathsf{ATR}_0$ $\omega$-model has at least two distinct elements. -/
theorem nontrivial {M : Set (Set ℕ)} (hM : IsATR0Model M) : M.Nontrivial :=
  hM.isACA0Model.nontrivial

end IsATR0Model

end HierarchiesAndATR0

section AvigadTheoremAndStepFormula

/-- Simultaneous polarity-indexed $W$-positive NNF translation of $\psi \in
\mathrm{ArithFormula}\;m\;(k + 1)$ at stage term `tb`, replacing $t \in Y_0$ by
$\langle \pi_1(t), \mathrm{tb} \rangle \in R \land 2t \in W$ positively (`pol = true`) and by
$\langle \pi_1(t), \mathrm{tb} \rangle \notin R \lor 2t + 1 \in W$ negatively (`pol = false`). -/
@[expose] def approxFormula (pol : Bool) {m k : ℕ} (ψ : ArithFormula m (k + 1))
    (tb : ArithTerm m) : PosArithFormula m (k + 1) :=
  match ψ with
  | .bot => if pol then .bot else .top
  | .eq t₁ t₂ => if pol then .base (.eq t₁ t₂) else .base (.ne t₁ t₂)
  | .mem idx t =>
      Fin.cases
        (if pol then .and (.base (.mem 0 (.pair t.unpair1 tb))) (.memTarget t.double)
         else .or (.base (.not (.mem 0 (.pair t.unpair1 tb)))) (.memTarget t.double.succ))
        (fun j ↦ if pol then .base (.mem j.succ t) else .base (.not (.mem j.succ t))) idx
  | .not ψ₁ => approxFormula (!pol) ψ₁ tb
  | .and ψ₁ ψ₂ =>
      if pol then .and (approxFormula true ψ₁ tb) (approxFormula true ψ₂ tb)
      else .or (approxFormula false ψ₁ tb) (approxFormula false ψ₂ tb)
  | .or ψ₁ ψ₂ =>
      if pol then .or (approxFormula true ψ₁ tb) (approxFormula true ψ₂ tb)
      else .and (approxFormula false ψ₁ tb) (approxFormula false ψ₂ tb)
  | .imp ψ₁ ψ₂ =>
      if pol then .or (approxFormula false ψ₁ tb) (approxFormula true ψ₂ tb)
      else .and (approxFormula true ψ₁ tb) (approxFormula false ψ₂ tb)
  | .all ψ₁ =>
      if pol then .all (approxFormula true ψ₁ tb.lift)
      else .ex (approxFormula false ψ₁ tb.lift)
  | .ex ψ₁ =>
      if pol then .ex (approxFormula true ψ₁ tb.lift)
      else .all (approxFormula false ψ₁ tb.lift)

private def formulaDepth {m k' : ℕ} : ArithFormula m k' → ℕ
  | .bot | .eq _ _ | .mem _ _ => 0
  | .not ψ => formulaDepth ψ + 1
  | .and ψ₁ ψ₂ | .or ψ₁ ψ₂ | .imp ψ₁ ψ₂ => max (formulaDepth ψ₁) (formulaDepth ψ₂) + 1
  | .all ψ | .ex ψ => formulaDepth ψ + 1

private theorem hcons_lift {m : ℕ} {tb : ArithTerm m} {v : Fin m → ℕ} {W R : Set ℕ}
    (hcons : ∀ z : ℕ, codedRel R z.unpair.1 (tb.eval v) → (2 * z ∈ W ↔ 2 * z + 1 ∉ W))
    (x z : ℕ) :
    codedRel R z.unpair.1 (tb.lift.eval (Fin.cons x v)) → (2 * z ∈ W ↔ 2 * z + 1 ∉ W) := by
  simpa using hcons z

/-- Inductive polarity consistency: when $2z \in W \iff 2z + 1 \notin W$ holds for all $z$ with
$\pi_1(z) \prec_R \mathrm{tb}[v]$, `approxFormula pol ψ tb` evaluates positively (`pol = true`) and
negatively (`pol = false`) to truth and falsity of $\psi$ over $H = \{z \mid 2z \in W\}$. -/
theorem holds_approxFormula_iff {m k : ℕ} (pol : Bool) (ψ : ArithFormula m (k + 1))
    (tb : ArithTerm m) (v : Fin m → ℕ) (W R : Set ℕ) (Y : Fin k → Set ℕ)
    (hcons : ∀ z : ℕ, codedRel R z.unpair.1 (tb.eval v) → (2 * z ∈ W ↔ 2 * z + 1 ∉ W)) :
    (approxFormula pol ψ tb).Holds v W (Matrix.vecCons R Y) ↔
      if pol then ψ.Holds v (Matrix.vecCons (hierarchyBelow R {z : ℕ | 2 * z ∈ W} (tb.eval v)) Y)
      else ¬ ψ.Holds v (Matrix.vecCons (hierarchyBelow R {z : ℕ | 2 * z ∈ W} (tb.eval v)) Y) := by
  classical
  match ψ with
  | .bot => cases pol <;> simp [approxFormula]
  | .eq t₁ t₂ => cases pol <;> simp [approxFormula]
  | .mem idx t =>
    cases idx using Fin.cases with
    | zero =>
      cases pol
      · simp only [approxFormula, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte,
          PosArithFormula.holds_or, PosArithFormula.holds_base, ArithFormula.holds_not,
          ArithFormula.holds_mem, ArithTerm.eval_pair, ArithTerm.eval_unpair1,
          PosArithFormula.holds_memTarget, ArithTerm.eval_succ, ArithTerm.eval_double,
          Matrix.cons_val_zero, mem_hierarchyBelow_iff, Set.mem_ofPred_eq, ← codedRel_iff]
        by_cases hr : codedRel R (t.eval v).unpair.1 (tb.eval v)
        · have hc := hcons (t.eval v) hr; tauto
        · tauto
      · simp only [approxFormula, Fin.cases_zero, ↓reduceIte, PosArithFormula.holds_and,
          PosArithFormula.holds_base, ArithFormula.holds_mem, ArithTerm.eval_pair,
          ArithTerm.eval_unpair1, PosArithFormula.holds_memTarget, ArithTerm.eval_double,
          Matrix.cons_val_zero, mem_hierarchyBelow_iff, Set.mem_ofPred_eq, ← codedRel_iff, and_comm]
    | succ j => cases pol <;> simp [approxFormula]
  | .not ψ₁ =>
    rw [approxFormula, holds_approxFormula_iff (!pol) ψ₁ tb v W R Y hcons]
    cases pol <;> simp
  | .and ψ₁ ψ₂ =>
    have ih₁ := fun p ↦ holds_approxFormula_iff p ψ₁ tb v W R Y hcons
    have ih₂ := fun p ↦ holds_approxFormula_iff p ψ₂ tb v W R Y hcons
    cases pol <;>
      simp only [approxFormula, ↓reduceIte, Bool.false_eq_true, PosArithFormula.holds_and,
        PosArithFormula.holds_or, ArithFormula.holds_and, ih₁, ih₂]; tauto
  | .or ψ₁ ψ₂ =>
    have ih₁ := fun p ↦ holds_approxFormula_iff p ψ₁ tb v W R Y hcons
    have ih₂ := fun p ↦ holds_approxFormula_iff p ψ₂ tb v W R Y hcons
    cases pol <;>
      simp only [approxFormula, ↓reduceIte, Bool.false_eq_true, PosArithFormula.holds_and,
        PosArithFormula.holds_or, ArithFormula.holds_or, ih₁, ih₂]; tauto
  | .imp ψ₁ ψ₂ =>
    have ih₁ := fun p ↦ holds_approxFormula_iff p ψ₁ tb v W R Y hcons
    have ih₂ := fun p ↦ holds_approxFormula_iff p ψ₂ tb v W R Y hcons
    cases pol <;>
      simp only [approxFormula, ↓reduceIte, Bool.false_eq_true, PosArithFormula.holds_and,
        PosArithFormula.holds_or, ArithFormula.holds_imp, ih₁, ih₂] <;> tauto
  | .all ψ₁ =>
    cases pol
    · simp only [approxFormula, Bool.false_eq_true, ↓reduceIte, PosArithFormula.holds_ex,
        ArithFormula.holds_all, not_forall]
      exact exists_congr fun x ↦ by
        simpa using
          holds_approxFormula_iff false ψ₁ tb.lift (Fin.cons x v) W R Y (hcons_lift hcons x)
    · simp only [approxFormula, ↓reduceIte, PosArithFormula.holds_all, ArithFormula.holds_all]
      exact forall_congr' fun x ↦ by
        simpa using
          holds_approxFormula_iff true ψ₁ tb.lift (Fin.cons x v) W R Y (hcons_lift hcons x)
  | .ex ψ₁ =>
    cases pol
    · simp only [approxFormula, Bool.false_eq_true, ↓reduceIte, PosArithFormula.holds_all,
        ArithFormula.holds_ex, not_exists]
      exact forall_congr' fun x ↦ by
        simpa using
          holds_approxFormula_iff false ψ₁ tb.lift (Fin.cons x v) W R Y (hcons_lift hcons x)
    · simp only [approxFormula, ↓reduceIte, PosArithFormula.holds_ex, ArithFormula.holds_ex]
      exact exists_congr fun x ↦ by
        simpa using
          holds_approxFormula_iff true ψ₁ tb.lift (Fin.cons x v) W R Y (hcons_lift hcons x)
termination_by formulaDepth ψ
decreasing_by all_goals simp [formulaDepth, Nat.lt_succ_iff]

/-- Positive polarity specialization of `holds_approxFormula_iff`. -/
theorem holds_approxFormula_true_iff {m k : ℕ} (ψ : ArithFormula m (k + 1)) (tb : ArithTerm m)
    (v : Fin m → ℕ) (W R : Set ℕ) (Y : Fin k → Set ℕ)
    (hcons : ∀ z : ℕ, codedRel R z.unpair.1 (tb.eval v) → (2 * z ∈ W ↔ 2 * z + 1 ∉ W)) :
    (approxFormula true ψ tb).Holds v W (Matrix.vecCons R Y) ↔
      ψ.Holds v (Matrix.vecCons (hierarchyBelow R {z : ℕ | 2 * z ∈ W} (tb.eval v)) Y) :=
  holds_approxFormula_iff true ψ tb v W R Y hcons

/-- Negative polarity specialization of `holds_approxFormula_iff`. -/
theorem holds_approxFormula_false_iff {m k : ℕ} (ψ : ArithFormula m (k + 1)) (tb : ArithTerm m)
    (v : Fin m → ℕ) (W R : Set ℕ) (Y : Fin k → Set ℕ)
    (hcons : ∀ z : ℕ, codedRel R z.unpair.1 (tb.eval v) → (2 * z ∈ W ↔ 2 * z + 1 ∉ W)) :
    (approxFormula false ψ tb).Holds v W (Matrix.vecCons R Y) ↔
      ¬ ψ.Holds v (Matrix.vecCons (hierarchyBelow R {z : ℕ | 2 * z ∈ W} (tb.eval v)) Y) :=
  holds_approxFormula_iff false ψ tb v W R Y hcons

/-- Unary $W$-positive join formula multiplexing `approxFormula true θ (.var 1)` on even inputs
$2\langle b, n \rangle$ and `approxFormula false θ (.var 1)` on odd inputs
$2\langle b, n \rangle + 1$. -/
@[expose] def avigadJoinFormula {k : ℕ} (θ : ArithFormula 2 (k + 1)) :
    PosArithFormula 1 (k + 1) :=
  let σ : Fin 2 → ArithTerm 1 := ![.unpair2 (.half (.var 0)), .unpair1 (.half (.var 0))]
  .or
    (.and (.base (.eq (.mod (.var 0) (.const 2)) (.const 0)))
      ((approxFormula true θ (.var 1)).substVars σ))
    (.and (.base (.eq (.mod (.var 0) (.const 2)) (.const 1)))
      ((approxFormula false θ (.var 1)).substVars σ))

/-- Definitional unfolding of `avigadJoinFormula`. -/
theorem avigadJoinFormula_def {k : ℕ} (θ : ArithFormula 2 (k + 1)) :
    avigadJoinFormula θ =
      .or
        (.and (.base (.eq (.mod (.var 0) (.const 2)) (.const 0)))
          ((approxFormula true θ (.var 1)).substVars
            ![.unpair2 (.half (.var 0)), .unpair1 (.half (.var 0))]))
        (.and (.base (.eq (.mod (.var 0) (.const 2)) (.const 1)))
          ((approxFormula false θ (.var 1)).substVars
            ![.unpair2 (.half (.var 0)), .unpair1 (.half (.var 0))])) := rfl

private theorem avigadJoinFormula_even_iff {k : ℕ} (θ : ArithFormula 2 (k + 1)) (z : ℕ)
    (W R : Set ℕ) (Y : Fin k → Set ℕ) :
    2 * z ∈ (avigadJoinFormula θ).operator (Matrix.vecCons R Y) W ↔
      (approxFormula true θ (.var 1)).Holds ![z.unpair.2, z.unpair.1] W (Matrix.vecCons R Y) := by
  simp only [PosArithFormula.mem_operator_iff, avigadJoinFormula_def, PosArithFormula.holds_or,
    PosArithFormula.holds_and, PosArithFormula.holds_base, ArithFormula.holds_eq,
    ArithTerm.eval_mod, ArithTerm.eval_var, ArithTerm.eval_const, Matrix.cons_val_zero,
    Nat.mul_mod_right, zero_ne_one, false_and, or_false, true_and, PosArithFormula.holds_substVars]
  refine PosArithFormula.holds_congr _ (fun j ↦ ?_) rfl (fun _ ↦ rfl)
  fin_cases j <;> simp

private theorem avigadJoinFormula_odd_iff {k : ℕ} (θ : ArithFormula 2 (k + 1)) (z : ℕ)
    (W R : Set ℕ) (Y : Fin k → Set ℕ) :
    2 * z + 1 ∈ (avigadJoinFormula θ).operator (Matrix.vecCons R Y) W ↔
      (approxFormula false θ (.var 1)).Holds ![z.unpair.2, z.unpair.1] W (Matrix.vecCons R Y) := by
  have hmod : (2 * z + 1) % 2 = 1 := by omega
  have hdiv : (2 * z + 1) / 2 = z := by omega
  simp only [PosArithFormula.mem_operator_iff, avigadJoinFormula_def, PosArithFormula.holds_or,
    PosArithFormula.holds_and, PosArithFormula.holds_base, ArithFormula.holds_eq,
    ArithTerm.eval_mod, ArithTerm.eval_var, ArithTerm.eval_const, Matrix.cons_val_zero, hmod,
    one_ne_zero, false_and, false_or, true_and, PosArithFormula.holds_substVars]
  refine PosArithFormula.holds_congr _ (fun j ↦ ?_) rfl (fun _ ↦ rfl)
  fin_cases j <;> simp [hdiv]

namespace IsFPModel

/-- **Avigad's hierarchy construction**: in any $\mathsf{FP}$ $\omega$-model $\mathcal{M}$, every
$\mathcal{M}$-well-founded $R \in \mathcal{M}$ and step formula $\theta$ with parameters in
$\mathcal{M}$ admit a transfinite arithmetical hierarchy $H \in \mathcal{M}$. -/
theorem exists_transfiniteHierarchy {M : Set (Set ℕ)} (hM : IsFPModel M) {R : Set ℕ}
    (hRM : R ∈ M) (hRwf : IsRelWellFounded M (codedRel R)) {k : ℕ}
    (θ : ArithFormula 2 (k + 1)) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) :
    ∃ H ∈ M, IsTransfiniteHierarchy R θ Y H := by
  -- Step 1: Obtain a fixed point `W ∈ M` of `avigadJoinFormula θ` and decode `H ∈ M`.
  have hACA := hM.isACA0Model
  have hRY : ∀ i : Fin (k + 1), Matrix.vecCons R Y i ∈ M :=
    Fin.cases hRM (fun i ↦ hY i)
  obtain ⟨W, hWM, hWfix⟩ := hM.exists_operator_fixedPoint (avigadJoinFormula θ) hRY
  let H : Set ℕ := {z : ℕ | 2 * z ∈ W}
  have hHM : H ∈ M := hACA.mem_of_arith1 hWM (.mem 0 (.double (.var 0))) (fun _ ↦ by simp [H])
  -- Step 2: Polarity consistency below stage `b` propagates step-correctness to stage `b`.
  have hStageCons : ∀ b : ℕ,
      (∀ z : ℕ, codedRel R z.unpair.1 b → (2 * z ∈ W ↔ 2 * z + 1 ∉ W)) →
      ∀ n : ℕ, (2 * Nat.pair b n ∈ W ↔
        θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y)) ∧
        (2 * Nat.pair b n + 1 ∈ W ↔
        ¬ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y)) := by
    intro b hb n
    have hev : 2 * Nat.pair b n ∈ W ↔
        θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y) := by
      rw [← hWfix, avigadJoinFormula_even_iff, Nat.unpair_pair]
      exact holds_approxFormula_true_iff θ (.var 1) ![n, b] W R Y hb
    have hod : 2 * Nat.pair b n + 1 ∈ W ↔
        ¬ θ.Holds ![n, b] (Matrix.vecCons (hierarchyBelow R H b) Y) := by
      rw [← hWfix, avigadJoinFormula_odd_iff, Nat.unpair_pair]
      exact holds_approxFormula_false_iff θ (.var 1) ![n, b] W R Y hb
    exact ⟨hev, hod⟩
  -- Step 3: Form the disagreement locus `D ∈ M` and refute `D.Nonempty` via `M`-well-foundedness.
  let D : Set ℕ := {a : ℕ | ∃ m : ℕ, ¬ (2 * Nat.pair a m ∈ W ↔ 2 * Nat.pair a m + 1 ∉ W)}
  have hDM : D ∈ M := hACA.mem_of_arith1 hWM
    (.ex (.not (.iff (.mem 0 (.double (.pair (.var 1) (.var 0))))
      (.not (.mem 0 (.succ (.double (.pair (.var 1) (.var 0))))))))) (fun _ ↦ by simp [D])
  have hDempty : ∀ a m : ℕ, 2 * Nat.pair a m ∈ W ↔ 2 * Nat.pair a m + 1 ∉ W := by
    by_contra hnot
    simp only [not_forall] at hnot
    obtain ⟨a₀, m₀, hm₀⟩ := hnot
    obtain ⟨b₀, hb₀D, hb₀min⟩ := hRwf D hDM ⟨a₀, m₀, hm₀⟩
    have hpred : ∀ z : ℕ, codedRel R z.unpair.1 b₀ → (2 * z ∈ W ↔ 2 * z + 1 ∉ W) := by
      intro z hz
      have hnotD : z.unpair.1 ∉ D := fun hD ↦ hb₀min z.unpair.1 hD hz
      rw [Set.mem_ofPred_eq, not_exists_not] at hnotD
      simpa only [Nat.pair_unpair] using hnotD z.unpair.2
    obtain ⟨m₁, hm₁⟩ := hb₀D
    obtain ⟨hev, hod⟩ := hStageCons b₀ hpred m₁
    exact hm₁ (by tauto)
  -- Step 4: Global polarity consistency yields `IsTransfiniteHierarchy R θ Y H`.
  have hAllCons : ∀ z : ℕ, 2 * z ∈ W ↔ 2 * z + 1 ∉ W := fun z ↦ by
    simpa only [Nat.pair_unpair] using hDempty z.unpair.1 z.unpair.2
  exact ⟨H, hHM, fun b n ↦ (hStageCons b (fun z _ ↦ hAllCons z) n).1⟩

/-- **Avigad's theorem ($\mathsf{FP} \implies \mathsf{ATR}_0$)**: every $\omega$-model satisfying
the positive fixed-point schema satisfies arithmetical transfinite recursion. -/
theorem isATR0Model {M : Set (Set ℕ)} (hM : IsFPModel M) : IsATR0Model M := by
  refine ⟨hM.isACA0Model, ?_⟩
  intro R hRM hRwf k θ Y hY
  exact hM.exists_transfiniteHierarchy hRM hRwf θ hY

end IsFPModel

/-- Stepped hierarchy formula $\theta_\varphi(n, b; Y_0, Y)$ asserting $b = 2n + 2$ at positive even
stages $b = 2m + 2$ and $\varphi^\cup(n; Y_0, Y)$ otherwise. -/
@[expose] def stepFormula {k : ℕ} (φ : PosArithFormula 1 k) : ArithFormula 2 (k + 1) :=
  let posEven : ArithFormula 2 (k + 1) :=
    .and (.ne (.var 1) (.const 0)) (.eq (.mod (.var 1) (.const 2)) (.const 0))
  .or (.and posEven (.eq (.var 1) (.succ (.succ (.double (.var 0))))))
    (.and (.not posEven) (φ.toPreUnionFormula.renameVars Fin.castSucc))

/-- Definitional unfolding of `stepFormula`. -/
theorem stepFormula_def {k : ℕ} (φ : PosArithFormula 1 k) :
    stepFormula φ =
      let posEven : ArithFormula 2 (k + 1) :=
        .and (.ne (.var 1) (.const 0)) (.eq (.mod (.var 1) (.const 2)) (.const 0))
      .or (.and posEven (.eq (.var 1) (.succ (.succ (.double (.var 0))))))
        (.and (.not posEven) (φ.toPreUnionFormula.renameVars Fin.castSucc)) := rfl

namespace IsTransfiniteHierarchy

/-- At every positive even stage $2m + 2$, a `stepFormula φ` hierarchy has section $\{m\}$. -/
theorem cantorSection_stepFormula_posEven {R : Set ℕ}
    {k : ℕ} {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy R (stepFormula φ) Y H) (m : ℕ) :
    cantorSection H (2 * m + 2) = {m} := by
  ext n
  rw [hH.mem_cantorSection_iff_holds, Set.mem_singleton_iff]
  have h0 : (![n, 2 * m + 2] : Fin 2 → ℕ) 0 = n := rfl
  have h1 : (![n, 2 * m + 2] : Fin 2 → ℕ) 1 = 2 * m + 2 := rfl
  have hpe : (2 * m + 2 ≠ 0 ∧ (2 * m + 2) % 2 = 0) ↔ True := iff_true_intro (by omega)
  simp only [stepFormula_def, ArithFormula.holds_or, ArithFormula.holds_and, ArithFormula.holds_not,
    ArithFormula.holds_ne, ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_const,
    ArithTerm.eval_mod, ArithTerm.eval_succ, ArithTerm.eval_double, h0, h1, hpe,
    not_true_eq_false, false_and, or_false, true_and]
  omega

/-- At every non-positive-even stage $b$ ($b = 0$ or $b \bmod 2 = 1$), a `stepFormula φ` hierarchy
satisfies $(H)_b = \Phi_{\varphi, Y}(H_{<b}^{R, \cup})$. -/
theorem cantorSection_stepFormula_of_not_posEven {R : Set ℕ} {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy R (stepFormula φ) Y H) {b : ℕ}
    (hb : ¬ (b ≠ 0 ∧ b % 2 = 0)) :
    cantorSection H b = φ.operator Y (hierarchyPreUnion R H b) := by
  ext n
  rw [hH.mem_cantorSection_iff_holds, PosArithFormula.mem_operator_iff]
  have h1 : (![n, b] : Fin 2 → ℕ) 1 = b := rfl
  simp only [stepFormula_def, ArithFormula.holds_or, ArithFormula.holds_and, ArithFormula.holds_not,
    ArithFormula.holds_ne, ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_const,
    ArithTerm.eval_mod, h1, hb, false_and, not_false_eq_true, true_and, false_or,
    ArithFormula.holds_renameVars, PosArithFormula.holds_toPreUnionFormula_iff]
  exact PosArithFormula.holds_congr φ (fun i ↦ by fin_cases i; rfl) rfl (fun _ ↦ rfl)

end IsTransfiniteHierarchy

namespace IsFPModel

/-- Height-$1$ fixed-point hierarchy realization over $\mathsf{FP}$: for any unary $X$-positive
$\varphi$ with parameters in $\mathcal{M}$, there exist an $\mathcal{M}$-well-founded $R \in
\mathcal{M}$ and $H \in \mathcal{M}$ for `stepFormula φ` along $R$ with
$(H)_0 = H_{<0}^{R, \cup}$ and $\Phi_{\varphi, Y}((H)_0) = (H)_0$. -/
theorem exists_heightOne_stepFormula_hierarchy {M : Set (Set ℕ)} (hM : IsFPModel M)
    {k : ℕ} (φ : PosArithFormula 1 k) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) :
    ∃ R ∈ M, IsRelWellFounded M (codedRel R) ∧
      ∃ H ∈ M, IsTransfiniteHierarchy R (stepFormula φ) Y H ∧
        cantorSection H 0 = hierarchyPreUnion R H 0 ∧
        φ.operator Y (cantorSection H 0) = cantorSection H 0 := by
  -- Step 1: Obtain a fixed point `X ∈ M` of `φ` and code the height-1 relation `R ∈ M`.
  obtain ⟨X, hXM, hXfix⟩ := hM.exists_operator_fixedPoint φ hY
  let R : Set ℕ := {p : ℕ | p.unpair.2 = 0 ∧ ∃ m ∈ X, p.unpair.1 = 2 * m + 2}
  have hRM : R ∈ M := hM.isACA0Model.mem_of_arith1 hXM
    (.and (.eq (.unpair2 (.var 0)) (.const 0))
      (.ex (.and (.mem 0 (.var 0))
        (.eq (.unpair1 (.var 1)) (.succ (.succ (.double (.var 0))))))))
    fun p ↦ by
      simp only [R, Set.mem_ofPred_eq, ArithFormula.holds_and, ArithFormula.holds_eq,
        ArithFormula.holds_ex, ArithFormula.holds_mem, ArithTerm.eval_unpair2, ArithTerm.eval_var,
        ArithTerm.eval_const, ArithTerm.eval_unpair1, ArithTerm.eval_succ, ArithTerm.eval_double,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero]
  -- Step 2: Verify `R` is well-founded since no chain of length 2 exists.
  have hRwf : IsRelWellFounded M (codedRel R) := by
    refine isRelWellFounded_of_wellFounded (WellFounded.intro fun b ↦ ?_)
    refine Acc.intro b fun a hab ↦ Acc.intro a fun c hca ↦ ?_
    simp only [codedRel_iff, R, Set.mem_ofPred_eq, Nat.unpair_pair] at hab hca
    rcases hab.2 with ⟨m, _, rfl⟩
    exact absurd hca.1 (by omega)
  -- Step 3: Build a `stepFormula φ` hierarchy `H ∈ M` along `R` and identify `(H)_0` with `X`.
  obtain ⟨H, hHM, hH⟩ := hM.exists_transfiniteHierarchy hRM hRwf (stepFormula φ) hY
  have hPre0 : hierarchyPreUnion R H 0 = X := by
    ext n
    rw [hierarchyPreUnion_eq_biUnion_cantorSection, Set.mem_iUnion₂]
    constructor
    · rintro ⟨a, haR, hn⟩
      simp only [codedRel_iff, R, Set.mem_ofPred_eq, Nat.unpair_pair, true_and] at haR
      rcases haR with ⟨m, hmX, rfl⟩
      rw [hH.cantorSection_stepFormula_posEven m, Set.mem_singleton_iff] at hn
      exact hn ▸ hmX
    · intro hnX
      refine ⟨2 * n + 2, ?_, ?_⟩
      · simp only [codedRel_iff, R, Set.mem_ofPred_eq, Nat.unpair_pair, true_and]
        exact ⟨n, hnX, rfl⟩
      · rw [hH.cantorSection_stepFormula_posEven n]; exact Set.mem_singleton n
  have hSec0 : cantorSection H 0 = X := by
    rw [hH.cantorSection_stepFormula_of_not_posEven (by simp), hPre0, hXfix]
  exact ⟨R, hRM, hRwf, H, hHM, hH, hSec0.trans hPre0.symm, hSec0.symm ▸ hXfix⟩

end IsFPModel

end AvigadTheoremAndStepFormula

section StageHierarchyRealization

namespace IsTransfiniteHierarchy

/-- Along any transitive coded relation $R$ with no positive-even predecessors, every
non-positive-even stage $b$ of a `stepFormula φ` hierarchy satisfies
$H_{<b}^{R, \cup} \subseteq (H)_b$. -/
theorem hierarchyPreUnion_subset_cantorSection_stepFormula {R : Set ℕ}
    (hTrans : ∀ ⦃a b c : ℕ⦄, codedRel R a b → codedRel R b c → codedRel R a c)
    (hNoEven : ∀ m c : ℕ, ¬ codedRel R (2 * m + 2) c) {k : ℕ} {φ : PosArithFormula 1 k}
    {Y : Fin k → Set ℕ} {H : Set ℕ} (hH : IsTransfiniteHierarchy R (stepFormula φ) Y H) {b : ℕ}
    (hb : ¬ (b ≠ 0 ∧ b % 2 = 0)) :
    hierarchyPreUnion R H b ⊆ cantorSection H b := by
  rw [hierarchyPreUnion_eq_biUnion_cantorSection, hH.cantorSection_stepFormula_of_not_posEven hb]
  refine Set.iUnion₂_subset fun a hab ↦ ?_
  have ha : ¬ (a ≠ 0 ∧ a % 2 = 0) := by
    rintro ⟨ha0, hamod⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = 2 * m + 2 := ⟨a / 2 - 1, by omega⟩
    exact hNoEven m b hab
  rw [hH.cantorSection_stepFormula_of_not_posEven ha]
  exact φ.operator_mono Y (hierarchyPreUnion_subset_of_imp_codedRel fun _ hca ↦ hTrans hca hab)

private theorem stageHierarchy_odd_aux {k : ℕ} {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ}
    {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) :
    ∀ x : ℕ, x ∈ operatorStageUnion (φ.operator Y) →
      hierarchyPreUnion (operatorStageRel (φ.operator Y)) H (2 * x + 1) =
        operatorPreStage (φ.operator Y) x ∧
      cantorSection H (2 * x + 1) =
        φ.operator Y (operatorPreStage (φ.operator Y) x) := by
  -- Step 1: Set up well-founded induction along `z ↦ 2 * z + 1` in `operatorStageRel`.
  let Φ := φ.operator Y
  have hΦ : Monotone Φ := φ.operator_mono Y
  have hwf : WellFounded (InvImage (codedRel (operatorStageRel Φ)) (fun x : ℕ ↦ 2 * x + 1)) :=
    InvImage.wf _ (wellFounded_codedRel_operatorStageRel hΦ)
  intro x
  refine hwf.induction (C := fun y ↦ y ∈ operatorStageUnion Φ →
    hierarchyPreUnion (operatorStageRel Φ) H (2 * y + 1) = operatorPreStage Φ y ∧
    cantorSection H (2 * y + 1) = Φ (operatorPreStage Φ y)) x fun y ih hy ↦ ?_
  -- Step 2: Identify the pre-union at odd stage `2 * y + 1` with `operatorPreStage Φ y`.
  have hPre : hierarchyPreUnion (operatorStageRel Φ) H (2 * y + 1) = operatorPreStage Φ y := by
    rw [hierarchyPreUnion_eq_biUnion_cantorSection, ← biUnion_apply_operatorPreStage_eq hΦ y]
    ext n; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a, haR, hn⟩
      obtain ⟨_, z, hzU, rfl, hss⟩ := codedRel_operatorStageRel_odd_right_iff.mp haR
      have hzPre : z ∈ operatorPreStage Φ y := (operatorPreStage_ssubset_iff hΦ).mp hss
      have hrel : codedRel (operatorStageRel Φ) (2 * z + 1) (2 * y + 1) :=
        (codedRel_operatorStageRel_odd_odd_iff_mem_preStage hΦ).mpr ⟨hy, hzPre⟩
      rw [(ih z hrel hzU).2] at hn
      exact ⟨z, hzPre, hn⟩
    · rintro ⟨z, hzPre, hn⟩
      have hrel : codedRel (operatorStageRel Φ) (2 * z + 1) (2 * y + 1) :=
        (codedRel_operatorStageRel_odd_odd_iff_mem_preStage hΦ).mpr ⟨hy, hzPre⟩
      have hzU : z ∈ operatorStageUnion Φ := operatorPreStage_subset_operatorStageUnion Φ y hzPre
      exact ⟨2 * z + 1, hrel, (ih z hrel hzU).2.symm ▸ hn⟩
  -- Step 3: Evaluate the odd section via non-positive-even stage evaluation.
  have hSec : cantorSection H (2 * y + 1) = Φ (operatorPreStage Φ y) := by
    rw [hH.cantorSection_stepFormula_of_not_posEven (by omega), hPre]
  exact ⟨hPre, hSec⟩

/-- Along `operatorStageRel (φ.operator Y)`, at every odd stage $2x + 1$ with
$x \in I_{\Phi_{\varphi, Y}}$, the hierarchy pre-union equals $P_{\Phi_{\varphi, Y}}(x)$. -/
theorem hierarchyPreUnion_operatorStageRel_odd {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) {x : ℕ}
    (hx : x ∈ operatorStageUnion (φ.operator Y)) :
    hierarchyPreUnion (operatorStageRel (φ.operator Y)) H (2 * x + 1) =
      operatorPreStage (φ.operator Y) x :=
  (stageHierarchy_odd_aux hH x hx).1

/-- Along `operatorStageRel (φ.operator Y)`, at every odd stage $2x + 1$ with
$x \in I_{\Phi_{\varphi, Y}}$, the stage section $(H)_{2x+1}$ equals
$\Phi_{\varphi, Y}(P_{\Phi_{\varphi, Y}}(x))$. -/
theorem cantorSection_operatorStageRel_odd {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) {x : ℕ}
    (hx : x ∈ operatorStageUnion (φ.operator Y)) :
    cantorSection H (2 * x + 1) = φ.operator Y (operatorPreStage (φ.operator Y) x) :=
  (stageHierarchy_odd_aux hH x hx).2

/-- Along `operatorStageRel (φ.operator Y)`, the top-stage pre-union $H_{<0}^{R_\Phi, \cup}$ equals
`operatorStageUnion (φ.operator Y)`. -/
theorem hierarchyPreUnion_operatorStageRel_zero {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) :
    hierarchyPreUnion (operatorStageRel (φ.operator Y)) H 0 =
      operatorStageUnion (φ.operator Y) := by
  rw [hierarchyPreUnion_eq_biUnion_cantorSection,
    ← biUnion_apply_operatorPreStage_stageUnion_eq (φ.operator_mono Y)]
  ext n; simp only [Set.mem_iUnion, codedRel_operatorStageRel_zero_right_iff]
  constructor
  · rintro ⟨a, ⟨z, hzU, rfl⟩, hn⟩
    rw [hH.cantorSection_operatorStageRel_odd hzU] at hn
    exact ⟨z, hzU, hn⟩
  · rintro ⟨z, hzU, hn⟩
    exact ⟨2 * z + 1, ⟨z, hzU, rfl⟩, (hH.cantorSection_operatorStageRel_odd hzU).symm ▸ hn⟩

/-- Along `operatorStageRel (φ.operator Y)`, the top-stage section $(H)_0$ equals
`operatorStageUnion (φ.operator Y)`. -/
theorem cantorSection_operatorStageRel_zero {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) :
    cantorSection H 0 = operatorStageUnion (φ.operator Y) := by
  rw [hH.cantorSection_stepFormula_of_not_posEven (by simp),
    hH.hierarchyPreUnion_operatorStageRel_zero, apply_operatorStageUnion_eq (φ.operator_mono Y)]

/-- Along `operatorStageRel (φ.operator Y)`, $(H)_0 = H_{<0}^{R_\Phi, \cup}$. -/
theorem cantorSection_operatorStageRel_zero_eq_preUnion {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) :
    cantorSection H 0 = hierarchyPreUnion (operatorStageRel (φ.operator Y)) H 0 :=
  hH.cantorSection_operatorStageRel_zero.trans hH.hierarchyPreUnion_operatorStageRel_zero.symm

/-- Along `operatorStageRel (φ.operator Y)`, the top-stage section $(H)_0$ equals the Knaster–Tarski
least fixed point `φ.lfp Y`. -/
theorem cantorSection_operatorStageRel_zero_eq_lfp {k : ℕ}
    {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ} {H : Set ℕ}
    (hH : IsTransfiniteHierarchy (operatorStageRel (φ.operator Y)) (stepFormula φ) Y H) :
    cantorSection H 0 = φ.lfp Y :=
  hH.cantorSection_operatorStageRel_zero.trans (φ.lfp_eq_operatorStageUnion Y).symm

end IsTransfiniteHierarchy

namespace IsATR0Model

/-- In an $\mathsf{ATR}_0$ $\omega$-model $\mathcal{M}$, if $Y_i \in \mathcal{M}$ and
`operatorStageRel (φ.operator Y) ∈ M`, then `φ.lfp Y ∈ M`. -/
theorem lfp_mem_of_operatorStageRel_mem {M : Set (Set ℕ)} (hM : IsATR0Model M)
    {k : ℕ} (φ : PosArithFormula 1 k) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M)
    (hR : operatorStageRel (φ.operator Y) ∈ M) : φ.lfp Y ∈ M := by
  obtain ⟨H, hHM, hH⟩ := hM.exists_transfiniteHierarchy hR
    (isRelWellFounded_codedRel_operatorStageRel (φ.operator_mono Y)) (stepFormula φ) hY
  rw [← hH.cantorSection_operatorStageRel_zero_eq_lfp]
  exact hM.isACA0Model.cantorSection_mem hHM 0

/-- Under the hypotheses of `IsATR0Model.lfp_mem_of_operatorStageRel_mem`, `φ.operator Y` admits a
fixed point in $\mathcal{M}$. -/
theorem exists_operator_fixedPoint_of_operatorStageRel_mem {M : Set (Set ℕ)}
    (hM : IsATR0Model M) {k : ℕ} (φ : PosArithFormula 1 k) {Y : Fin k → Set ℕ}
    (hY : ∀ i, Y i ∈ M) (hR : operatorStageRel (φ.operator Y) ∈ M) :
    ∃ X ∈ M, φ.operator Y X = X :=
  ⟨φ.lfp Y, hM.lfp_mem_of_operatorStageRel_mem φ hY hR, φ.operator_lfp_eq Y⟩

/-- If an $\mathsf{ATR}_0$ $\omega$-model $\mathcal{M}$ contains `operatorStageRel Φ` for every
positive arithmetical operator $\Phi$ over $\mathcal{M}$, then $\mathcal{M}$ satisfies
$\mathsf{FP}$. -/
theorem isFPModel_of_operatorStageRel_mem {M : Set (Set ℕ)} (hM : IsATR0Model M)
    (hRel : ∀ ⦃Φ : Set ℕ → Set ℕ⦄, IsPosArithOperatorOver M Φ → operatorStageRel Φ ∈ M) :
    IsFPModel M := by
  refine ⟨hM.empty_mem, fun Φ hΦ ↦ ?_⟩
  rcases hΦ with ⟨k, φ, Y, hY, rfl⟩
  exact hM.exists_operator_fixedPoint_of_operatorStageRel_mem φ hY (hRel ⟨k, φ, Y, hY, rfl⟩)

end IsATR0Model

/-- The full power set $\mathcal{P}(\mathbb{N}) = \mathrm{Set.univ}$ satisfies $\mathsf{ATR}_0$. -/
theorem isATR0Model_univ : IsATR0Model Set.univ := isFPModel_univ.isATR0Model

/-- The empty collection $\emptyset \subseteq \mathcal{P}(\mathbb{N})$ fails $\mathsf{ATR}_0$. -/
theorem not_isATR0Model_empty : ¬ IsATR0Model ∅ := fun h ↦ not_isACA0Model_empty h.isACA0Model

/-- The singleton $\{\mathbb{N}\}$ fails $\mathsf{ATR}_0$ since it omits $\emptyset$. -/
theorem not_isATR0Model_singleton_univ : ¬ IsATR0Model {Set.univ} :=
  fun h ↦ not_isACA0Model_singleton_univ h.isACA0Model

/-- The singleton $\{\emptyset\}$ fails $\mathsf{ATR}_0$ since it fails $\mathsf{ACA}_0$. -/
theorem not_isATR0Model_singleton_empty : ¬ IsATR0Model {∅} :=
  fun h ↦ not_isACA0Model_singleton_empty h.isACA0Model

/-- Nontrivial positive witness: there exists a nontrivial $\omega$-model satisfying
$\mathsf{ATR}_0$. -/
theorem exists_isATR0Model_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ IsATR0Model M :=
  ⟨Set.univ, isATR0Model_univ.nontrivial, isATR0Model_univ⟩

/-- Nonempty negative witness: there exists a nonempty $\omega$-model failing $\mathsf{ATR}_0$. -/
theorem exists_not_isATR0Model_nonempty : ∃ M : Set (Set ℕ), M.Nonempty ∧ ¬ IsATR0Model M :=
  ⟨{∅}, ⟨∅, Set.mem_singleton ∅⟩, not_isATR0Model_singleton_empty⟩

/-- Nontrivial negative witness: there exists a nontrivial $\omega$-model failing
$\mathsf{ATR}_0$. -/
theorem exists_not_isATR0Model_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ ¬ IsATR0Model M := by
  obtain ⟨M, hnt, hnot⟩ := exists_not_isACA0Model_nontrivial
  exact ⟨M, hnt, fun hATR ↦ hnot hATR.isACA0Model⟩

end StageHierarchyRealization
