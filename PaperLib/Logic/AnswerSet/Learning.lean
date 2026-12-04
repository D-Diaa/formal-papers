module

public import PaperLib.Logic.AnswerSet.Relational
public import PaperLib.Logic.AnswerSet.Normal
public import Mathlib.Data.ENat.BigOperators

/-!
# Inductive Learning of Answer Set Programs

This module formalizes Context-Dependent Partial Interpretations (CDPIs), Inductive Learning of
Answer Set Programs (ILASP) tasks, cost-optimal hypothesis selection, noisy weighted CDPI tasks,
and the fundamental properties of ILASP coverage and noisy penalty finiteness.

## Main declarations

- `AnswerSet.PartialInterp`, `AnswerSet.PartialInterp.Extends`: partial interpretations `(T, F)`
  of included and excluded ground atoms and the extension relation `T ⊆ I ∧ Disjoint F I`.
- `AnswerSet.CDPI`, `AnswerSet.CDPI.IsAcceptingAnswerSet`: Context-Dependent Partial
  Interpretations `⟨e_pi, C⟩` and accepting answer sets relative to a program `P`.
- `AnswerSet.ILASPTask`, `AnswerSet.ILASPTask.Covers`, `AnswerSet.hypothesisCost`,
  `AnswerSet.ILASPTask.IsOptimalHypothesis`: ILASP learning tasks `(B, E⁺, E⁻, H_M)`, task
  coverage, rule-cost sums (defaulting to `Rule.litCount`), and cost-optimal covering
  hypotheses.
- `AnswerSet.WeightedCDPI`, `AnswerSet.NoisyILASPTask`, `AnswerSet.NoisyILASPTask.posPenalty`,
  `AnswerSet.NoisyILASPTask.negPenalty`, `AnswerSet.NoisyILASPTask.totalPenalty`,
  `AnswerSet.NoisyILASPTask.totalScore`, `AnswerSet.NoisyILASPTask.IsOptimalHypothesis`: noisy
  weighted CDPI learning tasks with weights in `ℕ∞` and finite-penalty optimal hypotheses.
- `AnswerSet.CDPI.isAcceptingAnswerSet_empty_iff`,
  `AnswerSet.CDPI.exists_isAcceptingAnswerSet_empty_iff`,
  `AnswerSet.CDPI.isAcceptingAnswerSet_union_constraints_iff`,
  `AnswerSet.ILASPTask.covers_pos_empty_iff`,
  `AnswerSet.NoisyILASPTask.totalPenalty_ne_top_iff`,
  `AnswerSet.exists_optimal_constraint_hypothesis_example`,
  `AnswerSet.exists_optimal_noisy_hypothesis_example`: core coverage, constraint filtering,
  noisy penalty finiteness, and concrete optimal learning theorems.
-/

@[expose] public section

namespace AnswerSet

open Normal
open PaperLib.RelModelTheory (RelSignature RelAtom)

universe u

section PartialInterpretations

/-- A partial interpretation `⟨T, F⟩` specifying sets of included atoms `inclusions` and
excluded atoms `exclusions`. -/
@[ext]
structure PartialInterp (α : Type u) : Type u where
  /-- Atoms required to belong to an extending interpretation. -/
  inclusions : Set α
  /-- Atoms required to be absent from an extending interpretation. -/
  exclusions : Set α

namespace PartialInterp

/-- The empty partial interpretation `⟨∅, ∅⟩` imposing neither inclusions nor exclusions. -/
def empty {α : Type u} : PartialInterp α :=
  ⟨∅, ∅⟩

/-- Definitional unfolding of `PartialInterp.empty`. -/
lemma empty_def {α : Type u} : (empty : PartialInterp α) = ⟨∅, ∅⟩ := rfl

/-- The inclusion set of `PartialInterp.empty` is empty. -/
@[simp, grind =]
lemma empty_inclusions {α : Type u} : (empty : PartialInterp α).inclusions = ∅ := rfl

/-- The exclusion set of `PartialInterp.empty` is empty. -/
@[simp, grind =]
lemma empty_exclusions {α : Type u} : (empty : PartialInterp α).exclusions = ∅ := rfl

/-- Extension relation: an interpretation `I : Set α` extends `e = ⟨T, F⟩` when `T ⊆ I` and
`F` is disjoint from `I`. -/
def Extends {α : Type u} (I : Set α) (e : PartialInterp α) : Prop :=
  e.inclusions ⊆ I ∧ Disjoint e.exclusions I

/-- Definitional unfolding of `PartialInterp.Extends`. -/
lemma extends_def {α : Type u} (I : Set α) (e : PartialInterp α) :
    e.Extends I = (e.inclusions ⊆ I ∧ Disjoint e.exclusions I) := rfl

/-- Characterization of `PartialInterp.Extends`. -/
@[simp, grind =]
lemma extends_iff {α : Type u} (I : Set α) (e : PartialInterp α) :
    e.Extends I ↔ e.inclusions ⊆ I ∧ Disjoint e.exclusions I := Iff.rfl

/-- Every interpretation extends the empty partial interpretation `⟨∅, ∅⟩`. -/
lemma extends_empty {α : Type u} (I : Set α) :
    (⟨∅, ∅⟩ : PartialInterp α).Extends I := by
  simp

/-- Every interpretation extends `PartialInterp.empty`. -/
lemma extends_empty' {α : Type u} (I : Set α) :
    (empty : PartialInterp α).Extends I := by
  simp [empty_def]

/-- If `I` extends `e`, then `e.inclusions ⊆ I`. -/
lemma Extends.inclusions_subset {α : Type u} {I : Set α} {e : PartialInterp α}
    (h : e.Extends I) :
    e.inclusions ⊆ I :=
  h.1

/-- If `I` extends `e`, then `e.exclusions` is disjoint from `I`. -/
lemma Extends.disjoint_exclusions {α : Type u} {I : Set α} {e : PartialInterp α}
    (h : e.Extends I) :
    Disjoint e.exclusions I :=
  h.2

/-- Every atom in `e.inclusions` belongs to any interpretation extending `e`. -/
lemma Extends.mem_of_mem_inclusions {α : Type u} {I : Set α} {e : PartialInterp α}
    (h : e.Extends I) {a : α} (ha : a ∈ e.inclusions) :
    a ∈ I :=
  h.1 ha

/-- No atom in `e.exclusions` belongs to any interpretation extending `e`. -/
lemma Extends.notMem_of_mem_exclusions {α : Type u} {I : Set α} {e : PartialInterp α}
    (h : e.Extends I) {a : α} (ha : a ∈ e.exclusions) :
    a ∉ I :=
  Set.disjoint_left.mp h.2 ha

/-- Extension is antimonotone with respect to componentwise inclusion of partial
interpretations. -/
lemma Extends.mono {α : Type u} {I : Set α} {e₁ e₂ : PartialInterp α}
    (hinc : e₁.inclusions ⊆ e₂.inclusions) (hexc : e₁.exclusions ⊆ e₂.exclusions)
    (h : e₂.Extends I) :
    e₁.Extends I :=
  ⟨hinc.trans h.1, h.2.mono_left hexc⟩

/-- Consistency of a partial interpretation `⟨T, F⟩`: `T` and `F` are disjoint. -/
def Consistent {α : Type u} (e : PartialInterp α) : Prop :=
  Disjoint e.inclusions e.exclusions

/-- Definitional unfolding of `PartialInterp.Consistent`. -/
lemma consistent_def {α : Type u} (e : PartialInterp α) :
    e.Consistent = Disjoint e.inclusions e.exclusions := rfl

/-- Characterization of `PartialInterp.Consistent`. -/
@[simp, grind =]
lemma consistent_iff {α : Type u} (e : PartialInterp α) :
    e.Consistent ↔ Disjoint e.inclusions e.exclusions := Iff.rfl

/-- `e.inclusions` itself extends `e` if and only if `e` is consistent. -/
lemma extends_inclusions_iff {α : Type u} (e : PartialInterp α) :
    e.Extends e.inclusions ↔ e.Consistent := by
  simp [extends_iff, consistent_iff, disjoint_comm]

/-- A partial interpretation admits at least one extending interpretation if and only if it is
consistent. -/
lemma exists_extends_iff {α : Type u} (e : PartialInterp α) :
    (∃ I : Set α, e.Extends I) ↔ e.Consistent := by
  constructor
  · rintro ⟨I, hI⟩
    exact Set.disjoint_of_subset_left hI.1 hI.2.symm
  · intro hc
    exact ⟨e.inclusions, (extends_inclusions_iff e).mpr hc⟩

end PartialInterp

end PartialInterpretations

section CDPIExamples

/-- A Context-Dependent Partial Interpretation (CDPI) `⟨e_pi, C⟩` pairing a partial
interpretation with a context ASP program. -/
@[ext]
structure CDPI (α : Type u) : Type u where
  /-- The partial interpretation required of an accepting answer set. -/
  partialInterp : PartialInterp α
  /-- The context program combined with the candidate program when checking acceptance. -/
  context : Program α

namespace CDPI

/-- Accepting answer set relation: `I` is an accepting answer set of `e` with respect to `P`
when `I ∈ answerSets (P ∪ e.context)` and `I` extends `e.partialInterp`. -/
def IsAcceptingAnswerSet {α : Type u} (P : Program α) (e : CDPI α) (I : Set α) : Prop :=
  I ∈ answerSets (P ∪ e.context) ∧ e.partialInterp.Extends I

/-- Definitional unfolding of `CDPI.IsAcceptingAnswerSet`. -/
lemma isAcceptingAnswerSet_def {α : Type u} (P : Program α) (e : CDPI α) (I : Set α) :
    e.IsAcceptingAnswerSet P I =
      (I ∈ answerSets (P ∪ e.context) ∧ e.partialInterp.Extends I) := rfl

/-- Characterization of `CDPI.IsAcceptingAnswerSet`. -/
@[simp, grind =]
lemma isAcceptingAnswerSet_iff {α : Type u} (P : Program α) (e : CDPI α) (I : Set α) :
    e.IsAcceptingAnswerSet P I ↔
      I ∈ answerSets (P ∪ e.context) ∧ e.partialInterp.Extends I := Iff.rfl

/-- An accepting answer set belongs to `answerSets (P ∪ e.context)`. -/
lemma IsAcceptingAnswerSet.mem_answerSets {α : Type u} {P : Program α} {e : CDPI α} {I : Set α}
    (h : e.IsAcceptingAnswerSet P I) :
    I ∈ answerSets (P ∪ e.context) :=
  h.1

/-- An accepting answer set is a stable model of `P ∪ e.context`. -/
lemma IsAcceptingAnswerSet.isStableModel {α : Type u} {P : Program α} {e : CDPI α} {I : Set α}
    (h : e.IsAcceptingAnswerSet P I) :
    IsStableModel (P ∪ e.context) I :=
  (mem_answerSets_iff (P ∪ e.context) I).mp h.1

/-- An accepting answer set extends `e.partialInterp`. -/
lemma IsAcceptingAnswerSet.extends {α : Type u} {P : Program α} {e : CDPI α} {I : Set α}
    (h : e.IsAcceptingAnswerSet P I) :
    e.partialInterp.Extends I :=
  h.2

/-- An interpretation is an accepting answer set of the empty-partial-interpretation CDPI
`⟨⟨∅, ∅⟩, C⟩` with respect to `P` if and only if `I ∈ answerSets (P ∪ C)`. -/
theorem isAcceptingAnswerSet_empty_iff {α : Type u} (P C : Program α) (I : Set α) :
    (⟨⟨∅, ∅⟩, C⟩ : CDPI α).IsAcceptingAnswerSet P I ↔ I ∈ answerSets (P ∪ C) := by
  simp

/-- The empty-partial-interpretation CDPI `⟨⟨∅, ∅⟩, C⟩` admits an accepting answer set with
respect to `P` if and only if `answerSets (P ∪ C)` is nonempty. -/
theorem exists_isAcceptingAnswerSet_empty_iff {α : Type u} (P C : Program α) :
    (∃ I, (⟨⟨∅, ∅⟩, C⟩ : CDPI α).IsAcceptingAnswerSet P I) ↔
      (answerSets (P ∪ C)).Nonempty := by
  simp [Set.Nonempty]

/-- Acceptance of a context-free CDPI `⟨pi, ∅⟩` reduces to membership in `answerSets P` and
extension of `pi`. -/
lemma isAcceptingAnswerSet_empty_context_iff {α : Type u} (P : Program α)
    (pi : PartialInterp α) (I : Set α) :
    (⟨pi, ∅⟩ : CDPI α).IsAcceptingAnswerSet P I ↔ I ∈ answerSets P ∧ pi.Extends I := by
  simp

/-- Constraint filtering for CDPIs: when `H` consists solely of constraints, `I` is an accepting
answer set of `e` with respect to `B ∪ H` if and only if `I` is an accepting answer set of `e`
with respect to `B` and `I` models `H`. -/
theorem isAcceptingAnswerSet_union_constraints_iff {α : Type u} {B H : Program α}
    (hH : ∀ c ∈ H, c.isConstraint) (e : CDPI α) (I : Set α) :
    e.IsAcceptingAnswerSet (B ∪ H) I ↔ e.IsAcceptingAnswerSet B I ∧ IsModel H I := by
  simp only [isAcceptingAnswerSet_iff, mem_answerSets_iff]
  rw [Set.union_right_comm B H e.context, isStableModel_union_constraints_iff hH I]
  tauto

end CDPI

end CDPIExamples

section ILASPTasks

/-- An Inductive Learning of Answer Set Programs (ILASP) task `⟨B, E⁺, E⁻, H_M⟩`. -/
@[ext]
structure ILASPTask (α : Type u) : Type u where
  /-- Background knowledge ASP program `B`. -/
  background : Program α
  /-- Positive CDPI examples `E⁺`. -/
  posExamples : Set (CDPI α)
  /-- Negative CDPI examples `E⁻`. -/
  negExamples : Set (CDPI α)
  /-- Hypothesis space `H_M` of admissible candidate programs. -/
  hypothesisSpace : Set (Program α)

namespace ILASPTask

/-- Task coverage: `H` covers `T` when every positive example in `T.posExamples` admits an
accepting answer set with respect to `T.background ∪ H`, and no negative example in
`T.negExamples` admits an accepting answer set with respect to `T.background ∪ H`. -/
def Covers {α : Type u} (T : ILASPTask α) (H : Program α) : Prop :=
  (∀ e ∈ T.posExamples, ∃ I, e.IsAcceptingAnswerSet (T.background ∪ H) I) ∧
  (∀ e ∈ T.negExamples, ∀ I, ¬ e.IsAcceptingAnswerSet (T.background ∪ H) I)

/-- Definitional unfolding of `ILASPTask.Covers`. -/
lemma covers_def {α : Type u} (T : ILASPTask α) (H : Program α) :
    T.Covers H =
      ((∀ e ∈ T.posExamples, ∃ I, e.IsAcceptingAnswerSet (T.background ∪ H) I) ∧
        (∀ e ∈ T.negExamples, ∀ I, ¬ e.IsAcceptingAnswerSet (T.background ∪ H) I)) := rfl

/-- Characterization of `ILASPTask.Covers`. -/
@[simp, grind =]
lemma covers_iff {α : Type u} (T : ILASPTask α) (H : Program α) :
    T.Covers H ↔
      (∀ e ∈ T.posExamples, ∃ I, e.IsAcceptingAnswerSet (T.background ∪ H) I) ∧
      (∀ e ∈ T.negExamples, ∀ I, ¬ e.IsAcceptingAnswerSet (T.background ∪ H) I) := Iff.rfl

/-- Positive coverage extracted from `T.Covers H`. -/
lemma Covers.pos {α : Type u} {T : ILASPTask α} {H : Program α} (h : T.Covers H)
    {e : CDPI α} (he : e ∈ T.posExamples) :
    ∃ I, e.IsAcceptingAnswerSet (T.background ∪ H) I :=
  h.1 e he

/-- Negative coverage extracted from `T.Covers H`. -/
lemma Covers.neg {α : Type u} {T : ILASPTask α} {H : Program α} (h : T.Covers H)
    {e : CDPI α} (he : e ∈ T.negExamples) (I : Set α) :
    ¬ e.IsAcceptingAnswerSet (T.background ∪ H) I :=
  h.2 e he I

/-- Any hypothesis covers a task with empty positive and negative example sets. -/
lemma covers_empty_examples {α : Type u} (B : Program α) (S : Set (Program α)) (H : Program α) :
    ({ background := B, posExamples := ∅, negExamples := ∅,
        hypothesisSpace := S } : ILASPTask α).Covers H := by
  simp

/-- If `H` covers a task containing an empty-partial-interpretation positive example
`⟨⟨∅, ∅⟩, C⟩`, then `answerSets (T.background ∪ H ∪ C)` is nonempty. -/
theorem Covers.nonempty_answerSets_of_empty_pos {α : Type u} {T : ILASPTask α} {H C : Program α}
    (hcov : T.Covers H) (he : (⟨⟨∅, ∅⟩, C⟩ : CDPI α) ∈ T.posExamples) :
    (answerSets (T.background ∪ H ∪ C)).Nonempty :=
  (CDPI.exists_isAcceptingAnswerSet_empty_iff (T.background ∪ H) C).mp (hcov.pos he)

/-- Coverage of a task with a single empty-partial-interpretation positive example `⟨⟨∅, ∅⟩, C⟩`
and no negative examples holds if and only if `answerSets (T.background ∪ H ∪ C)` is
nonempty. -/
theorem covers_pos_empty_iff {α : Type u} {T : ILASPTask α} {C H : Program α}
    (hpos : T.posExamples = {⟨⟨∅, ∅⟩, C⟩}) (hneg : T.negExamples = ∅) :
    T.Covers H ↔ (answerSets (T.background ∪ H ∪ C)).Nonempty := by
  simp [covers_iff, hpos, hneg, Set.Nonempty]

/-- Characterization of ILASP coverage for a constraint-only hypothesis `H`: every positive
example retains a background accepting answer set modeling `H`, while every background accepting
answer set of a negative example falsifies `H`. -/
theorem covers_constraints_iff {α : Type u} (T : ILASPTask α) {H : Program α}
    (hH : ∀ c ∈ H, c.isConstraint) :
    T.Covers H ↔
      (∀ e ∈ T.posExamples, ∃ I, e.IsAcceptingAnswerSet T.background I ∧ IsModel H I) ∧
      (∀ e ∈ T.negExamples, ∀ I, e.IsAcceptingAnswerSet T.background I → ¬ IsModel H I) := by
  simp only [covers_iff, CDPI.isAcceptingAnswerSet_union_constraints_iff hH]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨hp, fun e he I hI hm ↦ hn e he I ⟨hI, hm⟩⟩
  · rintro ⟨hp, hn⟩
    exact ⟨hp, fun e he I ⟨hI, hm⟩ ↦ hn e he I hI hm⟩

end ILASPTask

/-- Cost of a finite hypothesis `H : Finset (Rule α)` under a rule-cost function `costFn`,
defaulting to the literal count `Rule.litCount`. -/
def hypothesisCost {α : Type u} (costFn : Rule α → ℕ := Rule.litCount)
    (H : Finset (Rule α)) : ℕ :=
  ∑ r ∈ H, costFn r

/-- Definitional unfolding of `hypothesisCost`. -/
lemma hypothesisCost_def {α : Type u} (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    hypothesisCost costFn H = ∑ r ∈ H, costFn r := rfl

/-- The empty hypothesis has zero cost. -/
@[simp, grind =]
lemma hypothesisCost_empty {α : Type u} (costFn : Rule α → ℕ) :
    hypothesisCost costFn (∅ : Finset (Rule α)) = 0 :=
  Finset.sum_empty

/-- Cost of a singleton hypothesis `{r}` is `costFn r`. -/
@[simp, grind =]
lemma hypothesisCost_singleton {α : Type u} (costFn : Rule α → ℕ) (r : Rule α) :
    hypothesisCost costFn ({r} : Finset (Rule α)) = costFn r :=
  Finset.sum_singleton costFn r

/-- Insertion law for `hypothesisCost`. -/
lemma hypothesisCost_insert {α : Type u} [DecidableEq (Rule α)] (costFn : Rule α → ℕ)
    {r : Rule α} {H : Finset (Rule α)} (hr : r ∉ H) :
    hypothesisCost costFn (insert r H) = costFn r + hypothesisCost costFn H :=
  Finset.sum_insert hr

/-- Monotonicity of `hypothesisCost` under finite set inclusion. -/
lemma hypothesisCost_mono {α : Type u} (costFn : Rule α → ℕ) {H₁ H₂ : Finset (Rule α)}
    (h : H₁ ⊆ H₂) :
    hypothesisCost costFn H₁ ≤ hypothesisCost costFn H₂ :=
  Finset.sum_le_sum_of_subset h

/-- Lower bound on `hypothesisCost` from any single rule belonging to `H`. -/
lemma single_le_hypothesisCost {α : Type u} (costFn : Rule α → ℕ) {H : Finset (Rule α)}
    {r : Rule α} (hr : r ∈ H) :
    costFn r ≤ hypothesisCost costFn H :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr

namespace ILASPTask

/-- Cost-optimal hypothesis for an ILASP task `T`: `H` belongs to `T.hypothesisSpace`, covers
`T`, and has cost no greater than any other finite covering hypothesis in `T.hypothesisSpace`. -/
def IsOptimalHypothesis {α : Type u} (T : ILASPTask α)
    (costFn : Rule α → ℕ := Rule.litCount) (H : Finset (Rule α)) : Prop :=
  (↑H : Program α) ∈ T.hypothesisSpace ∧ T.Covers ↑H ∧
  ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace → T.Covers ↑H' →
    hypothesisCost costFn H ≤ hypothesisCost costFn H'

/-- Definitional unfolding of `ILASPTask.IsOptimalHypothesis`. -/
lemma isOptimalHypothesis_def {α : Type u} (T : ILASPTask α)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.IsOptimalHypothesis costFn H =
      ((↑H : Program α) ∈ T.hypothesisSpace ∧ T.Covers ↑H ∧
        ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace → T.Covers ↑H' →
          hypothesisCost costFn H ≤ hypothesisCost costFn H') := rfl

/-- Characterization of `ILASPTask.IsOptimalHypothesis`. -/
lemma isOptimalHypothesis_iff {α : Type u} (T : ILASPTask α)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.IsOptimalHypothesis costFn H ↔
      (↑H : Program α) ∈ T.hypothesisSpace ∧ T.Covers ↑H ∧
      ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace → T.Covers ↑H' →
        hypothesisCost costFn H ≤ hypothesisCost costFn H' := Iff.rfl

/-- An optimal hypothesis belongs to the task's hypothesis space. -/
lemma IsOptimalHypothesis.mem_hypothesisSpace {α : Type u} {T : ILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H) :
    (↑H : Program α) ∈ T.hypothesisSpace :=
  h.1

/-- An optimal hypothesis covers the task. -/
lemma IsOptimalHypothesis.covers {α : Type u} {T : ILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H) :
    T.Covers ↑H :=
  h.2.1

/-- An optimal hypothesis has cost at most any other covering hypothesis in the hypothesis
space. -/
lemma IsOptimalHypothesis.cost_le {α : Type u} {T : ILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H)
    {H' : Finset (Rule α)} (hmem : (↑H' : Program α) ∈ T.hypothesisSpace)
    (hcov : T.Covers ↑H') :
    hypothesisCost costFn H ≤ hypothesisCost costFn H' :=
  h.2.2 H' hmem hcov

end ILASPTask

end ILASPTasks

section NoisyLearning

/-- A weighted CDPI example pairing a CDPI `cdpi` with a penalty weight `weight : ℕ∞`. -/
@[ext]
structure WeightedCDPI (α : Type u) : Type u where
  /-- Underlying CDPI example. -/
  cdpi : CDPI α
  /-- Penalty weight in `ℕ∞` incurred when the example is left uncovered (`⊤` for hard). -/
  weight : ℕ∞

/-- A noisy ILASP learning task `⟨B, E⁺, E⁻, H_M⟩` with finite sets of weighted positive and
negative CDPI examples. -/
@[ext]
structure NoisyILASPTask (α : Type u) : Type u where
  /-- Background knowledge ASP program `B`. -/
  background : Program α
  /-- Finite set of weighted positive CDPI examples. -/
  posExamples : Finset (WeightedCDPI α)
  /-- Finite set of weighted negative CDPI examples. -/
  negExamples : Finset (WeightedCDPI α)
  /-- Hypothesis space `H_M` of admissible candidate programs. -/
  hypothesisSpace : Set (Program α)

namespace NoisyILASPTask

/-- Forgets weights to obtain the underlying unweighted `ILASPTask`. -/
def toILASPTask {α : Type u} (T : NoisyILASPTask α) : ILASPTask α where
  background := T.background
  posExamples := WeightedCDPI.cdpi '' (T.posExamples : Set (WeightedCDPI α))
  negExamples := WeightedCDPI.cdpi '' (T.negExamples : Set (WeightedCDPI α))
  hypothesisSpace := T.hypothesisSpace

/-- Background of `T.toILASPTask`. -/
@[simp, grind =]
lemma toILASPTask_background {α : Type u} (T : NoisyILASPTask α) :
    T.toILASPTask.background = T.background := rfl

/-- Positive examples of `T.toILASPTask`. -/
@[simp, grind =]
lemma toILASPTask_posExamples {α : Type u} (T : NoisyILASPTask α) :
    T.toILASPTask.posExamples = WeightedCDPI.cdpi '' (T.posExamples : Set (WeightedCDPI α)) := rfl

/-- Negative examples of `T.toILASPTask`. -/
@[simp, grind =]
lemma toILASPTask_negExamples {α : Type u} (T : NoisyILASPTask α) :
    T.toILASPTask.negExamples = WeightedCDPI.cdpi '' (T.negExamples : Set (WeightedCDPI α)) := rfl

/-- Hypothesis space of `T.toILASPTask`. -/
@[simp, grind =]
lemma toILASPTask_hypothesisSpace {α : Type u} (T : NoisyILASPTask α) :
    T.toILASPTask.hypothesisSpace = T.hypothesisSpace := rfl

/-- Characterization of strict coverage of `T.toILASPTask`. -/
lemma covers_toILASPTask_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.toILASPTask.Covers H ↔
      (∀ w ∈ T.posExamples, ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) ∧
      (∀ w ∈ T.negExamples, ∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) := by
  simp [ILASPTask.covers_iff]

/-- Finite subset of positive weighted examples in `T` left uncovered by `H`. -/
noncomputable def uncoveredPos {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    Finset (WeightedCDPI α) := by
  classical
  exact T.posExamples.filter
    (fun w ↦ ¬ ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I)

/-- Finite subset of negative weighted examples in `T` left uncovered by `H`. -/
noncomputable def uncoveredNeg {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    Finset (WeightedCDPI α) := by
  classical
  exact T.negExamples.filter
    (fun w ↦ ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I)

/-- Membership characterization for `NoisyILASPTask.uncoveredPos`. -/
@[simp, grind =]
lemma mem_uncoveredPos_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α)
    (w : WeightedCDPI α) :
    w ∈ T.uncoveredPos H ↔
      w ∈ T.posExamples ∧ ∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I := by
  classical
  simp [uncoveredPos]

/-- Membership characterization for `NoisyILASPTask.uncoveredNeg`. -/
@[simp, grind =]
lemma mem_uncoveredNeg_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α)
    (w : WeightedCDPI α) :
    w ∈ T.uncoveredNeg H ↔
      w ∈ T.negExamples ∧ ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I := by
  classical
  simp [uncoveredNeg]

/-- `T.uncoveredPos H` is empty if and only if `H` covers every positive example in `T`. -/
lemma uncoveredPos_eq_empty_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.uncoveredPos H = ∅ ↔
      ∀ w ∈ T.posExamples, ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_uncoveredPos_iff, not_and, not_forall,
    not_not]

/-- `T.uncoveredNeg H` is empty if and only if `H` covers every negative example in `T`. -/
lemma uncoveredNeg_eq_empty_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.uncoveredNeg H = ∅ ↔
      ∀ w ∈ T.negExamples, ∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_uncoveredNeg_iff, not_and, not_exists]

/-- Sum of penalty weights over all uncovered positive examples in `T` under `H`. -/
noncomputable def posPenalty {α : Type u} (T : NoisyILASPTask α) (H : Program α) : ℕ∞ :=
  ∑ w ∈ T.uncoveredPos H, w.weight

/-- Definitional unfolding of `NoisyILASPTask.posPenalty`. -/
lemma posPenalty_def {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.posPenalty H = ∑ w ∈ T.uncoveredPos H, w.weight := rfl

/-- Sum of penalty weights over all uncovered negative examples in `T` under `H`. -/
noncomputable def negPenalty {α : Type u} (T : NoisyILASPTask α) (H : Program α) : ℕ∞ :=
  ∑ w ∈ T.uncoveredNeg H, w.weight

/-- Definitional unfolding of `NoisyILASPTask.negPenalty`. -/
lemma negPenalty_def {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.negPenalty H = ∑ w ∈ T.uncoveredNeg H, w.weight := rfl

/-- Total penalty `posPenalty T H + negPenalty T H` in `ℕ∞` incurred by `H` on `T`. -/
noncomputable def totalPenalty {α : Type u} (T : NoisyILASPTask α) (H : Program α) : ℕ∞ :=
  T.posPenalty H + T.negPenalty H

/-- Definitional unfolding of `NoisyILASPTask.totalPenalty`. -/
lemma totalPenalty_def {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.totalPenalty H = T.posPenalty H + T.negPenalty H := rfl

/-- Lower bound on `posPenalty` from a single uncovered positive example. -/
lemma single_le_posPenalty {α : Type u} {T : NoisyILASPTask α} {H : Program α}
    {w : WeightedCDPI α} (hw : w ∈ T.posExamples)
    (huncov : ∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) :
    w.weight ≤ T.posPenalty H := by
  rw [posPenalty_def]
  exact Finset.single_le_sum (fun _ _ ↦ zero_le)
    ((mem_uncoveredPos_iff T H w).mpr ⟨hw, huncov⟩)

/-- Lower bound on `negPenalty` from a single uncovered negative example. -/
lemma single_le_negPenalty {α : Type u} {T : NoisyILASPTask α} {H : Program α}
    {w : WeightedCDPI α} (hw : w ∈ T.negExamples)
    (huncov : ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) :
    w.weight ≤ T.negPenalty H := by
  rw [negPenalty_def]
  exact Finset.single_le_sum (fun _ _ ↦ zero_le)
    ((mem_uncoveredNeg_iff T H w).mpr ⟨hw, huncov⟩)

/-- Characterization of `posPenalty T H = ⊤`. -/
lemma posPenalty_eq_top_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.posPenalty H = ⊤ ↔
      ∃ w ∈ T.posExamples,
        (∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) ∧ w.weight = ⊤ := by
  rw [posPenalty_def, ENat.sum_eq_top]
  simp only [mem_uncoveredPos_iff, and_assoc]

/-- Characterization of `negPenalty T H = ⊤`. -/
lemma negPenalty_eq_top_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.negPenalty H = ⊤ ↔
      ∃ w ∈ T.negExamples,
        (∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) ∧ w.weight = ⊤ := by
  rw [negPenalty_def, ENat.sum_eq_top]
  simp only [mem_uncoveredNeg_iff, and_assoc]

/-- Characterization of `totalPenalty T H = ⊤`. -/
lemma totalPenalty_eq_top_iff {α : Type u} (T : NoisyILASPTask α) (H : Program α) :
    T.totalPenalty H = ⊤ ↔
      (∃ w ∈ T.posExamples,
        (∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) ∧ w.weight = ⊤) ∨
      (∃ w ∈ T.negExamples,
        (∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) ∧ w.weight = ⊤) := by
  rw [totalPenalty_def, ENat.add_eq_top, posPenalty_eq_top_iff, negPenalty_eq_top_iff]

/-- If every positive example is covered by `H`, then `T.posPenalty H = 0`. -/
lemma posPenalty_eq_zero_of_covered {α : Type u} (T : NoisyILASPTask α) (H : Program α)
    (hcov : ∀ w ∈ T.posExamples, ∃ I, w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) :
    T.posPenalty H = 0 := by
  rw [posPenalty_def, (uncoveredPos_eq_empty_iff T H).mpr hcov, Finset.sum_empty]

/-- If every negative example is covered by `H`, then `T.negPenalty H = 0`. -/
lemma negPenalty_eq_zero_of_covered {α : Type u} (T : NoisyILASPTask α) (H : Program α)
    (hcov : ∀ w ∈ T.negExamples, ∀ I, ¬ w.cdpi.IsAcceptingAnswerSet (T.background ∪ H) I) :
    T.negPenalty H = 0 := by
  rw [negPenalty_def, (uncoveredNeg_eq_empty_iff T H).mpr hcov, Finset.sum_empty]

/-- If `H` strictly covers all examples in `T`, then `T.totalPenalty H = 0`. -/
lemma totalPenalty_eq_zero_of_covers {α : Type u} (T : NoisyILASPTask α) (H : Program α)
    (hcov : T.toILASPTask.Covers H) :
    T.totalPenalty H = 0 := by
  rw [covers_toILASPTask_iff] at hcov
  rw [totalPenalty_def, posPenalty_eq_zero_of_covered T H hcov.1,
    negPenalty_eq_zero_of_covered T H hcov.2, add_zero]

/-- Finiteness of total penalty under all-infinite weights: when every example in `T.posExamples`
and `T.negExamples` carries weight `⊤`, `T.totalPenalty H ≠ ⊤` holds if and only if `H`
strictly covers `T.toILASPTask`. -/
theorem totalPenalty_ne_top_iff {α : Type u} (T : NoisyILASPTask α)
    (hpos : ∀ w ∈ T.posExamples, w.weight = ⊤)
    (hneg : ∀ w ∈ T.negExamples, w.weight = ⊤) (H : Program α) :
    T.totalPenalty H ≠ ⊤ ↔ T.toILASPTask.Covers H := by
  rw [ne_eq, totalPenalty_eq_top_iff, covers_toILASPTask_iff]
  constructor
  · intro hne
    push Not at hne
    refine ⟨fun w hw ↦ ?_, fun w hw I ↦ ?_⟩
    · by_contra huncov
      push Not at huncov
      exact hne.1 w hw huncov (hpos w hw)
    · by_contra hacc
      exact hne.2 w hw ⟨I, hacc⟩ (hneg w hw)
  · rintro ⟨hcovP, hcovN⟩ (⟨w, hw, huncov, _⟩ | ⟨w, hw, ⟨I, hacc⟩, _⟩)
    · obtain ⟨I, hI⟩ := hcovP w hw
      exact huncov I hI
    · exact hcovN w hw I hacc

/-- Total weighted objective `(hypothesisCost costFn H : ℕ∞) + T.totalPenalty ↑H` for a finite
hypothesis `H` on a noisy ILASP task `T`. -/
noncomputable def totalScore {α : Type u} (T : NoisyILASPTask α)
    (costFn : Rule α → ℕ := Rule.litCount) (H : Finset (Rule α)) : ℕ∞ :=
  (hypothesisCost costFn H : ℕ∞) + T.totalPenalty ↑H

/-- Definitional unfolding of `NoisyILASPTask.totalScore`. -/
lemma totalScore_def {α : Type u} (T : NoisyILASPTask α)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.totalScore costFn H = (hypothesisCost costFn H : ℕ∞) + T.totalPenalty ↑H := rfl

/-- Optimal hypothesis for a noisy ILASP task `T`: `H` belongs to `T.hypothesisSpace`, incurs
finite total penalty (covering every `⊤`-weighted hard example), and minimizes `totalScore`
over all finite hypotheses in `T.hypothesisSpace`. -/
def IsOptimalHypothesis {α : Type u} (T : NoisyILASPTask α)
    (costFn : Rule α → ℕ := Rule.litCount) (H : Finset (Rule α)) : Prop :=
  (↑H : Program α) ∈ T.hypothesisSpace ∧ T.totalPenalty ↑H ≠ ⊤ ∧
  ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace →
    T.totalScore costFn H ≤ T.totalScore costFn H'

/-- Definitional unfolding of `NoisyILASPTask.IsOptimalHypothesis`. -/
lemma isOptimalHypothesis_def {α : Type u} (T : NoisyILASPTask α)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.IsOptimalHypothesis costFn H =
      ((↑H : Program α) ∈ T.hypothesisSpace ∧ T.totalPenalty ↑H ≠ ⊤ ∧
        ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace →
          T.totalScore costFn H ≤ T.totalScore costFn H') := rfl

/-- Characterization of `NoisyILASPTask.IsOptimalHypothesis`. -/
@[simp, grind =]
lemma isOptimalHypothesis_iff {α : Type u} (T : NoisyILASPTask α)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.IsOptimalHypothesis costFn H ↔
      (↑H : Program α) ∈ T.hypothesisSpace ∧ T.totalPenalty ↑H ≠ ⊤ ∧
      ∀ H' : Finset (Rule α), (↑H' : Program α) ∈ T.hypothesisSpace →
        T.totalScore costFn H ≤ T.totalScore costFn H' := Iff.rfl

/-- An optimal noisy hypothesis belongs to the task's hypothesis space. -/
lemma IsOptimalHypothesis.mem_hypothesisSpace {α : Type u} {T : NoisyILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H) :
    (↑H : Program α) ∈ T.hypothesisSpace :=
  h.1

/-- An optimal noisy hypothesis has finite total penalty. -/
lemma IsOptimalHypothesis.totalPenalty_ne_top {α : Type u} {T : NoisyILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H) :
    T.totalPenalty ↑H ≠ ⊤ :=
  h.2.1

/-- An optimal noisy hypothesis minimizes `totalScore` over `T.hypothesisSpace`. -/
lemma IsOptimalHypothesis.totalScore_le {α : Type u} {T : NoisyILASPTask α}
    {costFn : Rule α → ℕ} {H : Finset (Rule α)} (h : T.IsOptimalHypothesis costFn H)
    {H' : Finset (Rule α)} (hmem : (↑H' : Program α) ∈ T.hypothesisSpace) :
    T.totalScore costFn H ≤ T.totalScore costFn H' :=
  h.2.2 H' hmem

/-- When every example in a noisy ILASP task `T` has weight `⊤`, noisy optimality coincides
with strict ILASP optimality for `T.toILASPTask`. -/
theorem isOptimalHypothesis_of_all_top_iff {α : Type u} (T : NoisyILASPTask α)
    (hpos : ∀ w ∈ T.posExamples, w.weight = ⊤)
    (hneg : ∀ w ∈ T.negExamples, w.weight = ⊤)
    (costFn : Rule α → ℕ) (H : Finset (Rule α)) :
    T.IsOptimalHypothesis costFn H ↔ T.toILASPTask.IsOptimalHypothesis costFn H := by
  simp only [isOptimalHypothesis_iff, ILASPTask.isOptimalHypothesis_iff,
    toILASPTask_hypothesisSpace, totalPenalty_ne_top_iff T hpos hneg]
  constructor
  · rintro ⟨hmem, hcov, hopt⟩
    refine ⟨hmem, hcov, fun H' hmem' hcov' ↦ ?_⟩
    have hle := hopt H' hmem'
    rw [totalScore_def, totalScore_def, totalPenalty_eq_zero_of_covers T _ hcov,
      totalPenalty_eq_zero_of_covers T _ hcov', add_zero, add_zero, ENat.natCast_le_natCast]
      at hle
    exact hle
  · rintro ⟨hmem, hcov, hopt⟩
    refine ⟨hmem, hcov, fun H' hmem' ↦ ?_⟩
    rw [totalScore_def, totalScore_def, totalPenalty_eq_zero_of_covers T _ hcov, add_zero]
    by_cases hcov' : T.toILASPTask.Covers ↑H'
    · rw [totalPenalty_eq_zero_of_covers T _ hcov', add_zero, ENat.natCast_le_natCast]
      exact hopt H' hmem' hcov'
    · have htop : T.totalPenalty ↑H' = ⊤ := by
        by_contra hne
        exact hcov' ((totalPenalty_ne_top_iff T hpos hneg ↑H').mp hne)
      rw [htop, ENat.add_eq_top.mpr (Or.inr rfl)]
      exact le_top

end NoisyILASPTask

end NoisyLearning

section Examples

private lemma example_two_atom_stable_left :
    let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
    let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
    let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
    let r₀ : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₁]⟩
    let r₁ : Rule (RelAtom Sig Bool) := ⟨.atom a₁, [], [a₀]⟩
    IsStableModel ({r₀, r₁} : GroundProgram Sig Bool) {a₀} := by
  intro Sig a₀ a₁ r₀ r₁
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  rw [isStableModel_iff]
  refine ⟨?_, ?_⟩
  · rw [isModel_iff]
    rintro r' hr'
    rw [mem_reduct_iff] at hr'
    rcases hr' with ⟨r, hrB, hneg, rfl⟩
    rcases hrB with rfl | rfl
    · simp [r₀]
    · exfalso
      exact hneg a₀ (by simp [r₁]) (Set.mem_singleton a₀)
  · intro J hJI hJ
    refine Set.Subset.antisymm hJI ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hr₀ : ⟨.atom a₀, [], []⟩ ∈ reduct ({r₀, r₁} : GroundProgram Sig Bool) {a₀} := by
      rw [mem_reduct_iff]
      refine ⟨r₀, Set.mem_insert r₀ {r₁}, ?_, rfl⟩
      intro b hb
      simp only [r₀, List.mem_singleton] at hb
      subst hb
      exact hne.symm
    have hsat := (isModel_iff _ J).mp hJ ⟨.atom a₀, [], []⟩ hr₀
    rw [Rule.satisfies_atom_iff] at hsat
    exact hsat (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)

private lemma example_two_atom_stable_right :
    let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
    let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
    let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
    let r₀ : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₁]⟩
    let r₁ : Rule (RelAtom Sig Bool) := ⟨.atom a₁, [], [a₀]⟩
    IsStableModel ({r₀, r₁} : GroundProgram Sig Bool) {a₁} := by
  intro Sig a₀ a₁ r₀ r₁
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  rw [isStableModel_iff]
  refine ⟨?_, ?_⟩
  · rw [isModel_iff]
    rintro r' hr'
    rw [mem_reduct_iff] at hr'
    rcases hr' with ⟨r, hrB, hneg, rfl⟩
    rcases hrB with rfl | rfl
    · exfalso
      exact hneg a₁ (by simp [r₀]) (Set.mem_singleton a₁)
    · simp [r₁]
  · intro J hJI hJ
    refine Set.Subset.antisymm hJI ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hr₁ : ⟨.atom a₁, [], []⟩ ∈ reduct ({r₀, r₁} : GroundProgram Sig Bool) {a₁} := by
      rw [mem_reduct_iff]
      refine ⟨r₁, Set.mem_insert_of_mem r₀ (Set.mem_singleton r₁), ?_, rfl⟩
      intro b hb
      simp only [r₁, List.mem_singleton] at hb
      subst hb
      exact hne
    have hsat := (isModel_iff _ J).mp hJ ⟨.atom a₁, [], []⟩ hr₁
    rw [Rule.satisfies_atom_iff] at hsat
    exact hsat (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)

private lemma example_one_le_litCount_of_satisfiable {α : Type u} {B : Program α}
    {H' : Finset (Rule α)} {I : Set α} (hI : IsStableModel (B ∪ ↑H') I) {r : Rule α}
    (hr : r ∈ H') :
    1 ≤ r.litCount := by
  by_contra hlt
  have hzero : r.litCount = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ hlt hp)
  rw [Rule.litCount_def] at hzero
  have hhead0 : r.head.litCount = 0 := by omega
  have hpos0 : r.posBody.length = 0 := by omega
  have hneg0 : r.negBody.length = 0 := by omega
  have hbot : r.head = .bot := by
    cases h : r.head with
    | bot => rfl
    | atom a => simp [h] at hhead0
  have hposNil : r.posBody = [] := List.eq_nil_of_length_eq_zero hpos0
  have hnegNil : r.negBody = [] := List.eq_nil_of_length_eq_zero hneg0
  have hsat := (isModel_iff _ I).mp hI.isModel r (Set.mem_union_right B hr)
  rcases r with ⟨hd, pos, neg⟩
  dsimp at hbot hposNil hnegNil
  subst hbot hposNil hnegNil
  rw [Rule.satisfies_bot_iff] at hsat
  simp at hsat

/-- Concrete nontrivial ILASP learning example over a 2-atom relational background program
with one positive CDPI and one negative CDPI, admitting a unique 1-literal constraint hypothesis
that covers the task and is cost-optimal across all finite ground programs. -/
theorem exists_optimal_constraint_hypothesis_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (T : ILASPTask (RelAtom Sig Const))
      (H : Finset (Rule (RelAtom Sig Const)))
      (ePos eNeg : CDPI (RelAtom Sig Const)),
      T.posExamples = {ePos} ∧
      T.negExamples = {eNeg} ∧
      (∀ r ∈ H, r.isConstraint) ∧
      hypothesisCost Rule.litCount H = 1 ∧
      T.IsOptimalHypothesis Rule.litCount H := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  let r₀ : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₁]⟩
  let r₁ : Rule (RelAtom Sig Bool) := ⟨.atom a₁, [], [a₀]⟩
  let B : GroundProgram Sig Bool := {r₀, r₁}
  let ePos : CDPI (RelAtom Sig Bool) := ⟨⟨{a₀}, ∅⟩, ∅⟩
  let eNeg : CDPI (RelAtom Sig Bool) := ⟨⟨{a₁}, ∅⟩, ∅⟩
  let T : ILASPTask (RelAtom Sig Bool) :=
    { background := B
      posExamples := {ePos}
      negExamples := {eNeg}
      hypothesisSpace := Set.univ }
  let c₁ : Rule (RelAtom Sig Bool) := Rule.constraint [a₁] []
  let H : Finset (Rule (RelAtom Sig Bool)) := {c₁}
  have hc₁_con : c₁.isConstraint := Rule.isConstraint_constraint [a₁] []
  have hH_con : ∀ r ∈ (H : Set (Rule (RelAtom Sig Bool))), r.isConstraint := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_singleton] at hr
    subst hr
    exact hc₁_con
  have hc₁_lit : c₁.litCount = 1 := by
    rw [Rule.litCount_def, Rule.constraint_head, Rule.constraint_posBody, Rule.constraint_negBody]
    simp
  have hcost : hypothesisCost Rule.litCount H = 1 := by
    rw [hypothesisCost_singleton, hc₁_lit]
  have hcov : T.Covers ↑H := by
    rw [ILASPTask.covers_constraints_iff T hH_con]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Set.mem_singleton_iff] at he
      subst he
      refine ⟨{a₀}, ?_, ?_⟩
      · rw [CDPI.isAcceptingAnswerSet_empty_context_iff, mem_answerSets_iff]
        refine ⟨example_two_atom_stable_left, ?_⟩
        simp [PartialInterp.extends_iff]
      · rw [isModel_iff]
        intro r hr
        rw [Finset.mem_coe, Finset.mem_singleton] at hr
        subst hr
        rw [Rule.satisfies_of_isConstraint hc₁_con, Rule.constraint_posBody,
          Rule.constraint_negBody]
        rintro ⟨hpos, _⟩
        exact hne (Set.mem_singleton_iff.mp (hpos a₁ (by simp))).symm
    · intro e he I hacc hmod
      rw [Set.mem_singleton_iff] at he
      subst he
      have ha₁I : a₁ ∈ I :=
        hacc.extends.mem_of_mem_inclusions (Set.mem_singleton a₁)
      have hsat := (isModel_iff _ I).mp hmod c₁ (Finset.mem_coe.mpr (Finset.mem_singleton_self c₁))
      rw [Rule.satisfies_of_isConstraint hc₁_con, Rule.constraint_posBody,
        Rule.constraint_negBody] at hsat
      exact hsat ⟨fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact ha₁I,
        fun b hb ↦ by cases hb⟩
  refine ⟨Sig, Bool, T, H, ePos, eNeg, rfl, rfl, ?_, hcost, ?_⟩
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact hc₁_con
  · rw [ILASPTask.isOptimalHypothesis_iff]
    refine ⟨Set.mem_univ _, hcov, ?_⟩
    intro H' _ hcov'
    rw [hcost]
    rcases H'.eq_empty_or_nonempty with rfl | ⟨r, hrH'⟩
    · exfalso
      have hneg := hcov'.neg (Set.mem_singleton eNeg) {a₁}
      apply hneg
      rw [CDPI.isAcceptingAnswerSet_iff, Set.union_empty, Finset.coe_empty, Set.union_empty,
        mem_answerSets_iff]
      refine ⟨example_two_atom_stable_right, ?_⟩
      simp [eNeg]
    · obtain ⟨I, hI⟩ := hcov'.pos (Set.mem_singleton ePos)
      have hI_st : IsStableModel (B ∪ ↑H') I := by
        have hst := hI.isStableModel
        simpa [T, ePos] using hst
      exact le_trans (example_one_le_litCount_of_satisfiable hI_st hrH')
        (single_le_hypothesisCost Rule.litCount hrH')

/-- Concrete nontrivial noisy ILASP learning example over a 2-atom relational background
program with one hard (`⊤`-weighted) positive example and two conflicting finite-weight
examples, showing a 1-literal constraint achieves minimum weighted score `2`. -/
theorem exists_optimal_noisy_hypothesis_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (T : NoisyILASPTask (RelAtom Sig Const))
      (H : Finset (Rule (RelAtom Sig Const))),
      (∀ r ∈ H, r.isConstraint) ∧
      hypothesisCost Rule.litCount H = 1 ∧
      T.totalPenalty ↑H = 1 ∧
      T.IsOptimalHypothesis Rule.litCount H := by
  classical
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  let r₀ : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₁]⟩
  let r₁ : Rule (RelAtom Sig Bool) := ⟨.atom a₁, [], [a₀]⟩
  let B : GroundProgram Sig Bool := {r₀, r₁}
  let e₀ : CDPI (RelAtom Sig Bool) := ⟨⟨{a₀}, ∅⟩, ∅⟩
  let e₁ : CDPI (RelAtom Sig Bool) := ⟨⟨{a₁}, ∅⟩, ∅⟩
  let w₁ : WeightedCDPI (RelAtom Sig Bool) := ⟨e₀, ⊤⟩
  let w₂ : WeightedCDPI (RelAtom Sig Bool) := ⟨e₁, 3⟩
  let w₃ : WeightedCDPI (RelAtom Sig Bool) := ⟨e₁, 1⟩
  let T : NoisyILASPTask (RelAtom Sig Bool) :=
    { background := B
      posExamples := {w₁, w₃}
      negExamples := {w₂}
      hypothesisSpace := Set.univ }
  let c₁ : Rule (RelAtom Sig Bool) := Rule.constraint [a₁] []
  let H : Finset (Rule (RelAtom Sig Bool)) := {c₁}
  have hc₁_con : c₁.isConstraint := Rule.isConstraint_constraint [a₁] []
  have hH_con : ∀ r ∈ (H : Set (Rule (RelAtom Sig Bool))), r.isConstraint := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_singleton] at hr
    subst hr
    exact hc₁_con
  have hc₁_lit : c₁.litCount = 1 := by
    rw [Rule.litCount_def, Rule.constraint_head, Rule.constraint_posBody, Rule.constraint_negBody]
    simp
  have hcost : hypothesisCost Rule.litCount H = 1 := by
    rw [hypothesisCost_singleton, hc₁_lit]
  have hw₁_cov : ∃ I, w₁.cdpi.IsAcceptingAnswerSet (B ∪ ↑H) I := by
    refine ⟨{a₀}, ?_⟩
    rw [CDPI.isAcceptingAnswerSet_union_constraints_iff hH_con,
      CDPI.isAcceptingAnswerSet_empty_context_iff, mem_answerSets_iff]
    refine ⟨⟨example_two_atom_stable_left, by simp [PartialInterp.extends_iff]⟩, ?_⟩
    rw [isModel_iff]
    intro r hr
    rw [Finset.mem_coe, Finset.mem_singleton] at hr
    subst hr
    rw [Rule.satisfies_of_isConstraint hc₁_con, Rule.constraint_posBody,
      Rule.constraint_negBody]
    rintro ⟨hpos, _⟩
    exact hne (Set.mem_singleton_iff.mp (hpos a₁ (by simp))).symm
  have hw₂_cov : ∀ I, ¬ w₂.cdpi.IsAcceptingAnswerSet (B ∪ ↑H) I := by
    intro I hacc
    rw [CDPI.isAcceptingAnswerSet_union_constraints_iff hH_con] at hacc
    have ha₁I : a₁ ∈ I :=
      hacc.1.extends.mem_of_mem_inclusions (Set.mem_singleton a₁)
    have hsat := (isModel_iff _ I).mp hacc.2 c₁
      (Finset.mem_coe.mpr (Finset.mem_singleton_self c₁))
    rw [Rule.satisfies_of_isConstraint hc₁_con, Rule.constraint_posBody,
      Rule.constraint_negBody] at hsat
    exact hsat ⟨fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact ha₁I,
      fun b hb ↦ by cases hb⟩
  have huncovPos : T.uncoveredPos ↑H = {w₃} := by
    ext w
    rw [NoisyILASPTask.mem_uncoveredPos_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hnot⟩
      change w ∈ insert w₁ {w₃} at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exfalso
        obtain ⟨I, hI⟩ := hw₁_cov
        exact hnot I hI
      · exact Finset.mem_singleton.mp hw'
    · rintro rfl
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃), ?_⟩
      exact hw₂_cov
  have hposPen : T.posPenalty ↑H = 1 := by
    rw [NoisyILASPTask.posPenalty_def, huncovPos, Finset.sum_singleton]
  have hnegPen : T.negPenalty ↑H = 0 := by
    refine NoisyILASPTask.negPenalty_eq_zero_of_covered T ↑H ?_
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact hw₂_cov
  have htotPen : T.totalPenalty ↑H = 1 := by
    rw [NoisyILASPTask.totalPenalty_def, hposPen, hnegPen, add_zero]
  refine ⟨Sig, Bool, T, H, ?_, hcost, htotPen, ?_⟩
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact hc₁_con
  · rw [NoisyILASPTask.isOptimalHypothesis_iff]
    refine ⟨Set.mem_univ _, by rw [htotPen]; exact ENat.one_ne_top, ?_⟩
    intro H' _
    rw [NoisyILASPTask.totalScore_def, NoisyILASPTask.totalScore_def, hcost, htotPen]
    change (2 : ℕ∞) ≤ (hypothesisCost Rule.litCount H' : ℕ∞) + T.totalPenalty ↑H'
    have h2le : (2 : ℕ∞) ≤ 1 + 1 := by rw [one_add_one_eq_two]
    rcases H'.eq_empty_or_nonempty with rfl | ⟨r, hrH'⟩
    · have hw₂_uncov : ∃ I, w₂.cdpi.IsAcceptingAnswerSet
          (B ∪ (↑(∅ : Finset (Rule (RelAtom Sig Bool))) : Program _)) I := by
        refine ⟨{a₁}, ?_⟩
        simp only [CDPI.isAcceptingAnswerSet_iff, w₂, e₁, Finset.coe_empty, Set.union_empty,
          mem_answerSets_iff]
        exact ⟨example_two_atom_stable_right, by simp [PartialInterp.extends_iff]⟩
      have h3 : (3 : ℕ∞) ≤ T.negPenalty ↑(∅ : Finset (Rule (RelAtom Sig Bool))) := by
        change w₂.weight ≤ T.negPenalty ↑(∅ : Finset (Rule (RelAtom Sig Bool)))
        exact NoisyILASPTask.single_le_negPenalty (Finset.mem_singleton_self w₂) hw₂_uncov
      have h3tot : (3 : ℕ∞) ≤ T.totalPenalty ↑(∅ : Finset (Rule (RelAtom Sig Bool))) := by
        rw [NoisyILASPTask.totalPenalty_def]
        exact le_trans h3 le_add_self
      have h23 : (2 : ℕ∞) ≤ 3 := by exact_mod_cast (by omega : 2 ≤ 3)
      exact le_trans (le_trans h23 h3tot) le_add_self
    · by_cases hw₁' : ∃ I, w₁.cdpi.IsAcceptingAnswerSet (B ∪ ↑H') I
      · obtain ⟨I, hI⟩ := hw₁'
        have hI_st : IsStableModel (B ∪ ↑H') I := by
          have hst := hI.isStableModel
          simpa [w₁, e₀] using hst
        have hr_lit : 1 ≤ r.litCount := example_one_le_litCount_of_satisfiable hI_st hrH'
        have hcost' : (1 : ℕ∞) ≤ hypothesisCost Rule.litCount H' := by
          exact_mod_cast le_trans hr_lit (single_le_hypothesisCost Rule.litCount hrH')
        by_cases he₁' : ∃ J, e₁.IsAcceptingAnswerSet (B ∪ ↑H') J
        · have h3 : (3 : ℕ∞) ≤ T.negPenalty ↑H' := by
            change w₂.weight ≤ T.negPenalty ↑H'
            exact NoisyILASPTask.single_le_negPenalty (Finset.mem_singleton_self w₂) he₁'
          have hpen' : (1 : ℕ∞) ≤ T.totalPenalty ↑H' := by
            rw [NoisyILASPTask.totalPenalty_def]
            have h13 : (1 : ℕ∞) ≤ 3 := by exact_mod_cast (by omega : 1 ≤ 3)
            exact le_trans h13 (le_trans h3 le_add_self)
          exact le_trans h2le (add_le_add hcost' hpen')
        · have h1 : (1 : ℕ∞) ≤ T.posPenalty ↑H' := by
            change w₃.weight ≤ T.posPenalty ↑H'
            exact NoisyILASPTask.single_le_posPenalty
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃)) (not_exists.mp he₁')
          have hpen' : (1 : ℕ∞) ≤ T.totalPenalty ↑H' := by
            rw [NoisyILASPTask.totalPenalty_def]
            exact le_trans h1 le_self_add
          exact le_trans h2le (add_le_add hcost' hpen')
      · have htop : T.posPenalty ↑H' = ⊤ :=
          (NoisyILASPTask.posPenalty_eq_top_iff T ↑H').mpr
            ⟨w₁, Finset.mem_insert_self w₁ {w₃}, not_exists.mp hw₁', rfl⟩
        have htot_top : T.totalPenalty ↑H' = ⊤ := by
          rw [NoisyILASPTask.totalPenalty_def, htop, top_add]
        rw [htot_top, add_top]
        exact le_top

end Examples

end AnswerSet
