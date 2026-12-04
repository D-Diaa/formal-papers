module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Insert

/-!
# Infinitary Propositional Formulas and Game Semantics

This module (`PaperLib.Logic.ProofTheory.GameSemantics.InfFormula`) formalizes infinitary
propositional formulas over countable index sets (`PaperLib.GameSemantics.InfFormula`), De Morgan
negation (`PaperLib.GameSemantics.InfFormula.neg`), intuitionistic validity
(`PaperLib.GameSemantics.InfFormula.IsIntuitValid`) and winning strategies
(`PaperLib.GameSemantics.IntuitStrategy`), and classical backtracking validity
(`PaperLib.GameSemantics.InfFormula.IsClassValid`) and winning strategies
(`PaperLib.GameSemantics.ClassStrategy`) in the Coquand–Berardi game semantics of classical logic.

Every countable index set injects into `ℕ`, so representing arbitrary countable conjunctions and
disjunctions via subsets `s : Set ℕ` keeps `InfFormula` in `Type 0` while supporting arbitrary
countable families (`PaperLib.GameSemantics.InfFormula.andCountable`,
`PaperLib.GameSemantics.InfFormula.orCountable`) alongside sequences
(`PaperLib.GameSemantics.InfFormula.andSeq`, `PaperLib.GameSemantics.InfFormula.orSeq`), binary
connectives (`PaperLib.GameSemantics.InfFormula.binAnd`,
`PaperLib.GameSemantics.InfFormula.binOr`), and embedded propositions
(`PaperLib.GameSemantics.InfFormula.ofProp`).

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.GameSemantics.InfFormula`, `PaperLib.GameSemantics.InfFormula.andSeq`,
  `PaperLib.GameSemantics.InfFormula.orSeq`, `PaperLib.GameSemantics.InfFormula.binAnd`,
  `PaperLib.GameSemantics.InfFormula.binOr`, `PaperLib.GameSemantics.InfFormula.ofProp`,
  `PaperLib.GameSemantics.InfFormula.andCountable`,
  `PaperLib.GameSemantics.InfFormula.orCountable`, `PaperLib.GameSemantics.InfFormula.neg`:
  infinitary propositional formulas over countable index sets and De Morgan negation.
- `PaperLib.GameSemantics.InfFormula.IsIntuitValid`, `PaperLib.GameSemantics.IntuitStrategy`:
  intuitionistic validity and non-backtracking winning strategies for Eloise.
- `PaperLib.GameSemantics.InfFormula.IsClassValid`, `PaperLib.GameSemantics.ClassStrategy`:
  classical backtracking validity and backtracking winning strategies for Eloise.
- `PaperLib.GameSemantics.InfFormula.minFormula`,
  `PaperLib.GameSemantics.ClassStrategy.minStrategyFrom`,
  `PaperLib.GameSemantics.ClassStrategy.minStrategy`: the minimum-value formula on `ℕ → ℕ` and
  its backtracking winning strategy.

## Main results

- `PaperLib.GameSemantics.InfFormula.neg_neg`: De Morgan negation is involutive.
- `PaperLib.GameSemantics.InfFormula.isIntuitValid_iff_nonempty_intuitStrategy`: adequacy of
  intuitionistic winning strategies.
- `PaperLib.GameSemantics.InfFormula.not_isIntuitValid_and_neg`,
  `PaperLib.GameSemantics.InfFormula.isIntuitValid_or_isIntuitValid_neg`,
  `PaperLib.GameSemantics.InfFormula.isIntuitValid_neg_iff`,
  `PaperLib.GameSemantics.InfFormula.isIntuitValid_binOr_neg`: consistency and classical
  completeness of intuitionistic validity with respect to De Morgan negation.
- `PaperLib.GameSemantics.InfFormula.isClassValid_iff_nonempty_classStrategy`,
  `PaperLib.GameSemantics.IntuitStrategy.toClassStrategy`,
  `PaperLib.GameSemantics.InfFormula.IsIntuitValid.toClassValid`,
  `PaperLib.GameSemantics.InfFormula.IsClassValid.toIntuitValid`,
  `PaperLib.GameSemantics.InfFormula.isClassValid_iff_isIntuitValid`,
  `PaperLib.GameSemantics.InfFormula.isClassValid_binOr_neg`,
  `PaperLib.GameSemantics.ClassStrategy.copyCat`: adequacy of backtracking strategies and
  extensional equivalence of classical backtracking validity and intuitionistic validity.
- `PaperLib.GameSemantics.InfFormula.isClassValid_minFormula`: classical validity of the
  minimum-value formula via backtracking.

## References

- T. Coquand, *A semantics of evidence for classical arithmetic*, Journal of Symbolic Logic (1995),
  DOI: `10.2307/2275524`.
- A. Blass, *A game semantics for linear logic*, Annals of Pure and Applied Logic 56 (1992),
  no. 1–3, 183–220, DOI: `10.1016/0168-0072(92)90073-9`.
- S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of logic in computer science.
  Vol. 3: Semantic structures*, Oxford: Clarendon Press (1994), ISBN `0-19-853762-X`.
-/

public section

universe u

namespace PaperLib.GameSemantics

/-! ### Infinitary Propositional Formulas -/

/-- Infinitary propositional formulas built from atomic constants `0` and `1` and arbitrary
countable conjunctions and disjunctions indexed by subsets `s : Set ℕ`. -/
inductive InfFormula : Type
  /-- Atomic falsum constant `0`. -/
  | zero : InfFormula
  /-- Atomic verum constant `1`. -/
  | one : InfFormula
  /-- Countable conjunction `⋀ i : s, f i` indexed by `s : Set ℕ`. -/
  | and (s : Set ℕ) (f : s → InfFormula) : InfFormula
  /-- Countable disjunction `⋁ i : s, f i` indexed by `s : Set ℕ`. -/
  | or (s : Set ℕ) (f : s → InfFormula) : InfFormula

namespace InfFormula

/-- Default inhabitant `InfFormula.zero`. -/
instance instInhabited : Inhabited InfFormula := ⟨.zero⟩

/-- Atomic falsum `0` and atomic verum `1` are distinct formulas. -/
theorem zero_ne_one : (InfFormula.zero : InfFormula) ≠ .one := nofun

/-- `InfFormula` has at least two distinct formulas (`0` and `1`). -/
instance instNontrivial : Nontrivial InfFormula := ⟨⟨.zero, .one, zero_ne_one⟩⟩

/-- Countable conjunction `⋀ n : ℕ, f n` indexed by all natural numbers (`Set.univ`). -/
def andSeq (f : ℕ → InfFormula) : InfFormula :=
  .and Set.univ (fun i ↦ f i.1)

/-- Defining equation for `InfFormula.andSeq`. -/
lemma andSeq_def (f : ℕ → InfFormula) :
    andSeq f = .and Set.univ (fun i ↦ f i.1) := by rfl

/-- Countable disjunction `⋁ n : ℕ, f n` indexed by all natural numbers (`Set.univ`). -/
def orSeq (f : ℕ → InfFormula) : InfFormula :=
  .or Set.univ (fun i ↦ f i.1)

/-- Defining equation for `InfFormula.orSeq`. -/
lemma orSeq_def (f : ℕ → InfFormula) :
    orSeq f = .or Set.univ (fun i ↦ f i.1) := by rfl

/-- Binary conjunction `a ∧ b`, indexed by `{0, 1} : Set ℕ`. -/
def binAnd (a b : InfFormula) : InfFormula :=
  .and ({0, 1} : Set ℕ) (fun i ↦ match i.1 with | 0 => a | _ => b)

/-- Defining equation for `InfFormula.binAnd`. -/
lemma binAnd_def (a b : InfFormula) :
    binAnd a b = .and ({0, 1} : Set ℕ) (fun i ↦ match i.1 with | 0 => a | _ => b) := by rfl

/-- Binary disjunction `a ∨ b`, indexed by `{0, 1} : Set ℕ`. -/
def binOr (a b : InfFormula) : InfFormula :=
  .or ({0, 1} : Set ℕ) (fun i ↦ match i.1 with | 0 => a | _ => b)

/-- Defining equation for `InfFormula.binOr`. -/
lemma binOr_def (a b : InfFormula) :
    binOr a b = .or ({0, 1} : Set ℕ) (fun i ↦ match i.1 with | 0 => a | _ => b) := by rfl

/-- Embed an arbitrary proposition `P : Prop` as an atomic formula (`1` if `P`, `0` if `¬ P`). -/
noncomputable def ofProp (P : Prop) : InfFormula :=
  @ite _ P (Classical.dec P) .one .zero

/-- Defining equation for `InfFormula.ofProp`. -/
lemma ofProp_def (P : Prop) :
    ofProp P = @ite _ P (Classical.dec P) .one .zero := by rfl

@[simp, grind =] lemma ofProp_true : ofProp True = .one := ite_eq_left trivial

@[simp, grind =] lemma ofProp_false : ofProp False = .zero := ite_eq_right id

/-- Reduce `ofProp P` to `1` when `P` holds. -/
lemma ofProp_of_pos {P : Prop} (h : P) : ofProp P = .one := ite_eq_left h

/-- Reduce `ofProp P` to `0` when `P` fails. -/
lemma ofProp_of_neg {P : Prop} (h : ¬ P) : ofProp P = .zero := ite_eq_right h

@[simp, grind =] lemma ofProp_eq_one_iff {P : Prop} : ofProp P = .one ↔ P := by
  classical
  by_cases h : P
  · simp [h]
  · simp [h, zero_ne_one]

@[simp, grind =] lemma ofProp_eq_zero_iff {P : Prop} : ofProp P = .zero ↔ ¬ P := by
  classical
  by_cases h : P
  · simp [h, zero_ne_one.symm]
  · simp [h]

/-- Countable conjunction `⋀ i : I, f i` over an arbitrary countable index type `I`, realized via
an injection `I → ℕ`. -/
noncomputable def andCountable {I : Type u} [Countable I] (f : I → InfFormula) : InfFormula :=
  let e : I → ℕ := (Countable.exists_injective_nat I).choose
  .and (Set.range e) (fun n ↦ f n.2.choose)

/-- Defining equation for `InfFormula.andCountable`. -/
lemma andCountable_def {I : Type u} [Countable I] (f : I → InfFormula) :
    andCountable f =
      .and (Set.range (Countable.exists_injective_nat I).choose)
        (fun n ↦ f n.2.choose) := by rfl

/-- Countable disjunction `⋁ i : I, f i` over an arbitrary countable index type `I`, realized via
an injection `I → ℕ`. -/
noncomputable def orCountable {I : Type u} [Countable I] (f : I → InfFormula) : InfFormula :=
  let e : I → ℕ := (Countable.exists_injective_nat I).choose
  .or (Set.range e) (fun n ↦ f n.2.choose)

/-- Defining equation for `InfFormula.orCountable`. -/
lemma orCountable_def {I : Type u} [Countable I] (f : I → InfFormula) :
    orCountable f =
      .or (Set.range (Countable.exists_injective_nat I).choose)
        (fun n ↦ f n.2.choose) := by rfl

/-! ### De Morgan Negation -/

/-- De Morgan negation of an infinitary propositional formula, swapping `0`/`1` and `⋀`/`⋁`. -/
def neg : InfFormula → InfFormula
  | .zero => .one
  | .one => .zero
  | .and s f => .or s (fun i ↦ (f i).neg)
  | .or s f => .and s (fun i ↦ (f i).neg)

@[simp, grind =] lemma neg_zero : (InfFormula.zero).neg = .one := by rfl

@[simp, grind =] lemma neg_one : (InfFormula.one).neg = .zero := by rfl

@[simp, grind =] lemma neg_and (s : Set ℕ) (f : s → InfFormula) :
    (InfFormula.and s f).neg = .or s (fun i ↦ (f i).neg) := by rfl

@[simp, grind =] lemma neg_or (s : Set ℕ) (f : s → InfFormula) :
    (InfFormula.or s f).neg = .and s (fun i ↦ (f i).neg) := by rfl

/-- De Morgan negation is involutive. -/
@[simp, grind =] theorem neg_neg : ∀ a : InfFormula, a.neg.neg = a
  | .zero => rfl
  | .one => rfl
  | .and s f => congrArg (InfFormula.and s) (funext fun i ↦ neg_neg (f i))
  | .or s f => congrArg (InfFormula.or s) (funext fun i ↦ neg_neg (f i))

/-- De Morgan negation is injective. -/
theorem neg_injective : Function.Injective InfFormula.neg :=
  Function.LeftInverse.injective neg_neg

@[simp, grind =] lemma neg_inj {a b : InfFormula} : a.neg = b.neg ↔ a = b :=
  neg_injective.eq_iff

@[simp, grind =] lemma neg_andSeq (f : ℕ → InfFormula) :
    (andSeq f).neg = orSeq (fun n ↦ (f n).neg) := by rfl

@[simp, grind =] lemma neg_orSeq (f : ℕ → InfFormula) :
    (orSeq f).neg = andSeq (fun n ↦ (f n).neg) := by rfl

@[simp, grind =] lemma neg_binAnd (a b : InfFormula) :
    (binAnd a b).neg = binOr a.neg b.neg := by
  refine congrArg (InfFormula.or ({0, 1} : Set ℕ)) (funext fun i ↦ ?_)
  rcases i with ⟨_ | _, _⟩ <;> rfl

@[simp, grind =] lemma neg_binOr (a b : InfFormula) :
    (binOr a b).neg = binAnd a.neg b.neg := by
  refine congrArg (InfFormula.and ({0, 1} : Set ℕ)) (funext fun i ↦ ?_)
  rcases i with ⟨_ | _, _⟩ <;> rfl

@[simp, grind =] lemma neg_ofProp (P : Prop) :
    (ofProp P).neg = ofProp (¬ P) := by
  classical
  by_cases h : P
  · rw [ofProp_of_pos h, neg_one, ofProp_of_neg (not_not.mpr h)]
  · rw [ofProp_of_neg h, neg_zero, ofProp_of_pos h]

@[simp, grind =] lemma neg_andCountable {I : Type u} [Countable I] (f : I → InfFormula) :
    (andCountable f).neg = orCountable (fun i ↦ (f i).neg) := by rfl

@[simp, grind =] lemma neg_orCountable {I : Type u} [Countable I] (f : I → InfFormula) :
    (orCountable f).neg = andCountable (fun i ↦ (f i).neg) := by rfl

/-! ### Intuitionistic Validity -/

/-- Intuitionistic validity (`\mathcal{V}`) for infinitary propositional formulas: `1` is valid,
`⋀ i : s, f i` is valid when every `f i` is valid, and `⋁ i : s, f i` is valid when some `f i`
is valid. -/
inductive IsIntuitValid : InfFormula → Prop
  /-- Atomic verum `1` is intuitionistically valid. -/
  | one : IsIntuitValid .one
  /-- A conjunction is intuitionistically valid if every conjunct is. -/
  | and {s : Set ℕ} {f : s → InfFormula} :
      (∀ i : s, IsIntuitValid (f i)) → IsIntuitValid (.and s f)
  /-- A disjunction is intuitionistically valid if some disjunct is. -/
  | or {s : Set ℕ} {f : s → InfFormula} (i : s) :
      IsIntuitValid (f i) → IsIntuitValid (.or s f)

@[simp, grind .] lemma not_isIntuitValid_zero : ¬ IsIntuitValid .zero := by
  rintro ⟨⟩

@[simp, grind .] lemma isIntuitValid_one : IsIntuitValid .one := .one

@[grind =] lemma isIntuitValid_and_iff {s : Set ℕ} {f : s → InfFormula} :
    (InfFormula.and s f).IsIntuitValid ↔ ∀ i : s, (f i).IsIntuitValid :=
  ⟨fun h ↦ by cases h with | and h' => exact h', .and⟩

@[grind =] lemma isIntuitValid_or_iff {s : Set ℕ} {f : s → InfFormula} :
    (InfFormula.or s f).IsIntuitValid ↔ ∃ i : s, (f i).IsIntuitValid :=
  ⟨fun h ↦ by cases h with | or i h' => exact ⟨i, h'⟩, fun ⟨i, h⟩ ↦ .or i h⟩

@[grind =] lemma isIntuitValid_andSeq_iff {f : ℕ → InfFormula} :
    (andSeq f).IsIntuitValid ↔ ∀ n : ℕ, (f n).IsIntuitValid := by
  rw [andSeq_def, isIntuitValid_and_iff]
  exact ⟨fun h n ↦ h ⟨n, trivial⟩, fun h i ↦ h i.1⟩

@[grind =] lemma isIntuitValid_orSeq_iff {f : ℕ → InfFormula} :
    (orSeq f).IsIntuitValid ↔ ∃ n : ℕ, (f n).IsIntuitValid := by
  rw [orSeq_def, isIntuitValid_or_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n, trivial⟩, hn⟩⟩

@[simp, grind =] lemma isIntuitValid_binAnd_iff {a b : InfFormula} :
    (binAnd a b).IsIntuitValid ↔ a.IsIntuitValid ∧ b.IsIntuitValid := by
  rw [binAnd_def, isIntuitValid_and_iff]
  refine ⟨fun h ↦ ⟨h ⟨0, Or.inl rfl⟩, h ⟨1, Or.inr rfl⟩⟩, fun ⟨ha, hb⟩ i ↦ ?_⟩
  rcases i with ⟨n, rfl | rfl⟩
  · exact ha
  · exact hb

@[simp, grind =] lemma isIntuitValid_binOr_iff {a b : InfFormula} :
    (binOr a b).IsIntuitValid ↔ a.IsIntuitValid ∨ b.IsIntuitValid := by
  rw [binOr_def, isIntuitValid_or_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases i with ⟨n, rfl | rfl⟩
    · exact Or.inl hi
    · exact Or.inr hi
  · rcases h with ha | hb
    · exact ⟨⟨0, Or.inl rfl⟩, ha⟩
    · exact ⟨⟨1, Or.inr rfl⟩, hb⟩

@[simp, grind =] lemma isIntuitValid_ofProp_iff {P : Prop} :
    (ofProp P).IsIntuitValid ↔ P := by
  classical
  by_cases h : P
  · simp [h]
  · simp [h]

@[grind =] lemma isIntuitValid_andCountable_iff {I : Type u} [Countable I]
    {f : I → InfFormula} :
    (andCountable f).IsIntuitValid ↔ ∀ i : I, (f i).IsIntuitValid := by
  rw [andCountable_def, isIntuitValid_and_iff]
  let e := (Countable.exists_injective_nat I).choose
  have he : Function.Injective e := (Countable.exists_injective_nat I).choose_spec
  refine ⟨fun h i ↦ ?_, fun h n ↦ h n.2.choose⟩
  have hi := h ⟨e i, ⟨i, rfl⟩⟩
  have hEq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
    he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
  simpa [hEq] using hi

@[grind =] lemma isIntuitValid_orCountable_iff {I : Type u} [Countable I]
    {f : I → InfFormula} :
    (orCountable f).IsIntuitValid ↔ ∃ i : I, (f i).IsIntuitValid := by
  rw [orCountable_def, isIntuitValid_or_iff]
  let e := (Countable.exists_injective_nat I).choose
  have he : Function.Injective e := (Countable.exists_injective_nat I).choose_spec
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n.2.choose, hn⟩, fun ⟨i, hi⟩ ↦ ⟨⟨e i, ⟨i, rfl⟩⟩, ?_⟩⟩
  have hEq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
    he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
  simpa [hEq] using hi

/-- Consistency of intuitionistic validity: no formula and its De Morgan negation are both
intuitionistically valid. -/
theorem not_isIntuitValid_and_neg : ∀ a : InfFormula, ¬ (a.IsIntuitValid ∧ a.neg.IsIntuitValid)
  | .zero, ⟨h, _⟩ => not_isIntuitValid_zero h
  | .one, ⟨_, h⟩ => not_isIntuitValid_zero h
  | .and s f, ⟨ha, hn⟩ => by
      rw [isIntuitValid_and_iff] at ha
      rw [neg_and, isIntuitValid_or_iff] at hn
      rcases hn with ⟨i, hi⟩
      exact not_isIntuitValid_and_neg (f i) ⟨ha i, hi⟩
  | .or s f, ⟨ha, hn⟩ => by
      rw [isIntuitValid_or_iff] at ha
      rw [neg_or, isIntuitValid_and_iff] at hn
      rcases ha with ⟨i, hi⟩
      exact not_isIntuitValid_and_neg (f i) ⟨hi, hn i⟩

/-- Classical completeness of `IsIntuitValid` with respect to De Morgan negation: every formula or
its negation is intuitionistically valid. -/
theorem isIntuitValid_or_isIntuitValid_neg :
    ∀ a : InfFormula, a.IsIntuitValid ∨ a.neg.IsIntuitValid
  | .zero => Or.inr .one
  | .one => Or.inl .one
  | .and s f => by
      classical
      by_cases h : ∀ i : s, (f i).IsIntuitValid
      · exact Or.inl (.and h)
      · push Not at h
        rcases h with ⟨i, hi⟩
        exact Or.inr (.or i ((isIntuitValid_or_isIntuitValid_neg (f i)).resolve_left hi))
  | .or s f => by
      classical
      by_cases h : ∃ i : s, (f i).IsIntuitValid
      · rcases h with ⟨i, hi⟩
        exact Or.inl (.or i hi)
      · push Not at h
        exact Or.inr (.and fun i ↦ (isIntuitValid_or_isIntuitValid_neg (f i)).resolve_left (h i))

/-- De Morgan negation corresponds exactly to meta-level negation under `IsIntuitValid`. -/
@[simp, grind =] theorem isIntuitValid_neg_iff (a : InfFormula) :
    a.neg.IsIntuitValid ↔ ¬ a.IsIntuitValid :=
  ⟨fun hn ha ↦ not_isIntuitValid_and_neg a ⟨ha, hn⟩,
    fun hna ↦ (isIntuitValid_or_isIntuitValid_neg a).resolve_left hna⟩

/-- Excluded middle `a ∨ ¬a` is intuitionistically valid (classically in the metatheory) for every
infinitary formula `a`. -/
theorem isIntuitValid_binOr_neg (a : InfFormula) : (a.binOr a.neg).IsIntuitValid :=
  isIntuitValid_binOr_iff.mpr (isIntuitValid_or_isIntuitValid_neg a)

end InfFormula

/-! ### Intuitionistic Winning Strategies -/

/-- A proof-relevant winning strategy for Eloise in the non-backtracking perfect-information game
over an infinitary propositional formula. -/
inductive IntuitStrategy : InfFormula → Type
  /-- Eloise wins immediately at `1`. -/
  | one : IntuitStrategy .one
  /-- At a conjunction `⋀ i : s, f i`, Eloise provides a winning response for every choice of
  Abelard. -/
  | and {s : Set ℕ} {f : s → InfFormula} :
      ((i : s) → IntuitStrategy (f i)) → IntuitStrategy (.and s f)
  /-- At a disjunction `⋁ i : s, f i`, Eloise chooses a branch `i : s` and wins from `f i`. -/
  | or {s : Set ℕ} {f : s → InfFormula} (i : s) :
      IntuitStrategy (f i) → IntuitStrategy (.or s f)

namespace IntuitStrategy

/-- Construct a winning strategy for a sequence conjunction `⋀ n, f n`. -/
def andSeq {f : ℕ → InfFormula} (κ : (n : ℕ) → IntuitStrategy (f n)) :
    IntuitStrategy (.andSeq f) :=
  .and (fun i ↦ κ i.1)

/-- Construct a winning strategy for a sequence disjunction `⋁ n, f n` by playing index `n`. -/
def orSeq {f : ℕ → InfFormula} (n : ℕ) (σ : IntuitStrategy (f n)) :
    IntuitStrategy (.orSeq f) :=
  .or ⟨n, trivial⟩ σ

/-- Construct a winning strategy for a binary conjunction `a ∧ b`. -/
def binAnd {a b : InfFormula} (σa : IntuitStrategy a) (σb : IntuitStrategy b) :
    IntuitStrategy (a.binAnd b) :=
  .and (fun i ↦ match i with
    | ⟨0, _⟩ => σa
    | ⟨_ + 1, _⟩ => σb)

/-- Construct a winning strategy for a binary disjunction `a ∨ b` by choosing the left disjunct. -/
def binOrLeft {a b : InfFormula} (σ : IntuitStrategy a) : IntuitStrategy (a.binOr b) :=
  .or ⟨0, Or.inl rfl⟩ σ

/-- Construct a winning strategy for a binary disjunction `a ∨ b` by choosing the right disjunct. -/
def binOrRight {a b : InfFormula} (σ : IntuitStrategy b) : IntuitStrategy (a.binOr b) :=
  .or ⟨1, Or.inr rfl⟩ σ

/-- Every intuitionistic winning strategy witnesses intuitionistic validity. -/
theorem isIntuitValid : ∀ {a : InfFormula}, IntuitStrategy a → a.IsIntuitValid
  | _, .one => .one
  | _, .and κ => .and (fun i ↦ (κ i).isIntuitValid)
  | _, .or i σ => .or i σ.isIntuitValid

end IntuitStrategy

namespace InfFormula

/-- A formula is intuitionistically valid if and only if Eloise has a winning strategy in the
non-backtracking perfect-information game. -/
theorem isIntuitValid_iff_nonempty_intuitStrategy (a : InfFormula) :
    a.IsIntuitValid ↔ Nonempty (IntuitStrategy a) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ⟩ ↦ σ.isIntuitValid⟩
  induction h with
  | one => exact ⟨.one⟩
  | and _ ih => exact ⟨.and (fun i ↦ Classical.choice (ih i))⟩
  | or i _ ih => exact ⟨.or i (Classical.choice ih)⟩

/-! ### Classical Backtracking Validity -/

/-- Classical validity (`\mathcal{C}`) for infinitary propositional formulas with backtracking on
conjunctive disjuncts. -/
inductive IsClassValid : InfFormula → Prop
  /-- Atomic verum `1` is classically valid. -/
  | one : IsClassValid .one
  /-- A conjunction is classically valid if every conjunct is. -/
  | and {s : Set ℕ} {f : s → InfFormula} :
      (∀ i : s, IsClassValid (f i)) → IsClassValid (.and s f)
  /-- A disjunction is classically valid if some disjunct is directly classically valid. -/
  | or_sub {s : Set ℕ} {f : s → InfFormula} (i : s) :
      IsClassValid (f i) → IsClassValid (.or s f)
  /-- Backtracking rule: at `⋁ i : s, f i`, Eloise may probe a conjunctive disjunct
  `f i = ⋀ j : t, g j`, and after Abelard plays `j : t`, continue in `g j ∨ (⋁ i : s, f i)` with
  the full disjunction retained for backtracking. -/
  | or_backtrack {s : Set ℕ} {f : s → InfFormula} (i : s) {t : Set ℕ} {g : t → InfFormula} :
      f i = .and t g →
      (∀ j : t, IsClassValid ((g j).binOr (.or s f))) →
      IsClassValid (.or s f)

/-- Every intuitionistically valid formula is classically valid. -/
theorem IsIntuitValid.toClassValid {a : InfFormula} (h : a.IsIntuitValid) : a.IsClassValid := by
  induction h with
  | one => exact .one
  | and _ ih => exact .and ih
  | or i _ ih => exact .or_sub i ih

/-- Soundness of classical backtracking validity: every classically valid formula is
intuitionistically valid (classically in the metatheory). -/
theorem IsClassValid.toIntuitValid {a : InfFormula} (h : a.IsClassValid) : a.IsIntuitValid := by
  induction h with
  | one => exact .one
  | and _ ih => exact .and ih
  | or_sub i _ ih => exact .or i ih
  | @or_backtrack s f i t g hfi _ ih =>
      classical
      by_cases hor : (InfFormula.or s f).IsIntuitValid
      · exact hor
      · refine .or i ?_
        rw [hfi, isIntuitValid_and_iff]
        intro j
        exact (isIntuitValid_binOr_iff.mp (ih j)).resolve_right hor

/-- Classical backtracking validity coincides extensionally with intuitionistic validity. -/
theorem isClassValid_iff_isIntuitValid (a : InfFormula) :
    a.IsClassValid ↔ a.IsIntuitValid :=
  ⟨IsClassValid.toIntuitValid, IsIntuitValid.toClassValid⟩

@[simp, grind .] lemma not_isClassValid_zero : ¬ IsClassValid .zero := by
  rintro ⟨⟩

@[simp, grind .] lemma isClassValid_one : IsClassValid .one := .one

@[grind =] lemma isClassValid_and_iff {s : Set ℕ} {f : s → InfFormula} :
    (InfFormula.and s f).IsClassValid ↔ ∀ i : s, (f i).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_and_iff]

@[grind =] lemma isClassValid_or_iff {s : Set ℕ} {f : s → InfFormula} :
    (InfFormula.or s f).IsClassValid ↔ ∃ i : s, (f i).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_or_iff]

@[grind =] lemma isClassValid_andSeq_iff {f : ℕ → InfFormula} :
    (andSeq f).IsClassValid ↔ ∀ n : ℕ, (f n).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_andSeq_iff]

@[grind =] lemma isClassValid_orSeq_iff {f : ℕ → InfFormula} :
    (orSeq f).IsClassValid ↔ ∃ n : ℕ, (f n).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_orSeq_iff]

@[simp, grind =] lemma isClassValid_binAnd_iff {a b : InfFormula} :
    (binAnd a b).IsClassValid ↔ a.IsClassValid ∧ b.IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_binAnd_iff]

@[simp, grind =] lemma isClassValid_binOr_iff {a b : InfFormula} :
    (binOr a b).IsClassValid ↔ a.IsClassValid ∨ b.IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_binOr_iff]

@[simp, grind =] lemma isClassValid_ofProp_iff {P : Prop} :
    (ofProp P).IsClassValid ↔ P := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_ofProp_iff]

@[grind =] lemma isClassValid_andCountable_iff {I : Type u} [Countable I]
    {f : I → InfFormula} :
    (andCountable f).IsClassValid ↔ ∀ i : I, (f i).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_andCountable_iff]

@[grind =] lemma isClassValid_orCountable_iff {I : Type u} [Countable I]
    {f : I → InfFormula} :
    (orCountable f).IsClassValid ↔ ∃ i : I, (f i).IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_orCountable_iff]

@[simp, grind =] lemma isClassValid_neg_iff (a : InfFormula) :
    a.neg.IsClassValid ↔ ¬ a.IsClassValid := by
  simp only [isClassValid_iff_isIntuitValid, isIntuitValid_neg_iff]

/-- Excluded middle `a ∨ ¬a` is classically valid for every infinitary formula `a`. -/
theorem isClassValid_binOr_neg (a : InfFormula) : (a.binOr a.neg).IsClassValid :=
  a.isIntuitValid_binOr_neg.toClassValid
end InfFormula

/-! ### Classical Backtracking Strategies -/

/-- A proof-relevant winning strategy for Eloise in the classical backtracking perfect-information
game over an infinitary propositional formula. -/
inductive ClassStrategy : InfFormula → Type
  /-- Eloise wins immediately at `1`. -/
  | one : ClassStrategy .one
  /-- At a conjunction `⋀ i : s, f i`, Eloise provides a winning response for every choice of
  Abelard. -/
  | and {s : Set ℕ} {f : s → InfFormula} :
      ((i : s) → ClassStrategy (f i)) → ClassStrategy (.and s f)
  /-- At a disjunction `⋁ i : s, f i`, Eloise commits directly to disjunct `i : s`. -/
  | or_sub {s : Set ℕ} {f : s → InfFormula} (i : s) :
      ClassStrategy (f i) → ClassStrategy (.or s f)
  /-- At a disjunction `⋁ i : s, f i`, Eloise probes a conjunctive disjunct `f i = ⋀ j : t, g j`
  and, upon receiving Abelard's challenge `j : t`, plays `g j ∨ (⋁ i : s, f i)` with backtracking
  retained. -/
  | or_backtrack {s : Set ℕ} {f : s → InfFormula} (i : s) {t : Set ℕ} {g : t → InfFormula} :
      f i = .and t g →
      ((j : t) → ClassStrategy ((g j).binOr (.or s f))) →
      ClassStrategy (.or s f)

/-- Every intuitionistic winning strategy is in particular a classical backtracking strategy. -/
def IntuitStrategy.toClassStrategy : ∀ {a : InfFormula}, IntuitStrategy a → ClassStrategy a
  | _, .one => .one
  | _, .and κ => .and (fun i ↦ (κ i).toClassStrategy)
  | _, .or i σ => .or_sub i σ.toClassStrategy

namespace ClassStrategy

/-- Immediate win on a disjunction `⋁ i : s, f i` when some disjunct `f i` equals `1`. -/
def orOne {s : Set ℕ} {f : s → InfFormula} (i : s) (h : f i = .one) :
    ClassStrategy (.or s f) :=
  .or_sub i (h.symm ▸ .one)

/-- Win a binary disjunction `a ∨ b` by committing to the left disjunct `a`. -/
def binOrLeft {a b : InfFormula} (σ : ClassStrategy a) : ClassStrategy (a.binOr b) :=
  .or_sub ⟨0, Or.inl rfl⟩ σ

/-- Win a binary disjunction `a ∨ b` by committing to the right disjunct `b`. -/
def binOrRight {a b : InfFormula} (σ : ClassStrategy b) : ClassStrategy (a.binOr b) :=
  .or_sub ⟨1, Or.inr rfl⟩ σ

/-- Win a binary conjunction `a ∧ b` by winning both conjuncts. -/
def binAnd {a b : InfFormula} (σa : ClassStrategy a) (σb : ClassStrategy b) :
    ClassStrategy (a.binAnd b) :=
  .and (fun i ↦ match i with
    | ⟨0, _⟩ => σa
    | ⟨_ + 1, _⟩ => σb)

/-- Win a sequence disjunction `⋁ n, f n` by committing directly to index `n`. -/
def orSeqSub {f : ℕ → InfFormula} (n : ℕ) (σ : ClassStrategy (f n)) :
    ClassStrategy (.orSeq f) :=
  .or_sub ⟨n, trivial⟩ σ

/-- Win a sequence disjunction `⋁ n, f n` by probing a conjunctive disjunct `f n = ⋀ j : t, g j`
with backtracking. -/
def orSeqBacktrack {f : ℕ → InfFormula} (n : ℕ) {t : Set ℕ} {g : t → InfFormula}
    (h : f n = .and t g) (κ : (j : t) → ClassStrategy ((g j).binOr (.orSeq f))) :
    ClassStrategy (.orSeq f) :=
  .or_backtrack ⟨n, trivial⟩ h κ

/-- Win a sequence disjunction `⋁ n, f n` by probing a sequence-conjunctive disjunct
`f n = ⋀ m, g m` with backtracking. -/
def orSeqBacktrackSeq {f : ℕ → InfFormula} (n : ℕ) {g : ℕ → InfFormula}
    (h : f n = .andSeq g) (κ : (m : ℕ) → ClassStrategy ((g m).binOr (.orSeq f))) :
    ClassStrategy (.orSeq f) :=
  .or_backtrack ⟨n, trivial⟩ h (fun j ↦ κ j.1)

/-- Win a sequence conjunction `⋀ n, f n` by supplying a strategy for every `n : ℕ`. -/
def andSeq {f : ℕ → InfFormula} (κ : (n : ℕ) → ClassStrategy (f n)) :
    ClassStrategy (.andSeq f) :=
  .and (fun i ↦ κ i.1)

/-- Every classical backtracking winning strategy witnesses classical validity. -/
theorem isClassValid : ∀ {a : InfFormula}, ClassStrategy a → a.IsClassValid
  | _, .one => .one
  | _, .and κ => .and (fun i ↦ (κ i).isClassValid)
  | _, .or_sub i σ => .or_sub i σ.isClassValid
  | _, .or_backtrack i hfi κ => .or_backtrack i hfi (fun j ↦ (κ j).isClassValid)
end ClassStrategy

namespace InfFormula

/-- A formula is classically valid if and only if Eloise has a winning strategy in the classical
backtracking game. -/
theorem isClassValid_iff_nonempty_classStrategy (a : InfFormula) :
    a.IsClassValid ↔ Nonempty (ClassStrategy a) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ⟩ ↦ σ.isClassValid⟩
  induction h with
  | one => exact ⟨.one⟩
  | and _ ih => exact ⟨.and (fun i ↦ Classical.choice (ih i))⟩
  | or_sub i _ ih => exact ⟨.or_sub i (Classical.choice ih)⟩
  | or_backtrack i hfi _ ih => exact ⟨.or_backtrack i hfi (fun j ↦ Classical.choice (ih j))⟩

end InfFormula

/-- Classical existence witness for a winning backtracking strategy on excluded middle
`a ∨ ¬a`, obtained via `Classical.choice` from `InfFormula.isClassValid_binOr_neg`. -/
noncomputable def ClassStrategy.copyCat (a : InfFormula) : ClassStrategy (a.binOr a.neg) :=
  Classical.choice ((a.binOr a.neg).isClassValid_iff_nonempty_classStrategy.mp
    a.isClassValid_binOr_neg)

/-! ### Concrete Non-Vacuity Checks -/

namespace InfFormula

/-- The minimum-value formula `⋁ x, ⋀ y, f x ≤ f y` asserting that `f : ℕ → ℕ` attains a minimum
value, illustrating backtracking on a nontrivial nested formula. -/
noncomputable def minFormula (f : ℕ → ℕ) : InfFormula :=
  orSeq (fun x ↦ andSeq (fun y ↦ ofProp (f x ≤ f y)))

/-- Defining equation for `InfFormula.minFormula`. -/
lemma minFormula_def (f : ℕ → ℕ) :
    minFormula f = orSeq (fun x ↦ andSeq (fun y ↦ ofProp (f x ≤ f y))) := by rfl

end InfFormula

namespace ClassStrategy

/-- Backtracking winning strategy for `minFormula f` starting from candidate index `x : ℕ`:
Eloise proposes `x`, wins immediately if Abelard answers `y` with `f x ≤ f y`, and otherwise
backtracks to `y` with strictly smaller value `f y < f x`. -/
noncomputable def minStrategyFrom (f : ℕ → ℕ) (x : ℕ) :
    ClassStrategy (InfFormula.minFormula f) :=
  orSeqBacktrackSeq x rfl fun y ↦
    if h : f x ≤ f y then
      binOrLeft ((InfFormula.ofProp_of_pos h).symm ▸ .one)
    else
      have : f y < f x := Nat.lt_of_not_ge h
      binOrRight (minStrategyFrom f y)
termination_by f x

/-- Backtracking winning strategy for `minFormula f`, starting from candidate `0`. -/
noncomputable def minStrategy (f : ℕ → ℕ) : ClassStrategy (InfFormula.minFormula f) :=
  minStrategyFrom f 0

end ClassStrategy

namespace InfFormula

/-- The minimum-value formula `⋁ x, ⋀ y, f x ≤ f y` is classically valid for every `f : ℕ → ℕ`,
witnessed directly by the backtracking strategy `ClassStrategy.minStrategy f`. -/
theorem isClassValid_minFormula (f : ℕ → ℕ) : (minFormula f).IsClassValid :=
  (ClassStrategy.minStrategy f).isClassValid

/-- Concrete non-vacuity check: `ClassStrategy .one` is inhabited and `ClassStrategy .zero` is
empty. -/
theorem nonempty_classStrategy_one_and_isEmpty_zero :
    Nonempty (ClassStrategy .one) ∧ (ClassStrategy .zero → False) :=
  ⟨⟨.one⟩, fun σ ↦ not_isClassValid_zero σ.isClassValid⟩

/-- Concrete non-vacuity check on a false nested formula: `⋀ n : ℕ, n < 2` is neither classically
nor intuitionistically valid, while its negation is valid. -/
theorem not_isClassValid_bounded_nat :
    ¬ (andSeq (fun n ↦ ofProp (n < 2))).IsClassValid ∧
      (andSeq (fun n ↦ ofProp (n < 2))).neg.IsClassValid := by
  have hFalse : ¬ (andSeq (fun n ↦ ofProp (n < 2))).IsClassValid := by
    rw [isClassValid_andSeq_iff]
    intro h
    have h2 := isClassValid_ofProp_iff.mp (h 2)
    omega
  exact ⟨hFalse, (isClassValid_neg_iff _).mpr hFalse⟩

/-- Concrete non-vacuity check on `minFormula`: when `f n = 10 - n` (strictly decreasing down to
index `10`), `minFormula f` is classically valid via backtracking from `0`. -/
theorem isClassValid_minFormula_decreasing :
    (minFormula (fun n ↦ 10 - n)).IsClassValid :=
  isClassValid_minFormula (fun n ↦ 10 - n)

end InfFormula

end PaperLib.GameSemantics
