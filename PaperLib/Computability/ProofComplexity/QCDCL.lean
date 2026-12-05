module

public import PaperLib.Computability.ProofComplexity.QResolution

/-!
# Quantified Conflict-Driven Clause Learning (QCDCL) Proof Systems

This module formalizes the family of Quantified Conflict-Driven Clause Learning (`QCDCL`) proof
systems `QCDCL^P_R` parametrized by a decision policy `P ∈ {LO, ASO, ASRO, AO}` and a unit
propagation policy `R ∈ {AR, NR}` (Beyersdorff and Böhm 2021/2023), together with trails,
subtrails, unit clauses, learnable clauses, natural trails, asserting clauses, asserting learning
schemes, and `LD-QCDCL` derivations, under standard Lean axioms.

## Main declarations

- `ProofComplexity.DecisionPolicy`: decision policies `LO`, `ASO`, `ASRO`, `AO`.
- `ProofComplexity.PropagationPolicy`: unit propagation policies `AR` (`allRed`) and `NR`
  (`noRed`).
- `PaperLib.ProofComplexity.Clause.IsUnitUnder`: unit clauses under policy `R`.
- `ProofComplexity.QCDCLTrail`: QCDCL trails recording level-0 propagations, decision levels with
  propagated literals and antecedent clauses, and optional conflict clause.
- `ProofComplexity.QCDCLTrail.subtrailLiterals`, `ProofComplexity.QCDCLTrail.precedingLiterals`:
  subtrail literal sets `T[s, t]` and propagation prefixes `T[i, j - 1]`.
- `ProofComplexity.QCDCLTrail.IsWellFormed`, `ProofComplexity.QCDCLTrail.RespectsDecisionPolicy`,
  `ProofComplexity.QCDCLTrail.RespectsPropPolicy`, `ProofComplexity.QCDCLTrail.IsNatural`:
  well-formedness, policy compliance, and naturality of trails.
- `ProofComplexity.learnableClauses`, `ProofComplexity.IsLearnable`: recursive backward resolution
  sequence `L_T` of learnable clauses from a conflicting trail.
- `ProofComplexity.IsAsserting`, `ProofComplexity.LearningScheme`,
  `ProofComplexity.IsWellFormedLearningScheme`, `ProofComplexity.IsAssertingScheme`: asserting
  learned clauses and asserting learning schemes.
- `ProofComplexity.IsQCDCLDerivation`, `ProofComplexity.IsQCDCLProof`,
  `ProofComplexity.IsQCDCLRefutation`, `ProofComplexity.qcdclSize`: QCDCL derivations, proofs,
  refutations, and proof size.
-/

public section

namespace ProofComplexity

open BooleanFunction PaperLib.ProofComplexity

/-- Variable decision policies in QCDCL proof systems:
- `levelOrdered` (`LO`): decisions follow quantifier level order.
- `assertingOrdered` (`ASO`): all decisions up to any universal decision have non-decreasing
  quantifier levels.
- `assertingRedOrdered` (`ASRO`): existential decisions wait for all strictly outer universals.
- `anyOrder` (`AO`): arbitrary unassigned variable decisions. -/
inductive DecisionPolicy
  | levelOrdered
  | assertingOrdered
  | assertingRedOrdered
  | anyOrder
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `Fintype` instance on `DecisionPolicy`. -/
instance instFintypeDecisionPolicy : Fintype DecisionPolicy :=
  Fintype.ofEquiv (Fin 4)
    ⟨fun i ↦ match i with
      | ⟨0, _⟩ => .levelOrdered
      | ⟨1, _⟩ => .assertingOrdered
      | ⟨2, _⟩ => .assertingRedOrdered
      | ⟨3, _⟩ => .anyOrder,
     fun p ↦ match p with
      | .levelOrdered => 0
      | .assertingOrdered => 1
      | .assertingRedOrdered => 2
      | .anyOrder => 3,
     fun i ↦ by fin_cases i <;> rfl,
     fun p ↦ by cases p <;> rfl⟩

/-- Unit propagation policies in QCDCL proof systems:
- `allRed` (`AR`): universal reduction is permitted during unit propagation.
- `noRed` (`NR`): universal reduction is forbidden during unit propagation. -/
inductive PropagationPolicy
  | allRed
  | noRed
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `Fintype` instance on `PropagationPolicy`. -/
instance instFintypePropagationPolicy : Fintype PropagationPolicy :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .allRed else .noRed,
     fun r ↦ match r with | .allRed => true | .noRed => false,
     fun b ↦ by cases b <;> rfl,
     fun r ↦ by cases r <;> rfl⟩

end ProofComplexity

namespace PaperLib.ProofComplexity

open BooleanFunction _root_.ProofComplexity

namespace Clause

variable {n : ℕ}

/-- A clause `C` is a unit clause under propagation policy `R` relative to `Q` if its reduced form
(for `allRed`) or `C` itself (for `noRed`) is a singleton `{x}` of an existential literal `x`. -/
@[expose] def IsUnitUnder (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) : Prop :=
  match R with
  | .allRed => ∃ x : Literal n, Q.isExistential x.var = true ∧ universalReduce Q C = {x}
  | .noRed => ∃ x : Literal n, Q.isExistential x.var = true ∧ C = {x}

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.IsUnitUnder`. -/
theorem isUnitUnder_def (R : PropagationPolicy) (Q : QuantifierPrefix n) (C : Clause n) :
    IsUnitUnder R Q C =
      match R with
      | .allRed => ∃ x : Literal n, Q.isExistential x.var = true ∧ universalReduce Q C = {x}
      | .noRed => ∃ x : Literal n, Q.isExistential x.var = true ∧ C = {x} := rfl

/-- Characterization of `IsUnitUnder` under `allRed`. -/
theorem isUnitUnder_allRed_iff {Q : QuantifierPrefix n} {C : Clause n} :
    IsUnitUnder .allRed Q C ↔
      ∃ x : Literal n, Q.isExistential x.var = true ∧ universalReduce Q C = {x} := Iff.rfl

/-- Characterization of `IsUnitUnder` under `noRed`. -/
theorem isUnitUnder_noRed_iff {Q : QuantifierPrefix n} {C : Clause n} :
    IsUnitUnder .noRed Q C ↔
      ∃ x : Literal n, Q.isExistential x.var = true ∧ C = {x} := Iff.rfl

/-- A universal unit clause `{u}` is not a unit clause under `noRed`. -/
theorem not_isUnitUnder_noRed_of_universal {Q : QuantifierPrefix n} {u : Literal n}
    (hu : Q.isUniversal u.var = true) : ¬ IsUnitUnder .noRed Q {u} := by
  rintro ⟨x, hex, heq⟩
  have hux : x = u := (Finset.singleton_injective heq).symm
  subst hux
  rw [QuantifierPrefix.isUniversal_eq_not_isExistential, hex] at hu
  exact Bool.noConfusion hu

/-- Every unit clause under `noRed` is also a unit clause under `allRed`. -/
theorem isUnitUnder_allRed_of_noRed {Q : QuantifierPrefix n} {C : Clause n}
    (h : IsUnitUnder .noRed Q C) : IsUnitUnder .allRed Q C := by
  rcases h with ⟨x, hex, rfl⟩
  refine ⟨x, hex, ?_⟩
  ext l
  rw [mem_universalReduce_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hl, _⟩ ↦ hl, fun hl ↦ ⟨hl, Or.inl (hl ▸ hex)⟩⟩

/-- A clause `C` is a conflict clause under propagation policy `R` relative to `Q` if its reduced
form (for `allRed`) or `C` itself (for `noRed`) is empty. -/
@[expose] def IsConflictUnder (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) : Prop :=
  match R with
  | .allRed => universalReduce Q C = ∅
  | .noRed => C = ∅

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.IsConflictUnder`. -/
theorem isConflictUnder_def (R : PropagationPolicy) (Q : QuantifierPrefix n) (C : Clause n) :
    IsConflictUnder R Q C =
      match R with
      | .allRed => universalReduce Q C = ∅
      | .noRed => C = ∅ := rfl

/-- Characterization of `IsConflictUnder` under `allRed`. -/
theorem isConflictUnder_allRed_iff {Q : QuantifierPrefix n} {C : Clause n} :
    IsConflictUnder .allRed Q C ↔ universalReduce Q C = ∅ := Iff.rfl

/-- Characterization of `IsConflictUnder` under `noRed`. -/
theorem isConflictUnder_noRed_iff {Q : QuantifierPrefix n} {C : Clause n} :
    IsConflictUnder .noRed Q C ↔ C = ∅ := Iff.rfl

end Clause

end PaperLib.ProofComplexity

namespace ProofComplexity

open BooleanFunction PaperLib.ProofComplexity

/-- A QCDCL trail over `n` variables consists of level-0 propagated pairs `(p, ante)`, a sequence
of decision levels `(d_i, [(p_{(i,1)}, ante), ...])` for `i = 1, ..., r`, and an optional trailing
conflict `⊥` paired with its antecedent clause. -/
@[ext]
structure QCDCLTrail (n : ℕ) where
  /-- Propagated literals at decision level `0` together with their antecedent clauses. -/
  level0Props : List (BooleanFunction.Literal n × Clause n)
  /-- Decision levels `1, ..., r`, each storing `(d_i, propagations_i)`. -/
  levels : List (BooleanFunction.Literal n × List (BooleanFunction.Literal n × Clause n))
  /-- Optional conflict `⊥` at the end of the trail paired with its antecedent clause. -/
  conflict : Option (Clause n)

namespace QCDCLTrail

variable {n : ℕ}

/-- Number of decision levels `r` in a trail `T`. -/
@[expose] def numDecisionLevels (T : QCDCLTrail n) : ℕ := T.levels.length

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.numDecisionLevels`. -/
theorem numDecisionLevels_def (T : QCDCLTrail n) :
    T.numDecisionLevels = T.levels.length := rfl

/-- Decision literals `(d_1, ..., d_r)` of trail `T`. -/
@[expose] def decisions (T : QCDCLTrail n) : List (BooleanFunction.Literal n) :=
  T.levels.map Prod.fst

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.decisions`. -/
theorem decisions_def (T : QCDCLTrail n) : T.decisions = T.levels.map Prod.fst := rfl

/-- Ordered list of non-conflict literal entries in level `s` (excluding decision `d_s`). -/
@[expose] def levelPropEntries (T : QCDCLTrail n) (s : ℕ) :
    List (BooleanFunction.Literal n × Clause n) :=
  match s with
  | 0 => T.level0Props
  | k + 1 => (T.levels[k]?.map Prod.snd).getD []

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.levelPropEntries`. -/
theorem levelPropEntries_def (T : QCDCLTrail n) (s : ℕ) :
    T.levelPropEntries s =
      match s with
      | 0 => T.level0Props
      | k + 1 => (T.levels[k]?.map Prod.snd).getD [] := rfl

/-- Number of non-conflict propagated literals at decision level `s`. -/
@[expose] def levelPropCount (T : QCDCLTrail n) (s : ℕ) : ℕ :=
  (T.levelPropEntries s).length

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.levelPropCount`. -/
theorem levelPropCount_def (T : QCDCLTrail n) (s : ℕ) :
    T.levelPropCount s = (T.levelPropEntries s).length := rfl

/-- Non-conflict literals in decision level `s` (including decision `d_s` when `1 ≤ s ≤ r`). -/
@[expose] def levelLiterals (T : QCDCLTrail n) (s : ℕ) :
    List (BooleanFunction.Literal n) :=
  match s with
  | 0 => T.level0Props.map Prod.fst
  | k + 1 => match T.levels[k]? with
    | none => []
    | some (d, ps) => d :: ps.map Prod.fst

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.levelLiterals`. -/
theorem levelLiterals_def (T : QCDCLTrail n) (s : ℕ) :
    T.levelLiterals s =
      match s with
      | 0 => T.level0Props.map Prod.fst
      | k + 1 => match T.levels[k]? with
        | none => []
        | some (d, ps) => d :: ps.map Prod.fst := rfl

/-- Complete sequence of non-conflict literals in trail `T` from left to right. -/
@[expose] def literals (T : QCDCLTrail n) : List (BooleanFunction.Literal n) :=
  T.level0Props.map Prod.fst ++ T.levels.flatMap fun lv ↦ lv.1 :: lv.2.map Prod.fst

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.literals`. -/
theorem literals_def (T : QCDCLTrail n) :
    T.literals =
      T.level0Props.map Prod.fst ++ T.levels.flatMap fun lv ↦ lv.1 :: lv.2.map Prod.fst := rfl

/-- Finite set of non-conflict literals occurring in trail `T`. -/
@[expose] def literalSet (T : QCDCLTrail n) : Finset (BooleanFunction.Literal n) :=
  T.literals.toFinset

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.literalSet`. -/
theorem literalSet_def (T : QCDCLTrail n) : T.literalSet = T.literals.toFinset := rfl

/-- Membership characterization for `ProofComplexity.QCDCLTrail.literalSet`. -/
@[simp, grind =] theorem mem_literalSet {T : QCDCLTrail n}
    {l : BooleanFunction.Literal n} :
    l ∈ T.literalSet ↔ l ∈ T.literals := List.mem_toFinset

/-- Size `|T|` of a trail `T` (counting non-conflict literals plus `1` if `⊥ ∈ T`). -/
@[expose] def size (T : QCDCLTrail n) : ℕ :=
  T.literalSet.card + if T.conflict.isSome then 1 else 0

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.size`. -/
theorem size_def (T : QCDCLTrail n) :
    T.size = T.literalSet.card + if T.conflict.isSome then 1 else 0 := rfl

/-- Subtrail `T[s, t]` up to decision level `s` and `t` propagated literals in level `s`
(excluding any trailing conflict `⊥`). -/
@[expose] def subtrail (T : QCDCLTrail n) (s t : ℕ) : QCDCLTrail n where
  level0Props := if s = 0 then T.level0Props.take t else T.level0Props
  levels :=
    if s = 0 then []
    else
      let prefixLevels := T.levels.take (s - 1)
      match T.levels[s - 1]? with
      | none => prefixLevels
      | some (d, ps) => prefixLevels ++ [(d, ps.take t)]
  conflict := none

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.subtrail`. -/
theorem subtrail_def (T : QCDCLTrail n) (s t : ℕ) :
    T.subtrail s t =
      { level0Props := if s = 0 then T.level0Props.take t else T.level0Props
        levels :=
          if s = 0 then []
          else
            let prefixLevels := T.levels.take (s - 1)
            match T.levels[s - 1]? with
            | none => prefixLevels
            | some (d, ps) => prefixLevels ++ [(d, ps.take t)]
        conflict := none } := rfl

/-- Subtrail `T[0, 0]` is the empty trail. -/
@[simp] theorem subtrail_zero_zero (T : QCDCLTrail n) :
    T.subtrail 0 0 = ⟨[], [], none⟩ := by
  simp [subtrail_def]

/-- Literal set of the subtrail `T[s, t]`. -/
@[expose] def subtrailLiterals (T : QCDCLTrail n) (s t : ℕ) :
    Finset (BooleanFunction.Literal n) :=
  (T.subtrail s t).literalSet

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.subtrailLiterals`. -/
theorem subtrailLiterals_def (T : QCDCLTrail n) (s t : ℕ) :
    T.subtrailLiterals s t = (T.subtrail s t).literalSet := rfl

/-- Subtrail literals at `(0, 0)` are empty. -/
@[simp] theorem subtrailLiterals_zero_zero (T : QCDCLTrail n) :
    T.subtrailLiterals 0 0 = ∅ := by
  simp [subtrailLiterals_def, literalSet_def, literals_def]

/-- Preceding literal set `T[s, j]` immediately before the `(j + 1)`-th propagation at level `s`.
-/
@[expose] def precedingLiterals (T : QCDCLTrail n) (s j : ℕ) :
    Finset (BooleanFunction.Literal n) :=
  T.subtrailLiterals s j

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.precedingLiterals`. -/
theorem precedingLiterals_def (T : QCDCLTrail n) (s j : ℕ) :
    T.precedingLiterals s j = T.subtrailLiterals s j := rfl

/-- Preceding literal set immediately before decision `d_{k+1}` (0-indexed `k < r`), equal to
`T[k, g_k]`. -/
@[expose] def beforeDecisionLiterals (T : QCDCLTrail n) (k : ℕ) :
    Finset (BooleanFunction.Literal n) :=
  T.subtrailLiterals k (T.levelPropCount k)

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.beforeDecisionLiterals`. -/
theorem beforeDecisionLiterals_def (T : QCDCLTrail n) (k : ℕ) :
    T.beforeDecisionLiterals k = T.subtrailLiterals k (T.levelPropCount k) := rfl

/-- A trail `T` is well-formed relative to `Φ` (`IsWellFormed`) when no variable occurs more than
once in `T.literals` (hence `T` is non-tautological and non-repeating) and every propagated literal
is existential in `Φ`. -/
@[expose] def IsWellFormed (Φ : QCNF) (T : QCDCLTrail Φ.numVars) : Prop :=
  (T.literals.map Literal.var).Nodup ∧
    (∀ p ∈ T.level0Props, Φ.qprefix.isExistential p.1.var = true) ∧
    (∀ lv ∈ T.levels, ∀ p ∈ lv.2, Φ.qprefix.isExistential p.1.var = true)

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.IsWellFormed`. -/
theorem isWellFormed_def (Φ : QCNF) (T : QCDCLTrail Φ.numVars) :
    T.IsWellFormed Φ =
      ((T.literals.map Literal.var).Nodup ∧
        (∀ p ∈ T.level0Props, Φ.qprefix.isExistential p.1.var = true) ∧
        (∀ lv ∈ T.levels, ∀ p ∈ lv.2, Φ.qprefix.isExistential p.1.var = true)) := rfl

/-- Every well-formed trail is a partial assignment (non-tautological). -/
theorem isPartialAssignment_of_isWellFormed {Φ : QCNF} {T : QCDCLTrail Φ.numVars}
    (hT : T.IsWellFormed Φ) : IsPartialAssignment T.literalSet := by
  rintro ⟨v, hp, hn⟩
  rw [mem_literalSet] at hp hn
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, hnj⟩ := List.mem_iff_getElem.mp hn
  have hij : i = j := by
    have hinj := List.nodup_iff_injective_getElem.mp hT.1
    have hi' : i < (T.literals.map Literal.var).length := by simpa using hi
    have hj' : j < (T.literals.map Literal.var).length := by simpa using hj
    have heq : (T.literals.map Literal.var)[i]'hi' = (T.literals.map Literal.var)[j]'hj' := by
      simp [hpi, hnj]
    exact congrArg Fin.val (@hinj ⟨i, hi'⟩ ⟨j, hj'⟩ heq)
  subst hij
  rw [hpi] at hnj
  exact Bool.noConfusion (congrArg Literal.polarity hnj)

/-- Decision policy compliance `RespectsDecisionPolicy P Φ T` for `P ∈ {LO, ASO, ASRO, AO}`. -/
@[expose] def RespectsDecisionPolicy (P : DecisionPolicy) (Φ : QCNF)
    (T : QCDCLTrail Φ.numVars) : Prop :=
  match P with
  | .levelOrdered =>
    ∀ (k : ℕ) (hk : k < T.levels.length),
      ∀ x ∈ Φ.matrix.vars,
        x ∉ (T.beforeDecisionLiterals k).image Literal.var →
          Φ.qprefix.lv T.levels[k].1.var ≤ Φ.qprefix.lv x
  | .assertingOrdered =>
    ∀ (k : ℕ) (_ : k < T.levels.length),
      Φ.qprefix.isUniversal T.levels[k].1.var = true →
        ∀ (j : ℕ) (hj : j < k),
          Φ.qprefix.lv T.levels[j].1.var ≤
            Φ.qprefix.lv (T.levels[j + 1]'(by omega)).1.var
  | .assertingRedOrdered =>
    ∀ (k : ℕ) (_ : k < T.levels.length),
      Φ.qprefix.isExistential T.levels[k].1.var = true →
        ∀ u : Fin Φ.numVars,
          Φ.qprefix.isUniversal u = true →
          Φ.qprefix.lv u < Φ.qprefix.lv T.levels[k].1.var →
          u ∈ (T.beforeDecisionLiterals k).image Literal.var
  | .anyOrder => True

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.RespectsDecisionPolicy`. -/
theorem respectsDecisionPolicy_def (P : DecisionPolicy) (Φ : QCNF)
    (T : QCDCLTrail Φ.numVars) :
    T.RespectsDecisionPolicy P Φ =
      match P with
      | .levelOrdered =>
        ∀ (k : ℕ) (_ : k < T.levels.length),
          ∀ x ∈ Φ.matrix.vars,
            x ∉ (T.beforeDecisionLiterals k).image Literal.var →
              Φ.qprefix.lv T.levels[k].1.var ≤ Φ.qprefix.lv x
      | .assertingOrdered =>
        ∀ (k : ℕ) (_ : k < T.levels.length),
          Φ.qprefix.isUniversal T.levels[k].1.var = true →
            ∀ (j : ℕ) (hj : j < k),
              Φ.qprefix.lv T.levels[j].1.var ≤
                Φ.qprefix.lv (T.levels[j + 1]'(by omega)).1.var
      | .assertingRedOrdered =>
        ∀ (k : ℕ) (_ : k < T.levels.length),
          Φ.qprefix.isExistential T.levels[k].1.var = true →
            ∀ u : Fin Φ.numVars,
              Φ.qprefix.isUniversal u = true →
              Φ.qprefix.lv u < Φ.qprefix.lv T.levels[k].1.var →
              u ∈ (T.beforeDecisionLiterals k).image Literal.var
      | .anyOrder => True := rfl

/-- Any trail trivially respects the `anyOrder` (`AO`) decision policy. -/
@[simp] theorem respectsDecisionPolicy_anyOrder (Φ : QCNF) (T : QCDCLTrail Φ.numVars) :
    T.RespectsDecisionPolicy .anyOrder Φ := trivial

/-- Any trail respecting `levelOrdered`, `assertingOrdered`, or `assertingRedOrdered` also
respects `anyOrder`. -/
theorem RespectsDecisionPolicy.toAnyOrder {P : DecisionPolicy} {Φ : QCNF} {T : QCDCLTrail Φ.numVars}
    (_ : T.RespectsDecisionPolicy P Φ) : T.RespectsDecisionPolicy .anyOrder Φ := trivial

/-- Helper predicate: under partial assignment `σ`, clause `C` becomes unit with literal `p`
under propagation policy `R`. -/
@[expose] def ClausePropagates (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) (σ : Finset (BooleanFunction.Literal n))
    (p : BooleanFunction.Literal n) : Prop :=
  Q.isExistential p.var = true ∧
    ∃ C', Clause.restrict C σ = some C' ∧
      match R with
      | .allRed => Clause.universalReduce Q C' = {p}
      | .noRed => C' = {p}

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.ClausePropagates`. -/
theorem clausePropagates_def (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) (σ : Finset (BooleanFunction.Literal n))
    (p : BooleanFunction.Literal n) :
    ClausePropagates R Q C σ p =
      (Q.isExistential p.var = true ∧
        ∃ C', Clause.restrict C σ = some C' ∧
          match R with
          | .allRed => Clause.universalReduce Q C' = {p}
          | .noRed => C' = {p}) := rfl

/-- Helper predicate: under partial assignment `σ`, clause `C` becomes falsified (conflict `⊥`)
under propagation policy `R`. -/
@[expose] def ClauseFalsifiedUnder (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) (σ : Finset (BooleanFunction.Literal n)) : Prop :=
  ∃ C', Clause.restrict C σ = some C' ∧ Clause.IsConflictUnder R Q C'

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.ClauseFalsifiedUnder`. -/
theorem clauseFalsifiedUnder_def (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (C : Clause n) (σ : Finset (BooleanFunction.Literal n)) :
    ClauseFalsifiedUnder R Q C σ =
      ∃ C', Clause.restrict C σ = some C' ∧ Clause.IsConflictUnder R Q C' := rfl

/-- Unit propagation policy compliance relative to quantifier prefix `Q` and clause set `ψ`
(including any learned universal tautologies). -/
@[expose] def RespectsPropPolicyOn (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T : QCDCLTrail n) : Prop :=
  (∀ (s : ℕ) (j : ℕ) (hj : j < (T.levelPropEntries s).length),
    let entry := (T.levelPropEntries s)[j]
    entry.2 ∈ ψ ∧
      ClausePropagates R Q entry.2 (T.precedingLiterals s j) entry.1) ∧
  (∀ C_bot, T.conflict = some C_bot →
    C_bot ∈ ψ ∧ ClauseFalsifiedUnder R Q C_bot T.literalSet)

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.RespectsPropPolicyOn`. -/
theorem respectsPropPolicyOn_def (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T : QCDCLTrail n) :
    T.RespectsPropPolicyOn R Q ψ =
      ((∀ (s : ℕ) (j : ℕ) (hj : j < (T.levelPropEntries s).length),
        let entry := (T.levelPropEntries s)[j]
        entry.2 ∈ ψ ∧
          ClausePropagates R Q entry.2 (T.precedingLiterals s j) entry.1) ∧
      (∀ C_bot, T.conflict = some C_bot →
        C_bot ∈ ψ ∧ ClauseFalsifiedUnder R Q C_bot T.literalSet)) := rfl

/-- Unit propagation policy compliance `RespectsPropPolicy R Φ T`: every propagated literal has an
antecedent clause in `Φ.matrix` that becomes unit with that literal under the preceding subtrail,
and any conflict clause belongs to `Φ.matrix` and becomes falsified under `T.literalSet`. -/
@[expose] def RespectsPropPolicy (R : PropagationPolicy) (Φ : QCNF)
    (T : QCDCLTrail Φ.numVars) : Prop :=
  T.RespectsPropPolicyOn R Φ.qprefix Φ.matrix

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.RespectsPropPolicy`. -/
theorem respectsPropPolicy_def (R : PropagationPolicy) (Φ : QCNF) (T : QCDCLTrail Φ.numVars) :
    T.RespectsPropPolicy R Φ =
      ((∀ (s : ℕ) (j : ℕ) (hj : j < (T.levelPropEntries s).length),
        let entry := (T.levelPropEntries s)[j]
        entry.2 ∈ Φ.matrix ∧
          ClausePropagates R Φ.qprefix entry.2 (T.precedingLiterals s j) entry.1) ∧
      (∀ C_bot, T.conflict = some C_bot →
        C_bot ∈ Φ.matrix ∧ ClauseFalsifiedUnder R Φ.qprefix C_bot T.literalSet)) := rfl

/-- Naturality of a trail `T` relative to quantifier prefix `Q` and clause set `ψ`. -/
@[expose] def IsNaturalOn (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T : QCDCLTrail n) : Prop :=
  (∀ (s : ℕ) (j : ℕ), j < (T.levelPropEntries s).length →
    ∀ D ∈ ψ, ¬ ClauseFalsifiedUnder R Q D (T.precedingLiterals s j)) ∧
  (∀ (k : ℕ), k < T.levels.length →
    ∀ D ∈ ψ,
      ¬ ClauseFalsifiedUnder R Q D (T.beforeDecisionLiterals k) ∧
      ∀ p, ¬ ClausePropagates R Q D (T.beforeDecisionLiterals k) p) ∧
  (T.conflict.isNone = true →
    ∀ D ∈ ψ,
      ¬ ClauseFalsifiedUnder R Q D T.literalSet ∧
      ∀ p, ¬ ClausePropagates R Q D T.literalSet p)

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.IsNaturalOn`. -/
theorem isNaturalOn_def (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T : QCDCLTrail n) :
    T.IsNaturalOn R Q ψ =
      ((∀ (s : ℕ) (j : ℕ), j < (T.levelPropEntries s).length →
        ∀ D ∈ ψ, ¬ ClauseFalsifiedUnder R Q D (T.precedingLiterals s j)) ∧
      (∀ (k : ℕ), k < T.levels.length →
        ∀ D ∈ ψ,
          ¬ ClauseFalsifiedUnder R Q D (T.beforeDecisionLiterals k) ∧
          ∀ p, ¬ ClausePropagates R Q D (T.beforeDecisionLiterals k) p) ∧
      (T.conflict.isNone = true →
        ∀ D ∈ ψ,
          ¬ ClauseFalsifiedUnder R Q D T.literalSet ∧
          ∀ p, ¬ ClausePropagates R Q D T.literalSet p)) := rfl

/-- A trail `T` is natural (`IsNatural R Φ T`) when no conflict is skipped before any propagation
or decision, and no available unit propagation is skipped before any decision. -/
@[expose] def IsNatural (R : PropagationPolicy) (Φ : QCNF) (T : QCDCLTrail Φ.numVars) : Prop :=
  T.IsNaturalOn R Φ.qprefix Φ.matrix

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.IsNatural`. -/
theorem isNatural_def (R : PropagationPolicy) (Φ : QCNF) (T : QCDCLTrail Φ.numVars) :
    T.IsNatural R Φ =
      ((∀ (s : ℕ) (j : ℕ), j < (T.levelPropEntries s).length →
        ∀ D ∈ Φ.matrix, ¬ ClauseFalsifiedUnder R Φ.qprefix D (T.precedingLiterals s j)) ∧
      (∀ (k : ℕ), k < T.levels.length →
        ∀ D ∈ Φ.matrix,
          ¬ ClauseFalsifiedUnder R Φ.qprefix D (T.beforeDecisionLiterals k) ∧
          ∀ p, ¬ ClausePropagates R Φ.qprefix D (T.beforeDecisionLiterals k) p) ∧
      (T.conflict.isNone = true →
        ∀ D ∈ Φ.matrix,
          ¬ ClauseFalsifiedUnder R Φ.qprefix D T.literalSet ∧
          ∀ p, ¬ ClausePropagates R Φ.qprefix D T.literalSet p)) := rfl

/-- Ordered list of all propagation entries `(p, ante)` in trail `T` from left to right. -/
@[expose] def allPropEntries (T : QCDCLTrail n) : List (BooleanFunction.Literal n × Clause n) :=
  T.level0Props ++ T.levels.flatMap Prod.snd

/-- Definitional unfolding of `ProofComplexity.QCDCLTrail.allPropEntries`. -/
theorem allPropEntries_def (T : QCDCLTrail n) :
    T.allPropEntries = T.level0Props ++ T.levels.flatMap Prod.snd := rfl

end QCDCLTrail

/-- Backward resolution fold step used to compute learnable clauses from a conflicting trail.
Resolves `C_next` (which contains `entry.1.negate`) with `universalReduce Q entry.2` (which
contains `entry.1`) over `entry.1.var` and applies universal reduction. -/
@[expose] def learnStep {n : ℕ} (Q : QuantifierPrefix n) (C_next : Clause n)
    (entry : BooleanFunction.Literal n × Clause n) : Clause n :=
  if entry.1.negate ∈ C_next then
    Clause.universalReduce Q
      (Clause.resolveLit C_next (Clause.universalReduce Q entry.2) entry.1.negate)
  else
    C_next

/-- Definitional unfolding of `ProofComplexity.learnStep`. -/
theorem learnStep_def {n : ℕ} (Q : QuantifierPrefix n) (C_next : Clause n)
    (entry : BooleanFunction.Literal n × Clause n) :
    learnStep Q C_next entry =
      if entry.1.negate ∈ C_next then
        Clause.universalReduce Q
          (Clause.resolveLit C_next (Clause.universalReduce Q entry.2) entry.1.negate)
      else
        C_next := rfl

/-- Sequence of learnable clauses `L_T` derived backward from a conflicting trail `T`.
Returns `[]` if `T.conflict = none`. -/
@[expose] def learnableClauses (Φ : QCNF) (T : QCDCLTrail Φ.numVars) : List (Clause Φ.numVars) :=
  match T.conflict with
  | none => []
  | some C_bot =>
    let C0 := Clause.universalReduce Φ.qprefix C_bot
    C0 :: (T.allPropEntries.reverse.scanl (learnStep Φ.qprefix) C0).tail

/-- Definitional unfolding of `ProofComplexity.learnableClauses`. -/
theorem learnableClauses_def (Φ : QCNF) (T : QCDCLTrail Φ.numVars) :
    learnableClauses Φ T =
      match T.conflict with
      | none => []
      | some C_bot =>
        let C0 := Clause.universalReduce Φ.qprefix C_bot
        C0 :: (T.allPropEntries.reverse.scanl (learnStep Φ.qprefix) C0).tail := rfl

/-- A clause `C` is learnable from trail `T` relative to `Φ` if `C ∈ learnableClauses Φ T`. -/
@[expose] def IsLearnable (Φ : QCNF) (T : QCDCLTrail Φ.numVars) (C : Clause Φ.numVars) : Prop :=
  C ∈ learnableClauses Φ T

/-- Definitional unfolding of `ProofComplexity.IsLearnable`. -/
theorem isLearnable_def (Φ : QCNF) (T : QCDCLTrail Φ.numVars) (C : Clause Φ.numVars) :
    IsLearnable Φ T C = (C ∈ learnableClauses Φ T) := rfl

/-- A nonempty learnable clause `C` is asserting (`IsAsserting R Φ T C`) if there exists a
backtracking time `(s, t)` with `s < T.numDecisionLevels` and `t ≤ T.levelPropCount s` such that
restricting `C` by `T[s, t]` produces a unit clause under policy `R`. -/
@[expose] def IsAsserting (R : PropagationPolicy) (Φ : QCNF) (T : QCDCLTrail Φ.numVars)
    (C : Clause Φ.numVars) : Prop :=
  IsLearnable Φ T C ∧ C ≠ ∅ ∧
    ∃ s < T.numDecisionLevels, ∃ t ≤ T.levelPropCount s,
      ∃ C', Clause.restrict C (T.subtrailLiterals s t) = some C' ∧
        Clause.IsUnitUnder R Φ.qprefix C'

/-- Definitional unfolding of `ProofComplexity.IsAsserting`. -/
theorem isAsserting_def (R : PropagationPolicy) (Φ : QCNF) (T : QCDCLTrail Φ.numVars)
    (C : Clause Φ.numVars) :
    IsAsserting R Φ T C =
      (IsLearnable Φ T C ∧ C ≠ ∅ ∧
        ∃ s < T.numDecisionLevels, ∃ t ≤ T.levelPropCount s,
          ∃ C', Clause.restrict C (T.subtrailLiterals s t) = some C' ∧
            Clause.IsUnitUnder R Φ.qprefix C') := rfl

/-- A clause learning scheme `ξ` selects a learnable clause from every conflicting trail of `Φ`. -/
@[expose] def LearningScheme (Φ : QCNF) : Type :=
  (T : QCDCLTrail Φ.numVars) → T.conflict.isSome = true → Clause Φ.numVars

/-- A learning scheme `ξ` is admissible for `Φ` (`IsWellFormedLearningScheme`) if `ξ T h` is
learnable from `T` for every conflicting trail `T`. -/
@[expose] def IsWellFormedLearningScheme (Φ : QCNF) (ξ : LearningScheme Φ) : Prop :=
  ∀ (T : QCDCLTrail Φ.numVars) (h : T.conflict.isSome = true), IsLearnable Φ T (ξ T h)

/-- Definitional unfolding of `ProofComplexity.IsWellFormedLearningScheme`. -/
theorem isWellFormedLearningScheme_def (Φ : QCNF) (ξ : LearningScheme Φ) :
    IsWellFormedLearningScheme Φ ξ =
      ∀ (T : QCDCLTrail Φ.numVars) (h : T.conflict.isSome = true), IsLearnable Φ T (ξ T h) := rfl

/-- A learning scheme `ξ` is asserting under policy `R` (`IsAssertingScheme`) if for every
conflicting trail `T`, whenever `learnableClauses Φ T` contains either `∅` or an asserting clause,
`ξ T h` is either `∅` or an asserting clause. -/
@[expose] def IsAssertingScheme (R : PropagationPolicy) (Φ : QCNF)
    (ξ : LearningScheme Φ) : Prop :=
  IsWellFormedLearningScheme Φ ξ ∧
    ∀ (T : QCDCLTrail Φ.numVars) (h : T.conflict.isSome = true),
      (∅ ∈ learnableClauses Φ T ∨ ∃ D, IsAsserting R Φ T D) →
        ξ T h = ∅ ∨ IsAsserting R Φ T (ξ T h)

/-- Definitional unfolding of `ProofComplexity.IsAssertingScheme`. -/
theorem isAssertingScheme_def (R : PropagationPolicy) (Φ : QCNF) (ξ : LearningScheme Φ) :
    IsAssertingScheme R Φ ξ =
      (IsWellFormedLearningScheme Φ ξ ∧
        ∀ (T : QCDCLTrail Φ.numVars) (h : T.conflict.isSome = true),
          (∅ ∈ learnableClauses Φ T ∨ ∃ D, IsAsserting R Φ T D) →
            ξ T h = ∅ ∨ IsAsserting R Φ T (ξ T h)) := rfl

/-- Backtracking continuation condition between consecutive trails `T_prev` and `T_next` relative
to quantifier prefix `Q` and unfiltered current clause set `ψ`. -/
@[expose] def IsBacktrackContinuationOn {n : ℕ} (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T_prev T_next : QCDCLTrail n) : Prop :=
  ∃ s ≤ T_prev.numDecisionLevels, ∃ t ≤ T_prev.levelPropCount s,
    T_next.subtrail s t = T_prev.subtrail s t ∧
    (∀ (a b : ℕ), b < T_next.levelPropCount a → (s < a ∨ (s = a ∧ t ≤ b)) →
      ∀ D ∈ ψ, ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D (T_next.precedingLiterals a b)) ∧
    (∀ (k : ℕ), k < T_next.numDecisionLevels →
      (s < k ∨ (s = k ∧ t ≤ T_next.levelPropCount k)) →
      ∀ D ∈ ψ,
        ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D (T_next.beforeDecisionLiterals k) ∧
        ∀ p, ¬ QCDCLTrail.ClausePropagates R Q D (T_next.beforeDecisionLiterals k) p) ∧
    (T_next.conflict.isNone = true →
      ∀ D ∈ ψ,
        ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D T_next.literalSet ∧
        ∀ p, ¬ QCDCLTrail.ClausePropagates R Q D T_next.literalSet p)

/-- Definitional unfolding of `ProofComplexity.IsBacktrackContinuationOn`. -/
theorem isBacktrackContinuationOn_def {n : ℕ} (R : PropagationPolicy) (Q : QuantifierPrefix n)
    (ψ : CNF n) (T_prev T_next : QCDCLTrail n) :
    IsBacktrackContinuationOn R Q ψ T_prev T_next =
      (∃ s ≤ T_prev.numDecisionLevels, ∃ t ≤ T_prev.levelPropCount s,
        T_next.subtrail s t = T_prev.subtrail s t ∧
        (∀ (a b : ℕ), b < T_next.levelPropCount a → (s < a ∨ (s = a ∧ t ≤ b)) →
          ∀ D ∈ ψ, ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D (T_next.precedingLiterals a b)) ∧
        (∀ (k : ℕ), k < T_next.numDecisionLevels →
          (s < k ∨ (s = k ∧ t ≤ T_next.levelPropCount k)) →
          ∀ D ∈ ψ,
            ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D (T_next.beforeDecisionLiterals k) ∧
            ∀ p, ¬ QCDCLTrail.ClausePropagates R Q D (T_next.beforeDecisionLiterals k) p) ∧
        (T_next.conflict.isNone = true →
          ∀ D ∈ ψ,
            ¬ QCDCLTrail.ClauseFalsifiedUnder R Q D T_next.literalSet ∧
            ∀ p, ¬ QCDCLTrail.ClausePropagates R Q D T_next.literalSet p)) := rfl

/-- Backtracking continuation condition between consecutive trails `T_prev` and `T_next` in a
QCDCL derivation relative to current QCNF `Ψ` and policy `R`. -/
@[expose] def IsBacktrackContinuation (R : PropagationPolicy) (Ψ : QCNF)
    (T_prev T_next : QCDCLTrail Ψ.numVars) : Prop :=
  IsBacktrackContinuationOn R Ψ.qprefix Ψ.matrix T_prev T_next

/-- Definitional unfolding of `ProofComplexity.IsBacktrackContinuation`. -/
theorem isBacktrackContinuation_def (R : PropagationPolicy) (Ψ : QCNF)
    (T_prev T_next : QCDCLTrail Ψ.numVars) :
    IsBacktrackContinuation R Ψ T_prev T_next =
      IsBacktrackContinuationOn R Ψ.qprefix Ψ.matrix T_prev T_next := rfl

/-- Accumulated unfiltered clause set `Φ.matrix ∪ {C_1, ..., C_i}` at step `i` of a QCDCL proof
(retaining learned universal tautologies usable under `AR`). -/
@[expose] def accumulatedClauses (Φ : QCNF) (learned : List (Clause Φ.numVars)) (i : ℕ) :
    CNF Φ.numVars :=
  Φ.matrix ∪ (learned.take i).toFinset

/-- Definitional unfolding of `ProofComplexity.accumulatedClauses`. -/
theorem accumulatedClauses_def (Φ : QCNF) (learned : List (Clause Φ.numVars)) (i : ℕ) :
    accumulatedClauses Φ learned i = Φ.matrix ∪ (learned.take i).toFinset := rfl

/-- Accumulated non-tautological QCNF at step `i` of a QCDCL proof with learned clauses `learned`.
-/
@[expose] def accumulatedQCNF (Φ : QCNF) (learned : List (Clause Φ.numVars)) (i : ℕ) : QCNF :=
  Φ.addClauses (learned.take i).toFinset

/-- Definitional unfolding of `ProofComplexity.accumulatedQCNF`. -/
theorem accumulatedQCNF_def (Φ : QCNF) (learned : List (Clause Φ.numVars)) (i : ℕ) :
    accumulatedQCNF Φ learned i = Φ.addClauses (learned.take i).toFinset := rfl

/-- A pair `(trails, learned)` is a valid `QCDCL^P_R` derivation from `Φ` when
`trails.length = learned.length`, each `T_i` is a well-formed conflicting trail for
`(Φ.qprefix, accumulatedClauses Φ learned i)` respecting `P` and `R`, each `C_i` is learnable
from `T_i`, `T_0` is natural, and each `T_{i+1}` backtracks from `T_i`. -/
@[expose] def IsQCDCLDerivation (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (trails : List (QCDCLTrail Φ.numVars)) (learned : List (Clause Φ.numVars)) : Prop :=
  trails.length = learned.length ∧
    (∀ (i : ℕ) (hi : i < trails.length) (hi' : i < learned.length),
      let ψ := accumulatedClauses Φ learned i
      let T : QCDCLTrail Φ.numVars := trails[i]
      T.IsWellFormed Φ ∧ T.RespectsDecisionPolicy P Φ ∧
        T.RespectsPropPolicyOn R Φ.qprefix ψ ∧
        T.conflict.isSome = true ∧ IsLearnable Φ T learned[i]) ∧
    (∀ h0 : 0 < trails.length, (trails[0]).IsNatural R Φ) ∧
    (∀ (i : ℕ) (hi : i + 1 < trails.length),
      IsBacktrackContinuationOn R Φ.qprefix (accumulatedClauses Φ learned (i + 1))
        trails[i] trails[i + 1])

/-- Definitional unfolding of `ProofComplexity.IsQCDCLDerivation`. -/
theorem isQCDCLDerivation_def (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (trails : List (QCDCLTrail Φ.numVars)) (learned : List (Clause Φ.numVars)) :
    IsQCDCLDerivation P R Φ trails learned =
      (trails.length = learned.length ∧
        (∀ (i : ℕ) (hi : i < trails.length) (hi' : i < learned.length),
          let ψ := accumulatedClauses Φ learned i
          let T : QCDCLTrail Φ.numVars := trails[i]
          T.IsWellFormed Φ ∧ T.RespectsDecisionPolicy P Φ ∧
            T.RespectsPropPolicyOn R Φ.qprefix ψ ∧
            T.conflict.isSome = true ∧ IsLearnable Φ T learned[i]) ∧
        (∀ h0 : 0 < trails.length, (trails[0]).IsNatural R Φ) ∧
        (∀ (i : ℕ) (hi : i + 1 < trails.length),
          IsBacktrackContinuationOn R Φ.qprefix (accumulatedClauses Φ learned (i + 1))
            trails[i] trails[i + 1])) := rfl

/-- A `QCDCL^P_R` proof of clause `C` from `Φ`. -/
@[expose] def IsQCDCLProof (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (C : Clause Φ.numVars) (trails : List (QCDCLTrail Φ.numVars))
    (learned : List (Clause Φ.numVars)) : Prop :=
  IsQCDCLDerivation P R Φ trails learned ∧ learned.getLast? = some C

/-- Definitional unfolding of `ProofComplexity.IsQCDCLProof`. -/
theorem isQCDCLProof_def (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (C : Clause Φ.numVars) (trails : List (QCDCLTrail Φ.numVars))
    (learned : List (Clause Φ.numVars)) :
    IsQCDCLProof P R Φ C trails learned =
      (IsQCDCLDerivation P R Φ trails learned ∧ learned.getLast? = some C) := rfl

/-- A `QCDCL^P_R` refutation of `Φ` is a `QCDCL^P_R` proof of the empty clause `∅`. -/
@[expose] def IsQCDCLRefutation (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (trails : List (QCDCLTrail Φ.numVars)) (learned : List (Clause Φ.numVars)) : Prop :=
  IsQCDCLProof P R Φ ∅ trails learned

/-- Definitional unfolding of `ProofComplexity.IsQCDCLRefutation`. -/
theorem isQCDCLRefutation_def (P : DecisionPolicy) (R : PropagationPolicy) (Φ : QCNF)
    (trails : List (QCDCLTrail Φ.numVars)) (learned : List (Clause Φ.numVars)) :
    IsQCDCLRefutation P R Φ trails learned =
      IsQCDCLProof P R Φ ∅ trails learned := rfl

/-- Size `|ι| = ∑ |T_j|` of a QCDCL proof with trail sequence `trails`. -/
@[expose] def qcdclSize (Φ : QCNF) (trails : List (QCDCLTrail Φ.numVars)) : ℕ :=
  (trails.map QCDCLTrail.size).sum

/-- Definitional unfolding of `ProofComplexity.qcdclSize`. -/
theorem qcdclSize_def (Φ : QCNF) (trails : List (QCDCLTrail Φ.numVars)) :
    qcdclSize Φ trails = (trails.map QCDCLTrail.size).sum := rfl

private def weHasExistential (C : Clause 4) : Bool :=
  (C.filter fun l ↦ 1 < l.var.1).Nonempty

private lemma weHasExistential_eq_true {C : Clause 4} :
    weHasExistential C = true ↔ ∃ x ∈ C, 1 < x.var.1 := by
  simp [weHasExistential, Finset.Nonempty]

private lemma we_universalReduce_eq (Q : QuantifierPrefix 4)
    (h0 : Q.quant ⟨0, by decide⟩ = .exists)
    (h1 : Q.quant ⟨1, by decide⟩ = .forall)
    (h2 : Q.quant ⟨2, by decide⟩ = .exists)
    (h3 : Q.quant ⟨3, by decide⟩ = .exists)
    (hl0 : Q.lv ⟨0, by decide⟩ = 1)
    (hl1 : Q.lv ⟨1, by decide⟩ = 2)
    (hl2 : Q.lv ⟨2, by decide⟩ = 3)
    (hl3 : Q.lv ⟨3, by decide⟩ = 3)
    (C : Clause 4) :
    Clause.universalReduce Q C =
      if weHasExistential C then C else C.filter fun l ↦ l.var != 1 := by
  have hexv : ∀ v : Fin 4, Q.isExistential v = decide (v.1 ≠ 1) := by
    intro v
    rw [QuantifierPrefix.isExistential_apply]
    fin_cases v
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  ext l
  rw [Clause.mem_universalReduce_iff]
  rcases l with ⟨v, p⟩
  by_cases hex : weHasExistential C = true
  · simp only [hex, ↓reduceIte]
    refine ⟨And.left, fun hl ↦ ⟨hl, ?_⟩⟩
    obtain ⟨x, hxC, hxgt⟩ := weHasExistential_eq_true.mp hex
    fin_cases v <;> dsimp only
    · exact Or.inl (by rw [hexv]; decide)
    · refine Or.inr ⟨x, hxC, by rw [hexv]; exact decide_eq_true (by omega), ?_⟩
      rcases x with ⟨vx, px⟩
      fin_cases vx <;> dsimp only at hxgt ⊢
      · exact absurd hxgt (by simp)
      · exact absurd hxgt (by simp)
      · rw [hl1, hl2]; decide
      · rw [hl1, hl3]; decide
    · exact Or.inl (by rw [hexv]; decide)
    · exact Or.inl (by rw [hexv]; decide)
  · have hex' : ¬ ∃ x ∈ C, 1 < x.var.1 := fun h ↦ hex (weHasExistential_eq_true.mpr h)
    simp only [Bool.not_eq_true] at hex
    simp only [hex, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨hl, hexv' | ⟨x, hxC, hxex, hlv⟩⟩
      · refine ⟨hl, fun hv ↦ ?_⟩
        rw [hv, hexv] at hexv'
        exact absurd hexv' (by decide)
      · refine ⟨hl, fun hv ↦ ?_⟩
        rw [hv] at hlv
        rcases x with ⟨vx, px⟩
        fin_cases vx <;> dsimp only at hlv hxex hxC
        · change Q.lv ⟨1, by decide⟩ ≤ Q.lv ⟨0, by decide⟩ at hlv
          rw [hl1, hl0] at hlv; exact absurd hlv (by decide)
        · change Q.isExistential ⟨1, by decide⟩ = true at hxex
          rw [hexv] at hxex; exact absurd hxex (by decide)
        · exact absurd ⟨⟨⟨2, by decide⟩, px⟩, hxC, by simp⟩ hex'
        · exact absurd ⟨⟨⟨3, by decide⟩, px⟩, hxC, by simp⟩ hex'
    · rintro ⟨hl, hv⟩
      have hv' : v.1 ≠ 1 := fun h ↦ hv (Fin.ext h)
      exact ⟨hl, Or.inl (by rw [hexv]; exact decide_eq_true hv')⟩

private abbrev weCXYU : Clause 4 := {Literal.mk 0 true, Literal.mk 1 true, Literal.mk 2 true}

private abbrev weCNY : Clause 4 := {Literal.mk 2 false}

private abbrev weCNXZ : Clause 4 := {Literal.mk 0 false, Literal.mk 3 true}

private abbrev weCNXNZ : Clause 4 := {Literal.mk 0 false, Literal.mk 3 false}

private abbrev weUnitNX : Clause 4 := {Literal.mk 0 false}

private abbrev weMatrix4 : CNF 4 := {weCXYU, weCNY, weCNXZ, weCNXNZ}

private lemma weMatrix4_nonTaut : ∀ C ∈ weMatrix4, ¬ C.IsTautological := by
  intro C hC
  simp only [weMatrix4, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    rintro ⟨v, hp, hn⟩ <;> fin_cases v <;> simp at hp hn

private abbrev weTar : QCDCLTrail 4 :=
  { level0Props :=
      [(Literal.mk 2 false, weCNY), (Literal.mk 0 true, weCXYU), (Literal.mk 3 true, weCNXZ)]
    levels := []
    conflict := some weCNXNZ }

private abbrev weU1 : QCDCLTrail 4 :=
  { level0Props := [(Literal.mk 2 false, weCNY)]
    levels := [(Literal.mk 0 true, [(Literal.mk 3 true, weCNXZ)])]
    conflict := some weCNXNZ }

private abbrev weU2 : QCDCLTrail 4 :=
  { level0Props :=
      [(Literal.mk 2 false, weCNY), (Literal.mk 0 false, weUnitNX)]
    levels := [(Literal.mk 1 false, [])]
    conflict := some weCXYU }

private def weTrailNodup (T : QCDCLTrail 4) : Bool :=
  (T.literals.map Literal.var).Nodup

private lemma weTrailNodup_eq_true {T : QCDCLTrail 4} (h : weTrailNodup T = true) :
    (T.literals.map Literal.var).Nodup := by
  simpa [weTrailNodup] using h

private def weRestrictEq (C : Clause 4) (σ : Finset (Literal 4))
    (res : Option (Clause 4)) : Bool :=
  Clause.restrict C σ == res

private lemma weRestrictEq_eq {C : Clause 4} {σ : Finset (Literal 4)}
    {res : Option (Clause 4)} (h : weRestrictEq C σ res = true) :
    Clause.restrict C σ = res := by
  simpa [weRestrictEq] using h

private def weAllRedOK (C : Clause 4) (σ : Finset (Literal 4)) (target : Clause 4) : Bool :=
  match Clause.restrict C σ with
  | none => false
  | some C' =>
    (if weHasExistential C' then C' else C'.filter fun l ↦ l.var != 1) == target

private lemma weAllRedOK_eq {C : Clause 4} {σ : Finset (Literal 4)} {target : Clause 4}
    (h : weAllRedOK C σ target = true) :
    match Clause.restrict C σ with
    | none => False
    | some C' =>
      (if weHasExistential C' then C' else C'.filter fun l ↦ l.var != 1) = target := by
  cases hr : Clause.restrict C σ with
  | none => simp [weAllRedOK, hr] at h
  | some C' => simpa [weAllRedOK, hr] using h

private lemma weAllRedNotEmpty {C : Clause 4} {σ : Finset (Literal 4)}
    (h : weAllRedOK C σ ∅ = false) :
    ¬ match Clause.restrict C σ with
      | none => False
      | some C' =>
        (if weHasExistential C' then C' else C'.filter fun l ↦ l.var != 1) = ∅ := by
  cases hr : Clause.restrict C σ with
  | none => simp
  | some C' => simpa [weAllRedOK, hr] using h

private def weLearnStepBool (C_next : Clause 4) (entry : Literal 4 × Clause 4) : Clause 4 :=
  if entry.1.negate ∈ C_next then
    let r2 := if weHasExistential entry.2 then entry.2 else
      entry.2.filter fun l ↦ l.var != 1
    let res := Clause.resolveLit C_next r2 entry.1.negate
    if weHasExistential res then res else res.filter fun l ↦ l.var != 1
  else C_next

private lemma we_tar_derivation (Q : QuantifierPrefix 4)
    (hex : ∀ v : Fin 4, Q.isExistential v = decide (v.1 ≠ 1))
    (hur : ∀ C : Clause 4, Clause.universalReduce Q C =
      if weHasExistential C then C else C.filter fun l ↦ l.var != 1) :
    IsQCDCLDerivation .levelOrdered .allRed ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ [weTar] [∅] := by
  have hpall : ∀ C σ p, QCDCLTrail.ClausePropagates .allRed Q C σ p ↔
      p.var.1 ≠ 1 ∧ match Clause.restrict C σ with
        | none => False
        | some C' =>
          (if weHasExistential C' then C' else C'.filter fun l ↦ l.var != 1) = {p} := by
    intro C σ p
    rw [QCDCLTrail.clausePropagates_def, hex]
    cases Clause.restrict C σ with
    | none => simp
    | some C' => simp [hur]
  have hfall : ∀ C σ, QCDCLTrail.ClauseFalsifiedUnder .allRed Q C σ ↔
      match Clause.restrict C σ with
      | none => False
      | some C' =>
        (if weHasExistential C' then C' else C'.filter fun l ↦ l.var != 1) = ∅ := by
    intro C σ
    rw [QCDCLTrail.clauseFalsifiedUnder_def]
    cases Clause.restrict C σ with
    | none => simp
    | some C' => simp [Clause.isConflictUnder_allRed_iff, hur]
  have hnodup : weTrailNodup weTar = true := by decide
  have hp0 : weAllRedOK weCNY (weTar.precedingLiterals 0 0) {Literal.mk 2 false} = true := by
    decide
  have hp1 : weAllRedOK weCXYU (weTar.precedingLiterals 0 1) {Literal.mk 0 true} = true := by
    decide
  have hp2 : weAllRedOK weCNXZ (weTar.precedingLiterals 0 2) {Literal.mk 3 true} = true := by
    decide
  have hc0 : weAllRedOK weCNXNZ weTar.literalSet ∅ = true := by decide
  have hlearn : IsLearnable ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ weTar ∅ := by
    rw [isLearnable_def, learnableClauses_def]
    have hstep : learnStep Q = weLearnStepBool := by
      funext C_next entry
      rw [learnStep_def, hur, hur, weLearnStepBool]
    have hl0 : Clause.universalReduce Q weCNXNZ = weCNXNZ := by
      rw [hur]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h
    have hl1 : weLearnStepBool weCNXNZ (Literal.mk 3 true, weCNXZ) =
        {Literal.mk 0 false} := by
      ext l; simp only [weLearnStepBool]; decide +revert
    have hl2 : weLearnStepBool {Literal.mk 0 false} (Literal.mk 0 true, weCXYU) =
        {Literal.mk 1 true, Literal.mk 2 true} := by
      ext l; simp only [weLearnStepBool]; decide +revert
    have hl3 : weLearnStepBool {Literal.mk 1 true, Literal.mk 2 true}
        (Literal.mk 2 false, weCNY) = ∅ := by
      ext l; simp only [weLearnStepBool]; decide +revert
    simp [QCDCLTrail.allPropEntries, hstep, hl0, hl1, hl2, hl3]
  have hn00 : weAllRedOK weCXYU (weTar.precedingLiterals 0 0) ∅ = false := by decide
  have hn01 : weAllRedOK weCNY (weTar.precedingLiterals 0 0) ∅ = false := by decide
  have hn02 : weAllRedOK weCNXZ (weTar.precedingLiterals 0 0) ∅ = false := by decide
  have hn03 : weAllRedOK weCNXNZ (weTar.precedingLiterals 0 0) ∅ = false := by decide
  have hn10 : weAllRedOK weCXYU (weTar.precedingLiterals 0 1) ∅ = false := by decide
  have hn11 : weAllRedOK weCNY (weTar.precedingLiterals 0 1) ∅ = false := by decide
  have hn12 : weAllRedOK weCNXZ (weTar.precedingLiterals 0 1) ∅ = false := by decide
  have hn13 : weAllRedOK weCNXNZ (weTar.precedingLiterals 0 1) ∅ = false := by decide
  have hn20 : weAllRedOK weCXYU (weTar.precedingLiterals 0 2) ∅ = false := by decide
  have hn21 : weAllRedOK weCNY (weTar.precedingLiterals 0 2) ∅ = false := by decide
  have hn22 : weAllRedOK weCNXZ (weTar.precedingLiterals 0 2) ∅ = false := by decide
  have hn23 : weAllRedOK weCNXNZ (weTar.precedingLiterals 0 2) ∅ = false := by decide
  refine ⟨rfl, fun i hi hi' ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
  · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    refine ⟨⟨weTrailNodup_eq_true hnodup, fun p hp ↦ ?_, fun lv hlv ↦ by simp at hlv⟩,
      fun k hk ↦ by simp at hk, ⟨fun s j hj ↦ ?_, fun C_bot hbot ↦ ?_⟩, rfl, hlearn⟩
    · simp only [hex, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> decide
    · rcases s with _ | s
      · simp only [QCDCLTrail.levelPropEntries, List.getElem_cons_zero,
          List.length_cons, List.length_nil] at hj ⊢
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact ⟨by simp [accumulatedClauses],
            (hpall _ _ _).2 ⟨by simp, weAllRedOK_eq hp0⟩⟩
        · exact ⟨by simp [accumulatedClauses],
            (hpall _ _ _).2 ⟨by simp, weAllRedOK_eq hp1⟩⟩
        · exact ⟨by simp [accumulatedClauses],
            (hpall _ _ _).2 ⟨by simp, weAllRedOK_eq hp2⟩⟩
      · simp only [QCDCLTrail.levelPropEntries, List.getElem_cons_zero, List.getElem?_nil,
          Option.map_none, Option.getD_none, List.length_nil] at hj
        exact absurd hj (Nat.not_lt_zero _)
    · simp only [List.getElem_cons_zero, Option.some.injEq] at hbot
      subst hbot
      exact ⟨by simp [accumulatedClauses], (hfall _ _).2 (weAllRedOK_eq hc0)⟩
  · refine ⟨fun s j hj D hD ↦ ?_, fun k hk ↦ by simp at hk, fun hnone ↦ by simp at hnone⟩
    have hD' : D = weCXYU ∨ D = weCNY ∨ D = weCNXZ ∨ D = weCNXNZ := by
      simpa [weMatrix4] using hD
    rcases s with _ | s
    · simp only [QCDCLTrail.levelPropEntries, List.getElem_cons_zero,
        List.length_cons, List.length_nil] at hj ⊢
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rw [hfall]
      · rcases hD' with rfl | rfl | rfl | rfl
        · exact weAllRedNotEmpty hn00
        · exact weAllRedNotEmpty hn01
        · exact weAllRedNotEmpty hn02
        · exact weAllRedNotEmpty hn03
      · rcases hD' with rfl | rfl | rfl | rfl
        · exact weAllRedNotEmpty hn10
        · exact weAllRedNotEmpty hn11
        · exact weAllRedNotEmpty hn12
        · exact weAllRedNotEmpty hn13
      · rcases hD' with rfl | rfl | rfl | rfl
        · exact weAllRedNotEmpty hn20
        · exact weAllRedNotEmpty hn21
        · exact weAllRedNotEmpty hn22
        · exact weAllRedNotEmpty hn23
    · simp only [QCDCLTrail.levelPropEntries, List.getElem_cons_zero, List.getElem?_nil,
        Option.map_none, Option.getD_none, List.length_nil] at hj
      exact absurd hj (Nat.not_lt_zero _)
  · simp only [List.length_singleton] at hi
    exact absurd hi (by omega)

private lemma we_u_derivation (Q : QuantifierPrefix 4)
    (hl0 : Q.lv ⟨0, by decide⟩ = 1)
    (hl1 : Q.lv ⟨1, by decide⟩ = 2)
    (hl2 : Q.lv ⟨2, by decide⟩ = 3)
    (hl3 : Q.lv ⟨3, by decide⟩ = 3)
    (hex : ∀ v : Fin 4, Q.isExistential v = decide (v.1 ≠ 1))
    (hur : ∀ C : Clause 4, Clause.universalReduce Q C =
      if weHasExistential C then C else C.filter fun l ↦ l.var != 1) :
    IsQCDCLDerivation .levelOrdered .noRed ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩
      [weU1, weU2] [weUnitNX, ∅] := by
  have hpno : ∀ C σ p, QCDCLTrail.ClausePropagates .noRed Q C σ p ↔
      p.var.1 ≠ 1 ∧ Clause.restrict C σ = some {p} := by
    intro C σ p
    rw [QCDCLTrail.clausePropagates_def, hex]
    simp
  have hfno : ∀ C σ, QCDCLTrail.ClauseFalsifiedUnder .noRed Q C σ ↔
      Clause.restrict C σ = some ∅ := by
    intro C σ
    simp [QCDCLTrail.clauseFalsifiedUnder_def, Clause.isConflictUnder_noRed_iff]
  have hU1_nodup : weTrailNodup weU1 = true := by decide
  have hU1_p0 : weRestrictEq weCNY (weU1.precedingLiterals 0 0) (some {Literal.mk 2 false}) =
    true :=
    by decide
  have hU1_p1 : weRestrictEq weCNXZ (weU1.precedingLiterals 1 0) (some {Literal.mk 3 true}) =
    true :=
    by decide
  have hU1_c : weRestrictEq weCNXNZ weU1.literalSet (some ∅) = true := by decide
  have hU1_learn : IsLearnable ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ weU1 weUnitNX := by
    rw [isLearnable_def, learnableClauses_def]
    have hstep : learnStep Q = weLearnStepBool := by
      funext C_next entry
      rw [learnStep_def, hur, hur, weLearnStepBool]
    have hc0 : Clause.universalReduce Q weCNXNZ = weCNXNZ := by
      rw [hur]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h
    have hc1 : weLearnStepBool weCNXNZ (Literal.mk 3 true, weCNXZ) = weUnitNX := by
      ext l; simp only [weLearnStepBool]; decide +revert
    simp [QCDCLTrail.allPropEntries, hstep, hc0, hc1]
  have hU1 : weU1.IsWellFormed ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ ∧
      weU1.RespectsDecisionPolicy .levelOrdered ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ ∧
      weU1.RespectsPropPolicyOn .noRed Q weMatrix4 ∧
      weU1.conflict.isSome = true ∧
      IsLearnable ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ weU1 weUnitNX := by
    rw [QCDCLTrail.isWellFormed_def, QCDCLTrail.respectsDecisionPolicy_def,
      QCDCLTrail.respectsPropPolicyOn_def]
    refine ⟨⟨weTrailNodup_eq_true hU1_nodup, fun p hp ↦ ?_, fun lv hlv p hp ↦ ?_⟩,
      fun k hk x _ _ ↦ ?_, ⟨fun s j hj ↦ ?_, fun C_bot hbot ↦ ?_⟩, rfl, hU1_learn⟩
    · simp only [List.mem_singleton] at hp
      subst hp; rw [hex]; simp
    · simp only [List.mem_singleton] at hlv
      subst hlv
      rcases List.mem_singleton.mp hp with rfl
      rw [hex]; simp
    · simp only [List.length_singleton] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change Q.lv ⟨0, by decide⟩ ≤ Q.lv x
      rw [hl0]
      fin_cases x <;> dsimp only
      · rw [hl0]
      · rw [hl1]; decide
      · rw [hl2]; decide
      · rw [hl3]; decide
    · rcases s with _ | _ | s
      · simp only [QCDCLTrail.levelPropEntries, List.length_singleton] at hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨by simp [QCDCLTrail.levelPropEntries, weMatrix4],
          (hpno _ _ _).2 ⟨by simp [QCDCLTrail.levelPropEntries], weRestrictEq_eq hU1_p0⟩⟩
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_zero,
          Option.map_some, Option.getD_some, List.length_singleton] at hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨by simp [QCDCLTrail.levelPropEntries, weMatrix4],
          (hpno _ _ _).2 ⟨by simp [QCDCLTrail.levelPropEntries], weRestrictEq_eq hU1_p1⟩⟩
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_succ, List.getElem?_nil,
          Option.map_none, Option.getD_none, List.length_nil] at hj
        exact absurd hj (Nat.not_lt_zero _)
    · simp only [Option.some.injEq] at hbot
      subst hbot
      exact ⟨by simp [weMatrix4], (hfno _ _).2 (weRestrictEq_eq hU1_c)⟩
  have hU2_nodup : weTrailNodup weU2 = true := by decide
  have hU2_mem0 : (⟨0, by decide⟩ : Fin 4) ∈ (weU2.beforeDecisionLiterals 0).image Literal.var := by
    decide
  have hU2_mem2 : (⟨2, by decide⟩ : Fin 4) ∈ (weU2.beforeDecisionLiterals 0).image Literal.var := by
    decide
  have hU2_p0 : weRestrictEq weCNY (weU2.precedingLiterals 0 0) (some {Literal.mk 2 false}) =
    true :=
    by decide
  have hU2_p1 :
      weRestrictEq weUnitNX (weU2.precedingLiterals 0 1) (some {Literal.mk 0 false}) = true := by
    decide
  have hU2_c : weRestrictEq weCXYU weU2.literalSet (some ∅) = true := by decide
  have hU2_learn : IsLearnable ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ weU2 ∅ := by
    rw [isLearnable_def, learnableClauses_def]
    have hstep : learnStep Q = weLearnStepBool := by
      funext C_next entry
      rw [learnStep_def, hur, hur, weLearnStepBool]
    have hc0 : Clause.universalReduce Q weCXYU = weCXYU := by
      rw [hur]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h
    have hc1 : weLearnStepBool weCXYU (Literal.mk 0 false, weUnitNX) =
        {Literal.mk 1 true, Literal.mk 2 true} := by
      ext l; simp only [weLearnStepBool]; decide +revert
    have hc2 : weLearnStepBool {Literal.mk 1 true, Literal.mk 2 true}
        (Literal.mk 2 false, weCNY) = ∅ := by
      ext l; simp only [weLearnStepBool]; decide +revert
    simp [QCDCLTrail.allPropEntries, hstep, hc0, hc1, hc2]
  have hU2 : weU2.IsWellFormed ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ ∧
      weU2.RespectsDecisionPolicy .levelOrdered ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ ∧
      weU2.RespectsPropPolicyOn .noRed Q (weMatrix4 ∪ {weUnitNX}) ∧
      weU2.conflict.isSome = true ∧
      IsLearnable ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ weU2 ∅ := by
    rw [QCDCLTrail.isWellFormed_def, QCDCLTrail.respectsDecisionPolicy_def,
      QCDCLTrail.respectsPropPolicyOn_def]
    refine ⟨⟨weTrailNodup_eq_true hU2_nodup, fun p hp ↦ ?_, fun lv hlv p hp ↦ ?_⟩,
      fun k hk x _ hx' ↦ ?_, ⟨fun s j hj ↦ ?_, fun C_bot hbot ↦ ?_⟩, rfl, hU2_learn⟩
    · simp only [hex, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl <;> decide
    · simp only [List.mem_singleton] at hlv
      subst hlv
      simp at hp
    · simp only [List.length_singleton] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change Q.lv ⟨1, by decide⟩ ≤ Q.lv x
      rw [hl1]
      fin_cases x <;> dsimp only
      · exact absurd hU2_mem0 hx'
      · rw [hl1]
      · exact absurd hU2_mem2 hx'
      · rw [hl3]; decide
    · rcases s with _ | _ | s
      · simp only [QCDCLTrail.levelPropEntries, List.length_cons, List.length_nil] at hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact ⟨by simp [QCDCLTrail.levelPropEntries, weMatrix4],
            (hpno _ _ _).2 ⟨by simp [QCDCLTrail.levelPropEntries], weRestrictEq_eq hU2_p0⟩⟩
        · exact ⟨by simp [QCDCLTrail.levelPropEntries],
            (hpno _ _ _).2 ⟨by simp [QCDCLTrail.levelPropEntries], weRestrictEq_eq hU2_p1⟩⟩
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_zero,
          Option.map_some, Option.getD_some, List.length_nil] at hj
        exact absurd hj (Nat.not_lt_zero _)
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_succ, List.getElem?_nil,
          Option.map_none, Option.getD_none, List.length_nil] at hj
        exact absurd hj (Nat.not_lt_zero _)
    · simp only [Option.some.injEq] at hbot
      subst hbot
      exact ⟨by simp [weMatrix4], (hfno _ _).2 (weRestrictEq_eq hU2_c)⟩
  have hn_0_0 : weRestrictEq weCXYU (weU1.precedingLiterals 0 0) (some weCXYU) = true := by decide
  have hn_0_1 : weRestrictEq weCNY (weU1.precedingLiterals 0 0)
      (some {Literal.mk 2 false}) = true := by decide
  have hn_0_2 : weRestrictEq weCNXZ (weU1.precedingLiterals 0 0) (some weCNXZ) = true := by decide
  have hn_0_3 : weRestrictEq weCNXNZ (weU1.precedingLiterals 0 0) (some weCNXNZ) = true := by decide
  have hn_1_0 : weRestrictEq weCXYU (weU1.precedingLiterals 1 0) none = true := by decide
  have hn_1_1 : weRestrictEq weCNY (weU1.precedingLiterals 1 0) none = true := by decide
  have hn_1_2 : weRestrictEq weCNXZ (weU1.precedingLiterals 1 0) (some {Literal.mk 3 true}) =
    true :=
    by decide
  have hn_1_3 :
      weRestrictEq weCNXNZ (weU1.precedingLiterals 1 0) (some {Literal.mk 3 false}) = true := by
    decide
  have hd_0_0 : weRestrictEq weCXYU (weU1.beforeDecisionLiterals 0)
      (some {Literal.mk 0 true, Literal.mk 1 true}) = true := by decide
  have hd_0_1 : weRestrictEq weCNY (weU1.beforeDecisionLiterals 0) none = true := by decide
  have hd_0_2 : weRestrictEq weCNXZ (weU1.beforeDecisionLiterals 0) (some weCNXZ) = true := by
    decide
  have hd_0_3 : weRestrictEq weCNXNZ (weU1.beforeDecisionLiterals 0) (some weCNXNZ) = true := by
    decide
  have hU1_nat : weU1.IsNatural .noRed ⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩ := by
    refine ⟨fun s j hj D hD ↦ ?_, fun k hk D hD ↦ ?_, fun hnone ↦ by simp at hnone⟩
    · have hD' : D = weCXYU ∨ D = weCNY ∨ D = weCNXZ ∨ D = weCNXNZ := by
        simpa [weMatrix4] using hD
      rcases s with _ | _ | s
      · simp only [QCDCLTrail.levelPropEntries, List.length_singleton] at hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        rw [hfno]
        rcases hD' with rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hn_0_0]; simp [weCXYU]
        · rw [weRestrictEq_eq hn_0_1]; simp
        · rw [weRestrictEq_eq hn_0_2]; simp [weCNXZ]
        · rw [weRestrictEq_eq hn_0_3]; simp [weCNXNZ]
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_zero,
          Option.map_some, Option.getD_some, List.length_singleton] at hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        rw [hfno]
        rcases hD' with rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hn_1_0]; simp
        · rw [weRestrictEq_eq hn_1_1]; simp
        · rw [weRestrictEq_eq hn_1_2]; simp
        · rw [weRestrictEq_eq hn_1_3]; simp
      · simp only [QCDCLTrail.levelPropEntries, List.getElem?_cons_succ, List.getElem?_nil,
          Option.map_none, Option.getD_none, List.length_nil] at hj
        exact absurd hj (Nat.not_lt_zero _)
    · simp only [List.length_singleton] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hD' : D = weCXYU ∨ D = weCNY ∨ D = weCNXZ ∨ D = weCNXNZ := by
        simpa [weMatrix4] using hD
      rw [hfno]
      refine ⟨?_, fun p hp ↦ ?_⟩
      · rcases hD' with rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hd_0_0]; simp
        · rw [weRestrictEq_eq hd_0_1]; simp
        · rw [weRestrictEq_eq hd_0_2]; simp [weCNXZ]
        · rw [weRestrictEq_eq hd_0_3]; simp [weCNXNZ]
      · rw [hpno] at hp
        rcases hp with ⟨_, hres⟩
        rcases hD' with rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hd_0_0] at hres
          have hcard := congrArg Finset.card (Option.some.inj hres)
          simp at hcard
        · rw [weRestrictEq_eq hd_0_1] at hres; cases hres
        · rw [weRestrictEq_eq hd_0_2] at hres
          have hcard := congrArg Finset.card (Option.some.inj hres)
          simp [weCNXZ] at hcard
        · rw [weRestrictEq_eq hd_0_3] at hres
          have hcard := congrArg Finset.card (Option.some.inj hres)
          simp [weCNXNZ] at hcard
  have hbt_p0 : weRestrictEq weCXYU (weU2.precedingLiterals 0 1)
      (some {Literal.mk 0 true, Literal.mk 1 true}) = true := by decide
  have hbt_p1 : weRestrictEq weCNY (weU2.precedingLiterals 0 1) none = true := by decide
  have hbt_p2 : weRestrictEq weCNXZ (weU2.precedingLiterals 0 1) (some weCNXZ) = true := by decide
  have hbt_p3 : weRestrictEq weCNXNZ (weU2.precedingLiterals 0 1) (some weCNXNZ) = true := by decide
  have hbt_p4 : weRestrictEq weUnitNX (weU2.precedingLiterals 0 1) (some weUnitNX) = true := by
    decide
  have hbt_d0 : weRestrictEq weCXYU (weU2.beforeDecisionLiterals 0)
      (some {Literal.mk 1 true}) = true := by decide
  have hbt_d1 : weRestrictEq weCNY (weU2.beforeDecisionLiterals 0) none = true := by decide
  have hbt_d2 : weRestrictEq weCNXZ (weU2.beforeDecisionLiterals 0) none = true := by decide
  have hbt_d3 : weRestrictEq weCNXNZ (weU2.beforeDecisionLiterals 0) none = true := by decide
  have hbt_d4 : weRestrictEq weUnitNX (weU2.beforeDecisionLiterals 0) none = true := by decide
  have hbt_sub : weU2.subtrail 0 1 = weU1.subtrail 0 1 := by
    simp [QCDCLTrail.subtrail_def]
  have hbt : IsBacktrackContinuationOn .noRed Q (weMatrix4 ∪ {weUnitNX}) weU1 weU2 := by
    refine ⟨0, ?_, 1, ?_, hbt_sub, ?_, ?_, ?_⟩
    · simp [QCDCLTrail.numDecisionLevels]
    · simp [QCDCLTrail.levelPropCount, QCDCLTrail.levelPropEntries]
    · intro a b hb hab D hD
      have hD' : D = weCXYU ∨ D = weCNY ∨ D = weCNXZ ∨ D = weCNXNZ ∨ D = weUnitNX := by
        simpa [weMatrix4] using hD
      rcases a with _ | _ | a
      · rcases hab with h0 | ⟨_, hb1⟩
        · exact absurd h0 (Nat.lt_irrefl 0)
        · simp only [QCDCLTrail.levelPropCount, QCDCLTrail.levelPropEntries,
            List.length_cons, List.length_nil] at hb
          have hb' : b = 1 := by omega
          subst hb'
          rw [hfno]
          rcases hD' with rfl | rfl | rfl | rfl | rfl
          · rw [weRestrictEq_eq hbt_p0]; simp
          · rw [weRestrictEq_eq hbt_p1]; simp
          · rw [weRestrictEq_eq hbt_p2]; simp [weCNXZ]
          · rw [weRestrictEq_eq hbt_p3]; simp [weCNXNZ]
          · rw [weRestrictEq_eq hbt_p4]; simp [weUnitNX]
      · simp only [QCDCLTrail.levelPropCount, QCDCLTrail.levelPropEntries] at hb
        exact absurd hb (Nat.not_lt_zero _)
      · simp only [QCDCLTrail.levelPropCount, QCDCLTrail.levelPropEntries] at hb
        exact absurd hb (Nat.not_lt_zero _)
    · intro k hk _ D hD
      simp only [QCDCLTrail.numDecisionLevels, List.length_singleton] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hD' : D = weCXYU ∨ D = weCNY ∨ D = weCNXZ ∨ D = weCNXNZ ∨ D = weUnitNX := by
        simpa [weMatrix4] using hD
      rw [hfno]
      refine ⟨?_, fun p hp ↦ ?_⟩
      · rcases hD' with rfl | rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hbt_d0]; simp
        · rw [weRestrictEq_eq hbt_d1]; simp
        · rw [weRestrictEq_eq hbt_d2]; simp
        · rw [weRestrictEq_eq hbt_d3]; simp
        · rw [weRestrictEq_eq hbt_d4]; simp
      · rw [hpno] at hp
        rcases hp with ⟨hpex, hres⟩
        rcases hD' with rfl | rfl | rfl | rfl | rfl
        · rw [weRestrictEq_eq hbt_d0] at hres
          have hp1 : p = Literal.mk 1 true := by simpa using (Option.some.inj hres).symm
          subst hp1
          exact absurd rfl hpex
        · rw [weRestrictEq_eq hbt_d1] at hres; cases hres
        · rw [weRestrictEq_eq hbt_d2] at hres; cases hres
        · rw [weRestrictEq_eq hbt_d3] at hres; cases hres
        · rw [weRestrictEq_eq hbt_d4] at hres; cases hres
    · intro hnone; simp at hnone
  refine ⟨rfl, fun i hi hi' ↦ ?_, fun _ ↦ hU1_nat, fun i hi ↦ ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [accumulatedClauses] using hU1
    · simpa [accumulatedClauses] using hU2
  · simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [accumulatedClauses] using hbt

/-- Non-vacuity witness: there exist a false QCNF `Φ`, a single-trail `LOAR` refutation, and a
two-trail `LONR` refutation of `Φ` (the §3 worked example). -/
theorem exists_qcdclRefutation_witness :
    ∃ (Φ : QCNF) (trails₁ : List (QCDCLTrail Φ.numVars)) (learned₁ : List (Clause Φ.numVars))
      (trails₂ : List (QCDCLTrail Φ.numVars)) (learned₂ : List (Clause Φ.numVars)),
      trails₂.length = 2 ∧
      IsQCDCLRefutation .levelOrdered .allRed Φ trails₁ learned₁ ∧
      IsQCDCLRefutation .levelOrdered .noRed Φ trails₂ learned₂ := by
  let Q : QuantifierPrefix 4 :=
    QuantifierPrefix.ofBlocks [(.exists, {0}), (.forall, {1}), (.exists, {2, 3})]
      (by simp) (fun v ↦ by fin_cases v <;> simp)
  have hq0 : Q.quant ⟨0, by decide⟩ = .exists :=
    QuantifierPrefix.ofBlocks_quant (n := 4)
      [(.exists, {0}), (.forall, {1}), (.exists, {2, 3})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.exists, {0})) (by simp) (by simp)
  have hq1 : Q.quant ⟨1, by decide⟩ = .forall :=
    QuantifierPrefix.ofBlocks_quant (n := 4)
      [(.exists, {0}), (.forall, {1}), (.exists, {2, 3})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.forall, {1})) (by simp) (by simp)
  have hq2 : Q.quant ⟨2, by decide⟩ = .exists :=
    QuantifierPrefix.ofBlocks_quant (n := 4)
      [(.exists, {0}), (.forall, {1}), (.exists, {2, 3})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.exists, {2, 3})) (by simp) (by simp)
  have hq3 : Q.quant ⟨3, by decide⟩ = .exists :=
    QuantifierPrefix.ofBlocks_quant (n := 4)
      [(.exists, {0}), (.forall, {1}), (.exists, {2, 3})]
      (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.exists, {2, 3})) (by simp) (by simp)
  have hl0 : Q.lv ⟨0, by decide⟩ = 1 := rfl
  have hl1 : Q.lv ⟨1, by decide⟩ = 2 := rfl
  have hl2 : Q.lv ⟨2, by decide⟩ = 3 := rfl
  have hl3 : Q.lv ⟨3, by decide⟩ = 3 := rfl
  have hex : ∀ v : Fin 4, Q.isExistential v = decide (v.1 ≠ 1) := by
    intro v
    rw [QuantifierPrefix.isExistential_apply]
    fin_cases v
    · rw [hq0]; decide
    · rw [hq1]; decide
    · rw [hq2]; decide
    · rw [hq3]; decide
  have hur : ∀ C : Clause 4, Clause.universalReduce Q C =
      if weHasExistential C then C else C.filter fun l ↦ l.var != 1 :=
    we_universalReduce_eq Q hq0 hq1 hq2 hq3 hl0 hl1 hl2 hl3
  exact ⟨⟨4, Q, weMatrix4, weMatrix4_nonTaut⟩,
    [weTar], [∅], [weU1, weU2], [weUnitNX, ∅], rfl,
    ⟨we_tar_derivation Q hex hur, rfl⟩,
    ⟨we_u_derivation Q hl0 hl1 hl2 hl3 hex hur, rfl⟩⟩

end ProofComplexity
