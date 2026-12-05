module

public import PaperLib.Probability.Distributions.SmallBallMode.ModeMap

/-!
# Structured Quantifier Syntax and Semantics for Small-Ball Modes

Syntactic representation, grammatical well-formedness, and measure-theoretic semantics for
structured quantifier lists defining small-ball modes on separable Borel metric probability spaces,
together with the letter (`S`-mode) notation and the ten canonical meaningful small-ball mode types.

## Main declarations

- `ProbabilityTheory.SmallBallVar`, `ProbabilityTheory.QuantifierKind`,
  `ProbabilityTheory.SmallBallQuantifier`, and the eight abbreviations `qForallNs`..`qExistsCs`.
- `ProbabilityTheory.IsWellFormedQuantifierList`,
  `ProbabilityTheory.isWellFormedQuantifierListBool`,
  `ProbabilityTheory.IsWellFormedQuantifierList.length_le_four`,
  `ProbabilityTheory.isWellFormedQuantifierList_iff_bool`,
  `ProbabilityTheory.instDecidableIsWellFormedQuantifierList`.
- `ProbabilityTheory.evalQuantifiers`, `ProbabilityTheory.IsStructuredMode`,
  `ProbabilityTheory.structuredModeMap`.
- `ProbabilityTheory.SmallBallLetter`, `ProbabilityTheory.IsWellFormedLetterList`,
  `ProbabilityTheory.letterListToQuantifiers`,
  `ProbabilityTheory.isWellFormedQuantifierList_letterListToQuantifiers`,
  `ProbabilityTheory.letterModeMap`.
- `ProbabilityTheory.IsExoticMode`, `ProbabilityTheory.MeaningfulSmallBallMode`,
  `ProbabilityTheory.MeaningfulSmallBallMode.toQuantifiers`,
  `ProbabilityTheory.MeaningfulSmallBallMode.isWellFormedQuantifierList`,
  `ProbabilityTheory.MeaningfulSmallBallMode.toModeMap`, and exact characterizations of the ten
  canonical meaningful small-ball modes.
-/

open Filter MeasureTheory Metric Topology
open scoped ENNReal

namespace ProbabilityTheory

public section

section QuantifierSyntax

/-- Variable roles in structured small-ball mode definitions: null sequence (`ns`), approximating
sequence (`as`), comparison point (`cp`), and comparison approximating sequence (`cs`). -/
inductive SmallBallVar | ns | as | cp | cs deriving DecidableEq, Repr

/-- Logical polarity of a quantifier in a structured small-ball mode definition. -/
inductive QuantifierKind | forall_ | exists_ deriving DecidableEq, Repr

/-- A single quantifier binding a `SmallBallVar` universally or existentially. -/
structure SmallBallQuantifier where
  /-- Universal or existential polarity. -/
  kind : QuantifierKind
  /-- Variable role bound by the quantifier. -/
  var : SmallBallVar
  deriving DecidableEq, Repr

/-- Universal quantifier over positive null sequences of radii. -/
abbrev qForallNs : SmallBallQuantifier := ⟨.forall_, .ns⟩

/-- Existential quantifier over positive null sequences of radii. -/
abbrev qExistsNs : SmallBallQuantifier := ⟨.exists_, .ns⟩

/-- Universal quantifier over approximating sequences of `u`. -/
abbrev qForallAs : SmallBallQuantifier := ⟨.forall_, .as⟩

/-- Existential quantifier over approximating sequences of `u`. -/
abbrev qExistsAs : SmallBallQuantifier := ⟨.exists_, .as⟩

/-- Universal quantifier over comparison points `v ≠ u`. -/
abbrev qForallCp : SmallBallQuantifier := ⟨.forall_, .cp⟩

/-- Existential quantifier over comparison points `v ≠ u`. -/
abbrev qExistsCp : SmallBallQuantifier := ⟨.exists_, .cp⟩

/-- Universal quantifier over approximating sequences of `v`. -/
abbrev qForallCs : SmallBallQuantifier := ⟨.forall_, .cs⟩

/-- Existential quantifier over approximating sequences of `v`. -/
abbrev qExistsCs : SmallBallQuantifier := ⟨.exists_, .cs⟩

end QuantifierSyntax

section QuantifierValidity

/-- A quantifier list is grammatically well-formed if it binds `ns`, binds each variable role at
most once, and binds `cp` strictly before any `cs`. -/
def IsWellFormedQuantifierList (Q : List SmallBallQuantifier) : Prop :=
  SmallBallVar.ns ∈ Q.map (·.var) ∧ (Q.map (·.var)).Nodup ∧
    ∀ (k : ℕ) (hk : k < Q.length), (Q[k]'hk).var = .cs →
      ∃ (j : ℕ) (hj : j < k), (Q[j]'(Nat.lt_trans hj hk)).var = .cp

/-- Definitional unfolding of `ProbabilityTheory.IsWellFormedQuantifierList`. -/
theorem isWellFormedQuantifierList_def (Q : List SmallBallQuantifier) :
    IsWellFormedQuantifierList Q ↔
      SmallBallVar.ns ∈ Q.map (·.var) ∧ (Q.map (·.var)).Nodup ∧
        ∀ (k : ℕ) (hk : k < Q.length), (Q[k]'hk).var = .cs →
          ∃ (j : ℕ) (hj : j < k), (Q[j]'(Nat.lt_trans hj hk)).var = .cp := Iff.rfl

/-- Every grammatically well-formed quantifier list has length at most `4`. -/
theorem IsWellFormedQuantifierList.length_le_four {Q : List SmallBallQuantifier}
    (hQ : IsWellFormedQuantifierList Q) : Q.length ≤ 4 := by
  have hsub : (Q.map (·.var)).toFinset ⊆
      ({SmallBallVar.ns, .as, .cp, .cs} : Finset SmallBallVar) := fun v _ ↦ by cases v <;> simp
  have hcard : (Q.map (·.var)).toFinset.card ≤ 4 := (Finset.card_le_card hsub).trans (by decide)
  rwa [List.toFinset_card_of_nodup hQ.2.1, List.length_map] at hcard

/-- Computable Boolean decision procedure for `ProbabilityTheory.IsWellFormedQuantifierList`. -/
@[expose]
def isWellFormedQuantifierListBool (Q : List SmallBallQuantifier) : Bool :=
  (Q.map (·.var)).contains .ns &&
    ((Q.map (·.var)).foldl (fun (st : List SmallBallVar × Bool) v ↦
      (v :: st.1, st.2 && !(st.1.contains v))) ([], true)).2 &&
    ((Q.map (·.var)).foldl (fun (st : Bool × Bool) v ↦
      if v = .cp then (true, st.2) else if v = .cs then (st.1, st.2 && st.1) else st)
      (false, true)).2

private lemma foldl_nodup_iff (l seen : List SmallBallVar) (ok : Bool) :
    (l.foldl (fun (st : List SmallBallVar × Bool) v ↦
      (v :: st.1, st.2 && !(st.1.contains v))) (seen, ok)).2 = true ↔
      ok = true ∧ l.Nodup ∧ ∀ x ∈ l, x ∉ seen := by
  induction l generalizing seen ok with
  | nil => simp
  | cons v ls ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.eq_false_iff, Ne, List.contains_iff_mem, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp, not_or]
    exact ⟨fun ⟨⟨hok, hv⟩, hnd, hls⟩ ↦
        ⟨hok, ⟨fun h ↦ (hls v h).1 rfl, hnd⟩, hv, fun x hx ↦ (hls x hx).2⟩,
      fun ⟨hok, ⟨hvls, hnd⟩, hv, hls⟩ ↦
        ⟨⟨hok, hv⟩, hnd, fun x hx ↦ ⟨fun hxv ↦ hvls (hxv ▸ hx), hls x hx⟩⟩⟩

private lemma foldl_cpBeforeCs_iff (l : List SmallBallVar) (seenCp ok : Bool) :
    (l.foldl (fun (st : Bool × Bool) v ↦
      if v = .cp then (true, st.2) else if v = .cs then (st.1, st.2 && st.1) else st)
      (seenCp, ok)).2 = true ↔
      ok = true ∧ ∀ (k : ℕ) (hk : k < l.length), l[k]'hk = .cs →
        seenCp = true ∨ ∃ (j : ℕ) (hj : j < k), l[j]'(Nat.lt_trans hj hk) = .cp := by
  induction l generalizing seenCp ok with
  | nil => simp
  | cons v ls ih =>
    cases v with
    | cp =>
      simp only [List.foldl_cons, ↓reduceIte, ih, true_or, imp_true_iff, and_true]
      refine ⟨fun hok ↦ ⟨hok, fun k hk hcs ↦ ?_⟩, fun h ↦ h.1⟩
      cases k with | zero => simp at hcs | succ k' => exact Or.inr ⟨0, Nat.zero_lt_succ k', rfl⟩
    | cs =>
      simp only [List.foldl_cons, reduceCtorEq, ↓reduceIte, ih, Bool.and_eq_true]
      refine ⟨fun ⟨⟨hok, hcp⟩, _⟩ ↦ ⟨hok, fun _ _ _ ↦ Or.inl hcp⟩, fun ⟨hok, h⟩ ↦ ?_⟩
      have hcp : seenCp = true :=
        (h 0 (Nat.zero_lt_succ _) rfl).elim id fun ⟨_, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)
      exact ⟨⟨hok, hcp⟩, fun _ _ _ ↦ Or.inl hcp⟩
    | ns | as =>
      simp only [List.foldl_cons, reduceCtorEq, ↓reduceIte, ih]
      refine ⟨fun ⟨hok, h⟩ ↦ ⟨hok, fun k hk hcs ↦ ?_⟩, fun ⟨hok, h⟩ ↦ ⟨hok, fun k hk hcs ↦ ?_⟩⟩
      · cases k with
        | zero => simp at hcs
        | succ k' =>
          exact (h k' (Nat.lt_of_succ_lt_succ hk) hcs).elim Or.inl
            (fun ⟨j, hj, hjcp⟩ ↦ Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hjcp⟩)
      · refine (h (k + 1) (Nat.succ_lt_succ hk) hcs).elim Or.inl fun ⟨j, hj, hjcp⟩ ↦ ?_
        cases j with
        | zero => simp at hjcp
        | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hjcp⟩

/-- Equivalence between `ProbabilityTheory.IsWellFormedQuantifierList` and
`ProbabilityTheory.isWellFormedQuantifierListBool`. -/
theorem isWellFormedQuantifierList_iff_bool (Q : List SmallBallQuantifier) :
    IsWellFormedQuantifierList Q ↔ isWellFormedQuantifierListBool Q = true := by
  rw [isWellFormedQuantifierList_def, isWellFormedQuantifierListBool]
  simp only [Bool.and_eq_true, List.contains_iff_mem, foldl_nodup_iff, foldl_cpBeforeCs_iff,
    List.not_mem_nil, not_false_eq_true, imp_true_iff, and_true, true_and, Bool.false_eq_true,
    false_or, List.length_map, List.getElem_map]
  tauto

/-- Decidability of `ProbabilityTheory.IsWellFormedQuantifierList`. -/
instance instDecidableIsWellFormedQuantifierList (Q : List SmallBallQuantifier) :
    Decidable (IsWellFormedQuantifierList Q) :=
  decidable_of_iff (isWellFormedQuantifierListBool Q = true)
    (isWellFormedQuantifierList_iff_bool Q).symm

end QuantifierValidity

section StructuredModeSemantics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Recursive semantics of a structured quantifier list `Q` evaluated at a measure `μ` and point
`u`, threading optional bindings for `r?`, `uSeq?`, `v?`, and `vSeq?`. -/
def evalQuantifiers (μ : Measure X) (u : X)
    (r? : Option (ℕ → ℝ)) (uSeq? : Option (ℕ → X))
    (v? : Option X) (vSeq? : Option (ℕ → X)) : List SmallBallQuantifier → Prop
  | [] => match r? with
    | none => False
    | some r =>
      let uSeq := uSeq?.getD (fun _ ↦ u)
      match vSeq?, v? with
      | some vSeq, _ =>
        1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) (vSeq n) (r n)) atTop
      | none, some v => 1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) v (r n)) atTop
      | none, none => 1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ (uSeq n) (r n)) atTop
  | ⟨.forall_, .ns⟩ :: rest =>
    ∀ r : ℕ → ℝ, IsNullSeq r → evalQuantifiers μ u (some r) uSeq? v? vSeq? rest
  | ⟨.exists_, .ns⟩ :: rest =>
    ∃ r : ℕ → ℝ, IsNullSeq r ∧ evalQuantifiers μ u (some r) uSeq? v? vSeq? rest
  | ⟨.forall_, .as⟩ :: rest =>
    ∀ uSeq : ℕ → X, IsApproxSeq u uSeq → evalQuantifiers μ u r? (some uSeq) v? vSeq? rest
  | ⟨.exists_, .as⟩ :: rest =>
    ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧ evalQuantifiers μ u r? (some uSeq) v? vSeq? rest
  | ⟨.forall_, .cp⟩ :: rest =>
    ∀ v : X, v ≠ u → evalQuantifiers μ u r? uSeq? (some v) vSeq? rest
  | ⟨.exists_, .cp⟩ :: rest =>
    ∃ v : X, v ≠ u ∧ evalQuantifiers μ u r? uSeq? (some v) vSeq? rest
  | ⟨.forall_, .cs⟩ :: rest => match v? with
    | none => False
    | some v => ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
        evalQuantifiers μ u r? uSeq? (some v) (some vSeq) rest
  | ⟨.exists_, .cs⟩ :: rest => match v? with
    | none => False
    | some v => ∃ vSeq : ℕ → X, IsApproxSeq v vSeq ∧
        evalQuantifiers μ u r? uSeq? (some v) (some vSeq) rest

section EvalSimp

variable (μ : Measure X) (u : X) (r? : Option (ℕ → ℝ)) (uSeq? : Option (ℕ → X))
  (v? : Option X) (vSeq? : Option (ℕ → X)) (rest : List SmallBallQuantifier)

/-- Evaluating `[]` without a bound null sequence yields `False`. -/
@[simp] theorem evalQuantifiers_nil_none :
    evalQuantifiers μ u none uSeq? v? vSeq? [] ↔ False := by rw [evalQuantifiers]

/-- Evaluating `[]` with no comparison point uses `supBallMassRatio`. -/
@[simp] theorem evalQuantifiers_nil_some_none_none (r : ℕ → ℝ) :
    evalQuantifiers μ u (some r) uSeq? none none [] ↔
      1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ (uSeq?.getD (fun _ ↦ u) n) (r n)) atTop := by
  rw [evalQuantifiers]

/-- Evaluating `[]` with a comparison point `v` and no comparison sequence uses `ballMassRatio`. -/
@[simp] theorem evalQuantifiers_nil_some_some_none (r : ℕ → ℝ) (v : X) :
    evalQuantifiers μ u (some r) uSeq? (some v) none [] ↔
      1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq?.getD (fun _ ↦ u) n) v (r n)) atTop := by
  rw [evalQuantifiers]

/-- Evaluating `[]` with a comparison sequence `vSeq` uses `ballMassRatio` against `vSeq`. -/
@[simp] theorem evalQuantifiers_nil_some_some (r : ℕ → ℝ) (vSeq : ℕ → X) :
    evalQuantifiers μ u (some r) uSeq? v? (some vSeq) [] ↔
      1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq?.getD (fun _ ↦ u) n) (vSeq n) (r n))
        atTop := by rw [evalQuantifiers]

/-- Evaluation step for `∀ ns`. -/
@[simp] theorem evalQuantifiers_cons_forall_ns :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.forall_, .ns⟩ :: rest) ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → evalQuantifiers μ u (some r) uSeq? v? vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∃ ns`. -/
@[simp] theorem evalQuantifiers_cons_exists_ns :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.exists_, .ns⟩ :: rest) ↔
      ∃ r : ℕ → ℝ, IsNullSeq r ∧ evalQuantifiers μ u (some r) uSeq? v? vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∀ as`. -/
@[simp] theorem evalQuantifiers_cons_forall_as :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.forall_, .as⟩ :: rest) ↔
      ∀ uSeq : ℕ → X, IsApproxSeq u uSeq → evalQuantifiers μ u r? (some uSeq) v? vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∃ as`. -/
@[simp] theorem evalQuantifiers_cons_exists_as :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.exists_, .as⟩ :: rest) ↔
      ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧ evalQuantifiers μ u r? (some uSeq) v? vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∀ cp`. -/
@[simp] theorem evalQuantifiers_cons_forall_cp :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.forall_, .cp⟩ :: rest) ↔
      ∀ v : X, v ≠ u → evalQuantifiers μ u r? uSeq? (some v) vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∃ cp`. -/
@[simp] theorem evalQuantifiers_cons_exists_cp :
    evalQuantifiers μ u r? uSeq? v? vSeq? (⟨.exists_, .cp⟩ :: rest) ↔
      ∃ v : X, v ≠ u ∧ evalQuantifiers μ u r? uSeq? (some v) vSeq? rest := by
  rw [evalQuantifiers]

/-- Evaluation step for `∀ cs` when no comparison point is bound. -/
@[simp] theorem evalQuantifiers_cons_forall_cs_none :
    evalQuantifiers μ u r? uSeq? none vSeq? (⟨.forall_, .cs⟩ :: rest) ↔ False := by
  rw [evalQuantifiers]

/-- Evaluation step for `∀ cs` when a comparison point `v` is bound. -/
@[simp] theorem evalQuantifiers_cons_forall_cs_some (v : X) :
    evalQuantifiers μ u r? uSeq? (some v) vSeq? (⟨.forall_, .cs⟩ :: rest) ↔
      ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
        evalQuantifiers μ u r? uSeq? (some v) (some vSeq) rest := by rw [evalQuantifiers]

/-- Evaluation step for `∃ cs` when no comparison point is bound. -/
@[simp] theorem evalQuantifiers_cons_exists_cs_none :
    evalQuantifiers μ u r? uSeq? none vSeq? (⟨.exists_, .cs⟩ :: rest) ↔ False := by
  rw [evalQuantifiers]

/-- Evaluation step for `∃ cs` when a comparison point `v` is bound. -/
@[simp] theorem evalQuantifiers_cons_exists_cs_some (v : X) :
    evalQuantifiers μ u r? uSeq? (some v) vSeq? (⟨.exists_, .cs⟩ :: rest) ↔
      ∃ vSeq : ℕ → X, IsApproxSeq v vSeq ∧
        evalQuantifiers μ u r? uSeq? (some v) (some vSeq) rest := by rw [evalQuantifiers]

end EvalSimp

/-- Structured small-ball mode predicate associated with a quantifier list `Q`. -/
def IsStructuredMode (Q : List SmallBallQuantifier) (μ : Measure X) (u : X) : Prop :=
  evalQuantifiers μ u none none none none Q

/-- Definitional unfolding of `ProbabilityTheory.IsStructuredMode`. -/
theorem isStructuredMode_def (Q : List SmallBallQuantifier) (μ : Measure X) (u : X) :
    IsStructuredMode Q μ u ↔ evalQuantifiers μ u none none none none Q := Iff.rfl

end StructuredModeSemantics

section StructuredModeMap

/-- Mode map associated with a structured quantifier list `Q`. -/
def structuredModeMap.{u} (Q : List SmallBallQuantifier) : ModeMap.{u} :=
  fun X _ _ _ _ μ _ ↦ {u : X | IsStructuredMode Q μ u}

/-- Membership characterization for `ProbabilityTheory.structuredModeMap`. -/
@[simp]
theorem mem_structuredModeMap_iff.{u} (Q : List SmallBallQuantifier)
    (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ structuredModeMap.{u} Q X μ ↔ IsStructuredMode Q μ u := by rw [structuredModeMap]; rfl

end StructuredModeMap

section LetterNotation

/-- Five modifier letters in the letter (`S`-mode) notation: `a` (`∀ cs`), `g` (`∃ as`),
`p` (`∃ ns`), `s` (strong), and `w` (`∀ cp`). -/
inductive SmallBallLetter | a | g | p | s | w deriving DecidableEq, Repr

/-- Grammatical well-formedness of a letter list `L` in `S`-mode notation: letters are distinct,
exactly one of `s` and `w` occurs, `w` precedes `a` whenever `a` occurs, and `s` appears last
whenever `s` occurs. -/
def IsWellFormedLetterList (L : List SmallBallLetter) : Prop :=
  L.Nodup ∧ (.s ∈ L ↔ .w ∉ L) ∧
    (.a ∈ L → ∃ (j k : ℕ) (hj : j < L.length) (hk : k < L.length),
      j < k ∧ L[j]'hj = .w ∧ L[k]'hk = .a) ∧
    (.s ∈ L → L.getLast? = some .s)

/-- Definitional unfolding of `ProbabilityTheory.IsWellFormedLetterList`. -/
theorem isWellFormedLetterList_def (L : List SmallBallLetter) :
    IsWellFormedLetterList L ↔
      L.Nodup ∧ (.s ∈ L ↔ .w ∉ L) ∧
        (.a ∈ L → ∃ (j k : ℕ) (hj : j < L.length) (hk : k < L.length),
          j < k ∧ L[j]'hj = .w ∧ L[k]'hk = .a) ∧
        (.s ∈ L → L.getLast? = some .s) := Iff.rfl

/-- Translation from letter (`S`-mode) notation to a structured quantifier list. -/
def letterListToQuantifiers (L : List SmallBallLetter) : List SmallBallQuantifier :=
  let body := L.flatMap fun
    | .a => [qForallCs] | .g => [qExistsAs] | .p => [qExistsNs] | .s => [] | .w => [qForallCp]
  if .p ∈ L then body else qForallNs :: body

/-- Definitional unfolding of `ProbabilityTheory.letterListToQuantifiers`. -/
theorem letterListToQuantifiers_def (L : List SmallBallLetter) :
    letterListToQuantifiers L =
      let body := L.flatMap fun
        | .a => [qForallCs] | .g => [qExistsAs] | .p => [qExistsNs] | .s => [] | .w => [qForallCp]
      if .p ∈ L then body else qForallNs :: body := by rw [letterListToQuantifiers]; rfl

private def letterToVars : SmallBallLetter → List SmallBallVar
  | .a => [.cs] | .g => [.as] | .p => [.ns] | .s => [] | .w => [.cp]

private lemma nodup_flatMap_letterToVars {L : List SmallBallLetter} (hL : L.Nodup) :
    (L.flatMap letterToVars).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun c _ ↦ by cases c <;> simp [letterToVars], hL.imp fun {c₁ c₂} hne ↦ ?_⟩
  cases c₁ <;> cases c₂ <;> simp_all [letterToVars, List.Disjoint]

private lemma mem_flatMap_letterToVars_ns (L : List SmallBallLetter) :
    SmallBallVar.ns ∈ L.flatMap letterToVars ↔ SmallBallLetter.p ∈ L := by
  simp only [List.mem_flatMap]
  exact ⟨fun ⟨c, hc, hns⟩ ↦ by cases c <;> simp [letterToVars] at hns; exact hc,
    fun hp ↦ ⟨.p, hp, by simp [letterToVars]⟩⟩

private lemma list_split_two {α : Type*} :
    ∀ {L : List α} {j k : ℕ} (hj : j < L.length) (hk : k < L.length), j < k →
      ∃ L₁ L₂ L₃ : List α, L = L₁ ++ L[j]'hj :: (L₂ ++ L[k]'hk :: L₃)
  | [], _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | x :: xs, 0, k + 1, _, hk, _ =>
    ⟨[], xs.take k, xs.drop (k + 1), by
      have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ, List.cons.injEq,
        true_and]
      rw [← List.singleton_append, ← List.append_assoc, List.take_append_getElem,
        List.take_append_drop]⟩
  | x :: xs, j + 1, k + 1, hj, hk, hjk => by
    obtain ⟨L₁, L₂, L₃, h⟩ := list_split_two (L := xs) (Nat.lt_of_succ_lt_succ hj)
      (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hjk)
    exact ⟨x :: L₁, L₂, L₃, by simpa using congrArg (x :: ·) h⟩

/-- Every grammatically well-formed letter list translates to a well-formed quantifier list. -/
theorem isWellFormedQuantifierList_letterListToQuantifiers {L : List SmallBallLetter}
    (hL : IsWellFormedLetterList L) : IsWellFormedQuantifierList (letterListToQuantifiers L) := by
  let f : SmallBallLetter → List SmallBallQuantifier := fun
    | .a => [qForallCs] | .g => [qExistsAs] | .p => [qExistsNs] | .s => [] | .w => [qForallCp]
  have hQ_eq : letterListToQuantifiers L =
      if .p ∈ L then L.flatMap f else qForallNs :: L.flatMap f := letterListToQuantifiers_def L
  have hmap_body : (L.flatMap f).map (·.var) = L.flatMap letterToVars := by
    rw [List.map_flatMap]; congr 1; funext c; cases c <;> rfl
  have hnd_body : ((L.flatMap f).map (·.var)).Nodup :=
    hmap_body ▸ nodup_flatMap_letterToVars hL.1
  have hns_Q : SmallBallVar.ns ∈ (letterListToQuantifiers L).map (·.var) := by
    rw [hQ_eq]; split_ifs with hp
    · exact hmap_body ▸ (mem_flatMap_letterToVars_ns L).mpr hp
    · simp
  have hnd_Q : ((letterListToQuantifiers L).map (·.var)).Nodup := by
    rw [hQ_eq]; split_ifs with hp
    · exact hnd_body
    · exact List.nodup_cons.mpr ⟨by rwa [hmap_body, mem_flatMap_letterToVars_ns], hnd_body⟩
  refine ⟨hns_Q, hnd_Q, fun k hk hcs ↦ ?_⟩
  have hcs_mem : SmallBallVar.cs ∈ (L.flatMap f).map (·.var) := by
    have hmem : SmallBallVar.cs ∈ (letterListToQuantifiers L).map (·.var) :=
      hcs ▸ List.mem_map_of_mem (List.getElem_mem hk)
    rw [hQ_eq] at hmem; split_ifs at hmem with hp
    · exact hmem
    · exact (List.mem_cons.mp hmem).resolve_left (by decide)
  have ha_mem : SmallBallLetter.a ∈ L := by
    rw [hmap_body, List.mem_flatMap] at hcs_mem
    rcases hcs_mem with ⟨c, hc, hcs'⟩; cases c <;> simp [letterToVars] at hcs'; exact hc
  obtain ⟨j₀, k₀, hj₀, hk₀, hjk₀, hw₀, ha₀⟩ := hL.2.2.1 ha_mem
  obtain ⟨L₁, L₂, L₃, hLsplit⟩ := list_split_two hj₀ hk₀ hjk₀
  rw [hw₀, ha₀] at hLsplit
  have hbody_split : L.flatMap f =
      L₁.flatMap f ++ qForallCp :: (L₂.flatMap f ++ qForallCs :: L₃.flatMap f) := by
    conv_lhs => rw [hLsplit]; simp [List.flatMap_append, f]
  have hQ_split : ∃ pre mid suf : List SmallBallQuantifier,
      letterListToQuantifiers L = pre ++ qForallCp :: (mid ++ qForallCs :: suf) := by
    rw [hQ_eq, hbody_split]; split_ifs
    · exact ⟨L₁.flatMap f, L₂.flatMap f, L₃.flatMap f, rfl⟩
    · exact ⟨qForallNs :: L₁.flatMap f, L₂.flatMap f, L₃.flatMap f, rfl⟩
  obtain ⟨pre, mid, suf, hQeq⟩ := hQ_split
  set j := pre.length; set k₁ := pre.length + 1 + mid.length
  have hk₁ : k₁ < (letterListToQuantifiers L).length := by rw [hQeq]; simp [k₁]; omega
  have hj_lt : j < k₁ := by omega
  have hget_j : (letterListToQuantifiers L)[j]'(Nat.lt_trans hj_lt hk₁) = qForallCp := by
    simp [hQeq, j]
  have hget_k₁ : (letterListToQuantifiers L)[k₁]'hk₁ = qForallCs := by
    have hQeq' : letterListToQuantifiers L = (pre ++ qForallCp :: mid) ++ qForallCs :: suf := by
      simp [hQeq]
    simp [hQeq', show k₁ = (pre ++ qForallCp :: mid).length by simp [k₁]; omega]
  have hkeq : k = k₁ := by
    have hnd_idx := (List.nodup_iff_injective_getElem (l := (letterListToQuantifiers L).map
      (·.var))).mp hnd_Q
    have h1 : (fun i : Fin ((letterListToQuantifiers L).map (·.var)).length ↦
        ((letterListToQuantifiers L).map (·.var))[i.val]'i.isLt) ⟨k, by simpa using hk⟩ =
      (fun i : Fin ((letterListToQuantifiers L).map (·.var)).length ↦
        ((letterListToQuantifiers L).map (·.var))[i.val]'i.isLt) ⟨k₁, by simpa using hk₁⟩ := by
      simp [hcs, hget_k₁]
    exact congrArg Fin.val (hnd_idx h1)
  exact ⟨j, hkeq ▸ hj_lt, by simp [hget_j]⟩

/-- Mode map associated with a letter list `L` in `S`-mode notation. -/
def letterModeMap.{u} (L : List SmallBallLetter) : ModeMap.{u} :=
  structuredModeMap.{u} (letterListToQuantifiers L)

/-- Membership characterization for `ProbabilityTheory.letterModeMap`. -/
@[simp]
theorem mem_letterModeMap_iff.{u} (L : List SmallBallLetter)
    (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ letterModeMap.{u} L X μ ↔ IsStructuredMode (letterListToQuantifiers L) μ u := by
  rw [letterModeMap, mem_structuredModeMap_iff]

end LetterNotation

section CanonicalMeaningfulModes

/-- A point `u` is an exotic mode of `μ` if for every `v ≠ u` and `vSeq → v`, there exists
`uSeq → u` with `liminf_{n → ∞} μ(B_{rₙ}(uSeq n)) / μ(B_{rₙ}(vSeq n)) ≥ 1` for every positive
null sequence `(rₙ)`. -/
def IsExoticMode {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (u : X) : Prop :=
  ∀ v : X, v ≠ u → ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
    ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧ ∀ r : ℕ → ℝ, IsNullSeq r →
      1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) (vSeq n) (r n)) atTop

/-- Definitional unfolding of `ProbabilityTheory.IsExoticMode`. -/
theorem isExoticMode_def {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (u : X) :
    IsExoticMode μ u ↔
      ∀ v : X, v ≠ u → ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
        ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧ ∀ r : ℕ → ℝ, IsNullSeq r →
          1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) (vSeq n) (r n)) atTop := Iff.rfl

/-- The ten canonical equivalence classes of meaningful structured small-ball mode definitions. -/
inductive MeaningfulSmallBallMode | s | gs | ps | pgs | e | w | pw | wp | gwap | wgap
  deriving DecidableEq, Repr

/-- Canonical quantifier list representing each of the ten meaningful small-ball mode types. -/
def MeaningfulSmallBallMode.toQuantifiers : MeaningfulSmallBallMode → List SmallBallQuantifier
  | .s => [qForallNs] | .gs => [qForallNs, qExistsAs] | .ps => [qExistsNs]
  | .pgs => [qExistsNs, qExistsAs] | .e => [qForallCp, qForallCs, qExistsAs, qForallNs]
  | .w => [qForallNs, qForallCp] | .pw => [qExistsNs, qForallCp] | .wp => [qForallCp, qExistsNs]
  | .gwap => [qExistsAs, qForallCp, qForallCs, qExistsNs]
  | .wgap => [qForallCp, qExistsAs, qForallCs, qExistsNs]

/-- Quantifier list for strong modes (`s`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_s :
    MeaningfulSmallBallMode.s.toQuantifiers = [qForallNs] := by rw [toQuantifiers]

/-- Quantifier list for generalized strong modes (`gs`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_gs :
    MeaningfulSmallBallMode.gs.toQuantifiers = [qForallNs, qExistsAs] := by rw [toQuantifiers]

/-- Quantifier list for partial strong modes (`ps`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_ps :
    MeaningfulSmallBallMode.ps.toQuantifiers = [qExistsNs] := by rw [toQuantifiers]

/-- Quantifier list for partial generalized strong modes (`pgs`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_pgs :
    MeaningfulSmallBallMode.pgs.toQuantifiers = [qExistsNs, qExistsAs] := by rw [toQuantifiers]

/-- Quantifier list for exotic modes (`e`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_e :
    MeaningfulSmallBallMode.e.toQuantifiers = [qForallCp, qForallCs, qExistsAs, qForallNs] := by
  rw [toQuantifiers]

/-- Quantifier list for weak modes (`w`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_w :
    MeaningfulSmallBallMode.w.toQuantifiers = [qForallNs, qForallCp] := by rw [toQuantifiers]

/-- Quantifier list for partial weak modes (`pw`). -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_pw :
    MeaningfulSmallBallMode.pw.toQuantifiers = [qExistsNs, qForallCp] := by rw [toQuantifiers]

/-- Quantifier list for `wp` modes. -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_wp :
    MeaningfulSmallBallMode.wp.toQuantifiers = [qForallCp, qExistsNs] := by rw [toQuantifiers]

/-- Quantifier list for `gwap` modes. -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_gwap :
    MeaningfulSmallBallMode.gwap.toQuantifiers =
      [qExistsAs, qForallCp, qForallCs, qExistsNs] := by rw [toQuantifiers]

/-- Quantifier list for `wgap` modes. -/
@[simp] theorem MeaningfulSmallBallMode.toQuantifiers_wgap :
    MeaningfulSmallBallMode.wgap.toQuantifiers =
      [qForallCp, qExistsAs, qForallCs, qExistsNs] := by rw [toQuantifiers]

/-- Each canonical meaningful mode type has a grammatically well-formed quantifier list. -/
theorem MeaningfulSmallBallMode.isWellFormedQuantifierList (m : MeaningfulSmallBallMode) :
    IsWellFormedQuantifierList m.toQuantifiers := by cases m <;> decide

/-- Mode map associated with a canonical meaningful small-ball mode type. -/
def MeaningfulSmallBallMode.toModeMap.{u} (m : MeaningfulSmallBallMode) : ModeMap.{u} :=
  structuredModeMap.{u} m.toQuantifiers

/-- Definitional unfolding of `ProbabilityTheory.MeaningfulSmallBallMode.toModeMap`. -/
theorem MeaningfulSmallBallMode.toModeMap_def.{u} (m : MeaningfulSmallBallMode) :
    m.toModeMap.{u} = structuredModeMap.{u} m.toQuantifiers := by rw [toModeMap]

/-- Membership characterization for `ProbabilityTheory.MeaningfulSmallBallMode.toModeMap`. -/
@[simp]
theorem MeaningfulSmallBallMode.mem_toModeMap_iff.{u} (m : MeaningfulSmallBallMode)
    (X : Type u) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (u : X) :
    u ∈ m.toModeMap.{u} X μ ↔ IsStructuredMode m.toQuantifiers μ u := by
  rw [toModeMap_def, mem_structuredModeMap_iff]

section CanonicalIffs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (u : X)

/-- Exact characterization of the canonical `s` structured mode as `IsStrongMode`. -/
theorem isStructuredMode_s_iff :
    IsStructuredMode MeaningfulSmallBallMode.s.toQuantifiers μ u ↔ IsStrongMode μ u := by
  simp [isStructuredMode_def, isStrongMode_def]

/-- Exact characterization of the canonical `gs` structured mode as `IsGenStrongMode`. -/
theorem isStructuredMode_gs_iff :
    IsStructuredMode MeaningfulSmallBallMode.gs.toQuantifiers μ u ↔ IsGenStrongMode μ u := by
  simp [isStructuredMode_def, isGenStrongMode_def]

/-- Exact quantifier characterization of the canonical `ps` structured mode. -/
theorem isStructuredMode_ps_iff :
    IsStructuredMode MeaningfulSmallBallMode.ps.toQuantifiers μ u ↔
      ∃ r : ℕ → ℝ, IsNullSeq r ∧
        1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ u (r n)) atTop := by
  simp [isStructuredMode_def]

/-- Exact quantifier characterization of the canonical `pgs` structured mode. -/
theorem isStructuredMode_pgs_iff :
    IsStructuredMode MeaningfulSmallBallMode.pgs.toQuantifiers μ u ↔
      ∃ r : ℕ → ℝ, IsNullSeq r ∧ ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧
        1 ≤ Filter.liminf (fun n ↦ supBallMassRatio μ (uSeq n) (r n)) atTop := by
  simp [isStructuredMode_def]

/-- Exact characterization of the canonical `e` structured mode as `IsExoticMode`. -/
theorem isStructuredMode_e_iff :
    IsStructuredMode MeaningfulSmallBallMode.e.toQuantifiers μ u ↔ IsExoticMode μ u := by
  simp [isStructuredMode_def, isExoticMode_def]

/-- Exact characterization of the canonical `w` structured mode as `IsWeakMode`. -/
theorem isStructuredMode_w_iff :
    IsStructuredMode MeaningfulSmallBallMode.w.toQuantifiers μ u ↔ IsWeakMode μ u := by
  simp [isStructuredMode_def, isWeakMode_def]

/-- Exact quantifier characterization of the canonical `pw` structured mode. -/
theorem isStructuredMode_pw_iff :
    IsStructuredMode MeaningfulSmallBallMode.pw.toQuantifiers μ u ↔
      ∃ r : ℕ → ℝ, IsNullSeq r ∧ ∀ v : X, v ≠ u →
        1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u v (r n)) atTop := by
  simp [isStructuredMode_def]

/-- Exact quantifier characterization of the canonical `wp` structured mode. -/
theorem isStructuredMode_wp_iff :
    IsStructuredMode MeaningfulSmallBallMode.wp.toQuantifiers μ u ↔
      ∀ v : X, v ≠ u → ∃ r : ℕ → ℝ, IsNullSeq r ∧
        1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u v (r n)) atTop := by
  simp [isStructuredMode_def]

/-- Exact quantifier characterization of the canonical `gwap` structured mode. -/
theorem isStructuredMode_gwap_iff :
    IsStructuredMode MeaningfulSmallBallMode.gwap.toQuantifiers μ u ↔
      ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧
        ∀ v : X, v ≠ u → ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
          ∃ r : ℕ → ℝ, IsNullSeq r ∧
            1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) (vSeq n) (r n)) atTop := by
  simp [isStructuredMode_def]

/-- Exact quantifier characterization of the canonical `wgap` structured mode. -/
theorem isStructuredMode_wgap_iff :
    IsStructuredMode MeaningfulSmallBallMode.wgap.toQuantifiers μ u ↔
      ∀ v : X, v ≠ u → ∃ uSeq : ℕ → X, IsApproxSeq u uSeq ∧
        ∀ vSeq : ℕ → X, IsApproxSeq v vSeq →
          ∃ r : ℕ → ℝ, IsNullSeq r ∧
            1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ (uSeq n) (vSeq n) (r n)) atTop := by
  simp [isStructuredMode_def]

end CanonicalIffs

/-- The classical strong mode map coincides with the `s` canonical mode map. -/
theorem strongModeMap_eq_toModeMap_s.{u} :
    strongModeMap.{u} = MeaningfulSmallBallMode.s.toModeMap.{u} := by
  funext X _ _ _ _ μ _; ext u
  rw [mem_strongModeMap_iff, MeaningfulSmallBallMode.mem_toModeMap_iff, isStructuredMode_s_iff]

/-- The classical generalized strong mode map coincides with the `gs` canonical mode map. -/
theorem genStrongModeMap_eq_toModeMap_gs.{u} :
    genStrongModeMap.{u} = MeaningfulSmallBallMode.gs.toModeMap.{u} := by
  funext X _ _ _ _ μ _; ext u
  rw [mem_genStrongModeMap_iff, MeaningfulSmallBallMode.mem_toModeMap_iff, isStructuredMode_gs_iff]

/-- The classical weak mode map coincides with the `w` canonical mode map. -/
theorem weakModeMap_eq_toModeMap_w.{u} :
    weakModeMap.{u} = MeaningfulSmallBallMode.w.toModeMap.{u} := by
  funext X _ _ _ _ μ _; ext u
  rw [mem_weakModeMap_iff, MeaningfulSmallBallMode.mem_toModeMap_iff, isStructuredMode_w_iff]

end CanonicalMeaningfulModes

end

end ProbabilityTheory
