module

public import Mathlib.Computability.PartrecCode
public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Computability.Halting

/-!
# Plain and Prefix-Free Machines, Effective Enumeration, and Stage Composition

This module develops the partial-recursive machine model underlying plain ($C$) and prefix-free
($K$) Kolmogorov complexity on binary strings `List Bool`, effective enumerations of all plain and
prefix-free machines via Kleene partial-recursive codes `Nat.Partrec.Code` and stage-conflict
trimming, and primitive-recursive stage compositions of prefix-free and plain machines.

Given a conditional partial function `M : List Bool → List Bool →. List Bool`, `IsPlainMachine M`
states that `M` is partial recursive (`Partrec₂ M`), and `IsPrefixFreeMachine M` requires in
addition that for every auxiliary input `y : List Bool`, the halting domain `{p | (M p y).Dom}` is
prefix-free (`InformationTheory.IsPrefixFree`). Evaluating a Kleene code `c : Nat.Partrec.Code` on
`Encodable.encode (p, y)` and decoding the output in `List Bool` (defaulting to `[]`) yields the
effective enumeration `evalPlainCode` of all plain machines. Unpairing a stage `s : ℕ` into a step
budget `s.unpair.1` and candidate program `stageProg s`, trimming out stages whose candidate
program conflicts under `List.IsPrefix` with an earlier halting stage (`StageConflicts`), and
minimizing via `Nat.rfindOpt` (`evalPrefixStage`, `evalPrefixCode`) produces an effective
enumeration of all prefix-free machines that agrees with `evalPlainCode` whenever the plain halting
domain is already prefix-free.

Finally, pairing stage numbers across two Kleene codes yields two canonical prefix-free machine
compositions: sequential composition `seqPrefixMachine c₁ c₂ f` of two prefix-free codes via a
primitive-recursive binary combiner `f`, and length-delimited composition
`prefixLenPlainMachine c₁ c₂`, which uses a prefix-free code `c₁` on a prefix `q` of `w` to specify
the exact length of the remaining suffix program `r` fed to a plain code `c₂`.

## Main declarations

- `List.primrecRel_isPrefix`: primitive recursiveness of `List.IsPrefix` (`· <+: ·`) over any
  `Primcodable` alphabet.
- `Computability.IsPlainMachine`, `Computability.IsPrefixFreeMachine`: plain and prefix-free
  conditional partial-recursive machines on `List Bool`, with existence and separation witnesses.
- `Computability.evalPlainCode`, `Computability.stageProg`, `Computability.evalPlainStep`,
  `Computability.StageConflicts`, `Computability.evalPrefixStage`, `Computability.evalPrefixCode`:
  effective Kleene-code evaluation of plain machines and conflict-trimmed stage enumeration of
  prefix-free machines.
- `Computability.seqPrefixCombine`, `Computability.seqPrefixStage`,
  `Computability.seqPrefixMachine`, `Computability.isPrefixFreeMachine_seqPrefixMachine`:
  sequential composition of two prefix-free codes via a binary combiner.
- `Computability.prefixLenPlainCombine`, `Computability.prefixLenPlainStage`,
  `Computability.prefixLenPlainMachine`, `Computability.isPrefixFreeMachine_prefixLenPlainMachine`:
  length-delimited composition of a prefix-free length code with a plain code.
-/

@[expose] public section

namespace List

/-- The prefix relation `List.IsPrefix` (`· <+: ·`) on lists over a primitive-recursively codable
alphabet is primitive recursive. -/
theorem primrecRel_isPrefix {α : Type*} [Primcodable α] :
    PrimrecRel ((· <+: ·) : List α → List α → Prop) := by
  have h : PrimrecRel (fun p q : List α ↦ p = q.take p.length) :=
    Primrec.eq.comp Primrec.fst
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun _ _ ↦ List.prefix_iff_eq_take.symm

end List

namespace Computability

open Encodable Denumerable Computable InformationTheory

section MachinesAndEnumeration

private lemma primrec_replicate_false : Primrec (fun n : ℕ ↦ List.replicate n false) := by
  refine (Primrec.nat_rec₁ []
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- A conditional binary partial function `M : List Bool → List Bool →. List Bool` is a plain
machine if it is partial recursive (`Partrec₂ M`). -/
def IsPlainMachine (M : List Bool → List Bool →. List Bool) : Prop :=
  Partrec₂ M

/-- Definitional equality unfolding `Computability.IsPlainMachine` as `Partrec₂`. -/
lemma isPlainMachine_def (M : List Bool → List Bool →. List Bool) :
    IsPlainMachine M = Partrec₂ M :=
  rfl

/-- Characterization of `Computability.IsPlainMachine` as `Partrec₂`. -/
@[simp, grind =]
lemma isPlainMachine_iff {M : List Bool → List Bool →. List Bool} :
    IsPlainMachine M ↔ Partrec₂ M :=
  Iff.rfl

/-- The first projection `(p, y) ↦ Part.some p` is a plain machine. -/
lemma isPlainMachine_fst : IsPlainMachine (fun p _ ↦ Part.some p) :=
  Computable.fst.partrec

/-- There exists a plain machine on binary strings. -/
theorem exists_isPlainMachine : ∃ M : List Bool → List Bool →. List Bool, IsPlainMachine M :=
  ⟨fun p _ ↦ Part.some p, isPlainMachine_fst⟩

/-- Not every conditional partial function on binary strings is a plain machine. -/
theorem exists_not_isPlainMachine :
    ∃ M : List Bool → List Bool →. List Bool, ¬ IsPlainMachine M := by
  classical
  let P (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom
  let M (p : List Bool) : List Bool → Part (List Bool) :=
    fun _ ↦ Part.some [decide (P (ofNat Nat.Partrec.Code p.length))]
  refine ⟨M, fun hM ↦ ComputablePred.halting_problem 0 ?_⟩
  have h1 : Partrec (fun c : Nat.Partrec.Code ↦ M (List.replicate (encode c) false) []) :=
    Partrec₂.comp hM (primrec_replicate_false.to_comp.comp Computable.encode) (Computable.const [])
  have h2 : Computable (fun c : Nat.Partrec.Code ↦ [decide (P c)]) :=
    h1.of_eq_tot fun c ↦ by simp [M]
  exact ⟨inferInstance, (Primrec.list_headI.to_comp.comp h2).of_eq fun _ ↦ rfl⟩

/-- A conditional binary partial function `M` is a prefix-free machine if it is a plain machine and
for every auxiliary input `y`, its halting domain `{p | (M p y).Dom}` is prefix-free. -/
def IsPrefixFreeMachine (M : List Bool → List Bool →. List Bool) : Prop :=
  IsPlainMachine M ∧ ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom}

/-- Definitional equality unfolding `Computability.IsPrefixFreeMachine`. -/
lemma isPrefixFreeMachine_def (M : List Bool → List Bool →. List Bool) :
    IsPrefixFreeMachine M =
      (IsPlainMachine M ∧ ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom}) :=
  rfl

/-- Characterization of `Computability.IsPrefixFreeMachine` by partial recursiveness and pointwise
prefix-freeness of halting domains. -/
@[simp, grind =]
lemma isPrefixFreeMachine_iff {M : List Bool → List Bool →. List Bool} :
    IsPrefixFreeMachine M ↔
      IsPlainMachine M ∧ ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom} :=
  Iff.rfl

/-- Every prefix-free machine is a plain machine. -/
lemma IsPrefixFreeMachine.isPlainMachine {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) : IsPlainMachine M :=
  hM.1

/-- For every prefix-free machine `M` and auxiliary input `y`, the halting domain
`{p | (M p y).Dom}` is prefix-free. -/
lemma IsPrefixFreeMachine.isPrefixFree_dom {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) (y : List Bool) :
    IsPrefixFree {p : List Bool | (M p y).Dom} :=
  hM.2 y

/-- There exists a prefix-free machine whose halting domain is nonempty. -/
lemma exists_isPrefixFreeMachine_dom :
    ∃ M : List Bool → List Bool →. List Bool,
      IsPrefixFreeMachine M ∧ ∃ p y : List Bool, (M p y).Dom := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some ([] : List Bool) else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.const (some [])) (Primrec.const none)
  refine ⟨fun p _ ↦ Part.ofOption (if p = [] then some [] else none),
    ⟨hprim.to_comp.ofOption, fun y p₁ hp₁ p₂ hp₂ _ ↦ ?_⟩, [], [], by simp⟩
  simp only [Set.mem_ofPred_eq, Part.ofOption_dom] at hp₁ hp₂
  split_ifs at hp₁ with h₁ <;> split_ifs at hp₂ with h₂ <;> simp_all

/-- There exists a prefix-free machine whose halting domain is nontrivial on some auxiliary input
`y`. -/
theorem exists_isPrefixFreeMachine_nontrivial_dom :
    ∃ M : List Bool → List Bool →. List Bool,
      IsPrefixFreeMachine M ∧ ∃ y : List Bool, {p : List Bool | (M p y).Dom}.Nontrivial := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [false] ∨ py.1 = [true] then some py.1 else none) :=
    Primrec.ite
      ((Primrec.eq.comp Primrec.fst (Primrec.const [false])).or
        (Primrec.eq.comp Primrec.fst (Primrec.const [true])))
      (Primrec.option_some.comp Primrec.fst) (Primrec.const none)
  refine ⟨fun p _ ↦ Part.ofOption (if p = [false] ∨ p = [true] then some p else none),
    ⟨hprim.to_comp.ofOption, fun _ p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩,
    [], [false], by simp, [true], by simp, by decide⟩
  simp only [Set.mem_ofPred_eq, Part.ofOption_dom] at hp₁ hp₂
  split_ifs at hp₁ with h₁ <;> split_ifs at hp₂ with h₂
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | rfl | simp at hpref
  · simp at hp₂
  · simp at hp₁
  · simp at hp₁

/-- There exists a prefix-free machine on binary strings. -/
theorem exists_isPrefixFreeMachine :
    ∃ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M :=
  let ⟨M, hM, _⟩ := exists_isPrefixFreeMachine_dom; ⟨M, hM⟩

/-- There exists a plain machine that is not a prefix-free machine. -/
theorem exists_not_isPrefixFreeMachine :
    ∃ M : List Bool → List Bool →. List Bool, IsPlainMachine M ∧ ¬ IsPrefixFreeMachine M := by
  refine ⟨fun p _ ↦ Part.some p, isPlainMachine_fst, fun ⟨_, hpf⟩ ↦ ?_⟩
  have h1 : ([] : List Bool) = [false] := hpf [] [] (by simp) [false] (by simp) List.nil_prefix
  revert h1; decide

/-- Evaluation of a Kleene code `c : Nat.Partrec.Code` as a conditional plain machine on binary
strings, running `c` on `encode (p, y)` and decoding any halting output as `List Bool` with default
`[]`. -/
def evalPlainCode (c : Nat.Partrec.Code) (p y : List Bool) : Part (List Bool) :=
  (c.eval (encode (p, y))).map fun n ↦ (decode (α := List Bool) n).getD []

/-- Definitional equality unfolding `Computability.evalPlainCode`. -/
lemma evalPlainCode_def (c : Nat.Partrec.Code) (p y : List Bool) :
    evalPlainCode c p y =
      (c.eval (encode (p, y))).map fun n ↦ (decode (α := List Bool) n).getD [] :=
  rfl

/-- Membership characterization for `Computability.evalPlainCode`. -/
@[simp, grind =]
lemma mem_evalPlainCode_iff {c : Nat.Partrec.Code} {p y x : List Bool} :
    x ∈ evalPlainCode c p y ↔
      ∃ n ∈ c.eval (encode (p, y)), (decode (α := List Bool) n).getD [] = x := by
  simp [evalPlainCode]

/-- The universal plain code evaluator `Computability.evalPlainCode` is partial recursive jointly in
`(c, p, y)`. -/
lemma partrec_evalPlainCode :
    Partrec (fun a : Nat.Partrec.Code × List Bool × List Bool ↦
      evalPlainCode a.1 a.2.1 a.2.2) :=
  Partrec.map (Nat.Partrec.Code.eval_part.comp fst (Computable.encode.comp snd))
    (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.snd)).to_comp.to₂

/-- For every Kleene code `c`, `evalPlainCode c` is a plain machine. -/
theorem isPlainMachine_evalPlainCode (c : Nat.Partrec.Code) :
    IsPlainMachine (evalPlainCode c) :=
  partrec_evalPlainCode.comp ((Computable.const c).pair Computable.id)

/-- Every plain machine equals `evalPlainCode c` for some Kleene code `c : Nat.Partrec.Code`. -/
lemma exists_evalPlainCode_eq {M : List Bool → List Bool →. List Bool} (hM : IsPlainMachine M) :
    ∃ c : Nat.Partrec.Code, evalPlainCode c = M := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hM
  refine ⟨c, funext fun p ↦ funext fun y ↦ ?_⟩
  have hc' := congr_fun hc (encode (p, y))
  simp only [evalPlainCode, hc', encodek, Part.coe_some, Part.bind_some, Part.map_map]
  ext x; simp

/-- Candidate binary program decoded from the second Cantor-unpaired component `s.unpair.2` of a
stage number `s : ℕ`, defaulting to `[]` when decoding yields `none`. -/
def stageProg (s : ℕ) : List Bool :=
  (decode (α := List Bool) s.unpair.2).getD []

/-- Definitional equality unfolding `Computability.stageProg`. -/
lemma stageProg_def (s : ℕ) :
    stageProg s = (decode (α := List Bool) s.unpair.2).getD [] :=
  rfl

/-- Extracting `stageProg` from a Cantor pair `Nat.pair k (encode p)` recovers `p`. -/
@[simp, grind =]
lemma stageProg_pair_encode (k : ℕ) (p : List Bool) :
    stageProg (Nat.pair k (encode p)) = p := by
  simp [stageProg]

/-- Candidate program extraction `Computability.stageProg` is primitive recursive. -/
lemma primrec_stageProg : Primrec stageProg :=
  Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))

/-- Bounded `k`-step evaluation of a Kleene code `c` on `(p, y)`, mapping
`c.evaln k (encode (p, y))` through `decode (α := List Bool)` with default `[]`. -/
def evalPlainStep (c : Nat.Partrec.Code) (p y : List Bool) (k : ℕ) : Option (List Bool) :=
  (c.evaln k (encode (p, y))).map fun n ↦ (decode (α := List Bool) n).getD []

/-- Definitional equality unfolding `Computability.evalPlainStep`. -/
lemma evalPlainStep_def (c : Nat.Partrec.Code) (p y : List Bool) (k : ℕ) :
    evalPlainStep c p y k =
      (c.evaln k (encode (p, y))).map fun n ↦ (decode (α := List Bool) n).getD [] :=
  rfl

/-- `evalPlainStep c p y k` equals `some x` if and only if `c.evaln k (encode (p, y))` outputs
some `n` decoding to `x` (with default `[]`). -/
@[simp, grind =]
lemma evalPlainStep_eq_some_iff {c : Nat.Partrec.Code} {p y x : List Bool} {k : ℕ} :
    evalPlainStep c p y k = some x ↔
      ∃ n ∈ c.evaln k (encode (p, y)), (decode (α := List Bool) n).getD [] = x := by
  simp [evalPlainStep]

/-- Membership characterization for `Computability.evalPlainStep`. -/
@[grind =]
lemma mem_evalPlainStep_iff {c : Nat.Partrec.Code} {p y x : List Bool} {k : ℕ} :
    x ∈ evalPlainStep c p y k ↔
      ∃ n ∈ c.evaln k (encode (p, y)), (decode (α := List Bool) n).getD [] = x := by
  simp only [Option.mem_def, evalPlainStep_eq_some_iff]

/-- The bounded-step plain evaluator `Computability.evalPlainStep` is primitive recursive jointly in
`((c, p, y), k)`. -/
lemma primrec_evalPlainStep :
    Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      evalPlainStep a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hevaln : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      a.1.1.evaln a.2 (encode (a.1.2.1, a.1.2.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_map hevaln
    (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.snd)).to₂

/-- For any fixed Kleene code `c`, `evalPlainStep c` is primitive recursive in `((p, y), k)`. -/
lemma primrec_evalPlainStep_code (c : Nat.Partrec.Code) :
    Primrec (fun pyk : (List Bool × List Bool) × ℕ ↦
      evalPlainStep c pyk.1.1 pyk.1.2 pyk.2) :=
  primrec_evalPlainStep.comp (((Primrec.const c).pair Primrec.fst).pair Primrec.snd)

/-- Soundness of `Computability.evalPlainStep`: any `k`-step output belongs to `evalPlainCode`. -/
lemma mem_evalPlainCode_of_mem_evalPlainStep {c : Nat.Partrec.Code} {p y x : List Bool} {k : ℕ}
    (h : x ∈ evalPlainStep c p y k) : x ∈ evalPlainCode c p y := by
  rcases mem_evalPlainStep_iff.mp h with ⟨n, hn, rfl⟩
  exact mem_evalPlainCode_iff.mpr ⟨n, Nat.Partrec.Code.evaln_sound hn, rfl⟩

/-- Completeness of `Computability.evalPlainStep`: every output of `evalPlainCode` appears at some
step budget `k`. -/
lemma exists_mem_evalPlainStep_of_mem_evalPlainCode {c : Nat.Partrec.Code} {p y x : List Bool}
    (h : x ∈ evalPlainCode c p y) : ∃ k, x ∈ evalPlainStep c p y k := by
  rcases mem_evalPlainCode_iff.mp h with ⟨n, hn, rfl⟩
  rcases Nat.Partrec.Code.evaln_complete.mp hn with ⟨k, hk⟩
  exact ⟨k, mem_evalPlainStep_iff.mpr ⟨n, hk, rfl⟩⟩

/-- Predicate testing whether a candidate program `p` conflicts with stage `t` on auxiliary input
`y` under Kleene code `c`: `evalPlainStep c (stageProg t) y t.unpair.1` halts, `stageProg t` is
comparable with `p` under `List.IsPrefix`, and `stageProg t ≠ p`. -/
def StageConflicts (c : Nat.Partrec.Code) (p y : List Bool) (t : ℕ) : Prop :=
  (evalPlainStep c (stageProg t) y t.unpair.1).isSome = true ∧
    (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p

/-- Definitional equality unfolding `Computability.StageConflicts`. -/
lemma stageConflicts_def (c : Nat.Partrec.Code) (p y : List Bool) (t : ℕ) :
    StageConflicts c p y t =
      ((evalPlainStep c (stageProg t) y t.unpair.1).isSome = true ∧
        (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p) :=
  rfl

/-- Logical characterization of `Computability.StageConflicts`. -/
@[simp, grind =]
lemma stageConflicts_iff {c : Nat.Partrec.Code} {p y : List Bool} {t : ℕ} :
    StageConflicts c p y t ↔
      (evalPlainStep c (stageProg t) y t.unpair.1).isSome = true ∧
        (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p :=
  Iff.rfl

/-- Decidability of the stage-conflict predicate `Computability.StageConflicts`. -/
instance instDecidableStageConflicts (c : Nat.Partrec.Code) (p y : List Bool) (t : ℕ) :
    Decidable (StageConflicts c p y t) :=
  decidable_of_iff' _ stageConflicts_iff

/-- There exist a Kleene code `c`, binary strings `p` and `y`, and a stage `t` at which
`StageConflicts c p y t` holds. -/
theorem exists_stageConflicts :
    ∃ (c : Nat.Partrec.Code) (p y : List Bool) (t : ℕ), StageConflicts c p y t := by
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq isPlainMachine_fst
  have hmem : ([] : List Bool) ∈ evalPlainCode c [] [] := by simp [hc]
  obtain ⟨k, hk⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
  refine ⟨c, [false], [], Nat.pair k (encode ([] : List Bool)), ?_⟩
  simp only [stageConflicts_iff, stageProg_pair_encode, Nat.unpair_pair, Option.isSome_iff_exists]
  exact ⟨⟨[], hk⟩, Or.inr List.nil_prefix, by decide⟩

/-- There exist a Kleene code `c`, binary strings `p` and `y`, and a stage `t` at which
`StageConflicts c p y t` does not hold. -/
theorem exists_not_stageConflicts :
    ∃ (c : Nat.Partrec.Code) (p y : List Bool) (t : ℕ), ¬ StageConflicts c p y t :=
  ⟨Nat.Partrec.Code.zero, [], [], Nat.pair 0 (encode ([] : List Bool)),
    fun h ↦ h.2.2 (stageProg_pair_encode 0 [])⟩

/-- The stage-conflict predicate `Computability.StageConflicts` is primitive recursive jointly in
`((c, p, y), t)`. -/
lemma primrecPred_stageConflicts :
    PrimrecPred (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      StageConflicts a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hp : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦ a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hprog : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦ stageProg a.2) :=
    primrec_stageProg.comp Primrec.snd
  have hstep : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      evalPlainStep a.1.1 (stageProg a.2) a.1.2.2 a.2.unpair.1) :=
    primrec_evalPlainStep.comp <|
      ((Primrec.fst.comp Primrec.fst).pair
        (hprog.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hisSome : PrimrecPred (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      (evalPlainStep a.1.1 (stageProg a.2) a.1.2.2 a.2.unpair.1).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hstep) (Primrec.const true)
  exact hisSome.and (((List.primrecRel_isPrefix.comp hp hprog).or
    (List.primrecRel_isPrefix.comp hprog hp)).and (Primrec.eq.comp hprog hp).not)

/-- Stage `s` of the conflict-trimmed prefix-free machine associated to Kleene code `c`: returns
`evalPlainStep c p y s.unpair.1` if `stageProg s = p` and no earlier stage `t < s` satisfies
`StageConflicts c p y t`, and `none` otherwise. -/
def evalPrefixStage (c : Nat.Partrec.Code) (p y : List Bool) (s : ℕ) : Option (List Bool) :=
  if stageProg s = p ∧ ∀ t < s, ¬ StageConflicts c p y t then
    evalPlainStep c p y s.unpair.1
  else
    none

/-- Definitional equality unfolding `Computability.evalPrefixStage`. -/
lemma evalPrefixStage_def (c : Nat.Partrec.Code) (p y : List Bool) (s : ℕ) :
    evalPrefixStage c p y s =
      if stageProg s = p ∧ ∀ t < s, ¬ StageConflicts c p y t then
        evalPlainStep c p y s.unpair.1
      else
        none :=
  rfl

/-- `evalPrefixStage c p y s` equals `some x` if and only if `stageProg s = p`, no earlier stage
`t < s` conflicts with `(p, y)`, and `evalPlainStep c p y s.unpair.1 = some x`. -/
@[simp, grind =]
lemma evalPrefixStage_eq_some_iff {c : Nat.Partrec.Code} {p y x : List Bool} {s : ℕ} :
    evalPrefixStage c p y s = some x ↔
      (stageProg s = p ∧ ∀ t < s, ¬ StageConflicts c p y t) ∧
        evalPlainStep c p y s.unpair.1 = some x := by
  simp [evalPrefixStage]

/-- Membership characterization for `Computability.evalPrefixStage`. -/
@[grind =]
lemma mem_evalPrefixStage_iff {c : Nat.Partrec.Code} {p y x : List Bool} {s : ℕ} :
    x ∈ evalPrefixStage c p y s ↔
      (stageProg s = p ∧ ∀ t < s, ¬ StageConflicts c p y t) ∧
        x ∈ evalPlainStep c p y s.unpair.1 := by
  simp only [Option.mem_def, evalPrefixStage_eq_some_iff]

/-- If `evalPrefixStage c p y s` outputs `x`, then `stageProg s = p`. -/
lemma stageProg_eq_of_mem_evalPrefixStage {c : Nat.Partrec.Code} {p y x : List Bool} {s : ℕ}
    (h : x ∈ evalPrefixStage c p y s) : stageProg s = p :=
  (mem_evalPrefixStage_iff.mp h).1.1

/-- The conflict-trimmed stage evaluator `Computability.evalPrefixStage` is primitive recursive
jointly in `((c, p, y), s)`. -/
lemma primrec_evalPrefixStage :
    Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      evalPrefixStage a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hp : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦ a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hprog : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦ stageProg a.2) :=
    primrec_stageProg.comp Primrec.snd
  have hnoConflict : PrimrecPred (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      ∀ t < a.2, ¬ StageConflicts a.1.1 a.1.2.1 a.1.2.2 t) := by
    have hR : PrimrecRel (fun t (b : Nat.Partrec.Code × List Bool × List Bool) ↦
        ¬ StageConflicts b.1 b.2.1 b.2.2 t) :=
      primrecPred_stageConflicts.not.comp (Primrec.snd.pair Primrec.fst)
    exact ((PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ by simp
  have hstep : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      evalPlainStep a.1.1 a.1.2.1 a.1.2.2 a.2.unpair.1) :=
    primrec_evalPlainStep.comp <|
      Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  exact Primrec.ite ((Primrec.eq.comp hprog hp).and hnoConflict) hstep (Primrec.const none)

/-- For any fixed Kleene code `c`, evaluating `evalPrefixStage c (stageProg s) y s` is primitive
recursive in `(y, s)`. -/
lemma primrec_evalPrefixStage_stageProg (c : Nat.Partrec.Code) :
    Primrec (fun ys : List Bool × ℕ ↦ evalPrefixStage c (stageProg ys.2) ys.1 ys.2) :=
  primrec_evalPrefixStage.comp <|
    ((Primrec.const c).pair
      ((primrec_stageProg.comp Primrec.snd).pair Primrec.fst)).pair Primrec.snd

/-- Every output of `evalPrefixStage c p y s` is a valid output of `evalPlainCode c p y`. -/
lemma mem_evalPlainCode_of_mem_evalPrefixStage {c : Nat.Partrec.Code} {p y x : List Bool} {s : ℕ}
    (h : x ∈ evalPrefixStage c p y s) : x ∈ evalPlainCode c p y :=
  mem_evalPlainCode_of_mem_evalPlainStep (mem_evalPrefixStage_iff.mp h).2

/-- Evaluation of a Kleene code `c : Nat.Partrec.Code` as a conditional prefix-free machine on
binary strings, returning the output of `evalPrefixStage c p y` at the least halting stage via
`Nat.rfindOpt`. -/
def evalPrefixCode (c : Nat.Partrec.Code) (p y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (evalPrefixStage c p y)

/-- Definitional equality unfolding `Computability.evalPrefixCode`. -/
lemma evalPrefixCode_def (c : Nat.Partrec.Code) (p y : List Bool) :
    evalPrefixCode c p y = Nat.rfindOpt (evalPrefixStage c p y) :=
  rfl

/-- The universal prefix-free code evaluator `Computability.evalPrefixCode` is partial recursive
jointly in `(c, p, y)`. -/
lemma partrec_evalPrefixCode :
    Partrec (fun a : Nat.Partrec.Code × List Bool × List Bool ↦
      evalPrefixCode a.1 a.2.1 a.2.2) :=
  Partrec.rfindOpt primrec_evalPrefixStage.to_comp.to₂

/-- For every Kleene code `c`, `evalPrefixCode c` is a plain machine. -/
lemma isPlainMachine_evalPrefixCode (c : Nat.Partrec.Code) :
    IsPlainMachine (evalPrefixCode c) :=
  partrec_evalPrefixCode.comp ((Computable.const c).pair Computable.id)

/-- An output `x` belongs to `evalPrefixCode c p y` if and only if `x ∈ evalPrefixStage c p y s`
for some stage `s : ℕ`. -/
lemma mem_evalPrefixCode_iff {c : Nat.Partrec.Code} {p y x : List Bool} :
    x ∈ evalPrefixCode c p y ↔ ∃ s, x ∈ evalPrefixStage c p y s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (evalPrefixCode c p y).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [Part.mem_unique (mem_evalPlainCode_of_mem_evalPrefixStage hs)
    (mem_evalPlainCode_of_mem_evalPrefixStage hs')]
  exact Part.get_mem hdom

/-- For every Kleene code `c` and auxiliary input `y`, the halting domain
`{p | (evalPrefixCode c p y).Dom}` is prefix-free. -/
lemma isPrefixFree_dom_evalPrefixCode (c : Nat.Partrec.Code) (y : List Bool) :
    IsPrefixFree {p : List Bool | (evalPrefixCode c p y).Dom} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  rcases Part.dom_iff_mem.mp hp₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hp₂ with ⟨x₂, hx₂⟩
  rcases mem_evalPrefixCode_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hx₂ with ⟨s₂, hs₂⟩
  rcases mem_evalPrefixStage_iff.mp hs₁ with ⟨hc₁, hs₁⟩
  rcases mem_evalPrefixStage_iff.mp hs₂ with ⟨hc₂, hs₂⟩
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · by_contra hne
    refine hc₂.2 s₁ hlt ⟨?_, Or.inr (hc₁.1.symm ▸ hpref), hc₁.1.symm ▸ hne⟩
    rw [hc₁.1, Option.isSome_iff_exists]
    exact ⟨x₁, hs₁⟩
  · rw [← hc₁.1, ← hc₂.1]
  · by_contra hne
    refine hc₁.2 s₂ hgt ⟨?_, Or.inl (hc₂.1.symm ▸ hpref), hc₂.1.symm ▸ Ne.symm hne⟩
    rw [hc₂.1, Option.isSome_iff_exists]
    exact ⟨x₂, hs₂⟩

/-- For every Kleene code `c`, `evalPrefixCode c` is a prefix-free machine. -/
theorem isPrefixFreeMachine_evalPrefixCode (c : Nat.Partrec.Code) :
    IsPrefixFreeMachine (evalPrefixCode c) :=
  ⟨isPlainMachine_evalPrefixCode c, isPrefixFree_dom_evalPrefixCode c⟩

/-- If the halting domain `{p | (evalPlainCode c p y).Dom}` is already prefix-free, then
`evalPrefixCode c p y` coincides with `evalPlainCode c p y` for every program `p`. -/
lemma evalPrefixCode_eq_evalPlainCode {c : Nat.Partrec.Code} {y : List Bool}
    (hpf : IsPrefixFree {p : List Bool | (evalPlainCode c p y).Dom}) (p : List Bool) :
    evalPrefixCode c p y = evalPlainCode c p y := by
  ext x
  rw [mem_evalPrefixCode_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ mem_evalPlainCode_of_mem_evalPrefixStage hs, fun hx ↦ ?_⟩
  rcases exists_mem_evalPlainStep_of_mem_evalPlainCode hx with ⟨k, hk⟩
  refine ⟨Nat.pair k (encode p), mem_evalPrefixStage_iff.mpr ⟨⟨stageProg_pair_encode k p, ?_⟩, ?_⟩⟩
  · rintro t - ⟨hsome, hcomp, hne⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨x', hx'⟩
    have hx'_mem := mem_evalPlainCode_of_mem_evalPlainStep hx'
    rcases hcomp with h1 | h2
    · exact hne (hpf p hx.fst (stageProg t) hx'_mem.fst h1).symm
    · exact hne (hpf (stageProg t) hx'_mem.fst p hx.fst h2)
  · simpa using hk

/-- Every prefix-free machine equals `evalPrefixCode c` for some Kleene code
`c : Nat.Partrec.Code`. -/
lemma exists_evalPrefixCode_eq {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) : ∃ c : Nat.Partrec.Code, evalPrefixCode c = M := by
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq hM.isPlainMachine
  refine ⟨c, funext fun p ↦ funext fun y ↦ ?_⟩
  have hpf : IsPrefixFree {q : List Bool | (evalPlainCode c q y).Dom} := by
    rw [hc]; exact hM.isPrefixFree_dom y
  rw [evalPrefixCode_eq_evalPlainCode hpf, hc]

end MachinesAndEnumeration

section StageComposition

/-- Pure combiner for sequential composition of two prefix-free stage outputs `o₁` and `o₂` via
`f : List Bool × List Bool → List Bool`: returns `some (f (x₁, x₂))` when `q₁ ++ q₂ = w`,
`o₁ = some x₁`, and `o₂ = some x₂`, and `none` otherwise. -/
def seqPrefixCombine (f : List Bool × List Bool → List Bool)
    (q₁ q₂ w : List Bool) (o₁ o₂ : Option (List Bool)) : Option (List Bool) :=
  if q₁ ++ q₂ = w ∧ o₁.isSome ∧ o₂.isSome then
    some (f (o₁.getD [], o₂.getD []))
  else
    none

/-- Definitional equality unfolding `Computability.seqPrefixCombine`. -/
lemma seqPrefixCombine_def (f : List Bool × List Bool → List Bool)
    (q₁ q₂ w : List Bool) (o₁ o₂ : Option (List Bool)) :
    seqPrefixCombine f q₁ q₂ w o₁ o₂ =
      if q₁ ++ q₂ = w ∧ o₁.isSome ∧ o₂.isSome then
        some (f (o₁.getD [], o₂.getD []))
      else
        none :=
  rfl

/-- `seqPrefixCombine` returns `some (f (x₁, x₂))` when `w = q₁ ++ q₂` and the stage outputs are
`some x₁` and `some x₂`. -/
@[simp, grind =]
lemma seqPrefixCombine_eq_some {f : List Bool × List Bool → List Bool}
    {q₁ q₂ x₁ x₂ : List Bool} :
    seqPrefixCombine f q₁ q₂ (q₁ ++ q₂) (some x₁) (some x₂) = some (f (x₁, x₂)) := by
  simp [seqPrefixCombine]

/-- `seqPrefixCombine` returns `none` when the first stage output is `none`. -/
@[simp, grind =]
lemma seqPrefixCombine_none_left {f : List Bool × List Bool → List Bool}
    {q₁ q₂ w : List Bool} {o₂ : Option (List Bool)} :
    seqPrefixCombine f q₁ q₂ w none o₂ = none := by
  simp [seqPrefixCombine]

/-- `seqPrefixCombine` returns `none` when the second stage output is `none`. -/
@[simp, grind =]
lemma seqPrefixCombine_none_right {f : List Bool × List Bool → List Bool}
    {q₁ q₂ w : List Bool} {o₁ : Option (List Bool)} :
    seqPrefixCombine f q₁ q₂ w o₁ none = none := by
  simp [seqPrefixCombine]

/-- `Computability.seqPrefixCombine f` is primitive recursive whenever `f` is primitive
recursive. -/
lemma primrec_seqPrefixCombine {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
        (Option (List Bool) × Option (List Bool)) ↦
      seqPrefixCombine f a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) := by
  have hq₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ho₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ho₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have heq : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.1 ++ a.1.1.2 = a.1.2) :=
    Primrec.eq.comp (Primrec.list_append.comp hq₁ hq₂) hw
  have his₁ : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₁) (Primrec.const true)
  have his₂ : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.2.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₂) (Primrec.const true)
  have hout : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦
      some (f (a.2.1.getD [], a.2.2.getD []))) :=
    Primrec.option_some.comp (hf.comp (Primrec.pair
      (Primrec.option_getD.comp ho₁ (Primrec.const []))
      (Primrec.option_getD.comp ho₂ (Primrec.const []))))
  exact Primrec.ite (heq.and (his₁.and his₂)) hout (Primrec.const none)

/-- Stage function for sequential composition of two prefix-free codes `c₁` and `c₂` combined via
`f : List Bool × List Bool → List Bool`, unpairing `s` into stages `(s.unpair.1, s.unpair.2)`. -/
def seqPrefixStage (c₁ c₂ : Nat.Partrec.Code) (f : List Bool × List Bool → List Bool)
    (w y : List Bool) (s : ℕ) : Option (List Bool) :=
  seqPrefixCombine f (stageProg s.unpair.1) (stageProg s.unpair.2) w
    (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1)
    (evalPrefixStage c₂ (stageProg s.unpair.2) y s.unpair.2)

/-- Definitional equality unfolding `Computability.seqPrefixStage`. -/
lemma seqPrefixStage_def (c₁ c₂ : Nat.Partrec.Code) (f : List Bool × List Bool → List Bool)
    (w y : List Bool) (s : ℕ) :
    seqPrefixStage c₁ c₂ f w y s =
      seqPrefixCombine f (stageProg s.unpair.1) (stageProg s.unpair.2) w
        (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1)
        (evalPrefixStage c₂ (stageProg s.unpair.2) y s.unpair.2) :=
  rfl

/-- `Computability.seqPrefixStage c₁ c₂ f` is primitive recursive in `((w, y), s)` whenever `f` is
primitive recursive. -/
lemma primrec_seqPrefixStage (c₁ c₂ : Nat.Partrec.Code)
    {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    Primrec (fun wys : (List Bool × List Bool) × ℕ ↦
      seqPrefixStage c₁ c₂ f wys.1.1 wys.1.2 wys.2) :=
  (primrec_seqPrefixCombine hf).comp <|
    (((primrec_stageProg.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
      (primrec_stageProg.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair
      (Primrec.fst.comp Primrec.fst)).pair
    (((primrec_evalPrefixStage_stageProg c₁).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).pair
      ((primrec_evalPrefixStage_stageProg c₂).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))

/-- Sequential composition of two prefix-free codes `c₁` and `c₂` combined via `f`, defined by
minimizing `seqPrefixStage c₁ c₂ f w y` via `Nat.rfindOpt`. -/
def seqPrefixMachine (c₁ c₂ : Nat.Partrec.Code) (f : List Bool × List Bool → List Bool)
    (w y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (seqPrefixStage c₁ c₂ f w y)

/-- Definitional equality unfolding `Computability.seqPrefixMachine`. -/
lemma seqPrefixMachine_def (c₁ c₂ : Nat.Partrec.Code) (f : List Bool × List Bool → List Bool)
    (w y : List Bool) :
    seqPrefixMachine c₁ c₂ f w y = Nat.rfindOpt (seqPrefixStage c₁ c₂ f w y) :=
  rfl

/-- Any halting output `x ∈ seqPrefixStage c₁ c₂ f w y s` decomposes `w = q₁ ++ q₂` with
`x₁ ∈ evalPrefixCode c₁ q₁ y`, `x₂ ∈ evalPrefixCode c₂ q₂ y`, and `x = f (x₁, x₂)`. -/
lemma mem_seqPrefixStage_decomp {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w y x : List Bool} {s : ℕ}
    (h : x ∈ seqPrefixStage c₁ c₂ f w y s) :
    ∃ q₁ q₂ x₁ x₂ : List Bool, w = q₁ ++ q₂ ∧
      x₁ ∈ evalPrefixCode c₁ q₁ y ∧ x₂ ∈ evalPrefixCode c₂ q₂ y ∧ x = f (x₁, x₂) := by
  simp only [seqPrefixStage, seqPrefixCombine, Option.mem_def] at h
  split_ifs at h with hcond
  rcases hcond with ⟨hw, hs₁, hs₂⟩
  rcases Option.isSome_iff_exists.mp hs₁ with ⟨x₁, hx₁⟩
  rcases Option.isSome_iff_exists.mp hs₂ with ⟨x₂, hx₂⟩
  simp only [hx₁, hx₂, Option.getD_some, Option.some.injEq] at h
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2, x₁, x₂, hw.symm,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hx₁⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2, hx₂⟩, h.symm⟩

/-- If `q₁ ++ r₁ <+: q₂ ++ r₂` and both `q₁` and `q₂` lie in the halting domain of
`evalPrefixCode c · y`, then `q₁ = q₂`. -/
lemma eq_left_of_append_prefix_dom_evalPrefixCode {c : Nat.Partrec.Code} {y : List Bool}
    {q₁ r₁ q₂ r₂ : List Bool}
    (hq₁ : (evalPrefixCode c q₁ y).Dom) (hq₂ : (evalPrefixCode c q₂ y).Dom)
    (hpref : q₁ ++ r₁ <+: q₂ ++ r₂) : q₁ = q₂ := by
  have hq_pref : q₁ <+: q₂ ++ r₂ := (List.prefix_append q₁ r₁).trans hpref
  rcases List.prefix_or_prefix_of_prefix hq_pref (List.prefix_append q₂ r₂) with h1 | h2
  · exact isPrefixFree_dom_evalPrefixCode c y q₁ hq₁ q₂ hq₂ h1
  · exact (isPrefixFree_dom_evalPrefixCode c y q₂ hq₂ q₁ hq₁ h2).symm

/-- If `q₁ ++ r₁ <+: q₂ ++ r₂`, `q₁` and `q₂` lie in the halting domain of `evalPrefixCode c₁ · y`,
and `r₁` and `r₂` lie in the halting domain of `evalPrefixCode c₂ · y`, then `r₁ = r₂`. -/
lemma eq_right_of_append_prefix_dom_evalPrefixCode {c₁ c₂ : Nat.Partrec.Code} {y : List Bool}
    {q₁ r₁ q₂ r₂ : List Bool}
    (hq₁ : (evalPrefixCode c₁ q₁ y).Dom) (hr₁ : (evalPrefixCode c₂ r₁ y).Dom)
    (hq₂ : (evalPrefixCode c₁ q₂ y).Dom) (hr₂ : (evalPrefixCode c₂ r₂ y).Dom)
    (hpref : q₁ ++ r₁ <+: q₂ ++ r₂) : r₁ = r₂ := by
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hq₁ hq₂ hpref
  exact isPrefixFree_dom_evalPrefixCode c₂ y r₁ hr₁ r₂ hr₂
    ((List.prefix_append_right_inj q₁).mp hpref)

/-- `seqPrefixMachine c₁ c₂ f w y` outputs `x` if and only if `seqPrefixStage c₁ c₂ f w y s`
outputs `x` at some stage `s : ℕ`. -/
lemma mem_seqPrefixMachine_iff {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w y x : List Bool} :
    x ∈ seqPrefixMachine c₁ c₂ f w y ↔
      ∃ s : ℕ, x ∈ seqPrefixStage c₁ c₂ f w y s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (seqPrefixMachine c₁ c₂ f w y).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁, r₁, u₁, v₁, hw₁, hu₁, hv₁, hx₁⟩ := mem_seqPrefixStage_decomp hs
  obtain ⟨q₂, r₂, u₂, v₂, hw₂, hu₂, hv₂, hx₂⟩ := mem_seqPrefixStage_decomp hs'
  have hpref : q₁ ++ r₁ <+: q₂ ++ r₂ := by rw [← hw₁, ← hw₂]
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hu₁.fst hu₂.fst hpref
  obtain rfl : r₁ = r₂ :=
    eq_right_of_append_prefix_dom_evalPrefixCode hu₁.fst hv₁.fst hu₂.fst hv₂.fst hpref
  obtain rfl : u₁ = u₂ := Part.mem_unique hu₁ hu₂
  obtain rfl : v₁ = v₂ := Part.mem_unique hv₁ hv₂
  rw [hx₁, ← hx₂]
  exact Part.get_mem hdom

/-- If `x₁ ∈ evalPrefixCode c₁ q₁ y` and `x₂ ∈ evalPrefixCode c₂ q₂ y`, then
`f (x₁, x₂) ∈ seqPrefixMachine c₁ c₂ f (q₁ ++ q₂) y`. -/
lemma mem_seqPrefixMachine_of_mem {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {q₁ q₂ y x₁ x₂ : List Bool}
    (hx₁ : x₁ ∈ evalPrefixCode c₁ q₁ y) (hx₂ : x₂ ∈ evalPrefixCode c₂ q₂ y) :
    f (x₁, x₂) ∈ seqPrefixMachine c₁ c₂ f (q₁ ++ q₂) y := by
  rcases mem_evalPrefixCode_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hx₂ with ⟨s₂, hs₂⟩
  have hq₁ := stageProg_eq_of_mem_evalPrefixStage hs₁
  have hq₂ := stageProg_eq_of_mem_evalPrefixStage hs₂
  rw [mem_seqPrefixMachine_iff]
  refine ⟨Nat.pair s₁ s₂, ?_⟩
  simp only [seqPrefixStage, seqPrefixCombine, Nat.unpair_pair, Option.mem_def, hq₁, hq₂]
  rw [Option.mem_def] at hs₁ hs₂
  simp [hs₁, hs₂]

/-- `seqPrefixMachine c₁ c₂ f` is a prefix-free machine whenever `f` is primitive recursive. -/
theorem isPrefixFreeMachine_seqPrefixMachine (c₁ c₂ : Nat.Partrec.Code)
    {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    IsPrefixFreeMachine (seqPrefixMachine c₁ c₂ f) := by
  refine ⟨Partrec.rfindOpt (primrec_seqPrefixStage c₁ c₂ hf).to_comp.to₂,
    fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨x₂, hx₂⟩
  rcases mem_seqPrefixMachine_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_seqPrefixMachine_iff.mp hx₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, u₁, v₁, rfl, hu₁, hv₁, -⟩ := mem_seqPrefixStage_decomp hs₁
  obtain ⟨q₂, r₂, u₂, v₂, rfl, hu₂, hv₂, -⟩ := mem_seqPrefixStage_decomp hs₂
  rw [eq_left_of_append_prefix_dom_evalPrefixCode hu₁.fst hu₂.fst hpref,
    eq_right_of_append_prefix_dom_evalPrefixCode hu₁.fst hv₁.fst hu₂.fst hv₂.fst hpref]

/-- Pure combiner for length-delimited prefix-to-plain stage evaluation: returns `o₂` when
`q <+: w`, `o₁ = some z`, and `(w.drop q.length).length = z.length`, and `none` otherwise. -/
def prefixLenPlainCombine (q w : List Bool) (o₁ o₂ : Option (List Bool)) : Option (List Bool) :=
  if q <+: w ∧ o₁.isSome ∧ (w.drop q.length).length = (o₁.getD []).length then
    o₂
  else
    none

/-- Definitional equality unfolding `Computability.prefixLenPlainCombine`. -/
lemma prefixLenPlainCombine_def (q w : List Bool) (o₁ o₂ : Option (List Bool)) :
    prefixLenPlainCombine q w o₁ o₂ =
      if q <+: w ∧ o₁.isSome ∧ (w.drop q.length).length = (o₁.getD []).length then
        o₂
      else
        none :=
  rfl

/-- `prefixLenPlainCombine` returns `x` on `q ++ r` and `some z` whenever `r.length = z.length`. -/
@[simp, grind =]
lemma prefixLenPlainCombine_eq_some {q r z : List Bool} {x : Option (List Bool)}
    (hlen : r.length = z.length) :
    prefixLenPlainCombine q (q ++ r) (some z) x = x := by
  simp [prefixLenPlainCombine, hlen]

/-- `prefixLenPlainCombine` returns `none` when the prefix stage output is `none`. -/
@[simp, grind =]
lemma prefixLenPlainCombine_none {q w : List Bool} {o₂ : Option (List Bool)} :
    prefixLenPlainCombine q w none o₂ = none := by
  simp [prefixLenPlainCombine]

/-- `Computability.prefixLenPlainCombine` is primitive recursive. -/
lemma primrec_prefixLenPlainCombine :
    Primrec (fun a : (List Bool × List Bool) × (Option (List Bool) × Option (List Bool)) ↦
      prefixLenPlainCombine a.1.1 a.1.2 a.2.1 a.2.2) := by
  have hq : Primrec (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hw : Primrec (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ho₁ : Primrec (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ho₂ : Primrec (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hr : Primrec (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.2.drop a.1.1.length) :=
    Primrec.list_drop.comp (Primrec.list_length.comp hq) hw
  have hpref : PrimrecPred (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1 <+: a.1.2) :=
    List.primrecRel_isPrefix.comp hq hw
  have his₁ : PrimrecPred (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₁) (Primrec.const true)
  have hlenEq : PrimrecPred (fun a : (List Bool × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦
      (a.1.2.drop a.1.1.length).length = (a.2.1.getD []).length) :=
    Primrec.eq.comp (Primrec.list_length.comp hr)
      (Primrec.list_length.comp (Primrec.option_getD.comp ho₁ (Primrec.const [])))
  exact Primrec.ite (hpref.and (his₁.and hlenEq)) ho₂ (Primrec.const none)

/-- Stage function using a prefix-free code `c₁` on a candidate prefix `stageProg s.unpair.1` of `w`
to specify the exact length of the remaining suffix program fed to plain code `c₂` at step budget
`s.unpair.2`. -/
def prefixLenPlainStage (c₁ c₂ : Nat.Partrec.Code) (w y : List Bool) (s : ℕ) :
    Option (List Bool) :=
  prefixLenPlainCombine (stageProg s.unpair.1) w
    (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1)
    (evalPlainStep c₂ (w.drop (stageProg s.unpair.1).length) y s.unpair.2)

/-- Definitional equality unfolding `Computability.prefixLenPlainStage`. -/
lemma prefixLenPlainStage_def (c₁ c₂ : Nat.Partrec.Code) (w y : List Bool) (s : ℕ) :
    prefixLenPlainStage c₁ c₂ w y s =
      prefixLenPlainCombine (stageProg s.unpair.1) w
        (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1)
        (evalPlainStep c₂ (w.drop (stageProg s.unpair.1).length) y s.unpair.2) :=
  rfl

/-- `Computability.prefixLenPlainStage c₁ c₂` is primitive recursive in `((w, y), s)`. -/
lemma primrec_prefixLenPlainStage (c₁ c₂ : Nat.Partrec.Code) :
    Primrec (fun wys : (List Bool × List Bool) × ℕ ↦
      prefixLenPlainStage c₁ c₂ wys.1.1 wys.1.2 wys.2) :=
  primrec_prefixLenPlainCombine.comp <|
    ((primrec_stageProg.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
      (Primrec.fst.comp Primrec.fst)).pair
    (((primrec_evalPrefixStage_stageProg c₁).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).pair
      ((primrec_evalPlainStep_code c₂).comp
        (((Primrec.list_drop.comp
            (Primrec.list_length.comp
              (primrec_stageProg.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
            (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))

/-- Length-delimited composition of a prefix-free code `c₁` with a plain code `c₂`, defined by
minimizing `prefixLenPlainStage c₁ c₂ w y` via `Nat.rfindOpt`. -/
def prefixLenPlainMachine (c₁ c₂ : Nat.Partrec.Code) (w y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (prefixLenPlainStage c₁ c₂ w y)

/-- Definitional equality unfolding `Computability.prefixLenPlainMachine`. -/
lemma prefixLenPlainMachine_def (c₁ c₂ : Nat.Partrec.Code) (w y : List Bool) :
    prefixLenPlainMachine c₁ c₂ w y = Nat.rfindOpt (prefixLenPlainStage c₁ c₂ w y) :=
  rfl

/-- Any halting output `x ∈ prefixLenPlainStage c₁ c₂ w y s` decomposes `w = q ++ r` with
`z ∈ evalPrefixCode c₁ q y`, `r.length = z.length`, and `x ∈ evalPlainCode c₂ r y`. -/
lemma mem_prefixLenPlainStage_decomp {c₁ c₂ : Nat.Partrec.Code}
    {w y x : List Bool} {s : ℕ} (h : x ∈ prefixLenPlainStage c₁ c₂ w y s) :
    ∃ q r z : List Bool, w = q ++ r ∧ z ∈ evalPrefixCode c₁ q y ∧
      r.length = z.length ∧ x ∈ evalPlainCode c₂ r y := by
  simp only [prefixLenPlainStage, prefixLenPlainCombine, Option.mem_def] at h
  split_ifs at h with hcond
  rcases hcond with ⟨⟨t, ht⟩, hs₁, hlen⟩
  rcases Option.isSome_iff_exists.mp hs₁ with ⟨z, hz⟩
  simp only [hz, Option.getD_some] at hlen
  refine ⟨stageProg s.unpair.1, w.drop (stageProg s.unpair.1).length, z, ?_,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hz⟩, hlen, mem_evalPlainCode_of_mem_evalPlainStep h⟩
  rw [← ht, List.drop_left]

/-- If `q₁ ++ r₁ <+: q₂ ++ r₂` and `evalPrefixCode c qᵢ y` outputs `zᵢ` with `rᵢ.length = zᵢ.length`
for `i = 1, 2`, then `r₁ = r₂`. -/
lemma eq_right_of_append_prefix_evalPrefixCode_length {c : Nat.Partrec.Code} {y : List Bool}
    {q₁ r₁ z₁ q₂ r₂ z₂ : List Bool}
    (hq₁ : z₁ ∈ evalPrefixCode c q₁ y) (hlen₁ : r₁.length = z₁.length)
    (hq₂ : z₂ ∈ evalPrefixCode c q₂ y) (hlen₂ : r₂.length = z₂.length)
    (hpref : q₁ ++ r₁ <+: q₂ ++ r₂) : r₁ = r₂ := by
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hq₁.fst hq₂.fst hpref
  obtain rfl : z₁ = z₂ := Part.mem_unique hq₁ hq₂
  obtain ⟨t, ht⟩ := (List.prefix_append_right_inj q₁).mp hpref
  have ht_nil : t = [] := by
    have hlen := congr_arg List.length ht
    rw [List.length_append, hlen₁, hlen₂] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [← ht, ht_nil, List.append_nil]

/-- `prefixLenPlainMachine c₁ c₂ w y` outputs `x` if and only if `prefixLenPlainStage c₁ c₂ w y s`
outputs `x` at some stage `s : ℕ`. -/
lemma mem_prefixLenPlainMachine_iff {c₁ c₂ : Nat.Partrec.Code} {w y x : List Bool} :
    x ∈ prefixLenPlainMachine c₁ c₂ w y ↔
      ∃ s : ℕ, x ∈ prefixLenPlainStage c₁ c₂ w y s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (prefixLenPlainMachine c₁ c₂ w y).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁, r₁, z₁, hw₁, hq₁, hlen₁, hr₁⟩ := mem_prefixLenPlainStage_decomp hs
  obtain ⟨q₂, r₂, z₂, hw₂, hq₂, hlen₂, hr₂⟩ := mem_prefixLenPlainStage_decomp hs'
  have hpref : q₁ ++ r₁ <+: q₂ ++ r₂ := by rw [← hw₁, ← hw₂]
  obtain rfl : r₁ = r₂ :=
    eq_right_of_append_prefix_evalPrefixCode_length hq₁ hlen₁ hq₂ hlen₂ hpref
  rw [Part.mem_unique hr₁ hr₂]
  exact Part.get_mem hdom

/-- If `z ∈ evalPrefixCode c₁ q y`, `r.length = z.length`, and `x ∈ evalPlainCode c₂ r y`, then
`x ∈ prefixLenPlainMachine c₁ c₂ (q ++ r) y`. -/
lemma mem_prefixLenPlainMachine_of_mem {c₁ c₂ : Nat.Partrec.Code}
    {q r z x y : List Bool}
    (hq : z ∈ evalPrefixCode c₁ q y) (hlen : r.length = z.length)
    (hr : x ∈ evalPlainCode c₂ r y) :
    x ∈ prefixLenPlainMachine c₁ c₂ (q ++ r) y := by
  rcases mem_evalPrefixCode_iff.mp hq with ⟨s₁, hs₁⟩
  have hq_prog := stageProg_eq_of_mem_evalPrefixStage hs₁
  rcases exists_mem_evalPlainStep_of_mem_evalPlainCode hr with ⟨s₂, hs₂⟩
  rw [mem_prefixLenPlainMachine_iff]
  refine ⟨Nat.pair s₁ s₂, ?_⟩
  simp only [prefixLenPlainStage, prefixLenPlainCombine, Nat.unpair_pair, Option.mem_def, hq_prog]
  rw [Option.mem_def] at hs₁ hs₂
  simp [hs₁, hs₂, hlen]

/-- `prefixLenPlainMachine c₁ c₂` is a prefix-free machine for any Kleene codes `c₁` and `c₂`. -/
theorem isPrefixFreeMachine_prefixLenPlainMachine (c₁ c₂ : Nat.Partrec.Code) :
    IsPrefixFreeMachine (prefixLenPlainMachine c₁ c₂) := by
  refine ⟨Partrec.rfindOpt (primrec_prefixLenPlainStage c₁ c₂).to_comp.to₂,
    fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨x₂, hx₂⟩
  rcases mem_prefixLenPlainMachine_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_prefixLenPlainMachine_iff.mp hx₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, z₁, rfl, hq₁, hlen₁, -⟩ := mem_prefixLenPlainStage_decomp hs₁
  obtain ⟨q₂, r₂, z₂, rfl, hq₂, hlen₂, -⟩ := mem_prefixLenPlainStage_decomp hs₂
  rw [eq_left_of_append_prefix_dom_evalPrefixCode hq₁.fst hq₂.fst hpref,
    eq_right_of_append_prefix_evalPrefixCode_length hq₁ hlen₁ hq₂ hlen₂ hpref]

end StageComposition

end Computability
