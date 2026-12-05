module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Computability.DFA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Single-Accepting-State DFAs and Intersection Instances

Defines table-encoded single-accepting-state deterministic finite automata (`SingleAcceptDFA`),
finite intersection instances (`DFAIntersectionInstance`), their framed self-delimiting binary
encodings (`encSingleAcceptDFA`, `encDFAIntersection`), induced Mathlib `DFA` semantics, the
decision problem `dfaIntersection`, polynomial-time well-formedness, and uniform table-building
combinators used in the $\mathrm{PSPACE}$-completeness proof (Kozen 1977).

## Main definitions

* `PaperLib.SingleAcceptDFA`: complete DFA over `Fin a` with state set `Fin numStates`, initial
  state `init`, sole accepting state `accept`, and transition table `table`.
* `PaperLib.encSingleAcceptDFA`: canonical binary encoding of `SingleAcceptDFA`.
* `PaperLib.SingleAcceptDFA.WellFormed`, `toDFA`, `Accepts`: well-formedness and acceptance
  semantics.
* `PaperLib.DFAIntersectionInstance`, `encDFAIntersection`: finite DFA intersection instances and
  their canonical binary encoding.
* `PaperLib.dfaIntersection`: the DFA intersection non-emptiness language.
* `PaperLib.mkSingleAcceptDFA`: uniform indexed table constructor for reduction automata.

## Main results

* `PaperLib.mem_dfaIntersection_zero_iff`: boundary characterization for `a = 0`.
* `PaperLib.length_dfas_le_enc`, `numStates_le_enc_of_wellFormed`,
  `alphabetSize_le_enc_of_wellFormed`: polynomial size bounds from encoding length.
* `PaperLib.computableInPolyTime_isWellFormed`, `wellFormedSet_mem_P`: polynomial-time
  decidability of instance well-formedness.
* `PaperLib.computableInPolyTime_mkSingleAcceptDFA`: polynomial-time table construction from unary
  state-transition maps.

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266 (also *Fundamentals of Computation Theory*,
  Lecture Notes in Computer Science **56**, Springer, 1977).
-/

public section

namespace PaperLib

open Cslib Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Single-accepting-state DFAs and intersection instances -/

/-- A complete deterministic finite automaton with `numStates` states, initial state `init`,
unique accepting state `accept`, and row-major transition table `table`. -/
@[ext]
structure SingleAcceptDFA where
  /-- Number of states (`0 .. numStates - 1`). -/
  numStates : ℕ
  /-- Initial state index. -/
  init : ℕ
  /-- Sole accepting state index. -/
  accept : ℕ
  /-- Row-major transition table: `table[q][c]` is the target state from `q` on symbol `c`. -/
  table : List (List ℕ)
  deriving DecidableEq

/-- Framed binary encoding of a transition table `List (List ℕ)`. -/
@[expose] def encNatTable : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Canonical framed binary encoding of `SingleAcceptDFA`. -/
enc_structure encSingleAcceptDFA : SingleAcceptDFA where
  numStates : encNat,
  init : encNat,
  accept : encNat,
  table : encNatTable

namespace SingleAcceptDFA

/-- A `SingleAcceptDFA` is well-formed over alphabet size `a` if `numStates > 0`, `init` and
`accept` are valid state indices, `table` has `numStates` rows, and every row has `a` entries
all strictly less than `numStates`. -/
@[expose] def WellFormed (a : ℕ) (D : SingleAcceptDFA) : Prop :=
  0 < D.numStates ∧ D.init < D.numStates ∧ D.accept < D.numStates ∧
    D.table.length = D.numStates ∧
    ∀ r ∈ D.table, r.length = a ∧ ∀ q' ∈ r, q' < D.numStates

/-- Total Boolean check for `SingleAcceptDFA.WellFormed`. -/
def isWellFormed (a : ℕ) (D : SingleAcceptDFA) : Bool :=
  decide (0 < D.numStates) && decide (D.init < D.numStates) &&
    decide (D.accept < D.numStates) && (D.table.length == D.numStates) &&
    D.table.all fun r => (r.length == a) && r.all fun q' => decide (q' < D.numStates)

theorem isWellFormed_eq_true_iff (a : ℕ) (D : SingleAcceptDFA) :
    D.isWellFormed a = true ↔ D.WellFormed a := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true]
  tauto

instance (a : ℕ) (D : SingleAcceptDFA) : Decidable (D.WellFormed a) :=
  decidable_of_iff (D.isWellFormed a = true) (isWellFormed_eq_true_iff a D)

/-- Totalized transition lookup in `D.table`, defaulting to `0`. -/
@[expose] def stepNat (D : SingleAcceptDFA) (q c : ℕ) : ℕ :=
  (D.table.getD q []).getD c 0

/-- Totalized multi-step run in `D.table`. -/
@[expose] def runNat (D : SingleAcceptDFA) (q : ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun cur c => D.stepNat cur c) q

@[simp]
theorem runNat_nil (D : SingleAcceptDFA) (q : ℕ) : D.runNat q [] = q := rfl

@[simp]
theorem runNat_cons (D : SingleAcceptDFA) (q c : ℕ) (w : List ℕ) :
    D.runNat q (c :: w) = D.runNat (D.stepNat q c) w := rfl

theorem runNat_append (D : SingleAcceptDFA) (q : ℕ) (w₁ w₂ : List ℕ) :
    D.runNat q (w₁ ++ w₂) = D.runNat (D.runNat q w₁) w₂ := by
  simp [runNat, List.foldl_append]

theorem stepNat_lt_of_wellFormed {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a)
    {q c : ℕ} (hq : q < D.numStates) (hc : c < a) :
    D.stepNat q c < D.numStates := by
  rcases h with ⟨_, _, _, hlen, hrows⟩
  have hq' : q < D.table.length := hlen.symm ▸ hq
  have hrow_mem : D.table[q] ∈ D.table := List.getElem_mem hq'
  obtain ⟨hrlen, hrent⟩ := hrows _ hrow_mem
  have hc' : c < D.table[q].length := hrlen.symm ▸ hc
  have hent_mem : D.table[q][c] ∈ D.table[q] := List.getElem_mem hc'
  simpa only [stepNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq',
    List.getElem?_eq_getElem hc', Option.getD_some] using hrent _ hent_mem

theorem WellFormed.pos {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a) :
    0 < D.numStates := by unfold WellFormed at h; exact h.1

theorem WellFormed.init_lt {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a) :
    D.init < D.numStates := by unfold WellFormed at h; exact h.2.1

theorem WellFormed.accept_lt {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a) :
    D.accept < D.numStates := by unfold WellFormed at h; exact h.2.2.1

/-- The Mathlib `DFA (Fin a) (Fin D.numStates)` induced by a well-formed `SingleAcceptDFA`. -/
@[expose] def toDFA {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a) :
    DFA (Fin a) (Fin D.numStates) where
  step q c := ⟨D.stepNat q.val c.val, stepNat_lt_of_wellFormed h q.isLt c.isLt⟩
  start := ⟨D.init, h.init_lt⟩
  accept := {⟨D.accept, h.accept_lt⟩}

theorem val_toDFA_evalFrom {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a)
    (q : Fin D.numStates) (w : List (Fin a)) :
    ((D.toDFA h).evalFrom q w).val = D.runNat q.val (w.map Fin.val) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [DFA.evalFrom, List.foldl_cons, List.map_cons, runNat_cons]
    exact ih ((D.toDFA h).step q c)

theorem mem_toDFA_accepts_iff {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a)
    (w : List (Fin a)) :
    w ∈ (D.toDFA h).accepts ↔ D.runNat D.init (w.map Fin.val) = D.accept := by
  change (D.toDFA h).evalFrom ⟨D.init, h.init_lt⟩ w ∈ ({⟨D.accept, h.accept_lt⟩} :
    Set (Fin D.numStates)) ↔ _
  rw [Set.mem_singleton_iff, Fin.ext_iff, val_toDFA_evalFrom h ⟨D.init, h.init_lt⟩ w]

/-- Word acceptance for a `SingleAcceptDFA` over alphabet `Fin a`. -/
@[expose] def Accepts (a : ℕ) (D : SingleAcceptDFA) (w : List (Fin a)) : Prop :=
  D.WellFormed a ∧ D.runNat D.init (w.map Fin.val) = D.accept

theorem accepts_iff_mem_toDFA_accepts {a : ℕ} {D : SingleAcceptDFA} (h : D.WellFormed a)
    (w : List (Fin a)) :
    D.Accepts a w ↔ w ∈ (D.toDFA h).accepts := by
  simp only [Accepts, mem_toDFA_accepts_iff h, and_iff_right h]

end SingleAcceptDFA

/-- An instance of the DFA intersection non-emptiness problem: a common alphabet size
`alphabetSize` and a list `dfas` of single-accepting-state DFAs. -/
@[ext]
structure DFAIntersectionInstance where
  /-- Common finite alphabet cardinality (`Fin alphabetSize`). -/
  alphabetSize : ℕ
  /-- List of single-accepting-state DFAs. -/
  dfas : List SingleAcceptDFA
  deriving DecidableEq

/-- Framed binary encoding of a list of `SingleAcceptDFA`s. -/
@[expose] def encSingleAcceptDFAList : List SingleAcceptDFA ↪ List Bool :=
  encList encSingleAcceptDFA

/-- Canonical framed binary encoding of `DFAIntersectionInstance`. -/
enc_structure encDFAIntersection : DFAIntersectionInstance where
  alphabetSize : encNat,
  dfas : encSingleAcceptDFAList

namespace DFAIntersectionInstance

/-- An instance is well-formed if `dfas` is nonempty and every DFA in `dfas` is well-formed over
`alphabetSize`. -/
@[expose] def WellFormed (I : DFAIntersectionInstance) : Prop :=
  I.dfas ≠ [] ∧ ∀ D ∈ I.dfas, D.WellFormed I.alphabetSize

/-- Total Boolean check for `DFAIntersectionInstance.WellFormed`. -/
def isWellFormed (I : DFAIntersectionInstance) : Bool :=
  !I.dfas.isEmpty && I.dfas.all fun D => D.isWellFormed I.alphabetSize

theorem isWellFormed_eq_true_iff (I : DFAIntersectionInstance) :
    I.isWellFormed = true ↔ I.WellFormed := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, SingleAcceptDFA.isWellFormed_eq_true_iff, ne_eq]

instance (I : DFAIntersectionInstance) : Decidable I.WellFormed :=
  decidable_of_iff (I.isWellFormed = true) (isWellFormed_eq_true_iff I)

end DFAIntersectionInstance

/-- **DFA Intersection Non-Emptiness**: the set of well-formed DFA intersection instances `I`
for which there exists a finite word `w : List (Fin I.alphabetSize)` accepted by every automaton
in `I.dfas`. -/
def dfaIntersection : Set DFAIntersectionInstance :=
  {I | ∃ h : I.WellFormed, ∃ w : List (Fin I.alphabetSize),
    ∀ D (hD : D ∈ I.dfas), w ∈ (D.toDFA (h.2 D hD)).accepts}

theorem mem_dfaIntersection_iff {I : DFAIntersectionInstance} :
    I ∈ dfaIntersection ↔
      I.WellFormed ∧ ∃ w : List (Fin I.alphabetSize),
        ∀ D ∈ I.dfas, D.runNat D.init (w.map Fin.val) = D.accept := by
  constructor
  · rintro ⟨h, w, hw⟩
    refine ⟨h, w, fun D hD => ?_⟩
    exact (SingleAcceptDFA.mem_toDFA_accepts_iff (h.2 D hD) w).mp (hw D hD)
  · rintro ⟨h, w, hw⟩
    refine ⟨h, w, fun D hD => ?_⟩
    exact (SingleAcceptDFA.mem_toDFA_accepts_iff (h.2 D hD) w).mpr (hw D hD)

theorem mem_dfaIntersection_iff_accepts {I : DFAIntersectionInstance} :
    I ∈ dfaIntersection ↔
      I.WellFormed ∧ ∃ w : List (Fin I.alphabetSize),
        ∀ D ∈ I.dfas, D.Accepts I.alphabetSize w := by
  rw [mem_dfaIntersection_iff]
  exact ⟨fun ⟨h, w, hw⟩ => ⟨h, w, fun D hD => ⟨h.2 D hD, hw D hD⟩⟩,
    fun ⟨h, w, hw⟩ => ⟨h, w, fun D hD => (hw D hD).2⟩⟩

/-- Boundary case `alphabetSize = 0`: the only word over `Fin 0` is the empty word `[]`, so
non-emptiness holds iff `I` is well-formed and every automaton's initial state is accepting. -/
theorem mem_dfaIntersection_zero_iff {I : DFAIntersectionInstance} (ha : I.alphabetSize = 0) :
    I ∈ dfaIntersection ↔ I.WellFormed ∧ ∀ D ∈ I.dfas, D.init = D.accept := by
  rw [mem_dfaIntersection_iff]
  constructor
  · rintro ⟨hwf, w, hw⟩
    have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons c _ =>
        have hc : c.val < 0 := ha ▸ c.isLt
        exact absurd hc (Nat.not_lt_zero _)
    subst hw_nil
    exact ⟨hwf, fun D hD => by simpa only [List.map_nil, SingleAcceptDFA.runNat_nil] using hw D hD⟩
  · rintro ⟨hwf, heq⟩
    refine ⟨hwf, [], fun D hD => ?_⟩
    simpa only [List.map_nil, SingleAcceptDFA.runNat_nil] using heq D hD

/-! ### Encoding size bounds and polynomial-time well-formedness -/

theorem length_dfas_le_enc (I : DFAIntersectionInstance) :
    I.dfas.length ≤ (encDFAIntersection I).length := by
  have h1 : I.dfas.length ≤ (encList encSingleAcceptDFA I.dfas).length :=
    SizedListEncoding.length_le (encA := encSingleAcceptDFA) I.dfas
  have h2 : (encList encSingleAcceptDFA I.dfas).length ≤ (encDFAIntersection I).length := by
    rw [encDFAIntersection_apply]
    exact length_le_encPair_right encNat encSingleAcceptDFAList (I.alphabetSize, I.dfas)
  exact h1.trans h2

theorem length_encSingleAcceptDFA_le (I : DFAIntersectionInstance) {D : SingleAcceptDFA}
    (hD : D ∈ I.dfas) :
    (encSingleAcceptDFA D).length ≤ (encDFAIntersection I).length := by
  have h1 : (encSingleAcceptDFA D).length ≤ (encList encSingleAcceptDFA I.dfas).length :=
    SizedListEncoding.length_elem_le (encA := encSingleAcceptDFA) I.dfas D hD
  have h2 : (encList encSingleAcceptDFA I.dfas).length ≤ (encDFAIntersection I).length := by
    rw [encDFAIntersection_apply]
    exact length_le_encPair_right encNat encSingleAcceptDFAList (I.alphabetSize, I.dfas)
  exact h1.trans h2

theorem numStates_le_enc_of_wellFormed {I : DFAIntersectionInstance} (hI : I.WellFormed)
    {D : SingleAcceptDFA} (hD : D ∈ I.dfas) :
    D.numStates ≤ (encDFAIntersection I).length := by
  have hlen : D.table.length = D.numStates := (hI.2 D hD).2.2.2.1
  have h1 : D.table.length ≤ (encList (encList encNat) D.table).length :=
    SizedListEncoding.length_le (encA := encList encNat) D.table
  have h2 : (encList (encList encNat) D.table).length ≤ (encSingleAcceptDFA D).length := by
    rw [encSingleAcceptDFA_apply]
    dsimp only [encSingleAcceptDFAFields]
    exact (length_le_encPair_right encNat encNatTable (D.accept, D.table)).trans
      ((length_le_encPair_right encNat (encPair encNat encNatTable)
          (D.init, D.accept, D.table)).trans
        (length_le_encPair_right encNat (encPair encNat (encPair encNat encNatTable))
          (D.numStates, D.init, D.accept, D.table)))
  rw [← hlen]
  exact h1.trans (h2.trans (length_encSingleAcceptDFA_le I hD))

theorem alphabetSize_le_enc_of_wellFormed {I : DFAIntersectionInstance} (hI : I.WellFormed) :
    I.alphabetSize ≤ (encDFAIntersection I).length := by
  obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil I.dfas hI.1
  have hwf := hI.2 D hD
  have hpos : 0 < D.table.length := hwf.2.2.2.1.symm ▸ hwf.1
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil D.table (List.ne_nil_of_length_pos hpos)
  have hralen : r.length = I.alphabetSize := (hwf.2.2.2.2 r hr).1
  have h1 : r.length ≤ (encList encNat r).length :=
    SizedListEncoding.length_le (encA := encNat) r
  have h2 : (encList encNat r).length ≤ (encList (encList encNat) D.table).length :=
    SizedListEncoding.length_elem_le (encA := encList encNat) D.table r hr
  have h3 : (encList (encList encNat) D.table).length ≤ (encSingleAcceptDFA D).length := by
    rw [encSingleAcceptDFA_apply]
    dsimp only [encSingleAcceptDFAFields]
    exact (length_le_encPair_right encNat encNatTable (D.accept, D.table)).trans
      ((length_le_encPair_right encNat (encPair encNat encNatTable)
          (D.init, D.accept, D.table)).trans
        (length_le_encPair_right encNat (encPair encNat (encPair encNat encNatTable))
          (D.numStates, D.init, D.accept, D.table)))
  rw [← hralen]
  exact h1.trans (h2.trans (h3.trans (length_encSingleAcceptDFA_le I hD)))

theorem pos_length_dfas_of_wellFormed {I : DFAIntersectionInstance} (hI : I.WellFormed) :
    1 ≤ I.dfas.length :=
  List.length_pos_of_ne_nil hI.1

theorem pos_numStates_of_wellFormed {I : DFAIntersectionInstance} (hI : I.WellFormed)
    {D : SingleAcceptDFA} (hD : D ∈ I.dfas) :
    1 ≤ D.numStates :=
  (hI.2 D hD).1

private lemma computableInPolyTime_boolAnd' {α : Type} {input : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f input encBool)
    (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a => f a && g a) input encBool :=
  bool_and.comp (hf.prod hg)

/-- `SingleAcceptDFA.isWellFormed` is computable in polynomial time. -/
theorem computableInPolyTime_dfa_isWellFormed :
    ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.isWellFormed p.1)
      (encPair encNat encSingleAcceptDFA) encBool := by
  have ha : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.1)
      (encPair encNat encSingleAcceptDFA) encNat := fst _ _
  have hD : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2)
      (encPair encNat encSingleAcceptDFA) encSingleAcceptDFA := snd _ _
  have hnum : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.numStates)
      (encPair encNat encSingleAcceptDFA) encNat :=
    encSingleAcceptDFA_numStates_polyTime hD
  have hinit : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.init)
      (encPair encNat encSingleAcceptDFA) encNat :=
    encSingleAcceptDFA_init_polyTime hD
  have hacc : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.accept)
      (encPair encNat encSingleAcceptDFA) encNat :=
    encSingleAcceptDFA_accept_polyTime hD
  have htab : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.table)
      (encPair encNat encSingleAcceptDFA) (encList (encList encNat)) :=
    (encSingleAcceptDFA_table_polyTime hD).of_enc_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => decide (0 < p.2.numStates))
      (encPair encNat encSingleAcceptDFA) encBool :=
    binary_lt' (const 0) hnum
  have h2 : ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => decide (p.2.init < p.2.numStates))
      (encPair encNat encSingleAcceptDFA) encBool :=
    binary_lt' hinit hnum
  have h3 :
      ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => decide (p.2.accept < p.2.numStates))
        (encPair encNat encSingleAcceptDFA) encBool :=
    binary_lt' hacc hnum
  have h4 :
      ComputableInPolyTime (fun p : ℕ × SingleAcceptDFA => p.2.table.length == p.2.numStates)
        (encPair encNat encSingleAcceptDFA) encBool :=
    (unary_to_binary.comp (length_list (encList encNat) |>.comp htab)).beq hnum
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × SingleAcceptDFA) × List ℕ =>
        (q.2.length == q.1.1) && q.2.all fun q' => decide (q' < q.1.2.numStates))
      (encPair (encPair encNat encSingleAcceptDFA) (encList encNat)) encBool := by
    have hq1 : ComputableInPolyTime (fun q : (ℕ × SingleAcceptDFA) × List ℕ => q.1)
        (encPair (encPair encNat encSingleAcceptDFA) (encList encNat))
        (encPair encNat encSingleAcceptDFA) := fst _ _
    have hq2 : ComputableInPolyTime (fun q : (ℕ × SingleAcceptDFA) × List ℕ => q.2)
        (encPair (encPair encNat encSingleAcceptDFA) (encList encNat)) (encList encNat) := snd _ _
    have hla : ComputableInPolyTime (fun q : (ℕ × SingleAcceptDFA) × List ℕ => q.2.length == q.1.1)
        (encPair (encPair encNat encSingleAcceptDFA) (encList encNat)) encBool :=
      (unary_to_binary.comp (length_list encNat |>.comp hq2)).beq (ha.comp hq1)
    have hlt : ComputableInPolyTime
        (fun q : (ℕ × SingleAcceptDFA) × List ℕ =>
          q.2.all fun q' => decide (q' < q.1.2.numStates))
        (encPair (encPair encNat encSingleAcceptDFA) (encList encNat)) encBool :=
      allWithInput hq2
        (binary_lt' (snd _ _) (hnum.comp (fst _ _ |>.comp (fst _ _))))
    exact computableInPolyTime_boolAnd' hla hlt
  have h5 : ComputableInPolyTime
      (fun p : ℕ × SingleAcceptDFA =>
        p.2.table.all fun r => (r.length == p.1) && r.all fun q' => decide (q' < p.2.numStates))
      (encPair encNat encSingleAcceptDFA) encBool :=
    allWithInput htab hrow
  have h12 := computableInPolyTime_boolAnd' h1 h2
  have h123 := computableInPolyTime_boolAnd' h12 h3
  have h1234 := computableInPolyTime_boolAnd' h123 h4
  exact (computableInPolyTime_boolAnd' h1234 h5).of_enc_eq fun p => by
    simp only [SingleAcceptDFA.isWellFormed]

/-- `DFAIntersectionInstance.isWellFormed` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isWellFormed :
    ComputableInPolyTime DFAIntersectionInstance.isWellFormed encDFAIntersection encBool := by
  have hdfas : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.dfas)
      encDFAIntersection (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime id').of_enc_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.alphabetSize)
      encDFAIntersection encNat :=
    encDFAIntersection_alphabetSize_polyTime id'
  have hne : ComputableInPolyTime (fun I : DFAIntersectionInstance => !I.dfas.isEmpty)
      encDFAIntersection encBool :=
    bool_not.comp (listIsEmpty' encSingleAcceptDFA |>.comp hdfas)
  have hall : ComputableInPolyTime
      (fun I : DFAIntersectionInstance => I.dfas.all fun D => D.isWellFormed I.alphabetSize)
      encDFAIntersection encBool :=
    allWithInput hdfas
      (computableInPolyTime_dfa_isWellFormed.comp
        ((ha.comp (fst _ _)).prod (snd _ _)))
  exact (computableInPolyTime_boolAnd' hne hall).of_enc_eq fun I => by
    simp only [DFAIntersectionInstance.isWellFormed]

/-- The set of well-formed `DFAIntersectionInstance`s belongs to `P`. -/
theorem wellFormedSet_mem_P :
    {I : DFAIntersectionInstance | I.WellFormed} ∈ P encDFAIntersection :=
  ⟨DFAIntersectionInstance.isWellFormed, computableInPolyTime_isWellFormed, fun I =>
    (DFAIntersectionInstance.isWellFormed_eq_true_iff I).symm⟩

/-! ### Uniform indexed-table DFA builder -/

/-- Construct a `SingleAcceptDFA` from state count `numStates`, initial state `init`,
accepting state `accept`, transition map `step : ℕ → ℕ → ℕ`, and alphabet size `A`. -/
@[expose] def mkSingleAcceptDFA (numStates init accept : ℕ) (step : ℕ → ℕ → ℕ) (A : ℕ) :
    SingleAcceptDFA where
  numStates := numStates
  init := init
  accept := accept
  table := (List.range numStates).map fun q => (List.range A).map fun c => step q c

theorem numStates_mkSingleAcceptDFA (numStates init accept A : ℕ) (step : ℕ → ℕ → ℕ) :
    (mkSingleAcceptDFA numStates init accept step A).numStates = numStates := rfl

theorem init_mkSingleAcceptDFA (numStates init accept A : ℕ) (step : ℕ → ℕ → ℕ) :
    (mkSingleAcceptDFA numStates init accept step A).init = init := rfl

theorem accept_mkSingleAcceptDFA (numStates init accept A : ℕ) (step : ℕ → ℕ → ℕ) :
    (mkSingleAcceptDFA numStates init accept step A).accept = accept := rfl

theorem table_mkSingleAcceptDFA (numStates init accept A : ℕ) (step : ℕ → ℕ → ℕ) :
    (mkSingleAcceptDFA numStates init accept step A).table =
      (List.range numStates).map fun q => (List.range A).map fun c => step q c := rfl

theorem wellFormed_mkSingleAcceptDFA {numStates init accept A : ℕ} {step : ℕ → ℕ → ℕ}
    (hpos : 0 < numStates) (hinit : init < numStates) (hacc : accept < numStates)
    (hstep : ∀ q < numStates, ∀ c < A, step q c < numStates) :
    (mkSingleAcceptDFA numStates init accept step A).WellFormed A := by
  refine ⟨hpos, hinit, hacc, ?_, ?_⟩
  · simp [mkSingleAcceptDFA]
  · intro r hr
    simp only [mkSingleAcceptDFA, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨q, hq, rfl⟩
    refine ⟨by simp, ?_⟩
    intro q' hq'
    simp only [List.mem_map, List.mem_range] at hq'
    rcases hq' with ⟨c, hc, rfl⟩
    exact hstep q hq c hc

theorem stepNat_mkSingleAcceptDFA {numStates init accept A : ℕ} {step : ℕ → ℕ → ℕ}
    {q c : ℕ} (hq : q < numStates) (hc : c < A) :
    (mkSingleAcceptDFA numStates init accept step A).stepNat q c = step q c := by
  simp only [SingleAcceptDFA.stepNat, mkSingleAcceptDFA, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hq, List.getElem?_range hc, Option.map_some,
    Option.getD_some]

theorem runNat_mkSingleAcceptDFA {numStates init accept A : ℕ} {step : ℕ → ℕ → ℕ}
    (hstep : ∀ q < numStates, ∀ c < A, step q c < numStates)
    {q : ℕ} (hq : q < numStates) {w : List ℕ} (hw : ∀ c ∈ w, c < A) :
    (mkSingleAcceptDFA numStates init accept step A).runNat q w =
      w.foldl step q ∧ (mkSingleAcceptDFA numStates init accept step A).runNat q w < numStates := by
  induction w generalizing q with
  | nil => exact ⟨rfl, hq⟩
  | cons c w ih =>
    have hc : c < A := hw c List.mem_cons_self
    have hstep_eq := stepNat_mkSingleAcceptDFA (init := init) (accept := accept) (step := step)
      hq hc
    have hq' : step q c < numStates := hstep q hq c hc
    have ih' := ih hq' (fun c' hc' => hw c' (List.mem_cons_of_mem c hc'))
    simpa [SingleAcceptDFA.runNat_cons, hstep_eq, List.foldl_cons] using ih'

theorem accepts_mkSingleAcceptDFA_iff {numStates init accept A : ℕ} {step : ℕ → ℕ → ℕ}
    (hpos : 0 < numStates) (hinit : init < numStates) (hacc : accept < numStates)
    (hstep : ∀ q < numStates, ∀ c < A, step q c < numStates) (w : List (Fin A)) :
    (mkSingleAcceptDFA numStates init accept step A).Accepts A w ↔
      (w.map Fin.val).foldl step init = accept := by
  have hwf := wellFormed_mkSingleAcceptDFA hpos hinit hacc hstep
  have hrun := runNat_mkSingleAcceptDFA (init := init) (accept := accept) hstep hinit
    (w := w.map Fin.val) (fun c hc => by
      simp only [List.mem_map] at hc
      rcases hc with ⟨a, _, rfl⟩
      exact a.isLt)
  have hinit_eq : (mkSingleAcceptDFA numStates init accept step A).init = init := rfl
  have hacc_eq : (mkSingleAcceptDFA numStates init accept step A).accept = accept := rfl
  rw [SingleAcceptDFA.Accepts, hinit_eq, hacc_eq, hrun.1]
  exact and_iff_right hwf

/-- Building `mkSingleAcceptDFA` over a fixed alphabet size `A` is polynomial-time whenever the
state count, initial state, accepting state, and each fixed-symbol transition `step · · c` are
computable in polynomial time in unary. -/
theorem computableInPolyTime_mkSingleAcceptDFA {α : Type} {encIn : α ↪ List Bool} (A : ℕ)
    {numStates init accept : α → ℕ} {step : α → ℕ → ℕ → ℕ}
    (hnum : ComputableInPolyTime numStates encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encUnary)
    (hacc : ComputableInPolyTime accept encIn encUnary)
    (hstep : ∀ c ∈ List.range A,
      ComputableInPolyTime (fun p : α × ℕ => step p.1 p.2 c) (encPair encIn encUnary) encUnary) :
    ComputableInPolyTime
      (fun x => mkSingleAcceptDFA (numStates x) (init x) (accept x) (step x) A)
      encIn encSingleAcceptDFA := by
  have hnumB : ComputableInPolyTime numStates encIn encNat := unary_to_binary.comp hnum
  have hinitB : ComputableInPolyTime init encIn encNat := unary_to_binary.comp hinit
  have haccB : ComputableInPolyTime accept encIn encNat := unary_to_binary.comp hacc
  have hrows : ComputableInPolyTime (fun x => List.range (numStates x)) encIn (encList encUnary) :=
    range.comp hnum
  have hrowStep : ComputableInPolyTime
      (fun p : α × ℕ => (List.range A).map fun c => step p.1 p.2 c)
      (encPair encIn encUnary) (encList encNat) :=
    mapConst (List.range A) fun c hc => unary_to_binary.comp (hstep c hc)
  have htab : ComputableInPolyTime
      (fun x => (List.range (numStates x)).map fun q => (List.range A).map fun c => step x q c)
      encIn encNatTable :=
    (mapWithInput hrows hrowStep).of_enc_eq fun _ => rfl
  exact (encSingleAcceptDFA_mk_polyTime hnumB hinitB haccB htab).of_enc_eq fun x => rfl

end PaperLib
