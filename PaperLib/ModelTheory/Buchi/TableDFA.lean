module

public import PaperLib.ModelTheory.Buchi.Automata
public import Mathlib.Computability.Primrec.List

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Computability.Primrec.Bitwise

/-!
# Executable Transition-Table DFAs (`TableDFA`) and Primitive-Recursive Closure

This module introduces `FirstOrder.Buchi.TableDFA`, a `Primcodable`, computable transition-table
representation of deterministic finite automata over base-`p` digit tuples `Fin k → Fin p`,
together with primitive-recursive closure operations (`falsum`, `compl`, `prodOp`, `prodInter`,
`prodUnion`, `impProd`, `reindex`, `projectLast`), coordinate-lifting combinators (`liftSkipK`,
`liftSkipKMid`, `liftSkipKLast`), at-most-3-state atomic relation tables (`eqCoord`, `zeroLast`,
`succRelLast`, `vpRelLast`, `addRelLast`), and term-graph combinators (`unaryOp`, `unarySucc`,
`unaryVp`, etc.), establishing exact validity (`TableDFA.Valid`) and semantic equivalence to
`DFA (Fin k → Fin p) (Fin D.numStates)` and `Nat.buchiLanguage p`.
-/

public section

namespace FirstOrder.Buchi

/-! ### 1. Little-Endian Base-`p` Digit-Tuple Encoding -/

/-- Little-endian base-`p` encoding of a digit tuple `v : Fin k → Fin p`. -/
def tupleCode (p : ℕ) {k : ℕ} (v : Fin k → Fin p) : ℕ := ∑ i : Fin k, (v i).val * p ^ i.val
theorem tupleCode_def (p : ℕ) {k : ℕ} (v : Fin k → Fin p) :
    tupleCode p v = ∑ i : Fin k, (v i).val * p ^ i.val := by rfl
@[simp, grind =] theorem tupleCode_zero (p : ℕ) (v : Fin 0 → Fin p) : tupleCode p v = 0 := by
  simp [tupleCode]
@[simp, grind =] theorem tupleCode_snoc (p : ℕ) {k : ℕ} (v : Fin k → Fin p) (b : Fin p) :
    tupleCode p (Fin.snoc v b) = tupleCode p v + b.val * p ^ k := by
  simp only [tupleCode, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last]
private lemma tupleCode_eq_init_snoc (p : ℕ) {k : ℕ} (v : Fin (k + 1) → Fin p) :
    tupleCode p v = tupleCode p (Fin.init v) + (v (Fin.last k)).val * p ^ k := by
  conv_lhs => rw [← Fin.snoc_init_self v, tupleCode_snoc]
theorem tupleCode_lt {p k : ℕ} (_hp : 0 < p) (v : Fin k → Fin p) : tupleCode p v < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tupleCode_eq_init_snoc, pow_succ']
    have h1 := ih (Fin.init v); have h2 := (v (Fin.last k)).isLt; nlinarith
theorem tupleCode_init {p k : ℕ} (hp : 0 < p) (v : Fin (k + 1) → Fin p) :
    tupleCode p (Fin.init v) = tupleCode p v % p ^ k := by
  rw [tupleCode_eq_init_snoc, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (tupleCode_lt hp (Fin.init v))]
theorem tupleCode_last {p k : ℕ} (hp : 0 < p) (v : Fin (k + 1) → Fin p) :
    (v (Fin.last k)).val = tupleCode p v / p ^ k := by
  rw [tupleCode_eq_init_snoc, Nat.add_mul_div_right _ _ (Nat.pow_pos hp),
    Nat.div_eq_of_lt (tupleCode_lt hp (Fin.init v)), Nat.zero_add]
theorem tupleCode_digit {p k : ℕ} (hp : 0 < p) (v : Fin k → Fin p) (i : Fin k) :
    (tupleCode p v / p ^ i.val) % p = (v i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.lastCases with
    | last => rw [Fin.val_last, ← tupleCode_last hp v, Nat.mod_eq_of_lt (v (Fin.last k)).isLt]
    | cast j =>
      have hpow : p ^ k = p * p ^ (k - j.val - 1) * p ^ j.val := by
        have := j.isLt; rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      rw [Fin.val_castSucc, tupleCode_eq_init_snoc, hpow, ← mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.pow_pos hp), mul_left_comm, Nat.add_mul_mod_self_left,
        ih (Fin.init v) j]; rfl
theorem tupleCode_injective {p k : ℕ} (hp : 0 < p) :
    Function.Injective (tupleCode p (k := k)) := fun v₁ v₂ h ↦ by
  funext i; ext; rw [← tupleCode_digit hp v₁ i, ← tupleCode_digit hp v₂ i, h]
@[simp, grind =] theorem tupleCode_const_zero {p k : ℕ} (hp : 0 < p) :
    tupleCode p (fun _ : Fin k ↦ (⟨0, hp⟩ : Fin p)) = 0 := by simp [tupleCode]

/-! ### 2. `TableDFA` Carrier, `Primcodable`, and `toDFA` -/

/-- Executable transition-table DFA over base-`p` digit-tuple codes `0, ..., p ^ k - 1`. -/
@[ext]
structure TableDFA where
  /-- Number of states `0, ..., numStates - 1`. -/
  numStates : ℕ
  /-- Index of the initial state. -/
  start : ℕ
  /-- Boolean acceptance flag for each state index. -/
  accept : List Bool
  /-- Transition table: `step[s][a]` is the successor state from `s` on symbol code `a`. -/
  step : List (List ℕ)
  deriving DecidableEq

/-- Canonical equivalence between `TableDFA` and its tuple of fields. -/
def TableDFA.equivProd : TableDFA ≃ ℕ × ℕ × List Bool × List (List ℕ) where
  toFun D := (D.numStates, D.start, D.accept, D.step)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv D := by cases D; rfl
  right_inv x := by rcases x with ⟨_, _, _, _⟩; rfl
@[simp, grind =] theorem TableDFA.equivProd_apply (D : TableDFA) :
    D.equivProd = (D.numStates, D.start, D.accept, D.step) := by rfl
@[simp, grind =] theorem TableDFA.equivProd_symm_apply (x : ℕ × ℕ × List Bool × List (List ℕ)) :
    TableDFA.equivProd.symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ := by rfl
/-- Canonical `Primcodable` instance for `TableDFA`. -/
instance instPrimcodableTableDFA : Primcodable TableDFA :=
  Primcodable.ofEquiv _ TableDFA.equivProd
private lemma primrec_equiv : Primrec TableDFA.equivProd :=
  Primrec.of_equiv (e := TableDFA.equivProd)
theorem TableDFA.primrec_mk :
    Primrec (fun x : ℕ × ℕ × List Bool × List (List ℕ) ↦
      TableDFA.mk x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (Primrec.of_equiv_symm (e := TableDFA.equivProd)).of_eq fun _ ↦ rfl
theorem TableDFA.primrec_numStates : Primrec TableDFA.numStates :=
  (Primrec.fst.comp primrec_equiv).of_eq fun _ ↦ rfl
theorem TableDFA.primrec_start : Primrec TableDFA.start :=
  ((Primrec.fst.comp Primrec.snd).comp primrec_equiv).of_eq fun _ ↦ rfl
theorem TableDFA.primrec_accept : Primrec TableDFA.accept :=
  ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp primrec_equiv).of_eq fun _ ↦ rfl
theorem TableDFA.primrec_step : Primrec TableDFA.step :=
  ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp primrec_equiv).of_eq fun _ ↦ rfl

/-- Totalized transition lookup `(D.step.getD s []).getD a 0`. -/
def TableDFA.stepAt (D : TableDFA) (s a : ℕ) : ℕ := (D.step.getD s []).getD a 0
/-- Totalized acceptance lookup `D.accept.getD s false`. -/
def TableDFA.acceptAt (D : TableDFA) (s : ℕ) : Bool := D.accept.getD s false
/-- Computable test for whether `D` accepts the empty word. -/
def TableDFA.acceptsEmpty (D : TableDFA) : Bool := D.acceptAt D.start
theorem TableDFA.stepAt_def (D : TableDFA) (s a : ℕ) :
    D.stepAt s a = (D.step.getD s []).getD a 0 := by rfl
theorem TableDFA.acceptAt_def (D : TableDFA) (s : ℕ) :
    D.acceptAt s = D.accept.getD s false := by rfl
theorem TableDFA.acceptsEmpty_def (D : TableDFA) : D.acceptsEmpty = D.acceptAt D.start := by rfl
theorem TableDFA.primrec_stepAt :
    Primrec (fun x : TableDFA × ℕ × ℕ ↦ x.1.stepAt x.2.1 x.2.2) :=
  ((Primrec.list_getD 0).comp ((Primrec.list_getD ([] : List ℕ)).comp
    (TableDFA.primrec_step.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).of_eq fun _ ↦ rfl
theorem TableDFA.primrec_acceptAt : Primrec₂ TableDFA.acceptAt :=
  ((Primrec.list_getD false).comp
    (TableDFA.primrec_accept.comp Primrec.fst) Primrec.snd).to₂.of_eq fun _ _ ↦ rfl
theorem TableDFA.primrec_acceptsEmpty : Primrec TableDFA.acceptsEmpty :=
  (TableDFA.primrec_acceptAt.comp Primrec.id TableDFA.primrec_start).of_eq fun _ ↦ rfl

/-- Well-formedness predicate for a `TableDFA` over base `p` and arity `k`. -/
def TableDFA.Valid (p k : ℕ) (D : TableDFA) : Prop :=
  0 < D.numStates ∧ D.start < D.numStates ∧ D.accept.length = D.numStates ∧
    D.step.length = D.numStates ∧ ∀ s < D.numStates,
      (D.step.getD s []).length = p ^ k ∧ ∀ a < p ^ k, D.stepAt s a < D.numStates

theorem TableDFA.valid_iff (p k : ℕ) (D : TableDFA) :
    D.Valid p k ↔ 0 < D.numStates ∧ D.start < D.numStates ∧ D.accept.length = D.numStates ∧
      D.step.length = D.numStates ∧ ∀ s < D.numStates, (D.step.getD s []).length = p ^ k ∧
        ∀ a < p ^ k, D.stepAt s a < D.numStates := by rfl
theorem TableDFA.Valid.numStates_pos {p k : ℕ} {D : TableDFA} (hD : D.Valid p k) :
    0 < D.numStates := hD.1
theorem TableDFA.Valid.start_lt {p k : ℕ} {D : TableDFA} (hD : D.Valid p k) :
    D.start < D.numStates := hD.2.1
theorem TableDFA.Valid.accept_length {p k : ℕ} {D : TableDFA} (hD : D.Valid p k) :
    D.accept.length = D.numStates := hD.2.2.1
theorem TableDFA.Valid.step_length {p k : ℕ} {D : TableDFA} (hD : D.Valid p k) :
    D.step.length = D.numStates := hD.2.2.2.1
theorem TableDFA.Valid.row_length {p k : ℕ} {D : TableDFA} (hD : D.Valid p k)
    {s : ℕ} (hs : s < D.numStates) : (D.step.getD s []).length = p ^ k := (hD.2.2.2.2 s hs).1
theorem TableDFA.Valid.stepAt_lt {p k : ℕ} {D : TableDFA} (hD : D.Valid p k)
    {s a : ℕ} (hs : s < D.numStates) (ha : a < p ^ k) : D.stepAt s a < D.numStates :=
  (hD.2.2.2.2 s hs).2 a ha

/-- Converts a valid `TableDFA` (`0 < p`) to a Mathlib `DFA (Fin k → Fin p) (Fin D.numStates)`. -/
def TableDFA.toDFA {p k : ℕ} (hp : 0 < p) {D : TableDFA} (hD : D.Valid p k) :
    DFA (Fin k → Fin p) (Fin D.numStates) where
  step s v := ⟨D.stepAt s.val (tupleCode p v), hD.stepAt_lt s.isLt (tupleCode_lt hp v)⟩
  start := ⟨D.start, hD.start_lt⟩
  accept := {s | D.acceptAt s.val = true}

theorem TableDFA.toDFA_def {p k : ℕ} (hp : 0 < p) {D : TableDFA} (hD : D.Valid p k) :
    D.toDFA hp hD = {
      step := fun s v ↦ ⟨D.stepAt s.val (tupleCode p v), hD.stepAt_lt s.isLt (tupleCode_lt hp v)⟩
      start := ⟨D.start, hD.start_lt⟩
      accept := {s | D.acceptAt s.val = true} } := by rfl
@[simp, grind =] theorem TableDFA.toDFA_start {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p k) : (D.toDFA hp hD).start = ⟨D.start, hD.start_lt⟩ := by rfl
@[simp, grind =] theorem TableDFA.toDFA_step {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p k) (s : Fin D.numStates) (v : Fin k → Fin p) :
    (D.toDFA hp hD).step s v =
      ⟨D.stepAt s.val (tupleCode p v), hD.stepAt_lt s.isLt (tupleCode_lt hp v)⟩ := by rfl
@[simp, grind =] theorem TableDFA.mem_toDFA_accept_iff {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p k) (s : Fin D.numStates) :
    s ∈ (D.toDFA hp hD).accept ↔ D.acceptAt s.val = true := by rfl
theorem TableDFA.acceptsEmpty_eq_true_iff {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p k) : D.acceptsEmpty = true ↔ [] ∈ (D.toDFA hp hD).accepts := by
  simp [TableDFA.acceptsEmpty, DFA.mem_accepts]

/-! ### 3. Private Helpers -/

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; simp

private lemma getD_replicate {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; simp

private lemma stepAt_row0 (n st : ℕ) (acc : List Bool) (r0 : List ℕ) (rs : List (List ℕ))
    (a : ℕ) : (⟨n, st, acc, r0 :: rs⟩ : TableDFA).stepAt 0 a = r0.getD a 0 := rfl
private lemma stepAt_row1 (n st : ℕ) (acc : List Bool) (r0 r1 : List ℕ) (rs : List (List ℕ))
    (a : ℕ) : (⟨n, st, acc, r0 :: r1 :: rs⟩ : TableDFA).stepAt 1 a = r1.getD a 0 := rfl
private lemma stepAt_row2 (n st : ℕ) (acc : List Bool) (r0 r1 r2 : List ℕ) (rs : List (List ℕ))
    (a : ℕ) : (⟨n, st, acc, r0 :: r1 :: r2 :: rs⟩ : TableDFA).stepAt 2 a = r2.getD a 0 := rfl

private lemma tupleCode_init_three {p k : ℕ} (hp : 0 < p) (v : Fin (k + 3) → Fin p) :
    tupleCode p v % p ^ k = tupleCode p (Fin.init (Fin.init (Fin.init v))) := by
  rw [tupleCode_init hp (Fin.init (Fin.init v)), tupleCode_init hp (Fin.init v),
    tupleCode_init hp v, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega)),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))]

private lemma primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Primrec n) (hx : Primrec x) :
    Primrec (fun a ↦ List.replicate (n a) (x a)) :=
  (Primrec.nat_iterate hn (Primrec.const [])
    (Primrec.list_cons.comp (hx.comp Primrec.fst) Primrec.snd).to₂).of_eq fun a ↦ by
      induction n a with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) :=
  (Primrec.list_foldr hf (Primrec.const false) (Primrec.or.comp
    (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
      induction f a with | nil => rfl | cons x xs ih => simp [List.any_cons, ih]

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).filter (p a)) :=
  (Primrec.listFilterMap hf (Primrec.cond hp (Primrec.option_some.comp Primrec.snd)
    (Primrec.const none)).to₂).of_eq fun a ↦ by
    induction f a with
    | nil => rfl
    | cons b l ih =>
      dsimp only; cases h : p a b <;>
        simp only [List.filterMap_cons, List.filter_cons, h, Bool.cond_true, Bool.cond_false]
      exacts [ih, congrArg (b :: ·) ih]

private lemma primrec_powOffset (c : ℕ) : Primrec (fun x : ℕ × ℕ ↦ x.1 ^ (x.2 + c)) :=
  Primrec.nat_pow.comp Primrec.fst (Primrec.nat_add.comp Primrec.snd (Primrec.const c))
private lemma primrec_divPowOffset (c : ℕ) :
    Primrec (fun y : (ℕ × ℕ) × ℕ ↦ y.2 / y.1.1 ^ (y.1.2 + c)) :=
  Primrec.nat_div.comp Primrec.snd ((primrec_powOffset c).comp Primrec.fst)
private lemma primrec_digitAtOffset (c : ℕ) :
    Primrec (fun y : (ℕ × ℕ) × ℕ ↦ (y.2 / y.1.1 ^ (y.1.2 + c)) % y.1.1) :=
  Primrec.nat_mod.comp (primrec_divPowOffset c) (Primrec.fst.comp Primrec.fst)
private lemma primrec_rowFromPow (c : ℕ) {f : (ℕ × ℕ) → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec (fun x : ℕ × ℕ ↦ (List.range (x.1 ^ (x.2 + c))).map (f x)) :=
  Primrec.list_map (Primrec.list_range.comp (primrec_powOffset c)) hf

private lemma primrec_table {α : Type*} [Primcodable α] (n st : ℕ) (acc : List Bool)
    {fs : α → List (List ℕ)} (hfs : Primrec fs) :
    Primrec (fun x ↦ (⟨n, st, acc, fs x⟩ : TableDFA)) :=
  (TableDFA.primrec_mk.comp (Primrec.pair (Primrec.const n) (Primrec.pair (Primrec.const st)
    (Primrec.pair (Primrec.const acc) hfs)))).of_eq fun _ ↦ rfl
private lemma primrec_table2 {f0 f1 : (ℕ × ℕ) → List ℕ} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x : ℕ × ℕ ↦ (⟨2, 0, [true, false], [f0 x, f1 x]⟩ : TableDFA)) :=
  primrec_table 2 0 [true, false] (Primrec.list_cons.comp h0
    (Primrec.list_cons.comp h1 (Primrec.const [])))
private lemma primrec_table3 (st : ℕ) (acc : List Bool) {f0 f1 f2 : (ℕ × ℕ) → List ℕ}
    (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2) :
    Primrec (fun x : ℕ × ℕ ↦ (⟨3, st, acc, [f0 x, f1 x, f2 x]⟩ : TableDFA)) :=
  primrec_table 3 st acc (Primrec.list_cons.comp h0
    (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.const []))))

private lemma valid_twoRow {p k' : ℕ} {acc : List Bool} (hacc : acc.length = 2)
    {r0 : List ℕ} (hr0len : r0.length = p ^ k') (hr0 : ∀ a < p ^ k', r0.getD a 0 < 2) :
    TableDFA.Valid p k' ⟨2, 0, acc, [r0, List.replicate (p ^ k') 1]⟩ := by
  refine ⟨Nat.zero_lt_two, Nat.zero_lt_two, hacc, rfl, fun s hs ↦ ?_⟩
  dsimp at hs; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact ⟨by simp [hr0len], fun a ha ↦ by rw [stepAt_row0]; exact hr0 a ha⟩
  · exact ⟨by simp, fun a ha ↦ by rw [stepAt_row1, getD_replicate _ _ _ ha]; exact Nat.one_lt_two⟩

private lemma valid_threeRow {p k' st : ℕ} {acc : List Bool} (hst : st < 3)
    (hacc : acc.length = 3) {r0 r1 r2 : List ℕ}
    (hl0 : r0.length = p ^ k') (h0 : ∀ a < p ^ k', r0.getD a 0 < 3)
    (hl1 : r1.length = p ^ k') (h1 : ∀ a < p ^ k', r1.getD a 0 < 3)
    (hl2 : r2.length = p ^ k') (h2 : ∀ a < p ^ k', r2.getD a 0 < 3) :
    TableDFA.Valid p k' ⟨3, st, acc, [r0, r1, r2]⟩ := by
  refine ⟨(by decide : 0 < 3), hst, hacc, rfl, fun s hs ↦ ?_⟩
  dsimp at hs; rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · exact ⟨by simp [hl0], fun a ha ↦ by rw [stepAt_row0]; exact h0 a ha⟩
  · exact ⟨by simp [hl1], fun a ha ↦ by rw [stepAt_row1]; exact h1 a ha⟩
  · exact ⟨by simp [hl2], fun a ha ↦ by rw [stepAt_row2]; exact h2 a ha⟩

private lemma accepts_toDFA_eq_of_eq {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA} (heq : D₁ = D₂)
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) :
    (D₁.toDFA hp h₁).accepts = (D₂.toDFA hp h₂).accepts := by subst heq; rfl

private lemma accepts_eq_comap {p k' m N : ℕ} (hp0 : 0 < p) {D : TableDFA} (hD : D.Valid p k')
    (M : DFA (Fin m → Fin p) (Fin N)) (g : (Fin k' → Fin p) → Fin m → Fin p)
    (hstart : D.start = M.start.val) (hacc : ∀ s : Fin N, D.acceptAt s.val = true ↔ s ∈ M.accept)
    (hstep : ∀ (s : Fin N) (v : Fin k' → Fin p),
      D.stepAt s.val (tupleCode p v) = (M.step s (g v)).val) :
    (D.toDFA hp0 hD).accepts = (M.comap g).accepts := by
  have hev (s : Fin D.numStates) (q : Fin N) (w : List (Fin k' → Fin p)) (hsq : s.val = q.val) :
      ((D.toDFA hp0 hD).evalFrom s w).val = (M.evalFrom q (w.map g)).val := by
    induction w generalizing s q with
    | nil => exact hsq
    | cons v w ih => exact ih _ _ (by
        change D.stepAt s.val (tupleCode p v) = _; rw [hsq]; exact hstep q v)
  ext w; simp only [DFA.mem_accepts, DFA.eval_comap]
  change D.acceptAt ((D.toDFA hp0 hD).evalFrom (D.toDFA hp0 hD).start w).val = true ↔ _
  rw [hev _ M.start w hstart]; exact hacc _

private lemma accepts_eq_comap_buchi {p k' m N : ℕ} (hp0 : 0 < p) {D : TableDFA}
    (hD : D.Valid p k') (M : DFA (Fin m → Fin p) (Fin N))
    (g : (Fin k' → Fin p) → Fin m → Fin p) (hstart : D.start = M.start.val)
    (hacc : ∀ s : Fin N, D.acceptAt s.val = true ↔ s ∈ M.accept)
    (hstep : ∀ (s : Fin N) (v : Fin k' → Fin p),
      D.stepAt s.val (tupleCode p v) = (M.step s (g v)).val)
    {A : Set (Fin m → ℕ)} (hM : M.accepts = Nat.buchiLanguage p A) {B : Set (Fin k' → ℕ)}
    (hAB : ∀ w : List (Fin k' → Fin p),
      Nat.evalTupleWord p (w.map g) ∈ A ↔ Nat.evalTupleWord p w ∈ B) :
    (D.toDFA hp0 hD).accepts = Nat.buchiLanguage p B := by
  rw [accepts_eq_comap hp0 hD M g hstart hacc hstep]; ext w
  simp only [DFA.mem_accepts, DFA.eval_comap]; change M.eval (w.map g) ∈ M.accept ↔ _
  rw [← DFA.mem_accepts, hM, Nat.mem_buchiLanguage_iff, Nat.mem_buchiLanguage_iff, hAB w]

/-! ### 4. Core Closure Operations (`falsum`, `compl`, `prodOp`, `reindex`, `projectLast`) -/

/-- One-state empty-language `TableDFA` over base `p` and arity `k`. -/
def TableDFA.falsum (p k : ℕ) : TableDFA := ⟨1, 0, [false], [List.replicate (p ^ k) 0]⟩

theorem TableDFA.falsum_def (p k : ℕ) :
    TableDFA.falsum p k = ⟨1, 0, [false], [List.replicate (p ^ k) 0]⟩ := by rfl
theorem TableDFA.primrec_falsum : Primrec₂ TableDFA.falsum :=
  (primrec_table 1 0 [false] (Primrec.list_cons.comp
    (primrec_list_replicate (Primrec.nat_pow.comp Primrec.fst Primrec.snd) (Primrec.const 0))
    (Primrec.const []))).to₂.of_eq fun _ _ ↦ rfl
theorem TableDFA.valid_falsum (p k : ℕ) : (TableDFA.falsum p k).Valid p k := by
  rw [falsum_def]; refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, rfl, rfl, fun s hs ↦ ?_⟩
  dsimp at hs; obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
  exact ⟨by simp, fun a ha ↦ by rw [stepAt_row0, getD_replicate _ _ _ ha]; exact Nat.zero_lt_one⟩
@[simp, grind =] theorem TableDFA.accepts_falsum {p k : ℕ} (hp : 0 < p)
    {h : (TableDFA.falsum p k).Valid p k} : ((TableDFA.falsum p k).toDFA hp h).accepts = 0 := by
  ext w; rw [DFA.mem_accepts, mem_toDFA_accept_iff]
  have hs : (((TableDFA.falsum p k).toDFA hp h).eval w).val = 0 :=
    Nat.lt_one_iff.mp (((TableDFA.falsum p k).toDFA hp h).eval w).isLt
  rw [hs, acceptAt_def, falsum_def]; simp

/-- Complement `TableDFA` obtained by flipping every state's acceptance bit. -/
def TableDFA.compl (D : TableDFA) : TableDFA := ⟨D.numStates, D.start, D.accept.map (! ·), D.step⟩

theorem TableDFA.compl_def (D : TableDFA) :
    D.compl = ⟨D.numStates, D.start, D.accept.map (! ·), D.step⟩ := by rfl
@[simp, grind =] theorem TableDFA.compl_numStates (D : TableDFA) :
    D.compl.numStates = D.numStates := by rfl
@[simp, grind =] theorem TableDFA.compl_start (D : TableDFA) : D.compl.start = D.start := by rfl
@[simp, grind =] theorem TableDFA.compl_accept (D : TableDFA) :
    D.compl.accept = D.accept.map (! ·) := by rfl
@[simp, grind =] theorem TableDFA.compl_step (D : TableDFA) : D.compl.step = D.step := by rfl
theorem TableDFA.primrec_compl : Primrec TableDFA.compl :=
  (TableDFA.primrec_mk.comp (Primrec.pair TableDFA.primrec_numStates
    (Primrec.pair TableDFA.primrec_start (Primrec.pair
      (Primrec.list_map TableDFA.primrec_accept (Primrec.not.comp Primrec.snd).to₂)
      TableDFA.primrec_step)))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_compl {p k : ℕ} {D : TableDFA} (hD : D.Valid p k) : D.compl.Valid p k :=
  ⟨hD.numStates_pos, hD.start_lt, by simp [hD.accept_length], hD.step_length,
    fun s hs ↦ ⟨hD.row_length hs, fun a ha ↦ hD.stepAt_lt hs ha⟩⟩

theorem TableDFA.accepts_compl {p k : ℕ} (hp : 0 < p) {D : TableDFA} (hD : D.Valid p k)
    {hDc : D.compl.Valid p k} : (D.compl.toDFA hp hDc).accepts = (D.toDFA hp hD).acceptsᶜ := by
  have hev (s : Fin D.numStates) w : ((D.compl.toDFA hp hDc).evalFrom ⟨s.val, s.isLt⟩ w).val =
      ((D.toDFA hp hD).evalFrom s w).val := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      exact ih ⟨D.stepAt s.val (tupleCode p a), hD.stepAt_lt s.isLt (tupleCode_lt hp a)⟩
  ext w; have hlt : ((D.toDFA hp hD).eval w).val < D.accept.length :=
    hD.accept_length.symm ▸ ((D.toDFA hp hD).eval w).isLt
  change D.compl.acceptAt ((D.compl.toDFA hp hDc).eval w).val = true ↔
    ¬ D.acceptAt ((D.toDFA hp hD).eval w).val = true
  rw [show ((D.compl.toDFA hp hDc).eval w).val = ((D.toDFA hp hD).eval w).val from
      hev (D.toDFA hp hD).start w,
    acceptAt_def, acceptAt_def, compl_accept, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]; simp

/-- Synchronous product `TableDFA` parameterized by a Boolean acceptance combiner `op`. -/
def TableDFA.prodOp (op : Bool → Bool → Bool) (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA where
  numStates := D₁.numStates * D₂.numStates
  start := D₁.start * D₂.numStates + D₂.start
  accept := (List.range (D₁.numStates * D₂.numStates)).map fun s ↦
    op (D₁.acceptAt (s / D₂.numStates)) (D₂.acceptAt (s % D₂.numStates))
  step := (List.range (D₁.numStates * D₂.numStates)).map fun s ↦ (List.range (p ^ k)).map fun a ↦
    D₁.stepAt (s / D₂.numStates) a * D₂.numStates + D₂.stepAt (s % D₂.numStates) a

theorem TableDFA.prodOp_def (op : Bool → Bool → Bool) (p k : ℕ) (D₁ D₂ : TableDFA) :
    TableDFA.prodOp op p k D₁ D₂ = ⟨D₁.numStates * D₂.numStates,
      D₁.start * D₂.numStates + D₂.start, (List.range (D₁.numStates * D₂.numStates)).map
        (fun s ↦ op (D₁.acceptAt (s / D₂.numStates)) (D₂.acceptAt (s % D₂.numStates))),
      (List.range (D₁.numStates * D₂.numStates)).map (fun s ↦ (List.range (p ^ k)).map fun a ↦
        D₁.stepAt (s / D₂.numStates) a * D₂.numStates +
          D₂.stepAt (s % D₂.numStates) a)⟩ := by rfl
@[simp, grind =] theorem TableDFA.prodOp_numStates (op : Bool → Bool → Bool) (p k : ℕ)
    (D₁ D₂ : TableDFA) : (TableDFA.prodOp op p k D₁ D₂).numStates = D₁.numStates * D₂.numStates :=
  by rfl
@[simp, grind =] theorem TableDFA.prodOp_start (op : Bool → Bool → Bool) (p k : ℕ)
    (D₁ D₂ : TableDFA) :
    (TableDFA.prodOp op p k D₁ D₂).start = D₁.start * D₂.numStates + D₂.start := by rfl
private theorem TableDFA.prodOp_accept (op : Bool → Bool → Bool) (p k : ℕ) (D₁ D₂ : TableDFA) :
    (TableDFA.prodOp op p k D₁ D₂).accept = (List.range (D₁.numStates * D₂.numStates)).map
      fun s ↦ op (D₁.acceptAt (s / D₂.numStates)) (D₂.acceptAt (s % D₂.numStates)) := by rfl
private theorem TableDFA.prodOp_step (op : Bool → Bool → Bool) (p k : ℕ) (D₁ D₂ : TableDFA) :
    (TableDFA.prodOp op p k D₁ D₂).step =
      (List.range (D₁.numStates * D₂.numStates)).map fun s ↦ (List.range (p ^ k)).map fun a ↦
        D₁.stepAt (s / D₂.numStates) a * D₂.numStates + D₂.stepAt (s % D₂.numStates) a := by rfl

theorem TableDFA.primrec_prodOp (op : Bool → Bool → Bool) :
    Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦
      TableDFA.prodOp op x.1.1 x.1.2 x.2.1 x.2.2) :=
  let hD₁ : Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦ x.2.1) :=
    Primrec.fst.comp Primrec.snd
  let hD₂ : Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦ x.2.2) :=
    Primrec.snd.comp Primrec.snd
  let hN₂ := TableDFA.primrec_numStates.comp hD₂
  let hN := Primrec.nat_mul.comp (TableDFA.primrec_numStates.comp hD₁) hN₂
  let hstart := Primrec.nat_add.comp (Primrec.nat_mul.comp (TableDFA.primrec_start.comp hD₁) hN₂)
    (TableDFA.primrec_start.comp hD₂)
  let hacc := Primrec.list_map (Primrec.list_range.comp hN) ((Primrec.dom_bool₂ op).comp
    (TableDFA.primrec_acceptAt.comp (hD₁.comp Primrec.fst)
      (Primrec.nat_div.comp Primrec.snd (hN₂.comp Primrec.fst)))
    (TableDFA.primrec_acceptAt.comp (hD₂.comp Primrec.fst)
      (Primrec.nat_mod.comp Primrec.snd (hN₂.comp Primrec.fst)))).to₂
  let hf : Primrec (fun y : (((ℕ × ℕ) × (TableDFA × TableDFA)) × ℕ) × ℕ ↦ y.1.1) :=
    Primrec.fst.comp Primrec.fst
  let hs1 := TableDFA.primrec_stepAt.comp (Primrec.pair (hD₁.comp hf) (Primrec.pair
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (hN₂.comp hf)) Primrec.snd))
  let hs2 := TableDFA.primrec_stepAt.comp (Primrec.pair (hD₂.comp hf) (Primrec.pair
    (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (hN₂.comp hf)) Primrec.snd))
  let hpow := Primrec.nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  let hrow := (Primrec.list_map (Primrec.list_range.comp (hpow.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hs1 (hN₂.comp hf)) hs2).to₂).to₂
  (TableDFA.primrec_mk.comp (Primrec.pair hN (Primrec.pair hstart (Primrec.pair hacc
    (Primrec.list_map (Primrec.list_range.comp hN) hrow))))).of_eq fun _ ↦ rfl

private lemma mul_add_lt_mul {a b N₁ N₂ : ℕ} (ha : a < N₁) (hb : b < N₂) :
    a * N₂ + b < N₁ * N₂ := by have := Nat.mul_le_mul_right N₂ ha; nlinarith

theorem TableDFA.valid_prodOp (op : Bool → Bool → Bool) {p k : ℕ} {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) : (TableDFA.prodOp op p k D₁ D₂).Valid p k := by
  refine ⟨Nat.mul_pos h₁.numStates_pos h₂.numStates_pos, mul_add_lt_mul h₁.start_lt h₂.start_lt,
    by simp [prodOp_accept], by simp [prodOp_step], fun s hs ↦ ?_⟩
  have hrow : (TableDFA.prodOp op p k D₁ D₂).step.getD s [] = (List.range (p ^ k)).map fun a ↦
      D₁.stepAt (s / D₂.numStates) a * D₂.numStates + D₂.stepAt (s % D₂.numStates) a :=
    prodOp_step op p k D₁ D₂ ▸ getD_map_range (D₁.numStates * D₂.numStates) _ _ hs
  refine ⟨by rw [hrow]; simp, fun a ha ↦ ?_⟩
  rw [stepAt_def, hrow, getD_map_range (p ^ k) _ _ ha]
  exact mul_add_lt_mul (h₁.stepAt_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) ha)
    (h₂.stepAt_lt (Nat.mod_lt _ h₂.numStates_pos) ha)

theorem TableDFA.mem_accepts_prodOp_iff (op : Bool → Bool → Bool) {p k : ℕ} (hp : 0 < p)
    {D₁ D₂ : TableDFA} (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k)
    {hP : (TableDFA.prodOp op p k D₁ D₂).Valid p k} (w : List (Fin k → Fin p)) :
    w ∈ ((TableDFA.prodOp op p k D₁ D₂).toDFA hp hP).accepts ↔
      op (D₁.acceptAt ((D₁.toDFA hp h₁).eval w).val)
        (D₂.acceptAt ((D₂.toDFA hp h₂).eval w).val) = true := by
  let P := TableDFA.prodOp op p k D₁ D₂
  let pairSt (s₁ : Fin D₁.numStates) (s₂ : Fin D₂.numStates) : Fin P.numStates :=
    ⟨s₁.val * D₂.numStates + s₂.val, mul_add_lt_mul s₁.isLt s₂.isLt⟩
  have hdm (a : ℕ) {b : ℕ} (hb : b < D₂.numStates) :
      (a * D₂.numStates + b) / D₂.numStates = a ∧ (a * D₂.numStates + b) % D₂.numStates = b :=
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ h₂.numStates_pos,
        Nat.div_eq_of_lt hb, Nat.zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩
  have hev (s₁ : Fin D₁.numStates) (s₂ : Fin D₂.numStates) (u : List (Fin k → Fin p)) :
      (P.toDFA hp hP).evalFrom (pairSt s₁ s₂) u =
        pairSt ((D₁.toDFA hp h₁).evalFrom s₁ u) ((D₂.toDFA hp h₂).evalFrom s₂ u) := by
    induction u generalizing s₁ s₂ with
    | nil => rfl
    | cons v u ih =>
      have hs : (P.toDFA hp hP).step (pairSt s₁ s₂) v =
          pairSt ((D₁.toDFA hp h₁).step s₁ v) ((D₂.toDFA hp h₂).step s₂ v) := Fin.ext (by
        change P.stepAt (s₁.val * D₂.numStates + s₂.val) (tupleCode p v) = _
        rw [stepAt_def, prodOp_step,
          getD_map_range (D₁.numStates * D₂.numStates) _ _ (pairSt s₁ s₂).isLt,
          getD_map_range (p ^ k) _ _ (tupleCode_lt hp v), (hdm _ s₂.isLt).1, (hdm _ s₂.isLt).2]
        rfl)
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, hs, ih]
  have heval : (P.toDFA hp hP).eval w =
      pairSt ((D₁.toDFA hp h₁).eval w) ((D₂.toDFA hp h₂).eval w) :=
    hev ⟨D₁.start, h₁.start_lt⟩ ⟨D₂.start, h₂.start_lt⟩ w
  rw [DFA.mem_accepts, mem_toDFA_accept_iff, heval, acceptAt_def, prodOp_accept]
  change (List.map _ _).getD (((D₁.toDFA hp h₁).eval w).val * D₂.numStates +
    ((D₂.toDFA hp h₂).eval w).val) false = true ↔ _
  rw [getD_map_range (D₁.numStates * D₂.numStates) _ _ (pairSt _ _).isLt,
    (hdm _ ((D₂.toDFA hp h₂).eval w).isLt).1, (hdm _ ((D₂.toDFA hp h₂).eval w).isLt).2]

theorem TableDFA.accepts_prodOp (op : Bool → Bool → Bool) {p k : ℕ} (hp : 0 < p)
    {D₁ D₂ : TableDFA} (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k)
    {hP : (TableDFA.prodOp op p k D₁ D₂).Valid p k} (w : List (Fin k → Fin p)) :
    w ∈ ((TableDFA.prodOp op p k D₁ D₂).toDFA hp hP).accepts ↔
      ∃ b₁ b₂ : Bool, (b₁ = true ↔ w ∈ (D₁.toDFA hp h₁).accepts) ∧
        (b₂ = true ↔ w ∈ (D₂.toDFA hp h₂).accepts) ∧ op b₁ b₂ = true := by
  rw [TableDFA.mem_accepts_prodOp_iff op hp h₁ h₂]
  simp only [DFA.mem_accepts, mem_toDFA_accept_iff]
  exact ⟨fun h ↦ ⟨_, _, Iff.rfl, Iff.rfl, h⟩,
    fun ⟨b₁, b₂, hb₁, hb₂, hop⟩ ↦ by rwa [← Bool.eq_iff_iff.mpr hb₁, ← Bool.eq_iff_iff.mpr hb₂]⟩

/-- Synchronous intersection `TableDFA`. -/
def TableDFA.prodInter (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA :=
  TableDFA.prodOp (· && ·) p k D₁ D₂
theorem TableDFA.prodInter_def (p k : ℕ) (D₁ D₂ : TableDFA) :
    TableDFA.prodInter p k D₁ D₂ = TableDFA.prodOp (· && ·) p k D₁ D₂ := by rfl
theorem TableDFA.primrec_prodInter :
    Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦
      TableDFA.prodInter x.1.1 x.1.2 x.2.1 x.2.2) := TableDFA.primrec_prodOp (· && ·)
theorem TableDFA.valid_prodInter {p k : ℕ} {D₁ D₂ : TableDFA} (h₁ : D₁.Valid p k)
    (h₂ : D₂.Valid p k) : (TableDFA.prodInter p k D₁ D₂).Valid p k :=
  TableDFA.valid_prodOp (· && ·) h₁ h₂
theorem TableDFA.accepts_prodInter {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) {hP : (TableDFA.prodInter p k D₁ D₂).Valid p k} :
    ((TableDFA.prodInter p k D₁ D₂).toDFA hp hP).accepts =
      (D₁.toDFA hp h₁).accepts ⊓ (D₂.toDFA hp h₂).accepts := by
  ext w; exact (TableDFA.mem_accepts_prodOp_iff (· && ·) hp h₁ h₂ w).trans Bool.and_eq_true_iff

private lemma accepts_prodInter_buchi {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) {A B : Set (Fin k → ℕ)}
    (hA : (D₁.toDFA hp h₁).accepts = Nat.buchiLanguage p A)
    (hB : (D₂.toDFA hp h₂).accepts = Nat.buchiLanguage p B) :
    ((TableDFA.prodInter p k D₁ D₂).toDFA hp (TableDFA.valid_prodInter h₁ h₂)).accepts =
      Nat.buchiLanguage p (A ∩ B) := by
  rw [TableDFA.accepts_prodInter hp h₁ h₂, hA, hB, Nat.buchiLanguage_inter]

/-- Synchronous union `TableDFA`. -/
def TableDFA.prodUnion (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA :=
  TableDFA.prodOp (· || ·) p k D₁ D₂
theorem TableDFA.prodUnion_def (p k : ℕ) (D₁ D₂ : TableDFA) :
    TableDFA.prodUnion p k D₁ D₂ = TableDFA.prodOp (· || ·) p k D₁ D₂ := by rfl
theorem TableDFA.primrec_prodUnion :
    Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦
      TableDFA.prodUnion x.1.1 x.1.2 x.2.1 x.2.2) := TableDFA.primrec_prodOp (· || ·)
theorem TableDFA.valid_prodUnion {p k : ℕ} {D₁ D₂ : TableDFA} (h₁ : D₁.Valid p k)
    (h₂ : D₂.Valid p k) : (TableDFA.prodUnion p k D₁ D₂).Valid p k :=
  TableDFA.valid_prodOp (· || ·) h₁ h₂
theorem TableDFA.accepts_prodUnion {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) {hP : (TableDFA.prodUnion p k D₁ D₂).Valid p k} :
    ((TableDFA.prodUnion p k D₁ D₂).toDFA hp hP).accepts =
      (D₁.toDFA hp h₁).accepts + (D₂.toDFA hp h₂).accepts := by
  ext w; rw [_root_.Language.mem_add]
  exact (TableDFA.mem_accepts_prodOp_iff (· || ·) hp h₁ h₂ w).trans Bool.or_eq_true_iff

/-- Synchronous implication `TableDFA` accepting `{w | w ∈ L₁ → w ∈ L₂}`. -/
def TableDFA.impProd (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA :=
  TableDFA.prodOp (fun a b ↦ !a || b) p k D₁ D₂
theorem TableDFA.impProd_def (p k : ℕ) (D₁ D₂ : TableDFA) :
    TableDFA.impProd p k D₁ D₂ = TableDFA.prodOp (fun a b ↦ !a || b) p k D₁ D₂ := by rfl
theorem TableDFA.primrec_impProd :
    Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦
      TableDFA.impProd x.1.1 x.1.2 x.2.1 x.2.2) := TableDFA.primrec_prodOp (fun a b ↦ !a || b)
theorem TableDFA.valid_impProd {p k : ℕ} {D₁ D₂ : TableDFA} (h₁ : D₁.Valid p k)
    (h₂ : D₂.Valid p k) : (TableDFA.impProd p k D₁ D₂).Valid p k :=
  TableDFA.valid_prodOp (fun a b ↦ !a || b) h₁ h₂
theorem TableDFA.accepts_impProd {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) {hP : (TableDFA.impProd p k D₁ D₂).Valid p k} :
    ((TableDFA.impProd p k D₁ D₂).toDFA hp hP).accepts =
      {w | w ∈ (D₁.toDFA hp h₁).accepts → w ∈ (D₂.toDFA hp h₂).accepts} := by
  ext w; change _ ↔ (w ∈ (D₁.toDFA hp h₁).accepts → w ∈ (D₂.toDFA hp h₂).accepts)
  rw [accepts_toDFA_eq_of_eq hp (TableDFA.impProd_def p k D₁ D₂) hP
      (TableDFA.valid_prodOp _ h₁ h₂),
    TableDFA.mem_accepts_prodOp_iff (fun a b ↦ !a || b) hp h₁ h₂, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, imp_iff_not_or]
  simp only [DFA.mem_accepts, mem_toDFA_accept_iff]

/-- Alphabet-code reindexing of a `TableDFA` to arity `k'` along `f : ℕ → ℕ`. -/
def TableDFA.reindex (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) : TableDFA where
  numStates := D.numStates; start := D.start; accept := D.accept
  step := (List.range D.numStates).map fun s ↦ (List.range (p ^ k')).map fun a ↦ D.stepAt s (f a)

theorem TableDFA.reindex_def (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) :
    D.reindex p k' f = ⟨D.numStates, D.start, D.accept, (List.range D.numStates).map fun s ↦
      (List.range (p ^ k')).map fun a ↦ D.stepAt s (f a)⟩ := by rfl
@[simp, grind =] theorem TableDFA.reindex_numStates (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) :
    (D.reindex p k' f).numStates = D.numStates := by rfl
@[simp, grind =] theorem TableDFA.reindex_start (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) :
    (D.reindex p k' f).start = D.start := by rfl
@[simp, grind =] theorem TableDFA.reindex_accept (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) :
    (D.reindex p k' f).accept = D.accept := by rfl
private theorem TableDFA.reindex_step (p k' : ℕ) (f : ℕ → ℕ) (D : TableDFA) :
    (D.reindex p k' f).step = (List.range D.numStates).map fun s ↦
      (List.range (p ^ k')).map fun a ↦ D.stepAt s (f a) := by rfl

theorem TableDFA.primrec_reindex {α : Type*} [Primcodable α] {p k' : α → ℕ}
    {f : α → ℕ → ℕ} {D : α → TableDFA} (hp : Primrec p) (hk' : Primrec k')
    (hf : Primrec₂ f) (hD : Primrec D) : Primrec (fun x ↦ (D x).reindex (p x) (k' x) (f x)) :=
  let hcell : Primrec₂ (fun (y : α × ℕ) (a : ℕ) ↦ (D y.1).stepAt y.2 (f y.1 a)) :=
    (TableDFA.primrec_stepAt.comp (Primrec.pair (hD.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec₂.comp hf (Primrec.fst.comp Primrec.fst) Primrec.snd)))).to₂
  let hrow := (Primrec.list_map (Primrec.list_range.comp
    ((Primrec.nat_pow.comp hp hk').comp Primrec.fst)) hcell).to₂
  (TableDFA.primrec_mk.comp (Primrec.pair (TableDFA.primrec_numStates.comp hD)
    (Primrec.pair (TableDFA.primrec_start.comp hD) (Primrec.pair (TableDFA.primrec_accept.comp hD)
      (Primrec.list_map (Primrec.list_range.comp (TableDFA.primrec_numStates.comp hD))
        hrow))))).of_eq fun _ ↦ rfl

theorem TableDFA.valid_reindex {p k k' : ℕ} {f : ℕ → ℕ} {D : TableDFA}
    (hD : D.Valid p k) (hf : ∀ a < p ^ k', f a < p ^ k) : (D.reindex p k' f).Valid p k' := by
  refine ⟨hD.numStates_pos, hD.start_lt, hD.accept_length, by simp [reindex_step], fun s hs ↦ ?_⟩
  have hrow : (D.reindex p k' f).step.getD s [] =
      (List.range (p ^ k')).map fun a ↦ D.stepAt s (f a) :=
    reindex_step p k' f D ▸ getD_map_range D.numStates _ _ hs
  refine ⟨by rw [hrow]; simp, fun a ha ↦ ?_⟩
  rw [stepAt_def, hrow, getD_map_range (p ^ k') _ _ ha]; exact hD.stepAt_lt hs (hf a ha)

theorem TableDFA.accepts_reindex {p k k' : ℕ} (hp : 0 < p) {f : ℕ → ℕ} {g : Fin k → Fin k'}
    {D : TableDFA} (hD : D.Valid p k)
    (hfg : ∀ v : Fin k' → Fin p, tupleCode p (v ∘ g) = f (tupleCode p v))
    {hR : (D.reindex p k' f).Valid p k'} :
    ((D.reindex p k' f).toDFA hp hR).accepts =
      ((D.toDFA hp hD).comap (fun (v : Fin k' → Fin p) (i : Fin k) ↦ v (g i))).accepts :=
  accepts_eq_comap hp hR (D.toDFA hp hD) (fun v i ↦ v (g i)) rfl
    (fun s ↦ by simp [acceptAt_def]) fun s v ↦ by
      change (D.reindex p k' f).stepAt s.val (tupleCode p v) =
        D.stepAt s.val (tupleCode p (v ∘ g))
      rw [stepAt_def, reindex_step, getD_map_range _ _ _ s.isLt,
        getD_map_range _ _ _ (tupleCode_lt hp v), hfg v]

/-! ### 5. Trailing-Zero-Closed Existential Projection `TableDFA.projectLast` -/

private def projectStepAcc (p k : ℕ) (D : TableDFA) (cur : List Bool) : List Bool :=
  (List.range D.numStates).map fun s ↦
    cur.getD s false || (List.range p).any fun b ↦ cur.getD (D.stepAt s (b * p ^ k)) false
private def projectAccNFA (p k : ℕ) (D : TableDFA) : List Bool :=
  (projectStepAcc p k D)^[D.numStates] D.accept
private def bitSet (mask s : ℕ) : Bool := (mask / 2 ^ s) % 2 == 1
private def sumPow (L : List ℕ) : ℕ := L.foldl (fun acc s' ↦ acc + 2 ^ s') 0
private def projectHasPred (p k mask a : ℕ) (D : TableDFA) (s' : ℕ) : Bool :=
  (List.range D.numStates).any fun s ↦
    bitSet mask s && (List.range p).any fun b ↦ D.stepAt s (a + b * p ^ k) == s'

/-- Subset-construction `TableDFA` projecting away `Fin.last k` with trailing-zero closure. -/
def TableDFA.projectLast (p k : ℕ) (D : TableDFA) : TableDFA :=
  let N := D.numStates; let accNFA := projectAccNFA p k D; let num' := 2 ^ N
  { numStates := num', start := 2 ^ D.start
    accept := (List.range num').map fun mask ↦
      (List.range N).any fun s ↦ bitSet mask s && accNFA.getD s false
    step := (List.range num').map fun mask ↦ (List.range (p ^ k)).map fun a ↦
      sumPow ((List.range N).filter fun s' ↦ projectHasPred p k mask a D s') }

theorem TableDFA.projectLast_def (p k : ℕ) (D : TableDFA) : TableDFA.projectLast p k D =
    ⟨2 ^ D.numStates, 2 ^ D.start, (List.range (2 ^ D.numStates)).map fun mask ↦
        (List.range D.numStates).any fun s ↦ ((mask / 2 ^ s) % 2 == 1) &&
          ((fun cur ↦ (List.range D.numStates).map fun q ↦ cur.getD q false ||
            (List.range p).any fun b ↦ cur.getD (D.stepAt q (b * p ^ k)) false)^[D.numStates]
            D.accept).getD s false,
      (List.range (2 ^ D.numStates)).map fun mask ↦ (List.range (p ^ k)).map fun a ↦
        ((List.range D.numStates).filter fun s' ↦ (List.range D.numStates).any fun s ↦
          ((mask / 2 ^ s) % 2 == 1) && (List.range p).any fun b ↦
            D.stepAt s (a + b * p ^ k) == s').foldl (fun acc s' ↦ acc + 2 ^ s') 0⟩ := by rfl
@[simp, grind =] theorem TableDFA.projectLast_numStates (p k : ℕ) (D : TableDFA) :
    (TableDFA.projectLast p k D).numStates = 2 ^ D.numStates := by rfl
@[simp, grind =] theorem TableDFA.projectLast_start (p k : ℕ) (D : TableDFA) :
    (TableDFA.projectLast p k D).start = 2 ^ D.start := by rfl
private theorem TableDFA.projectLast_accept (p k : ℕ) (D : TableDFA) :
    (TableDFA.projectLast p k D).accept = (List.range (2 ^ D.numStates)).map fun mask ↦
      (List.range D.numStates).any fun s ↦
        bitSet mask s && (projectAccNFA p k D).getD s false := by rfl
private theorem TableDFA.projectLast_step (p k : ℕ) (D : TableDFA) :
    (TableDFA.projectLast p k D).step = (List.range (2 ^ D.numStates)).map fun mask ↦
      (List.range (p ^ k)).map fun a ↦
        sumPow ((List.range D.numStates).filter fun s' ↦ projectHasPred p k mask a D s') := by rfl

private lemma primrec_bitSet : Primrec₂ bitSet :=
  (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
    (Primrec.const 1)).to₂.of_eq fun _ _ ↦ rfl
private lemma primrec_sumPow : Primrec sumPow :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0) (Primrec.nat_add.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun _ ↦ rfl

private lemma primrec_projectStepAcc_of {α : Type*} [Primcodable α] {p k : α → ℕ}
    {D : α → TableDFA} (hp : Primrec p) (hk : Primrec k) (hD : Primrec D) :
    Primrec₂ (fun (x : α) (cur : List Bool) ↦ projectStepAcc (p x) (k x) (D x) cur) :=
  let hwx : Primrec (fun w : ((α × List Bool) × ℕ) × ℕ ↦ w.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hstepAt := TableDFA.primrec_stepAt.comp (Primrec.pair (hD.comp hwx) (Primrec.pair
    (Primrec.snd.comp Primrec.fst) (Primrec.nat_mul.comp Primrec.snd
      (Primrec.nat_pow.comp (hp.comp hwx) (hk.comp hwx)))))
  let hany := primrec_list_any (Primrec.list_range.comp (hp.comp (Primrec.fst.comp Primrec.fst)))
    (((Primrec.list_getD false).comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hstepAt).to₂)
  (Primrec.list_map (Primrec.list_range.comp (TableDFA.primrec_numStates.comp
    (hD.comp Primrec.fst))) (Primrec.or.comp ((Primrec.list_getD false).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd) hany).to₂).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_projectHasPred_of {α : Type*} [Primcodable α] {p k mask a : α → ℕ}
    {D : α → TableDFA} (hp : Primrec p) (hk : Primrec k) (hm : Primrec mask)
    (ha : Primrec a) (hD : Primrec D) :
    Primrec₂ (fun (x : α) (s' : ℕ) ↦ projectHasPred (p x) (k x) (mask x) (a x) (D x) s') :=
  let hwx : Primrec (fun w : ((α × ℕ) × ℕ) × ℕ ↦ w.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hstepAt := TableDFA.primrec_stepAt.comp (Primrec.pair (hD.comp hwx) (Primrec.pair
    (Primrec.snd.comp Primrec.fst) (Primrec.nat_add.comp (ha.comp hwx)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.nat_pow.comp (hp.comp hwx) (hk.comp hwx))))))
  let hanyB := primrec_list_any
    (Primrec.list_range.comp (hp.comp (Primrec.fst.comp Primrec.fst)))
    ((Primrec.beq.comp hstepAt (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to₂)
  (primrec_list_any (Primrec.list_range.comp
    (TableDFA.primrec_numStates.comp (hD.comp Primrec.fst)))
    (Primrec.and.comp (primrec_bitSet.comp (hm.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      hanyB).to₂).to₂.of_eq fun _ _ ↦ rfl

theorem TableDFA.primrec_projectLast :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.projectLast x.1.1 x.1.2 x.2) :=
  let hp : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.1) := Primrec.fst.comp Primrec.fst
  let hk : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.2) := Primrec.snd.comp Primrec.fst
  let hD : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.2) := Primrec.snd
  let hN := TableDFA.primrec_numStates.comp hD
  let hnum' := Primrec.nat_pow.comp (Primrec.const 2) hN
  let haccNFA : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ projectAccNFA x.1.1 x.1.2 x.2) :=
    (Primrec.nat_iterate hN (TableDFA.primrec_accept.comp hD)
      (primrec_projectStepAcc_of hp hk hD)).of_eq fun _ ↦ rfl
  let haccRow := (primrec_list_any (Primrec.list_range.comp (hN.comp Primrec.fst))
    (Primrec.and.comp (primrec_bitSet.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD false).comp (haccNFA.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd)).to₂).to₂
  let hfx := Primrec.fst.comp Primrec.fst
  let hfilter := primrec_list_filter (Primrec.list_range.comp (hN.comp hfx))
    (primrec_projectHasPred_of (hp.comp hfx) (hk.comp hfx) (Primrec.snd.comp Primrec.fst)
      Primrec.snd (hD.comp hfx))
  let hrow := (Primrec.list_map (Primrec.list_range.comp ((Primrec.nat_pow.comp hp hk).comp
    Primrec.fst)) (primrec_sumPow.comp hfilter).to₂).to₂
  (TableDFA.primrec_mk.comp (Primrec.pair hnum' (Primrec.pair (Primrec.nat_pow.comp
    (Primrec.const 2) (TableDFA.primrec_start.comp hD)) (Primrec.pair
      (Primrec.list_map (Primrec.list_range.comp hnum') haccRow)
      (Primrec.list_map (Primrec.list_range.comp hnum') hrow))))).of_eq fun _ ↦ rfl

private lemma sumPow_filter_succ (N : ℕ) (Q : ℕ → Bool) :
    sumPow ((List.range (N + 1)).filter fun s ↦ Q s) =
      sumPow ((List.range N).filter fun s ↦ Q s) + if Q N then 2 ^ N else 0 := by
  have hadd (L : List ℕ) (a : ℕ) : L.foldl (fun acc s' ↦ acc + 2 ^ s') a = a + sumPow L := by
    induction L generalizing a with
    | nil => simp [sumPow]
    | cons x xs ih => simp only [sumPow, List.foldl_cons] at ih ⊢; rw [ih, ih (0 + 2 ^ x)]; omega
  rw [List.range_succ, List.filter_append, sumPow, List.foldl_append, hadd]
  cases h : Q N <;> simp [sumPow, h]

private lemma sumPow_filter_lt_two_pow (N : ℕ) (Q : ℕ → Bool) :
    sumPow ((List.range N).filter fun s ↦ Q s) < 2 ^ N := by
  induction N with
  | zero => simp [sumPow]
  | succ N ih => rw [sumPow_filter_succ, pow_succ']; split_ifs <;> omega

private lemma two_pow_split {a b : ℕ} (h : a < b) : 2 ^ b = 2 * 2 ^ (b - a - 1) * 2 ^ a := by
  rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega

private lemma bitSet_sumPow_filter {N : ℕ} (Q : ℕ → Bool) {t : ℕ} (ht : t < N) :
    bitSet (sumPow ((List.range N).filter fun s ↦ Q s)) t = Q t := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hM : sumPow ((List.range N).filter fun s ↦ Q s) < 2 ^ N := sumPow_filter_lt_two_pow N Q
    rw [sumPow_filter_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
    · split_ifs
      · rw [bitSet, two_pow_split hlt, Nat.add_mul_div_right _ _ (by positivity),
          Nat.add_mul_mod_self_left]; exact ih hlt
      · simpa using ih hlt
    · split_ifs with hQ
      · rw [hQ, bitSet, show _ + 2 ^ t = _ + 1 * 2 ^ t by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hM]; rfl
      · rw [Nat.add_zero, bitSet, Nat.div_eq_of_lt hM]; cases hQt : Q t <;> simp_all

private lemma bitSet_two_pow_eq_true_iff (s t : ℕ) : bitSet (2 ^ s) t = true ↔ t = s := by
  rw [bitSet, beq_iff_eq]; rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [two_pow_split hlt, Nat.mul_div_left _ (by positivity), Nat.mul_mod_right]; omega
  · rw [Nat.div_self (by positivity)]; simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt)]; omega

theorem TableDFA.valid_projectLast {p k : ℕ} {D : TableDFA} (hD : D.Valid p (k + 1)) :
    (TableDFA.projectLast p k D).Valid p k := by
  refine ⟨Nat.pow_pos (by decide), Nat.pow_lt_pow_right (by decide : 1 < 2) hD.start_lt,
    by simp [projectLast_accept], by simp [projectLast_step], fun mask hmask ↦ ?_⟩
  have hrow : (TableDFA.projectLast p k D).step.getD mask [] = (List.range (p ^ k)).map fun a ↦
      sumPow ((List.range D.numStates).filter fun s' ↦ projectHasPred p k mask a D s') :=
    projectLast_step p k D ▸ getD_map_range (2 ^ D.numStates) _ _ hmask
  refine ⟨by rw [hrow]; simp, fun a ha ↦ ?_⟩
  rw [TableDFA.stepAt_def, hrow, getD_map_range (p ^ k) _ _ ha]
  exact sumPow_filter_lt_two_pow _ _

private lemma projectAccNFA_mem_iff {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (s : Fin D.numStates) :
    (projectAccNFA p k D).getD s.val false = true ↔
      s ∈ (DFA.projectLastNFA (D.toDFA hp hD)).accept := by
  let M := D.toDFA hp hD
  let z : Fin p → Fin (k + 1) → Fin p := fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b
  have hz (b : Fin p) : tupleCode p (z b) = b.val * p ^ k := by
    rw [tupleCode_snoc, tupleCode_const_zero b.pos, Nat.zero_add]
  have hiter (m : ℕ) (q : Fin D.numStates) :
      ((projectStepAcc p k D)^[m] D.accept).getD q.val false = true ↔
        ∃ d : List (Fin p), d.length ≤ m ∧ M.evalFrom q (d.map z) ∈ M.accept := by
    induction m generalizing q with
    | zero => exact ⟨fun hq ↦ ⟨[], Nat.le_refl 0, hq⟩,
        fun ⟨d, hl, hd⟩ ↦ by cases d with | nil => exact hd | cons _ _ => simp at hl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', projectStepAcc, getD_map_range D.numStates _ _ q.isLt,
        Bool.or_eq_true, List.any_eq_true]
      have hq' (bf : Fin p) : (M.step q (z bf)).val = D.stepAt q.val (bf.val * p ^ k) := by
        change D.stepAt q.val (tupleCode p (z bf)) = _; rw [hz bf]
      refine ⟨?_, ?_⟩
      · rintro (hq | ⟨b, hb, hs⟩)
        · obtain ⟨d, hl, ha⟩ := (ih q).mp hq; exact ⟨d, Nat.le_succ_of_le hl, ha⟩
        · obtain ⟨d, hl, ha⟩ := (ih (M.step q (z ⟨b, List.mem_range.mp hb⟩))).mp
            (hq' ⟨b, List.mem_range.mp hb⟩ ▸ hs)
          exact ⟨⟨b, List.mem_range.mp hb⟩ :: d, Nat.succ_le_succ hl, ha⟩
      · rintro ⟨_ | ⟨bf, d⟩, hl, ha⟩
        · exact Or.inl ((ih q).mpr ⟨[], Nat.zero_le _, ha⟩)
        · exact Or.inr ⟨bf.val, List.mem_range.mpr bf.isLt,
            hq' bf ▸ (ih _).mpr ⟨d, Nat.le_of_succ_le_succ hl, ha⟩⟩
  rw [projectAccNFA, hiter D.numStates s]
  refine ⟨fun ⟨d, _, hd⟩ ↦ ⟨d, hd⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  let Ms : DFA (Fin p) (Fin D.numStates) := ⟨fun q b ↦ M.step q (z b), s, M.accept⟩
  have hMs (q : Fin D.numStates) (u : List (Fin p)) : Ms.evalFrom q u = M.evalFrom q (u.map z) :=
    by induction u generalizing q with | nil => rfl | cons b u ihu => exact ihu _
  obtain ⟨u, hu, hl⟩ := DFA.exists_short_accepts Ms
    (by rw [DFA.mem_accepts, DFA.eval, hMs]; exact hd)
  exact ⟨u, by simpa using hl.le, by simpa [DFA.mem_accepts, DFA.eval, hMs] using hu⟩

theorem TableDFA.accepts_projectLast {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) {hP : (TableDFA.projectLast p k D).Valid p k} :
    ((TableDFA.projectLast p k D).toDFA hp hP).accepts =
      ((D.toDFA hp hD).projectLast).accepts := by
  let P := TableDFA.projectLast p k D; let M := D.toDFA hp hD
  let dec (mask : Fin P.numStates) : Set (Fin D.numStates) :=
    {s : Fin D.numStates | bitSet mask.val s.val = true}
  have hev : ∀ mask S, dec mask = S → ∀ w,
      dec ((P.toDFA hp hP).evalFrom mask w) = M.projectLast.evalFrom S w := by
    intro mask S hS w; induction w generalizing mask S with
    | nil => exact hS
    | cons v w ih =>
      refine ih _ _ (Set.ext fun s' ↦ ?_)
      have hstep : ((P.toDFA hp hP).step mask v).val = sumPow ((List.range D.numStates).filter
          fun s' ↦ projectHasPred p k mask.val (tupleCode p v) D s') := by
        change P.stepAt mask.val (tupleCode p v) = _
        rw [stepAt_def, projectLast_step, getD_map_range (2 ^ D.numStates) _ _ mask.isLt,
          getD_map_range (p ^ k) _ _ (tupleCode_lt hp v)]
      change bitSet ((P.toDFA hp hP).step mask v).val s'.val = true ↔ s' ∈ M.projectLast.step S v
      rw [hstep, bitSet_sumPow_filter _ s'.isLt, projectHasPred, List.any_eq_true]
      simp only [List.mem_range, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      change _ ↔ s' ∈ (DFA.projectLastNFA M).stepSet S v; rw [NFA.mem_stepSet]; constructor
      · rintro ⟨s, hs, hbs, b, hb, hst⟩
        exact ⟨⟨s, hs⟩, by rwa [← hS], ⟨b, hb⟩, Fin.ext (by
          change D.stepAt s (tupleCode p (Fin.snoc v ⟨b, hb⟩)) = s'.val; rwa [tupleCode_snoc])⟩
      · rintro ⟨sf, hsf, bf, hst⟩; rw [← hS] at hsf
        exact ⟨sf.val, sf.isLt, hsf, bf.val, bf.isLt,
          by rw [← tupleCode_snoc p v bf]; exact congrArg Fin.val hst⟩
  have hstart : dec (P.toDFA hp hP).start = M.projectLast.start := by
    ext s; change bitSet (2 ^ D.start) s.val = true ↔ s = ⟨D.start, hD.start_lt⟩
    rw [bitSet_two_pow_eq_true_iff, Fin.ext_iff]
  ext w; have heval : dec ((P.toDFA hp hP).eval w) = M.projectLast.eval w := hev _ _ hstart w
  rw [DFA.mem_accepts, DFA.mem_accepts, mem_toDFA_accept_iff]
  change P.acceptAt ((P.toDFA hp hP).eval w).val = true ↔
    ∃ s ∈ M.projectLast.eval w, s ∈ (DFA.projectLastNFA M).accept
  rw [acceptAt_def, projectLast_accept,
    getD_map_range (2 ^ D.numStates) _ _ ((P.toDFA hp hP).eval w).isLt]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨fun ⟨s, hs, h1, h2⟩ ↦ ⟨⟨s, hs⟩, by rwa [← heval],
      (projectAccNFA_mem_iff hp hD ⟨s, hs⟩).mp h2⟩,
    fun ⟨sf, h1, h2⟩ ↦ ⟨sf.val, sf.isLt, by rwa [← heval] at h1,
      (projectAccNFA_mem_iff hp hD sf).mpr h2⟩⟩

theorem TableDFA.accepts_projectLast_buchiLanguage {p k : ℕ} (hp : 2 ≤ p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (A : Set (Fin (k + 1) → ℕ))
    (hacc : (D.toDFA (lt_of_lt_of_le (by decide) hp) hD).accepts = Nat.buchiLanguage p A)
    {hP : (TableDFA.projectLast p k D).Valid p k} :
    ((TableDFA.projectLast p k D).toDFA (lt_of_lt_of_le (by decide) hp) hP).accepts =
      Nat.buchiLanguage p {x : Fin k → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ A} := by
  rw [TableDFA.accepts_projectLast (lt_of_lt_of_le (by decide) hp) hD]
  exact DFA.mem_projectLast_accepts_iff hp (D.toDFA _ hD) A hacc

/-! ### 6. Atomic Relation Tables (`eqCoord` .. `addRelLast`) -/

private lemma acceptAt_eq0_2 (s : Fin 2) :
    [true, false].getD s.val false = true ↔ s ∈ ({0} : Set (Fin 2)) := by fin_cases s <;> decide
private lemma acceptAt_eq2_3 (s : Fin 3) :
    [false, false, true].getD s.val false = true ↔ s ∈ ({2} : Set (Fin 3)) := by
  fin_cases s <;> decide
private lemma acceptAt_eq01_3 (s : Fin 3) :
    [true, true, false].getD s.val false = true ↔ s ∈ ({0, 1} : Set (Fin 3)) := by
  fin_cases s <;> decide
private lemma acceptAt_eq0_3 (s : Fin 3) :
    [true, false, false].getD s.val false = true ↔ s ∈ ({0} : Set (Fin 3)) := by
  fin_cases s <;> decide

/-- Two-state `TableDFA` on `Fin (k + 1) → Fin p` checking `v i = v (Fin.last k)`. -/
def TableDFA.eqCoord (p k i : ℕ) : TableDFA where
  numStates := 2; start := 0; accept := [true, false]
  step := [(List.range (p ^ (k + 1))).map fun a ↦ if (a / p ^ i) % p = a / p ^ k then 0 else 1,
    List.replicate (p ^ (k + 1)) 1]
theorem TableDFA.eqCoord_def (p k i : ℕ) :
    TableDFA.eqCoord p k i = ⟨2, 0, [true, false],
      [(List.range (p ^ (k + 1))).map fun a ↦ if (a / p ^ i) % p = a / p ^ k then 0 else 1,
        List.replicate (p ^ (k + 1)) 1]⟩ := by rfl
theorem TableDFA.primrec_eqCoord :
    Primrec (fun x : (ℕ × ℕ) × ℕ ↦ TableDFA.eqCoord x.1.1 x.1.2 x.2) :=
  let hpow := (primrec_powOffset 1).comp Primrec.fst
  let hl := (primrec_digitAtOffset 0).comp (Primrec.pair (Primrec.pair
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  let hr := (primrec_divPowOffset 0).comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  (primrec_table 2 0 [true, false] (Primrec.list_cons.comp
    (Primrec.list_map (Primrec.list_range.comp hpow)
      (Primrec.ite (Primrec.eq.comp hl hr) (Primrec.const 0) (Primrec.const 1)).to₂)
    (Primrec.list_cons.comp (primrec_list_replicate hpow (Primrec.const 1))
      (Primrec.const [])))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_eqCoord (p k i : ℕ) : (TableDFA.eqCoord p k i).Valid p (k + 1) := by
  rw [eqCoord_def]; refine valid_twoRow rfl (by simp) fun a ha ↦ ?_
  rw [getD_map_range _ _ _ ha]; split_ifs <;> decide
theorem TableDFA.accepts_eqCoord {p k i : ℕ} (hp : 2 ≤ p) (hi : i < k)
    {h : (TableDFA.eqCoord p k i).Valid p (k + 1)} :
    ((TableDFA.eqCoord p k i).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
        v ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k)⟩ = v (Fin.last k)} := by
  have hp0 : 0 < p := by omega
  let idx : Fin (k + 1) := ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k)⟩
  refine accepts_eq_comap_buchi hp0 h (eqDFA p) (fun v ↦ ![v idx, v (Fin.last k)]) rfl
    (fun s ↦ by rw [acceptAt_def, eqCoord_def]; exact acceptAt_eq0_2 s)
    (fun s v ↦ by
      have ha := tupleCode_lt hp0 v; fin_cases s <;> rw [eqCoord_def]
      · rw [stepAt_row0, getD_map_range _ _ _ ha, show i = idx.val from rfl,
          tupleCode_digit hp0 v idx, ← tupleCode_last hp0 v]
        change _ = (if (0 : Fin 2) = 0 ∧ (v idx).val = (v (Fin.last k)).val
          then (0 : Fin 2) else 1).val; simp only [true_and]; split_ifs <;> simp_all
      · rw [stepAt_row1, getD_replicate _ _ _ ha]; rfl)
    (eqDFA_accepts hp) fun w ↦ by
      simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def, idx]

/-- Two-state `TableDFA` on `Fin (k + 1) → Fin p` checking `v (Fin.last k) = 0`. -/
def TableDFA.zeroLast (p k : ℕ) : TableDFA where
  numStates := 2; start := 0; accept := [true, false]
  step := [(List.range (p ^ (k + 1))).map fun a ↦ if a / p ^ k = 0 then 0 else 1,
    List.replicate (p ^ (k + 1)) 1]
theorem TableDFA.zeroLast_def (p k : ℕ) :
    TableDFA.zeroLast p k = ⟨2, 0, [true, false],
      [(List.range (p ^ (k + 1))).map fun a ↦ if a / p ^ k = 0 then 0 else 1,
        List.replicate (p ^ (k + 1)) 1]⟩ := by rfl
theorem TableDFA.primrec_zeroLast : Primrec₂ TableDFA.zeroLast :=
  (primrec_table2 (primrec_rowFromPow 1 (Primrec.ite
    (Primrec.eq.comp (primrec_divPowOffset 0) (Primrec.const 0))
    (Primrec.const 0) (Primrec.const 1)).to₂)
    (primrec_list_replicate (primrec_powOffset 1) (Primrec.const 1))).to₂.of_eq
    fun _ _ ↦ by simp [zeroLast_def]
theorem TableDFA.valid_zeroLast (p k : ℕ) : (TableDFA.zeroLast p k).Valid p (k + 1) := by
  rw [zeroLast_def]; refine valid_twoRow rfl (by simp) fun a ha ↦ ?_
  rw [getD_map_range _ _ _ ha]; split_ifs <;> decide
theorem TableDFA.accepts_zeroLast {p k : ℕ} (hp : 2 ≤ p)
    {h : (TableDFA.zeroLast p k).Valid p (k + 1)} :
    ((TableDFA.zeroLast p k).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | v (Fin.last k) = 0} := by
  have hp0 : 0 < p := by omega
  refine accepts_eq_comap_buchi hp0 h (zeroDFA p) (fun v ↦ ![v (Fin.last k)]) rfl
    (fun s ↦ by rw [acceptAt_def, zeroLast_def]; exact acceptAt_eq0_2 s)
    (fun s v ↦ by
      have ha := tupleCode_lt hp0 v; fin_cases s <;> rw [zeroLast_def]
      · rw [stepAt_row0, getD_map_range _ _ _ ha, ← tupleCode_last hp0 v]
        change _ = (if (0 : Fin 2) = 0 ∧ (v (Fin.last k)).val = 0 then (0 : Fin 2) else 1).val
        simp only [true_and]; split_ifs <;> simp_all
      · rw [stepAt_row1, getD_replicate _ _ _ ha]; rfl)
    (zeroDFA_accepts hp) fun w ↦ by simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def]

/-- Three-state `TableDFA` on `Fin (k + 2) → Fin p` checking
`v (Fin.last (k + 1)) + 1 = v (Fin.last k).castSucc`. -/
def TableDFA.succRelLast (p k : ℕ) : TableDFA where
  numStates := 3; start := 1; accept := [false, false, true]
  step := [List.replicate (p ^ (k + 2)) 0,
    (List.range (p ^ (k + 2))).map fun a ↦
      let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p
      if d₀ + 1 = d₁ then 2 else if d₀ + 1 = p ∧ d₁ = 0 then 1 else 0,
    (List.range (p ^ (k + 2))).map fun a ↦
      let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p; if d₀ = d₁ then 2 else 0]
theorem TableDFA.succRelLast_def (p k : ℕ) : TableDFA.succRelLast p k =
    ⟨3, 1, [false, false, true], [List.replicate (p ^ (k + 2)) 0,
      (List.range (p ^ (k + 2))).map fun a ↦ let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p
        if d₀ + 1 = d₁ then 2 else if d₀ + 1 = p ∧ d₁ = 0 then 1 else 0,
      (List.range (p ^ (k + 2))).map fun a ↦ let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p
        if d₀ = d₁ then 2 else 0]⟩ := by rfl
theorem TableDFA.primrec_succRelLast : Primrec₂ TableDFA.succRelLast :=
  let hd0 := primrec_divPowOffset 1; let hd1 := primrec_digitAtOffset 0
  let hc1b := PrimrecPred.and (Primrec.eq.comp (Primrec.succ.comp hd0)
    (Primrec.fst.comp Primrec.fst)) (Primrec.eq.comp hd1 (Primrec.const 0))
  (primrec_table3 1 [false, false, true]
    (primrec_list_replicate (primrec_powOffset 2) (Primrec.const 0))
    (primrec_rowFromPow 2 (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp hd0) hd1)
      (Primrec.const 2) (Primrec.ite hc1b (Primrec.const 1) (Primrec.const 0))).to₂)
    (primrec_rowFromPow 2 (Primrec.ite (Primrec.eq.comp hd0 hd1)
      (Primrec.const 2) (Primrec.const 0)).to₂)).to₂.of_eq fun _ _ ↦ by simp [succRelLast_def]
theorem TableDFA.valid_succRelLast (p k : ℕ) : (TableDFA.succRelLast p k).Valid p (k + 2) := by
  rw [succRelLast_def]; refine valid_threeRow (by decide) rfl (by simp)
    (fun a ha ↦ by rw [getD_replicate _ _ _ ha]; decide)
    (by simp) (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; dsimp only; split_ifs <;> decide)
    (by simp) (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; dsimp only; split_ifs <;> decide)
theorem TableDFA.accepts_succRelLast {p k : ℕ} (hp : 2 ≤ p)
    {h : (TableDFA.succRelLast p k).Valid p (k + 2)} :
    ((TableDFA.succRelLast p k).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p
        {v : Fin (k + 2) → ℕ | v (Fin.last (k + 1)) + 1 = v (Fin.last k).castSucc} := by
  have hp0 : 0 < p := by omega
  refine accepts_eq_comap_buchi hp0 h (succDFA p)
    (fun v ↦ ![v (Fin.last (k + 1)), v (Fin.last k).castSucc]) rfl
    (fun s ↦ by rw [acceptAt_def, succRelLast_def]; exact acceptAt_eq2_3 s)
    (fun s v ↦ by
      have ha := tupleCode_lt hp0 v; have hd0 := (tupleCode_last hp0 v).symm
      have hd1 : (tupleCode p v / p ^ k) % p = (v (Fin.last k).castSucc).val := by
        simpa using tupleCode_digit hp0 v (Fin.last k).castSucc
      let d0 := (v (Fin.last (k + 1))).val; let d1 := (v (Fin.last k).castSucc).val
      fin_cases s <;> rw [succRelLast_def]
      · rw [stepAt_row0, getD_replicate _ _ _ ha]; rfl
      · rw [stepAt_row1, getD_map_range _ _ _ ha]; dsimp only; rw [hd0, hd1]
        change _ = (if d0 + 1 = d1 then (2 : Fin 3) else if d0 + 1 = p ∧ d1 = 0 then 1 else 0).val
        split_ifs <;> simp_all
      · rw [stepAt_row2, getD_map_range _ _ _ ha]; dsimp only; rw [hd0, hd1]
        change _ = (if d0 = d1 then (2 : Fin 3) else 0).val; split_ifs <;> simp_all)
    (succDFA_accepts hp) fun w ↦ by simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def]

/-- Three-state `TableDFA` on `Fin (k + 2) → Fin p` checking
`Nat.powVal p (v (Fin.last (k + 1))) = v (Fin.last k).castSucc`. -/
def TableDFA.vpRelLast (p k : ℕ) : TableDFA where
  numStates := 3; start := 0; accept := [true, true, false]
  step := [(List.range (p ^ (k + 2))).map fun a ↦
      let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p
      if d₀ = 0 ∧ d₁ = 0 then 0 else if d₀ ≠ 0 ∧ d₁ = 1 then 1 else 2,
    (List.range (p ^ (k + 2))).map fun a ↦ if (a / p ^ k) % p = 0 then 1 else 2,
    List.replicate (p ^ (k + 2)) 2]
theorem TableDFA.vpRelLast_def (p k : ℕ) : TableDFA.vpRelLast p k =
    ⟨3, 0, [true, true, false], [(List.range (p ^ (k + 2))).map fun a ↦
        let d₀ := a / p ^ (k + 1); let d₁ := (a / p ^ k) % p
        if d₀ = 0 ∧ d₁ = 0 then 0 else if d₀ ≠ 0 ∧ d₁ = 1 then 1 else 2,
      (List.range (p ^ (k + 2))).map fun a ↦ if (a / p ^ k) % p = 0 then 1 else 2,
      List.replicate (p ^ (k + 2)) 2]⟩ := by rfl
theorem TableDFA.primrec_vpRelLast : Primrec₂ TableDFA.vpRelLast :=
  let hd0 := primrec_divPowOffset 1; let hd1 := primrec_digitAtOffset 0
  let hc0a := PrimrecPred.and (Primrec.eq.comp hd0 (Primrec.const 0))
    (Primrec.eq.comp hd1 (Primrec.const 0))
  let hc0b := PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hd0 (Primrec.const 0)))
    (Primrec.eq.comp hd1 (Primrec.const 1))
  (primrec_table3 0 [true, true, false]
    (primrec_rowFromPow 2 (Primrec.ite hc0a (Primrec.const 0)
      (Primrec.ite hc0b (Primrec.const 1) (Primrec.const 2))).to₂)
    (primrec_rowFromPow 2 (Primrec.ite (Primrec.eq.comp hd1 (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 2)).to₂)
    (primrec_list_replicate (primrec_powOffset 2) (Primrec.const 2))).to₂.of_eq
    fun _ _ ↦ by simp [vpRelLast_def]
theorem TableDFA.valid_vpRelLast (p k : ℕ) : (TableDFA.vpRelLast p k).Valid p (k + 2) := by
  rw [vpRelLast_def]; refine valid_threeRow (by decide) rfl (by simp)
    (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; dsimp only; split_ifs <;> decide)
    (by simp) (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; split_ifs <;> decide)
    (by simp) (fun a ha ↦ by rw [getD_replicate _ _ _ ha]; decide)
theorem TableDFA.accepts_vpRelLast {p k : ℕ} (hp : 2 ≤ p)
    {h : (TableDFA.vpRelLast p k).Valid p (k + 2)} :
    ((TableDFA.vpRelLast p k).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin (k + 2) → ℕ |
        Nat.powVal p (v (Fin.last (k + 1))) = v (Fin.last k).castSucc} := by
  have hp0 : 0 < p := by omega
  refine accepts_eq_comap_buchi hp0 h (vpDFA p)
    (fun v ↦ ![v (Fin.last (k + 1)), v (Fin.last k).castSucc]) rfl
    (fun s ↦ by rw [acceptAt_def, vpRelLast_def]; exact acceptAt_eq01_3 s)
    (fun s v ↦ by
      have ha := tupleCode_lt hp0 v; have hd0 := (tupleCode_last hp0 v).symm
      have hd1 : (tupleCode p v / p ^ k) % p = (v (Fin.last k).castSucc).val := by
        simpa using tupleCode_digit hp0 v (Fin.last k).castSucc
      let d0 := (v (Fin.last (k + 1))).val; let d1 := (v (Fin.last k).castSucc).val
      fin_cases s <;> rw [vpRelLast_def]
      · rw [stepAt_row0, getD_map_range _ _ _ ha]; dsimp only; rw [hd0, hd1]
        change _ = (if d0 = 0 ∧ d1 = 0 then (0 : Fin 3) else if d0 ≠ 0 ∧ d1 = 1 then 1 else 2).val
        split_ifs <;> simp_all
      · rw [stepAt_row1, getD_map_range _ _ _ ha, hd1]
        change _ = (if d1 = 0 then (1 : Fin 3) else 2).val; split_ifs <;> simp_all
      · rw [stepAt_row2, getD_replicate _ _ _ ha]; rfl)
    (vpDFA_accepts hp) fun w ↦ by simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def]

/-- Three-state `TableDFA` on `Fin (k + 3) → Fin p` checking
`v (Fin.last (k + 1)).castSucc + v (Fin.last (k + 2)) = v (Fin.last k).castSucc.castSucc`. -/
def TableDFA.addRelLast (p k : ℕ) : TableDFA where
  numStates := 3; start := 0; accept := [true, false, false]
  step := [(List.range (p ^ (k + 3))).map fun a ↦
      let d₀ := (a / p ^ (k + 1)) % p; let d₁ := a / p ^ (k + 2); let d₂ := (a / p ^ k) % p
      if d₀ + d₁ = d₂ then 0 else if d₀ + d₁ = d₂ + p then 1 else 2,
    (List.range (p ^ (k + 3))).map fun a ↦
      let d₀ := (a / p ^ (k + 1)) % p; let d₁ := a / p ^ (k + 2); let d₂ := (a / p ^ k) % p
      if d₀ + d₁ + 1 = d₂ then 0 else if d₀ + d₁ + 1 = d₂ + p then 1 else 2,
    List.replicate (p ^ (k + 3)) 2]
theorem TableDFA.addRelLast_def (p k : ℕ) : TableDFA.addRelLast p k =
    ⟨3, 0, [true, false, false],
      [(List.range (p ^ (k + 3))).map fun a ↦ let d₀ := (a / p ^ (k + 1)) % p
          let d₁ := a / p ^ (k + 2); let d₂ := (a / p ^ k) % p
          if d₀ + d₁ = d₂ then 0 else if d₀ + d₁ = d₂ + p then 1 else 2,
        (List.range (p ^ (k + 3))).map fun a ↦ let d₀ := (a / p ^ (k + 1)) % p
          let d₁ := a / p ^ (k + 2); let d₂ := (a / p ^ k) % p
          if d₀ + d₁ + 1 = d₂ then 0 else if d₀ + d₁ + 1 = d₂ + p then 1 else 2,
        List.replicate (p ^ (k + 3)) 2]⟩ := by rfl
theorem TableDFA.primrec_addRelLast : Primrec₂ TableDFA.addRelLast :=
  let hsum := Primrec.nat_add.comp (primrec_digitAtOffset 1) (primrec_divPowOffset 2)
  let hd2 := primrec_digitAtOffset 0
  let hrhs := Primrec.nat_add.comp hd2 (Primrec.fst.comp Primrec.fst)
  (primrec_table3 0 [true, false, false]
    (primrec_rowFromPow 3 (Primrec.ite (Primrec.eq.comp hsum hd2) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp hsum hrhs) (Primrec.const 1) (Primrec.const 2))).to₂)
    (primrec_rowFromPow 3 (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp hsum) hd2)
      (Primrec.const 0) (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp hsum) hrhs)
        (Primrec.const 1) (Primrec.const 2))).to₂)
    (primrec_list_replicate (primrec_powOffset 3) (Primrec.const 2))).to₂.of_eq
    fun _ _ ↦ by simp [addRelLast_def]
theorem TableDFA.valid_addRelLast (p k : ℕ) : (TableDFA.addRelLast p k).Valid p (k + 3) := by
  rw [addRelLast_def]; refine valid_threeRow (by decide) rfl (by simp)
    (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; dsimp only; split_ifs <;> decide)
    (by simp) (fun a ha ↦ by rw [getD_map_range _ _ _ ha]; dsimp only; split_ifs <;> decide)
    (by simp) (fun a ha ↦ by rw [getD_replicate _ _ _ ha]; decide)
theorem TableDFA.accepts_addRelLast {p k : ℕ} (hp : 2 ≤ p)
    {h : (TableDFA.addRelLast p k).Valid p (k + 3)} :
    ((TableDFA.addRelLast p k).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin (k + 3) → ℕ |
        v (Fin.last (k + 1)).castSucc + v (Fin.last (k + 2)) =
          v (Fin.last k).castSucc.castSucc} := by
  have hp0 : 0 < p := by omega
  refine accepts_eq_comap_buchi hp0 h (addDFA p)
    (fun v ↦ ![v (Fin.last (k + 1)).castSucc, v (Fin.last (k + 2)),
      v (Fin.last k).castSucc.castSucc]) rfl
    (fun s ↦ by rw [acceptAt_def, addRelLast_def]; exact acceptAt_eq0_3 s)
    (fun s v ↦ by
      have ha := tupleCode_lt hp0 v; have hd1 := (tupleCode_last hp0 v).symm
      have hd0 : (tupleCode p v / p ^ (k + 1)) % p = (v (Fin.last (k + 1)).castSucc).val := by
        simpa using tupleCode_digit hp0 v (Fin.last (k + 1)).castSucc
      have hd2 : (tupleCode p v / p ^ k) % p = (v (Fin.last k).castSucc.castSucc).val := by
        simpa using tupleCode_digit hp0 v (Fin.last k).castSucc.castSucc
      let d0 := (v (Fin.last (k + 1)).castSucc).val; let d1 := (v (Fin.last (k + 2))).val
      let d2 := (v (Fin.last k).castSucc.castSucc).val
      fin_cases s <;> rw [addRelLast_def]
      · rw [stepAt_row0, getD_map_range _ _ _ ha]; dsimp only; rw [hd0, hd1, hd2]
        change _ = (if d0 + d1 = d2 then (0 : Fin 3) else if d0 + d1 = d2 + p then 1 else 2).val
        split_ifs <;> simp_all
      · rw [stepAt_row1, getD_map_range _ _ _ ha]; dsimp only; rw [hd0, hd1, hd2]
        change _ = (if d0 + d1 + 1 = d2 then (0 : Fin 3)
          else if d0 + d1 + 1 = d2 + p then 1 else 2).val; split_ifs <;> simp_all
      · rw [stepAt_row2, getD_replicate _ _ _ ha]; rfl)
    (addDFA_accepts hp) fun w ↦ by simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def]

/-! ### 7. Coordinate Lifts (`liftSkipK`, `liftSkipKMid`, `liftSkipKLast`) and Term Combinators -/

private lemma mod_add_mul_lt_pow_succ {p k m d : ℕ} (hd : d < p) (hm : m < p ^ k) :
    m + d * p ^ k < p ^ (k + 1) := by rw [pow_succ']; nlinarith [Nat.mul_le_mul_right (p ^ k) hd]

private lemma accepts_lift_reindex {p k k' : ℕ} (hp : 0 < p) {f : ℕ → ℕ}
    (initIdx : Fin k → Fin k') (lastIdx : Fin k') {D : TableDFA} (hD : D.Valid p (k + 1))
    (hfg : ∀ v : Fin k' → Fin p,
      tupleCode p (Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx)) = f (tupleCode p v))
    {hR : (D.reindex p k' f).Valid p k'} :
    ((D.reindex p k' f).toDFA hp hR).accepts = ((D.toDFA hp hD).comap
      (fun v : Fin k' → Fin p ↦ Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx))).accepts := by
  let g := Fin.snoc (α := fun _ ↦ Fin k') initIdx lastIdx
  have hcomp : (fun v : Fin k' → Fin p ↦ Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx)) =
      fun v i ↦ v (g i) := by funext v i; cases i using Fin.lastCases <;> simp [g]
  rw [hcomp]; exact TableDFA.accepts_reindex hp hD fun v ↦ by
    rw [show (v ∘ g) = _ from (congrFun hcomp v).symm]; exact hfg v

private lemma accepts_lift_buchi {p k k' : ℕ} (hp : 0 < p) {D : TableDFA} (hD : D.Valid p (k + 1))
    (initIdx : Fin k → Fin k') (lastIdx : Fin k') {L : TableDFA} {hL : L.Valid p k'}
    (hlift : (L.toDFA hp hL).accepts = ((D.toDFA hp hD).comap
      (fun v : Fin k' → Fin p ↦ Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx))).accepts)
    (A : Set (Fin (k + 1) → ℕ)) (hacc : (D.toDFA hp hD).accepts = Nat.buchiLanguage p A) :
    (L.toDFA hp hL).accepts = Nat.buchiLanguage p
      {v : Fin k' → ℕ | Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx) ∈ A} := by
  rw [hlift]; ext w; simp only [DFA.mem_accepts, DFA.eval_comap]
  change (D.toDFA hp hD).eval _ ∈ (D.toDFA hp hD).accept ↔ _
  rw [← DFA.mem_accepts, hacc, Nat.mem_buchiLanguage_iff, Nat.mem_buchiLanguage_iff,
    show Nat.evalTupleWord p (w.map fun v : Fin k' → Fin p ↦
        Fin.snoc (fun i ↦ v (initIdx i)) (v lastIdx)) = Fin.snoc
          (fun i ↦ Nat.evalTupleWord p w (initIdx i)) (Nat.evalTupleWord p w lastIdx) from
      (by funext i; cases i using Fin.lastCases <;>
        simp [Nat.evalTupleWord_def, List.map_map, Function.comp_def])]; rfl

private lemma primrec_divPow_of {α : Type*} [Primcodable α] (d : ℕ) {p k : α → ℕ}
    (hp : Primrec p) (hk : Primrec k) : Primrec (fun y : α × ℕ ↦ y.2 / p y.1 ^ (k y.1 + d)) :=
  Primrec.nat_div.comp Primrec.snd (Primrec.nat_pow.comp (hp.comp Primrec.fst)
    (Primrec.nat_add.comp (hk.comp Primrec.fst) (Primrec.const d)))

private lemma primrec_liftSkip_of {α : Type*} [Primcodable α] (c : ℕ) {p k : α → ℕ}
    {D : α → TableDFA} {q : α × ℕ → ℕ} (hp : Primrec p) (hk : Primrec k) (hD : Primrec D)
    (hq : Primrec q) : Primrec (fun x ↦ (D x).reindex (p x) (k x + c)
      fun a ↦ a % p x ^ k x + q (x, a) * p x ^ k x) :=
  let hpk := Primrec.nat_pow.comp (hp.comp Primrec.fst) (hk.comp Primrec.fst)
  (TableDFA.primrec_reindex hp (Primrec.nat_add.comp hk (Primrec.const c))
    ((Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd hpk)
      (Primrec.nat_mul.comp hq hpk)).to₂) hD).of_eq fun _ ↦ rfl

/-- Lifts a `(k + 1)`-ary `TableDFA` to arity `k + 2` via `(x, y_out, y₁) ↦ (x, y₁)`. -/
def TableDFA.liftSkipK (p k : ℕ) (D : TableDFA) : TableDFA :=
  D.reindex p (k + 2) fun a ↦ a % p ^ k + (a / p ^ (k + 1)) * p ^ k
theorem TableDFA.liftSkipK_def (p k : ℕ) (D : TableDFA) : TableDFA.liftSkipK p k D =
    D.reindex p (k + 2) fun a ↦ a % p ^ k + (a / p ^ (k + 1)) * p ^ k := by rfl
theorem TableDFA.primrec_liftSkipK :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.liftSkipK x.1.1 x.1.2 x.2) :=
  (primrec_liftSkip_of 2 (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
    (primrec_divPow_of 1 (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_liftSkipK {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) : (TableDFA.liftSkipK p k D).Valid p (k + 2) :=
  TableDFA.valid_reindex hD fun _ ha ↦ mod_add_mul_lt_pow_succ
    (by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    (Nat.mod_lt _ (Nat.pow_pos hp))
theorem TableDFA.accepts_liftSkipK {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) {hL : (TableDFA.liftSkipK p k D).Valid p (k + 2)} :
    ((TableDFA.liftSkipK p k D).toDFA hp hL).accepts =
      ((D.toDFA hp hD).comap fun v : Fin (k + 2) → Fin p ↦
        Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc) (v (Fin.last (k + 1)))).accepts :=
  accepts_lift_reindex hp (fun i : Fin k ↦ i.castSucc.castSucc) (Fin.last (k + 1)) hD fun v ↦ by
    rw [show (fun i : Fin k ↦ v i.castSucc.castSucc) = Fin.init (Fin.init v) from rfl,
      tupleCode_snoc, tupleCode_init hp (Fin.init v), tupleCode_init hp v,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ k)), ← tupleCode_last hp v]
theorem TableDFA.accepts_liftSkipK_buchiLanguage {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (A : Set (Fin (k + 1) → ℕ))
    (hacc : (D.toDFA hp hD).accepts = Nat.buchiLanguage p A)
    {hL : (TableDFA.liftSkipK p k D).Valid p (k + 2)} :
    ((TableDFA.liftSkipK p k D).toDFA hp hL).accepts = Nat.buchiLanguage p {v : Fin (k + 2) → ℕ |
      Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc) (v (Fin.last (k + 1))) ∈ A} :=
  accepts_lift_buchi hp hD (fun i : Fin k ↦ i.castSucc.castSucc) (Fin.last (k + 1))
    (TableDFA.accepts_liftSkipK hp hD) A hacc

/-- Lifts a `(k + 1)`-ary `TableDFA` to arity `k + 3` via `(x, y_out, y₁, y₂) ↦ (x, y₁)`. -/
def TableDFA.liftSkipKMid (p k : ℕ) (D : TableDFA) : TableDFA :=
  D.reindex p (k + 3) fun a ↦ a % p ^ k + ((a / p ^ (k + 1)) % p) * p ^ k
theorem TableDFA.liftSkipKMid_def (p k : ℕ) (D : TableDFA) : TableDFA.liftSkipKMid p k D =
    D.reindex p (k + 3) fun a ↦ a % p ^ k + ((a / p ^ (k + 1)) % p) * p ^ k := by rfl
theorem TableDFA.primrec_liftSkipKMid :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.liftSkipKMid x.1.1 x.1.2 x.2) :=
  let hp : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.1) := Primrec.fst.comp Primrec.fst
  let hk : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.2) := Primrec.snd.comp Primrec.fst
  (primrec_liftSkip_of 3 hp hk Primrec.snd
    (Primrec.nat_mod.comp (primrec_divPow_of 1 hp hk) (hp.comp Primrec.fst))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_liftSkipKMid {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) : (TableDFA.liftSkipKMid p k D).Valid p (k + 3) :=
  TableDFA.valid_reindex hD fun _ _ ↦
    mod_add_mul_lt_pow_succ (Nat.mod_lt _ hp) (Nat.mod_lt _ (Nat.pow_pos hp))
theorem TableDFA.accepts_liftSkipKMid {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) {hL : (TableDFA.liftSkipKMid p k D).Valid p (k + 3)} :
    ((TableDFA.liftSkipKMid p k D).toDFA hp hL).accepts =
      ((D.toDFA hp hD).comap fun v : Fin (k + 3) → Fin p ↦
        Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc)
          (v (Fin.last (k + 1)).castSucc)).accepts :=
  accepts_lift_reindex hp (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
    (Fin.last (k + 1)).castSucc hD fun v ↦ by
    rw [show (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc) = Fin.init (Fin.init (Fin.init v))
        from rfl, tupleCode_snoc, tupleCode_init_three hp v,
      show (tupleCode p v / p ^ (k + 1)) % p = (v (Fin.last (k + 1)).castSucc).val from
        by simpa using tupleCode_digit hp v (Fin.last (k + 1)).castSucc]
theorem TableDFA.accepts_liftSkipKMid_buchiLanguage {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (A : Set (Fin (k + 1) → ℕ))
    (hacc : (D.toDFA hp hD).accepts = Nat.buchiLanguage p A)
    {hL : (TableDFA.liftSkipKMid p k D).Valid p (k + 3)} :
    ((TableDFA.liftSkipKMid p k D).toDFA hp hL).accepts =
      Nat.buchiLanguage p {v : Fin (k + 3) → ℕ |
        Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc)
          (v (Fin.last (k + 1)).castSucc) ∈ A} :=
  accepts_lift_buchi hp hD (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
    (Fin.last (k + 1)).castSucc (TableDFA.accepts_liftSkipKMid hp hD) A hacc

/-- Lifts a `(k + 1)`-ary `TableDFA` to arity `k + 3` via `(x, y_out, y₁, y₂) ↦ (x, y₂)`. -/
def TableDFA.liftSkipKLast (p k : ℕ) (D : TableDFA) : TableDFA :=
  D.reindex p (k + 3) fun a ↦ a % p ^ k + (a / p ^ (k + 2)) * p ^ k
theorem TableDFA.liftSkipKLast_def (p k : ℕ) (D : TableDFA) : TableDFA.liftSkipKLast p k D =
    D.reindex p (k + 3) fun a ↦ a % p ^ k + (a / p ^ (k + 2)) * p ^ k := by rfl
theorem TableDFA.primrec_liftSkipKLast :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.liftSkipKLast x.1.1 x.1.2 x.2) :=
  (primrec_liftSkip_of 3 (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
    (primrec_divPow_of 2 (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_liftSkipKLast {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) : (TableDFA.liftSkipKLast p k D).Valid p (k + 3) :=
  TableDFA.valid_reindex hD fun _ ha ↦ mod_add_mul_lt_pow_succ
    (by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    (Nat.mod_lt _ (Nat.pow_pos hp))
theorem TableDFA.accepts_liftSkipKLast {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) {hL : (TableDFA.liftSkipKLast p k D).Valid p (k + 3)} :
    ((TableDFA.liftSkipKLast p k D).toDFA hp hL).accepts =
      ((D.toDFA hp hD).comap fun v : Fin (k + 3) → Fin p ↦
        Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc)
          (v (Fin.last (k + 2)))).accepts :=
  accepts_lift_reindex hp (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
    (Fin.last (k + 2)) hD fun v ↦ by
    rw [show (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc) = Fin.init (Fin.init (Fin.init v))
        from rfl, tupleCode_snoc, tupleCode_init_three hp v, ← tupleCode_last hp v]
theorem TableDFA.accepts_liftSkipKLast_buchiLanguage {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (A : Set (Fin (k + 1) → ℕ))
    (hacc : (D.toDFA hp hD).accepts = Nat.buchiLanguage p A)
    {hL : (TableDFA.liftSkipKLast p k D).Valid p (k + 3)} :
    ((TableDFA.liftSkipKLast p k D).toDFA hp hL).accepts = Nat.buchiLanguage p
      {v : Fin (k + 3) → ℕ |
        Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc.castSucc) (v (Fin.last (k + 2))) ∈ A} :=
  accepts_lift_buchi hp hD (fun i : Fin k ↦ i.castSucc.castSucc.castSucc) (Fin.last (k + 2))
    (TableDFA.accepts_liftSkipKLast hp hD) A hacc

/-- Composes a `(k + 1)`-ary term-graph `TableDFA` with a `(k + 2)`-ary relation `opDFA`. -/
def TableDFA.unaryOp (opDFA : ℕ → ℕ → TableDFA) (p k : ℕ) (D : TableDFA) : TableDFA :=
  TableDFA.projectLast p (k + 1)
    (TableDFA.prodInter p (k + 2) (TableDFA.liftSkipK p k D) (opDFA p k))
theorem TableDFA.unaryOp_def (opDFA : ℕ → ℕ → TableDFA) (p k : ℕ) (D : TableDFA) :
    TableDFA.unaryOp opDFA p k D = TableDFA.projectLast p (k + 1)
      (TableDFA.prodInter p (k + 2) (TableDFA.liftSkipK p k D) (opDFA p k)) := by rfl
theorem TableDFA.primrec_unaryOp {opDFA : ℕ → ℕ → TableDFA} (hop : Primrec₂ opDFA) :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.unaryOp opDFA x.1.1 x.1.2 x.2) :=
  let hp : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.1) := Primrec.fst.comp Primrec.fst
  let hk : Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ x.1.2) := Primrec.snd.comp Primrec.fst
  (TableDFA.primrec_projectLast.comp (Primrec.pair (Primrec.pair hp (Primrec.succ.comp hk))
    (TableDFA.primrec_prodInter.comp (Primrec.pair
      (Primrec.pair hp (Primrec.succ.comp (Primrec.succ.comp hk)))
      (Primrec.pair TableDFA.primrec_liftSkipK (hop.comp hp hk)))))).of_eq fun _ ↦ rfl
theorem TableDFA.valid_unaryOp {opDFA : ℕ → ℕ → TableDFA} {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (hop : (opDFA p k).Valid p (k + 2)) :
    (TableDFA.unaryOp opDFA p k D).Valid p (k + 1) :=
  TableDFA.valid_projectLast (TableDFA.valid_prodInter (TableDFA.valid_liftSkipK hp hD) hop)
theorem TableDFA.accepts_unaryOp_buchiLanguage {opDFA : ℕ → ℕ → TableDFA} {p k : ℕ}
    (hp : 2 ≤ p) {D : TableDFA} (hD : D.Valid p (k + 1))
    (hop : (opDFA p k).Valid p (k + 2)) (g : (Fin k → ℕ) → ℕ) (f : ℕ → ℕ)
    (hD_acc : (D.toDFA (lt_of_lt_of_le (by decide) hp) hD).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g (Fin.init v) = v (Fin.last k)})
    (hop_acc : ((opDFA p k).toDFA (lt_of_lt_of_le (by decide) hp) hop).accepts =
      Nat.buchiLanguage p
        {v : Fin (k + 2) → ℕ | f (v (Fin.last (k + 1))) = v (Fin.last k).castSucc})
    {hU : (TableDFA.unaryOp opDFA p k D).Valid p (k + 1)} :
    ((TableDFA.unaryOp opDFA p k D).toDFA (lt_of_lt_of_le (by decide) hp) hU).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | f (g (Fin.init v)) = v (Fin.last k)} := by
  have hp0 : 0 < p := by omega
  have hv := TableDFA.valid_prodInter (TableDFA.valid_liftSkipK hp0 hD) hop
  rw [accepts_toDFA_eq_of_eq hp0 (TableDFA.unaryOp_def opDFA p k D) hU
      (TableDFA.valid_projectLast hv), TableDFA.accepts_projectLast_buchiLanguage hp hv _
      (accepts_prodInter_buchi hp0 (TableDFA.valid_liftSkipK hp0 hD) hop
        (TableDFA.accepts_liftSkipK_buchiLanguage hp0 hD _ hD_acc) hop_acc)]
  congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init_snoc,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2, fun h ↦ ⟨g (Fin.init v), rfl, h⟩⟩

/-- Successor term-graph combinator `y_out = y₁ + 1` on `TableDFA`. -/
def TableDFA.unarySucc (p k : ℕ) (D : TableDFA) : TableDFA :=
  TableDFA.unaryOp TableDFA.succRelLast p k D
theorem TableDFA.unarySucc_def (p k : ℕ) (D : TableDFA) :
    TableDFA.unarySucc p k D = TableDFA.unaryOp TableDFA.succRelLast p k D := by rfl
theorem TableDFA.primrec_unarySucc :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.unarySucc x.1.1 x.1.2 x.2) :=
  TableDFA.primrec_unaryOp TableDFA.primrec_succRelLast
theorem TableDFA.valid_unarySucc {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) : (TableDFA.unarySucc p k D).Valid p (k + 1) :=
  TableDFA.valid_unaryOp hp hD (TableDFA.valid_succRelLast p k)
theorem TableDFA.accepts_unarySucc_buchiLanguage {p k : ℕ} (hp : 2 ≤ p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (g : (Fin k → ℕ) → ℕ)
    (hD_acc : (D.toDFA (lt_of_lt_of_le (by decide) hp) hD).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g (Fin.init v) = v (Fin.last k)})
    {hU : (TableDFA.unarySucc p k D).Valid p (k + 1)} :
    ((TableDFA.unarySucc p k D).toDFA (lt_of_lt_of_le (by decide) hp) hU).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g (Fin.init v) + 1 = v (Fin.last k)} :=
  TableDFA.accepts_unaryOp_buchiLanguage hp hD (TableDFA.valid_succRelLast p k) g (· + 1)
    hD_acc (TableDFA.accepts_succRelLast hp)

/-- Power-valuation term-graph combinator `y_out = Nat.powVal p y₁` on `TableDFA`. -/
def TableDFA.unaryVp (p k : ℕ) (D : TableDFA) : TableDFA :=
  TableDFA.unaryOp TableDFA.vpRelLast p k D
theorem TableDFA.unaryVp_def (p k : ℕ) (D : TableDFA) :
    TableDFA.unaryVp p k D = TableDFA.unaryOp TableDFA.vpRelLast p k D := by rfl
theorem TableDFA.primrec_unaryVp :
    Primrec (fun x : (ℕ × ℕ) × TableDFA ↦ TableDFA.unaryVp x.1.1 x.1.2 x.2) :=
  TableDFA.primrec_unaryOp TableDFA.primrec_vpRelLast
theorem TableDFA.valid_unaryVp {p k : ℕ} (hp : 0 < p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) : (TableDFA.unaryVp p k D).Valid p (k + 1) :=
  TableDFA.valid_unaryOp hp hD (TableDFA.valid_vpRelLast p k)
theorem TableDFA.accepts_unaryVp_buchiLanguage {p k : ℕ} (hp : 2 ≤ p) {D : TableDFA}
    (hD : D.Valid p (k + 1)) (g : (Fin k → ℕ) → ℕ)
    (hD_acc : (D.toDFA (lt_of_lt_of_le (by decide) hp) hD).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g (Fin.init v) = v (Fin.last k)})
    {hU : (TableDFA.unaryVp p k D).Valid p (k + 1)} :
    ((TableDFA.unaryVp p k D).toDFA (lt_of_lt_of_le (by decide) hp) hU).accepts =
      Nat.buchiLanguage p
        {v : Fin (k + 1) → ℕ | Nat.powVal p (g (Fin.init v)) = v (Fin.last k)} :=
  TableDFA.accepts_unaryOp_buchiLanguage hp hD (TableDFA.valid_vpRelLast p k) g
    (Nat.powVal p) hD_acc (TableDFA.accepts_vpRelLast hp)

/-- Addition term-graph combinator `y_out = y₁ + y₂` on `TableDFA`. -/
def TableDFA.binaryAdd (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA :=
  TableDFA.projectLast p (k + 1) (TableDFA.projectLast p (k + 2)
    (TableDFA.prodInter p (k + 3) (TableDFA.liftSkipKMid p k D₁)
      (TableDFA.prodInter p (k + 3) (TableDFA.liftSkipKLast p k D₂) (TableDFA.addRelLast p k))))
theorem TableDFA.binaryAdd_def (p k : ℕ) (D₁ D₂ : TableDFA) : TableDFA.binaryAdd p k D₁ D₂ =
    TableDFA.projectLast p (k + 1) (TableDFA.projectLast p (k + 2)
      (TableDFA.prodInter p (k + 3) (TableDFA.liftSkipKMid p k D₁)
        (TableDFA.prodInter p (k + 3) (TableDFA.liftSkipKLast p k D₂)
          (TableDFA.addRelLast p k)))) := by rfl
theorem TableDFA.primrec_binaryAdd :
    Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦
      TableDFA.binaryAdd x.1.1 x.1.2 x.2.1 x.2.2) :=
  let hp : Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦ x.1.1) :=
    Primrec.fst.comp Primrec.fst
  let hk : Primrec (fun x : (ℕ × ℕ) × (TableDFA × TableDFA) ↦ x.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hk2 := Primrec.succ.comp (Primrec.succ.comp hk)
  let hinner := TableDFA.primrec_prodInter.comp (Primrec.pair
    (Primrec.pair hp (Primrec.succ.comp hk2))
    (Primrec.pair (TableDFA.primrec_liftSkipKLast.comp
        (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
      (TableDFA.primrec_addRelLast.comp hp hk)))
  let houter := TableDFA.primrec_prodInter.comp (Primrec.pair
    (Primrec.pair hp (Primrec.succ.comp hk2))
    (Primrec.pair (TableDFA.primrec_liftSkipKMid.comp
        (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))) hinner))
  (TableDFA.primrec_projectLast.comp (Primrec.pair (Primrec.pair hp (Primrec.succ.comp hk))
    (TableDFA.primrec_projectLast.comp (Primrec.pair (Primrec.pair hp hk2) houter)))).of_eq
    fun _ ↦ rfl
theorem TableDFA.valid_binaryAdd {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p (k + 1)) (h₂ : D₂.Valid p (k + 1)) :
    (TableDFA.binaryAdd p k D₁ D₂).Valid p (k + 1) :=
  TableDFA.valid_projectLast (TableDFA.valid_projectLast (TableDFA.valid_prodInter
    (TableDFA.valid_liftSkipKMid hp h₁) (TableDFA.valid_prodInter
      (TableDFA.valid_liftSkipKLast hp h₂) (TableDFA.valid_addRelLast p k))))
theorem TableDFA.accepts_binaryAdd_buchiLanguage {p k : ℕ} (hp : 2 ≤ p) {D₁ D₂ : TableDFA}
    (h₁ : D₁.Valid p (k + 1)) (h₂ : D₂.Valid p (k + 1)) (g₁ g₂ : (Fin k → ℕ) → ℕ)
    (h₁_acc : (D₁.toDFA (lt_of_lt_of_le (by decide) hp) h₁).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g₁ (Fin.init v) = v (Fin.last k)})
    (h₂_acc : (D₂.toDFA (lt_of_lt_of_le (by decide) hp) h₂).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ | g₂ (Fin.init v) = v (Fin.last k)})
    {hB : (TableDFA.binaryAdd p k D₁ D₂).Valid p (k + 1)} :
    ((TableDFA.binaryAdd p k D₁ D₂).toDFA (lt_of_lt_of_le (by decide) hp) hB).accepts =
      Nat.buchiLanguage p
        {v : Fin (k + 1) → ℕ | g₁ (Fin.init v) + g₂ (Fin.init v) = v (Fin.last k)} := by
  have hp0 : 0 < p := by omega
  have hv2 := TableDFA.valid_prodInter (TableDFA.valid_liftSkipKLast hp0 h₂)
    (TableDFA.valid_addRelLast p k)
  have hv1 := TableDFA.valid_prodInter (TableDFA.valid_liftSkipKMid hp0 h₁) hv2
  rw [accepts_toDFA_eq_of_eq hp0 (TableDFA.binaryAdd_def p k D₁ D₂) hB
      (TableDFA.valid_projectLast (TableDFA.valid_projectLast hv1)),
    TableDFA.accepts_projectLast_buchiLanguage hp (TableDFA.valid_projectLast hv1) _
      (TableDFA.accepts_projectLast_buchiLanguage hp hv1 _
        (accepts_prodInter_buchi hp0 (TableDFA.valid_liftSkipKMid hp0 h₁) hv2
          (TableDFA.accepts_liftSkipKMid_buchiLanguage hp0 h₁ _ h₁_acc)
          (accepts_prodInter_buchi hp0 (TableDFA.valid_liftSkipKLast hp0 h₂)
            (TableDFA.valid_addRelLast p k)
            (TableDFA.accepts_liftSkipKLast_buchiLanguage hp0 h₂ _ h₂_acc)
            (TableDFA.accepts_addRelLast hp)))
        (hP := TableDFA.valid_projectLast hv1))]
  congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init_snoc,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun ⟨_, _, h1, h2, hadd⟩ ↦ h1 ▸ h2 ▸ hadd,
    fun h ↦ ⟨g₁ (Fin.init v), g₂ (Fin.init v), rfl, rfl, h⟩⟩

/-! ### 8. Concrete Witnesses -/

/-- Positive witness: `TableDFA.eqCoord 2 1 0` has `acceptsEmpty = true`. -/
theorem TableDFA.eqCoord_two_one_zero_acceptsEmpty :
    (TableDFA.eqCoord 2 1 0).acceptsEmpty = true := by
  rw [acceptsEmpty_def, acceptAt_def, eqCoord_def]; rfl

/-- Negative witness: `TableDFA.succRelLast 2 0` rejects the empty word (`0 + 1 ≠ 0`). -/
theorem TableDFA.succRelLast_two_zero_not_acceptsEmpty :
    (TableDFA.succRelLast 2 0).acceptsEmpty = false := by
  rw [acceptsEmpty_def, acceptAt_def, succRelLast_def]; rfl

end FirstOrder.Buchi
