module

public import CslibFrontier.Computability.Complexity.Classes.Space
public import PaperLib.Computability.Automata.DFAIntersection.Basic
public import PaperLib.Computability.Automata.DFAIntersection.History

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Reduction Automata for `PSPACE`-Hardness of DFA Intersection

Constructs the seven families of single-accepting-state DFAs in Kozen's 1977 polynomial-time
reduction from an arbitrary `PSPACE` Turing machine `M` (with `k` work tapes, state space `Q`, and
polynomial space bound `S(n) = max 1 (C * (n + 1) ^ d)`):

* `PaperLib.dfaFmt`: history word framing and unique-head checker.
* `PaperLib.dfaInit`: initial-configuration block checker.
* `PaperLib.dfaAcc`: halting and output-summary `[true]` checker.
* `PaperLib.dfaHdrIn`, `PaperLib.dfaHdrWork`: intra-block input/work-symbol header consistency.
* `PaperLib.dfaHdrStep`: parity-split header state/output step checkers.
* `PaperLib.dfaIn`: parity-split local input-head transition checkers.
* `PaperLib.dfaWork`: parity-split local work-tape cell transition checkers.

Also proves well-formedness (`reductionInstance_wellFormed`) and polynomial-time constructibility
(`computableInPolyTime_reductionInstance`).

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Cslib Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite symbol encodings and slot-dispatch helpers -/

/-- Canonical finite enumeration of the history alphabet `HistSym k Q`. -/
@[expose] noncomputable def symEquiv (k : ℕ) (Q : Type) [Fintype Q] :
    HistSym k Q ≃ Fin (Fintype.card (HistSym k Q)) :=
  Fintype.equivFin (HistSym k Q)

/-- Explicit 3-way enumeration of `Option Bool`. -/
@[expose] def optBoolEquiv : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some false
    | ⟨2, _⟩ => some true
  left_inv x := by rcases x with _ | ⟨_ | _⟩ <;> rfl
  right_inv x := by rcases x with ⟨v, hv⟩; interval_cases v <;> rfl

@[simp] theorem optBoolEquiv_none : optBoolEquiv none = 0 := rfl
@[simp] theorem optBoolEquiv_some_false : optBoolEquiv (some false) = 1 := rfl
@[simp] theorem optBoolEquiv_some_true : optBoolEquiv (some true) = 2 := rfl

/-- Explicit 6-way enumeration of `Option Bool × Bool`. -/
@[expose] def workCellEquiv : Option Bool × Bool ≃ Fin 6 where
  toFun p := ⟨(optBoolEquiv p.1).val * 2 + p.2.toNat, by
    have h := (optBoolEquiv p.1).isLt
    cases p.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
  invFun i := (optBoolEquiv.symm ⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨s, b⟩
    rcases s with _ | ⟨_ | _⟩ <;> cases b <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    interval_cases v <;> ext <;> simp [optBoolEquiv]

/-- Finite enumeration of `(state, outSumm)` pairs in `Option Q × OutputSummary`. -/
@[expose] noncomputable def outPairEquiv (Q : Type) [Fintype Q] :
    Option Q × OutputSummary ≃ Fin (Fintype.card (Option Q × OutputSummary)) :=
  Fintype.equivFin (Option Q × OutputSummary)

theorem card_outPair_pos (Q : Type) [Fintype Q] :
    0 < Fintype.card (Option Q × OutputSummary) :=
  Fintype.card_pos_iff.mpr ⟨(none, .empty)⟩

/-- Finite enumeration of local tape actions `Option (Option (Option Bool) × SignType)`. -/
@[expose] noncomputable def workActEquiv :
    Option (Option (Option Bool) × SignType) ≃
      Fin (Fintype.card (Option (Option (Option Bool) × SignType))) :=
  Fintype.equivFin (Option (Option (Option Bool) × SignType))

/-- Finite enumeration of work-scan slots `(act, hdPrev, symCur, hdCur)`. -/
@[expose] noncomputable def workSlotEquiv :
    (Option (Option (Option Bool) × SignType) × Bool × Option Bool × Bool) ≃
      Fin (Fintype.card (Option (Option (Option Bool) × SignType) × Bool × Option Bool × Bool)) :=
  Fintype.equivFin _

/-- Explicit 12-way slot encoding of `(dir : Fin 3, bPrev : Bool, bCur : Bool)`. -/
@[expose] def inSlotEquiv : (Fin 3 × Bool × Bool) ≃ Fin 12 where
  toFun p := ⟨p.1.val * 4 + p.2.1.toNat * 2 + p.2.2.toNat, by
    have h := p.1.isLt
    cases p.2.1 <;> cases p.2.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
  invFun s :=
    (⟨s.val / 4, by omega⟩, decide ((s.val / 2) % 2 = 1), decide (s.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨d, hd⟩, b1, b2⟩
    interval_cases d <;> cases b1 <;> cases b2 <;> simp
  right_inv s := by
    rcases s with ⟨v, hv⟩
    interval_cases v <;> simp

/-- Auxiliary list dispatcher for contiguous uniform-stride intervals `[base + s*stride, ...)`. -/
@[expose] def findSlotAux {K : ℕ} (base stride q : ℕ) (branch : Fin K → ℕ → ℕ) (default : ℕ) :
    List (Fin K) → ℕ
  | [] => default
  | s :: rest =>
    if decide (base + s.val * stride ≤ q) && decide (q < base + (s.val + 1) * stride) then
      branch s (q - (base + s.val * stride))
    else
      findSlotAux base stride q branch default rest

/-- Dispatch `q` over `K` contiguous intervals `[base + s * stride, base + (s + 1) * stride)`. -/
@[expose] def findSlot (K base stride q : ℕ) (branch : Fin K → ℕ → ℕ) (default : ℕ) : ℕ :=
  findSlotAux base stride q branch default (List.finRange K)

private lemma findSlotAux_eq {K : ℕ} (base stride q : ℕ) (branch : Fin K → ℕ → ℕ) (default : ℕ)
    (l : List (Fin K)) {s₀ : Fin K} {pos : ℕ} (hs₀ : s₀ ∈ l)
    (hq : q = base + s₀.val * stride + pos) (hpos : pos < stride) :
    findSlotAux base stride q branch default l = branch s₀ pos := by
  induction l with
  | nil => cases hs₀
  | cons s rest ih =>
    simp only [findSlotAux]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have heq : s.val = s₀.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := Nat.mul_le_mul_right stride (show s.val + 1 ≤ s₀.val by omega); omega
        · have := Nat.mul_le_mul_right stride (show s₀.val + 1 ≤ s.val by omega)
          have := Nat.add_one_mul s₀.val stride; omega
      have hsf : s = s₀ := Fin.ext heq; subst hsf
      rw [show q - (base + s.val * stride) = pos by omega]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hc
      have hne : s ≠ s₀ := by
        rintro rfl; have := Nat.add_one_mul s.val stride; exact absurd (hc (by omega)) (by omega)
      exact ih ((List.mem_cons.mp hs₀).resolve_left hne.symm)

theorem findSlot_eq {K : ℕ} (base stride : ℕ) (branch : Fin K → ℕ → ℕ) (default : ℕ)
    (s₀ : Fin K) {pos : ℕ} (hpos : pos < stride) :
    findSlot K base stride (base + s₀.val * stride + pos) branch default = branch s₀ pos :=
  findSlotAux_eq base stride (base + s₀.val * stride + pos) branch default (List.finRange K)
    (List.mem_finRange s₀) rfl hpos

theorem findSlotAux_eq_default {K : ℕ} (base stride q : ℕ) (branch : Fin K → ℕ → ℕ)
    (default : ℕ) :
    ∀ l : List (Fin K),
      (∀ s ∈ l, ¬(base + s.val * stride ≤ q ∧ q < base + (s.val + 1) * stride)) →
      findSlotAux base stride q branch default l = default
  | [], _ => rfl
  | s :: rest, h => by
    have hs := h s List.mem_cons_self
    have hcond : (decide (base + s.val * stride ≤ q) &&
        decide (q < base + (s.val + 1) * stride)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : base + s.val * stride ≤ q
      · right; exact decide_eq_false fun h2 => hs ⟨h1, h2⟩
      · left; exact decide_eq_false h1
    simp only [findSlotAux, hcond, Bool.false_eq_true, ↓reduceIte]
    exact findSlotAux_eq_default base stride q branch default rest fun s' hs' =>
      h s' (List.mem_cons_of_mem _ hs')

theorem findSlot_eq_default {K : ℕ} (base stride q : ℕ) (branch : Fin K → ℕ → ℕ)
    (default : ℕ) (hq : q < base ∨ base + K * stride ≤ q) :
    findSlot K base stride q branch default = default := by
  refine findSlotAux_eq_default base stride q branch default (List.finRange K) fun s _ h => ?_
  rcases hq with hq | hq
  · omega
  · have hmul : (s.val + 1) * stride ≤ K * stride := Nat.mul_le_mul_right _ s.isLt
    omega

theorem findSlot_lt {K : ℕ} (base stride q : ℕ) (branch : Fin K → ℕ → ℕ) (default : ℕ)
    {M : ℕ} (hb : ∀ s pos, pos < stride → branch s pos < M) (hd : default < M) :
    findSlot K base stride q branch default < M := by
  unfold findSlot
  induction List.finRange K with
  | nil => exact hd
  | cons s rest ih =>
    simp only [findSlotAux]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hmul : (s.val + 1) * stride = s.val * stride + stride := Nat.succ_mul s.val stride
      exact hb s (q - (base + s.val * stride)) (by omega)
    · exact ih

theorem computableInPolyTime_congr {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encIn encOut :=
  funext h ▸ hf

theorem computableInPolyTime_boolAnd {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  computableInPolyTime_congr (bool_and.comp (hf.prod hg)) fun _ => rfl

theorem computableInPolyTime_boolOr {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  computableInPolyTime_congr (bool_or.comp (hf.prod hg)) fun _ => rfl

theorem computableInPolyTime_iteDec {α β : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {P : α → Prop} [∀ a, Decidable (P a)] {f g : α → β}
    (hc : ComputableInPolyTime (fun a => decide (P a)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encMid)
    (hg : ComputableInPolyTime g encIn encMid) :
    ComputableInPolyTime (fun a => if P a then f a else g a) encIn encMid :=
  computableInPolyTime_congr (ComputableInPolyTime.ite hc hf hg) fun _ => by
    simp only [decide_eq_true_eq]

theorem computableInPolyTime_eqDec {α : Type} {encIn : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun a => decide (l a = r a)) encIn encBool :=
  computableInPolyTime_congr (unary_beq hl hr) fun a => by
    by_cases h : l a = r a <;> simp [h]

theorem computableInPolyTime_andDec {α : Type} {encIn : α ↪ List Bool}
    {P R : α → Prop} [∀ a, Decidable (P a)] [∀ a, Decidable (R a)]
    (hp : ComputableInPolyTime (fun a => decide (P a)) encIn encBool)
    (hr : ComputableInPolyTime (fun a => decide (R a)) encIn encBool) :
    ComputableInPolyTime (fun a => decide (P a ∧ R a)) encIn encBool :=
  computableInPolyTime_congr (computableInPolyTime_boolAnd hp hr) fun _ => by simp

private lemma computableInPolyTime_findSlotAux {K : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {base stride : α → ℕ} {branch : Fin K → α × ℕ → ℕ} {default : α × ℕ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hstride : ComputableInPolyTime stride encIn encUnary)
    (hbranch : ∀ s : Fin K, ComputableInPolyTime (branch s) (encPair encIn encUnary) encUnary)
    (hdef : ComputableInPolyTime default (encPair encIn encUnary) encUnary) (l : List (Fin K)) :
    ComputableInPolyTime
      (fun p : α × ℕ => findSlotAux (base p.1) (stride p.1) p.2
        (fun s pos => branch s (p.1, pos)) (default p) l)
      (encPair encIn encUnary) encUnary := by
  induction l with
  | nil => exact hdef
  | cons s rest ih =>
    have ha : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair encIn encUnary) encIn :=
      fst _ _
    have hq : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encUnary :=
      snd _ _
    have hb := hbase.comp ha
    have hs := hstride.comp ha
    have hlo := unary_add' hb (unary_mul' (const s.val) hs)
    have hhi := unary_add' hb (unary_mul' (const (s.val + 1)) hs)
    have hcond := computableInPolyTime_boolAnd (unary_le' hlo hq) (unary_lt' hq hhi)
    have hbr := (hbranch s).comp (ha.prod (unary_sub' hq hlo))
    exact computableInPolyTime_congr (ComputableInPolyTime.ite hcond hbr ih) fun _ => rfl

theorem computableInPolyTime_findSlot {K : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {base stride : α → ℕ} {branch : Fin K → α × ℕ → ℕ} {default : α × ℕ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hstride : ComputableInPolyTime stride encIn encUnary)
    (hbranch : ∀ s : Fin K, ComputableInPolyTime (branch s) (encPair encIn encUnary) encUnary)
    (hdef : ComputableInPolyTime default (encPair encIn encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : α × ℕ => findSlot K (base p.1) (stride p.1) p.2
        (fun s pos => branch s (p.1, pos)) (default p))
      (encPair encIn encUnary) encUnary :=
  computableInPolyTime_findSlotAux hbase hstride hbranch hdef (List.finRange K)

theorem computableInPolyTime_anyFinConst {k : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {test : α → Fin k → Bool}
    (htest : ∀ i : Fin k, ComputableInPolyTime (fun a => test a i) encIn encBool) :
    ComputableInPolyTime (fun a => (List.finRange k).any (test a)) encIn encBool := by
  have hrec : ∀ l : List (Fin k),
      ComputableInPolyTime (fun a => l.any (test a)) encIn encBool := by
    intro l
    induction l with
    | nil => exact computableInPolyTime_congr (const false) fun _ => rfl
    | cons i rest ih =>
      exact computableInPolyTime_congr (computableInPolyTime_boolOr (htest i) ih) fun _ => by
        simp [List.any_cons]
  exact hrec (List.finRange k)

/-! ### 1. Framing and unique-head checker `D_fmt` -/

/-- Symbol-level transition function for `dfaFmt`. States:
`0` dead, `1` accept, `2` init, `3` after first `#`, `4` expect `#`, `5` after subsequent `#`,
`6 + L * seen + pos` (`1 ≤ pos < L`). -/
@[expose] def dfaFmtStepSym {k : ℕ} {Q : Type} (n S q : ℕ) (sym : HistSym k Q) : ℕ :=
  let L := blockLength n k S
  let W := 2 * S + 1
  if q = 2 then
    match sym with | .hash => 3 | _ => 0
  else if q = 3 then
    match sym with | .hdr _ => 7 | _ => 0
  else if q = 4 then
    match sym with | .hash => 5 | _ => 0
  else if q = 5 then
    match sym with | .dollar => 1 | .hdr _ => 7 | _ => 0
  else
    findSlot 2 6 L q
      (fun seenFin pos =>
        let seen := decide (seenFin.val = 1)
        if 1 ≤ pos ∧ pos < n + 3 then
          match sym with
          | .inBit b =>
            if b && seen then 0
            else
              let seen' := seen || b
              if pos = n + 2 then
                if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
              else
                6 + seen'.toNat * L + (pos + 1)
          | _ => 0
        else if n + 3 ≤ pos ∧ pos < L then
          match sym with
          | .workCell _ hd =>
            if hd && seen then 0
            else
              let seen' := seen || hd
              let atEnd := (List.finRange k).any fun i : Fin k =>
                pos == (n + 3) + (i.val + 1) * W - 1
              if atEnd then
                if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
              else
                if pos + 1 < L then 6 + seen'.toNat * L + (pos + 1) else 0
          | _ => 0
        else 0)
      0

/-- Transition function for `dfaFmt`. -/
@[expose] noncomputable def dfaFmtStep (k : ℕ) (Q : Type) [Fintype Q]
    (n S q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaFmtStepSym n S q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Framing and unique-head checker `D_fmt`. -/
@[expose] noncomputable def dfaFmt (k : ℕ) (Q : Type) [Fintype Q]
    (n S : ℕ) : SingleAcceptDFA :=
  mkSingleAcceptDFA (6 + 2 * blockLength n k S) 2 1 (dfaFmtStep k Q n S)
    (Fintype.card (HistSym k Q))

theorem dfaFmt_def (k : ℕ) (Q : Type) [Fintype Q] (n S : ℕ) :
    dfaFmt k Q n S =
      mkSingleAcceptDFA (6 + 2 * blockLength n k S) 2 1 (dfaFmtStep k Q n S)
        (Fintype.card (HistSym k Q)) := rfl

theorem dfaFmtStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (n S q c : ℕ) (hc : c < Fintype.card (HistSym k Q)) :
    dfaFmtStep k Q n S q c = dfaFmtStepSym n S q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaFmtStep, hc]

theorem dfaFmtStepSym_zero {k : ℕ} {Q : Type} (n S : ℕ) (sym : HistSym k Q) :
    dfaFmtStepSym n S 0 sym = 0 := by
  dsimp only [dfaFmtStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq_default 6 (blockLength n k S) 0 _ 0 (Or.inl (by omega))

theorem dfaFmtStepSym_one {k : ℕ} {Q : Type} (n S : ℕ) (sym : HistSym k Q) :
    dfaFmtStepSym n S 1 sym = 0 := by
  dsimp only [dfaFmtStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq_default 6 (blockLength n k S) 1 _ 0 (Or.inl (by omega))

theorem dfaFmtStepSym_four_hash {k : ℕ} {Q : Type} (n S : ℕ) :
    dfaFmtStepSym (k := k) (Q := Q) n S 4 .hash = 5 := rfl

theorem dfaFmtStepSym_hdr {k : ℕ} {Q : Type} (n S : ℕ) (h : Header k Q) (isInit : Bool) :
    dfaFmtStepSym n S (if isInit then 3 else 5) (.hdr h) = 7 := by
  cases isInit <;> rfl

theorem dfaFmtStepSym_slot {k : ℕ} {Q : Type} (n S : ℕ) (seen : Bool)
    {pos : ℕ} (hpos : pos < blockLength n k S) (sym : HistSym k Q) :
    dfaFmtStepSym n S (6 + seen.toNat * blockLength n k S + pos) sym =
      let L := blockLength n k S
      let W := 2 * S + 1
      if 1 ≤ pos ∧ pos < n + 3 then
        match sym with
        | .inBit b =>
          if b && seen then 0
          else
            let seen' := seen || b
            if pos = n + 2 then
              if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
            else 6 + seen'.toNat * L + (pos + 1)
        | _ => 0
      else if n + 3 ≤ pos ∧ pos < L then
        match sym with
        | .workCell _ hd =>
          if hd && seen then 0
          else
            let seen' := seen || hd
            let atEnd := (List.finRange k).any fun i : Fin k => pos == (n + 3) + (i.val + 1) * W - 1
            if atEnd then
              if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
            else if pos + 1 < L then 6 + seen'.toNat * L + (pos + 1) else 0
        | _ => 0
      else 0 := by
  dsimp only [dfaFmtStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq 6 (blockLength n k S) _ 0 ⟨seen.toNat, by cases seen <;> simp⟩ hpos]
  cases seen <;> rfl

theorem dfaFmt_wellFormed (k : ℕ) (Q : Type) [Fintype Q] (n S : ℕ) :
    (dfaFmt k Q n S).WellFormed (Fintype.card (HistSym k Q)) := by
  have hL : 3 ≤ blockLength n k S := by rw [blockLength_eq]; omega
  have hnL : n + 3 ≤ blockLength n k S := by rw [blockLength_eq]; omega
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaFmtStep dfaFmtStepSym
  simp only [hc, ↓reduceDIte]
  by_cases h2 : q = 2
  · simp only [h2, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · simp only [h2, ↓reduceIte]
    by_cases h3 : q = 3
    · simp only [h3, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
    · simp only [h3, ↓reduceIte]
      by_cases h4 : q = 4
      · simp only [h4, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
      · simp only [h4, ↓reduceIte]
        by_cases h5 : q = 5
        · simp only [h5, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
        · simp only [h5, ↓reduceIte]
          refine findSlot_lt 6 (blockLength n k S) q _ 0 (fun seenFin pos hpos => ?_) (by omega)
          by_cases hc1 : 1 ≤ pos ∧ pos < n + 3
          · simp only [hc1, and_self, ↓reduceIte]
            cases (symEquiv k Q).symm ⟨c, hc⟩ with
            | inBit b =>
              dsimp only
              have hmul : (decide (seenFin.val = 1) || b).toNat * blockLength n k S ≤
                  blockLength n k S := by
                simpa using Nat.mul_le_mul_right (blockLength n k S) (Bool.toNat_le _)
              repeat' (first | split | omega)
            | _ => dsimp only; omega
          · simp only [hc1, ↓reduceIte]
            by_cases hc2 : n + 3 ≤ pos ∧ pos < blockLength n k S
            · simp only [hc2, and_self, ↓reduceIte]
              cases (symEquiv k Q).symm ⟨c, hc⟩ with
              | workCell _ hd =>
                dsimp only
                have hmul : (decide (seenFin.val = 1) || hd).toNat * blockLength n k S ≤
                    blockLength n k S := by
                  simpa using Nat.mul_le_mul_right (blockLength n k S) (Bool.toNat_le _)
                repeat' (first | split | omega)
              | _ => dsimp only; omega
            · simp only [hc2, ↓reduceIte]; omega

private lemma computableInPolyTime_ns_blockLength (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => blockLength p.1 k p.2)
      (encPair encUnary encUnary) encUnary :=
  computableInPolyTime_congr
    (unary_add' (unary_add' (const 1) (unary_add' (fst _ _) (const 2)))
      (unary_mul' (const k) (unary_add' (unary_mul' (const 2) (snd _ _)) (const 1))))
    fun p => (blockLength_eq p.1 k p.2).symm

private lemma computableInPolyTime_nsq_blockLength (k : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => blockLength p.1.1 k p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  (computableInPolyTime_ns_blockLength k).comp (fst _ _)

private lemma computableInPolyTime_dfaFmtInBit (k : ℕ) (Q : Type)
    (s : HistSym k Q) (seenFin : Fin 2) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .inBit b =>
          if b && decide (seenFin.val = 1) then 0
          else
            let seen' := decide (seenFin.val = 1) || b
            if p.2 = p.1.1 + 2 then
              if !seen' then 0
              else if p.2 + 1 = blockLength p.1.1 k p.1.2 then 4 else 6 + (p.2 + 1)
            else 6 + seen'.toNat * blockLength p.1.1 k p.1.2 + (p.2 + 1)
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNS := encPair encUnary encUnary
  let encNSQ := encPair encNS encUnary
  cases s with
  | inBit b =>
    dsimp only
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
    have hn' := (fst (encUnary) (encUnary)).comp (fst encNS encUnary)
    have hL' := computableInPolyTime_nsq_blockLength k
    have hn2 := unary_add' hn' (const 2)
    have hpos1 := unary_add' hq (const 1)
    by_cases hbad : (b && decide (seenFin.val = 1)) = true
    · exact computableInPolyTime_congr (const 0) fun _ => by simp [hbad]
    · have hT : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ =>
            if !(decide (seenFin.val = 1) || b) then 0
            else if p.2 + 1 = blockLength p.1.1 k p.1.2 then 4 else 6 + (p.2 + 1))
          encNSQ encUnary := by
        by_cases hns' : (!(decide (seenFin.val = 1) || b)) = true
        · exact computableInPolyTime_congr (const 0) fun _ => by simp [hns']
        · exact computableInPolyTime_congr
            (computableInPolyTime_iteDec (computableInPolyTime_eqDec hpos1 hL')
              (const 4) (unary_add' (const 6) hpos1))
            fun _ => by simp [hns']
      have hE := unary_add' (unary_add' (const 6)
        (unary_mul' (const (decide (seenFin.val = 1) || b).toNat) hL')) hpos1
      exact computableInPolyTime_congr
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hn2) hT hE)
        fun _ => by simp [hbad]
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaFmtWorkCell (k : ℕ) (Q : Type)
    (s : HistSym k Q) (seenFin : Fin 2) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .workCell _ hd =>
          if hd && decide (seenFin.val = 1) then 0
          else
            let seen' := decide (seenFin.val = 1) || hd
            let atEnd := (List.finRange k).any fun i : Fin k =>
              p.2 == (p.1.1 + 3) + (i.val + 1) * (2 * p.1.2 + 1) - 1
            if atEnd then
              if !seen' then 0
              else if p.2 + 1 = blockLength p.1.1 k p.1.2 then 4 else 6 + (p.2 + 1)
            else if p.2 + 1 < blockLength p.1.1 k p.1.2 then
              6 + seen'.toNat * blockLength p.1.1 k p.1.2 + (p.2 + 1) else 0
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNS := encPair encUnary encUnary
  let encNSQ := encPair encNS encUnary
  cases s with
  | workCell _ hd =>
    dsimp only
    have hns : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1) encNSQ encNS := fst _ _
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
    have hW' := unary_add' (unary_mul' (const 2) ((snd _ _).comp hns)) (const 1)
    have hL' := computableInPolyTime_nsq_blockLength k
    have hn3 := unary_add' ((fst _ _).comp hns) (const 3)
    have hpos1 := unary_add' hq (const 1)
    by_cases hbad : (hd && decide (seenFin.val = 1)) = true
    · exact computableInPolyTime_congr (const 0) fun _ => by simp [hbad]
    · have hEnd := computableInPolyTime_anyFinConst fun i : Fin k =>
        unary_beq hq (unary_sub' (unary_add' hn3 (unary_mul' (const (i.val + 1)) hW')) (const 1))
      have hT : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ =>
            if !(decide (seenFin.val = 1) || hd) then 0
            else if p.2 + 1 = blockLength p.1.1 k p.1.2 then 4 else 6 + (p.2 + 1))
          encNSQ encUnary := by
        by_cases hns' : (!(decide (seenFin.val = 1) || hd)) = true
        · exact computableInPolyTime_congr (const 0) fun _ => by simp [hns']
        · exact computableInPolyTime_congr
            (computableInPolyTime_iteDec (computableInPolyTime_eqDec hpos1 hL')
              (const 4) (unary_add' (const 6) hpos1))
            fun _ => by simp [hns']
      have hE := computableInPolyTime_iteDec (unary_lt' hpos1 hL')
        (unary_add' (unary_add' (const 6)
          (unary_mul' (const (decide (seenFin.val = 1) || hd).toNat) hL')) hpos1)
        (const 0)
      exact computableInPolyTime_congr (ComputableInPolyTime.ite hEnd hT hE) fun _ => by
        simp [hbad]
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaFmtBranch (k : ℕ) (Q : Type)
    (s : HistSym k Q) (seenFin : Fin 2) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let n := p.1.1; let S := p.1.2; let L := blockLength n k S; let W := 2 * S + 1
        let pos := p.2; let seen := decide (seenFin.val = 1)
        if 1 ≤ pos ∧ pos < n + 3 then
          match s with
          | .inBit b =>
            if b && seen then 0
            else
              let seen' := seen || b
              if pos = n + 2 then
                if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
              else 6 + seen'.toNat * L + (pos + 1)
          | _ => 0
        else if n + 3 ≤ pos ∧ pos < L then
          match s with
          | .workCell _ hd =>
            if hd && seen then 0
            else
              let seen' := seen || hd
              let atEnd := (List.finRange k).any fun i : Fin k =>
                pos == (n + 3) + (i.val + 1) * W - 1
              if atEnd then
                if !seen' then 0 else if pos + 1 = L then 4 else 6 + (pos + 1)
              else if pos + 1 < L then 6 + seen'.toNat * L + (pos + 1) else 0
          | _ => 0
        else 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNS := encPair encUnary encUnary
  let encNSQ := encPair encNS encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
  have hn3 := unary_add' ((fst _ _).comp (fst encNS encUnary)) (const 3)
  have hc1 := computableInPolyTime_andDec (unary_le' (const 1) hq) (unary_lt' hq hn3)
  have hc2 := computableInPolyTime_andDec
    (unary_le' hn3 hq) (unary_lt' hq (computableInPolyTime_nsq_blockLength k))
  exact computableInPolyTime_iteDec hc1 (computableInPolyTime_dfaFmtInBit k Q s seenFin)
    (computableInPolyTime_iteDec hc2 (computableInPolyTime_dfaFmtWorkCell k Q s seenFin) (const 0))

private lemma computableInPolyTime_dfaFmtSym (k : ℕ) (Q : Type) (s : HistSym k Q) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => dfaFmtStepSym p.1.1 p.1.2 p.2 s)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNSQ := encPair (encPair encUnary encUnary) encUnary
  let v2 : ℕ := match s with | .hash => 3 | _ => 0
  let v3 : ℕ := match s with | .hdr _ => 7 | _ => 0
  let v4 : ℕ := match s with | .hash => 5 | _ => 0
  let v5 : ℕ := match s with | .dollar => 1 | .hdr _ => 7 | _ => 0
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
  have hFind := computableInPolyTime_findSlot (const 6) (computableInPolyTime_ns_blockLength k)
    (fun seenFin => computableInPolyTime_dfaFmtBranch k Q s seenFin) (const 0)
  have hStep :=
    computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
      (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3)) (const v3)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4)) (const v4)
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 5)) (const v5)
            hFind)))
  exact computableInPolyTime_congr hStep fun _ => by dsimp only [dfaFmtStepSym]; rfl

private lemma computableInPolyTime_dfaFmtCore (k : ℕ) (Q : Type) [Fintype Q] :
    ComputableInPolyTime (fun p : ℕ × ℕ => dfaFmt k Q p.1 p.2)
      (encPair encUnary encUnary) encSingleAcceptDFA := by
  have hNum := unary_add' (const 6) (unary_mul' (const 2) (computableInPolyTime_ns_blockLength k))
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    hNum (const 2) (const 1) fun c hc => ?_
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr
    (computableInPolyTime_dfaFmtSym k Q ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
      simp only [dfaFmtStep, hc, ↓reduceDIte]

theorem computableInPolyTime_dfaFmt (k : ℕ) (Q : Type) [Fintype Q] :
    ComputableInPolyTime (fun p : List Bool × ℕ => dfaFmt k Q p.1.length p.2)
      (encPair encBits encUnary) encSingleAcceptDFA :=
  computableInPolyTime_congr
    ((computableInPolyTime_dfaFmtCore k Q).comp ((length_bits.comp (fst _ _)).prod (snd _ _)))
    fun _ => rfl

/-! ### 2. Initial-block checker `D_init` -/

/-- Test whether a fixed history symbol equals `HistSym.hdr (cfgHeader (M.initCfg x))`. -/
@[expose] def isInitHeader {k : ℕ} {Q : Type} [DecidableEq Q] (M : MultiTapeTM k Bool Q)
    (x : List Bool) (sym : HistSym k Q) : Bool :=
  match sym with
  | .hdr h =>
    (h.state == some M.q₀) &&
      (match h.inSym with
      | none => x.isEmpty
      | some b => !x.isEmpty && (x.getD 0 false == b)) &&
      decide (h.workSyms = fun _ => none) &&
      (h.outSumm == .empty)
  | _ => false

theorem isInitHeader_eq_true_iff {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (sym : HistSym k Q) :
    isInitHeader M x sym = true ↔ sym = HistSym.hdr (cfgHeader (M.initCfg x)) := by
  have hst : (M.initCfg x).state = some M.q₀ := rfl
  have hin : (M.initCfg x).inputSymbol = inputAt x 1 := inputSymbol_eq_inputAt (M.initCfg x)
  have hw : (M.initCfg x).workTapeSymbols = fun _ => none := by
    funext i; simp [MultiTapeNTM.initCfg, Cfg.workTapeSymbols]
  have hout : (M.initCfg x).output = [] := rfl
  cases sym with
  | hdr h =>
    rw [cfgHeader_eq, hst, hin, hw, hout, OutputSummary.summ_nil]
    simp only [isInitHeader, HistSym.hdr.injEq, Header.ext_iff, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, ?_, h3, h4⟩
      cases hinSym : h.inSym with
      | none =>
        rw [hinSym] at h2
        cases x with
        | nil => rfl
        | cons _ _ => simp at h2
      | some b =>
        rw [hinSym] at h2
        cases x with
        | nil => simp at h2
        | cons a _ =>
          simp only [List.isEmpty_cons, Bool.not_false, List.getD_cons_zero, Bool.true_and,
            beq_iff_eq] at h2
          rw [inputAt_of_lt (a :: _) Nat.one_ne_zero (by simp), List.getElem_cons_zero, h2]
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
      rw [h2]
      cases x with
      | nil => rw [inputAt_of_ge [] (le_refl 0)]; rfl
      | cons a _ => rw [inputAt_of_lt (a :: _) Nat.one_ne_zero (by simp)]; simp
  | _ => simp [isInitHeader]

/-- Symbol-level transition function for `dfaInit`. States:
`0` dead, `1` accept, `2` init, `3` verified loop until `$`, `4` expect closing `#`,
`5 + pos` (`0 ≤ pos < L`). -/
@[expose] def dfaInitStepSym {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S q : ℕ) (sym : HistSym k Q) : ℕ :=
  let n := x.length
  let L := blockLength n k S
  let W := 2 * S + 1
  if q = 2 then
    match sym with | .hash => 5 | _ => 0
  else if q = 3 then
    match sym with | .dollar => 1 | _ => 3
  else if q = 4 then
    match sym with | .hash => 3 | _ => 0
  else if 5 ≤ q ∧ q < 5 + L then
    let pos := q - 5
    let ok : Bool :=
      if pos = 0 then isInitHeader M x sym
      else if pos < n + 3 then
        match sym with
        | .inBit b => b == decide (pos = 2)
        | _ => false
      else
        match sym with
        | .workCell s hd =>
          decide (s = none) &&
            (hd == (List.finRange k).any fun i : Fin k => pos == (n + 3) + i.val * W + S)
        | _ => false
    if ok then if pos + 1 = L then 4 else 5 + (pos + 1) else 0
  else 0

/-- Transition function for `dfaInit`. -/
@[expose] noncomputable def dfaInitStep {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaInitStepSym M x S q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Initial-block checker `D_init`. -/
@[expose] noncomputable def dfaInit {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) : SingleAcceptDFA :=
  mkSingleAcceptDFA (5 + blockLength x.length k S) 2 1 (dfaInitStep M x S)
    (Fintype.card (HistSym k Q))

theorem dfaInit_def {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    dfaInit M x S = mkSingleAcceptDFA (5 + blockLength x.length k S) 2 1 (dfaInitStep M x S)
      (Fintype.card (HistSym k Q)) := rfl

theorem dfaInitStep_eq {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S q c : ℕ)
    (hc : c < Fintype.card (HistSym k Q)) :
    dfaInitStep M x S q c = dfaInitStepSym M x S q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaInitStep, hc]

theorem dfaInitStepSym_zero {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) (sym : HistSym k Q) :
    dfaInitStepSym M x S 0 sym = 0 := by
  simp [dfaInitStepSym]

theorem dfaInitStepSym_three_of_ne_dollar {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) {sym : HistSym k Q}
    (hsym : sym ≠ .dollar) :
    dfaInitStepSym M x S 3 sym = 3 := by
  cases sym <;> first | exact absurd rfl hsym | rfl

theorem dfaInitStepSym_slot {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S idx : ℕ)
    (hidx : idx < blockLength x.length k S) (sym : HistSym k Q) :
    dfaInitStepSym M x S (5 + idx) sym =
      let n := x.length
      let L := blockLength n k S
      let W := 2 * S + 1
      let ok : Bool :=
        if idx = 0 then isInitHeader M x sym
        else if idx < n + 3 then
          match sym with | .inBit b => b == decide (idx = 2) | _ => false
        else
          match sym with
          | .workCell s hd =>
            decide (s = none) &&
              (hd == (List.finRange k).any fun i : Fin k => idx == (n + 3) + i.val * W + S)
          | _ => false
      if ok then if idx + 1 = L then 4 else 5 + (idx + 1) else 0 := by
  dsimp only [dfaInitStepSym]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    show 5 + idx - 5 = idx by omega]

theorem dfaInit_wellFormed {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    (dfaInit M x S).WellFormed (Fintype.card (HistSym k Q)) := by
  have hL : 3 ≤ blockLength x.length k S := by rw [blockLength_eq]; omega
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaInitStep dfaInitStepSym
  simp only [hc, ↓reduceDIte]
  split_ifs <;> try omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega

private lemma computableInPolyTime_isInitHeader {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (sym : HistSym k Q) :
    ComputableInPolyTime (fun x : List Bool => isInitHeader M x sym) encBits encBool := by
  cases sym with
  | hdr h =>
    by_cases hfix : (h.state == some M.q₀) && decide (h.workSyms = fun _ => none) &&
        (h.outSumm == .empty) = true
    · have heq1 : (h.state == some M.q₀) = true := by
        simp only [Bool.and_eq_true] at hfix; exact hfix.1.1
      have heq2 : decide (h.workSyms = fun _ => none) = true := by
        simp only [Bool.and_eq_true] at hfix; exact hfix.1.2
      have heq3 : (h.outSumm == .empty) = true := by
        simp only [Bool.and_eq_true] at hfix; exact hfix.2
      have hisEmpty : ComputableInPolyTime (fun x : List Bool => x.isEmpty) encBits encBool :=
        computableInPolyTime_congr (unary_beq length_bits (const 0)) fun x => by
          cases x <;> rfl
      have hin : ComputableInPolyTime
          (fun x : List Bool =>
            match h.inSym with
            | none => x.isEmpty
            | some b => !x.isEmpty && (x.getD 0 false == b))
          encBits encBool := by
        cases h.inSym with
        | none => exact hisEmpty
        | some b =>
          exact computableInPolyTime_boolAnd (bool_not.comp hisEmpty)
            ((bitsGetDWithInput id' (const 0) false).beq (const b))
      exact computableInPolyTime_congr hin fun x => by
        simp [isInitHeader, heq1, heq2, heq3]
    · exact computableInPolyTime_congr (const false) fun x => by
        simp only [isInitHeader]
        cases h.inSym <;> simp_all
  | _ => exact computableInPolyTime_congr (const false) fun _ => rfl

private lemma computableInPolyTime_dfaInitOk1 {k : ℕ} {Q : Type} (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ =>
        match s with | .inBit b => b == decide (p.2 - 5 = 2) | _ => false)
      (encPair (encPair encBits encUnary) encUnary) encBool := by
  cases s with
  | inBit b =>
    have hq : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2)
        (encPair (encPair encBits encUnary) encUnary) encUnary := snd _ _
    exact computableInPolyTime_congr
      ((const b).beq (computableInPolyTime_eqDec (unary_sub' hq (const 5)) (const 2)))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const false) fun _ => rfl

private lemma computableInPolyTime_dfaInitOk2 {k : ℕ} {Q : Type} (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ =>
        match s with
        | .workCell w hd =>
          decide (w = none) &&
            (hd == (List.finRange k).any fun i : Fin k =>
              p.2 - 5 == (p.1.1.length + 3) + i.val * (2 * p.1.2 + 1) + p.1.2)
        | _ => false)
      (encPair (encPair encBits encUnary) encUnary) encBool := by
  let encXS := encPair encBits encUnary
  let encXSQ := encPair encXS encUnary
  cases s with
  | workCell w hd =>
    by_cases hs : w = none
    · have hxs : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1) encXSQ encXS := fst _ _
      have hq : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) encXSQ encUnary := snd _ _
      have hS' := (snd _ _).comp hxs
      have hW' := unary_add' (unary_mul' (const 2) hS') (const 1)
      have hpos := unary_sub' hq (const 5)
      have hany := computableInPolyTime_anyFinConst fun i : Fin k =>
        unary_beq hpos (unary_add' (unary_add' (unary_add' (length_bits.comp ((fst _ _).comp hxs))
          (const 3)) (unary_mul' (const i.val) hW')) hS')
      exact computableInPolyTime_congr ((const hd).beq hany) fun _ => by simp [hs]
    · exact computableInPolyTime_congr (const false) fun _ => by simp [hs]
  | _ => exact computableInPolyTime_congr (const false) fun _ => rfl

theorem computableInPolyTime_dfaInit {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) :
    ComputableInPolyTime (fun p : List Bool × ℕ => dfaInit M p.1 p.2)
      (encPair encBits encUnary) encSingleAcceptDFA := by
  let encXS := encPair encBits encUnary
  let encXSQ := encPair encXS encUnary
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encXS encBits := fst _ _
  have hn := length_bits.comp hx
  have hL := (computableInPolyTime_ns_blockLength k).comp (hn.prod (snd _ _))
  have hSym : ∀ s : HistSym k Q, ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => dfaInitStepSym M p.1.1 p.1.2 p.2 s) encXSQ encUnary := by
    intro s
    let v2 : ℕ := match s with | .hash => 5 | _ => 0
    let v3 : ℕ := match s with | .dollar => 1 | _ => 3
    let v4 : ℕ := match s with | .hash => 3 | _ => 0
    have hxs : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1) encXSQ encXS := fst _ _
    have hq : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) encXSQ encUnary := snd _ _
    have hL' := hL.comp hxs
    have hpos := unary_sub' hq (const 5)
    have hpos1 := unary_add' hpos (const 1)
    have hOk := computableInPolyTime_iteDec (computableInPolyTime_eqDec hpos (const 0))
      ((computableInPolyTime_isInitHeader M s).comp (hx.comp hxs))
      (computableInPolyTime_iteDec (unary_lt' hpos (unary_add' (hn.comp hxs) (const 3)))
        (computableInPolyTime_dfaInitOk1 s) (computableInPolyTime_dfaInitOk2 s))
    have hNext := computableInPolyTime_iteDec (computableInPolyTime_eqDec hpos1 hL') (const 4)
      (unary_add' (const 5) hpos1)
    have h5Range := computableInPolyTime_andDec (unary_le' (const 5) hq)
      (unary_lt' hq (unary_add' (const 5) hL'))
    have hStep :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3)) (const v3)
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4)) (const v4)
            (computableInPolyTime_iteDec h5Range
              (ComputableInPolyTime.ite hOk hNext (const 0)) (const 0))))
    exact computableInPolyTime_congr hStep fun _ => rfl
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    (unary_add' (const 5) hL) (const 2) (const 1) fun c hc => ?_
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr (hSym ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
    simp only [dfaInitStep, hc, ↓reduceDIte]

/-! ### 3. Final-acceptance checker `D_acc` -/

/-- Symbol-level transition function for `dfaAcc` (`8` states). -/
@[expose] def dfaAccStepSym {k : ℕ} {Q : Type} [DecidableEq Q]
    (q : ℕ) (sym : HistSym k Q) : ℕ :=
  if q = 2 then match sym with | .hash => 3 | _ => 0
  else if q = 3 then
    match sym with
    | .hdr h => if h.state == none && h.outSumm == .oneTrue then 5 else 4
    | _ => 0
  else if q = 4 then match sym with | .hash => 6 | .dollar => 0 | _ => 4
  else if q = 5 then match sym with | .hash => 7 | .dollar => 0 | _ => 5
  else if q = 6 then
    match sym with
    | .hdr h => if h.state == none && h.outSumm == .oneTrue then 5 else 4
    | _ => 0
  else if q = 7 then
    match sym with
    | .dollar => 1
    | .hdr h => if h.state == none && h.outSumm == .oneTrue then 5 else 4
    | _ => 0
  else 0

/-- Transition function for `dfaAcc` (`8` states). -/
@[expose] noncomputable def dfaAccStep {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaAccStepSym q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Final-acceptance checker `D_acc`. -/
@[expose] noncomputable def dfaAcc (k : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] :
    SingleAcceptDFA :=
  mkSingleAcceptDFA 8 2 1 (dfaAccStep (k := k) (Q := Q)) (Fintype.card (HistSym k Q))

theorem dfaAcc_def (k : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] :
    dfaAcc k Q =
      mkSingleAcceptDFA 8 2 1 (dfaAccStep (k := k) (Q := Q)) (Fintype.card (HistSym k Q)) := rfl

theorem dfaAccStep_eq {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (q c : ℕ) (hc : c < Fintype.card (HistSym k Q)) :
    dfaAccStep (k := k) (Q := Q) q c = dfaAccStepSym q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaAccStep, hc]

theorem dfaAccStepSym_four_of_ne {k : ℕ} {Q : Type} [DecidableEq Q]
    {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaAccStepSym 4 sym = 4 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaAccStepSym_five_of_ne {k : ℕ} {Q : Type} [DecidableEq Q]
    {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaAccStepSym 5 sym = 5 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaAccStepSym_six_dollar {k : ℕ} {Q : Type} [DecidableEq Q] :
    dfaAccStepSym (k := k) (Q := Q) 6 .dollar = 0 := rfl

theorem dfaAccStepSym_seven_dollar {k : ℕ} {Q : Type} [DecidableEq Q] :
    dfaAccStepSym (k := k) (Q := Q) 7 .dollar = 1 := rfl

theorem dfaAccStepSym_hdr {k : ℕ} {Q : Type} [DecidableEq Q]
    (h : Header k Q) {q : ℕ} (hq : q = 3 ∨ q = 6 ∨ q = 7) :
    dfaAccStepSym q (.hdr h) = if h.state == none && h.outSumm == .oneTrue then 5 else 4 := by
  rcases hq with rfl | rfl | rfl <;> rfl

theorem dfaAcc_wellFormed (k : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] :
    (dfaAcc k Q).WellFormed (Fintype.card (HistSym k Q)) := by
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaAccStep dfaAccStepSym
  simp only [hc, ↓reduceDIte]
  split_ifs <;> try omega
  all_goals cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> (try split_ifs) <;> omega

/-! ### 4. Intra-block header consistency checkers `D_hdrIn` and `D_hdrWork` -/

/-- Symbol-level transition function for `dfaHdrIn`. States:
`0` dead, `1` accept, `2` init, `3` after `#`, `4` wait for `#`,
`5 + exp * (n + 2) + j` (`exp : Fin 3`, `j < n + 2`). -/
@[expose] def dfaHdrInStepSym {k : ℕ} {Q : Type}
    (x : List Bool) (q : ℕ) (sym : HistSym k Q) : ℕ :=
  let n := x.length
  let m := n + 2
  if q = 2 then match sym with | .hash => 3 | _ => 0
  else if q = 3 then
    match sym with
    | .dollar => 1
    | .hdr h => 5 + (optBoolEquiv h.inSym).val * m
    | _ => 0
  else if q = 4 then
    match sym with | .hash => 3 | .dollar => 0 | _ => 4
  else
    findSlot 3 5 m q
      (fun exp j =>
        match sym with
        | .inBit b =>
          let expAt : ℕ :=
            if j = 0 || j = n + 1 then 0
            else if x.getD (j - 1) false then 2 else 1
          if b && decide (exp.val ≠ expAt) then 0
          else if j + 1 = m then 4 else 5 + exp.val * m + (j + 1)
        | _ => 0)
      0

/-- Transition function for `dfaHdrIn`. -/
@[expose] noncomputable def dfaHdrInStep (k : ℕ) (Q : Type) [Fintype Q]
    (x : List Bool) (q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaHdrInStepSym x q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Intra-block input-symbol header consistency checker `D_hdr,in`. -/
@[expose] noncomputable def dfaHdrIn (k : ℕ) (Q : Type) [Fintype Q]
    (x : List Bool) : SingleAcceptDFA :=
  mkSingleAcceptDFA (5 + 3 * (x.length + 2)) 2 1 (dfaHdrInStep k Q x)
    (Fintype.card (HistSym k Q))

theorem dfaHdrIn_def (k : ℕ) (Q : Type) [Fintype Q] (x : List Bool) :
    dfaHdrIn k Q x = mkSingleAcceptDFA (5 + 3 * (x.length + 2)) 2 1 (dfaHdrInStep k Q x)
      (Fintype.card (HistSym k Q)) := rfl

theorem dfaHdrInStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (x : List Bool) (q c : ℕ) (hc : c < Fintype.card (HistSym k Q)) :
    dfaHdrInStep k Q x q c = dfaHdrInStepSym x q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaHdrInStep, hc]

theorem dfaHdrInStepSym_zero {k : ℕ} {Q : Type} (x : List Bool) (sym : HistSym k Q) :
    dfaHdrInStepSym (k := k) (Q := Q) x 0 sym = 0 := by
  dsimp only [dfaHdrInStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq_default 5 (x.length + 2) 0 _ 0 (Or.inl (by omega))

theorem dfaHdrInStepSym_slot {k : ℕ} {Q : Type} (x : List Bool) (exp : Fin 3)
    {idx : ℕ} (hidx : idx < x.length + 2) (b : Bool) :
    dfaHdrInStepSym (k := k) (Q := Q) x (5 + exp.val * (x.length + 2) + idx) (.inBit b) =
      let expAt : ℕ :=
        if idx = 0 || idx = x.length + 1 then 0
        else if x.getD (idx - 1) false then 2 else 1
      if b && decide (exp.val ≠ expAt) then 0
      else if idx + 1 = x.length + 2 then 4 else 5 + exp.val * (x.length + 2) + (idx + 1) := by
  dsimp only [dfaHdrInStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq 5 (x.length + 2) _ 0 exp hidx

theorem dfaHdrInStepSym_four_of_ne {k : ℕ} {Q : Type} (x : List Bool) {sym : HistSym k Q}
    (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaHdrInStepSym x 4 sym = 4 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaHdrIn_wellFormed (k : ℕ) (Q : Type) [Fintype Q] (x : List Bool) :
    (dfaHdrIn k Q x).WellFormed (Fintype.card (HistSym k Q)) := by
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaHdrInStep dfaHdrInStepSym
  simp only [hc, ↓reduceDIte]
  split_ifs
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ with
    | dollar => dsimp only; omega
    | hdr h =>
      dsimp only
      have := Nat.mul_le_mul_right (x.length + 2) (Nat.le_of_lt_succ (optBoolEquiv h.inSym).isLt)
      omega
    | _ => dsimp only; omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · refine findSlot_lt 5 (x.length + 2) q _ 0 (fun exp j hj => ?_) (by omega)
    cases (symEquiv k Q).symm ⟨c, hc⟩ with
    | inBit b =>
      dsimp only
      have := Nat.mul_le_mul_right (x.length + 2) (Nat.le_of_lt_succ exp.isLt)
      split_ifs <;> omega
    | _ => dsimp only; omega

private lemma computableInPolyTime_dfaHdrInBranch (k : ℕ) (Q : Type)
    (s : HistSym k Q) (exp : Fin 3) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        match s with
        | .inBit b =>
          let expAt : ℕ :=
            if p.2 = 0 || p.2 = p.1.length + 1 then 0
            else if p.1.getD (p.2 - 1) false then 2 else 1
          if b && decide (exp.val ≠ expAt) then 0
          else if p.2 + 1 = p.1.length + 2 then 4 else 5 + exp.val * (p.1.length + 2) + (p.2 + 1)
        | _ => 0)
      (encPair encBits encUnary) encUnary := by
  let encXQ := encPair encBits encUnary
  cases s with
  | inBit b =>
    dsimp only
    have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encXQ encBits := fst _ _
    have hq : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXQ encUnary := snd _ _
    have hn := length_bits.comp hx
    have hm' := unary_add' hn (const 2)
    have hj1 := unary_add' hq (const 1)
    have hNext := computableInPolyTime_iteDec (computableInPolyTime_eqDec hj1 hm') (const 4)
      (unary_add' (unary_add' (const 5) (unary_mul' (const exp.val) hm')) hj1)
    cases b with
    | false => exact computableInPolyTime_congr hNext fun _ => rfl
    | true =>
      have hBnd := computableInPolyTime_boolOr
        (computableInPolyTime_eqDec hq (const 0))
        (computableInPolyTime_eqDec hq (unary_add' hn (const 1)))
      have hExpAt : ComputableInPolyTime
          (fun p : List Bool × ℕ =>
            if p.2 = 0 || p.2 = p.1.length + 1 then 0
            else if p.1.getD (p.2 - 1) false then 2 else 1)
          encXQ encUnary :=
        ComputableInPolyTime.ite hBnd (const 0)
          (ComputableInPolyTime.ite (bitsGetDWithInput hx (unary_sub' hq (const 1)) false)
            (const 2) (const 1))
      exact computableInPolyTime_congr
        (ComputableInPolyTime.ite (bool_not.comp (unary_beq (const exp.val) hExpAt))
          (const 0) hNext)
        fun p => by
          simp only [Bool.true_and, decide_eq_true_eq]
          by_cases he : exp.val =
              (if p.2 = 0 || p.2 = p.1.length + 1 then 0
               else if p.1.getD (p.2 - 1) false then 2 else 1) <;> simp [he]
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaHdrInV3 (k : ℕ) (Q : Type) (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        match s with
        | .dollar => 1
        | .hdr h => 5 + (optBoolEquiv h.inSym).val * (p.1.length + 2)
        | _ => 0)
      (encPair encBits encUnary) encUnary := by
  cases s with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr h =>
    have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
        (encPair encBits encUnary) encBits := fst _ _
    have hm' := unary_add' (length_bits.comp hx) (const 2)
    exact computableInPolyTime_congr
      (unary_add' (const 5) (unary_mul' (const (optBoolEquiv h.inSym).val) hm')) fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

theorem computableInPolyTime_dfaHdrIn (k : ℕ) (Q : Type) [Fintype Q] :
    ComputableInPolyTime (dfaHdrIn k Q) encBits encSingleAcceptDFA := by
  let encXQ := encPair encBits encUnary
  have hm := unary_add' length_bits (const 2)
  have hNum := unary_add' (const 5) (unary_mul' (const 3) hm)
  have hSym : ∀ s : HistSym k Q, ComputableInPolyTime
      (fun p : List Bool × ℕ => dfaHdrInStepSym p.1 p.2 s) encXQ encUnary := by
    intro s
    let v2 : ℕ := match s with | .hash => 3 | _ => 0
    let v4 : ℕ := match s with | .hash => 3 | .dollar => 0 | _ => 4
    have hq : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXQ encUnary := snd _ _
    have hFind := computableInPolyTime_findSlot (const 5) hm
      (fun exp => computableInPolyTime_dfaHdrInBranch k Q s exp) (const 0)
    have hStep :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3))
          (computableInPolyTime_dfaHdrInV3 k Q s)
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4)) (const v4) hFind))
    exact computableInPolyTime_congr hStep fun _ => rfl
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    hNum (const 2) (const 1) fun c hc => ?_
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr (hSym ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
    simp only [dfaHdrInStep, hc, ↓reduceDIte]

/-- Symbol-level transition function for `dfaHdrWork i`. States:
`0` dead, `1` accept, `2` init, `3` after `#`, `4` wait for `#`,
`5 + exp * L + pos` (`exp : Fin 3`, `pos < L`). -/
@[expose] def dfaHdrWorkStepSym {k : ℕ} {Q : Type}
    (i : Fin k) (n S q : ℕ) (sym : HistSym k Q) : ℕ :=
  let L := blockLength n k S
  let W := 2 * S + 1
  if q = 2 then match sym with | .hash => 3 | _ => 0
  else if q = 3 then
    match sym with
    | .dollar => 1
    | .hdr h => 5 + (optBoolEquiv (h.workSyms i)).val * L + 1
    | _ => 0
  else if q = 4 then
    match sym with | .hash => 3 | .dollar => 0 | _ => 4
  else
    findSlot 3 5 L q
      (fun exp pos =>
        let lo := (n + 3) + i.val * W
        let hi := (n + 3) + (i.val + 1) * W
        let ok : Bool :=
          if lo ≤ pos ∧ pos < hi then
            match sym with
            | .workCell s hd => if hd then exp.val == (optBoolEquiv s).val else true
            | _ => false
          else match sym with | .hash | .dollar => false | _ => true
        if ok then if pos + 1 = L then 4 else 5 + exp.val * L + (pos + 1) else 0)
      0

/-- Transition function for `dfaHdrWork i`. -/
@[expose] noncomputable def dfaHdrWorkStep (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) (n S q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaHdrWorkStepSym i n S q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Intra-block work-symbol header consistency checker `D_hdr,work,i`. -/
@[expose] noncomputable def dfaHdrWork (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) (n S : ℕ) : SingleAcceptDFA :=
  mkSingleAcceptDFA (5 + 3 * blockLength n k S) 2 1 (dfaHdrWorkStep k Q i n S)
    (Fintype.card (HistSym k Q))

theorem dfaHdrWork_def (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) (n S : ℕ) :
    dfaHdrWork k Q i n S = mkSingleAcceptDFA (5 + 3 * blockLength n k S) 2 1
      (dfaHdrWorkStep k Q i n S) (Fintype.card (HistSym k Q)) := rfl

theorem dfaHdrWorkStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (i : Fin k) (n S q c : ℕ) (hc : c < Fintype.card (HistSym k Q)) :
    dfaHdrWorkStep k Q i n S q c = dfaHdrWorkStepSym i n S q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaHdrWorkStep, hc]

theorem dfaHdrWorkStepSym_zero {k : ℕ} {Q : Type} (i : Fin k) (n S : ℕ) (sym : HistSym k Q) :
    dfaHdrWorkStepSym i n S 0 sym = 0 := by
  dsimp only [dfaHdrWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq_default 5 (blockLength n k S) 0 _ 0 (Or.inl (by omega))

theorem dfaHdrWorkStepSym_slot {k : ℕ} {Q : Type} (i : Fin k) (n S : ℕ) (exp : Fin 3)
    {pos : ℕ} (hpos : pos < blockLength n k S) (sym : HistSym k Q) :
    dfaHdrWorkStepSym i n S (5 + exp.val * blockLength n k S + pos) sym =
      let L := blockLength n k S
      let W := 2 * S + 1
      let lo := (n + 3) + i.val * W
      let hi := (n + 3) + (i.val + 1) * W
      let ok : Bool :=
        if lo ≤ pos ∧ pos < hi then
          match sym with
          | .workCell s hd => if hd then exp.val == (optBoolEquiv s).val else true
          | _ => false
        else match sym with | .hash | .dollar => false | _ => true
      if ok then if pos + 1 = L then 4 else 5 + exp.val * L + (pos + 1) else 0 := by
  dsimp only [dfaHdrWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact findSlot_eq 5 (blockLength n k S) _ 0 exp hpos

theorem dfaHdrWork_wellFormed (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) (n S : ℕ) :
    (dfaHdrWork k Q i n S).WellFormed (Fintype.card (HistSym k Q)) := by
  have hL : 3 ≤ blockLength n k S := by rw [blockLength_eq]; omega
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaHdrWorkStep dfaHdrWorkStepSym
  simp only [hc, ↓reduceDIte]
  split_ifs
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ with
    | dollar => dsimp only; omega
    | hdr h =>
      dsimp only
      have := Nat.mul_le_mul_right (blockLength n k S)
        (Nat.le_of_lt_succ (optBoolEquiv (h.workSyms i)).isLt)
      omega
    | _ => dsimp only; omega
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  · refine findSlot_lt 5 (blockLength n k S) q _ 0 (fun exp pos hpos => ?_) (by omega)
    have := Nat.mul_le_mul_right (blockLength n k S) (Nat.le_of_lt_succ exp.isLt)
    split_ifs <;> omega

private lemma computableInPolyTime_dfaHdrWorkBranch (k : ℕ) (Q : Type)
    (i : Fin k) (s : HistSym k Q) (exp : Fin 3) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let n := p.1.1; let S := p.1.2; let L := blockLength n k S; let W := 2 * S + 1
        let lo := (n + 3) + i.val * W; let hi := (n + 3) + (i.val + 1) * W
        let ok : Bool :=
          if lo ≤ p.2 ∧ p.2 < hi then
            match s with
            | .workCell w hd => if hd then exp.val == (optBoolEquiv w).val else true
            | _ => false
          else match s with | .hash | .dollar => false | _ => true
        if ok then if p.2 + 1 = L then 4 else 5 + exp.val * L + (p.2 + 1) else 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNS := encPair encUnary encUnary
  let encNSQ := encPair encNS encUnary
  let bIn : Bool := match s with
    | .workCell w hd => if hd then exp.val == (optBoolEquiv w).val else true | _ => false
  let bOut : Bool := match s with | .hash | .dollar => false | _ => true
  have hns : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1) encNSQ encNS := fst _ _
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
  have hn' := (fst _ _).comp hns
  have hW' := unary_add' (unary_mul' (const 2) ((snd _ _).comp hns)) (const 1)
  have hL' := computableInPolyTime_nsq_blockLength k
  have hlo := unary_add' (unary_add' hn' (const 3)) (unary_mul' (const i.val) hW')
  have hhi := unary_add' (unary_add' hn' (const 3)) (unary_mul' (const (i.val + 1)) hW')
  have hOk := computableInPolyTime_iteDec (encMid := encBool)
    (computableInPolyTime_andDec (unary_le' hlo hq) (unary_lt' hq hhi))
    (const (encOut := encBool) bIn) (const (encOut := encBool) bOut)
  have hpos1 := unary_add' hq (const 1)
  have hNext := computableInPolyTime_iteDec (computableInPolyTime_eqDec hpos1 hL') (const 4)
    (unary_add' (unary_add' (const 5) (unary_mul' (const exp.val) hL')) hpos1)
  exact computableInPolyTime_congr (ComputableInPolyTime.ite hOk hNext (const 0)) fun _ => rfl

private lemma computableInPolyTime_dfaHdrWorkV3 (k : ℕ) (Q : Type)
    (i : Fin k) (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .dollar => 1
        | .hdr h => 5 + (optBoolEquiv (h.workSyms i)).val * blockLength p.1.1 k p.1.2 + 1
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  cases s with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr h =>
    have hm := unary_mul' (const (optBoolEquiv (h.workSyms i)).val)
      (computableInPolyTime_nsq_blockLength k)
    exact computableInPolyTime_congr (unary_add' (unary_add' (const 5) hm) (const 1)) fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaHdrWorkSym (k : ℕ) (Q : Type)
    (i : Fin k) (s : HistSym k Q) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => dfaHdrWorkStepSym i p.1.1 p.1.2 p.2 s)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNSQ := encPair (encPair encUnary encUnary) encUnary
  let v2 : ℕ := match s with | .hash => 3 | _ => 0
  let v4 : ℕ := match s with | .hash => 3 | .dollar => 0 | _ => 4
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSQ encUnary := snd _ _
  have hFind := computableInPolyTime_findSlot (const 5) (computableInPolyTime_ns_blockLength k)
    (fun exp => computableInPolyTime_dfaHdrWorkBranch k Q i s exp) (const 0)
  have hStep :=
    computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
      (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3))
        (computableInPolyTime_dfaHdrWorkV3 k Q i s)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4)) (const v4) hFind))
  exact computableInPolyTime_congr hStep fun _ => by dsimp only [dfaHdrWorkStepSym]; rfl

private lemma computableInPolyTime_dfaHdrWorkCore (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) :
    ComputableInPolyTime (fun p : ℕ × ℕ => dfaHdrWork k Q i p.1 p.2)
      (encPair encUnary encUnary) encSingleAcceptDFA := by
  have hNum := unary_add' (const 5) (unary_mul' (const 3) (computableInPolyTime_ns_blockLength k))
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    hNum (const 2) (const 1) fun c hc => ?_
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr
    (computableInPolyTime_dfaHdrWorkSym k Q i ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
      simp only [dfaHdrWorkStep, hc, ↓reduceDIte]

theorem computableInPolyTime_dfaHdrWork (k : ℕ) (Q : Type) [Fintype Q]
    (i : Fin k) :
    ComputableInPolyTime (fun p : List Bool × ℕ => dfaHdrWork k Q i p.1.length p.2)
      (encPair encBits encUnary) encSingleAcceptDFA :=
  computableInPolyTime_congr
    ((computableInPolyTime_dfaHdrWorkCore k Q i).comp ((length_bits.comp (fst _ _)).prod (snd _ _)))
    fun _ => rfl

/-! ### 5. Parity-split header-step checkers `D_hdrStep` -/

/-- Symbol-level transition function for `dfaHdrStep isOdd`.
States (`K := card (Option Q × OutputSummary)`):
`0` dead, `1` accept, `2` init, `3` skip `B_0` (for `isOdd`), `4` read source header or `$`,
`5` inside destination block, `6 + p` (`inSrcBlock p`), `6 + K + p` (`atDstBoundary p`). -/
@[expose] noncomputable def dfaHdrStepStepSym {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) (q : ℕ) (sym : HistSym k Q) : ℕ :=
  let K := Fintype.card (Option Q × OutputSummary)
  if q = 2 then
    match sym with | .hash => if isOdd then 3 else 4 | _ => 0
  else if q = 3 then
    match sym with | .hash => 4 | .dollar => 0 | _ => 3
  else if q = 4 then
    match sym with
    | .dollar => 1
    | .hdr h => 6 + (outPairEquiv Q (nextHdrStateOut M h)).val
    | _ => 0
  else if q = 5 then
    match sym with | .hash => 4 | .dollar => 0 | _ => 5
  else if 6 ≤ q ∧ q < 6 + K then
    match sym with | .hash => q + K | .dollar => 0 | _ => q
  else if 6 + K ≤ q ∧ q < 6 + 2 * K then
    let p := q - (6 + K)
    match sym with
    | .dollar => 1
    | .hdr h => if (outPairEquiv Q (h.state, h.outSumm)).val == p then 5 else 0
    | _ => 0
  else 0

/-- Transition function for `dfaHdrStep isOdd`. -/
@[expose] noncomputable def dfaHdrStepStep {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) (q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaHdrStepStepSym M isOdd q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Parity-split header-step checker `D_hdrStep,p`. -/
@[expose] noncomputable def dfaHdrStep {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) : SingleAcceptDFA :=
  mkSingleAcceptDFA (6 + 2 * Fintype.card (Option Q × OutputSummary)) 2 1
    (dfaHdrStepStep M isOdd) (Fintype.card (HistSym k Q))

theorem dfaHdrStep_def {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) :
    dfaHdrStep M isOdd = mkSingleAcceptDFA (6 + 2 * Fintype.card (Option Q × OutputSummary))
      2 1 (dfaHdrStepStep M isOdd) (Fintype.card (HistSym k Q)) := rfl

theorem dfaHdrStepStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) (q c : ℕ) (hc : c < Fintype.card (HistSym k Q)) :
    dfaHdrStepStep M isOdd q c = dfaHdrStepStepSym M isOdd q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaHdrStepStep, hc]

theorem dfaHdrStepStepSym_zero {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) (sym : HistSym k Q) :
    dfaHdrStepStepSym M isOdd 0 sym = 0 := by
  cases sym <;> simp [dfaHdrStepStepSym]

theorem dfaHdrStepStepSym_three_of_ne {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaHdrStepStepSym M true 3 sym = 3 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaHdrStepStepSym_four_hdr {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) (h : Header k Q) :
    dfaHdrStepStepSym M isOdd 4 (.hdr h) = 6 + (outPairEquiv Q (nextHdrStateOut M h)).val := rfl

theorem dfaHdrStepStepSym_five_of_ne {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) {sym : HistSym k Q}
    (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaHdrStepStepSym M isOdd 5 sym = 5 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaHdrStepStepSym_src {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) {p : ℕ}
    (hp : p < Fintype.card (Option Q × OutputSummary)) (sym : HistSym k Q) :
    dfaHdrStepStepSym M isOdd (6 + p) sym =
      match sym with
      | .hash => 6 + p + Fintype.card (Option Q × OutputSummary)
      | .dollar => 0
      | _ => 6 + p := by
  dsimp only [dfaHdrStepStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]

theorem dfaHdrStepStepSym_dst {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) {p : ℕ}
    (hp : p < Fintype.card (Option Q × OutputSummary)) (sym : HistSym k Q) :
    dfaHdrStepStepSym M isOdd (6 + Fintype.card (Option Q × OutputSummary) + p) sym =
      match sym with
      | .dollar => 1
      | .hdr h => if (outPairEquiv Q (h.state, h.outSumm)).val == p then 5 else 0
      | _ => 0 := by
  dsimp only [dfaHdrStepStepSym]
  have hK := card_outPair_pos Q
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    show 6 + Fintype.card (Option Q × OutputSummary) + p -
      (6 + Fintype.card (Option Q × OutputSummary)) = p by omega]

theorem dfaHdrStep_wellFormed {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) :
    (dfaHdrStep M isOdd).WellFormed (Fintype.card (HistSym k Q)) := by
  have hK := card_outPair_pos Q
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  unfold dfaHdrStepStep dfaHdrStepStepSym
  simp only [hc, ↓reduceDIte]
  split
  · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> (try split) <;> omega
  · split
    · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
    · split
      · cases (symEquiv k Q).symm ⟨c, hc⟩ with
        | hdr h => dsimp only; have := (outPairEquiv Q (nextHdrStateOut M h)).isLt; omega
        | _ => dsimp only; omega
      · split
        · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
        · split
          · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
          · split
            · cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> (try split) <;> omega
            · omega

end PaperLib
