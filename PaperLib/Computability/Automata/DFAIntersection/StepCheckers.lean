module

public import PaperLib.Computability.Automata.DFAIntersection.BlockCheckers
public import PaperLib.Computability.Automata.DFAIntersection.Reduction

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity-Split Transition Checker Semantics

Proves exact acceptance characterizations for the parity-split step checkers in Kozen's 1977
reduction:

* `PaperLib.accepts_dfaHdrStep_iff`: header `(state, outSumm)` transition (`dfaHdrStep`).
* `PaperLib.accepts_dfaIn_iff`: clamped local input-head bit transition (`dfaIn`).
* `PaperLib.accepts_dfaWork_iff`: local work-tape cell transition (`dfaWork`).

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Turing Turing.MultiTapeTM

/-! ### 1. Generic parity-split block checker schema -/

private lemma list_foldl_ext_mem {α σ : Type*} (f g : σ → α → σ) (init : σ) (xs : List α)
    (h : ∀ x ∈ xs, ∀ st, f st x = g st x) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self init]
    exact ih (g init x) (fun y hy st => h y (List.mem_cons_of_mem _ hy) st)

private lemma foldl_parity_from_4 {k : ℕ} {Q : Type}
    (step : ℕ → HistSym k Q → ℕ) (WF : HistBlock k Q → Prop) (mid : HistBlock k Q → ℕ)
    (P : HistBlock k Q → HistBlock k Q → Prop) [∀ b b' : HistBlock k Q, Decidable (P b b')]
    (h0 : ∀ sym : HistSym k Q, step 0 sym = 0)
    (h4d : step 4 (HistSym.dollar : HistSym k Q) = 1)
    (hmidd : ∀ b : HistBlock k Q, WF b → step (mid b) (HistSym.dollar : HistSym k Q) = 1)
    (hsrc : ∀ b : HistBlock k Q, WF b → (b.toList ++ [HistSym.hash]).foldl step 4 = mid b)
    (hdst : ∀ b b' : HistBlock k Q, WF b → WF b' →
      (b'.toList ++ [HistSym.hash]).foldl step (mid b) = if P b b' then 4 else 0) :
    ∀ (bs : List (HistBlock k Q)), (∀ b ∈ bs, WF b) →
      ((bs.flatMap (fun (b : HistBlock k Q) => b.toList ++ [HistSym.hash]) ++
          [HistSym.dollar]).foldl step 4 = 1 ↔
        ∀ r (hr : 2 * r + 1 < bs.length), P bs[2 * r] bs[2 * r + 1])
  | [], _ => by
    simp only [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil, h4d,
      List.length_nil, true_iff]
    intro r hr; omega
  | [b], hbs => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      hsrc b (hbs b List.mem_cons_self), hmidd b (hbs b List.mem_cons_self)]
    simp only [List.length_singleton, true_iff]
    intro r hr; omega
  | b :: b' :: rest, hbs => by
    have hb : WF b := hbs b List.mem_cons_self
    have hb' : WF b' := hbs b' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ x ∈ rest, WF x := fun x hx =>
      hbs x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons]
    rw [List.append_assoc (b.toList ++ [HistSym.hash]), List.foldl_append, hsrc b hb]
    rw [List.append_assoc (b'.toList ++ [HistSym.hash]), List.foldl_append, hdst b b' hb hb']
    by_cases hP : P b b'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP),
        foldl_parity_from_4 step WF mid P h0 h4d hmidd hsrc hdst rest hrest]
      constructor
      · intro h r hr
        rcases r with _ | r
        · exact hP
        · exact h r (by simp only [List.length_cons] at hr; omega)
      · intro h r hr
        simpa [Nat.mul_add, Nat.add_assoc] using
          h (r + 1) (by simp only [List.length_cons]; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hP), foldl_eq_of_sink _ 0 h0]
      constructor
      · intro h; exact absurd h (by omega)
      · intro h; exact absurd (h 0 (by simp)) hP

private lemma parity_blocks_foldl_iff {k : ℕ} {Q : Type}
    (step : Bool → ℕ → HistSym k Q → ℕ) (WF : HistBlock k Q → Prop)
    (mid : HistBlock k Q → ℕ) (P : HistBlock k Q → HistBlock k Q → Prop)
    [∀ b b' : HistBlock k Q, Decidable (P b b')]
    (h0 : ∀ isOdd (sym : HistSym k Q), step isOdd 0 sym = 0)
    (h2 : ∀ isOdd, step isOdd 2 (HistSym.hash : HistSym k Q) = if isOdd then 3 else 4)
    (h3 : ∀ sym : HistSym k Q, sym ≠ .hash → sym ≠ .dollar → step true 3 sym = 3)
    (h3h : step true 3 (HistSym.hash : HistSym k Q) = 4)
    (h4d : ∀ isOdd, step isOdd 4 (HistSym.dollar : HistSym k Q) = 1)
    (hmidd : ∀ isOdd (b : HistBlock k Q), WF b →
      step isOdd (mid b) (HistSym.dollar : HistSym k Q) = 1)
    (hsrc : ∀ isOdd (b : HistBlock k Q), WF b →
      (b.toList ++ [HistSym.hash]).foldl (step isOdd) 4 = mid b)
    (hdst : ∀ isOdd (b b' : HistBlock k Q), WF b → WF b' →
      (b'.toList ++ [HistSym.hash]).foldl (step isOdd) (mid b) = if P b b' then 4 else 0)
    (blocks : List (HistBlock k Q)) (hne : blocks ≠ []) (hbs : ∀ b ∈ blocks, WF b) :
    ((blocksWord blocks).foldl (step false) 2 = 1 ∧
      (blocksWord blocks).foldl (step true) 2 = 1) ↔
      ∀ t (ht : t + 1 < blocks.length), P blocks[t] blocks[t + 1] := by
  have heven : (blocksWord blocks).foldl (step false) 2 = 1 ↔
      ∀ r (hr : 2 * r + 1 < blocks.length), P blocks[2 * r] blocks[2 * r + 1] := by
    simp only [blocksWord_def, List.cons_append, List.nil_append, List.foldl_cons, h2 false,
      Bool.false_eq_true, ↓reduceIte]
    exact foldl_parity_from_4 (step false) WF mid P (h0 false) (h4d false) (hmidd false)
      (hsrc false) (hdst false) blocks hbs
  have hodd : (blocksWord blocks).foldl (step true) 2 = 1 ↔
      ∀ r (hr : 2 * r + 2 < blocks.length), P blocks[2 * r + 1] blocks[2 * r + 2] := by
    rcases blocks with _ | ⟨b₀, rest⟩
    · exact absurd rfl hne
    · have hskip : (b₀.toList ++ [HistSym.hash]).foldl (step true) 3 = 4 := by
        rw [List.foldl_append, foldl_eq_const_of_isBody _ 3
          (fun sym hsym => h3 sym (ne_hash_of_isBodySym hsym) (ne_dollar_of_isBodySym hsym))
          b₀.toList (fun _ hs => b₀.isBodySym_mem_toList hs)]
        simpa using h3h
      simp only [blocksWord_def, List.cons_append, List.nil_append, List.foldl_cons, h2 true,
        ↓reduceIte, List.flatMap_cons]
      rw [List.append_assoc (b₀.toList ++ [HistSym.hash]), List.foldl_append, hskip]
      have hiff := foldl_parity_from_4 (step true) WF mid P (h0 true) (h4d true) (hmidd true)
        (hsrc true) (hdst true) rest (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.getElem_cons_succ]
      exact hiff.trans ⟨fun h r hr => h r (by omega), fun h r hr => h r (by omega)⟩
  rw [heven, hodd]
  constructor
  · rintro ⟨hE, hO⟩ t ht
    rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
    · exact hE r ht
    · exact hO r (by omega)
  · intro h
    exact ⟨fun r hr => h (2 * r) hr, fun r hr => h (2 * r + 1) hr⟩

/-! ### 2. Exact characterization of parity-split checkers `dfaHdrStep`, `dfaIn`, `dfaWork` -/

/-- `dfaHdrStep` (both parities) verifies adjacent block header transitions. -/
theorem accepts_dfaHdrStep_iff {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n S : ℕ) (blocks : List (HistBlock k Q))
    (hne : blocks ≠ []) (hbs : ∀ b ∈ blocks, b.WellFormed n S) :
    ((dfaHdrStep M false).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks)) ∧
      (dfaHdrStep M true).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks))) ↔
      ∀ t (ht : t + 1 < blocks.length),
        (blocks[t + 1].hdr.state, blocks[t + 1].hdr.outSumm) =
          nextHdrStateOut M blocks[t].hdr := by
  classical
  let K := Fintype.card (Option Q × OutputSummary)
  let mid : HistBlock k Q → ℕ := fun b =>
    6 + K + (outPairEquiv Q (nextHdrStateOut M b.hdr)).val
  have hacc : ∀ isOdd,
      (dfaHdrStep M isOdd).Accepts (Fintype.card (HistSym k Q))
          (encodeWord k Q (blocksWord blocks)) ↔
        (blocksWord blocks).foldl (dfaHdrStepStepSym M isOdd) 2 = 1 := by
    intro isOdd
    rw [dfaHdrStep_def]
    refine (accepts_mkSymDFA_of_wf (stepSym := dfaHdrStepStepSym M isOdd)
      (dfaHdrStep_wellFormed M isOdd) (dfaHdrStepStep_eq M isOdd) _).trans ?_
    rw [decodeWord_encodeWord]
  rw [hacc false, hacc true]
  refine parity_blocks_foldl_iff (dfaHdrStepStepSym M) (fun b => b.WellFormed n S) mid
    (fun b b' => (b'.hdr.state, b'.hdr.outSumm) = nextHdrStateOut M b.hdr)
    (dfaHdrStepStepSym_zero M)
    (fun isOdd => by cases isOdd <;> rfl)
    (fun _ h1 h2 => dfaHdrStepStepSym_three_of_ne M h1 h2)
    rfl
    (fun _ => rfl)
    (fun isOdd b _ => by
      dsimp only [mid]
      rw [dfaHdrStepStepSym_dst M isOdd (outPairEquiv Q (nextHdrStateOut M b.hdr)).isLt])
    (fun isOdd b _ => by
      let p := (outPairEquiv Q (nextHdrStateOut M b.hdr)).val
      have hp : p < K := (outPairEquiv Q (nextHdrStateOut M b.hdr)).isLt
      have hhdr : dfaHdrStepStepSym M isOdd 4 (.hdr b.hdr) = 6 + p :=
        dfaHdrStepStepSym_four_hdr M isOdd b.hdr
      have hbody : ∀ s, isBodySym s = true → dfaHdrStepStepSym M isOdd (6 + p) s = 6 + p := by
        intro s hs
        rw [dfaHdrStepStepSym_src M isOdd hp s]
        cases s with
        | hash => simp at hs
        | dollar => simp at hs
        | hdr _ | inBit _ | workCell _ _ => rfl
      have hhash : dfaHdrStepStepSym M isOdd (6 + p) .hash = 6 + K + p := by
        rw [dfaHdrStepStepSym_src M isOdd hp .hash]; dsimp only [K]; omega
      simp only [HistBlock.toList_def, List.append_assoc, List.cons_append, List.nil_append,
        List.foldl_cons, hhdr]
      have hb1 := foldl_eq_const_of_isBody (dfaHdrStepStepSym M isOdd) (6 + p) hbody
        (b.inBits.map HistSym.inBit) (fun s hs => by
          rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩; rfl)
      have hb2 := foldl_eq_const_of_isBody (dfaHdrStepStepSym M isOdd) (6 + p) hbody
        (b.workCells.map fun c => .workCell c.1 c.2) (fun s hs => by
          rcases List.mem_map.mp hs with ⟨⟨_, _⟩, _, rfl⟩; rfl)
      rw [List.foldl_append, hb1, List.foldl_append, hb2, List.foldl_cons, List.foldl_nil]
      simpa [mid, p] using hhash)
    (fun isOdd b b' _ _ => by
      let p := (outPairEquiv Q (nextHdrStateOut M b.hdr)).val
      have hp : p < K := (outPairEquiv Q (nextHdrStateOut M b.hdr)).isLt
      have hhdr : dfaHdrStepStepSym M isOdd (mid b) (.hdr b'.hdr) =
          if (b'.hdr.state, b'.hdr.outSumm) = nextHdrStateOut M b.hdr then 5 else 0 := by
        dsimp only [mid]
        rw [dfaHdrStepStepSym_dst M isOdd hp (.hdr b'.hdr)]
        by_cases hc : (b'.hdr.state, b'.hdr.outSumm) = nextHdrStateOut M b.hdr
        · simp [p, hc]
        · have hval : (outPairEquiv Q (b'.hdr.state, b'.hdr.outSumm)).val ≠ p := fun h =>
            hc ((outPairEquiv Q).injective (Fin.ext h))
          simp [hc, beq_false_of_ne hval]
      simp only [HistBlock.toList_def, List.append_assoc, List.cons_append, List.nil_append,
        List.foldl_cons, hhdr]
      by_cases heq : (b'.hdr.state, b'.hdr.outSumm) = nextHdrStateOut M b.hdr
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq),
          ite_eq_left_of_eq_true _ _ (eq_true heq)]
        have h5 : ∀ s, isBodySym s = true → dfaHdrStepStepSym M isOdd 5 s = 5 := fun _ hs =>
          dfaHdrStepStepSym_five_of_ne M isOdd (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
        rw [List.foldl_append,
          foldl_eq_const_of_isBody _ 5 h5 _ (fun s hs => by
            rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩; rfl),
          List.foldl_append,
          foldl_eq_const_of_isBody _ 5 h5 _ (fun s hs => by
            rcases List.mem_map.mp hs with ⟨⟨_, _⟩, _, rfl⟩; rfl),
          List.foldl_cons, List.foldl_nil]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq),
          ite_eq_right_of_eq_false _ _ (eq_false heq)]
        exact foldl_eq_of_sink _ 0 (dfaHdrStepStepSym_zero M isOdd) _)
    blocks hne hbs

private lemma dfaIn_src_foldl_range (j : ℕ) (bits : List Bool) (d : Fin 3) :
    ∀ m, (List.range m).foldl
        (fun (st : Fin 3 × Bool × Bool) (idx : ℕ) =>
          (st.1,
            if 1 + idx = j then bits.getD idx false else st.2.1,
            if 1 + idx = j + 1 then bits.getD idx false else st.2.2))
        (d, false, false) =
      (d,
        decide (j ≠ 0 ∧ j ≤ m) && bits.getD (j - 1) false,
        decide (j + 1 ≤ m) && bits.getD j false)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, dfaIn_src_foldl_range j bits d m]
    simp only [List.foldl_cons, List.foldl_nil]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · by_cases hm : 1 + m = j
      · have hj0 : j ≠ 0 := by omega
        have hjle : j ≤ m + 1 := by omega
        have hj1 : j - 1 = m := by omega
        simp [hm, hj0, hjle, hj1]
      · have hiff : (j ≠ 0 ∧ j ≤ m + 1) ↔ (j ≠ 0 ∧ j ≤ m) := by omega
        simp [hm, decide_eq_decide.mpr hiff]
    · by_cases hm : 1 + m = j + 1
      · have hjm : m = j := by omega
        subst hjm
        simp [show 1 + m = m + 1 by omega]
      · have hlt : decide (j + 1 ≤ m + 1) = decide (j + 1 ≤ m) :=
          decide_eq_decide.mpr (by omega)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hm), hlt]

/-- `dfaIn` (both parities) verifies adjacent input-head bit transitions at index `j`. -/
theorem accepts_dfaIn_iff {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j S : ℕ) (hj : j < n + 2) (blocks : List (HistBlock k Q))
    (hne : blocks ≠ []) (hbs : ∀ b ∈ blocks, b.WellFormed n S) :
    ((dfaIn M n j false).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks)) ∧
      (dfaIn M n j true).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks))) ↔
      ∀ t (ht : t + 1 < blocks.length),
        blocks[t + 1].inBits.getD j false =
          nextInputBit n j (moveInputDir M blocks[t].hdr)
            (if j = 0 then false else blocks[t].inBits.getD (j - 1) false)
            (blocks[t].inBits.getD j false)
            (if j = n + 1 then false else blocks[t].inBits.getD (j + 1) false) := by
  let pMax := if j = n + 1 then n + 2 else j + 2
  let baseDst := 10 + 12 * (pMax + 1)
  have hpMax_ge : 2 ≤ pMax := by dsimp [pMax]; split_ifs <;> omega
  have hpMax_le : pMax ≤ n + 2 := by dsimp [pMax]; split_ifs <;> omega
  let bExpOf : HistBlock k Q → Bool := fun b =>
    nextInputBit n j (moveInputDir M b.hdr)
      (if j = 0 then false else b.inBits.getD (j - 1) false)
      (b.inBits.getD j false)
      (if j = n + 1 then false else b.inBits.getD (j + 1) false)
  let mid : HistBlock k Q → ℕ := fun b => if bExpOf b then 8 else 7
  have hacc : ∀ isOdd,
      (dfaIn M n j isOdd).Accepts (Fintype.card (HistSym k Q))
          (encodeWord k Q (blocksWord blocks)) ↔
        (blocksWord blocks).foldl (dfaInStepSym M n j isOdd) 2 = 1 := by
    intro isOdd
    rw [dfaIn_def]
    refine (accepts_mkSymDFA_of_wf (stepSym := dfaInStepSym M n j isOdd)
      (dfaIn_wellFormed M n j isOdd) (dfaInStep_eq M n j isOdd) _).trans ?_
    rw [decodeWord_encodeWord]
  rw [hacc false, hacc true]
  refine parity_blocks_foldl_iff (dfaInStepSym M n j) (fun b => b.WellFormed n S) mid
    (fun b b' => b'.inBits.getD j false = bExpOf b)
    (dfaInStepSym_zero M n j)
    (fun isOdd => by cases isOdd <;> rfl)
    (fun _ h1 h2 => dfaInStepSym_three_of_ne M n j h1 h2)
    rfl
    (fun _ => rfl)
    (fun isOdd b _ => by dsimp only [mid]; split_ifs <;> rfl)
    (fun isOdd b hb => by
      have hlen : b.inBits.length = n + 2 := hb.1
      have hsplit : b.inBits =
          b.inBits.take (pMax - 1) ++ [b.inBits.getD (pMax - 1) false] ++
            b.inBits.drop pMax := by
        have hlt : pMax - 1 < b.inBits.length := by omega
        have h1 := (List.take_append_drop (pMax - 1) b.inBits).symm
        have hcons : b.inBits.drop (pMax - 1) =
            b.inBits.getD (pMax - 1) false :: b.inBits.drop pMax := by
          rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some,
            show pMax - 1 + 1 = pMax by omega]
        rw [hcons] at h1
        simpa [List.append_assoc] using h1
      have hhdr : dfaInStepSym M n j isOdd 4 (.hdr b.hdr) =
          10 + (inSlotEquiv (moveInputDir M b.hdr, false, false)).val * (pMax + 1) + 1 :=
        dfaInStepSym_four_hdr M n j isOdd b.hdr
      have hpfx_len : (b.inBits.take (pMax - 1)).length = pMax - 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hidx_step : ∀ idx (hi : idx < (b.inBits.take (pMax - 1)).length)
          (st : Fin 3 × Bool × Bool),
          let xs := (b.inBits.take (pMax - 1)).map (HistSym.inBit (k := k) (Q := Q))
          dfaInStepSym M n j isOdd
              (10 + (inSlotEquiv st).val * (pMax + 1) + (1 + idx))
              (xs[idx]'(by simpa [xs] using hi)) =
            10 + (inSlotEquiv (st.1,
                if 1 + idx = j then (b.inBits.take (pMax - 1))[idx] else st.2.1,
                if 1 + idx = j + 1 then (b.inBits.take (pMax - 1))[idx] else st.2.2)).val *
              (pMax + 1) + ((1 + idx) + 1) := by
        intro idx hi st
        have hidx_lt : idx < pMax - 1 := hpfx_len ▸ hi
        dsimp only [pMax] at hidx_lt ⊢
        rw [dfaInStepSym_src M n j isOdd (inSlotEquiv st) (by omega) (by omega)]
        simp only [Equiv.symm_apply_apply, List.getElem_map]
        exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
      have hfold_pfx := foldl_indexed_state (dfaInStepSym M n j isOdd)
        (fun pos (st : Fin 3 × Bool × Bool) =>
          10 + (inSlotEquiv st).val * (pMax + 1) + pos)
        (fun pos st sym => match sym with
          | .inBit bit => (st.1, if pos = j then bit else st.2.1,
              if pos = j + 1 then bit else st.2.2)
          | _ => st)
        ((b.inBits.take (pMax - 1)).map HistSym.inBit) 1 (moveInputDir M b.hdr, false, false)
        (.inBit false) (fun idx hi st => by
          have hi' : idx < (b.inBits.take (pMax - 1)).length := by simpa using hi
          simpa [Nat.add_assoc] using hidx_step idx hi' st)
      simp only [List.length_map, hpfx_len, show 1 + (pMax - 1) = pMax by omega] at hfold_pfx
      have hst_fold : (List.range (pMax - 1)).foldl
          (fun (st : Fin 3 × Bool × Bool) (idx : ℕ) =>
            match ((b.inBits.take (pMax - 1)).map (HistSym.inBit (k := k) (Q := Q))).getD idx
                (.inBit false) with
            | .inBit bit => (st.1, if 1 + idx = j then bit else st.2.1,
                if 1 + idx = j + 1 then bit else st.2.2)
            | _ => st)
          (moveInputDir M b.hdr, false, false) =
          (moveInputDir M b.hdr,
            decide (j ≠ 0 ∧ j ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD (j - 1) false,
            decide (j + 1 ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD j false) := by
        have hcongr : (List.range (pMax - 1)).foldl
            (fun (st : Fin 3 × Bool × Bool) (idx : ℕ) =>
              match ((b.inBits.take (pMax - 1)).map (HistSym.inBit (k := k) (Q := Q))).getD idx
                  (.inBit false) with
              | .inBit bit => (st.1, if 1 + idx = j then bit else st.2.1,
                  if 1 + idx = j + 1 then bit else st.2.2)
              | _ => st)
            (moveInputDir M b.hdr, false, false) =
            (List.range (pMax - 1)).foldl
              (fun (st : Fin 3 × Bool × Bool) (idx : ℕ) =>
                (st.1,
                  if 1 + idx = j then (b.inBits.take (pMax - 1)).getD idx false else st.2.1,
                  if 1 + idx = j + 1 then (b.inBits.take (pMax - 1)).getD idx false else st.2.2))
              (moveInputDir M b.hdr, false, false) := by
          refine list_foldl_ext_mem _ _ _ _ fun idx hidx st => ?_
          have hlt : idx < (b.inBits.take (pMax - 1)).length := by
            simp only [List.mem_range] at hidx; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt]
          rfl
        rw [hcongr]
        exact dfaIn_src_foldl_range j (b.inBits.take (pMax - 1)) (moveInputDir M b.hdr)
          (pMax - 1)
      have hstep_mid : dfaInStepSym M n j isOdd
          (10 + (inSlotEquiv
            (moveInputDir M b.hdr,
              decide (j ≠ 0 ∧ j ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD (j - 1) false,
              decide (j + 1 ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD j false)).val *
            (pMax + 1) + pMax)
          (.inBit (b.inBits.getD (pMax - 1) false)) =
          if bExpOf b then 6 else 5 := by
        rw [dfaInStepSym_src M n j isOdd _ (by omega) le_rfl]
        simp only [Equiv.symm_apply_apply]
        dsimp only [pMax]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
        have heq_exp : nextInputBit n j (moveInputDir M b.hdr)
            (if pMax = j then b.inBits.getD (pMax - 1) false
              else decide (j ≠ 0 ∧ j ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD (j - 1) false)
            (if pMax = j + 1 then b.inBits.getD (pMax - 1) false
              else decide (j + 1 ≤ pMax - 1) && (b.inBits.take (pMax - 1)).getD j false)
            (if j = n + 1 then false else b.inBits.getD (pMax - 1) false) = bExpOf b := by
          dsimp only [bExpOf]
          have htake : ∀ i, i < pMax - 1 →
              (b.inBits.take (pMax - 1)).getD i false = b.inBits.getD i false := by
            intro i hi
            have hi1 : i < (b.inBits.take (pMax - 1)).length := hpfx_len.symm ▸ hi
            have hi2 : i < b.inBits.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
              Option.getD_some, Option.getD_some, List.getElem_take]
          by_cases hjn : j = n + 1
          · have hp_eq : pMax = n + 2 := by dsimp [pMax]; simp [hjn]
            have hne1 : pMax ≠ j := by omega
            have heq2 : pMax = j + 1 := by omega
            have hj0 : j ≠ 0 := by omega
            have hjle : j ≤ pMax - 1 := by omega
            have hlt1 : j - 1 < pMax - 1 := by omega
            have hp_sub : pMax - 1 = j := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne1),
              ite_eq_left_of_eq_true _ _ (eq_true heq2),
              ite_eq_left_of_eq_true _ _ (eq_true hjn),
              ite_eq_right_of_eq_false _ _ (eq_false hj0),
              decide_eq_true ⟨hj0, hjle⟩, Bool.true_and,
              htake (j - 1) hlt1, hp_sub]
            simp [hjn]
          · have hp_eq : pMax = j + 2 := by dsimp [pMax]; simp [hjn]
            have hne1 : pMax ≠ j := by omega
            have hne2 : pMax ≠ j + 1 := by omega
            have hj1_le : j + 1 ≤ pMax - 1 := by omega
            have hltj : j < pMax - 1 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne1),
              ite_eq_right_of_eq_false _ _ (eq_false hne2),
              ite_eq_right_of_eq_false _ _ (eq_false hjn),
              decide_eq_true hj1_le, Bool.true_and,
              htake j hltj]
            by_cases hj0 : j = 0
            · simp [hj0, hp_eq]
            · have hlt1 : j - 1 < pMax - 1 := by omega
              have hjle' : j ≤ pMax - 1 := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
                decide_eq_true ⟨hj0, hjle'⟩, Bool.true_and,
                htake (j - 1) hlt1, hp_eq]
              simp [hjn]
        dsimp only [pMax] at heq_exp ⊢
        exact congrArg (fun x => if x then 6 else 5) heq_exp
      simp only [HistBlock.toList_def, List.append_assoc, List.cons_append, List.nil_append,
        List.foldl_cons, hhdr]
      rw [hsplit]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [List.foldl_append, hfold_pfx, hst_fold, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hstep_mid]
      have hbody5 : ∀ s, isBodySym s = true → dfaInStepSym M n j isOdd 5 s = 5 := fun _ hs =>
        dfaInStepSym_five_of_ne M n j isOdd (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
      have hbody6 : ∀ s, isBodySym s = true → dfaInStepSym M n j isOdd 6 s = 6 := fun _ hs =>
        dfaInStepSym_six_of_ne M n j isOdd (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
      have hsfx1 : ∀ s ∈ (b.inBits.drop pMax).map (HistSym.inBit (k := k) (Q := Q)),
          isBodySym s = true := by
        intro s hs; rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩; rfl
      have hsfx2 : ∀ s ∈ b.workCells.map fun c =>
          (HistSym.workCell c.1 c.2 : HistSym k Q), isBodySym s = true := by
        intro s hs; rcases List.mem_map.mp hs with ⟨⟨_, _⟩, _, rfl⟩; rfl
      dsimp only [mid]
      cases hbe : bExpOf b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.foldl_append, foldl_eq_const_of_isBody _ 5 hbody5 _ hsfx1,
          List.foldl_append, foldl_eq_const_of_isBody _ 5 hbody5 _ hsfx2,
          List.foldl_cons, List.foldl_nil]
        exact dfaInStepSym_five_hash M n j isOdd
      · simp only [↓reduceIte]
        rw [List.foldl_append, foldl_eq_const_of_isBody _ 6 hbody6 _ hsfx1,
          List.foldl_append, foldl_eq_const_of_isBody _ 6 hbody6 _ hsfx2,
          List.foldl_cons, List.foldl_nil]
        exact dfaInStepSym_six_hash M n j isOdd)
    (fun isOdd b b' _ hb' => by
      have hlen' : b'.inBits.length = n + 2 := hb'.1
      let bExp := bExpOf b
      let bExpFin : Fin 2 := if bExp then 1 else 0
      have hsplit : b'.inBits =
          b'.inBits.take j ++ [b'.inBits.getD j false] ++ b'.inBits.drop (j + 1) := by
        have hlt : j < b'.inBits.length := by omega
        have h1 := (List.take_append_drop j b'.inBits).symm
        have hcons : b'.inBits.drop j = b'.inBits.getD j false :: b'.inBits.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hcons] at h1
        simpa [List.append_assoc] using h1
      have hpfx_len : (b'.inBits.take j).length = j := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hhdr : dfaInStepSym M n j isOdd (mid b) (.hdr b'.hdr) =
          baseDst + bExpFin.val * (j + 2) + 1 := by
        dsimp only [mid, bExpFin, bExp, baseDst, pMax]
        by_cases hbe : bExpOf b = true
        · simp only [hbe, ↓reduceIte, Fin.val_one, dfaInStepSym_eight_hdr]; ring
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, dfaInStepSym_seven_hdr]
          ring
      have hscan := foldl_indexed_const (dfaInStepSym M n j isOdd)
        (fun pos => baseDst + bExpFin.val * (j + 2) + pos)
        ((b'.inBits.take j).map (HistSym.inBit (k := k) (Q := Q))) 1 fun idx hi => by
          have hidx_lt : idx < j := by simp only [List.length_map, hpfx_len] at hi; exact hi
          rw [dfaInStepSym_dst M n j isOdd bExpFin (by omega) (by omega),
            ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          simp only [List.getElem_map]
          dsimp only [baseDst, pMax]
      simp only [List.length_map, hpfx_len] at hscan
      have hcheck : dfaInStepSym M n j isOdd (baseDst + bExpFin.val * (j + 2) + (1 + j))
          (.inBit (b'.inBits.getD j false)) =
          if b'.inBits.getD j false = bExpOf b then 9 else 0 := by
        rw [show 1 + j = j + 1 by omega,
          dfaInStepSym_dst M n j isOdd bExpFin (by omega) le_rfl,
          ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
        cases hbj : b'.inBits.getD j false <;> cases hb : bExp <;> simp [hb, bExpFin, bExp]
      simp only [HistBlock.toList_def, List.append_assoc, List.cons_append, List.nil_append,
        List.foldl_cons, hhdr]
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [List.foldl_append, hscan, List.foldl_append, List.foldl_cons, List.foldl_nil, hcheck]
      by_cases heq : b'.inBits.getD j false = bExpOf b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq),
          ite_eq_left_of_eq_true _ _ (eq_true heq)]
        have h9 : ∀ s, isBodySym s = true → dfaInStepSym M n j isOdd 9 s = 9 := fun _ hs =>
          dfaInStepSym_nine_of_ne M n j isOdd (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
        rw [List.foldl_append,
          foldl_eq_const_of_isBody _ 9 h9 _ (fun s hs => by
            rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩; rfl),
          List.foldl_append,
          foldl_eq_const_of_isBody _ 9 h9 _ (fun s hs => by
            rcases List.mem_map.mp hs with ⟨⟨_, _⟩, _, rfl⟩; rfl),
          List.foldl_cons, List.foldl_nil]
        exact dfaInStepSym_nine_hash M n j isOdd
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq),
          ite_eq_right_of_eq_false _ _ (eq_false heq)]
        exact foldl_eq_of_sink _ 0 (dfaInStepSym_zero M n j isOdd) _)
    blocks hne hbs

private lemma dfaWork_src_foldl_range {k : ℕ} {Q : Type} (n S u : ℕ) (hu : u < 2 * S + 1)
    (i : Fin k) (b : HistBlock k Q) (hb : b.WellFormed n S)
    (act : Option (Option (Option Bool) × SignType)) (body : List (HistSym k Q))
    (hbody : body = b.inBits.map HistSym.inBit ++ b.workCells.map fun c => .workCell c.1 c.2) :
    ∀ m, m ≤ (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1) - 1 →
      (List.range m).foldl
        (fun (st : Option (Option (Option Bool) × SignType) × Bool × Option Bool × Bool)
            (idx : ℕ) =>
          if 1 + idx < n + 3 then st
          else
            match body.getD idx .hash with
            | .workCell s hd =>
              (st.1,
                (if u ≠ 0 ∧ (1 + idx) + 1 = (n + 3) + i.val * (2 * S + 1) + u
                  then hd else st.2.1),
                (if 1 + idx = (n + 3) + i.val * (2 * S + 1) + u then s else st.2.2.1),
                (if 1 + idx = (n + 3) + i.val * (2 * S + 1) + u then hd else st.2.2.2))
            | _ => st)
        (act, false, none, false) =
      let W := 2 * S + 1
      let p0 := (n + 3) + i.val * W + u
      let prevCell := b.workCells.getD (i.val * W + (u - 1)) (none, false)
      let curCell := b.workCells.getD (i.val * W + u) (none, false)
      (act,
        decide (u ≠ 0 ∧ p0 ≤ 1 + m) && prevCell.2,
        if p0 ≤ m then curCell.1 else none,
        decide (p0 ≤ m) && curCell.2)
  | 0, _ => by
    have hp0_ge : 3 ≤ (n + 3) + i.val * (2 * S + 1) + u := by omega
    simp [show ¬((n + 3) + i.val * (2 * S + 1) + u ≤ 1) by omega,
      show ¬((n + 3) + i.val * (2 * S + 1) + u ≤ 0) by omega]
  | m + 1, hm => by
    have ih := dfaWork_src_foldl_range n S u hu i b hb act body hbody m (by omega)
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    set W := 2 * S + 1
    set p0 := (n + 3) + i.val * W + u
    by_cases hlt : 1 + m < n + 3
    · have hp0_ge : n + 3 ≤ p0 := by omega
      have h1 : ¬(u ≠ 0 ∧ p0 ≤ 1 + (m + 1)) := by omega
      have h2 : ¬(u ≠ 0 ∧ p0 ≤ 1 + m) := by omega
      have h3 : ¬(p0 ≤ m + 1) := by omega
      have h4 : ¬(p0 ≤ m) := by omega
      simp [hlt, h1, h2, h3, h4]
    · have hge : n + 3 ≤ 1 + m := by omega
      have hwc_len : b.workCells.length = k * W := hb.2.2.1
      have hu_lt : u < W := hu
      have hwIdx_lt : (1 + m) - (n + 3) < k * W := by
        have h1 : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at h1
        by_cases huW : u + 1 = 2 * S + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true huW)] at hm; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false huW)] at hm; omega
      have hget_body : body.getD m .hash =
          .workCell (b.workCells.getD ((1 + m) - (n + 3)) (none, false)).1
            (b.workCells.getD ((1 + m) - (n + 3)) (none, false)).2 := by
        have hlen_in : (b.inBits.map (HistSym.inBit (k := k) (Q := Q))).length = n + 2 := by
          simp [hb.1]
        have hget : body.getD m .hash = b.toList.getD (1 + m) .hash := by
          rw [show 1 + m = m + 1 by omega, HistBlock.toList_def, List.append_assoc,
            List.cons_append, List.nil_append, ← hbody, List.getD_cons_succ]
        rw [hget, show 1 + m = (n + 3) + ((1 + m) - (n + 3)) by omega]
        have hdiv : ((1 + m) - (n + 3)) / W < k :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hwIdx_lt)
        let i' : Fin k := ⟨((1 + m) - (n + 3)) / W, hdiv⟩
        let u' := ((1 + m) - (n + 3)) % W
        have hu'_lt : u' < W := Nat.mod_lt _ (by omega)
        have hid_eq : i'.val * W + u' = (1 + m) - (n + 3) := by
          dsimp [i', u']; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        rw [← hid_eq]
        simpa [W] using HistBlock.getD_toList_workCell hb i' hu'_lt
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), hget_body]
      dsimp only
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · by_cases hprev : u ≠ 0 ∧ (1 + m) + 1 = p0
        · have hidx_eq : (1 + m) - (n + 3) = i.val * W + (u - 1) := by omega
          have hle : p0 ≤ 1 + (m + 1) := by omega
          simp [hprev, hidx_eq, hle]
        · have hiff : (u ≠ 0 ∧ p0 ≤ 1 + (m + 1)) ↔ (u ≠ 0 ∧ p0 ≤ 1 + m) := by omega
          simp [hprev, decide_eq_decide.mpr hiff]
      · by_cases hcur : 1 + m = p0
        · have hidx_eq : p0 - (n + 3) = i.val * W + u := by omega
          have hle : p0 ≤ m + 1 := by omega
          simp [hcur, hidx_eq, hle]
        · have hiff : (p0 ≤ m + 1) ↔ (p0 ≤ m) := by omega
          simp [hcur, hiff]
      · by_cases hcur : 1 + m = p0
        · have hidx_eq : p0 - (n + 3) = i.val * W + u := by omega
          have hle : p0 ≤ m + 1 := by omega
          simp [hcur, hidx_eq, hle]
        · have hiff : (p0 ≤ m + 1) ↔ (p0 ≤ m) := by omega
          simp [hcur, decide_eq_decide.mpr hiff]

/-- `dfaWork` (both parities) verifies adjacent work-cell transitions at `(i, u)`. -/
theorem accepts_dfaWork_iff {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (hu : u < 2 * S + 1)
    (blocks : List (HistBlock k Q)) (hne : blocks ≠ []) (hbs : ∀ b ∈ blocks, b.WellFormed n S) :
    ((dfaWork M i n S u false).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks)) ∧
      (dfaWork M i n S u true).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks))) ↔
      ∀ t (ht : t + 1 < blocks.length),
        blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + u) (none, false) =
          nextWorkCell (workLocalAction M i blocks[t].hdr)
            (blocks[t].workCells.getD (i.val * (2 * S + 1) + u) (none, false)).1
            (if u = 0 then false
              else (blocks[t].workCells.getD (i.val * (2 * S + 1) + (u - 1)) (none, false)).2)
            (blocks[t].workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2
            (if u + 1 = 2 * S + 1 then false
              else (blocks[t].workCells.getD (i.val * (2 * S + 1) + (u + 1)) (none, false)).2) := by
  let W := 2 * S + 1
  let p0 := (n + 3) + i.val * W + u
  let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
  let baseDst := 18 + workSlotCount * (pMax + 1)
  have hp0_ge : n + 3 ≤ p0 := by omega
  have hpMax_lt : pMax < blockLength n k S := by
    have hmul : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at hmul
    dsimp only [W] at hmul
    simp only [blockLength_eq, pMax, W]
    split_ifs <;> omega
  let cExpOf : HistBlock k Q → Fin 6 := fun b =>
    workCellEquiv (nextWorkCell (workLocalAction M i b.hdr)
      (b.workCells.getD (i.val * W + u) (none, false)).1
      (if u = 0 then false else (b.workCells.getD (i.val * W + (u - 1)) (none, false)).2)
      (b.workCells.getD (i.val * W + u) (none, false)).2
      (if u + 1 = W then false else (b.workCells.getD (i.val * W + (u + 1)) (none, false)).2))
  let mid : HistBlock k Q → ℕ := fun b => 11 + (cExpOf b).val
  have hacc : ∀ isOdd,
      (dfaWork M i n S u isOdd).Accepts (Fintype.card (HistSym k Q))
          (encodeWord k Q (blocksWord blocks)) ↔
        (blocksWord blocks).foldl (dfaWorkStepSym M i n S u isOdd) 2 = 1 := by
    intro isOdd
    rw [dfaWork_def]
    refine (accepts_mkSymDFA_of_wf (stepSym := dfaWorkStepSym M i n S u isOdd)
      (dfaWork_wellFormed M i n S u isOdd) (dfaWorkStep_eq M i n S u isOdd) _).trans ?_
    rw [decodeWord_encodeWord]
  rw [hacc false, hacc true]
  refine (parity_blocks_foldl_iff (dfaWorkStepSym M i n S u) (fun b => b.WellFormed n S) mid
    (fun b b' => workCellEquiv (b'.workCells.getD (i.val * W + u) (none, false)) = cExpOf b)
    (dfaWorkStepSym_zero M i n S u)
    (fun isOdd => by cases isOdd <;> rfl)
    (fun _ h1 h2 => dfaWorkStepSym_three_of_ne M i n S u h1 h2)
    rfl
    (fun _ => rfl)
    (fun isOdd b _ => by
      dsimp only [mid]
      rw [dfaWorkStepSym_eleven_add M i n S u isOdd (cExpOf b).isLt])
    (fun isOdd b hb => by
      let body := b.inBits.map (HistSym.inBit (k := k) (Q := Q)) ++
        b.workCells.map fun c => .workCell c.1 c.2
      have hbodyLen : body.length = (n + 2) + k * W := by
        simp [body, hb.1, hb.2.2.1, W]
      have hbody_eq : b.toList = .hdr b.hdr :: body := by
        simp [HistBlock.toList_def, body]
      have hsplit : body =
          body.take (pMax - 1) ++ [body.getD (pMax - 1) .hash] ++ body.drop pMax := by
        have hlt : pMax - 1 < body.length := by
          have : blockLength n k S = 1 + ((n + 2) + k * W) := by simp [blockLength_eq, W]; omega
          omega
        have h1 := (List.take_append_drop (pMax - 1) body).symm
        have hcons : body.drop (pMax - 1) =
            body.getD (pMax - 1) .hash :: body.drop pMax := by
          rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some,
            show pMax - 1 + 1 = pMax by omega]
        rw [hcons] at h1
        simpa [List.append_assoc] using h1
      have hpfx_len : (body.take (pMax - 1)).length = pMax - 1 := by
        rw [List.length_take, Nat.min_eq_left]
        have : blockLength n k S = 1 + ((n + 2) + k * W) := by simp [blockLength_eq, W]; omega
        omega
      have hhdr : dfaWorkStepSym M i n S u isOdd 4 (.hdr b.hdr) =
          18 + (workSlotEquiv (workLocalAction M i b.hdr, false, none, false)).val *
            (pMax + 1) + 1 := dfaWorkStepSym_four_hdr M i n S u isOdd b.hdr
      have hfold_pfx := foldl_indexed_state (dfaWorkStepSym M i n S u isOdd)
        (fun pos st => 18 + (workSlotEquiv st).val * (pMax + 1) + pos)
        (fun pos st sym =>
          if pos < n + 3 then st
          else match sym with
            | .workCell s hd =>
              (st.1,
                if u ≠ 0 ∧ pos + 1 = p0 then hd else st.2.1,
                if pos = p0 then s else st.2.2.1,
                if pos = p0 then hd else st.2.2.2)
            | _ => st)
        (body.take (pMax - 1)) 1 (workLocalAction M i b.hdr, false, none, false) .hash
        fun idx hi st => by
          have hidx_lt : idx < pMax - 1 := hpfx_len ▸ hi
          rw [dfaWorkStepSym_src M i n S u isOdd (workSlotEquiv st) (by omega)
            (by dsimp only [pMax, W] at hidx_lt; omega)]
          simp only [Equiv.symm_apply_apply]
          have hsym_eq : (body.take (pMax - 1))[idx] = b.toList.getD (1 + idx) .hash := by
            rw [List.getElem_take, hbody_eq, show 1 + idx = idx + 1 by omega, List.getD_cons_succ,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show idx < body.length by
                dsimp only [blockLength_eq, W] at hpMax_lt hbodyLen; omega),
              Option.getD_some]
          by_cases hlt : 1 + idx < n + 3
          · have hin : (body.take (pMax - 1))[idx] = .inBit (b.inBits.getD idx false) := by
              rw [hsym_eq]; exact HistBlock.getD_toList_inBit hb (by omega)
            rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hin,
              ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          · have hge : n + 3 ≤ 1 + idx := by omega
            have hidxW_lt : (1 + idx) - (n + 3) < k * W := by
              have hmul : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right _ i.isLt
              rw [Nat.succ_mul] at hmul
              dsimp [pMax] at hidx_lt
              split_ifs at hidx_lt <;> omega
            let i' : Fin k := ⟨((1 + idx) - (n + 3)) / W,
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidxW_lt)⟩
            let u' := ((1 + idx) - (n + 3)) % W
            have hu'_lt : u' < W := Nat.mod_lt _ (by omega)
            have hid_eq : (n + 3) + (i'.val * W + u') = 1 + idx := by
              have : i'.val * W + u' = (1 + idx) - (n + 3) := by
                dsimp [i', u']; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
              omega
            have hwc : (body.take (pMax - 1))[idx] =
                .workCell (b.workCells.getD (i'.val * W + u') (none, false)).1
                  (b.workCells.getD (i'.val * W + u') (none, false)).2 := by
              rw [hsym_eq, ← hid_eq]; exact HistBlock.getD_toList_workCell hb i' hu'_lt
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), hwc]
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
            exact ite_eq_left_of_eq_true _ _ (eq_true (by dsimp [pMax, W] at hidx_lt ⊢; omega))
      simp only [hpfx_len, show 1 + (pMax - 1) = pMax by omega] at hfold_pfx
      have hfold_st : (List.range (pMax - 1)).foldl
          (fun st idx =>
            if 1 + idx < n + 3 then st
            else match (body.take (pMax - 1)).getD idx .hash with
              | .workCell s hd =>
                (st.1,
                  if u ≠ 0 ∧ 1 + idx + 1 = p0 then hd else st.2.1,
                  if 1 + idx = p0 then s else st.2.2.1,
                  if 1 + idx = p0 then hd else st.2.2.2)
              | _ => st)
          (workLocalAction M i b.hdr, false, none, false) =
          (workLocalAction M i b.hdr,
            decide (u ≠ 0 ∧ p0 ≤ pMax) &&
              (b.workCells.getD (i.val * W + (u - 1)) (none, false)).2,
            if p0 ≤ pMax - 1 then (b.workCells.getD (i.val * W + u) (none, false)).1 else none,
            decide (p0 ≤ pMax - 1) && (b.workCells.getD (i.val * W + u) (none, false)).2) := by
        have hcongr : (List.range (pMax - 1)).foldl
            (fun st idx =>
              if 1 + idx < n + 3 then st
              else match (body.take (pMax - 1)).getD idx .hash with
                | .workCell s hd =>
                  (st.1,
                    if u ≠ 0 ∧ 1 + idx + 1 = p0 then hd else st.2.1,
                    if 1 + idx = p0 then s else st.2.2.1,
                    if 1 + idx = p0 then hd else st.2.2.2)
                | _ => st)
            (workLocalAction M i b.hdr, false, none, false) =
            (List.range (pMax - 1)).foldl
              (fun st idx =>
                if 1 + idx < n + 3 then st
                else match body.getD idx .hash with
                  | .workCell s hd =>
                    (st.1,
                      if u ≠ 0 ∧ 1 + idx + 1 = p0 then hd else st.2.1,
                      if 1 + idx = p0 then s else st.2.2.1,
                      if 1 + idx = p0 then hd else st.2.2.2)
                  | _ => st)
              (workLocalAction M i b.hdr, false, none, false) := by
          refine list_foldl_ext_mem _ _ _ _ fun idx hidx st => ?_
          have hlt : idx < pMax - 1 := List.mem_range.mp hidx
          simp [List.getD_eq_getElem?_getD, hlt]
        rw [hcongr]
        have hres := dfaWork_src_foldl_range n S u hu i b hb (workLocalAction M i b.hdr) body rfl
          (pMax - 1) (by dsimp [pMax, W]; omega)
        dsimp only at hres
        simpa [W, p0, show 1 + (pMax - 1) = pMax by omega] using hres
      have hmid_sym : body.getD (pMax - 1) .hash =
          .workCell
            (b.workCells.getD (i.val * W + (if u + 1 = W then u else u + 1)) (none, false)).1
            (b.workCells.getD (i.val * W + (if u + 1 = W then u else u + 1)) (none, false)).2 := by
        have hget : body.getD (pMax - 1) .hash = b.toList.getD pMax .hash := by
          rw [hbody_eq, show pMax = (pMax - 1) + 1 by omega, List.getD_cons_succ,
            show (pMax - 1) + 1 = pMax by omega]
        rw [hget]
        have hu'_lt : (if u + 1 = W then u else u + 1) < W := by split_ifs <;> omega
        have hwc := HistBlock.getD_toList_workCell hb i hu'_lt
        dsimp only at hwc
        simpa [pMax, W, Nat.add_assoc] using hwc
      have hstep_mid : dfaWorkStepSym M i n S u isOdd
          (18 + (workSlotEquiv
            (workLocalAction M i b.hdr,
              decide (u ≠ 0 ∧ p0 ≤ pMax) &&
                (b.workCells.getD (i.val * W + (u - 1)) (none, false)).2,
              if p0 ≤ pMax - 1 then (b.workCells.getD (i.val * W + u) (none, false)).1
                else none,
              decide (p0 ≤ pMax - 1) && (b.workCells.getD (i.val * W + u) (none, false)).2)).val *
            (pMax + 1) + pMax)
          (body.getD (pMax - 1) .hash) = 5 + (cExpOf b).val := by
        rw [hmid_sym]
        dsimp only [pMax, W]
        rw [dfaWorkStepSym_src M i n S u isOdd (workSlotEquiv _) (by omega) le_rfl]
        simp only [Equiv.symm_apply_apply]
        have hnot_lt : ¬((n + 3 + i.val * (2 * S + 1) +
            (if u + 1 = 2 * S + 1 then u else u + 1)) < n + 3) := by split_ifs <;> omega
        have hnot_pm : ¬((n + 3 + i.val * (2 * S + 1) +
            (if u + 1 = 2 * S + 1 then u else u + 1)) <
            (n + 3 + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1))) := lt_irrefl _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_pm)]
        refine congrArg (fun x => 5 + (workCellEquiv x).val) ?_
        by_cases huW : u + 1 = W
        · have huW' : u + 1 = 2 * S + 1 := huW
          dsimp only [pMax, p0, W]
          simp only [huW', ↓reduceIte]
          have hfalse : ¬(u ≠ 0 ∧ n + 3 + i.val * (2 * S + 1) + u + 1 =
              n + 3 + i.val * (2 * S + 1) + u) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
          by_cases hu0 : u = 0
          · have hnot : ¬(u ≠ 0 ∧ n + 3 + i.val * (2 * S + 1) + u ≤
                n + 3 + i.val * (2 * S + 1) + u) := by omega
            rw [decide_eq_false hnot, Bool.false_and,
              ite_eq_left_of_eq_true _ _ (eq_true hu0)]
          · have hok : u ≠ 0 ∧ n + 3 + i.val * (2 * S + 1) + u ≤
                n + 3 + i.val * (2 * S + 1) + u := ⟨hu0, le_rfl⟩
            rw [decide_eq_true hok, Bool.true_and,
              ite_eq_right_of_eq_false _ _ (eq_false hu0)]
        · have huW' : u + 1 ≠ 2 * S + 1 := huW
          dsimp only [pMax, p0, W]
          simp only [huW', ↓reduceIte]
          have hne : n + 3 + i.val * (2 * S + 1) + (u + 1) ≠
              n + 3 + i.val * (2 * S + 1) + u := by omega
          have hle1 : n + 3 + i.val * (2 * S + 1) + u ≤
              (n + 3 + i.val * (2 * S + 1) + (u + 1)) - 1 := by omega
          have hfalse : ¬(¬u = 0 ∧ (n + 3 + i.val * (2 * S + 1) + (u + 1)) + 1 =
              n + 3 + i.val * (2 * S + 1) + u) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_left_of_eq_true _ _ (eq_true hle1),
            ite_eq_right_of_eq_false _ _ (eq_false hfalse),
            ite_eq_right_of_eq_false _ _ (eq_false hne),
            decide_eq_true hle1, Bool.true_and]
          by_cases hu0 : u = 0
          · have hnot : ¬(u ≠ 0 ∧ n + 3 + i.val * (2 * S + 1) + u ≤
                n + 3 + i.val * (2 * S + 1) + (u + 1)) := by omega
            rw [decide_eq_false hnot, Bool.false_and,
              ite_eq_left_of_eq_true _ _ (eq_true hu0)]
          · have hok : u ≠ 0 ∧ n + 3 + i.val * (2 * S + 1) + u ≤
                n + 3 + i.val * (2 * S + 1) + (u + 1) := ⟨hu0, by omega⟩
            rw [decide_eq_true hok, Bool.true_and,
              ite_eq_right_of_eq_false _ _ (eq_false hu0)]
      have hbody5 : ∀ s, isBodySym s = true →
          dfaWorkStepSym M i n S u isOdd (5 + (cExpOf b).val) s = 5 + (cExpOf b).val := by
        intro s hs
        rw [dfaWorkStepSym_five_add M i n S u isOdd (cExpOf b).isLt]
        cases s with
        | hash => simp at hs
        | dollar => simp at hs
        | hdr _ | inBit _ | workCell _ _ => rfl
      have hsfx_body : ∀ s ∈ body.drop pMax, isBodySym s = true := fun s hs =>
        b.isBodySym_mem_toList (by
          rw [hbody_eq]
          exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hs))
      have hsplit' : body ++ [HistSym.hash] =
          body.take (pMax - 1) ++ ([body.getD (pMax - 1) .hash] ++
            (body.drop pMax ++ [HistSym.hash])) := by
        conv_lhs => arg 1; rw [hsplit]
        simp [List.append_assoc]
      rw [hbody_eq, List.cons_append, List.foldl_cons, hhdr, hsplit']
      rw [List.foldl_append, hfold_pfx, hfold_st]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep_mid]
      rw [List.foldl_append, foldl_eq_const_of_isBody _ _ hbody5 (body.drop pMax) hsfx_body]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [dfaWorkStepSym_five_add M i n S u isOdd (cExpOf b).isLt]
      dsimp only [mid]; omega)
    (fun isOdd b b' _ hb' => by
      let body := b'.inBits.map (HistSym.inBit (k := k) (Q := Q)) ++
        b'.workCells.map fun c => .workCell c.1 c.2
      have hbodyLen : body.length = (n + 2) + k * W := by
        simp [body, hb'.1, hb'.2.2.1, W]
      have hbody_eq : b'.toList = .hdr b'.hdr :: body := by
        simp [HistBlock.toList_def, body]
      have hp0_lt : p0 < blockLength n k S := by
        have hmul : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at hmul
        dsimp only [W] at hmul
        simp only [blockLength_eq, p0, W]; omega
      have hsplit : body =
          body.take (p0 - 1) ++ [body.getD (p0 - 1) .hash] ++ body.drop p0 := by
        have hlt : p0 - 1 < body.length := by
          have : blockLength n k S = 1 + ((n + 2) + k * W) := by simp [blockLength_eq, W]; omega
          omega
        have h1 := (List.take_append_drop (p0 - 1) body).symm
        have hcons : body.drop (p0 - 1) =
            body.getD (p0 - 1) .hash :: body.drop p0 := by
          rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some,
            show p0 - 1 + 1 = p0 by omega]
        rw [hcons] at h1
        simpa [List.append_assoc] using h1
      have hpfx_len : (body.take (p0 - 1)).length = p0 - 1 := by
        rw [List.length_take, Nat.min_eq_left]
        have : blockLength n k S = 1 + ((n + 2) + k * W) := by simp [blockLength_eq, W]; omega
        omega
      have hhdr : dfaWorkStepSym M i n S u isOdd (mid b) (.hdr b'.hdr) =
          baseDst + (cExpOf b).val * (p0 + 1) + 1 := by
        dsimp only [mid]
        rw [dfaWorkStepSym_eleven_add M i n S u isOdd (cExpOf b).isLt]
      have hscan := foldl_indexed_const (dfaWorkStepSym M i n S u isOdd)
        (fun pos => baseDst + (cExpOf b).val * (p0 + 1) + pos)
        (body.take (p0 - 1)) 1 fun idx hi => by
          have hidx_lt : idx < p0 - 1 := hpfx_len ▸ hi
          rw [dfaWorkStepSym_dst M i n S u isOdd (cExpOf b) (by omega)
            (by dsimp only [p0, W] at hidx_lt; omega),
            ite_eq_left_of_eq_true _ _ (eq_true (by dsimp [p0, W] at hidx_lt ⊢; omega))]
          have hbd : isBodySym ((body.take (p0 - 1))[idx]) = true :=
            b'.isBodySym_mem_toList (by
              rw [hbody_eq]
              exact List.mem_cons_of_mem _ (List.take_subset _ _ (List.getElem_mem hi)))
          cases hsym : (body.take (p0 - 1))[idx] with
          | hash => simp [hsym] at hbd
          | dollar => simp [hsym] at hbd
          | hdr _ | inBit _ | workCell _ _ => dsimp only [baseDst, pMax, p0, W]
      simp only [hpfx_len, show 1 + (p0 - 1) = p0 by omega] at hscan
      have hp0_sym : body.getD (p0 - 1) .hash =
          .workCell (b'.workCells.getD (i.val * W + u) (none, false)).1
            (b'.workCells.getD (i.val * W + u) (none, false)).2 := by
        have hget : body.getD (p0 - 1) .hash = b'.toList.getD p0 .hash := by
          rw [hbody_eq, show p0 = (p0 - 1) + 1 by omega, List.getD_cons_succ,
            show (p0 - 1) + 1 = p0 by omega]
        rw [hget]
        have hwc := HistBlock.getD_toList_workCell hb' i hu
        dsimp only at hwc
        simpa [p0, W, Nat.add_assoc] using hwc
      have hcheck : dfaWorkStepSym M i n S u isOdd (baseDst + (cExpOf b).val * (p0 + 1) + p0)
          (body.getD (p0 - 1) .hash) =
          if workCellEquiv (b'.workCells.getD (i.val * W + u) (none, false)) = cExpOf b
            then 17 else 0 := by
        rw [dfaWorkStepSym_dst M i n S u isOdd (cExpOf b) (by omega) le_rfl, hp0_sym,
          ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
        simp [beq_iff_eq]
      have hsplit' : body ++ [HistSym.hash] =
          body.take (p0 - 1) ++ ([body.getD (p0 - 1) .hash] ++
            (body.drop p0 ++ [HistSym.hash])) := by
        conv_lhs => arg 1; rw [hsplit]
        simp [List.append_assoc]
      rw [hbody_eq, List.cons_append, List.foldl_cons, hhdr, hsplit']
      rw [List.foldl_append, hscan, List.foldl_append, List.foldl_cons, List.foldl_nil, hcheck]
      by_cases heq : workCellEquiv (b'.workCells.getD (i.val * W + u) (none, false)) = cExpOf b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq),
          ite_eq_left_of_eq_true _ _ (eq_true heq)]
        have h17 : ∀ s, isBodySym s = true → dfaWorkStepSym M i n S u isOdd 17 s = 17 :=
          fun _ hs => dfaWorkStepSym_seventeen_of_ne M i n S u isOdd
            (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
        rw [List.foldl_append, foldl_eq_const_of_isBody _ 17 h17 (body.drop p0) (fun s hs =>
          b'.isBodySym_mem_toList (by
            rw [hbody_eq]; exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hs)))]
        simp only [List.foldl_cons, List.foldl_nil]
        exact dfaWorkStepSym_seventeen_hash M i n S u isOdd
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq),
          ite_eq_right_of_eq_false _ _ (eq_false heq), List.foldl_append,
          foldl_eq_of_sink _ 0 (dfaWorkStepSym_zero M i n S u isOdd),
          List.foldl_cons, List.foldl_nil]
        exact dfaWorkStepSym_zero M i n S u isOdd .hash)
    blocks hne hbs).trans ?_
  constructor
  · intro h t ht
    exact workCellEquiv.injective (h t ht)
  · intro h t ht
    exact congrArg workCellEquiv (h t ht)

end PaperLib
