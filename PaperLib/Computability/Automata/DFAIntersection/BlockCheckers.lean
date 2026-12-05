module

public import PaperLib.Computability.Automata.DFAIntersection.HistoryCheckers

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Level Checker Semantics over Encoded Configuration Histories

Proves exact acceptance characterizations for the non-parity block-level checkers in Kozen's 1977
reduction:

* `PaperLib.accepts_dfaInit_iff`: initial configuration block (`dfaInit`).
* `PaperLib.accepts_dfaAcc_iff`: final halting and `[true]` output summary (`dfaAcc`).
* `PaperLib.all_blocks_foldl_iff`: generic universal single-block checker schema.
* `PaperLib.accepts_dfaHdrIn_iff`, `PaperLib.accepts_dfaHdrWork_iff`: intra-block header
  symbol consistency (`dfaHdrIn`, `dfaHdrWork`).

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Turing Turing.MultiTapeTM

/-! ### 2. Exact characterization of `dfaInit` -/

private lemma any_finRange_initCenter_iff (k n S i u : ℕ) (hi : i < k) (hu : u < 2 * S + 1) :
    ((List.finRange k).any fun j : Fin k =>
      (n + 3) + i * (2 * S + 1) + u == (n + 3) + j.val * (2 * S + 1) + S) =
      decide (u = S) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, beq_iff_eq, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have heq : i * (2 * S + 1) + u = j.val * (2 * S + 1) + S := by omega
    rcases lt_trichotomy i j.val with hij | hij | hij
    · have : i * (2 * S + 1) + (2 * S + 1) ≤ j.val * (2 * S + 1) := by nlinarith
      omega
    · subst hij; omega
    · have : j.val * (2 * S + 1) + (2 * S + 1) ≤ i * (2 * S + 1) := by nlinarith
      omega
  · intro hus; exact ⟨⟨i, hi⟩, by dsimp only; omega⟩

/-- `dfaInit` accepts a block-formatted history word iff the first block equals
`encBlk S (M.initCfg x)`. -/
theorem accepts_dfaInit_iff {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ)
    (b₀ : HistBlock k Q) (rest : List (HistBlock k Q))
    (hb₀ : b₀.WellFormed x.length S) :
    (dfaInit M x S).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord (b₀ :: rest))) ↔
      b₀.toList = encBlk S (M.initCfg x) := by
  rw [dfaInit_def]
  refine (accepts_mkSymDFA_of_wf (stepSym := dfaInitStepSym M x S)
    (dfaInit_wellFormed M x S) (fun q c hc => dfaInitStep_eq M x S q c hc) _).trans ?_
  rw [decodeWord_encodeWord, blocksWord_def]
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
  have h2 : dfaInitStepSym M x S 2 .hash = 5 := rfl
  rw [h2, List.append_assoc b₀.toList, List.append_assoc b₀.toList, List.foldl_append]
  set L := blockLength x.length k S
  have hL_pos : 0 < L := by simp only [L, blockLength_eq]; omega
  have hlen_b₀ : b₀.toList.length = L := HistBlock.length_toList hb₀
  have hne_b₀ : b₀.toList ≠ [] := by intro h; simp [h] at hlen_b₀; omega
  have hP : ∀ idx (hi : idx < b₀.toList.length),
      dfaInitStepSym M x S (5 + idx) b₀.toList[idx] =
        if b₀.toList[idx] = (encBlk S (M.initCfg x)).getD idx .hash then
          (if idx + 1 = b₀.toList.length then 4 else 5 + idx + 1)
        else 0 := by
    intro idx hi
    have hidxL : idx < L := hlen_b₀ ▸ hi
    rw [dfaInitStepSym_slot M x S idx hidxL, ← HistBlock.ofCfg_toList S (M.initCfg x)]
    have hwfInit : (HistBlock.ofCfg S (M.initCfg x)).WellFormed x.length S :=
      HistBlock.ofCfg_wellFormed S (M.initCfg x) fun _ => by simp
    have hlen_eq : blockLength x.length k S = b₀.toList.length := hlen_b₀.symm
    by_cases h0 : idx = 0
    · subst h0
      simp only [↓reduceIte, isInitHeader_eq_true_iff]
      have henc0 : (HistBlock.ofCfg S (M.initCfg x)).toList.getD 0 .hash =
          .hdr (cfgHeader (M.initCfg x)) := by
        simp [HistBlock.toList_def, HistBlock.ofCfg_hdr]
      rw [henc0, hlen_eq]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : idx < x.length + 3
      · simp only [h1, ↓reduceIte]
        have hj : idx - 1 < x.length + 2 := by omega
        have hb_get : b₀.toList[idx] = .inBit (b₀.inBits.getD (idx - 1) false) := by
          have h1j : 1 + (idx - 1) = idx := by omega
          have hget : b₀.toList[idx] = b₀.toList.getD idx .hash := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          rw [hget]
          conv_lhs => rw [← h1j]
          exact HistBlock.getD_toList_inBit hb₀ hj
        have hi_get : (HistBlock.ofCfg S (M.initCfg x)).toList.getD idx .hash =
            .inBit (decide (idx = 2)) := by
          have h1j : 1 + (idx - 1) = idx := by omega
          have hg := HistBlock.getD_toList_inBit hwfInit hj
          rw [h1j] at hg
          rw [hg, HistBlock.ofCfg_getD_inBits S (M.initCfg x) hj]
          have hpos0 : (M.initCfg x).inputPos.val = 1 := rfl
          rw [hpos0]
          exact congrArg HistSym.inBit (decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩)
        rw [hb_get, hi_get, hlen_eq]
        simp only [HistSym.inBit.injEq]
        cases b₀.inBits.getD (idx - 1) false <;> cases decide (idx = 2) <;>
          simp [Nat.add_assoc]
      · simp only [h1, ↓reduceIte]
        have hpos_ge : x.length + 3 ≤ idx := by omega
        have hrem : idx - (x.length + 3) < k * (2 * S + 1) := by
          simp only [L, blockLength_eq] at hidxL; omega
        let W := 2 * S + 1
        let i : Fin k := ⟨(idx - (x.length + 3)) / W,
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)⟩
        let u := (idx - (x.length + 3)) % W
        have hu_lt : u < 2 * S + 1 := Nat.mod_lt _ (by omega)
        have hidx_eq : (x.length + 3) + (i.val * (2 * S + 1) + u) = idx := by
          have hd : i.val * (2 * S + 1) + u = idx - (x.length + 3) := by
            dsimp [i, u, W]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          omega
        have hb_get : b₀.toList[idx] =
            .workCell (b₀.workCells.getD (i.val * W + u) (none, false)).1
              (b₀.workCells.getD (i.val * W + u) (none, false)).2 := by
          have hget : b₀.toList[idx] = b₀.toList.getD idx .hash := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          rw [hget, ← hidx_eq]
          exact HistBlock.getD_toList_workCell hb₀ i hu_lt
        have hi_get : (HistBlock.ofCfg S (M.initCfg x)).toList.getD idx .hash =
            .workCell none (decide (u = S)) := by
          have hg := HistBlock.getD_toList_workCell hwfInit i hu_lt
          dsimp only at hg
          rw [hidx_eq] at hg
          rw [hg, HistBlock.ofCfg_getD_workCells S (M.initCfg x) i hu_lt]
          have hwt : (M.initCfg x).workTapes i ((u : ℤ) - S) = none := rfl
          have hwp : (M.initCfg x).workTapePos i = 0 := rfl
          rw [hwt, hwp]
          exact congrArg (HistSym.workCell none)
            (decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩)
        rw [hb_get, hi_get, hlen_eq]
        have hany : ((List.finRange k).any fun i' : Fin k =>
            idx == (x.length + 3) + i'.val * (2 * S + 1) + S) = decide (u = S) := by
          have hsub' : (x.length + 3) + i.val * (2 * S + 1) + u = idx := by omega
          simpa [hsub'] using any_finRange_initCenter_iff k x.length S i.val u i.isLt hu_lt
        simp only [HistSym.workCell.injEq, hany, W]
        cases (b₀.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).1 <;>
          cases (b₀.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2 <;>
          cases decide (u = S) <;> simp [Nat.add_assoc]
  have hscan := foldl_scan_block_eq (dfaInitStepSym M x S) (dfaInitStepSym_zero M x S)
    (fun p => 5 + p) 4 (fun idx sym => sym = (encBlk S (M.initCfg x)).getD idx .hash)
    0 b₀.toList hne_b₀ (by simpa [Nat.zero_add, Nat.add_assoc] using hP)
  simp only [Nat.zero_add] at hscan
  rw [hscan]
  by_cases hall : ∀ idx (hi : idx < b₀.toList.length),
      b₀.toList[idx] = (encBlk S (M.initCfg x)).getD idx .hash
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hhash : dfaInitStepSym M x S 4 .hash = 3 := rfl
    have htail : ((([HistSym.hash] ++ rest.flatMap (fun b : HistBlock k Q =>
        b.toList ++ [HistSym.hash])) ++ [HistSym.dollar]).foldl (dfaInitStepSym M x S) 4) =
        1 := by
      rw [List.append_assoc [HistSym.hash]]
      simp only [List.cons_append, List.nil_append, List.foldl_cons, hhash]
      have hbody : ∀ l : List (HistSym k Q), (∀ s ∈ l, s ≠ .dollar) →
          l.foldl (dfaInitStepSym M x S) 3 = 3 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons s l ihl =>
          rw [List.foldl_cons,
            dfaInitStepSym_three_of_ne_dollar M x S (hl s List.mem_cons_self)]
          exact ihl fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
      rw [List.foldl_append, hbody _ (fun s hs => by
        simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with ⟨b, _, hb | rfl⟩
        · exact ne_dollar_of_isBodySym (b.isBodySym_mem_toList hb)
        · intro h; cases h)]
      rfl
    have heq_list : b₀.toList = encBlk S (M.initCfg x) := by
      refine List.ext_getElem (hlen_b₀.trans (length_encBlk S (M.initCfg x)).symm)
        fun idx hi1 hi2 => ?_
      have h1 := hall idx hi1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h1
    rw [htail]
    simp [heq_list]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall),
      foldl_eq_of_sink _ 0 (dfaInitStepSym_zero M x S)]
    constructor
    · intro h; omega
    · intro heq
      exfalso
      apply hall
      intro idx hi
      have hget : b₀.toList[idx] = (encBlk S (M.initCfg x)).getD idx .hash := by
        have h1 : b₀.toList.getD idx .hash = (encBlk S (M.initCfg x)).getD idx .hash :=
          congrArg (fun l => l.getD idx .hash) heq
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
      exact hget

/-! ### 3. Exact characterization of `dfaAcc` -/

private lemma dfaAccStepSym_zero {k : ℕ} {Q : Type} [DecidableEq Q] (sym : HistSym k Q) :
    dfaAccStepSym (k := k) (Q := Q) 0 sym = 0 := rfl

private lemma dfaAcc_foldl_block {k : ℕ} {Q : Type} [DecidableEq Q]
    (b : HistBlock k Q) (q : ℕ) (hq : q = 3 ∨ q = 6 ∨ q = 7) :
    (b.toList ++ [HistSym.hash]).foldl (dfaAccStepSym (k := k) (Q := Q)) q =
      if b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue then 7 else 6 := by
  have hhdr := dfaAccStepSym_hdr b.hdr hq
  have hbody4 : ∀ xs : List (HistSym k Q), (∀ s ∈ xs, isBodySym s = true) →
      xs.foldl (dfaAccStepSym (k := k) (Q := Q)) 4 = 4 :=
    foldl_eq_const_of_isBody _ 4 fun s hs =>
      dfaAccStepSym_four_of_ne (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
  have hbody5 : ∀ xs : List (HistSym k Q), (∀ s ∈ xs, isBodySym s = true) →
      xs.foldl (dfaAccStepSym (k := k) (Q := Q)) 5 = 5 :=
    foldl_eq_const_of_isBody _ 5 fun s hs =>
      dfaAccStepSym_five_of_ne (ne_hash_of_isBodySym hs) (ne_dollar_of_isBodySym hs)
  have hinMem : ∀ s ∈ b.inBits.map (HistSym.inBit (k := k) (Q := Q)), isBodySym s = true := by
    intro s hs; rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩; rfl
  have hwkMem : ∀ s ∈ b.workCells.map (fun c => (HistSym.workCell c.1 c.2 : HistSym k Q)),
      isBodySym s = true := by
    intro s hs; rcases List.mem_map.mp hs with ⟨⟨a, hd⟩, _, rfl⟩; rfl
  simp only [HistBlock.toList_def, List.cons_append, List.nil_append, List.append_assoc,
    List.foldl_cons, List.foldl_append, hhdr]
  by_cases hok : b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue
  · have hb : (b.hdr.state == none && b.hdr.outSumm == .oneTrue) = true := by
      simp [hok.1, hok.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hbody5 _ hinMem, hbody5 _ hwkMem,
      ite_eq_left_of_eq_true _ _ (eq_true hok)]
    rfl
  · cases hb : (b.hdr.state == none && b.hdr.outSumm == .oneTrue)
    · simp only [Bool.false_eq_true, ↓reduceIte, hbody4 _ hinMem, hbody4 _ hwkMem]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hok)]
      rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact absurd hb hok

private lemma dfaAcc_foldl_blocks {k : ℕ} {Q : Type} [DecidableEq Q]
    (blocks : List (HistBlock k Q)) (hne : blocks ≠ []) (q : ℕ)
    (hq : q = 3 ∨ q = 6 ∨ q = 7) :
    (blocks.flatMap (fun b : HistBlock k Q => b.toList ++ [HistSym.hash]) ++
        [HistSym.dollar]).foldl
      (dfaAccStepSym (k := k) (Q := Q)) q = 1 ↔
      (blocks.getLast hne).hdr.state = none ∧
      (blocks.getLast hne).hdr.outSumm = .oneTrue := by
  induction blocks generalizing q with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_append, dfaAcc_foldl_block b q hq, List.getLast_singleton]
      by_cases hok : b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue
      · simp [hok, dfaAccStepSym_seven_dollar]
      · simp [hok, dfaAccStepSym_six_dollar]
    | cons b' bs' =>
      have hne' : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      simp only [List.flatMap_cons, List.getLast_cons hne']
      rw [List.append_assoc (b.toList ++ [HistSym.hash]), List.foldl_append,
        dfaAcc_foldl_block b q hq]
      have hq' : (if b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue then 7 else 6) = 3 ∨
          (if b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue then 7 else 6) = 6 ∨
          (if b.hdr.state = none ∧ b.hdr.outSumm = .oneTrue then 7 else 6) = 7 := by
        split_ifs <;> simp
      exact ih hne' _ hq'

/-- `dfaAcc` accepts a block-formatted history word iff the final block's header has halted state
`none` and output summary `.oneTrue`. -/
theorem accepts_dfaAcc_iff {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (blocks : List (HistBlock k Q)) (hne : blocks ≠ []) :
    (dfaAcc k Q).Accepts (Fintype.card (HistSym k Q)) (encodeWord k Q (blocksWord blocks)) ↔
      (blocks.getLast hne).hdr.state = none ∧
      (blocks.getLast hne).hdr.outSumm = .oneTrue := by
  rw [dfaAcc_def]
  refine (accepts_mkSymDFA_of_wf (stepSym := dfaAccStepSym) (dfaAcc_wellFormed k Q)
    (fun q c hc => dfaAccStep_eq q c hc) _).trans ?_
  rw [decodeWord_encodeWord, blocksWord_def]
  simp only [List.cons_append, List.nil_append, List.foldl_cons]
  have h2 : dfaAccStepSym (k := k) (Q := Q) 2 .hash = 3 := rfl
  rw [h2]
  exact dfaAcc_foldl_blocks blocks hne 3 (Or.inl rfl)

/-! ### 4. Universal block checkers `dfaHdrIn` and `dfaHdrWork` -/

/-- Generic single-block property checker across `# B_0 # ... # B_m # $`. -/
theorem all_blocks_foldl_iff {k : ℕ} {Q : Type} (step : ℕ → HistSym k Q → ℕ)
    (P : HistBlock k Q → Prop) [DecidablePred P]
    (h0 : ∀ sym, step 0 sym = 0)
    (h2 : step 2 .hash = 3)
    (h3d : step 3 .dollar = 1)
    (blocks : List (HistBlock k Q))
    (hblk : ∀ b ∈ blocks, (b.toList ++ [HistSym.hash]).foldl step 3 = if P b then 3 else 0) :
    (blocksWord blocks).foldl step 2 = 1 ↔ ∀ b ∈ blocks, P b := by
  classical
  simp only [blocksWord_def, List.cons_append, List.nil_append, List.foldl_cons, h2]
  induction blocks with
  | nil => simp [h3d]
  | cons b bs ih =>
    have hb_eq := hblk b List.mem_cons_self
    have ih' := ih fun b' hb' => hblk b' (List.mem_cons_of_mem _ hb')
    simp only [List.flatMap_cons]
    rw [List.append_assoc (b.toList ++ [HistSym.hash]), List.foldl_append, hb_eq]
    by_cases hb : P b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      simp only [List.mem_cons, forall_eq_or_imp, hb, true_and]
      exact ih'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.foldl_append,
        foldl_eq_of_sink _ 0 h0]
      simp [h0, hb]

private lemma optBoolEquiv_inputAt_val (x : List Bool) {j : ℕ} (hj : j < x.length + 2) :
    (optBoolEquiv (inputAt x j)).val =
      if j = 0 || j = x.length + 1 then 0 else if x.getD (j - 1) false then 2 else 1 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [inputAt_of_zero]
  · by_cases hjl : j = x.length + 1
    · subst hjl; rw [inputAt_of_ge x le_rfl]; simp
    · have hlt : j - 1 < x.length := by omega
      simp only [hj0, hjl, Bool.false_or, decide_false, inputAt_of_lt x hj0 hlt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      cases x[j - 1] <;> simp

/-- `dfaHdrIn` accepts a block-formatted history word iff in every block, every active input-head
bit agrees with `b.hdr.inSym = inputAt x j`. -/
theorem accepts_dfaHdrIn_iff {k : ℕ} {Q : Type} [Fintype Q]
    (x : List Bool) (S : ℕ) (blocks : List (HistBlock k Q))
    (hb : ∀ b ∈ blocks, b.WellFormed x.length S) :
    (dfaHdrIn k Q x).Accepts (Fintype.card (HistSym k Q)) (encodeWord k Q (blocksWord blocks)) ↔
      ∀ b ∈ blocks, ∀ j < x.length + 2,
        b.inBits.getD j false = true → b.hdr.inSym = inputAt x j := by
  classical
  rw [dfaHdrIn_def]
  refine (accepts_mkSymDFA_of_wf (stepSym := dfaHdrInStepSym x) (dfaHdrIn_wellFormed k Q x)
    (fun q c hc => dfaHdrInStep_eq x q c hc) _).trans ?_
  rw [decodeWord_encodeWord]
  refine all_blocks_foldl_iff (dfaHdrInStepSym x)
    (fun b => ∀ j < x.length + 2, b.inBits.getD j false = true → b.hdr.inSym = inputAt x j)
    (dfaHdrInStepSym_zero x) rfl rfl blocks fun b hbMem => ?_
  have hwf := hb b hbMem
  set exp := optBoolEquiv b.hdr.inSym
  set m := x.length + 2
  have hhdr : dfaHdrInStepSym x 3 (.hdr b.hdr) = 5 + exp.val * m := rfl
  simp only [HistBlock.toList_def, List.cons_append, List.nil_append, List.append_assoc,
    List.foldl_cons, List.foldl_append, hhdr]
  have hne : (b.inBits.map (HistSym.inBit (k := k) (Q := Q))) ≠ [] := by
    intro h; have h1 := congrArg List.length h; simp [hwf.1] at h1
  have hstep : ∀ idx (hi : idx < (b.inBits.map (HistSym.inBit (k := k) (Q := Q))).length),
      dfaHdrInStepSym x (5 + exp.val * m + idx)
          (b.inBits.map (HistSym.inBit (k := k) (Q := Q)))[idx] =
        if (b.inBits.getD idx false = true → b.hdr.inSym = inputAt x idx) then
          (if idx + 1 = (b.inBits.map (HistSym.inBit (k := k) (Q := Q))).length then 4
            else 5 + exp.val * m + idx + 1)
        else 0 := by
    intro idx hi
    have hidx_lt : idx < m := by simp only [List.length_map, hwf.1] at hi; exact hi
    simp only [List.getElem_map, List.length_map, hwf.1]
    rw [dfaHdrInStepSym_slot x exp hidx_lt]
    have hb_eq : b.inBits[idx]'(by rw [hwf.1]; exact hidx_lt) = b.inBits.getD idx false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.1 ▸ hidx_lt), Option.getD_some]
    rw [hb_eq, ← optBoolEquiv_inputAt_val x hidx_lt]
    have hneq : (exp.val ≠ (optBoolEquiv (inputAt x idx)).val) ↔ b.hdr.inSym ≠ inputAt x idx := by
      constructor
      · intro hne heq; exact hne (by simp [exp, heq])
      · intro hne heq; exact hne (optBoolEquiv.injective (Fin.ext heq))
    cases hbit : b.inBits.getD idx false <;> simp [m, hneq, Nat.add_assoc]
  have hscan := foldl_scan_block_eq (dfaHdrInStepSym x) (dfaHdrInStepSym_zero x)
    (fun p => 5 + exp.val * m + p) 4
    (fun idx sym => match sym with
      | .inBit bit => bit = true → b.hdr.inSym = inputAt x idx
      | _ => False)
    0 (b.inBits.map (HistSym.inBit (k := k) (Q := Q))) hne (by
      intro idx hi
      have hs := hstep idx hi
      have hidx_lt : idx < m := by simp only [List.length_map, hwf.1] at hi; exact hi
      have hb_eq : b.inBits[idx]'(by rw [hwf.1]; exact hidx_lt) = b.inBits.getD idx false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.1 ▸ hidx_lt),
          Option.getD_some]
      simp only [List.getElem_map, Nat.zero_add] at hs ⊢
      rw [← hb_eq] at hs
      simpa [Nat.add_assoc] using hs)
  simp only [Nat.add_zero, Nat.zero_add, List.length_map, hwf.1] at hscan
  have hiff : (∀ idx (hi : idx < x.length + 2),
      match (b.inBits.map (HistSym.inBit (k := k) (Q := Q)))[idx]'
        (by simp only [List.length_map, hwf.1]; exact hi) with
      | .inBit bit => bit = true → b.hdr.inSym = inputAt x idx
      | _ => False) ↔
      (∀ j < m, b.inBits.getD j false = true → b.hdr.inSym = inputAt x j) := by
    have hget : ∀ j (hj : j < x.length + 2),
        (b.inBits.map (HistSym.inBit (k := k) (Q := Q)))[j]'
          (by simp only [List.length_map, hwf.1]; exact hj) =
        .inBit (b.inBits.getD j false) := by
      intro j hj
      rw [List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hwf.1 ▸ hj), Option.getD_some]
    constructor
    · intro h j hj
      have hj' := h j hj
      rw [hget j hj] at hj'
      exact hj'
    · intro h j hj
      rw [hget j hj]
      exact h j hj
  rw [hscan]
  have hbody4 : (b.workCells.map fun c => (HistSym.workCell c.1 c.2 : HistSym k Q)).foldl
      (dfaHdrInStepSym x) 4 = 4 :=
    foldl_eq_const_of_isBody _ 4
      (fun s hs => dfaHdrInStepSym_four_of_ne x (ne_hash_of_isBodySym hs)
        (ne_dollar_of_isBodySym hs))
      _ (by simp only [List.mem_map]; rintro s ⟨⟨_, _⟩, _, rfl⟩; exact isBodySym_workCell _ _)
  by_cases hok : ∀ j < m, b.inBits.getD j false = true → b.hdr.inSym = inputAt x j
  · have ht := hiff.mpr hok
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hok), hbody4]
    rfl
  · have hf : ¬(∀ idx (hi : idx < x.length + 2),
        match (b.inBits.map (HistSym.inBit (k := k) (Q := Q)))[idx]'
          (by simp only [List.length_map, hwf.1]; exact hi) with
        | .inBit bit => bit = true → b.hdr.inSym = inputAt x idx
        | _ => False) := fun h => hok (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hok),
      foldl_eq_of_sink _ 0 (dfaHdrInStepSym_zero x), dfaHdrInStepSym_zero]
    rfl

/-- `dfaHdrWork i` accepts a block-formatted history word iff in every block, every active
work-head cell on tape `i` agrees with `b.hdr.workSyms i`. -/
theorem accepts_dfaHdrWork_iff {k : ℕ} {Q : Type} [Fintype Q]
    (i : Fin k) (n S : ℕ) (blocks : List (HistBlock k Q))
    (hb : ∀ b ∈ blocks, b.WellFormed n S) :
    (dfaHdrWork k Q i n S).Accepts (Fintype.card (HistSym k Q))
        (encodeWord k Q (blocksWord blocks)) ↔
      ∀ b ∈ blocks, ∀ u < 2 * S + 1,
        (b.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2 = true →
          (b.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).1 = b.hdr.workSyms i := by
  classical
  rw [dfaHdrWork_def]
  refine (accepts_mkSymDFA_of_wf (stepSym := dfaHdrWorkStepSym i n S)
    (dfaHdrWork_wellFormed k Q i n S) (fun q c hc => dfaHdrWorkStep_eq i n S q c hc) _).trans ?_
  rw [decodeWord_encodeWord]
  set W := 2 * S + 1
  refine all_blocks_foldl_iff (dfaHdrWorkStepSym i n S)
    (fun b => ∀ u < W, (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
      (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i)
    (dfaHdrWorkStepSym_zero i n S) rfl rfl blocks fun b hbMem => ?_
  have hwf := hb b hbMem
  set L := blockLength n k S
  set exp := optBoolEquiv (b.hdr.workSyms i)
  let body := b.inBits.map (HistSym.inBit (k := k) (Q := Q)) ++
    b.workCells.map fun c => .workCell c.1 c.2
  have hbodyLen : body.length = (n + 2) + k * W := by
    simp [body, hwf.1, hwf.2.2.1, W]
  have hL_eq : 1 + body.length = L := by simp [L, blockLength_eq, hbodyLen, W]; omega
  have hne : body ≠ [] := by intro h; simp [h] at hbodyLen; omega
  have hhdr : dfaHdrWorkStepSym i n S 3 (.hdr b.hdr) = 5 + exp.val * L + 1 := rfl
  have hb_list : b.toList = .hdr b.hdr :: body := by
    simp [HistBlock.toList_def, body]
  rw [hb_list, List.cons_append, List.foldl_cons, List.foldl_append, hhdr]
  have hstep : ∀ idx (hi : idx < body.length),
      dfaHdrWorkStepSym i n S (5 + exp.val * L + (1 + idx)) body[idx] =
        if (∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
          (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
          (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) then
          (if idx + 1 = body.length then 4 else 5 + exp.val * L + (1 + idx) + 1)
        else 0 := by
    intro idx hi
    have hpos_lt : 1 + idx < L := by omega
    rw [dfaHdrWorkStepSym_slot i n S exp hpos_lt]
    dsimp only
    by_cases hwin : (n + 3) + i.val * W ≤ 1 + idx ∧ 1 + idx < (n + 3) + (i.val + 1) * W
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwin)]
      have hmul : (i.val + 1) * W = i.val * W + W := by ring
      set u := (1 + idx) - ((n + 3) + i.val * W)
      have hu_lt : u < W := by omega
      have hpos_eq : (n + 3) + i.val * W + u = 1 + idx := by omega
      have hget : body[idx] = b.toList.getD (1 + idx) .hash := by
        rw [hb_list, show 1 + idx = idx + 1 by omega, List.getD_cons_succ,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hwc : body[idx] = .workCell (b.workCells.getD (i.val * W + u) (none, false)).1
          (b.workCells.getD (i.val * W + u) (none, false)).2 := by
        have hwc' := HistBlock.getD_toList_workCell hwf i hu_lt
        dsimp only at hwc'
        have hu_eq : 1 + idx = n + 3 + (i.val * (2 * S + 1) + u) := by
          dsimp only [W] at hpos_eq; omega
        rw [hget, hu_eq]
        exact hwc'
      rw [hwc]
      dsimp only
      have heq_opt : (exp.val == (optBoolEquiv
          (b.workCells.getD (i.val * W + u) (none, false)).1).val) =
          decide ((b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact ⟨fun h => (optBoolEquiv.injective (Fin.ext h)).symm,
          fun h => congrArg (fun z => (optBoolEquiv z).val) h.symm⟩
      have hP_iff : (∀ u' < W, 1 + idx = (n + 3) + i.val * W + u' →
          (b.workCells.getD (i.val * W + u') (none, false)).2 = true →
          (b.workCells.getD (i.val * W + u') (none, false)).1 = b.hdr.workSyms i) ↔
          ((b.workCells.getD (i.val * W + u) (none, false)).2 = true →
            (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) := by
        constructor
        · intro h; exact h u hu_lt hpos_eq.symm
        · intro h u' hu' heq; have : u' = u := by omega
          subst this; exact h
      have hL_rw : blockLength n k S = L := rfl
      cases hhd : (b.workCells.getD (i.val * W + u) (none, false)).2
      · have hPt : ∀ u' < W, 1 + idx = (n + 3) + i.val * W + u' →
            (b.workCells.getD (i.val * W + u') (none, false)).2 = true →
            (b.workCells.getD (i.val * W + u') (none, false)).1 = b.hdr.workSyms i :=
          hP_iff.mpr fun ht => absurd ht (by rw [hhd]; exact Bool.false_ne_true)
        simp only [Bool.false_eq_true, ↓reduceIte, hL_rw,
          show (1 + idx + 1 = L) = (idx + 1 = body.length) from propext (by omega),
          ite_eq_left_of_eq_true _ _ (eq_true hPt)]
        by_cases hlast' : idx + 1 = body.length <;> simp [hlast', Nat.add_assoc]
      · have hopt_iff : (exp.val = (optBoolEquiv
            (b.workCells.getD (i.val * W + u) (none, false)).1).val) ↔
            ((b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) := by
          have := congrArg (· = true) heq_opt
          simpa only [beq_iff_eq, decide_eq_true_eq, eq_iff_iff] using this
        by_cases hcell : (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i
        · have h1 := hopt_iff.mpr hcell
          have h2 := hP_iff.mpr fun _ => hcell
          simp only [↓reduceIte, beq_iff_eq, hL_rw,
            ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2),
            show (1 + idx + 1 = L) = (idx + 1 = body.length) from propext (by omega)]
          by_cases hlast' : idx + 1 = body.length <;> simp [hlast', Nat.add_assoc]
        · have h1 : ¬(exp.val = (optBoolEquiv
              (b.workCells.getD (i.val * W + u) (none, false)).1).val) :=
            fun h => hcell (hopt_iff.mp h)
          have h2 : ¬∀ u' < W, 1 + idx = (n + 3) + i.val * W + u' →
              (b.workCells.getD (i.val * W + u') (none, false)).2 = true →
              (b.workCells.getD (i.val * W + u') (none, false)).1 = b.hdr.workSyms i :=
            fun h => hcell (hP_iff.mp h hhd)
          simp only [↓reduceIte, beq_iff_eq,
            ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwin)]
      have hbd : isBodySym body[idx] = true :=
        b.isBodySym_mem_toList (by rw [hb_list]; exact List.mem_cons_of_mem _ (List.getElem_mem hi))
      have hvac : ∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
          (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
          (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i := by
        intro u hu heq
        have hmul : (i.val + 1) * W = i.val * W + W := by ring
        exfalso; exact hwin ⟨by omega, by omega⟩
      have hL_rw : blockLength n k S = L := rfl
      have hne_h : body[idx] ≠ .hash := ne_hash_of_isBodySym hbd
      have hne_d : body[idx] ≠ .dollar := ne_dollar_of_isBodySym hbd
      have hrhs : (if (∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
            (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
            (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) then
            if idx + 1 = body.length then 4 else 5 + exp.val * L + (1 + idx) + 1
          else 0) = if idx + 1 = body.length then 4 else 5 + exp.val * L + (1 + idx) + 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true hvac)
      rw [hrhs, hL_rw]
      cases hsym : body[idx] with
      | hash => exact absurd hsym hne_h
      | dollar => exact absurd hsym hne_d
      | hdr _ | inBit _ | workCell _ _ =>
        dsimp only
        by_cases hlast' : idx + 1 = body.length
        · have h1last : 1 + idx + 1 = L := by omega
          simp only [hlast', h1last, ↓reduceIte]
        · have h1last : 1 + idx + 1 ≠ L := by omega
          simp only [hlast', h1last, ↓reduceIte]
          omega
  have hscan := foldl_scan_block_eq (dfaHdrWorkStepSym i n S) (dfaHdrWorkStepSym_zero i n S)
    (fun p => 5 + exp.val * L + p) 4
    (fun pos _ => ∀ u < W, pos = (n + 3) + i.val * W + u →
      (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
      (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i)
    1 body hne (by simpa [Nat.add_assoc] using hstep)
  rw [hscan]
  have hiff : (∀ idx (hi : idx < body.length), ∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
      (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
      (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) ↔
      (∀ u < W, (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
        (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i) := by
    constructor
    · intro h u hu
      have hidx_lt : (n + 2) + i.val * W + u < body.length := by
        have hmul : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at hmul
        omega
      exact h ((n + 2) + i.val * W + u) hidx_lt u hu (by omega)
    · intro h _ _ u hu _; exact h u hu
  by_cases hok : ∀ u < W, (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
      (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i
  · have ht : ∀ idx (hi : idx < body.length), ∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
        (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
        (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i := hiff.mpr hok
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hok)]
    rfl
  · have hf : ¬∀ idx (hi : idx < body.length), ∀ u < W, 1 + idx = (n + 3) + i.val * W + u →
        (b.workCells.getD (i.val * W + u) (none, false)).2 = true →
        (b.workCells.getD (i.val * W + u) (none, false)).1 = b.hdr.workSyms i :=
      fun h => hok (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hok),
      List.foldl_cons, dfaHdrWorkStepSym_zero]
    rfl

end PaperLib
