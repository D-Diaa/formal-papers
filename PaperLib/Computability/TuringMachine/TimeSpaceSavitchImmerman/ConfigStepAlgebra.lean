module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lockstep Prefix Invariants for Configuration-Word Acceptance and Step Verification

Formalization under standard Lean axioms of the pure prefix-scan state machines and algebraic
characterizations linking single-pass finite-register scans of length-`(2 * s + 1)` configuration
words to `IsAcceptCfgIdx` and `(wordDigraph M input s).Adj`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.bitGtStep`,
  `PaperLib.Computability.SchaeferHolantKernel.bitGtPrefix`: LSB-first unsigned bit-list
  strict-greater scan state.
- `PaperLib.Computability.SchaeferHolantKernel.satInc3`,
  `PaperLib.Computability.SchaeferHolantKernel.headCountPrefix`,
  `PaperLib.Computability.SchaeferHolantKernel.headQPrefix`: saturated work-head counter and
  latched head state.
- `PaperLib.Computability.SchaeferHolantKernel.headRelStep`,
  `PaperLib.Computability.SchaeferHolantKernel.headRelPrefix`,
  `PaperLib.Computability.SchaeferHolantKernel.workAgreePrefix`,
  `PaperLib.Computability.SchaeferHolantKernel.wAtHead1Prefix`,
  `PaperLib.Computability.SchaeferHolantKernel.wAtHead2Prefix`,
  `PaperLib.Computability.SchaeferHolantKernel.inEqPrefix`,
  `PaperLib.Computability.SchaeferHolantKernel.inZeroPrefix`,
  `PaperLib.Computability.SchaeferHolantKernel.inSuccState`: single-pass lockstep scan state
  for verifying Turing-machine transition edges.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.isAcceptCfgIdx_iff_prefix`: characterizes
  `IsAcceptCfgIdx M input s (cfgWordToFin M w hw)` by the prefix-scan outputs.
- `PaperLib.Computability.SchaeferHolantKernel.adj_wordDigraph_iff_prefix`: characterizes
  `(wordDigraph M input s).Adj (cfgWordToFin M w₁ hw₁) (cfgWordToFin M w₂ hw₂)` by the
  lockstep prefix-scan outputs.

## References

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. **4** (1970), 177–192, doi:10.1016/S0022-0000(70)80006-X.
- N. Immerman, *Nondeterministic space is closed under complementation*, SIAM J. Comput. **17**
  (1988), 935–938, doi:10.1137/0217058.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Unsigned Bit-List Comparison and Head-Marker Prefix Invariants -/

/-- One LSB-first comparison step updating whether the first bit-list strictly exceeds the second
on the scanned prefix. -/
@[expose] def bitGtStep (gt b₁ b₂ : Bool) : Bool :=
  if b₁ != b₂ then b₁ else gt

/-- Prefix scan computing whether `bitsVal (v.take m) < bitsVal (u.take m)` from LSB to MSB. -/
@[expose] def bitGtPrefix (u v : List Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => bitGtStep (bitGtPrefix u v m) (u.getD m false) (v.getD m false)

@[simp] lemma bitGtPrefix_zero (u v : List Bool) : bitGtPrefix u v 0 = false := rfl

@[simp] lemma bitGtPrefix_succ (u v : List Bool) (m : ℕ) :
    bitGtPrefix u v (m + 1) = bitGtStep (bitGtPrefix u v m) (u.getD m false) (v.getD m false) := rfl

private lemma bitsVal_take_succ (u : List Bool) (m : ℕ) :
    bitsVal (u.take (m + 1)) =
      bitsVal (u.take m) + (if u.getD m false then 2 ^ m else 0) := by
  induction u generalizing m with
  | nil => simp [bitsVal_nil]
  | cons b bs ih =>
    cases m with
    | zero =>
      cases b <;> simp [List.take, bitsVal_cons, bitsVal_nil, List.getD_eq_getElem?_getD]
    | succ m =>
      simp only [List.take_succ_cons, bitsVal_cons, List.getD_cons_succ, ih m]
      cases b <;> cases bs.getD m false <;> simp <;> ring

private lemma bitsVal_take_eq_of_le (u : List Bool) {m : ℕ} (hm : u.length ≤ m) :
    bitsVal (u.take m) = bitsVal u := by
  rw [List.take_of_length_le hm]

private lemma bitsVal_take_lt_pow (u : List Bool) (m : ℕ) :
    bitsVal (u.take m) < 2 ^ m := by
  have h1 : bitsVal (u.take m) < 2 ^ (u.take m).length := bitsVal_lt_two_pow_length (u.take m)
  have h2 : (u.take m).length ≤ m := List.length_take_le m u
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Exact characterization of `bitGtPrefix`: it is `true` iff `u.take m` strictly exceeds
`v.take m` as unsigned little-endian binary integers. -/
theorem bitGtPrefix_iff (u v : List Bool) (m : ℕ) :
    bitGtPrefix u v m = true ↔ bitsVal (v.take m) < bitsVal (u.take m) := by
  induction m with
  | zero => simp [bitGtPrefix, bitsVal_nil]
  | succ m ih =>
    rw [bitGtPrefix, bitGtStep, bitsVal_take_succ u m, bitsVal_take_succ v m]
    have hu := bitsVal_take_lt_pow u m
    have hv := bitsVal_take_lt_pow v m
    cases hb1 : u.getD m false <;> cases hb2 : v.getD m false
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih
    · change false = true ↔ bitsVal (v.take m) + 2 ^ m < bitsVal (u.take m) + 0
      simp only [Bool.false_eq_true, false_iff, not_lt]; omega
    · change true = true ↔ bitsVal (v.take m) + 0 < bitsVal (u.take m) + 2 ^ m
      simp only [true_iff]; omega
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_right]
      exact ih

/-- Unsigned comparison via `bitGtPrefix` on padded prefixes (`m ≥ max u.length v.length`). -/
theorem bitsVal_le_iff_bitGtPrefix_false (u v : List Bool) {m : ℕ}
    (hu : u.length ≤ m) (hv : v.length ≤ m) :
    bitsVal u ≤ bitsVal v ↔ bitGtPrefix u v m = false := by
  rw [← bitsVal_take_eq_of_le u hu, ← bitsVal_take_eq_of_le v hv]
  have hiff := bitGtPrefix_iff u v m
  cases h : bitGtPrefix u v m with
  | false =>
    rw [h] at hiff
    have hle : bitsVal (u.take m) ≤ bitsVal (v.take m) :=
      not_lt.mp (fun hlt ↦ Bool.false_ne_true (hiff.mpr hlt))
    simp [hle]
  | true =>
    rw [h] at hiff
    have hlt : bitsVal (v.take m) < bitsVal (u.take m) := hiff.mp rfl
    simp [Nat.not_le.mpr hlt]

/-- Length bound `(natToBits n).length ≤ 2 * s + 1` whenever `Nat.clog 2 (n + 2) ≤ s`. -/
lemma length_natToBits_le_of_clog {n s : ℕ} (hlog : Nat.clog 2 (n + 2) ≤ s) :
    (natToBits n).length ≤ 2 * s + 1 := by
  rw [length_natToBits]
  have h1 : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  omega

/-- Saturated increment on `Fin 3` (`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 2`). -/
@[expose] def satInc3 (c : Fin 3) : Fin 3 :=
  if c.val = 0 then 1 else 2

private lemma satInc3_val (c : Fin 3) :
    (satInc3 c).val = min 2 (c.val + 1) := by
  fin_cases c <;> rfl

/-- Saturated count (in `Fin 3`) of work-tape head markers in `w.take m`. -/
@[expose] def headCountPrefix {M : SpaceTM Bool} (w : List (CfgCell M)) : ℕ → Fin 3
  | 0 => 0
  | m + 1 =>
      match w[m]? with
      | some c => if c.head.isSome then satInc3 (headCountPrefix w m) else headCountPrefix w m
      | none => headCountPrefix w m

@[simp] lemma headCountPrefix_zero {M : SpaceTM Bool} (w : List (CfgCell M)) :
    headCountPrefix w 0 = 0 := rfl

lemma headCountPrefix_succ {M : SpaceTM Bool} (w : List (CfgCell M)) (m : ℕ) :
    headCountPrefix w (m + 1) =
      match w[m]? with
      | some c => if c.head.isSome then satInc3 (headCountPrefix w m) else headCountPrefix w m
      | none => headCountPrefix w m := rfl

/-- Latched control state from the last head marker encountered in `w.take m`. -/
@[expose] def headQPrefix {M : SpaceTM Bool} (w : List (CfgCell M)) : ℕ → Option M.Q
  | 0 => none
  | m + 1 =>
      match w[m]? with
      | some c => match c.head with | some q => some q | none => headQPrefix w m
      | none => headQPrefix w m

@[simp] lemma headQPrefix_zero {M : SpaceTM Bool} (w : List (CfgCell M)) :
    headQPrefix w 0 = none := rfl

lemma headQPrefix_succ {M : SpaceTM Bool} (w : List (CfgCell M)) (m : ℕ) :
    headQPrefix w (m + 1) =
      match w[m]? with
      | some c => match c.head with | some q => some q | none => headQPrefix w m
      | none => headQPrefix w m := rfl

private def headCountNat {M : SpaceTM Bool} (w : List (CfgCell M)) (m : ℕ) : ℕ :=
  ((w.take m).filter fun c ↦ c.head.isSome).length

private lemma headCountNat_succ {M : SpaceTM Bool} (w : List (CfgCell M)) {m : ℕ}
    (hm : m < w.length) :
    headCountNat w (m + 1) =
      headCountNat w m + (if (w[m]'hm).head.isSome then 1 else 0) := by
  simp only [headCountNat, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

private lemma headCountPrefix_val {M : SpaceTM Bool} (w : List (CfgCell M)) {m : ℕ}
    (hm : m ≤ w.length) :
    (headCountPrefix w m).val = min 2 (headCountNat w m) := by
  induction m with
  | zero => simp [headCountPrefix, headCountNat]
  | succ m ih =>
    have hlt : m < w.length := by omega
    rw [headCountPrefix, List.getElem?_eq_getElem hlt, headCountNat_succ w hlt]
    dsimp only
    split_ifs with hs
    · rw [satInc3_val, ih (by omega)]; omega
    · rw [ih (by omega)]; simp

private lemma headCountNat_eq_one_iff {M : SpaceTM Bool} (w : List (CfgCell M)) {L : ℕ}
    (hw : w.length = L) :
    headCountNat w L = 1 ↔ ∃! j : Fin L, (w[j.val]'(by rw [hw]; exact j.isLt)).head.isSome := by
  have hcount : headCountNat w L =
      ((List.finRange L).filter fun j : Fin L ↦
        (w[j.val]'(by rw [hw]; exact j.isLt)).head.isSome).length := by
    rw [headCountNat, List.take_of_length_le (by omega)]
    have hmap : w = (List.finRange L).map fun j : Fin L ↦ w[j.val]'(by rw [hw]; exact j.isLt) := by
      apply List.ext_getElem (by simp [hw])
      intro i hi₁ hi₂; simp
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map]; rfl
  rw [hcount]
  set p : Fin L → Bool := fun j ↦ (w[j.val]'(by rw [hw]; exact j.isLt)).head.isSome
  set xs := (List.finRange L).filter p
  have hnd : xs.Nodup := (List.nodup_finRange L).filter p
  constructor
  · intro hlen
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
    have hmem : j ∈ xs := by rw [hj]; simp
    have hpj : p j = true := (List.mem_filter.mp hmem).2
    refine ⟨j, hpj, fun k hk ↦ ?_⟩
    have hkmem : k ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange k, hk⟩
    rw [hj, List.mem_singleton] at hkmem; exact hkmem
  · rintro ⟨j, hj, huniq⟩
    have hxs : xs = [j] := by
      cases hxs_eq : xs with
      | nil =>
        have : j ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
        rw [hxs_eq] at this; cases this
      | cons a tl =>
        have ha_mem : a ∈ xs := by rw [hxs_eq]; simp
        have ha : a = j := huniq a (List.mem_filter.mp ha_mem).2
        subst ha
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hb_mem : b ∈ xs := by rw [hxs_eq]; simp
          have hb : b = a := huniq b (List.mem_filter.mp hb_mem).2
          subst hb
          rw [hxs_eq, List.nodup_cons] at hnd
          exact absurd (by simp) hnd.1
    rw [hxs]; rfl

private lemma headCountPrefix_eq_one_iff {M : SpaceTM Bool} (w : List (CfgCell M)) {L : ℕ}
    (hw : w.length = L) :
    headCountPrefix w L = 1 ↔ ∃! j : Fin L, (w[j.val]'(by rw [hw]; exact j.isLt)).head.isSome := by
  rw [← headCountNat_eq_one_iff w hw, Fin.ext_iff, headCountPrefix_val w (by omega)]
  change min 2 (headCountNat w L) = 1 ↔ headCountNat w L = 1
  omega

private lemma headQPrefix_eq_some_of_unique {M : SpaceTM Bool} (w : List (CfgCell M)) {L : ℕ}
    (hw : w.length = L) {j₀ : Fin L} {q : M.Q}
    (hj₀ : (w[j₀.val]'(by rw [hw]; exact j₀.isLt)).head = some q)
    (huniq : ∀ j : Fin L, (w[j.val]'(by rw [hw]; exact j.isLt)).head.isSome → j = j₀) :
    ∀ m ≤ L, headQPrefix w m = if j₀.val < m then some q else none := by
  intro m hm
  induction m with
  | zero => simp [headQPrefix]
  | succ m ih =>
    have hlt : m < w.length := by omega
    rw [headQPrefix, List.getElem?_eq_getElem hlt]
    dsimp only
    by_cases hjm : m = j₀.val
    · have hj_eq : (w[m]'hlt).head = some q := by
        simpa [hjm] using hj₀
      rw [hj_eq, ite_eq_left (by omega)]
    · have hnone : (w[m]'hlt).head = none := by
        cases hopt : (w[m]'hlt).head with
        | none => rfl
        | some q' =>
          have heq : (⟨m, by omega⟩ : Fin L) = j₀ := huniq ⟨m, by omega⟩ (by rw [hopt]; rfl)
          exact absurd (congrArg Fin.val heq) hjm
      rw [hnone, ih (by omega)]
      have hiff : j₀.val < m ↔ j₀.val < m + 1 := by omega
      simp [hiff]

/-- Exact algebraic characterization of `IsAcceptCfgIdx` via the single-pass prefix scans. -/
theorem isAcceptCfgIdx_iff_prefix {M : SpaceTM Bool} {input : List Bool} {s : ℕ}
    (w : List (CfgCell M)) (hw : w.length = 2 * s + 1)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) :
    IsAcceptCfgIdx M input s (cfgWordToFin M w hw) ↔
      bitGtPrefix (w.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false ∧
      headCountPrefix w (2 * s + 1) = 1 ∧
      ∃ q ∈ M.accept, headQPrefix w (2 * s + 1) = some q := by
  rw [isAcceptCfgIdx_iff, cfgNatToWord_cfgWordToFin M w hw]
  have hle_iff : bitsVal (w.map CfgCell.inBit) ≤ input.length ↔
      bitGtPrefix (w.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false := by
    have h1 := bitsVal_le_iff_bitGtPrefix_false (w.map CfgCell.inBit) (natToBits input.length)
      (by simp [hw]) (length_natToBits_le_of_clog hlog)
    rwa [bitsVal_natToBits] at h1
  constructor
  · rintro ⟨hv, hacc⟩
    rcases cfgDecode_head_spec M input s w hv with ⟨j₀, _, hhd⟩
    refine ⟨hle_iff.mp hv.inPos_le, (headCountPrefix_eq_one_iff w hw).mpr hv.unique_head,
      (cfgDecode M input s w hv).cfg.q, hacc, ?_⟩
    have hq := headQPrefix_eq_some_of_unique w hw hhd
      (fun j hj ↦ hv.unique_head.unique hj (by rw [hhd]; rfl)) (2 * s + 1) le_rfl
    simpa [j₀.isLt] using hq
  · rintro ⟨hgt, hcnt, q, hqacc, hqeq⟩
    have hv : IsSpaceCfgWord M input s w :=
      ⟨hw, hle_iff.mpr hgt, (headCountPrefix_eq_one_iff w hw).mp hcnt⟩
    refine ⟨hv, ?_⟩
    rcases cfgDecode_head_spec M input s w hv with ⟨j₀, _, hhd⟩
    have hq := headQPrefix_eq_some_of_unique w hw hhd
      (fun j hj ↦ hv.unique_head.unique hj (by rw [hhd]; rfl)) (2 * s + 1) le_rfl
    simp only [j₀.isLt, ↓reduceIte] at hq
    rw [hq] at hqeq
    cases hqeq
    exact hqacc

/-! ### Section 2: Lockstep Prefix Invariants for Configuration Transitions -/

/-- Finite automaton step tracking work-head displacement `j₂ - j₁ ∈ {-1, 0, +1}`:
`0`: neither head seen; `1`: saw `h1` at previous cell; `2`: saw `h2` at previous cell;
`3`: matched `stay`; `4`: matched `right`; `5`: matched `left`; `6`: invalid. -/
@[expose] def headRelStep (code : Fin 7) (h1 h2 : Bool) : Fin 7 :=
  match code.val, h1, h2 with
  | 0, false, false => 0
  | 0, true,  true  => 3
  | 0, true,  false => 1
  | 0, false, true  => 2
  | 1, false, true  => 4
  | 2, true,  false => 5
  | 3, false, false => 3
  | 4, false, false => 4
  | 5, false, false => 5
  | _, _,     _     => 6

/-- Prefix scan computing the head-displacement automaton code on indices `< m`. -/
@[expose] def headRelPrefix {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) : ℕ → Fin 7
  | 0 => 0
  | m + 1 =>
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => headRelStep (headRelPrefix w₁ w₂ m) c₁.head.isSome c₂.head.isSome
      | _, _ => headRelPrefix w₁ w₂ m

@[simp] lemma headRelPrefix_zero {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) :
    headRelPrefix w₁ w₂ 0 = 0 := rfl

lemma headRelPrefix_succ {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) (m : ℕ) :
    headRelPrefix w₁ w₂ (m + 1) =
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => headRelStep (headRelPrefix w₁ w₂ m) c₁.head.isSome c₂.head.isSome
      | _, _ => headRelPrefix w₁ w₂ m := rfl

/-- Prefix scan checking `c₁.work = c₂.work` at every index `< m` not holding `w₁`'s head. -/
@[expose] def workAgreePrefix {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ =>
          workAgreePrefix w₁ w₂ m && (c₁.head.isSome || decide (c₁.work = c₂.work))
      | _, _ => workAgreePrefix w₁ w₂ m

@[simp] lemma workAgreePrefix_zero {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) :
    workAgreePrefix w₁ w₂ 0 = true := rfl

lemma workAgreePrefix_succ {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) (m : ℕ) :
    workAgreePrefix w₁ w₂ (m + 1) =
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ =>
          workAgreePrefix w₁ w₂ m && (c₁.head.isSome || decide (c₁.work = c₂.work))
      | _, _ => workAgreePrefix w₁ w₂ m := rfl

/-- Prefix scan latching `w₁[j₁].work` at `w₁`'s head position `j₁ < m`. -/
@[expose] def wAtHead1Prefix {M : SpaceTM Bool} (w₁ : List (CfgCell M)) : ℕ → Option M.W
  | 0 => none
  | m + 1 =>
      match w₁[m]? with
      | some c₁ => if c₁.head.isSome then c₁.work else wAtHead1Prefix w₁ m
      | none => wAtHead1Prefix w₁ m

@[simp] lemma wAtHead1Prefix_zero {M : SpaceTM Bool} (w₁ : List (CfgCell M)) :
    wAtHead1Prefix w₁ 0 = none := rfl

lemma wAtHead1Prefix_succ {M : SpaceTM Bool} (w₁ : List (CfgCell M)) (m : ℕ) :
    wAtHead1Prefix w₁ (m + 1) =
      match w₁[m]? with
      | some c₁ => if c₁.head.isSome then c₁.work else wAtHead1Prefix w₁ m
      | none => wAtHead1Prefix w₁ m := rfl

/-- Prefix scan latching `w₂[j₁].work` at `w₁`'s head position `j₁ < m`. -/
@[expose] def wAtHead2Prefix {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) : ℕ → Option M.W
  | 0 => none
  | m + 1 =>
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => if c₁.head.isSome then c₂.work else wAtHead2Prefix w₁ w₂ m
      | _, _ => wAtHead2Prefix w₁ w₂ m

@[simp] lemma wAtHead2Prefix_zero {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) :
    wAtHead2Prefix w₁ w₂ 0 = none := rfl

lemma wAtHead2Prefix_succ {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) (m : ℕ) :
    wAtHead2Prefix w₁ w₂ (m + 1) =
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => if c₁.head.isSome then c₂.work else wAtHead2Prefix w₁ w₂ m
      | _, _ => wAtHead2Prefix w₁ w₂ m := rfl

/-- Prefix scan checking bit-by-bit equality of `inBit` on indices `< m`. -/
@[expose] def inEqPrefix {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => inEqPrefix w₁ w₂ m && (c₁.inBit == c₂.inBit)
      | _, _ => inEqPrefix w₁ w₂ m

@[simp] lemma inEqPrefix_zero {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) :
    inEqPrefix w₁ w₂ 0 = true := rfl

lemma inEqPrefix_succ {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) (m : ℕ) :
    inEqPrefix w₁ w₂ (m + 1) =
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ => inEqPrefix w₁ w₂ m && (c₁.inBit == c₂.inBit)
      | _, _ => inEqPrefix w₁ w₂ m := rfl

/-- Prefix scan checking all `inBit`s are `false` on indices `< m`. -/
@[expose] def inZeroPrefix {M : SpaceTM Bool} (w : List (CfgCell M)) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      match w[m]? with
      | some c => inZeroPrefix w m && !c.inBit
      | none => inZeroPrefix w m

@[simp] lemma inZeroPrefix_zero {M : SpaceTM Bool} (w : List (CfgCell M)) :
    inZeroPrefix w 0 = true := rfl

lemma inZeroPrefix_succ {M : SpaceTM Bool} (w : List (CfgCell M)) (m : ℕ) :
    inZeroPrefix w (m + 1) =
      match w[m]? with
      | some c => inZeroPrefix w m && !c.inBit
      | none => inZeroPrefix w m := rfl

/-- Ripple-carry `(ok, carry)` state checking `inPos₂ = inPos₁ + 1` on indices `< m`. -/
@[expose] def inSuccState {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) : ℕ → Bool × Bool
  | 0 => (true, true)
  | m + 1 =>
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ =>
          let st := inSuccState w₁ w₂ m
          (st.1 && (c₂.inBit == xor c₁.inBit st.2), c₁.inBit && st.2)
      | _, _ => inSuccState w₁ w₂ m

@[simp] lemma inSuccState_zero {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) :
    inSuccState w₁ w₂ 0 = (true, true) := rfl

lemma inSuccState_succ {M : SpaceTM Bool} (w₁ w₂ : List (CfgCell M)) (m : ℕ) :
    inSuccState w₁ w₂ (m + 1) =
      match w₁[m]?, w₂[m]? with
      | some c₁, some c₂ =>
          let st := inSuccState w₁ w₂ m
          (st.1 && (c₂.inBit == xor c₁.inBit st.2), c₁.inBit && st.2)
      | _, _ => inSuccState w₁ w₂ m := rfl

private def headRelSpec (j₁ j₂ m : ℕ) : Fin 7 :=
  if j₁ < m ∧ j₂ < m then
    if j₁ = j₂ then 3
    else if j₂ = j₁ + 1 then 4
    else if j₁ = j₂ + 1 then 5
    else 6
  else if j₁ < m then
    if m = j₁ + 1 then 1 else 6
  else if j₂ < m then
    if m = j₂ + 1 then 2 else 6
  else 0

private lemma headRelStep_spec (j₁ j₂ m : ℕ) :
    headRelStep (headRelSpec j₁ j₂ m) (decide (m = j₁)) (decide (m = j₂)) =
      headRelSpec j₁ j₂ (m + 1) := by
  dsimp only [headRelSpec]
  by_cases h1 : m = j₁ <;> by_cases h2 : m = j₂
  · rw [decide_eq_true h1, decide_eq_true h2]; split_ifs <;> first | rfl | omega
  · rw [decide_eq_true h1, decide_eq_false h2]; split_ifs <;> first | rfl | omega
  · rw [decide_eq_false h1, decide_eq_true h2]; split_ifs <;> first | rfl | omega
  · rw [decide_eq_false h1, decide_eq_false h2]; split_ifs <;> first | rfl | omega

private lemma headRelPrefix_eq_spec {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L)
    {j₁ j₂ : Fin L}
    (hu₁ : ∀ j : Fin L, (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔ j = j₁)
    (hu₂ : ∀ j : Fin L, (w₂[j.val]'(by rw [hw₂]; exact j.isLt)).head.isSome ↔ j = j₂) :
    ∀ m ≤ L, headRelPrefix w₁ w₂ m = headRelSpec j₁.val j₂.val m := by
  intro m hm
  induction m with
  | zero => simp [headRelPrefix, headRelSpec]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    have hlt₂ : m < w₂.length := by omega
    rw [headRelPrefix, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂]
    dsimp only
    have hb₁ : (w₁[m]'hlt₁).head.isSome = decide (m = j₁.val) := by
      apply Bool.eq_iff_iff.mpr
      simpa [Fin.ext_iff] using hu₁ ⟨m, by omega⟩
    have hb₂ : (w₂[m]'hlt₂).head.isSome = decide (m = j₂.val) := by
      apply Bool.eq_iff_iff.mpr
      simpa [Fin.ext_iff] using hu₂ ⟨m, by omega⟩
    rw [hb₁, hb₂, ih (by omega)]
    exact headRelStep_spec j₁.val j₂.val m

private lemma headRel_decode_iff {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L)
    {j₁ j₂ : Fin L}
    (hu₁ : ∀ j : Fin L, (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔ j = j₁)
    (hu₂ : ∀ j : Fin L, (w₂[j.val]'(by rw [hw₂]; exact j.isLt)).head.isSome ↔ j = j₂)
    (dW : HeadMove) :
    (headRelPrefix w₁ w₂ L = match dW with | .stay => 3 | .right => 4 | .left => 5) ↔
      (j₂.val : ℤ) = (j₁.val : ℤ) + dW.toInt := by
  rw [headRelPrefix_eq_spec w₁ w₂ hw₁ hw₂ hu₁ hu₂ L le_rfl]
  dsimp only [headRelSpec]
  simp only [j₁.isLt, j₂.isLt, and_self, ↓reduceIte]
  cases dW with
  | stay =>
    simp only [HeadMove.toInt_stay, add_zero]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  | right =>
    simp only [HeadMove.toInt_right]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  | left =>
    simp only [HeadMove.toInt_left]
    split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma workAgreePrefix_iff {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) :
    ∀ m (hm : m ≤ L),
      workAgreePrefix w₁ w₂ m = true ↔
        ∀ j : ℕ, (hj : j < m) →
          ¬ (w₁[j]'(by omega)).head.isSome →
          (w₁[j]'(by omega)).work = (w₂[j]'(by omega)).work := by
  intro m hm
  induction m with
  | zero => simp [workAgreePrefix]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    have hlt₂ : m < w₂.length := by omega
    rw [workAgreePrefix, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂]
    dsimp only
    rw [Bool.and_eq_true, ih (by omega), Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hcur⟩ j hj hnh
      by_cases hjm : j = m
      · subst hjm; rcases hcur with hs | heq
        · exact absurd hs hnh
        · exact heq
      · exact hprev j (by omega) hnh
    · intro hall
      refine ⟨fun j hj hnh ↦ hall j (by omega) hnh, ?_⟩
      by_cases hs : (w₁[m]'hlt₁).head.isSome
      · exact Or.inl hs
      · exact Or.inr (hall m (Nat.lt_succ_self m) hs)

private lemma wAtHead1Prefix_eq {M : SpaceTM Bool} {L : ℕ}
    (w₁ : List (CfgCell M)) (hw₁ : w₁.length = L) {j₁ : Fin L}
    (hu₁ : ∀ j : Fin L, (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔ j = j₁) :
    ∀ m ≤ L, wAtHead1Prefix w₁ m =
      if j₁.val < m then (w₁[j₁.val]'(by rw [hw₁]; exact j₁.isLt)).work else none := by
  intro m hm
  induction m with
  | zero => simp [wAtHead1Prefix]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    rw [wAtHead1Prefix, List.getElem?_eq_getElem hlt₁]
    dsimp only
    by_cases hjm : m = j₁.val
    · have hs : (w₁[m]'hlt₁).head.isSome = true := (hu₁ ⟨m, by omega⟩).mpr (Fin.ext hjm)
      simp only [hs, ↓reduceIte, show j₁.val < m + 1 by omega]
      congr 1; simp [hjm]
    · have hs : (w₁[m]'hlt₁).head.isSome = false := by
        cases h : (w₁[m]'hlt₁).head.isSome with
        | false => rfl
        | true =>
          have := (hu₁ ⟨m, by omega⟩).mp h
          exact absurd (congrArg Fin.val this) hjm
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      have hiff : j₁.val < m ↔ j₁.val < m + 1 := by omega
      simp [hiff]

private lemma wAtHead2Prefix_eq {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) {j₁ : Fin L}
    (hu₁ : ∀ j : Fin L, (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔ j = j₁) :
    ∀ m ≤ L, wAtHead2Prefix w₁ w₂ m =
      if j₁.val < m then (w₂[j₁.val]'(by rw [hw₂]; exact j₁.isLt)).work else none := by
  intro m hm
  induction m with
  | zero => simp [wAtHead2Prefix]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    have hlt₂ : m < w₂.length := by omega
    rw [wAtHead2Prefix, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂]
    dsimp only
    by_cases hjm : m = j₁.val
    · have hs : (w₁[m]'hlt₁).head.isSome = true := (hu₁ ⟨m, by omega⟩).mpr (Fin.ext hjm)
      simp only [hs, ↓reduceIte, show j₁.val < m + 1 by omega]
      congr 1; simp [hjm]
    · have hs : (w₁[m]'hlt₁).head.isSome = false := by
        cases h : (w₁[m]'hlt₁).head.isSome with
        | false => rfl
        | true =>
          have := (hu₁ ⟨m, by omega⟩).mp h
          exact absurd (congrArg Fin.val this) hjm
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      have hiff : j₁.val < m ↔ j₁.val < m + 1 := by omega
      simp [hiff]

private lemma inEqPrefix_iff {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) :
    ∀ m ≤ L,
      inEqPrefix w₁ w₂ m = true ↔
        bitsVal ((w₁.map CfgCell.inBit).take m) = bitsVal ((w₂.map CfgCell.inBit).take m) := by
  intro m hm
  induction m with
  | zero => simp [inEqPrefix, bitsVal_nil]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    have hlt₂ : m < w₂.length := by omega
    rw [inEqPrefix, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂]
    dsimp only
    rw [Bool.and_eq_true, ih (by omega), beq_iff_eq,
      bitsVal_take_succ (w₁.map CfgCell.inBit) m, bitsVal_take_succ (w₂.map CfgCell.inBit) m]
    have hg₁ : (w₁.map CfgCell.inBit).getD m false = (w₁[m]'hlt₁).inBit := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt₁]; rfl
    have hg₂ : (w₂.map CfgCell.inBit).getD m false = (w₂[m]'hlt₂).inBit := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt₂]; rfl
    rw [hg₁, hg₂]
    have hlt1 := bitsVal_take_lt_pow (w₁.map CfgCell.inBit) m
    have hlt2 := bitsVal_take_lt_pow (w₂.map CfgCell.inBit) m
    cases (w₁[m]'hlt₁).inBit <;> cases (w₂[m]'hlt₂).inBit <;> simp <;> omega

private lemma inZeroPrefix_iff {M : SpaceTM Bool} {L : ℕ}
    (w : List (CfgCell M)) (hw : w.length = L) :
    ∀ m ≤ L, inZeroPrefix w m = true ↔ bitsVal ((w.map CfgCell.inBit).take m) = 0 := by
  intro m hm
  induction m with
  | zero => simp [inZeroPrefix, bitsVal_nil]
  | succ m ih =>
    have hlt : m < w.length := by omega
    rw [inZeroPrefix, List.getElem?_eq_getElem hlt]
    dsimp only
    rw [Bool.and_eq_true, ih (by omega), Bool.not_eq_true',
      bitsVal_take_succ (w.map CfgCell.inBit) m]
    have hg : (w.map CfgCell.inBit).getD m false = (w[m]'hlt).inBit := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    rw [hg]
    have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
    cases (w[m]'hlt).inBit with
    | false => simp
    | true =>
      simp only [Bool.true_eq_false, and_false, ↓reduceIte, false_iff]
      omega

private lemma inSuccStep_arith {x y p : ℕ} {c b₁ b₂ : Bool} (hx : x < p) (hy : y < p)
    (hc : c = true ↔ x + 1 = p) :
    ((x + 1 = y + if c then p else 0) ∧ b₂ = xor b₁ c ↔
      (x + if b₁ then p else 0) + 1 =
        (y + if b₂ then p else 0) + if (b₁ && c) then p + p else 0) ∧
    ((b₁ && c) = true ↔ (x + if b₁ then p else 0) + 1 = p + p) := by
  cases c <;> cases b₁ <;> cases b₂ <;> simp at hc ⊢ <;> omega

private lemma inSuccState_iff {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) :
    ∀ m ≤ L,
      ((inSuccState w₁ w₂ m).1 = true ↔
        bitsVal ((w₁.map CfgCell.inBit).take m) + 1 =
          bitsVal ((w₂.map CfgCell.inBit).take m) +
            if (inSuccState w₁ w₂ m).2 then 2 ^ m else 0) ∧
      ((inSuccState w₁ w₂ m).2 = true ↔
        bitsVal ((w₁.map CfgCell.inBit).take m) + 1 = 2 ^ m) := by
  intro m hm
  induction m with
  | zero => simp [inSuccState, bitsVal_nil]
  | succ m ih =>
    have hlt₁ : m < w₁.length := by omega
    have hlt₂ : m < w₂.length := by omega
    rcases ih (by omega) with ⟨ih1, ih2⟩
    rw [inSuccState, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂]
    dsimp only
    rw [bitsVal_take_succ (w₁.map CfgCell.inBit) m, bitsVal_take_succ (w₂.map CfgCell.inBit) m]
    have hg₁ : (w₁.map CfgCell.inBit).getD m false = (w₁[m]'hlt₁).inBit := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt₁]; rfl
    have hg₂ : (w₂.map CfgCell.inBit).getD m false = (w₂[m]'hlt₂).inBit := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt₂]; rfl
    rw [hg₁, hg₂]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow]
    have har := inSuccStep_arith (b₁ := (w₁[m]'hlt₁).inBit) (b₂ := (w₂[m]'hlt₂).inBit)
      (bitsVal_take_lt_pow (w₁.map CfgCell.inBit) m)
      (bitsVal_take_lt_pow (w₂.map CfgCell.inBit) m) ih2
    exact ⟨by rw [Bool.and_eq_true, ih1, beq_iff_eq]; exact har.1, har.2⟩

private lemma inSucc_exact_iff {M : SpaceTM Bool} {L : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) :
    ((inSuccState w₁ w₂ L).1 && !(inSuccState w₁ w₂ L).2) = true ↔
      bitsVal (w₁.map CfgCell.inBit) + 1 = bitsVal (w₂.map CfgCell.inBit) := by
  rcases inSuccState_iff w₁ w₂ hw₁ hw₂ L le_rfl with ⟨h1, h2⟩
  rw [bitsVal_take_eq_of_le _ (by simp [hw₁]), bitsVal_take_eq_of_le _ (by simp [hw₂])] at h1
  rw [bitsVal_take_eq_of_le _ (by simp [hw₁])] at h2
  have hlt2 : bitsVal (w₂.map CfgCell.inBit) < 2 ^ L := by
    have := bitsVal_lt_two_pow_length (w₂.map CfgCell.inBit); simpa [hw₂] using this
  rw [Bool.and_eq_true, Bool.not_eq_true', h1]
  cases hc : (inSuccState w₁ w₂ L).2 with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false, and_false, false_iff]
    have heq := h2.mp hc
    omega

/-- Exact algebraic characterization of edges in `wordDigraph M input s` via single-pass
prefix scans of `w₁` and `w₂`. -/
theorem adj_wordDigraph_iff_prefix {M : SpaceTM Bool} {input : List Bool} {s : ℕ}
    (w₁ w₂ : List (CfgCell M)) (hw₁ : w₁.length = 2 * s + 1) (hw₂ : w₂.length = 2 * s + 1)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) :
    (wordDigraph M input s).Adj (cfgWordToFin M w₁ hw₁) (cfgWordToFin M w₂ hw₂) ↔
      bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false ∧
      bitGtPrefix (w₂.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false ∧
      headCountPrefix w₁ (2 * s + 1) = 1 ∧ headCountPrefix w₂ (2 * s + 1) = 1 ∧
      workAgreePrefix w₁ w₂ (2 * s + 1) = true ∧
      ∃ q₁ q₂ : M.Q, headQPrefix w₁ (2 * s + 1) = some q₁ ∧
        headQPrefix w₂ (2 * s + 1) = some q₂ ∧ q₁ ∉ M.accept ∧ q₁ ∉ M.reject ∧
        ∃ dIn dW : HeadMove,
          M.trans q₁ (input[bitsVal (w₁.map CfgCell.inBit)]?)
            (wAtHead1Prefix w₁ (2 * s + 1)) q₂ (wAtHead2Prefix w₁ w₂ (2 * s + 1)) dIn dW ∧
          headRelPrefix w₁ w₂ (2 * s + 1) =
            (match dW with | .stay => 3 | .right => 4 | .left => 5) ∧
          (match dIn with
           | .stay => inEqPrefix w₁ w₂ (2 * s + 1) = true
           | .left =>
               (inZeroPrefix w₁ (2 * s + 1) && inZeroPrefix w₂ (2 * s + 1)) = true ∨
               ((inSuccState w₂ w₁ (2 * s + 1)).1 && !(inSuccState w₂ w₁ (2 * s + 1)).2) = true
           | .right =>
               ((input[bitsVal (w₁.map CfgCell.inBit)]?).isNone &&
                 inEqPrefix w₁ w₂ (2 * s + 1)) = true ∨
               ((input[bitsVal (w₁.map CfgCell.inBit)]?).isSome &&
                 (inSuccState w₁ w₂ (2 * s + 1)).1 &&
                 !(inSuccState w₁ w₂ (2 * s + 1)).2) = true) := by
  rw [wordDigraph_adj, cfgNatToWord_cfgWordToFin M w₁ hw₁, cfgNatToWord_cfgWordToFin M w₂ hw₂]
  have hle₁ : bitsVal (w₁.map CfgCell.inBit) ≤ input.length ↔
      bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false := by
    have h := bitsVal_le_iff_bitGtPrefix_false (w₁.map CfgCell.inBit) (natToBits input.length)
      (by simp [hw₁]) (length_natToBits_le_of_clog hlog)
    rwa [bitsVal_natToBits] at h
  have hle₂ : bitsVal (w₂.map CfgCell.inBit) ≤ input.length ↔
      bitGtPrefix (w₂.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) = false := by
    have h := bitsVal_le_iff_bitGtPrefix_false (w₂.map CfgCell.inBit) (natToBits input.length)
      (by simp [hw₂]) (length_natToBits_le_of_clog hlog)
    rwa [bitsVal_natToBits] at h
  have hinEq_iff : inEqPrefix w₁ w₂ (2 * s + 1) = true ↔
      bitsVal (w₁.map CfgCell.inBit) = bitsVal (w₂.map CfgCell.inBit) := by
    have h := inEqPrefix_iff w₁ w₂ hw₁ hw₂ (2 * s + 1) le_rfl
    rwa [bitsVal_take_eq_of_le _ (by simp [hw₁]), bitsVal_take_eq_of_le _ (by simp [hw₂])] at h
  have hzero₁_iff : inZeroPrefix w₁ (2 * s + 1) = true ↔ bitsVal (w₁.map CfgCell.inBit) = 0 := by
    have h := inZeroPrefix_iff w₁ hw₁ (2 * s + 1) le_rfl
    rwa [bitsVal_take_eq_of_le _ (by simp [hw₁])] at h
  have hzero₂_iff : inZeroPrefix w₂ (2 * s + 1) = true ↔ bitsVal (w₂.map CfgCell.inBit) = 0 := by
    have h := inZeroPrefix_iff w₂ hw₂ (2 * s + 1) le_rfl
    rwa [bitsVal_take_eq_of_le _ (by simp [hw₂])] at h
  have hsucc_iff := inSucc_exact_iff w₁ w₂ hw₁ hw₂
  have hpred_iff := inSucc_exact_iff w₂ w₁ hw₂ hw₁
  have hmove_iff : ∀ (hin₁ : bitsVal (w₁.map CfgCell.inBit) ≤ input.length) (dIn : HeadMove),
      bitsVal (w₂.map CfgCell.inBit) = dIn.moveNat (bitsVal (w₁.map CfgCell.inBit)) input.length ↔
      (match dIn with
       | .stay => inEqPrefix w₁ w₂ (2 * s + 1) = true
       | .left =>
           (inZeroPrefix w₁ (2 * s + 1) && inZeroPrefix w₂ (2 * s + 1)) = true ∨
           ((inSuccState w₂ w₁ (2 * s + 1)).1 && !(inSuccState w₂ w₁ (2 * s + 1)).2) = true
       | .right =>
           ((input[bitsVal (w₁.map CfgCell.inBit)]?).isNone &&
             inEqPrefix w₁ w₂ (2 * s + 1)) = true ∨
           ((input[bitsVal (w₁.map CfgCell.inBit)]?).isSome &&
             (inSuccState w₁ w₂ (2 * s + 1)).1 &&
             !(inSuccState w₁ w₂ (2 * s + 1)).2) = true) := by
    intro hin₁ dIn
    cases dIn with
    | stay => simp [HeadMove.moveNat_stay, hinEq_iff, eq_comm]
    | left =>
      rw [HeadMove.moveNat_left, Bool.and_eq_true, hzero₁_iff, hzero₂_iff, hpred_iff]
      omega
    | right =>
      simp only [HeadMove.moveNat_right, Bool.and_eq_true, hinEq_iff]
      have hnone_iff : (input[bitsVal (w₁.map CfgCell.inBit)]?).isNone = true ↔
          bitsVal (w₁.map CfgCell.inBit) = input.length := by
        cases hopt : input[bitsVal (w₁.map CfgCell.inBit)]? with
        | none =>
          have hge := List.getElem?_eq_none_iff.mp hopt
          simp; omega
        | some _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hopt).1
          simp; omega
      have hsome_iff : (input[bitsVal (w₁.map CfgCell.inBit)]?).isSome = true ↔
          bitsVal (w₁.map CfgCell.inBit) < input.length := by
        cases hopt : input[bitsVal (w₁.map CfgCell.inBit)]? with
        | none =>
          have hge := List.getElem?_eq_none_iff.mp hopt
          simp; omega
        | some _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hopt).1
          simp [hlt]
      have hsc : ((input[bitsVal (w₁.map CfgCell.inBit)]?).isSome = true ∧
          (inSuccState w₁ w₂ (2 * s + 1)).1 = true) ∧
          (!(inSuccState w₁ w₂ (2 * s + 1)).2) = true ↔
          bitsVal (w₁.map CfgCell.inBit) < input.length ∧
          bitsVal (w₁.map CfgCell.inBit) + 1 = bitsVal (w₂.map CfgCell.inBit) := by
        rw [and_assoc, ← Bool.and_eq_true, hsucc_iff, hsome_iff]
      rw [hnone_iff, hsc]
      omega
  constructor
  · rintro ⟨hv₁, hv₂, hstep⟩
    rw [SpaceTM.stepWithinSpace_iff, SpaceTM.step_iff] at hstep
    rcases hstep with ⟨_, _, hna, hnr, w', dIn, dW, htr, hin_eq, hwp_eq, hwk_eq⟩
    rcases cfgDecode_head_spec M input s w₁ hv₁ with ⟨j₁, hwp₁, hhd₁⟩
    rcases cfgDecode_head_spec M input s w₂ hv₂ with ⟨j₂, hwp₂, hhd₂⟩
    have hu₁ : ∀ j : Fin (2 * s + 1), (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔
      j = j₁ :=
      fun j ↦ ⟨fun h ↦ hv₁.unique_head.unique h (by rw [hhd₁]; rfl),
        fun h ↦ by subst h; rw [hhd₁]; rfl⟩
    have hu₂ : ∀ j : Fin (2 * s + 1), (w₂[j.val]'(by rw [hw₂]; exact j.isLt)).head.isSome ↔
      j = j₂ :=
      fun j ↦ ⟨fun h ↦ hv₂.unique_head.unique h (by rw [hhd₂]; rfl),
        fun h ↦ by subst h; rw [hhd₂]; rfl⟩
    have hq₁ : headQPrefix w₁ (2 * s + 1) = some (cfgDecode M input s w₁ hv₁).cfg.q := by
      simpa [j₁.isLt] using
        headQPrefix_eq_some_of_unique w₁ hw₁ hhd₁ (fun j hj ↦ (hu₁ j).mp hj) (2 * s + 1) le_rfl
    have hq₂ : headQPrefix w₂ (2 * s + 1) = some (cfgDecode M input s w₂ hv₂).cfg.q := by
      simpa [j₂.isLt] using
        headQPrefix_eq_some_of_unique w₂ hw₂ hhd₂ (fun j hj ↦ (hu₂ j).mp hj) (2 * s + 1) le_rfl
    have hw1_hd : wAtHead1Prefix w₁ (2 * s + 1) =
        (cfgDecode M input s w₁ hv₁).cfg.work (cfgDecode M input s w₁ hv₁).cfg.workPos := by
      rw [wAtHead1Prefix_eq w₁ hw₁ hu₁ (2 * s + 1) le_rfl, ite_eq_left j₁.isLt, hwp₁,
        cfgDecode_work_at M input s w₁ hv₁ j₁]
    have hw2_hd : wAtHead2Prefix w₁ w₂ (2 * s + 1) = w' := by
      rw [wAtHead2Prefix_eq w₁ w₂ hw₁ hw₂ hu₁ (2 * s + 1) le_rfl, ite_eq_left j₁.isLt,
        ← cfgDecode_work_at M input s w₂ hv₂ j₁, ← hwp₁, hwk_eq, Function.update_self]
    refine ⟨hle₁.mp hv₁.inPos_le, hle₂.mp hv₂.inPos_le,
      (headCountPrefix_eq_one_iff w₁ hw₁).mpr hv₁.unique_head,
      (headCountPrefix_eq_one_iff w₂ hw₂).mpr hv₂.unique_head, ?_,
      (cfgDecode M input s w₁ hv₁).cfg.q, (cfgDecode M input s w₂ hv₂).cfg.q,
      hq₁, hq₂, hna, hnr, dIn, dW, ?_, ?_, ?_⟩
    · rw [workAgreePrefix_iff w₁ w₂ hw₁ hw₂ (2 * s + 1) le_rfl]
      intro j hj hnh
      have hne_j : (⟨j, hj⟩ : Fin (2 * s + 1)) ≠ j₁ := fun h ↦ hnh ((hu₁ ⟨j, hj⟩).mpr h)
      have hne_z : (j : ℤ) - (s : ℤ) ≠ (cfgDecode M input s w₁ hv₁).cfg.workPos := by
        rw [hwp₁]; intro heq; exact hne_j (Fin.ext (by dsimp only; omega))
      rw [← cfgDecode_work_at M input s w₁ hv₁ ⟨j, hj⟩,
        ← cfgDecode_work_at M input s w₂ hv₂ ⟨j, hj⟩, hwk_eq, Function.update_of_ne hne_z]
    · rw [hw1_hd, hw2_hd, ← cfgDecode_inPos M input s w₁ hv₁]
      exact htr
    · exact (headRel_decode_iff w₁ w₂ hw₁ hw₂ hu₁ hu₂ dW).mpr (by rw [hwp₁, hwp₂] at hwp_eq; omega)
    · rw [← hmove_iff hv₁.inPos_le dIn, ← cfgDecode_inPos M input s w₁ hv₁,
        ← cfgDecode_inPos M input s w₂ hv₂]
      exact hin_eq
  · rintro ⟨hgt₁, hgt₂, hcnt₁, hcnt₂, hwa, q₁, q₂, hq₁, hq₂, hna, hnr, dIn, dW, htr, hrel, hmv⟩
    have hv₁ : IsSpaceCfgWord M input s w₁ :=
      ⟨hw₁, hle₁.mpr hgt₁, (headCountPrefix_eq_one_iff w₁ hw₁).mp hcnt₁⟩
    have hv₂ : IsSpaceCfgWord M input s w₂ :=
      ⟨hw₂, hle₂.mpr hgt₂, (headCountPrefix_eq_one_iff w₂ hw₂).mp hcnt₂⟩
    rcases cfgDecode_head_spec M input s w₁ hv₁ with ⟨j₁, hwp₁, hhd₁⟩
    rcases cfgDecode_head_spec M input s w₂ hv₂ with ⟨j₂, hwp₂, hhd₂⟩
    have hu₁ : ∀ j : Fin (2 * s + 1), (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome ↔
      j = j₁ :=
      fun j ↦ ⟨fun h ↦ hv₁.unique_head.unique h (by rw [hhd₁]; rfl),
        fun h ↦ by subst h; rw [hhd₁]; rfl⟩
    have hu₂ : ∀ j : Fin (2 * s + 1), (w₂[j.val]'(by rw [hw₂]; exact j.isLt)).head.isSome ↔
      j = j₂ :=
      fun j ↦ ⟨fun h ↦ hv₂.unique_head.unique h (by rw [hhd₂]; rfl),
        fun h ↦ by subst h; rw [hhd₂]; rfl⟩
    have hq₁_eq : (cfgDecode M input s w₁ hv₁).cfg.q = q₁ := by
      have h := headQPrefix_eq_some_of_unique w₁ hw₁ hhd₁ (fun j hj ↦ (hu₁ j).mp hj) (2 * s +
        1) le_rfl
      simp only [j₁.isLt, ↓reduceIte] at h; rw [h] at hq₁; cases hq₁; rfl
    have hq₂_eq : (cfgDecode M input s w₂ hv₂).cfg.q = q₂ := by
      have h := headQPrefix_eq_some_of_unique w₂ hw₂ hhd₂ (fun j hj ↦ (hu₂ j).mp hj) (2 * s +
        1) le_rfl
      simp only [j₂.isLt, ↓reduceIte] at h; rw [h] at hq₂; cases hq₂; rfl
    have hw1_hd : wAtHead1Prefix w₁ (2 * s + 1) =
        (cfgDecode M input s w₁ hv₁).cfg.work (cfgDecode M input s w₁ hv₁).cfg.workPos := by
      rw [wAtHead1Prefix_eq w₁ hw₁ hu₁ (2 * s + 1) le_rfl, ite_eq_left j₁.isLt, hwp₁,
        cfgDecode_work_at M input s w₁ hv₁ j₁]
    have hw2_hd : wAtHead2Prefix w₁ w₂ (2 * s + 1) =
        (cfgDecode M input s w₂ hv₂).cfg.work (cfgDecode M input s w₁ hv₁).cfg.workPos := by
      rw [wAtHead2Prefix_eq w₁ w₂ hw₁ hw₂ hu₁ (2 * s + 1) le_rfl, ite_eq_left j₁.isLt, hwp₁,
        cfgDecode_work_at M input s w₂ hv₂ j₁]
    refine ⟨hv₁, hv₂, ?_⟩
    rw [SpaceTM.stepWithinSpace_iff, SpaceTM.step_iff]
    refine ⟨(cfgDecode M input s w₁ hv₁).usesSpace, (cfgDecode M input s w₂ hv₂).usesSpace,
      hq₁_eq.symm ▸ hna, hq₁_eq.symm ▸ hnr, wAtHead2Prefix w₁ w₂ (2 * s + 1), dIn, dW,
      ?_, ?_, ?_, ?_⟩
    · rw [hq₁_eq, hq₂_eq, cfgDecode_inPos, ← hw1_hd]; exact htr
    · rw [cfgDecode_inPos, cfgDecode_inPos]; exact (hmove_iff hv₁.inPos_le dIn).mpr hmv
    · have hj_eq := (headRel_decode_iff w₁ w₂ hw₁ hw₂ hu₁ hu₂ dW).mp hrel
      rw [hwp₁, hwp₂]; omega
    · funext z
      by_cases hz : |z| ≤ (s : ℤ)
      · have hzn : (z + (s : ℤ)).toNat < 2 * s + 1 := by rw [abs_le] at hz; omega
        let j : Fin (2 * s + 1) := ⟨(z + (s : ℤ)).toNat, hzn⟩
        have hjz : (j.val : ℤ) - (s : ℤ) = z := by rw [abs_le] at hz; dsimp only [j]; omega
        by_cases hzj : z = (cfgDecode M input s w₁ hv₁).cfg.workPos
        · rw [hzj, Function.update_self, hw2_hd]
        · rw [Function.update_of_ne hzj, ← hjz, cfgDecode_work_at M input s w₁ hv₁ j,
            cfgDecode_work_at M input s w₂ hv₂ j]
          have hne_j : j ≠ j₁ := fun h ↦ hzj (by rw [← hjz, h, hwp₁])
          have hnh : ¬ (w₁[j.val]'(by rw [hw₁]; exact j.isLt)).head.isSome :=
            fun h ↦ hne_j ((hu₁ j).mp h)
          exact ((workAgreePrefix_iff w₁ w₂ hw₁ hw₂ (2 * s +
            1) le_rfl).mp hwa j.val j.isLt hnh).symm
      · have hgt : (s : ℤ) < |z| := lt_of_not_ge hz
        have hne_z : z ≠ (cfgDecode M input s w₁ hv₁).cfg.workPos := by
          have := (SpaceTM.usesSpaceAtMost_iff.mp (cfgDecode M input s w₁ hv₁).usesSpace).1
          intro heq; subst heq; omega
        rw [Function.update_of_ne hne_z,
          (SpaceTM.usesSpaceAtMost_iff.mp (cfgDecode M input s w₁ hv₁).usesSpace).2 z hgt,
          (SpaceTM.usesSpaceAtMost_iff.mp (cfgDecode M input s w₂ hv₂).usesSpace).2 z hgt]

end PaperLib.Computability.SchaeferHolantKernel
