module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Length Configuration Tape Encoding and `SimSym` Lifting

Formalization under standard Lean axioms of fixed-length tape encodings for space-bounded offline
Turing machines `SpaceTM Bool`, the induced configuration word digraph `wordDigraph`, and generic
lifting of `SimSym` register programs into `CfgSym M := SimSym ⊕ CfgCell M`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.CfgCell`,
  `PaperLib.Computability.SchaeferHolantKernel.cfgBase`,
  `PaperLib.Computability.SchaeferHolantKernel.cfgWordEquiv`: cell alphabet and little-endian
  base-`B` bijection between length-`L` configuration words and `Fin ((cfgBase M) ^ L)`.
- `PaperLib.Computability.SchaeferHolantKernel.cfgEncode`,
  `PaperLib.Computability.SchaeferHolantKernel.IsValidCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.cfgDecode`,
  `PaperLib.Computability.SchaeferHolantKernel.wordDigraph`: bijection with `M.SpaceCfg input s`
  and induced configuration transition digraph on `Fin ((cfgBase M) ^ (2 * s + 1))`.
- `PaperLib.Computability.SchaeferHolantKernel.CfgSym`,
  `PaperLib.Computability.SchaeferHolantKernel.CfgReg`,
  `PaperLib.Computability.SchaeferHolantKernel.HasSimBinAt`,
  `PaperLib.Computability.SchaeferHolantKernel.HasCfgWordAt`,
  `PaperLib.Computability.SchaeferHolantKernel.liftSimProg`: tape alphabet, finite control
  register, tape invariants, and generic `SimSym` program lifting.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.acceptsInSpace_iff_wordDigraph_reaches`:
  space-bounded acceptance is equivalent to reachability in `wordDigraph`.
- `PaperLib.Computability.SchaeferHolantKernel.card_wordDigraph_le_two_pow`: exponential
  configuration-count bound `(cfgBase M) ^ (2 * s + 1) ≤ 2 ^ (cfgDepthConst M * s)`.
- `PaperLib.Computability.SchaeferHolantKernel.exec_liftSimProg`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_lift_initSepBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_lift_copyBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_lift_clearBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_lift_decOrZeroBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_lift_incBin`: generic and primitive lifted
  execution theorems.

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

universe u

/-! ### Section 1: Configuration Cells and Base-`B` Word Bijection -/

/-- Single tape cell of a fixed-length configuration word for `M : SpaceTM Bool`, combining one
LSB-first bit of `inPos`, the work-tape symbol at offset `j - s`, and an optional control state
marking the work-tape head position. -/
@[ext] structure CfgCell (M : SpaceTM Bool) : Type where
  /-- Bit `j` of the read-only input head position `inPos`. -/
  inBit : Bool
  /-- Work-tape symbol stored at offset `j - s`. -/
  work : Option M.W
  /-- `some q` if the work-tape head is at offset `j - s` in state `q`, else `none`. -/
  head : Option M.Q
  deriving DecidableEq

/-- Explicit `Fintype` instance on `CfgCell M`. -/
instance instFintypeCfgCell (M : SpaceTM Bool) : Fintype (CfgCell M) :=
  Fintype.ofEquiv (Bool × Option M.W × Option M.Q)
    ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun c ↦ (c.inBit, c.work, c.head),
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Exact cardinality of `CfgCell M`. -/
theorem card_cfgCell (M : SpaceTM Bool) :
    Fintype.card (CfgCell M) = 2 * (Fintype.card M.W + 1) * (Fintype.card M.Q + 1) := by
  have he : CfgCell M ≃ Bool × Option M.W × Option M.Q :=
    ⟨fun c ↦ (c.inBit, c.work, c.head), fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr he]
  simp [Fintype.card_prod, Fintype.card_option, mul_assoc]

/-- Base `B = |CfgCell M|` for little-endian configuration-word indexing. -/
@[expose] def cfgBase (M : SpaceTM Bool) : ℕ := Fintype.card (CfgCell M)

/-- Every machine `M : SpaceTM Bool` has configuration-cell base at least `2`. -/
theorem two_le_cfgBase (M : SpaceTM Bool) : 2 ≤ cfgBase M := by
  rw [cfgBase, card_cfgCell]
  have h1 : 1 ≤ Fintype.card M.W + 1 := Nat.succ_pos _
  have h2 : 1 ≤ Fintype.card M.Q + 1 := Nat.succ_pos _
  nlinarith

/-- Fixed bijection between `CfgCell M` and `Fin (cfgBase M)`. -/
noncomputable def cfgCellEquiv (M : SpaceTM Bool) : CfgCell M ≃ Fin (cfgBase M) :=
  Fintype.equivFin (CfgCell M)

/-- Distinguished zero cell corresponding to digit `0` under `cfgCellEquiv M`. -/
noncomputable def cfgZeroCell (M : SpaceTM Bool) : CfgCell M :=
  (cfgCellEquiv M).symm ⟨0, by have := two_le_cfgBase M; omega⟩

@[simp] lemma cfgCellEquiv_zeroCell (M : SpaceTM Bool) :
    (cfgCellEquiv M (cfgZeroCell M)).val = 0 := by
  simp [cfgZeroCell]

/-- Test whether `c` is the maximum digit `cfgBase M - 1` under `cfgCellEquiv M`. -/
noncomputable def cfgCellIsMax (M : SpaceTM Bool) (c : CfgCell M) : Bool :=
  decide ((cfgCellEquiv M c).val + 1 = cfgBase M)

lemma cfgCellIsMax_eq_true_iff {M : SpaceTM Bool} {c : CfgCell M} :
    cfgCellIsMax M c = true ↔ (cfgCellEquiv M c).val + 1 = cfgBase M := by
  simp [cfgCellIsMax]

lemma cfgCellIsMax_eq_false_iff {M : SpaceTM Bool} {c : CfgCell M} :
    cfgCellIsMax M c = false ↔ (cfgCellEquiv M c).val + 1 ≠ cfgBase M := by
  simp [cfgCellIsMax]

/-- Successor digit of `c` modulo `cfgBase M` (wrapping to `cfgZeroCell M` from the max digit). -/
noncomputable def cfgCellNext (M : SpaceTM Bool) (c : CfgCell M) : CfgCell M :=
  if h : (cfgCellEquiv M c).val + 1 < cfgBase M then
    (cfgCellEquiv M).symm ⟨(cfgCellEquiv M c).val + 1, h⟩
  else cfgZeroCell M

lemma cfgCellEquiv_next_of_not_max {M : SpaceTM Bool} {c : CfgCell M}
    (h : cfgCellIsMax M c = false) :
    (cfgCellEquiv M (cfgCellNext M c)).val = (cfgCellEquiv M c).val + 1 := by
  have hlt : (cfgCellEquiv M c).val + 1 < cfgBase M := by
    have hi := (cfgCellEquiv M c).isLt
    simp only [cfgCellIsMax, decide_eq_false_iff_not] at h
    omega
  simp [cfgCellNext, hlt]

/-- Little-endian base-`cfgBase M` natural-number value of a configuration cell list. -/
noncomputable def cfgWordToNat (M : SpaceTM Bool) : List (CfgCell M) → ℕ
  | [] => 0
  | c :: cs => (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs

@[simp] lemma cfgWordToNat_nil (M : SpaceTM Bool) : cfgWordToNat M [] = 0 := by
  simp [cfgWordToNat]

@[simp] lemma cfgWordToNat_cons (M : SpaceTM Bool) (c : CfgCell M) (cs : List (CfgCell M)) :
    cfgWordToNat M (c :: cs) = (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs := by
  simp [cfgWordToNat]

/-- Little-endian base-`cfgBase M` length-`L` decoding of a natural number `n`. -/
noncomputable def cfgNatToWord (M : SpaceTM Bool) : ℕ → ℕ → List (CfgCell M)
  | 0, _ => []
  | L + 1, n =>
      (cfgCellEquiv M).symm ⟨n % cfgBase M, Nat.mod_lt n (by have := two_le_cfgBase M; omega)⟩ ::
        cfgNatToWord M L (n / cfgBase M)

@[simp] lemma length_cfgNatToWord (M : SpaceTM Bool) (L n : ℕ) :
    (cfgNatToWord M L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [cfgNatToWord, ih]

/-- Strict upper bound `cfgWordToNat M w < (cfgBase M) ^ w.length`. -/
theorem cfgWordToNat_lt (M : SpaceTM Bool) (w : List (CfgCell M)) :
    cfgWordToNat M w < (cfgBase M) ^ w.length := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    have hc : (cfgCellEquiv M c).val < cfgBase M := (cfgCellEquiv M c).isLt
    simp only [cfgWordToNat_cons, List.length_cons, pow_succ']
    have h1 : cfgBase M * cfgWordToNat M cs + cfgBase M ≤ cfgBase M * (cfgBase M) ^ cs.length := by
      have : cfgWordToNat M cs + 1 ≤ (cfgBase M) ^ cs.length := ih
      calc cfgBase M * cfgWordToNat M cs + cfgBase M
          = cfgBase M * (cfgWordToNat M cs + 1) := by ring
        _ ≤ cfgBase M * (cfgBase M) ^ cs.length := Nat.mul_le_mul_left _ this
    omega

/-- Left inverse `cfgNatToWord M w.length (cfgWordToNat M w) = w`. -/
theorem cfgNatToWord_cfgWordToNat (M : SpaceTM Bool) (w : List (CfgCell M)) :
    cfgNatToWord M w.length (cfgWordToNat M w) = w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    have hB : 0 < cfgBase M := by have := two_le_cfgBase M; omega
    have hc : (cfgCellEquiv M c).val < cfgBase M := (cfgCellEquiv M c).isLt
    have hmod : ((cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs) % cfgBase M =
        (cfgCellEquiv M c).val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hdiv : ((cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs) / cfgBase M =
        cfgWordToNat M cs := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add]
    simp only [List.length_cons, cfgWordToNat_cons, cfgNatToWord, hdiv, ih, List.cons.injEq,
      and_true]
    have hfin : (⟨((cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs) % cfgBase M,
        Nat.mod_lt _ hB⟩ : Fin (cfgBase M)) = cfgCellEquiv M c := Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]

/-- Right inverse `cfgWordToNat M (cfgNatToWord M L n) = n` for `n < (cfgBase M) ^ L`. -/
theorem cfgWordToNat_cfgNatToWord (M : SpaceTM Bool) (L n : ℕ) (hn : n < (cfgBase M) ^ L) :
    cfgWordToNat M (cfgNatToWord M L n) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn; rfl
  | succ L ih =>
    have hB : 0 < cfgBase M := by have := two_le_cfgBase M; omega
    have hdiv_lt : n / cfgBase M < (cfgBase M) ^ L := by
      rw [Nat.div_lt_iff_lt_mul hB]
      simpa [pow_succ, mul_comm] using hn
    simp only [cfgNatToWord, cfgWordToNat_cons, Equiv.apply_symm_apply, ih (n / cfgBase M) hdiv_lt]
    have := Nat.mod_add_div n (cfgBase M)
    omega

/-- Equal-length configuration words with equal base-`B` values are equal. -/
theorem cfgWordToNat_inj_of_length_eq {M : SpaceTM Bool} {w₁ w₂ : List (CfgCell M)}
    (hlen : w₁.length = w₂.length) (hval : cfgWordToNat M w₁ = cfgWordToNat M w₂) :
    w₁ = w₂ := by
  have h1 := cfgNatToWord_cfgWordToNat M w₁
  have h2 := cfgNatToWord_cfgWordToNat M w₂
  rw [← h1, ← h2, hlen, hval]

/-- The all-zero configuration word has natural-number value `0`. -/
@[simp] theorem cfgWordToNat_replicate_zero (M : SpaceTM Bool) (L : ℕ) :
    cfgWordToNat M (List.replicate L (cfgZeroCell M)) = 0 := by
  induction L with
  | zero => simp
  | succ L ih => simp [List.replicate_succ, ih]

/-- Convert a length-`L` configuration word into its index in `Fin ((cfgBase M) ^ L)`. -/
noncomputable def cfgWordToFin (M : SpaceTM Bool) {L : ℕ} (w : List (CfgCell M))
    (hw : w.length = L) : Fin ((cfgBase M) ^ L) :=
  ⟨cfgWordToNat M w, hw ▸ cfgWordToNat_lt M w⟩

/-- Convert an index in `Fin ((cfgBase M) ^ L)` into a length-`L` configuration word. -/
noncomputable def cfgFinToWord (M : SpaceTM Bool) {L : ℕ} (v : Fin ((cfgBase M) ^ L)) :
    {w : List (CfgCell M) // w.length = L} :=
  ⟨cfgNatToWord M L v.val, length_cfgNatToWord M L v.val⟩

/-- Little-endian base-`cfgBase M` bijection between length-`L` words and
`Fin ((cfgBase M) ^ L)`. -/
noncomputable def cfgWordEquiv (M : SpaceTM Bool) (L : ℕ) :
    {w : List (CfgCell M) // w.length = L} ≃ Fin ((cfgBase M) ^ L) where
  toFun w := cfgWordToFin M w.1 w.2
  invFun v := cfgFinToWord M v
  left_inv w := by
    rcases w with ⟨w, hw⟩
    apply Subtype.ext
    change cfgNatToWord M L (cfgWordToNat M w) = w
    rw [← hw, cfgNatToWord_cfgWordToNat]
  right_inv v := Fin.ext (cfgWordToNat_cfgNatToWord M L v.val v.isLt)

/-- Fixed-width little-endian base-`cfgBase M` increment wrapping to all-zero on overflow. -/
noncomputable def incCfgWordAux (M : SpaceTM Bool) : List (CfgCell M) → List (CfgCell M)
  | [] => []
  | c :: cs =>
      if cfgCellIsMax M c then cfgZeroCell M :: incCfgWordAux M cs
      else cfgCellNext M c :: cs

@[simp] lemma incCfgWordAux_nil (M : SpaceTM Bool) : incCfgWordAux M [] = [] := by
  simp [incCfgWordAux]

@[simp] lemma incCfgWordAux_cons (M : SpaceTM Bool) (c : CfgCell M) (cs : List (CfgCell M)) :
    incCfgWordAux M (c :: cs) =
      if cfgCellIsMax M c then cfgZeroCell M :: incCfgWordAux M cs
      else cfgCellNext M c :: cs := by
  simp [incCfgWordAux]

@[simp] theorem length_incCfgWordAux (M : SpaceTM Bool) (w : List (CfgCell M)) :
    (incCfgWordAux M w).length = w.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    unfold incCfgWordAux
    split_ifs <;> simp [ih]

/-- Exact numerical value of `incCfgWordAux M w` (wraps to `0` on overflow). -/
theorem cfgWordToNat_incCfgWordAux (M : SpaceTM Bool) (w : List (CfgCell M)) :
    cfgWordToNat M (incCfgWordAux M w) =
      if cfgWordToNat M w + 1 < (cfgBase M) ^ w.length then cfgWordToNat M w + 1 else 0 := by
  induction w with
  | nil => simp [incCfgWordAux]
  | cons c cs ih =>
    have hB : 2 ≤ cfgBase M := two_le_cfgBase M
    have hlt_cs : cfgWordToNat M cs < (cfgBase M) ^ cs.length := cfgWordToNat_lt M cs
    have hlt_c : (cfgCellEquiv M c).val < cfgBase M := (cfgCellEquiv M c).isLt
    unfold incCfgWordAux
    cases hmax : cfgCellIsMax M c with
    | false =>
      have hnext := cfgCellEquiv_next_of_not_max hmax
      have hlt_c1 : (cfgCellEquiv M c).val + 1 < cfgBase M := by
        simp only [cfgCellIsMax, decide_eq_false_iff_not] at hmax; omega
      have hno_ov : (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs + 1 <
          (cfgBase M) ^ (cs.length + 1) := by
        rw [pow_succ']
        have : cfgWordToNat M cs + 1 ≤ (cfgBase M) ^ cs.length := hlt_cs
        nlinarith
      simp only [Bool.false_eq_true, ↓reduceIte, cfgWordToNat_cons, hnext, List.length_cons,
        hno_ov]
      omega
    | true =>
      have hmax_eq : (cfgCellEquiv M c).val + 1 = cfgBase M := by
        simpa [cfgCellIsMax] using hmax
      have hrew : (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs + 1 =
          cfgBase M * (cfgWordToNat M cs + 1) := by
        rw [Nat.mul_add_one]; omega
      have hiff : (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs + 1 <
          (cfgBase M) ^ (cs.length + 1) ↔
          cfgWordToNat M cs + 1 < (cfgBase M) ^ cs.length := by
        rw [pow_succ', hrew]
        exact Nat.mul_lt_mul_left (by omega)
      simp only [↓reduceIte, cfgWordToNat_cons, cfgCellEquiv_zeroCell, zero_add, ih,
        List.length_cons, hiff]
      split_ifs with h
      · exact hrew.symm
      · simp

/-- On overflow (`cfgWordToNat M w + 1 = (cfgBase M) ^ w.length`), `incCfgWordAux` wraps to the
all-zero word `List.replicate w.length (cfgZeroCell M)`. -/
theorem incCfgWordAux_eq_replicate_of_overflow (M : SpaceTM Bool) {w : List (CfgCell M)}
    (hov : ¬ (cfgWordToNat M w + 1 < (cfgBase M) ^ w.length)) :
    incCfgWordAux M w = List.replicate w.length (cfgZeroCell M) := by
  apply cfgWordToNat_inj_of_length_eq
  · rw [length_incCfgWordAux, List.length_replicate]
  · rw [cfgWordToNat_incCfgWordAux, ite_eq_right hov, cfgWordToNat_replicate_zero]

/-! ### Section 2: `SpaceCfg` Bijection and Configuration Word Digraph -/

/-- Little-endian `bitsVal` recovers `n < 2 ^ L` from its first `L` `Nat.testBit` bits. -/
theorem bitsVal_ofFn_testBit (L n : ℕ) (hn : n < 2 ^ L) :
    bitsVal (List.ofFn fun j : Fin L ↦ n.testBit j.val) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn; rfl
  | succ L ih =>
    rw [List.ofFn_succ, bitsVal_cons]
    have hdiv : n / 2 < 2 ^ L := by
      rw [pow_succ'] at hn; omega
    have htail : (List.ofFn fun i : Fin L ↦ n.testBit (i.succ : ℕ)) =
        List.ofFn fun j : Fin L ↦ (n / 2).testBit j.val := by
      congr 1; funext j; simp [Nat.testBit_succ]
    rw [htail, ih (n / 2) hdiv, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Bit `j` of `bitsVal v` equals `v.getD j false`. -/
theorem testBit_bitsVal (v : List Bool) (j : ℕ) :
    (bitsVal v).testBit j = v.getD j false := by
  induction v generalizing j with
  | nil => simp
  | cons b bs ih =>
    cases j with
    | zero =>
      rw [bitsVal_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ j =>
      rw [bitsVal_cons, Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * bitsVal bs) / 2 = bitsVal bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih j]
      simp [List.getD_eq_getElem?_getD]

/-- Encode a space-`s` configuration of `M` on `input` into a fixed-length word of `2 * s + 1`
cells. -/
def cfgEncode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (c : M.SpaceCfg input s) : List (CfgCell M) :=
  List.ofFn fun j : Fin (2 * s + 1) ↦
    { inBit := c.cfg.inPos.testBit j.val
      work := c.cfg.work ((j.val : ℤ) - (s : ℤ))
      head := if (j.val : ℤ) - (s : ℤ) = c.cfg.workPos then some c.cfg.q else none }

@[simp] theorem length_cfgEncode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (c : M.SpaceCfg input s) : (cfgEncode M input s c).length = 2 * s + 1 := by
  simp [cfgEncode]

theorem getElem_cfgEncode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (c : M.SpaceCfg input s) {j : ℕ} (hj : j < 2 * s + 1) :
    (cfgEncode M input s c)[j]'(by rw [length_cfgEncode]; exact hj) =
      { inBit := c.cfg.inPos.testBit j
        work := c.cfg.work ((j : ℤ) - (s : ℤ))
        head := if (j : ℤ) - (s : ℤ) = c.cfg.workPos then some c.cfg.q else none } := by
  simp only [cfgEncode, List.getElem_ofFn]

/-- Predicate characterizing length-`(2 * s + 1)` configuration words encoding a space-`s`
configuration of `M`: `inPos ≤ input.length` and a unique cell carries the work-tape head. -/
structure IsSpaceCfgWord (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) : Prop where
  /-- The word has exact length `2 * s + 1`. -/
  length_eq : w.length = 2 * s + 1
  /-- The encoded input-head position satisfies `inPos ≤ input.length`. -/
  inPos_le : bitsVal (w.map CfgCell.inBit) ≤ input.length
  /-- Exactly one cell carries a work-tape head marker. -/
  unique_head : ∃! j : Fin (2 * s + 1), (w[j.val]'(by rw [length_eq]; exact j.isLt)).head.isSome

theorem isSpaceCfgWord_cfgEncode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (c : M.SpaceCfg input s) :
    IsSpaceCfgWord M input s (cfgEncode M input s c) := by
  refine ⟨length_cfgEncode M input s c, ?_, ?_⟩
  · have hlt : c.cfg.inPos < 2 ^ (2 * s + 1) := by
      have h1 : input.length + 2 ≤ 2 ^ Nat.clog 2 (input.length + 2) :=
        Nat.le_pow_clog (by decide) (input.length + 2)
      have h2 : 2 ^ Nat.clog 2 (input.length + 2) ≤ 2 ^ (2 * s + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 := c.cfg.inPos_le
      omega
    have hmap : (cfgEncode M input s c).map CfgCell.inBit =
        List.ofFn fun j : Fin (2 * s + 1) ↦ c.cfg.inPos.testBit j.val := by
      simp [cfgEncode, List.map_ofFn, Function.comp_def]
    rw [hmap, bitsVal_ofFn_testBit (2 * s + 1) c.cfg.inPos hlt]
    exact c.cfg.inPos_le
  · have hwp := (SpaceTM.usesSpaceAtMost_iff.mp c.usesSpace).1
    rw [abs_le] at hwp
    let j₀ : Fin (2 * s + 1) := ⟨(c.cfg.workPos + (s : ℤ)).toNat, by omega⟩
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [getElem_cfgEncode M input s c j₀.isLt]
      have heq : ((j₀.val : ℤ) - (s : ℤ)) = c.cfg.workPos := by dsimp only [j₀]; omega
      simp [heq]
    · dsimp only at hj
      rw [getElem_cfgEncode M input s c j.isLt] at hj
      dsimp only at hj
      split_ifs at hj with heq
      · ext; dsimp only [j₀]; omega
      · simp at hj

/-- Decode a valid length-`(2 * s + 1)` configuration word back into `M.SpaceCfg input s`. -/
noncomputable def cfgDecode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) (hw : IsSpaceCfgWord M input s w) : M.SpaceCfg input s := by
  classical
  have hlen : w.length = 2 * s + 1 := hw.length_eq
  have hin : bitsVal (w.map CfgCell.inBit) ≤ input.length := hw.inPos_le
  let j₀ : Fin (2 * s + 1) := hw.unique_head.choose
  have hj₀ : (w[j₀.val]'(by rw [hlen]; exact j₀.isLt)).head.isSome := hw.unique_head.choose_spec.1
  exact
    ⟨{ q := (w[j₀.val]'(by rw [hlen]; exact j₀.isLt)).head.get hj₀
       inPos := bitsVal (w.map CfgCell.inBit)
       inPos_le := hin
       work := fun z ↦
         if hz : |z| ≤ (s : ℤ) then
           (w[(z + (s : ℤ)).toNat]'(by rw [abs_le] at hz; omega)).work
         else none
       workPos := (j₀.val : ℤ) - (s : ℤ) },
     by
       rw [SpaceTM.usesSpaceAtMost_iff]
       refine ⟨?_, fun z hz ↦ ?_⟩
       · dsimp only; rw [abs_le]; have := j₀.isLt; omega
       · dsimp only; have hnot : ¬ |z| ≤ (s : ℤ) := not_le.mpr hz; simp [hnot]⟩

theorem cfgDecode_inPos (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) (hw : IsSpaceCfgWord M input s w) :
    (cfgDecode M input s w hw).cfg.inPos = bitsVal (w.map CfgCell.inBit) := by
  simp [cfgDecode]

theorem cfgDecode_head_spec (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) (hw : IsSpaceCfgWord M input s w) :
    ∃ j : Fin (2 * s + 1),
      (cfgDecode M input s w hw).cfg.workPos = (j.val : ℤ) - (s : ℤ) ∧
      (w[j.val]'(by rw [hw.length_eq]; exact j.isLt)).head =
        some (cfgDecode M input s w hw).cfg.q := by
  classical
  refine ⟨hw.unique_head.choose, rfl, ?_⟩
  let j₀ := hw.unique_head.choose
  have hlt : j₀.val < w.length := by rw [hw.length_eq]; exact j₀.isLt
  change (w[j₀.val]'hlt).head = some ((w[j₀.val]'hlt).head.get hw.unique_head.choose_spec.1)
  exact (Option.some_get hw.unique_head.choose_spec.1).symm

theorem cfgDecode_work_at (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) (hw : IsSpaceCfgWord M input s w) (j : Fin (2 * s + 1)) :
    (cfgDecode M input s w hw).cfg.work ((j.val : ℤ) - (s : ℤ)) =
      (w[j.val]'(by rw [hw.length_eq]; exact j.isLt)).work := by
  classical
  have hz : |(j.val : ℤ) - (s : ℤ)| ≤ (s : ℤ) := by
    rw [abs_le]; have := j.isLt; omega
  change (if hz' : |(j.val : ℤ) - (s : ℤ)| ≤ (s : ℤ) then
    (w[((j.val : ℤ) - (s : ℤ) + (s : ℤ)).toNat]'(by
      rw [hw.length_eq]; rw [abs_le] at hz'; omega)).work else none) = _
  simp only [hz, ↓reduceDIte]
  congr 2
  omega

/-- Decoding after encoding recovers `c : M.SpaceCfg input s`. -/
theorem cfgDecode_cfgEncode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (c : M.SpaceCfg input s) :
    cfgDecode M input s (cfgEncode M input s c) (isSpaceCfgWord_cfgEncode M input s hlog c) =
      c := by
  have hw := isSpaceCfgWord_cfgEncode M input s hlog c
  rcases cfgDecode_head_spec M input s _ hw with ⟨j, hwp, hhd⟩
  rw [getElem_cfgEncode M input s c j.isLt] at hhd
  dsimp only at hhd
  have hj_eq : (j.val : ℤ) - (s : ℤ) = c.cfg.workPos := by
    by_contra hne
    simp [hne] at hhd
  have hq_eq : (cfgDecode M input s _ hw).cfg.q = c.cfg.q := by
    simp only [hj_eq, ↓reduceIte, Option.some.injEq] at hhd
    exact hhd.symm
  have hin_lt : c.cfg.inPos < 2 ^ (2 * s + 1) := by
    have h1 : input.length + 2 ≤ 2 ^ Nat.clog 2 (input.length + 2) :=
      Nat.le_pow_clog (by decide) (input.length + 2)
    have h2 : 2 ^ Nat.clog 2 (input.length + 2) ≤ 2 ^ (2 * s + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := c.cfg.inPos_le
    omega
  apply SpaceTM.SpaceCfg.ext
  apply SpaceTM.Cfg.ext
  · exact hq_eq
  · rw [cfgDecode_inPos]
    have hmap : (cfgEncode M input s c).map CfgCell.inBit =
        List.ofFn fun i : Fin (2 * s + 1) ↦ c.cfg.inPos.testBit i.val := by
      simp [cfgEncode, List.map_ofFn, Function.comp_def]
    rw [hmap, bitsVal_ofFn_testBit (2 * s + 1) c.cfg.inPos hin_lt]
  · funext z
    by_cases hz : |z| ≤ (s : ℤ)
    · have hzn : (z + (s : ℤ)).toNat < 2 * s + 1 := by rw [abs_le] at hz; omega
      let i : Fin (2 * s + 1) := ⟨(z + (s : ℤ)).toNat, hzn⟩
      have hiz : (i.val : ℤ) - (s : ℤ) = z := by rw [abs_le] at hz; dsimp only [i]; omega
      rw [← hiz, cfgDecode_work_at M input s _ hw i, getElem_cfgEncode M input s c i.isLt]
    · have hgt : (s : ℤ) < |z| := lt_of_not_ge hz
      rw [(SpaceTM.usesSpaceAtMost_iff.mp (cfgDecode M input s _ hw).usesSpace).2 z hgt,
        (SpaceTM.usesSpaceAtMost_iff.mp c.usesSpace).2 z hgt]
  · rw [hwp, hj_eq]

/-- Encoding after decoding recovers any valid configuration word `w`. -/
theorem cfgEncode_cfgDecode (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (w : List (CfgCell M)) (hw : IsSpaceCfgWord M input s w) :
    cfgEncode M input s (cfgDecode M input s w hw) = w := by
  rcases cfgDecode_head_spec M input s w hw with ⟨j₀, hwp, hhd⟩
  apply List.ext_getElem (by rw [length_cfgEncode, hw.length_eq])
  intro j hj1 hj2
  have hjlt : j < 2 * s + 1 := by rw [← hw.length_eq]; exact hj2
  rw [getElem_cfgEncode M input s _ hjlt]
  apply CfgCell.ext
  · dsimp only
    rw [cfgDecode_inPos, testBit_bitsVal, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hj2])]
    simp
  · dsimp only
    exact cfgDecode_work_at M input s w hw ⟨j, hjlt⟩
  · dsimp only
    by_cases hjj : j = j₀.val
    · have hcond : (j : ℤ) - (s : ℤ) = (cfgDecode M input s w hw).cfg.workPos := by
        rw [hwp, hjj]
      simp only [hcond, ↓reduceIte]
      simpa [hjj] using hhd.symm
    · have hcond : ¬ ((j : ℤ) - (s : ℤ) = (cfgDecode M input s w hw).cfg.workPos) := by
        rw [hwp]; omega
      simp only [hcond, ↓reduceIte]
      have hnot : ¬ (w[j]'hj2).head.isSome := by
        intro hsome
        have heq : (⟨j, hjlt⟩ : Fin (2 * s + 1)) = j₀ :=
          hw.unique_head.unique hsome (by rw [hhd]; rfl)
        exact hjj (congrArg Fin.val heq)
      cases hopt : (w[j]'hj2).head with
      | none => rfl
      | some q => simp [hopt] at hnot

/-- Explicit bijection between `M.SpaceCfg input s` and valid length-`(2 * s + 1)` words whenever
`Nat.clog 2 (input.length + 2) ≤ s`. -/
noncomputable def cfgSpaceCfgEquiv (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) :
    M.SpaceCfg input s ≃ {w : List (CfgCell M) // IsSpaceCfgWord M input s w} where
  toFun c := ⟨cfgEncode M input s c, isSpaceCfgWord_cfgEncode M input s hlog c⟩
  invFun w := cfgDecode M input s w.1 w.2
  left_inv c := cfgDecode_cfgEncode M input s hlog c
  right_inv w := Subtype.ext (cfgEncode_cfgDecode M input s w.1 w.2)

/-- Configuration transition digraph on fixed-length word indices `Fin ((cfgBase M) ^ (2 * s + 1))`:
`u → v` iff both words are valid encodings of space-`s` configurations related by
`M.StepWithinSpace input s`. -/
noncomputable def wordDigraph (M : SpaceTM Bool) (input : List Bool) (s : ℕ) :
    Digraph (Fin ((cfgBase M) ^ (2 * s + 1))) where
  Adj u v :=
    ∃ (hu : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) u.val))
      (hv : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) v.val)),
      M.StepWithinSpace input s
        (cfgDecode M input s (cfgNatToWord M (2 * s + 1) u.val) hu).cfg
        (cfgDecode M input s (cfgNatToWord M (2 * s + 1) v.val) hv).cfg

lemma wordDigraph_adj (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (u v : Fin ((cfgBase M) ^ (2 * s + 1))) :
    (wordDigraph M input s).Adj u v ↔
      ∃ (hu : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) u.val))
        (hv : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) v.val)),
        M.StepWithinSpace input s
          (cfgDecode M input s (cfgNatToWord M (2 * s + 1) u.val) hu).cfg
          (cfgDecode M input s (cfgNatToWord M (2 * s + 1) v.val) hv).cfg :=
  Iff.rfl

/-- Index of the initial space-`s` configuration in `wordDigraph M input s`. -/
noncomputable def initCfgIdx (M : SpaceTM Bool) (input : List Bool) (s : ℕ) :
    Fin ((cfgBase M) ^ (2 * s + 1)) :=
  cfgWordToFin M (cfgEncode M input s (M.initSpaceCfg input s)) (length_cfgEncode M input s _)

/-- Characterization of `initCfgIdx` as `cfgWordToFin` of the encoded initial configuration. -/
theorem initCfgIdx_eq (M : SpaceTM Bool) (input : List Bool) (s : ℕ) :
    initCfgIdx M input s =
      cfgWordToFin M (cfgEncode M input s (M.initSpaceCfg input s))
        (length_cfgEncode M input s _) := by rfl

/-- Predicate characterizing indices in `Fin ((cfgBase M) ^ (2 * s + 1))` that decode to an
accepting space-`s` configuration of `M`. -/
def IsAcceptCfgIdx (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (v : Fin ((cfgBase M) ^ (2 * s + 1))) : Prop :=
  ∃ hv : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) v.val),
    (cfgDecode M input s (cfgNatToWord M (2 * s + 1) v.val) hv).cfg.q ∈ M.accept

lemma isAcceptCfgIdx_iff (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (v : Fin ((cfgBase M) ^ (2 * s + 1))) :
    IsAcceptCfgIdx M input s v ↔
      ∃ hv : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) v.val),
        (cfgDecode M input s (cfgNatToWord M (2 * s + 1) v.val) hv).cfg.q ∈ M.accept :=
  Iff.rfl

@[simp] lemma cfgNatToWord_cfgWordToFin (M : SpaceTM Bool) {L : ℕ} (w : List (CfgCell M))
    (hw : w.length = L) :
    cfgNatToWord M L (cfgWordToFin M w hw).val = w := by
  change cfgNatToWord M L (cfgWordToNat M w) = w
  rw [← hw, cfgNatToWord_cfgWordToNat]

private lemma cfgDecode_congr (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    {w₁ w₂ : List (CfgCell M)} (heq : w₁ = w₂)
    (h₁ : IsSpaceCfgWord M input s w₁) (h₂ : IsSpaceCfgWord M input s w₂) :
    cfgDecode M input s w₁ h₁ = cfgDecode M input s w₂ h₂ := by
  subst heq; rfl

/-- Space-`s` acceptance of `M` on `input` is equivalent to reachability of an accepting vertex
from `initCfgIdx M input s` in `wordDigraph M input s`. -/
theorem acceptsInSpace_iff_wordDigraph_reaches (M : SpaceTM Bool) (input : List Bool) (s : ℕ)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) :
    M.AcceptsInSpace s input ↔
      ∃ v : Fin ((cfgBase M) ^ (2 * s + 1)),
        IsAcceptCfgIdx M input s v ∧ (wordDigraph M input s).Reaches (initCfgIdx M input s) v := by
  rw [Digraph.acceptsInSpace_iff_configDigraph_reaches]
  let enc : M.SpaceCfg input s → Fin ((cfgBase M) ^ (2 * s + 1)) :=
    fun c ↦ cfgWordToFin M (cfgEncode M input s c) (length_cfgEncode M input s c)
  have henc_word : ∀ c, cfgNatToWord M (2 * s + 1) (enc c).val = cfgEncode M input s c :=
    fun c ↦ cfgNatToWord_cfgWordToFin M _ _
  have henc_dec : ∀ (c : M.SpaceCfg input s)
      (hc : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) (enc c).val)),
      cfgDecode M input s (cfgNatToWord M (2 * s + 1) (enc c).val) hc = c := fun c hc ↦ by
    rw [cfgDecode_congr M input s (henc_word c) hc (isSpaceCfgWord_cfgEncode M input s hlog c)]
    exact cfgDecode_cfgEncode M input s hlog c
  constructor
  · rintro ⟨c, hreach, hacc⟩
    have hlift : ∀ {c₁ c₂ : M.SpaceCfg input s},
        Relation.ReflTransGen (M.configDigraph input s).Adj c₁ c₂ →
        Relation.ReflTransGen (wordDigraph M input s).Adj (enc c₁) (enc c₂) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | @tail b d _ hbd ih =>
        refine ih.tail ?_
        have hb_v : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) (enc b).val) := by
          rw [henc_word]; exact isSpaceCfgWord_cfgEncode M input s hlog b
        have hd_v : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) (enc d).val) := by
          rw [henc_word]; exact isSpaceCfgWord_cfgEncode M input s hlog d
        refine ⟨hb_v, hd_v, ?_⟩
        rw [henc_dec b hb_v, henc_dec d hd_v]
        exact (SpaceTM.configDigraph_adj M input s b d).mp hbd
    have hc_v : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) (enc c).val) := by
      rw [henc_word]; exact isSpaceCfgWord_cfgEncode M input s hlog c
    exact ⟨enc c, ⟨hc_v, by rw [henc_dec c hc_v]; exact hacc⟩,
      Digraph.reaches_iff.mpr (hlift (Digraph.reaches_iff.mp hreach))⟩
  · rintro ⟨v, ⟨hv, hacc⟩, hreach⟩
    have hproj : ∀ {u w : Fin ((cfgBase M) ^ (2 * s + 1))},
        Relation.ReflTransGen (wordDigraph M input s).Adj u w →
        ∀ (hu : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) u.val))
          (hw : IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) w.val)),
          Relation.ReflTransGen (M.configDigraph input s).Adj
            (cfgDecode M input s _ hu) (cfgDecode M input s _ hw) := by
      intro u w h
      induction h with
      | refl => intro hu hw; exact .refl
      | @tail b d _ hbd ih =>
        intro hu hd
        rcases hbd with ⟨hb, hd', hstep⟩
        exact (ih hu hb).tail ((SpaceTM.configDigraph_adj M input s _ _).mpr hstep)
    have hinit_v :
        IsSpaceCfgWord M input s (cfgNatToWord M (2 * s + 1) (initCfgIdx M input s).val) := by
      change IsSpaceCfgWord M input s
        (cfgNatToWord M (2 * s + 1) (enc (M.initSpaceCfg input s)).val)
      rw [henc_word]; exact isSpaceCfgWord_cfgEncode M input s hlog (M.initSpaceCfg input s)
    have hinit_dec : cfgDecode M input s _ hinit_v = M.initSpaceCfg input s :=
      henc_dec (M.initSpaceCfg input s) hinit_v
    have hrc := hproj (Digraph.reaches_iff.mp hreach) hinit_v hv
    rw [hinit_dec] at hrc
    exact ⟨cfgDecode M input s _ hv, Digraph.reaches_iff.mpr hrc, hacc⟩

/-- Constant `cfgDepthConst M := 3 * Nat.clog 2 (cfgBase M)` governing the bit-width bound on
`wordDigraph M input s`. -/
@[expose] def cfgDepthConst (M : SpaceTM Bool) : ℕ := 3 * Nat.clog 2 (cfgBase M)

/-- Every machine `M : SpaceTM Bool` has `1 ≤ cfgDepthConst M`. -/
theorem one_le_cfgDepthConst (M : SpaceTM Bool) : 1 ≤ cfgDepthConst M := by
  have h1 : 1 ≤ Nat.clog 2 (cfgBase M) := by
    have h2 : 1 < cfgBase M := by have := two_le_cfgBase M; omega
    have := Nat.clog_pos (by decide : 1 < 2) h2
    omega
  rw [cfgDepthConst]; omega

/-- Vertex count bound `(cfgBase M) ^ (2 * s + 1) ≤ 2 ^ (cfgDepthConst M * s)` for all `1 ≤ s`. -/
theorem card_wordDigraph_le_two_pow (M : SpaceTM Bool) {s : ℕ} (hs : 1 ≤ s) :
    (cfgBase M) ^ (2 * s + 1) ≤ 2 ^ (cfgDepthConst M * s) := by
  have hB : cfgBase M ≤ 2 ^ Nat.clog 2 (cfgBase M) :=
    Nat.le_pow_clog (by decide : 1 < 2) (cfgBase M)
  calc (cfgBase M) ^ (2 * s + 1)
      ≤ (2 ^ Nat.clog 2 (cfgBase M)) ^ (2 * s + 1) := Nat.pow_le_pow_left hB _
    _ = 2 ^ (Nat.clog 2 (cfgBase M) * (2 * s + 1)) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ (cfgDepthConst M * s) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [cfgDepthConst]
        have hle : 2 * s + 1 ≤ 3 * s := by omega
        calc Nat.clog 2 (cfgBase M) * (2 * s + 1)
            ≤ Nat.clog 2 (cfgBase M) * (3 * s) := Nat.mul_le_mul_left _ hle
          _ = 3 * Nat.clog 2 (cfgBase M) * s := by ring

/-! ### Section 3: `CfgSym`, `CfgReg`, Tape Invariants, and `liftSimProg` -/

/-- Combined work-tape alphabet carrying both binary simulation symbols (`Sum.inl`) and
configuration cells (`Sum.inr`). -/
abbrev CfgSym (M : SpaceTM Bool) : Type := SimSym ⊕ CfgCell M

/-- Finite control register for configuration-word programs over `CfgSym M`: extends `SimReg`
with finite state/symbol latches and single-pass carry flags for step verification. -/
@[ext] structure CfgReg (M : SpaceTM Bool) : Type where
  /-- Embedded `SimReg` for lifted `BinaryTapePrimitives`/`BinaryTapeSubroutines` programs. -/
  sim : SimReg
  /-- Buffered configuration cell used during copies and comparisons. -/
  cellBuf : Option (CfgCell M)
  /-- Count of work-tape head markers seen in word `w₁` (saturated at `2`). -/
  h1Count : Fin 3
  /-- Count of work-tape head markers seen in word `w₂` (saturated at `2`). -/
  h2Count : Fin 3
  /-- First-word head control state seen at head position `j₁`. -/
  q1 : Option M.Q
  /-- Second-word head control state seen at head position `j₂`. -/
  q2 : Option M.Q
  /-- Work-tape symbol of `w₁` at head position `j₁`. -/
  w1AtHead : Option M.W
  /-- Work-tape symbol of `w₂` at head position `j₁`. -/
  w2AtHead : Option M.W
  /-- Buffered read-only input symbol `input[inPos₁]?`. -/
  inSym : Option Bool
  /-- Flag recording whether `w₁` and `w₂` agree on `work` at all indices `j ≠ j₁`. -/
  workAgree : Bool
  /-- Pending-relation code for work-head displacement `j₂ - j₁` (`0`: none seen yet, `1`: saw `h1`
  expecting `h2` next for `dW = right`, `2`: saw `h2` expecting `h1` next for `dW = left`,
  `3`: matched `dW = stay`, `4`: matched `dW = right`, `5`: matched `dW = left`, `6`: invalid). -/
  headRel : Fin 7
  /-- Flag recording `inPos₂ = inPos₁` (all `inBit`s agree). -/
  inEq : Bool
  /-- Flag recording whether `inPos₂ = inPos₁ + 1` still holds on the scanned prefix. -/
  inSuccOk : Bool
  /-- Ripple carry bit for checking `inPos₂ = inPos₁ + 1`. -/
  inSuccCarry : Bool
  /-- Flag recording whether `inPos₂ = inPos₁ - 1` (equivalently `inPos₁ = inPos₂ + 1`) holds. -/
  inPredOk : Bool
  /-- Ripple borrow/carry bit for checking `inPos₁ = inPos₂ + 1`. -/
  inPredCarry : Bool
  /-- Flag recording whether `inPos₁ = 0` (all `w₁.inBit`s are `false`). -/
  inZero1 : Bool
  /-- Flag recording whether `inPos₂ = 0` (all `w₂.inBit`s are `false`). -/
  inZero2 : Bool
  /-- Flag recording whether `inPos₁` is strictly below `input.length` (`inPos₁ ≤ input.length`). -/
  in1Valid : Bool
  /-- Flag recording whether `inPos₂ ≤ input.length`. -/
  in2Valid : Bool
  deriving DecidableEq

/-- Default initial `CfgReg M`. -/
@[expose] def CfgReg.init (M : SpaceTM Bool) : CfgReg M :=
  { sim := SimReg.init, cellBuf := none, h1Count := 0, h2Count := 0,
    q1 := none, q2 := none, w1AtHead := none, w2AtHead := none, inSym := none,
    workAgree := true, headRel := 0, inEq := true, inSuccOk := true, inSuccCarry := true,
    inPredOk := true, inPredCarry := true, inZero1 := true, inZero2 := true,
    in1Valid := true, in2Valid := true }

/-- Explicit `Fintype` instance on `CfgReg M`. -/
instance instFintypeCfgReg (M : SpaceTM Bool) : Fintype (CfgReg M) :=
  Fintype.ofEquiv
    (SimReg × Option (CfgCell M) × Fin 3 × Fin 3 × Option M.Q × Option M.Q ×
      Option M.W × Option M.W × Option Bool × Bool × Fin 7 ×
      Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool)
    ⟨fun t ↦
      ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
       t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
     fun r ↦
      (r.sim, r.cellBuf, r.h1Count, r.h2Count, r.q1, r.q2, r.w1AtHead, r.w2AtHead, r.inSym,
       r.workAgree, r.headRel, r.inEq, r.inSuccOk, r.inSuccCarry, r.inPredOk, r.inPredCarry,
       r.inZero1, r.inZero2, r.in1Valid, r.in2Valid),
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Tape `t` over `CfgSym M` holds open LSB-first binary bitlist `v` encoded via `Sum.inl`. -/
@[expose] def HasSimBinAt {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) (t : Fin k) (v : List Bool) : Prop :=
  s.workPos t = -1 ∧ s.work t = fun z ↦ (encodeBits v z).map Sum.inl

/-- Tape `t` over `CfgSym M` holds fenced LSB-first binary bitlist `v` encoded via `Sum.inl`. -/
@[expose] def HasSimFencedBinAt {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) (t : Fin k) (v : List Bool) : Prop :=
  s.workPos t = -1 ∧ s.work t = fun z ↦ (encodeFencedBits v z).map Sum.inl

/-- Fenced encoding of a configuration word `w : List (CfgCell M)` on `ℤ`: `.inl .sep` at `-1` and
`w.length`, `.inr w[j]` at `0 ≤ j < w.length`, and `none` elsewhere. -/
@[expose] def encodeCfgWord {M : SpaceTM Bool} (w : List (CfgCell M)) (z : ℤ) :
    Option (CfgSym M) :=
  if z = -1 ∨ z = (w.length : ℤ) then some (.inl .sep)
  else if hz : 0 ≤ z ∧ z < (w.length : ℤ) then some (.inr (w[z.toNat]'(by omega)))
  else none

lemma encodeCfgWord_sep_left {M : SpaceTM Bool} (w : List (CfgCell M)) :
    encodeCfgWord w (-1) = some (.inl .sep) := by
  simp [encodeCfgWord]

lemma encodeCfgWord_sep_right {M : SpaceTM Bool} (w : List (CfgCell M)) :
    encodeCfgWord w (w.length : ℤ) = some (.inl .sep) := by
  simp [encodeCfgWord]

lemma encodeCfgWord_nat {M : SpaceTM Bool} (w : List (CfgCell M)) {d : ℕ} (hd : d < w.length) :
    encodeCfgWord w (d : ℤ) = some (.inr (w[d]'hd)) := by
  dsimp only [encodeCfgWord]
  have h1 : ¬ ((d : ℤ) = -1 ∨ (d : ℤ) = (w.length : ℤ)) := by omega
  have h2 : 0 ≤ (d : ℤ) ∧ (d : ℤ) < (w.length : ℤ) := by omega
  simp only [h1, ↓reduceIte, h2]
  congr 2

lemma encodeCfgWord_ne_sep {M : SpaceTM Bool} (w : List (CfgCell M)) {d : ℕ} (hd : d < w.length) :
    encodeCfgWord w (d : ℤ) ≠ some (.inl .sep) := by
  rw [encodeCfgWord_nat w hd]; simp

lemma encodeCfgWord_none_of_gt {M : SpaceTM Bool} (w : List (CfgCell M)) {bound : ℕ}
    (hb : w.length + 1 ≤ bound) {z : ℤ} (hz : (bound : ℤ) < |z|) :
    encodeCfgWord w z = none := by
  dsimp only [encodeCfgWord]
  have h1 : ¬ (z = -1 ∨ z = (w.length : ℤ)) := by
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h2 : ¬ (0 ≤ z ∧ z < (w.length : ℤ)) := by
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  simp [h1, h2]

lemma encodeCfgWord_none_of_out {M : SpaceTM Bool} (w : List (CfgCell M)) {z : ℤ}
    (hz : z < -1 ∨ (w.length : ℤ) < z) :
    encodeCfgWord w z = none := by
  dsimp only [encodeCfgWord]
  have h1 : ¬ (z = -1 ∨ z = (w.length : ℤ)) := by omega
  have h2 : ¬ (0 ≤ z ∧ z < (w.length : ℤ)) := by omega
  simp [h1, h2]

lemma encodeCfgWord_of_mem {M : SpaceTM Bool} (w : List (CfgCell M)) {z : ℤ}
    (h0 : 0 ≤ z) (h1 : z < (w.length : ℤ)) :
    encodeCfgWord w z = some (.inr (w[z.toNat]'(by omega))) := by
  have hz : z = (z.toNat : ℤ) := by omega
  conv_lhs => rw [hz]
  exact encodeCfgWord_nat w (by omega)

/-- Tape `t` holds fenced configuration word `w` with head parked at the left sentinel `-1`. -/
@[expose] def HasCfgWordAt {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) (t : Fin k) (w : List (CfgCell M)) : Prop :=
  s.workPos t = -1 ∧ s.work t = encodeCfgWord w

/-- Project a `CfgSym M` tape state onto `SimSym` by keeping `.inl` symbols and treating `.inr`
configuration cells as `none`. -/
@[expose] def projSimTapeState {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) : TapeState k Bool SimSym input :=
  ⟨s.inPos, s.inPos_le,
   fun j z ↦ (s.work j z).bind (Sum.elim some (fun _ ↦ none)),
   s.workPos⟩

@[simp] lemma projSimTapeState_inPos {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) : (projSimTapeState s).inPos = s.inPos := rfl

@[simp] lemma projSimTapeState_workPos {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) (j : Fin k) :
    (projSimTapeState s).workPos j = s.workPos j := rfl

@[simp] lemma projSimTapeState_work {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (s : TapeState k Bool (CfgSym M) input) (j : Fin k) (z : ℤ) :
    (projSimTapeState s).work j z = (s.work j z).bind (Sum.elim some (fun _ ↦ none)) := rfl

/-- Lift any `SimSym` program verbatim into `RegProg (CfgReg M) k Bool (CfgSym M)`: it operates
on `.inl`-encoded `SimSym` tapes via `r.sim`, preserving all non-`sim` register fields and leaving
every `.inr` configuration cell untouched on tapes that `p` does not modify. -/
@[expose] def liftSimProg {M : SpaceTM Bool} {k : ℕ} :
    RegProg SimReg k Bool SimSym → RegProg (CfgReg M) k Bool (CfgSym M)
  | .skip => .skip
  | .act f => .act fun r a w ↦
      let wSub : Fin k → Option SimSym := fun j ↦ (w j).bind (Sum.elim some (fun _ ↦ none))
      let res := f r.sim a wSub
      ({ r with sim := res.1 },
       fun j ↦ match w j with
         | some (.inr c) => some (.inr c)
         | _ => (res.2.1 j).map Sum.inl,
       res.2.2.1, res.2.2.2)
  | .seq p₁ p₂ => .seq (liftSimProg p₁) (liftSimProg p₂)
  | .ite c p₁ p₂ => .ite
      (fun r a w ↦ c r.sim a fun j ↦ (w j).bind (Sum.elim some (fun _ ↦ none)))
      (liftSimProg p₁) (liftSimProg p₂)
  | .whileLoop c b => .whileLoop
      (fun r a w ↦ c r.sim a fun j ↦ (w j).bind (Sum.elim some (fun _ ↦ none)))
      (liftSimProg b)

private def liftSimLoc {M : SpaceTM Bool} {k : ℕ} :
    ∀ p : RegProg SimReg k Bool SimSym, p.Loc → (liftSimProg (M := M) p).Loc
  | .skip, q => Empty.elim q
  | .act _, () => ()
  | .seq p₁ _, .inl q => .inl (liftSimLoc p₁ q)
  | .seq _ p₂, .inr q => .inr (liftSimLoc p₂ q)
  | .ite _ _ _, .inl () => .inl ()
  | .ite _ p₁ _, .inr (.inl q) => .inr (.inl (liftSimLoc p₁ q))
  | .ite _ _ p₂, .inr (.inr q) => .inr (.inr (liftSimLoc p₂ q))
  | .whileLoop _ _, .inl () => .inl ()
  | .whileLoop _ b, .inr q => .inr (liftSimLoc b q)

private lemma liftSimProg_entry {M : SpaceTM Bool} {k : ℕ} (p : RegProg SimReg k Bool SimSym) :
    (liftSimProg (M := M) p).entry = p.entry.map (liftSimLoc p) := by
  induction p with
  | skip => rfl
  | act _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [liftSimProg, RegProg.entry_seq, ih₁, ih₂]
    cases p₁.entry <;> cases p₂.entry <;> rfl
  | ite _ _ _ => rfl
  | whileLoop _ _ => rfl

private lemma liftSimProg_stepLoc {M : SpaceTM Bool} {k : ℕ} (p : RegProg SimReg k Bool SimSym)
    (loc : p.Loc) (r : CfgReg M) (a : Option Bool) (w : Fin k → Option (CfgSym M)) :
    let wSub : Fin k → Option SimSym := fun j ↦ (w j).bind (Sum.elim some (fun _ ↦ none))
    let res := p.stepLoc loc r.sim a wSub
    (liftSimProg (M := M) p).stepLoc (liftSimLoc p loc) r a w =
      (res.1.map (liftSimLoc p), { r with sim := res.2.1 },
       fun j ↦ match w j with
         | some (.inr c) => some (.inr c)
         | _ => (res.2.2.1 j).map Sum.inl,
       res.2.2.2.1, res.2.2.2.2) := by
  induction p with
  | skip => exact Empty.elim loc
  | act _ => cases loc; rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    cases loc with
    | inl q₁ =>
      dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_seq_inl, RegProg.stepLoc_seq_inl, ih₁ q₁, liftSimProg_entry]
      dsimp only; generalize p₁.stepLoc q₁ r.sim a _ = res
      cases res.1 <;> cases p₂.entry <;> rfl
    | inr q₂ =>
      dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_seq_inr, RegProg.stepLoc_seq_inr, ih₂ q₂]
      dsimp only; generalize p₂.stepLoc q₂ r.sim a _ = res
      cases res.1 <;> rfl
  | ite c p₁ p₂ ih₁ ih₂ =>
    rcases loc with ⟨⟩ | (q₁ | q₂)
    · dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_ite_inl, RegProg.stepLoc_ite_inl, liftSimProg_entry, liftSimProg_entry]
      dsimp only
      have hnoop : (fun j : Fin k ↦ match w j with
          | some (.inr c') => some (.inr c')
          | _ => ((w j).bind (Sum.elim some fun _ ↦ none)).map Sum.inl) = w := by
        funext j; cases w j with
        | none => rfl
        | some x => cases x <;> rfl
      cases c r.sim a _
      · simp only [Bool.false_eq_true, ↓reduceIte, TapeAction.noop_apply, hnoop]
        cases p₂.entry <;> rfl
      · simp only [↓reduceIte, TapeAction.noop_apply, hnoop]
        cases p₁.entry <;> rfl
    · dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_ite_inr_inl, RegProg.stepLoc_ite_inr_inl, ih₁ q₁]
      dsimp only; generalize p₁.stepLoc q₁ r.sim a _ = res
      cases res.1 <;> rfl
    · dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_ite_inr_inr, RegProg.stepLoc_ite_inr_inr, ih₂ q₂]
      dsimp only; generalize p₂.stepLoc q₂ r.sim a _ = res
      cases res.1 <;> rfl
  | whileLoop c b ih =>
    rcases loc with ⟨⟩ | q
    · dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_whileLoop_inl, RegProg.stepLoc_whileLoop_inl, liftSimProg_entry]
      dsimp only
      have hnoop : (fun j : Fin k ↦ match w j with
          | some (.inr c') => some (.inr c')
          | _ => ((w j).bind (Sum.elim some fun _ ↦ none)).map Sum.inl) = w := by
        funext j; cases w j with
        | none => rfl
        | some x => cases x <;> rfl
      cases c r.sim a _
      · simp only [Bool.false_eq_true, ↓reduceIte, TapeAction.noop_apply, hnoop]; rfl
      · simp only [↓reduceIte, TapeAction.noop_apply, hnoop]
        cases b.entry <;> rfl
    · dsimp only [liftSimProg, liftSimLoc]
      rw [RegProg.stepLoc_whileLoop_inr, RegProg.stepLoc_whileLoop_inr, ih q]
      dsimp only; generalize b.stepLoc q r.sim a _ = res
      cases res.1 <;> rfl

private lemma option_bind_inl_map {M : SpaceTM Bool} (o : Option SimSym) :
    (o.map (Sum.inl : SimSym → CfgSym M)).bind (Sum.elim some (fun _ ↦ none)) = o := by
  cases o <;> rfl

private lemma projSimTapeState_usesSpace {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} (hs : s.UsesSpace bound) :
    (projSimTapeState s).UsesSpace bound := fun j ↦
  ⟨(hs j).1, fun z hz ↦ by simp [projSimTapeState, (hs j).2 z hz]⟩

/-- Generic lifting theorem for `liftSimProg`: if `p` executes on `projSimTapeState s₁'` to
`s₂` while modifying only tapes in `mask` (each of which holds pure `.inl` symbols in `s₁'`), then
`liftSimProg p` executes on `s₁'` preserving all non-`mask` tapes and all non-`sim` fields of
`CfgReg M`. -/
theorem exec_liftSimProg {M : SpaceTM Bool} {k : ℕ} {p : RegProg SimReg k Bool SimSym}
    {input : List Bool} {r₁ r₂ : SimReg} {s₁' : TapeState k Bool (CfgSym M) input}
    {s₂ : TapeState k Bool SimSym input} {steps bound : ℕ}
    (hs₁' : s₁'.UsesSpace bound)
    (he : p.Exec input (r₁, projSimTapeState s₁') (r₂, s₂) steps bound)
    (mask : Fin k → Prop) [DecidablePred mask]
    (hmask_step : ∀ (loc : p.Loc) (r : SimReg) (a : Option Bool) (w : Fin k → Option SimSym)
      (j : Fin k), ¬ mask j →
        (p.stepLoc loc r a w).2.2.1 j = w j ∧ (p.stepLoc loc r a w).2.2.2.2 j = .stay)
    (hw_in : ∀ j : Fin k, mask j → ∀ z : ℤ, ∃ o : Option SimSym, s₁'.work j z = o.map Sum.inl)
    {r₀ : CfgReg M} (hr₀ : r₀.sim = r₁) :
    let s₂' : TapeState k Bool (CfgSym M) input :=
      ⟨s₂.inPos, s₂.inPos_le,
       fun j z ↦ if mask j then (s₂.work j z).map Sum.inl else s₁'.work j z,
       fun j ↦ if mask j then s₂.workPos j else s₁'.workPos j⟩
    (liftSimProg (M := M) p).Exec input (r₀, s₁') ({ r₀ with sim := r₂ }, s₂') steps bound ∧
      s₂'.UsesSpace bound := by
  intro s₂'
  let embed : Option p.Loc × RegState SimReg k Bool SimSym input →
      Option (liftSimProg (M := M) p).Loc × RegState (CfgReg M) k Bool (CfgSym M) input :=
    fun st ↦
      (st.1.map (liftSimLoc p), { r₀ with sim := st.2.1 },
       ⟨st.2.2.inPos, st.2.2.inPos_le,
        fun j z ↦ if mask j then (st.2.2.work j z).map Sum.inl else s₁'.work j z,
        fun j ↦ if mask j then st.2.2.workPos j else s₁'.workPos j⟩)
  have hembed_sp : ∀ st : Option p.Loc × RegState SimReg k Bool SimSym input,
      st.2.2.UsesSpace bound → (embed st).2.2.UsesSpace bound := fun st hst j ↦ by
    by_cases hj : mask j
    · refine ⟨by simpa [embed, hj] using (hst j).1, fun z hz ↦ ?_⟩
      simp [embed, hj, (hst j).2 z hz]
    · refine ⟨by simpa [embed, hj] using (hs₁' j).1, fun z hz ↦ ?_⟩
      simp [embed, hj, (hs₁' j).2 z hz]
  have hembed_proj : ∀ st : Option p.Loc × RegState SimReg k Bool SimSym input,
      (∀ j : Fin k, ¬ mask j →
        st.2.2.work j = (projSimTapeState s₁').work j ∧ st.2.2.workPos j = s₁'.workPos j) →
      (fun j ↦ ((embed st).2.2.work j ((embed st).2.2.workPos j)).bind
          (Sum.elim some (fun _ ↦ none))) =
        fun j ↦ st.2.2.work j (st.2.2.workPos j) := fun st hout ↦ by
    funext j
    by_cases hj : mask j
    · simp only [embed, hj, ↓reduceIte]
      exact option_bind_inl_map _
    · simp only [embed, hj, ↓reduceIte]
      rw [(hout j hj).1, (hout j hj).2]; rfl
  have hs₁_eq : embed (p.entry, r₁, projSimTapeState s₁') =
      ((liftSimProg (M := M) p).entry, r₀, s₁') := by
    refine Prod.ext (liftSimProg_entry p).symm (Prod.ext ?_ ?_)
    · cases r₀; cases hr₀; rfl
    · dsimp only [embed]
      apply TapeState.ext
      · rfl
      · funext j z; by_cases hj : mask j
        · simp only [hj, ↓reduceIte, projSimTapeState]
          rcases hw_in j hj z with ⟨o, ho⟩
          rw [ho, option_bind_inl_map]
        · simp [hj]
      · funext j; by_cases hj : mask j <;> simp [hj, projSimTapeState]
  have htrace : ∀ (n : ℕ) (st : Option p.Loc × RegState SimReg k Bool SimSym input),
      Relation.ReachesExact (p.StepWithin input bound) n
        (p.entry, r₁, projSimTapeState s₁') st →
      (∀ j : Fin k, ¬ mask j →
        st.2.2.work j = (projSimTapeState s₁').work j ∧ st.2.2.workPos j = s₁'.workPos j) ∧
      Relation.ReachesExact ((liftSimProg (M := M) p).StepWithin input bound) n
        (embed (p.entry, r₁, projSimTapeState s₁')) (embed st) ∧
      (n = 0 → st = (p.entry, r₁, projSimTapeState s₁')) ∧
      (0 < n → st.2.2.UsesSpace bound) := by
    intro n; induction n with
    | zero =>
      intro st hre
      obtain rfl := (Relation.reachesExact_zero _ _ _).mp hre
      exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, (Relation.reachesExact_zero _ _ _).mpr rfl, fun _ ↦ rfl,
        fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    | succ n ih =>
      intro st hre
      rcases (Relation.reachesExact_succ_right _ _ _ _).mp hre with ⟨mid, hmid, hstep⟩
      rcases ih mid hmid with ⟨hout_m, hre_m, _, _⟩
      rcases hstep with ⟨ha, hb, loc, hloc, hst⟩
      have hout_b : ∀ j : Fin k, ¬ mask j →
          st.2.2.work j = (projSimTapeState s₁').work j ∧ st.2.2.workPos j = s₁'.workPos j := by
        intro j hj
        have hloc_stay := hmask_step loc mid.2.1 (input[mid.2.2.inPos]?)
          (fun i ↦ mid.2.2.work i (mid.2.2.workPos i)) j hj
        subst hst
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hloc_stay.1, Function.update_eq_self, (hout_m j hj).1]
        · dsimp only
          rw [hloc_stay.2, HeadMove.toInt_stay, add_zero, (hout_m j hj).2]
      refine ⟨hout_b, hre_m.tail ?_, fun h ↦ by omega, fun _ ↦ hb⟩
      refine ⟨hembed_sp mid ha, hembed_sp st hb, liftSimLoc p loc, by simp [embed, hloc], ?_⟩
      have hsl := liftSimProg_stepLoc (M := M) p loc { r₀ with sim := mid.2.1 }
        (input[mid.2.2.inPos]?) (fun j ↦ (embed mid).2.2.work j ((embed mid).2.2.workPos j))
      rw [hembed_proj mid hout_m] at hsl
      dsimp only [embed] at hsl ⊢
      simp only [hsl]
      subst hst
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      apply TapeState.ext
      · rfl
      · funext j z
        by_cases hj : mask j
        · simp only [hj, ↓reduceIte]
          by_cases hz : z = mid.2.2.workPos j
          · subst hz
            rw [Function.update_self, Function.update_self]
            cases mid.2.2.work j (mid.2.2.workPos j) <;> rfl
          · rw [Function.update_of_ne hz, Function.update_of_ne hz]
        · simp only [hj, ↓reduceIte]
          have hstay := hmask_step loc mid.2.1 (input[mid.2.2.inPos]?)
            (fun i ↦ mid.2.2.work i (mid.2.2.workPos i)) j hj
          have hself : (match s₁'.work j (s₁'.workPos j) with
              | some (.inr c) => some (.inr c)
              | _ => ((p.stepLoc loc mid.2.1 input[mid.2.2.inPos]?
                  (fun i ↦ mid.2.2.work i (mid.2.2.workPos i))).2.2.1 j).map Sum.inl) =
              s₁'.work j (s₁'.workPos j) := by
            rw [hstay.1, (hout_m j hj).1, (hout_m j hj).2]
            dsimp only [projSimTapeState]
            cases s₁'.work j (s₁'.workPos j) with
            | none => rfl
            | some x => cases x <;> rfl
          rw [hself, Function.update_eq_self]
      · funext j
        by_cases hj : mask j
        · simp [hj]
        · have hstay := hmask_step loc mid.2.1 (input[mid.2.2.inPos]?)
            (fun i ↦ mid.2.2.work i (mid.2.2.workPos i)) j hj
          simp [hj, hstay.2]
  rcases htrace steps (none, r₂, s₂) he with ⟨_, hre_end, h0, hpos⟩
  rw [hs₁_eq] at hre_end
  have hs₂'_sp : s₂'.UsesSpace bound := by
    cases steps with
    | zero =>
      have heq := h0 rfl
      have hs₂_eq : s₂ = projSimTapeState s₁' := congrArg (fun x ↦ x.2.2) heq
      have hs2_sp : s₂.UsesSpace bound := hs₂_eq ▸ projSimTapeState_usesSpace hs₁'
      exact hembed_sp (none, r₂, s₂) hs2_sp
    | succ n =>
      exact hembed_sp (none, r₂, s₂) (hpos (Nat.succ_pos n))
  exact ⟨hre_end, hs₂'_sp⟩

/-! ### Section 4: Helper Lemmas for Lifting Standard Binary Primitives -/

private lemma actOne_mask_step {σ : Type} {k : ℕ} {αΓ Γ : Type} (i : Fin k)
    (g : σ → Option Γ → σ × Option Γ × HeadMove) (loc : (RegProg.actOne (αΓ := αΓ) i g).Loc)
    (r : σ) (a : Option αΓ) (w : Fin k → Option Γ) (j : Fin k) (hj : j ≠ i) :
    ((RegProg.actOne i g).stepLoc loc r a w).2.2.1 j = w j ∧
    ((RegProg.actOne i g).stepLoc loc r a w).2.2.2.2 j = .stay := by
  cases loc
  constructor
  · exact Function.update_of_ne hj _ w
  · exact Function.update_of_ne hj _ (fun _ ↦ HeadMove.stay)

private lemma stepLoc_mask_of_seq {σ : Type} {k : ℕ} {αΓ Γ : Type}
    {p₁ p₂ : RegProg σ k αΓ Γ} {mask : Fin k → Prop}
    (h₁ : ∀ loc r a w j, ¬ mask j →
      (p₁.stepLoc loc r a w).2.2.1 j = w j ∧ (p₁.stepLoc loc r a w).2.2.2.2 j = .stay)
    (h₂ : ∀ loc r a w j, ¬ mask j →
      (p₂.stepLoc loc r a w).2.2.1 j = w j ∧ (p₂.stepLoc loc r a w).2.2.2.2 j = .stay) :
    ∀ loc r a w j, ¬ mask j →
      ((p₁.seq p₂).stepLoc loc r a w).2.2.1 j = w j ∧
      ((p₁.seq p₂).stepLoc loc r a w).2.2.2.2 j = .stay := by
  rintro (q₁ | q₂) r a w j hj
  · exact h₁ q₁ r a w j hj
  · exact h₂ q₂ r a w j hj

private lemma stepLoc_mask_of_ite {σ : Type} {k : ℕ} {αΓ Γ : Type}
    {c : RegTapeTest σ k αΓ Γ} {p₁ p₂ : RegProg σ k αΓ Γ} {mask : Fin k → Prop}
    (h₁ : ∀ loc r a w j, ¬ mask j →
      (p₁.stepLoc loc r a w).2.2.1 j = w j ∧ (p₁.stepLoc loc r a w).2.2.2.2 j = .stay)
    (h₂ : ∀ loc r a w j, ¬ mask j →
      (p₂.stepLoc loc r a w).2.2.1 j = w j ∧ (p₂.stepLoc loc r a w).2.2.2.2 j = .stay) :
    ∀ loc r a w j, ¬ mask j →
      ((RegProg.ite c p₁ p₂).stepLoc loc r a w).2.2.1 j = w j ∧
      ((RegProg.ite c p₁ p₂).stepLoc loc r a w).2.2.2.2 j = .stay := by
  rintro (⟨⟩ | (q₁ | q₂)) r a w j hj
  · exact ⟨rfl, rfl⟩
  · exact h₁ q₁ r a w j hj
  · exact h₂ q₂ r a w j hj

private lemma stepLoc_mask_of_while {σ : Type} {k : ℕ} {αΓ Γ : Type}
    {c : RegTapeTest σ k αΓ Γ} {b : RegProg σ k αΓ Γ} {mask : Fin k → Prop}
    (hb : ∀ loc r a w j, ¬ mask j →
      (b.stepLoc loc r a w).2.2.1 j = w j ∧ (b.stepLoc loc r a w).2.2.2.2 j = .stay) :
    ∀ loc r a w j, ¬ mask j →
      ((RegProg.whileLoop c b).stepLoc loc r a w).2.2.1 j = w j ∧
      ((RegProg.whileLoop c b).stepLoc loc r a w).2.2.2.2 j = .stay := by
  rintro (⟨⟩ | q) r a w j hj
  · exact ⟨rfl, rfl⟩
  · exact hb q r a w j hj

lemma hasSimBinAt_proj {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s : TapeState k Bool (CfgSym M) input} {t : Fin k} {v : List Bool}
    (h : HasSimBinAt s t v) : HasBinAt (projSimTapeState s) t v := by
  refine ⟨h.1, ?_⟩
  funext z
  simp only [projSimTapeState, h.2]
  exact option_bind_inl_map _

lemma hasSimFencedBinAt_proj {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s : TapeState k Bool (CfgSym M) input} {t : Fin k} {v : List Bool}
    (h : HasSimFencedBinAt s t v) : HasFencedBinAt (projSimTapeState s) t v := by
  refine ⟨h.1, ?_⟩
  funext z
  simp only [projSimTapeState, h.2]
  exact option_bind_inl_map _

/-- Lifted execution of `initSepBin` on a blank tape `t` over `CfgSym M`. -/
theorem exec_lift_initSepBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} (hb : 1 ≤ bound)
    (hs : s.UsesSpace bound) (htp : s.workPos t = 0) (htw : s.work t = fun _ ↦ none) :
    ∃ s' : TapeState k Bool (CfgSym M) input,
      (liftSimProg (M := M) (initSepBin t)).Exec input (r, s) (r, s') 2 bound ∧
      HasSimBinAt s' t [] ∧ OnlyModifies t s s' ∧ s'.UsesSpace bound := by
  have hsim := exec_initSepBin t (r := r.sim) hb (projSimTapeState_usesSpace hs) htp
    (by funext z; simp [projSimTapeState, htw])
  rcases hsim with ⟨s₂, he₂, hbin₂, hmod₂, _⟩
  have hmask : ∀ loc r' a w j, ¬ (j = t) →
      ((initSepBin t).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((initSepBin t).stepLoc loc r' a w).2.2.2.2 j = .stay :=
    stepLoc_mask_of_seq (fun loc r' a w j hj ↦ actOne_mask_step t _ loc r' a w j hj)
      (fun loc r' a w j hj ↦ actOne_mask_step t _ loc r' a w j hj)
  rcases exec_liftSimProg (M := M) hs he₂ (fun j ↦ j = t) hmask
      (fun j hj z ↦ by subst hj; exact ⟨none, by rw [htw]; rfl⟩) rfl with ⟨he', hsp'⟩
  refine ⟨_, by simpa using he', ⟨by simp [hbin₂.1], by funext z; simp [hbin₂.2]⟩,
    ⟨hmod₂.1, fun j hj ↦ ⟨by funext z; simp [hj], by simp [hj]⟩⟩, hsp'⟩

/-- Lifted execution of `copyBin` on `CfgSym M` tapes (`src ≠ dst`). -/
theorem exec_lift_copyBin {M : SpaceTM Bool} {k : ℕ} (src dst : Fin k) (hne : src ≠ dst)
    {input : List Bool} {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input}
    {bound : ℕ} {u : List Bool} (hb : max 1 u.length ≤ bound) (hs : s.UsesSpace bound)
    (hsrc : HasSimBinAt s src u) (hdst : HasSimBinAt s dst []) :
    ∃ s' : TapeState k Bool (CfgSym M) input, ∃ steps : ℕ,
      (liftSimProg (M := M) (copyBin src dst)).Exec input (r, s) (r, s') steps bound ∧
      HasSimBinAt s' src u ∧ HasSimBinAt s' dst u ∧ OnlyModifies₂ src dst s s' ∧
      s'.UsesSpace bound := by
  rcases exec_copyBin src dst hne (r := r.sim) hb (projSimTapeState_usesSpace hs)
      (hasSimBinAt_proj hsrc) (hasSimBinAt_proj hdst) with
    ⟨s₂, steps, he₂, _, hsrc₂, hdst₂, hmod₂, _⟩
  have hmask : ∀ loc r' a w j, ¬ (j = src ∨ j = dst) →
      ((copyBin src dst).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((copyBin src dst).stepLoc loc r' a w).2.2.2.2 j = .stay := by
    refine stepLoc_mask_of_seq ?_ (stepLoc_mask_of_seq (stepLoc_mask_of_while ?_)
      (stepLoc_mask_of_seq (stepLoc_mask_of_while ?_) (stepLoc_mask_of_while ?_)))
    · intro loc r' a w j hj; cases loc
      exact ⟨rfl, ite_eq_right hj⟩
    · intro loc r' a w j hj; cases loc
      have hjd : j ≠ dst := fun h ↦ hj (Or.inr h)
      exact ⟨Function.update_of_ne hjd _ _, ite_eq_right hj⟩
    · intro loc r' a w j hj
      exact actOne_mask_step src _ loc r' a w j (fun h ↦ hj (Or.inl h))
    · intro loc r' a w j hj
      exact actOne_mask_step dst _ loc r' a w j (fun h ↦ hj (Or.inr h))
  rcases exec_liftSimProg (M := M) hs he₂ (fun j ↦ j = src ∨ j = dst) hmask
      (fun j hj z ↦ by
        rcases hj with rfl | rfl
        · exact ⟨encodeBits u z, congrFun hsrc.2 z⟩
        · exact ⟨encodeBits [] z, congrFun hdst.2 z⟩) rfl with ⟨he', hsp'⟩
  refine ⟨_, steps, by simpa using he',
    ⟨by simp [hsrc₂.1], by funext z; simp [hsrc₂.2]⟩,
    ⟨by simp [hdst₂.1], by funext z; simp [hdst₂.2]⟩,
    ⟨hmod₂.1, fun j hj1 hj2 ↦ ⟨by funext z; simp [hj1, hj2], by simp [hj1, hj2]⟩⟩, hsp'⟩

/-- Lifted execution of `clearBin` on a `CfgSym M` tape. -/
theorem exec_lift_clearBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} {v : List Bool}
    (hb : max 1 v.length ≤ bound) (hs : s.UsesSpace bound) (hv : HasSimBinAt s t v) :
    ∃ s' : TapeState k Bool (CfgSym M) input, ∃ steps : ℕ,
      (liftSimProg (M := M) (clearBin t)).Exec input (r, s) (r, s') steps bound ∧
      HasSimBinAt s' t [] ∧ OnlyModifies t s s' ∧ s'.UsesSpace bound := by
  rcases exec_clearBin t (r := r.sim) hb (projSimTapeState_usesSpace hs)
      (hasSimBinAt_proj hv) with ⟨s₂, steps, he₂, _, hbin₂, hmod₂, _⟩
  have hmask : ∀ loc r' a w j, ¬ (j = t) →
      ((clearBin t).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((clearBin t).stepLoc loc r' a w).2.2.2.2 j = .stay :=
    stepLoc_mask_of_seq (actOne_mask_step t _)
      (stepLoc_mask_of_seq (stepLoc_mask_of_while (actOne_mask_step t _))
        (stepLoc_mask_of_while (actOne_mask_step t _)))
  rcases exec_liftSimProg (M := M) hs he₂ (fun j ↦ j = t) hmask
      (fun j hj z ↦ by subst hj; exact ⟨encodeBits v z, congrFun hv.2 z⟩) rfl with ⟨he', hsp'⟩
  refine ⟨_, steps, by simpa using he', ⟨by simp [hbin₂.1], by funext z; simp [hbin₂.2]⟩,
    ⟨hmod₂.1, fun j hj ↦ ⟨by funext z; simp [hj], by simp [hj]⟩⟩, hsp'⟩

/-- Lifted execution of `decOrZeroBin` on a `CfgSym M` tape. -/
theorem exec_lift_decOrZeroBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} {v : List Bool}
    (hb : max 1 v.length ≤ bound) (hs : s.UsesSpace bound) (hv : HasSimBinAt s t v) :
    ∃ s' : TapeState k Bool (CfgSym M) input, ∃ steps : ℕ,
      (liftSimProg (M := M) (decOrZeroBin t)).Exec input (r, s)
        ({ r with sim := { r.sim with ok := decide (0 < bitsVal v) } }, s') steps bound ∧
      HasSimBinAt s' t (if 0 < bitsVal v then decBits v else v) ∧
      OnlyModifies t s s' ∧ s'.UsesSpace bound := by
  rcases exec_decOrZeroBin t (r := r.sim) hb (projSimTapeState_usesSpace hs)
      (hasSimBinAt_proj hv) with ⟨s₂, steps, he₂, _, _, hbin₂, hmod₂, _⟩
  have hmask : ∀ loc r' a w j, ¬ (j = t) →
      ((decOrZeroBin t).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((decOrZeroBin t).stepLoc loc r' a w).2.2.2.2 j = .stay :=
    stepLoc_mask_of_seq (actOne_mask_step t _)
      (stepLoc_mask_of_seq (stepLoc_mask_of_while (actOne_mask_step t _))
        (stepLoc_mask_of_ite
          (stepLoc_mask_of_seq (actOne_mask_step t _)
            (stepLoc_mask_of_while (actOne_mask_step t _)))
          (stepLoc_mask_of_seq (actOne_mask_step t _)
            (stepLoc_mask_of_while (actOne_mask_step t _)))))
  rcases exec_liftSimProg (M := M) hs he₂ (fun j ↦ j = t) hmask
      (fun j hj z ↦ by subst hj; exact ⟨encodeBits v z, congrFun hv.2 z⟩) rfl with ⟨he', hsp'⟩
  refine ⟨_, steps, he', ⟨by simp [hbin₂.1], by funext z; simp [hbin₂.2]⟩,
    ⟨hmod₂.1, fun j hj ↦ ⟨by funext z; simp [hj], by simp [hj]⟩⟩, hsp'⟩

/-- Lifted execution of `incBin` on a `CfgSym M` tape. -/
theorem exec_lift_incBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} {v : List Bool}
    (hb : max 1 (incBits v).length ≤ bound) (hs : s.UsesSpace bound) (hv : HasSimBinAt s t v) :
    ∃ s' : TapeState k Bool (CfgSym M) input, ∃ steps : ℕ,
      (liftSimProg (M := M) (incBin t)).Exec input (r, s) (r, s') steps bound ∧
      HasSimBinAt s' t (incBits v) ∧ OnlyModifies t s s' ∧ s'.UsesSpace bound := by
  rcases exec_incBin t (r := r.sim) hb (projSimTapeState_usesSpace hs)
      (hasSimBinAt_proj hv) with ⟨s₂, steps, he₂, _, _, hbin₂, hmod₂, _⟩
  have hmask : ∀ loc r' a w j, ¬ (j = t) →
      ((incBin t).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((incBin t).stepLoc loc r' a w).2.2.2.2 j = .stay :=
    stepLoc_mask_of_seq (actOne_mask_step t _)
      (stepLoc_mask_of_seq (stepLoc_mask_of_while (actOne_mask_step t _))
        (stepLoc_mask_of_seq (actOne_mask_step t _) (stepLoc_mask_of_while (actOne_mask_step t _))))
  rcases exec_liftSimProg (M := M) hs he₂ (fun j ↦ j = t) hmask
      (fun j hj z ↦ by subst hj; exact ⟨encodeBits v z, congrFun hv.2 z⟩) rfl with ⟨he', hsp'⟩
  refine ⟨_, steps, by simpa using he', ⟨by simp [hbin₂.1], by funext z; simp [hbin₂.2]⟩,
    ⟨hmod₂.1, fun j hj ↦ ⟨by funext z; simp [hj], by simp [hj]⟩⟩, hsp'⟩

end PaperLib.Computability.SchaeferHolantKernel
