/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.Symmetry

import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Self-Delimiting Binary String and Natural-Number Prefix Codes

This module constructs primitive recursive, self-delimiting binary prefix codes with unary and
logarithmic length headers, streaming and whole-word decoders, constructive equivalences onto code
ranges, and Kraft sum bounds under standard Lean axioms.

## Main declarations

- `PaperLib.primrec_natBits`: `Nat.bits` is primitive recursive.
- `PaperLib.tsum_ennreal_two_inv_pow_length_le_one_of_injective`,
  `PaperLib.tsum_real_two_inv_pow_length_le_one_of_injective`,
  `PaperLib.summable_real_two_inv_pow_length_of_injective`: indexed Kraft inequalities and
  summability for injective prefix-free codeword maps.
- `PaperLib.natAsStringSelfDelim`, `PaperLib.decodeNatAsStringSelfDelim`,
  `PaperLib.natAsStringSelfDelimEquivRange`, `PaperLib.selfDelimRangeEquivListBool`:
  unary-header self-delimiting natural-number code `selfDelim (natAsString n)` ($0^n 1 0^n$),
  contrasted with `PaperLib.not_isPrefixFree_range_natAsString`.
- `PaperLib.logSelfDelim`, `PaperLib.decodeLogSelfDelimStep`, `PaperLib.decodeLogSelfDelim`,
  `PaperLib.logSelfDelimEquivRange`: logarithmic-overhead self-delimiting binary string code
  `pairStrings s.length.bits s` of bit-length at most `|s| + 2 ⌊log₂ |s|⌋ + 3`.
- `PaperLib.logNatPrefixCode`, `PaperLib.decodeLogNatStep`, `PaperLib.logNatEquivRange`:
  iterated-logarithmic natural-number prefix code `logSelfDelim n.bits`.
- `PaperLib.paddedPrefixWord`, `PaperLib.decodePaddedPrefixWordStep`: self-delimiting fixed-width
  binary-padded words `pairStrings k.bits (padBits k n)`.
-/

public section

namespace PaperLib

open Computability InformationTheory Encodable
open scoped ENNReal

section GeneralKraftAndBits

private lemma nat_bits_step_eq (n : ℕ) :
    n.bits = if n = 0 then [] else decide (n % 2 = 1) :: (n / 2).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h _ =>
    rw [Nat.bits_append_bit m b h]
    cases b
    · have hm0 : m ≠ 0 := fun hm ↦ by subst hm; exact absurd (h rfl) (by decide)
      simp [Nat.bit, hm0]
    · change true :: m.bits = if 2 * m + 1 = 0 then [] else
        decide ((2 * m + 1) % 2 = 1) :: ((2 * m + 1) / 2).bits
      rw [ite_eq_right_iff.mpr (by omega), decide_eq_true (by omega),
        show (2 * m + 1) / 2 = m by omega]

/-- Binary little-endian digit expansion `Nat.bits` is primitive recursive. -/
theorem primrec_natBits : Primrec Nat.bits := by
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ n.bits)
    (g := fun _ L ↦
      some (if L.length = 0 then [] else decide (L.length % 2 = 1) :: L.getD (L.length / 2) []))
    (Primrec.option_some.comp (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.eq.decide.comp
          (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 1))
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))))))
    (fun _ n ↦ by
      simp only [List.length_map, List.length_range]
      by_cases hn : n = 0
      · simp [hn]
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two
        have hget : ((List.range n).map Nat.bits).getD (n / 2) [] = (n / 2).bits := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]; simp
        rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), hget, Option.some.injEq,
          nat_bits_step_eq n, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)])
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Indexed Kraft inequality in `ℝ≥0∞` for any injective map with prefix-free range. -/
theorem tsum_ennreal_two_inv_pow_length_le_one_of_injective {ι : Type*} {f : ι → List Bool}
    (hinj : Function.Injective f) (hpf : IsPrefixFree (Set.range f)) :
    (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (f i).length) ≤ 1 := by
  let e : ι ≃ Set.range f := Equiv.ofInjective f hinj
  have hsum : (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (f i).length) =
      ∑' u : Set.range f, (2 : ℝ≥0∞)⁻¹ ^ u.1.length := by
    rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp [e]
  rw [hsum]
  exact hpf.tsum_ennreal_two_inv_pow_length_le_one

/-- Indexed Kraft inequality in `ℝ` for any injective map with prefix-free range. -/
theorem tsum_real_two_inv_pow_length_le_one_of_injective {ι : Type*} {f : ι → List Bool}
    (hinj : Function.Injective f) (hpf : IsPrefixFree (Set.range f)) :
    (∑' i : ι, (2 : ℝ)⁻¹ ^ (f i).length) ≤ 1 := by
  let e : ι ≃ Set.range f := Equiv.ofInjective f hinj
  have hsum : (∑' i : ι, (2 : ℝ)⁻¹ ^ (f i).length) =
      ∑' u : Set.range f, (2 : ℝ)⁻¹ ^ u.1.length := by
    rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp [e]
  rw [hsum]
  exact hpf.tsum_two_inv_pow_length_le_one

/-- Summability in `ℝ` of `2^{-|f i|}` for any injective map with prefix-free range. -/
theorem summable_real_two_inv_pow_length_of_injective {ι : Type*} {f : ι → List Bool}
    (hinj : Function.Injective f) (hpf : IsPrefixFree (Set.range f)) :
    Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ (f i).length) := by
  let e : ι ≃ Set.range f := Equiv.ofInjective f hinj
  have hs : Summable (fun u : Set.range f ↦ (2 : ℝ)⁻¹ ^ u.1.length) :=
    hpf.summable_two_inv_pow_length
  have hs' := hs.comp_injective e.injective
  refine hs'.congr fun i ↦ ?_
  simp [e]

end GeneralKraftAndBits

section UnarySelfDelimiting

/-- Self-delimiting unary binary codeword `selfDelim (natAsString n)` ($0^n 1 0^n$) for `n : ℕ`. -/
def natAsStringSelfDelim (n : ℕ) : List Bool :=
  selfDelim (natAsString n)

/-- Definitional unfolding of `natAsStringSelfDelim`. -/
lemma natAsStringSelfDelim_def (n : ℕ) :
    natAsStringSelfDelim n = selfDelim (natAsString n) := by rfl

/-- `natAsStringSelfDelim 0` equals `[true]`. -/
@[simp, grind =]
lemma natAsStringSelfDelim_zero : natAsStringSelfDelim 0 = [true] := by rfl

/-- `natAsStringSelfDelim n` equals `encodeWithIndex n (natAsString n)`. -/
lemma natAsStringSelfDelim_eq_encodeWithIndex (n : ℕ) :
    natAsStringSelfDelim n = encodeWithIndex n (natAsString n) := by
  simp [natAsStringSelfDelim_def, selfDelim_def]

/-- Exact bit-length `2 * n + 1` of `natAsStringSelfDelim n`. -/
@[simp, grind =]
lemma length_natAsStringSelfDelim (n : ℕ) :
    (natAsStringSelfDelim n).length = 2 * n + 1 := by
  simp [natAsStringSelfDelim_def]

/-- `natAsStringSelfDelim` is injective on `ℕ`. -/
theorem natAsStringSelfDelim_injective : Function.Injective natAsStringSelfDelim := by
  intro m n h
  have hlen := congr_arg List.length h
  simp only [length_natAsStringSelfDelim] at hlen
  omega

/-- Two codewords `natAsStringSelfDelim m` and `natAsStringSelfDelim n` coincide iff `m = n`. -/
@[simp, grind =]
lemma natAsStringSelfDelim_inj {m n : ℕ} :
    natAsStringSelfDelim m = natAsStringSelfDelim n ↔ m = n :=
  natAsStringSelfDelim_injective.eq_iff

/-- `natAsStringSelfDelim` is primitive recursive. -/
theorem primrec_natAsStringSelfDelim : Primrec natAsStringSelfDelim :=
  primrec_selfDelim.comp primrec_natAsString

/-- The image `Set.range natAsStringSelfDelim` is prefix-free. -/
theorem isPrefixFree_range_natAsStringSelfDelim :
    IsPrefixFree (Set.range natAsStringSelfDelim) :=
  isPrefixFree_range_selfDelim.anti <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨natAsString n, rfl⟩

/-- Raw unary words `Set.range natAsString` do not form a prefix-free code. -/
theorem not_isPrefixFree_range_natAsString : ¬ IsPrefixFree (Set.range natAsString) := by
  intro h
  have h01 : natAsString 0 = natAsString 1 :=
    h (natAsString 0) ⟨0, rfl⟩ (natAsString 1) ⟨1, rfl⟩ List.nil_prefix
  have hlen := congr_arg List.length h01
  simp at hlen

/-- Partial parser for `natAsStringSelfDelim`, decoding via `decodeSelfDelim` and verifying that
the decoded string is a canonical unary word `natAsString s.length`. -/
def decodeNatAsStringSelfDelim (u : List Bool) : Option ℕ :=
  match decodeSelfDelim u with
  | none => none
  | some s => if s = natAsString s.length then some s.length else none

/-- Definitional unfolding of `decodeNatAsStringSelfDelim`. -/
lemma decodeNatAsStringSelfDelim_def (u : List Bool) :
    decodeNatAsStringSelfDelim u =
      match decodeSelfDelim u with
      | none => none
      | some s => if s = natAsString s.length then some s.length else none := by rfl

/-- `decodeNatAsStringSelfDelim` inverts `natAsStringSelfDelim`. -/
@[simp, grind =]
lemma decodeNatAsStringSelfDelim_natAsStringSelfDelim (n : ℕ) :
    decodeNatAsStringSelfDelim (natAsStringSelfDelim n) = some n := by
  simp [decodeNatAsStringSelfDelim_def, natAsStringSelfDelim_def]

/-- Exact characterization of `decodeNatAsStringSelfDelim u = some n`. -/
lemma decodeNatAsStringSelfDelim_eq_some_iff {u : List Bool} {n : ℕ} :
    decodeNatAsStringSelfDelim u = some n ↔ u = natAsStringSelfDelim n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeNatAsStringSelfDelim_def] at h
  rcases hd : decodeSelfDelim u with _ | s
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hs
    simp only [Option.some.injEq] at h
    subst h
    rw [natAsStringSelfDelim_def, ← hs]
    exact decodeSelfDelim_eq_some_iff.mp hd

/-- `decodeNatAsStringSelfDelim` is primitive recursive. -/
theorem primrec_decodeNatAsStringSelfDelim : Primrec decodeNatAsStringSelfDelim := by
  have hsome : Primrec (fun u : List Bool ↦ (decodeSelfDelim u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeSelfDelim
  have hs : Primrec (fun u : List Bool ↦ (decodeSelfDelim u).getD []) :=
    Primrec.option_getD.comp primrec_decodeSelfDelim (Primrec.const [])
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeSelfDelim u).isSome = true ∧
        (decodeSelfDelim u).getD [] = natAsString ((decodeSelfDelim u).getD []).length) :=
    (Primrec.eq.comp hsome (Primrec.const true)).and
      (Primrec.eq.comp hs (primrec_natAsString.comp (Primrec.list_length.comp hs)))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeSelfDelim u).isSome = true ∧
          (decodeSelfDelim u).getD [] = natAsString ((decodeSelfDelim u).getD []).length then
        some ((decodeSelfDelim u).getD []).length
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (Primrec.list_length.comp hs)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeNatAsStringSelfDelim_def]
  rcases decodeSelfDelim u with _ | s <;> simp

/-- Constructive equivalence between `ℕ` and the prefix-free range
`Set.range natAsStringSelfDelim`, inverted via `decodeSelfDelim`. -/
def natAsStringSelfDelimEquivRange : ℕ ≃ Set.range natAsStringSelfDelim where
  toFun n := ⟨natAsStringSelfDelim n, n, rfl⟩
  invFun u := ((decodeSelfDelim u.1).getD []).length
  left_inv n := by simp [natAsStringSelfDelim_def]
  right_inv u := by
    rcases u with ⟨_, n, rfl⟩
    exact Subtype.ext (by simp [natAsStringSelfDelim_def])

/-- Forward evaluation of `natAsStringSelfDelimEquivRange`. -/
@[simp, grind =]
lemma natAsStringSelfDelimEquivRange_apply (n : ℕ) :
    (natAsStringSelfDelimEquivRange n : List Bool) = natAsStringSelfDelim n := by rfl

/-- Inverse evaluation of `natAsStringSelfDelimEquivRange`. -/
@[simp, grind =]
lemma natAsStringSelfDelimEquivRange_symm_apply (n : ℕ) :
    natAsStringSelfDelimEquivRange.symm ⟨natAsStringSelfDelim n, n, rfl⟩ = n :=
  natAsStringSelfDelimEquivRange.left_inv n

/-- Constructive equivalence between `Set.range selfDelim` and `List Bool`, inverted via
`decodeSelfDelim`. -/
def selfDelimRangeEquivListBool : Set.range selfDelim ≃ List Bool where
  toFun u := (decodeSelfDelim u.1).getD []
  invFun s := ⟨selfDelim s, s, rfl⟩
  left_inv u := by
    rcases u with ⟨_, s, rfl⟩
    exact Subtype.ext (by simp)
  right_inv s := by simp

/-- Forward evaluation of `selfDelimRangeEquivListBool`. -/
@[simp, grind =]
lemma selfDelimRangeEquivListBool_apply (s : List Bool) :
    selfDelimRangeEquivListBool ⟨selfDelim s, s, rfl⟩ = s :=
  selfDelimRangeEquivListBool.right_inv s

/-- Inverse evaluation of `selfDelimRangeEquivListBool`. -/
@[simp, grind =]
lemma selfDelimRangeEquivListBool_symm_apply (s : List Bool) :
    (selfDelimRangeEquivListBool.symm s : List Bool) = selfDelim s := by rfl

/-- Kraft inequality in `ℝ≥0∞` for `natAsStringSelfDelim`. -/
theorem tsum_ennreal_two_inv_pow_natAsStringSelfDelim_le_one :
    (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (natAsStringSelfDelim n).length) ≤ 1 :=
  tsum_ennreal_two_inv_pow_length_le_one_of_injective natAsStringSelfDelim_injective
    isPrefixFree_range_natAsStringSelfDelim

/-- Kraft inequality in `ℝ` for `natAsStringSelfDelim`. -/
theorem tsum_real_two_inv_pow_natAsStringSelfDelim_le_one :
    (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (natAsStringSelfDelim n).length) ≤ 1 :=
  tsum_real_two_inv_pow_length_le_one_of_injective natAsStringSelfDelim_injective
    isPrefixFree_range_natAsStringSelfDelim

/-- Roundtrip identity for `unpairStrings` on `encodeWithIndex m (natAsString m ++ y)`. -/
@[simp, grind =]
theorem unpairStrings_encodeWithIndex_natAsString (m : ℕ) (y : List Bool) :
    unpairStrings (encodeWithIndex m (natAsString m ++ y)) = some (natAsString m, y) := by
  have hlen : (natAsString m).length = m := length_natAsString m
  calc
    unpairStrings (encodeWithIndex m (natAsString m ++ y))
        = unpairStrings (pairStrings (natAsString m) y) := by
          rw [pairStrings_def, hlen]
    _ = some (natAsString m, y) := unpairStrings_pairStrings (natAsString m) y

/-- Explicit bit-concatenation roundtrip for `unpairStrings` on `natAsString m ++ true :: ...`. -/
theorem unpairStrings_natAsString_cons_true_append (m : ℕ) (y : List Bool) :
    unpairStrings (natAsString m ++ true :: (natAsString m ++ y)) = some (natAsString m, y) := by
  rw [← encodeWithIndex_def]
  exact unpairStrings_encodeWithIndex_natAsString m y

/-- Unpairing `pairStrings (natAsString m) (natAsString n)` recovers the length pair `(m, n)`. -/
theorem unpairStrings_pairStrings_natAsString_length (m n : ℕ) :
    (unpairStrings (pairStrings (natAsString m) (natAsString n))).map
      (fun p ↦ (p.1.length, p.2.length)) = some (m, n) := by
  simp

/-- Unpairing `pairStrings (natAsString m) (padBits k n)` recovers `(m, n % 2 ^ k)`. -/
theorem unpairStrings_pairStrings_natAsString_padBits (m k n : ℕ) :
    (unpairStrings (pairStrings (natAsString m) (padBits k n))).map
      (fun p ↦ (p.1.length, ofBits p.2)) = some (m, n % 2 ^ k) := by
  simp

/-- Unpairing `pairStrings (natAsString m) (padBits k n)` recovers `(m, n)` whenever `n < 2 ^ k`. -/
theorem unpairStrings_pairStrings_natAsString_padBits_of_lt {m k n : ℕ} (hn : n < 2 ^ k) :
    (unpairStrings (pairStrings (natAsString m) (padBits k n))).map
      (fun p ↦ (p.1.length, ofBits p.2)) = some (m, n) := by
  simp [ofBits_padBits_of_lt hn]

end UnarySelfDelimiting

section LogarithmicCodecs

/-- Logarithmic-overhead self-delimiting binary string encoding
`pairStrings s.length.bits s` (`= selfDelim s.length.bits ++ s`). -/
def logSelfDelim (s : List Bool) : List Bool :=
  pairStrings s.length.bits s

/-- Definitional unfolding of `logSelfDelim`. -/
lemma logSelfDelim_def (s : List Bool) :
    logSelfDelim s = pairStrings s.length.bits s := by rfl

/-- Concatenation form `logSelfDelim s = selfDelim s.length.bits ++ s`. -/
lemma logSelfDelim_eq_selfDelim_append (s : List Bool) :
    logSelfDelim s = selfDelim s.length.bits ++ s := by
  rw [logSelfDelim_def, selfDelim_append]

/-- Exact bit-length of `logSelfDelim s`. -/
@[simp, grind =]
lemma length_logSelfDelim (s : List Bool) :
    (logSelfDelim s).length = 2 * s.length.bits.length + s.length + 1 := by
  simp [logSelfDelim_def]

/-- Logarithmic overhead bound `(logSelfDelim s).length ≤ s.length + 2 * Nat.log2 s.length + 3`. -/
theorem length_logSelfDelim_le (s : List Bool) :
    (logSelfDelim s).length ≤ s.length + 2 * Nat.log2 s.length + 3 := by
  rw [length_logSelfDelim]
  have hbits := length_bits_le_log2_add_one s.length
  omega

/-- Streaming parser for `logSelfDelim` built on `unpairStrings` and `ofBits`. -/
def decodeLogSelfDelimStep (u : List Bool) : Option (List Bool × List Bool) :=
  match unpairStrings u with
  | none => none
  | some (lenBits, tail) =>
    let l := ofBits lenBits
    if lenBits = l.bits ∧ l ≤ tail.length then
      some (tail.take l, tail.drop l)
    else
      none

/-- Definitional unfolding of `decodeLogSelfDelimStep`. -/
lemma decodeLogSelfDelimStep_def (u : List Bool) :
    decodeLogSelfDelimStep u =
      match unpairStrings u with
      | none => none
      | some (lenBits, tail) =>
        let l := ofBits lenBits
        if lenBits = l.bits ∧ l ≤ tail.length then
          some (tail.take l, tail.drop l)
        else
          none := by rfl

/-- Exact streaming roundtrip `decodeLogSelfDelimStep (logSelfDelim s ++ rest) = some (s, rest)`. -/
@[simp, grind =]
lemma decodeLogSelfDelimStep_append (s rest : List Bool) :
    decodeLogSelfDelimStep (logSelfDelim s ++ rest) = some (s, rest) := by
  rw [decodeLogSelfDelimStep_def, logSelfDelim_eq_selfDelim_append, List.append_assoc,
    selfDelim_append, unpairStrings_pairStrings]
  simp

/-- Exact characterization of `decodeLogSelfDelimStep u = some (s, rest)`. -/
lemma decodeLogSelfDelimStep_eq_some_iff {u s rest : List Bool} :
    decodeLogSelfDelimStep u = some (s, rest) ↔ u = logSelfDelim s ++ rest := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeLogSelfDelimStep_def] at h
  rcases hu : unpairStrings u with _ | ⟨lenBits, tail⟩
  · simp [hu] at h
  · simp only [hu] at h
    split_ifs at h with hcond
    rcases hcond with ⟨hcanon, hle⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have htake : (tail.take (ofBits lenBits)).length = ofBits lenBits :=
      List.length_take_of_le hle
    rw [unpairStrings_eq_some_iff] at hu
    rw [hu, logSelfDelim_eq_selfDelim_append, List.append_assoc, selfDelim_append, htake,
      ← hcanon, List.take_append_drop]

/-- Whole-word parser for `logSelfDelim`. -/
def decodeLogSelfDelim (u : List Bool) : Option (List Bool) :=
  match decodeLogSelfDelimStep u with
  | some (s, []) => some s
  | _ => none

/-- Definitional unfolding of `decodeLogSelfDelim`. -/
lemma decodeLogSelfDelim_def (u : List Bool) :
    decodeLogSelfDelim u =
      match decodeLogSelfDelimStep u with
      | some (s, []) => some s
      | _ => none := by rfl

/-- Whole-word roundtrip `decodeLogSelfDelim (logSelfDelim s) = some s`. -/
@[simp, grind =]
lemma decodeLogSelfDelim_logSelfDelim (s : List Bool) :
    decodeLogSelfDelim (logSelfDelim s) = some s := by
  have h := decodeLogSelfDelimStep_append s []
  rw [List.append_nil] at h
  simp [decodeLogSelfDelim_def, h]

/-- Exact characterization of `decodeLogSelfDelim u = some s`. -/
lemma decodeLogSelfDelim_eq_some_iff {u s : List Bool} :
    decodeLogSelfDelim u = some s ↔ u = logSelfDelim s := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeLogSelfDelim_def] at h
  rcases hd : decodeLogSelfDelimStep u with _ | ⟨s', rest⟩
  · simp [hd] at h
  · cases rest with
    | nil =>
      simp only [hd, Option.some.injEq] at h
      subst h
      simpa using decodeLogSelfDelimStep_eq_some_iff.mp hd
    | cons _ _ =>
      simp [hd] at h

/-- `logSelfDelim` is injective on `List Bool`. -/
theorem logSelfDelim_injective : Function.Injective logSelfDelim := by
  intro s₁ s₂ h
  have hd := congr_arg decodeLogSelfDelim h
  simp only [decodeLogSelfDelim_logSelfDelim, Option.some.injEq] at hd
  exact hd

/-- Equality under `logSelfDelim` reduces to equality of binary words. -/
@[simp, grind =]
lemma logSelfDelim_inj {s₁ s₂ : List Bool} :
    logSelfDelim s₁ = logSelfDelim s₂ ↔ s₁ = s₂ :=
  logSelfDelim_injective.eq_iff

/-- The range `Set.range logSelfDelim` is prefix-free. -/
theorem isPrefixFree_range_logSelfDelim : IsPrefixFree (Set.range logSelfDelim) := by
  rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ ⟨r, hr⟩
  have hd := congr_arg decodeLogSelfDelimStep hr
  rw [decodeLogSelfDelimStep_append, ← List.append_nil (logSelfDelim s₂),
    decodeLogSelfDelimStep_append] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  rw [hd.1]

/-- `logSelfDelim` is primitive recursive. -/
theorem primrec_logSelfDelim : Primrec logSelfDelim :=
  (primrec_pairStrings.comp
    ((primrec_natBits.comp Primrec.list_length).pair Primrec.id)).of_eq fun s ↦ by
    rw [logSelfDelim_def]; rfl

/-- The streaming decoder `decodeLogSelfDelimStep` is primitive recursive. -/
theorem primrec_decodeLogSelfDelimStep : Primrec decodeLogSelfDelimStep := by
  have hsome : Primrec (fun u : List Bool ↦ (unpairStrings u).isSome) :=
    Primrec.option_isSome.comp primrec_unpairStrings
  have hp : Primrec (fun u : List Bool ↦ (unpairStrings u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hlenBits : Primrec (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).1) :=
    Primrec.fst.comp hp
  have htail : Primrec (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).2) :=
    Primrec.snd.comp hp
  have hl : Primrec (fun u : List Bool ↦ ofBits ((unpairStrings u).getD ([], [])).1) :=
    primrec_ofBits.comp hlenBits
  have hcond : PrimrecPred (fun u : List Bool ↦
      (unpairStrings u).isSome = true ∧
        ((unpairStrings u).getD ([], [])).1 =
          (ofBits ((unpairStrings u).getD ([], [])).1).bits ∧
        ofBits ((unpairStrings u).getD ([], [])).1 ≤
          ((unpairStrings u).getD ([], [])).2.length) :=
    (Primrec.eq.comp hsome (Primrec.const true)).and
      ((Primrec.eq.comp hlenBits (primrec_natBits.comp hl)).and
        (Primrec.nat_le.comp hl (Primrec.list_length.comp htail)))
  have htake : Primrec (fun u : List Bool ↦
      ((unpairStrings u).getD ([], [])).2.take (ofBits ((unpairStrings u).getD ([], [])).1)) :=
    Primrec.list_take.comp hl htail
  have hdrop : Primrec (fun u : List Bool ↦
      ((unpairStrings u).getD ([], [])).2.drop (ofBits ((unpairStrings u).getD ([], [])).1)) :=
    Primrec.list_drop.comp hl htail
  have hres : Primrec (fun u : List Bool ↦
      if (unpairStrings u).isSome = true ∧
          ((unpairStrings u).getD ([], [])).1 =
            (ofBits ((unpairStrings u).getD ([], [])).1).bits ∧
          ofBits ((unpairStrings u).getD ([], [])).1 ≤
            ((unpairStrings u).getD ([], [])).2.length then
        some (((unpairStrings u).getD ([], [])).2.take
            (ofBits ((unpairStrings u).getD ([], [])).1),
          ((unpairStrings u).getD ([], [])).2.drop
            (ofBits ((unpairStrings u).getD ([], [])).1))
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (htake.pair hdrop)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeLogSelfDelimStep_def]
  rcases unpairStrings u with _ | ⟨lenBits, tail⟩ <;> simp

/-- The whole-word decoder `decodeLogSelfDelim` is primitive recursive. -/
theorem primrec_decodeLogSelfDelim : Primrec decodeLogSelfDelim := by
  have hsome : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeLogSelfDelimStep
  have hp : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_decodeLogSelfDelimStep (Primrec.const ([], []))
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeLogSelfDelimStep u).isSome = true ∧
        ((decodeLogSelfDelimStep u).getD ([], [])).2 = []) :=
    (Primrec.eq.comp hsome (Primrec.const true)).and
      (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.const []))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeLogSelfDelimStep u).isSome = true ∧
          ((decodeLogSelfDelimStep u).getD ([], [])).2 = [] then
        some ((decodeLogSelfDelimStep u).getD ([], [])).1
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (Primrec.fst.comp hp)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeLogSelfDelim_def]
  rcases decodeLogSelfDelimStep u with _ | ⟨s, rest⟩
  · simp
  · cases rest <;> simp

/-- Constructive equivalence `List Bool ≃ Set.range logSelfDelim`. -/
def logSelfDelimEquivRange : List Bool ≃ Set.range logSelfDelim where
  toFun s := ⟨logSelfDelim s, s, rfl⟩
  invFun u := (decodeLogSelfDelim u.1).getD []
  left_inv s := by simp
  right_inv u := by
    rcases u with ⟨_, s, rfl⟩
    exact Subtype.ext (by simp)

/-- Forward evaluation of `logSelfDelimEquivRange`. -/
@[simp, grind =]
lemma logSelfDelimEquivRange_apply (s : List Bool) :
    (logSelfDelimEquivRange s : List Bool) = logSelfDelim s := by rfl

/-- Inverse evaluation of `logSelfDelimEquivRange`. -/
@[simp, grind =]
lemma logSelfDelimEquivRange_symm_apply (s : List Bool) :
    logSelfDelimEquivRange.symm ⟨logSelfDelim s, s, rfl⟩ = s :=
  logSelfDelimEquivRange.left_inv s

/-- Kraft inequality in `ℝ≥0∞` for `logSelfDelim`. -/
theorem tsum_ennreal_two_inv_pow_logSelfDelim_le_one :
    (∑' s : List Bool, (2 : ℝ≥0∞)⁻¹ ^ (logSelfDelim s).length) ≤ 1 :=
  tsum_ennreal_two_inv_pow_length_le_one_of_injective logSelfDelim_injective
    isPrefixFree_range_logSelfDelim

/-- Kraft inequality in `ℝ` for `logSelfDelim`. -/
theorem tsum_real_two_inv_pow_logSelfDelim_le_one :
    (∑' s : List Bool, (2 : ℝ)⁻¹ ^ (logSelfDelim s).length) ≤ 1 :=
  tsum_real_two_inv_pow_length_le_one_of_injective logSelfDelim_injective
    isPrefixFree_range_logSelfDelim

/-- `ℝ`-summability of `(2 : ℝ)⁻¹ ^ (logSelfDelim s).length`. -/
theorem summable_real_two_inv_pow_logSelfDelim :
    Summable (fun s : List Bool ↦ (2 : ℝ)⁻¹ ^ (logSelfDelim s).length) :=
  summable_real_two_inv_pow_length_of_injective logSelfDelim_injective
    isPrefixFree_range_logSelfDelim

/-- Doubly-logarithmic self-delimiting natural-number prefix code `logSelfDelim n.bits`. -/
def logNatPrefixCode (n : ℕ) : List Bool :=
  logSelfDelim n.bits

/-- Definitional unfolding of `logNatPrefixCode`. -/
lemma logNatPrefixCode_def (n : ℕ) : logNatPrefixCode n = logSelfDelim n.bits := by rfl

/-- Exact bit-length formula for `logNatPrefixCode n`. -/
@[simp, grind =]
lemma length_logNatPrefixCode (n : ℕ) :
    (logNatPrefixCode n).length = 2 * n.bits.length.bits.length + n.bits.length + 1 := by
  simp [logNatPrefixCode_def]

/-- Iterated logarithmic length bound for `logNatPrefixCode n`. -/
theorem length_logNatPrefixCode_le (n : ℕ) :
    (logNatPrefixCode n).length ≤ Nat.log2 n + 2 * Nat.log2 (Nat.log2 n + 1) + 4 := by
  have h1 := length_bits_le_log2_add_one n
  have h2 := length_bits_le_log2_add_one n.bits.length
  have hmono : Nat.log2 n.bits.length ≤ Nat.log2 (Nat.log2 n + 1) := by
    simpa [Nat.log2_eq_log_two] using Nat.log_mono_right h1
  rw [length_logNatPrefixCode]
  omega

/-- Streaming parser for `logNatPrefixCode`. -/
def decodeLogNatStep (u : List Bool) : Option (ℕ × List Bool) :=
  match decodeLogSelfDelimStep u with
  | none => none
  | some (bs, rest) =>
    let n := ofBits bs
    if bs = n.bits then some (n, rest) else none

/-- Definitional unfolding of `decodeLogNatStep`. -/
lemma decodeLogNatStep_def (u : List Bool) :
    decodeLogNatStep u =
      match decodeLogSelfDelimStep u with
      | none => none
      | some (bs, rest) =>
        let n := ofBits bs
        if bs = n.bits then some (n, rest) else none := by rfl

/-- Exact streaming roundtrip `decodeLogNatStep (logNatPrefixCode n ++ rest) = some (n, rest)`. -/
@[simp, grind =]
lemma decodeLogNatStep_append (n : ℕ) (rest : List Bool) :
    decodeLogNatStep (logNatPrefixCode n ++ rest) = some (n, rest) := by
  simp [decodeLogNatStep_def, logNatPrefixCode_def]

/-- Exact characterization of `decodeLogNatStep u = some (n, rest)`. -/
lemma decodeLogNatStep_eq_some_iff {u : List Bool} {n : ℕ} {rest : List Bool} :
    decodeLogNatStep u = some (n, rest) ↔ u = logNatPrefixCode n ++ rest := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeLogNatStep_def] at h
  rcases hd : decodeLogSelfDelimStep u with _ | ⟨bs, rest'⟩
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hcanon
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [logNatPrefixCode_def, ← hcanon]
    exact decodeLogSelfDelimStep_eq_some_iff.mp hd

/-- `logNatPrefixCode` is injective on `ℕ`. -/
theorem logNatPrefixCode_injective : Function.Injective logNatPrefixCode := by
  intro m n h
  have h1 := congr_arg (fun u ↦ decodeLogNatStep (u ++ [])) h
  simp only [decodeLogNatStep_append, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1.1

/-- Equality under `logNatPrefixCode` reduces to equality of natural numbers. -/
@[simp, grind =]
lemma logNatPrefixCode_inj {m n : ℕ} :
    logNatPrefixCode m = logNatPrefixCode n ↔ m = n :=
  logNatPrefixCode_injective.eq_iff

/-- The range `Set.range logNatPrefixCode` is prefix-free. -/
theorem isPrefixFree_range_logNatPrefixCode : IsPrefixFree (Set.range logNatPrefixCode) :=
  isPrefixFree_range_logSelfDelim.anti <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨n.bits, rfl⟩

/-- `logNatPrefixCode` is primitive recursive. -/
theorem primrec_logNatPrefixCode : Primrec logNatPrefixCode :=
  (primrec_logSelfDelim.comp primrec_natBits).of_eq fun n ↦ by
    rw [logNatPrefixCode_def]

/-- `decodeLogNatStep` is primitive recursive. -/
theorem primrec_decodeLogNatStep : Primrec decodeLogNatStep := by
  have hsome : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeLogSelfDelimStep
  have hp : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_decodeLogSelfDelimStep (Primrec.const ([], []))
  have hbs : Primrec (fun u : List Bool ↦ ((decodeLogSelfDelimStep u).getD ([], [])).1) :=
    Primrec.fst.comp hp
  have hrest : Primrec (fun u : List Bool ↦ ((decodeLogSelfDelimStep u).getD ([], [])).2) :=
    Primrec.snd.comp hp
  have hn : Primrec (fun u : List Bool ↦ ofBits ((decodeLogSelfDelimStep u).getD ([], [])).1) :=
    primrec_ofBits.comp hbs
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeLogSelfDelimStep u).isSome = true ∧
        ((decodeLogSelfDelimStep u).getD ([], [])).1 =
          (ofBits ((decodeLogSelfDelimStep u).getD ([], [])).1).bits) :=
    (Primrec.eq.comp hsome (Primrec.const true)).and
      (Primrec.eq.comp hbs (primrec_natBits.comp hn))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeLogSelfDelimStep u).isSome = true ∧
          ((decodeLogSelfDelimStep u).getD ([], [])).1 =
            (ofBits ((decodeLogSelfDelimStep u).getD ([], [])).1).bits then
        some (ofBits ((decodeLogSelfDelimStep u).getD ([], [])).1,
          ((decodeLogSelfDelimStep u).getD ([], [])).2)
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (hn.pair hrest)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeLogNatStep_def]
  rcases decodeLogSelfDelimStep u with _ | ⟨bs, rest⟩ <;> simp

/-- Constructive equivalence `ℕ ≃ Set.range logNatPrefixCode`. -/
def logNatEquivRange : ℕ ≃ Set.range logNatPrefixCode where
  toFun n := ⟨logNatPrefixCode n, n, rfl⟩
  invFun u := ((decodeLogNatStep u.1).getD (0, [])).1
  left_inv n := by
    have h := decodeLogNatStep_append n []
    rw [List.append_nil] at h
    simp [h]
  right_inv u := by
    rcases u with ⟨_, n, rfl⟩
    have h := decodeLogNatStep_append n []
    rw [List.append_nil] at h
    exact Subtype.ext (by simp [h])

/-- Forward evaluation of `logNatEquivRange`. -/
@[simp, grind =]
lemma logNatEquivRange_apply (n : ℕ) :
    (logNatEquivRange n : List Bool) = logNatPrefixCode n := by rfl

/-- Inverse evaluation of `logNatEquivRange`. -/
@[simp, grind =]
lemma logNatEquivRange_symm_apply (n : ℕ) :
    logNatEquivRange.symm ⟨logNatPrefixCode n, n, rfl⟩ = n :=
  logNatEquivRange.left_inv n

/-- Fixed-width self-delimiting padded word `pairStrings k.bits (padBits k n)` encoding width `k`
and `n mod 2 ^ k`. -/
def paddedPrefixWord (k n : ℕ) : List Bool :=
  pairStrings k.bits (padBits k n)

/-- Definitional unfolding of `paddedPrefixWord`. -/
lemma paddedPrefixWord_def (k n : ℕ) :
    paddedPrefixWord k n = pairStrings k.bits (padBits k n) := by rfl

/-- Exact bit-length of `paddedPrefixWord k n`. -/
@[simp, grind =]
lemma length_paddedPrefixWord (k n : ℕ) :
    (paddedPrefixWord k n).length = 2 * k.bits.length + k + 1 := by
  simp [paddedPrefixWord_def]

/-- Logarithmic width-header bound for `paddedPrefixWord k n`. -/
theorem length_paddedPrefixWord_le (k n : ℕ) :
    (paddedPrefixWord k n).length ≤ k + 2 * Nat.log2 k + 3 := by
  rw [length_paddedPrefixWord]
  have hbits := length_bits_le_log2_add_one k
  omega

/-- Streaming parser for `paddedPrefixWord`, recovering `(k, n)` whenever `n < 2 ^ k`. -/
def decodePaddedPrefixWordStep (u : List Bool) : Option ((ℕ × ℕ) × List Bool) :=
  match unpairStrings u with
  | none => none
  | some (kBits, tail) =>
    let k := ofBits kBits
    if kBits = k.bits ∧ k ≤ tail.length then
      some ((k, ofBits (tail.take k)), tail.drop k)
    else
      none

/-- Definitional unfolding of `decodePaddedPrefixWordStep`. -/
lemma decodePaddedPrefixWordStep_def (u : List Bool) :
    decodePaddedPrefixWordStep u =
      match unpairStrings u with
      | none => none
      | some (kBits, tail) =>
        let k := ofBits kBits
        if kBits = k.bits ∧ k ≤ tail.length then
          some ((k, ofBits (tail.take k)), tail.drop k)
        else
          none := by rfl

/-- Streaming roundtrip for `paddedPrefixWord k n` whenever `n < 2 ^ k`. -/
theorem decodePaddedPrefixWordStep_append_of_lt {k n : ℕ} (hn : n < 2 ^ k) (rest : List Bool) :
    decodePaddedPrefixWordStep (paddedPrefixWord k n ++ rest) = some ((k, n), rest) := by
  rw [decodePaddedPrefixWordStep_def, paddedPrefixWord_def, ← selfDelim_append, List.append_assoc,
    selfDelim_append, unpairStrings_pairStrings]
  have htake : (padBits k n ++ rest).take k = padBits k n :=
    List.take_left' (length_padBits k n)
  have hdrop : (padBits k n ++ rest).drop k = rest :=
    List.drop_left' (length_padBits k n)
  simp [htake, hdrop, ofBits_padBits_of_lt hn]

/-- Prefix comparison between valid fixed-width `paddedPrefixWord` words forces equality of both
widths and values. -/
theorem paddedPrefixWord_inj_of_lt {k₁ n₁ k₂ n₂ : ℕ} (h₁ : n₁ < 2 ^ k₁) (h₂ : n₂ < 2 ^ k₂)
    (hp : paddedPrefixWord k₁ n₁ <+: paddedPrefixWord k₂ n₂) : k₁ = k₂ ∧ n₁ = n₂ := by
  rcases hp with ⟨r, hr⟩
  have hd := congr_arg decodePaddedPrefixWordStep hr
  rw [decodePaddedPrefixWordStep_append_of_lt h₁ r,
    ← List.append_nil (paddedPrefixWord k₂ n₂),
    decodePaddedPrefixWordStep_append_of_lt h₂ []] at hd
  exact Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1

/-- For any width `k`, `{u | ∃ n < 2 ^ k, u = paddedPrefixWord k n}` is prefix-free. -/
theorem isPrefixFree_paddedPrefixWord (k : ℕ) :
    IsPrefixFree {u : List Bool | ∃ n < 2 ^ k, u = paddedPrefixWord k n} := by
  rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩ hpref
  obtain ⟨_, rfl⟩ := paddedPrefixWord_inj_of_lt hn₁ hn₂ hpref
  rfl

/-- `paddedPrefixWord` is binary primitive recursive. -/
theorem primrec_paddedPrefixWord : Primrec₂ paddedPrefixWord :=
  Primrec₂.mk <| (primrec_pairStrings.comp
    ((primrec_natBits.comp Primrec.fst).pair
      (primrec_padBits.comp Primrec.fst Primrec.snd))).of_eq fun p ↦ by
    rw [paddedPrefixWord_def]

end LogarithmicCodecs

end PaperLib
