module

public import PaperLib.InformationTheory.SourceCoding.LempelZiv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elias-Delta Coding, LZ77 Prefix-Free Encoding, and Compression Bounds

This module constructs the Elias-delta prefix-free integer code
`PaperLib.InformationTheory.eliasDelta`, the self-overlapping LZ77 pair representation and
prefix-free encoder `PaperLib.InformationTheory.lz77Code` built on the Lempel--Ziv exhaustive
parse `PaperLib.InformationTheory.lzParse`, and establishes its Ziv--Lempel phrase-count bound,
universal asymptotic length bound, and doubled-suffix compression bound under standard Lean
axioms.

1. **Elias-gamma and Elias-delta integer codes**: `PaperLib.InformationTheory.eliasGammaUnary`,
   `PaperLib.InformationTheory.eliasDelta`, `PaperLib.InformationTheory.decodeEliasDeltaPrefix`,
   lossless prefix decodability (`PaperLib.InformationTheory.decodeEliasDeltaPrefix_append`),
   injectivity, prefix-freeness (`PaperLib.InformationTheory.isPrefixFree_range_eliasDelta`),
   exact bit-length (`PaperLib.InformationTheory.length_eliasDelta`), and logarithmic upper bounds.
2. **LZ77 pair encoder and self-overlapping decoder**: `PaperLib.InformationTheory.lz77Copy`,
   `PaperLib.InformationTheory.lz77Step`, `PaperLib.InformationTheory.lz77DecodePairs`,
   `PaperLib.InformationTheory.lz77EncodePairs`,
   `PaperLib.InformationTheory.decodeLZ77PairsPrefix`, injectivity, and prefix-freeness
   (`PaperLib.InformationTheory.isPrefixFree_range_lz77EncodePairs`).
3. **LZ77 parser and prefix-free code**: `PaperLib.InformationTheory.lz77FindPos`,
   `PaperLib.InformationTheory.lz77ParseAux`, `PaperLib.InformationTheory.lz77Parse`,
   `PaperLib.InformationTheory.lz77Code`, exact round-trip decoding
   (`PaperLib.InformationTheory.lz77DecodePairs_lz77Parse`), injectivity, and prefix-freeness
   (`PaperLib.InformationTheory.isPrefixFree_range_lz77Code`).
4. **Compression bounds**: the Ziv--Lempel (1976) phrase-count bound
   `PaperLib.InformationTheory.lzComplexity_le_div_add_two_pow`, the universal asymptotic length
   bound `PaperLib.InformationTheory.lz77Code_length_asymptotic`, and the doubled-suffix
   compression bound `PaperLib.InformationTheory.length_lz77Code_append_dup_le`.

## Main declarations

- `PaperLib.InformationTheory.eliasGammaUnary`, `PaperLib.InformationTheory.eliasDelta`,
  `PaperLib.InformationTheory.decodeEliasDeltaPrefix`,
  `PaperLib.InformationTheory.decodeEliasDeltaPrefix_append`,
  `PaperLib.InformationTheory.eliasDelta_injective`,
  `PaperLib.InformationTheory.isPrefixFree_range_eliasDelta`,
  `PaperLib.InformationTheory.length_eliasDelta`,
  `PaperLib.InformationTheory.length_eliasDelta_le`,
  `PaperLib.InformationTheory.length_eliasDelta_le_real`.
- `PaperLib.InformationTheory.lz77Copy`, `PaperLib.InformationTheory.lz77Step`,
  `PaperLib.InformationTheory.lz77DecodePairs`, `PaperLib.InformationTheory.lz77EncodePairs`,
  `PaperLib.InformationTheory.decodeLZ77PairsPrefix`,
  `PaperLib.InformationTheory.decodeLZ77PairsPrefix_append`,
  `PaperLib.InformationTheory.lz77EncodePairs_injective`,
  `PaperLib.InformationTheory.isPrefixFree_range_lz77EncodePairs`.
- `PaperLib.InformationTheory.lz77FindPos`, `PaperLib.InformationTheory.lz77ParseAux`,
  `PaperLib.InformationTheory.lz77Parse`, `PaperLib.InformationTheory.lz77Code`,
  `PaperLib.InformationTheory.lz77DecodePairs_lz77Parse`,
  `PaperLib.InformationTheory.lz77Code_injective`,
  `PaperLib.InformationTheory.isPrefixFree_range_lz77Code`.
- `PaperLib.InformationTheory.lzComplexity_le_div_add_two_pow`,
  `PaperLib.InformationTheory.lz77Code_length_asymptotic`,
  `PaperLib.InformationTheory.length_lz77Code_append_dup_le`.

## References

- J. Ziv and A. Lempel, *A Universal Algorithm for Sequential Data Compression*, IEEE Trans.
  Inform. Theory 23(3) (1977), 337–343.
- P. Elias, *Universal Codeword Sets and Representations of the Integers*, IEEE Trans. Inform.
  Theory 21(2) (1975), 194–203.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
-/

public section

namespace PaperLib.InformationTheory

open _root_.InformationTheory (IsPrefixFree)

/-! ### 1. Elias-gamma and Elias-delta prefix-free integer codes -/

section EliasDelta

private def bitsToNat (s : List Bool) : ℕ := s.foldr Nat.bit 0

private lemma bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b m h ih => rw [Nat.bits_append_bit m b h]; exact congrArg (Nat.bit b) ih

private lemma bits_append_true_bitsToNat (u : List Bool) :
    (bitsToNat (u ++ [true])).bits = u ++ [true] := by
  induction u with
  | nil => simp [bitsToNat, Nat.bit]
  | cons b u ih =>
    have hne : bitsToNat (u ++ [true]) ≠ 0 := by
      intro h0
      have h : (bitsToNat (u ++ [true])).bits = [] := by rw [h0]; rfl
      rw [ih] at h
      exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil true []) h
    rw [List.cons_append, bitsToNat, List.foldr_cons, ← bitsToNat,
      Nat.bits_append_bit _ b (fun h ↦ absurd h hne), ih]

private lemma bitsToNat_lt_two_pow (s : List Bool) : bitsToNat s < 2 ^ s.length := by
  induction s with
  | nil => simp [bitsToNat]
  | cons b s ih =>
    rw [bitsToNat, List.foldr_cons, ← bitsToNat, List.length_cons, pow_succ']
    cases b <;> dsimp [Nat.bit] <;> omega

private lemma bits_dropLast_append_true {k : ℕ} (hk : 1 ≤ k) :
    k.bits.dropLast ++ [true] = k.bits := by
  induction k using Nat.binaryRecFromOne with
  | zero => omega
  | one => simp
  | bit b m hm ih =>
    have hne : m.bits ≠ [] := fun h0 ↦ by
      have h := bitsToNat_bits m; rw [h0] at h; exact hm h.symm
    rw [Nat.bits_append_bit m b (fun h ↦ absurd h hm), List.dropLast_cons_of_ne_nil hne,
      List.cons_append, ih (Nat.pos_of_ne_zero hm)]

private lemma length_bits_of_pos {k : ℕ} (hk : 1 ≤ k) : k.bits.length = Nat.log2 k + 1 := by
  induction k using Nat.binaryRecFromOne with
  | zero => omega
  | one => simp
  | bit b m hm ih =>
    have hshift : (Nat.bit b m) >>> 1 ≠ 0 := by simpa using hm
    rw [Nat.bits_append_bit m b (fun h ↦ absurd h hm), List.length_cons,
      Nat.log2_eq_succ_log2_shiftRight hshift, Nat.bit_shiftRight_one, ih (Nat.pos_of_ne_zero hm)]

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

private lemma log2_two_mul {a : ℕ} (ha : 1 ≤ a) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    Nat.mul_div_cancel_left a (by decide)]

private def splitLeadingFalse : List Bool → ℕ × List Bool
  | false :: rest => let p := splitLeadingFalse rest; (p.1 + 1, p.2)
  | s => (0, s)

private lemma splitLeadingFalse_replicate_false (m : ℕ) (rest : List Bool) :
    splitLeadingFalse (List.replicate m false ++ true :: rest) = (m, true :: rest) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, splitLeadingFalse, ih]

/-- Unary-prefix Elias-gamma encoding of a positive integer `k ≥ 1`. -/
@[expose]
def eliasGammaUnary (k : ℕ) : List Bool :=
  List.replicate (k.bits.length - 1) false ++ [true] ++ k.bits.dropLast

/-- Definitional unfolding of `eliasGammaUnary`. -/
theorem eliasGammaUnary_def (k : ℕ) :
    eliasGammaUnary k =
      List.replicate (k.bits.length - 1) false ++ [true] ++ k.bits.dropLast := by
  rfl

private def decodeEliasGammaPrefix (s : List Bool) : Option (ℕ × List Bool) :=
  match splitLeadingFalse s with
  | (m, true :: tail) =>
    if m ≤ tail.length then some (bitsToNat (tail.take m ++ [true]), tail.drop m) else none
  | _ => none

private lemma decodeEliasGammaPrefix_append {k : ℕ} (hk : 1 ≤ k) (rest : List Bool) :
    decodeEliasGammaPrefix (eliasGammaUnary k ++ rest) = some (k, rest) := by
  have hlen : k.bits.dropLast.length = k.bits.length - 1 := List.length_dropLast
  have hsplit : splitLeadingFalse (eliasGammaUnary k ++ rest) =
      (k.bits.length - 1, true :: (k.bits.dropLast ++ rest)) := by
    simp only [eliasGammaUnary, List.append_assoc, List.singleton_append]
    exact splitLeadingFalse_replicate_false _ _
  have hle : k.bits.length - 1 ≤ (k.bits.dropLast ++ rest).length := by
    rw [List.length_append, hlen]; omega
  simp only [decodeEliasGammaPrefix, hsplit, hle, ↓reduceIte]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append, bits_dropLast_append_true hk, bitsToNat_bits]

/-- Elias-delta prefix-free encoding of `n : ℕ` (encoding the positive integer `n + 1`). -/
@[expose]
def eliasDelta (n : ℕ) : List Bool :=
  eliasGammaUnary (n + 1).bits.length ++ (n + 1).bits.dropLast

/-- Definitional unfolding of `eliasDelta`. -/
theorem eliasDelta_def (n : ℕ) :
    eliasDelta n = eliasGammaUnary (n + 1).bits.length ++ (n + 1).bits.dropLast := by rfl

/-- Prefix decoder for `eliasDelta`, returning the decoded integer and remaining suffix. -/
def decodeEliasDeltaPrefix (s : List Bool) : Option (ℕ × List Bool) :=
  match decodeEliasGammaPrefix s with
  | none => none
  | some (L, tail) =>
    if L = 0 then none
    else if L - 1 ≤ tail.length then
      some (bitsToNat (tail.take (L - 1) ++ [true]) - 1, tail.drop (L - 1))
    else none

/-- Lossless prefix decoding of `eliasDelta n` followed by any suffix `rest`. -/
@[simp]
theorem decodeEliasDeltaPrefix_append (n : ℕ) (rest : List Bool) :
    decodeEliasDeltaPrefix (eliasDelta n ++ rest) = some (n, rest) := by
  have hL : 1 ≤ (n + 1).bits.length := by rw [length_bits_of_pos (by omega)]; omega
  have hgam : decodeEliasGammaPrefix (eliasDelta n ++ rest) =
      some ((n + 1).bits.length, (n + 1).bits.dropLast ++ rest) := by
    rw [eliasDelta, List.append_assoc]; exact decodeEliasGammaPrefix_append hL _
  have hne : (n + 1).bits.length ≠ 0 := by omega
  have hlen : (n + 1).bits.dropLast.length = (n + 1).bits.length - 1 := List.length_dropLast
  have hle : (n + 1).bits.length - 1 ≤ ((n + 1).bits.dropLast ++ rest).length := by
    rw [List.length_append, hlen]; omega
  simp only [decodeEliasDeltaPrefix, hgam, hne, hle, ↓reduceIte]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append, bits_dropLast_append_true (Nat.succ_pos n), bitsToNat_bits,
    Nat.succ_sub_one]

/-- The Elias-delta code is injective. -/
theorem eliasDelta_injective : Function.Injective eliasDelta := by
  intro m n h
  have hdec := congrArg decodeEliasDeltaPrefix (congrArg (· ++ []) h)
  simp only [decodeEliasDeltaPrefix_append, Option.some.injEq, Prod.mk.injEq] at hdec
  exact hdec.1

/-- The range of `eliasDelta` is a prefix-free binary code. -/
theorem isPrefixFree_range_eliasDelta : IsPrefixFree (Set.range eliasDelta) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨t, ht⟩
  have hdec : decodeEliasDeltaPrefix (eliasDelta m ++ t) =
      decodeEliasDeltaPrefix (eliasDelta n ++ []) := by
    simpa using congrArg decodeEliasDeltaPrefix ht
  simp only [decodeEliasDeltaPrefix_append, Option.some.injEq, Prod.mk.injEq] at hdec
  rw [hdec.1]

/-- Exact bit-length of `eliasDelta n`. -/
theorem length_eliasDelta (n : ℕ) :
    (eliasDelta n).length =
      Nat.log2 (n + 1) + 2 * Nat.log2 (Nat.log2 (n + 1) + 1) + 1 := by
  have hL : (n + 1).bits.length = Nat.log2 (n + 1) + 1 := length_bits_of_pos (by omega)
  have hLL : (Nat.log2 (n + 1) + 1).bits.length = Nat.log2 (Nat.log2 (n + 1) + 1) + 1 :=
    length_bits_of_pos (by omega)
  simp only [eliasDelta, eliasGammaUnary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, List.length_dropLast, hL, hLL]
  omega

private lemma log2_succ_le (x : ℕ) : Nat.log2 (x + 1) ≤ x := by
  have hlt : x + 1 < 2 ^ (x + 1) := by
    induction x with
    | zero => decide
    | succ x ih => rw [pow_succ']; omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.succ_ne_zero x)).mpr hlt)

private lemma log2_le_add_div_two_pow (B x : ℕ) : Nat.log2 x ≤ B + x / 2 ^ B := by
  induction B generalizing x with
  | zero =>
    simp only [Nat.zero_add, pow_zero, Nat.div_one]
    cases x with
    | zero => simp
    | succ x => exact (log2_succ_le x).trans (Nat.le_succ x)
  | succ B ih =>
    have hstep : Nat.log2 x ≤ Nat.log2 (x / 2) + 1 := by
      rcases x with _ | _ | x
      · decide
      · decide
      · rw [Nat.log2_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hih := ih (x / 2)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hih
    omega

/-- Linear-in-`log2` upper bound on the bit-length of `eliasDelta n`. -/
theorem length_eliasDelta_le (n : ℕ) :
    (eliasDelta n).length ≤ 3 * Nat.log2 (n + 1) + 1 := by
  rw [length_eliasDelta]; have := log2_succ_le (Nat.log2 (n + 1)); omega

/-- Real base-2 logarithmic upper bound on the bit-length of `eliasDelta n`. -/
theorem length_eliasDelta_le_real (n : ℕ) :
    ((eliasDelta n).length : ℝ) ≤
      Real.logb 2 (n + 1 : ℝ) + 2 * Real.logb 2 (Real.logb 2 (n + 1 : ℝ) + 2) + 3 := by
  rw [length_eliasDelta]
  push_cast
  have h1 : (Nat.log2 (n + 1) : ℝ) ≤ Real.logb 2 (n + 1 : ℝ) := by
    simpa using Real.log2_le_logb (n + 1)
  have h2 : (Nat.log2 (Nat.log2 (n + 1) + 1) : ℝ) ≤
      Real.logb 2 (((Nat.log2 (n + 1) + 1 : ℕ) : ℝ)) := Real.log2_le_logb _
  have h2' : Real.logb 2 (((Nat.log2 (n + 1) + 1 : ℕ) : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (n + 1 : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast; linarith
  linarith

end EliasDelta

/-! ### 2. LZ77 pair representation, decoder, and prefix-free encoder -/

section Pairs

/-- Self-overlapping LZ77 copy: appends `len` bits to `acc`, reading sequentially from 0-based
index `j`. -/
@[expose]
def lz77Copy (acc : List Bool) (j : ℕ) : ℕ → List Bool
  | 0 => acc
  | len + 1 => lz77Copy (acc ++ [acc.getD j false]) (j + 1) len

/-- Base step of `lz77Copy`. -/
@[simp, grind =]
theorem lz77Copy_zero (acc : List Bool) (j : ℕ) : lz77Copy acc j 0 = acc := by rfl

/-- Recursive step of `lz77Copy`. -/
@[simp, grind =]
theorem lz77Copy_succ (acc : List Bool) (j len : ℕ) :
    lz77Copy acc j (len + 1) = lz77Copy (acc ++ [acc.getD j false]) (j + 1) len := by rfl

/-- Single decoding step for an LZ77 pair `(a, b)`: `a = 0` emits literal bit `decide (b ≠ 0)`,
while `a = j + 1` copies `b` bits starting at 0-based index `j`. -/
@[expose]
def lz77Step (acc : List Bool) (p : ℕ × ℕ) : List Bool :=
  match p.1 with
  | 0 => acc ++ [decide (p.2 ≠ 0)]
  | j + 1 => lz77Copy acc j p.2

/-- Definitional unfolding of `lz77Step`. -/
theorem lz77Step_def (acc : List Bool) (p : ℕ × ℕ) :
    lz77Step acc p = match p.1 with
      | 0 => acc ++ [decide (p.2 ≠ 0)]
      | j + 1 => lz77Copy acc j p.2 := by rfl

/-- Literal-bit step of `lz77Step`. -/
@[simp, grind =]
theorem lz77Step_zero (acc : List Bool) (b : ℕ) :
    lz77Step acc (0, b) = acc ++ [decide (b ≠ 0)] := by rfl

/-- Copy step of `lz77Step`. -/
@[simp, grind =]
theorem lz77Step_succ (acc : List Bool) (j len : ℕ) :
    lz77Step acc (j + 1, len) = lz77Copy acc j len := by rfl

/-- Decode a sequence of LZ77 pairs into a binary word. -/
@[expose]
def lz77DecodePairs (ps : List (ℕ × ℕ)) : List Bool := ps.foldl lz77Step []

/-- Definitional unfolding of `lz77DecodePairs`. -/
theorem lz77DecodePairs_def (ps : List (ℕ × ℕ)) :
    lz77DecodePairs ps = ps.foldl lz77Step [] := by rfl

/-- Prefix-free binary encoding of a list of LZ77 pairs. -/
@[expose]
def lz77EncodePairs (ps : List (ℕ × ℕ)) : List Bool :=
  eliasDelta ps.length ++ (ps.flatMap fun p ↦ eliasDelta p.1 ++ eliasDelta p.2)

/-- Definitional unfolding of `lz77EncodePairs`. -/
theorem lz77EncodePairs_def (ps : List (ℕ × ℕ)) :
    lz77EncodePairs ps =
      eliasDelta ps.length ++ (ps.flatMap fun p ↦ eliasDelta p.1 ++ eliasDelta p.2) := by rfl

private def decodePairsList : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool)
  | 0, s => some ([], s)
  | k + 1, s =>
    match decodeEliasDeltaPrefix s with
    | none => none
    | some (a, s₁) =>
      match decodeEliasDeltaPrefix s₁ with
      | none => none
      | some (b, s₂) =>
        match decodePairsList k s₂ with
        | none => none
        | some (ps, s₃) => some ((a, b) :: ps, s₃)

private lemma decodePairsList_append (ps : List (ℕ × ℕ)) (rest : List Bool) :
    decodePairsList ps.length
      ((ps.flatMap fun p ↦ eliasDelta p.1 ++ eliasDelta p.2) ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodePairsList,
      decodeEliasDeltaPrefix_append, ih]

/-- Prefix decoder for `lz77EncodePairs`. -/
def decodeLZ77PairsPrefix (s : List Bool) : Option (List (ℕ × ℕ) × List Bool) :=
  match decodeEliasDeltaPrefix s with
  | none => none
  | some (len, s₁) => decodePairsList len s₁

/-- Lossless prefix decoding of `lz77EncodePairs ps` followed by any suffix `rest`. -/
@[simp]
theorem decodeLZ77PairsPrefix_append (ps : List (ℕ × ℕ)) (rest : List Bool) :
    decodeLZ77PairsPrefix (lz77EncodePairs ps ++ rest) = some (ps, rest) := by
  simp only [decodeLZ77PairsPrefix, lz77EncodePairs, List.append_assoc,
    decodeEliasDeltaPrefix_append, decodePairsList_append]

/-- The pair encoder `lz77EncodePairs` is injective. -/
theorem lz77EncodePairs_injective : Function.Injective lz77EncodePairs := by
  intro ps₁ ps₂ h
  have hdec := congrArg decodeLZ77PairsPrefix (congrArg (· ++ []) h)
  simp only [decodeLZ77PairsPrefix_append, Option.some.injEq, Prod.mk.injEq] at hdec
  exact hdec.1

/-- The range of `lz77EncodePairs` is a prefix-free binary code. -/
theorem isPrefixFree_range_lz77EncodePairs : IsPrefixFree (Set.range lz77EncodePairs) := by
  rintro _ ⟨ps₁, rfl⟩ _ ⟨ps₂, rfl⟩ ⟨t, ht⟩
  have hdec : decodeLZ77PairsPrefix (lz77EncodePairs ps₁ ++ t) =
      decodeLZ77PairsPrefix (lz77EncodePairs ps₂ ++ []) := by
    simpa using congrArg decodeLZ77PairsPrefix ht
  simp only [decodeLZ77PairsPrefix_append, Option.some.injEq, Prod.mk.injEq] at hdec
  rw [hdec.1]

end Pairs

/-! ### 3. Concrete LZ77 parser and prefix-free encoder -/

section Parser

/-- Smallest earlier index `j < pos` where `(w.drop j).take len = (w.drop pos).take len`,
or `0` if none exists. -/
@[expose]
def lz77FindPos (w : List Bool) (pos len : ℕ) : ℕ :=
  ((List.range pos).find? fun j ↦ decide ((w.drop j).take len = (w.drop pos).take len)).getD 0

/-- Definitional unfolding of `lz77FindPos`. -/
theorem lz77FindPos_def (w : List Bool) (pos len : ℕ) :
    lz77FindPos w pos len =
      ((List.range pos).find?
        fun j ↦ decide ((w.drop j).take len = (w.drop pos).take len)).getD 0 := by rfl

private lemma lz77FindPos_spec {w : List Bool} {pos len : ℕ} (h : lzReproducible w pos len) :
    lz77FindPos w pos len < pos ∧
      (w.drop (lz77FindPos w pos len)).take len = (w.drop pos).take len := by
  rcases h with ⟨j₀, hj₀, heq₀⟩
  let p : ℕ → Bool := fun j ↦ decide ((w.drop j).take len = (w.drop pos).take len)
  have hex : ∃ j ∈ List.range pos, p j = true :=
    ⟨j₀, List.mem_range.mpr hj₀, decide_eq_true heq₀⟩
  obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hval : lz77FindPos w pos len = j := by simp [lz77FindPos, p, hfind]
  rw [hval]
  have hpred : p j = true := List.find?_some hfind
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind), of_decide_eq_true hpred⟩

private def lz77ParseLoop (w : List Bool) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, pos =>
    if w.length ≤ pos then []
    else
      let k := lzPhraseLen w pos
      if lzReproducible w pos k then
        (lz77FindPos w pos k + 1, k) :: lz77ParseLoop w fuel (pos + k)
      else if k = 1 then
        (0, if w.getD pos false then 1 else 0) :: lz77ParseLoop w fuel (pos + 1)
      else
        (lz77FindPos w pos (k - 1) + 1, k - 1) ::
          (0, if w.getD (pos + k - 1) false then 1 else 0) :: lz77ParseLoop w fuel (pos + k)

private lemma lz77ParseLoop_eq_of_le (w : List Bool) :
    ∀ fuel₁ fuel₂ pos : ℕ, w.length - pos ≤ fuel₁ → w.length - pos ≤ fuel₂ →
      lz77ParseLoop w fuel₁ pos = lz77ParseLoop w fuel₂ pos
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, pos, h₁, _ => by simp [lz77ParseLoop, show w.length ≤ pos by omega]
  | _ + 1, 0, pos, _, h₂ => by simp [lz77ParseLoop, show w.length ≤ pos by omega]
  | fuel₁ + 1, fuel₂ + 1, pos, h₁, h₂ => by
    by_cases hp : w.length ≤ pos
    · simp [lz77ParseLoop, hp]
    · have hk := one_le_lzPhraseLen (Nat.lt_of_not_le hp)
      simp only [lz77ParseLoop, hp, ↓reduceIte]
      by_cases hr : lzReproducible w pos (lzPhraseLen w pos)
      · simp only [hr, ↓reduceIte]
        exact congrArg _ (lz77ParseLoop_eq_of_le w fuel₁ fuel₂ _ (by omega) (by omega))
      · simp only [hr, ↓reduceIte]
        by_cases hk1 : lzPhraseLen w pos = 1
        · simp only [hk1, ↓reduceIte]
          exact congrArg _ (lz77ParseLoop_eq_of_le w fuel₁ fuel₂ _ (by omega) (by omega))
        · simp only [hk1, ↓reduceIte]
          exact congrArg _ (congrArg _
            (lz77ParseLoop_eq_of_le w fuel₁ fuel₂ _ (by omega) (by omega)))

/-- Recursive LZ77 pair parser for the suffix of `w` starting at `pos`. -/
def lz77ParseAux (w : List Bool) (pos : ℕ) : List (ℕ × ℕ) :=
  lz77ParseLoop w (w.length - pos) pos

/-- When `w.length ≤ pos`, `lz77ParseAux w pos = []`. -/
theorem lz77ParseAux_of_le {w : List Bool} {pos : ℕ} (hp : w.length ≤ pos) :
    lz77ParseAux w pos = [] := by
  rw [lz77ParseAux, Nat.sub_eq_zero_of_le hp, lz77ParseLoop]

/-- Unfolding recurrence for `lz77ParseAux w pos` when `pos < w.length`. -/
theorem lz77ParseAux_of_lt {w : List Bool} {pos : ℕ} (hp : pos < w.length) :
    lz77ParseAux w pos =
      let k := lzPhraseLen w pos
      if lzReproducible w pos k then
        (lz77FindPos w pos k + 1, k) :: lz77ParseAux w (pos + k)
      else if k = 1 then
        (0, if w.getD pos false then 1 else 0) :: lz77ParseAux w (pos + 1)
      else
        (lz77FindPos w pos (k - 1) + 1, k - 1) ::
          (0, if w.getD (pos + k - 1) false then 1 else 0) :: lz77ParseAux w (pos + k) := by
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hp).ne'
  have hnle : ¬ w.length ≤ pos := Nat.not_le_of_gt hp
  have hk := one_le_lzPhraseLen hp
  simp only [lz77ParseAux, hfuel, lz77ParseLoop, hnle, ↓reduceIte]
  by_cases hr : lzReproducible w pos (lzPhraseLen w pos)
  · simp only [hr, ↓reduceIte]
    exact congrArg _ (lz77ParseLoop_eq_of_le w fuel _ _ (by omega) le_rfl)
  · simp only [hr, ↓reduceIte]
    by_cases hk1 : lzPhraseLen w pos = 1
    · simp only [hk1, ↓reduceIte]
      exact congrArg _ (lz77ParseLoop_eq_of_le w fuel _ _ (by omega) le_rfl)
    · simp only [hk1, ↓reduceIte]
      exact congrArg _ (congrArg _ (lz77ParseLoop_eq_of_le w fuel _ _ (by omega) le_rfl))

/-- LZ77 pair sequence produced from a binary word `w`. -/
def lz77Parse (w : List Bool) : List (ℕ × ℕ) := lz77ParseAux w 0

/-- Definitional unfolding of `lz77Parse`. -/
theorem lz77Parse_def (w : List Bool) : lz77Parse w = lz77ParseAux w 0 := by rfl

/-- Prefix-free LZ77 binary code of a binary word `w`. -/
def lz77Code (w : List Bool) : List Bool := lz77EncodePairs (lz77Parse w)

/-- Definitional unfolding of `lz77Code`. -/
theorem lz77Code_def (w : List Bool) : lz77Code w = lz77EncodePairs (lz77Parse w) := by rfl

private lemma getD_eq_getElem {w : List Bool} {i : ℕ} (hi : i < w.length) :
    w.getD i false = w[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma take_append_getD {w : List Bool} {i : ℕ} (hi : i < w.length) :
    w.take i ++ [w.getD i false] = w.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, getD_eq_getElem hi]

private lemma lz77Copy_take_eq {w : List Bool} :
    ∀ {l pos j : ℕ}, j < pos → pos + l ≤ w.length →
      (w.drop j).take l = (w.drop pos).take l →
      lz77Copy (w.take pos) j l = w.take (pos + l)
  | 0, _, _, _, _, _ => by simp
  | l + 1, pos, j, hjp, hlen, heq => by
    have hj_lt : j < (w.take pos).length := by simp; omega
    have hpos_lt : pos < w.length := by omega
    have hj_w : j < w.length := by omega
    have hbit : (w.take pos).getD j false = w.getD pos false := by
      rw [getD_eq_getElem hj_lt, List.getElem_take, getD_eq_getElem hpos_lt]
      have h0 := congrArg (fun s ↦ s[0]?) heq
      have h1 : ((w.drop j).take (l + 1))[0]? = some w[j] := by
        rw [List.getElem?_take_of_lt (Nat.zero_lt_succ l), List.getElem?_drop,
          Nat.add_zero, List.getElem?_eq_getElem hj_w]
      have h2 : ((w.drop pos).take (l + 1))[0]? = some w[pos] := by
        rw [List.getElem?_take_of_lt (Nat.zero_lt_succ l), List.getElem?_drop,
          Nat.add_zero, List.getElem?_eq_getElem hpos_lt]
      rw [h1, h2, Option.some.injEq] at h0; exact h0
    have htail : (w.drop (j + 1)).take l = (w.drop (pos + 1)).take l := by
      simpa [List.drop_take, List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) heq
    rw [lz77Copy_succ, hbit, take_append_getD hpos_lt]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      lz77Copy_take_eq (l := l) (pos := pos + 1) (j := j + 1) (by omega) (by omega) htail

private lemma lz77Parse_recOn (w : List Bool) (P : ℕ → Prop)
    (hle : ∀ p, w.length ≤ p → P p)
    (hlt : ∀ p, p < w.length → P (p + lzPhraseLen w p) → P p) : ∀ p, P p := by
  intro p
  have hstrong : ∀ n q, w.length - q ≤ n → P q := by
    intro n; induction n with
    | zero => intro q hq; exact hle q (by omega)
    | succ n ih =>
      intro q hq
      by_cases hlt_q : q < w.length
      · have hk := one_le_lzPhraseLen hlt_q
        exact hlt q hlt_q (ih (q + lzPhraseLen w q) (by omega))
      · exact hle q (Nat.le_of_not_lt hlt_q)
  exact hstrong (w.length - p) p le_rfl

private lemma pos_of_lzPhraseLen_ne_one {w : List Bool} {p : ℕ} (hp : p < w.length)
    (hk : lzPhraseLen w p ≠ 1) : 0 < p := by
  by_contra h0
  have hpz : p = 0 := by omega
  have h1 : lzPhraseLen w p = 1 := by
    rw [hpz]; exact lzPhraseLen_zero_of_ne_nil (List.ne_nil_of_length_pos (by omega))
  exact hk h1

private lemma foldl_lz77Step_lz77ParseAux (w : List Bool) (pos : ℕ) :
    (lz77ParseAux w pos).foldl lz77Step (w.take pos) = w := by
  refine lz77Parse_recOn w (fun p ↦ (lz77ParseAux w p).foldl lz77Step (w.take p) = w) ?_ ?_ pos
  · intro p hp; rw [lz77ParseAux_of_le hp, List.foldl_nil, List.take_of_length_le hp]
  · intro p hp ih
    rw [lz77ParseAux_of_lt hp]; dsimp only
    set k := lzPhraseLen w p
    have hk1 : 1 ≤ k := one_le_lzPhraseLen hp
    have hpk : p + k ≤ w.length := add_lzPhraseLen_le hp.le
    by_cases hrep : lzReproducible w p k
    · simp only [hrep, ↓reduceIte, List.foldl_cons, lz77Step_succ]
      obtain ⟨hj, heq⟩ := lz77FindPos_spec hrep
      rw [lz77Copy_take_eq hj hpk heq]; exact ih
    · simp only [hrep, ↓reduceIte]
      by_cases hk_eq : k = 1
      · simp only [hk_eq, ↓reduceIte, List.foldl_cons, lz77Step_zero]
        have hdec : decide ((if w.getD p false then 1 else 0) ≠ 0) = w.getD p false := by
          cases w.getD p false <;> decide
        rw [hdec, take_append_getD hp]; simpa [hk_eq] using ih
      · simp only [hk_eq, ↓reduceIte, List.foldl_cons, lz77Step_succ, lz77Step_zero]
        have hrep_pred : lzReproducible w p (k - 1) :=
          lzReproducible_pred_lzPhraseLen (S := w) (pos_of_lzPhraseLen_ne_one hp hk_eq)
        obtain ⟨hj, heq⟩ := lz77FindPos_spec hrep_pred
        rw [lz77Copy_take_eq hj (by omega) heq]
        have hdec : decide ((if w.getD (p + k - 1) false then 1 else 0) ≠ 0) =
            w.getD (p + k - 1) false := by cases w.getD (p + k - 1) false <;> decide
        rw [hdec, show p + (k - 1) = p + k - 1 by omega, take_append_getD (by omega),
          show p + k - 1 + 1 = p + k by omega]
        exact ih

/-- Lossless round-trip decoding: `lz77DecodePairs (lz77Parse w) = w`. -/
@[simp]
theorem lz77DecodePairs_lz77Parse (w : List Bool) : lz77DecodePairs (lz77Parse w) = w := by
  simpa [lz77DecodePairs, lz77Parse] using foldl_lz77Step_lz77ParseAux w 0

/-- The prefix-free LZ77 encoder `lz77Code` is injective. -/
theorem lz77Code_injective : Function.Injective lz77Code := fun _ _ h ↦ by
  have := congrArg lz77DecodePairs (lz77EncodePairs_injective h); simpa using this

/-- The range of `lz77Code` is a prefix-free binary code. -/
theorem isPrefixFree_range_lz77Code : IsPrefixFree (Set.range lz77Code) :=
  isPrefixFree_range_lz77EncodePairs.anti (by rintro _ ⟨w, rfl⟩; exact ⟨lz77Parse w, rfl⟩)

end Parser

/-! ### 4. Phrase-count, asymptotic length, and doubled-suffix compression bounds -/

section Bounds

private lemma nodup_short_length_le_two_pow (S : List (List Bool)) (k : ℕ)
    (hnd : S.Nodup) (hshort : ∀ u ∈ S, u.length < k) : S.length ≤ 2 ^ k := by
  let f : List Bool → ℕ := fun u ↦ bitsToNat (u ++ [true])
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
    have hb := congrArg Nat.bits h
    simp only [f, bits_append_true_bitsToNat] at hb
    exact List.append_cancel_right hb
  have hsub : (S.map f).toFinset ⊆ Finset.range (2 ^ k) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_range]
    have hlen : (u ++ [true]).length ≤ k := by
      simp only [List.length_append, List.length_cons, List.length_nil]; exact hshort u hu
    exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) hlen)
  calc S.length = (S.map f).length := (List.length_map f).symm
    _ = (S.map f).toFinset.card := (List.toFinset_card_of_nodup (hnd.map hf_inj)).symm
    _ ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card hsub
    _ = 2 ^ k := Finset.card_range _

private lemma sum_filter_le_sum (L : List (List Bool)) (p : List Bool → Bool) :
    ((L.filter p).map List.length).sum ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons u L ih => cases h : p u <;> simp [h] <;> omega

private lemma sum_dropLast_le_sum (L : List (List Bool)) :
    (L.dropLast.map List.length).sum ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    cases L with
    | nil => simp
    | cons v L' =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v L'), List.map_cons,
        List.sum_cons] at ih ⊢
      omega

private lemma mul_length_le_sum_length (L : List (List Bool)) (k : ℕ)
    (h : ∀ u ∈ L, k ≤ u.length) : k * L.length ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hu := h u (List.mem_cons_self ..)
    have hL := ih fun v hv ↦ h v (List.mem_cons_of_mem u hv)
    nlinarith

/-- **Ziv--Lempel (1976) phrase-count upper bound**: for every binary word `w` and cutoff `k ≥ 1`,
`lzComplexity w ≤ w.length / k + 2 ^ k + 1`. -/
theorem lzComplexity_le_div_add_two_pow (w : List Bool) (k : ℕ) (hk : 1 ≤ k) :
    lzComplexity w ≤ w.length / k + 2 ^ k + 1 := by
  let L := (lzParse w).dropLast
  let Ls := L.filter fun u ↦ decide (u.length < k)
  let Ll := L.filter fun u ↦ decide (k ≤ u.length)
  have hpart : L.length = Ls.length + Ll.length := by
    have h := List.length_eq_length_filter_add (l := L)
      (f := fun u : List Bool ↦ decide (u.length < k))
    have heq : L.filter (fun u ↦ !decide (u.length < k)) = Ll := by
      congr 1; funext u; by_cases hu : u.length < k <;> simp [hu, Nat.not_lt.mp]
    simpa [Ls, heq] using h
  have hshort : Ls.length ≤ 2 ^ k :=
    nodup_short_length_le_two_pow Ls k ((nodup_dropLast_lzParse w).filter _) fun u hu ↦
      of_decide_eq_true (List.mem_filter.mp hu).2
  have hlong_mul : k * Ll.length ≤ w.length :=
    calc k * Ll.length ≤ (Ll.map List.length).sum :=
          mul_length_le_sum_length Ll k fun u hu ↦ of_decide_eq_true (List.mem_filter.mp hu).2
      _ ≤ (L.map List.length).sum := sum_filter_le_sum L _
      _ ≤ ((lzParse w).map List.length).sum := sum_dropLast_le_sum (lzParse w)
      _ = (lzParse w).flatten.length := List.length_flatten.symm
      _ = w.length := by rw [lzParse_flatten]
  have hlong : Ll.length ≤ w.length / k :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hlong_mul)
  have hc : lzComplexity w ≤ L.length + 1 := by
    simp only [lzComplexity_def, L, List.length_dropLast]; omega
  omega

private def lz77BodyLen (ps : List (ℕ × ℕ)) : ℕ :=
  (ps.flatMap fun p ↦ eliasDelta p.1 ++ eliasDelta p.2).length

private lemma lz77BodyLen_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    lz77BodyLen (p :: ps) =
      (eliasDelta p.1).length + (eliasDelta p.2).length + lz77BodyLen ps := by
  simp [lz77BodyLen, Nat.add_assoc]

private lemma length_lz77EncodePairs (ps : List (ℕ × ℕ)) :
    (lz77EncodePairs ps).length = (eliasDelta ps.length).length + lz77BodyLen ps := by
  simp [lz77EncodePairs, lz77BodyLen]

private lemma lz77ParseAux_length_and_body_le (w : List Bool) (pos : ℕ) :
    (lz77ParseAux w pos).length ≤ 2 * (lzParseAux w pos).length ∧
      lz77BodyLen (lz77ParseAux w pos) ≤
        (lzParseAux w pos).length *
            (Nat.log2 (w.length + 1) + 2 * Nat.log2 (Nat.log2 (w.length + 1) + 1) + 7) +
          3 * ((lzParseAux w pos).map fun u ↦ Nat.log2 (u.length + 1)).sum := by
  refine lz77Parse_recOn w
    (fun p ↦ (lz77ParseAux w p).length ≤ 2 * (lzParseAux w p).length ∧
      lz77BodyLen (lz77ParseAux w p) ≤
        (lzParseAux w p).length *
            (Nat.log2 (w.length + 1) + 2 * Nat.log2 (Nat.log2 (w.length + 1) + 1) + 7) +
          3 * ((lzParseAux w p).map fun u ↦ Nat.log2 (u.length + 1)).sum) ?_ ?_ pos
  · intro p hp; simp [lz77ParseAux_of_le hp, lzParseAux_of_le hp, lz77BodyLen]
  · intro p hp ih
    rw [lz77ParseAux_of_lt hp, lzParseAux_of_lt hp]; dsimp only
    set k := lzPhraseLen w p
    have hk1 : 1 ≤ k := one_le_lzPhraseLen hp
    have hpk : p + k ≤ w.length := add_lzPhraseLen_le hp.le
    have hulen : ((w.drop p).take k).length = k := by simp; omega
    have hbit_le : ∀ b : Bool, (eliasDelta (if b then 1 else 0)).length ≤ 4 := by
      intro b; cases b <;> decide
    have h0_len : (eliasDelta 0).length = 1 := by decide
    have hptr_le : ∀ j < p,
        (eliasDelta (j + 1)).length ≤
          Nat.log2 (w.length + 1) + 2 * Nat.log2 (Nat.log2 (w.length + 1) + 1) + 1 := by
      intro j hj
      rw [length_eliasDelta]
      have h1 : Nat.log2 (j + 1 + 1) ≤ Nat.log2 (w.length + 1) := log2_mono (by omega)
      have h2 : Nat.log2 (Nat.log2 (j + 1 + 1) + 1) ≤
          Nat.log2 (Nat.log2 (w.length + 1) + 1) := log2_mono (by omega)
      omega
    simp only [List.length_cons, List.map_cons, List.sum_cons, hulen]
    by_cases hrep : lzReproducible w p k
    · simp only [hrep, ↓reduceIte, List.length_cons, lz77BodyLen_cons]
      have hp1 := hptr_le _ (lz77FindPos_spec hrep).1
      have hk_enc := length_eliasDelta_le k
      constructor <;> nlinarith [ih.1, ih.2]
    · simp only [hrep, ↓reduceIte]
      by_cases hk_eq : k = 1
      · simp only [hk_eq, ↓reduceIte, List.length_cons, lz77BodyLen_cons]
        rw [hk_eq] at ih
        have hb := hbit_le (w.getD p false)
        constructor <;> nlinarith [ih.1, ih.2]
      · simp only [hk_eq, ↓reduceIte, List.length_cons, lz77BodyLen_cons]
        have hrep_pred : lzReproducible w p (k - 1) :=
          lzReproducible_pred_lzPhraseLen (S := w) (pos_of_lzPhraseLen_ne_one hp hk_eq)
        have hp1 := hptr_le _ (lz77FindPos_spec hrep_pred).1
        have hk_enc : (eliasDelta (k - 1)).length ≤ 3 * Nat.log2 (k + 1) + 1 := by
          have := length_eliasDelta_le (k - 1)
          have := log2_mono (show k - 1 + 1 ≤ k + 1 by omega); omega
        have hb := hbit_le (w.getD (p + k - 1) false)
        constructor <;> nlinarith [ih.1, ih.2]

private lemma length_eliasDelta_lz77Parse_le (w : List Bool) :
    (eliasDelta (lz77Parse w).length).length ≤ 3 * Nat.log2 (w.length + 1) + 4 := by
  have hlen : (lz77Parse w).length ≤ 2 * w.length := by
    have h1 := (lz77ParseAux_length_and_body_le w 0).1
    have hc := lzComplexity_le_length w
    simp only [lzComplexity_def, lzParse_def, lz77Parse_def] at hc ⊢
    omega
  have h1 := length_eliasDelta_le (lz77Parse w).length
  have h2 := log2_mono (show (lz77Parse w).length + 1 ≤ 2 * (w.length + 1) by omega)
  have h3 : Nat.log2 (2 * (w.length + 1)) = Nat.log2 (w.length + 1) + 1 :=
    log2_two_mul (a := w.length + 1) (by omega)
  omega

private lemma sum_div_le_div_sum (L : List ℕ) (d : ℕ) : (L.map (· / d)).sum ≤ L.sum / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have := Nat.div_mul_le_self a d; omega

private lemma sum_log2_succ_le (L : List (List Bool)) (B : ℕ) :
    (L.map fun u ↦ Nat.log2 (u.length + 1)).sum ≤
      L.length * B + ((L.map List.length).sum + L.length) / 2 ^ B := by
  have hsum : (L.map fun u ↦ u.length + 1).sum = (L.map List.length).sum + L.length := by
    induction L with
    | nil => simp
    | cons u L ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hdiv := sum_div_le_div_sum (L.map fun u ↦ u.length + 1) (2 ^ B)
  rw [hsum] at hdiv
  have hmain : (L.map fun u ↦ Nat.log2 (u.length + 1)).sum ≤
      L.length * B + ((L.map fun u ↦ u.length + 1).map (· / 2 ^ B)).sum := by
    clear hsum hdiv
    induction L with
    | nil => simp
    | cons u L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := log2_le_add_div_two_pow B (u.length + 1)
      nlinarith
  omega

private lemma length_lz77Code_le_nat (w : List Bool) (B : ℕ) :
    (lz77Code w).length ≤
      lzComplexity w *
          (Nat.log2 (w.length + 1) + 2 * Nat.log2 (Nat.log2 (w.length + 1) + 1) + 3 * B + 7) +
        3 * ((2 * w.length) / 2 ^ B) + 3 * Nat.log2 (w.length + 1) + 4 := by
  have hmain := (lz77ParseAux_length_and_body_le w 0).2
  have hhead := length_eliasDelta_lz77Parse_le w
  have hsum := sum_log2_succ_le (lzParse w) B
  have hflat : ((lzParse w).map List.length).sum = w.length := by
    rw [← List.length_flatten, lzParse_flatten]
  have hc_le : (lzParse w).length ≤ w.length := lzComplexity_le_length w
  have hdiv : (((lzParse w).map List.length).sum + (lzParse w).length) / 2 ^ B ≤
      (2 * w.length) / 2 ^ B := by rw [hflat]; exact Nat.div_le_div_right (by omega)
  rw [lz77Code_def, length_lz77EncodePairs]
  simp only [lzComplexity_def, lzParse_def, lz77Parse_def] at hmain hhead hsum hdiv ⊢
  nlinarith

private lemma lz77Code_asymp_real {ε : ℝ} {n L A P k s F c codeLen : ℕ}
    (hP16 : 16 ≤ P) (hP_eps : (24 : ℝ) / (P : ℝ) ≤ ε)
    (hL_ge : P * (5 * A + 12) ≤ L) (hL_le_n : P * (5 * A + 12) ≤ n)
    (hL_bound : L ≤ A + n / P) (hF_nat : F ≤ L + 2 * ((L + 2) / P) + 5 * A + 8)
    (hs_mul : s * P ≤ 2 * L) (hk_eq : k + s = L) (hk_pos : 1 ≤ k)
    (h2k_L : 2 ^ k * L * P ≤ n) (hc : c ≤ n / k + 2 ^ k + 1)
    (hcode : codeLen ≤ c * F + 3 * ((2 * n) / P) + 3 * (L + 1) + 4) :
    (codeLen : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_r : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP16
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hF_real : (F : ℝ) ≤ (L : ℝ) * (1 + 3 / (P : ℝ)) := by
    have hdiv : (((L + 2) / P : ℕ) : ℝ) ≤ ((L : ℝ) + 2) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; exact_mod_cast Nat.div_mul_le_self (L + 2) P
    have hdiv_s : ((L : ℝ) + 2) / (P : ℝ) = (L : ℝ) / (P : ℝ) + 2 / (P : ℝ) := add_div _ _ _
    have hLr : (P : ℝ) * (5 * (A : ℝ) + 12) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hFr : (F : ℝ) ≤ (L : ℝ) + 2 * (((L + 2) / P : ℕ) : ℝ) + 5 * (A : ℝ) + 8 := by
      exact_mod_cast hF_nat
    have h1 : 5 * (A : ℝ) + 8 + 4 / (P : ℝ) ≤ (L : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have : (4 : ℝ) / (P : ℝ) * (P : ℝ) = 4 := div_mul_cancel₀ 4 hP_pos.ne'
      nlinarith
    have h2 : (L : ℝ) * (1 + 3 / (P : ℝ)) = (L : ℝ) + 3 * ((L : ℝ) / (P : ℝ)) := by ring
    have h3 : 2 * (2 / (P : ℝ)) = 4 / (P : ℝ) := by ring
    linarith
  have hF_le_2L : (F : ℝ) ≤ 2 * (L : ℝ) := by
    have : 3 / (P : ℝ) ≤ 1 := by rw [div_le_one hP_pos]; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hdiv_k : ((n / k : ℕ) : ℝ) * (F : ℝ) ≤ (n : ℝ) * (1 + 8 / (P : ℝ)) := by
    have hnk : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n k
    have hk_r : (L : ℝ) * (1 - 2 / (P : ℝ)) ≤ (k : ℝ) := by
      have hsr : (s : ℝ) ≤ 2 * (L : ℝ) / (P : ℝ) := by
        rw [le_div_iff₀ hP_pos]; exact_mod_cast hs_mul
      have hks : (k : ℝ) + (s : ℝ) = (L : ℝ) := by exact_mod_cast hk_eq
      have : (L : ℝ) * (1 - 2 / (P : ℝ)) = (L : ℝ) - 2 * (L : ℝ) / (P : ℝ) := by ring
      linarith
    have hinv : (L : ℝ) / (k : ℝ) ≤ 1 + 4 / (P : ℝ) := by
      rw [div_le_iff₀ hk_pos_r]
      have hsq : 8 / (P : ℝ) ^ 2 ≤ 2 / (P : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hP_pos]; nlinarith
      have hprod : 1 ≤ (1 - 2 / (P : ℝ)) * (1 + 4 / (P : ℝ)) := by
        have : (1 - 2 / (P : ℝ)) * (1 + 4 / (P : ℝ)) = 1 + 2 / (P : ℝ) - 8 / (P : ℝ) ^ 2 := by
          ring
        linarith
      calc (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
        _ ≤ (L : ℝ) * ((1 - 2 / (P : ℝ)) * (1 + 4 / (P : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg L)
        _ = (L : ℝ) * (1 - 2 / (P : ℝ)) * (1 + 4 / (P : ℝ)) := by ring
        _ ≤ (k : ℝ) * (1 + 4 / (P : ℝ)) := mul_le_mul_of_nonneg_right hk_r (by positivity)
        _ = (1 + 4 / (P : ℝ)) * (k : ℝ) := mul_comm _ _
    have hmul : (1 + 4 / (P : ℝ)) * (1 + 3 / (P : ℝ)) ≤ 1 + 8 / (P : ℝ) := by
      have hsq : 12 / (P : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hP_pos]; nlinarith
      have h1 : (1 + 4 / (P : ℝ)) * (1 + 3 / (P : ℝ)) =
          1 + 7 / (P : ℝ) + 12 / (P : ℝ) ^ 2 := by ring
      have h2 : 1 + 7 / (P : ℝ) + 1 / (P : ℝ) = 1 + 8 / (P : ℝ) := by ring
      linarith
    have hFK : (F : ℝ) ≤ (k : ℝ) * (1 + 8 / (P : ℝ)) := by
      have hFL : (F : ℝ) / (k : ℝ) ≤ (1 + 4 / (P : ℝ)) * (1 + 3 / (P : ℝ)) :=
        calc (F : ℝ) / (k : ℝ) ≤ (L : ℝ) * (1 + 3 / (P : ℝ)) / (k : ℝ) :=
              div_le_div_of_nonneg_right hF_real hk_pos_r.le
          _ = ((L : ℝ) / (k : ℝ)) * (1 + 3 / (P : ℝ)) := by ring
          _ ≤ (1 + 4 / (P : ℝ)) * (1 + 3 / (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
      linarith [(div_le_iff₀ hk_pos_r).mp (hFL.trans hmul)]
    calc ((n / k : ℕ) : ℝ) * (F : ℝ)
        ≤ ((n / k : ℕ) : ℝ) * ((k : ℝ) * (1 + 8 / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left hFK (Nat.cast_nonneg _)
      _ = (((n / k : ℕ) : ℝ) * (k : ℝ)) * (1 + 8 / (P : ℝ)) := by ring
      _ ≤ (n : ℝ) * (1 + 8 / (P : ℝ)) := mul_le_mul_of_nonneg_right hnk (by positivity)
  have h2k_F : ((2 ^ k : ℕ) : ℝ) * (F : ℝ) ≤ 2 * (n : ℝ) / (P : ℝ) := by
    have h2k_Lr : ((2 ^ k : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; exact_mod_cast h2k_L
    have : 2 * ((n : ℝ) / (P : ℝ)) = 2 * (n : ℝ) / (P : ℝ) := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ k)]
  have hrem : (F : ℝ) + 3 * ((L : ℝ) + 1) + 4 ≤ 6 * (n : ℝ) / (P : ℝ) := by
    have hdiv : ((n / P : ℕ) : ℝ) ≤ (n : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; exact_mod_cast Nat.div_mul_le_self n P
    have hLr : (L : ℝ) ≤ (A : ℝ) + ((n / P : ℕ) : ℝ) := by exact_mod_cast hL_bound
    have h5 : 5 * (A : ℝ) + 7 ≤ (n : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have : (P : ℝ) * (5 * (A : ℝ) + 12) ≤ (n : ℝ) := by exact_mod_cast hL_le_n
      nlinarith
    have : 6 * ((n : ℝ) / (P : ℝ)) = 6 * (n : ℝ) / (P : ℝ) := by ring
    linarith
  have hdivB : 3 * (((2 * n) / P : ℕ) : ℝ) ≤ 6 * (n : ℝ) / (P : ℝ) := by
    have h1 : (((2 * n) / P : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; exact_mod_cast Nat.div_mul_le_self (2 * n) P
    have : 3 * ((2 * (n : ℝ)) / (P : ℝ)) = 6 * (n : ℝ) / (P : ℝ) := by ring
    linarith
  have hcode_r : (codeLen : ℝ) ≤
      (c : ℝ) * (F : ℝ) + 3 * (((2 * n) / P : ℕ) : ℝ) + 3 * ((L : ℝ) + 1) + 4 := by
    exact_mod_cast hcode
  have hc_r : (c : ℝ) ≤ ((n / k : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  have hmul : (c : ℝ) * (F : ℝ) ≤
      ((n / k : ℕ) : ℝ) * (F : ℝ) + ((2 ^ k : ℕ) : ℝ) * (F : ℝ) + (F : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) F]
  have h22 : (22 : ℝ) / (P : ℝ) ≤ ε :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hP_pos.le) hP_eps
  have htot : (codeLen : ℝ) ≤ (1 + 22 / (P : ℝ)) * (n : ℝ) := by
    have : (n : ℝ) * (1 + 8 / (P : ℝ)) + 2 * (n : ℝ) / (P : ℝ) + 6 * (n : ℝ) / (P : ℝ) +
        6 * (n : ℝ) / (P : ℝ) = (1 + 22 / (P : ℝ)) * (n : ℝ) := by ring
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Universal asymptotic length bound**: for every `ε > 0`, every sufficiently long binary word
`w` satisfies `|(lz77Code w)| ≤ (1 + ε) |w|`. -/
theorem lz77Code_length_asymptotic :
    ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ w : List Bool, M ≤ w.length →
        ((lz77Code w).length : ℝ) ≤ (1 + ε) * (w.length : ℝ) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (24 / ε)
  let A : ℕ := max m 4
  have hA4 : 4 ≤ A := le_max_right m 4
  have hP16 : 16 ≤ 2 ^ A :=
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA4
  have hP_eps : (24 : ℝ) / ((2 ^ A : ℕ) : ℝ) ≤ ε := by
    have hpos : (0 : ℝ) < ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos A
    rw [div_le_iff₀ hpos]
    have h1 : 24 ≤ (m : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hm.le; linarith
    have h2 : (m : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
      exact_mod_cast le_trans (le_max_left m 4) Nat.lt_two_pow_self.le
    nlinarith
  let L₀ : ℕ := 2 ^ A * (5 * A + 12)
  refine ⟨2 ^ L₀, fun w hw ↦ ?_⟩
  let n := w.length
  let L := Nat.log2 n
  have hn_pos : 1 ≤ n := lt_of_lt_of_le (Nat.two_pow_pos L₀) hw
  have hL_ge : 2 ^ A * (5 * A + 12) ≤ L := (Nat.le_log2 (by omega)).mpr hw
  have h2L_le_n : 2 ^ L ≤ n := by
    rw [show L = Nat.log 2 n from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlog_n1 : Nat.log2 (n + 1) ≤ L + 1 := by
    have h1 := log2_mono (show n + 1 ≤ 2 * n by omega)
    have h2 := log2_two_mul hn_pos
    omega
  let s := Nat.log2 (L + 1) + A + 1
  have hs_le : s ≤ A + (L + 1) / 2 ^ A + A + 1 := by
    have := log2_le_add_div_two_pow A (L + 1); omega
  have hs_mul : s * 2 ^ A ≤ 2 * L := by
    have hdiv : (L + 1) / 2 ^ A * 2 ^ A ≤ L + 1 := Nat.div_mul_le_self (L + 1) (2 ^ A)
    have h1 : (2 * A + 1) * 2 ^ A + (L + 1) ≤ 2 * L := by nlinarith
    have h2 : s * 2 ^ A ≤ (2 * A + 1) * 2 ^ A + (L + 1) / 2 ^ A * 2 ^ A := by nlinarith
    omega
  have hs_lt_L : s < L := by
    have hL_pos : 1 ≤ L := by nlinarith
    have : 2 * L < 16 * L := by omega
    nlinarith
  let k := L - s
  have h2k_L : 2 ^ k * L * 2 ^ A ≤ n := by
    have hlt : L + 1 < 2 ^ (Nat.log2 (L + 1) + 1) :=
      (Nat.log2_lt (Nat.succ_ne_zero L)).mp (Nat.lt_succ_self _)
    have hs_eq : 2 ^ s = 2 ^ (Nat.log2 (L + 1) + 1) * 2 ^ A := by
      rw [← pow_add]; congr 1; omega
    have h2s_ge : L * 2 ^ A ≤ 2 ^ s := by rw [hs_eq]; nlinarith
    calc 2 ^ k * L * 2 ^ A = 2 ^ k * (L * 2 ^ A) := by ring
      _ ≤ 2 ^ k * 2 ^ s := Nat.mul_le_mul_left _ h2s_ge
      _ = 2 ^ (k + s) := (pow_add 2 k s).symm
      _ = 2 ^ L := by congr 1; omega
      _ ≤ n := h2L_le_n
  let F := Nat.log2 (n + 1) + 2 * Nat.log2 (Nat.log2 (n + 1) + 1) + 3 * A + 7
  have hF_nat : F ≤ L + 2 * ((L + 2) / 2 ^ A) + 5 * A + 8 := by
    have h1 := log2_mono (show Nat.log2 (n + 1) + 1 ≤ L + 2 by omega)
    have h2 := log2_le_add_div_two_pow A (L + 2)
    omega
  have hcode : (lz77Code w).length ≤
      lzComplexity w * F + 3 * ((2 * n) / 2 ^ A) + 3 * (L + 1) + 4 := by
    have hnat := length_lz77Code_le_nat w A
    change (lz77Code w).length ≤
      lzComplexity w * F + 3 * ((2 * n) / 2 ^ A) + 3 * Nat.log2 (n + 1) + 4 at hnat
    omega
  exact lz77Code_asymp_real hP16 hP_eps hL_ge (le_trans Nat.lt_two_pow_self.le hw)
    (log2_le_add_div_two_pow A n) hF_nat hs_mul (by omega) (by omega) h2k_L
    (lzComplexity_le_div_add_two_pow w k (by omega)) hcode

private lemma drop_take_append_left {w v : List Bool} {i len : ℕ} (h : i + len ≤ w.length) :
    ((w ++ v).drop i).take len = (w.drop i).take len := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private lemma lzReproducible_append_iff {w v : List Bool} {pos len : ℕ}
    (h : pos + len ≤ w.length) : lzReproducible (w ++ v) pos len ↔ lzReproducible w pos len := by
  simp only [lzReproducible_iff]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rw [drop_take_append_left (by omega), drop_take_append_left h]

private lemma lz77FindPos_append {w v : List Bool} {pos len : ℕ} (h : pos + len ≤ w.length) :
    lz77FindPos (w ++ v) pos len = lz77FindPos w pos len := by
  simp only [lz77FindPos]
  congr 1
  refine List.find?_congr fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  rw [drop_take_append_left (by omega), drop_take_append_left h]

private lemma lzPhraseLen_append_eq {w v : List Bool} {pos : ℕ}
    (h : pos + lzPhraseLen w pos < w.length) :
    lzPhraseLen (w ++ v) pos = lzPhraseLen w pos := by
  have hp : pos < w.length := by omega
  rw [lzPhraseLen_eq_iff (by simp; omega) (one_le_lzPhraseLen hp) (by simp; omega)]
  refine ⟨Or.inr ?_, fun m hm1 hm2 ↦ ?_⟩
  · rw [lzReproducible_append_iff (by omega)]; exact not_lzReproducible_lzPhraseLen_of_lt h
  · rw [lzReproducible_append_iff (by omega)]; exact lzReproducible_of_lt_lzPhraseLen hm1 hm2

private lemma lzPhraseLen_le_append {w v : List Bool} {pos : ℕ} (hp : pos < w.length) :
    lzPhraseLen w pos ≤ lzPhraseLen (w ++ v) pos := by
  have hp' : pos < (w ++ v).length := by simp; omega
  have hk1 := one_le_lzPhraseLen hp'
  by_cases h1 : lzPhraseLen w pos ≤ 1
  · omega
  · have hm1 : 1 ≤ lzPhraseLen w pos - 1 := by omega
    have hpk := add_lzPhraseLen_le hp.le
    have hrep_w : lzReproducible w pos (lzPhraseLen w pos - 1) :=
      lzReproducible_of_lt_lzPhraseLen hm1 (by omega)
    have hrep' : lzReproducible (w ++ v) pos (lzPhraseLen w pos - 1) :=
      (lzReproducible_append_iff (w := w) (v := v) (by omega)).mpr hrep_w
    have hlt' := (lt_lzPhraseLen_iff hp' hm1).mpr ⟨by simp; omega, hrep'⟩
    omega

private lemma lz77ParseAux_pairs_le (w : List Bool) (pos : ℕ) :
    ∀ p ∈ lz77ParseAux w pos, p.1 ≤ w.length ∧ p.2 ≤ w.length := by
  refine lz77Parse_recOn w
    (fun q ↦ ∀ p ∈ lz77ParseAux w q, p.1 ≤ w.length ∧ p.2 ≤ w.length) ?_ ?_ pos
  · intro q hq p hp; rw [lz77ParseAux_of_le hq] at hp; cases hp
  · intro q hq ih p hp
    rw [lz77ParseAux_of_lt hq] at hp; dsimp only at hp
    set k := lzPhraseLen w q
    have hqk := add_lzPhraseLen_le hq.le
    by_cases hrep : lzReproducible w q k
    · simp only [hrep, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have hj := (lz77FindPos_spec hrep).1; exact ⟨by omega, by omega⟩
      · exact ih p hp
    · simp only [hrep, ↓reduceIte] at hp
      by_cases hk1 : k = 1
      · simp only [hk1, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases w.getD q false <;> simp; omega
        · exact ih p (by simpa [hk1] using hp)
      · simp only [hk1, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · have hrep_pred : lzReproducible w q (k - 1) :=
            lzReproducible_pred_lzPhraseLen (S := w) (pos_of_lzPhraseLen_ne_one hq hk1)
          have hj := (lz77FindPos_spec hrep_pred).1
          exact ⟨by omega, by omega⟩
        · cases w.getD (q + k - 1) false <;> simp; omega
        · exact ih p hp

private lemma lz77ParseAux_dup_suffix (p u : List Bool) {pos : ℕ}
    (hge : (p ++ u).length ≤ pos) (hlt : pos < (p ++ u ++ u).length) :
    (lz77ParseAux (p ++ u ++ u) pos).length ≤ 1 := by
  set w := p ++ u ++ u
  set rem := w.length - pos
  have hwlen : w.length = (p ++ u).length + u.length := List.length_append
  have hrep : lzReproducible w pos rem := by
    set r := pos - (p ++ u).length
    have hr : r < u.length := by omega
    have hrem_eq : rem = u.length - r := by omega
    refine ⟨p.length + r, by simp [r] at hge ⊢; omega, ?_⟩
    have h1 : (w.drop (p.length + r)).take rem = u.drop r := by
      rw [show w = p ++ (u ++ u) from List.append_assoc p u u, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
        List.drop_append_of_le_length hr.le, List.take_append_of_le_length (by simp [hrem_eq]),
        List.take_of_length_le (by simp [hrem_eq])]
    have h2 : (w.drop pos).take rem = u.drop r := by
      rw [show pos = (p ++ u).length + r by omega, show w = (p ++ u) ++ u from rfl,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.take_of_length_le (by simp [hrem_eq])]
    rw [h1, h2]
  have hk : lzPhraseLen w pos = rem := by
    rw [lzPhraseLen_eq_iff hlt (by omega) (by omega)]
    exact ⟨Or.inl (by omega), fun _ _ hm2 ↦ lzReproducible_of_le hm2.le hrep⟩
  rw [lz77ParseAux_of_lt hlt]; dsimp only
  simp only [hk, hrep, ↓reduceIte, lz77ParseAux_of_le (show w.length ≤ pos + rem by omega),
    List.length_singleton, le_refl]

private lemma lz77ParseAux_dup_decomp (p u : List Bool) (pos : ℕ) (hpos : pos ≤ (p ++ u).length) :
    ∃ pref tail₁ tail₂ : List (ℕ × ℕ),
      lz77ParseAux (p ++ u) pos = pref ++ tail₁ ∧
      lz77ParseAux (p ++ u ++ u) pos = pref ++ tail₂ ∧
      tail₂.length ≤ 3 := by
  set w₁ := p ++ u
  set w₂ := p ++ u ++ u
  refine lz77Parse_recOn w₁
    (fun q ↦ q ≤ w₁.length → ∃ pref tail₁ tail₂ : List (ℕ × ℕ),
      lz77ParseAux w₁ q = pref ++ tail₁ ∧
      lz77ParseAux w₂ q = pref ++ tail₂ ∧
      tail₂.length ≤ 3) ?_ ?_ pos hpos
  · intro q hq _
    have hq_eq : q = w₁.length := by omega
    subst hq_eq
    refine ⟨[], [], lz77ParseAux w₂ w₁.length, by simp [lz77ParseAux_of_le], by simp, ?_⟩
    by_cases hlt : w₁.length < w₂.length
    · exact (lz77ParseAux_dup_suffix p u le_rfl hlt).trans (by decide)
    · rw [lz77ParseAux_of_le (Nat.le_of_not_lt hlt)]; simp
  · intro q hq ih _
    set k₁ := lzPhraseLen w₁ q
    have hqk₁ : q + k₁ ≤ w₁.length := add_lzPhraseLen_le hq.le
    have hq2 : q < w₂.length := by simp [w₂, w₁] at hq ⊢; omega
    by_cases hlt_end : q + k₁ < w₁.length
    · obtain ⟨pref, tail₁, tail₂, h1, h2, hlen⟩ := ih hqk₁
      have hk_eq : lzPhraseLen w₂ q = k₁ := lzPhraseLen_append_eq hlt_end
      have hnot_rep : ¬ lzReproducible w₁ q k₁ := not_lzReproducible_lzPhraseLen_of_lt hlt_end
      have hnot_rep2 : ¬ lzReproducible w₂ q k₁ := by rwa [lzReproducible_append_iff hqk₁]
      rw [lz77ParseAux_of_lt hq, lz77ParseAux_of_lt hq2]; dsimp only
      rw [show lzPhraseLen w₁ q = k₁ from rfl, hk_eq]
      simp only [hnot_rep, hnot_rep2, ↓reduceIte]
      by_cases hk1_eq : k₁ = 1
      · simp only [hk1_eq, ↓reduceIte]
        have hget : w₂.getD q false = w₁.getD q false := by
          rw [getD_eq_getElem hq2, getD_eq_getElem hq, List.getElem_append_left hq]
        rw [hget]
        refine ⟨(0, if w₁.getD q false then 1 else 0) :: pref, tail₁, tail₂, ?_, ?_, hlen⟩
        · rw [← hk1_eq, h1, List.cons_append]
        · rw [← hk1_eq, h2, List.cons_append]
      · simp only [hk1_eq, ↓reduceIte]
        have hfind : lz77FindPos w₂ q (k₁ - 1) = lz77FindPos w₁ q (k₁ - 1) :=
          lz77FindPos_append (w := w₁) (v := u) (by omega)
        have hget : w₂.getD (q + k₁ - 1) false = w₁.getD (q + k₁ - 1) false := by
          have hi : q + k₁ - 1 < w₁.length := by omega
          have hi2 : q + k₁ - 1 < w₂.length := by simp [w₂, w₁] at hi ⊢; omega
          rw [getD_eq_getElem hi2, getD_eq_getElem hi, List.getElem_append_left hi]
        rw [hfind, hget, h1, h2]
        exact ⟨(lz77FindPos w₁ q (k₁ - 1) + 1, k₁ - 1) ::
            (0, if w₁.getD (q + k₁ - 1) false then 1 else 0) :: pref, tail₁, tail₂,
          rfl, rfl, hlen⟩
    · have hk2_ge : k₁ ≤ lzPhraseLen w₂ q := lzPhraseLen_le_append hq
      have hge2 : (p ++ u).length ≤ q + lzPhraseLen w₂ q := by
        change w₁.length ≤ q + lzPhraseLen w₂ q; omega
      have htail_len : (lz77ParseAux w₂ (q + lzPhraseLen w₂ q)).length ≤ 1 := by
        by_cases hlt2 : q + lzPhraseLen w₂ q < w₂.length
        · exact lz77ParseAux_dup_suffix p u hge2 hlt2
        · rw [lz77ParseAux_of_le (Nat.le_of_not_lt hlt2)]; simp
      refine ⟨[], lz77ParseAux w₁ q, lz77ParseAux w₂ q, by simp, by simp, ?_⟩
      rw [lz77ParseAux_of_lt hq2]; dsimp only
      by_cases hr : lzReproducible w₂ q (lzPhraseLen w₂ q)
      · simp only [hr, ↓reduceIte, List.length_cons]; omega
      · simp only [hr, ↓reduceIte]
        by_cases h1 : lzPhraseLen w₂ q = 1
        · simp only [h1, ↓reduceIte, List.length_cons]
          rw [h1] at htail_len; omega
        · simp only [h1, ↓reduceIte, List.length_cons]; omega

/-- **Doubled-suffix compression bound**: duplicating a suffix `u` after `p ++ u` increases the
LZ77 code length by at most `24 * Nat.log2 (|p ++ u ++ u| + 2) + 100`. -/
theorem length_lz77Code_append_dup_le (p u : List Bool) :
    (lz77Code (p ++ u ++ u)).length ≤
      (lz77Code (p ++ u)).length + 24 * Nat.log2 ((p ++ u ++ u).length + 2) + 100 := by
  set w₁ := p ++ u
  set w₂ := p ++ u ++ u
  obtain ⟨pref, tail₁, tail₂, h1, h2, hlen⟩ := lz77ParseAux_dup_decomp p u 0 (Nat.zero_le _)
  have hp1 : lz77Parse w₁ = pref ++ tail₁ := h1
  have hp2 : lz77Parse w₂ = pref ++ tail₂ := h2
  have hbody_tail2 : lz77BodyLen tail₂ ≤ tail₂.length * (6 * Nat.log2 (w₂.length + 1) + 2) := by
    have hmem : ∀ q ∈ tail₂, q.1 ≤ w₂.length ∧ q.2 ≤ w₂.length := fun q hq ↦
      lz77ParseAux_pairs_le w₂ 0 q
        (by rw [← lz77Parse_def, hp2]; exact List.mem_append_right _ hq)
    clear hp2 h2 hlen
    induction tail₂ with
    | nil => simp [lz77BodyLen]
    | cons q qs ih =>
      simp only [lz77BodyLen_cons, List.length_cons]
      have hq := hmem q (List.mem_cons_self ..)
      have hqs := ih fun r hr ↦ hmem r (List.mem_cons_of_mem q hr)
      have ha : (eliasDelta q.1).length ≤ 3 * Nat.log2 (w₂.length + 1) + 1 :=
        (length_eliasDelta_le q.1).trans (by
          have := log2_mono (show q.1 + 1 ≤ w₂.length + 1 by omega); omega)
      have hb : (eliasDelta q.2).length ≤ 3 * Nat.log2 (w₂.length + 1) + 1 :=
        (length_eliasDelta_le q.2).trans (by
          have := log2_mono (show q.2 + 1 ≤ w₂.length + 1 by omega); omega)
      nlinarith
  have hhead2 := length_eliasDelta_lz77Parse_le w₂
  rw [hp2] at hhead2
  have hlog_mon : Nat.log2 (w₂.length + 1) ≤ Nat.log2 (w₂.length + 2) := log2_mono (by omega)
  have hba : ∀ a b : List (ℕ × ℕ), lz77BodyLen (a ++ b) = lz77BodyLen a + lz77BodyLen b :=
    fun a b ↦ by simp [lz77BodyLen]
  rw [lz77Code_def, lz77Code_def, length_lz77EncodePairs, length_lz77EncodePairs,
    hp1, hp2, hba, hba]
  nlinarith

end Bounds

end PaperLib.InformationTheory
