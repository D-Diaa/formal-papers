module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree

import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
import Mathlib.Basic.Denumerable
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Tree.Basic
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix-Free Encodable Combinators, Elias Codes ($\gamma, \delta, \omega$), and Kraft–McMillan

This module develops self-delimiting prefix-free encodings, algebraic and inductive type
combinators, Elias's universal integer codes ($\gamma, \delta, \omega$), and the countable
Kraft–McMillan characterization over binary alphabets under standard Lean axioms:

1. **`PaperLib.InformationTheory.SourceCoding.PrefixFreeEncoding`**:
   Typeclass equipping `α : Type*` with nonempty `encode : α → List Bool` and streaming
   `decodeStep : List Bool → Option (α × List Bool)` satisfying
   `decodeStep (encode a ++ rest) = some (a, rest)`, yielding `toEncodable`,
   `isPrefixFree_range`, `isUniquelyDecodable_range`, `concatEncode`, `concatDecode`,
   `concatEncodeEmb`, and closures under `PUnit`, `Bool`, `Fin n`, `α × β`, `α ⊕ β`, `List α`,
   `BinaryTree α`, and `Equiv`.
2. **`eliasGammaDeltaOmega_prefixFree_uniqueConcat`**:
   Textbook Elias $\gamma$, $\delta$, and recursive $\omega$ codes on `ℕ+` (and shifted `ℕ`),
   verified via `omegaDecodeAux 1 (omegaBody n ++ r) = omegaDecodeAux n r`, sharp length formulas,
   `Real.logb 2` bounds, stream embeddings, and separation witnesses.
3. **`kraftMcMillan_countablePrefixFree_iff`**:
   For `[Countable ι]` and `ℓ : ι → ℕ`, `(∃ c : ι → List Bool, Function.Injective c ∧
   InformationTheory.IsPrefixFree (Set.range c) ∧ ∀ i, (c i).length = ℓ i) ↔
   ∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i ≤ 1`, plus `ℝ`, `InformationTheory.IsUniquelyDecodable`
   (`[Nontrivial ι]`), and `tsum_real_two_inv_pow_length_le_one_of_isUniquelyDecodable` bounds.

## Formalization notes

None.
-/

public section

open scoped ENNReal

namespace PaperLib.InformationTheory.SourceCoding

/-! ## Section 1: MSB Bit Extraction and Bijection `List Bool ≃ ℕ` -/

/-- Most-significant-bit-first extraction of the low `k` binary bits of `m`. -/
def bitsMSB (k m : ℕ) : List Bool := (List.range k).map fun i ↦ Nat.testBit m (k - 1 - i)

/-- Definitional unfolding of `bitsMSB`. -/
lemma bitsMSB_def (k m : ℕ) :
    bitsMSB k m = (List.range k).map fun i ↦ Nat.testBit m (k - 1 - i) := by rfl

/-- `bitsMSB 0 m` is empty. -/
@[simp] lemma bitsMSB_zero (m : ℕ) : bitsMSB 0 m = [] := by rw [bitsMSB_def]; rfl

/-- Exact length of `bitsMSB k m`. -/
@[simp] lemma bitsMSB_length (k m : ℕ) : (bitsMSB k m).length = k := by simp [bitsMSB_def]

/-- Recursive decomposition of `bitsMSB (k + 1) m` separating the least significant bit. -/
lemma bitsMSB_succ (k m : ℕ) :
    bitsMSB (k + 1) m = bitsMSB k (m / 2) ++ [decide (m % 2 = 1)] := by
  simp only [bitsMSB_def, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left; intro i hi
    have hlt : i < k := List.mem_range.mp hi
    rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.testBit_succ]
  · simp [Nat.testBit_zero]

/-- One Horner step accumulating an MSB-first bit onto `acc`. -/
def stepMSB (acc : ℕ) (b : Bool) : ℕ := 2 * acc + if b then 1 else 0

/-- Definitional unfolding of `stepMSB`. -/
lemma stepMSB_def (acc : ℕ) (b : Bool) : stepMSB acc b = 2 * acc + if b then 1 else 0 := by rfl

/-- Pointwise evaluation of `stepMSB`. -/
@[simp] lemma stepMSB_apply (acc : ℕ) (b : Bool) :
    stepMSB acc b = 2 * acc + if b then 1 else 0 := by rfl

private lemma mod_eq_sub_of_lt {a b k c : ℕ} (h : a = b + k * c) (hb : b < k) : a % k = b := by
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Folding `stepMSB` over `bitsMSB k m` recovers `init * 2 ^ k + m % 2 ^ k`. -/
theorem foldl_stepMSB_bitsMSB (k m init : ℕ) :
    (bitsMSB k m).foldl stepMSB init = init * 2 ^ k + m % 2 ^ k := by
  induction k generalizing m init with
  | zero => simp [bitsMSB_zero, Nat.mod_one]
  | succ k ih =>
    rw [bitsMSB_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, stepMSB_apply]
    have hbit : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      by_cases h : m % 2 = 1 <;> [simp [h]; (simp [h]; omega)]
    have hdivmod : m % 2 ^ (k + 1) = 2 * ((m / 2) % 2 ^ k) + m % 2 := by
      have h1 := Nat.div_add_mod m 2; have h2 := Nat.div_add_mod (m / 2) (2 ^ k)
      have ha : (m / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by decide) k)
      have hb : m % 2 < 2 := Nat.mod_lt _ (by decide)
      refine mod_eq_sub_of_lt (c := m / 2 / 2 ^ k) ?_ (by rw [pow_succ']; omega)
      rw [pow_succ']; linarith
    rw [hbit, hdivmod, pow_succ']; ring

/-- Folding `stepMSB` from `1` over the `Nat.log 2 n` low bits of positive `n` recovers `n`. -/
theorem foldl_stepMSB_bitsMSB_log {n : ℕ} (hn : 0 < n) :
    (bitsMSB (Nat.log 2 n) n).foldl stepMSB 1 = n := by
  rw [foldl_stepMSB_bitsMSB, one_mul]
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hsub : n % 2 ^ Nat.log 2 n = n - 2 ^ Nat.log 2 n :=
    mod_eq_sub_of_lt (by rw [mul_one, Nat.sub_add_cancel hge]) (by rw [pow_succ'] at hlt; omega)
  rw [hsub]; omega

/-- Folding `stepMSB` from `0` over `bitsMSB k m` recovers `m` whenever `m < 2 ^ k`. -/
theorem foldl_stepMSB_bitsMSB_lt {k m : ℕ} (hm : m < 2 ^ k) :
    (bitsMSB k m).foldl stepMSB 0 = m := by
  rw [foldl_stepMSB_bitsMSB, zero_mul, zero_add, Nat.mod_eq_of_lt hm]

private theorem foldl_stepMSB_bounds (bs : List Bool) (init : ℕ) :
    init * 2 ^ bs.length ≤ bs.foldl stepMSB init ∧
      bs.foldl stepMSB init < (init + 1) * 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ, stepMSB_apply]
    cases b <;> simp <;> constructor <;> linarith

private theorem bitsMSB_foldl_stepMSB (bs : List Bool) (init : ℕ) :
    bitsMSB bs.length (bs.foldl stepMSB init) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rw [List.length_nil, bitsMSB_zero]
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, bitsMSB_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, stepMSB_apply]
    have hdiv : (2 * bs.foldl stepMSB init + if b then 1 else 0) / 2 =
        bs.foldl stepMSB init := by cases b <;> [simp; (simp; omega)]
    have hmod : decide ((2 * bs.foldl stepMSB init + if b then 1 else 0) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

private theorem bitsEquivNat_aux (bs : List Bool) :
    Nat.log 2 (bs.foldl stepMSB 1) = bs.length ∧ 1 ≤ bs.foldl stepMSB 1 := by
  have ⟨hlo, hhi⟩ := foldl_stepMSB_bounds bs 1
  exact ⟨Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hlo) (by simpa [pow_succ'] using hhi),
    le_trans (by simpa using Nat.one_le_pow bs.length 2 (by decide)) hlo⟩

/-- Constructive equivalence `List Bool ≃ ℕ` prepending a leading `true` bit and subtracting `1`. -/
def bitsEquivNat : List Bool ≃ ℕ where
  toFun bs := bs.foldl stepMSB 1 - 1
  invFun n := bitsMSB (Nat.log 2 (n + 1)) (n + 1)
  left_inv bs := by
    have ⟨hlog, hpos⟩ := bitsEquivNat_aux bs
    change bitsMSB (Nat.log 2 (bs.foldl stepMSB 1 - 1 + 1)) (bs.foldl stepMSB 1 - 1 + 1) = bs
    rw [show bs.foldl stepMSB 1 - 1 + 1 = bs.foldl stepMSB 1 by omega, hlog,
      bitsMSB_foldl_stepMSB]
  right_inv n := by
    change (bitsMSB (Nat.log 2 (n + 1)) (n + 1)).foldl stepMSB 1 - 1 = n
    rw [foldl_stepMSB_bitsMSB_log (Nat.succ_pos n)]; omega

/-- Pointwise forward evaluation of `bitsEquivNat`. -/
lemma bitsEquivNat_apply (bs : List Bool) : bitsEquivNat bs = bs.foldl stepMSB 1 - 1 := by rfl

/-- Pointwise inverse evaluation of `bitsEquivNat`. -/
lemma bitsEquivNat_symm_apply (n : ℕ) :
    bitsEquivNat.symm n = bitsMSB (Nat.log 2 (n + 1)) (n + 1) := by rfl

/-- Exact binary length of `bitsEquivNat bs + 1`. -/
@[simp] theorem log_bitsEquivNat_add_one (bs : List Bool) :
    Nat.log 2 (bitsEquivNat bs + 1) = bs.length := by
  have ⟨hlog, hpos⟩ := bitsEquivNat_aux bs
  rw [bitsEquivNat_apply, show bs.foldl stepMSB 1 - 1 + 1 = bs.foldl stepMSB 1 by omega, hlog]

/-! ## Section 2: `PrefixFreeEncoding`, Concatenation, and Combinators -/

/-- A type equipped with a nonempty self-delimiting binary prefix-free code and streaming
decoder. -/
class PrefixFreeEncoding (α : Type*) where
  /-- Encodes each element to a nonempty binary codeword. -/
  encode : α → List Bool
  /-- Consumes one leading codeword from a bit stream and returns the tail. -/
  decodeStep : List Bool → Option (α × List Bool)
  encode_ne_nil : ∀ a : α, encode a ≠ []
  decodeStep_encode_append : ∀ (a : α) (rest : List Bool),
    decodeStep (encode a ++ rest) = some (a, rest)

namespace PrefixFreeEncoding

/-- Single-codeword decoding without trailing bits. -/
@[simp] theorem decodeStep_encode {α : Type*} [PrefixFreeEncoding α] (a : α) :
    decodeStep (encode a) = some (a, []) := by simpa using decodeStep_encode_append a []

/-- Every codeword in a `PrefixFreeEncoding` has positive bit length. -/
theorem encode_length_pos {α : Type*} [PrefixFreeEncoding α] (a : α) :
    0 < (encode a).length := List.length_pos_iff_ne_nil.mpr (encode_ne_nil a)

/-- Prefix-comparability characterization for `PrefixFreeEncoding.encode`. -/
@[simp] theorem encode_prefix_iff {α : Type*} [PrefixFreeEncoding α] {a b : α} :
    encode a <+: encode b ↔ a = b := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h ▸ List.prefix_rfl⟩
  have hdec := congrArg (decodeStep (α := α)) hr
  rw [decodeStep_encode_append, decodeStep_encode] at hdec
  exact (Prod.mk.inj (Option.some.inj hdec)).1

/-- Injectivity of `PrefixFreeEncoding.encode`. -/
theorem encode_injective {α : Type*} [PrefixFreeEncoding α] :
    Function.Injective (encode : α → List Bool) :=
  fun _ _ h ↦ encode_prefix_iff.mp (h ▸ List.prefix_rfl)

/-- The codeword range of any `PrefixFreeEncoding` is `InformationTheory.IsPrefixFree`. -/
theorem isPrefixFree_range (α : Type*) [PrefixFreeEncoding α] :
    _root_.InformationTheory.IsPrefixFree (Set.range (encode : α → List Bool)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hpref; rw [encode_prefix_iff.mp hpref]

/-- The codeword range of any `PrefixFreeEncoding` is `InformationTheory.IsUniquelyDecodable`. -/
theorem isUniquelyDecodable_range (α : Type*) [PrefixFreeEncoding α] :
    _root_.InformationTheory.IsUniquelyDecodable (Set.range (encode : α → List Bool)) :=
  (isPrefixFree_range α).isUniquelyDecodable fun ⟨a, ha⟩ ↦ encode_ne_nil a ha

/-- Constructive `Encodable` structure induced by a `PrefixFreeEncoding`. -/
@[instance_reducible] def toEncodable (α : Type*) [PrefixFreeEncoding α] : Encodable α :=
  ⟨fun a ↦ bitsEquivNat (encode a), fun n ↦ (decodeStep (bitsEquivNat.symm n)).map Prod.fst,
    fun a ↦ by simp⟩

/-- Pointwise evaluation of `@Encodable.encode` induced by `toEncodable`. -/
lemma toEncodable_encode {α : Type*} [PrefixFreeEncoding α] (a : α) :
    @Encodable.encode α (toEncodable α) a = bitsEquivNat (encode a) := by rfl

/-- Exact binary length identity for `toEncodable`. -/
theorem log_toEncodable_encode_add_one {α : Type*} [PrefixFreeEncoding α] (a : α) :
    Nat.log 2 (@Encodable.encode α (toEncodable α) a + 1) = (encode a).length := by
  rw [toEncodable_encode, log_bitsEquivNat_add_one]

/-- Concatenation encoder for finite lists of symbols in `α`. -/
def concatEncode {α : Type*} [PrefixFreeEncoding α] (xs : List α) : List Bool := xs.flatMap encode

/-- Definitional unfolding of `concatEncode`. -/
lemma concatEncode_def {α : Type*} [PrefixFreeEncoding α] (xs : List α) :
    concatEncode xs = xs.flatMap encode := by rfl

/-- Concatenation encoding of `[]`. -/
@[simp] lemma concatEncode_nil {α : Type*} [PrefixFreeEncoding α] :
    concatEncode ([] : List α) = [] := by rw [concatEncode_def]; rfl

/-- Concatenation encoding of `a :: xs`. -/
@[simp] lemma concatEncode_cons {α : Type*} [PrefixFreeEncoding α] (a : α) (xs : List α) :
    concatEncode (a :: xs) = encode a ++ concatEncode xs := by
  rw [concatEncode_def, concatEncode_def, List.flatMap_cons]

/-- Concatenation encoding distributes over list append. -/
lemma concatEncode_append {α : Type*} [PrefixFreeEncoding α] (xs ys : List α) :
    concatEncode (xs ++ ys) = concatEncode xs ++ concatEncode ys := by
  simp [concatEncode_def, List.flatMap_append]

/-- Every codeword has length at least `1`, so `xs.length ≤ (concatEncode xs).length`. -/
lemma length_le_length_concatEncode {α : Type*} [PrefixFreeEncoding α] (xs : List α) :
    xs.length ≤ (concatEncode xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hpos : 1 ≤ (encode a).length := encode_length_pos a
    simp only [concatEncode_cons, List.length_cons, List.length_append]; omega

/-- Fuel-recursive streaming concatenation decoder helper for `PrefixFreeEncoding`. -/
def concatDecodeAux {α : Type*} [PrefixFreeEncoding α] : ℕ → List Bool → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs@(_ :: _) =>
      match decodeStep (α := α) bs with
      | some (a, rest) => (concatDecodeAux fuel rest).map (a :: ·)
      | none => none

/-- Fuel-bounded concatenation decoder using `bs.length` as fuel. -/
def concatDecode {α : Type*} [PrefixFreeEncoding α] (bs : List Bool) : Option (List α) :=
  concatDecodeAux (α := α) bs.length bs

/-- Definitional unfolding of `concatDecode`. -/
lemma concatDecode_def {α : Type*} [PrefixFreeEncoding α] (bs : List Bool) :
    concatDecode (α := α) bs = concatDecodeAux (α := α) bs.length bs := by rfl

private theorem concatDecodeAux_concatEncode {α : Type*} [PrefixFreeEncoding α] :
    ∀ (xs : List α) (fuel : ℕ), xs.length ≤ fuel →
      concatDecodeAux (α := α) fuel (concatEncode xs) = some xs
  | [], _, _ => by simp [concatDecodeAux]
  | a :: xs, 0, h => by simp at h
  | a :: xs, fuel + 1, h => by
    have hne : encode a ++ concatEncode xs ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (encode_ne_nil a) _
    cases hcons : encode a ++ concatEncode xs with
    | nil => exact (hne hcons).elim
    | cons b bs =>
      rw [concatEncode_cons, hcons]; unfold concatDecodeAux
      rw [← hcons, decodeStep_encode_append]; dsimp only
      rw [concatDecodeAux_concatEncode xs fuel (by simp at h; omega)]; rfl

/-- Exact round-trip decoding of concatenated codewords via `concatDecode`. -/
@[simp] theorem concatDecode_concatEncode {α : Type*} [PrefixFreeEncoding α] (xs : List α) :
    concatDecode (concatEncode xs) = some xs := by
  rw [concatDecode_def]
  exact concatDecodeAux_concatEncode xs (concatEncode xs).length
    (length_le_length_concatEncode xs)

/-- Injectivity of `concatEncode` across arbitrary-length lists `List α`. -/
theorem concatEncode_injective {α : Type*} [PrefixFreeEncoding α] :
    Function.Injective (concatEncode : List α → List Bool) := fun xs ys heq ↦ by
  have hdec := congrArg (concatDecode (α := α)) heq
  rw [concatDecode_concatEncode, concatDecode_concatEncode] at hdec; exact Option.some.inj hdec

/-- Injective stream concatenation embedding `List α ↪ List Bool`. -/
def concatEncodeEmb (α : Type*) [PrefixFreeEncoding α] : List α ↪ List Bool :=
  ⟨concatEncode, concatEncode_injective⟩

/-- Evaluation of `concatEncodeEmb`. -/
@[simp] lemma concatEncodeEmb_apply {α : Type*} [PrefixFreeEncoding α] (xs : List α) :
    concatEncodeEmb α xs = concatEncode xs := by rfl

/-- Transport a `PrefixFreeEncoding` backward along an equivalence `β ≃ α`. -/
@[instance_reducible] def ofEquiv {α β : Type*} [PrefixFreeEncoding α] (e : β ≃ α) :
    PrefixFreeEncoding β where
  encode b := encode (e b)
  decodeStep bs := (decodeStep bs).map fun p ↦ (e.symm p.1, p.2)
  encode_ne_nil b := encode_ne_nil (e b)
  decodeStep_encode_append b rest := by simp [decodeStep_encode_append]

/-- Evaluation of `encode` for `PrefixFreeEncoding.ofEquiv`. -/
@[simp] lemma ofEquiv_encode {α β : Type*} [PrefixFreeEncoding α] (e : β ≃ α) (b : β) :
    @encode β (ofEquiv e) b = encode (e b) := by rfl

/-- Evaluation of `decodeStep` for `PrefixFreeEncoding.ofEquiv`. -/
@[simp] lemma ofEquiv_decodeStep {α β : Type*} [PrefixFreeEncoding α] (e : β ≃ α)
    (bs : List Bool) :
    @decodeStep β (ofEquiv e) bs = (decodeStep bs).map fun p ↦ (e.symm p.1, p.2) := by rfl

end PrefixFreeEncoding

/-! ### Closure Combinators on `PUnit`, `Bool`, `Fin n`, `×`, `⊕`, `List`, `BinaryTree` -/

/-- Canonical `PrefixFreeEncoding` instance for `PUnit`. -/
instance instPrefixFreeEncodingPUnit : PrefixFreeEncoding PUnit :=
  ⟨fun _ ↦ [false], fun | false :: rest => some (PUnit.unit, rest) | _ => none,
    fun _ ↦ by simp, fun a rest ↦ by cases a; rfl⟩

/-- Evaluation of `encode` on `PUnit`. -/
@[simp] lemma encode_punit (x : PUnit) : PrefixFreeEncoding.encode x = [false] := by rfl

/-- Canonical `PrefixFreeEncoding` instance for `Bool`. -/
instance instPrefixFreeEncodingBool : PrefixFreeEncoding Bool :=
  ⟨fun b ↦ [b], fun | b :: rest => some (b, rest) | [] => none, fun _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Evaluation of `encode` on `Bool`. -/
@[simp] lemma encode_bool (b : Bool) : PrefixFreeEncoding.encode b = [b] := by rfl

private lemma finBitWidth_pos (n : ℕ) : 0 < max 1 (Nat.clog 2 n) :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

private lemma lt_two_pow_finBitWidth {n k : ℕ} (hk : k < n) : k < 2 ^ max 1 (Nat.clog 2 n) :=
  lt_of_lt_of_le hk (le_trans (Nat.le_pow_clog (by decide) n)
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _)))

/-- Canonical `PrefixFreeEncoding` instance for `Fin n` using `max 1 ⌈log₂ n⌉` MSB bits. -/
instance instPrefixFreeEncodingFin (n : ℕ) : PrefixFreeEncoding (Fin n) where
  encode a := bitsMSB (max 1 (Nat.clog 2 n)) a.1
  decodeStep bs :=
    let w := max 1 (Nat.clog 2 n)
    if w ≤ bs.length then
      let k := (bs.take w).foldl stepMSB 0
      if h : k < n then some (⟨k, h⟩, bs.drop w) else none
    else none
  encode_ne_nil _ := by
    rw [← List.length_pos_iff_ne_nil, bitsMSB_length]; exact finBitWidth_pos n
  decodeStep_encode_append a rest := by
    dsimp only
    have hlen : (bitsMSB (max 1 (Nat.clog 2 n)) a.1).length = max 1 (Nat.clog 2 n) :=
      bitsMSB_length _ _
    have hle : max 1 (Nat.clog 2 n) ≤ (bitsMSB (max 1 (Nat.clog 2 n)) a.1 ++ rest).length := by
      simp [hlen]
    simp only [hle, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen,
      foldl_stepMSB_bitsMSB_lt (lt_two_pow_finBitWidth a.2), a.2, ↓reduceDIte, Fin.eta]

/-- Exact bit length of the `Fin n` encoding. -/
@[simp] lemma encode_fin_length {n : ℕ} (a : Fin n) :
    (PrefixFreeEncoding.encode a).length = max 1 (Nat.clog 2 n) := by
  change (bitsMSB (max 1 (Nat.clog 2 n)) a.1).length = _; rw [bitsMSB_length]

/-- Canonical `PrefixFreeEncoding` instance for product types `α × β`. -/
instance instPrefixFreeEncodingProd {α β : Type*}
    [PrefixFreeEncoding α] [PrefixFreeEncoding β] : PrefixFreeEncoding (α × β) where
  encode p := PrefixFreeEncoding.encode p.1 ++ PrefixFreeEncoding.encode p.2
  decodeStep bs :=
    match PrefixFreeEncoding.decodeStep (α := α) bs with
    | some (a, r₁) => (PrefixFreeEncoding.decodeStep (α := β) r₁).map fun p ↦ ((a, p.1), p.2)
    | none => none
  encode_ne_nil p :=
    List.append_ne_nil_of_left_ne_nil (PrefixFreeEncoding.encode_ne_nil p.1) _
  decodeStep_encode_append p rest := by
    simp [List.append_assoc, PrefixFreeEncoding.decodeStep_encode_append]

/-- Evaluation of `encode` on products `α × β`. -/
@[simp] lemma encode_prod {α β : Type*} [PrefixFreeEncoding α] [PrefixFreeEncoding β]
    (a : α) (b : β) :
    PrefixFreeEncoding.encode (a, b) =
      PrefixFreeEncoding.encode a ++ PrefixFreeEncoding.encode b := by rfl

/-- Canonical `PrefixFreeEncoding` instance for sum types `α ⊕ β`. -/
instance instPrefixFreeEncodingSum {α β : Type*}
    [PrefixFreeEncoding α] [PrefixFreeEncoding β] : PrefixFreeEncoding (α ⊕ β) where
  encode
    | .inl a => false :: PrefixFreeEncoding.encode a
    | .inr b => true :: PrefixFreeEncoding.encode b
  decodeStep
    | [] => none
    | false :: rest => (PrefixFreeEncoding.decodeStep (α := α) rest).map fun p ↦ (.inl p.1, p.2)
    | true :: rest => (PrefixFreeEncoding.decodeStep (α := β) rest).map fun p ↦ (.inr p.1, p.2)
  encode_ne_nil x := by cases x <;> simp
  decodeStep_encode_append x rest := by
    cases x <;> simp [PrefixFreeEncoding.decodeStep_encode_append]

/-- Evaluation of `encode` on `Sum.inl`. -/
@[simp] lemma encode_inl {α β : Type*} [PrefixFreeEncoding α] [PrefixFreeEncoding β] (a : α) :
    PrefixFreeEncoding.encode (Sum.inl a : α ⊕ β) = false :: PrefixFreeEncoding.encode a := by rfl

/-- Evaluation of `encode` on `Sum.inr`. -/
@[simp] lemma encode_inr {α β : Type*} [PrefixFreeEncoding α] [PrefixFreeEncoding β] (b : β) :
    PrefixFreeEncoding.encode (Sum.inr b : α ⊕ β) = true :: PrefixFreeEncoding.encode b := by rfl

/-- Tag-bit prefix-free encoder for finite lists `List α`. -/
def listEncode {α : Type*} [PrefixFreeEncoding α] : List α → List Bool
  | [] => [false]
  | a :: xs => true :: PrefixFreeEncoding.encode a ++ listEncode xs

private lemma length_add_one_le_listEncode {α : Type*} [PrefixFreeEncoding α] (xs : List α) :
    xs.length + 1 ≤ (listEncode xs).length := by
  induction xs with
  | nil => simp [listEncode]
  | cons a xs ih =>
    have hpos : 1 ≤ (PrefixFreeEncoding.encode a).length := PrefixFreeEncoding.encode_length_pos a
    simp only [listEncode, List.cons_append, List.length_cons, List.length_append]; omega

/-- Fuel-recursive streaming decoder for `listEncode`. -/
def listDecodeAux {α : Type*} [PrefixFreeEncoding α] :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, _ | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match PrefixFreeEncoding.decodeStep (α := α) rest with
      | some (a, r₁) => (listDecodeAux fuel r₁).map fun p ↦ (a :: p.1, p.2)
      | none => none

private theorem listDecodeAux_listEncode_append {α : Type*} [PrefixFreeEncoding α] :
    ∀ (xs : List α) (fuel : ℕ) (rest : List Bool), xs.length + 1 ≤ fuel →
      listDecodeAux fuel (listEncode xs ++ rest) = some (xs, rest)
  | [], 0, _, h | _ :: _, 0, _, h => by simp at h
  | [], _ + 1, rest, _ => by simp [listEncode, listDecodeAux]
  | a :: xs, fuel + 1, rest, h => by
    simp only [listEncode, List.cons_append, List.append_assoc, listDecodeAux]
    rw [PrefixFreeEncoding.decodeStep_encode_append]; dsimp only
    rw [listDecodeAux_listEncode_append xs fuel rest (by simp at h; omega)]; rfl

/-- Canonical `PrefixFreeEncoding` instance for `List α` via tag-bit stream framing. -/
instance instPrefixFreeEncodingList {α : Type*} [PrefixFreeEncoding α] :
    PrefixFreeEncoding (List α) where
  encode := listEncode
  decodeStep bs := listDecodeAux bs.length bs
  encode_ne_nil xs := by cases xs <;> simp [listEncode]
  decodeStep_encode_append xs rest := by
    have hle : xs.length + 1 ≤ (listEncode xs ++ rest).length := by
      rw [List.length_append]
      exact le_trans (length_add_one_le_listEncode xs) (Nat.le_add_right _ _)
    exact listDecodeAux_listEncode_append xs _ rest hle

/-- Evaluation of `encode` on `[] : List α`. -/
@[simp] lemma encode_list_nil {α : Type*} [PrefixFreeEncoding α] :
    PrefixFreeEncoding.encode ([] : List α) = [false] := by
  change listEncode ([] : List α) = [false]; rw [listEncode]

/-- Evaluation of `encode` on `a :: xs`. -/
@[simp] lemma encode_list_cons {α : Type*} [PrefixFreeEncoding α] (a : α) (xs : List α) :
    PrefixFreeEncoding.encode (a :: xs) =
      true :: PrefixFreeEncoding.encode a ++ PrefixFreeEncoding.encode xs := by
  change listEncode (a :: xs) = _; rw [listEncode]; rfl

/-- Tag-bit prefix-free encoder for `BinaryTree α`. -/
def binaryTreeEncode {α : Type*} [PrefixFreeEncoding α] : BinaryTree α → List Bool
  | .nil => [false]
  | .node a l r => true :: PrefixFreeEncoding.encode a ++ binaryTreeEncode l ++ binaryTreeEncode r

private lemma height_add_one_le_binaryTreeEncode {α : Type*} [PrefixFreeEncoding α]
    (t : BinaryTree α) : t.height + 1 ≤ (binaryTreeEncode t).length := by
  induction t with
  | nil => simp [binaryTreeEncode]
  | node a l r ihl ihr =>
    have hpos : 1 ≤ (PrefixFreeEncoding.encode a).length := PrefixFreeEncoding.encode_length_pos a
    simp only [binaryTreeEncode, BinaryTree.height, List.cons_append, List.length_append,
      List.length_cons]; omega

/-- Fuel-recursive streaming decoder for `binaryTreeEncode`. -/
def binaryTreeDecodeAux {α : Type*} [PrefixFreeEncoding α] :
    ℕ → List Bool → Option (BinaryTree α × List Bool)
  | 0, _ | _ + 1, [] => none
  | _ + 1, false :: rest => some (.nil, rest)
  | fuel + 1, true :: rest =>
      match PrefixFreeEncoding.decodeStep (α := α) rest with
      | some (a, r₁) =>
          match binaryTreeDecodeAux fuel r₁ with
          | some (l, r₂) => (binaryTreeDecodeAux fuel r₂).map fun p ↦ (.node a l p.1, p.2)
          | none => none
      | none => none

private theorem binaryTreeDecodeAux_binaryTreeEncode_append {α : Type*} [PrefixFreeEncoding α] :
    ∀ (t : BinaryTree α) (fuel : ℕ) (rest : List Bool), t.height + 1 ≤ fuel →
      binaryTreeDecodeAux fuel (binaryTreeEncode t ++ rest) = some (t, rest)
  | .nil, 0, _, h | .node _ _ _, 0, _, h => by simp at h
  | .nil, _ + 1, rest, _ => by simp [binaryTreeEncode, binaryTreeDecodeAux]
  | .node a l r, fuel + 1, rest, h => by
    have hl : l.height + 1 ≤ fuel := by simp [BinaryTree.height] at h; omega
    have hr : r.height + 1 ≤ fuel := by simp [BinaryTree.height] at h; omega
    simp only [binaryTreeEncode, List.cons_append, List.append_assoc, binaryTreeDecodeAux]
    rw [PrefixFreeEncoding.decodeStep_encode_append]; dsimp only
    rw [binaryTreeDecodeAux_binaryTreeEncode_append l fuel _ hl]; dsimp only
    rw [binaryTreeDecodeAux_binaryTreeEncode_append r fuel _ hr]; rfl

/-- Canonical `PrefixFreeEncoding` instance for `BinaryTree α`. -/
instance instPrefixFreeEncodingBinaryTree {α : Type*} [PrefixFreeEncoding α] :
    PrefixFreeEncoding (BinaryTree α) where
  encode := binaryTreeEncode
  decodeStep bs := binaryTreeDecodeAux bs.length bs
  encode_ne_nil t := by cases t <;> simp [binaryTreeEncode]
  decodeStep_encode_append t rest := by
    have hle : t.height + 1 ≤ (binaryTreeEncode t ++ rest).length := by
      rw [List.length_append]
      exact le_trans (height_add_one_le_binaryTreeEncode t) (Nat.le_add_right _ _)
    exact binaryTreeDecodeAux_binaryTreeEncode_append t _ rest hle

/-- Evaluation of `encode` on `BinaryTree.nil`. -/
@[simp] lemma encode_binaryTree_nil {α : Type*} [PrefixFreeEncoding α] :
    PrefixFreeEncoding.encode (BinaryTree.nil : BinaryTree α) = [false] := by
  change binaryTreeEncode (BinaryTree.nil : BinaryTree α) = [false]; rw [binaryTreeEncode]

/-- Evaluation of `encode` on `BinaryTree.node`. -/
@[simp] lemma encode_binaryTree_node {α : Type*} [PrefixFreeEncoding α]
    (a : α) (l r : BinaryTree α) :
    PrefixFreeEncoding.encode (BinaryTree.node a l r) =
      true :: PrefixFreeEncoding.encode a ++
        PrefixFreeEncoding.encode l ++ PrefixFreeEncoding.encode r := by
  change binaryTreeEncode (BinaryTree.node a l r) = _; rw [binaryTreeEncode]; rfl

/-! ## Section 3: Elias Gamma, Delta, and Recursive Omega Codes on `ℕ+` and `ℕ` -/

private lemma takeWhile_not_replicate_false (k : ℕ) (xs : List Bool) :
    (List.replicate k false ++ true :: xs).takeWhile (!·) = List.replicate k false := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

private lemma dropWhile_not_replicate_false (k : ℕ) (xs : List Bool) :
    (List.replicate k false ++ true :: xs).dropWhile (!·) = true :: xs := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

/-- Textbook Elias gamma code on `ℕ+`: `k = Nat.log 2 (n : ℕ)` leading `false` bits, one `true`
bit, and `bitsMSB k (n : ℕ)`, of total length `2 * Nat.log 2 (n : ℕ) + 1`. -/
def eliasGamma (n : ℕ+) : List Bool :=
  let k := Nat.log 2 (n : ℕ)
  List.replicate k false ++ true :: bitsMSB k (n : ℕ)

/-- Definitional unfolding of `eliasGamma`. -/
lemma eliasGamma_def (n : ℕ+) :
    eliasGamma n =
      List.replicate (Nat.log 2 (n : ℕ)) false ++
        true :: bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ) := by rfl

/-- Streaming decoder step for Elias gamma codes on `ℕ+`. -/
def eliasGammaDecodeStep (bs : List Bool) : Option (ℕ+ × List Bool) :=
  let k := (bs.takeWhile (!·)).length
  match bs.dropWhile (!·) with
  | true :: payloadRest =>
      if k ≤ payloadRest.length then
        let v := (payloadRest.take k).foldl stepMSB 1
        if hv : 0 < v then some (⟨v, hv⟩, payloadRest.drop k) else none
      else none
  | _ => none

/-- Every Elias gamma codeword is nonempty. -/
theorem eliasGamma_ne_nil (n : ℕ+) : eliasGamma n ≠ [] := by rw [eliasGamma_def]; simp

/-- Exact streaming round-trip property for Elias gamma coding on `ℕ+`. -/
@[simp] theorem eliasGammaDecodeStep_append (n : ℕ+) (rest : List Bool) :
    eliasGammaDecodeStep (eliasGamma n ++ rest) = some (n, rest) := by
  rw [eliasGamma_def, eliasGammaDecodeStep, List.append_assoc, List.cons_append,
    takeWhile_not_replicate_false, dropWhile_not_replicate_false, List.length_replicate]
  have hlen : (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ)).length = Nat.log 2 (n : ℕ) :=
    bitsMSB_length _ _
  have hle : Nat.log 2 (n : ℕ) ≤ (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ) ++ rest).length := by
    simp [hlen]
  have hval : (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ)).foldl stepMSB 1 = (n : ℕ) :=
    foldl_stepMSB_bitsMSB_log n.pos
  simp only [hle, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen, hval]
  split_ifs with h
  · rfl
  · exact (h n.pos).elim

/-- Exact sharp bit-length formula for Elias gamma coding: `2 * Nat.log 2 (n : ℕ) + 1`. -/
@[simp] theorem eliasGamma_length (n : ℕ+) :
    (eliasGamma n).length = 2 * Nat.log 2 (n : ℕ) + 1 := by
  rw [eliasGamma_def, List.length_append, List.length_replicate, List.length_cons, bitsMSB_length]
  omega

private lemma natLog_two_le_logb (m : ℕ) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
  simpa using Real.natLog_le_logb m 2

private lemma logb_lt_natLog_two_add_one {m : ℕ} (hm : 0 < m) :
    Real.logb 2 m < (Nat.log 2 m : ℝ) + 1 := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) m
  have hrpow : (m : ℝ) < (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) := by
    simpa [← Real.rpow_natCast] using hlt
  exact (Real.logb_lt_iff_lt_rpow (by norm_num) hm_real).mpr hrpow

/-- Real `Real.logb 2` upper bound on Elias gamma codeword length. -/
theorem eliasGamma_length_le_logb (n : ℕ+) :
    ((eliasGamma n).length : ℝ) ≤ 2 * Real.logb 2 (n : ℕ) + 1 := by
  rw [eliasGamma_length]
  have hle : (Nat.log 2 (n : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℕ) : ℝ) := natLog_two_le_logb (n : ℕ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- Real `Real.logb 2` strict lower bound on Elias gamma codeword length. -/
theorem logb_lt_eliasGamma_length (n : ℕ+) :
    2 * Real.logb 2 (n : ℕ) - 1 < ((eliasGamma n).length : ℝ) := by
  rw [eliasGamma_length]
  have hlt : Real.logb 2 ((n : ℕ) : ℝ) < (Nat.log 2 (n : ℕ) : ℝ) + 1 :=
    logb_lt_natLog_two_add_one n.pos
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- `PrefixFreeEncoding` structure for `ℕ+` using Elias gamma coding. -/
@[instance_reducible] def eliasGammaEncoding : PrefixFreeEncoding ℕ+ :=
  ⟨eliasGamma, eliasGammaDecodeStep, eliasGamma_ne_nil, eliasGammaDecodeStep_append⟩

/-- Shifted Elias gamma code on `ℕ` via `Nat.succPNat`. -/
def eliasGammaNat (n : ℕ) : List Bool := eliasGamma n.succPNat

/-- Definitional unfolding of `eliasGammaNat`. -/
lemma eliasGammaNat_def (n : ℕ) : eliasGammaNat n = eliasGamma n.succPNat := by rfl

/-- `PrefixFreeEncoding` structure for `ℕ` via shifted Elias gamma coding. -/
@[instance_reducible] def eliasGammaNatEncoding : PrefixFreeEncoding ℕ :=
  @PrefixFreeEncoding.ofEquiv ℕ+ ℕ eliasGammaEncoding Equiv.pnatEquivNat.symm

/-- Exact bit-length formula for shifted Elias gamma coding on `ℕ`. -/
@[simp] theorem eliasGammaNat_length (n : ℕ) :
    (eliasGammaNat n).length = 2 * Nat.log 2 (n + 1) + 1 := by
  rw [eliasGammaNat_def, eliasGamma_length, Nat.succPNat_coe, Nat.succ_eq_add_one]

/-- Textbook Elias delta code on `ℕ+`: `eliasGamma (Nat.log 2 (n : ℕ)).succPNat` followed by the
`Nat.log 2 (n : ℕ)` low-order MSB-first bits of `(n : ℕ)`. -/
def eliasDelta (n : ℕ+) : List Bool :=
  let k := Nat.log 2 (n : ℕ); eliasGamma k.succPNat ++ bitsMSB k (n : ℕ)

/-- Definitional unfolding of `eliasDelta`. -/
lemma eliasDelta_def (n : ℕ+) :
    eliasDelta n =
      eliasGamma (Nat.log 2 (n : ℕ)).succPNat ++ bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ) := by rfl

/-- Streaming decoder step for Elias delta codes on `ℕ+`. -/
def eliasDeltaDecodeStep (bs : List Bool) : Option (ℕ+ × List Bool) :=
  match eliasGammaDecodeStep bs with
  | some (m, afterLen) =>
      let k := m.natPred
      if k ≤ afterLen.length then
        let v := (afterLen.take k).foldl stepMSB 1
        if hv : 0 < v then some (⟨v, hv⟩, afterLen.drop k) else none
      else none
  | none => none

/-- Every Elias delta codeword is nonempty. -/
theorem eliasDelta_ne_nil (n : ℕ+) : eliasDelta n ≠ [] :=
  List.append_ne_nil_of_left_ne_nil (eliasGamma_ne_nil _) _

/-- Exact streaming round-trip property for Elias delta coding on `ℕ+`. -/
@[simp] theorem eliasDeltaDecodeStep_append (n : ℕ+) (rest : List Bool) :
    eliasDeltaDecodeStep (eliasDelta n ++ rest) = some (n, rest) := by
  rw [eliasDelta_def, eliasDeltaDecodeStep, List.append_assoc, eliasGammaDecodeStep_append]
  dsimp only; rw [Nat.natPred_succPNat]
  have hlen : (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ)).length = Nat.log 2 (n : ℕ) :=
    bitsMSB_length _ _
  have hle : Nat.log 2 (n : ℕ) ≤ (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ) ++ rest).length := by
    simp [hlen]
  have hval : (bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ)).foldl stepMSB 1 = (n : ℕ) :=
    foldl_stepMSB_bitsMSB_log n.pos
  simp only [hle, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen, hval]
  split_ifs with h <;> [rfl; exact (h n.pos).elim]

/-- Exact sharp bit-length formula for Elias delta coding. -/
@[simp] theorem eliasDelta_length (n : ℕ+) :
    (eliasDelta n).length = Nat.log 2 (n : ℕ) + 2 * Nat.log 2 (Nat.log 2 (n : ℕ) + 1) + 1 := by
  rw [eliasDelta_def, List.length_append, eliasGamma_length, Nat.succPNat_coe,
    Nat.succ_eq_add_one, bitsMSB_length]; omega

/-- Real `Real.logb 2` upper bound on Elias delta codeword length. -/
theorem eliasDelta_length_le_logb (n : ℕ+) :
    ((eliasDelta n).length : ℝ) ≤
      Real.logb 2 (n : ℕ) + 2 * Real.logb 2 (Real.logb 2 (n : ℕ) + 1) + 1 := by
  rw [eliasDelta_length]
  have h1 : (Nat.log 2 (n : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℕ) : ℝ) := natLog_two_le_logb (n : ℕ)
  have h2 : (Nat.log 2 (Nat.log 2 (n : ℕ) + 1) : ℝ) ≤
      Real.logb 2 ((Nat.log 2 (n : ℕ) + 1 : ℕ) : ℝ) := natLog_two_le_logb _
  have h3 : Real.logb 2 ((Nat.log 2 (n : ℕ) + 1 : ℕ) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (n : ℕ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- Real `Real.logb 2` strict lower bound on Elias delta codeword length. -/
theorem logb_lt_eliasDelta_length (n : ℕ+) :
    Real.logb 2 (n : ℕ) < ((eliasDelta n).length : ℝ) := by
  rw [eliasDelta_length]
  have hlt : Real.logb 2 ((n : ℕ) : ℝ) < (Nat.log 2 (n : ℕ) : ℝ) + 1 :=
    logb_lt_natLog_two_add_one n.pos
  have hnonneg : (0 : ℝ) ≤ 2 * (Nat.log 2 (Nat.log 2 (n : ℕ) + 1) : ℝ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- `PrefixFreeEncoding` structure for `ℕ+` using Elias delta coding. -/
@[instance_reducible] def eliasDeltaEncoding : PrefixFreeEncoding ℕ+ :=
  ⟨eliasDelta, eliasDeltaDecodeStep, eliasDelta_ne_nil, eliasDeltaDecodeStep_append⟩

/-- Shifted Elias delta code on `ℕ` via `Nat.succPNat`. -/
def eliasDeltaNat (n : ℕ) : List Bool := eliasDelta n.succPNat

/-- Definitional unfolding of `eliasDeltaNat`. -/
lemma eliasDeltaNat_def (n : ℕ) : eliasDeltaNat n = eliasDelta n.succPNat := by rfl

/-- `PrefixFreeEncoding` structure for `ℕ` via shifted Elias delta coding. -/
@[instance_reducible] def eliasDeltaNatEncoding : PrefixFreeEncoding ℕ :=
  @PrefixFreeEncoding.ofEquiv ℕ+ ℕ eliasDeltaEncoding Equiv.pnatEquivNat.symm

/-- Exact bit-length formula for shifted Elias delta coding on `ℕ`. -/
@[simp] theorem eliasDeltaNat_length (n : ℕ) :
    (eliasDeltaNat n).length =
      Nat.log 2 (n + 1) + 2 * Nat.log 2 (Nat.log 2 (n + 1) + 1) + 1 := by
  rw [eliasDeltaNat_def, eliasDelta_length, Nat.succPNat_coe, Nat.succ_eq_add_one]

/-- Recursive body of textbook Elias omega encoding: `omegaBody 1 = []`, and for `2 ≤ n`,
`omegaBody n = omegaBody (Nat.log 2 n) ++ true :: bitsMSB (Nat.log 2 n) n`. -/
def omegaBody (n : ℕ) : List Bool :=
  if n ≤ 1 then []
  else let k := Nat.log 2 n; omegaBody k ++ true :: bitsMSB k n
termination_by n
decreasing_by exact Nat.log_lt_self 2 (by omega)

/-- Base equation `omegaBody 1 = []`. -/
@[simp] theorem omegaBody_one : omegaBody 1 = [] := by rw [omegaBody]; simp

/-- Recursive equation for `omegaBody` when `2 ≤ n`. -/
theorem omegaBody_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    omegaBody n = omegaBody (Nat.log 2 n) ++ true :: bitsMSB (Nat.log 2 n) n := by
  rw [omegaBody]; simp [show ¬ n ≤ 1 by omega]

/-- Textbook Elias omega code on `ℕ+`: `omegaBody (n : ℕ) ++ [false]`. -/
def eliasOmega (n : ℕ+) : List Bool := omegaBody (n : ℕ) ++ [false]

/-- Definitional unfolding of `eliasOmega`. -/
lemma eliasOmega_def (n : ℕ+) : eliasOmega n = omegaBody (n : ℕ) ++ [false] := by rfl

/-- Every Elias omega codeword is nonempty. -/
theorem eliasOmega_ne_nil (n : ℕ+) : eliasOmega n ≠ [] := by rw [eliasOmega_def]; simp

/-- Stateful streaming decoder auxiliary for Elias omega coding starting from count `n`. -/
def omegaDecodeAux (n : ℕ) : List Bool → Option (ℕ+ × List Bool)
  | [] => none
  | false :: rest => if h : 0 < n then some (⟨n, h⟩, rest) else none
  | true :: rest =>
      if n ≤ rest.length then omegaDecodeAux ((rest.take n).foldl stepMSB 1) (rest.drop n)
      else none
termination_by bs => bs.length
decreasing_by simp

/-- Fundamental streaming invariant for Elias omega decoding:
`omegaDecodeAux 1 (omegaBody n ++ r) = omegaDecodeAux n r` for every `1 ≤ n`. -/
theorem omegaDecodeAux_omegaBody_append :
    ∀ (n : ℕ), 1 ≤ n → ∀ r : List Bool,
      omegaDecodeAux 1 (omegaBody n ++ r) = omegaDecodeAux n r
  | n, hn, r => by
    by_cases hn1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      rw [omegaBody_one, List.nil_append]
    · have hn2 : 2 ≤ n := by omega
      have hk1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn2
      have hkn : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      rw [omegaBody_of_two_le hn2, List.append_assoc, List.cons_append,
        omegaDecodeAux_omegaBody_append (Nat.log 2 n) hk1]
      have hlen : (bitsMSB (Nat.log 2 n) n).length = Nat.log 2 n := bitsMSB_length _ _
      have hle : Nat.log 2 n ≤ (bitsMSB (Nat.log 2 n) n ++ r).length := by simp [hlen]
      rw [omegaDecodeAux.eq_3]
      simp only [hle, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen,
        foldl_stepMSB_bitsMSB_log (by omega : 0 < n)]
termination_by n => n

/-- Streaming decoder step for Elias omega codes on `ℕ+`. -/
def eliasOmegaDecodeStep (bs : List Bool) : Option (ℕ+ × List Bool) := omegaDecodeAux 1 bs

/-- Definitional unfolding of `eliasOmegaDecodeStep`. -/
lemma eliasOmegaDecodeStep_def (bs : List Bool) :
    eliasOmegaDecodeStep bs = omegaDecodeAux 1 bs := by rfl

/-- Exact streaming round-trip property for Elias omega coding on `ℕ+`. -/
@[simp] theorem eliasOmegaDecodeStep_append (n : ℕ+) (rest : List Bool) :
    eliasOmegaDecodeStep (eliasOmega n ++ rest) = some (n, rest) := by
  rw [eliasOmegaDecodeStep_def, eliasOmega_def, List.append_assoc, List.singleton_append,
    omegaDecodeAux_omegaBody_append (n : ℕ) n.pos, omegaDecodeAux.eq_2]
  split_ifs with h <;> [rfl; exact (h n.pos).elim]

/-- Base bit-length of Elias omega encoding: `(eliasOmega 1).length = 1`. -/
@[simp] theorem eliasOmega_one_length : (eliasOmega 1).length = 1 := by
  rw [eliasOmega_def, PNat.one_coe, omegaBody_one]; rfl

/-- Recursive bit-length equation for `omegaBody` when `2 ≤ n`. -/
theorem omegaBody_length_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (omegaBody n).length = (omegaBody (Nat.log 2 n)).length + Nat.log 2 n + 1 := by
  rw [omegaBody_of_two_le hn, List.length_append, List.length_cons, bitsMSB_length]; omega

/-- Recursive bit-length equation for `eliasOmega` when `2 ≤ (n : ℕ)`. -/
theorem eliasOmega_length_of_two_le {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (eliasOmega n).length =
      (eliasOmega ⟨Nat.log 2 (n : ℕ), Nat.log_pos (by decide) hn⟩).length +
        Nat.log 2 (n : ℕ) + 1 := by
  rw [eliasOmega_def n, eliasOmega_def ⟨Nat.log 2 (n : ℕ), Nat.log_pos (by decide) hn⟩]
  simp only [List.length_append, List.length_singleton, PNat.mk_coe]
  rw [omegaBody_length_of_two_le hn]; omega

/-- Iterated base-2 logarithm depth $\log_2^*(n)$ counting the recursive blocks of `omegaBody n`. -/
def omegaIterCount (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else omegaIterCount (Nat.log 2 n) + 1
termination_by n
decreasing_by exact Nat.log_lt_self 2 (by omega)

private lemma sum_Icc_one_succ (m : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Icc 1 (m + 1), f t = f 1 + ∑ t ∈ Finset.Icc 1 m, f (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]; omega

/-- Exact closed-form recursive sum formula for `(eliasOmega n).length` in terms of
iterated logarithms `(Nat.log 2)^[t] (n : ℕ)` over `1 ≤ t ≤ omegaIterCount (n : ℕ)`. -/
theorem eliasOmega_length_eq_iterLogSum :
    ∀ n : ℕ+, (eliasOmega n).length =
      1 + omegaIterCount (n : ℕ) +
        ∑ t ∈ Finset.Icc 1 (omegaIterCount (n : ℕ)), (Nat.log 2)^[t] (n : ℕ)
  | n => by
    have hpos := n.pos
    by_cases hn1 : (n : ℕ) ≤ 1
    · have h1 : n = 1 := PNat.coe_eq_one_iff.mp (by omega); subst h1
      have hc : omegaIterCount 1 = 0 := by rw [omegaIterCount]; simp
      rw [eliasOmega_one_length, PNat.one_coe, hc]; simp
    · have hn2 : 2 ≤ (n : ℕ) := by omega
      let k : ℕ+ := ⟨Nat.log 2 (n : ℕ), Nat.log_pos (by decide) hn2⟩
      have hkn : (k : ℕ) < (n : ℕ) := Nat.log_lt_self 2 (by omega)
      have hc : omegaIterCount (n : ℕ) = omegaIterCount (Nat.log 2 (n : ℕ)) + 1 := by
        rw [omegaIterCount]; simp [hn1]
      have ih := eliasOmega_length_eq_iterLogSum k
      change (eliasOmega k).length = _ at ih
      rw [PNat.mk_coe] at ih
      have hsum :
          ∑ t ∈ Finset.Icc 1 (omegaIterCount (Nat.log 2 (n : ℕ)) + 1), (Nat.log 2)^[t] (n : ℕ) =
            (∑ t ∈ Finset.Icc 1 (omegaIterCount (Nat.log 2 (n : ℕ))),
              (Nat.log 2)^[t] (Nat.log 2 (n : ℕ))) + Nat.log 2 (n : ℕ) := by
        rw [sum_Icc_one_succ, Function.iterate_one, add_comm]; congr 1
      have hlen := eliasOmega_length_of_two_le hn2
      change (eliasOmega n).length = (eliasOmega k).length + Nat.log 2 (n : ℕ) + 1 at hlen
      rw [hlen, ih, hc, hsum]; omega
termination_by n => (n : ℕ)

private lemma three_mul_add_one_le_two_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    3 * k + 1 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h1 | hgt
    · obtain rfl : k = 0 := by omega
      decide
    · have hih := ih (by omega); rw [pow_succ']; omega

/-- Linear upper bound `(omegaBody n).length ≤ 2 * n`. -/
theorem omegaBody_length_le_two_mul : ∀ n : ℕ, (omegaBody n).length ≤ 2 * n
  | n => by
    by_cases hn1 : n ≤ 1
    · rw [omegaBody, ite_eq_left_iff.mpr fun h ↦ (h hn1).elim]; simp
    · have hn2 : 2 ≤ n := by omega
      have hkn : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      have ih := omegaBody_length_le_two_mul (Nat.log 2 n)
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h3 := three_mul_add_one_le_two_mul_two_pow (Nat.log_pos (by decide) hn2)
      rw [omegaBody_length_of_two_le hn2]; omega
termination_by n => n

/-- Single-step `Real.logb 2` upper bound on Elias omega codeword length. -/
theorem eliasOmega_length_le_three_mul_logb (n : ℕ+) :
    ((eliasOmega n).length : ℝ) ≤ 3 * Real.logb 2 (n : ℕ) + 2 := by
  have hpos := n.pos
  by_cases hn1 : (n : ℕ) ≤ 1
  · obtain rfl : n = 1 := PNat.coe_eq_one_iff.mp (by omega)
    simp only [eliasOmega_one_length, PNat.one_coe, Nat.cast_one, Real.logb_one]; norm_num
  · have hn2 : 2 ≤ (n : ℕ) := by omega
    rw [eliasOmega_def, List.length_append, List.length_singleton, omegaBody_length_of_two_le hn2]
    have hbody : ((omegaBody (Nat.log 2 (n : ℕ))).length : ℝ) ≤ 2 * (Nat.log 2 (n : ℕ) : ℝ) := by
      exact_mod_cast omegaBody_length_le_two_mul (Nat.log 2 (n : ℕ))
    have hle : (Nat.log 2 (n : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℕ) : ℝ) := natLog_two_le_logb (n : ℕ)
    simp only [Nat.cast_add, Nat.cast_one]; linarith

/-- Three-step `Real.logb 2` upper bound on Elias omega codeword length for `4 ≤ (n : ℕ)`. -/
theorem eliasOmega_length_le_three_step_logb {n : ℕ+} (hn : 4 ≤ (n : ℕ)) :
    ((eliasOmega n).length : ℝ) ≤
      Real.logb 2 (n : ℕ) + Real.logb 2 (Real.logb 2 (n : ℕ)) +
        3 * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℕ))) + 4 := by
  have hn2 : 2 ≤ (n : ℕ) := by omega
  have hk₁_ge2 : 2 ≤ Nat.log 2 (n : ℕ) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk₂_pos : 0 < Nat.log 2 (Nat.log 2 (n : ℕ)) := Nat.log_pos (by decide) hk₁_ge2
  have hle1 : (Nat.log 2 (n : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℕ) : ℝ) := natLog_two_le_logb (n : ℕ)
  have hle2 : (Nat.log 2 (Nat.log 2 (n : ℕ)) : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℕ) : ℝ)) :=
    (natLog_two_le_logb _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hle1)
  have hle3 : (Nat.log 2 (Nat.log 2 (Nat.log 2 (n : ℕ))) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℕ) : ℝ))) :=
    (natLog_two_le_logb _).trans
      (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hk₂_pos) hle2)
  have h1_le_log2 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℕ) : ℝ)) := by
    have hk2_1 : (1 : ℝ) ≤ (Nat.log 2 (Nat.log 2 (n : ℕ)) : ℝ) := by exact_mod_cast hk₂_pos
    linarith
  have hlog3_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℕ) : ℝ))) :=
    Real.logb_nonneg (by norm_num) h1_le_log2
  by_cases hk₂_le : Nat.log 2 (Nat.log 2 (n : ℕ)) ≤ 1
  · have hbody2 : omegaBody (Nat.log 2 (Nat.log 2 (n : ℕ))) = [] :=
      (show Nat.log 2 (Nat.log 2 (n : ℕ)) = 1 by omega) ▸ omegaBody_one
    rw [eliasOmega_def, List.length_append, List.length_singleton,
      omegaBody_length_of_two_le hn2, omegaBody_length_of_two_le hk₁_ge2, hbody2, List.length_nil]
    simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one]; linarith
  · rw [eliasOmega_def, List.length_append, List.length_singleton, omegaBody_length_of_two_le hn2,
      omegaBody_length_of_two_le hk₁_ge2, omegaBody_length_of_two_le (show 2 ≤ _ by omega)]
    have hbody3 : ((omegaBody (Nat.log 2 (Nat.log 2 (Nat.log 2 (n : ℕ))))).length : ℝ) ≤
        2 * (Nat.log 2 (Nat.log 2 (Nat.log 2 (n : ℕ))) : ℝ) := by
      exact_mod_cast omegaBody_length_le_two_mul _
    simp only [Nat.cast_add, Nat.cast_one]; linarith

/-- Real `Real.logb 2` strict lower bound on Elias omega codeword length. -/
theorem logb_lt_eliasOmega_length (n : ℕ+) :
    Real.logb 2 (n : ℕ) < ((eliasOmega n).length : ℝ) := by
  have hpos := n.pos
  by_cases hn1 : (n : ℕ) ≤ 1
  · obtain rfl : n = 1 := PNat.coe_eq_one_iff.mp (by omega)
    simp only [eliasOmega_one_length, PNat.one_coe, Nat.cast_one, Real.logb_one]; norm_num
  · have hn2 : 2 ≤ (n : ℕ) := by omega
    have hlt : Real.logb 2 ((n : ℕ) : ℝ) < (Nat.log 2 (n : ℕ) : ℝ) + 1 :=
      logb_lt_natLog_two_add_one n.pos
    rw [eliasOmega_def, List.length_append, List.length_singleton, omegaBody_length_of_two_le hn2]
    have hnonneg : (0 : ℝ) ≤ (omegaBody (Nat.log 2 (n : ℕ))).length := by positivity
    simp only [Nat.cast_add, Nat.cast_one]; linarith

/-- `PrefixFreeEncoding` structure for `ℕ+` using Elias omega coding. -/
@[instance_reducible] def eliasOmegaEncoding : PrefixFreeEncoding ℕ+ :=
  ⟨eliasOmega, eliasOmegaDecodeStep, eliasOmega_ne_nil, eliasOmegaDecodeStep_append⟩

/-- Shifted Elias omega code on `ℕ` via `Nat.succPNat`. -/
def eliasOmegaNat (n : ℕ) : List Bool := eliasOmega n.succPNat

/-- Definitional unfolding of `eliasOmegaNat`. -/
lemma eliasOmegaNat_def (n : ℕ) : eliasOmegaNat n = eliasOmega n.succPNat := by rfl

/-- `PrefixFreeEncoding` structure for `ℕ` via shifted Elias omega coding. -/
@[instance_reducible]
def eliasOmegaNatEncoding : PrefixFreeEncoding ℕ :=
  @PrefixFreeEncoding.ofEquiv ℕ+ ℕ eliasOmegaEncoding Equiv.pnatEquivNat.symm

/-- Bundled theorem certifying prefix-freeness, unique decodability, sharp codeword lengths, and
injective stream concatenation embeddings `List ℕ+ ↪ List Bool` for Elias $\gamma$, $\delta$,
and $\omega$ codes. -/
theorem eliasGammaDeltaOmega_prefixFree_uniqueConcat :
    (Function.Injective eliasGamma ∧ _root_.InformationTheory.IsPrefixFree (Set.range eliasGamma)) ∧
      (Function.Injective eliasGamma ∧
        _root_.InformationTheory.IsUniquelyDecodable (Set.range eliasGamma)) ∧
      (Function.Injective eliasDelta ∧
        _root_.InformationTheory.IsPrefixFree (Set.range eliasDelta)) ∧
      (Function.Injective eliasDelta ∧
        _root_.InformationTheory.IsUniquelyDecodable (Set.range eliasDelta)) ∧
      (Function.Injective eliasOmega ∧
        _root_.InformationTheory.IsPrefixFree (Set.range eliasOmega)) ∧
      (Function.Injective eliasOmega ∧
        _root_.InformationTheory.IsUniquelyDecodable (Set.range eliasOmega)) ∧
      (∀ n : ℕ+, (eliasGamma n).length = 2 * Nat.log 2 (n : ℕ) + 1) ∧
      (∀ n : ℕ+, (eliasDelta n).length =
        Nat.log 2 (n : ℕ) + 2 * Nat.log 2 (Nat.log 2 (n : ℕ) + 1) + 1) ∧
      ((eliasOmega 1).length = 1 ∧
        ∀ n : ℕ+, 2 ≤ (n : ℕ) →
          (eliasOmega n).length =
            (omegaBody (Nat.log 2 (n : ℕ))).length + Nat.log 2 (n : ℕ) + 2) ∧
      (∃ eγ eδ eω : List ℕ+ ↪ List Bool,
        (∀ xs : List ℕ+, eγ xs = xs.flatMap eliasGamma) ∧
        (∀ xs : List ℕ+, eδ xs = xs.flatMap eliasDelta) ∧
        (∀ xs : List ℕ+, eω xs = xs.flatMap eliasOmega)) := by
  refine ⟨⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasGammaEncoding,
      @PrefixFreeEncoding.isPrefixFree_range ℕ+ eliasGammaEncoding⟩,
    ⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasGammaEncoding,
      @PrefixFreeEncoding.isUniquelyDecodable_range ℕ+ eliasGammaEncoding⟩,
    ⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasDeltaEncoding,
      @PrefixFreeEncoding.isPrefixFree_range ℕ+ eliasDeltaEncoding⟩,
    ⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasDeltaEncoding,
      @PrefixFreeEncoding.isUniquelyDecodable_range ℕ+ eliasDeltaEncoding⟩,
    ⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasOmegaEncoding,
      @PrefixFreeEncoding.isPrefixFree_range ℕ+ eliasOmegaEncoding⟩,
    ⟨@PrefixFreeEncoding.encode_injective ℕ+ eliasOmegaEncoding,
      @PrefixFreeEncoding.isUniquelyDecodable_range ℕ+ eliasOmegaEncoding⟩,
    eliasGamma_length, eliasDelta_length, ⟨eliasOmega_one_length, fun n hn ↦ by
      rw [eliasOmega_def, List.length_append, List.length_singleton,
        omegaBody_length_of_two_le hn]⟩,
    @PrefixFreeEncoding.concatEncodeEmb ℕ+ eliasGammaEncoding,
    @PrefixFreeEncoding.concatEncodeEmb ℕ+ eliasDeltaEncoding,
    @PrefixFreeEncoding.concatEncodeEmb ℕ+ eliasOmegaEncoding,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem elias_codes_concrete_witnesses :
    eliasGamma 1 = [true] ∧ eliasGamma 4 = [false, false, true, false, false] ∧
      eliasDelta 4 = [false, true, true, false, false] ∧ eliasOmega 1 = [false] ∧
      eliasOmega 2 = [true, false, false] ∧
      eliasOmega 4 = [true, false, true, false, false, false] ∧
      eliasOmega 16 =
        [true, false, true, false, false, true, false, false, false, false, false] ∧
      @PrefixFreeEncoding.concatDecode ℕ+ eliasOmegaEncoding ([1, 4, 2].flatMap eliasOmega) =
        some [1, 4, 2] := by
  refine ⟨by rw [eliasGamma_def, bitsMSB_def]; decide,
    by rw [eliasGamma_def, bitsMSB_def]; decide,
    by rw [eliasDelta_def, eliasGamma_def, bitsMSB_def]; decide,
    by rw [eliasOmega_def, PNat.one_coe, omegaBody_one]; rfl, ?_, ?_, ?_,
    @PrefixFreeEncoding.concatDecode_concatEncode ℕ+ eliasOmegaEncoding [1, 4, 2]⟩
  · rw [eliasOmega_def, PNat.val_ofNat, omegaBody_of_two_le (by decide),
      show Nat.log 2 2 = 1 by decide, omegaBody_one, bitsMSB_def]; decide
  · rw [eliasOmega_def, PNat.val_ofNat, omegaBody_of_two_le (by decide),
      show Nat.log 2 4 = 2 by decide, omegaBody_of_two_le (by decide),
      show Nat.log 2 2 = 1 by decide, omegaBody_one, bitsMSB_def]; decide
  · rw [eliasOmega_def, PNat.val_ofNat, omegaBody_of_two_le (by decide),
      show Nat.log 2 16 = 4 by decide, omegaBody_of_two_le (by decide),
      show Nat.log 2 4 = 2 by decide, omegaBody_of_two_le (by decide),
      show Nat.log 2 2 = 1 by decide, omegaBody_one, bitsMSB_def]; decide

/-- Naive unframed binary representation `n ↦ true :: bitsMSB (Nat.log 2 n) n` on `ℕ+`. -/
def naiveBinary (n : ℕ+) : List Bool := true :: bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ)

/-- Definitional unfolding of `naiveBinary`. -/
lemma naiveBinary_def (n : ℕ+) :
    naiveBinary n = true :: bitsMSB (Nat.log 2 (n : ℕ)) (n : ℕ) := by rfl

/-- Negative separation witnesses: `naiveBinary` is injective and nonempty yet neither
prefix-free nor uniquely decodable, whereas some `Bool → List Bool` code is uniquely decodable
without being prefix-free. -/
theorem naiveBinary_not_prefixFree_not_uniquelyDecodable :
    Function.Injective naiveBinary ∧ (∀ n : ℕ+, naiveBinary n ≠ []) ∧
      ¬ _root_.InformationTheory.IsPrefixFree (Set.range naiveBinary) ∧
      ¬ _root_.InformationTheory.IsUniquelyDecodable (Set.range naiveBinary) ∧
      ∃ udOnly : Bool → List Bool,
        Function.Injective udOnly ∧
          _root_.InformationTheory.IsUniquelyDecodable (Set.range udOnly) ∧
        ¬ _root_.InformationTheory.IsPrefixFree (Set.range udOnly) := by
  let udOnly : Bool → List Bool := fun b ↦ if b then [false, true] else [false]
  have head_ne_true : ∀ {L : List (List Bool)}, (∀ w ∈ L, w ∈ Set.range udOnly) →
      ∀ t, L.flatten ≠ true :: t := fun {L} hL t ht ↦ by
    cases L with
    | nil => simp at ht
    | cons u L' => obtain ⟨b, rfl⟩ := hL u (.head _); cases b <;> simp [udOnly] at ht
  refine ⟨fun a b heq ↦ ?_, fun _ ↦ by simp [naiveBinary_def], fun hpf ↦ ?_, fun hud ↦ ?_,
    udOnly, fun a b h ↦ by cases a <;> cases b <;> simp_all [udOnly], ?_, fun hpf ↦ ?_⟩
  · have hstep := congrArg (List.foldl stepMSB 0) heq
    simp only [naiveBinary_def, List.foldl_cons, stepMSB_apply, mul_zero, zero_add, ↓reduceIte,
      foldl_stepMSB_bitsMSB_log a.pos, foldl_stepMSB_bitsMSB_log b.pos] at hstep
    exact PNat.eq hstep
  · have heq := hpf (naiveBinary 1) ⟨1, rfl⟩ (naiveBinary 2) ⟨2, rfl⟩
      (by simp only [naiveBinary_def, bitsMSB_def]; decide)
    simp [naiveBinary_def, bitsMSB_def] at heq
  · have hflat : ([naiveBinary 1, naiveBinary 1] : List (List Bool)).flatten =
        [naiveBinary 3].flatten := by simp only [naiveBinary_def, bitsMSB_def]; decide
    have heq := hud [naiveBinary 1, naiveBinary 1] [naiveBinary 3]
      (fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ ⟨1, rfl⟩)
        fun h ↦ (List.mem_singleton.mp h) ▸ ⟨1, rfl⟩)
      (fun w hw ↦ (List.mem_singleton.mp hw) ▸ ⟨3, rfl⟩) hflat
    simp at heq
  · intro L₁ L₂ hL₁ hL₂ hflat
    induction L₁ generalizing L₂ with
    | nil => cases L₂ with
      | nil => rfl
      | cons w₂ _ => obtain ⟨b, rfl⟩ := hL₂ w₂ (.head _); cases b <;> simp [udOnly] at hflat
    | cons w₁ L₁' ih => cases L₂ with
      | nil => obtain ⟨b, rfl⟩ := hL₁ w₁ (.head _); cases b <;> simp [udOnly] at hflat
      | cons w₂ L₂' =>
        obtain ⟨b₁, rfl⟩ := hL₁ w₁ (.head _); obtain ⟨b₂, rfl⟩ := hL₂ w₂ (.head _)
        cases b₁ <;> cases b₂
        · have hrest : L₁'.flatten = L₂'.flatten := by simpa [udOnly] using hflat
          rw [ih L₂' (fun w hw ↦ hL₁ w (.tail _ hw)) (fun w hw ↦ hL₂ w (.tail _ hw)) hrest]
        · have hrest : L₁'.flatten = true :: L₂'.flatten := by simpa [udOnly] using hflat
          exact False.elim (head_ne_true (fun w hw ↦ hL₁ w (.tail _ hw)) _ hrest)
        · have hrest : true :: L₁'.flatten = L₂'.flatten := by simpa [udOnly] using hflat
          exact False.elim (head_ne_true (fun w hw ↦ hL₂ w (.tail _ hw)) _ hrest.symm)
        · have hrest : L₁'.flatten = L₂'.flatten := by simpa [udOnly] using hflat
          rw [ih L₂' (fun w hw ↦ hL₁ w (.tail _ hw)) (fun w hw ↦ hL₂ w (.tail _ hw)) hrest]
  · have h := hpf (udOnly false) ⟨false, rfl⟩ (udOnly true) ⟨true, rfl⟩ (by simp [udOnly])
    simp [udOnly] at h

/-! ## Section 4: Countable Kraft–McMillan Equivalence -/

section CountableKraft

private lemma two_inv_ennreal_eq_ofReal (k : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

/-- Summability of the real Kraft series `(2 : ℝ)⁻¹ ^ (c i).length` for any injective prefix-free
code. -/
theorem summable_two_inv_pow_length_of_isPrefixFree {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hpf : _root_.InformationTheory.IsPrefixFree (Set.range c)) :
    Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ (c i).length) := by
  simpa [one_div, Function.comp_def] using
    (Equiv.ofInjective c hinj).summable_iff.mpr hpf.summable_one_div_card_pow_length

/-- Real Kraft inequality `(∑' i : ι, (2 : ℝ)⁻¹ ^ (c i).length) ≤ 1` for any injective
prefix-free code. -/
theorem tsum_real_two_inv_pow_length_le_one_of_isPrefixFree {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hpf : _root_.InformationTheory.IsPrefixFree (Set.range c)) :
    (∑' i : ι, (2 : ℝ)⁻¹ ^ (c i).length) ≤ 1 :=
  ((Equiv.ofInjective c hinj).tsum_eq (fun w : Set.range c ↦ (2 : ℝ)⁻¹ ^ w.1.length)).trans_le
    (by simpa [one_div] using hpf.tsum_one_div_card_pow_length_le_one)

/-- Extended nonnegative Kraft inequality `(∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (c i).length) ≤ 1`. -/
theorem tsum_two_inv_pow_length_le_one_of_isPrefixFree {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hpf : _root_.InformationTheory.IsPrefixFree (Set.range c)) :
    (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (c i).length) ≤ 1 := by
  simp_rw [two_inv_ennreal_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_two_inv_pow_length_of_isPrefixFree hinj hpf), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (tsum_real_two_inv_pow_length_le_one_of_isPrefixFree hinj hpf)

private lemma finset_sum_two_inv_le_one_of_isUniquelyDecodable {ι : Type*}
    {c : ι → List Bool} (hinj : Function.Injective c)
    (hud : _root_.InformationTheory.IsUniquelyDecodable (Set.range c)) (F : Finset ι) :
    ∑ i ∈ F, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1 := by
  classical
  let S : Finset (List Bool) := F.image c
  have hS : _root_.InformationTheory.IsUniquelyDecodable (S : Set (List Bool)) := by
    intro L₁ L₂ hL₁ hL₂ hflat
    refine hud L₁ L₂ (fun w hw ↦ ?_) (fun w hw ↦ ?_) hflat
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hL₁ w hw); exact ⟨i, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hL₂ w hw); exact ⟨i, rfl⟩
  have hfin : ∑ w ∈ S, (2 : ℝ)⁻¹ ^ w.length ≤ 1 := by
    simpa [one_div] using hS.finsetSum_one_div_card_pow_length_le_one
  have hreidx : ∑ i ∈ F, (2 : ℝ)⁻¹ ^ (c i).length = ∑ w ∈ S, (2 : ℝ)⁻¹ ^ w.length :=
    (Finset.sum_image (f := fun w : List Bool ↦ (2 : ℝ)⁻¹ ^ w.length)
      fun _ _ _ _ heq ↦ hinj heq).symm
  exact hreidx.trans_le hfin

/-- Summability of the real Kraft–McMillan series for any injective uniquely decodable code. -/
theorem summable_two_inv_pow_length_of_isUniquelyDecodable {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hud : _root_.InformationTheory.IsUniquelyDecodable (Set.range c))
      :
    Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ (c i).length) :=
  summable_of_sum_le (c := (1 : ℝ)) (fun _ ↦ by positivity)
    (finset_sum_two_inv_le_one_of_isUniquelyDecodable hinj hud)

/-- Real Kraft–McMillan inequality for arbitrary injective uniquely decodable codes. -/
theorem tsum_real_two_inv_pow_length_le_one_of_isUniquelyDecodable {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hud : _root_.InformationTheory.IsUniquelyDecodable (Set.range c))
      :
    (∑' i : ι, (2 : ℝ)⁻¹ ^ (c i).length) ≤ 1 :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
    (finset_sum_two_inv_le_one_of_isUniquelyDecodable hinj hud)

/-- Extended nonnegative Kraft–McMillan inequality for arbitrary injective uniquely decodable
codes. -/
theorem tsum_two_inv_pow_length_le_one_of_isUniquelyDecodable {ι : Type*} {c : ι → List Bool}
    (hinj : Function.Injective c) (hud : _root_.InformationTheory.IsUniquelyDecodable (Set.range c))
      :
    (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (c i).length) ≤ 1 := by
  simp_rw [two_inv_ennreal_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_two_inv_pow_length_of_isUniquelyDecodable hinj hud), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (tsum_real_two_inv_pow_length_le_one_of_isUniquelyDecodable hinj hud)

/-- Equivalence between the `ℝ≥0∞` Kraft sum bound and `ℝ` summability plus bound `≤ 1`. -/
theorem tsum_ennreal_two_inv_pow_le_one_iff_real {ι : Type*} (ℓ : ι → ℕ) :
    (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1 ↔
      Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ ℓ i) ∧ ∑' i : ι, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 := by
  have htoReal : ∀ k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k).toReal = (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    rw [two_inv_ennreal_eq_ofReal, ENNReal.toReal_ofReal (by positivity)]
  constructor
  · intro hle
    have hne : (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hsum : Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ ℓ i) :=
      (ENNReal.summable_toReal hne).congr fun i ↦ htoReal (ℓ i)
    refine ⟨hsum, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    simpa [two_inv_ennreal_eq_ofReal] using hle
  · rintro ⟨hsum, hle⟩
    simp_rw [two_inv_ennreal_eq_ofReal]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hle

private lemma sum_map_range_two_inv (d : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map d).map (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k)).sum =
      ∑ k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ d k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]; simp

private lemma exists_isPrefixFree_nat_of_tsum_le_one (d : ℕ → ℕ)
    (hd : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ d n) ≤ 1) :
    ∃ c : ℕ → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
      ∀ n, (c n).length = d n := by
  let ds : ℕ → List ℕ := fun n ↦ (List.range n).map d
  have hsome : ∀ n : ℕ, (Computability.kcAllocList (ds n)).isSome = true := fun n ↦ by
    apply Computability.isSome_kcAllocList_of_sum_le_one; rw [sum_map_range_two_inv]
    exact (sum_le_tsum (Finset.range n)).trans hd
  let allocOf : ℕ → List (List Bool) := fun n ↦
    ((Computability.kcAllocList (ds (n + 1))).get (hsome (n + 1))).1
  let freeOf : ℕ → List (List Bool) := fun n ↦
    ((Computability.kcAllocList (ds (n + 1))).get (hsome (n + 1))).2
  have hspec : ∀ n : ℕ, Computability.kcAllocList (ds (n + 1)) = some (allocOf n, freeOf n) :=
    fun n ↦ (Option.some_get (hsome (n + 1))).symm
  have hlen_alloc : ∀ n : ℕ, (allocOf n).length = n + 1 := fun n ↦ by
    simpa [ds] using Computability.length_fst_of_kcAllocList_eq_some (hspec n)
  let c : ℕ → List Bool := fun n ↦ (allocOf n)[n]'(hlen_alloc n ▸ Nat.lt_succ_self n)
  have hpref_alloc : ∀ {n m : ℕ}, n ≤ m → allocOf n <+: allocOf m := fun {n m} hnm ↦ by
    have hsplit :
        ds (m + 1) = ds (n + 1) ++ (List.range (m - n)).map (fun t ↦ d (n + 1 + t)) := by
      simp only [ds]
      have hrange : List.range (m + 1) =
          List.range (n + 1) ++ (List.range (m - n)).map (n + 1 + ·) := by
        rw [show m + 1 = (n + 1) + (m - n) by omega, List.range_add]
      rw [hrange, List.map_append, List.map_map]; rfl
    exact Computability.prefix_of_kcAllocList_append (hsplit ▸ hspec m) (hspec n)
  have hpair : ∀ n m : ℕ, c n <+: c m → n = m := fun n m hnm ↦ by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have hc_n : c n = (allocOf m)[n]'(hlen_alloc m ▸ Nat.lt_succ_of_lt hlt) :=
        (hpref_alloc hlt.le).getElem (hlen_alloc n ▸ Nat.lt_succ_self n)
      exact absurd (hc_n ▸ hnm) (Computability.getElem_ne_and_not_prefix_of_kcAllocList_eq_some
        (hspec m) (hlen_alloc m ▸ Nat.lt_succ_of_lt hlt)
        (hlen_alloc m ▸ Nat.lt_succ_self m) hlt.ne).2
    · rfl
    · have hc_m : c m = (allocOf n)[m]'(hlen_alloc n ▸ Nat.lt_succ_of_lt hgt) :=
        (hpref_alloc hgt.le).getElem (hlen_alloc m ▸ Nat.lt_succ_self m)
      exact absurd (hc_m ▸ hnm) (Computability.getElem_ne_and_not_prefix_of_kcAllocList_eq_some
        (hspec n) (hlen_alloc n ▸ Nat.lt_succ_self n)
        (hlen_alloc n ▸ Nat.lt_succ_of_lt hgt) hgt.ne').2
  refine ⟨c, fun n m heq ↦ hpair n m (heq ▸ List.prefix_rfl), ?_, fun n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm; rw [hpair n m hnm]
  · simpa [c, ds] using Computability.getElem_length_of_kcAllocList_eq_some (hspec n) n
      (by simp [ds])

private lemma exists_isPrefixFree_fin_of_sum_le_one (m : ℕ) (d : Fin m → ℕ)
    (hd : (∑ i : Fin m, (2 : ℝ≥0∞)⁻¹ ^ d i) ≤ 1) :
    ∃ c : Fin m → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
      ∀ i, (c i).length = d i := by
  have hsome : (Computability.kcAllocList (List.ofFn d)).isSome = true := by
    apply Computability.isSome_kcAllocList_of_sum_le_one
    simpa [List.map_ofFn, List.sum_ofFn] using hd
  rcases Option.isSome_iff_exists.mp hsome with ⟨⟨alloc, free⟩, halloc⟩
  have hlen : alloc.length = m := by
    simpa using Computability.length_fst_of_kcAllocList_eq_some halloc
  let c : Fin m → List Bool := fun i ↦ alloc[i.1]'(hlen ▸ i.2)
  have hpair : ∀ i j : Fin m, c i <+: c j → i = j := fun i j hp ↦ by
    by_cases hij : i = j
    · exact hij
    · exact absurd hp (Computability.getElem_ne_and_not_prefix_of_kcAllocList_eq_some halloc
        (hlen ▸ i.2) (hlen ▸ j.2) (fun h ↦ hij (Fin.ext h))).2
  refine ⟨c, fun i j heq ↦ hpair i j (heq ▸ List.prefix_rfl), ?_, fun i ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hp; rw [hpair i j hp]
  · simpa [c] using Computability.getElem_length_of_kcAllocList_eq_some halloc i.1 (by simp)

/-- Converse countable Kraft theorem: for any `[Countable ι]` and `ℓ : ι → ℕ` with
`(∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1`, there exists an injective binary prefix-free code
`c : ι → List Bool` with `(c i).length = ℓ i` for all `i : ι`. -/
theorem exists_isPrefixFree_of_tsum_le_one {ι : Type*} [Countable ι] (ℓ : ι → ℕ)
    (hKraft : (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1) :
    ∃ c : ι → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
      ∀ i : ι, (c i).length = ℓ i := by
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hsum : (∑ j : Fin (Fintype.card ι), (2 : ℝ≥0∞)⁻¹ ^ (ℓ ∘ e.symm) j) ≤ 1 := by
      rw [tsum_fintype] at hKraft
      exact (Equiv.sum_comp e.symm (fun i : ι ↦ (2 : ℝ≥0∞)⁻¹ ^ ℓ i)).trans_le hKraft
    obtain ⟨c₀, hinj₀, hpf₀, hlen₀⟩ :=
      exists_isPrefixFree_fin_of_sum_le_one (Fintype.card ι) (ℓ ∘ e.symm) hsum
    exact ⟨c₀ ∘ e, hinj₀.comp e.injective, by simpa [Set.range_comp, e.range_eq_univ] using hpf₀,
      fun i ↦ by simpa using hlen₀ (e i)⟩
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    let _ : Encodable ι := Encodable.ofCountable ι
    let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    let e : ι ≃ ℕ := Denumerable.eqv ι
    have hsum : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (ℓ ∘ e.symm) n) ≤ 1 :=
      (e.symm.tsum_eq (fun i : ι ↦ (2 : ℝ≥0∞)⁻¹ ^ ℓ i)).trans_le hKraft
    obtain ⟨c₀, hinj₀, hpf₀, hlen₀⟩ := exists_isPrefixFree_nat_of_tsum_le_one (ℓ ∘ e.symm) hsum
    exact ⟨c₀ ∘ e, hinj₀.comp e.injective, by simpa [Set.range_comp, e.range_eq_univ] using hpf₀,
      fun i ↦ by simpa using hlen₀ (e i)⟩

/-- **Countable Kraft–McMillan Theorem for Prefix-Free Codes (`ℝ≥0∞`)**: for `[Countable ι]` and
`ℓ : ι → ℕ`, existence of an injective binary prefix-free code realizing `ℓ` is equivalent to
`(∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1`. -/
theorem kraftMcMillan_countablePrefixFree_iff {ι : Type*} [Countable ι] (ℓ : ι → ℕ) :
    (∃ c : ι → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
        ∀ i : ι, (c i).length = ℓ i) ↔
      (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1 := by
  refine ⟨?_, exists_isPrefixFree_of_tsum_le_one ℓ⟩
  rintro ⟨c, hinj, hpf, hlen⟩
  simpa [hlen] using tsum_two_inv_pow_length_le_one_of_isPrefixFree hinj hpf

/-- **Countable Kraft–McMillan Theorem for Prefix-Free Codes (`ℝ`)**. -/
theorem kraftMcMillan_countablePrefixFree_real_iff {ι : Type*} [Countable ι] (ℓ : ι → ℕ) :
    (∃ c : ι → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
        ∀ i : ι, (c i).length = ℓ i) ↔
      Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ ℓ i) ∧ ∑' i : ι, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 :=
  (kraftMcMillan_countablePrefixFree_iff ℓ).trans (tsum_ennreal_two_inv_pow_le_one_iff_real ℓ)

/-- **Countable Kraft–McMillan Theorem for Uniquely Decodable Codes (`ℝ≥0∞`)** under
`[Countable ι]` and `[Nontrivial ι]`. -/
theorem kraftMcMillan_countableUniquelyDecodable_iff {ι : Type*} [Countable ι] [Nontrivial ι]
    (ℓ : ι → ℕ) :
    (∃ c : ι → List Bool, Function.Injective c ∧
        _root_.InformationTheory.IsUniquelyDecodable (Set.range c) ∧ ∀ i : ι, (c i).length = ℓ i) ↔
      (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ ℓ i) ≤ 1 := by
  constructor
  · rintro ⟨c, hinj, hud, hlen⟩
    simpa [hlen] using tsum_two_inv_pow_length_le_one_of_isUniquelyDecodable hinj hud
  · intro hKraft
    obtain ⟨c, hinj, hpf, hlen⟩ := exists_isPrefixFree_of_tsum_le_one ℓ hKraft
    have hnt : (Set.range c).Nontrivial :=
      let ⟨i, j, hij⟩ := exists_pair_ne ι; ⟨c i, ⟨i, rfl⟩, c j, ⟨j, rfl⟩, hinj.ne hij⟩
    exact ⟨c, hinj, hpf.isUniquelyDecodable_of_nontrivial hnt, hlen⟩

/-- **Countable Kraft–McMillan Theorem for Uniquely Decodable Codes (`ℝ`)** under
`[Countable ι]` and `[Nontrivial ι]`. -/
theorem kraftMcMillan_countableUniquelyDecodable_real_iff {ι : Type*} [Countable ι]
    [Nontrivial ι] (ℓ : ι → ℕ) :
    (∃ c : ι → List Bool, Function.Injective c ∧
        _root_.InformationTheory.IsUniquelyDecodable (Set.range c) ∧ ∀ i : ι, (c i).length = ℓ i) ↔
      Summable (fun i : ι ↦ (2 : ℝ)⁻¹ ^ ℓ i) ∧ ∑' i : ι, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 :=
  (kraftMcMillan_countableUniquelyDecodable_iff ℓ).trans
    (tsum_ennreal_two_inv_pow_le_one_iff_real ℓ)

/-- Kraft sum convergence for any `PrefixFreeEncoding`. -/
theorem PrefixFreeEncoding.summable_two_inv_pow_length (α : Type*) [PrefixFreeEncoding α] :
    Summable (fun a : α ↦ (2 : ℝ)⁻¹ ^ (PrefixFreeEncoding.encode a).length) :=
  summable_two_inv_pow_length_of_isPrefixFree
    (PrefixFreeEncoding.encode_injective (α := α)) (PrefixFreeEncoding.isPrefixFree_range α)

/-- Real Kraft inequality for any `PrefixFreeEncoding`. -/
theorem PrefixFreeEncoding.tsum_real_two_inv_pow_length_le_one (α : Type*)
    [PrefixFreeEncoding α] :
    (∑' a : α, (2 : ℝ)⁻¹ ^ (PrefixFreeEncoding.encode a).length) ≤ 1 :=
  tsum_real_two_inv_pow_length_le_one_of_isPrefixFree
    (PrefixFreeEncoding.encode_injective (α := α)) (PrefixFreeEncoding.isPrefixFree_range α)

private theorem kraftMcMillan_pnat_witnesses :
    (∃ c : ℕ+ → List Bool, Function.Injective c ∧
      _root_.InformationTheory.IsPrefixFree (Set.range c) ∧
        ∀ n : ℕ+, (c n).length = (n : ℕ)) ∧
      ¬ (∃ c : ℕ+ → List Bool, Function.Injective c ∧
        _root_.InformationTheory.IsPrefixFree (Set.range c) ∧ ∀ n : ℕ+, (c n).length = 1) := by
  constructor
  · refine (kraftMcMillan_countablePrefixFree_real_iff (fun n : ℕ+ ↦ (n : ℕ))).mpr ?_
    have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htsum_nat : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
      have h1 : (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      simp_rw [pow_succ]; rw [hgeom.tsum_mul_right (2 : ℝ)⁻¹, h1]; norm_num
    let e : ℕ+ ≃ ℕ := Equiv.pnatEquivNat
    have hfun : (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (e n + 1)) = fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) := by
      ext n; congr 1; exact PNat.natPred_add_one n
    refine ⟨hfun ▸ (e.summable_iff (f := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1))).mpr ?_, ?_⟩
    · simpa [pow_succ] using hgeom.mul_right (2 : ℝ)⁻¹
    have heq := e.tsum_eq (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1))
    rw [hfun] at heq; exact (heq.trans htsum_nat).le
  · rintro ⟨c, hinj, hpf, hlen⟩
    have hreal := (kraftMcMillan_countablePrefixFree_real_iff (fun _ : ℕ+ ↦ (1 : ℕ))).mp
      ⟨c, hinj, hpf, hlen⟩
    have hsum : ∑ i ∈ ({1, 2, 3} : Finset ℕ+), (2 : ℝ)⁻¹ ^ (1 : ℕ) ≤ 1 :=
      (hreal.1.sum_le_tsum ({1, 2, 3} : Finset ℕ+) fun _ _ ↦ by positivity).trans hreal.2
    norm_num at hsum

end CountableKraft

end PaperLib.InformationTheory.SourceCoding

end
