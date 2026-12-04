/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.ChaitinChainRule
public import PaperLib.InformationTheory.SourceCoding.LempelZiv.Basic

import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
import PaperLib.Computability.KolmogorovComplexity.Incompleteness
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Prefix-Free Universal Coding, Kraft--Chaitin Allocation, and Incompressibility

This module unifies self-delimiting prefix-free machines, `Encodable` prefix codes, infinite and
finite Kraft inequalities, constructive Kraft--Chaitin allocation, Shannon--Fano and Lempel--Ziv
prefix-free coding bounds, Levin universal prior optimality, pigeonhole incompressibility with
sharp $2^n(1 - 2^{-c})$ density, and Levin--Kolmogorov--Chaitin symmetry of information under
standard Lean axioms.

## Main definitions

* `PaperLib.Computability.decoderDomain`, `PaperLib.Computability.encodablePrefixCode`,
  `PaperLib.Computability.encodablePrefixDecode`: prefix-free machine halting domains and
  self-delimiting `Encodable` prefix codes.
* `PaperLib.Computability.lzPrefixCode`, `PaperLib.Computability.lzDecodeStep`,
  `PaperLib.Computability.lzPrefixDecode`, `PaperLib.Computability.lzPrefixMachine`:
  self-delimiting Lempel--Ziv (LZ76) prefix code, primitive recursive decoder, and induced
  prefix-free machine.
* `PaperLib.Computability.incompressibleStrings`,
  `PaperLib.Computability.prefixIncompressibleStrings`: finite sets of plain and prefix
  `c`-incompressible binary words of length `n`.

## Main results

* `PaperLib.Computability.isPrefixFree_decoderDomain`,
  `PaperLib.Computability.encodablePrefixDecode_encodablePrefixCode`,
  `PaperLib.Computability.isPrefixFree_range_encodablePrefixCode`,
  `PaperLib.Computability.length_encodablePrefixCode_le_two_mul_log2`: prefix-freeness of machine
  halting domains and correctness, prefix-freeness, and logarithmic length bounds for `Encodable`
  codes.
* `PaperLib.InformationTheory.exists_shannonFano_prefixCode_of_subprobability`: Shannon--Fano
  prefix-free code construction for finite positive subprobabilities.
* `PaperLib.Computability.primrec_lzDecodeStep`, `PaperLib.Computability.primrec_lzPrefixDecode`,
  `PaperLib.Computability.isPrefixFreeMachine_lzPrefixMachine`,
  `PaperLib.Computability.prefixComplexity_le_lzComplexity_log_overhead`,
  `PaperLib.Computability.prefixFreeDomain_kraftSum_leOne_optimalCode`: unified Kraft, finite
  Kraft allocation, Kraft--Chaitin, Shannon--Fano, Shannon entropy optimality, Lempel--Ziv, and
  Levin coding bundle.
* `PaperLib.Computability.sub_card_le_card_incompressibleStrings`,
  `PaperLib.Computability.sub_card_le_card_prefixIncompressibleStrings`,
  `PaperLib.Computability.incompressibleStrings_highDensity_twoPowSubC`,
  `PaperLib.Computability.incompressibleStrings_nonempty`,
  `PaperLib.Computability.prefixIncompressibleStrings_nonempty`: pigeonhole bounds, sharp
  $2^n (1 - 2^{-c})$ density lower bounds, and universal nonemptiness of incompressible strings.
* `PaperLib.Computability.prefixComplexity_symmetry_mutualInfo`,
  `PaperLib.Computability.prefixComplexity_symmetrySubadditivity_logOverhead`: Li--Vitányi
  invariance, pairing subadditivity, logarithmic overhead, and Levin--Chaitin symmetry of
  information.

## References

* Abraham Lempel and Jacob Ziv, *On the Complexity of Finite Sequences*, IEEE Transactions on
  Information Theory 22(1) (1976), 75--81.
* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, Ch. 5 and Ch. 14, doi:10.1002/047174882X,
  ISBN 978-0-471-24195-9.
* Ming Li and Paul Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*
  (2019), 4th ed., Springer, Ch. 1--4.

## Tags

prefix-free coding, Kraft inequality, Kraft--Chaitin, Shannon--Fano, Lempel--Ziv,
Levin coding theorem, Kolmogorov complexity, incompressibility, symmetry of information
-/

public section

namespace PaperLib

open _root_.InformationTheory (IsPrefixFree IsPrefixFreeCode isPrefixFreeCode_iff
  exists_isPrefixFreeCode_of_sum_le_one exists_isPrefixFreeCode_shannon_bounds
  shannonCodeLength_of_ne_zero pmfEntropyBase pmfEntropyBase_def
  expectedCodeLength expectedCodeLength_def)
open PaperLib.InformationTheory (lzComplexity lzComplexity_def lzParse lzParse_flatten
  lzComplexity_replicate altBoolList lzComplexity_altBoolList_le)
open _root_.Computability (IsPrefixFreeMachine isPrefixFreeMachine_iff selfDelim length_selfDelim
  isPrefixFree_range_selfDelim decodeSelfDelim decodeSelfDelim_selfDelim ofBits ofBits_bits
  primrec_ofBits length_bits_le_log2_add_one kcAllocList isSome_kcAllocList_of_sum_le_one
  map_length_fst_of_kcAllocList_eq_some nodup_fst_of_kcAllocList_eq_some
  isPrefixFree_fst_of_kcAllocList_eq_some unpairStrings primrec_unpairStrings selfDelim_append
  unpairStrings_pairStrings unpairStrings_eq_some_iff pairStrings_def pairStrings
  encodeWithIndex_isPrefix_iff eq_left_of_pairStrings_eq eq_right_of_pairStrings_eq
  prefixComplexity prefixComplexity_le_of_isPrefixFreeMachine prefixComplexity_le_length_add_two_log
  prefixComplexity_pairStrings_le prefixComplexityCond
  prefixComplexityCond_le_of_isPrefixFreeMachine prefixComplexityPair
  prefixComplexityPair_comm_le abs_prefixComplexityPair_sub_add_le_log2 univPriorProb
  abs_prefixComplexity_add_logb_univPriorProb_le stringsOfLength mem_stringsOfLength
  card_stringsOfLength plainComplexity finite_plainComplexity_lt card_plainComplexity_lt
  finite_prefixComplexity_le card_prefixComplexity_le exists_length_eq_and_le_plainComplexity
  exists_length_eq_and_le_prefixComplexity)
open scoped ENNReal

namespace Computability

section PrefixMachinesAndEncodable

/-- Halting program domain `{p | (D p y).Dom}` of a machine `D` given auxiliary word `y`. -/
def decoderDomain (D : List Bool → List Bool →. List Bool) (y : List Bool) : Set (List Bool) :=
  {p : List Bool | (D p y).Dom}

/-- Definitional unfolding of `decoderDomain`. -/
lemma decoderDomain_def (D : List Bool → List Bool →. List Bool) (y : List Bool) :
    decoderDomain D y = {p : List Bool | (D p y).Dom} := by rfl

/-- Membership characterization of `decoderDomain`. -/
@[simp, grind =]
lemma mem_decoderDomain_iff {D : List Bool → List Bool →. List Bool} {y p : List Bool} :
    p ∈ decoderDomain D y ↔ (D p y).Dom := by rfl

/-- The halting domain of any prefix-free machine is prefix-free for every auxiliary word `y`. -/
theorem isPrefixFree_decoderDomain {D : List Bool → List Bool →. List Bool}
    (hD : IsPrefixFreeMachine D) (y : List Bool) :
    IsPrefixFree (decoderDomain D y) :=
  hD.isPrefixFree_dom y

/-- Self-delimiting binary prefix code of an `Encodable` element via its binary bit expansion. -/
def encodablePrefixCode {α : Type*} [Encodable α] (a : α) : List Bool :=
  selfDelim (Encodable.encode a).bits

/-- Definitional unfolding of `encodablePrefixCode`. -/
lemma encodablePrefixCode_def {α : Type*} [Encodable α] (a : α) :
    encodablePrefixCode a = selfDelim (Encodable.encode a).bits := by rfl

/-- Codeword length formula for `encodablePrefixCode`. -/
@[simp, grind =]
lemma length_encodablePrefixCode {α : Type*} [Encodable α] (a : α) :
    (encodablePrefixCode a).length = 2 * (Encodable.encode a).bits.length + 1 := by
  rw [encodablePrefixCode_def, length_selfDelim]

/-- Decoder left-inverting `encodablePrefixCode` on any `Encodable` type. -/
def encodablePrefixDecode (α : Type*) [Encodable α] (u : List Bool) : Option α :=
  (decodeSelfDelim u).bind fun s ↦ Encodable.decode (ofBits s)

/-- Definitional unfolding of `encodablePrefixDecode`. -/
lemma encodablePrefixDecode_def (α : Type*) [Encodable α] (u : List Bool) :
    encodablePrefixDecode α u =
      (decodeSelfDelim u).bind fun s ↦ Encodable.decode (ofBits s) := by
  rfl

/-- `encodablePrefixDecode` recovers `a` from `encodablePrefixCode a`. -/
@[simp, grind =]
theorem encodablePrefixDecode_encodablePrefixCode {α : Type*} [Encodable α] (a : α) :
    encodablePrefixDecode α (encodablePrefixCode a) = some a := by
  rw [encodablePrefixDecode_def, encodablePrefixCode_def, decodeSelfDelim_selfDelim]
  simp [ofBits_bits, Encodable.encodek]

/-- `encodablePrefixCode` is injective on any `Encodable` type. -/
theorem encodablePrefixCode_injective {α : Type*} [Encodable α] :
    Function.Injective (encodablePrefixCode (α := α)) := by
  intro a b hab
  have hdec := congrArg (encodablePrefixDecode α) hab
  simp only [encodablePrefixDecode_encodablePrefixCode, Option.some.injEq] at hdec
  exact hdec

/-- The range of `encodablePrefixCode` is prefix-free. -/
theorem isPrefixFree_range_encodablePrefixCode {α : Type*} [Encodable α] :
    IsPrefixFree (Set.range (encodablePrefixCode (α := α))) := by
  refine isPrefixFree_range_selfDelim.anti ?_
  rintro u ⟨a, rfl⟩
  exact ⟨(Encodable.encode a).bits, rfl⟩

/-- Logarithmic upper bound on the length of `encodablePrefixCode a`. -/
theorem length_encodablePrefixCode_le_two_mul_log2 {α : Type*} [Encodable α] (a : α) :
    (encodablePrefixCode a).length ≤ 2 * Nat.log2 (Encodable.encode a) + 3 := by
  rw [length_encodablePrefixCode]
  have hbits := length_bits_le_log2_add_one (Encodable.encode a)
  omega

end PrefixMachinesAndEncodable

end Computability

namespace InformationTheory

/-- Shannon--Fano prefix-free code construction for any finite positive subprobability `w`:
achieves `(2 : ℝ)⁻¹ ^ (code i).length ≤ w i` and `(code i).length < -Real.logb 2 (w i) + 1`. -/
theorem exists_shannonFano_prefixCode_of_subprobability {m : ℕ} {w : Fin m → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i ≤ 1) :
    ∃ code : Fin m → List Bool,
      Function.Injective code ∧
        IsPrefixFree (Set.range code) ∧
        ∀ i : Fin m,
          (2 : ℝ)⁻¹ ^ (code i).length ≤ w i ∧
            ((code i).length : ℝ) < -Real.logb 2 (w i) + 1 := by
  let ℓ : Fin m → ℕ := fun i ↦ ⌈-Real.logb 2 (w i)⌉₊
  have hw_le_one : ∀ i : Fin m, w i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ i)).trans hw_sum
  have hlog_nonpos : ∀ i : Fin m, Real.logb 2 (w i) ≤ 0 := fun i ↦
    (Real.logb_nonpos_iff one_lt_two (hw_pos i)).mpr (hw_le_one i)
  have hbound : ∀ i : Fin m, (2 : ℝ)⁻¹ ^ ℓ i ≤ w i := fun i ↦ by
    have hceil : -Real.logb 2 (w i) ≤ (ℓ i : ℝ) := Nat.le_ceil _
    have hrpow : (2 : ℝ) ^ (-(ℓ i : ℝ)) ≤ w i :=
      (Real.le_logb_iff_rpow_le one_lt_two (hw_pos i)).mp (by linarith)
    simpa [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow] using hrpow
  have hKraft : ∑ i : Fin m, (1 / (Fintype.card Bool : ℝ)) ^ ℓ i ≤ 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, one_div]
    exact (Finset.sum_le_sum fun i _ ↦ hbound i).trans hw_sum
  obtain ⟨code, hc, hlen⟩ :=
    exists_isPrefixFreeCode_of_sum_le_one (X := Fin m) (A := Bool) ℓ hKraft
  refine ⟨code, hc.injective, hc.isPrefixFree_range, fun i ↦ ?_⟩
  rw [hlen i]
  exact ⟨hbound i, Nat.ceil_lt_add_one (neg_nonneg.mpr (hlog_nonpos i))⟩

end InformationTheory

namespace Computability

section KraftAllocationAndOptimalCodes

private lemma eq_of_selfDelim_append_prefix {x y a b : List Bool}
    (hpref : selfDelim x ++ a <+: selfDelim y ++ b) :
    x = y ∧ a <+: b := by
  rw [selfDelim_append, pairStrings_def, selfDelim_append, pairStrings_def,
    encodeWithIndex_isPrefix_iff] at hpref
  rcases hpref with ⟨hlen, t, ht⟩
  rw [List.append_assoc] at ht
  rcases List.append_inj ht hlen with ⟨rfl, rfl⟩
  exact ⟨rfl, ⟨t, rfl⟩⟩

/-- Infinite Kraft inequality in `ℝ≥0∞` over the halting domain of any prefix-free machine. -/
theorem tsum_ennreal_two_inv_pow_decoderDomain_le_one
    {D : List Bool → List Bool →. List Bool} (hD : IsPrefixFreeMachine D) (y : List Bool) :
    (∑' p : decoderDomain D y, (2 : ℝ≥0∞)⁻¹ ^ p.1.length) ≤ 1 :=
  (isPrefixFree_decoderDomain hD y).tsum_ennreal_two_inv_pow_length_le_one

/-- Summability in `ℝ` of the dyadic Kraft series over the halting domain of a prefix-free
machine. -/
theorem summable_two_inv_pow_decoderDomain
    {D : List Bool → List Bool →. List Bool} (hD : IsPrefixFreeMachine D) (y : List Bool) :
    Summable (fun p : decoderDomain D y ↦ (2 : ℝ)⁻¹ ^ p.1.length) :=
  (isPrefixFree_decoderDomain hD y).summable_two_inv_pow_length

/-- Infinite Kraft inequality in `ℝ` over the halting domain of any prefix-free machine. -/
theorem tsum_real_two_inv_pow_decoderDomain_le_one
    {D : List Bool → List Bool →. List Bool} (hD : IsPrefixFreeMachine D) (y : List Bool) :
    (∑' p : decoderDomain D y, (2 : ℝ)⁻¹ ^ p.1.length) ≤ 1 :=
  (isPrefixFree_decoderDomain hD y).tsum_two_inv_pow_length_le_one

/-- Infinite Kraft inequality over `decoderDomain D y` in Mathlib's `1 / card Bool` form. -/
theorem tsum_one_div_card_bool_pow_decoderDomain_le_one
    {D : List Bool → List Bool →. List Bool} (hD : IsPrefixFreeMachine D) (y : List Bool) :
    (∑' p : decoderDomain D y, (1 / (Fintype.card Bool : ℝ)) ^ p.1.length) ≤ 1 :=
  (isPrefixFree_decoderDomain hD y).tsum_one_div_card_pow_length_le_one

private lemma list_sum_map_ennreal_eq_ofReal (ls : List ℕ) :
    (ls.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum =
      ENNReal.ofReal (ls.map (fun d ↦ (2 : ℝ)⁻¹ ^ d)).sum := by
  induction ls with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr zero_le_two) _
    have hpos_sum : (0 : ℝ) ≤ (ds.map (fun d ↦ (2 : ℝ)⁻¹ ^ d)).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        exact pow_nonneg (inv_nonneg.mpr zero_le_two) _
    rw [ENNReal.ofReal_add hpos hpos_sum,
      ENNReal.ofReal_pow (inv_nonneg.mpr zero_le_two),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma list_sum_map_ennreal_le_one_of_real {ls : List ℕ}
    (hKraft : (ls.map (fun d ↦ (2 : ℝ)⁻¹ ^ d)).sum ≤ 1) :
    (ls.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤ 1 := by
  rw [list_sum_map_ennreal_eq_ofReal, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hKraft

/-- Constructive finite Kraft allocation for list-indexed codeword lengths. -/
theorem exists_prefixFree_list_of_real_sum_le_one (ls : List ℕ)
    (hKraft : (ls.map (fun d ↦ (2 : ℝ)⁻¹ ^ d)).sum ≤ 1) :
    ∃ alloc : List (List Bool),
      alloc.map List.length = ls ∧
        alloc.Nodup ∧
        IsPrefixFree {u : List Bool | u ∈ alloc} := by
  have hsome : (kcAllocList ls).isSome = true :=
    isSome_kcAllocList_of_sum_le_one (list_sum_map_ennreal_le_one_of_real hKraft)
  rcases Option.isSome_iff_exists.mp hsome with ⟨⟨alloc, free⟩, halloc⟩
  exact ⟨alloc,
    map_length_fst_of_kcAllocList_eq_some halloc,
    nodup_fst_of_kcAllocList_eq_some halloc,
    isPrefixFree_fst_of_kcAllocList_eq_some halloc⟩

/-- Self-delimiting binary prefix code built from the Lempel--Ziv (LZ76) phrase decomposition
`PaperLib.InformationTheory.lzParse`. -/
def lzPrefixCode (x : List Bool) : List Bool :=
  selfDelim (lzComplexity x).bits ++
    (lzParse x).flatMap fun w ↦ selfDelim w.length.bits ++ w

/-- Definitional unfolding of `lzPrefixCode`. -/
lemma lzPrefixCode_def (x : List Bool) :
    lzPrefixCode x =
      selfDelim (lzComplexity x).bits ++
        (lzParse x).flatMap
          (fun w ↦ selfDelim w.length.bits ++ w) := by rfl

/-- Single-phrase parsing step for `lzPrefixDecode`. -/
def lzDecodeStep
    (st : Option (List (List Bool) × List Bool)) :
    Option (List (List Bool) × List Bool) :=
  st.bind fun ar ↦
    (unpairStrings ar.2).bind fun la ↦
      let wLen := ofBits la.1
      if wLen ≤ la.2.length then
        some (ar.1 ++ [la.2.take wLen], la.2.drop wLen)
      else
        none

/-- Definitional unfolding of `lzDecodeStep`. -/
lemma lzDecodeStep_def (st : Option (List (List Bool) × List Bool)) :
    lzDecodeStep st =
      st.bind fun ar ↦
        (unpairStrings ar.2).bind fun la ↦
          let wLen := ofBits la.1
          if wLen ≤ la.2.length then
            some (ar.1 ++ [la.2.take wLen], la.2.drop wLen)
          else
            none := by rfl

/-- `lzDecodeStep` is primitive recursive. -/
theorem primrec_lzDecodeStep : Primrec lzDecodeStep := by
  have h1 : Primrec (fun ar : List (List Bool) × List Bool ↦ unpairStrings ar.2) :=
    primrec_unpairStrings.comp Primrec.snd
  have h2 : Primrec₂ (fun (ar : List (List Bool) × List Bool) (la : List Bool × List Bool) ↦
      let wLen := ofBits la.1
      if wLen ≤ la.2.length then
        some (ar.1 ++ [la.2.take wLen], la.2.drop wLen)
      else
        none) := by
    have hwLen : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        ofBits p.2.1) :=
      primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)
    have hlen : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        p.2.2.length) :=
      Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
    have hcond : PrimrecPred
        (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
          ofBits p.2.1 ≤ p.2.2.length) :=
      Primrec.nat_le.comp hwLen hlen
    have htake : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        p.2.2.take (ofBits p.2.1)) :=
      Primrec.list_take.comp hwLen (Primrec.snd.comp Primrec.snd)
    have hdrop : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        p.2.2.drop (ofBits p.2.1)) :=
      Primrec.list_drop.comp hwLen (Primrec.snd.comp Primrec.snd)
    have hacc : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        p.1.1 ++ [p.2.2.take (ofBits p.2.1)]) :=
      Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp htake (Primrec.const []))
    have hsome : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × List Bool) ↦
        some (p.1.1 ++ [p.2.2.take (ofBits p.2.1)],
          p.2.2.drop (ofBits p.2.1))) :=
      Primrec.option_some.comp (hacc.pair hdrop)
    exact (Primrec.ite hcond hsome (Primrec.const none)).to₂
  have h12 : Primrec (fun ar : List (List Bool) × List Bool ↦
      (unpairStrings ar.2).bind fun la ↦
        let wLen := ofBits la.1
        if wLen ≤ la.2.length then
          some (ar.1 ++ [la.2.take wLen], la.2.drop wLen)
        else
          none) :=
    Primrec.option_bind h1 h2
  exact Primrec.option_bind Primrec.id (h12.comp Primrec.snd)

/-- Computable prefix-free decoder inverting `lzPrefixCode`. -/
def lzPrefixDecode (u : List Bool) : Option (List Bool) :=
  (unpairStrings u).bind fun kb ↦
    (lzDecodeStep^[ofBits kb.1] (some ([], kb.2))).bind fun wr ↦
      if wr.2.isEmpty then some wr.1.flatten else none

/-- Definitional unfolding of `lzPrefixDecode`. -/
lemma lzPrefixDecode_def (u : List Bool) :
    lzPrefixDecode u =
      (unpairStrings u).bind fun kb ↦
        (lzDecodeStep^[ofBits kb.1] (some ([], kb.2))).bind fun wr ↦
          if wr.2.isEmpty then some wr.1.flatten else none := by rfl

/-- `lzPrefixDecode` is primitive recursive. -/
theorem primrec_lzPrefixDecode : Primrec lzPrefixDecode := by
  have hiter : Primrec (fun kb : List Bool × List Bool ↦
      lzDecodeStep^[ofBits kb.1] (some ([], kb.2))) :=
    Primrec.nat_iterate
      (primrec_ofBits.comp Primrec.fst)
      (Primrec.option_some.comp ((Primrec.const ([] : List (List Bool))).pair Primrec.snd))
      (primrec_lzDecodeStep.comp Primrec.snd)
  have hfin : Primrec₂ (fun (_ : List Bool × List Bool) (wr : List (List Bool) × List Bool) ↦
      if wr.2.isEmpty then some wr.1.flatten else none) := by
    have hempty : PrimrecPred
        (fun p : (List Bool × List Bool) × (List (List Bool) × List Bool) ↦ p.2.2 = []) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])
    have hcond : PrimrecPred
        (fun p : (List Bool × List Bool) × (List (List Bool) × List Bool) ↦
          p.2.2.isEmpty = true) := by
      simpa [List.isEmpty_iff] using hempty
    have hflat : Primrec (fun p : (List Bool × List Bool) × (List (List Bool) × List Bool) ↦
        some p.2.1.flatten) :=
      Primrec.option_some.comp (Primrec.list_flatten.comp (Primrec.fst.comp Primrec.snd))
    exact (Primrec.ite hcond hflat (Primrec.const none)).to₂
  have hbody : Primrec (fun kb : List Bool × List Bool ↦
      (lzDecodeStep^[ofBits kb.1] (some ([], kb.2))).bind fun wr ↦
        if wr.2.isEmpty then some wr.1.flatten else none) :=
    Primrec.option_bind hiter hfin
  exact Primrec.option_bind primrec_unpairStrings (hbody.comp Primrec.snd)

private lemma lzDecodeStep_none : lzDecodeStep none = none := rfl

private lemma lzDecodeStep_iterate_none (k : ℕ) : lzDecodeStep^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, lzDecodeStep_none]

private lemma lzDecodeStep_some_eq_some_iff {acc : List (List Bool)} {r : List Bool}
    {st : List (List Bool) × List Bool} :
    lzDecodeStep (some (acc, r)) = some st ↔
      ∃ lenBits body : List Bool,
        r = selfDelim lenBits ++ body ∧
        ofBits lenBits ≤ body.length ∧
        st = (acc ++ [body.take (ofBits lenBits)], body.drop (ofBits lenBits)) := by
  rw [lzDecodeStep_def, Option.bind_some]
  cases hu : unpairStrings r with
  | none =>
    simp only [Option.bind_none, reduceCtorEq, false_iff]
    rintro ⟨lb, body, rfl, -⟩
    rw [selfDelim_append, unpairStrings_pairStrings] at hu
    cases hu
  | some la =>
    have hr : r = selfDelim la.1 ++ la.2 := by
      rw [selfDelim_append]
      exact unpairStrings_eq_some_iff.mp hu
    simp only [Option.bind_some]
    constructor
    · intro hst
      split_ifs at hst with hle
      · rw [Option.some.injEq] at hst
        exact ⟨la.1, la.2, hr, hle, hst.symm⟩
    · rintro ⟨lb, body, hrb, hle, rfl⟩
      have hpair : pairStrings la.1 la.2 = pairStrings lb body := by
        rw [← selfDelim_append, ← selfDelim_append, ← hr, hrb]
      have hlb : la.1 = lb := eq_left_of_pairStrings_eq hpair
      have hbody : la.2 = body := eq_right_of_pairStrings_eq hpair
      simp only [hlb, hbody, hle, ite_true]

private lemma lzDecodeStep_iterate_flatMap (ws acc : List (List Bool)) (tail : List Bool) :
    lzDecodeStep^[ws.length]
        (some (acc,
          (ws.flatMap fun w ↦ selfDelim w.length.bits ++ w) ++ tail)) =
      some (acc ++ ws, tail) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    have hstep :
        lzDecodeStep
            (some (acc,
              selfDelim w.length.bits ++
                (w ++ ((ws.flatMap fun v ↦ selfDelim v.length.bits ++ v) ++ tail)))) =
          some (acc ++ [w],
            (ws.flatMap fun v ↦ selfDelim v.length.bits ++ v) ++ tail) := by
      simp only [lzDecodeStep, Option.bind_some]
      rw [selfDelim_append w.length.bits, unpairStrings_pairStrings]
      simp only [Option.bind_some, ofBits_bits, List.length_append,
        Nat.le_add_right, ite_true, List.take_left', List.drop_left']
    rw [hstep, ih (acc ++ [w]), List.append_assoc, List.cons_append, List.nil_append]

/-- `lzPrefixDecode` recovers `x` from `lzPrefixCode x`. -/
@[simp, grind =]
theorem lzPrefixDecode_lzPrefixCode (x : List Bool) :
    lzPrefixDecode (lzPrefixCode x) = some x := by
  rw [lzPrefixDecode_def, lzPrefixCode_def, selfDelim_append, unpairStrings_pairStrings]
  simp only [Option.bind_some, ofBits_bits]
  have hlen : (lzParse x).length = lzComplexity x := (lzComplexity_def x).symm
  have hiter := lzDecodeStep_iterate_flatMap (lzParse x) [] []
  rw [hlen, List.append_nil, List.nil_append] at hiter
  rw [hiter]
  simp [lzParse_flatten]

private lemma lzDecodeStep_iterate_prefix_inj :
    ∀ (k : ℕ) {acc₁ acc₂ ws₁ ws₂ : List (List Bool)} {r₁ r₂ : List Bool},
      lzDecodeStep^[k] (some (acc₁, r₁)) = some (ws₁, []) →
      lzDecodeStep^[k] (some (acc₂, r₂)) = some (ws₂, []) →
      r₁ <+: r₂ →
      r₁ = r₂
  | 0, _, _, _, _, r₁, r₂, h₁, h₂, _ => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  | k + 1, acc₁, acc₂, ws₁, ws₂, r₁, r₂, h₁, h₂, hpref => by
    rw [Function.iterate_succ_apply] at h₁ h₂
    cases hs₁ : lzDecodeStep (some (acc₁, r₁)) with
    | none => rw [hs₁, lzDecodeStep_iterate_none] at h₁; cases h₁
    | some st₁ =>
      cases hs₂ : lzDecodeStep (some (acc₂, r₂)) with
      | none => rw [hs₂, lzDecodeStep_iterate_none] at h₂; cases h₂
      | some st₂ =>
        obtain ⟨lb₁, b₁, rfl, hle₁, rfl⟩ := lzDecodeStep_some_eq_some_iff.mp hs₁
        obtain ⟨lb₂, b₂, rfl, hle₂, rfl⟩ := lzDecodeStep_some_eq_some_iff.mp hs₂
        rw [hs₁] at h₁
        rw [hs₂] at h₂
        obtain ⟨hlb, hapref⟩ := eq_of_selfDelim_append_prefix hpref
        subst hlb
        rcases hapref with ⟨t, ht⟩
        have htake : b₁.take (ofBits lb₁) = b₂.take (ofBits lb₁) := by
          rw [← ht, List.take_append_of_le_length hle₁]
        have hdrop_pref : b₁.drop (ofBits lb₁) <+: b₂.drop (ofBits lb₁) := by
          refine ⟨t, ?_⟩
          have hcat1 := congrArg (· ++ t) (List.take_append_drop (ofBits lb₁) b₁)
          rw [List.append_assoc, ht] at hcat1
          have hcat2 := List.take_append_drop (ofBits lb₁) b₂
          rw [← htake] at hcat2
          exact List.append_cancel_left (hcat1.trans hcat2.symm)
        have hdrop_eq := lzDecodeStep_iterate_prefix_inj k h₁ h₂ hdrop_pref
        have hb_eq : b₁ = b₂ := by
          rw [← List.take_append_drop (ofBits lb₁) b₁, ← List.take_append_drop (ofBits lb₁) b₂,
            htake, hdrop_eq]
        rw [hb_eq]

private lemma lzPrefixDecode_eq_some_decomp {p z : List Bool} (hz : lzPrefixDecode p = some z) :
    ∃ (hdr body : List Bool) (ws : List (List Bool)),
      p = selfDelim hdr ++ body ∧
      lzDecodeStep^[ofBits hdr] (some ([], body)) = some (ws, []) := by
  rw [lzPrefixDecode_def] at hz
  cases hu : unpairStrings p with
  | none => rw [hu] at hz; cases hz
  | some kb =>
    rw [hu, Option.bind_some] at hz
    cases hit : lzDecodeStep^[ofBits kb.1] (some ([], kb.2)) with
    | none => rw [hit] at hz; cases hz
    | some wr =>
      rw [hit, Option.bind_some] at hz
      split_ifs at hz with hempty
      refine ⟨kb.1, kb.2, wr.1, ?_, ?_⟩
      · rw [selfDelim_append]
        exact unpairStrings_eq_some_iff.mp hu
      · rw [List.isEmpty_iff] at hempty
        exact hit.trans (congrArg some (Prod.ext rfl hempty))

/-- Partial binary machine wrapping `lzPrefixDecode`. -/
def lzPrefixMachine : List Bool → List Bool →. List Bool :=
  fun p _ ↦ Part.ofOption (lzPrefixDecode p)

/-- Definitional unfolding of `lzPrefixMachine`. -/
lemma lzPrefixMachine_def (p y : List Bool) :
    lzPrefixMachine p y = Part.ofOption (lzPrefixDecode p) := by rfl

/-- Evaluation characterization of `lzPrefixMachine`. -/
@[simp, grind =]
lemma mem_lzPrefixMachine_iff {p y x : List Bool} :
    x ∈ lzPrefixMachine p y ↔ lzPrefixDecode p = some x := by
  rw [lzPrefixMachine_def, Part.mem_ofOption, Option.mem_def]

/-- The computable parser `lzPrefixMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_lzPrefixMachine :
    IsPrefixFreeMachine lzPrefixMachine := by
  rw [isPrefixFreeMachine_iff]
  refine ⟨?_, fun _ p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  · have hm : lzPrefixMachine = fun p _ ↦ Part.ofOption (lzPrefixDecode p) := by
      funext p y; exact lzPrefixMachine_def p y
    rw [hm]
    exact (primrec_lzPrefixDecode.to_comp.comp Computable.fst).ofOption
  · simp only [Set.mem_ofPred_eq, lzPrefixMachine_def, Part.ofOption_dom,
      Option.isSome_iff_exists] at hp₁ hp₂
    rcases hp₁ with ⟨z₁, hz₁⟩
    rcases hp₂ with ⟨z₂, hz₂⟩
    obtain ⟨hdr₁, b₁, ws₁, rfl, hit₁⟩ := lzPrefixDecode_eq_some_decomp hz₁
    obtain ⟨hdr₂, b₂, ws₂, rfl, hit₂⟩ := lzPrefixDecode_eq_some_decomp hz₂
    obtain ⟨hhdr, hbpref⟩ := eq_of_selfDelim_append_prefix hpref
    subst hhdr
    rw [lzDecodeStep_iterate_prefix_inj _ hit₁ hit₂ hbpref]

/-- `lzPrefixCode` is injective on binary words. -/
theorem lzPrefixCode_injective : Function.Injective lzPrefixCode := by
  intro x y hxy
  have hdec := congrArg lzPrefixDecode hxy
  simpa using hdec

/-- The range of `lzPrefixCode` is prefix-free. -/
theorem isPrefixFree_range_lzPrefixCode :
    IsPrefixFree (Set.range lzPrefixCode) := by
  refine (isPrefixFree_decoderDomain isPrefixFreeMachine_lzPrefixMachine []).anti ?_
  rintro u ⟨x, rfl⟩
  rw [mem_decoderDomain_iff]
  exact (mem_lzPrefixMachine_iff.mpr (lzPrefixDecode_lzPrefixCode x)).fst

/-- Exact upper bound on `(lzPrefixCode x).length` in terms of `x.length` and
`PaperLib.InformationTheory.lzComplexity x`. -/
theorem length_lzPrefixCode_le (x : List Bool) :
    (lzPrefixCode x).length ≤
      x.length + (2 * Nat.log2 x.length + 3) * lzComplexity x +
        2 * Nat.log2 (lzComplexity x) + 3 := by
  rw [lzPrefixCode_def, List.length_append, length_selfDelim, List.length_flatMap]
  have hhdr : (lzComplexity x).bits.length ≤ Nat.log2 (lzComplexity x) + 1 :=
    length_bits_le_log2_add_one _
  have hflat : ∀ L : List (List Bool),
      (∀ w ∈ L, w.length ≤ x.length) →
        (L.map (fun w ↦ (selfDelim w.length.bits ++ w).length)).sum ≤
          L.flatten.length + (2 * Nat.log2 x.length + 3) * L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_cons]
      have hhead : (selfDelim w.length.bits ++ w).length =
          2 * w.length.bits.length + 1 + w.length := by
        rw [List.length_append, length_selfDelim]
      have hfl : (w ++ ws.flatten).length = w.length + ws.flatten.length := List.length_append
      rw [hhead, hfl]
      have hw_len : w.length ≤ x.length := hL w List.mem_cons_self
      have hlog : Nat.log2 w.length ≤ Nat.log2 x.length := by
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right hw_len
      have hbits : w.length.bits.length ≤ Nat.log2 w.length + 1 :=
        length_bits_le_log2_add_one w.length
      have hih := ih fun v hv ↦ hL v (List.mem_cons_of_mem w hv)
      have hmul : (2 * Nat.log2 x.length + 3) * (ws.length + 1) =
          (2 * Nat.log2 x.length + 3) * ws.length + (2 * Nat.log2 x.length + 3) := by ring
      omega
  have hmem : ∀ w ∈ lzParse x, w.length ≤ x.length := fun w hw ↦ by
    have hlen : w.length ≤ (lzParse x).flatten.length := by
      rw [List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem hw)
    simpa [lzParse_flatten x] using hlen
  have hbody := hflat (lzParse x) hmem
  rw [lzParse_flatten x, ← lzComplexity_def x] at hbody
  omega

/-- Lempel--Ziv prefix-complexity upper bound: `prefixComplexity x` is bounded above by the
LZ76 code length with logarithmic overhead per phrase. -/
theorem prefixComplexity_le_lzComplexity_log_overhead :
    ∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤
        x.length + (2 * Nat.log2 x.length + 3) * lzComplexity x +
          2 * Nat.log2 (lzComplexity x) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine isPrefixFreeMachine_lzPrefixMachine
  refine ⟨c + 3, fun x ↦ ?_⟩
  have hmem : x ∈ lzPrefixMachine (lzPrefixCode x) [] :=
    mem_lzPrefixMachine_iff.mpr (lzPrefixDecode_lzPrefixCode x)
  have hle := hc (lzPrefixCode x) x hmem
  have hlen := length_lzPrefixCode_le x
  omega

private lemma shannon_entropy_optimality_aux {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    (∀ code : Fin m → List Bool,
      Function.Injective code → IsPrefixFree (Set.range code) →
        ∑ i, p i * (-Real.logb 2 (p i)) ≤ ∑ i, p i * ((code i).length : ℝ)) ∧
    ∃ code : Fin m → List Bool,
      Function.Injective code ∧ IsPrefixFree (Set.range code) ∧
        (∀ i : Fin m, ((code i).length : ℝ) < -Real.logb 2 (p i) + 1) ∧
        ∑ i, p i * ((code i).length : ℝ) < ∑ i, p i * (-Real.logb 2 (p i)) + 1 := by
  let q : PMF (Fin m) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp_pos i).le), hp_sum, ENNReal.ofReal_one])
  have hq_pos : ∀ i : Fin m, q i ≠ 0 := fun i ↦ by
    dsimp only [q]
    rw [PMF.ofFintype_apply]
    exact (ENNReal.ofReal_pos.mpr (hp_pos i)).ne'
  have hq_toReal : ∀ i : Fin m, (q i).toReal = p i := fun i ↦ by
    dsimp only [q]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp_pos i).le]
  have hEnt : pmfEntropyBase (Fintype.card Bool) q =
      ∑ i : Fin m, p i * (-Real.logb 2 (p i)) := by
    rw [pmfEntropyBase_def, Fintype.card_bool, Nat.cast_ofNat, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq_toReal i, Real.negMulLog_def, Real.logb]
    ring
  have hExp : ∀ c : Fin m → List Bool,
      expectedCodeLength q (fun i ↦ (c i).length) =
        ∑ i : Fin m, p i * ((c i).length : ℝ) := fun c ↦ by
    rw [expectedCodeLength_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq_toReal i]
  have hcard : 2 ≤ Fintype.card Bool := by rw [Fintype.card_bool]
  constructor
  · intro code hinj hpf
    have hcode : IsPrefixFreeCode code := isPrefixFreeCode_iff.mpr ⟨hinj, hpf⟩
    have hle := hcode.pmfEntropyBase_le_expectedCodeLength hcard q
    rwa [hEnt, hExp code] at hle
  · obtain ⟨code, hc, hlen, _, hlt⟩ :=
      exists_isPrefixFreeCode_shannon_bounds (A := Bool) hcard hq_pos
    refine ⟨code, hc.injective, hc.isPrefixFree_range, fun i ↦ ?_, ?_⟩
    · rw [hlen i, shannonCodeLength_of_ne_zero (Fintype.card Bool) (hq_pos i),
        Fintype.card_bool, Nat.cast_ofNat, hq_toReal i]
      have hlog : -Real.log (p i) / Real.log 2 = -Real.logb 2 (p i) := by
        rw [Real.logb, neg_div]
      rw [hlog]
      have hp_le_one : p i ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ (hp_pos j).le) (Finset.mem_univ i)).trans hp_sum.le
      have hlog_nonpos : Real.logb 2 (p i) ≤ 0 :=
        (Real.logb_nonpos_iff one_lt_two (hp_pos i)).mpr hp_le_one
      exact Nat.ceil_lt_add_one (neg_nonneg.mpr hlog_nonpos)
    · rwa [hExp code, hEnt] at hlt

/-- Unified bundle of infinite Kraft bounds for prefix-free machines, constructive finite Kraft
code allocation, computable Kraft--Chaitin machines, Shannon--Fano optimal prefix codes, Shannon
entropy source-coding optimality, Lempel--Ziv prefix coding, and Levin coding optimality. -/
theorem prefixFreeDomain_kraftSum_leOne_optimalCode :
    (∀ {D : List Bool → List Bool →. List Bool} (y : List Bool),
      IsPrefixFreeMachine D →
        (∑' p : decoderDomain D y, (2 : ℝ≥0∞)⁻¹ ^ p.1.length) ≤ 1 ∧
        Summable (fun p : decoderDomain D y ↦ (2 : ℝ)⁻¹ ^ p.1.length) ∧
        (∑' p : decoderDomain D y, (2 : ℝ)⁻¹ ^ p.1.length) ≤ 1) ∧
    (∀ {m : ℕ} (ℓ : Fin m → ℕ),
      ∑ i : Fin m, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 →
        ∃ code : Fin m → List Bool,
          Function.Injective code ∧ IsPrefixFree (Set.range code) ∧
            ∀ i : Fin m, (code i).length = ℓ i) ∧
    (∀ {req : ℕ → ℕ × List Bool},
      Computable req →
        ((∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req k).1) ≤ 1 →
          ∃ (D : List Bool → List Bool →. List Bool) (π : ℕ → List Bool),
            IsPrefixFreeMachine D ∧ Computable π ∧ Function.Injective π ∧
              IsPrefixFree (Set.range π) ∧
              (∀ k : ℕ, (π k).length = (req k).1 ∧ (req k).2 ∈ D (π k) []) ∧
              ∃ c : ℕ, ∀ k : ℕ, prefixComplexity (req k).2 ≤ (req k).1 + c) ∧
        (Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (req k).1) →
          (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (req k).1) ≤ 1 →
            ∃ c : ℕ, ∀ k : ℕ, prefixComplexity (req k).2 ≤ (req k).1 + c)) ∧
    (∀ {m : ℕ} {w : Fin m → ℝ},
      (∀ i, 0 < w i) → ∑ i, w i ≤ 1 →
        ∃ code : Fin m → List Bool,
          Function.Injective code ∧ IsPrefixFree (Set.range code) ∧
            ∀ i : Fin m, (2 : ℝ)⁻¹ ^ (code i).length ≤ w i ∧
              ((code i).length : ℝ) < -Real.logb 2 (w i) + 1) ∧
    (∀ {m : ℕ} {p : Fin m → ℝ},
      (∀ i, 0 < p i) → ∑ i, p i = 1 →
        (∀ code : Fin m → List Bool,
          Function.Injective code → IsPrefixFree (Set.range code) →
            ∑ i, p i * (-Real.logb 2 (p i)) ≤ ∑ i, p i * ((code i).length : ℝ)) ∧
        ∃ code : Fin m → List Bool,
          Function.Injective code ∧ IsPrefixFree (Set.range code) ∧
            (∀ i : Fin m, ((code i).length : ℝ) < -Real.logb 2 (p i) + 1) ∧
            ∑ i, p i * ((code i).length : ℝ) < ∑ i, p i * (-Real.logb 2 (p i)) + 1) ∧
    (∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤
        x.length + (2 * Nat.log2 x.length + 3) * lzComplexity x +
          2 * Nat.log2 (lzComplexity x) + c) ∧
    (∃ C : ℕ, ∀ x : List Bool,
      |(prefixComplexity x : ℝ) +
        Real.logb 2 (univPriorProb x).toReal| ≤ C) :=
  ⟨fun y hD ↦ ⟨tsum_ennreal_two_inv_pow_decoderDomain_le_one hD y,
      summable_two_inv_pow_decoderDomain hD y,
      tsum_real_two_inv_pow_decoderDomain_le_one hD y⟩,
    fun {m} ℓ hK ↦ by
      have hK' : ∑ i : Fin m, (1 / (Fintype.card Bool : ℝ)) ^ ℓ i ≤ 1 := by
        rwa [Fintype.card_bool, Nat.cast_ofNat, one_div]
      obtain ⟨code, hc, hlen⟩ :=
        exists_isPrefixFreeCode_of_sum_le_one (X := Fin m) (A := Bool) ℓ hK'
      exact ⟨code, hc.injective, hc.isPrefixFree_range, hlen⟩,
    fun hreq ↦
      ⟨fun hK ↦ by
        obtain ⟨D, π, hD, hπ, hinj, hpf, hspec⟩ :=
          _root_.Computability.exists_isPrefixFreeMachine_of_computable_kraft hreq hK
        obtain ⟨c, hc⟩ :=
          _root_.Computability.exists_prefixComplexity_le_of_computable_kraft hreq hK
        exact ⟨D, π, hD, hπ, hinj, hpf, hspec, c, hc⟩,
      fun hsum hK ↦
        _root_.Computability.exists_prefixComplexity_le_of_computable_kraft_real hreq hsum hK⟩,
    fun hw_pos hw_sum ↦
      PaperLib.InformationTheory.exists_shannonFano_prefixCode_of_subprobability hw_pos hw_sum,
    fun hp_pos hp_sum ↦ shannon_entropy_optimality_aux hp_pos hp_sum,
    prefixComplexity_le_lzComplexity_log_overhead,
    abs_prefixComplexity_add_logb_univPriorProb_le⟩

end KraftAllocationAndOptimalCodes

section IncompressibilityDensity

/-- Binary strings of length `n` that are `c`-incompressible under plain complexity `C`. -/
noncomputable def incompressibleStrings (n c : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter (fun x ↦ n - c ≤ plainComplexity x)

/-- Definitional unfolding of `incompressibleStrings`. -/
lemma incompressibleStrings_def (n c : ℕ) :
    incompressibleStrings n c =
      (stringsOfLength n).filter
        (fun x ↦ n - c ≤ plainComplexity x) := by rfl

/-- Membership characterization for `incompressibleStrings`. -/
@[simp, grind =]
lemma mem_incompressibleStrings_iff {n c : ℕ} {x : List Bool} :
    x ∈ incompressibleStrings n c ↔ x.length = n ∧ n - c ≤ plainComplexity x := by
  rw [incompressibleStrings_def, Finset.mem_filter, mem_stringsOfLength]

/-- Binary strings of length `n` that are `c`-incompressible under prefix complexity `K`. -/
noncomputable def prefixIncompressibleStrings (n c : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter (fun x ↦ n - c ≤ prefixComplexity x)

/-- Definitional unfolding of `prefixIncompressibleStrings`. -/
lemma prefixIncompressibleStrings_def (n c : ℕ) :
    prefixIncompressibleStrings n c =
      (stringsOfLength n).filter
        (fun x ↦ n - c ≤ prefixComplexity x) := by rfl

/-- Membership characterization for `prefixIncompressibleStrings`. -/
@[simp, grind =]
lemma mem_prefixIncompressibleStrings_iff {n c : ℕ} {x : List Bool} :
    x ∈ prefixIncompressibleStrings n c ↔
      x.length = n ∧ n - c ≤ prefixComplexity x := by
  rw [prefixIncompressibleStrings_def, Finset.mem_filter, mem_stringsOfLength]

private lemma card_finset_le_natCard_of_subset {α : Type*} (S : Finset α) {T : Set α}
    (hT : T.Finite) (hST : ∀ x ∈ S, x ∈ T) : S.card ≤ Nat.card T := by
  have hfin : Finite T := hT.to_subtype
  let f : S → T := fun x ↦ ⟨x.1, hST x.1 x.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hle := Nat.card_le_card_of_injective f hinj
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle

/-- At most `2 ^ r - 1` binary strings of length `n` have plain complexity `< r`. -/
theorem card_compressibleStrings_lt_le (n r : ℕ) :
    ((stringsOfLength n).filter (fun x ↦ plainComplexity x < r)).card ≤ 2 ^ r - 1 :=
  (card_finset_le_natCard_of_subset _ (finite_plainComplexity_lt r)
    fun _ hx ↦ (Finset.mem_filter.mp hx).2).trans (card_plainComplexity_lt r)

/-- Exact integer pigeonhole lower bound
`2 ^ n - (2 ^ (n - c) - 1) ≤ (incompressibleStrings n c).card`. -/
theorem sub_card_le_card_incompressibleStrings (n c : ℕ) :
    2 ^ n - (2 ^ (n - c) - 1) ≤ (incompressibleStrings n c).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := stringsOfLength n)
    (p := fun x ↦ n - c ≤ plainComplexity x)
  rw [card_stringsOfLength] at hsum
  have hfilt :
      (stringsOfLength n).filter (fun x ↦ ¬ n - c ≤ plainComplexity x) =
        (stringsOfLength n).filter (fun x ↦ plainComplexity x < n - c) := by
    ext x
    simp only [Finset.mem_filter, not_le]
  have hnot :
      ((stringsOfLength n).filter
        (fun x ↦ ¬ n - c ≤ plainComplexity x)).card ≤ 2 ^ (n - c) - 1 := by
    rw [hfilt]
    exact card_compressibleStrings_lt_le n (n - c)
  rw [incompressibleStrings_def]
  omega

/-- Exact integer pigeonhole lower bound and saturation equality on
`prefixIncompressibleStrings`. -/
theorem sub_card_le_card_prefixIncompressibleStrings (n c : ℕ) :
    (c < n → 2 ^ n - 2 ^ (n - c - 1) ≤ (prefixIncompressibleStrings n c).card) ∧
      (¬ c < n → (prefixIncompressibleStrings n c).card = 2 ^ n) := by
  constructor
  · intro hcn
    have hsum := Finset.card_filter_add_card_filter_not (s := stringsOfLength n)
      (p := fun x ↦ n - c ≤ prefixComplexity x)
    rw [card_stringsOfLength] at hsum
    let S := (stringsOfLength n).filter (fun x ↦ ¬ n - c ≤ prefixComplexity x)
    have hle : S.card ≤ 2 ^ (n - c - 1) := by
      refine (card_finset_le_natCard_of_subset S (finite_prefixComplexity_le (n - c - 1))
        fun x hx ↦ ?_).trans (card_prefixComplexity_le (n - c - 1))
      have hxlt : prefixComplexity x < n - c := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      change prefixComplexity x ≤ n - c - 1
      omega
    rw [prefixIncompressibleStrings_def]
    dsimp only [S] at hle
    omega
  · intro hcn
    have hsub : n - c = 0 := by omega
    have hfilt : prefixIncompressibleStrings n c = stringsOfLength n := by
      ext x
      simp [mem_prefixIncompressibleStrings_iff, hsub, mem_stringsOfLength]
    rw [hfilt, card_stringsOfLength]

private lemma twoPow_mul_twoInvPow {n c : ℕ} (hcn : c ≤ n) :
    (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ c = (2 : ℝ) ^ (n - c) := by
  nth_rw 1 [← Nat.sub_add_cancel hcn]
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

private lemma twoPow_mul_one_sub_twoInvPow_lt_sub (n c : ℕ) :
    (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ c) < ((2 ^ n - (2 ^ (n - c) - 1) : ℕ) : ℝ) := by
  have hmono : 2 ^ (n - c) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n c)
  have hle_pow : 2 ^ (n - c) - 1 ≤ 2 ^ n := (Nat.sub_le _ _).trans hmono
  have h1 : 1 ≤ 2 ^ (n - c) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  by_cases hcn : c ≤ n
  · have hmul := twoPow_mul_twoInvPow hcn
    linarith
  · have hnc : n - c = 0 := by omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ c := by positivity
    rw [hnc, pow_zero]
    linarith

/-- High-density exponential lower bound on plain `c`-incompressible strings:
`2 ^ n * (1 - 2⁻¹ ^ c) < (incompressibleStrings n c).card` for all `n, c : ℕ`. -/
theorem twoPow_mul_one_sub_twoInvPow_lt_card_incompressibleStrings (n c : ℕ) :
    (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ c) < ((incompressibleStrings n c).card : ℝ) := by
  have hnat : ((2 ^ n - (2 ^ (n - c) - 1) : ℕ) : ℝ) ≤ ((incompressibleStrings n c).card : ℝ) := by
    exact_mod_cast sub_card_le_card_incompressibleStrings n c
  exact (twoPow_mul_one_sub_twoInvPow_lt_sub n c).trans_le hnat

/-- High-density exponential lower bound on prefix `c`-incompressible strings:
`2 ^ n * (1 - 2⁻¹ ^ c) < (prefixIncompressibleStrings n c).card` for all `n, c : ℕ`. -/
theorem twoPow_mul_one_sub_twoInvPow_lt_card_prefixIncompressibleStrings (n c : ℕ) :
    (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ c) < ((prefixIncompressibleStrings n c).card : ℝ) := by
  have hbound := sub_card_le_card_prefixIncompressibleStrings n c
  by_cases hcn : c < n
  · have h1 : 2 ^ (n - c - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hle := hbound.1 hcn
    have hreal : (2 : ℝ) ^ n - (2 : ℝ) ^ (n - c - 1) ≤
        ((prefixIncompressibleStrings n c).card : ℝ) := by
      have hcast : ((2 ^ n - 2 ^ (n - c - 1) : ℕ) : ℝ) ≤
          ((prefixIncompressibleStrings n c).card : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
    have hmul := twoPow_mul_twoInvPow hcn.le
    have hpow_lt : (2 : ℝ) ^ (n - c - 1) < (2 : ℝ) ^ (n - c) :=
      pow_lt_pow_right₀ one_lt_two (by omega)
    linarith
  · have heq := hbound.2 hcn
    have hreal : (2 : ℝ) ^ n ≤ ((prefixIncompressibleStrings n c).card : ℝ) := by
      exact_mod_cast heq.ge
    have hsub : (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ c) < (2 : ℝ) ^ n := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ c := by positivity
      linarith
    exact hsub.trans_le hreal

/-- Main incompressibility density theorem: for all `n, c : ℕ`, strictly more than
`2 ^ n * (1 - 2⁻¹ ^ c)` strings of length `n` are `c`-incompressible (for both plain `C` and
prefix `K`), and incompressible words of length `n` exist for both `C` and `K`. -/
theorem incompressibleStrings_highDensity_twoPowSubC (n c : ℕ) :
    (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ c) < ((incompressibleStrings n c).card : ℝ) ∧
      (∃ x : List Bool, x.length = n ∧ n ≤ plainComplexity x) ∧
      (∃ x : List Bool, x.length = n ∧ n ≤ prefixComplexity x) :=
  ⟨twoPow_mul_one_sub_twoInvPow_lt_card_incompressibleStrings n c,
    exists_length_eq_and_le_plainComplexity n,
    exists_length_eq_and_le_prefixComplexity n⟩

/-- For all `n, c : ℕ`, the set `incompressibleStrings n c` is nonempty. -/
theorem incompressibleStrings_nonempty (n c : ℕ) :
    (incompressibleStrings n c).Nonempty := by
  obtain ⟨x, hxlen, hxc⟩ := exists_length_eq_and_le_plainComplexity n
  exact ⟨x, mem_incompressibleStrings_iff.mpr ⟨hxlen, (Nat.sub_le n c).trans hxc⟩⟩

/-- For all `n, c : ℕ`, the set `prefixIncompressibleStrings n c` is nonempty. -/
theorem prefixIncompressibleStrings_nonempty (n c : ℕ) :
    (prefixIncompressibleStrings n c).Nonempty := by
  obtain ⟨x, hxlen, hxc⟩ := exists_length_eq_and_le_prefixComplexity n
  exact ⟨x, mem_prefixIncompressibleStrings_iff.mpr ⟨hxlen, (Nat.sub_le n c).trans hxc⟩⟩

end IncompressibilityDensity

section InvarianceSubadditivityAndSymmetry

/-- Symmetric mutual-information bound for prefix complexity:
`|(K(x) + K(y ∣ x)) - (K(y) + K(x ∣ y))| ≤ c₁ * (log₂ K(x) + log₂ K(y)) + c₀`. -/
theorem prefixComplexity_symmetry_mutualInfo :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |((prefixComplexity x : ℤ) + (prefixComplexityCond y x : ℤ)) -
        ((prefixComplexity y : ℤ) + (prefixComplexityCond x y : ℤ))| ≤
        (c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ)) + (c₀ : ℤ) := by
  obtain ⟨c₁, c₀, hchain⟩ := abs_prefixComplexityPair_sub_add_le_log2
  obtain ⟨cswap, hswap⟩ := prefixComplexityPair_comm_le
  refine ⟨2 * c₁, 2 * c₀ + cswap, fun x y ↦ ?_⟩
  have hxy := hchain x y
  have hyx := hchain y x
  have hs₁ : (prefixComplexityPair x y : ℤ) ≤ (prefixComplexityPair y x : ℤ) + (cswap : ℤ) := by
    exact_mod_cast hswap x y
  have hs₂ : (prefixComplexityPair y x : ℤ) ≤ (prefixComplexityPair x y : ℤ) + (cswap : ℤ) := by
    exact_mod_cast hswap y x
  have hmul :
      (↑(2 * c₁) : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
        (Nat.log2 (prefixComplexity y) : ℤ)) =
        2 * ((c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ))) := by
    push_cast
    ring
  have hcomm :
      (c₁ : ℤ) * ((Nat.log2 (prefixComplexity y) : ℤ) +
        (Nat.log2 (prefixComplexity x) : ℤ)) =
        (c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ)) := by
    ring
  rw [abs_le] at hxy hyx ⊢
  rw [hcomm] at hyx
  push_cast [hmul]
  constructor <;> linarith

/-- Bundled Li--Vitányi invariance, pairing subadditivity, logarithmic overhead, and
Levin--Kolmogorov--Chaitin symmetry of information. -/
theorem prefixComplexity_symmetrySubadditivity_logOverhead :
    (∀ {D : List Bool → List Bool →. List Bool}, IsPrefixFreeMachine D →
      ∃ c : ℕ, ∀ p x y : List Bool,
        x ∈ D p y → prefixComplexityCond x y ≤ p.length + c) ∧
    (∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity (pairStrings x y) ≤
        prefixComplexity x + prefixComplexity y + c) ∧
    (∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤ x.length + 2 * Nat.log2 x.length + c) ∧
    (∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |(prefixComplexityPair x y : ℤ) -
          ((prefixComplexity x : ℤ) + (prefixComplexityCond y x : ℤ))| ≤
        (c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ)) + (c₀ : ℤ)) ∧
    (∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |((prefixComplexity x : ℤ) + (prefixComplexityCond y x : ℤ)) -
        ((prefixComplexity y : ℤ) + (prefixComplexityCond x y : ℤ))| ≤
        (c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ)) + (c₀ : ℤ)) :=
  ⟨fun hD ↦ prefixComplexityCond_le_of_isPrefixFreeMachine hD,
    prefixComplexity_pairStrings_le,
    prefixComplexity_le_length_add_two_log,
    abs_prefixComplexityPair_sub_add_le_log2,
    prefixComplexity_symmetry_mutualInfo⟩

end InvarianceSubadditivityAndSymmetry

section SharpnessExamples

/-- Positive witness: `![[false], [true, false], [true, true]]` is an injective prefix-free
binary code attaining exact Kraft sum `1`. -/
theorem exists_fin3_valid_prefixFree_code_and_kraftSum :
    ∃ code : Fin 3 → List Bool,
      Function.Injective code ∧
        IsPrefixFree (Set.range code) ∧
        ∑ i : Fin 3, (2 : ℝ)⁻¹ ^ (code i).length = 1 := by
  let code : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  refine ⟨code, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [code] at hij ⊢
  · intro u hu v hv huv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [code] at huv ⊢
  · norm_num [code, Fin.sum_univ_three]

/-- Negative witness: `{[], [true]}` fails `IsPrefixFree` because `[]` is a strict prefix of
`[true]`. -/
theorem not_isPrefixFree_empty_cons_true :
    ¬ IsPrefixFree ({[], [true]} : Set (List Bool)) := by
  intro hpf
  have hne : ([] : List Bool) ≠ [true] := by simp
  exact hne (hpf [] (by simp) [true] (by simp) List.nil_prefix)

/-- Negative sharpness witness for Kraft's inequality: length profile `[1, 1, 1]` has Kraft sum
`3 / 2 > 1` and cannot be realized by any injective prefix-free binary code. -/
theorem not_exists_prefixFree_code_of_kraft_gt_one :
    (1 : ℝ) < ∑ i : Fin 3, (2 : ℝ)⁻¹ ^ ((fun _ : Fin 3 ↦ 1) i) ∧
      ¬ ∃ code : Fin 3 → List Bool,
        Function.Injective code ∧
          IsPrefixFree (Set.range code) ∧
          ∀ i : Fin 3, (code i).length = 1 := by
  constructor
  · norm_num [Fin.sum_univ_three]
  · rintro ⟨code, hinj, hpf, hlen⟩
    let S : Finset (List Bool) := Finset.univ.image code
    have hS : IsPrefixFree (S : Set (List Bool)) := by simpa [S] using hpf
    have hle := hS.finsetSum_one_div_card_pow_length_le_one
    have heq : ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length =
        ∑ i : Fin 3, (1 / (Fintype.card Bool : ℝ)) ^ (code i).length :=
      Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq)
    rw [heq] at hle
    simp only [Fintype.card_bool, Nat.cast_ofNat, one_div, hlen, pow_one,
      Fin.sum_univ_three] at hle
    norm_num at hle

-- Sanity checks for list Kraft allocation (`[1, 2, 2]` vs `[1, 1, 1]`) and LZ76 complexity.
example :
    (∃ alloc : List (List Bool),
        alloc.map List.length = [1, 2, 2] ∧
          alloc.Nodup ∧
          IsPrefixFree {u : List Bool | u ∈ alloc}) ∧
      ¬ (∃ alloc : List (List Bool),
        alloc.map List.length = [1, 1, 1] ∧
          alloc.Nodup ∧
          IsPrefixFree {u : List Bool | u ∈ alloc}) ∧
      lzComplexity (List.replicate 8 false) = 2 ∧
      lzComplexity (altBoolList 3) ≤ 3 := by
  refine ⟨exists_prefixFree_list_of_real_sum_le_one [1, 2, 2] (by norm_num), ?_,
    lzComplexity_replicate false (by decide), lzComplexity_altBoolList_le 3⟩
  rintro ⟨alloc, hmap, hnodup, hpf⟩
  have hlen : alloc.length = 3 := by
    simpa using congrArg List.length hmap
  let code : Fin 3 → List Bool := fun i ↦ alloc[i.1]'(by rw [hlen]; exact i.2)
  refine not_exists_prefixFree_code_of_kraft_gt_one.2 ⟨code, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((hnodup.getElem_inj_iff).mp hij)
  · refine hpf.anti ?_
    rintro u ⟨i, rfl⟩
    exact List.getElem_mem _
  · intro i
    have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) hmap
    fin_cases i <;> simpa [code, List.getElem?_eq_getElem, hlen] using hget

-- Sanity checks for incompressible word counts at `n = 3, c = 1`.
example :
    5 ≤ (incompressibleStrings 3 1).card ∧
      (4 : ℝ) < ((incompressibleStrings 3 1).card : ℝ) ∧
      (incompressibleStrings 3 1).Nonempty ∧
      6 ≤ (prefixIncompressibleStrings 3 1).card ∧
      (prefixIncompressibleStrings 3 1).Nonempty := by
  have h1 : 5 ≤ (incompressibleStrings 3 1).card := by
    simpa using sub_card_le_card_incompressibleStrings 3 1
  have h2 : (4 : ℝ) < ((incompressibleStrings 3 1).card : ℝ) := by
    have h := twoPow_mul_one_sub_twoInvPow_lt_card_incompressibleStrings 3 1
    norm_num at h
    exact_mod_cast h
  have h3 : (incompressibleStrings 3 1).Nonempty :=
    incompressibleStrings_nonempty 3 1
  have h4 : 6 ≤ (prefixIncompressibleStrings 3 1).card := by
    have h := (sub_card_le_card_prefixIncompressibleStrings 3 1).1 (by decide)
    omega
  have h5 : (prefixIncompressibleStrings 3 1).Nonempty :=
    prefixIncompressibleStrings_nonempty 3 1
  exact ⟨h1, h2, h3, h4, h5⟩

end SharpnessExamples

end Computability

end PaperLib

end
