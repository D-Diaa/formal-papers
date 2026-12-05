module

public import PaperLib.Computability.Complexity.BinaryArithmetic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.MaxKCover.Encoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.DynamicProgramming

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary Instance Decoding, Rank Computation, and DP Cell Combinators

Reusable polynomial-time (`Computability.ComputableInPolyTime`) decoding and fixed-width
bit-vector combinators for delimiter-separated `Computability.encodeBinaryNatList` bitstrings
and `Optimization.ExtremalKnapsackInstance` inputs.

## Main declarations

- **Delimiter-separated token decoding & bounded unary conversion**: `Optimization.sepCount`,
  `Optimization.sepCount_def`, `Optimization.tokStart`, `Optimization.tokStart_def`,
  `Optimization.tokLen`, `Optimization.tokLen_def`, `Optimization.decodeTok`,
  `Optimization.decodeTok_def`, `Optimization.decodeTok_encodeBinaryNatList`,
  `Optimization.computableInPolyTime_decodeTok`, `Optimization.binToUnaryBounded`,
  `Optimization.binToUnaryBounded_def`, `Optimization.binToUnaryBounded_eq`,
  `Optimization.computableInPolyTime_binToUnaryBounded`, `Optimization.uniqueWitnessUnary`,
  `Optimization.uniqueWitnessUnary_def`, `Optimization.uniqueWitnessUnary_eq`.
- **Bit-level helpers**: `Optimization.list_eq_of_binVal_eq`,
  `Optimization.padBitsRight_eq_of_binVal_eq`, `Optimization.getD_padBitsRight`,
  `Optimization.iterUnary_param_eq`.
- **Generic stable-rank & subset-sum bit combinators**: `Optimization.rankBits`,
  `Optimization.rankBits_def`, `Optimization.rankBits_eq_stableRank_of`,
  `Optimization.computableInPolyTime_rankBits`, `Optimization.candSumBits`,
  `Optimization.candSumBits_def`, `Optimization.binVal_candSumBits_of`,
  `Optimization.computableInPolyTime_candSumBits`.
- **Extremal knapsack instance decoding**: `Optimization.finsetToNat`,
  `Optimization.finsetToNat_def`, `Optimization.finsetToNat_eq_decode_of_mask`,
  `Optimization.decodeTok_encPack`, `Optimization.binToUnaryBounded_n_encPack`,
  `Optimization.subset_sum_lt_pow_Wb`, `Optimization.rankBits_eq_stableRank`,
  `Optimization.binVal_candSumBits`, `Optimization.computableInPolyTime_n`,
  `Optimization.computableInPolyTime_rankBits_gen`,
  `Optimization.computableInPolyTime_candSumBits_gen`, `Optimization.uniqueWitness_rankBits`.
- **Fixed-width DP cell encodings**: `Optimization.encDPCell`, `Optimization.encDPCell_def`,
  `Optimization.betterCellBits`, `Optimization.betterCellBits_def`,
  `Optimization.combineCellBits`, `Optimization.combineCellBits_def`,
  `Optimization.encDPCell_length`, `Optimization.readSlice_encDPCell_val`,
  `Optimization.readSlice_encDPCell_sol`, `Optimization.combineCellBits_encDPCell`,
  `Optimization.betterCellBits_encDPCell`, `Optimization.length_betterCellBits_le`,
  `Optimization.length_combineCellBits_le`, `Optimization.computableInPolyTime_betterCellBits`,
  `Optimization.computableInPolyTime_combineCellBits`.
-/

public section

namespace Optimization

open Computability PaperLib.Computability.Complexity.MaxKCover

section PolyTimeHelpers
private abbrev idB : List Bool → List Bool := id
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pbinAdd {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ppad {w : α → ℕ} {f : α → List Bool} (hw : ComputableInPolyTime ea unaryUnit w)
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ padBitsRight (w x) (f x)) :=
  (hw.prodMk hf).comp computableInPolyTime_padBitsRight

private lemma pread {f : α → List Bool} {s l : α → ℕ} (hf : ComputableInPolyTime ea idB f)
    (hs : ComputableInPolyTime ea unaryUnit s) (hl : ComputableInPolyTime ea unaryUnit l) :
    ComputableInPolyTime ea idB (fun x ↦ readSlice (f x) (s x) (l x)) :=
  ((hf.prodMk hs).prodMk hl).comp computableInPolyTime_readSlice

private lemma prepF [Finite αΓ] {w : α → ℕ} (hw : ComputableInPolyTime ea unaryUnit w) :
    ComputableInPolyTime ea idB (fun x ↦ List.replicate (w x) false) :=
  (hw.prodMk (pconst false)).comp computableInPolyTime_list_replicate
end PolyTimeHelpers

/-! ### Section 1: Delimiter-Separated Token Decoding and Bit Helpers -/

section TokenDecoding

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append]; simp

/-- Number of delimiter pair markers (`false` at even bit positions `2 * q`) before pair `p`. -/
def sepCount (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Definitional unfolding lemma for `Optimization.sepCount`. -/
lemma sepCount_def (L : List Bool) (p : ℕ) :
    sepCount L p = ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length := by
  unfold sepCount; rfl

/-- Zero-prefix evaluation of `Optimization.sepCount`. -/
@[simp] lemma sepCount_zero (L : List Bool) : sepCount L 0 = 0 := by
  simp [sepCount_def]

/-- Starting pair index of token `idx` in a delimiter-encoded list `L`. -/
def tokStart (L : List Bool) (idx : ℕ) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦ decide (sepCount L p < idx)).length

/-- Definitional unfolding lemma for `Optimization.tokStart`. -/
lemma tokStart_def (L : List Bool) (idx : ℕ) :
    tokStart L idx =
      ((List.range (L.length / 2)).filter fun p ↦ decide (sepCount L p < idx)).length := by
  unfold tokStart; rfl

/-- Zero-index starting pair of `Optimization.tokStart`. -/
@[simp] lemma tokStart_zero (L : List Bool) : tokStart L 0 = 0 := by
  simp [tokStart_def]

/-- Bit length of token `idx` in a delimiter-encoded list `L`. -/
def tokLen (L : List Bool) (idx : ℕ) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦
    decide (sepCount L p = idx) && L.getD (2 * p) false).length

/-- Definitional unfolding lemma for `Optimization.tokLen`. -/
lemma tokLen_def (L : List Bool) (idx : ℕ) :
    tokLen L idx = ((List.range (L.length / 2)).filter fun p ↦
      decide (sepCount L p = idx) && L.getD (2 * p) false).length := by
  unfold tokLen; rfl

/-- Extracts the `idx`-th binary token from a delimiter-encoded bitstring `L`. -/
def decodeTok (L : List Bool) (idx : ℕ) : List Bool :=
  (List.range (tokLen L idx)).map fun r ↦ L.getD (2 * (tokStart L idx + r) + 1) false

/-- Definitional unfolding lemma for `Optimization.decodeTok`. -/
lemma decodeTok_def (L : List Bool) (idx : ℕ) :
    decodeTok L idx = (List.range (tokLen L idx)).map fun r ↦
      L.getD (2 * (tokStart L idx + r) + 1) false := by
  unfold decodeTok; rfl

private lemma encBits_props (bs : List Bool) :
    let E := bs.flatMap fun b ↦ [true, b]
    E.length = 2 * bs.length ∧ ∀ q < bs.length,
      E.getD (2 * q) false = true ∧ E.getD (2 * q + 1) false = bs.getD q false := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    refine ⟨by omega, fun q hq ↦ ?_⟩
    cases q with
    | zero => simp
    | succ q =>
      simpa [show 2 * (q + 1) = 2 * q + 2 by omega, show 2 * (q + 1) + 1 = 2 * q + 1 + 2 by omega,
        List.getD_cons_succ] using ih.2 q (by omega)

/-- `decodeTok` recovers `encodeBinaryNat ds[idx]` from `encodeBinaryNatList ds`. -/
theorem decodeTok_encodeBinaryNatList (ds : List ℕ) (idx : ℕ) (hidx : idx < ds.length) :
    decodeTok (encodeBinaryNatList ds) idx = encodeBinaryNat (ds[idx]) := by
  induction ds generalizing idx with
  | nil => simp at hidx
  | cons d ds ih =>
    let bs := encodeBinaryNat d; let m := bs.length
    let E := bs.flatMap fun b ↦ [true, b]; let L' := encodeBinaryNatList ds
    let L := encodeBinaryNatList (d :: ds)
    have hE := encBits_props bs; have hEm : E.length = 2 * m := hE.1
    have hL : L = (E ++ [false, false]) ++ L' := by
      dsimp only [L]; rw [encodeBinaryNatList_cons, List.append_assoc]
    have hlen : L.length / 2 = (m + 1) + L'.length / 2 := by
      rw [hL, List.length_append, List.length_append, hEm]; simp; omega
    have hget0 : ∀ q < m,
        L.getD (2 * q) false = true ∧ L.getD (2 * q + 1) false = bs.getD q false :=
      fun q hq ↦ by
        rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hEm]; omega),
          List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hEm]; omega), List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
        exact hE.2 q hq
    have hgetM : L.getD (2 * m) false = false := by
      rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hEm]),
        List.getElem?_append_right (by omega), hEm, Nat.sub_self]; rfl
    have hgetR : ∀ q, L.getD (2 * (m + 1 + q)) false = L'.getD (2 * q) false ∧
        L.getD (2 * (m + 1 + q) + 1) false = L'.getD (2 * q + 1) false := fun q ↦ by
      have hlenE : (E ++ [false, false]).length = 2 * m + 2 := by simp [hEm]
      exact ⟨by
          rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenE]; omega),
            hlenE, show 2 * (m + 1 + q) - (2 * m + 2) = 2 * q by omega]; rfl,
        by
          rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenE]; omega),
            hlenE, show 2 * (m + 1 + q) + 1 - (2 * m + 2) = 2 * q + 1 by omega]; rfl⟩
    have hsep0 : ∀ p ≤ m, sepCount L p = 0 := fun p hp ↦ by
      rw [sepCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      rw [(hget0 q (by have := List.mem_range.mp hq; omega)).1]; exact Bool.false_ne_true
    have hsepR : ∀ q, sepCount L (m + 1 + q) = 1 + sepCount L' q := fun q ↦ by
      rw [sepCount, list_range_add (m + 1), List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append,
        show ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 from
          hsep0 m le_rfl,
        zero_add, List.filter_cons, List.filter_nil, hgetM]
      simp only [Bool.not_false, ↓reduceIte, List.length_singleton, sepCount, List.filter_map,
        List.length_map]
      congr 2; exact List.filter_congr fun r _ ↦ congrArg (!·) (hgetR r).1
    change decodeTok L idx = encodeBinaryNat (d :: ds)[idx]
    cases idx with
    | zero =>
      have hs0 : tokStart L 0 = 0 := by simp
      have hl0 : tokLen L 0 = m := by
        rw [tokLen, hlen, list_range_add (m + 1), List.range_succ, List.filter_append,
          List.filter_append, List.length_append, List.length_append, List.filter_cons,
          List.filter_nil, hgetM]
        have h1 : ((List.range m).filter fun p ↦
            decide (sepCount L p = 0) && L.getD (2 * p) false) = List.range m :=
          List.filter_eq_self.mpr fun p hp ↦ by
            rw [hsep0 p (by have := List.mem_range.mp hp; omega),
              (hget0 p (List.mem_range.mp hp)).1]; rfl
        have h2 : (((List.range (L'.length / 2)).map (m + 1 + ·)).filter fun p ↦
            decide (sepCount L p = 0) && L.getD (2 * p) false).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          rintro _ hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rw [hsepR q]; simp
        rw [h1, h2, List.length_range]; simp
      refine List.ext_getElem
        (by rw [decodeTok, List.length_map, List.length_range, hl0]; rfl) fun r hr _ ↦ ?_
      have hrm : r < m := by
        rw [decodeTok, List.length_map, List.length_range, hl0] at hr; exact hr
      simp only [decodeTok, hl0, hs0, List.getElem_map, List.getElem_range, zero_add]
      rw [(hget0 r hrm).2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrm,
        Option.getD_some]; rfl
    | succ idx' =>
      have hs1 : tokStart L (idx' + 1) = (m + 1) + tokStart L' idx' := by
        rw [tokStart, hlen, list_range_add (m + 1), List.filter_append, List.length_append]
        have h1 : ((List.range (m + 1)).filter fun p ↦ decide (sepCount L p < idx' + 1)) =
            List.range (m + 1) := List.filter_eq_self.mpr fun p hp ↦ by
          rw [hsep0 p (by have := List.mem_range.mp hp; omega)]
          exact decide_eq_true (Nat.succ_pos _)
        rw [h1, List.length_range, tokStart, List.filter_map, List.length_map]; congr 2
        exact List.filter_congr fun q _ ↦ by
          dsimp only [Function.comp_def]; rw [hsepR q, add_comm 1]; simp
      have hl1 : tokLen L (idx' + 1) = tokLen L' idx' := by
        rw [tokLen, hlen, list_range_add (m + 1), List.filter_append, List.length_append]
        have h1 : ((List.range (m + 1)).filter fun p ↦
            decide (sepCount L p = idx' + 1) && L.getD (2 * p) false).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp; rw [hsep0 p (by have := List.mem_range.mp hp; omega)]; simp
        rw [h1, zero_add, tokLen, List.filter_map, List.length_map]; congr 1
        exact List.filter_congr fun q _ ↦ by
          dsimp only [Function.comp_def]; rw [hsepR q, (hgetR q).1, add_comm 1]; simp
      have heq : decodeTok L (idx' + 1) = decodeTok L' idx' := by
        refine List.ext_getElem (by simp [decodeTok, hl1]) fun r hr _ ↦ ?_
        simp only [decodeTok, hl1, hs1, List.getElem_map, List.getElem_range]
        rw [show m + 1 + tokStart L' idx' + r = m + 1 + (tokStart L' idx' + r) by omega,
          (hgetR _).2]
      rw [heq]; exact ih idx' (by simpa using hidx)

/-- `decodeTok` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decodeTok :
    ComputableInPolyTime (encodeProdList id unaryUnit) id (fun p ↦ decodeTok p.1 p.2) := by
  let e1 := encodeProdList idB unaryUnit; let e2 := encodeProdList e1 unaryUnit
  have hB : ComputableInPolyTime e1 unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length idB)) (pconst 2)
  have hL2 : ComputableInPolyTime e2 idB (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hsep : ComputableInPolyTime e2 unaryUnit (fun q ↦ sepCount q.1.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp hL2) (pmul (pconst 2) psnd)).not
  have hstart : ComputableInPolyTime e1 unaryUnit (fun p ↦ tokStart p.1 p.2) :=
    hB.count_lt (plt hsep (pfst.comp psnd))
  have hlen : ComputableInPolyTime e1 unaryUnit (fun p ↦ tokLen p.1 p.2) :=
    hB.count_lt ((peq hsep (pfst.comp psnd)).and (pgetD hL2 (pmul (pconst 2) psnd)))
  exact hlen.build_bool_list (pgetD (pfst.comp pfst)
    (padd (pmul (pconst 2) (padd (pfst.comp hstart) psnd)) (pconst 1)))

/-- Bounded binary-to-unary conversion returning `min (binVal bs) B` via counting `j < B` with
`j + 1 ≤ binVal bs`. -/
def binToUnaryBounded (bs : List Bool) (B : ℕ) : ℕ :=
  ((List.range B).filter fun j ↦ binLe (binOfUnary (j + 1)) bs).length

/-- Definitional unfolding lemma for `Optimization.binToUnaryBounded`. -/
lemma binToUnaryBounded_def (bs : List Bool) (B : ℕ) :
    binToUnaryBounded bs B =
      ((List.range B).filter fun j ↦ binLe (binOfUnary (j + 1)) bs).length := by
  unfold binToUnaryBounded; rfl

/-- Zero-bound evaluation of `Optimization.binToUnaryBounded`. -/
@[simp] lemma binToUnaryBounded_zero (bs : List Bool) : binToUnaryBounded bs 0 = 0 := by
  simp [binToUnaryBounded_def]

/-- When `binVal bs ≤ B`, `binToUnaryBounded bs B` equals `binVal bs`. -/
theorem binToUnaryBounded_eq (bs : List Bool) (B : ℕ) (h : binVal bs ≤ B) :
    binToUnaryBounded bs B = binVal bs := by
  induction B with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ B ih =>
    rw [binToUnaryBounded, List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil, binLe_eq_decide, binVal_binOfUnary]
    by_cases hB : B + 1 ≤ binVal bs
    · have hall : ((List.range B).filter fun j ↦ binLe (binOfUnary (j + 1)) bs) = List.range B :=
        List.filter_eq_self.mpr fun j hj ↦ by
          rw [binLe_eq_decide, binVal_binOfUnary]; simp [show j + 1 ≤ binVal bs by
            have := List.mem_range.mp hj; omega]
      rw [decide_eq_true hB, hall]; simp; omega
    · rw [decide_eq_false hB]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      have hsub : ((List.range B).filter fun j ↦ binLe (binOfUnary (j + 1)) bs).length =
          binToUnaryBounded bs B := rfl
      rw [hsub]; exact ih (by omega)

/-- `binToUnaryBounded` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binToUnaryBounded :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit
      (fun p ↦ binToUnaryBounded p.1 p.2) :=
  psnd.count_lt (pbinLe ((padd psnd (pconst 1)).comp computableInPolyTime_binOfUnary)
    (pfst.comp pfst))

/-- Recovers the unique index `j < n` satisfying `P j = true` via prefix existential search. -/
def uniqueWitnessUnary (n : ℕ) (P : ℕ → Bool) : ℕ :=
  n - ((List.range n).filter fun i ↦ (List.range (i + 1)).any P).length

/-- Definitional unfolding lemma for `Optimization.uniqueWitnessUnary`. -/
lemma uniqueWitnessUnary_def (n : ℕ) (P : ℕ → Bool) :
    uniqueWitnessUnary n P =
      n - ((List.range n).filter fun i ↦ (List.range (i + 1)).any P).length := by
  unfold uniqueWitnessUnary; rfl

/-- When `P j ↔ j = j₀` on `j < n` and `j₀ < n`, `uniqueWitnessUnary n P` returns `j₀`. -/
theorem uniqueWitnessUnary_eq {n j₀ : ℕ} (hj₀ : j₀ < n) (P : ℕ → Bool)
    (hP : ∀ j < n, P j = decide (j = j₀)) : uniqueWitnessUnary n P = j₀ := by
  have hany : ∀ i < n, (List.range (i + 1)).any P = decide (j₀ ≤ i) := fun i hi ↦ by
    by_cases hji : j₀ ≤ i
    · rw [decide_eq_true hji, List.any_eq_true]
      exact ⟨j₀, List.mem_range.mpr (by omega), by rw [hP j₀ hj₀]; simp⟩
    · rw [decide_eq_false hji, List.any_eq_false]
      intro j hj; rw [hP j (by have := List.mem_range.mp hj; omega)]; simp
      have := List.mem_range.mp hj; omega
  have hcnt : ((List.range n).filter fun i ↦ (List.range (i + 1)).any P).length = n - j₀ := by
    rw [List.filter_congr fun i hi ↦ hany i (List.mem_range.mp hi)]
    have haux : ∀ m, j₀ ≤ m →
        ((List.range m).filter fun i ↦ decide (j₀ ≤ i)).length = m - j₀ := by
      intro m; induction m with
      | zero => intro h; simp [Nat.eq_zero_of_le_zero h]
      | succ m ih =>
        intro hm; rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil]
        rcases eq_or_lt_of_le hm with hjm | hlt
        · have h0 : ((List.range m).filter fun i ↦ decide (j₀ ≤ i)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro i hi; simp; have := List.mem_range.mp hi; omega
          rw [h0, hjm]; simp
        · rw [decide_eq_true (by omega : j₀ ≤ m), ih (by omega)]; simp; omega
    exact haux n (le_of_lt hj₀)
  simp [uniqueWitnessUnary, hcnt]; omega

/-- Two equal-length bit lists with equal `binVal` are equal. -/
lemma list_eq_of_binVal_eq {bs₁ bs₂ : List Bool} (hl : bs₁.length = bs₂.length)
    (hv : binVal bs₁ = binVal bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons a as ih =>
    cases bs₂ with
    | nil => simp at hl
    | cons b bs =>
      simp only [binVal_cons] at hv
      have hab : a = b := by cases a <;> cases b <;> simp at hv ⊢ <;> omega
      subst hab; rw [ih (by simpa using hl) (by omega)]

/-- Right-padding two bit lists of `binVal < 2 ^ W` with equal `binVal` yields equal lists. -/
lemma padBitsRight_eq_of_binVal_eq {W : ℕ} {a b : List Bool}
    (ha : binVal a < 2 ^ W) (hb : binVal b < 2 ^ W) (heq : binVal a = binVal b) :
    padBitsRight W a = padBitsRight W b :=
  list_eq_of_binVal_eq (by simp) (by rw [binVal_padBitsRight ha, binVal_padBitsRight hb, heq])

/-- Bit-level indexing lemma for `Computability.padBitsRight`. -/
lemma getD_padBitsRight (W : ℕ) (bs : List Bool) (i : ℕ) :
    (padBitsRight W bs).getD i false = if i < W then bs.getD i false else false := by
  rw [padBitsRight_def, List.getD_eq_getElem?_getD]
  by_cases hi : i < W
  · rw [ite_eq_left hi]
    by_cases hbl : i < bs.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi,
        ← List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      split_ifs <;> rfl
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Specialization of parameterized `Computability.iterUnary` to a fixed parameter `a`. -/
lemma iterUnary_param_eq {α : Type} (step : α → ℕ → List Bool → List Bool)
    (init : α → List Bool) (a : α) :
    ∀ k, iterUnary (fun p : (α × ℕ) × List Bool ↦ step p.1.1 p.1.2 p.2) init a k =
      iterUnary (fun p : (Unit × ℕ) × List Bool ↦ step a p.1.2 p.2) (fun _ ↦ init a) () k := by
  intro k; induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ]; dsimp only; rw [ih]

end TokenDecoding

/-! ### Section 2: Generic Stable-Rank and Masked Subset-Sum Combinators -/

section RankAndCandSum

/-- Bit-level stable rank of token `offset + i` among tokens `offset, ..., offset + n - 1`
in `L`. -/
def rankBits (L : List Bool) (n offset i : ℕ) : ℕ :=
  ((List.range n).filter fun j ↦
    !(binLe (decodeTok L (offset + i)) (decodeTok L (offset + j))) ||
      (binLe (decodeTok L (offset + j)) (decodeTok L (offset + i)) && decide (j < i))).length

/-- Definitional unfolding lemma for `Optimization.rankBits`. -/
lemma rankBits_def (L : List Bool) (n offset i : ℕ) :
    rankBits L n offset i = ((List.range n).filter fun j ↦
      !(binLe (decodeTok L (offset + i)) (decodeTok L (offset + j))) ||
        (binLe (decodeTok L (offset + j)) (decodeTok L (offset + i)) &&
          decide (j < i))).length := by
  unfold rankBits; rfl

/-- For any delimiter-encoded bitstring `L` whose tokens `offset .. offset + n - 1` decode to
`encodeBinaryNat (f j)`, `rankBits L n offset i.1` equals `stableRank f i`. -/
theorem rankBits_eq_stableRank_of (L : List Bool) {n : ℕ} (offset : ℕ) (f : Fin n → ℕ)
    (htok : ∀ j : Fin n, decodeTok L (offset + j.1) = encodeBinaryNat (f j)) (i : Fin n) :
    rankBits L n offset i.1 = stableRank f i := by
  rw [rankBits_def, stableRank_def]
  have hmap : List.finRange n =
      (List.range n).attach.map fun j ↦ ⟨j.1, List.mem_range.mp j.2⟩ :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hattach : ∀ (l : List ℕ) (p : {j // j ∈ l} → Bool) (q : ℕ → Bool),
      (∀ y : {j // j ∈ l}, p y = q y.1) → (l.filter q).length = (l.attach.filter p).length := by
    intro l; induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro p q hpq; simp only [List.attach_cons, List.filter_cons, List.filter_map]
      rw [hpq ⟨a, List.mem_cons_self⟩]
      have ih' := ih (fun y ↦ p ⟨y.1, List.mem_cons_of_mem a y.2⟩) q
        (fun y ↦ hpq ⟨y.1, List.mem_cons_of_mem a y.2⟩)
      split_ifs <;> simp [Function.comp_def, ih']
  refine hattach (List.range n) _ _ fun y ↦ ?_
  have hy : y.1 < n := List.mem_range.mp y.2
  simp only [Function.comp_apply, htok ⟨y.1, hy⟩, htok i, binLe_eq_decide, binVal_encodeBinaryNat,
    Fin.lt_def]
  by_cases h1 : f ⟨y.1, hy⟩ < f i
  · simp [h1, show ¬ f i ≤ f ⟨y.1, hy⟩ by omega]
  · by_cases h2 : f ⟨y.1, hy⟩ = f i
    · simp [h2]
    · simp [h1, h2, show f i ≤ f ⟨y.1, hy⟩ by omega, show ¬ f ⟨y.1, hy⟩ ≤ f i by omega]

/-- Generic `rankBits` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_rankBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList id unaryUnit) (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p : (List Bool × ℕ) × (ℕ × ℕ) ↦ rankBits p.1.1 p.1.2 p.2.1 p.2.2) := by
  let e1 := encodeProdList (encodeProdList idB unaryUnit) (encodeProdList unaryUnit unaryUnit)
  let e2 := encodeProdList e1 unaryUnit
  have hL2 : ComputableInPolyTime e2 idB (fun q : ((List Bool × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have htok (f : ((List Bool × ℕ) × (ℕ × ℕ)) × ℕ → ℕ)
      (hf : ComputableInPolyTime e2 unaryUnit f) :
      ComputableInPolyTime e2 idB (fun q ↦ decodeTok q.1.1.1 (f q)) :=
    (hL2.prodMk hf).comp computableInPolyTime_decodeTok
  have hoff2 : ComputableInPolyTime e2 unaryUnit (fun q ↦ q.1.2.1) :=
    (pfst.comp psnd).comp pfst
  have hi2 : ComputableInPolyTime e2 unaryUnit (fun q ↦ q.1.2.2) := (pfst.comp psnd).comp psnd
  have hj2 : ComputableInPolyTime e2 unaryUnit (fun q ↦ q.2) := psnd
  exact (pfst.comp psnd).count_lt
    (((pbinLe (htok _ (padd hoff2 hi2)) (htok _ (padd hoff2 hj2))).not).or
      ((pbinLe (htok _ (padd hoff2 hj2)) (htok _ (padd hoff2 hi2))).and (plt hj2 hi2)))

/-- Fixed-width `W_b`-bit binary sum of tokens `offset .. offset + n - 1` selected by `mask`. -/
def candSumBits (L : List Bool) (n offset W_b : ℕ) (mask : List Bool) : List Bool :=
  iterUnary (fun p ↦
    if mask.getD p.1.2 false then padBitsRight W_b (binAdd p.2 (decodeTok L (offset + p.1.2)))
    else p.2)
    (fun _ ↦ List.replicate W_b false) () n

/-- Definitional unfolding lemma for `Optimization.candSumBits`. -/
lemma candSumBits_def (L : List Bool) (n offset W_b : ℕ) (mask : List Bool) :
    candSumBits L n offset W_b mask =
      iterUnary (fun p ↦
        if mask.getD p.1.2 false then padBitsRight W_b (binAdd p.2 (decodeTok L (offset + p.1.2)))
        else p.2)
        (fun _ ↦ List.replicate W_b false) () n := by
  unfold candSumBits; rfl

/-- Generic `binVal` evaluation of `candSumBits` for any list `L` whose tokens
`offset .. offset + n - 1` decode to `f : Fin n → ℕ` with all subset sums `< 2 ^ W_b`. -/
theorem binVal_candSumBits_of (L : List Bool) {n : ℕ} (offset W_b : ℕ) (f : Fin n → ℕ)
    (mask : List Bool)
    (htok : ∀ j : Fin n, decodeTok L (offset + j.1) = encodeBinaryNat (f j))
    (hlt : ∀ S : Finset (Fin n), ∑ i ∈ S, f i < 2 ^ W_b) :
    binVal (candSumBits L n offset W_b mask) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ mask.getD j.1 false = true), f i := by
  let stepF : (Unit × ℕ) × List Bool → List Bool := fun p ↦
    if mask.getD p.1.2 false then
      padBitsRight W_b (binAdd p.2 (decodeTok L (offset + p.1.2)))
    else p.2
  have hinv : ∀ m ≤ n, binVal (iterUnary stepF (fun _ ↦ List.replicate W_b false) () m) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m ∧ mask.getD j.1 false = true), f i := by
    intro m; induction m with
    | zero => intro _; simp [iterUnary_zero]
    | succ m ih =>
      intro hm; rw [iterUnary_succ]; dsimp only [stepF]
      have hsplit : (Finset.univ.filter fun j : Fin n ↦
            j.1 < m + 1 ∧ mask.getD j.1 false = true) =
          (if mask.getD m false then {⟨m, hm⟩} else ∅) ∪
            Finset.univ.filter (fun j : Fin n ↦ j.1 < m ∧ mask.getD j.1 false = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hmk : mask.getD m false = true
        · rw [ite_eq_left hmk, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h1).elim
              (fun h ↦ Or.inr ⟨h, h2⟩) Or.inl,
            fun h ↦ h.elim (fun heq ↦ ⟨by dsimp only at heq; omega, heq ▸ hmk⟩)
              fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
        · rw [ite_eq_right hmk]; simp only [Finset.notMem_empty, false_or]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by have : j.1 ≠ m := fun heq ↦ hmk (heq ▸ h2); omega, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      rw [hsplit]; by_cases hmk : mask.getD m false = true
      · rw [ite_eq_left hmk, ite_eq_left hmk, Finset.sum_union (by simp), Finset.sum_singleton,
          htok ⟨m, hm⟩]
        have hsum_lt := hlt (insert ⟨m, hm⟩
          (Finset.univ.filter fun j : Fin n ↦ j.1 < m ∧ mask.getD j.1 false = true))
        rw [Finset.sum_insert (by simp), add_comm] at hsum_lt
        have hlt2 : binVal (binAdd (iterUnary stepF (fun _ ↦ List.replicate W_b false) () m)
            (encodeBinaryNat (f ⟨m, hm⟩))) < 2 ^ W_b := by
          rw [binVal_binAdd, ih (by omega), binVal_encodeBinaryNat]; exact hsum_lt
        rw [binVal_padBitsRight hlt2, binVal_binAdd, binVal_encodeBinaryNat, ih (by omega),
          add_comm]
      · rw [ite_eq_right hmk, ite_eq_right hmk, Finset.empty_union, ih (by omega)]
  simpa [candSumBits_def, stepF] using hinv n le_rfl

/-- Generic `candSumBits` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_candSumBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList id unaryUnit)
        (encodeProdList (encodeProdList unaryUnit unaryUnit) id)) id
      (fun p : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) ↦
        candSumBits p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let e1 := encodeProdList (encodeProdList idB unaryUnit)
    (encodeProdList (encodeProdList unaryUnit unaryUnit) idB)
  let e2 := encodeProdList e1 unaryUnit; let e3 := encodeProdList e2 idB
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hWb1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.2.1.2) :=
    (psnd.comp pfst).comp psnd
  have hL3 : ComputableInPolyTime e3 idB (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hoff3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.1.2.1.1) :=
    ((pfst.comp pfst).comp psnd).comp (pfst.comp pfst)
  have hWb3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.1.2.1.2) :=
    ((pfst.comp pfst).comp psnd).comp (pfst.comp psnd)
  have hM3 : ComputableInPolyTime e3 idB (fun q ↦ q.1.1.2.2) :=
    ((pfst.comp pfst).comp psnd).comp psnd
  have hi3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  exact (hn1.iterate_unary_bounded (prepF hWb1)
    (ComputableInPolyTime.ite (pgetD hM3 hi3)
      (ppad hWb3
        (pbinAdd psnd ((hL3.prodMk (padd hoff3 hi3)).comp computableInPolyTime_decodeTok)))
      psnd)
    hWb1 (fun p j hj ↦ by
      induction j with
      | zero => simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only
        split_ifs
        · simp [length_padBitsRight]
        · exact ih (by omega))).of_eq fun p ↦
    iterUnary_param_eq (fun a i acc ↦
      if a.2.2.getD i false then
        padBitsRight a.2.1.2 (binAdd acc (decodeTok a.1.1 (a.2.1.1 + i)))
      else acc) (fun a ↦ List.replicate a.2.1.2 false) p p.1.2

end RankAndCandSum

/-! ### Section 3: Extremal Knapsack Instance Decoding -/

section InstanceDecoding

private abbrev PackInst := ExtremalKnapsackInstance

private abbrev encPack : PackInst → List Bool := encodeExtremalKnapsackTuple

/-- Embeds a `Finset (Fin n)` into `Finset ℕ` via `Fin.valEmbedding`. -/
def finsetToNat {n : ℕ} (S : Finset (Fin n)) : Finset ℕ := S.map Fin.valEmbedding

/-- Definitional unfolding lemma for `Optimization.finsetToNat`. -/
lemma finsetToNat_def {n : ℕ} (S : Finset (Fin n)) :
    finsetToNat S = S.map Fin.valEmbedding := by
  unfold finsetToNat; rfl

/-- Membership characterization for `Optimization.finsetToNat`. -/
@[simp] lemma mem_finsetToNat {n : ℕ} {S : Finset (Fin n)} {i : ℕ} :
    i ∈ finsetToNat S ↔ ∃ h : i < n, ⟨i, h⟩ ∈ S := by
  simp only [finsetToNat_def, Finset.mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ha, hai⟩ ↦ ⟨hai ▸ a.2, (Fin.ext hai : a = ⟨i, hai ▸ a.2⟩) ▸ ha⟩,
    fun ⟨h, ha⟩ ↦ ⟨⟨i, h⟩, ha, rfl⟩⟩

/-- Matching a boolean indicator mask `M` identifies `finsetToNat S` with
`decodeBoolListToFinsetNat M`. -/
theorem finsetToNat_eq_decode_of_mask {n : ℕ} (S : Finset (Fin n)) (M : List Bool)
    (hM : ∀ i, M.getD i false = if h : i < n then decide (⟨i, h⟩ ∈ S) else false) :
    finsetToNat S = decodeBoolListToFinsetNat M := by
  ext i; rw [mem_decodeBoolListToFinsetNat_iff, hM]
  simp only [finsetToNat_def, Finset.mem_map, Fin.valEmbedding_apply]
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨fun ⟨a, ha, hai⟩ ↦ (Fin.ext hai : a = ⟨i, hi⟩) ▸ ha, fun h ↦ ⟨⟨i, hi⟩, h, rfl⟩⟩
  · simp only [hi, ↓reduceDIte, Bool.false_eq_true, iff_false, not_exists, not_and]
    intro a _ hai; omega

/-- Decodes `n`, `bound`, `w i`, and `v i` from `encodeExtremalKnapsackTuple x`. -/
theorem decodeTok_encPack (x : ExtremalKnapsackInstance) :
    decodeTok (encodeExtremalKnapsackTuple x) 0 = encodeBinaryNat x.1 ∧
    decodeTok (encodeExtremalKnapsackTuple x) 1 = encodeBinaryNat x.2.2.2 ∧
    (∀ i : Fin x.1,
      decodeTok (encodeExtremalKnapsackTuple x) (2 + i.1) = encodeBinaryNat (x.2.1 i)) ∧
    (∀ i : Fin x.1,
      decodeTok (encodeExtremalKnapsackTuple x) (2 + x.1 + i.1) =
        encodeBinaryNat (x.2.2.1 i)) := by
  let ds : List ℕ := [x.1, x.2.2.2] ++ List.ofFn x.2.1 ++ List.ofFn x.2.2.1
  have henc : encodeExtremalKnapsackTuple x = encodeBinaryNatList ds := by
    rw [encodeExtremalKnapsackTuple_def, encodeExtremalKnapsack_def]
  refine ⟨by simpa [ds, henc] using decodeTok_encodeBinaryNatList ds 0 (by simp [ds]),
    by simpa [ds, henc] using decodeTok_encodeBinaryNatList ds 1 (by simp [ds]),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := decodeTok_encodeBinaryNatList ds (2 + i.1) (by simp [ds]; omega)
    rw [henc, hi]; congr 1
    have hl1 : 2 + i.1 < ([x.1, x.2.2.2] ++ List.ofFn x.2.1).length := by simp; omega
    dsimp only [ds]; rw [List.getElem_append_left hl1, List.getElem_append_right (by simp)]
    simp [show 2 + i.1 - 2 = i.1 by omega]
  · have hi := decodeTok_encodeBinaryNatList ds (2 + x.1 + i.1) (by simp [ds]; omega)
    rw [henc, hi]; congr 1
    have hr1 : ([x.1, x.2.2.2] ++ List.ofFn x.2.1).length ≤ 2 + x.1 + i.1 := by simp; omega
    dsimp only [ds]; rw [List.getElem_append_right hr1]
    simp [show 2 + x.1 + i.1 - (x.1 + 2) = i.1 by omega]

/-- Bounded unary conversion of token `0` of `encodeExtremalKnapsackTuple x` recovers `x.1`. -/
theorem binToUnaryBounded_n_encPack (x : ExtremalKnapsackInstance) :
    binToUnaryBounded (decodeTok (encodeExtremalKnapsackTuple x) 0)
      (encodeExtremalKnapsackTuple x).length = x.1 := by
  rw [(decodeTok_encPack x).1, binToUnaryBounded_eq _ _ (by
    rw [binVal_encodeBinaryNat, encodeExtremalKnapsackTuple_def]
    exact length_le_length_encodeExtremalKnapsack _ _ _ _),
    binVal_encodeBinaryNat]

/-- Every subset weight and value sum is strictly below `2 ^ (|enc(x)| + x.1 + 2)`. -/
theorem subset_sum_lt_pow_Wb (x : ExtremalKnapsackInstance) (S : Finset (Fin x.1)) :
    totalWeight x.2.1 S < 2 ^ ((encodeExtremalKnapsackTuple x).length + x.1 + 2) ∧
    totalValue x.2.2.1 S < 2 ^ ((encodeExtremalKnapsackTuple x).length + x.1 + 2) := by
  let wb := (encodeExtremalKnapsackTuple x).length + x.1 + 2
  have hbound : ∀ f : Fin x.1 → ℕ,
      (∀ i, Nat.log 2 (f i) ≤ (encodeExtremalKnapsackTuple x).length) →
      ∑ i ∈ S, f i < 2 ^ wb := fun f hf ↦ by
    have h1 : ∑ i ∈ S, f i ≤ S.card * 2 ^ ((encodeExtremalKnapsackTuple x).length + 1) := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
      exact le_of_lt ((Nat.lt_pow_succ_log_self (by decide) (f i)).trans_le
        (Nat.pow_le_pow_right (by decide) (by have := hf i; omega)))
    have h3 : S.card ≤ x.1 := by simpa using S.card_le_univ
    have h4 : x.1 < 2 ^ (x.1 + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have h5 : x.1 * 2 ^ ((encodeExtremalKnapsackTuple x).length + 1) < 2 ^ wb := by
      have hmul := Nat.mul_lt_mul_of_pos_right h4
        (Nat.two_pow_pos ((encodeExtremalKnapsackTuple x).length + 1))
      have hexp : x.1 + 1 + ((encodeExtremalKnapsackTuple x).length + 1) = wb := by
        dsimp only [wb]; omega
      rwa [← pow_add, hexp] at hmul
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ h3)) h5
  rw [totalWeight_def, totalValue_def]
  refine ⟨hbound x.2.1 fun i ↦ ?_, hbound x.2.2.1 fun i ↦ ?_⟩
  · rw [encodeExtremalKnapsackTuple_def]
    exact log_weight_le_length_encodeExtremalKnapsack x.1 x.2.1 x.2.2.1 x.2.2.2 i
  · rw [encodeExtremalKnapsackTuple_def]
    exact log_value_le_length_encodeExtremalKnapsack x.1 x.2.1 x.2.2.1 x.2.2.2 i

/-- `rankBits` on weight and value token ranges of `encodeExtremalKnapsackTuple x` equals
`stableRank` on weights and values respectively. -/
theorem rankBits_eq_stableRank (x : ExtremalKnapsackInstance) (i : Fin x.1) :
    rankBits (encodeExtremalKnapsackTuple x) x.1 2 i.1 = stableRank x.2.1 i ∧
    rankBits (encodeExtremalKnapsackTuple x) x.1 (2 + x.1) i.1 = stableRank x.2.2.1 i :=
  ⟨rankBits_eq_stableRank_of (encodeExtremalKnapsackTuple x) 2 x.2.1
      (decodeTok_encPack x).2.2.1 i,
    rankBits_eq_stableRank_of (encodeExtremalKnapsackTuple x) (2 + x.1) x.2.2.1
      (decodeTok_encPack x).2.2.2 i⟩

/-- `binVal` of `candSumBits` over the weight and value sections of
`encodeExtremalKnapsackTuple x` equals the masked subset weight and value sums. -/
theorem binVal_candSumBits (x : ExtremalKnapsackInstance) (mask : List Bool) :
    binVal (candSumBits (encodeExtremalKnapsackTuple x) x.1 2
        ((encodeExtremalKnapsackTuple x).length + x.1 + 2) mask) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin x.1 ↦ mask.getD j.1 false = true), x.2.1 i ∧
    binVal (candSumBits (encodeExtremalKnapsackTuple x) x.1 (2 + x.1)
        ((encodeExtremalKnapsackTuple x).length + x.1 + 2) mask) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin x.1 ↦ mask.getD j.1 false = true), x.2.2.1 i :=
  ⟨binVal_candSumBits_of (encodeExtremalKnapsackTuple x) 2 _ x.2.1 mask
      (decodeTok_encPack x).2.2.1 (fun S ↦ (subset_sum_lt_pow_Wb x S).1),
    binVal_candSumBits_of (encodeExtremalKnapsackTuple x) (2 + x.1) _ x.2.2.1 mask
      (decodeTok_encPack x).2.2.2 (fun S ↦ (subset_sum_lt_pow_Wb x S).2)⟩

/-- Item count `x.1` is computable in deterministic polynomial time from
`encodeExtremalKnapsackTuple x`. -/
theorem computableInPolyTime_n :
    ComputableInPolyTime encodeExtremalKnapsackTuple unaryUnit (fun x ↦ x.1) := by
  have hL : ComputableInPolyTime encPack idB encPack :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  exact (((hL.prodMk (pconst (eb := unaryUnit) 0)).comp computableInPolyTime_decodeTok).prodMk
    (hL.comp (computableInPolyTime_length idB))).comp
    computableInPolyTime_binToUnaryBounded |>.of_eq binToUnaryBounded_n_encPack

/-- `rankBits` parameterized by `(x, offset, i)` is computable in deterministic polynomial
time. -/
theorem computableInPolyTime_rankBits_gen :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExtremalKnapsackTuple unaryUnit) unaryUnit) unaryUnit
      (fun p : (ExtremalKnapsackInstance × ℕ) × ℕ ↦
        rankBits (encodeExtremalKnapsackTuple p.1.1) p.1.1.1 p.1.2 p.2) := by
  let e1 := encodeProdList (encodeProdList encPack unaryUnit) unaryUnit
  have hL1 : ComputableInPolyTime e1 idB (fun p ↦ encPack p.1.1) :=
    (pfst.comp pfst).comp ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_n
  have hoff1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hi1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.2) := psnd
  exact ((hL1.prodMk hn1).prodMk (hoff1.prodMk hi1)).comp computableInPolyTime_rankBits

/-- `candSumBits` parameterized by `(x, offset, mask)` with width `|enc(x)| + x.1 + 2` is
computable in deterministic polynomial time. -/
theorem computableInPolyTime_candSumBits_gen :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExtremalKnapsackTuple unaryUnit) id) id
      (fun p : (ExtremalKnapsackInstance × ℕ) × List Bool ↦
        candSumBits (encodeExtremalKnapsackTuple p.1.1) p.1.1.1 p.1.2
          ((encodeExtremalKnapsackTuple p.1.1).length + p.1.1.1 + 2) p.2) := by
  let e1 := encodeProdList (encodeProdList encPack unaryUnit) idB
  have hL1 : ComputableInPolyTime e1 idB (fun p ↦ encPack p.1.1) :=
    (pfst.comp pfst).comp ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_n
  have hWb1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ (encPack p.1.1).length + p.1.1.1 + 2) :=
    padd (padd (hL1.comp (computableInPolyTime_length idB)) hn1) (pconst 2)
  have hoff1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hM1 : ComputableInPolyTime e1 idB (fun p ↦ p.2) := psnd
  exact ((hL1.prodMk hn1).prodMk ((hoff1.prodMk hWb1).prodMk hM1)).comp
    computableInPolyTime_candSumBits

/-- `uniqueWitnessUnary` recovers `(itemAtRank x.2.1 k).1` from bit-level `rankBits` equality. -/
theorem uniqueWitness_rankBits (x : ExtremalKnapsackInstance) (k : Fin x.1) :
    uniqueWitnessUnary x.1
        (fun i ↦ decide (rankBits (encodeExtremalKnapsackTuple x) x.1 2 i = k.1)) =
      (itemAtRank x.2.1 k).1 :=
  uniqueWitnessUnary_eq (itemAtRank x.2.1 k).2 _ fun j hj ↦ by
    rw [(rankBits_eq_stableRank x ⟨j, hj⟩).1, stableRank_eq_sort_symm, itemAtRank_eq_sort]
    simp only [decide_eq_decide]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : (Tuple.sort x.2.1).symm ⟨j, hj⟩ = k := Fin.ext h
    exact congrArg Fin.val ((Equiv.symm_apply_eq (Tuple.sort x.2.1)).mp h1)

end InstanceDecoding

/-! ### Section 4: Fixed-Width DP Cell Encodings and Combinators -/

section DPCellEncoding

/-- Encodes an optional `(value, subset)` DP cell into fixed bit-width `1 + W_b + n`. -/
def encDPCell (W_b n : ℕ) : Option (ℕ × Finset (Fin n)) → List Bool
  | none => List.replicate (1 + W_b + n) false
  | some (val, S) => true :: padBitsRight W_b (encodeBinaryNat val) ++
      (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false

/-- Definitional unfolding lemma for `Optimization.encDPCell`. -/
lemma encDPCell_def (W_b n : ℕ) (cell : Option (ℕ × Finset (Fin n))) :
    encDPCell W_b n cell =
      match cell with
      | none => List.replicate (1 + W_b + n) false
      | some (val, S) => true :: padBitsRight W_b (encodeBinaryNat val) ++
          (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false := by
  cases cell <;> rfl

/-- Bit-level comparison selecting the better of two encoded DP cells `a` and `b`. -/
def betterCellBits (isMin : Bool) (W_b : ℕ) (a b : List Bool) : List Bool :=
  if !(a.getD 0 false) then b
  else if !(b.getD 0 false) then a
  else if (if isMin then binLe (readSlice a 1 W_b) (readSlice b 1 W_b)
    else binLe (readSlice b 1 W_b) (readSlice a 1 W_b)) then a else b

/-- Definitional unfolding lemma for `Optimization.betterCellBits`. -/
lemma betterCellBits_def (isMin : Bool) (W_b : ℕ) (a b : List Bool) :
    betterCellBits isMin W_b a b =
      if !(a.getD 0 false) then b
      else if !(b.getD 0 false) then a
      else if (if isMin then binLe (readSlice a 1 W_b) (readSlice b 1 W_b)
        else binLe (readSlice b 1 W_b) (readSlice a 1 W_b)) then a else b := by
  unfold betterCellBits; rfl

/-- Adds `(baseV, baseM)` into an encoded DP cell while preserving width `1 + W_b + n`. -/
def combineCellBits (W_b n : ℕ) (baseV baseM cell : List Bool) : List Bool :=
  if cell.getD 0 false then
    true :: padBitsRight W_b (binAdd baseV (readSlice cell 1 W_b)) ++
      (List.range n).map fun j ↦ baseM.getD j false || cell.getD (1 + W_b + j) false
  else List.replicate (1 + W_b + n) false

/-- Definitional unfolding lemma for `Optimization.combineCellBits`. -/
lemma combineCellBits_def (W_b n : ℕ) (baseV baseM cell : List Bool) :
    combineCellBits W_b n baseV baseM cell =
      if cell.getD 0 false then
        true :: padBitsRight W_b (binAdd baseV (readSlice cell 1 W_b)) ++
          (List.range n).map fun j ↦ baseM.getD j false || cell.getD (1 + W_b + j) false
      else List.replicate (1 + W_b + n) false := by
  unfold combineCellBits; rfl

/-- Every `encDPCell W_b n cell` has exact length `1 + W_b + n`. -/
lemma encDPCell_length (W_b n : ℕ) (cell : Option (ℕ × Finset (Fin n))) :
    (encDPCell W_b n cell).length = 1 + W_b + n := by
  cases cell <;> simp [encDPCell]; omega

/-- Reading the value field of `encDPCell W_b n (some (val, S))` yields
`padBitsRight W_b (encodeBinaryNat val)`. -/
lemma readSlice_encDPCell_val {W_b n : ℕ} (val : ℕ) (S : Finset (Fin n)) :
    readSlice (encDPCell W_b n (some (val, S))) 1 W_b =
      padBitsRight W_b (encodeBinaryNat val) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < W_b := by simpa using hi
  simp only [readSlice_def, List.getElem_map, List.getElem_range, encDPCell]
  rw [List.getD_eq_getElem?_getD, show (true :: padBitsRight W_b (encodeBinaryNat val) ++
    (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false)[1 + i]? =
    (padBitsRight W_b (encodeBinaryNat val) ++
      (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false)[i]? by
      rw [show 1 + i = i + 1 by omega]; rfl]
  rw [List.getElem?_append_left (by simp [hi']), List.getElem?_eq_getElem (by simp [hi']),
    Option.getD_some]

/-- Reading the subset-mask field of `encDPCell W_b n (some (val, S))` yields the indicator list
of `S`. -/
lemma readSlice_encDPCell_sol {W_b n : ℕ} (val : ℕ) (S : Finset (Fin n)) :
    readSlice (encDPCell W_b n (some (val, S))) (1 + W_b) n =
      (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj' : j < n := by simpa using hj
  simp only [readSlice_def, List.getElem_map, List.getElem_range, encDPCell]
  rw [List.getD_eq_getElem?_getD, show (true :: padBitsRight W_b (encodeBinaryNat val) ++
    (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false)[1 + W_b + j]? =
    (padBitsRight W_b (encodeBinaryNat val) ++
      (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false)[W_b + j]? by
      rw [show 1 + W_b + j = (W_b + j) + 1 by omega]; rfl]
  rw [List.getElem?_append_right (by simp), length_padBitsRight, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simp [hj']), Option.getD_some]
  simp [hj']

/-- `combineCellBits` commutes with `encDPCell` whenever cell values fit in `W_b` bits. -/
theorem combineCellBits_encDPCell {W_b n : ℕ} (baseV baseM : List Bool)
    (bVal : ℕ) (B : Finset (Fin n)) (cell : Option (ℕ × Finset (Fin n)))
    (hbV : binVal baseV = bVal)
    (hbM : ∀ j : Fin n, baseM.getD j.1 false = decide (j ∈ B))
    (hlt : ∀ val S, cell = some (val, S) → val < 2 ^ W_b ∧ bVal + val < 2 ^ W_b) :
    combineCellBits W_b n baseV baseM (encDPCell W_b n cell) =
      encDPCell W_b n
        (match cell with | none => none | some (val, S) => some (bVal + val, B ∪ S)) := by
  cases cell with
  | none => simp [combineCellBits, encDPCell]
  | some p =>
    rcases p with ⟨val, S⟩; obtain ⟨hv_lt, htot_lt⟩ := hlt val S rfl
    have hc0 : (encDPCell W_b n (some (val, S))).getD 0 false = true := rfl
    dsimp only [combineCellBits]; rw [ite_eq_left hc0, readSlice_encDPCell_val]
    have hadd_lt : binVal (binAdd baseV (padBitsRight W_b (encodeBinaryNat val))) < 2 ^ W_b := by
      rw [binVal_binAdd, hbV, binVal_padBitsRight (by simpa [binVal_encodeBinaryNat] using hv_lt),
        binVal_encodeBinaryNat]; exact htot_lt
    have heq_val : binVal (binAdd baseV (padBitsRight W_b (encodeBinaryNat val))) =
        binVal (encodeBinaryNat (bVal + val)) := by
      rw [binVal_binAdd, hbV, binVal_padBitsRight (by simpa [binVal_encodeBinaryNat] using hv_lt),
        binVal_encodeBinaryNat, binVal_encodeBinaryNat]
    dsimp only [encDPCell]
    rw [padBitsRight_eq_of_binVal_eq hadd_lt
      (by simpa [binVal_encodeBinaryNat] using htot_lt) heq_val]
    congr 1; refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, hbM ⟨j, hj⟩, hj, ↓reduceDIte,
      Finset.mem_union, Bool.decide_or]
    congr 1
    have hidx_eq : (true :: (padBitsRight W_b (encodeBinaryNat val) ++
        (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false)).getD
        (1 + W_b + j) false =
        (padBitsRight W_b (encodeBinaryNat val) ++
          (List.range n).map fun j ↦ if h : j < n then decide (⟨j, h⟩ ∈ S) else false).getD
          (W_b + j) false := by
      rw [show 1 + W_b + j = (W_b + j) + 1 by omega, List.getD_cons_succ]
    rw [List.cons_append, hidx_eq, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), length_padBitsRight, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simp [hj]), Option.getD_some]
    simp [hj]

/-- `betterCellBits` commutes with `encDPCell` whenever cell values fit in `W_b` bits. -/
theorem betterCellBits_encDPCell (isMin : Bool) (W_b n : ℕ)
    (a b : Option (ℕ × Finset (Fin n)))
    (ha : ∀ p, a = some p → p.1 < 2 ^ W_b) (hb : ∀ p, b = some p → p.1 < 2 ^ W_b) :
    betterCellBits isMin W_b (encDPCell W_b n a) (encDPCell W_b n b) =
      encDPCell W_b n (betterOpt isMin a b) := by
  rcases a with _ | ⟨va, Sa⟩ <;> rcases b with _ | ⟨vb, Sb⟩
  · simp [betterCellBits, encDPCell, betterOpt_def]
  · simp [betterCellBits, encDPCell, betterOpt_def]
  · simp [betterCellBits, encDPCell, betterOpt_def]
  · have ha0 : (encDPCell W_b n (some (va, Sa))).getD 0 false = true := rfl
    have hb0 : (encDPCell W_b n (some (vb, Sb))).getD 0 false = true := rfl
    dsimp only [betterCellBits]; rw [betterOpt_def]
    rw [ha0, hb0, readSlice_encDPCell_val, readSlice_encDPCell_val, binLe_eq_decide,
      binLe_eq_decide, binVal_padBitsRight (by simpa [binVal_encodeBinaryNat] using ha _ rfl),
      binVal_padBitsRight (by simpa [binVal_encodeBinaryNat] using hb _ rfl),
      binVal_encodeBinaryNat, binVal_encodeBinaryNat]
    cases isMin <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · by_cases h : vb ≤ va <;> simp [h]
    · by_cases h : va ≤ vb <;> simp [h]

/-- Length bound for `betterCellBits`. -/
lemma length_betterCellBits_le (isMin : Bool) (W_b B : ℕ) (a b : List Bool)
    (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (betterCellBits isMin W_b a b).length ≤ B := by
  dsimp only [betterCellBits]; split_ifs <;> assumption

/-- Length bound for `combineCellBits`. -/
lemma length_combineCellBits_le (W_b n : ℕ) (v m c : List Bool) :
    (combineCellBits W_b n v m c).length ≤ 1 + W_b + n := by
  dsimp only [combineCellBits]; split_ifs <;> simp

/-- `betterCellBits isMin` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_betterCellBits (isMin : Bool) :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id)) id
      (fun q : ℕ × (List Bool × List Bool) ↦ betterCellBits isMin q.1 q.2.1 q.2.2) := by
  let e := encodeProdList unaryUnit (encodeProdList idB idB)
  have hW : ComputableInPolyTime e unaryUnit (fun q ↦ q.1) := pfst
  have ha : ComputableInPolyTime e idB (fun q ↦ q.2.1) := psnd.comp pfst
  have hb : ComputableInPolyTime e idB (fun q ↦ q.2.2) := psnd.comp psnd
  have hva := pread ha (pconst 1) hW; have hvb := pread hb (pconst 1) hW
  cases isMin
  · exact ComputableInPolyTime.ite (pgetD ha (pconst 0)).not hb
      (ComputableInPolyTime.ite (pgetD hb (pconst 0)).not ha
        (ComputableInPolyTime.ite (pbinLe hvb hva) ha hb))
  · exact ComputableInPolyTime.ite (pgetD ha (pconst 0)).not hb
      (ComputableInPolyTime.ite (pgetD hb (pconst 0)).not ha
        (ComputableInPolyTime.ite (pbinLe hva hvb) ha hb))

/-- `combineCellBits` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_combineCellBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList id (encodeProdList id id))) id
      (fun q : (ℕ × ℕ) × (List Bool × (List Bool × List Bool)) ↦
        combineCellBits q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) := by
  let e0 := encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList idB (encodeProdList idB idB))
  let e1 := encodeProdList e0 unaryUnit
  have hW0 : ComputableInPolyTime e0 unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hn0 : ComputableInPolyTime e0 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hbV0 : ComputableInPolyTime e0 idB (fun q ↦ q.2.1) := psnd.comp pfst
  have hbM0 : ComputableInPolyTime e0 idB (fun q ↦ q.2.2.1) := (psnd.comp psnd).comp pfst
  have hcell0 : ComputableInPolyTime e0 idB (fun q ↦ q.2.2.2) := (psnd.comp psnd).comp psnd
  have hW1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1.1) := pfst.comp hW0
  have hbM1 : ComputableInPolyTime e1 idB (fun p ↦ p.1.2.2.1) := pfst.comp hbM0
  have hcell1 : ComputableInPolyTime e1 idB (fun p ↦ p.1.2.2.2) := pfst.comp hcell0
  exact ComputableInPolyTime.ite (pgetD hcell0 (pconst 0))
    (pcons (pconst true) (pappend (ppad hW0 (pbinAdd hbV0 (pread hcell0 (pconst 1) hW0)))
      (hn0.build_bool_list ((pgetD hbM1 psnd).or
        (pgetD hcell1 (padd (padd (pconst 1) hW1) psnd))))))
    (prepF (padd (padd (pconst 1) hW0) hn0))

end DPCellEncoding

end Optimization
