/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Syntax.GuardedFragment.ChartClosure

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Finite.Sum

/-!
# Polish Token Decoding, Subtree Scanning, and Bottom-Up Free-Variable Tabulation

Develops polynomial-time bit-chunk decoding (`decodeBitChunks`), capped unary exponentiation
(`powCap`), bounded variable-index decoding (`decodeVarLt`), Polish constructor tag classifiers
(`isRelTok`, `isNotTok`, `isAndTok`, `isExTok`), linear stack-depth subtree scanning
(`leftSubtreeLen`), and bottom-up free-variable bitmask tabulation (`fvTable`) over
`GFFormula.encodeTokens` under standard Lean axioms.

## Main declarations

* `PaperLib.GuardedFragment.decodeBitChunks`: total left-inverse decoder for `encodeBitChunks`,
  computable in polynomial time (`computableInPolyTime_decodeBitChunks`).
* `PaperLib.GuardedFragment.powCap`, `PaperLib.GuardedFragment.decodeVarLt`: capped unary
  exponentiation and bounded variable-index decoding in polynomial time.
* `PaperLib.GuardedFragment.isRelTok`, `PaperLib.GuardedFragment.isNotTok`,
  `PaperLib.GuardedFragment.isAndTok`, `PaperLib.GuardedFragment.isExTok`: 3-bit Polish constructor
  tag predicates.
* `PaperLib.GuardedFragment.leftSubtreeLen`, `PaperLib.GuardedFragment.fvTable`: polynomial-time
  left-conjunct subtree scanner and bottom-up `M × k` free-variable bitmask table.

## References

* M. Marx and Y. Venema (2007), "Local Variations on a Loose Theme: Modal Logic and Decidability",
  in *Finite Model Theory and Its Applications*, Springer, 371–429.
-/

public section

namespace PaperLib.GuardedFragment

open Computability FirstOrder FirstOrder.Language PaperLib.ModelTheory.GuardedFragment

/-! ### Section 1: Polynomial-Time Combinator Shorthands and Bit-Chunk Decoding -/

private theorem pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private theorem psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private theorem pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private theorem padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private theorem psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private theorem pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private theorem pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private theorem pnatEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) := by
  refine ((hf.prodMk hg).comp computableInPolyTime_eq_unary).of_eq fun x ↦ ?_
  by_cases h : f x = g x
  · simp [h]
  · simp [h]

private theorem pltIf {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ if f x < g x then true else false) := by
  refine ((hf.prodMk hg).comp computableInPolyTime_lt_unary).of_eq fun x ↦ ?_
  by_cases h : f x < g x
  · simp [h]
  · simp [h]

private theorem pleIf {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ if f x ≤ g x then true else false) := by
  refine ((hf.prodMk hg).comp computableInPolyTime_le_unary).of_eq fun x ↦ ?_
  by_cases h : f x ≤ g x
  · simp [h]
  · simp [h]

private theorem pmin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) := by
  refine (ComputableInPolyTime.ite (pleIf hf hg) hf hg).of_eq fun x ↦ ?_
  rw [Nat.min_def]
  by_cases h : f x ≤ g x
  · simp [h]
  · simp [h]

private theorem pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private theorem pchunkGetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List (List Bool)}
    {g : α → ℕ} (hf : ComputableInPolyTime ea encodeBitChunks f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).getD (g x) []) :=
  (hf.prodMk hg).comp computableInPolyTime_bitChunks_getD

private theorem pchunkLen {α αΓ : Type} {ea : α → List αΓ} {f : α → List (List Bool)}
    (hf : ComputableInPolyTime ea encodeBitChunks f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp computableInPolyTime_bitChunks_length

private theorem plstEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) := by
  refine ((hf.prodMk hg).comp computableInPolyTime_list_eq_bool).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : f x = g x
  · simp [h]
  · simp [h]

private theorem pdrop3 {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).tail.tail.tail) :=
  ((hf.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_tail).comp
    computableInPolyTime_list_tail

private theorem encBitChunksPoly :
    ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool) encodeBitChunks :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private theorem encodeBinaryNat_length_le_of_lt {m b : ℕ} (h : m < 2 ^ b) :
    (encodeBinaryNat m).length ≤ b := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hlog := length_encodeBinaryNat_le m
    have hlt := Nat.log_lt_of_lt_pow hm h
    omega

/-- Unary-to-binary conversion `n ↦ encodeBinaryNat n` is computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinary_list :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (natOfBits q.2 + 1)
  have hnat : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have henc : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp hnat).prodMk (pconst 1)).comp computableInPolyTime_add_binary).comp henc
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact encodeBinaryNat_length_le_of_lt (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two hj))
  exact hiter.of_eq fun n ↦ hinv n n

private theorem pu2b {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x)) :=
  hf.comp computableInPolyTime_unaryToBinary_list

private def elemIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def pickPair (L : List Bool) (idx p : ℕ) : List Bool :=
  if L.getD (2 * p) false && (elemIdx L p == idx) then [L.getD (2 * p + 1) false] else []

/-- Total left-inverse decoder mapping a bitstring `L : List Bool` to the list of chunks encoded by
`encodeBitChunks`. -/
def decodeBitChunks (L : List Bool) : List (List Bool) :=
  let e (p : ℕ) : ℕ := ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length
  (List.range (e (L.length / 2))).map fun idx ↦
    (List.range (L.length / 2)).flatMap fun p ↦
      if L.getD (2 * p) false && (e p == idx) then [L.getD (2 * p + 1) false] else []

/-- Definitional unfolding of `PaperLib.GuardedFragment.decodeBitChunks`. -/
theorem decodeBitChunks_def (L : List Bool) :
    decodeBitChunks L =
      let e (p : ℕ) : ℕ := ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length
      (List.range (e (L.length / 2))).map fun idx ↦
        (List.range (L.length / 2)).flatMap fun p ↦
          if L.getD (2 * p) false && (e p == idx) then [L.getD (2 * p + 1) false] else [] := by
  rfl

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem enc_len_half_cons (bs : List Bool) (xss : List (List Bool)) :
    (encodeBitChunks (bs :: xss)).length / 2 =
      bs.length + 1 + (encodeBitChunks xss).length / 2 := by
  have hev : (encodeBitChunks xss).length % 2 = 0 :=
    Nat.even_iff.mp (length_encodeBitChunks_even xss)
  rw [length_encodeBitChunks_cons]
  omega

private theorem getD_enc_cons (bs : List Bool) (xss : List (List Bool)) (p : ℕ) :
    (p < bs.length →
      (encodeBitChunks (bs :: xss)).getD (2 * p) false = true ∧
      (encodeBitChunks (bs :: xss)).getD (2 * p + 1) false = bs.getD p false) ∧
    (encodeBitChunks (bs :: xss)).getD (2 * bs.length) false = false ∧
    ((encodeBitChunks (bs :: xss)).getD (2 * (bs.length + 1 + p)) false =
      (encodeBitChunks xss).getD (2 * p) false) ∧
    ((encodeBitChunks (bs :: xss)).getD (2 * (bs.length + 1 + p) + 1) false =
      (encodeBitChunks xss).getD (2 * p + 1) false) := by
  have haux : ∀ (u r : List Bool) (q : ℕ),
      (q < u.length → (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = u.getD q false) ∧
      (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * u.length + q) false = r.getD q false := by
    intro u r
    induction u with
    | nil =>
      intro q
      exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b u ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (u.length + 1) + q = (2 * u.length + q) + 2 by omega] using (ih q).2
  rw [encodeBitChunks_cons, List.append_assoc]
  have h0 := (haux bs ([false, false] ++ encodeBitChunks xss) 0).2
  have hr1 := (haux bs ([false, false] ++ encodeBitChunks xss) (2 * p + 2)).2
  have hr2 := (haux bs ([false, false] ++ encodeBitChunks xss) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0,
    by simpa [show 2 * (bs.length + 1 + p) = 2 * bs.length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * (bs.length + 1 + p) + 1 = 2 * bs.length + (2 * p + 3) by omega] using hr2⟩

private theorem elemIdx_cons_lt (bs : List Bool) (xss : List (List Bool)) (p : ℕ)
    (hp : p ≤ bs.length) : elemIdx (encodeBitChunks (bs :: xss)) p = 0 := by
  rw [elemIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hlt : q < bs.length := by
    have hqr := List.mem_range.mp hq
    omega
  rw [((getD_enc_cons bs xss q).1 hlt).1]
  simp

private theorem elemIdx_cons_shift (bs : List Bool) (xss : List (List Bool)) (q : ℕ) :
    elemIdx (encodeBitChunks (bs :: xss)) (bs.length + 1 + q) =
      1 + elemIdx (encodeBitChunks xss) q := by
  let m := bs.length
  let f (r : ℕ) := !((encodeBitChunks (bs :: xss)).getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := elemIdx_cons_lt bs xss m le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons bs xss 0).2.1,
      Bool.not_false]
    rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length =
      elemIdx (encodeBitChunks xss) q := by
    rw [elemIdx, List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f, m]
      rw [(getD_enc_cons bs xss r).2.2.1]
  change ((List.range (m + 1 + q)).filter f).length = _
  rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h1, h2, h3]

private theorem elemIdx_encodeBitChunks_full (xss : List (List Bool)) :
    elemIdx (encodeBitChunks xss) ((encodeBitChunks xss).length / 2) = xss.length := by
  induction xss with
  | nil => simp [elemIdx]
  | cons bs xss ih =>
    rw [enc_len_half_cons, elemIdx_cons_shift, ih, List.length_cons]
    omega

private theorem flatMap_pickPair_encodeBitChunks (xss : List (List Bool)) (idx : ℕ) :
    (List.range ((encodeBitChunks xss).length / 2)).flatMap (pickPair (encodeBitChunks xss) idx) =
      xss.getD idx [] := by
  induction xss generalizing idx with
  | nil => simp
  | cons bs xss ih =>
    let m := bs.length
    let B := (encodeBitChunks xss).length / 2
    let L := encodeBitChunks (bs :: xss)
    rw [enc_len_half_cons, list_range_add (m + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append]
    have hmid : [m].flatMap (pickPair L idx) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pickPair, L, m,
        (getD_enc_cons bs xss 0).2.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases idx with
    | zero =>
      have hpre : (List.range m).flatMap (pickPair L 0) = bs := by
        have hrb : bs = (List.range m).map fun p ↦ bs.getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have h1 : (List.range m).flatMap (pickPair L 0) =
            (List.range m).flatMap fun p ↦ [bs.getD p false] :=
          List.flatMap_congr fun p hp ↦ by
            have hpm : p < m := List.mem_range.mp hp
            simp only [pickPair, L, ((getD_enc_cons bs xss p).1 hpm).1,
              elemIdx_cons_lt bs xss p (by omega), beq_self_eq_true, Bool.and_self, ↓reduceIte,
              ((getD_enc_cons bs xss p).1 hpm).2]
        have h2 : ∀ l : List ℕ, l.flatMap (fun p ↦ [bs.getD p false]) =
            l.map fun p ↦ bs.getD p false := fun l ↦ by
          induction l with
          | nil => rfl
          | cons _ _ ihx => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ihx]
        exact h1.trans ((h2 (List.range m)).trans hrb.symm)
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L 0) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _
        dsimp only [Function.comp_def, pickPair, L, m]
        rw [elemIdx_cons_shift]
        simp
      rw [hpre, hmid, hpost, List.append_nil, List.append_nil]
      rfl
    | succ idx' =>
      have hpre : (List.range m).flatMap (pickPair L (idx' + 1)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        have hpm : p < m := List.mem_range.mp hp
        dsimp only [pickPair, L]
        rw [elemIdx_cons_lt bs xss p (by omega)]
        simp
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L (idx' + 1)) =
          (List.range B).flatMap (pickPair (encodeBitChunks xss) idx') := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, pickPair, L, m]
        rw [(getD_enc_cons bs xss q).2.2.1, (getD_enc_cons bs xss q).2.2.2, elemIdx_cons_shift]
        have hbeq : ((1 + elemIdx (encodeBitChunks xss) q == idx' + 1) =
            (elemIdx (encodeBitChunks xss) q == idx')) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          omega
        rw [hbeq]
      rw [hpre, hmid, hpost, List.nil_append, List.nil_append, ih idx']
      rfl

/-- `decodeBitChunks` is a left inverse of `encodeBitChunks` on every `xss : List (List Bool)`. -/
@[simp]
theorem decodeBitChunks_encodeBitChunks (xss : List (List Bool)) :
    decodeBitChunks (encodeBitChunks xss) = xss := by
  change (List.range (elemIdx (encodeBitChunks xss) ((encodeBitChunks xss).length / 2))).map
    (fun idx ↦ (List.range ((encodeBitChunks xss).length / 2)).flatMap
      (pickPair (encodeBitChunks xss) idx)) = xss
  rw [elemIdx_encodeBitChunks_full]
  refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
  have hlt : idx < xss.length := by simpa using hidx
  simp only [List.getElem_map, List.getElem_range, flatMap_pickPair_encodeBitChunks,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- `decodeBitChunks` is computable in polynomial time from `id` to `encodeBitChunks`. -/
theorem computableInPolyTime_decodeBitChunks :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBitChunks decodeBitChunks := by
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hhalf : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ L.length / 2) :=
    pdiv (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 2)
  have helem : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ elemIdx q.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ elemIdx L (L.length / 2)) :=
    ((computableInPolyTime_id id).prodMk hhalf).comp helem
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : (List Bool × ℕ) × ℕ ↦ r.1.1) := pfst.comp pfst
  have hel2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : (List Bool × ℕ) × ℕ ↦ elemIdx r.1.1 r.2) :=
    (hL2.prodMk psnd).comp helem
  have hpick : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : (List Bool × ℕ) × ℕ ↦ pickPair r.1.1 r.1.2 r.2) :=
    ComputableInPolyTime.ite
      ((pgetD hL2 (pmul (pconst 2) psnd)).and (pnatEq hel2 (pfst.comp psnd)))
      ((pgetD hL2 (padd (pmul (pconst 2) psnd) (pconst 1))).comp
        computableInPolyTime_list_encodeBool_to_list)
      (pconst [])
  have hchunk : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : List Bool × ℕ ↦ (List.range (q.1.length / 2)).flatMap (pickPair q.1 q.2)) :=
    (pfst.comp hhalf).build_flatMap_bool hpick
  exact (hbound.build_bitChunks hchunk).of_eq fun _ ↦ rfl

private theorem pdecode {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ decodeBitChunks (f x)) :=
  hf.comp computableInPolyTime_decodeBitChunks

/-! ### Section 2: Capped Unary Powers, Variable Decoding, and Polish Tag Classifiers -/

/-- Capped unary exponentiation computing `min cap (base ^ exp)` via iterative capped product. -/
def powCap (cap base : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => min cap (powCap cap base e * base)

/-- Definitional unfolding of `PaperLib.GuardedFragment.powCap`. -/
theorem powCap_def (cap base exp : ℕ) :
    powCap cap base exp = match exp with
      | 0 => 1
      | e + 1 => min cap (powCap cap base e * base) := by
  cases exp with
  | zero | succ _ => rfl

/-- `powCap cap base 0 = 1`. -/
@[simp]
theorem powCap_zero (cap base : ℕ) : powCap cap base 0 = 1 := by rfl

/-- `powCap cap base exp ≤ cap + 1` unconditionally for all inputs. -/
theorem powCap_le {cap base exp : ℕ} : powCap cap base exp ≤ cap + 1 := by
  cases exp with
  | zero => simp
  | succ e =>
    dsimp only [powCap]
    have hm : min cap (powCap cap base e * base) ≤ cap := Nat.min_le_left _ _
    omega

/-- Whenever `base ^ exp ≤ cap`, `powCap cap base exp = base ^ exp`. -/
theorem powCap_eq_pow {cap base exp : ℕ} (hle : base ^ exp ≤ cap) :
    powCap cap base exp = base ^ exp := by
  by_cases hb : base = 0
  · subst hb
    cases exp with
    | zero => rfl
    | succ e =>
      dsimp only [powCap]
      rw [Nat.mul_zero, Nat.min_eq_right (Nat.zero_le _), zero_pow (Nat.succ_ne_zero e)]
  · have hpos : 1 ≤ base := Nat.pos_of_ne_zero hb
    induction exp with
    | zero => rfl
    | succ e ih =>
      have hprev : base ^ e ≤ cap :=
        (Nat.le_mul_of_pos_right _ hpos).trans (by rwa [← pow_succ])
      dsimp only [powCap]
      rw [ih hprev, ← pow_succ, Nat.min_eq_right hle]

/-- `powCap` is computable in polynomial time on unary triples `(cap, (base, exp))`. -/
theorem computableInPolyTime_powCap :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)) unaryUnit
      (fun q ↦ powCap q.1 q.2.1 q.2.2) := by
  let enc3 := encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)
  let encS := encodeProdList (encodeProdList enc3 unaryUnit) (id : List Bool → List Bool)
  let init : ℕ × (ℕ × ℕ) → List Bool := fun _ ↦ [true]
  let step : ((ℕ × (ℕ × ℕ)) × ℕ) × List Bool → List Bool := fun r ↦
    List.replicate (min r.1.1.1 (r.2.length * r.1.1.2.1)) true
  have hcap : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have hbase : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.2.1) :=
    ((pfst.comp pfst).comp psnd).comp pfst
  have hcur : ComputableInPolyTime encS unaryUnit (fun r ↦ r.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ((pmin hcap (pmul hcur hbase)).prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hinv : ∀ q j, iterUnary step init q j = List.replicate (powCap q.1 q.2.1 j) true := by
    intro q j
    induction j with
    | zero => simp [init]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [List.length_replicate]
      rfl
  have hiter := (psnd.comp psnd).iterate_unary (ea := enc3) (init := init) (step := step)
    (pconst [true]) hstep (Polynomial.X + Polynomial.C 1) fun ⟨cap, base, exp⟩ j _ ↦ by
      rw [hinv (cap, (base, exp)) j, List.length_replicate]
      simp only [enc3, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, length_unaryUnit]
      have hp := powCap_le (cap := cap) (base := base) (exp := j)
      omega
  exact (hiter.comp (computableInPolyTime_length id)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv q q.2.2, List.length_replicate]

/-- Bounded unary decoder recovering `m < k` from `encodeBinaryNat m`. -/
def decodeVarLt (k : ℕ) (bs : List Bool) : ℕ :=
  ((List.range k).filter fun v ↦
    (List.range k).any fun w ↦ (bs == encodeBinaryNat w) && (if v < w then true else false)).length

/-- Definitional unfolding of `PaperLib.GuardedFragment.decodeVarLt`. -/
theorem decodeVarLt_def (k : ℕ) (bs : List Bool) :
    decodeVarLt k bs =
      ((List.range k).filter fun v ↦
        (List.range k).any fun w ↦
          (bs == encodeBinaryNat w) && (if v < w then true else false)).length := by rfl

/-- `decodeVarLt 0 bs = 0`. -/
@[simp]
theorem decodeVarLt_zero (bs : List Bool) : decodeVarLt 0 bs = 0 := by rfl

private theorem count_range_lt_self {k m : ℕ} (hmk : m ≤ k) :
    ((List.range k).filter fun v ↦ if v < m then true else false).length = m := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ k ih =>
    by_cases h : m ≤ k
    · have hnot : ¬ (k < m) := by omega
      simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, hnot, ↓reduceIte]
      simpa using ih h
    · obtain rfl : m = k + 1 := by omega
      rw [List.filter_eq_self.mpr fun v hv ↦ by
        have hvk := List.mem_range.mp hv
        simp [hvk] ]
      exact List.length_range

/-- Whenever `m < k`, `decodeVarLt k (encodeBinaryNat m) = m`. -/
theorem decodeVarLt_encodeBinaryNat {k m : ℕ} (hmk : m < k) :
    decodeVarLt k (encodeBinaryNat m) = m := by
  rw [decodeVarLt]
  have hcongr : List.filter (fun v ↦ (List.range k).any fun w ↦
      (encodeBinaryNat m == encodeBinaryNat w) && (if v < w then true else false)) (List.range k) =
      List.filter (fun v ↦ if v < m then true else false) (List.range k) :=
    List.filter_congr fun v _ ↦ by
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · rintro ⟨w, _, hw⟩
        rw [Bool.and_eq_true, beq_iff_eq] at hw
        have hmw := encodeBinaryNat_injective hw.1
        subst hmw
        exact hw.2
      · intro hvm
        refine ⟨m, List.mem_range.mpr hmk, ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨beq_self_eq_true _, hvm⟩
  rw [hcongr]
  exact count_range_lt_self (Nat.le_of_lt hmk)

/-- `decodeVarLt` is computable in polynomial time on `(k, bs)`. -/
theorem computableInPolyTime_decodeVarLt :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ decodeVarLt p.1 p.2) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hbs2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hany : ComputableInPolyTime enc1 encodeBool (fun q ↦
      (List.range q.1.1).any fun w ↦
        (q.1.2 == encodeBinaryNat w) && (if q.2 < w then true else false)) :=
    hk1.exists_lt ((plstEq hbs2 (pu2b psnd)).and (pltIf hv2 psnd))
  exact pfst.count_lt hany

/-- 3-bit Polish tag test `[false, false, true]` for `.rel` tokens. -/
def isRelTok (tok : List Bool) : Bool := !tok.getD 0 false && !tok.getD 1 false && tok.getD 2 false

/-- Definitional unfolding of `PaperLib.GuardedFragment.isRelTok`. -/
theorem isRelTok_def (tok : List Bool) :
    isRelTok tok = (!tok.getD 0 false && !tok.getD 1 false && tok.getD 2 false) := by rfl

/-- 3-bit Polish tag test `[false, true, false]` for `.not` tokens. -/
def isNotTok (tok : List Bool) : Bool := !tok.getD 0 false && tok.getD 1 false && !tok.getD 2 false

/-- Definitional unfolding of `PaperLib.GuardedFragment.isNotTok`. -/
theorem isNotTok_def (tok : List Bool) :
    isNotTok tok = (!tok.getD 0 false && tok.getD 1 false && !tok.getD 2 false) := by rfl

/-- 3-bit Polish tag test `[false, true, true]` for `.and` tokens. -/
def isAndTok (tok : List Bool) : Bool := !tok.getD 0 false && tok.getD 1 false && tok.getD 2 false

/-- Definitional unfolding of `PaperLib.GuardedFragment.isAndTok`. -/
theorem isAndTok_def (tok : List Bool) :
    isAndTok tok = (!tok.getD 0 false && tok.getD 1 false && tok.getD 2 false) := by rfl

/-- 3-bit Polish tag test `[true, false, false]` for `.existsGuarded` tokens. -/
def isExTok (tok : List Bool) : Bool := tok.getD 0 false && !tok.getD 1 false && !tok.getD 2 false

/-- Definitional unfolding of `PaperLib.GuardedFragment.isExTok`. -/
theorem isExTok_def (tok : List Bool) :
    isExTok tok = (tok.getD 0 false && !tok.getD 1 false && !tok.getD 2 false) := by rfl

/-- Tag evaluation on `b₀ :: b₁ :: b₂ :: rest` for `isRelTok`. -/
@[simp] theorem isRelTok_cons3 (b₀ b₁ b₂ : Bool) (rest : List Bool) :
    isRelTok (b₀ :: b₁ :: b₂ :: rest) = (!b₀ && !b₁ && b₂) := by rfl

/-- Tag evaluation on `b₀ :: b₁ :: b₂ :: rest` for `isNotTok`. -/
@[simp] theorem isNotTok_cons3 (b₀ b₁ b₂ : Bool) (rest : List Bool) :
    isNotTok (b₀ :: b₁ :: b₂ :: rest) = (!b₀ && b₁ && !b₂) := by rfl

/-- Tag evaluation on `b₀ :: b₁ :: b₂ :: rest` for `isAndTok`. -/
@[simp] theorem isAndTok_cons3 (b₀ b₁ b₂ : Bool) (rest : List Bool) :
    isAndTok (b₀ :: b₁ :: b₂ :: rest) = (!b₀ && b₁ && b₂) := by rfl

/-- Tag evaluation on `b₀ :: b₁ :: b₂ :: rest` for `isExTok`. -/
@[simp] theorem isExTok_cons3 (b₀ b₁ b₂ : Bool) (rest : List Bool) :
    isExTok (b₀ :: b₁ :: b₂ :: rest) = (b₀ && !b₁ && !b₂) := by rfl

private theorem pIsRel {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isRelTok (f x)) :=
  ((pgetD hf (pconst 0)).not.and (pgetD hf (pconst 1)).not).and (pgetD hf (pconst 2))

private theorem pIsNot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isNotTok (f x)) :=
  ((pgetD hf (pconst 0)).not.and (pgetD hf (pconst 1))).and (pgetD hf (pconst 2)).not

private theorem pIsAnd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isAndTok (f x)) :=
  ((pgetD hf (pconst 0)).not.and (pgetD hf (pconst 1))).and (pgetD hf (pconst 2))

private theorem pIsEx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isExTok (f x)) :=
  ((pgetD hf (pconst 0)).and (pgetD hf (pconst 1)).not).and (pgetD hf (pconst 2)).not

private theorem getD_eq_drop_headD {α : Type*} :
    ∀ (i : ℕ) (L : List α) (d : α), L.getD i d = (L.drop i).headD d
  | 0, [], _ | 0, _ :: _, _ | _ + 1, [], _ => rfl
  | i + 1, _ :: xs, d => getD_eq_drop_headD i xs d

/-- Token `i < (subformulas φ₀).length` of `GFFormula.encodeTokens φ₀` equals the head token of
`(subformulas φ₀).getD i .top`. -/
theorem encodeTokens_getD_eq_head {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) {i : ℕ}
    (hi : i < (subformulas φ₀).length) :
    (GFFormula.encodeTokens φ₀).getD i [] =
      (GFFormula.encodeTokens ((subformulas φ₀).getD i .top)).headD [] := by
  obtain ⟨_, _, hdrop⟩ := subformulas_slice_and_encodeTokens_drop φ₀ hi
  rw [getD_eq_drop_headD, hdrop]
  cases (subformulas φ₀).getD i .top with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => simp

private theorem getD_map_finRange {k : ℕ} {α : Type*} (f : Fin k → α) (d : α) (v : Fin k) :
    ((List.finRange k).map f).getD v.1 d = f v := by
  have hv : v.1 < (List.finRange k).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv,
    List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, Option.getD_some]

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hiR : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiR,
    List.getElem_range, Option.map_some, Option.getD_some]

private theorem getD_head4 {α : Type*} (a b c d x : α) : [a, b, c, d].getD 0 x = a := rfl

/-- Decoded payload of the head token of `.rel r ts`. -/
theorem rel_head_payload {k n : ℕ} (r : ℕ) (ts : Fin n → Fin k) :
    decodeBitChunks
        ((GFFormula.encodeTokens
          (GFFormula.rel (L := GFArityLang) r ts)).headD []).tail.tail.tail =
      [encodeBinaryNat n, encodeBinaryNat r] ++
        (List.finRange n).map (fun m ↦ encodeBinaryNat (ts m).1) := by
  rw [GFFormula.encodeTokens_rel]
  simp only [List.headD_cons, List.cons_append, List.nil_append, List.tail_cons,
    decodeBitChunks_encodeBitChunks]

/-- Decoded `Y`-mask, guard relation bits, and guard tuple chunks from the head token of
`.existsGuarded Y G χ`. -/
theorem ex_head_payload {k : ℕ} (Y : Finset (Fin k)) (G : GFGuard GFArityLang (Fin k))
    (χ : GFFormula GFArityLang (Fin k)) :
    (∀ v : Fin k,
      ((decodeBitChunks
        ((GFFormula.encodeTokens
          (GFFormula.existsGuarded Y G χ)).headD []).tail.tail.tail).getD 0 []).getD
          v.1 false = if v ∈ Y then true else false) ∧
    (decodeBitChunks
      ((GFFormula.encodeTokens
        (GFFormula.existsGuarded Y G χ)).headD []).tail.tail.tail).getD 2 [] =
      encodeBinaryNat G.R ∧
    decodeBitChunks
      ((decodeBitChunks
        ((GFFormula.encodeTokens
          (GFFormula.existsGuarded Y G χ)).headD []).tail.tail.tail).getD 3 []) =
      (List.finRange G.n).map (fun m ↦ encodeBinaryNat (G.ts m).1) := by
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [GFFormula.encodeTokens_existsGuarded]
    simp only [List.headD_cons, List.cons_append, List.nil_append, List.tail_cons,
      decodeBitChunks_encodeBitChunks]
    rw [getD_head4, getD_map_finRange _ _ v]
    by_cases hvY : v ∈ Y
    · simp [hvY]
    · simp [hvY]
  · rw [GFFormula.encodeTokens_existsGuarded]
    simp only [List.headD_cons, List.cons_append, List.nil_append, List.tail_cons,
      decodeBitChunks_encodeBitChunks]
    rfl
  · rw [GFFormula.encodeTokens_existsGuarded]
    simp only [List.headD_cons, List.cons_append, List.nil_append, List.tail_cons,
      decodeBitChunks_encodeBitChunks]
    change decodeBitChunks (encodeBitChunks _) = _
    exact decodeBitChunks_encodeBitChunks _

/-! ### Section 3: Subtree-Length Scanning and Bottom-Up Free-Variable Tabulation -/

/-- One Polish arity-balance transition step `[need, len]` starting at token offset `start`. -/
def scanStep (toks : List (List Bool)) (start : ℕ)
    (st : List (List Bool)) : List (List Bool) :=
  let need := (st.getD 0 []).length
  let len := (st.getD 1 []).length
  if need == 0 then
    [ [], List.replicate len true ]
  else
    let tok := toks.getD (start + len) []
    let need' :=
      if isAndTok tok then need + 1
      else if isNotTok tok || isExTok tok then need
      else need - 1
    [ List.replicate need' true, List.replicate (len + 1) true ]

/-- Definitional unfolding of `PaperLib.GuardedFragment.scanStep`. -/
theorem scanStep_def (toks : List (List Bool)) (start : ℕ) (st : List (List Bool)) :
    scanStep toks start st =
      let need := (st.getD 0 []).length
      let len := (st.getD 1 []).length
      if need == 0 then [ [], List.replicate len true ]
      else
        let tok := toks.getD (start + len) []
        let need' := if isAndTok tok then need + 1
          else if isNotTok tok || isExTok tok then need else need - 1
        [ List.replicate need' true, List.replicate (len + 1) true ] := by rfl

/-- Linear stack-depth scanner returning the Polish token length of the subtree rooted at `start`.
-/
def leftSubtreeLen (toks : List (List Bool)) (start : ℕ) : ℕ :=
  (((scanStep toks start)^[toks.length] [ [true], [] ]).getD 1 []).length

/-- Definitional unfolding of `PaperLib.GuardedFragment.leftSubtreeLen`. -/
theorem leftSubtreeLen_def (toks : List (List Bool)) (start : ℕ) :
    leftSubtreeLen toks start =
      (((scanStep toks start)^[toks.length] [ [true], [] ]).getD 1 []).length := by rfl

/-- `leftSubtreeLen [] start = 0`. -/
@[simp]
theorem leftSubtreeLen_nil (start : ℕ) : leftSubtreeLen [] start = 0 := by rfl

private theorem getD_pair (x y : List Bool) :
    [x, y].getD 0 [] = x ∧ [x, y].getD 1 [] = y := ⟨rfl, rfl⟩

private theorem scanStep_step_pos (toks : List (List Bool)) (start need off : ℕ) :
    scanStep toks start [ List.replicate (need + 1) true, List.replicate off true ] =
      let tok := toks.getD (start + off) []
      let need' :=
        if isAndTok tok then need + 2
        else if isNotTok tok || isExTok tok then need + 1
        else need
      [ List.replicate need' true, List.replicate (off + 1) true ] := by
  unfold scanStep
  rw [(getD_pair _ _).1, (getD_pair _ _).2, List.length_replicate, List.length_replicate]
  rfl

private theorem scanStep_zero (toks : List (List Bool)) (start len : ℕ) :
    ∀ s, (scanStep toks start)^[s] [ [], List.replicate len true ] =
      [ [], List.replicate len true ]
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply]
    have hstep : scanStep toks start [ [], List.replicate len true ] =
        [ [], List.replicate len true ] := by
      unfold scanStep
      rw [(getD_pair _ _).1, (getD_pair _ _).2, List.length_nil, List.length_replicate]
      rfl
    rw [hstep]
    exact scanStep_zero toks start len s

private theorem scanStep_encodeTokens {k : ℕ} :
    ∀ (ψ : GFFormula GFArityLang (Fin k)) (toks rest : List (List Bool)) (start off need : ℕ),
      toks.drop (start + off) = GFFormula.encodeTokens ψ ++ rest →
      (scanStep toks start)^[(GFFormula.encodeTokens ψ).length]
        [ List.replicate (need + 1) true, List.replicate off true ] =
      [ List.replicate need true, List.replicate (off + (GFFormula.encodeTokens ψ).length) true ]
  | .top, toks, rest, start, off, need, hdrop => by
    have htok : toks.getD (start + off) [] = [false, false, false] := by
      rw [getD_eq_drop_headD, hdrop]
      simp
    rw [GFFormula.encodeTokens_top, List.length_singleton, Function.iterate_one, scanStep_step_pos]
    dsimp only
    rw [htok]
    simp
  | .rel (n := n) r ts, toks, rest, start, off, need, hdrop => by
    have htok : toks.getD (start + off) [] =
        [false, false, true] ++ encodeBitChunks ([encodeBinaryNat n, encodeBinaryNat r] ++
          (List.finRange n).map fun j ↦ encodeBinaryNat (ts j).1) := by
      rw [getD_eq_drop_headD, hdrop]
      simp
    rw [GFFormula.encodeTokens_rel, List.length_singleton, Function.iterate_one, scanStep_step_pos]
    dsimp only
    rw [htok]
    simp
  | .not χ, toks, rest, start, off, need, hdrop => by
    have htok : toks.getD (start + off) [] = [false, true, false] := by
      rw [getD_eq_drop_headD, hdrop]
      simp
    have hdrop' : toks.drop (start + (off + 1)) = GFFormula.encodeTokens χ ++ rest := by
      rw [show start + (off + 1) = (start + off) + 1 by omega, ← List.drop_drop, hdrop]
      simp
    rw [GFFormula.encodeTokens_not, List.length_cons, Function.iterate_succ_apply,
      scanStep_step_pos]
    have h1 : [List.replicate (if isAndTok (toks.getD (start + off) []) then need + 2
        else if isNotTok (toks.getD (start + off) []) || isExTok (toks.getD (start + off) [])
          then need + 1 else need) true, List.replicate (off + 1) true] =
        [List.replicate (need + 1) true, List.replicate (off + 1) true] := by
      rw [htok]
      simp
    rw [h1, scanStep_encodeTokens χ toks rest start (off + 1) need hdrop',
      show off + 1 + (GFFormula.encodeTokens χ).length =
        off + ((GFFormula.encodeTokens χ).length + 1) by omega]
  | .existsGuarded Y G χ, toks, rest, start, off, need, hdrop => by
    have htok_eq : toks.getD (start + off) [] =
        (GFFormula.encodeTokens (.existsGuarded Y G χ)).headD [] := by
      rw [getD_eq_drop_headD, hdrop, GFFormula.encodeTokens_existsGuarded]
      rfl
    have htag : isAndTok (toks.getD (start + off) []) = false ∧
        isNotTok (toks.getD (start + off) []) = false ∧
        isExTok (toks.getD (start + off) []) = true := by
      rw [htok_eq, GFFormula.encodeTokens_existsGuarded]
      simp
    have hdrop' : toks.drop (start + (off + 1)) = GFFormula.encodeTokens χ ++ rest := by
      rw [show start + (off + 1) = (start + off) + 1 by omega, ← List.drop_drop, hdrop,
        GFFormula.encodeTokens_existsGuarded]
      rfl
    rw [GFFormula.encodeTokens_existsGuarded, List.length_cons, Function.iterate_succ_apply,
      scanStep_step_pos]
    have h1 : [List.replicate (if isAndTok (toks.getD (start + off) []) then need + 2
        else if isNotTok (toks.getD (start + off) []) || isExTok (toks.getD (start + off) [])
          then need + 1 else need) true, List.replicate (off + 1) true] =
        [List.replicate (need + 1) true, List.replicate (off + 1) true] := by
      rw [htag.1, htag.2.1, htag.2.2]
      simp
    rw [h1, scanStep_encodeTokens χ toks rest start (off + 1) need hdrop',
      show off + 1 + (GFFormula.encodeTokens χ).length =
        off + ((GFFormula.encodeTokens χ).length + 1) by omega]
  | .and χ₁ χ₂, toks, rest, start, off, need, hdrop => by
    have htok : toks.getD (start + off) [] = [false, true, true] := by
      rw [getD_eq_drop_headD, hdrop]
      simp
    have hdrop₁ : toks.drop (start + (off + 1)) =
        GFFormula.encodeTokens χ₁ ++ (GFFormula.encodeTokens χ₂ ++ rest) := by
      rw [show start + (off + 1) = (start + off) + 1 by omega, ← List.drop_drop, hdrop]
      simp [List.append_assoc]
    have hdrop₂ : toks.drop (start + (off + 1 + (GFFormula.encodeTokens χ₁).length)) =
        GFFormula.encodeTokens χ₂ ++ rest := by
      have hd := congrArg (List.drop (GFFormula.encodeTokens χ₁).length) hdrop₁
      rw [List.drop_drop, show start + (off + 1) + (GFFormula.encodeTokens χ₁).length =
        start + (off + 1 + (GFFormula.encodeTokens χ₁).length) by omega, List.drop_left] at hd
      exact hd
    have hlen : (GFFormula.encodeTokens (.and χ₁ χ₂)).length =
        ((GFFormula.encodeTokens χ₂).length + (GFFormula.encodeTokens χ₁).length) + 1 := by
      simp only [GFFormula.encodeTokens_and, List.length_cons, List.length_append]
      omega
    rw [hlen, Function.iterate_succ_apply, Function.iterate_add_apply, scanStep_step_pos]
    have h1 : [List.replicate (if isAndTok (toks.getD (start + off) []) then need + 2
        else if isNotTok (toks.getD (start + off) []) || isExTok (toks.getD (start + off) [])
          then need + 1 else need) true, List.replicate (off + 1) true] =
        [List.replicate ((need + 1) + 1) true, List.replicate (off + 1) true] := by
      rw [htok]
      simp
    rw [h1, scanStep_encodeTokens χ₁ toks (GFFormula.encodeTokens χ₂ ++ rest) start (off + 1)
      (need + 1) hdrop₁, scanStep_encodeTokens χ₂ toks rest start
      (off + 1 + (GFFormula.encodeTokens χ₁).length) need hdrop₂]
    congr 2
    congr 1
    omega

/-- At any `.and χ₁ χ₂` node `i < (subformulas φ₀).length`,
`leftSubtreeLen (GFFormula.encodeTokens φ₀) (i + 1)` equals `(subformulas χ₁).length`. -/
theorem leftSubtreeLen_eq {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) {i : ℕ}
    {χ₁ χ₂ : GFFormula GFArityLang (Fin k)} (hi : i < (subformulas φ₀).length)
    (hψ : (subformulas φ₀).getD i .top = .and χ₁ χ₂) :
    leftSubtreeLen (GFFormula.encodeTokens φ₀) (i + 1) = (subformulas χ₁).length := by
  obtain ⟨hi1, hch1, _, _⟩ := (subformulas_children φ₀ hi).2.2 χ₁ χ₂ hψ
  obtain ⟨hb1, _, hdrop1⟩ := subformulas_slice_and_encodeTokens_drop φ₀ hi1
  rw [hch1] at hb1 hdrop1
  have hM := length_subformulas_eq_length_encodeTokens φ₀
  have hL1 := length_subformulas_eq_length_encodeTokens χ₁
  change (((scanStep (GFFormula.encodeTokens φ₀) (i + 1))^[(GFFormula.encodeTokens φ₀).length]
    [ [true], [] ]).getD 1 []).length = (subformulas χ₁).length
  rw [show (GFFormula.encodeTokens φ₀).length =
    ((GFFormula.encodeTokens φ₀).length - (GFFormula.encodeTokens χ₁).length) +
      (GFFormula.encodeTokens χ₁).length by omega,
    Function.iterate_add_apply]
  have hrun := scanStep_encodeTokens χ₁ (GFFormula.encodeTokens φ₀)
    ((GFFormula.encodeTokens φ₀).drop (i + 1 + (subformulas χ₁).length)) (i + 1) 0 0
    (by simpa using hdrop1)
  simp only [List.replicate, Nat.zero_add] at hrun
  rw [hrun, scanStep_zero, (getD_pair _ _).2, List.length_replicate, hL1]

private theorem scanStep_bounds (toks : List (List Bool)) (start : ℕ) :
    ∀ j, ∃ a b, (scanStep toks start)^[j] [ [true], [] ] =
      [ List.replicate a true, List.replicate b true ] ∧ a ≤ j + 1 ∧ b ≤ j
  | 0 => ⟨1, 0, rfl, le_rfl, le_rfl⟩
  | j + 1 => by
    obtain ⟨a, b, heq, ha, hb⟩ := scanStep_bounds toks start j
    rw [Function.iterate_succ_apply', heq]
    unfold scanStep
    rw [(getD_pair _ _).1, (getD_pair _ _).2, List.length_replicate, List.length_replicate]
    dsimp only
    by_cases ha0 : (a == 0) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ha0)]
      exact ⟨0, b, rfl, by omega, by omega⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha0 h)]
      refine ⟨_, b + 1, rfl, ?_, by omega⟩
      by_cases h1 : isAndTok (toks.getD (start + b) []) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
        by_cases h2 : (isNotTok (toks.getD (start + b) []) ||
            isExTok (toks.getD (start + b) [])) = true
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
          omega

/-- `leftSubtreeLen` is computable in polynomial time on `(toks, start)`. -/
theorem computableInPolyTime_leftSubtreeLen :
    ComputableInPolyTime (encodeProdList encodeBitChunks unaryUnit) unaryUnit
      (fun p ↦ leftSubtreeLen p.1 p.2) := by
  let enc0 := encodeProdList encodeBitChunks unaryUnit
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let init : List (List Bool) × ℕ → List Bool := fun _ ↦ encodeBitChunks [ [true], [] ]
  let step : ((List (List Bool) × ℕ) × ℕ) × List Bool → List Bool := fun r ↦
    encodeBitChunks (scanStep r.1.1.1 r.1.1.2 (decodeBitChunks r.2))
  have hst : ComputableInPolyTime encS encodeBitChunks (fun r ↦ decodeBitChunks r.2) :=
    pdecode psnd
  have hneed : ComputableInPolyTime encS unaryUnit
      (fun r ↦ ((decodeBitChunks r.2).getD 0 []).length) :=
    (pchunkGetD hst (pconst 0)).comp (computableInPolyTime_length id)
  have hlen : ComputableInPolyTime encS unaryUnit
      (fun r ↦ ((decodeBitChunks r.2).getD 1 []).length) :=
    (pchunkGetD hst (pconst 1)).comp (computableInPolyTime_length id)
  have htok : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun r ↦ r.1.1.1.getD (r.1.1.2 + ((decodeBitChunks r.2).getD 1 []).length) []) :=
    pchunkGetD ((pfst.comp pfst).comp pfst) (padd ((pfst.comp pfst).comp psnd) hlen)
  have hneed' : ComputableInPolyTime encS unaryUnit _ :=
    ComputableInPolyTime.ite (pIsAnd htok) (padd hneed (pconst 1))
      (ComputableInPolyTime.ite ((pIsNot htok).or (pIsEx htok)) hneed (psub hneed (pconst 1)))
  let mkPair {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ encodeBitChunks [ List.replicate (f x) true, List.replicate (g x) true ]) :=
    ((((hf.prodMk (pconst true)).comp computableInPolyTime_list_replicate).prodMk
      ((((hg.prodMk (pconst true)).comp computableInPolyTime_list_replicate).prodMk
        (pconst [])).comp computableInPolyTime_bitChunks_cons)).comp
      computableInPolyTime_bitChunks_cons).comp encBitChunksPoly
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite (pnatEq hneed (pconst 0))
      (mkPair (pconst 0) hlen) (mkPair hneed' (padd hlen (pconst 1)))).of_eq fun r ↦ by
      dsimp only [step, scanStep]
      by_cases h0 : (((decodeBitChunks r.2).getD 0 []).length == 0) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)]
        rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]
  have hinv : ∀ p j, iterUnary step init p j =
      encodeBitChunks ((scanStep p.1 p.2)^[j] [ [true], [] ]) := by
    intro p j
    induction j with
    | zero => simp [init]
    | succ j ih =>
      rw [iterUnary_succ, ih, Function.iterate_succ_apply']
      dsimp only [step]
      rw [decodeBitChunks_encodeBitChunks]
  have hiter := (pchunkLen pfst).iterate_unary (ea := enc0) (init := init) (step := step)
    (pconst (encodeBitChunks [ [true], [] ])) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) fun ⟨toks, start⟩ j hj ↦ by
      dsimp only at hj
      rw [hinv (toks, start) j]
      obtain ⟨a, b, heq, ha, hb⟩ := scanStep_bounds toks start j
      rw [heq, length_encodeBitChunks_cons, length_encodeBitChunks_cons, encodeBitChunks_nil]
      simp only [List.length_replicate, List.length_nil, enc0, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, length_encodeProdList,
        length_unaryUnit]
      have htl := length_le_length_encodeBitChunks toks
      omega
  exact ((pchunkGetD (pdecode hiter) (pconst 1)).comp (computableInPolyTime_length id)).of_eq
    fun ⟨toks, start⟩ ↦ by
      dsimp only [Function.comp_apply, id_eq]
      change (((decodeBitChunks (iterUnary step init (toks, start) toks.length)).getD 1
        []).length) = (((scanStep toks start)^[toks.length] [ [true], [] ]).getD 1 []).length
      rw [hinv (toks, start) toks.length, decodeBitChunks_encodeBitChunks]

/-- Single-entry free-variable bitmask recurrence at token index `i` over table `tbl`. -/
def fvMaskAt (k : ℕ) (toks : List (List Bool)) (i : ℕ)
    (tbl : List (List Bool)) : List Bool :=
  let tok := toks.getD i []
  if isRelTok tok then
    let rc := decodeBitChunks tok.tail.tail.tail
    (List.range k).map fun v ↦
      (List.range (rc.length - 2)).any fun j ↦ rc.getD (j + 2) [] == encodeBinaryNat v
  else if isNotTok tok then
    (List.range k).map fun v ↦ (tbl.getD (i + 1) []).getD v false
  else if isAndTok tok then
    let rIdx := i + 1 + leftSubtreeLen toks (i + 1)
    (List.range k).map fun v ↦
      (tbl.getD (i + 1) []).getD v false || (tbl.getD rIdx []).getD v false
  else if isExTok tok then
    let ec := decodeBitChunks tok.tail.tail.tail
    let yMask := ec.getD 0 []
    let gTs := decodeBitChunks (ec.getD 3 [])
    (List.range k).map fun v ↦
      ((List.range gTs.length).any (fun j ↦ gTs.getD j [] == encodeBinaryNat v) ||
        (tbl.getD (i + 1) []).getD v false) && !(yMask.getD v false)
  else
    List.replicate k false

/-- Definitional unfolding of `PaperLib.GuardedFragment.fvMaskAt`. -/
theorem fvMaskAt_def (k : ℕ) (toks : List (List Bool)) (i : ℕ) (tbl : List (List Bool)) :
    fvMaskAt k toks i tbl =
      let tok := toks.getD i []
      if isRelTok tok then
        let rc := decodeBitChunks tok.tail.tail.tail
        (List.range k).map fun v ↦
          (List.range (rc.length - 2)).any fun j ↦ rc.getD (j + 2) [] == encodeBinaryNat v
      else if isNotTok tok then
        (List.range k).map fun v ↦ (tbl.getD (i + 1) []).getD v false
      else if isAndTok tok then
        let rIdx := i + 1 + leftSubtreeLen toks (i + 1)
        (List.range k).map fun v ↦
          (tbl.getD (i + 1) []).getD v false || (tbl.getD rIdx []).getD v false
      else if isExTok tok then
        let ec := decodeBitChunks tok.tail.tail.tail
        let yMask := ec.getD 0 []
        let gTs := decodeBitChunks (ec.getD 3 [])
        (List.range k).map fun v ↦
          ((List.range gTs.length).any (fun j ↦ gTs.getD j [] == encodeBinaryNat v) ||
            (tbl.getD (i + 1) []).getD v false) && !(yMask.getD v false)
      else List.replicate k false := by rfl

private def fvMaskStep (k : ℕ) (toks : List (List Bool)) (stepIdx : ℕ)
    (tbl : List (List Bool)) : List (List Bool) :=
  let i := toks.length - 1 - stepIdx
  tbl.set i (fvMaskAt k toks i tbl)

private def fvTableAux (k : ℕ) (toks : List (List Bool)) : ℕ → List (List Bool)
  | 0 => (List.range toks.length).map fun _ ↦ List.replicate k false
  | s + 1 => fvMaskStep k toks s (fvTableAux k toks s)

/-- Bottom-up `M × k` bitmask table of subformula free variables computed from Polish tokens. -/
def fvTable (k : ℕ) (toks : List (List Bool)) : List (List Bool) :=
  Nat.rec ((List.range toks.length).map fun _ ↦ List.replicate k false)
    (fun stepIdx tbl ↦
      let i := toks.length - 1 - stepIdx
      tbl.set i (fvMaskAt k toks i tbl))
    toks.length

/-- Definitional unfolding of `PaperLib.GuardedFragment.fvTable`. -/
theorem fvTable_def (k : ℕ) (toks : List (List Bool)) :
    fvTable k toks =
      Nat.rec ((List.range toks.length).map fun _ ↦ List.replicate k false)
        (fun stepIdx tbl ↦
          let i := toks.length - 1 - stepIdx
          tbl.set i (fvMaskAt k toks i tbl))
        toks.length := by rfl

/-- `fvTable k [] = []`. -/
@[simp]
theorem fvTable_nil (k : ℕ) : fvTable k [] = [] := by rfl

private theorem fvTable_eq_aux (k : ℕ) (toks : List (List Bool)) :
    fvTable k toks = fvTableAux k toks toks.length := by
  have hrec : ∀ m, Nat.rec ((List.range toks.length).map fun _ ↦ List.replicate k false)
      (fun stepIdx tbl ↦
        let i := toks.length - 1 - stepIdx
        tbl.set i (fvMaskAt k toks i tbl)) m = fvTableAux k toks m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [fvTableAux]
      rw [← ih]
      rfl
  exact hrec toks.length

/-- `fvMaskAt k toks i tbl` always has length `k`. -/
@[simp]
theorem length_fvMaskAt (k : ℕ) (toks : List (List Bool)) (i : ℕ)
    (tbl : List (List Bool)) : (fvMaskAt k toks i tbl).length = k := by
  unfold fvMaskAt
  dsimp only
  by_cases h1 : isRelTok (toks.getD i []) = true
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
    by_cases h2 : isNotTok (toks.getD i []) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
      by_cases h3 : isAndTok (toks.getD i []) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h3)]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h)]
        by_cases h4 : isExTok (toks.getD i []) = true
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h4)]
          simp
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h4 h)]
          exact List.length_replicate

private theorem length_encodeBitChunks_uniform {k : ℕ} :
    ∀ (L : List (List Bool)), (∀ bs ∈ L, bs.length = k) →
      (encodeBitChunks L).length = L.length * (2 * k + 2)
  | [], _ => by simp
  | bs :: xss, h => by
    rw [length_encodeBitChunks_cons, h bs List.mem_cons_self,
      length_encodeBitChunks_uniform xss fun u hu ↦ h u (List.mem_cons_of_mem _ hu),
      List.length_cons]
    nlinarith

private theorem fvTableAux_shape (k : ℕ) (toks : List (List Bool)) :
    ∀ j, (fvTableAux k toks j).length = toks.length ∧
      ∀ bs ∈ fvTableAux k toks j, bs.length = k
  | 0 => ⟨by simp [fvTableAux], fun bs hbs ↦ by
      simp only [fvTableAux, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      exact List.length_replicate⟩
  | j + 1 => by
    obtain ⟨hl, hm⟩ := fvTableAux_shape k toks j
    refine ⟨List.length_set.trans hl, fun bs hbs ↦ ?_⟩
    rcases List.mem_or_eq_of_mem_set hbs with hmem | rfl
    · exact hm bs hmem
    · exact length_fvMaskAt k toks _ _

/-- `fvTable` is computable in polynomial time on `(k, toks)`. -/
theorem computableInPolyTime_fvTable :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBitChunks) encodeBitChunks
      (fun p ↦ fvTable p.1 p.2) := by
  let enc0 := encodeProdList unaryUnit encodeBitChunks
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let init : ℕ × List (List Bool) → List Bool := fun p ↦
    encodeBitChunks ((List.range p.2.length).map fun _ ↦ List.replicate p.1 false)
  let step : ((ℕ × List (List Bool)) × ℕ) × List Bool → List Bool := fun r ↦
    encodeBitChunks (fvMaskStep r.1.1.1 r.1.1.2 r.1.2 (decodeBitChunks r.2))
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool) init :=
    ((pchunkLen psnd).build_bitChunks
      (((pfst.comp pfst).prodMk (pconst false)).comp computableInPolyTime_list_replicate)).comp
      encBitChunksPoly
  have hk : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have htoks : ComputableInPolyTime encS encodeBitChunks (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hsIdx : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have htbl : ComputableInPolyTime encS encodeBitChunks (fun r ↦ decodeBitChunks r.2) :=
    pdecode psnd
  have hi : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.2.length - 1 - r.1.2) :=
    psub (psub (pchunkLen htoks) (pconst 1)) hsIdx
  have htok : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun r ↦ r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2) []) := pchunkGetD htoks hi
  have hrc : ComputableInPolyTime encS encodeBitChunks
      (fun r ↦ decodeBitChunks (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2) []).tail.tail.tail) :=
    pdecode (pdrop3 htok)
  have hgTs : ComputableInPolyTime encS encodeBitChunks
      (fun r ↦ decodeBitChunks ((decodeBitChunks
        (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2) []).tail.tail.tail).getD 3 [])) :=
    pdecode (pchunkGetD hrc (pconst 3))
  have hrIdx : ComputableInPolyTime encS unaryUnit (fun r ↦
      let i := r.1.1.2.length - 1 - r.1.2
      i + 1 + leftSubtreeLen r.1.1.2 (i + 1)) :=
    padd (padd hi (pconst 1))
      ((htoks.prodMk (padd hi (pconst 1))).comp computableInPolyTime_leftSubtreeLen)
  have hmRel : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    hk.build_bool_list ((psub (pfst.comp (pchunkLen hrc)) (pconst 2)).exists_lt
      (plstEq (pchunkGetD ((pfst.comp pfst).comp hrc) (padd psnd (pconst 2)))
        (pu2b (pfst.comp psnd))))
  have hmNot : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    hk.build_bool_list (pgetD (pfst.comp (pchunkGetD htbl (padd hi (pconst 1)))) psnd)
  have hmAnd : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    hk.build_bool_list ((pgetD (pfst.comp (pchunkGetD htbl (padd hi (pconst 1)))) psnd).or
      (pgetD (pfst.comp (pchunkGetD htbl hrIdx)) psnd))
  have hmEx : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    hk.build_bool_list
      ((((pfst.comp (pchunkLen hgTs)).exists_lt
          (plstEq (pchunkGetD ((pfst.comp pfst).comp hgTs) psnd) (pu2b (pfst.comp psnd)))).or
        (pgetD (pfst.comp (pchunkGetD htbl (padd hi (pconst 1)))) psnd)).and
        (pgetD (pfst.comp (pchunkGetD hrc (pconst 0))) psnd).not)
  have hmTop : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    (hk.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hmask : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    ComputableInPolyTime.ite (pIsRel htok) hmRel
      (ComputableInPolyTime.ite (pIsNot htok) hmNot
        (ComputableInPolyTime.ite (pIsAnd htok) hmAnd
          (ComputableInPolyTime.ite (pIsEx htok) hmEx hmTop)))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (((htbl.prodMk hi).prodMk hmask).comp computableInPolyTime_bitChunks_set).comp encBitChunksPoly
  have hinv : ∀ p j, iterUnary step init p j = encodeBitChunks (fvTableAux p.1 p.2 j) := by
    intro p j
    induction j with
    | zero => simp [init, fvTableAux]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step, fvTableAux]
      rw [decodeBitChunks_encodeBitChunks]
  have hiter := (pchunkLen psnd).iterate_unary (ea := enc0) (init := init) (step := step)
    hinit hstep (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X)
    fun ⟨k, toks⟩ j _ ↦ by
      rw [hinv (k, toks) j]
      obtain ⟨hl, hm⟩ := fvTableAux_shape k toks j
      rw [length_encodeBitChunks_uniform _ hm, hl]
      simp only [enc0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, length_encodeProdList, length_unaryUnit]
      have htl := length_le_length_encodeBitChunks toks
      nlinarith
  exact (pdecode hiter).of_eq fun ⟨k, toks⟩ ↦ by
    rw [fvTable_eq_aux, hinv (k, toks) toks.length, decodeBitChunks_encodeBitChunks]

/-- Boolean membership test for `v ∈ Finset.univ.image ts` on binary-encoded variable chunks. -/
theorem any_term_eq_mem_image {k n : ℕ} (ts : Fin n → Fin k) (v : Fin k) :
    ((List.range n).any fun j ↦
      ((List.finRange n).map fun m ↦ encodeBinaryNat (ts m).1).getD j [] == encodeBinaryNat v.1) =
    (if v ∈ Finset.univ.image ts then true else false) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hbeq⟩
    have hjn : j < n := List.mem_range.mp hj
    rw [getD_map_finRange _ _ ⟨j, hjn⟩, beq_iff_eq] at hbeq
    have hv : ts ⟨j, hjn⟩ = v := Fin.ext (encodeBinaryNat_injective hbeq)
    simp [← hv]
  · intro hmem
    have hv : v ∈ Finset.univ.image ts := by
      by_contra hnot
      simp [hnot] at hmem
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨m.1, List.mem_range.mpr m.2, ?_⟩
    rw [getD_map_finRange _ _ m]
    exact beq_self_eq_true _

/-- Entry `(i, v.1)` of `fvTable k (GFFormula.encodeTokens φ₀)` (`i < (subformulas φ₀).length`)
characterizes membership `v ∈ ((subformulas φ₀).getD i .top).freeVars`. -/
theorem fvTable_getD_eq {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    ∀ {i : ℕ}, i < (subformulas φ₀).length → ∀ v : Fin k,
      ((fvTable k (GFFormula.encodeTokens φ₀)).getD i []).getD v.1 false =
        if v ∈ ((subformulas φ₀).getD i .top).freeVars then true else false := by
  let M := (subformulas φ₀).length
  have hM : (GFFormula.encodeTokens φ₀).length = M :=
    (length_subformulas_eq_length_encodeTokens φ₀).symm
  let target (r : ℕ) : List Bool :=
    (List.finRange k).map fun v ↦
      if v ∈ ((subformulas φ₀).getD r .top).freeVars then true else false
  have haux : ∀ s ≤ M, ∀ r, M - s ≤ r → r < M →
      (fvTableAux k (GFFormula.encodeTokens φ₀) s).getD r [] = target r := by
    intro s
    induction s with
    | zero =>
      intro _ _ hge hlt
      omega
    | succ s ih =>
      intro hs r hge hlt
      let i := M - 1 - s
      have hiM : i < M := by omega
      have hlen_prev : (fvTableAux k (GFFormula.encodeTokens φ₀) s).length = M :=
        (fvTableAux_shape k (GFFormula.encodeTokens φ₀) s).1.trans hM
      dsimp only [fvTableAux, fvMaskStep]
      rw [hM]
      change ((fvTableAux k (GFFormula.encodeTokens φ₀) s).set i
        (fvMaskAt k (GFFormula.encodeTokens φ₀) i
          (fvTableAux k (GFFormula.encodeTokens φ₀) s))).getD r [] = target r
      by_cases hri : r = i
      · subst hri
        have hiL : i < (fvTableAux k (GFFormula.encodeTokens φ₀) s).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hiL, Option.getD_some]
        refine List.ext_getElem (by simp [target]) fun v _ hv2 ↦ ?_
        have hvk : v < k := by simpa [target] using hv2
        let vf : Fin k := ⟨v, hvk⟩
        have hrhs : (target i)[v] =
            (if vf ∈ ((subformulas φ₀).getD i .top).freeVars then true else false) := by
          simp [target, vf]
        rw [hrhs]
        have hget : (fvMaskAt k (GFFormula.encodeTokens φ₀) i
            (fvTableAux k (GFFormula.encodeTokens φ₀) s))[v] =
            (fvMaskAt k (GFFormula.encodeTokens φ₀) i
              (fvTableAux k (GFFormula.encodeTokens φ₀) s)).getD v false := by
          have hvL : v < (fvMaskAt k (GFFormula.encodeTokens φ₀) i
              (fvTableAux k (GFFormula.encodeTokens φ₀) s)).length := by simpa using hvk
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvL, Option.getD_some]
        rw [hget]
        unfold fvMaskAt
        dsimp only
        rw [encodeTokens_getD_eq_head φ₀ hiM]
        cases hψ : (subformulas φ₀).getD i .top with
        | top =>
          simp [vf]
        | @rel n rrel ts =>
          have htags : isRelTok
              ((GFFormula.encodeTokens (GFFormula.rel (L := GFArityLang) rrel ts)).headD []) =
              true := by simp
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htags), rel_head_payload rrel ts,
            getD_map_range _ _ false hvk]
          have hd : ([encodeBinaryNat n, encodeBinaryNat rrel] ++
              (List.finRange n).map fun m ↦ encodeBinaryNat (ts m).1).length - 2 = n := by simp
          rw [hd]
          have hcongr : (List.range n).any (fun j ↦
              ([encodeBinaryNat n, encodeBinaryNat rrel] ++
                (List.finRange n).map fun m ↦ encodeBinaryNat (ts m).1).getD (j + 2) [] ==
                encodeBinaryNat vf.1) =
              (List.range n).any (fun j ↦
                ((List.finRange n).map fun m ↦ encodeBinaryNat (ts m).1).getD j [] ==
                  encodeBinaryNat vf.1) := congrArg (List.any (List.range n)) (funext fun _ ↦ rfl)
          rw [hcongr]
          exact any_term_eq_mem_image ts vf
        | not χ =>
          obtain ⟨hi1, hch1⟩ := (subformulas_children φ₀ hiM).1 χ hψ
          have hprev1 := ih (by omega) (i + 1) (by omega) hi1
          have htags : isNotTok ((GFFormula.encodeTokens (GFFormula.not χ)).headD []) = true := by
            simp
          rw [ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h htags), hprev1,
            getD_map_range _ _ false hvk, getD_map_finRange _ _ vf, hch1]
          rfl
        | and χ₁ χ₂ =>
          obtain ⟨hi1, hch1, hi2, hch2⟩ := (subformulas_children φ₀ hiM).2.2 χ₁ χ₂ hψ
          have hleft := leftSubtreeLen_eq φ₀ hiM hψ
          have hprev1 := ih (by omega) (i + 1) (by omega) hi1
          have hprev2 := ih (by omega) (i + 1 + (subformulas χ₁).length) (by omega) hi2
          have htags :
              isAndTok ((GFFormula.encodeTokens (GFFormula.and χ₁ χ₂)).headD []) = true := by simp
          rw [ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h htags), hleft, hprev1, hprev2,
            getD_map_range _ _ false hvk, getD_map_finRange _ _ vf, getD_map_finRange _ _ vf,
            hch1, hch2, GFFormula.freeVars_and]
          by_cases h1 : vf ∈ χ₁.freeVars
          · simp [h1]
          · by_cases h2 : vf ∈ χ₂.freeVars
            · simp [h1, h2]
            · simp [h1, h2]
        | existsGuarded Y G χ =>
          obtain ⟨hi1, hch1⟩ := (subformulas_children φ₀ hiM).2.1 Y G χ hψ
          have hprev1 := ih (by omega) (i + 1) (by omega) hi1
          have htags :
              isExTok ((GFFormula.encodeTokens (GFFormula.existsGuarded Y G χ)).headD []) = true :=
            by simp
          rw [ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_right_iff.mpr fun h ↦ by simp at h,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h htags), hprev1,
            getD_map_range _ _ false hvk]
          obtain ⟨hy, _, hg⟩ := ex_head_payload Y G χ
          rw [hg, List.length_map, List.length_finRange, hy vf, any_term_eq_mem_image G.ts vf,
            getD_map_finRange _ _ vf, hch1, GFFormula.freeVars_existsGuarded]
          have hgvars : Finset.univ.image G.ts = G.vars := rfl
          rw [hgvars]
          by_cases hG : vf ∈ G.vars
          · by_cases hY : vf ∈ Y
            · simp [hG, hY]
            · simp [hG, hY]
          · by_cases hχ : vf ∈ χ.freeVars
            · by_cases hY : vf ∈ Y
              · simp [hG, hχ, hY]
              · simp [hG, hχ, hY]
            · simp [hG, hχ]
      · have hprev := ih (by omega) r (by omega) hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hri),
          ← List.getD_eq_getElem?_getD]
        exact hprev
  intro i hi v
  have hfull := haux M le_rfl i (by omega) hi
  rw [fvTable_eq_aux, hM, hfull]
  exact getD_map_finRange _ _ v

end PaperLib.GuardedFragment
