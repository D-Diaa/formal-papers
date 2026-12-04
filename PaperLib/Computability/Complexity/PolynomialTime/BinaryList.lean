/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial-Time Combinators for Delimiter-Encoded Binary Natural-Number Lists

This module develops deterministic polynomial-time (`Computability.ComputableInPolyTime` on
`Turing.FinTM2`) combinators for finite lists of natural numbers under the canonical
self-delimiting bit-pair encoding `Computability.encodeBinaryNatList`: list length into unary
(`Computability.unaryUnit`), unary-indexed and binary-indexed element lookup with zero default,
total list summation, and bounded range list construction. All results are proved unconditionally
under standard Lean axioms.

## Main results

* `PaperLib.Computability.computableInPolyTime_len_bin`: list length `List.length` from
  `encodeBinaryNatList` to `unaryUnit` is polynomial-time computable.
* `PaperLib.Computability.computableInPolyTime_getD_bin`: unary-indexed element lookup
  `(ds, idx) ↦ ds.getD idx 0` from `encodeProdList encodeBinaryNatList unaryUnit` to
  `encodeBinaryNat` is polynomial-time computable.
* `PaperLib.Computability.computableInPolyTime_getD_bin_idx`: binary-indexed element lookup
  `(ds, idx) ↦ ds.getD idx 0` from `encodeProdList encodeBinaryNatList encodeBinaryNat` to
  `encodeBinaryNat` is polynomial-time computable.
* `PaperLib.Computability.computableInPolyTime_sum_bin`: total list summation `List.sum` from
  `encodeBinaryNatList` to `encodeBinaryNat` is polynomial-time computable.
* `PaperLib.Computability.computableInPolyTime_build_binList`: bounded range list construction
  `x ↦ (List.range (N x)).map (fun i ↦ elem (x, i))` into `encodeBinaryNatList` is
  polynomial-time computable whenever `N` and `elem` are polynomial-time computable.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapters 1–2, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4.
* M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology,
  2006, Chapter 7, ISBN 978-0-619-21764-8.

## Tags

complexity theory, polynomial time, Turing machine, binary encoding, list operations
-/

public section

open Computability

namespace PaperLib.Computability

section ShortCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma cfst [Finite αΓ] [Finite βΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma peqB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_bin

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma of_raw_eq {f : α → List βΓ} {g : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) f) (heq : ∀ x, eb (g x) = f x) :
    ComputableInPolyTime ea eb g :=
  let ⟨M⟩ := computableInPolyTime_iff.mp hf
  computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end ShortCombinators

private lemma binList_to_raw :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma list_eq_map_range_getD {γ : Type*} (L : List γ) (d : γ) :
    (List.range L.length).map (fun p ↦ L.getD p d) = L := by
  refine List.ext_getElem (by simp) fun p hp _ ↦ ?_
  simp only [List.length_map, List.length_range] at hp
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hp, Option.getD_some]

private lemma encList_pair_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
      ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
        (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
      omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp only [List.length_cons, List.length_nil]
      omega
  refine ⟨hev ds, fun d ↦ ?_⟩
  have hds := hev ds
  rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
  simp only [List.length_cons, List.length_nil]
  omega

private lemma getD_encList_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil =>
      intro q
      exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  exact ⟨(haux _ _ p).1,
    by simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) = 2 * (encodeBinaryNat d).length +
      (2 * p + 2) by omega] using (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 = 2 * (encodeBinaryNat d).length +
      (2 * p + 3) by omega] using (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2⟩

private def elemIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD (2 * q) false))).length

private lemma elemIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, elemIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ r, elemIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + r) =
      1 + elemIdx (encodeBinaryNatList ds) r) := by
  let m := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  have h1 : ∀ p ≤ m, elemIdx L p = 0 := fun p hp ↦ by
    rw [elemIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    rw [((getD_encList_cons d ds q).1 (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]
    exact Bool.false_ne_true
  refine ⟨h1, fun r ↦ ?_⟩
  have hm0 : ((List.range m).filter (fun q ↦ !(L.getD (2 * q) false))).length = 0 := h1 m le_rfl
  have hm1 : ([m].filter (fun q ↦ !(L.getD (2 * q) false))).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, L, m, (getD_encList_cons d ds 0).2.1,
      Bool.not_false]
    rfl
  have htl : (((List.range r).map (m + 1 + ·)).filter (fun q ↦ !(L.getD (2 * q) false))).length =
      elemIdx (encodeBinaryNatList ds) r := by
    rw [elemIdx, List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun q _ ↦ by
      dsimp only [Function.comp_def, L]
      rw [(getD_encList_cons d ds q).2.2.1]
  change ((List.range (m + 1 + r)).filter (fun q ↦ !(L.getD (2 * q) false))).length = _
  rw [List.range_add, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, hm0, hm1, htl]

/-- List length `ds ↦ ds.length` from `encodeBinaryNatList` to `unaryUnit` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_len_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit List.length := by
  have hB := pdiv (binList_to_raw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pconst 2)
  refine (hB.count_lt (pgetD (cfst binList_to_raw) (pmul (pconst 2) psnd)).not).of_eq fun ds ↦ ?_
  change elemIdx (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = ds.length
  induction ds with
  | nil => simp [elemIdx]
  | cons d ds ih =>
    rw [(encList_pair_props ds).2 d, (elemIdx_cons d ds).2, ih, List.length_cons]
    omega

/-- Unary-indexed list lookup `(ds, idx) ↦ ds.getD idx 0` from `encodeBinaryNatList × unaryUnit` to
`encodeBinaryNat` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_getD_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  -- Step 1: Build the bounded flat-map machine scanning pair slots `0 ≤ q < |L| / 2`.
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List ℕ × ℕ ↦ encodeBinaryNatList p.1) := cfst binList_to_raw
  have hB := pdiv (hL.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  have hElemIdx : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List ℕ × ℕ) × ℕ ↦ elemIdx (encodeBinaryNatList q.1.1) q.2) :=
    psnd.count_lt (pgetD (cfst (cfst hL)) (pmul (pconst 2) psnd)).not
  have hEmit : ComputableInPolyTime enc1 (id : List Bool → List Bool) _ := ComputableInPolyTime.ite
    ((pgetD (cfst hL) (pmul (pconst 2) psnd)).and (peq hElemIdx (cfst psnd)))
    ((pgetD (cfst hL) (padd (pmul (pconst 2) psnd) (pconst 1))).comp
      computableInPolyTime_list_encodeBool_to_list) (pconst [])
  refine of_raw_eq (hB.build_flatMap_bool hEmit) fun ⟨ds, idx⟩ ↦ ?_
  -- Step 2: Prove correctness by induction on `ds`, splitting at the delimiter slot `m`.
  induction ds generalizing idx with
  | nil => simp [encodeBinaryNat_zero]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (q : ℕ) : List Bool :=
      if (encodeBinaryNatList (d :: ds)).getD (2 * q) false &&
          decide (elemIdx (encodeBinaryNatList (d :: ds)) q = idx) then
        [(encodeBinaryNatList (d :: ds)).getD (2 * q + 1) false] else []
    change encodeBinaryNat ((d :: ds).getD idx 0) =
      (List.range ((encodeBinaryNatList (d :: ds)).length / 2)).flatMap f
    have hm_nil : [m].flatMap f = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, f, m]
      rw [(getD_encList_cons d ds 0).2.1]
      rfl
    rw [(encList_pair_props ds).2 d, List.range_add, List.range_succ,
      List.flatMap_append, List.flatMap_append, hm_nil, List.append_nil]
    -- Step 3: Match the head segment (`idx = 0`) or shift into the tail (`idx = idx' + 1`).
    cases idx with
    | zero =>
      have hpre : (List.range m).flatMap f = encodeBinaryNat d := by
        have hrb : encodeBinaryNat d =
            (List.range m).map (fun p ↦ (encodeBinaryNat d).getD p false) :=
          (list_eq_map_range_getD (encodeBinaryNat d) false).symm
        conv_rhs => rw [← List.flatMap_singleton' (encodeBinaryNat d), hrb, List.flatMap_map]
        refine List.flatMap_congr fun p hp ↦ ?_
        have hpm := List.mem_range.mp hp
        dsimp only [f]
        rw [((getD_encList_cons d ds p).1 hpm).1, ((getD_encList_cons d ds p).1 hpm).2,
          (elemIdx_cons d ds).1 p hpm.le]
        rfl
      have hpost : ((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).flatMap f =
          [] := List.flatMap_eq_nil_iff.mpr fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        dsimp only [f]
        rw [(elemIdx_cons d ds).2 r]
        simp
      rw [hpre, hpost, List.append_nil]
      rfl
    | succ idx' =>
      have hpre : (List.range m).flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun p hp ↦ by
        dsimp only [f]
        rw [(elemIdx_cons d ds).1 p (List.mem_range.mp hp).le]
        simp
      have hpost : ((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).flatMap f =
          encodeBinaryNat (ds.getD idx' 0) := by
        rw [ih idx', List.flatMap_map]
        refine List.flatMap_congr fun r _ ↦ ?_
        dsimp only [Function.comp_def, f]
        have hdec : decide (1 + elemIdx (encodeBinaryNatList ds) r = idx' + 1) =
            decide (elemIdx (encodeBinaryNatList ds) r = idx') :=
          decide_eq_decide.mpr (by omega)
        rw [(getD_encList_cons d ds r).2.2.1, (getD_encList_cons d ds r).2.2.2,
          (elemIdx_cons d ds).2 r, hdec]
      rw [hpre, List.nil_append, hpost]
      rfl

/-- Binary-indexed list lookup `(ds, idx) ↦ ds.getD idx 0` from
`encodeBinaryNatList × encodeBinaryNat` to `encodeBinaryNat` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_getD_bin_idx :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  let enc := encodeProdList encodeBinaryNatList encodeBinaryNat
  have hLen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length) :=
    cfst computableInPolyTime_len_bin
  have hTerm : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBinaryNat
      (fun q ↦ if decide (q.2 = q.1.2) then q.1.1.getD q.2 0 else 0) :=
    ComputableInPolyTime.ite
      (peqB (psnd.comp computableInPolyTime_unary_to_bin) (cfst psnd))
      (((cfst pfst).prodMk psnd).comp computableInPolyTime_getD_bin) (pconst 0)
  refine (computableInPolyTime_sum_range_bin hLen hTerm).of_eq fun ⟨ds, idx⟩ ↦ ?_
  dsimp only [id_eq]
  by_cases hlt : idx < ds.length
  · rw [Finset.sum_eq_single idx (fun j _ hj ↦ by simp [hj])
      (fun h ↦ (h (Finset.mem_range.mpr hlt)).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun j hj ↦ by
      have : j ≠ idx := by have := Finset.mem_range.mp hj; omega
      simp [this]), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- Total list summation `ds ↦ ds.sum` from `encodeBinaryNatList` to `encodeBinaryNat` is computable
in deterministic polynomial time. -/
theorem computableInPolyTime_sum_bin :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.sum :=
  (computableInPolyTime_sum_range_bin computableInPolyTime_len_bin
    computableInPolyTime_getD_bin).of_eq fun ds ↦ by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
      omega

/-- Bounded range list construction `x ↦ (List.range (N x)).map (fun i ↦ elem (x, i))` into
`encodeBinaryNatList` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_build_binList {α αΓ : Type} {ea : α → List αΓ}
    {N : α → ℕ} {elem : α × ℕ → ℕ} (hN : ComputableInPolyTime ea unaryUnit N)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat elem) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (N x)).map (fun i ↦ elem (x, i))) := by
  have hOne : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun d ↦ (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
    have hPairs := computableInPolyTime_bitLen_bin.build_flatMap_bool
      (((pconst true).prodMk (computableInPolyTime_testBit_bin.comp
        computableInPolyTime_list_encodeBool_to_list)).comp computableInPolyTime_list_cons)
    refine ((hPairs.prodMk (pconst [false, false])).comp computableInPolyTime_list_append).of_eq
      fun d ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    conv_rhs => rw [← list_eq_map_range_getD (encodeBinaryNat d) false, List.flatMap_map]
  refine of_raw_eq (hN.build_flatMap_bool (helem.comp hOne)) fun x ↦ ?_
  rw [encodeBinaryNatList_def, List.flatMap_map]
  rfl

example :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ (List.range ds.length).map (fun i ↦ ds.getD i 0)) :=
  computableInPolyTime_build_binList computableInPolyTime_len_bin computableInPolyTime_getD_bin

end PaperLib.Computability
