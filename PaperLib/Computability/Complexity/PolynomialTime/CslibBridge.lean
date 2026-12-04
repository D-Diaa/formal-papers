/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Bridges to `CslibFrontier` Multi-Tape Automation

This module connects `PaperLib`'s multi-stack polynomial-time predicate
`Computability.ComputableInPolyTime` (over finite-alphabet list encodings such as
`Computability.unaryUnit`, `Computability.encodeBool`, `id : List Bool → List Bool`, and
`Computability.encodeProdList`) with `CslibFrontier`'s binary multi-tape polynomial-time calculus
(`Turing.MultiTapeTM.ComputableInPolyTime`) and its `polytime` / `fun_prop` automation. All
theorems are proved under standard Lean axioms.

It also centralizes general re-encoding transfer, framed-list and unary-token list encoding
bridges, constant-width list-flattening lemmas, and implicit-encoding curried combinators under
`PaperLib.Computability.PolyCombinators`.

## Main definitions

- `PaperLib.Computability.HasCslibEncoding`: typeclass witnessing a bidirectional polynomial-time
  encoding bridge between a finite-alphabet encoding `ea : α → List αΓ` and an injective binary
  embedding `enc : α ↪ List Bool`.

## Main results

- `PaperLib.Computability.computableInPolyTime_of_multiTape`: transfers any binary multi-tape
  polynomial-time certificate to `Computability.ComputableInPolyTime`.
- `PaperLib.Computability.computableInPolyTime_of_cslib`: transfers any binary multi-tape
  polynomial-time certificate along `HasCslibEncoding` instances, allowing `by polytime` or
  `by fun_prop` to discharge `PaperLib` polynomial-time goals directly.
- `PaperLib.Computability.computableInPolyTime_of_multiTape_word`: word-level transfer for
  arbitrary (not necessarily injective) binary word encodings.
- `PaperLib.Computability.computableInPolyTime_reencode_along`,
  `PaperLib.Computability.computableInPolyTime_of_encode_eq`: general and output-only re-encoding
  transfer lemmas.
- `PaperLib.Computability.HasCslibEncoding.of_framedList`,
  `PaperLib.Computability.HasCslibEncoding.of_unaryTokenList`: reusable list-encoding bridges to
  `Turing.MultiTapeTM.encList`.
- `PaperLib.Computability.getElem?_flatMap_const`,
  `PaperLib.Computability.length_flatMap_const`,
  `PaperLib.Computability.getD_flatMap_const`,
  `PaperLib.Computability.length_filter_range_lt`,
  `PaperLib.Computability.flatMap_finRange_eq_range`,
  `PaperLib.Computability.getD_map_finRange`,
  `PaperLib.Computability.getD_map_range_lt`,
  `PaperLib.Computability.encodeProdList_injective`: shared list-indexing and product-encoding
  lemmas for polynomial-time reductions.
- `PaperLib.Computability.PolyCombinators`: implicit-encoding curried closure combinators
  (`pfst`..`papp`) scoped in a dedicated sub-namespace to avoid polluting `PaperLib.Computability`.

## References

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge
  University Press (2009), DOI `10.1017/CBO9780511804090`, ISBN `978-0-521-42426-4`.
- Michael Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology
  (2006), ISBN `978-0-619-21764-8`.

## Tags

polynomial time, Turing machine, multi-tape, encoding bridge, polytime tactic
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open Turing.MultiTapeTM

/-! ### 1. Multi-Tape to Multi-Stack Transfer and Encoding Bridges -/

/-- Transfer a `CslibFrontier` binary multi-tape polynomial-time certificate directly to
`Computability.ComputableInPolyTime` under the same injective binary embeddings. -/
theorem computableInPolyTime_of_multiTape {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut) :
    _root_.Computability.ComputableInPolyTime encIn encOut f :=
  h.exists_tm2ComputableInPolyTime.elim fun tm _ ↦ computableInPolyTime_iff.mpr ⟨tm⟩

/-- Word-level transfer from `CslibFrontier` multi-tape polynomial-time computability to arbitrary
(not necessarily injective) binary word encodings `ea : α → List Bool` and `eb : β → List Bool`. -/
theorem computableInPolyTime_of_multiTape_word {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {g : List Bool → List Bool}
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encBits encBits)
    (heq : ∀ x, eb (f x) = g (ea x)) :
    _root_.Computability.ComputableInPolyTime ea eb f :=
  (computableInPolyTime_of_multiTape hg).reencode heq

/-- General re-encoding transfer along a map `ι : α' → α` preserving both input and output word
encodings. -/
theorem computableInPolyTime_reencode_along {α β α' β' αΓ βΓ : Type}
    {ea : α → List αΓ} {ea' : α' → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {f' : α' → β'}
    (h : _root_.Computability.ComputableInPolyTime ea eb f)
    (ι : α' → α) (ha : ∀ x, ea' x = ea (ι x)) (hb : ∀ x, eb' (f' x) = eb (f (ι x))) :
    _root_.Computability.ComputableInPolyTime ea' eb' f' := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm
       inputAlphabet := M.inputAlphabet
       outputAlphabet := M.outputAlphabet
       time := M.time
       outputsFun := fun x ↦ by
         have hm := M.outputsFun (ι x)
         rwa [← ha x, ← hb x] at hm }⟩

/-- Output-only re-encoding transfer when two functions produce identical output words. -/
theorem computableInPolyTime_of_encode_eq {α β γ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : _root_.Computability.ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    _root_.Computability.ComputableInPolyTime ea ec g :=
  computableInPolyTime_reencode_along hf id (fun _ ↦ rfl) heq

/-- Bidirectional polynomial-time encoding bridge between a finite-alphabet encoding
`ea : α → List αΓ` and a `CslibFrontier` injective binary embedding `enc : α ↪ List Bool`. -/
class HasCslibEncoding {α αΓ : Type} (ea : α → List αΓ) (enc : outParam (α ↪ List Bool)) :
    Prop where
  /-- Polynomial-time translation from `ea` to `enc`. -/
  to_cslib : _root_.Computability.ComputableInPolyTime ea enc id
  /-- Polynomial-time translation from `enc` back to `ea`. -/
  of_cslib : _root_.Computability.ComputableInPolyTime enc ea id

/-- Construct a `HasCslibEncoding` instance whenever `ea` agrees pointwise with `enc`. -/
theorem HasCslibEncoding.of_eq {α : Type} {ea : α → List Bool} {enc : α ↪ List Bool}
    (h : ∀ a, ea a = enc a) : HasCslibEncoding ea enc where
  to_cslib := (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun a ↦ (h a).symm
  of_cslib := (computableInPolyTime_id (id : List Bool → List Bool)).reencode h

/-- Every `CslibFrontier` binary embedding bridges trivially to itself. -/
instance instHasCslibEncodingEmb {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun a ↦ enc a) enc :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- Raw bit strings (`id : List Bool → List Bool`) bridge directly to `encBits`. -/
instance instHasCslibEncodingBits :
    HasCslibEncoding (id : List Bool → List Bool) encBits :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- `Computability.encodeBool` bridges directly to `encBool`. -/
instance instHasCslibEncodingBool :
    HasCslibEncoding encodeBool encBool :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- Unit-alphabet unary encoding `unaryUnit` bridges to binary unary encoding `encUnary`. -/
instance instHasCslibEncodingUnary : HasCslibEncoding unaryUnit encUnary where
  to_cslib := (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
    rw [encUnary_apply, unaryUnit_def, List.map_replicate]; rfl
  of_cslib := (computableInPolyTime_map (fun _ : Bool ↦ ())).reencode fun n ↦ by
    rw [unaryUnit_def, encUnary_apply, List.map_replicate]; rfl

/-- Disjoint-sum product encoding `encodeProdList ea eb` bridges to framed pair encoding
`encPair encA encB` whenever `ea` and `eb` bridge to `encA` and `encB`. -/
instance instHasCslibEncodingProd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [ha : HasCslibEncoding ea encA] [hb : HasCslibEncoding eb encB] :
    HasCslibEncoding (encodeProdList ea eb) (encPair encA encB) where
  to_cslib := by
    have hfst : _root_.Computability.ComputableInPolyTime (encodeProdList ea eb)
        (id : List Bool → List Bool) (fun p ↦ Turing.MultiTapeTM.frame (encA p.fst)) :=
      ((computableInPolyTime_fst ea eb).comp ha.to_cslib).comp
        (computableInPolyTime_of_multiTape (Turing.MultiTapeTM.ComputableInPolyTime.bitsFrame encA))
    have hsnd : _root_.Computability.ComputableInPolyTime (encodeProdList ea eb)
        (id : List Bool → List Bool) (fun p ↦ encB p.snd) :=
      ((computableInPolyTime_snd ea eb).comp hb.to_cslib).comp
        (computableInPolyTime_of_multiTape
          (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := fun b ↦ encB b)
            (encIn := encB) (encOut := encBits) fun _ ↦ rfl))
    exact computableInPolyTime_of_encode_eq
      ((hfst.prodMk hsnd).comp computableInPolyTime_list_append) fun p ↦ by simp [encPair_apply]
  of_cslib := by
    have hfst : _root_.Computability.ComputableInPolyTime (encPair encA encB) ea Prod.fst :=
      (computableInPolyTime_of_multiTape
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encA encB)).comp ha.of_cslib
    have hsnd : _root_.Computability.ComputableInPolyTime (encPair encA encB) eb Prod.snd :=
      (computableInPolyTime_of_multiTape
        (Turing.MultiTapeTM.ComputableInPolyTime.snd encA encB)).comp hb.of_cslib
    exact (hfst.prodMk hsnd).of_eq fun _ ↦ rfl

/-- Transfer any `CslibFrontier` binary multi-tape polynomial-time certificate to
`Computability.ComputableInPolyTime` along synthesized `HasCslibEncoding` bridges. -/
theorem computableInPolyTime_of_cslib {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    [ha : HasCslibEncoding ea encA] [hb : HasCslibEncoding eb encB]
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA encB) :
    _root_.Computability.ComputableInPolyTime ea eb f :=
  (ha.to_cslib.comp (computableInPolyTime_of_multiTape hf)).comp hb.of_cslib

private def framedListUnpadStep (s : (Bool × Bool) × List Bool) (b : Bool) :
    (Bool × Bool) × List Bool :=
  if !s.fst.fst then
    if b then ((true, true), s.snd ++ [true]) else ((true, false), s.snd ++ [false])
  else if s.fst.snd then ((false, false), s.snd ++ [b])
  else ((false, false), s.snd)

private theorem foldl_framedListUnpadStep_frame (w acc : List Bool) :
    (Turing.MultiTapeTM.frame w ++ [false]).foldl framedListUnpadStep ((false, false), acc) =
      ((false, false), acc ++ Turing.MultiTapeTM.frame w) := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    simp only [Turing.MultiTapeTM.frame_cons, List.cons_append, List.foldl_cons,
      framedListUnpadStep, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    simpa [List.append_assoc] using ih (acc ++ [true, b])

private theorem foldl_framedListUnpadStep_list {α : Type} (enc : α ↪ List Bool)
    (xs : List α) (acc : List Bool) :
    (xs.flatMap fun x ↦ (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]).foldl
        framedListUnpadStep ((false, false), acc) =
      ((false, false), acc ++ encList enc xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have hblk : (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false] =
        Turing.MultiTapeTM.frame (enc x) ++ [false] := by
      simp [Turing.MultiTapeTM.frame, List.append_assoc]
    rw [List.flatMap_cons, List.foldl_append, hblk, foldl_framedListUnpadStep_frame, ih,
      Turing.MultiTapeTM.encList_cons, List.append_assoc]

/-- Bridge any doubly-terminated framed binary list encoding (`[true, b]` per bit followed by
`[false, false]`, such as `encodeBinaryNatList`, `encodeBinaryIntList`, or `encodeFramedBoolLists`)
to `Turing.MultiTapeTM.encList enc`. -/
theorem HasCslibEncoding.of_framedList {α : Type} {eList : List α → List Bool}
    {enc : α ↪ List Bool}
    (heq : ∀ xs,
      eList xs = xs.flatMap fun x ↦ (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]) :
    HasCslibEncoding eList (encList enc) where
  to_cslib := by
    have hstep : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((Bool × Bool) × List Bool) × Bool ↦ framedListUnpadStep p.fst p.snd)
        (encPair (encPair (encPair encBool encBool) encBits) encBool)
        (encPair (encPair encBool encBool) encBits) := by
      polytime [framedListUnpadStep]
    have hfold : Turing.MultiTapeTM.ComputableInPolyTime
        (fun bs : List Bool ↦ (bs.foldl framedListUnpadStep ((false, false), [])).snd)
        encBits encBits :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd (encPair encBool encBool) encBits).comp <|
        Turing.MultiTapeTM.ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool)
          (encL := encBits) (encB := encPair (encPair encBool encBool) encBits) (growth := 1)
          (by polytime) (by polytime) hstep fun ⟨⟨st₁, st₂⟩, acc⟩ b ↦ by
            cases st₁ <;> cases st₂ <;> cases b <;> simp [framedListUnpadStep]
    exact computableInPolyTime_of_multiTape_word hfold fun xs ↦ by
      simp [heq xs, foldl_framedListUnpadStep_list]
  of_cslib := by
    have h : Turing.MultiTapeTM.ComputableInPolyTime
        (fun xs : List α ↦ xs.flatMap fun x ↦ Turing.MultiTapeTM.frame (enc x) ++ [false])
        (encList enc) encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput (by polytime) (by polytime)
    exact computableInPolyTime_of_encode_eq (computableInPolyTime_of_multiTape h) fun xs ↦ by
      simp [heq xs, Turing.MultiTapeTM.frame, List.append_assoc]

/-- Bridge any `0`-terminated unary-token list encoding
(`xs.flatMap (fun d ↦ List.replicate d true ++ [false])`) to `encList encUnary`. -/
theorem HasCslibEncoding.of_unaryTokenList {eList : List ℕ → List Bool}
    (heq : ∀ xs, eList xs = xs.flatMap fun d ↦ List.replicate d true ++ [false]) :
    HasCslibEncoding eList (encList encUnary) where
  to_cslib := by
    have hmap : Turing.MultiTapeTM.ComputableInPolyTime
        (fun bs : List Bool ↦ bs.flatMap fun b ↦ if b then [true, true] else [false])
        encBits encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput (by polytime) (by polytime)
    refine computableInPolyTime_of_multiTape_word hmap fun xs ↦ ?_
    dsimp only [id_eq]
    rw [heq xs, List.flatMap_assoc]
    induction xs with
    | nil => simp
    | cons d xs ih =>
      rw [List.flatMap_cons, Turing.MultiTapeTM.encList_cons, ih]
      congr 1
      rw [List.flatMap_append, Turing.MultiTapeTM.frame, encUnary_apply]
      simp [List.flatMap_replicate]
  of_cslib := by
    have h : Turing.MultiTapeTM.ComputableInPolyTime
        (fun xs : List ℕ ↦ xs.flatMap fun d ↦ encUnary d ++ [false])
        (encList encUnary) encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput (by polytime) (by polytime)
    exact computableInPolyTime_of_encode_eq (computableInPolyTime_of_multiTape h) fun xs ↦ by
      simp [heq xs, encUnary_apply]

/-! ### 2. Shared List-Indexing and Product-Encoding Lemmas -/

/-- Constant-width `List.flatMap` indexing: if every block `f a` has length `m`, then for `j < m`
the `(k * m + j)`-th element of `L.flatMap f` is the `j`-th element of the `k`-th block. -/
theorem getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

/-- Length of `L.flatMap f` when every block `f a` has constant length `m`. -/
theorem length_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hf a, ih, Nat.succ_mul, Nat.add_comm]

/-- Constant-width `List.flatMap` indexing via `List.getD`. -/
theorem getD_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) (d : β) {k j : ℕ} (hk : k < L.length) (hj : j < m) :
    (L.flatMap f).getD (k * m + j) d = (f (L[k]'hk)).getD j d := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const hf L k j hj,
    List.getElem?_eq_getElem hk, Option.bind_some, List.getD_eq_getElem?_getD]

/-- Filtering `List.range n` by `k < d` (for `d ≤ n`) leaves exactly `d` elements. -/
theorem length_filter_range_lt (n d : ℕ) (hdn : d ≤ n) :
    ((List.range n).filter (fun k ↦ decide (k < d))).length = d := by
  have h : (List.range n).filter (fun k ↦ decide (k < d)) = List.range d := by
    rw [← Nat.add_sub_of_le hdn, List.range_add, List.filter_append,
      List.filter_eq_self.mpr (fun _ hi ↦ by simp [List.mem_range.mp hi]),
      List.filter_eq_nil_iff.mpr (fun _ hi ↦ by
        rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp),
      List.append_nil]
  rw [h, List.length_range]

/-- Grid flattening over `List.finRange`: concatenating row blocks `[i * m, ..., i * m + m - 1]`
over `i : Fin n` yields `List.range (n * m)`. -/
theorem flatMap_finRange_eq_range (n m : ℕ) :
    (List.finRange n).flatMap (fun i ↦ (List.finRange m).map fun j ↦ i.val * m + j.val) =
      List.range (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, List.range_add]
    congr 1
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp

/-- `List.getD` lookup on `(List.finRange n).map f` at any in-bounds index `i < n`. -/
theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.finRange n).map f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]
  rfl

/-- `List.getD` lookup on `(List.range n).map f` at any in-bounds index `k < n`. -/
theorem getD_map_range_lt {α : Type*} {n : ℕ} (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]

private theorem filterMap_const_none {γ δ : Type*} :
    ∀ l : List γ, l.filterMap (fun _ ↦ (none : Option δ)) = []
  | [] => rfl
  | _ :: l => filterMap_const_none l

/-- Disjoint-sum product list encoding preserves injectivity. -/
theorem encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  simp only [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr,
    List.filterMap_some, filterMap_const_none, List.append_nil, List.nil_append] at h1 h2
  exact Prod.ext (ha h1) (hb h2)

/-! ### 3. Scoped Implicit-Encoding Curried Combinators -/

namespace PolyCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

/-- First projection for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem pfst [Finite αΓ] [Finite βΓ] :
    _root_.Computability.ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

/-- Second projection for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem psnd [Finite αΓ] [Finite βΓ] :
    _root_.Computability.ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-- Constant map for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem pconst [Finite αΓ] (b : β) :
    _root_.Computability.ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-- Curried unary addition for `ComputableInPolyTime`. -/
theorem padd {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

/-- Curried unary subtraction for `ComputableInPolyTime`. -/
theorem psub {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

/-- Curried unary multiplication for `ComputableInPolyTime`. -/
theorem pmul {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

/-- Curried unary division for `ComputableInPolyTime`. -/
theorem pdiv {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

/-- Curried unary remainder for `ComputableInPolyTime`. -/
theorem pmod {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

/-- Curried unary strict comparison for `ComputableInPolyTime`. -/
theorem plt {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

/-- Curried unary weak comparison for `ComputableInPolyTime`. -/
theorem ple {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

/-- Curried unary equality test for `ComputableInPolyTime`. -/
theorem peq {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-- Curried Boolean-list indexed lookup for `ComputableInPolyTime`. -/
theorem pget_d {f : α → List Bool} {g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea id f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- Curried Boolean-list length in unary for `ComputableInPolyTime`. -/
theorem plen {f : α → List Bool} (hf : _root_.Computability.ComputableInPolyTime ea id f) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

/-- Curried Boolean-list concatenation for `ComputableInPolyTime`. -/
theorem papp {f g : α → List Bool}
    (hf : _root_.Computability.ComputableInPolyTime ea id f)
    (hg : _root_.Computability.ComputableInPolyTime ea id g) :
    _root_.Computability.ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end PolyCombinators

/-! ### 4. End-to-End Checked `polytime` Witness -/

example :
    _root_.Computability.ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.fst + p.snd < p.fst * p.snd + 1)) :=
  computableInPolyTime_of_cslib (by polytime)

end PaperLib.Computability
