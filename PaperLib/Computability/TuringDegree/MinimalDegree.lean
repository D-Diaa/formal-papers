/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.SplittingTree

import PaperLib.Computability.TuringDegree.DoubleJumpTree
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Continuum of Minimal Covers with Double-Jump Inversion

Constructs Spector's `X''`-computable binary splitting tree
`TuringDegree.SplittingTree.minimalCoverTree X` whose infinite paths form a continuum-sized
antichain of minimal Turing covers of `X` realizing every double jump above `X''`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `TuringDegree.SplittingTree.minimalCoverTree`: Spector's `X''`-computable binary splitting
  subtree of `encodeOracle X` constructed by a four-pass stage-by-stage forcing recursion.

## Main results

* `TuringDegree.SplittingTree.computableIn_minimalCoverTree`,
  `TuringDegree.SplittingTree.treeGraph_minimalCoverTree_turingReducible`: `X''`-computability of
  `minimalCoverTree X` and its tree graph.
* `TuringDegree.SplittingTree.minimalCoverTree_isSubtreeOf_encodeOracle`,
  `TuringDegree.SplittingTree.oracle_turingReducible_pathAt_minimalCoverTree`: every infinite path
  along `minimalCoverTree X` computes `X`.
* `TuringDegree.SplittingTree.not_pathAt_minimalCoverTree_turingReducible`,
  `TuringDegree.SplittingTree.turingReducible_or_turingReducible_of_pathAt_minimalCoverTree`:
  every path along `minimalCoverTree X` is a strict minimal Turing cover of `X`.
* `TuringDegree.SplittingTree.pathAt_minimalCoverTree_turingIncomparable`: distinct
  branches `r₀ ≠ r₁` produce Turing-incomparable minimal covers.
* `TuringDegree.SplittingTree.jump_jump_pathAt_minimalCoverTree_turingEquivalent_turingJoin`,
  `TuringDegree.SplittingTree.jump_jump_pathAt_minimalCoverTree_turingEquivalent`: double-jump
  inversion `y_r'' ≡ᵀ r ⊕ X'' ≡ᵀ y_r ⊕ X''`.
* `TuringDegree.ofSet_lt_ofSet_pathAt_minimalCoverTree`,
  `TuringDegree.not_ofSet_pathAt_minimalCoverTree_le_of_ne`,
  `TuringDegree.ofSet_jump_jump_pathAt_minimalCoverTree`: Turing-degree corollaries for `ofSet`.

## References

* C. Spector, *On degrees of recursive unsolvability*, Ann. of Math. (2) **64** (1956), 581–592,
  `doi:10.2307/1969604`.
* S. B. Cooper, *Minimal degrees and the jump operator*, J. Symbolic Logic **38** (1973), 249–271,
  `doi:10.2307/2272061`.
* C. G. Jockusch, Jr. and D. B. Posner, *Double jumps of minimal degrees*, J. Symbolic Logic **43**
  (1978), 715–724, `doi:10.2307/2273510`.
* M. Lerman, *Degrees of Unsolvability*, Perspectives in Mathematical Logic, Springer, Berlin,
  1983, Chapter V, `doi:10.1007/978-3-662-21755-9`.
* P. Odifreddi, *Classical Recursion Theory*, North-Holland, Amsterdam, 1989, ISBN 9780444872951.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer, Berlin, 1987, `doi:10.1007/978-3-662-02460-7`.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace TuringDegree
namespace SplittingTree

/-! ### Combinators, indexing, bounded evaluation, and `childDiffInfo` -/

section
open Primrec (fst snd const cond ite option_getD option_map option_isSome option_some list_map
  list_getElem? list_foldl list_foldr list_range list_append list_ofNatBool list_cons list_set
  list_getD list_length nat_add nat_mul nat_min nat_div nat_mod nat_lt)

private theorem primrec_bool_toNat : Primrec Bool.toNat :=
  (cond Primrec.id (const 1) (const 0)).of_eq fun b ↦ by cases b <;> rfl

private theorem primrec_u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := fst.comp Primrec.unpair

private theorem primrec_u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := snd.comp Primrec.unpair

private theorem primrec_evaln_boolList : Primrec (fun p : List Bool × ℕ × Code × ℕ ↦
    Code.evaln (fun z ↦ (p.1.map Bool.toNat)[z]?) p.2.1 p.2.2.1 p.2.2.2) :=
  Code.primrec_evaln_list.comp <| (list_map fst (primrec_bool_toNat.comp snd).to₂).pair snd

private theorem primrec_evaln_boolList_ofNat : Primrec (fun p : List Bool × ℕ × ℕ × ℕ ↦
    Code.evaln (fun z ↦ (p.1.map Bool.toNat)[z]?) p.2.1 (ofNat Code p.2.2.1) p.2.2.2) :=
  primrec_evaln_boolList.comp <| fst.pair <| (fst.comp snd).pair <|
    ((Primrec.ofNat Code).comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd))

private def diagBit (u : List Bool) (s e m : ℕ) (u₀ : List Bool) : Bool :=
  ((Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) s (ofNat Code e) m).map
    fun d ↦ decide (u₀[m]? = some (decide (d.output = 1)))).getD false

private theorem primrec_diagBit : Primrec (fun p : List Bool × ℕ × ℕ × ℕ × List Bool ↦
    diagBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  let s2 := snd.comp snd
  let s3 := snd.comp s2
  option_getD.comp (option_map (primrec_evaln_boolList_ofNat.comp <| fst.pair <|
    (fst.comp snd).pair <| (fst.comp s2).pair (fst.comp s3))
    ((Primrec.eq (α := Option Bool)).decide.comp ((list_getElem? (α := Bool)).comp
      (snd.comp (s3.comp fst)) (fst.comp (s3.comp fst))) (option_some.comp
      (Primrec.eq.decide.comp (Code.Halt.primrec_output.comp snd) (const 1)))).to₂) (const false)

private theorem computableIn_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {p : α → Bool} {f g : α → β} (hp : ComputableIn O p)
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a ↦ if p a then f a else g a) :=
  ((cond fst (fst.comp snd) (snd.comp snd)).computableIn.comp (hp.pair (hf.pair hg))).of_eq
    fun a ↦ congrArg Part.some (by dsimp only [Function.comp_apply]; cases p a <;> rfl)

private theorem computableIn_opt_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → Option β} (hf : ComputableIn O f) (d : β) :
    ComputableIn O (fun a ↦ (f a).getD d) :=
  (option_getD.comp Primrec.id (const d)).computableIn.comp hf

private theorem computableIn_opt_isSome {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → Option β} (hf : ComputableIn O f) :
    ComputableIn O (fun a ↦ (f a).isSome) := option_isSome.computableIn.comp hf

private theorem evaln_boolList_isPrefix {u v : List Bool} {s e m : ℕ} {d : Code.Halt}
    (huv : u <+: v) (hlen : s ≤ u.length)
    (hd : Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) s (ofNat Code e) m = some d) :
    Code.evaln (fun z ↦ (v.map Bool.toNat)[z]?) s (ofNat Code e) m = some d :=
  Code.evaln_eq_some_of_eqOn hd fun z hz ↦ by
    have hlt := lt_of_lt_of_le hz ((Code.evaln_use_le hd).trans hlen)
    simp [hlt, hlt.trans_le huv.length_le, huv.getElem hlt]

private def boolIdx (σ : List Bool) : ℕ := σ.foldl (fun n b ↦ 2 * n + b.toNat) 0

private theorem primrec_boolIdx : Primrec boolIdx :=
  list_foldl Primrec.id (const 0) ((nat_add.comp (nat_mul.comp (const 2) (fst.comp snd))
    (primrec_bool_toNat.comp (snd.comp snd))).to₂)

private theorem boolIdx_append_singleton (σ : List Bool) (b : Bool) :
    boolIdx (σ ++ [b]) = 2 * boolIdx σ + b.toNat := by simp [boolIdx, List.foldl_append]

private theorem boolIdx_lt (σ : List Bool) : boolIdx σ < 2 ^ σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [boolIdx]
  | append_singleton σ b _ =>
    rw [boolIdx_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private theorem boolIdx_inj_of_length_eq {σ τ : List Bool} (hlen : σ.length = τ.length)
    (h : boolIdx σ = boolIdx τ) : σ = τ := by
  induction σ using List.reverseRecOn generalizing τ with
  | nil => cases τ <;> simp_all
  | append_singleton σ b ih =>
    rcases List.eq_nil_or_concat τ with rfl | ⟨τ, c, rfl⟩
    · simp at hlen
    simp only [List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.succ.injEq, boolIdx_append_singleton] at hlen h ⊢
    obtain rfl : b = c := by cases b <;> cases c <;> simp_all <;> omega
    rw [ih hlen (by omega)]

private theorem getD_set_self {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne {α : Type*} {l : List α} {i j : ℕ} (hne : i ≠ j) (x d : α) :
    (l.set j x).getD i d = l.getD i d := by
  by_cases hi : i < l.length <;> simp [List.getD_eq_getElem?_getD, hi, hne.symm]

private theorem getD_map {α β : Type*} {l : List α} (f : α → β) {i : ℕ} (hi : i < l.length)
    (d₁ : α) (d₂ : β) : (l.map f).getD i d₂ = f (l.getD i d₁) := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_map_zip {α β γ : Type*} {l₁ : List α} {l₂ : List β} (f : α × β → γ)
    {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) (d₁ : α) (d₂ : β) (d₃ : γ) :
    ((l₁.zip l₂).map f).getD i d₃ = f (l₁.getD i d₁, l₂.getD i d₂) := by
  rw [getD_map f (by simp [hi₁, hi₂]) (d₁, d₂) d₃]
  simp [List.getD_eq_getElem?_getD, hi₁, hi₂]

private theorem getD_flatMap_pair {α β : Type*} (l : List α) (f : α → Bool → β) {i : ℕ}
    (hi : i < l.length) (b : Bool) (d₁ : α) (d₂ : β) :
    (l.flatMap fun x ↦ [f x false, f x true]).getD (2 * i + b.toNat) d₂ = f (l.getD i d₁) b := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => cases b <;> simp [List.getD_eq_getElem?_getD]
    | succ i =>
      rw [show 2 * (i + 1) + b.toNat = (2 * i + b.toNat) + 2 by omega]
      simpa [List.getD_eq_getElem?_getD] using ih (by simpa using hi)

private noncomputable def optionFind {α : Type*} (P : α → ℕ → Bool) (a : α) : Option ℕ :=
  findOrElse P (fun _ w ↦ some w) (fun _ ↦ none) a

private theorem optionFind_exists_spec {α : Type*} {P : α → ℕ → Bool} {a : α}
    (h : ∃ w : ℕ, P a w = true) : ∃ w : ℕ, optionFind P a = some w ∧ P a w = true :=
  ⟨_, findOrElse_of_exists h, Nat.find_spec h⟩

private theorem optionFind_eq_some_spec {α : Type*} {P : α → ℕ → Bool} {a : α} {w : ℕ}
    (h : optionFind P a = some w) : P a w = true := by
  by_cases hex : ∃ n : ℕ, P a n = true
  · obtain ⟨n, hn, hs⟩ := optionFind_exists_spec hex; rw [hn] at h; cases h; exact hs
  · simp [optionFind, findOrElse_of_not_exists hex] at h

private theorem computableIn_jump_optionFind {α : Type*} [Primcodable α] {Z : Set ℕ}
    {P : α → ℕ → Bool} (hP : ComputableIn₂ {Z.oracle} P) :
    ComputableIn {Z.jump.oracle} (optionFind P) := computableIn_jump_findOrElse hP
  (option_some.computableIn.comp (ComputableIn.snd (α := α) (β := ℕ))) (ComputableIn.const none)

private theorem computableIn_oraclePrefix (X : Set ℕ) : ComputableIn {X.oracle} X.oraclePrefix :=
  have hmem : ComputableIn₂ {X.oracle} (fun (_ j : ℕ) ↦ X.memBool j) :=
    X.computableIn_memBool.comp (ComputableIn.snd (α := ℕ) (β := ℕ))
  (hmem.list_range_map.comp (ComputableIn.id.pair ComputableIn.id)).of_eq fun _ ↦
    congrArg Part.some (by simp [Set.oraclePrefix_def])

private noncomputable def evalCodeBoolList (X : Set ℕ) (c : Code) (B : ℕ) (τ : List Bool) :
    Option (List Bool) :=
  (Code.evaln (fun z ↦ ((X.oraclePrefix B).map Bool.toNat)[z]?) B c (encode τ)).map
    fun d ↦ List.ofNatBool d.output

private theorem computableIn_evalCodeBoolList (X : Set ℕ) :
    ComputableIn {X.oracle} (fun q : Code × ℕ × List Bool ↦ evalCodeBoolList X q.1 q.2.1 q.2.2) :=
  (Primrec.option_map₁ (list_ofNatBool.comp Code.Halt.primrec_output)).computableIn.comp <|
    primrec_evaln_boolList.computableIn.comp <|
      ((computableIn_oraclePrefix X).comp (ComputableIn.fst.comp ComputableIn.snd)).pair <|
        (ComputableIn.fst.comp ComputableIn.snd).pair <| ComputableIn.fst.pair
          (Primrec.encode.comp (snd.comp snd)).computableIn

private theorem computableIn_evalAt {α : Type*} [Primcodable α] (X : Set ℕ)
    {fc : α → Code} {fb : α → ℕ} {fτ : α → List Bool} (hc : Primrec fc) (hb : Primrec fb)
    (hτ : Primrec fτ) : ComputableIn {X.oracle} (fun a ↦ evalCodeBoolList X (fc a) (fb a) (fτ a)) :=
  (computableIn_evalCodeBoolList X).comp (hc.pair (hb.pair hτ)).computableIn

private theorem exists_evaln_oraclePrefix_of_mem {Y : Set ℕ} {c : Code} {m v : ℕ}
    (h : v ∈ Code.eval Y.oracle c m) : ∃ B d, Code.evaln
      (fun z ↦ ((Y.oraclePrefix B).map Bool.toNat)[z]?) B c m = some d ∧ d.output = v := by
  rw [show Y.oracle = ((Y.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) from funext Y.oracle_apply,
    Code.mem_eval_iff_exists_evaln_range_map] at h
  obtain ⟨B, d, hd, ho⟩ := h
  exact ⟨B, d, by simpa [Set.map_toNat_oraclePrefix] using hd, ho⟩

private theorem evalCodeBoolList_eq_some_of_isComputedByCode {T : SplittingTree} {X : Set ℕ}
    {c : Code} (hc : T.IsComputedByCode X c) (τ : List Bool) :
    ∃ B : ℕ, evalCodeBoolList X c B τ = some (T τ) := by
  obtain ⟨B, _, hd, ho⟩ := exists_evaln_oraclePrefix_of_mem
    (Part.eq_some_iff.mp ((isComputedByCode_iff.mp hc) τ))
  exact ⟨B, by dsimp only [evalCodeBoolList]; rw [hd]; simp [ho]⟩

private theorem evalCodeBoolList_sound {T : SplittingTree} {X : Set ℕ} {c : Code}
    (hc : T.IsComputedByCode X c) {B : ℕ} {τ u : List Bool}
    (h : evalCodeBoolList X c B τ = some u) : u = T τ := by
  obtain ⟨d, hd, hu⟩ := Option.map_eq_some_iff.mp h
  have hm : d.output ∈ Code.eval X.oracle c (encode τ) := Code.evaln_sound hd fun _ _ _ hv ↦
    (X.extendsOraclePrefix_oraclePrefix B).mem_oracle_of_getElem?_map hv
  rw [(isComputedByCode_iff.mp hc) τ, Part.mem_some_iff] at hm
  rw [← hu, hm, List.ofNatBool_encode]

private theorem evalCodeBoolList_mono {X : Set ℕ} {c : Code} {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂)
    {τ u : List Bool} (h : evalCodeBoolList X c B₁ τ = some u) :
    evalCodeBoolList X c B₂ τ = some u := by
  obtain ⟨d, hd, hu⟩ := Option.map_eq_some_iff.mp h
  have hd₂ : Code.evaln (fun z ↦ ((X.oraclePrefix B₂).map Bool.toNat)[z]?) B₂ c (encode τ) =
      some d := Code.evaln_mono hle <| Code.evaln_eq_some_of_eqOn hd fun z hz ↦ by
    have h₁ : z < (X.oraclePrefix B₁).length := by
      simpa using lt_of_lt_of_le hz (Code.evaln_use_le hd)
    have h₂ : z < (X.oraclePrefix B₂).length := by simpa using h₁.trans_le (by simpa using hle)
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Set.getElem_oraclePrefix, Set.getElem_oraclePrefix]
  dsimp only [evalCodeBoolList]
  rw [hd₂]
  simp [hu]

private theorem exists_evaln_of_oracle_eq {y₀ y₁ : Set ℕ} {e m : ℕ}
    (hyeq : y₀.oracle = Code.eval y₁.oracle (ofNat Code e)) : ∃ st d, Code.evaln
      (fun z ↦ ((y₁.oraclePrefix st).map Bool.toNat)[z]?) st (ofNat Code e) m = some d := by
  obtain ⟨st, d, hd, _⟩ := exists_evaln_oraclePrefix_of_mem
    (by rw [← hyeq, Set.oracle_apply]; exact Part.mem_some (y₀.indicator (1 : ℕ → ℕ) m))
  exact ⟨st, d, hd⟩

private theorem exists_ofNat_eq_of_le {y₀ y₁ : Set ℕ} (h : y₀.oracle ≤ᵀ y₁.oracle) :
    ∃ e : ℕ, y₀.oracle = Code.eval y₁.oracle (ofNat Code e) :=
  let ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp h
  ⟨encode c, hc.symm.trans (congrArg (Code.eval y₁.oracle) (ofNat_encode c).symm)⟩

private def firstDiff (u₀ u₁ : List Bool) : ℕ :=
  (List.range (min u₀.length u₁.length)).foldr
    (fun j acc ↦ if u₀[j]? = u₁[j]? then acc else j) 0

private theorem primrec_firstDiff : Primrec₂ firstDiff :=
  list_foldr (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
    (const 0) ((ite ((Primrec.eq (α := Option Bool)).comp ((list_getElem? (α := Bool)).comp
      (fst.comp fst) (fst.comp snd)) ((list_getElem? (α := Bool)).comp (snd.comp fst)
      (fst.comp snd))) (snd.comp snd) (fst.comp snd)).to₂)

private theorem firstDiff_spec {u₀ u₁ : List Bool} (h0 : ¬ u₀ <+: u₁) (h1 : ¬ u₁ <+: u₀) :
    firstDiff u₀ u₁ < min u₀.length u₁.length ∧ u₀[firstDiff u₀ u₁]? ≠ u₁[firstDiff u₀ u₁]? := by
  obtain ⟨m₀, hm₀, hne⟩ := exists_diff_index_of_incomparable h0 h1
  have hfold (l : List ℕ) (hl : ∃ j ∈ l, u₀[j]? ≠ u₁[j]?) :
      let r := l.foldr (fun j acc ↦ if u₀[j]? = u₁[j]? then acc else j) 0
      r ∈ l ∧ u₀[r]? ≠ u₁[r]? := by
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rcases hl with ⟨j, hm, hj⟩
      dsimp only [List.foldr_cons]
      by_cases ha : u₀[a]? = u₁[a]?
      · rcases List.mem_cons.mp hm with rfl | hj'
        · exact absurd ha hj
        obtain ⟨r1, r2⟩ := ih ⟨j, hj', hj⟩
        simp [ha, r1, r2]
      · simp [ha]
  simpa [firstDiff, List.mem_range] using hfold _ ⟨m₀, List.mem_range.mpr hm₀, hne⟩

private noncomputable def bothChildrenHalt (X : Set ℕ) (c : Code) (B : ℕ) : Bool :=
  (evalCodeBoolList X c B [false]).isSome && (evalCodeBoolList X c B [true]).isSome

private noncomputable def childDiffInfo (X : Set ℕ) (c : Code) : List Bool × ℕ :=
  let B := (optionFind (bothChildrenHalt X) c).getD 0
  let u₀ := (evalCodeBoolList X c B [false]).getD []
  (u₀, firstDiff u₀ ((evalCodeBoolList X c B [true]).getD []))

private theorem computableIn_childDiffInfo (X : Set ℕ) :
    ComputableIn {X.jump.oracle} (childDiffInfo X) := by
  have hc (b : Bool) := computableIn_opt_isSome
    (computableIn_evalAt (α := Code × ℕ) X fst snd (const [b]))
  have hP : ComputableIn₂ {X.oracle} (bothChildrenHalt X) :=
    Primrec.and.computableIn.comp ((hc false).pair (hc true))
  have hB := computableIn_opt_getD (computableIn_jump_optionFind hP) 0
  have hu (b : Bool) := computableIn_opt_getD ((ComputableIn.mono_oracle X.turingReducible_jump
    (computableIn_evalCodeBoolList X)).comp (ComputableIn.id.pair (hB.pair
      (ComputableIn.const [b])))) []
  exact (hu false).pair (primrec_firstDiff.computableIn.comp ((hu false).pair (hu true)))

private theorem childDiffInfo_eq {T : SplittingTree} {X : Set ℕ} {c : Code}
    (hc : T.IsComputedByCode X c) :
    childDiffInfo X c = (T [false], firstDiff (T [false]) (T [true])) := by
  obtain ⟨B₀, hB₀⟩ := evalCodeBoolList_eq_some_of_isComputedByCode hc [false]
  obtain ⟨B₁, hB₁⟩ := evalCodeBoolList_eq_some_of_isComputedByCode hc [true]
  obtain ⟨B, hB, hs⟩ := optionFind_exists_spec (P := bothChildrenHalt X) (a := c) ⟨max B₀ B₁, by
    simp [bothChildrenHalt, evalCodeBoolList_mono (le_max_left B₀ B₁) hB₀,
      evalCodeBoolList_mono (le_max_right B₀ B₁) hB₁]⟩
  simp only [bothChildrenHalt, Bool.and_eq_true, Option.isSome_iff_exists] at hs
  obtain ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ := hs
  simp [childDiffInfo, hB, hu₀, hu₁, evalCodeBoolList_sound hc hu₀, evalCodeBoolList_sound hc hu₁]

private theorem evaln_childDiff_contradiction {T₀ : SplittingTree} {y₀ y₁ : Set ℕ} {e : ℕ}
    {u : List Bool} {s : ℕ} {d : Code.Halt} (hext : Set.ExtendsOraclePrefix u y₁)
    (hd : Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) s (ofNat Code e)
      (firstDiff (T₀ [false]) (T₀ [true])) = some d)
    (hyeq : y₀.oracle = Code.eval y₁.oracle (ofNat Code e))
    (hy₀ : ∀ k : ℕ, ∃ τ : List Bool, y₀.oraclePrefix k <+: (T₀.cone [decide ((T₀ [false])[
      firstDiff (T₀ [false]) (T₀ [true])]? = some (decide (d.output = 1)))]) τ) : False := by
  set m₀ := firstDiff (T₀ [false]) (T₀ [true])
  have hinc := T₀.incomparable_children []
  simp only [List.nil_append] at hinc
  obtain ⟨hm₀, hdiff⟩ := firstDiff_spec hinc.1 hinc.2
  have hs : d.output ∈ Code.eval y₁.oracle (ofNat Code e) m₀ :=
    Code.evaln_sound hd fun _ _ _ hv ↦ hext.mem_oracle_of_getElem?_map hv
  rw [← hyeq, Set.oracle_apply, Part.mem_some_iff] at hs
  set v := decide (d.output = 1)
  set b := decide ((T₀ [false])[m₀]? = some v)
  have hb : m₀ < (T₀ [b]).length := by cases b <;> omega
  have hne : (T₀ [b])[m₀]? ≠ some v := by
    by_cases h0 : (T₀ [false])[m₀]? = some v
    · rw [show b = true by simp [b, h0]]; exact fun heq ↦ hdiff (h0.trans heq.symm)
    · rw [show b = false by simp [b, h0]]; exact h0
  obtain ⟨τ, hp⟩ := hy₀ (m₀ + 1)
  rw [cone_apply] at hp
  have hg := (hp.getElem (by simp)).trans ((T₀.prefix_append_left [b] τ).getElem hb).symm
  rw [Set.getElem_oraclePrefix] at hg
  refine hne ?_
  rw [List.getElem?_eq_getElem hb, ← hg]
  by_cases hm : m₀ ∈ y₀ <;> simp_all [Set.memBool_eq_true_iff, Set.memBool_eq_false_iff, v]

/-! ### Pass 0: diagonalizing against `X`-computable sets -/

private noncomputable def pass0HaltAt (X : Set ℕ) (p : ℕ × List Bool × ℕ) (st : ℕ) : Bool :=
  (Code.evaln (fun z ↦ ((X.oraclePrefix st).map Bool.toNat)[z]?) st (ofNat Code p.1) p.2.2).isSome

private noncomputable def pass0Delta (X : Set ℕ) (q : ℕ × Code) : List Bool :=
  let info := childDiffInfo X q.2
  let st := (optionFind (pass0HaltAt X) (q.1, info)).getD 0
  [diagBit (X.oraclePrefix st) st q.1 info.2 info.1]

private noncomputable def pass0Code (X : Set ℕ) (e : ℕ) (c : Code) : Code :=
  coneCode X c (pass0Delta X (e, c))

private theorem computableIn_pass0Code (X : Set ℕ) :
    ComputableIn {X.jump.oracle} (fun q : ℕ × Code ↦ pass0Code X q.1 q.2) := by
  have hhalt : ComputableIn₂ {X.oracle} (pass0HaltAt X) := computableIn_opt_isSome <|
    primrec_evaln_boolList_ofNat.computableIn.comp <| ((computableIn_oraclePrefix X).comp
      ComputableIn.snd).pair <| ComputableIn.snd.pair <|
      (fst.comp fst).computableIn.pair (snd.comp (snd.comp fst)).computableIn
  have hinfo := ComputableIn.fst.pair
    ((computableIn_childDiffInfo X).comp (ComputableIn.snd (α := ℕ) (β := Code)))
  have hst := computableIn_opt_getD ((computableIn_jump_optionFind hhalt).comp hinfo) 0
  have hdb := primrec_diagBit.computableIn.comp <| ((ComputableIn.mono_oracle
    X.turingReducible_jump (computableIn_oraclePrefix X)).comp hst).pair <| hst.pair <|
    ComputableIn.fst.pair <| (ComputableIn.snd.comp (ComputableIn.snd.comp hinfo)).pair
      (ComputableIn.fst.comp (ComputableIn.snd.comp hinfo))
  exact ((primrec₂_coneCode X).to_comp.computableIn.comp (ComputableIn.snd.pair
    (list_cons.computableIn.comp (hdb.pair (ComputableIn.const []))))).of_eq
    fun _ ↦ congrArg Part.some rfl

private theorem pass0_kill {T : SplittingTree} {X : Set ℕ} {c : Code} {e : ℕ}
    (hc : T.IsComputedByCode X c) {y : Set ℕ}
    (hy : ∀ k : ℕ, ∃ τ : List Bool, y.oraclePrefix k <+: (T.cone (pass0Delta X (e, c))) τ) :
    y.oracle ≠ Code.eval X.oracle (ofNat Code e) := by
  have hinfo := childDiffInfo_eq hc
  set m₀ := firstDiff (T [false]) (T [true])
  intro hyeq
  by_cases hex : ∃ st : ℕ, pass0HaltAt X (e, T [false], m₀) st = true
  · obtain ⟨st, hf, hst⟩ := optionFind_exists_spec hex
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hst
    have hdelta : pass0Delta X (e, c) =
        [decide ((T [false])[m₀]? = some (decide (d.output = 1)))] := by
      simp only [pass0Delta, hinfo, hf, Option.getD_some, diagBit, hd, Option.map_some]
    exact evaln_childDiff_contradiction (X.extendsOraclePrefix_oraclePrefix st) hd hyeq
      (hdelta ▸ hy)
  · obtain ⟨st, d, hd⟩ := exists_evaln_of_oracle_eq hyeq (m := m₀)
    exact hex ⟨st, by dsimp only [pass0HaltAt]; rw [hd]; rfl⟩

/-! ### Pass 1: Spector `e`-splitting dichotomy -/

private noncomputable def findAllPred (P : (Code × ℕ) × ℕ → ℕ → Bool) (q : Code × ℕ) (u : ℕ) :
    Bool := by classical exact decide (∀ v : ℕ, P (q, u) v = true)

private theorem computableIn_findAll {X : Set ℕ} {P : (Code × ℕ) × ℕ → ℕ → Bool}
    (hP : ComputableIn₂ {X.oracle} P) :
    ComputableIn {X.jump.jump.oracle} (optionFind (findAllPred P)) := by classical
  exact computableIn_jump_optionFind (Z := X.jump) ((computableIn_jump_decide_forall hP).of_eq
    fun _ ↦ congrArg Part.some <| by simp only [findAllPred])

private noncomputable def findAllBranchCode (X : Set ℕ) (P : (Code × ℕ) × ℕ → ℕ → Bool)
    (δ : ℕ → List Bool) (fb : Code → ℕ → Code) (e : ℕ) (c : Code) : Code :=
  let u := optionFind (findAllPred P) (c, e)
  if u.isSome then coneCode X c (δ (u.getD 0)) else fb c e

private theorem computableIn_findAllBranchCode (X : Set ℕ) {P : (Code × ℕ) × ℕ → ℕ → Bool}
    {δ : ℕ → List Bool} {fb : Code → ℕ → Code} (hP : ComputableIn₂ {X.oracle} P)
    (hδ : Primrec δ) (hfb : Primrec₂ fb) :
    ComputableIn {X.jump.jump.oracle} (fun q : ℕ × Code ↦ findAllBranchCode X P δ fb q.1 q.2) :=
  have hu := (computableIn_findAll hP).comp (ComputableIn.snd.pair ComputableIn.fst)
  computableIn_ite_bool (computableIn_opt_isSome hu)
    ((primrec₂_coneCode X).to_comp.computableIn.comp (ComputableIn.snd.pair
      (hδ.computableIn.comp (computableIn_opt_getD hu 0))))
    (hfb.to_comp.computableIn.comp (ComputableIn.snd.pair ComputableIn.fst))

private noncomputable def pass1FailBool (X : Set ℕ) (q : (Code × ℕ) × ℕ) (v : ℕ) : Bool :=
  let t := (decode (α := (List Bool × List Bool) × (ℕ × ℕ) × ℕ) v).getD (([], []), (0, 0), 0)
  let o₁ := evalCodeBoolList X q.1.1 t.2.2 (List.ofNatBool q.2 ++ t.1.1)
  let o₂ := evalCodeBoolList X q.1.1 t.2.2 (List.ofNatBool q.2 ++ t.1.2)
  !(o₁.isSome && o₂.isSome) || !splitsAtBool q.1.2 (o₁.getD []) (o₂.getD []) t.2.1.1 t.2.1.2

private theorem computableIn_pass1FailBool (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (pass1FailBool X) := by
  let Q := ((Code × ℕ) × ℕ) × ℕ
  have ht : Primrec (fun p : Q ↦ (decode (α := (List Bool × List Bool) × (ℕ × ℕ) × ℕ)
      p.2).getD (([], []), (0, 0), 0)) := option_getD.comp (Primrec.decode.comp snd) (const _)
  have ho (s : List Bool × List Bool → List Bool) (hs : Primrec s) :=
    computableIn_evalAt (α := Q) X (fst.comp (fst.comp fst)) (snd.comp (snd.comp ht))
      (list_append.comp (list_ofNatBool.comp (snd.comp fst)) (hs.comp (fst.comp ht)))
  have hfin : Primrec (fun a : Q × Option (List Bool) × Option (List Bool) ↦
      !(a.2.1.isSome && a.2.2.isSome) || !splitsAtBool a.1.1.1.2 (a.2.1.getD []) (a.2.2.getD [])
        ((decode a.1.2).getD ((([] : List Bool), []), (0, 0), 0)).2.1.1
        ((decode a.1.2).getD ((([] : List Bool), []), (0, 0), 0)).2.1.2) :=
    Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (option_isSome.comp (fst.comp snd))
      (option_isSome.comp (snd.comp snd)))) (Primrec.not.comp (primrec_splitsAtBool.comp <|
        (snd.comp (fst.comp (fst.comp fst))).pair <|
        (option_getD.comp (fst.comp snd) (const [])).pair <|
        (option_getD.comp (snd.comp snd) (const [])).pair (fst.comp (snd.comp (ht.comp fst)))))
  exact (hfin.computableIn.comp (ComputableIn.id.pair ((ho Prod.fst fst).pair
    (ho Prod.snd snd)))).of_eq fun _ ↦ congrArg Part.some rfl

private noncomputable abbrev pass1Code (X : Set ℕ) : ℕ → Code → Code :=
  findAllBranchCode X (pass1FailBool X) List.ofNatBool (eSplitCode X)

private theorem pass1Fail_iff {T : SplittingTree} {X : Set ℕ} {c : Code} {e u : ℕ}
    (hc : T.IsComputedByCode X c) :
    (∀ v : ℕ, pass1FailBool X ((c, e), u) v = true) ↔ ∀ (σ₁ σ₂ : List Bool) (m st : ℕ),
      splitsAtBool e (T (List.ofNatBool u ++ σ₁)) (T (List.ofNatBool u ++ σ₂)) m st = false := by
  set δ := List.ofNatBool u
  refine ⟨fun hv σ₁ σ₂ m st ↦ ?_, fun hsp v ↦ ?_⟩
  · obtain ⟨B₁, hB₁⟩ := evalCodeBoolList_eq_some_of_isComputedByCode hc (δ ++ σ₁)
    obtain ⟨B₂, hB₂⟩ := evalCodeBoolList_eq_some_of_isComputedByCode hc (δ ++ σ₂)
    simpa [pass1FailBool, δ, Encodable.encodek, evalCodeBoolList_mono (le_max_left B₁ B₂) hB₁,
      evalCodeBoolList_mono (le_max_right B₁ B₂) hB₂] using
        hv (encode ((σ₁, σ₂), (m, st), max B₁ B₂))
  · dsimp only [pass1FailBool]
    set t := (decode (α := (List Bool × List Bool) × (ℕ × ℕ) × ℕ) v).getD (([], []), (0, 0), 0)
    cases h1 : evalCodeBoolList X c t.2.2 (δ ++ t.1.1) with
    | none => rfl
    | some _ =>
      cases h2 : evalCodeBoolList X c t.2.2 (δ ++ t.1.2) with
      | none => simp
      | some _ =>
        rw [evalCodeBoolList_sound hc h1, evalCodeBoolList_sound hc h2]
        simp [hsp]

private noncomputable def pass1Tree (X : Set ℕ) (e : ℕ) (T : SplittingTree) (c : Code) :
    SplittingTree := by classical
  exact if hs : (optionFind (findAllPred (pass1FailBool X)) (c, e)).isSome then
    T.cone (List.ofNatBool ((optionFind (findAllPred (pass1FailBool X)) (c, e)).getD 0))
  else if h : T.IsComputedByCode X c then
    T.eSplitSubtree e ((not_exists_not_hasESplit_iff_dense T e).mp fun ⟨δ, hδ⟩ ↦ by
      obtain ⟨u, hu, _⟩ := optionFind_exists_spec (P := findAllPred (pass1FailBool X)) (a := (c, e))
        ⟨encode δ, by simpa [findAllPred] using (pass1Fail_iff h).mpr (by simpa using hδ)⟩
      simp [hu] at hs)
  else T

private theorem pass1Tree_spec {T : SplittingTree} {X : Set ℕ} {c : Code} (e : ℕ)
    (hc : T.IsComputedByCode X c) : (pass1Tree X e T c).IsSubtreeOf T ∧
      (pass1Tree X e T c).IsComputedByCode X (pass1Code X e c) := by
  dsimp only [pass1Tree, pass1Code, findAllBranchCode]
  split_ifs
  · exact ⟨T.cone_isSubtreeOf _, isComputedByCode_coneCode hc _⟩
  · exact ⟨T.eSplitSubtree_isSubtreeOf _ _, isComputedByCode_eSplitCode hc _⟩

/-! ### Pass 2: splitting distinct infinite paths (`y₀ ⊥ᵀ y₁`) -/

private noncomputable def pass2WitBool (X : Set ℕ) (q : ℕ × ℕ × Code) (w : ℕ) : Bool :=
  let o := evalCodeBoolList X q.2.2 w.unpair.2.unpair.1 (List.ofNatBool w.unpair.1)
  o.isSome && (Code.evaln (fun z ↦ ((o.getD []).map Bool.toNat)[z]?)
    w.unpair.2.unpair.2 (ofNat Code q.1) q.2.1).isSome

private noncomputable def pass2PairInfo (X : Set ℕ) (e : ℕ) (c₀ c₁ : Code) : Bool × List Bool :=
  let info := childDiffInfo X c₀
  let wopt := optionFind (pass2WitBool X) (e, info.2, c₁)
  let w := wopt.getD 0
  let τ := List.ofNatBool w.unpair.1
  let u := (evalCodeBoolList X c₁ w.unpair.2.unpair.1 τ).getD []
  if wopt.isSome then (diagBit u w.unpair.2.unpair.2 e info.2 info.1, τ) else (false, [])

private noncomputable def pass2PairCodes (X : Set ℕ) (e : ℕ) (p : Code × Code) : Code × Code :=
  let r := pass2PairInfo X e p.1 p.2
  (coneCode X p.1 [r.1], coneCode X p.2 r.2)

private noncomputable def pass2PairTrees (X : Set ℕ) (e : ℕ) (T₀ T₁ : SplittingTree)
    (c₀ c₁ : Code) : SplittingTree × SplittingTree :=
  let r := pass2PairInfo X e c₀ c₁
  (T₀.cone [r.1], T₁.cone r.2)

private noncomputable def pass2StepCode (X : Set ℕ) (e : ℕ) (lvl : List Code) (k : ℕ) :
    List Code :=
  let N := lvl.length
  let i := k / N
  let j := k % N
  if i < N ∧ j < N ∧ i ≠ j then
    let p := pass2PairCodes X e (lvl.getD i (encodeOracleCode X), lvl.getD j (encodeOracleCode X))
    (lvl.set i p.1).set j p.2
  else lvl

private noncomputable def pass2LevelCode (X : Set ℕ) (e : ℕ) (lvl : List Code) : List Code :=
  Nat.rec lvl (fun k l ↦ pass2StepCode X e l k) (lvl.length * lvl.length)

private theorem computableIn_pass2WitBool (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (pass2WitBool X) := by
  let Q := (ℕ × ℕ × Code) × ℕ
  have ho := computableIn_evalAt (α := Q) X (snd.comp (snd.comp fst))
    (primrec_u1.comp (primrec_u2.comp snd)) (list_ofNatBool.comp (primrec_u1.comp snd))
  have hfin : Primrec (fun a : Q × Option (List Bool) ↦ a.2.isSome && (Code.evaln
      (fun z ↦ ((a.2.getD []).map Bool.toNat)[z]?) a.1.2.unpair.2.unpair.2 (ofNat Code a.1.1.1)
        a.1.1.2.1).isSome) := Primrec.and.comp (option_isSome.comp snd) (option_isSome.comp
    (primrec_evaln_boolList_ofNat.comp ((option_getD.comp snd (const [])).pair ((primrec_u2.comp
      (primrec_u2.comp (snd.comp fst))).pair ((fst.comp (fst.comp fst)).pair
        (fst.comp (snd.comp (fst.comp fst))))))))
  exact (hfin.computableIn.comp (ComputableIn.id.pair ho)).of_eq fun _ ↦ congrArg Part.some rfl

private theorem computableIn_pass2PairCodes (X : Set ℕ) :
    ComputableIn {X.jump.oracle} (fun q : ℕ × Code × Code ↦ pass2PairCodes X q.1 q.2) := by
  let Q := ℕ × Code × Code
  let R := Q × (List Bool × ℕ) × Option ℕ × List Bool
  have hinfo := (computableIn_childDiffInfo X).comp
    (fst.comp (snd (α := ℕ) (β := Code × Code))).computableIn
  have hwopt := (computableIn_jump_optionFind (computableIn_pass2WitBool X)).comp <|
    ComputableIn.fst.pair ((ComputableIn.snd.comp hinfo).pair
      (ComputableIn.snd.comp ComputableIn.snd))
  have hw := computableIn_opt_getD hwopt 0
  have hu := computableIn_opt_getD ((ComputableIn.mono_oracle X.turingReducible_jump
    (computableIn_evalCodeBoolList X)).comp <| (ComputableIn.snd.comp ComputableIn.snd).pair <|
    ((primrec_u1.comp primrec_u2).computableIn.comp hw).pair
      (list_ofNatBool.computableIn.comp (primrec_u1.computableIn.comp hw))) []
  have hwf : Primrec (fun a : R ↦ a.2.2.1.getD 0) :=
    option_getD.comp (fst.comp (snd.comp snd)) (const 0)
  have hdb := primrec_diagBit.comp <| (snd.comp (snd.comp snd)).pair <|
    ((primrec_u2.comp primrec_u2).comp hwf).pair <| (fst.comp fst).pair <|
    (snd.comp (fst.comp snd)).pair (fst.comp (fst.comp snd))
  have hr := cond (option_isSome.comp (fst.comp (snd.comp snd)))
    (hdb.pair (list_ofNatBool.comp (primrec_u1.comp hwf))) (const (false, []))
  have hcore := ((primrec₂_coneCode X).comp (fst.comp (snd.comp fst))
    (list_cons.comp (fst.comp hr) (const []))).pair
    ((primrec₂_coneCode X).comp (snd.comp (snd.comp fst)) (snd.comp hr))
  exact (hcore.computableIn.comp (ComputableIn.id.pair (hinfo.pair (hwopt.pair hu)))).of_eq
    fun q ↦ congrArg Part.some <| by
      dsimp only [Function.comp_apply, pass2PairCodes, pass2PairInfo]
      cases optionFind (pass2WitBool X) (q.1, (childDiffInfo X q.2.1).2, q.2.2) <;> rfl

private theorem computableIn_pass2LevelCode (X : Set ℕ) :
    ComputableIn {X.jump.oracle} (fun q : ℕ × List Code ↦ pass2LevelCode X q.1 q.2) := by
  let P := (ℕ × List Code) × ℕ × List Code
  have hk : ComputableIn {X.jump.oracle} (fun p : P ↦ p.2.1) := (fst.comp snd).computableIn
  have hl : ComputableIn {X.jump.oracle} (fun p : P ↦ p.2.2) := (snd.comp snd).computableIn
  have hN := list_length.computableIn.comp hl
  have hi := nat_div.computableIn.comp (hk.pair hN)
  have hj := nat_mod.computableIn.comp (hk.pair hN)
  have hp := (computableIn_pass2PairCodes X).comp <| (ComputableIn.fst.comp ComputableIn.fst).pair
    <| ((list_getD (encodeOracleCode X)).computableIn.comp (hl.pair hi)).pair
      ((list_getD (encodeOracleCode X)).computableIn.comp (hl.pair hj))
  have hcond := Primrec.and.computableIn.comp <| (nat_lt.decide.computableIn.comp (hi.pair hN)).pair
    <| Primrec.and.computableIn.comp ((nat_lt.decide.computableIn.comp (hj.pair hN)).pair
      (Primrec.not.computableIn.comp (Primrec.eq.decide.computableIn.comp (hi.pair hj))))
  have hset := list_set.computableIn.comp <| (list_set.computableIn.comp
    (hl.pair (hi.pair (ComputableIn.fst.comp hp)))).pair (hj.pair (ComputableIn.snd.comp hp))
  have hstep : ComputableIn₂ {X.jump.oracle} (fun (q : ℕ × List Code) (kl : ℕ × List Code) ↦
      pass2StepCode X q.1 kl.2 kl.1) := (computableIn_ite_bool hcond hset hl).of_eq fun p ↦
    congrArg Part.some <| by
      dsimp only [Function.comp_apply, pass2StepCode]
      by_cases h : p.2.1 / p.2.2.length < p.2.2.length ∧ p.2.1 % p.2.2.length < p.2.2.length ∧
        p.2.1 / p.2.2.length ≠ p.2.1 % p.2.2.length <;> simp [h]
  exact (ComputableIn.nat_rec (nat_mul.comp (list_length.comp snd)
    (list_length.comp snd)).computableIn ComputableIn.snd hstep).of_eq
    fun _ ↦ congrArg Part.some rfl

private theorem pass2PairTrees_kill {T₀ T₁ : SplittingTree} {X : Set ℕ} {c₀ c₁ : Code} (e : ℕ)
    (h₀ : T₀.IsComputedByCode X c₀) (h₁ : T₁.IsComputedByCode X c₁) {T₀' T₁' : SplittingTree}
    (hsub₀ : T₀'.IsSubtreeOf (pass2PairTrees X e T₀ T₁ c₀ c₁).1)
    (hsub₁ : T₁'.IsSubtreeOf (pass2PairTrees X e T₀ T₁ c₀ c₁).2) {y₀ y₁ : Set ℕ}
    (hy₀ : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix (T₀' σ) y₀)
    (hy₁ : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix (T₁' σ) y₁) :
    y₀.oracle ≠ Code.eval y₁.oracle (ofNat Code e) := by
  have hinfo := childDiffInfo_eq h₀
  set m₀ := firstDiff (T₀ [false]) (T₀ [true])
  have hy₀_pre := forall_exists_oraclePrefix_prefix_of_forall_exists_length
    (hsub₀.forall_exists_length_extendsOraclePrefix hy₀)
  have hy₁_pre := forall_exists_oraclePrefix_prefix_of_forall_exists_length
    (hsub₁.forall_exists_length_extendsOraclePrefix hy₁)
  intro hyeq
  cases hfw : optionFind (pass2WitBool X) (e, m₀, c₁) with
  | some w =>
    -- Step 1: witness found; diagonalize `y₀(m₀)` against `Φ_e^{T₁ τ}(m₀)`.
    have hw := optionFind_eq_some_spec hfw
    dsimp only [pass2WitBool] at hw
    rw [Bool.and_eq_true, Option.isSome_iff_exists] at hw
    obtain ⟨⟨u, hev⟩, hs⟩ := hw
    have hu := evalCodeBoolList_sound h₁ hev
    set τ := List.ofNatBool w.unpair.1
    rw [hev, hu, Option.getD_some, Option.isSome_iff_exists] at hs
    obtain ⟨d, hd⟩ := hs
    have hpi : pass2PairInfo X e c₀ c₁ = (decide ((T₀ [false])[m₀]? = some (decide (d.output = 1))),
        τ) := by simp only [pass2PairInfo, hinfo, hfw, τ, Option.isSome_some, Option.getD_some,
        ↓reduceIte, hev, hu, diagBit, hd, Option.map_some]
    dsimp only [pass2PairTrees] at hy₀_pre hy₁_pre
    rw [hpi] at hy₀_pre hy₁_pre
    obtain ⟨σ₁, hσ₁⟩ := hy₁_pre (T₁ τ).length
    rw [cone_apply] at hσ₁
    have hp₁ : y₁.oraclePrefix (T₁ τ).length = T₁ τ := List.ext_getElem (by simp) fun j hj _ ↦
      (hσ₁.getElem hj).trans ((T₁.prefix_append_left τ σ₁).getElem (by simpa using hj)).symm
    exact evaln_childDiff_contradiction
      (hp₁ ▸ y₁.extendsOraclePrefix_oraclePrefix _) hd hyeq hy₀_pre
  | none =>
    -- Step 2: no witness; totality of `Φ_e^{y₁}(m₀)` yields a witness, contradicting `none`.
    dsimp only [pass2PairTrees] at hy₁_pre
    rw [show pass2PairInfo X e c₀ c₁ = (false, []) by simp [pass2PairInfo, hinfo, hfw]] at hy₁_pre
    obtain ⟨st, d, hd⟩ := exists_evaln_of_oracle_eq hyeq (m := m₀)
    obtain ⟨τ, hpre⟩ := hy₁_pre st
    rw [cone_apply, List.nil_append] at hpre
    obtain ⟨B, hB⟩ := evalCodeBoolList_eq_some_of_isComputedByCode h₁ τ
    obtain ⟨w', hw', -⟩ := optionFind_exists_spec (P := pass2WitBool X) (a := (e, m₀, c₁))
      ⟨Nat.pair (encode τ) (Nat.pair B st), by simp only [pass2WitBool, Nat.unpair_pair,
        List.ofNatBool_encode, hB, Option.isSome_some, Option.getD_some, Bool.true_and,
        evaln_boolList_isPrefix hpre (by simp) hd]⟩
    rw [hw'] at hfw
    cases hfw

private noncomputable def pass2StepState (X : Set ℕ) (e : ℕ)
    (st : List SplittingTree × List Code) (k : ℕ) : List SplittingTree × List Code :=
  (let N := st.2.length
   let i := k / N
   let j := k % N
   if i < N ∧ j < N ∧ i ≠ j then
     let pT := pass2PairTrees X e (st.1.getD i (encodeOracle X)) (st.1.getD j (encodeOracle X))
       (st.2.getD i (encodeOracleCode X)) (st.2.getD j (encodeOracleCode X))
     (st.1.set i pT.1).set j pT.2
   else st.1, pass2StepCode X e st.2 k)

private noncomputable def pass2LoopState (X : Set ℕ) (e : ℕ) (trees : List SplittingTree)
    (lvl : List Code) (k : ℕ) : List SplittingTree × List Code :=
  Nat.rec (trees, lvl) (fun m s ↦ pass2StepState X e s m) k

private theorem pass2StepState_spec (X : Set ℕ) (e : ℕ) {st : List SplittingTree × List Code}
    (hlen : st.1.length = st.2.length) (hcode : ∀ m < st.1.length,
      (st.1.getD m (encodeOracle X)).IsComputedByCode X (st.2.getD m (encodeOracleCode X)))
    (k : ℕ) : let st' := pass2StepState X e st k
    st'.1.length = st.1.length ∧ st'.2.length = st.2.length ∧ ∀ m < st.1.length,
      (st'.1.getD m (encodeOracle X)).IsSubtreeOf (st.1.getD m (encodeOracle X)) ∧
      (st'.1.getD m (encodeOracle X)).IsComputedByCode X (st'.2.getD m (encodeOracleCode X)) := by
  dsimp only [pass2StepState, pass2StepCode]
  split_ifs with hc
  · refine ⟨by simp, by simp, fun m hm ↦ ?_⟩
    by_cases hmj : m = k % st.2.length
    · subst hmj
      rw [getD_set_self (by simp; omega), getD_set_self (by simp; omega)]
      exact ⟨cone_isSubtreeOf _ _,
        isComputedByCode_coneCode (hcode _ (hc.2.1.trans_eq hlen.symm)) _⟩
    · by_cases hmi : m = k / st.2.length
      · subst hmi
        rw [getD_set_ne hmj, getD_set_self (hc.1.trans_eq hlen.symm),
          getD_set_ne hmj, getD_set_self hc.1]
        exact ⟨cone_isSubtreeOf _ _,
          isComputedByCode_coneCode (hcode _ (hc.1.trans_eq hlen.symm)) _⟩
      · rw [getD_set_ne hmj, getD_set_ne hmi, getD_set_ne hmj, getD_set_ne hmi]
        exact ⟨IsSubtreeOf.refl _, hcode m hm⟩
  · exact ⟨rfl, rfl, fun m hm ↦ ⟨IsSubtreeOf.refl _, hcode m hm⟩⟩

private theorem pass2LoopState_spec (X : Set ℕ) (e : ℕ) {trees : List SplittingTree}
    {lvl : List Code} (hlen : trees.length = lvl.length) (hcode : ∀ i < trees.length,
      (trees.getD i (encodeOracle X)).IsComputedByCode X (lvl.getD i (encodeOracleCode X)))
    (k : ℕ) : let st := pass2LoopState X e trees lvl k
    st.2 = Nat.rec lvl (fun m l ↦ pass2StepCode X e l m) k ∧
      st.1.length = trees.length ∧ st.2.length = lvl.length ∧ ∀ i < trees.length,
        (st.1.getD i (encodeOracle X)).IsSubtreeOf (trees.getD i (encodeOracle X)) ∧
        (st.1.getD i (encodeOracle X)).IsComputedByCode X (st.2.getD i (encodeOracleCode X)) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, fun i hi ↦ ⟨IsSubtreeOf.refl _, hcode i hi⟩⟩
  | succ k ih =>
    obtain ⟨hsnd, hl1, hl2, hmem⟩ := ih
    obtain ⟨hs1, hs2, hm⟩ := pass2StepState_spec X e (hl1.trans (hlen.trans hl2.symm))
      (fun m hm ↦ (hmem m (hl1 ▸ hm)).2) k
    exact ⟨congrArg (pass2StepCode X e · k) hsnd, hs1.trans hl1, hs2.trans hl2, fun i hi ↦
      ⟨(hm i (hl1 ▸ hi)).1.trans (hmem i hi).1, (hm i (hl1 ▸ hi)).2⟩⟩

private theorem pass2LevelTrees_kill (X : Set ℕ) (e : ℕ) {trees : List SplittingTree}
    {lvl : List Code} (hlen : trees.length = lvl.length) (hcode : ∀ i < trees.length,
      (trees.getD i (encodeOracle X)).IsComputedByCode X (lvl.getD i (encodeOracleCode X)))
    {i j : ℕ} (hi : i < trees.length) (hj : j < trees.length) (hne : i ≠ j) {y₀ y₁ : Set ℕ}
    (hy₀ : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix
      ((pass2LoopState X e trees lvl (lvl.length * lvl.length)).1.getD i (encodeOracle X) σ) y₀)
    (hy₁ : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix
      ((pass2LoopState X e trees lvl (lvl.length * lvl.length)).1.getD j (encodeOracle X) σ) y₁) :
    y₀.oracle ≠ Code.eval y₁.oracle (ofNat Code e) := by
  -- Step 1: locate the step `k₀ = i * N + j` where pair `(i, j)` is processed.
  set N := lvl.length
  set k₀ := i * N + j
  have hiN : i < N := hlen ▸ hi
  have hjN : j < N := hlen ▸ hj
  have hk₀_eq : k₀ = N * i + j := Nat.mul_comm i N ▸ rfl
  have hk₀_lt : k₀ < N * N := lt_of_lt_of_le (Nat.add_lt_add_left hjN (i * N))
    (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right N hiN)
  obtain ⟨_, hl1, hl2, hmem⟩ := pass2LoopState_spec X e hlen hcode k₀
  set st := pass2LoopState X e trees lvl k₀
  have hdiv : k₀ / st.2.length = i := by
    rw [hl2, hk₀_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjN, add_zero]
  have hmod : k₀ % st.2.length = j := by rw [hl2, hk₀_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hjN]
  -- Step 2: subsequent loop steps only refine trees into subtrees.
  have hgen (m : ℕ) (hm : m < trees.length) (b : ℕ) (hab : k₀ + 1 ≤ b) :
      ((pass2LoopState X e trees lvl b).1.getD m (encodeOracle X)).IsSubtreeOf
        ((pass2LoopState X e trees lvl (k₀ + 1)).1.getD m (encodeOracle X)) := by
    induction hab with
    | refl => exact IsSubtreeOf.refl _
    | @step k _ ih =>
      obtain ⟨_, k1, k2, km⟩ := pass2LoopState_spec X e hlen hcode k
      exact ((pass2StepState_spec X e (k1.trans (hlen.trans k2.symm))
        (fun x hx ↦ (km x (k1 ▸ hx)).2) k).2.2 m (k1 ▸ hm)).1.trans ih
  have hst (m : ℕ) (hm : m < trees.length) := hgen m hm (N * N) (Nat.succ_le_of_lt hk₀_lt)
  rw [show pass2LoopState X e trees lvl (k₀ + 1) = pass2StepState X e st k₀ from rfl] at hst
  dsimp only [pass2StepState] at hst
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hdiv, hmod]; exact ⟨hl2 ▸ hiN, hl2 ▸ hjN, hne⟩)
    h, hdiv, hmod] at hst
  -- Step 3: apply pairwise separation at step `k₀`.
  have ha := hst i hi
  rw [getD_set_ne hne, getD_set_self (hl1 ▸ hi)] at ha
  have hb := hst j hj
  rw [getD_set_self (by simp [hl1, hj])] at hb
  exact pass2PairTrees_kill e (hmem i hi).2 (hmem j hj).2 ha hb hy₀ hy₁

/-! ### Pass 3: deciding double-jump membership (`e ∈ y''`) -/

private noncomputable def pass3TestBool (X : Set ℕ) (q : (Code × ℕ) × ℕ) (v : ℕ) : Bool :=
  let o := evalCodeBoolList X q.1.1 v.unpair.2
    (List.ofNatBool q.2.unpair.1 ++ List.ofNatBool v.unpair.1)
  !o.isSome || jump2Test q.1.2 q.2.unpair.2 (o.getD [])

private theorem computableIn_pass3TestBool (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (pass3TestBool X) := by
  let Q := ((Code × ℕ) × ℕ) × ℕ
  have ho := computableIn_evalAt (α := Q) X (fst.comp (fst.comp fst))
    (primrec_u2.comp snd) (list_append.comp (list_ofNatBool.comp (primrec_u1.comp
      (snd.comp fst))) (list_ofNatBool.comp (primrec_u1.comp snd)))
  have hfin : Primrec (fun a : Q × Option (List Bool) ↦
      !a.2.isSome || jump2Test a.1.1.1.2 a.1.1.2.unpair.2 (a.2.getD [])) :=
    Primrec.or.comp (Primrec.not.comp (option_isSome.comp snd)) (primrec_jump2Test.comp
      ((snd.comp (fst.comp (fst.comp fst))).pair ((primrec_u2.comp (snd.comp (fst.comp fst))).pair
        (option_getD.comp snd (const [])))))
  exact (hfin.computableIn.comp (ComputableIn.id.pair ho)).of_eq fun _ ↦ congrArg Part.some rfl

private noncomputable abbrev pass3Code (X : Set ℕ) : ℕ → Code → Code :=
  findAllBranchCode X (pass3TestBool X) (fun u ↦ List.ofNatBool u.unpair.1) (killSigma2Code X)

private theorem pass3Test_iff {T : SplittingTree} {X : Set ℕ} {c : Code} {e u : ℕ}
    (hc : T.IsComputedByCode X c) :
    (∀ v : ℕ, pass3TestBool X ((c, e), u) v = true) ↔ ∀ τ' : List Bool,
      List.ofNatBool u.unpair.1 <+: τ' → jump2Test e u.unpair.2 (T τ') = true := by
  set δ := List.ofNatBool u.unpair.1
  refine ⟨?_, fun hall v ↦ ?_⟩
  · rintro hv τ' ⟨σ, rfl⟩
    obtain ⟨B, hB⟩ := evalCodeBoolList_eq_some_of_isComputedByCode hc (δ ++ σ)
    simpa [pass3TestBool, δ, Nat.unpair_pair, List.ofNatBool_encode, hB] using
      hv (Nat.pair (encode σ) B)
  · dsimp only [pass3TestBool]
    cases h1 : evalCodeBoolList X c v.unpair.2 (δ ++ List.ofNatBool v.unpair.1) with
    | none => rfl
    | some _ =>
      rw [evalCodeBoolList_sound hc h1]
      simp [hall _ (List.prefix_append _ _)]

private noncomputable def pass3Tree (X : Set ℕ) (e : ℕ) (T : SplittingTree) (c : Code) :
    SplittingTree := by classical
  exact if hs : (optionFind (findAllPred (pass3TestBool X)) (c, e)).isSome then
    T.cone (List.ofNatBool ((optionFind (findAllPred (pass3TestBool X)) (c, e)).getD 0).unpair.1)
  else if h : T.IsComputedByCode X c then
    T.killSigma2Subtree e fun δ m ↦ by
      by_contra hcon
      push Not at hcon
      obtain ⟨u, hu, _⟩ := optionFind_exists_spec (P := findAllPred (pass3TestBool X)) (a := (c, e))
        ⟨Nat.pair (encode δ) m, by
          simpa [findAllPred] using (pass3Test_iff h).mpr (fun τ' hpre ↦ by
            have hτ' := hcon τ' (by simpa [Nat.unpair_pair, List.ofNatBool_encode] using hpre)
            simpa [Nat.unpair_pair] using Bool.eq_true_of_not_eq_false hτ')⟩
      simp [hu] at hs
  else T

private theorem pass3Tree_spec_and_mem {T : SplittingTree} {X : Set ℕ} {c : Code} (e : ℕ)
    (hc : T.IsComputedByCode X c) : (pass3Tree X e T c).IsSubtreeOf T ∧
      (pass3Tree X e T c).IsComputedByCode X (pass3Code X e c) ∧ ∀ y : Set ℕ,
        (∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧
          Set.ExtendsOraclePrefix ((pass3Tree X e T c) σ) y) →
        (e ∈ y.jump.jump ↔ (optionFind (findAllPred (pass3TestBool X)) (c, e)).isSome = true) := by
  dsimp only [pass3Tree, pass3Code, findAllBranchCode]
  split_ifs with hs
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    have hp := optionFind_eq_some_spec hu
    simp only [findAllPred, decide_eq_true_eq] at hp
    exact ⟨T.cone_isSubtreeOf _, isComputedByCode_coneCode hc _, fun y hy ↦ ⟨fun _ ↦ hs, fun _ ↦
      mem_jump_jump_of_forall_prefix_jump2Test ((pass3Test_iff hc).mp hp) (by simpa [hu] using hy)⟩⟩
  · exact ⟨T.killSigma2Subtree_isSubtreeOf _ _, isComputedByCode_killSigma2Code hc _,
      fun _ hy ↦ ⟨fun he ↦ absurd he (not_mem_jump_jump_of_killSigma2Subtree _ hy),
        fun h ↦ absurd h hs⟩⟩

/-! ### Stage-by-stage level construction and `minimalCoverTree` -/

private noncomputable def stagePassCode (X : Set ℕ) (s : ℕ) (lvl : List Code) : List Code :=
  if s % 4 = 0 then lvl.map (pass0Code X (s / 4))
  else if s % 4 = 1 then lvl.map (pass1Code X (s / 4))
  else if s % 4 = 2 then pass2LevelCode X (s / 4).unpair.1 lvl
  else lvl.map (pass3Code X (s / 4))

private noncomputable def minimalCoverLevel (X : Set ℕ) : ℕ → List Code
  | 0 => [encodeOracleCode X]
  | s + 1 => (stagePassCode X s (minimalCoverLevel X s)).flatMap
      fun c ↦ [coneCode X c [false], coneCode X c [true]]

private noncomputable def stagePassTrees (X : Set ℕ) (s : ℕ) (trees : List SplittingTree)
    (lvl : List Code) : List SplittingTree :=
  if s % 4 = 0 then (trees.zip lvl).map fun p ↦ p.1.cone (pass0Delta X (s / 4, p.2))
  else if s % 4 = 1 then (trees.zip lvl).map fun p ↦ pass1Tree X (s / 4) p.1 p.2
  else if s % 4 = 2 then (pass2LoopState X (s / 4).unpair.1 trees lvl (lvl.length * lvl.length)).1
  else (trees.zip lvl).map fun p ↦ pass3Tree X (s / 4) p.1 p.2

private noncomputable def minimalCoverTrees (X : Set ℕ) : ℕ → List SplittingTree
  | 0 => [encodeOracle X]
  | s + 1 => (stagePassTrees X s (minimalCoverTrees X s)
      (minimalCoverLevel X s)).flatMap fun T ↦ [T.cone [false], T.cone [true]]

private theorem computableIn_stageMap {O : Set (ℕ →. ℕ)} {g : ℕ → Code → Code}
    (hg : ComputableIn O (fun q : ℕ × Code ↦ g q.1 q.2)) :
    ComputableIn O (fun sl : ℕ × List Code ↦ sl.2.map (g (sl.1 / 4))) :=
  computableIn_list_map ComputableIn.snd
    (hg.comp ((nat_div.comp (fst.comp fst) (const 4)).pair snd).computableIn)

private theorem computableIn_stagePassCode (X : Set ℕ) :
    ComputableIn {X.jump.jump.oracle} (fun sl : ℕ × List Code ↦ stagePassCode X sl.1 sl.2) := by
  have hm (k : ℕ) := (Primrec.eq.decide.comp (nat_mod.comp fst (const 4)) (const k)).computableIn
    (O := {X.jump.jump.oracle}) (α := ℕ × List Code)
  exact (computableIn_ite_bool (hm 0) (computableIn_stageMap
    (ComputableIn.mono_oracle X.jump.turingReducible_jump (computableIn_pass0Code X)))
    (computableIn_ite_bool (hm 1) (computableIn_stageMap (computableIn_findAllBranchCode X
      (computableIn_pass1FailBool X) list_ofNatBool (primrec₂_eSplitCode X)))
    (computableIn_ite_bool (hm 2) ((ComputableIn.mono_oracle X.jump.turingReducible_jump
      (computableIn_pass2LevelCode X)).comp ((primrec_u1.comp (nat_div.comp fst
        (const 4))).pair snd).computableIn)
    (computableIn_stageMap (computableIn_findAllBranchCode X (computableIn_pass3TestBool X)
      (list_ofNatBool.comp primrec_u1) (primrec₂_killSigma2Code X)))))).of_eq fun _ ↦
    congrArg Part.some (by simp only [stagePassCode]; split_ifs <;> simp_all)

private theorem computableIn_minimalCoverLevel (X : Set ℕ) :
    ComputableIn {X.jump.jump.oracle} (minimalCoverLevel X) := by
  have hstep : ComputableIn₂ {X.jump.jump.oracle} (fun (_ : ℕ) (sl : ℕ × List Code) ↦
      (stagePassCode X sl.1 sl.2).flatMap fun c ↦ [coneCode X c [false], coneCode X c [true]]) :=
    computableIn_list_flatMap ((computableIn_stagePassCode X).comp ComputableIn.snd) <|
      (list_cons.comp ((primrec₂_coneCode X).comp snd (const [false])) (list_cons.comp
        ((primrec₂_coneCode X).comp snd (const [true])) (const []))).computableIn
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [encodeOracleCode X])
    hstep).of_eq fun s ↦ congrArg Part.some <| by
      dsimp only [Function.comp_apply, _root_.id]
      induction s with
      | zero => rfl
      | succ s ih => rw [minimalCoverLevel, ← ih]

private theorem stagePass_spec (X : Set ℕ) (s : ℕ) {trees : List SplittingTree} {lvl : List Code}
    (hlen : trees.length = lvl.length) (hcode : ∀ i < trees.length,
      (trees.getD i (encodeOracle X)).IsComputedByCode X (lvl.getD i (encodeOracleCode X))) :
    (stagePassTrees X s trees lvl).length = trees.length ∧
      (stagePassCode X s lvl).length = lvl.length ∧ ∀ i < trees.length,
        ((stagePassTrees X s trees lvl).getD i (encodeOracle X)).IsSubtreeOf
          (trees.getD i (encodeOracle X)) ∧
        ((stagePassTrees X s trees lvl).getD i (encodeOracle X)).IsComputedByCode X
          ((stagePassCode X s lvl).getD i (encodeOracleCode X)) := by
  let Spec (ts : List SplittingTree) (cs : List Code) := ts.length = trees.length ∧
    cs.length = lvl.length ∧ ∀ i < trees.length, (ts.getD i (encodeOracle X)).IsSubtreeOf
      (trees.getD i (encodeOracle X)) ∧ (ts.getD i (encodeOracle X)).IsComputedByCode X
      (cs.getD i (encodeOracleCode X))
  have hzip (f : SplittingTree → Code → SplittingTree) (g : Code → Code)
      (hf : ∀ T c, T.IsComputedByCode X c → (f T c).IsSubtreeOf T ∧ (f T c).IsComputedByCode X
        (g c)) : Spec ((trees.zip lvl).map fun p ↦ f p.1 p.2) (lvl.map g) :=
    ⟨by simp [hlen], by simp, fun i hi ↦ by
      rw [getD_map_zip _ hi (hlen ▸ hi) _ _ (encodeOracle X), getD_map _ (hlen ▸ hi) _ _]
      exact hf _ _ (hcode i hi)⟩
  dsimp only [stagePassTrees, stagePassCode]
  split_ifs
  · exact hzip (fun T c ↦ T.cone (pass0Delta X (s / 4, c))) (pass0Code X (s / 4))
      fun _ _ hc ↦ ⟨cone_isSubtreeOf _ _, isComputedByCode_coneCode hc _⟩
  · exact hzip (pass1Tree X (s / 4)) (pass1Code X (s / 4)) fun _ _ hc ↦ pass1Tree_spec (s / 4) hc
  · obtain ⟨hsnd, hl1, hl2, hm⟩ :=
      pass2LoopState_spec X (s / 4).unpair.1 hlen hcode (lvl.length * lvl.length)
    exact ⟨hl1, by rw [pass2LevelCode, ← hsnd]; exact hl2, fun i hi ↦ by
      simpa [pass2LevelCode, hsnd] using hm i hi⟩
  · exact hzip (pass3Tree X (s / 4)) (pass3Code X (s / 4))
      fun _ _ hc ↦ let hs := pass3Tree_spec_and_mem (s / 4) hc; ⟨hs.1, hs.2.1⟩

private theorem minimalCoverLevel_spec (X : Set ℕ) (s : ℕ) :
    (minimalCoverTrees X s).length = 2 ^ s ∧ (minimalCoverLevel X s).length = 2 ^ s ∧
      ∀ i < 2 ^ s, ((minimalCoverTrees X s).getD i (encodeOracle X)).IsSubtreeOf (encodeOracle X) ∧
        ((minimalCoverTrees X s).getD i (encodeOracle X)).IsComputedByCode X
          ((minimalCoverLevel X s).getD i (encodeOracleCode X)) := by
  induction s with
  | zero =>
    exact ⟨rfl, rfl, fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact ⟨IsSubtreeOf.refl _, isComputedByCode_encodeOracleCode X⟩⟩
  | succ s ih =>
    obtain ⟨hlT, hlC, hmem⟩ := ih
    obtain ⟨hpT, hpC, hpm⟩ :=
      stagePass_spec X s (hlT.trans hlC.symm) fun i hi ↦ (hmem i (hlT ▸ hi)).2
    refine ⟨by simp [minimalCoverTrees, hpT, hlT, pow_succ],
      by simp [minimalCoverLevel, hpC, hlC, pow_succ], fun i hi ↦ ?_⟩
    have hi2 : i / 2 < 2 ^ s := by rw [pow_succ'] at hi; omega
    set b := decide (i % 2 = 1)
    have hidx : 2 * (i / 2) + b.toNat = i := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [b, h] <;> omega
    rw [← hidx, minimalCoverTrees, minimalCoverLevel,
      getD_flatMap_pair _ (fun T b ↦ T.cone [b]) (by omega) b (encodeOracle X),
      getD_flatMap_pair _ (fun c b ↦ coneCode X c [b]) (by omega) b (encodeOracleCode X)]
    obtain ⟨hs, hc⟩ := hpm (i / 2) (by omega)
    exact ⟨(cone_isSubtreeOf _ _).trans (hs.trans (hmem (i / 2) hi2).1),
      isComputedByCode_coneCode hc [b]⟩
end

private noncomputable def nodeTree (X : Set ℕ) (σ : List Bool) : SplittingTree :=
  (minimalCoverTrees X σ.length).getD (boolIdx σ) (encodeOracle X)

private noncomputable def nodeCode (X : Set ℕ) (σ : List Bool) : Code :=
  (minimalCoverLevel X σ.length).getD (boolIdx σ) (encodeOracleCode X)

private noncomputable abbrev stageNodeTree (X : Set ℕ) (σ : List Bool) : SplittingTree :=
  (stagePassTrees X σ.length (minimalCoverTrees X σ.length)
    (minimalCoverLevel X σ.length)).getD (boolIdx σ) (encodeOracle X)

private theorem nodeTree_spec (X : Set ℕ) (σ : List Bool) :
    (nodeTree X σ).IsSubtreeOf (encodeOracle X) ∧
      (nodeTree X σ).IsComputedByCode X (nodeCode X σ) :=
  (minimalCoverLevel_spec X σ.length).2.2 (boolIdx σ) (boolIdx_lt σ)

private theorem stagePass_node_spec (X : Set ℕ) (σ : List Bool) :
    (stagePassTrees X σ.length (minimalCoverTrees X σ.length)
      (minimalCoverLevel X σ.length)).length = 2 ^ σ.length ∧
    (stageNodeTree X σ).IsSubtreeOf (nodeTree X σ) := by
  obtain ⟨hlT, hlC, hmem⟩ := minimalCoverLevel_spec X σ.length
  have hp := stagePass_spec X σ.length (hlT.trans hlC.symm) fun i hi ↦ (hmem i (hlT ▸ hi)).2
  exact ⟨hp.1.trans hlT, (hp.2.2 (boolIdx σ) (hlT ▸ boolIdx_lt σ)).1⟩

private theorem nodeTree_append_singleton (X : Set ℕ) (σ : List Bool) (b : Bool) :
    nodeTree X (σ ++ [b]) = (stageNodeTree X σ).cone [b] := by
  dsimp only [nodeTree, stageNodeTree]
  rw [List.length_append, List.length_singleton, minimalCoverTrees, boolIdx_append_singleton,
    getD_flatMap_pair _ (fun T b ↦ T.cone [b]) ((stagePass_node_spec X σ).1.symm ▸ boolIdx_lt σ)
      b (encodeOracle X)]

/-- Spector's `X''`-computable binary splitting tree whose infinite paths form a continuum of
minimal Turing covers of `X` realizing every double jump above `X''`. -/
noncomputable def minimalCoverTree (X : Set ℕ) : SplittingTree where
  toFun σ := (nodeTree X σ) []
  prefix_append_singleton σ b := by
    obtain ⟨τ, hτ⟩ := (isSubtreeOf_iff.mp (stagePass_node_spec X σ).2) []
    rw [nodeTree_append_singleton, cone_apply, List.append_nil]
    have h1 : (nodeTree X σ) [] <+: (nodeTree X σ) τ := by
      simpa only [List.nil_append] using (nodeTree X σ).prefix_append_left [] τ
    have h2 : (stageNodeTree X σ) [] <+: (stageNodeTree X σ) [b] := by
      simpa only [List.nil_append] using (stageNodeTree X σ).prefix_append_left [] [b]
    exact ⟨h1.trans (hτ ▸ h2), lt_of_le_of_lt (hτ ▸ h1.length_le)
      ((stageNodeTree X σ).length_lt_of_prefix_ne (by simp) (by simp))⟩
  incomparable_children σ := by
    simp only [nodeTree_append_singleton, cone_apply, List.append_nil]
    exact (stageNodeTree X σ).incomparable_children []

private theorem minimalCoverTree_cone_isSubtreeOf_nodeTree (X : Set ℕ) (σ : List Bool) :
    ((minimalCoverTree X).cone σ).IsSubtreeOf (nodeTree X σ) := by
  refine isSubtreeOf_iff.mpr fun ρ ↦ ?_
  induction ρ generalizing σ with
  | nil => exact ⟨[], by rw [cone_apply, List.append_nil]; rfl⟩
  | cons b ρ ih =>
    obtain ⟨τ', hτ'⟩ := ih (σ ++ [b])
    rw [show ((minimalCoverTree X).cone σ) (b :: ρ) = ((minimalCoverTree X).cone (σ ++ [b])) ρ by
      simp [cone_apply], hτ', nodeTree_append_singleton, cone_apply]
    exact (isSubtreeOf_iff.mp (stagePass_node_spec X σ).2) ([b] ++ τ')

private theorem pathAt_forall_extends_stagePass (X r : Set ℕ) (s : ℕ) : ∀ n : ℕ, ∃ τ : List Bool,
    τ.length = n ∧ Set.ExtendsOraclePrefix (stageNodeTree X (r.oraclePrefix s) τ)
      ((minimalCoverTree X).pathAt r) := by
  set σ := r.oraclePrefix s
  have h1 := minimalCoverTree_cone_isSubtreeOf_nodeTree X (σ ++ [r.memBool s])
  rw [nodeTree_append_singleton] at h1
  have hcone_ext (n : ℕ) : ∃ ρ : List Bool, ρ.length = n ∧ Set.ExtendsOraclePrefix
      (((minimalCoverTree X).cone (σ ++ [r.memBool s])) ρ) ((minimalCoverTree X).pathAt r) := by
    refine ⟨(List.range n).map fun j ↦ r.memBool (s + 1 + j), by simp, ?_⟩
    rw [cone_apply, show σ ++ [r.memBool s] ++ (List.range n).map (fun j ↦ r.memBool (s + 1 + j)) =
      r.oraclePrefix (s + 1 + n) by
        simp [σ, Set.oraclePrefix_def, List.range_add, List.range_succ, List.append_assoc]]
    exact (minimalCoverTree X).extendsOraclePrefix_apply_oraclePrefix r (s + 1 + n)
  simpa [σ] using
    (h1.trans (cone_isSubtreeOf _ _)).forall_exists_length_extendsOraclePrefix hcone_ext

private theorem pathAt_forall_extends_stageMap (X r : Set ℕ) (s : ℕ)
    {f : SplittingTree → Code → SplittingTree}
    (hf : stagePassTrees X s (minimalCoverTrees X s) (minimalCoverLevel X s) =
      ((minimalCoverTrees X s).zip (minimalCoverLevel X s)).map fun p ↦ f p.1 p.2) :
    let T₀ := (minimalCoverTrees X s).getD (boolIdx (r.oraclePrefix s)) (encodeOracle X)
    let c₀ := (minimalCoverLevel X s).getD (boolIdx (r.oraclePrefix s)) (encodeOracleCode X)
    T₀.IsComputedByCode X c₀ ∧ ∀ n : ℕ, ∃ τ : List Bool, τ.length = n ∧
      Set.ExtendsOraclePrefix ((f T₀ c₀) τ) ((minimalCoverTree X).pathAt r) := by
  obtain ⟨hlT, hlC, hmem⟩ := minimalCoverLevel_spec X s
  have hlt : boolIdx (r.oraclePrefix s) < 2 ^ s := by simpa using boolIdx_lt (r.oraclePrefix s)
  have hy := pathAt_forall_extends_stagePass X r s
  rw [stageNodeTree, Set.length_oraclePrefix, hf,
    getD_map_zip _ (hlT ▸ hlt) (hlC ▸ hlt) _ _ (encodeOracle X)] at hy
  exact ⟨(hmem _ hlt).2, hy⟩

/-! ### Computability, minimal cover, antichain, and double-jump inversion -/

/-- `minimalCoverTree X` is computable in `X.jump.jump.oracle`. -/
theorem computableIn_minimalCoverTree (X : Set ℕ) :
    ComputableIn {X.jump.jump.oracle} (minimalCoverTree X).toFun := by
  have hcode : ComputableIn {X.jump.jump.oracle} (nodeCode X) := (Primrec.list_getD
    (encodeOracleCode X)).computableIn.comp <| ((computableIn_minimalCoverLevel X).comp
      Primrec.list_length.computableIn).pair primrec_boolIdx.computableIn
  have hev := ComputableIn.mono_oracle
    (X.turingReducible_jump.trans X.jump.turingReducible_jump) (computableIn_evalCodeBoolList X)
  have hhalt : ComputableIn₂ {X.jump.jump.oracle}
      (fun (σ : List Bool) (B : ℕ) ↦ (evalCodeBoolList X (nodeCode X σ) B []).isSome) :=
    computableIn_opt_isSome <| hev.comp <| (hcode.comp ComputableIn.fst).pair
      (ComputableIn.snd.pair (ComputableIn.const []))
  have hEx (σ : List Bool) : ∃ B : ℕ, (evalCodeBoolList X (nodeCode X σ) B []).isSome = true :=
    let ⟨B, hB⟩ := evalCodeBoolList_eq_some_of_isComputedByCode (nodeTree_spec X σ).2 []
    ⟨B, by simp [hB]⟩
  refine (computableIn_opt_getD (hev.comp (hcode.pair ((computableIn_find_of_forall_exists hhalt
    hEx).pair (ComputableIn.const [])))) []).of_eq fun σ ↦ congrArg Part.some ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hEx σ))
  dsimp only [Function.comp_apply]
  rw [hu, Option.getD_some]
  exact evalCodeBoolList_sound (nodeTree_spec X σ).2 hu

/-- The tree graph of `minimalCoverTree X` is Turing reducible to `X.jump.jump.oracle`. -/
theorem treeGraph_minimalCoverTree_turingReducible (X : Set ℕ) :
    (minimalCoverTree X).treeGraph.oracle ≤ᵀ X.jump.jump.oracle :=
  computableIn_oracle_iff_treeGraph_turingReducible.mp (computableIn_minimalCoverTree X)

/-- `minimalCoverTree X` is a subtree of `encodeOracle X`. -/
theorem minimalCoverTree_isSubtreeOf_encodeOracle (X : Set ℕ) :
    (minimalCoverTree X).IsSubtreeOf (encodeOracle X) :=
  isSubtreeOf_iff.mpr fun σ ↦ (isSubtreeOf_iff.mp (nodeTree_spec X σ).1) []

/-- Every infinite path through `minimalCoverTree X` computes `X.oracle`. -/
theorem oracle_turingReducible_pathAt_minimalCoverTree (X r : Set ℕ) :
    X.oracle ≤ᵀ ((minimalCoverTree X).pathAt r).oracle :=
  (minimalCoverTree_isSubtreeOf_encodeOracle X).oracle_turingReducible_pathAt_of_encodeOracle r

/-- No infinite path through `minimalCoverTree X` is computable in `X.oracle`. -/
theorem not_pathAt_minimalCoverTree_turingReducible (X r : Set ℕ) :
    ¬ ((minimalCoverTree X).pathAt r).oracle ≤ᵀ X.oracle := by
  intro hle
  obtain ⟨e, hyeq⟩ := exists_ofNat_eq_of_le hle
  obtain ⟨hcd, hy⟩ := pathAt_forall_extends_stageMap X r (4 * e)
    (f := fun T c' ↦ T.cone (pass0Delta X (e, c'))) (by
      dsimp only [stagePassTrees]
      split_ifs <;> first | omega | simp [show 4 * e / 4 = e by omega])
  exact pass0_kill hcd (forall_exists_oraclePrefix_prefix_of_forall_exists_length hy) hyeq

/-- Every set `z` with `X.oracle ≤ᵀ z.oracle` and
`z.oracle ≤ᵀ ((minimalCoverTree X).pathAt r).oracle` either satisfies `z.oracle ≤ᵀ X.oracle` or
`((minimalCoverTree X).pathAt r).oracle ≤ᵀ z.oracle` (minimal cover property). -/
theorem turingReducible_or_turingReducible_of_pathAt_minimalCoverTree {X r z : Set ℕ}
    (hXz : X.oracle ≤ᵀ z.oracle) (hzy : z.oracle ≤ᵀ ((minimalCoverTree X).pathAt r).oracle) :
    z.oracle ≤ᵀ X.oracle ∨ ((minimalCoverTree X).pathAt r).oracle ≤ᵀ z.oracle := by
  obtain ⟨e, hcz⟩ := exists_ofNat_eq_of_le hzy
  obtain ⟨hcd, hy⟩ := pathAt_forall_extends_stageMap X r (4 * e + 1) (f := pass1Tree X e) (by
    dsimp only [stagePassTrees]
    split_ifs <;> first | omega | simp [show (4 * e + 1) / 4 = e by omega])
  dsimp only [pass1Tree] at hy
  split_ifs at hy with hs
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    have hp := optionFind_eq_some_spec hu
    simp only [findAllPred, decide_eq_true_eq] at hp
    rw [hu, Option.getD_some] at hy
    exact .inl (turingReducible_of_forall_splitsAtBool_eq_false
      (computableIn_cone hcd.computableIn _)
      (fun τ₀ τ₁ m st ↦ by simpa only [cone_apply] using (pass1Fail_iff hcd).mp hp τ₀ τ₁ m st)
      (forall_exists_oraclePrefix_prefix_of_forall_exists_length hy) hcz)
  · exact .inr ((turingReducible_turingJoin_of_eSplitSubtree hcd.computableIn _ hy hcz).trans
      (Set.oracle_turingJoin_turingReducible_iff.mpr ⟨TuringReducible.refl z.oracle, hXz⟩))

/-- Distinct branches `r₀ ≠ r₁` yield Turing-incomparable minimal covers along
`minimalCoverTree X`. -/
theorem pathAt_minimalCoverTree_turingIncomparable {X r₀ r₁ : Set ℕ} (hne : r₀ ≠ r₁) :
    ¬ ((minimalCoverTree X).pathAt r₀).oracle ≤ᵀ ((minimalCoverTree X).pathAt r₁).oracle := by
  intro hle
  obtain ⟨e, hyeq⟩ := exists_ofNat_eq_of_le hle
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, r₀.memBool n₀ ≠ r₁.memBool n₀ := by
    by_contra hall
    push Not at hall
    apply hne
    ext n
    rw [← Set.memBool_eq_true_iff, ← Set.memBool_eq_true_iff, hall n]
  set s := 4 * Nat.pair e n₀ + 2
  set σ₀ := r₀.oraclePrefix s
  set σ₁ := r₁.oraclePrefix s
  have hlt_s : n₀ < s := by have := Nat.right_le_pair e n₀; omega
  have hne_idx : boolIdx σ₀ ≠ boolIdx σ₁ := fun heq ↦ hn₀ <| by
    simpa [σ₀, σ₁, hlt_s] using congrArg (fun l : List Bool ↦ l[n₀]?)
      (boolIdx_inj_of_length_eq (by simp [σ₀, σ₁]) heq)
  obtain ⟨hlT, hlC, hmem⟩ := minimalCoverLevel_spec X s
  have hy₀ := pathAt_forall_extends_stagePass X r₀ s
  have hy₁ := pathAt_forall_extends_stagePass X r₁ s
  dsimp only [stageNodeTree] at hy₀ hy₁
  rw [Set.length_oraclePrefix] at hy₀ hy₁
  dsimp only [stagePassTrees] at hy₀ hy₁
  split_ifs at hy₀ hy₁ <;> try omega
  rw [show (s / 4).unpair.1 = e by rw [show s / 4 = Nat.pair e n₀ by omega, Nat.unpair_pair]]
    at hy₀ hy₁
  exact pass2LevelTrees_kill X e (hlT.trans hlC.symm) (fun i hi ↦ (hmem i (hlT ▸ hi)).2)
    (hlT ▸ by simpa [σ₀] using boolIdx_lt σ₀) (hlT ▸ by simpa [σ₁] using boolIdx_lt σ₁)
    hne_idx hy₀ hy₁ hyeq

/-- Double-jump inversion: `((minimalCoverTree X).pathAt r)'' ≡ᵀ r ⊕ X''`. -/
theorem jump_jump_pathAt_minimalCoverTree_turingEquivalent_turingJoin (X r : Set ℕ) :
    ((minimalCoverTree X).pathAt r).jump.jump.oracle ≡ᵀ (r.turingJoin X.jump.jump).oracle := by
  set y := (minimalCoverTree X).pathAt r
  -- Step 1: lower bound `r ⊕ X'' ≤ᵀ y''`.
  have hright : (r.turingJoin X.jump.jump).oracle ≤ᵀ y.jump.jump.oracle :=
    (turingEquivalent_pathAt_turingJoin_of_computableIn
      (computableIn_minimalCoverTree X) r).2.trans <| Set.oracle_turingJoin_turingReducible_iff.mpr
        ⟨y.turingReducible_jump.trans y.jump.turingReducible_jump, Set.turingReducible_jump_jump
          (Set.turingReducible_jump_jump (oracle_turingReducible_pathAt_minimalCoverTree X r))⟩
  -- Step 2: upper bound `y'' ≤ᵀ r ⊕ X''` via Pass 3 at stage `4e + 3`.
  have hleft : y.jump.jump.oracle ≤ᵀ (r.turingJoin X.jump.jump).oracle := by
    have hs4 : ComputableIn {(r.turingJoin X.jump.jump).oracle} (fun e : ℕ ↦ 4 * e + 3) :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
        (Primrec.const 3)).computableIn
    have hR := Set.oracle_turingReducible_turingJoin_right r X.jump.jump
    have hL := Set.oracle_turingReducible_turingJoin_left r X.jump.jump
    have hcode := (Primrec.list_getD (encodeOracleCode X)).computableIn.comp
      (((ComputableIn.mono_oracle hR (computableIn_minimalCoverLevel X)).comp hs4).pair
        (primrec_boolIdx.computableIn.comp
          ((ComputableIn.mono_oracle hL (computableIn_oraclePrefix r)).comp hs4)))
    have hfind := computableIn_opt_isSome <| (ComputableIn.mono_oracle hR
      (computableIn_findAll (computableIn_pass3TestBool X))).comp (hcode.pair ComputableIn.id)
    refine (Set.turingReducible_iff_computableIn_indicator y.jump.jump _).mpr
      (((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
        hfind).of_eq fun e ↦ congrArg Part.some ?_)
    obtain ⟨hcd, hy3⟩ := pathAt_forall_extends_stageMap X r (4 * e + 3) (f := pass3Tree X e) (by
      dsimp only [stagePassTrees]
      split_ifs <;> first | omega | simp [show (4 * e + 3) / 4 = e by omega])
    have hiff := (pass3Tree_spec_and_mem e hcd).2.2 y hy3
    dsimp only [Function.comp_apply, _root_.id]
    by_cases he : e ∈ y.jump.jump
    · rw [hiff.mp he, Bool.cond_true, Set.indicator_of_mem he, Pi.one_apply]
    · rw [Bool.eq_false_iff.mpr fun h ↦ he (hiff.mpr h), Bool.cond_false,
        Set.indicator_of_notMem he]
  exact ⟨hleft, hright⟩

/-- The double jump of `(minimalCoverTree X).pathAt r` is Turing equivalent to
`(minimalCoverTree X).pathAt r ⊕ X''`. -/
theorem jump_jump_pathAt_minimalCoverTree_turingEquivalent (X r : Set ℕ) :
    ((minimalCoverTree X).pathAt r).jump.jump.oracle ≡ᵀ
      (((minimalCoverTree X).pathAt r).turingJoin X.jump.jump).oracle :=
  let h₁ := jump_jump_pathAt_minimalCoverTree_turingEquivalent_turingJoin X r
  let h₂ := turingEquivalent_pathAt_turingJoin_of_computableIn (computableIn_minimalCoverTree X) r
  ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩

end SplittingTree

/-- Every path of `SplittingTree.minimalCoverTree X` at `r` has strictly higher degree than `X`. -/
theorem ofSet_lt_ofSet_pathAt_minimalCoverTree (X r : Set ℕ) :
    ofSet X < ofSet ((SplittingTree.minimalCoverTree X).pathAt r) := lt_iff_le_not_ge.mpr
  ⟨ofSet_le_ofSet_iff.mpr (SplittingTree.oracle_turingReducible_pathAt_minimalCoverTree X r),
    fun h ↦ SplittingTree.not_pathAt_minimalCoverTree_turingReducible X r
      (ofSet_le_ofSet_iff.mp h)⟩

/-- Distinct sets `r₀ ≠ r₁` produce incomparable minimal covers along `minimalCoverTree X`. -/
theorem not_ofSet_pathAt_minimalCoverTree_le_of_ne {X r₀ r₁ : Set ℕ} (hne : r₀ ≠ r₁) :
    ¬ ofSet ((SplittingTree.minimalCoverTree X).pathAt r₀) ≤
      ofSet ((SplittingTree.minimalCoverTree X).pathAt r₁) :=
  fun h ↦ SplittingTree.pathAt_minimalCoverTree_turingIncomparable hne (ofSet_le_ofSet_iff.mp h)

/-- Double-jump inversion on the minimal cover degree `ofSet ((minimalCoverTree X).pathAt r)`. -/
theorem ofSet_jump_jump_pathAt_minimalCoverTree (X r : Set ℕ) :
    ofSet ((SplittingTree.minimalCoverTree X).pathAt r).jump.jump = ofSet r ⊔ ofSet X.jump.jump :=
  (ofSet_eq_ofSet_iff.mpr
    (SplittingTree.jump_jump_pathAt_minimalCoverTree_turingEquivalent_turingJoin X r)).trans
    (ofSet_turingJoin r X.jump.jump)

end TuringDegree
