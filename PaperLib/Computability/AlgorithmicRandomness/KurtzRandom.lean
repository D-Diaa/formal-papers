/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import Mathlib.Computability.RE

import TauCeti.Computability.RE

/-!
# Computably Enumerable Open Sets, Effective $\Pi^0_1$ Classes, and Kurtz Randomness

This module develops computably enumerable (c.e.) open sets (`Computability.IsREOpen`),
effective $\Pi^0_1$ classes (`Computability.IsEffectivePi01Class`), and Kurtz (weak) randomness
(`Computability.IsKurtzRandom`) on binary Cantor space `ℕ → Bool`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of the Martin-Löf
theory in `PaperLib.Computability.AlgorithmicRandomness.Basic`:

- **Computably enumerable open sets** (`Computability.IsREOpen`): open unions of prefix cylinders
  enumerated by an `REPred` predicate on `List Bool`. Closed under binary unions, uniform c.e.
  countable unions (`isREOpen_iUnion_of_rePred`, `isREOpen_biUnion_of_computable`), and levels of
  `Computability.IsUniformCEOpenSeq`.
- **Effective $\Pi^0_1$ classes** (`Computability.IsEffectivePi01Class`): subsets
  `P : Set (ℕ → Bool)` whose complements are c.e. open sets. Closed under finite intersections,
  compact and measurable, containing singletons `{X}` of computable sequences and countable
  intersections `⋂ m : ℕ, ⋃ σ ∈ L m, PiNat.wordCylinder σ` for computable cylinder-list sequences
  `L` (via `Computability.cylinderDiffList`).
- **Kurtz randomness** (`Computability.IsKurtzRandom`): `X : ℕ → Bool` avoids every measure-`0`
  effective $\Pi^0_1$ class (equivalently, belongs to every measure-`1` c.e. open set). Every
  Martin-Löf random sequence is Kurtz random (`IsMartinLofRandom.isKurtzRandom`), no computable
  sequence is Kurtz random (`not_isKurtzRandom_of_computable`), Kurtz random sequences have
  fair-coin measure `1` (`fairCoinMeasure_isKurtzRandom`, `ae_isKurtzRandom`), and both Kurtz
  random and non-Kurtz-random sequences exist.

## Main definitions

- `Computability.IsREOpen`: computably enumerable open sets in `ℕ → Bool`.
- `Computability.IsEffectivePi01Class`: effective $\Pi^0_1$ classes in `ℕ → Bool`.
- `Computability.IsKurtzRandom`: Kurtz (weak) randomness for `X : ℕ → Bool`.

## Main results

Inside `Computability`:

- `isREOpen_def`, `isREOpen_iff`, `IsREOpen.isOpen`, `IsREOpen.measurableSet`, `isREOpen_empty`,
  `isREOpen_univ`, `isREOpen_wordCylinder`, `IsREOpen.union`, `isREOpen_iUnion_of_rePred`,
  `isREOpen_biUnion_list`, `isREOpen_biUnion_of_computable`, `IsUniformCEOpenSeq.isREOpen`,
  `countable_isREOpen`, `exists_isREOpen`, `exists_not_isREOpen`: topological, effective closure,
  countability, and witness results for c.e. open sets.
- `isEffectivePi01Class_def`, `isEffectivePi01Class_iff`, `isEffectivePi01Class_compl_iff`,
  `isREOpen_compl_iff`, `IsEffectivePi01Class.isClosed`, `IsEffectivePi01Class.isCompact`,
  `IsEffectivePi01Class.measurableSet`, `isEffectivePi01Class_empty`, `isEffectivePi01Class_univ`,
  `IsEffectivePi01Class.inter`, `isEffectivePi01Class_wordCylinder`,
  `isEffectivePi01Class_singleton_of_computable`, `isEffectivePi01Class_iInter_of_computable`,
  `countable_isEffectivePi01Class`, `exists_isEffectivePi01Class`,
  `exists_not_isEffectivePi01Class`: closure, compactness, countability, and witness results for
  effective $\Pi^0_1$ classes.
- `isKurtzRandom_def`, `isKurtzRandom_iff`, `not_isKurtzRandom_iff`,
  `isKurtzRandom_iff_forall_isREOpen`, `IsKurtzRandom.not_mem`, `IsKurtzRandom.mem_of_isREOpen`,
  `not_isKurtzRandom_of_computable`, `IsMartinLofRandom.isKurtzRandom`,
  `measurableSet_not_isKurtzRandom`, `measurableSet_isKurtzRandom`,
  `fairCoinMeasure_not_isKurtzRandom`, `ae_isKurtzRandom`, `fairCoinMeasure_isKurtzRandom`,
  `exists_isKurtzRandom`, `exists_not_isKurtzRandom`: dual characterization, Martin-Löf
  implication, measurability, full fair-coin measure, and existence witnesses for Kurtz randomness.

## References

- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, Ch. 7, ISBN 978-0-387-95567-4.
- S. A. Kurtz, *Randomness and Genericity in the Degrees of Unsolvability*, Ph.D. dissertation,
  University of Illinois at Urbana-Champaign, 1981.
- A. Nies, *Computability and Randomness*, Oxford Logic Guides 51, Oxford University Press,
  Oxford, 2009, Ch. 3, ISBN 978-0-19-923076-1.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer-Verlag, Berlin, 1987,
  Ch. II--III, ISBN 3-540-15299-7, doi:10.1007/978-3-662-02460-7, MR882921.

## Tags

algorithmic randomness, Kurtz randomness, weak randomness, effective Pi01 class, c.e. open set
-/

public section

namespace Computability

open scoped ENNReal

section EffectiveHelpers

private lemma exists_code_of_rePred {α : Type*} [Primcodable α] {R : α → Prop} (hR : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, R a ↔ (c.eval (Encodable.encode a)).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, fun a ↦ ?_⟩
  have ha := congr_fun hc (Encodable.encode a)
  simp only [Encodable.encodek] at ha
  rw [ha, Part.dom_iff_mem]
  simp

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∨ q a) := by
  obtain ⟨k, hk, hkeq⟩ := Partrec.merge' hp hq
  exact hk.dom_re.of_eq fun a ↦ by
    have h := (hkeq a).2
    simp only [Part.dom_iff_mem, Part.mem_assert_iff, Part.mem_some_iff] at h ⊢
    exact h.trans ⟨by rintro (⟨_, hp', _⟩ | ⟨_, hq', _⟩); exacts [Or.inl hp', Or.inr hq'],
      by rintro (hp' | hq'); exacts [Or.inl ⟨(), hp', trivial⟩, Or.inr ⟨(), hq', trivial⟩]⟩

private lemma primrecRel_mem_list {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (x : α) ↦ x ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private lemma computablePred_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {x : α → β} (hL : Computable L) (hx : Computable x) :
    ComputablePred fun a ↦ x a ∈ L a := by
  classical
  exact ⟨_, primrecRel_mem_list.decide.to_comp.comp hL hx⟩

private lemma compl_biUnion_wordCylinder_eq_cylinderDiffList (L : List (List Bool)) :
    (⋃ σ ∈ L, PiNat.wordCylinder σ)ᶜ =
      ⋃ τ ∈ cylinderDiffList [] L, PiNat.wordCylinder τ := by
  simpa [Set.compl_eq_univ_sdiff] using wordCylinder_diff_biUnion_eq_cylinderDiffList [] L

private def stageDecodeBoolList (s : ℕ) : List Bool :=
  (Encodable.decode s.unpair.2).getD []

private theorem primrec_stageDecodeBoolList : Primrec stageDecodeBoolList :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const [])

private def enumStageList (c : Nat.Partrec.Code) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := enumStageList c s
    let σ := stageDecodeBoolList s
    if (c.evaln s.unpair.1 (Encodable.encode σ)).isSome = true then acc ++ [σ] else acc

private theorem enumStageList_zero (c : Nat.Partrec.Code) : enumStageList c 0 = [] := rfl

private theorem enumStageList_succ (c : Nat.Partrec.Code) (s : ℕ) :
    enumStageList c (s + 1) =
      if (c.evaln s.unpair.1 (Encodable.encode (stageDecodeBoolList s))).isSome = true then
        enumStageList c s ++ [stageDecodeBoolList s]
      else enumStageList c s := rfl

private theorem primrec_enumStageList (c : Nat.Partrec.Code) : Primrec (enumStageList c) := by
  have heval : PrimrecPred fun q : ℕ × List (List Bool) ↦
      (c.evaln q.1.unpair.1 (Encodable.encode (stageDecodeBoolList q.1))).isSome = true :=
    Primrec.eq.comp
      (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair (Primrec.const c)).pair
          (Primrec.encode.comp (primrec_stageDecodeBoolList.comp Primrec.fst)))))
      (Primrec.const true)
  have hcand : Primrec fun q : ℕ × List (List Bool) ↦
      q.2 ++ [stageDecodeBoolList q.1] :=
    Primrec.list_append.comp Primrec.snd
      (Primrec.list_cons.comp (primrec_stageDecodeBoolList.comp Primrec.fst) (Primrec.const []))
  refine (Primrec.nat_rec₁ ([] : List (List Bool))
    (Primrec.ite heval hcand Primrec.snd).to₂).of_eq fun s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => rw [enumStageList_succ, ← ih]

private theorem isPrefix_enumStageList_of_le (c : Nat.Partrec.Code) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    enumStageList c s₁ <+: enumStageList c s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [enumStageList_succ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

private theorem mem_enumStageList_iff (c : Nat.Partrec.Code) {s : ℕ} {σ : List Bool} :
    σ ∈ enumStageList c s ↔
      ∃ t < s, stageDecodeBoolList t = σ ∧
        (c.evaln t.unpair.1 (Encodable.encode σ)).isSome := by
  induction s with
  | zero => simp [enumStageList_zero]
  | succ s ih =>
    rw [enumStageList_succ]
    split_ifs with h
    · simp only [List.mem_append, List.mem_singleton, ih, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (⟨t, hts, rfl, ht⟩ | rfl)
        · exact ⟨t, Or.inl hts, rfl, ht⟩
        · exact ⟨s, Or.inr rfl, rfl, by simpa using h⟩
      · rintro ⟨t, hts | rfl, rfl, ht⟩
        · exact Or.inl ⟨t, hts, rfl, ht⟩
        · exact Or.inr rfl
    · simp only [ih, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨t, hts, rfl, ht⟩; exact ⟨t, Or.inl hts, rfl, ht⟩
      · rintro ⟨t, hts | rfl, rfl, ht⟩
        · exact ⟨t, hts, rfl, ht⟩
        · exact absurd (by simpa using ht) h

private theorem dom_of_mem_enumStageList {c : Nat.Partrec.Code} {s : ℕ} {σ : List Bool}
    (hσ : σ ∈ enumStageList c s) : (c.eval (Encodable.encode σ)).Dom := by
  obtain ⟨t, _, rfl, ht⟩ := (mem_enumStageList_iff c).mp hσ
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
  exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

private theorem exists_mem_enumStageList_of_dom {c : Nat.Partrec.Code} {σ : List Bool}
    (hdom : (c.eval (Encodable.encode σ)).Dom) : ∃ s : ℕ, σ ∈ enumStageList c s := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  refine ⟨Nat.pair k (Encodable.encode σ) + 1, (mem_enumStageList_iff c).mpr ?_⟩
  refine ⟨Nat.pair k (Encodable.encode σ), Nat.lt_succ_self _, ?_, ?_⟩
  · simp [stageDecodeBoolList]
  · exact Option.isSome_iff_exists.mpr ⟨y, by simpa using hk⟩

end EffectiveHelpers

section CEOpenSets

/-- A subset `U : Set (ℕ → Bool)` is a computably enumerable open set if some `REPred` predicate
`R : List Bool → Prop` enumerates prefix cylinders covering `U`. -/
@[expose] def IsREOpen (U : Set (ℕ → Bool)) : Prop :=
  ∃ R : List Bool → Prop, REPred R ∧ U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ

/-- Definitional unfolding of `Computability.IsREOpen`. -/
lemma isREOpen_def (U : Set (ℕ → Bool)) :
    IsREOpen U =
      (∃ R : List Bool → Prop, REPred R ∧
        U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ) := rfl

/-- Logical characterization of `Computability.IsREOpen`. -/
@[simp, grind =] lemma isREOpen_iff {U : Set (ℕ → Bool)} :
    IsREOpen U ↔
      ∃ R : List Bool → Prop, REPred R ∧
        U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ := Iff.rfl

/-- Every c.e. open set is open in `ℕ → Bool`. -/
theorem IsREOpen.isOpen {U : Set (ℕ → Bool)} (hU : IsREOpen U) : IsOpen U := by
  obtain ⟨R, -, rfl⟩ := hU
  exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every c.e. open set is measurable in `ℕ → Bool`. -/
@[measurability]
theorem IsREOpen.measurableSet {U : Set (ℕ → Bool)} (hU : IsREOpen U) : MeasurableSet U := by
  obtain ⟨R, -, rfl⟩ := hU
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

/-- The empty set is a c.e. open set. -/
theorem isREOpen_empty : IsREOpen (∅ : Set (ℕ → Bool)) :=
  ⟨fun _ ↦ False,
    (Computable.computablePred <| (Computable.const false).of_eq fun _ ↦ by simp).to_re,
    by ext X; simp⟩

/-- The whole Cantor space `Set.univ` is a c.e. open set. -/
theorem isREOpen_univ : IsREOpen (Set.univ : Set (ℕ → Bool)) :=
  ⟨fun _ ↦ True,
    (Computable.computablePred <| (Computable.const true).of_eq fun _ ↦ by simp).to_re,
    by
      ext X
      simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, true_iff]
      exact ⟨[], by simp⟩⟩

/-- Every prefix cylinder `PiNat.wordCylinder σ` is a c.e. open set. -/
theorem isREOpen_wordCylinder (σ : List Bool) : IsREOpen (PiNat.wordCylinder σ) := by
  have hcomp : ComputablePred (fun τ : List Bool ↦ τ = σ) :=
    Computable.computablePred <| Primrec.eq.decide.to_comp.comp Computable.id (Computable.const σ)
  refine ⟨fun τ ↦ τ = σ, hcomp.to_re, ?_⟩
  ext X; simp

/-- The union of two c.e. open sets is a c.e. open set. -/
theorem IsREOpen.union {U₁ U₂ : Set (ℕ → Bool)} (hU₁ : IsREOpen U₁)
    (hU₂ : IsREOpen U₂) : IsREOpen (U₁ ∪ U₂) := by
  obtain ⟨R₁, hR₁, rfl⟩ := hU₁
  obtain ⟨R₂, hR₂, rfl⟩ := hU₂
  refine ⟨fun σ ↦ R₁ σ ∨ R₂ σ, rePred_or hR₁ hR₂, ?_⟩
  ext X; simp [or_and_right, exists_or]

/-- Any union of cylinders indexed by a jointly `REPred` relation `R : ℕ × List Bool → Prop` is a
c.e. open set. -/
theorem isREOpen_iUnion_of_rePred {R : ℕ × List Bool → Prop} (hR : REPred R) :
    IsREOpen (⋃ (m : ℕ) (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ) := by
  obtain ⟨c, hdom⟩ := exists_code_of_rePred hR
  let P : List Bool × ℕ → Prop := fun q ↦
    (c.evaln q.2.unpair.1 (Encodable.encode (q.2.unpair.2, q.1))).isSome = true
  have hP : PrimrecPred P :=
    Primrec.eq.comp
      (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          (Primrec.encode.comp ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
            Primrec.fst)))))
      (Primrec.const true)
  refine ⟨fun σ ↦ ∃ n : ℕ, P (σ, n), hP.computablePred.rePred_exists, ?_⟩
  ext X
  simp only [Set.mem_iUnion, exists_prop, P]
  constructor
  · rintro ⟨m, σ, hRm, hXσ⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hdom (m, σ)).mp hRm)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨σ, ⟨Nat.pair k m, ?_⟩, hXσ⟩
    simp only [Nat.unpair_pair]
    exact Option.isSome_iff_exists.mpr ⟨y, hk⟩
  · rintro ⟨σ, ⟨n, hn⟩, hXσ⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hn
    refine ⟨n.unpair.2, σ,
      (hdom _).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩), hXσ⟩

/-- For any finite list of words `L : List (List Bool)`, `⋃ σ ∈ L, PiNat.wordCylinder σ` is a c.e.
open set. -/
theorem isREOpen_biUnion_list (L : List (List Bool)) :
    IsREOpen (⋃ σ ∈ L, PiNat.wordCylinder σ) :=
  ⟨fun σ ↦ σ ∈ L, (primrecRel_mem_list.comp (Primrec.const L) Primrec.id).computablePred.to_re,
    rfl⟩

/-- For any computable sequence `L : ℕ → List (List Bool)`, the union
`⋃ m : ℕ, ⋃ σ ∈ L m, PiNat.wordCylinder σ` is a c.e. open set. -/
theorem isREOpen_biUnion_of_computable {L : ℕ → List (List Bool)} (hL : Computable L) :
    IsREOpen (⋃ (m : ℕ) (σ ∈ L m), PiNat.wordCylinder σ) := by
  have hcomp : ComputablePred (fun p : List Bool × ℕ ↦ p.1 ∈ L p.2) :=
    computablePred_mem_list (hL.comp Computable.snd) Computable.fst
  refine ⟨fun σ ↦ ∃ m : ℕ, σ ∈ L m, hcomp.rePred_exists, ?_⟩
  ext X
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨m, σ, hσ, hX⟩ ↦ ⟨σ, ⟨m, hσ⟩, hX⟩, fun ⟨σ, ⟨m, hσ⟩, hX⟩ ↦ ⟨m, σ, hσ, hX⟩⟩

/-- Every level `V m` of a uniformly c.e. open sequence `V` is a c.e. open set. -/
theorem IsUniformCEOpenSeq.isREOpen {V : ℕ → Set (ℕ → Bool)} (hV : IsUniformCEOpenSeq V)
    (m : ℕ) : IsREOpen (V m) := by
  obtain ⟨R, hR, hEq⟩ := hV
  exact ⟨fun σ ↦ R (m, σ), hR.comp (Computable.pair (Computable.const m) Computable.id), hEq m⟩

/-- The collection of all c.e. open sets in Cantor space `ℕ → Bool` is countable. -/
theorem countable_isREOpen : {U : Set (ℕ → Bool) | IsREOpen U}.Countable := by
  refine (Set.countable_range fun (c : Nat.Partrec.Code) ↦
    ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode σ)).Dom), PiNat.wordCylinder σ).mono ?_
  rintro U ⟨R, hR, rfl⟩
  obtain ⟨c, hc⟩ := exists_code_of_rePred hR
  refine ⟨c, ?_⟩
  ext X; simp [hc]

/-- There exists a c.e. open set in Cantor space `ℕ → Bool`. -/
theorem exists_isREOpen : ∃ U : Set (ℕ → Bool), IsREOpen U := ⟨∅, isREOpen_empty⟩

/-- The singleton `{(fun _ ↦ false)}` is not a c.e. open set in `ℕ → Bool`. -/
theorem exists_not_isREOpen : ∃ U : Set (ℕ → Bool), ¬ IsREOpen U := by
  refine ⟨{(fun _ : ℕ ↦ false)}, fun hU ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset hU.isOpen (Set.mem_singleton _)
  have hY := PiNat.prependWord_mem_wordCylinder (prefixWord (fun _ ↦ false) n) (fun _ ↦ true)
  have hEq : PiNat.prependWord (prefixWord (fun _ ↦ false) n) (fun _ ↦ true) n = false :=
    congr_fun (Set.mem_singleton_iff.mp (hn hY)) n
  rw [PiNat.prependWord_apply_of_le (by simp)] at hEq
  exact Bool.noConfusion hEq

end CEOpenSets

section EffectivePi01Classes

/-- A subset `P : Set (ℕ → Bool)` is an effective $\Pi^0_1$ class if its complement `Pᶜ` is a
computably enumerable open set (`Computability.IsREOpen Pᶜ`). -/
@[expose] def IsEffectivePi01Class (P : Set (ℕ → Bool)) : Prop := IsREOpen Pᶜ

/-- Definitional unfolding of `Computability.IsEffectivePi01Class`. -/
lemma isEffectivePi01Class_def (P : Set (ℕ → Bool)) :
    IsEffectivePi01Class P = IsREOpen Pᶜ := rfl

/-- Logical characterization of `Computability.IsEffectivePi01Class`. -/
@[simp, grind =] lemma isEffectivePi01Class_iff {P : Set (ℕ → Bool)} :
    IsEffectivePi01Class P ↔ IsREOpen Pᶜ := Iff.rfl

/-- `Uᶜ` is an effective $\Pi^0_1$ class iff `U` is a c.e. open set. -/
@[grind =] theorem isEffectivePi01Class_compl_iff {U : Set (ℕ → Bool)} :
    IsEffectivePi01Class Uᶜ ↔ IsREOpen U := by
  rw [isEffectivePi01Class_iff, compl_compl]

/-- `Pᶜ` is a c.e. open set iff `P` is an effective $\Pi^0_1$ class. -/
theorem isREOpen_compl_iff {P : Set (ℕ → Bool)} :
    IsREOpen Pᶜ ↔ IsEffectivePi01Class P := Iff.rfl

/-- Every effective $\Pi^0_1$ class is closed in `ℕ → Bool`. -/
theorem IsEffectivePi01Class.isClosed {P : Set (ℕ → Bool)} (hP : IsEffectivePi01Class P) :
    IsClosed P :=
  isOpen_compl_iff.mp (IsREOpen.isOpen hP)

/-- Every effective $\Pi^0_1$ class is compact in `ℕ → Bool`. -/
theorem IsEffectivePi01Class.isCompact {P : Set (ℕ → Bool)} (hP : IsEffectivePi01Class P) :
    IsCompact P :=
  hP.isClosed.isCompact

/-- Every effective $\Pi^0_1$ class is measurable in `ℕ → Bool`. -/
@[measurability]
theorem IsEffectivePi01Class.measurableSet {P : Set (ℕ → Bool)} (hP : IsEffectivePi01Class P) :
    MeasurableSet P :=
  MeasurableSet.of_compl (IsREOpen.measurableSet hP)

/-- The empty set is an effective $\Pi^0_1$ class. -/
theorem isEffectivePi01Class_empty : IsEffectivePi01Class (∅ : Set (ℕ → Bool)) := by
  simpa using isREOpen_univ

/-- The whole Cantor space `Set.univ` is an effective $\Pi^0_1$ class. -/
theorem isEffectivePi01Class_univ : IsEffectivePi01Class (Set.univ : Set (ℕ → Bool)) := by
  simpa using isREOpen_empty

/-- The intersection of two effective $\Pi^0_1$ classes is an effective $\Pi^0_1$ class. -/
theorem IsEffectivePi01Class.inter {P₁ P₂ : Set (ℕ → Bool)} (hP₁ : IsEffectivePi01Class P₁)
    (hP₂ : IsEffectivePi01Class P₂) : IsEffectivePi01Class (P₁ ∩ P₂) := by
  rw [isEffectivePi01Class_iff, Set.compl_inter]
  exact IsREOpen.union hP₁ hP₂

/-- Every prefix cylinder `PiNat.wordCylinder σ` is an effective $\Pi^0_1$ class. -/
theorem isEffectivePi01Class_wordCylinder (σ : List Bool) :
    IsEffectivePi01Class (PiNat.wordCylinder σ) := by
  have hcompl : (PiNat.wordCylinder σ)ᶜ =
      ⋃ τ ∈ cylinderDiffList [] [σ], PiNat.wordCylinder τ := by
    simpa using compl_biUnion_wordCylinder_eq_cylinderDiffList [σ]
  rw [isEffectivePi01Class_iff, hcompl]
  exact isREOpen_biUnion_list (cylinderDiffList [] [σ])

/-- For any computable sequence `X : ℕ → Bool`, the singleton `{X}` is an effective $\Pi^0_1$
class. -/
theorem isEffectivePi01Class_singleton_of_computable {X : ℕ → Bool} (hX : Computable X) :
    IsEffectivePi01Class ({X} : Set (ℕ → Bool)) := by
  have hcomp : ComputablePred (fun σ : List Bool ↦ σ ≠ prefixWord X σ.length) :=
    (Computable.computablePred <| Primrec.eq.decide.to_comp.comp Computable.id
      ((computable_prefixWord hX).comp Primrec.list_length.to_comp)).not
  refine ⟨fun σ ↦ σ ≠ prefixWord X σ.length, hcomp.to_re, ?_⟩
  ext Y
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
    mem_wordCylinder_iff_prefixWord]
  constructor
  · intro hne
    have hne' : ∃ n : ℕ, Y n ≠ X n := by
      by_contra hcon; push Not at hcon; exact hne (funext hcon)
    obtain ⟨n, hn⟩ := hne'
    refine ⟨prefixWord Y (n + 1), ?_, by simp⟩
    intro heq
    have hlenY : n < (prefixWord Y (n + 1)).length := by simp
    have hlenX : n < (prefixWord X (n + 1)).length := by simp
    have hget := congrArg (fun l : List Bool ↦ l[n]?) heq
    rw [length_prefixWord] at hget
    rw [List.getElem?_eq_getElem hlenY, List.getElem?_eq_getElem hlenX, Option.some.injEq,
      getElem_prefixWord, getElem_prefixWord] at hget
    exact hn hget
  · rintro ⟨σ, hne, hY⟩ rfl
    exact hne hY.symm

/-- For any computable sequence of finite cylinder lists `L : ℕ → List (List Bool)`, the
intersection `⋂ m : ℕ, ⋃ σ ∈ L m, PiNat.wordCylinder σ` is an effective $\Pi^0_1$ class. -/
theorem isEffectivePi01Class_iInter_of_computable {L : ℕ → List (List Bool)} (hL : Computable L) :
    IsEffectivePi01Class (⋂ (m : ℕ), ⋃ σ ∈ L m, PiNat.wordCylinder σ) := by
  have hcompl : (⋂ (m : ℕ), ⋃ σ ∈ L m, PiNat.wordCylinder σ)ᶜ =
      ⋃ (m : ℕ) (τ ∈ cylinderDiffList [] (L m)), PiNat.wordCylinder τ := by
    rw [Set.compl_iInter]
    exact Set.iUnion_congr fun m ↦ compl_biUnion_wordCylinder_eq_cylinderDiffList (L m)
  rw [isEffectivePi01Class_iff, hcompl]
  exact isREOpen_biUnion_of_computable
    (primrec_cylinderDiffList.to_comp.comp (Computable.const []) hL)

/-- The collection of all effective $\Pi^0_1$ classes in Cantor space `ℕ → Bool` is countable. -/
theorem countable_isEffectivePi01Class :
    {P : Set (ℕ → Bool) | IsEffectivePi01Class P}.Countable :=
  countable_isREOpen.preimage compl_injective

/-- There exists an effective $\Pi^0_1$ class in Cantor space `ℕ → Bool`. -/
theorem exists_isEffectivePi01Class : ∃ P : Set (ℕ → Bool), IsEffectivePi01Class P :=
  ⟨∅, isEffectivePi01Class_empty⟩

/-- The complement `( {(fun _ ↦ false)} )ᶜ` is not an effective $\Pi^0_1$ class. -/
theorem exists_not_isEffectivePi01Class : ∃ P : Set (ℕ → Bool), ¬ IsEffectivePi01Class P := by
  obtain ⟨U, hU⟩ := exists_not_isREOpen
  exact ⟨Uᶜ, fun hP ↦ hU (by simpa [isEffectivePi01Class_iff] using hP)⟩

end EffectivePi01Classes

section KurtzRandomness

/-- An infinite binary sequence `X : ℕ → Bool` is **Kurtz random** (weakly random) if it does not
belong to any measure-`0` effective $\Pi^0_1$ class in Cantor space. -/
@[expose] def IsKurtzRandom (X : ℕ → Bool) : Prop :=
  ∀ P : Set (ℕ → Bool), IsEffectivePi01Class P → fairCoinMeasure P = 0 → X ∉ P

/-- Definitional unfolding of `Computability.IsKurtzRandom`. -/
lemma isKurtzRandom_def (X : ℕ → Bool) :
    IsKurtzRandom X =
      (∀ P : Set (ℕ → Bool), IsEffectivePi01Class P → fairCoinMeasure P = 0 → X ∉ P) := rfl

/-- Logical characterization of `Computability.IsKurtzRandom`. -/
@[simp, grind =] lemma isKurtzRandom_iff {X : ℕ → Bool} :
    IsKurtzRandom X ↔
      ∀ P : Set (ℕ → Bool), IsEffectivePi01Class P → fairCoinMeasure P = 0 → X ∉ P := Iff.rfl

/-- `X` fails to be Kurtz random iff `X ∈ P` for some measure-`0` effective $\Pi^0_1$ class `P`. -/
theorem not_isKurtzRandom_iff {X : ℕ → Bool} :
    ¬ IsKurtzRandom X ↔
      ∃ P : Set (ℕ → Bool), IsEffectivePi01Class P ∧ fairCoinMeasure P = 0 ∧ X ∈ P := by
  rw [isKurtzRandom_iff]; push Not; rfl

/-- Avoiding every measure-`0` effective $\Pi^0_1$ class is equivalent to belonging to every
measure-`1` c.e. open set. -/
theorem isKurtzRandom_iff_forall_isREOpen {X : ℕ → Bool} :
    IsKurtzRandom X ↔
      ∀ U : Set (ℕ → Bool), IsREOpen U → fairCoinMeasure U = 1 → X ∈ U := by
  refine ⟨fun hX U hU hU1 ↦ ?_, fun h P hP hP0 hXP ↦ ?_⟩
  · by_contra hnot
    have hP0 : fairCoinMeasure Uᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff hU.measurableSet).mpr hU1
    exact hX Uᶜ (isEffectivePi01Class_compl_iff.mpr hU) hP0 hnot
  · have hU1 : fairCoinMeasure Pᶜ = 1 :=
      (MeasureTheory.prob_compl_eq_one_iff (IsEffectivePi01Class.measurableSet hP)).mpr hP0
    exact h Pᶜ hP hU1 hXP

/-- If `X` is Kurtz random and `P` is a measure-`0` effective $\Pi^0_1$ class, then `X ∉ P`. -/
lemma IsKurtzRandom.not_mem {X : ℕ → Bool} (hX : IsKurtzRandom X) {P : Set (ℕ → Bool)}
    (hP : IsEffectivePi01Class P) (hP0 : fairCoinMeasure P = 0) : X ∉ P :=
  hX P hP hP0

/-- If `X` is Kurtz random and `U` is a measure-`1` c.e. open set, then `X ∈ U`. -/
lemma IsKurtzRandom.mem_of_isREOpen {X : ℕ → Bool} (hX : IsKurtzRandom X)
    {U : Set (ℕ → Bool)} (hU : IsREOpen U) (hU1 : fairCoinMeasure U = 1) : X ∈ U :=
  isKurtzRandom_iff_forall_isREOpen.mp hX U hU hU1

/-- No computable binary sequence `X : ℕ → Bool` is Kurtz random. -/
theorem not_isKurtzRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    ¬ IsKurtzRandom X :=
  not_isKurtzRandom_iff.mpr
    ⟨{X}, isEffectivePi01Class_singleton_of_computable hX, fairCoinMeasure_singleton X, rfl⟩

/-- Every Martin-Löf random binary sequence is Kurtz random. -/
theorem IsMartinLofRandom.isKurtzRandom {X : ℕ → Bool} (hML : IsMartinLofRandom X) :
    IsKurtzRandom X := by
  intro P ⟨R, hR, hPc⟩ hP0 hXP
  -- Step 1: Enumerate `Pᶜ` via a Kleene code `c` and finite stage approximations `U s`.
  obtain ⟨c, hc⟩ := exists_code_of_rePred hR
  let U : ℕ → Set (ℕ → Bool) := fun s ↦ ⋃ σ ∈ enumStageList c s, PiNat.wordCylinder σ
  have hU_mono : Monotone U := fun s₁ s₂ hs Y hY ↦ by
    rcases Set.mem_iUnion₂.mp hY with ⟨σ, hσ, hYσ⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, (isPrefix_enumStageList_of_le c hs).subset hσ, hYσ⟩
  have hU_iUnion : (⋃ s : ℕ, U s) = Pᶜ := by
    ext Y
    simp only [U, Set.mem_iUnion, exists_prop, hPc]
    constructor
    · rintro ⟨s, σ, hσ, hYσ⟩
      exact ⟨σ, (hc σ).mpr (dom_of_mem_enumStageList hσ), hYσ⟩
    · rintro ⟨σ, hRσ, hYσ⟩
      obtain ⟨s, hs⟩ := exists_mem_enumStageList_of_dom ((hc σ).mp hRσ)
      exact ⟨s, σ, hs, hYσ⟩
  have hU_sub : ∀ s : ℕ, U s ⊆ Pᶜ := fun s ↦ hU_iUnion ▸ Set.subset_iUnion U s
  -- Step 2: Express `K s = (U s)ᶜ` as finite cylinder differences and pass to the limit `0`.
  let K : ℕ → Set (ℕ → Bool) := fun s ↦ (U s)ᶜ
  have hK_anti : Antitone K := fun s₁ s₂ hs ↦ Set.compl_subset_compl.mpr (hU_mono hs)
  have hK_meas : ∀ s : ℕ, MeasureTheory.NullMeasurableSet (K s) fairCoinMeasure := fun s ↦
    (MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦
      PiNat.measurableSet_wordCylinder σ).compl.nullMeasurableSet
  have hK_iInter : (⋂ s : ℕ, K s) = P := by
    rw [← Set.compl_iUnion, hU_iUnion, compl_compl]
  have htend_compl : Filter.Tendsto (fairCoinMeasure ∘ K) Filter.atTop (nhds 0) := by
    rw [← hP0, ← hK_iInter]
    exact MeasureTheory.tendsto_measure_iInter_atTop hK_meas hK_anti
      ⟨0, MeasureTheory.measure_ne_top _ _⟩
  have hdiff_eq : ∀ s : ℕ,
      K s = ⋃ τ ∈ cylinderDiffList [] (enumStageList c s), PiNat.wordCylinder τ := fun s ↦
    compl_biUnion_wordCylinder_eq_cylinderDiffList (enumStageList c s)
  -- Step 3: Search for a stage `stageFn m` with `fairCoinMeasure (K (stageFn m)) ≤ 2⁻¹ ^ m`.
  have hex : ∀ m : ℕ, ∃ s : ℕ,
      finCylinderMeasureLeTwoPowInv (cylinderDiffList [] (enumStageList c s)) m = true := by
    intro m
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ m :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) m
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
      (htend_compl.eventually (Iic_mem_nhds hpos))
    refine ⟨s, finCylinderMeasureLeTwoPowInv_eq_true_iff.mpr ?_⟩
    rw [← hdiff_eq s]
    exact hs s le_rfl
  have htest_prim : PrimrecPred fun p : ℕ × ℕ ↦
      finCylinderMeasureLeTwoPowInv (cylinderDiffList [] (enumStageList c p.2)) p.1 = true :=
    Primrec.eq.comp
      (primrec_finCylinderMeasureLeTwoPowInv.comp
        (primrec_cylinderDiffList.comp (Primrec.const [])
          ((primrec_enumStageList c).comp Primrec.snd))
        Primrec.fst)
      (Primrec.const true)
  let stageFn : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  have hstage_comp : Computable stageFn := Computable.find htest_prim.computablePred hex
  -- Step 4: Build a Martin-Löf test `V` covering `P` and refute `hXP` via `hML`.
  let V : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ τ ∈ cylinderDiffList [] (enumStageList c (stageFn m)), PiNat.wordCylinder τ
  have hV_ce : IsUniformCEOpenSeq V := by
    have hlist_comp : Computable fun p : ℕ × List Bool ↦
        cylinderDiffList [] (enumStageList c (stageFn p.1)) :=
      primrec_cylinderDiffList.to_comp.comp (Computable.const [])
        ((primrec_enumStageList c).to_comp.comp (hstage_comp.comp Computable.fst))
    have hpred : ComputablePred fun p : ℕ × List Bool ↦
        p.2 ∈ cylinderDiffList [] (enumStageList c (stageFn p.1)) :=
      computablePred_mem_list hlist_comp Computable.snd
    exact ⟨_, hpred.to_re, fun _ ↦ rfl⟩
  have hV_meas : ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦
    finCylinderMeasureLeTwoPowInv_eq_true_iff.mp (Nat.find_spec (hex m))
  have hPV : P ⊆ ⋂ m : ℕ, V m := Set.subset_iInter fun m Y hYP ↦ by
    change Y ∈ ⋃ τ ∈ cylinderDiffList [] (enumStageList c (stageFn m)), PiNat.wordCylinder τ
    rw [← hdiff_eq (stageFn m)]
    exact fun hYU ↦ hU_sub (stageFn m) hYU hYP
  exact hML V ⟨hV_ce, hV_meas⟩ (hPV hXP)

private lemma setOf_not_isKurtzRandom_eq :
    {X : ℕ → Bool | ¬ IsKurtzRandom X} =
      ⋃ P ∈ {P : Set (ℕ → Bool) | IsEffectivePi01Class P ∧ fairCoinMeasure P = 0}, P := by
  ext X
  simp only [Set.mem_ofPred_eq, not_isKurtzRandom_iff, Set.mem_iUnion, exists_prop, and_assoc]

private lemma compl_setOf_isKurtzRandom :
    {X : ℕ → Bool | IsKurtzRandom X}ᶜ = {X : ℕ → Bool | ¬ IsKurtzRandom X} := rfl

/-- The set `{X | ¬ IsKurtzRandom X}` of non-Kurtz-random sequences is measurable. -/
@[measurability]
theorem measurableSet_not_isKurtzRandom :
    MeasurableSet {X : ℕ → Bool | ¬ IsKurtzRandom X} := by
  rw [setOf_not_isKurtzRandom_eq]
  exact MeasurableSet.biUnion
    (countable_isEffectivePi01Class.mono fun _ h ↦ h.1)
    fun _ h ↦ h.1.measurableSet

/-- The set `{X | IsKurtzRandom X}` of Kurtz random sequences is measurable. -/
@[measurability]
theorem measurableSet_isKurtzRandom :
    MeasurableSet {X : ℕ → Bool | IsKurtzRandom X} := by
  rw [← compl_compl {X : ℕ → Bool | IsKurtzRandom X}, compl_setOf_isKurtzRandom]
  exact measurableSet_not_isKurtzRandom.compl

/-- The set `{X | ¬ IsKurtzRandom X}` of non-Kurtz-random sequences has fair-coin measure `0`. -/
theorem fairCoinMeasure_not_isKurtzRandom :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsKurtzRandom X} = 0 := by
  have hc : {P : Set (ℕ → Bool) | IsEffectivePi01Class P ∧ fairCoinMeasure P = 0}.Countable :=
    countable_isEffectivePi01Class.mono fun _ h ↦ h.1
  rw [setOf_not_isKurtzRandom_eq]
  exact (MeasureTheory.measure_biUnion_null_iff hc).mpr fun P hP ↦ hP.2

/-- Almost every sequence `X : ℕ → Bool` with respect to `fairCoinMeasure` is Kurtz random. -/
theorem ae_isKurtzRandom : ∀ᵐ X ∂fairCoinMeasure, IsKurtzRandom X :=
  MeasureTheory.mem_ae_iff.mpr
    (compl_setOf_isKurtzRandom.symm ▸ fairCoinMeasure_not_isKurtzRandom)

/-- The set `{X | IsKurtzRandom X}` of Kurtz random sequences has fair-coin measure `1`. -/
theorem fairCoinMeasure_isKurtzRandom :
    fairCoinMeasure {X : ℕ → Bool | IsKurtzRandom X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff measurableSet_isKurtzRandom).mp
    (compl_setOf_isKurtzRandom.symm ▸ fairCoinMeasure_not_isKurtzRandom)

/-- There exists a Kurtz random binary sequence `X : ℕ → Bool`. -/
theorem exists_isKurtzRandom : ∃ X : ℕ → Bool, IsKurtzRandom X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom
  ⟨X, IsMartinLofRandom.isKurtzRandom hX⟩

/-- There exists a binary sequence `X : ℕ → Bool` that is not Kurtz random. -/
theorem exists_not_isKurtzRandom : ∃ X : ℕ → Bool, ¬ IsKurtzRandom X :=
  ⟨fun _ ↦ false, not_isKurtzRandom_of_computable (Computable.const false)⟩

end KurtzRandomness

end Computability
