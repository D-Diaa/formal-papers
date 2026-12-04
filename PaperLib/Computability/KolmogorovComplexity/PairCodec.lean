/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.SelfDelimitingCode

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Prefix-Free Binary Pair Codecs and Product `Encodable` Combinators

This module builds logarithmic-overhead prefix-free binary pair codecs `logPairStrings` and
universe-polymorphic product encoders `prefixPairEncode` together with streaming decoders,
`Encodable (α × β)` constructors, and Kraft inequalities under standard Lean axioms.

## Main declarations

- `PaperLib.logPairStrings`, `PaperLib.decodeLogPairStringsStep`, `PaperLib.decodeLogPairStrings`,
  `PaperLib.logPairStringsEquivRange`: logarithmic-overhead prefix-free pairing
  `logSelfDelim x ++ logSelfDelim y` with primitive recursive streaming and whole-word parsers and
  Kraft inequalities in `ℝ≥0∞` and `ℝ`.
- `PaperLib.prefixPairEncode`, `PaperLib.prefixPairDecodeStep`,
  `PaperLib.encodableOfPrefixPairCodec`: universe-polymorphic prefix-free product codec and
  constructive `Encodable (α × β)` combinator for left-invertible binary codecs.
- `PaperLib.logPairNatCodec`, `PaperLib.logPairNatCodecEncodable`: explicit logarithmic-overhead
  prefix-free binary pair code on `ℕ × ℕ`.
-/

public section

namespace PaperLib

open Computability InformationTheory Encodable
open scoped ENNReal

/-- Logarithmic-overhead prefix-free pairing `logSelfDelim x ++ logSelfDelim y`. -/
def logPairStrings (x y : List Bool) : List Bool :=
  logSelfDelim x ++ logSelfDelim y

/-- Definitional unfolding of `logPairStrings`. -/
lemma logPairStrings_def (x y : List Bool) :
    logPairStrings x y = logSelfDelim x ++ logSelfDelim y := by rfl

/-- Exact length of `logPairStrings x y`. -/
@[simp, grind =]
lemma length_logPairStrings (x y : List Bool) :
    (logPairStrings x y).length = (logSelfDelim x).length + (logSelfDelim y).length := by
  rw [logPairStrings_def, List.length_append]

/-- Logarithmic overhead upper bound for `logPairStrings x y`. -/
theorem length_logPairStrings_le (x y : List Bool) :
    (logPairStrings x y).length ≤
      x.length + y.length + 2 * Nat.log2 x.length + 2 * Nat.log2 y.length + 6 := by
  rw [length_logPairStrings]
  have hx := length_logSelfDelim_le x
  have hy := length_logSelfDelim_le y
  omega

/-- Streaming parser for `logPairStrings`. -/
def decodeLogPairStringsStep (u : List Bool) :
    Option ((List Bool × List Bool) × List Bool) :=
  match decodeLogSelfDelimStep u with
  | none => none
  | some (x, rest₁) =>
    match decodeLogSelfDelimStep rest₁ with
    | none => none
    | some (y, rest₂) => some ((x, y), rest₂)

/-- Definitional unfolding of `decodeLogPairStringsStep`. -/
lemma decodeLogPairStringsStep_def (u : List Bool) :
    decodeLogPairStringsStep u =
      match decodeLogSelfDelimStep u with
      | none => none
      | some (x, rest₁) =>
        match decodeLogSelfDelimStep rest₁ with
        | none => none
        | some (y, rest₂) => some ((x, y), rest₂) := by rfl

/-- Exact streaming roundtrip for `logPairStrings`. -/
@[simp, grind =]
lemma decodeLogPairStringsStep_append (x y rest : List Bool) :
    decodeLogPairStringsStep (logPairStrings x y ++ rest) = some ((x, y), rest) := by
  rw [decodeLogPairStringsStep_def, logPairStrings_def, List.append_assoc,
    decodeLogSelfDelimStep_append]
  dsimp only
  rw [decodeLogSelfDelimStep_append]

/-- Exact characterization of `decodeLogPairStringsStep u = some ((x, y), rest)`. -/
lemma decodeLogPairStringsStep_eq_some_iff {u x y rest : List Bool} :
    decodeLogPairStringsStep u = some ((x, y), rest) ↔ u = logPairStrings x y ++ rest := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeLogPairStringsStep_def] at h
  rcases h₁ : decodeLogSelfDelimStep u with _ | ⟨x', rest₁⟩
  · simp [h₁] at h
  · simp only [h₁] at h
    rcases h₂ : decodeLogSelfDelimStep rest₁ with _ | ⟨y', rest₂⟩
    · simp [h₂] at h
    · simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rw [decodeLogSelfDelimStep_eq_some_iff.mp h₁, decodeLogSelfDelimStep_eq_some_iff.mp h₂,
        logPairStrings_def, List.append_assoc]

/-- Whole-word parser for `logPairStrings`. -/
def decodeLogPairStrings (u : List Bool) : Option (List Bool × List Bool) :=
  match decodeLogPairStringsStep u with
  | some (p, []) => some p
  | _ => none

/-- Definitional unfolding of `decodeLogPairStrings`. -/
lemma decodeLogPairStrings_def (u : List Bool) :
    decodeLogPairStrings u =
      match decodeLogPairStringsStep u with
      | some (p, []) => some p
      | _ => none := by rfl

/-- Whole-word roundtrip for `logPairStrings`. -/
@[simp, grind =]
lemma decodeLogPairStrings_logPairStrings (x y : List Bool) :
    decodeLogPairStrings (logPairStrings x y) = some (x, y) := by
  have h := decodeLogPairStringsStep_append x y []
  rw [List.append_nil] at h
  simp [decodeLogPairStrings_def, h]

/-- Exact characterization of `decodeLogPairStrings u = some (x, y)`. -/
lemma decodeLogPairStrings_eq_some_iff {u x y : List Bool} :
    decodeLogPairStrings u = some (x, y) ↔ u = logPairStrings x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeLogPairStrings_def] at h
  rcases hd : decodeLogPairStringsStep u with _ | ⟨⟨x', y'⟩, rest⟩
  · simp [hd] at h
  · cases rest with
    | nil =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa using decodeLogPairStringsStep_eq_some_iff.mp hd
    | cons _ _ => simp [hd] at h

/-- Uncurried `logPairStrings` is injective on `List Bool × List Bool`. -/
theorem logPairStrings_uncurry_injective :
    Function.Injective (Function.uncurry logPairStrings) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hd := congr_arg decodeLogPairStrings h
  simp only [Function.uncurry_apply_pair, decodeLogPairStrings_logPairStrings,
    Option.some.injEq, Prod.mk.injEq] at hd
  rcases hd with ⟨rfl, rfl⟩
  rfl

/-- Pair equality under `logPairStrings`. -/
@[simp, grind =]
lemma logPairStrings_inj {x₁ x₂ y₁ y₂ : List Bool} :
    logPairStrings x₁ y₁ = logPairStrings x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simpa [Prod.mk.injEq] using
    (logPairStrings_uncurry_injective.eq_iff (a := (x₁, y₁)) (b := (x₂, y₂)))

/-- The range of `Function.uncurry logPairStrings` is prefix-free. -/
theorem isPrefixFree_range_logPairStrings :
    IsPrefixFree (Set.range (Function.uncurry logPairStrings)) := by
  rintro _ ⟨⟨x₁, y₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, rfl⟩ ⟨r, hr⟩
  have hd := congr_arg decodeLogPairStringsStep hr
  simp only [Function.uncurry_apply_pair] at hd
  rw [decodeLogPairStringsStep_append, ← List.append_nil (logPairStrings x₂ y₂),
    decodeLogPairStringsStep_append] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  rcases hd.1 with ⟨rfl, rfl⟩
  rfl

/-- `logPairStrings` is binary primitive recursive. -/
theorem primrec_logPairStrings : Primrec₂ logPairStrings :=
  Primrec₂.mk <| (Primrec.list_append.comp
    (primrec_logSelfDelim.comp Primrec.fst)
    (primrec_logSelfDelim.comp Primrec.snd)).of_eq fun p ↦ by
    rw [logPairStrings_def]

/-- `decodeLogPairStringsStep` is primitive recursive. -/
theorem primrec_decodeLogPairStringsStep : Primrec decodeLogPairStringsStep := by
  have h1 : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeLogSelfDelimStep
  have hp1 : Primrec (fun u : List Bool ↦ (decodeLogSelfDelimStep u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_decodeLogSelfDelimStep (Primrec.const ([], []))
  have hx : Primrec (fun u : List Bool ↦ ((decodeLogSelfDelimStep u).getD ([], [])).1) :=
    Primrec.fst.comp hp1
  have hr1 : Primrec (fun u : List Bool ↦ ((decodeLogSelfDelimStep u).getD ([], [])).2) :=
    Primrec.snd.comp hp1
  have hs2 : Primrec (fun u : List Bool ↦
      decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2) :=
    primrec_decodeLogSelfDelimStep.comp hr1
  have h2 : Primrec (fun u : List Bool ↦
      (decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).isSome) :=
    Primrec.option_isSome.comp hs2
  have hp2 : Primrec (fun u : List Bool ↦
      (decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).getD ([], [])) :=
    Primrec.option_getD.comp hs2 (Primrec.const ([], []))
  have hy : Primrec (fun u : List Bool ↦
      ((decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).getD
        ([], [])).1) :=
    Primrec.fst.comp hp2
  have hr2 : Primrec (fun u : List Bool ↦
      ((decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).getD
        ([], [])).2) :=
    Primrec.snd.comp hp2
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeLogSelfDelimStep u).isSome = true ∧
        (decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).isSome = true) :=
    (Primrec.eq.comp h1 (Primrec.const true)).and (Primrec.eq.comp h2 (Primrec.const true))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeLogSelfDelimStep u).isSome = true ∧
          (decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).isSome = true then
        some ((((decodeLogSelfDelimStep u).getD ([], [])).1,
            ((decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).getD
              ([], [])).1),
          ((decodeLogSelfDelimStep ((decodeLogSelfDelimStep u).getD ([], [])).2).getD
            ([], [])).2)
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp ((hx.pair hy).pair hr2)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeLogPairStringsStep_def]
  rcases decodeLogSelfDelimStep u with _ | ⟨x, r1⟩
  · simp
  · simp only [Option.isSome_some, Option.getD_some]
    rcases decodeLogSelfDelimStep r1 with _ | ⟨y, r2⟩ <;> simp

/-- `decodeLogPairStrings` is primitive recursive. -/
theorem primrec_decodeLogPairStrings : Primrec decodeLogPairStrings := by
  have h1 : Primrec (fun u : List Bool ↦ (decodeLogPairStringsStep u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeLogPairStringsStep
  have hp : Primrec (fun u : List Bool ↦
      (decodeLogPairStringsStep u).getD (([], []), [])) :=
    Primrec.option_getD.comp primrec_decodeLogPairStringsStep (Primrec.const (([], []), []))
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeLogPairStringsStep u).isSome = true ∧
        ((decodeLogPairStringsStep u).getD (([], []), [])).2 = []) :=
    (Primrec.eq.comp h1 (Primrec.const true)).and
      (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.const []))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeLogPairStringsStep u).isSome = true ∧
          ((decodeLogPairStringsStep u).getD (([], []), [])).2 = [] then
        some ((decodeLogPairStringsStep u).getD (([], []), [])).1
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (Primrec.fst.comp hp)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeLogPairStrings_def]
  rcases decodeLogPairStringsStep u with _ | ⟨p, rest⟩
  · simp
  · cases rest <;> simp

/-- Kraft inequality in `ℝ≥0∞` for `logPairStrings`. -/
theorem tsum_ennreal_two_inv_pow_logPairStrings_le_one :
    (∑' p : List Bool × List Bool, (2 : ℝ≥0∞)⁻¹ ^ (logPairStrings p.1 p.2).length) ≤ 1 :=
  tsum_ennreal_two_inv_pow_length_le_one_of_injective
    logPairStrings_uncurry_injective isPrefixFree_range_logPairStrings

/-- Kraft inequality in `ℝ` for `logPairStrings`. -/
theorem tsum_real_two_inv_pow_logPairStrings_le_one :
    (∑' p : List Bool × List Bool, (2 : ℝ)⁻¹ ^ (logPairStrings p.1 p.2).length) ≤ 1 :=
  tsum_real_two_inv_pow_length_le_one_of_injective
    logPairStrings_uncurry_injective isPrefixFree_range_logPairStrings

/-- Constructive equivalence
`(List Bool × List Bool) ≃ Set.range (Function.uncurry logPairStrings)`. -/
def logPairStringsEquivRange :
    (List Bool × List Bool) ≃ Set.range (Function.uncurry logPairStrings) where
  toFun p := ⟨logPairStrings p.1 p.2, p, rfl⟩
  invFun u := (decodeLogPairStrings u.1).getD ([], [])
  left_inv p := by rcases p with ⟨x, y⟩; simp
  right_inv u := by
    rcases u with ⟨_, ⟨x, y⟩, rfl⟩
    exact Subtype.ext (by simp)

/-- Forward evaluation of `logPairStringsEquivRange`. -/
@[simp, grind =]
lemma logPairStringsEquivRange_apply (x y : List Bool) :
    (logPairStringsEquivRange (x, y) : List Bool) = logPairStrings x y := by rfl

/-- Inverse evaluation of `logPairStringsEquivRange`. -/
@[simp, grind =]
lemma logPairStringsEquivRange_symm_apply (x y : List Bool) :
    logPairStringsEquivRange.symm ⟨logPairStrings x y, (x, y), rfl⟩ = (x, y) :=
  logPairStringsEquivRange.left_inv (x, y)

/-- Universe-polymorphic logarithmic prefix-free product encoder lifting arbitrary binary
encodings `encα : α → List Bool` and `encβ : β → List Bool`. -/
def prefixPairEncode {α β : Type*} (encα : α → List Bool) (encβ : β → List Bool)
    (p : α × β) : List Bool :=
  logPairStrings (encα p.1) (encβ p.2)

/-- Definitional unfolding of `prefixPairEncode`. -/
lemma prefixPairEncode_def {α β : Type*} (encα : α → List Bool) (encβ : β → List Bool)
    (p : α × β) :
    prefixPairEncode encα encβ p = logPairStrings (encα p.1) (encβ p.2) := by rfl

/-- Logarithmic overhead bound for `prefixPairEncode`. -/
theorem length_prefixPairEncode_le {α β : Type*} (encα : α → List Bool) (encβ : β → List Bool)
    (p : α × β) :
    (prefixPairEncode encα encβ p).length ≤
      (encα p.1).length + (encβ p.2).length +
        2 * Nat.log2 (encα p.1).length + 2 * Nat.log2 (encβ p.2).length + 6 :=
  length_logPairStrings_le (encα p.1) (encβ p.2)

/-- Streaming decoder combinator corresponding to `prefixPairEncode`. -/
def prefixPairDecodeStep {α β : Type*} (decα : List Bool → Option α)
    (decβ : List Bool → Option β) (u : List Bool) : Option ((α × β) × List Bool) :=
  match decodeLogPairStringsStep u with
  | none => none
  | some ((s₁, s₂), rest) =>
    match decα s₁, decβ s₂ with
    | some a, some b => some ((a, b), rest)
    | _, _ => none

/-- Definitional unfolding of `prefixPairDecodeStep`. -/
lemma prefixPairDecodeStep_def {α β : Type*} (decα : List Bool → Option α)
    (decβ : List Bool → Option β) (u : List Bool) :
    prefixPairDecodeStep decα decβ u =
      match decodeLogPairStringsStep u with
      | none => none
      | some ((s₁, s₂), rest) =>
        match decα s₁, decβ s₂ with
        | some a, some b => some ((a, b), rest)
        | _, _ => none := by rfl

/-- Exact streaming roundtrip for `prefixPairEncode` / `prefixPairDecodeStep`. -/
@[simp, grind =]
theorem prefixPairDecodeStep_append {α β : Type*} {encα : α → List Bool}
    {decα : List Bool → Option α} (hα : ∀ a, decα (encα a) = some a)
    {encβ : β → List Bool} {decβ : List Bool → Option β} (hβ : ∀ b, decβ (encβ b) = some b)
    (a : α) (b : β) (rest : List Bool) :
    prefixPairDecodeStep decα decβ (prefixPairEncode encα encβ (a, b) ++ rest) =
      some ((a, b), rest) := by
  simp [prefixPairDecodeStep, prefixPairEncode, hα a, hβ b]

/-- Exact characterization of `prefixPairDecodeStep decα decβ u = some ((a, b), rest)`. -/
lemma prefixPairDecodeStep_eq_some_iff {α β : Type*} {decα : List Bool → Option α}
    {decβ : List Bool → Option β} {u : List Bool} {a : α} {b : β} {rest : List Bool} :
    prefixPairDecodeStep decα decβ u = some ((a, b), rest) ↔
      ∃ s₁ s₂, u = logPairStrings s₁ s₂ ++ rest ∧ decα s₁ = some a ∧ decβ s₂ = some b := by
  rw [prefixPairDecodeStep_def]
  rcases h : decodeLogPairStringsStep u with _ | ⟨⟨s₁, s₂⟩, r⟩
  · constructor
    · intro hnone; simp at hnone
    · rintro ⟨s₁, s₂, rfl, _⟩; simp at h
  · have hu := decodeLogPairStringsStep_eq_some_iff.mp h
    constructor
    · intro hsome
      rcases ha : decα s₁ with _ | a' <;> rcases hb : decβ s₂ with _ | b'
      · simp [ha, hb] at hsome
      · simp [ha, hb] at hsome
      · simp [ha, hb] at hsome
      · simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨s₁, s₂, hu, ha, hb⟩
    · rintro ⟨s₁', s₂', heq, ha', hb'⟩
      rw [heq] at h
      simp only [decodeLogPairStringsStep_append, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      simp [ha', hb']

/-- Injectivity of `prefixPairEncode encα encβ` whenever `encα` and `encβ` are injective. -/
theorem prefixPairEncode_injective {α β : Type*} {encα : α → List Bool} {encβ : β → List Bool}
    (hα : Function.Injective encα) (hβ : Function.Injective encβ) :
    Function.Injective (prefixPairEncode encα encβ) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [prefixPairEncode_def, logPairStrings_inj] at h
  exact Prod.ext (hα h.1) (hβ h.2)

/-- Prefix-freeness of `Set.range (prefixPairEncode encα encβ)` for any `encα, encβ`. -/
theorem isPrefixFree_range_prefixPairEncode {α β : Type*} (encα : α → List Bool)
    (encβ : β → List Bool) :
    IsPrefixFree (Set.range (prefixPairEncode encα encβ)) :=
  isPrefixFree_range_logPairStrings.anti <| by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(encα a, encβ b), rfl⟩

/-- Kraft inequality in `ℝ≥0∞` for `prefixPairEncode` whenever `encα` and `encβ` are injective. -/
theorem tsum_ennreal_two_inv_pow_prefixPairEncode_le_one {α β : Type*} {encα : α → List Bool}
    {encβ : β → List Bool} (hα : Function.Injective encα) (hβ : Function.Injective encβ) :
    (∑' p : α × β, (2 : ℝ≥0∞)⁻¹ ^ (prefixPairEncode encα encβ p).length) ≤ 1 :=
  tsum_ennreal_two_inv_pow_length_le_one_of_injective
    (prefixPairEncode_injective hα hβ) (isPrefixFree_range_prefixPairEncode encα encβ)

/-- Constructive `Encodable (α × β)` combinator built from any left-invertible binary codecs
`(encα, decα)` and `(encβ, decβ)` via `prefixPairEncode`. -/
@[instance_reducible]
def encodableOfPrefixPairCodec {α β : Type*} (encα : α → List Bool)
    (decα : List Bool → Option α) (hα : ∀ a, decα (encα a) = some a)
    (encβ : β → List Bool) (decβ : List Bool → Option β) (hβ : ∀ b, decβ (encβ b) = some b) :
    Encodable (α × β) :=
  Encodable.ofLeftInjection (prefixPairEncode encα encβ)
    (fun u ↦ (prefixPairDecodeStep decα decβ u).map Prod.fst)
    (fun ⟨a, b⟩ ↦ by
      have h := prefixPairDecodeStep_append hα hβ a b []
      rw [List.append_nil] at h
      simp [h])

/-- Encoding equation for `encodableOfPrefixPairCodec`. -/
@[simp]
lemma encodableOfPrefixPairCodec_encode {α β : Type*} (encα : α → List Bool)
    (decα : List Bool → Option α) (hα : ∀ a, decα (encα a) = some a)
    (encβ : β → List Bool) (decβ : List Bool → Option β) (hβ : ∀ b, decβ (encβ b) = some b)
    (p : α × β) :
    @Encodable.encode (α × β) (encodableOfPrefixPairCodec encα decα hα encβ decβ hβ) p =
      Encodable.encode (prefixPairEncode encα encβ p) := by rfl

/-- Decoding equation for `encodableOfPrefixPairCodec`. -/
@[simp]
lemma encodableOfPrefixPairCodec_decode {α β : Type*} (encα : α → List Bool)
    (decα : List Bool → Option α) (hα : ∀ a, decα (encα a) = some a)
    (encβ : β → List Bool) (decβ : List Bool → Option β) (hβ : ∀ b, decβ (encβ b) = some b)
    (n : ℕ) :
    @Encodable.decode (α × β) (encodableOfPrefixPairCodec encα decα hα encβ decβ hβ) n =
      (Encodable.decode (α := List Bool) n).bind fun u ↦
        (prefixPairDecodeStep decα decβ u).map Prod.fst := by rfl

/-- Explicit logarithmic-overhead prefix-free binary pair codec for `ℕ × ℕ`. -/
def logPairNatCodec (a b : ℕ) : List Bool :=
  prefixPairEncode Nat.bits Nat.bits (a, b)

/-- Definitional unfolding of `logPairNatCodec`. -/
lemma logPairNatCodec_def (a b : ℕ) :
    logPairNatCodec a b = logPairStrings a.bits b.bits := by rfl

/-- Logarithmic bit-length bound for `logPairNatCodec a b`. -/
theorem length_logPairNatCodec_le (a b : ℕ) :
    (logPairNatCodec a b).length ≤
      Nat.log2 a + Nat.log2 b + 2 * Nat.log2 (Nat.log2 a + 1) +
        2 * Nat.log2 (Nat.log2 b + 1) + 8 := by
  rw [logPairNatCodec_def, length_logPairStrings, length_logSelfDelim, length_logSelfDelim]
  have ha1 := length_bits_le_log2_add_one a
  have hb1 := length_bits_le_log2_add_one b
  have ha2 := length_bits_le_log2_add_one a.bits.length
  have hb2 := length_bits_le_log2_add_one b.bits.length
  have hma : Nat.log2 a.bits.length ≤ Nat.log2 (Nat.log2 a + 1) := by
    simpa [Nat.log2_eq_log_two] using Nat.log_mono_right ha1
  have hmb : Nat.log2 b.bits.length ≤ Nat.log2 (Nat.log2 b + 1) := by
    simpa [Nat.log2_eq_log_two] using Nat.log_mono_right hb1
  omega

/-- Constructive `Encodable (ℕ × ℕ)` instance backed by `logPairNatCodec`. -/
@[instance_reducible]
def logPairNatCodecEncodable : Encodable (ℕ × ℕ) :=
  encodableOfPrefixPairCodec Nat.bits
    (fun s ↦ let n := ofBits s; if s = n.bits then some n else none)
    (fun n ↦ by simp)
    Nat.bits
    (fun s ↦ let n := ofBits s; if s = n.bits then some n else none)
    (fun n ↦ by simp)

/-- Encoding equation for `logPairNatCodecEncodable`. -/
lemma logPairNatCodecEncodable_encode (p : ℕ × ℕ) :
    @Encodable.encode (ℕ × ℕ) logPairNatCodecEncodable p =
      Encodable.encode (logPairNatCodec p.1 p.2) := by rfl

/-- Decoding equation for `logPairNatCodecEncodable`. -/
lemma logPairNatCodecEncodable_decode (n : ℕ) :
    @Encodable.decode (ℕ × ℕ) logPairNatCodecEncodable n =
      (Encodable.decode (α := List Bool) n).bind fun u ↦
        match decodeLogPairStringsStep u with
        | none => none
        | some ((s₁, s₂), _) =>
          if s₁ = (ofBits s₁).bits ∧ s₂ = (ofBits s₂).bits then
            some (ofBits s₁, ofBits s₂)
          else none := by
  change (Encodable.decode (α := List Bool) n).bind
      (fun u ↦ (prefixPairDecodeStep _ _ u).map Prod.fst) = _
  congr 1
  funext u
  rw [prefixPairDecodeStep_def]
  rcases decodeLogPairStringsStep u with _ | ⟨⟨s₁, s₂⟩, rest⟩
  · rfl
  · dsimp only
    by_cases h1 : s₁ = (ofBits s₁).bits <;> by_cases h2 : s₂ = (ofBits s₂).bits
    · simp [eq_true h1, eq_true h2]
    · simp [eq_true h1, eq_false h2]
    · simp [eq_false h1, eq_true h2]
    · simp [eq_false h1, eq_false h2]

end PaperLib
