/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction
public import TauCeti.ModelTheory.ModelExistence.LowenheimSkolem
public import TauCeti.ModelTheory.ModelExistence.Presentation
public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Basic

import TauCeti.ModelTheory.Infinitary.FirstOrderImage
import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate
import TauCeti.ModelTheory.Infinitary.Sublanguage
import TauCeti.ModelTheory.ModelExistence.CountableModel
import Mathlib.ModelTheory.Encoding
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.List.OfFn
import Mathlib.Data.Option.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Countable Fragments, Explicit Index Codings, and Barwise Downward Löwenheim–Skolem Reductions

This module bridges `TauCeti.IndexCoding` (explicit injective encodings with left-inverse
decoders) with countable `L_{ω₁,ω}`-fragments, relational graph translations, Morleyized
first-order presentations, and downward Löwenheim–Skolem theorems in infinitary model theory.

## Main declarations

- **Countability and cardinality via `IndexCoding`**:
  - `countable_of_indexCoding_nat`, `countable_set_of_indexCoding_nat`,
    `card_le_aleph0_of_indexCoding_nat`, `indexCodingOfCountable`,
    `indexCodingSetOfCountable`, `indexCodingImage`, and `indexCodingGeneratedFragment`,
    which builds an explicit tree-path `IndexCoding` for `Fragment.generated S` from a coding
    `cS : TauCeti.IndexCoding S ℕ` using `cS.toEmbedding` and `List (ℕ × ℕ)`.
  - `indexCoding_countableFragment_card_bound`: for any language `L` and any generator set `S`
    equipped with `TauCeti.IndexCoding S ℕ`, `Fragment.generated S` is countable and has
    cardinality at most `ℵ₀`.
  - Companion bounds `indexCoding_negationClosure_card_bound` (`≤ ℵ₀`) and
    `indexCoding_formationClosure_card_bound` (`= ℵ₀`).
- **Explicit Gödel encodings of relationalized syntax and Morley presentations**:
  - Computable encodings `graphRelationIndexCoding`, `graphTermIndexCoding`,
    `graphSigmaTermIndexCoding`, and structural tree/pair Gödel encoding
    `graphFinitaryFormulaIndexCoding` for `L.graphLanguage`, all with proved left-inverse
    decoders.
  - `relationalizedFragmentIndexCoding`, `morleyTheoryIndexCoding`, `morleyTypesIndexCoding`,
    and their specializations to relationalized countable fragments.
- **Downward Löwenheim–Skolem reductions**:
  - `indexCoding_witnessHull_of_indexCoding`, `downwardLS_countableFragment_of_indexCoding`, and
    `downwardLS_formationClosure_of_indexCoding` over countable function signatures.
  - `downwardLS_relationalize_arbitraryLanguage`: for an arbitrary (possibly uncountable)
    language `L`, a nonempty `L`-structure `M`, and `IndexCoding`-coded `S` and `X ⊆ M`, passes
    to `L.graphLanguage` via `relationalize` and `graphAxiomsSentence`, extracts a countable
    elementary substructure `N` of `graphExpansion L M` containing `X`, and proves that
    `reconstructStructure L N` realizes every `φ ∈ S` at tuples from `N` (and every sentence in
    `S`) iff `M` does.
  - `realize_relationalize_via_backTranslate`, `realize_congr_of_set_symbols`,
    `countable_model_of_indexCoding_theory`, and `entails_iff_indexCoding_countable_models`.
- **Non-degenerate witnesses**:
  - Explicit Gödel-coding separation on `ltLanguage` (`Fin 2`, `ℕ`) and an infinite countable
    downward Löwenheim–Skolem substructure of `(ℤ, <)` containing `{0, 1}` with no maximum,
    together with a functional-language witness on `constantsOn ℕ`.

All results are proved under standard Lean axioms.
-/

public section

universe u v w w'

namespace ModelTheory.InfinitaryGaifmanInterop

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language
open scoped Cardinal

/-! ### Section 1: `IndexCoding` bridges and countable fragment cardinality bounds -/

section CountableFragmentCoding

variable {L : Language.{u, v}}

/-- Any type admitting an `IndexCoding` into `ℕ` is countable. -/
theorem countable_of_indexCoding_nat {ι : Type w} (c : TauCeti.IndexCoding ι ℕ) :
    Countable ι :=
  c.encode_injective.countable

/-- Any subset admitting an `IndexCoding` into `ℕ` is countable as a set. -/
theorem countable_set_of_indexCoding_nat {α : Type w} {S : Set α}
    (cS : TauCeti.IndexCoding S ℕ) : S.Countable :=
  Set.countable_coe_iff.mp (countable_of_indexCoding_nat cS)

/-- Any type admitting an `IndexCoding` into `ℕ` has cardinality at most `ℵ₀`. -/
theorem card_le_aleph0_of_indexCoding_nat {ι : Type w} (c : TauCeti.IndexCoding ι ℕ) :
    #ι ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_of_indexCoding_nat c)

/-- Any countable type admits a canonical `IndexCoding` into `ℕ` via `Encodable.ofCountable`. -/
noncomputable def indexCodingOfCountable (ι : Type w) [Countable ι] :
    TauCeti.IndexCoding ι ℕ := by
  classical
  exact TauCeti.IndexCoding.ofEncodableWith (Encodable.ofCountable ι)

/-- Definitional characterization of `indexCodingOfCountable`. -/
theorem indexCodingOfCountable_def (ι : Type w) [Countable ι] :
    indexCodingOfCountable ι =
      TauCeti.IndexCoding.ofEncodableWith (Encodable.ofCountable ι) := by
  rfl

/-- Any countable set admits an `IndexCoding` into `ℕ`. -/
noncomputable def indexCodingSetOfCountable {α : Type w} {S : Set α}
    (hS : S.Countable) : TauCeti.IndexCoding S ℕ :=
  TauCeti.IndexCoding.ofEncodableWith hS.toEncodable

/-- Definitional characterization of `indexCodingSetOfCountable`. -/
theorem indexCodingSetOfCountable_def {α : Type w} {S : Set α} (hS : S.Countable) :
    indexCodingSetOfCountable hS = TauCeti.IndexCoding.ofEncodableWith hS.toEncodable := by
  rfl

/-- Transport an `IndexCoding` of `S` into `ℕ` along any function `f` to an `IndexCoding`
of the image `f '' S`. -/
noncomputable def indexCodingImage {α : Type w} {β : Type w'} {S : Set α}
    (cS : TauCeti.IndexCoding S ℕ) (f : α → β) :
    TauCeti.IndexCoding (f '' S : Set β) ℕ where
  encode y := cS.toEmbedding ⟨y.2.choose, y.2.choose_spec.1⟩
  decode n := (cS.decode n).map fun s => ⟨f s.1, Set.mem_image_of_mem f s.2⟩
  decode_encode y := by
    rw [TauCeti.IndexCoding.toEmbedding_apply, cS.decode_encode]
    simp only [Option.map_some, Option.some.injEq]
    exact Subtype.ext y.2.choose_spec.2

/-- Decoding step of `indexCodingImage`. -/
theorem indexCodingImage_decode {α : Type w} {β : Type w'} {S : Set α}
    (cS : TauCeti.IndexCoding S ℕ) (f : α → β) (n : ℕ) :
    (indexCodingImage cS f).decode n =
      (cS.decode n).map fun s => ⟨f s.1, Set.mem_image_of_mem f s.2⟩ := by
  rfl

/-- One subformula-descent step inside `L_{ω₁,ω}`, coded by a tag and branch index. -/
def fragmentComponentStep :
    (Σ n, L.BoundedFormulaω Empty n) → ℕ × ℕ → Option (Σ n, L.BoundedFormulaω Empty n)
  | ⟨n, .imp φ _⟩, (0, _) => some ⟨n, φ⟩
  | ⟨n, .imp _ ψ⟩, (1, _) => some ⟨n, ψ⟩
  | ⟨n, .all φ⟩, (2, _) => some ⟨n + 1, φ⟩
  | ⟨n, .iInf φs⟩, (3, k) => some ⟨n, φs k⟩
  | ⟨n, .iSup φs⟩, (4, k) => some ⟨n, φs k⟩
  | _, _ => none

@[simp, grind =]
theorem fragmentComponentStep_imp_left {n : ℕ} (φ ψ : L.BoundedFormulaω Empty n) (k : ℕ) :
    fragmentComponentStep (L := L) ⟨n, φ.imp ψ⟩ (0, k) = some ⟨n, φ⟩ := by
  rfl

@[simp, grind =]
theorem fragmentComponentStep_imp_right {n : ℕ} (φ ψ : L.BoundedFormulaω Empty n) (k : ℕ) :
    fragmentComponentStep (L := L) ⟨n, φ.imp ψ⟩ (1, k) = some ⟨n, ψ⟩ := by
  rfl

@[simp, grind =]
theorem fragmentComponentStep_all {n : ℕ} (φ : L.BoundedFormulaω Empty (n + 1)) (k : ℕ) :
    fragmentComponentStep (L := L) ⟨n, φ.all⟩ (2, k) = some ⟨n + 1, φ⟩ := by
  rfl

@[simp, grind =]
theorem fragmentComponentStep_iInf {n : ℕ} (φs : ℕ → L.BoundedFormulaω Empty n) (k : ℕ) :
    fragmentComponentStep (L := L) ⟨n, .iInf φs⟩ (3, k) = some ⟨n, φs k⟩ := by
  rfl

@[simp, grind =]
theorem fragmentComponentStep_iSup {n : ℕ} (φs : ℕ → L.BoundedFormulaω Empty n) (k : ℕ) :
    fragmentComponentStep (L := L) ⟨n, .iSup φs⟩ (4, k) = some ⟨n, φs k⟩ := by
  rfl

private theorem mem_fragment_of_componentStep {A : Fragment L}
    {p q : Σ n, L.BoundedFormulaω Empty n} {step : ℕ × ℕ}
    (hp : p ∈ A) (hstep : fragmentComponentStep p step = some q) : q ∈ A := by
  rcases p with ⟨n, φ⟩
  rcases step with ⟨t, k⟩
  match φ, t with
  | .imp φ₁ _, 0 =>
    simp only [fragmentComponentStep, Option.some.injEq] at hstep
    exact hstep ▸ A.imp_left_mem hp
  | .imp _ φ₂, 1 =>
    simp only [fragmentComponentStep, Option.some.injEq] at hstep
    exact hstep ▸ A.imp_right_mem hp
  | .all φ₁, 2 =>
    simp only [fragmentComponentStep, Option.some.injEq] at hstep
    exact hstep ▸ A.all_mem hp
  | .iInf φs, 3 =>
    simp only [fragmentComponentStep, Option.some.injEq] at hstep
    exact hstep ▸ A.iInf_mem hp k
  | .iSup φs, 4 =>
    simp only [fragmentComponentStep, Option.some.injEq] at hstep
    exact hstep ▸ A.iSup_mem hp k
  | .falsum, _ | .equal _ _, _ | .rel _ _, _
  | .imp _ _, _ + 2 | .all _, 0 | .all _, 1 | .all _, _ + 3
  | .iInf _, 0 | .iInf _, 1 | .iInf _, 2 | .iInf _, _ + 4
  | .iSup _, 0 | .iSup _, 1 | .iSup _, 2 | .iSup _, 3 | .iSup _, _ + 5 =>
    simp [fragmentComponentStep] at hstep

/-- Iterating `fragmentComponentStep` along any finite path stays inside any fragment `A`. -/
theorem mem_fragment_of_foldlM {A : Fragment L}
    {l : List (ℕ × ℕ)} {p q : Σ n, L.BoundedFormulaω Empty n}
    (hp : p ∈ A) (hl : l.foldlM (fragmentComponentStep (L := L)) p = some q) : q ∈ A := by
  induction l generalizing p with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hl
    exact hl ▸ hp
  | cons step rest ih =>
    simp only [List.foldlM_cons, bind] at hl
    cases h1 : fragmentComponentStep p step with
    | none => rw [h1] at hl; simp at hl
    | some mid =>
      rw [h1] at hl
      simp only [Option.bind_some] at hl
      exact ih (mem_fragment_of_componentStep hp h1) hl

private theorem exists_componentPath_of_mem_generated
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} {p : Σ n, L.BoundedFormulaω Empty n}
    (hp : p ∈ Fragment.generated S) :
    ∃ (s : S) (l : List (ℕ × ℕ)), l.foldlM (fragmentComponentStep (L := L)) s.1 = some p := by
  have hgen : Fragment.GeneratedFrom S p := (Fragment.mem_generated (S := S)).mp hp
  clear hp
  induction hgen with
  | base hs => exact ⟨⟨_, hs⟩, [], rfl⟩
  | imp_left _ ih =>
    obtain ⟨s, l, hl⟩ := ih
    exact ⟨s, l ++ [(0, 0)], by rw [List.foldlM_append, hl]; rfl⟩
  | imp_right _ ih =>
    obtain ⟨s, l, hl⟩ := ih
    exact ⟨s, l ++ [(1, 0)], by rw [List.foldlM_append, hl]; rfl⟩
  | all_body _ ih =>
    obtain ⟨s, l, hl⟩ := ih
    exact ⟨s, l ++ [(2, 0)], by rw [List.foldlM_append, hl]; rfl⟩
  | iInf_comp k _ ih =>
    obtain ⟨s, l, hl⟩ := ih
    exact ⟨s, l ++ [(3, k)], by rw [List.foldlM_append, hl]; rfl⟩
  | iSup_comp k _ ih =>
    obtain ⟨s, l, hl⟩ := ih
    exact ⟨s, l ++ [(4, k)], by rw [List.foldlM_append, hl]; rfl⟩

/-- Computable decoder for elements of `Fragment.generated S` from paired generator and
subformula-path codes. -/
def fragmentPathDecode {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) (code : ℕ) : Option (Fragment.generated S : Fragment L) :=
  let pair := Nat.unpair code
  match cS.decode pair.1, Encodable.decode (α := List (ℕ × ℕ)) pair.2 with
  | some s, some l =>
    match h : l.foldlM (fragmentComponentStep (L := L)) s.1 with
    | some q =>
      some ⟨q, mem_fragment_of_foldlM (Fragment.subset_generated S s.2) h⟩
    | none => none
  | _, _ => none

/-- Evaluating `fragmentPathDecode` on a paired code `(cS.toEmbedding s, Encodable.encode l)`
recovers the target formula whenever the path `l` descends from `s` to `q`. -/
theorem fragmentPathDecode_pair {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) (s : S) (l : List (ℕ × ℕ))
    {q : Σ n, L.BoundedFormulaω Empty n}
    (hq : l.foldlM (fragmentComponentStep (L := L)) s.1 = some q) :
    fragmentPathDecode cS (Nat.pair (cS.toEmbedding s) (Encodable.encode l)) =
      some ⟨q, mem_fragment_of_foldlM (Fragment.subset_generated S s.2) hq⟩ := by
  simp only [fragmentPathDecode, Nat.unpair_pair, TauCeti.IndexCoding.toEmbedding_apply,
    cS.decode_encode, Encodable.encodek]
  split
  · rename_i q' hq'; rw [hq] at hq'; cases hq'; rfl
  · rename_i hnone; rw [hq] at hnone; cases hnone

/-- Explicit tree-path `IndexCoding` of `Fragment.generated S` into `ℕ`, constructed from
`cS.toEmbedding` and `List (ℕ × ℕ)`. -/
noncomputable def indexCodingGeneratedFragment {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding (Fragment.generated S : Fragment L) ℕ where
  encode p :=
    let hex := exists_componentPath_of_mem_generated p.2
    Nat.pair (cS.toEmbedding hex.choose) (Encodable.encode hex.choose_spec.choose)
  decode := fragmentPathDecode cS
  decode_encode p := by
    dsimp only
    exact fragmentPathDecode_pair cS _ _
      (exists_componentPath_of_mem_generated p.2).choose_spec.choose_spec

/-- The decoder of `indexCodingGeneratedFragment cS` is `fragmentPathDecode cS`. -/
theorem indexCodingGeneratedFragment_decode {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) (code : ℕ) :
    (indexCodingGeneratedFragment cS).decode code = fragmentPathDecode cS code := by
  rfl

/-- `indexCodingGeneratedFragment` induces an injective embedding into `ℕ`. -/
theorem indexCodingGeneratedFragment_toEmbedding_injective
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    Function.Injective (indexCodingGeneratedFragment cS).toEmbedding :=
  (indexCodingGeneratedFragment cS).toEmbedding.injective

/-- **Countable fragment cardinality bound via `IndexCoding`.** Over any language `L` (of
arbitrary cardinality), if a generator set `S` admits an `IndexCoding S ℕ`, then
`Fragment.generated S` is countable and has cardinality at most `ℵ₀`. -/
theorem indexCoding_countableFragment_card_bound
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    ((Fragment.generated S : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable ∧
      #(Fragment.generated S : Fragment L) ≤ ℵ₀ := by
  have hcod := indexCodingGeneratedFragment cS
  exact ⟨Set.countable_coe_iff.mp (countable_of_indexCoding_nat hcod),
    card_le_aleph0_of_indexCoding_nat hcod⟩

/-- Explicit `IndexCoding` of `Fragment.ofSentence φ` into `ℕ`. -/
noncomputable def indexCodingOfSentence (φ : L.Sentenceω) :
    TauCeti.IndexCoding (Fragment.ofSentence φ : Fragment L) ℕ :=
  indexCodingSetOfCountable (Fragment.ofSentence_countable φ)

/-- Explicit `IndexCoding` of `Fragment.ofTheory T` into `ℕ` from `cT : IndexCoding T ℕ`. -/
noncomputable def indexCodingOfTheory {T : Set L.Sentenceω}
    (cT : TauCeti.IndexCoding T ℕ) :
    TauCeti.IndexCoding (Fragment.ofTheory T : Fragment L) ℕ :=
  indexCodingSetOfCountable (Fragment.ofTheory_countable (countable_set_of_indexCoding_nat cT))

/-- Explicit `IndexCoding` of the `n`-ary slice `A.slice n` of an index-coded fragment `A`. -/
def indexCodingFragmentSlice {A : Fragment L} (cA : TauCeti.IndexCoding A ℕ) (n : ℕ) :
    TauCeti.IndexCoding (A.slice n) ℕ where
  encode p := cA.encode ⟨⟨n, p.1⟩, (Fragment.mem_slice (A := A)).mp p.2⟩
  decode k :=
    match cA.decode k with
    | some ⟨⟨m, φ⟩, hφ⟩ =>
      if h : m = n then
        some ⟨h ▸ φ, by subst h; exact (Fragment.mem_slice (A := A)).mpr hφ⟩
      else none
    | none => none
  decode_encode p := by
    simp [cA.decode_encode]

/-- `IndexCoding` for the negation closure `Fragment.negationClosure S` from `cS`. -/
noncomputable def indexCodingNegationClosure {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding (Fragment.negationClosure S : Fragment L) ℕ :=
  indexCodingSetOfCountable
    (Fragment.negationClosure_countable (countable_set_of_indexCoding_nat cS))

/-- Countability and `≤ ℵ₀` cardinality bound for `Fragment.negationClosure S` over any `L`. -/
theorem indexCoding_negationClosure_card_bound
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    ((Fragment.negationClosure S : Fragment L) :
        Set (Σ n, L.BoundedFormulaω Empty n)).Countable ∧
      #(Fragment.negationClosure S : Fragment L) ≤ ℵ₀ := by
  have hcod := indexCodingNegationClosure cS
  exact ⟨Set.countable_coe_iff.mp (countable_of_indexCoding_nat hcod),
    card_le_aleph0_of_indexCoding_nat hcod⟩

/-- `IndexCoding` for the formation closure `Fragment.formationClosure S` from codings of
`L.Functions`, `L.Relations`, and `S`. -/
noncomputable def indexCodingFormationClosure
    (cF : TauCeti.IndexCoding (Σ l, L.Functions l) ℕ)
    (cR : TauCeti.IndexCoding (Σ l, L.Relations l) ℕ)
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding (Fragment.formationClosure S : Fragment L) ℕ := by
  have _ : Countable (Σ l, L.Functions l) := countable_of_indexCoding_nat cF
  have _ : Countable (Σ l, L.Relations l) := countable_of_indexCoding_nat cR
  exact indexCodingSetOfCountable
    (Fragment.formationClosure_countable (countable_set_of_indexCoding_nat cS))

/-- Exact `ℵ₀` cardinality bound for `Fragment.formationClosure S` given `IndexCoding`s of
`L.Functions`, `L.Relations`, and `S`. -/
theorem indexCoding_formationClosure_card_bound
    (cF : TauCeti.IndexCoding (Σ l, L.Functions l) ℕ)
    (cR : TauCeti.IndexCoding (Σ l, L.Relations l) ℕ)
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) :
    ((Fragment.formationClosure S : Fragment L) :
        Set (Σ n, L.BoundedFormulaω Empty n)).Countable ∧
      #(Fragment.formationClosure S : Fragment L) = ℵ₀ := by
  have hcod := indexCodingFormationClosure cF cR cS
  exact ⟨Set.countable_coe_iff.mp (countable_of_indexCoding_nat hcod),
    le_antisymm (card_le_aleph0_of_indexCoding_nat hcod)
      (Fragment.formationClosed_formationClosure S).aleph0_le_mk⟩

/-- Countability and exact cardinality `ℵ₀` of `Fragment.formationClosure ∅` (the first-order
fragment) given `IndexCoding`s of `L.Functions` and `L.Relations`. -/
theorem indexCoding_formationClosure_empty_card_bound
    (cF : TauCeti.IndexCoding (Σ l, L.Functions l) ℕ)
    (cR : TauCeti.IndexCoding (Σ l, L.Relations l) ℕ) :
    ((Fragment.formationClosure (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L) :
        Set (Σ n, L.BoundedFormulaω Empty n)).Countable ∧
      #(Fragment.formationClosure (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L) =
        ℵ₀ := by
  have _ : Countable (Σ l, L.Functions l) := countable_of_indexCoding_nat cF
  have _ : Countable (Σ l, L.Relations l) := countable_of_indexCoding_nat cR
  rw [Fragment.formationClosure_empty]
  have hfc := Fragment.firstOrder_countable (L := L)
  exact ⟨hfc, le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hfc.to_subtype)
    (Fragment.formationClosed_firstOrder (L := L)).aleph0_le_mk⟩

end CountableFragmentCoding

/-! ### Section 2: Explicit Gödel encodings of relationalized syntax and Morley presentations -/

section RelationalizedSyntaxCoding

variable {L : Language.{u, v}}
variable (cF : TauCeti.IndexCoding (Σ l, L.Functions l) ℕ)
variable (cR : TauCeti.IndexCoding (Σ l, L.Relations l) ℕ)

/-- Explicit parity-interleaved encoder for `Σ l, L.GraphRelation l`: base relations occupy even
codes, graph relations occupy odd codes. -/
def graphRelationEncode : (Σ l, L.GraphRelation l) → ℕ
  | ⟨l, .base R⟩ => 2 * cR.encode ⟨l, R⟩
  | ⟨_ + 1, .graph f⟩ => 2 * cF.encode ⟨_, f⟩ + 1

/-- Explicit decoder inverse to `graphRelationEncode`. -/
def graphRelationDecode (n : ℕ) : Option (Σ l, L.GraphRelation l) :=
  if n % 2 = 0 then
    (cR.decode (n / 2)).map fun p => ⟨p.1, .base p.2⟩
  else
    (cF.decode (n / 2)).map fun p => ⟨p.1 + 1, .graph p.2⟩

@[simp, grind =]
theorem graphRelationEncode_base {l : ℕ} (R : L.Relations l) :
    graphRelationEncode cF cR ⟨l, .base R⟩ = 2 * cR.encode ⟨l, R⟩ := by rfl

@[simp, grind =]
theorem graphRelationEncode_graph {l : ℕ} (f : L.Functions l) :
    graphRelationEncode cF cR ⟨l + 1, .graph f⟩ = 2 * cF.encode ⟨l, f⟩ + 1 := by rfl

@[simp, grind =]
theorem graphRelationDecode_even (k : ℕ) :
    graphRelationDecode cF cR (2 * k) =
      (cR.decode k).map fun p => ⟨p.1, .base p.2⟩ := by
  simp only [graphRelationDecode, Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_right k (by omega : 0 < 2)]

@[simp, grind =]
theorem graphRelationDecode_odd (k : ℕ) :
    graphRelationDecode cF cR (2 * k + 1) =
      (cF.decode k).map fun p => ⟨p.1 + 1, .graph p.2⟩ := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [graphRelationDecode, hmod, ↓reduceIte, hdiv]

@[simp, grind =]
theorem graphRelationDecode_encode (p : Σ l, L.GraphRelation l) :
    graphRelationDecode cF cR (graphRelationEncode cF cR p) = some p := by
  rcases p with ⟨l, r⟩
  cases r with
  | base R => rw [graphRelationEncode_base, graphRelationDecode_even, cR.decode_encode]; rfl
  | graph f => rw [graphRelationEncode_graph, graphRelationDecode_odd, cF.decode_encode]; rfl

/-- Explicit computable `IndexCoding (Σ l, L.GraphRelation l) ℕ` built from codings of
`L.Functions` and `L.Relations`. -/
def graphRelationIndexCoding : TauCeti.IndexCoding (Σ l, L.GraphRelation l) ℕ where
  encode := graphRelationEncode cF cR
  decode := graphRelationDecode cF cR
  decode_encode := graphRelationDecode_encode cF cR

/-- Base relation encoding formula for `graphRelationIndexCoding`. -/
theorem graphRelationIndexCoding_encode_base {l : ℕ} (R : L.Relations l) :
    (graphRelationIndexCoding cF cR).encode ⟨l, .base R⟩ = 2 * cR.encode ⟨l, R⟩ := by rfl

/-- Graph relation encoding formula for `graphRelationIndexCoding`. -/
theorem graphRelationIndexCoding_encode_graph {l : ℕ} (f : L.Functions l) :
    (graphRelationIndexCoding cF cR).encode ⟨l + 1, .graph f⟩ = 2 * cF.encode ⟨l, f⟩ + 1 := by
  rfl

/-- Left-inverse decoding identity for `graphRelationIndexCoding`. -/
theorem graphRelationIndexCoding_decode_encode (p : Σ l, L.GraphRelation l) :
    (graphRelationIndexCoding cF cR).decode ((graphRelationIndexCoding cF cR).encode p) =
      some p :=
  graphRelationDecode_encode cF cR p

/-- Base and graph relation symbols always receive distinct codes under
`graphRelationIndexCoding`. -/
theorem graphRelationIndexCoding_base_ne_graph {l₁ l₂ : ℕ}
    (R : L.Relations l₁) (f : L.Functions l₂) :
    (graphRelationIndexCoding cF cR).toEmbedding ⟨l₁, .base R⟩ ≠
      (graphRelationIndexCoding cF cR).toEmbedding ⟨l₂ + 1, .graph f⟩ := by
  simp only [TauCeti.IndexCoding.toEmbedding_apply, graphRelationIndexCoding_encode_base,
    graphRelationIndexCoding_encode_graph]
  omega

/-- Injectivity of the embedding induced by `graphRelationIndexCoding`. -/
theorem graphRelationIndexCoding_toEmbedding_injective :
    Function.Injective (graphRelationIndexCoding cF cR).toEmbedding :=
  (graphRelationIndexCoding cF cR).toEmbedding.injective

/-- Explicit encoder for terms of `L.graphLanguage` in `n` bound variables. -/
def graphTermEncode (L : Language.{u, v}) (n : ℕ) :
    L.graphLanguage.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => i.val
  | .func f _ => PEmpty.elim f

/-- Explicit decoder inverse to `graphTermEncode`. -/
def graphTermDecode (L : Language.{u, v}) (n : ℕ) (k : ℕ) :
    Option (L.graphLanguage.Term (Empty ⊕ Fin n)) :=
  if h : k < n then some (.var (.inr ⟨k, h⟩)) else none

@[simp, grind =]
theorem graphTermEncode_var (L : Language.{u, v}) {n : ℕ} (i : Fin n) :
    graphTermEncode L n (.var (.inr i)) = i.val := by rfl

@[simp, grind =]
theorem graphTermDecode_of_lt (L : Language.{u, v}) {n k : ℕ} (hk : k < n) :
    graphTermDecode L n k = some (.var (.inr ⟨k, hk⟩)) := by
  simp [graphTermDecode, hk]

@[simp, grind =]
theorem graphTermDecode_of_ge (L : Language.{u, v}) {n k : ℕ} (hk : n ≤ k) :
    graphTermDecode L n k = none := by
  have hnot : ¬ k < n := by omega
  simp [graphTermDecode, hnot]

@[simp, grind =]
theorem graphTermDecode_encode (L : Language.{u, v}) {n : ℕ}
    (t : L.graphLanguage.Term (Empty ⊕ Fin n)) :
    graphTermDecode L n (graphTermEncode L n t) = some t := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => rw [graphTermEncode_var, graphTermDecode_of_lt L i.isLt]
  | func f _ => exact PEmpty.elim f

/-- Explicit computable `IndexCoding` of `L.graphLanguage.Term (Empty ⊕ Fin n)` into `ℕ`. -/
def graphTermIndexCoding (L : Language.{u, v}) (n : ℕ) :
    TauCeti.IndexCoding (L.graphLanguage.Term (Empty ⊕ Fin n)) ℕ where
  encode := graphTermEncode L n
  decode := graphTermDecode L n
  decode_encode := graphTermDecode_encode L

/-- Encoding a bound variable under `graphTermIndexCoding` returns its finite index. -/
theorem graphTermIndexCoding_encode_var (L : Language.{u, v}) {n : ℕ} (i : Fin n) :
    (graphTermIndexCoding L n).encode (.var (.inr i)) = i.val := by rfl

/-- Decoding an index `k < n` under `graphTermIndexCoding` recovers bound variable `k`. -/
theorem graphTermIndexCoding_decode_of_lt (L : Language.{u, v}) {n k : ℕ} (hk : k < n) :
    (graphTermIndexCoding L n).decode k = some (.var (.inr ⟨k, hk⟩)) :=
  graphTermDecode_of_lt L hk

/-- Injectivity of the embedding induced by `graphTermIndexCoding`. -/
theorem graphTermIndexCoding_toEmbedding_injective (L : Language.{u, v}) (n : ℕ) :
    Function.Injective (graphTermIndexCoding L n).toEmbedding :=
  (graphTermIndexCoding L n).toEmbedding.injective

/-- Explicit `IndexCoding` of `Σ n, L.graphLanguage.Term (Empty ⊕ Fin n)` via Cantor pairing. -/
def graphSigmaTermIndexCoding (L : Language.{u, v}) :
    TauCeti.IndexCoding (Σ n, L.graphLanguage.Term (Empty ⊕ Fin n)) ℕ where
  encode p := Nat.pair p.1 (graphTermEncode L p.1 p.2)
  decode code :=
    let pair := Nat.unpair code
    (graphTermDecode L pair.1 pair.2).map fun t => ⟨pair.1, t⟩
  decode_encode p := by
    rcases p with ⟨n, t⟩
    dsimp only
    rw [Nat.unpair_pair, graphTermDecode_encode]
    rfl

private def decodeTermTuple (L : Language.{u, v}) (n l : ℕ) (xs : List ℕ) :
    Option (Fin l → L.graphLanguage.Term (Empty ⊕ Fin n)) :=
  if hlen : xs.length = l then
    let rec go : ∀ (k : ℕ) (hk : k ≤ l),
        Option (Fin k → L.graphLanguage.Term (Empty ⊕ Fin n))
      | 0, _ => some Fin.elim0
      | k + 1, hk =>
        match go k (by omega), graphTermDecode L n (xs[k]'(by omega)) with
        | some f, some t => some (Fin.snoc f t)
        | _, _ => none
    go l le_rfl
  else none

private theorem decodeTermTuple_ofFn (L : Language.{u, v}) (n l : ℕ)
    (ts : Fin l → L.graphLanguage.Term (Empty ⊕ Fin n)) :
    decodeTermTuple L n l (List.ofFn fun i : Fin l => graphTermEncode L n (ts i)) =
      some ts := by
  unfold decodeTermTuple
  have hlen : (List.ofFn fun i : Fin l => graphTermEncode L n (ts i)).length = l :=
    List.length_ofFn
  simp only [hlen, ↓reduceDIte]
  suffices ∀ (k : ℕ) (hk : k ≤ l),
      decodeTermTuple.go L n l (List.ofFn fun i : Fin l => graphTermEncode L n (ts i)) hlen k hk =
        some (fun i : Fin k => ts ⟨i.val, by omega⟩) by
    simpa using this l le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [decodeTermTuple.go, Option.some.injEq]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [decodeTermTuple.go]
    rw [ih (by omega)]
    have hget : (List.ofFn fun i : Fin l => graphTermEncode L n (ts i))[k]'(by omega) =
        graphTermEncode L n (ts ⟨k, hk⟩) := by
      simp [List.getElem_ofFn]
    rw [hget, graphTermDecode_encode]
    simp only [Option.some.injEq]
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i

/-- Structural tree/pair Gödel encoder for finitary bounded formulas of `L.graphLanguage`:
tags `0..4` mod `5` separate `falsum`, `equal`, `rel`, `imp`, and `all`. -/
def graphBoundedFormulaCode : ∀ {n : ℕ}, L.graphLanguage.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | n, .equal t₁ t₂ =>
    5 * Nat.pair (graphTermEncode L n t₁) (graphTermEncode L n t₂) + 1
  | n, .rel (l := l) R ts =>
    let rCode := graphRelationEncode cF cR ⟨l, R⟩
    let argsCode := Encodable.encode (List.ofFn fun i : Fin l => graphTermEncode L n (ts i))
    5 * Nat.pair rCode argsCode + 2
  | _, .imp φ ψ =>
    5 * Nat.pair (graphBoundedFormulaCode φ) (graphBoundedFormulaCode ψ) + 3
  | _, .all φ =>
    5 * graphBoundedFormulaCode φ + 4

@[simp, grind =]
theorem graphBoundedFormulaCode_falsum (n : ℕ) :
    graphBoundedFormulaCode cF cR (.falsum : L.graphLanguage.BoundedFormula Empty n) = 0 := by
  rfl

@[simp, grind =]
theorem graphBoundedFormulaCode_equal {n : ℕ}
    (t₁ t₂ : L.graphLanguage.Term (Empty ⊕ Fin n)) :
    graphBoundedFormulaCode cF cR (.equal t₁ t₂) =
      5 * Nat.pair (graphTermEncode L n t₁) (graphTermEncode L n t₂) + 1 := by rfl

@[simp, grind =]
theorem graphBoundedFormulaCode_rel {n l : ℕ} (R : L.graphLanguage.Relations l)
    (ts : Fin l → L.graphLanguage.Term (Empty ⊕ Fin n)) :
    graphBoundedFormulaCode cF cR (.rel R ts) =
      5 * Nat.pair (graphRelationEncode cF cR ⟨l, R⟩)
        (Encodable.encode (List.ofFn fun i : Fin l => graphTermEncode L n (ts i))) + 2 := by
  rfl

@[simp, grind =]
theorem graphBoundedFormulaCode_imp {n : ℕ}
    (φ ψ : L.graphLanguage.BoundedFormula Empty n) :
    graphBoundedFormulaCode cF cR (φ.imp ψ) =
      5 * Nat.pair (graphBoundedFormulaCode cF cR φ) (graphBoundedFormulaCode cF cR ψ) + 3 := by
  rfl

@[simp, grind =]
theorem graphBoundedFormulaCode_all {n : ℕ}
    (φ : L.graphLanguage.BoundedFormula Empty (n + 1)) :
    graphBoundedFormulaCode cF cR φ.all = 5 * graphBoundedFormulaCode cF cR φ + 4 := by rfl

/-- Well-founded structural decoder inverse to `graphBoundedFormulaCode`. -/
def graphBoundedFormulaDecode :
    (n : ℕ) → (code : ℕ) → Option (L.graphLanguage.BoundedFormula Empty n)
  | n, code =>
    if code = 0 then
      some .falsum
    else if code % 5 = 1 then
      let p := Nat.unpair (code / 5)
      match graphTermDecode L n p.1, graphTermDecode L n p.2 with
      | some t₁, some t₂ => some (.equal t₁ t₂)
      | _, _ => none
    else if code % 5 = 2 then
      let p := Nat.unpair (code / 5)
      match graphRelationDecode cF cR p.1, Encodable.decode (α := List ℕ) p.2 with
      | some ⟨l, R⟩, some xs => (decodeTermTuple L n l xs).map fun ts => .rel R ts
      | _, _ => none
    else if h3 : code % 5 = 3 then
      have hleft : (Nat.unpair (code / 5)).1 < code := by
        have := Nat.unpair_left_le (code / 5); omega
      have hright : (Nat.unpair (code / 5)).2 < code := by
        have := Nat.unpair_right_le (code / 5); omega
      match graphBoundedFormulaDecode n (Nat.unpair (code / 5)).1,
          graphBoundedFormulaDecode n (Nat.unpair (code / 5)).2 with
      | some φ, some ψ => some (φ.imp ψ)
      | _, _ => none
    else if h4 : code % 5 = 4 then
      have hq : code / 5 < code := by omega
      (graphBoundedFormulaDecode (n + 1) (code / 5)).map BoundedFormula.all
    else
      none
termination_by _ code => code

/-- Left-inverse property of `graphBoundedFormulaDecode` on `graphBoundedFormulaCode`. -/
@[simp, grind =]
theorem graphBoundedFormulaDecode_encode {n : ℕ}
    (φ : L.graphLanguage.BoundedFormula Empty n) :
    graphBoundedFormulaDecode cF cR n (graphBoundedFormulaCode cF cR φ) = some φ := by
  induction φ with
  | falsum =>
    rw [graphBoundedFormulaCode_falsum, graphBoundedFormulaDecode]
    simp
  | equal t₁ t₂ =>
    rw [graphBoundedFormulaCode_equal, graphBoundedFormulaDecode]
    set k := Nat.pair (graphTermEncode L _ t₁) (graphTermEncode L _ t₂)
    have hne : 5 * k + 1 ≠ 0 := by omega
    have hmod : (5 * k + 1) % 5 = 1 := by omega
    have hdiv : (5 * k + 1) / 5 = k := by omega
    simp only [hne, hmod, hdiv, ↓reduceIte, k, Nat.unpair_pair, graphTermDecode_encode]
  | rel R ts =>
    rw [graphBoundedFormulaCode_rel, graphBoundedFormulaDecode]
    set a := graphRelationEncode cF cR ⟨_, R⟩
    set b := Encodable.encode (List.ofFn fun i => graphTermEncode L _ (ts i))
    have hne : 5 * Nat.pair a b + 2 ≠ 0 := by omega
    have hmod : (5 * Nat.pair a b + 2) % 5 = 2 := by omega
    have hdiv : (5 * Nat.pair a b + 2) / 5 = Nat.pair a b := by omega
    simp only [hne, hmod, hdiv, Nat.reduceEqDiff, ↓reduceIte, Nat.unpair_pair, a, b,
      graphRelationDecode_encode, Encodable.encodek, decodeTermTuple_ofFn, Option.map_some]
  | imp φ ψ ihφ ihψ =>
    rw [graphBoundedFormulaCode_imp, graphBoundedFormulaDecode]
    set a := graphBoundedFormulaCode cF cR φ
    set b := graphBoundedFormulaCode cF cR ψ
    have hne : 5 * Nat.pair a b + 3 ≠ 0 := by omega
    have hmod : (5 * Nat.pair a b + 3) % 5 = 3 := by omega
    have hdiv : (5 * Nat.pair a b + 3) / 5 = Nat.pair a b := by omega
    simp only [hne, hmod, hdiv, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, Nat.unpair_pair,
      a, b, ihφ, ihψ]
  | all φ ihφ =>
    rw [graphBoundedFormulaCode_all, graphBoundedFormulaDecode]
    set a := graphBoundedFormulaCode cF cR φ
    have hne : 5 * a + 4 ≠ 0 := by omega
    have hmod : (5 * a + 4) % 5 = 4 := by omega
    have hdiv : (5 * a + 4) / 5 = a := by omega
    simp only [hne, hmod, hdiv, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, a, ihφ,
      Option.map_some]

/-- Explicit structural tree/pair Gödel `IndexCoding` of all finitary bounded formulas of
`L.graphLanguage` into `ℕ`, built from `cF` and `cR`. -/
def graphFinitaryFormulaIndexCoding :
    TauCeti.IndexCoding (Σ n, L.graphLanguage.BoundedFormula Empty n) ℕ where
  encode p := Nat.pair p.1 (graphBoundedFormulaCode cF cR p.2)
  decode code :=
    let p := Nat.unpair code
    (graphBoundedFormulaDecode cF cR p.1 p.2).map fun φ => ⟨p.1, φ⟩
  decode_encode p := by
    rcases p with ⟨n, φ⟩
    dsimp only
    rw [Nat.unpair_pair, graphBoundedFormulaDecode_encode]
    rfl

/-- Encoding formula for `graphFinitaryFormulaIndexCoding`. -/
theorem graphFinitaryFormulaIndexCoding_encode {n : ℕ}
    (φ : L.graphLanguage.BoundedFormula Empty n) :
    (graphFinitaryFormulaIndexCoding cF cR).encode ⟨n, φ⟩ =
      Nat.pair n (graphBoundedFormulaCode cF cR φ) := by rfl

/-- Left-inverse decoding identity for `graphFinitaryFormulaIndexCoding`. -/
theorem graphFinitaryFormulaIndexCoding_decode_encode
    (p : Σ n, L.graphLanguage.BoundedFormula Empty n) :
    (graphFinitaryFormulaIndexCoding cF cR).decode
        ((graphFinitaryFormulaIndexCoding cF cR).encode p) = some p :=
  (graphFinitaryFormulaIndexCoding cF cR).decode_encode p

/-- Injectivity of the embedding induced by `graphFinitaryFormulaIndexCoding`. -/
theorem graphFinitaryFormulaIndexCoding_toEmbedding_injective :
    Function.Injective (graphFinitaryFormulaIndexCoding cF cR).toEmbedding :=
  (graphFinitaryFormulaIndexCoding cF cR).toEmbedding.injective

/-- Compatibility between our explicit Gödel coding and Mathlib's list-based formula encoding
on `L.graphLanguage`. -/
theorem graphFinitaryFormula_card_le_aleph0
    (cF : TauCeti.IndexCoding (Σ l, L.Functions l) ℕ)
    (cR : TauCeti.IndexCoding (Σ l, L.Relations l) ℕ) :
    #(Σ n, L.graphLanguage.BoundedFormula Empty n) ≤ ℵ₀ ∧
      Function.Injective
        (fun p : Σ n, L.graphLanguage.BoundedFormula Empty n => p.2.listEncode) :=
  ⟨card_le_aleph0_of_indexCoding_nat (graphFinitaryFormulaIndexCoding cF cR),
    BoundedFormula.listEncode_sigma_injective⟩

/-- Compatibility between `graphTermIndexCoding` and Mathlib's `Term.listEncode`. -/
theorem graphTerm_card_le_aleph0 (L : Language.{u, v}) (n : ℕ) :
    #(L.graphLanguage.Term (Empty ⊕ Fin n)) ≤ ℵ₀ ∧
      Function.Injective
        (Term.listEncode : L.graphLanguage.Term (Empty ⊕ Fin n) → _) :=
  ⟨card_le_aleph0_of_indexCoding_nat (graphTermIndexCoding L n),
    Term.listEncode_injective⟩

/-- Explicit `IndexCoding` of the relationalized generated fragment
`Fragment.generated ((fun p => ⟨p.1, p.2.relationalize⟩) '' S)` into `ℕ`. -/
noncomputable def relationalizedFragmentIndexCoding
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding
      (Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage) ℕ :=
  indexCodingGeneratedFragment
    (indexCodingImage cS fun p =>
      (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n))

/-- Definitional unfolding of `relationalizedFragmentIndexCoding`. -/
theorem relationalizedFragmentIndexCoding_def
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    relationalizedFragmentIndexCoding cS =
      indexCodingGeneratedFragment
        (indexCodingImage cS fun p =>
          (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) := by
  rfl

/-- Injectivity of the embedding induced by `relationalizedFragmentIndexCoding`. -/
theorem relationalizedFragmentIndexCoding_toEmbedding_injective
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    Function.Injective (relationalizedFragmentIndexCoding cS).toEmbedding :=
  (relationalizedFragmentIndexCoding cS).toEmbedding.injective

/-- Countability and `≤ ℵ₀` cardinality bound for the relationalized generated fragment. -/
theorem relationalizedFragmentIndexCoding_card_le_aleph0
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    ((Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage) :
        Set (Σ n, L.graphLanguage.BoundedFormulaω Empty n)).Countable ∧
      #(Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage) ≤ ℵ₀ :=
  indexCoding_countableFragment_card_bound
    (indexCodingImage cS fun p =>
      (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n))

/-- Every formula in the relationalized generated fragment mentions no function symbols. -/
theorem relationalizedFragment_functionsIn_empty
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.graphLanguage.BoundedFormulaω Empty n}
    (hp : p ∈ Fragment.generated ((fun q : Σ n, L.BoundedFormulaω Empty n =>
      (⟨q.1, q.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S)) :
    p.2.functionsIn = ∅ := by
  have hgen := (Fragment.mem_generated).mp hp
  clear hp
  induction hgen with
  | base h =>
    rcases h with ⟨⟨n, φ⟩, _, rfl⟩
    exact BoundedFormulaInf.functionsIn_relationalize φ
  | imp_left _ ih =>
    rw [BoundedFormulaInf.functionsIn_imp] at ih
    exact Set.eq_empty_of_subset Set.subset_union_left ih
  | imp_right _ ih =>
    rw [BoundedFormulaInf.functionsIn_imp] at ih
    exact Set.eq_empty_of_subset Set.subset_union_right ih
  | all_body _ ih =>
    rw [BoundedFormulaInf.functionsIn_all] at ih
    exact ih
  | @iInf_comp _ φs k _ ih =>
    rw [BoundedFormulaInf.functionsIn_iInf] at ih
    exact Set.eq_empty_of_subset (Set.subset_iUnion (fun i => (φs i).functionsIn) k) ih
  | @iSup_comp _ φs k _ ih =>
    rw [BoundedFormulaInf.functionsIn_iSup] at ih
    exact Set.eq_empty_of_subset (Set.subset_iUnion (fun i => (φs i).functionsIn) k) ih

/-- `IndexCoding` of `morleyTheory A` for any index-coded fragment `A`. -/
noncomputable def morleyTheoryIndexCoding {A : Fragment L}
    (cA : TauCeti.IndexCoding A ℕ) : TauCeti.IndexCoding (morleyTheory A) ℕ :=
  indexCodingSetOfCountable
    (countable_morleyTheory A (Set.countable_coe_iff.mp (countable_of_indexCoding_nat cA)))

/-- `IndexCoding` of `morleyTypes A` for any index-coded fragment `A`. -/
noncomputable def morleyTypesIndexCoding {A : Fragment L}
    (cA : TauCeti.IndexCoding A ℕ) : TauCeti.IndexCoding (morleyTypes A) ℕ :=
  indexCodingSetOfCountable
    (countable_morleyTypes A (Set.countable_coe_iff.mp (countable_of_indexCoding_nat cA)))

/-- Each individual omitted partial type in `morleyTypes A` admits an `IndexCoding` into `ℕ`. -/
noncomputable def morleyTypesMemberIndexCoding {A : Fragment L}
    {p : Σ n, Set ((morleyize L A).BoundedFormula Empty n)}
    (hp : p ∈ morleyTypes A) : TauCeti.IndexCoding p.2 ℕ :=
  indexCodingSetOfCountable (countable_of_mem_morleyTypes A hp)

/-- Cardinality bounds `≤ ℵ₀` for `morleyTheory A` and `morleyTypes A`. -/
theorem morleyPresentation_card_le_aleph0 {A : Fragment L}
    (cA : TauCeti.IndexCoding A ℕ) :
    #(morleyTheory A) ≤ ℵ₀ ∧ #(morleyTypes A) ≤ ℵ₀ :=
  ⟨card_le_aleph0_of_indexCoding_nat (morleyTheoryIndexCoding cA),
    card_le_aleph0_of_indexCoding_nat (morleyTypesIndexCoding cA)⟩

/-- `IndexCoding` of `morleyTheory` for a countable relationalized fragment. -/
noncomputable def morleyTheoryRelationalizedFragmentIndexCoding
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding
      (morleyTheory (Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage)) ℕ :=
  morleyTheoryIndexCoding (relationalizedFragmentIndexCoding cS)

/-- `IndexCoding` of `morleyTypes` for a countable relationalized fragment. -/
noncomputable def morleyTypesRelationalizedFragmentIndexCoding
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    TauCeti.IndexCoding
      (morleyTypes (Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage)) ℕ :=
  morleyTypesIndexCoding (relationalizedFragmentIndexCoding cS)

/-- Cardinality bounds `≤ ℵ₀` for the Morley presentation of a countable relationalized
fragment. -/
theorem morleyPresentation_relationalizedFragment_card_le_aleph0
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ) :
    #(morleyTheory (Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage)) ≤ ℵ₀ ∧
      #(morleyTypes (Fragment.generated ((fun p : Σ n, L.BoundedFormulaω Empty n =>
        (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) :
        Fragment L.graphLanguage)) ≤ ℵ₀ :=
  morleyPresentation_card_le_aleph0 (relationalizedFragmentIndexCoding cS)

end RelationalizedSyntaxCoding

/-! ### Section 3: Downward Löwenheim–Skolem reductions for countable `L_{ω₁,ω}`-fragments -/

section DownwardLS

variable {L : Language.{u, v}}

/-- The set of all function symbols occurring in a set `S` of `L_{ω₁,ω}`-formulas. -/
def functionsOfSet (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.Functions n) :=
  ⋃ p ∈ S, p.2.functionsIn

/-- Definitional unfolding of `functionsOfSet`. -/
theorem functionsOfSet_def (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    functionsOfSet S = ⋃ p ∈ S, p.2.functionsIn := by rfl

@[simp, grind =]
theorem mem_functionsOfSet {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {f : Σ n, L.Functions n} :
    f ∈ functionsOfSet S ↔ ∃ p ∈ S, f ∈ p.2.functionsIn := by
  simp [functionsOfSet]

/-- Any index-coded set `S` of `L_{ω₁,ω}`-formulas mentions only countably many function
symbols, even when `L` itself is uncountable. -/
theorem functionsOfSet_countable {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) : (functionsOfSet S).Countable := by
  rw [functionsOfSet_def]
  exact (countable_set_of_indexCoding_nat cS).biUnion fun p _ =>
    BoundedFormulaInf.functionsIn_countable p.2

/-- Any index-coded set `S` of `L_{ω₁,ω}`-formulas mentions only countably many relation
symbols, even when `L` itself is uncountable. -/
theorem relationsInSet_countable {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (cS : TauCeti.IndexCoding S ℕ) : (⋃ p ∈ S, p.2.relationsIn).Countable :=
  (countable_set_of_indexCoding_nat cS).biUnion fun p _ =>
    BoundedFormulaInf.relationsIn_countable p.2

/-- Witness-hull countability and `IndexCoding` construction from codings of `L.Functions`,
`A`, and `X ⊆ M`. -/
theorem indexCoding_witnessHull_of_indexCoding {M : Type w} [L.Structure M]
    (cF : TauCeti.IndexCoding (Σ n, L.Functions n) ℕ)
    {A : Fragment L} (cA : TauCeti.IndexCoding A ℕ)
    {X : Set M} (cX : TauCeti.IndexCoding X ℕ) :
    Countable (A.witnessHull X) ∧
      Nonempty (TauCeti.IndexCoding (A.witnessHull X) ℕ) ∧
      #(A.witnessHull X) ≤ ℵ₀ := by
  have hcard : Cardinal.lift.{max u v} #(A.witnessHull X) ≤ ℵ₀ :=
    Fragment.lift_mk_witnessHull_le (A := A) (X := X) (κ := ℵ₀) le_rfl
      (Cardinal.lift_le_aleph0.mpr (card_le_aleph0_of_indexCoding_nat cA))
      (Cardinal.lift_le_aleph0.mpr (card_le_aleph0_of_indexCoding_nat cF))
      (Cardinal.lift_le_aleph0.mpr (card_le_aleph0_of_indexCoding_nat cX))
  have hle : #(A.witnessHull X) ≤ ℵ₀ := Cardinal.lift_le_aleph0.mp hcard
  have hcount : Countable (A.witnessHull X) := Cardinal.mk_le_aleph0_iff.mp hle
  exact ⟨hcount, ⟨indexCodingOfCountable (A.witnessHull X)⟩, hle⟩

/-- **Downward Löwenheim–Skolem for index-coded generated fragments** over countable function
signatures. -/
theorem downwardLS_countableFragment_of_indexCoding {M : Type w} [L.Structure M]
    (cF : TauCeti.IndexCoding (Σ n, L.Functions n) ℕ)
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ)
    {X : Set M} (cX : TauCeti.IndexCoding X ℕ) :
    ∃ N : L.Substructure M,
      X ⊆ N ∧
      AElementary (Fragment.generated S) N.subtype ∧
      Countable N ∧
      Nonempty (TauCeti.IndexCoding N ℕ) ∧
      #N ≤ ℵ₀ := by
  have _ : Countable (Σ n, L.Functions n) := countable_of_indexCoding_nat cF
  obtain ⟨N, hXN, hElem, hCount⟩ :=
    exists_countable_aElementary_substructure (Fragment.generated S)
      (indexCoding_countableFragment_card_bound cS).1 (countable_set_of_indexCoding_nat cX)
  exact ⟨N, hXN, hElem, hCount, ⟨indexCodingOfCountable N⟩,
    Cardinal.mk_le_aleph0_iff.mpr hCount⟩

/-- **Downward Löwenheim–Skolem for index-coded formation closures** over countable
signatures. -/
theorem downwardLS_formationClosure_of_indexCoding {M : Type w} [L.Structure M]
    (cF : TauCeti.IndexCoding (Σ n, L.Functions n) ℕ)
    (cR : TauCeti.IndexCoding (Σ n, L.Relations n) ℕ)
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ)
    {X : Set M} (cX : TauCeti.IndexCoding X ℕ) :
    ∃ N : L.Substructure M,
      X ⊆ N ∧
      AElementary (Fragment.formationClosure S) N.subtype ∧
      Countable N ∧
      Nonempty (TauCeti.IndexCoding N ℕ) ∧
      #N ≤ ℵ₀ := by
  have _ : Countable (Σ n, L.Functions n) := countable_of_indexCoding_nat cF
  obtain ⟨N, hXN, hElem, hCount⟩ :=
    exists_countable_aElementary_substructure (Fragment.formationClosure S)
      (indexCoding_formationClosure_card_bound cF cR cS).1 (countable_set_of_indexCoding_nat cX)
  exact ⟨N, hXN, hElem, hCount, ⟨indexCodingOfCountable N⟩,
    Cardinal.mk_le_aleph0_iff.mpr hCount⟩

/-- **Downward Löwenheim–Skolem via relationalization over an arbitrary-cardinality language.**
Without any countability assumption on `L.Functions` or `L.Relations`, for any nonempty
`L`-structure `M`, any index-coded formula set `S`, and any index-coded subset `X ⊆ M`, there
exists a countable nonempty substructure `N` of `graphExpansion L M` containing `X` that is
elementary for the relationalized fragment augmented with
`graphAxiomsSentence (functionsOfSet S)`, satisfies the graph axioms, and whose reconstructed
`L`-structure `reconstructStructure L N` realizes every `φ ∈ S` at tuples from `N` (and every
sentence in `S`) iff `M` does. -/
theorem downwardLS_relationalize_arbitraryLanguage {M : Type w} [L.Structure M] [Nonempty M]
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (cS : TauCeti.IndexCoding S ℕ)
    {X : Set M} (cX : TauCeti.IndexCoding X ℕ) :
    let _ : L.graphLanguage.Structure M := graphExpansion L M
    let hF : (functionsOfSet S).Countable := functionsOfSet_countable cS
    let A_rel : Fragment L.graphLanguage :=
      Fragment.generated
        (((fun p : Σ n, L.BoundedFormulaω Empty n =>
            (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) ∪
          {⟨0, graphAxiomsSentence (functionsOfSet S) hF⟩})
    ∃ (N : L.graphLanguage.Substructure M) (_ : Nonempty N),
      X ⊆ N ∧
      AElementary A_rel N.subtype ∧
      Countable N ∧
      Nonempty (TauCeti.IndexCoding N ℕ) ∧
      #N ≤ ℵ₀ ∧
      SentenceInf.Realize (graphAxiomsSentence (functionsOfSet S) hF) N ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n},
        (⟨n, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S →
        ∀ a : Fin n → N,
          @BoundedFormulaInf.Realize L ℕ Empty N (reconstructStructure L N) n φ Empty.elim a ↔
            φ.Realize Empty.elim (N.subtype ∘ a)) ∧
      (∀ {φ : L.Sentenceω},
        (⟨0, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S →
          (@SentenceInf.Realize L ℕ φ N (reconstructStructure L N) ↔
            SentenceInf.Realize φ M)) := by
  let _ : L.graphLanguage.Structure M := graphExpansion L M
  let hF : (functionsOfSet S).Countable := functionsOfSet_countable cS
  let A_rel : Fragment L.graphLanguage :=
    Fragment.generated
      (((fun p : Σ n, L.BoundedFormulaω Empty n =>
          (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) ∪
        {⟨0, graphAxiomsSentence (functionsOfSet S) hF⟩})
  have hFunRel : Countable (Σ n, L.graphLanguage.Functions n) :=
    ⟨⟨fun p => PEmpty.elim p.2, fun p => PEmpty.elim p.2⟩⟩
  have hGenCount :
      (((fun p : Σ n, L.BoundedFormulaω Empty n =>
          (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n)) '' S) ∪
        {⟨0, graphAxiomsSentence (functionsOfSet S) hF⟩}).Countable :=
    ((countable_set_of_indexCoding_nat cS).image _).union (Set.countable_singleton _)
  let m₀ : M := Classical.arbitrary M
  obtain ⟨N, hX'N, hElem, hCount⟩ :=
    exists_countable_aElementary_substructure (L := L.graphLanguage) A_rel
      (Fragment.generated_countable hGenCount)
      ((countable_set_of_indexCoding_nat cX).insert m₀)
  have hNonemptyN : Nonempty N := ⟨⟨m₀, hX'N (Set.mem_insert m₀ X)⟩⟩
  have hAxMem :
      (⟨0, graphAxiomsSentence (functionsOfSet S) hF⟩ :
        Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ A_rel :=
    Fragment.subset_generated _ (Or.inr rfl)
  have hAxN : SentenceInf.Realize (graphAxiomsSentence (functionsOfSet S) hF) N :=
    (hElem.realize_sentenceInf_iff hAxMem).mp
      (realize_graphAxiomsSentence_graphExpansion (functionsOfSet S) hF M)
  have hExistsUnique :
      ∀ {k : ℕ} (f : L.Functions k), ⟨k, f⟩ ∈ functionsOfSet S →
        ∀ xs : Fin k → N,
          ∃! y : N, Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f)
            (Fin.snoc xs y) :=
    (realize_graphAxiomsSentence (functionsOfSet S) hF).mp hAxN
  have hRealizeTuple :
      ∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n},
        (⟨n, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S →
        ∀ a : Fin n → N,
          @BoundedFormulaInf.Realize L ℕ Empty N (reconstructStructure L N) n φ Empty.elim a ↔
            φ.Realize Empty.elim (N.subtype ∘ a) := by
    intro n φ hφ a
    have hφMem :
        (⟨n, φ.relationalize⟩ : Σ k, L.graphLanguage.BoundedFormulaω Empty k) ∈ A_rel :=
      Fragment.subset_generated _ (Or.inl ⟨⟨n, φ⟩, hφ, rfl⟩)
    have hsub : φ.functionsIn ⊆ functionsOfSet S :=
      fun _ hf => mem_functionsOfSet.mpr ⟨⟨n, φ⟩, hφ, hf⟩
    have h1 := BoundedFormulaInf.realize_relationalize_reconstructStructure_of_existsUnique
      (L := L) (M := N) hExistsUnique φ hsub Empty.elim a
    have h2 := hElem.realize_iff hφMem a
    have h3 := BoundedFormulaInf.realize_relationalize (L := L) (M := M) φ Empty.elim
      (N.subtype ∘ a)
    exact h1.symm.trans (h2.symm.trans h3)
  have hRealizeSent :
      ∀ {φ : L.Sentenceω},
        (⟨0, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S →
          (@SentenceInf.Realize L ℕ φ N (reconstructStructure L N) ↔
            SentenceInf.Realize φ M) := by
    intro φ hφ
    have h0 := hRealizeTuple hφ default
    have hcomp : N.subtype ∘ (default : Fin 0 → N) = default := Subsingleton.elim _ _
    rw [hcomp] at h0
    have hdef1 : @SentenceInf.Realize L ℕ φ N (reconstructStructure L N) ↔
        @BoundedFormulaInf.Realize L ℕ Empty N (reconstructStructure L N) 0 φ Empty.elim
          default := by
      let _ := reconstructStructure L N
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
    have hdef2 : SentenceInf.Realize φ M ↔
        BoundedFormulaInf.Realize φ Empty.elim (default : Fin 0 → M) := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
    exact hdef1.trans (h0.trans hdef2.symm)
  exact ⟨N, hNonemptyN, (Set.subset_insert m₀ X).trans hX'N, hElem, hCount,
    ⟨indexCodingOfCountable N⟩, Cardinal.mk_le_aleph0_iff.mpr hCount, hAxN,
    hRealizeTuple, hRealizeSent⟩

/-- Semantic invariance of realization under relationalization, certified via `BackTranslate`. -/
theorem realize_relationalize_via_backTranslate {M : Type w} [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormulaω Empty n) (a : Fin n → M) :
    let _ : L.graphLanguage.Structure M := graphExpansion L M
    φ.relationalize.Realize Empty.elim a ↔ φ.Realize Empty.elim a := by
  let _ : L.graphLanguage.Structure M := graphExpansion L M
  exact (BoundedFormulaInf.realize_backTranslate φ.relationalize Empty.elim a).symm.trans
    (BoundedFormulaInf.realize_backTranslate_relationalize φ Empty.elim a)

/-- Realization of every formula in a set `S` depends only on the function and relation symbols
occurring in `S`. -/
theorem realize_congr_of_set_symbols {M : Type w} (S₁ S₂ : L.Structure M)
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hF : ∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ functionsOfSet S →
      ∀ xs, @Structure.funMap L M S₁ k f xs = @Structure.funMap L M S₂ k f xs)
    (hR : ∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ (⋃ p ∈ S, p.2.relationsIn) →
      ∀ xs, @Structure.RelMap L M S₁ k R xs ↔ @Structure.RelMap L M S₂ k R xs)
    {n : ℕ} {φ : L.BoundedFormulaω Empty n}
    (hφ : (⟨n, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S) (a : Fin n → M) :
    @BoundedFormulaInf.Realize L ℕ Empty M S₁ n φ Empty.elim a ↔
      @BoundedFormulaInf.Realize L ℕ Empty M S₂ n φ Empty.elim a := by
  let F := functionsOfSet S
  let R := ⋃ p ∈ S, p.2.relationsIn
  have hφF : φ.functionsIn ⊆ F := fun _ hf => mem_functionsOfSet.mpr ⟨⟨n, φ⟩, hφ, hf⟩
  have hφR : φ.relationsIn ⊆ R := fun _ hr => Set.mem_biUnion hφ hr
  let ψ := φ.restrictSymbols hφF hφR
  have h1 : @BoundedFormulaInf.Realize (symbSublang F R) ℕ Empty M
      (@LHom.reduct _ _ (symbSublangIncl F R) M S₁) n ψ Empty.elim a ↔
      @BoundedFormulaInf.Realize L ℕ Empty M S₁ n φ Empty.elim a := by
    let _ := S₁
    let _ := @LHom.reduct _ _ (symbSublangIncl F R) M S₁
    exact BoundedFormulaInf.realize_restrictSymbols φ hφF hφR Empty.elim a
  have h2 : @BoundedFormulaInf.Realize (symbSublang F R) ℕ Empty M
      (@LHom.reduct _ _ (symbSublangIncl F R) M S₂) n ψ Empty.elim a ↔
      @BoundedFormulaInf.Realize L ℕ Empty M S₂ n φ Empty.elim a := by
    let _ := S₂
    let _ := @LHom.reduct _ _ (symbSublangIncl F R) M S₂
    exact BoundedFormulaInf.realize_restrictSymbols φ hφF hφR Empty.elim a
  have hred : @LHom.reduct _ _ (symbSublangIncl F R) M S₁ =
      @LHom.reduct _ _ (symbSublangIncl F R) M S₂ := by
    ext k f xs
    · change @Structure.funMap L M S₁ k ((symbSublangIncl F R).onFunction f) xs =
        @Structure.funMap L M S₂ k ((symbSublangIncl F R).onFunction f) xs
      rw [symbSublangIncl_onFunction]
      exact hF f.1 f.2 xs
    · change @Structure.RelMap L M S₁ k ((symbSublangIncl F R).onRelation f) xs ↔
        @Structure.RelMap L M S₂ k ((symbSublangIncl F R).onRelation f) xs
      rw [symbSublangIncl_onRelation]
      exact hR f.1 f.2 xs
  rw [← h1, ← h2, hred]

/-- **Countable model existence for index-coded `L_{ω₁,ω}` theories.** Every satisfiable
theory `T` equipped with `TauCeti.IndexCoding T ℕ` has a countable nonempty model in any
universe `w`, equipped with an `IndexCoding M ℕ` and `#M ≤ ℵ₀`. -/
theorem countable_model_of_indexCoding_theory {T : L.Theoryω}
    (cT : TauCeti.IndexCoding T ℕ) (hSat : T.IsSatisfiable) :
    ∃ (M : Type w) (_ : L.Structure M),
      Countable M ∧ Nonempty M ∧ Nonempty (TauCeti.IndexCoding M ℕ) ∧ #M ≤ ℵ₀ ∧ T.Model M := by
  obtain ⟨M, S_M, hCount, hNonempty, hMod⟩ :=
    Theoryω.exists_countable_model.{u, v, w} (countable_set_of_indexCoding_nat cT) hSat
  exact ⟨M, S_M, hCount, hNonempty, ⟨indexCodingOfCountable M⟩,
    Cardinal.mk_le_aleph0_iff.mpr hCount, hMod⟩

/-- Entailment from an index-coded `L_{ω₁,ω}` theory is completely determined by models
equipped with an `IndexCoding M ℕ`. -/
theorem entails_iff_indexCoding_countable_models {T : L.Theoryω}
    (cT : TauCeti.IndexCoding T ℕ) (φ : L.Sentenceω) :
    T.Entails φ ↔
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        Nonempty (TauCeti.IndexCoding M ℕ) → T.Model M → SentenceInf.Realize φ M := by
  rw [Theoryω.entails_iff_countable.{u, v, w} (countable_set_of_indexCoding_nat cT)]
  constructor
  · intro h M _ _ ⟨cM⟩ hMod
    have _ : Countable M := countable_of_indexCoding_nat cM
    exact h M hMod
  · intro h M _ _ _ hMod
    exact h M ⟨indexCodingOfCountable M⟩ hMod

end DownwardLS

/-! ### Section 4: Non-degenerate concrete witnesses on `ltLanguage`, `Fin 2`, `ℕ`, and `ℤ` -/

section ConcreteWitnesses

/-- Explicit `IndexCoding` of the empty function signature of `ltLanguage` into `ℕ`. -/
def ltLanguageFunctionsIndexCoding :
    TauCeti.IndexCoding (Σ l, ltLanguage.Functions l) ℕ where
  encode p := Empty.elim p.2
  decode _ := none
  decode_encode p := Empty.elim p.2

/-- Explicit `IndexCoding` of the binary relation signature of `ltLanguage` into `ℕ`. -/
def ltLanguageRelationsIndexCoding :
    TauCeti.IndexCoding (Σ l, ltLanguage.Relations l) ℕ where
  encode _ := 0
  decode k := if k = 0 then some ⟨2, ()⟩ else none
  decode_encode p := by
    rcases p with ⟨l, r⟩
    match l, r with
    | 2, () => rfl

/-- Encoding value of the binary relation symbol in `ltLanguageRelationsIndexCoding`. -/
theorem ltLanguageRelationsIndexCoding_encode_lt :
    ltLanguageRelationsIndexCoding.encode ⟨2, ()⟩ = 0 := by rfl

/-- Explicit witness that `graphRelationIndexCoding` encodes the strict-order relation of
`ltLanguage` to `0` and decodes `0` back to `⟨2, .base ()⟩`. -/
theorem ltLanguage_graphRelation_witness :
    (graphRelationIndexCoding ltLanguageFunctionsIndexCoding
        ltLanguageRelationsIndexCoding).encode
        ⟨2, GraphRelation.base (L := ltLanguage) (n := 2) ()⟩ = 0 ∧
      (graphRelationIndexCoding ltLanguageFunctionsIndexCoding
        ltLanguageRelationsIndexCoding).decode 0 =
        some ⟨2, GraphRelation.base (L := ltLanguage) (n := 2) ()⟩ := by
  refine ⟨rfl, ?_⟩
  exact graphRelationDecode_encode
    ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding
    ⟨2, GraphRelation.base (L := ltLanguage) (n := 2) ()⟩

/-- Explicit `Fin 2` witness for `graphTermIndexCoding` on `ltLanguage`: both bound variables
`0, 1 : Fin 2` encode to their numeric indices and decode back exactly, while code `2` decodes
to `none`. -/
theorem ltLanguage_fin2_term_coding_witness :
    (∀ i : Fin 2,
      (graphTermIndexCoding ltLanguage 2).encode (.var (.inr i)) = i.val ∧
      (graphTermIndexCoding ltLanguage 2).decode i.val = some (.var (.inr i))) ∧
      (graphTermIndexCoding ltLanguage 2).decode 2 = none := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact ⟨rfl, graphTermDecode_of_lt ltLanguage (n := 2) (k := 0) (by omega)⟩
    · exact ⟨rfl, graphTermDecode_of_lt ltLanguage (n := 2) (k := 1) (by omega)⟩
  · exact graphTermDecode_of_ge ltLanguage (n := 2) (k := 2) le_rfl

/-- Explicit Gödel-coding separation witness on `ltLanguage.graphLanguage`: the atomic order
formula `x₀ < x₁` and the equality formula `x₀ = x₁` in `2` variables receive distinct codes and
each decodes back to itself. -/
theorem ltLanguage_finitaryFormula_coding_separation :
    let c := graphFinitaryFormulaIndexCoding
      ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding
    let φ_lt : ltLanguage.graphLanguage.BoundedFormula Empty 2 :=
      .rel (GraphRelation.base (L := ltLanguage) (n := 2) ()) ![.var (.inr 0), .var (.inr 1)]
    let φ_eq : ltLanguage.graphLanguage.BoundedFormula Empty 2 :=
      .equal (.var (.inr 0)) (.var (.inr 1))
    c.encode ⟨2, φ_lt⟩ ≠ c.encode ⟨2, φ_eq⟩ ∧
      c.decode (c.encode ⟨2, φ_lt⟩) = some ⟨2, φ_lt⟩ ∧
      c.decode (c.encode ⟨2, φ_eq⟩) = some ⟨2, φ_eq⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 : graphBoundedFormulaCode
        ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding
        (.rel (GraphRelation.base (L := ltLanguage) (n := 2) ())
          ![.var (.inr (0 : Fin 2)), .var (.inr (1 : Fin 2))]) =
      graphBoundedFormulaCode
        ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding
        (.equal (.var (.inr (0 : Fin 2))) (.var (.inr (1 : Fin 2)))) := by
      have := congrArg (fun k => (Nat.unpair k).2) h
      simpa [graphFinitaryFormulaIndexCoding] using this
    simp only [graphBoundedFormulaCode_rel, graphBoundedFormulaCode_equal] at h2
    omega
  · exact (graphFinitaryFormulaIndexCoding
      ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding).decode_encode _
  · exact (graphFinitaryFormulaIndexCoding
      ltLanguageFunctionsIndexCoding ltLanguageRelationsIndexCoding).decode_encode _

/-- The `L_{ω₁,ω}`-sentence `∀ x, ∃ y, x < y` in `ltLanguage`. -/
def ltNoMaxSentence : ltLanguage.Sentenceω :=
  (BoundedFormulaInf.rel (L := ltLanguage) (ι := ℕ) (α := Empty) (n := 2) (l := 2)
    (() : ltLanguage.Relations 2) ![.var (.inr 0), .var (.inr 1)]).ex.all

/-- `(ℤ, <)` realizes `ltNoMaxSentence`. -/
theorem ltNoMaxSentence_realize_int :
    SentenceInf.Realize ltNoMaxSentence ℤ := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def, ltNoMaxSentence,
    BoundedFormulaInf.realize_all]
  intro x
  rw [BoundedFormulaInf.realize_ex]
  refine ⟨x + 1, ?_⟩
  change Structure.RelMap (L := ltLanguage) (n := 2) () _
  rw [relMap_ltLanguage_int]
  simp [Fin.snoc]

/-- Non-degenerate downward Löwenheim–Skolem witness on `(ℤ, <)`: starting from `{0, 1} ⊆ ℤ`
and the singleton fragment generated by `ltNoMaxSentence`, we obtain a countable
`ltLanguage`-substructure `N` of `ℤ` containing `0` and `1`, equipped with `IndexCoding N ℕ`,
satisfying `∀ x ∈ N, ∃ y ∈ N, x < y` (so `N` is infinite and strictly extends `{0, 1}`). -/
theorem ltLanguage_int_downwardLS_witness :
    let S : Set (Σ n, ltLanguage.BoundedFormulaω Empty n) := {⟨0, ltNoMaxSentence⟩}
    ∃ N : ltLanguage.Substructure ℤ,
      (0 : ℤ) ∈ N ∧ (1 : ℤ) ∈ N ∧
      AElementary (Fragment.generated S) N.subtype ∧
      Nonempty (TauCeti.IndexCoding N ℕ) ∧
      #N ≤ ℵ₀ ∧
      (∀ x : N, ∃ y : N, (x : ℤ) < (y : ℤ)) := by
  intro S
  let X : Set ℤ := {(0 : ℤ), (1 : ℤ)}
  let cS : TauCeti.IndexCoding S ℕ :=
    indexCodingSetOfCountable (Set.countable_singleton _)
  let cX : TauCeti.IndexCoding X ℕ :=
    indexCodingSetOfCountable ((Set.countable_singleton (1 : ℤ)).insert 0)
  obtain ⟨N, hXN, hElem, _, hCod, hCard⟩ :=
    downwardLS_countableFragment_of_indexCoding ltLanguageFunctionsIndexCoding cS cX
  have hNoMaxN : SentenceInf.Realize ltNoMaxSentence N :=
    (hElem.realize_sentenceInf_iff (Fragment.subset_generated S rfl)).mp
      ltNoMaxSentence_realize_int
  rw [SentenceInf.realize_def, FormulaInf.realize_def, ltNoMaxSentence,
    BoundedFormulaInf.realize_all] at hNoMaxN
  refine ⟨N, hXN (by simp [X]), hXN (by simp [X]), hElem, hCod, hCard, fun x => ?_⟩
  have hx := hNoMaxN x
  rw [BoundedFormulaInf.realize_ex] at hx
  obtain ⟨y, hy⟩ := hx
  change Structure.RelMap (L := ltLanguage) (n := 2) () _ at hy
  refine ⟨y, ?_⟩
  have hsub : Structure.RelMap (L := ltLanguage) (n := 2) ()
      (fun i : Fin 2 =>
        N.subtype (Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc default x) y))
          (![Term.var (.inr 0), Term.var (.inr 1)] i))) :=
    N.subtype.toHom.map_rel (n := 2) () _ hy
  rw [relMap_ltLanguage_int] at hsub
  simpa [Fin.snoc] using hsub

/-- Non-degenerate witness of `downwardLS_relationalize_arbitraryLanguage` on `constantsOn ℕ`
interpreted on `ℕ`: for the sentence `c₀ ≠ c₁`, relationalization and reconstruction yield a
countable nonempty substructure `N` of `graphExpansion (constantsOn ℕ) ℕ` containing `0` and
`1` whose reconstructed structure satisfies `c₀ ≠ c₁`. -/
theorem constantsOn_nat_relationalize_downwardLS_witness :
    let L := Language.constantsOn ℕ
    let _ : L.Structure ℕ := Language.constantsOn.structure id
    let φ : L.Sentenceω :=
      (BoundedFormulaInf.equal (L := L) (ι := ℕ) (α := Empty) (n := 0)
        (Term.func (L := L) (l := 0) (0 : ℕ) Fin.elim0)
        (Term.func (L := L) (l := 0) (1 : ℕ) Fin.elim0)).not
    let _ : L.graphLanguage.Structure ℕ := graphExpansion L ℕ
    ∃ (N : L.graphLanguage.Substructure ℕ) (_ : Nonempty N),
      (0 : ℕ) ∈ N ∧ (1 : ℕ) ∈ N ∧
      Countable N ∧
      Nonempty (TauCeti.IndexCoding N ℕ) ∧
      @SentenceInf.Realize L ℕ φ N (reconstructStructure L N) := by
  let L := Language.constantsOn ℕ
  let _ : L.Structure ℕ := Language.constantsOn.structure id
  let φ : L.Sentenceω :=
    (BoundedFormulaInf.equal (L := L) (ι := ℕ) (α := Empty) (n := 0)
      (Term.func (L := L) (l := 0) (0 : ℕ) Fin.elim0)
      (Term.func (L := L) (l := 0) (1 : ℕ) Fin.elim0)).not
  let S : Set (Σ n, L.BoundedFormulaω Empty n) := {⟨0, φ⟩}
  let X : Set ℕ := {(0 : ℕ), (1 : ℕ)}
  let cS : TauCeti.IndexCoding S ℕ :=
    indexCodingSetOfCountable (Set.countable_singleton _)
  let cX : TauCeti.IndexCoding X ℕ :=
    indexCodingSetOfCountable ((Set.countable_singleton (1 : ℕ)).insert 0)
  obtain ⟨N, hNe, hXN, _, hCount, hCod, _, _, _, hSent⟩ :=
    downwardLS_relationalize_arbitraryLanguage (L := L) (M := ℕ) cS cX
  have hφM : SentenceInf.Realize φ ℕ := by
    rw [SentenceInf.realize_not, SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_equal]
    simp only [Term.realize]
    change (0 : ℕ) ≠ (1 : ℕ)
    omega
  have hmem : (⟨0, φ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ S := Set.mem_singleton _
  exact ⟨N, hNe, hXN (by simp [X]), hXN (by simp [X]), hCount, hCod,
    (hSent hmem).mpr hφM⟩

end ConcreteWitnesses

end ModelTheory.InfinitaryGaifmanInterop
