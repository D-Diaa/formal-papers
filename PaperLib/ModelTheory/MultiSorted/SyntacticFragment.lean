module

public import PaperLib.ModelTheory.MultiSorted.Compactness
public import PaperLib.ModelTheory.MultiSorted.HilbertProof
public import PaperLib.ModelTheory.MultiSorted.PrenexCoding
public import Mathlib.Computability.Reduce

/-!
# Multi-Sorted Syntactic Sentence Fragments, Contexts, and Translations

This module develops syntactic sentence fragments, bounded-quantifier prenex hierarchies,
nonempty-sort deductive closures, relative completeness, contexts, translations, bitranslations,
and unconditional Gödel-coded many-one reductions over arbitrary multi-sorted first-order
languages (`FirstOrder.MSLanguage`).

## Main declarations

- `FirstOrder.MSLanguage.nonemptySortAxioms`,
  `FirstOrder.MSLanguage.MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty`,
  `FirstOrder.MSLanguage.MSTheory.modelsNonempty_iff_exists_finset`: nonempty-sort compactness for
  multi-sorted theories and semantic consequence.
- `FirstOrder.MSLanguage.MSStruct`, `FirstOrder.MSLanguage.MSFragment`,
  `FirstOrder.MSLanguage.MSFragment.closure`, `FirstOrder.MSLanguage.MSFragment.boolClosure`,
  `FirstOrder.MSLanguage.MSFragment.existential`,
  `FirstOrder.MSLanguage.MSFragment.existentialBounded`,
  `FirstOrder.MSLanguage.MSFragment.universal`,
  `FirstOrder.MSLanguage.MSFragment.universalBounded`: bundled nonempty-sort structures, syntactic
  fragments, boolean closures, and existential/universal bounded-quantifier hierarchies.
- `FirstOrder.MSLanguage.MSTheory.consequencesNonempty`,
  `FirstOrder.MSLanguage.MSTheory.fragmentConsequences`,
  `FirstOrder.MSLanguage.MSTheory.exists_msStruct_fragmentTheory_eq_iff_prime`,
  `FirstOrder.MSLanguage.MSTheory.exists_msStruct_fragmentTheory_subset`: deductive closure on
  nonempty-sort models, relative completeness characterization, and fragment model-extension lemma.
- `FirstOrder.MSLanguage.MSFragTheory`, `FirstOrder.MSLanguage.MSFragTheory.IsTranslation`,
  `FirstOrder.MSLanguage.MSFragTheory.IsBitranslation`, `FirstOrder.MSLanguage.godelSet`,
  `FirstOrder.MSLanguage.TheoryManyOneReducible`, `FirstOrder.MSLanguage.TheoryManyOneEquiv`,
  `FirstOrder.MSLanguage.MSFragTheory.IsTranslation.theoryManyOneReducible`,
  `FirstOrder.MSLanguage.MSFragTheory.IsBitranslation.theoryManyOneEquiv`: contexts, translations,
  bitranslations, Gödel code sets, and unconditional many-one reduction transfer.
-/

@[expose] public section

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

/-! ### 1. Nonempty-Sort Compactness and Bundled Structures -/

section NonemptyCompactness

universe u v w
variable {S : Type w}

/-- Sentence family asserting that every sort `s : S` is nonempty. -/
def nonemptySortAxioms (L : MSLanguage.{u, v, w} S) : L.MSTheory :=
  Set.range fun s : S ↦ (⊤ : L.MSBoundedFormula (fun _ ↦ Empty) [s]).ex s

theorem nonemptySortAxioms_def (L : MSLanguage.{u, v, w} S) :
    nonemptySortAxioms L =
      Set.range fun s : S ↦ (⊤ : L.MSBoundedFormula (fun _ ↦ Empty) [s]).ex s := rfl

private lemma exists_true_iff_nonempty {α : Type*} : (∃ _ : α, True) ↔ Nonempty α :=
  ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨a, trivial⟩⟩

/-- An `L`-structure satisfies `nonemptySortAxioms L` if and only if every sort is nonempty. -/
theorem models_nonemptySortAxioms_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type*} [L.MSStructure M] :
    M ⊨ nonemptySortAxioms L ↔ ∀ s : S, Nonempty (M s) := by
  simp only [nonemptySortAxioms, MSTheory.models_iff, Set.forall_mem_range,
    MSSentence.realize_iff, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_top,
    exists_true_iff_nonempty]

/-- `T` is nonempty-satisfiable if and only if `T ∪ nonemptySortAxioms L` is satisfiable. -/
theorem MSTheory.isSatisfiableNonempty_iff_isSatisfiable_union
    {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} :
    T.IsSatisfiableNonempty ↔ (T ∪ nonemptySortAxioms L).IsSatisfiable := by
  refine ⟨fun ⟨M₀, inst₀, hne, hT⟩ ↦ ?_, fun ⟨M₀, inst₀, hU⟩ ↦ ?_⟩
  · let _ := inst₀
    exact ⟨M₀, inst₀, MSTheory.models_union.mpr ⟨hT, models_nonemptySortAxioms_iff.mpr hne⟩⟩
  · let _ := inst₀
    have ⟨hT, hax⟩ := MSTheory.models_union.mp hU
    exact ⟨M₀, inst₀, models_nonemptySortAxioms_iff.mp hax, hT⟩

/-- Monotonicity of nonempty-sort satisfiability under subset inclusion. -/
theorem MSTheory.IsSatisfiableNonempty.mono {L : MSLanguage.{u, v, w} S}
    {T₁ T₂ : L.MSTheory} (h : T₂.IsSatisfiableNonempty) (hsub : T₁ ⊆ T₂) :
    T₁.IsSatisfiableNonempty := by
  obtain ⟨M₀, inst₀, hne, hT₂⟩ := h
  exact ⟨M₀, inst₀, hne, fun φ hφ ↦ hT₂ φ (hsub hφ)⟩

/-- Compactness theorem for nonempty-sort satisfiability: `T` has a nonempty-sort model if and only
if every finite subset of `T` has a nonempty-sort model. -/
theorem MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty
    {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} :
    T.IsSatisfiableNonempty ↔
      ∀ T₀ : Finset L.MSSentence, (T₀ : Set L.MSSentence) ⊆ T →
        MSTheory.IsSatisfiableNonempty (T₀ : Set L.MSSentence) := by
  refine ⟨fun h T₀ hT₀ ↦ h.mono hT₀, fun hfin ↦ ?_⟩
  rw [isSatisfiableNonempty_iff_isSatisfiable_union,
    MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  classical
  let T₀ : Finset L.MSSentence := F.filter (· ∈ T)
  have hT₀ : (T₀ : Set L.MSSentence) ⊆ T := fun _ hφ ↦ (Finset.mem_filter.mp hφ).2
  obtain ⟨M₀, inst₀, hne, hM₀⟩ := hfin T₀ hT₀
  let _ := inst₀
  have hax : M₀ ⊨ nonemptySortAxioms L := models_nonemptySortAxioms_iff.mpr hne
  refine ⟨M₀, inst₀, fun φ hφ ↦ ?_⟩
  rcases hF hφ with hφT | hφAx
  · exact hM₀ φ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hφ, hφT⟩))
  · exact hax φ hφAx

/-- Nonempty-sort semantic entailment `T.ModelsNonempty φ` holds if and only if `T ∪ {∼φ}` is not
nonempty-satisfiable. -/
theorem MSTheory.modelsNonempty_iff_not_isSatisfiableNonempty
    {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {φ : L.MSSentence} :
    T.ModelsNonempty φ ↔ ¬ (T ∪ {∼φ}).IsSatisfiableNonempty := by
  refine ⟨fun h ⟨M₀, inst₀, _, hU⟩ ↦ ?_, fun hunsat M₀ inst₀ hne hT ↦ ?_⟩
  · let _ := inst₀
    have ⟨hT, hnot⟩ := MSTheory.models_union.mp hU
    exact hnot (∼φ) rfl (h M₀ hT)
  · by_contra hnv
    refine hunsat ⟨M₀, inst₀, hne, MSTheory.models_union.mpr ⟨hT, fun ψ hψ ↦ ?_⟩⟩
    rcases Set.mem_singleton_iff.mp hψ with rfl
    exact hnv

/-- Compactness for nonempty-sort semantic entailment: `T.ModelsNonempty φ` holds if and only if
some finite subset of `T` entails `φ` over nonempty-sort models. -/
theorem MSTheory.modelsNonempty_iff_exists_finset
    {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {φ : L.MSSentence} :
    T.ModelsNonempty φ ↔
      ∃ T₀ : Finset L.MSSentence, (T₀ : Set L.MSSentence) ⊆ T ∧
        MSTheory.ModelsNonempty (T₀ : Set L.MSSentence) φ := by
  classical
  rw [modelsNonempty_iff_not_isSatisfiableNonempty,
    isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty]
  push Not
  refine ⟨fun ⟨F, hF, hunsat⟩ ↦ ?_, fun ⟨T₀, hT₀, hmod⟩ ↦ ?_⟩
  · refine ⟨F.erase (∼φ), ?_, ?_⟩
    · intro ψ hψ
      rcases Finset.mem_erase.mp hψ with ⟨hne, hmem⟩
      rcases hF hmem with hT | hsing
      · exact hT
      · exact False.elim (hne (Set.mem_singleton_iff.mp hsing))
    · rw [modelsNonempty_iff_not_isSatisfiableNonempty]
      intro hsat
      refine hunsat (hsat.mono fun ψ hψ ↦ ?_)
      by_cases hne : ψ = ∼φ
      · exact Or.inr (Set.mem_singleton_iff.mpr hne)
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hψ⟩))
  · refine ⟨insert (∼φ) T₀, ?_, ?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (hT₀ hmem)
    · intro hsat
      refine modelsNonempty_iff_not_isSatisfiableNonempty.mp hmod (hsat.mono fun ψ hψ ↦ ?_)
      rcases hψ with hmem | hsing
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)
      · rw [Set.mem_singleton_iff.mp hsing]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)

/-- Bundled multi-sorted `L`-structure in `Type (max u v w)` with nonempty sort carriers. -/
structure MSStruct (L : MSLanguage.{u, v, w} S) : Type (max u v w + 1) where
  /-- Sort-indexed carrier family. -/
  carrier : S → Type (max u v w)
  /-- Underlying `L`-structure instance. -/
  [struc : L.MSStructure carrier]
  /-- Nonemptiness of every sort carrier. -/
  [nonempty : ∀ s, Nonempty (carrier s)]

attribute [instance] MSStruct.struc MSStruct.nonempty

namespace MSStruct

variable {L : MSLanguage.{u, v, w} S}

/-- Satisfaction of an `L`-sentence `φ` in a bundled structure `M`. -/
def Realize (M : MSStruct L) (φ : L.MSSentence) : Prop := M.carrier ⊨ φ

theorem realize_def (M : MSStruct L) (φ : L.MSSentence) :
    M.Realize φ = (M.carrier ⊨ φ) := rfl

@[simp] lemma realize_top (M : MSStruct L) : M.Realize ⊤ := by
  simp [Realize, MSSentence.realize_iff]

@[simp] lemma not_realize_bot (M : MSStruct L) : ¬ M.Realize ⊥ := by
  simp [Realize, MSSentence.realize_iff]

@[simp, grind =] lemma realize_not (M : MSStruct L) (φ : L.MSSentence) :
    M.Realize (∼φ) ↔ ¬ M.Realize φ := Iff.rfl

@[simp, grind =] lemma realize_imp (M : MSStruct L) (φ ψ : L.MSSentence) :
    M.Realize (φ ⟹ ψ) ↔ (M.Realize φ → M.Realize ψ) := Iff.rfl

@[simp, grind =] lemma realize_inf (M : MSStruct L) (φ ψ : L.MSSentence) :
    M.Realize (φ ⊓ ψ) ↔ M.Realize φ ∧ M.Realize ψ := by
  simp [Realize, MSSentence.realize_iff]

@[simp, grind =] lemma realize_sup (M : MSStruct L) (φ ψ : L.MSSentence) :
    M.Realize (φ ⊔ ψ) ↔ M.Realize φ ∨ M.Realize ψ := by
  simp [Realize, MSSentence.realize_iff]

@[simp, grind =] lemma realize_iff (M : MSStruct L) (φ ψ : L.MSSentence) :
    M.Realize (φ ⇔ ψ) ↔ (M.Realize φ ↔ M.Realize ψ) := by
  simp [Realize, MSSentence.realize_iff]

@[simp] lemma realize_listInf (M : MSStruct L) (l : List L.MSSentence) :
    M.Realize (MSBoundedFormula.listInf l) ↔ ∀ φ ∈ l, M.Realize φ := by
  simp [Realize, MSSentence.realize_iff]

@[simp] lemma realize_listSup (M : MSStruct L) (l : List L.MSSentence) :
    M.Realize (MSBoundedFormula.listSup l) ↔ ∃ φ ∈ l, M.Realize φ := by
  simp [Realize, MSSentence.realize_iff]

/-- Satisfaction of a theory `T` in a bundled structure `M`. -/
def Models (M : MSStruct L) (T : L.MSTheory) : Prop := M.carrier ⊨ T

theorem models_def (M : MSStruct L) (T : L.MSTheory) :
    M.Models T = (M.carrier ⊨ T) := rfl

@[simp, grind =] lemma models_iff (M : MSStruct L) (T : L.MSTheory) :
    M.Models T ↔ ∀ φ ∈ T, M.Realize φ := Iff.rfl

lemma models_union (M : MSStruct L) (T₁ T₂ : L.MSTheory) :
    M.Models (T₁ ∪ T₂) ↔ M.Models T₁ ∧ M.Models T₂ :=
  MSTheory.models_union

lemma Models.mono {M : MSStruct L} {T₁ T₂ : L.MSTheory} (h : M.Models T₂) (hsub : T₁ ⊆ T₂) :
    M.Models T₁ :=
  fun φ hφ ↦ h φ (hsub hφ)

/-- Complete `L`-theory `Th(M)` of a bundled structure `M`. -/
def completeTheory (M : MSStruct L) : L.MSTheory := L.completeTheory M.carrier

@[simp, grind =] lemma mem_completeTheory (M : MSStruct L) (φ : L.MSSentence) :
    φ ∈ M.completeTheory ↔ M.Realize φ := Iff.rfl

/-- Fragment-restricted theory `Th_F(M) = Th(M) ∩ F` of `M`. -/
def fragmentTheory (M : MSStruct L) (F : Set L.MSSentence) : L.MSTheory :=
  M.completeTheory ∩ F

theorem fragmentTheory_def (M : MSStruct L) (F : Set L.MSSentence) :
    M.fragmentTheory F = M.completeTheory ∩ F := rfl

@[simp, grind =] lemma mem_fragmentTheory (M : MSStruct L) (F : Set L.MSSentence)
    (φ : L.MSSentence) :
    φ ∈ M.fragmentTheory F ↔ M.Realize φ ∧ φ ∈ F := Iff.rfl

end MSStruct

/-- Characterization of `MSTheory.ModelsNonempty` via bundled structures `MSStruct L`. -/
theorem MSTheory.modelsNonempty_iff_forall_msStruct {L : MSLanguage.{u, v, w} S}
    {T : L.MSTheory} {φ : L.MSSentence} :
    T.ModelsNonempty φ ↔ ∀ M : MSStruct L, M.Models T → M.Realize φ :=
  ⟨fun h M hM ↦ h M.carrier hM, fun h M₀ inst₀ hne hM₀ ↦
    let _ := inst₀
    let _ := hne
    h ⟨M₀⟩ hM₀⟩

/-- Characterization of `MSTheory.IsSatisfiableNonempty` via `MSStruct L`. -/
theorem MSTheory.isSatisfiableNonempty_iff_exists_msStruct {L : MSLanguage.{u, v, w} S}
    {T : L.MSTheory} :
    T.IsSatisfiableNonempty ↔ ∃ M : MSStruct L, M.Models T :=
  ⟨fun ⟨M₀, inst₀, hne, hM₀⟩ ↦
    let _ := inst₀
    let _ := hne
    ⟨⟨M₀⟩, hM₀⟩,
   fun ⟨M, hM⟩ ↦ ⟨M.carrier, M.struc, M.nonempty, hM⟩⟩

end NonemptyCompactness

/-! ### 2. Syntactic Sentence Fragments and Existential/Universal Hierarchies -/

section Fragments

universe u v w
variable {S : Type w}

/-- A syntactic `L`-fragment is a set of `L`-sentences containing `⊤` and `⊥` and closed under
binary conjunction `⊓` and disjunction `⊔`. -/
structure MSFragment (L : MSLanguage.{u, v, w} S) where
  /-- Underlying carrier set of `L`-sentences. -/
  carrier : Set L.MSSentence
  /-- Membership of `⊤`. -/
  top_mem' : (⊤ : L.MSSentence) ∈ carrier
  /-- Membership of `⊥`. -/
  bot_mem' : (⊥ : L.MSSentence) ∈ carrier
  /-- Closure under `⊓`. -/
  inf_mem' : ∀ {φ ψ}, φ ∈ carrier → ψ ∈ carrier → φ ⊓ ψ ∈ carrier
  /-- Closure under `⊔`. -/
  sup_mem' : ∀ {φ ψ}, φ ∈ carrier → ψ ∈ carrier → φ ⊔ ψ ∈ carrier

namespace MSFragment

variable {L : MSLanguage.{u, v, w} S}

/-- `SetLike` coercion from `MSFragment L` to `Set L.MSSentence`. -/
instance instSetLike : SetLike (MSFragment L) L.MSSentence where
  coe := carrier
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

/-- Partial order on `MSFragment L` ordered by sentence-set inclusion. -/
instance instPartialOrder : PartialOrder (MSFragment L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

@[ext] theorem ext {F₁ F₂ : MSFragment L} (h : ∀ φ, φ ∈ F₁ ↔ φ ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_carrier {F : MSFragment L} {φ : L.MSSentence} :
    φ ∈ F.carrier ↔ φ ∈ F := Iff.rfl

@[simp] theorem top_mem (F : MSFragment L) : (⊤ : L.MSSentence) ∈ F := F.top_mem'

@[simp] theorem bot_mem (F : MSFragment L) : (⊥ : L.MSSentence) ∈ F := F.bot_mem'

theorem inf_mem (F : MSFragment L) {φ ψ : L.MSSentence} (hφ : φ ∈ F) (hψ : ψ ∈ F) :
    φ ⊓ ψ ∈ F := F.inf_mem' hφ hψ

theorem sup_mem (F : MSFragment L) {φ ψ : L.MSSentence} (hφ : φ ∈ F) (hψ : ψ ∈ F) :
    φ ⊔ ψ ∈ F := F.sup_mem' hφ hψ

/-- Closure of any `MSFragment` under finite list conjunction `listInf`. -/
theorem listInf_mem (F : MSFragment L) {l : List L.MSSentence} (hl : ∀ φ ∈ l, φ ∈ F) :
    MSBoundedFormula.listInf l ∈ F := by
  induction l with
  | nil => exact F.top_mem
  | cons φ l ih =>
    exact F.inf_mem (hl φ List.mem_cons_self)
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

/-- Closure of any `MSFragment` under finite list disjunction `listSup`. -/
theorem listSup_mem (F : MSFragment L) {l : List L.MSSentence} (hl : ∀ φ ∈ l, φ ∈ F) :
    MSBoundedFormula.listSup l ∈ F := by
  induction l with
  | nil => exact F.bot_mem
  | cons φ l ih =>
    exact F.sup_mem (hl φ List.mem_cons_self)
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

/-- Inductive generation of the smallest `MSFragment` containing a set `A` of `L`-sentences. -/
inductive ClosureMem (A : Set L.MSSentence) : L.MSSentence → Prop
  /-- Generators from `A`. -/
  | of_mem {φ} (h : φ ∈ A) : ClosureMem A φ
  /-- Constant true sentence `⊤`. -/
  | top : ClosureMem A ⊤
  /-- Constant false sentence `⊥`. -/
  | bot : ClosureMem A ⊥
  /-- Binary conjunction `⊓`. -/
  | inf {φ ψ} : ClosureMem A φ → ClosureMem A ψ → ClosureMem A (φ ⊓ ψ)
  /-- Binary disjunction `⊔`. -/
  | sup {φ ψ} : ClosureMem A φ → ClosureMem A ψ → ClosureMem A (φ ⊔ ψ)

/-- The smallest `MSFragment L` containing a sentence set `A`. -/
def closure (A : Set L.MSSentence) : MSFragment L where
  carrier := { φ | ClosureMem A φ }
  top_mem' := .top
  bot_mem' := .bot
  inf_mem' := .inf
  sup_mem' := .sup

theorem subset_closure (A : Set L.MSSentence) : A ⊆ (closure A : Set L.MSSentence) :=
  fun _ h ↦ .of_mem h

theorem closure_le {A : Set L.MSSentence} {F : MSFragment L}
    (h : A ⊆ (F : Set L.MSSentence)) : closure A ≤ F := by
  intro φ hφ
  induction hφ with
  | of_mem ha => exact h ha
  | top => exact F.top_mem
  | bot => exact F.bot_mem
  | inf _ _ ih₁ ih₂ => exact F.inf_mem ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact F.sup_mem ih₁ ih₂

theorem closure_mono {A B : Set L.MSSentence} (h : A ⊆ B) :
    closure A ≤ closure B :=
  closure_le (h.trans (subset_closure B))

/-- Galois insertion between `Set L.MSSentence` and `MSFragment L`. -/
def gi : GaloisInsertion (closure (L := L)) SetLike.coe where
  choice A _ := closure A
  gc _ _ := ⟨fun h ↦ (subset_closure _).trans h, closure_le⟩
  le_l_u _ := subset_closure _
  choice_eq _ _ := rfl

/-- Complete lattice structure on syntactic fragments `MSFragment L`. -/
instance instCompleteLattice : CompleteLattice (MSFragment L) :=
  gi.liftCompleteLattice

@[simp] theorem mem_top (φ : L.MSSentence) : φ ∈ (⊤ : MSFragment L) := by
  change ClosureMem Set.univ φ
  exact ClosureMem.of_mem trivial

@[simp] theorem coe_top : ((⊤ : MSFragment L) : Set L.MSSentence) = Set.univ :=
  Set.eq_univ_iff_forall.mpr mem_top

/-- Elementwise negation `{ ∼φ | φ ∈ A }` of a set of `L`-sentences. -/
def negSet (A : Set L.MSSentence) : Set L.MSSentence :=
  (fun φ : L.MSSentence ↦ ∼φ) '' A

theorem mem_negSet_iff {A : Set L.MSSentence} {ψ : L.MSSentence} :
    ψ ∈ negSet A ↔ ∃ φ ∈ A, ∼φ = ψ := Iff.rfl

/-- Boolean fragment closure `boolClosure F`, the smallest `L`-fragment containing both `F` and
`negSet F`. -/
def boolClosure (F : MSFragment L) : MSFragment L :=
  closure ((F : Set L.MSSentence) ∪ negSet F)

theorem le_boolClosure (F : MSFragment L) : F ≤ F.boolClosure :=
  fun _ hφ ↦ ClosureMem.of_mem (Or.inl hφ)

theorem neg_mem_boolClosure {F : MSFragment L} {φ : L.MSSentence} (hφ : φ ∈ F) :
    ∼φ ∈ F.boolClosure :=
  ClosureMem.of_mem (Or.inr ⟨φ, hφ, rfl⟩)

/-- Quantifier-free sentence fragment `{ φ : L.MSSentence | φ.IsQF }`. -/
def qf (L : MSLanguage.{u, v, w} S) : MSFragment L where
  carrier := { φ | φ.IsQF }
  top_mem' := by simp [MSBoundedFormula.isQF_iff]
  bot_mem' := by simp [MSBoundedFormula.isQF_iff]
  inf_mem' {φ ψ} h₁ h₂ := by
    change φ.IsQF at h₁
    change ψ.IsQF at h₂
    change (φ ⊓ ψ).IsQF
    rw [MSBoundedFormula.isQF_iff] at h₁ h₂ ⊢
    simp [MSBoundedFormula.isQFBool_inf, h₁, h₂]
  sup_mem' {φ ψ} h₁ h₂ := by
    change φ.IsQF at h₁
    change ψ.IsQF at h₂
    change (φ ⊔ ψ).IsQF
    rw [MSBoundedFormula.isQF_iff] at h₁ h₂ ⊢
    simp [MSBoundedFormula.isQFBool_sup, h₁, h₂]

@[simp, grind =] theorem mem_qf_iff {φ : L.MSSentence} : φ ∈ qf L ↔ φ.IsQF := Iff.rfl

end MSFragment

/-- Strict prenex existential bounded formulas with at most `n` leading existential quantifiers. -/
inductive MSBoundedFormula.IsPrenexExistentialBounded {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} : ℕ → ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Any quantifier-free bounded formula has `≤ n` existential quantifiers. -/
  | of_isQF {n Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) :
      IsPrenexExistentialBounded n φ
  /-- Prefixing `ex s` increases the quantifier bound by `1`. -/
  | ex {n Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : IsPrenexExistentialBounded n φ) :
      IsPrenexExistentialBounded (n + 1) (φ.ex s)

/-- Strict prenex universal bounded formulas with at most `n` leading universal quantifiers. -/
inductive MSBoundedFormula.IsPrenexUniversalBounded {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} : ℕ → ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Any quantifier-free bounded formula has `≤ n` universal quantifiers. -/
  | of_isQF {n Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) :
      IsPrenexUniversalBounded n φ
  /-- Prefixing `all s` increases the quantifier bound by `1`. -/
  | all {n Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : IsPrenexUniversalBounded n φ) :
      IsPrenexUniversalBounded (n + 1) (φ.all s)

theorem MSBoundedFormula.IsPrenexExistentialBounded.mono {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} {m n : ℕ} (hmn : m ≤ n) {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexExistentialBounded m) : φ.IsPrenexExistentialBounded n := by
  induction h generalizing n with
  | of_isQF hqf => exact .of_isQF hqf
  | ex s _ ih =>
    cases n with
    | zero => omega
    | succ n' => exact .ex s (ih (by omega))

theorem MSBoundedFormula.IsPrenexUniversalBounded.mono {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} {m n : ℕ} (hmn : m ≤ n) {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexUniversalBounded m) : φ.IsPrenexUniversalBounded n := by
  induction h generalizing n with
  | of_isQF hqf => exact .of_isQF hqf
  | all s _ ih =>
    cases n with
    | zero => omega
    | succ n' => exact .all s (ih (by omega))

theorem MSBoundedFormula.IsPrenexExistentialBounded.toIsPrenexExistential
    {L : MSLanguage.{u, v, w} S} {α : S → Type*} {n : ℕ} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexExistentialBounded n) :
    φ.IsPrenexExistential := by
  induction h with
  | of_isQF hqf => exact .of_isQF hqf
  | ex s _ ih => exact .ex s ih

theorem MSBoundedFormula.IsPrenexUniversalBounded.toIsPrenexUniversal
    {L : MSLanguage.{u, v, w} S} {α : S → Type*} {n : ℕ} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexUniversalBounded n) :
    φ.IsPrenexUniversal := by
  induction h with
  | of_isQF hqf => exact .of_isQF hqf
  | all s _ ih => exact .all s ih

theorem MSBoundedFormula.isPrenexExistential_iff_exists_bounded {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsPrenexExistential ↔ ∃ n : ℕ, φ.IsPrenexExistentialBounded n := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.toIsPrenexExistential⟩
  induction h with
  | of_isQF hqf => exact ⟨0, .of_isQF hqf⟩
  | ex s _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .ex s hn⟩

theorem MSBoundedFormula.isPrenexUniversal_iff_exists_bounded {L : MSLanguage.{u, v, w} S}
    {α : S → Type*} {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsPrenexUniversal ↔ ∃ n : ℕ, φ.IsPrenexUniversalBounded n := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.toIsPrenexUniversal⟩
  induction h with
  | of_isQF hqf => exact ⟨0, .of_isQF hqf⟩
  | all s _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .all s hn⟩

namespace MSFragment

/-- The existential sentence fragment `Sent_∃(L)`, generated as a fragment by prenex existential
`L`-sentences. -/
def existential (L : MSLanguage.{u, v, w} S) : MSFragment L :=
  closure { φ : L.MSSentence | φ.IsPrenexExistential }

/-- The bounded existential sentence fragment `Sent_{∃_n}(L)`, generated as a fragment by prenex
existential `L`-sentences with at most `n` quantifiers. -/
def existentialBounded (L : MSLanguage.{u, v, w} S) (n : ℕ) : MSFragment L :=
  closure { φ : L.MSSentence | φ.IsPrenexExistentialBounded n }

/-- The universal sentence fragment `Sent_∀(L)`, generated as a fragment by prenex universal
`L`-sentences. -/
def universal (L : MSLanguage.{u, v, w} S) : MSFragment L :=
  closure { φ : L.MSSentence | φ.IsPrenexUniversal }

/-- The bounded universal sentence fragment `Sent_{∀_n}(L)`, generated as a fragment by prenex
universal `L`-sentences with at most `n` quantifiers. -/
def universalBounded (L : MSLanguage.{u, v, w} S) (n : ℕ) : MSFragment L :=
  closure { φ : L.MSSentence | φ.IsPrenexUniversalBounded n }

theorem existentialBounded_mono {L : MSLanguage.{u, v, w} S} {m n : ℕ} (hmn : m ≤ n) :
    existentialBounded L m ≤ existentialBounded L n :=
  closure_mono fun _ h ↦ MSBoundedFormula.IsPrenexExistentialBounded.mono hmn h

theorem universalBounded_mono {L : MSLanguage.{u, v, w} S} {m n : ℕ} (hmn : m ≤ n) :
    universalBounded L m ≤ universalBounded L n :=
  closure_mono fun _ h ↦ MSBoundedFormula.IsPrenexUniversalBounded.mono hmn h

/-- The chain of fragments `existentialBounded L n` has supremum `existential L`. -/
theorem iSup_existentialBounded_eq (L : MSLanguage.{u, v, w} S) :
    (⨆ n : ℕ, existentialBounded L n) = existential L := by
  refine le_antisymm (iSup_le fun n ↦ closure_mono fun φ hφ ↦
    MSBoundedFormula.isPrenexExistential_iff_exists_bounded.mpr ⟨n, hφ⟩) ?_
  refine closure_le fun φ hφ ↦ ?_
  obtain ⟨n, hn⟩ := MSBoundedFormula.isPrenexExistential_iff_exists_bounded.mp hφ
  exact (le_iSup (existentialBounded L) n) (subset_closure _ hn)

/-- Every sentence in `existential L` is an `IsExistential` formula. -/
theorem isExistential_of_mem_existential {L : MSLanguage.{u, v, w} S} {φ : L.MSSentence}
    (hφ : φ ∈ existential L) : φ.IsExistential := by
  have hcm : ClosureMem { ψ : L.MSSentence | ψ.IsPrenexExistential } φ := hφ
  clear hφ
  induction hcm with
  | of_mem hp => exact MSBoundedFormula.IsPrenexExistential.isExistential hp
  | top => exact .top
  | bot => exact .bot
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

end MSFragment

end Fragments

/-! ### 3. Deductive Closure, Relative Completeness, and Fragment Extension Lemma -/

section DeductiveClosure

universe u v w
variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Semantic deductive closure `T^⊢` over nonempty-sort `L`-structures. -/
def MSTheory.consequencesNonempty (T : L.MSTheory) : L.MSTheory :=
  { φ : L.MSSentence | T.ModelsNonempty φ }

@[simp, grind =] lemma MSTheory.mem_consequencesNonempty {T : L.MSTheory} {φ : L.MSSentence} :
    φ ∈ T.consequencesNonempty ↔ T.ModelsNonempty φ := Iff.rfl

/-- Fragment-restricted deductive closure `T_F = T^⊢ ∩ F`. -/
def MSTheory.fragmentConsequences (T : L.MSTheory) (F : Set L.MSSentence) : L.MSTheory :=
  T.consequencesNonempty ∩ F

theorem MSTheory.fragmentConsequences_def (T : L.MSTheory) (F : Set L.MSSentence) :
    T.fragmentConsequences F = T.consequencesNonempty ∩ F := rfl

@[simp, grind =] lemma MSTheory.mem_fragmentConsequences {T : L.MSTheory}
    {F : Set L.MSSentence} {φ : L.MSSentence} :
    φ ∈ T.fragmentConsequences F ↔ T.ModelsNonempty φ ∧ φ ∈ F := Iff.rfl

theorem MSTheory.subset_consequencesNonempty (T : L.MSTheory) : T ⊆ T.consequencesNonempty :=
  fun φ hφ _ _ _ hM ↦ hM φ hφ

theorem MSTheory.consequencesNonempty_mono {T₁ T₂ : L.MSTheory} (h : T₁ ⊆ T₂) :
    T₁.consequencesNonempty ⊆ T₂.consequencesNonempty :=
  fun _ hφ M₀ _ _ hM₀ ↦ hφ M₀ (fun ψ hψ ↦ hM₀ ψ (h hψ))

theorem MSTheory.models_consequencesNonempty_iff {M : MSStruct L} {T : L.MSTheory} :
    M.Models T.consequencesNonempty ↔ M.Models T :=
  ⟨fun h ↦ h.mono T.subset_consequencesNonempty,
   fun h _ hφ ↦ (MSTheory.modelsNonempty_iff_forall_msStruct.mp hφ) M h⟩

@[simp] theorem MSTheory.consequencesNonempty_idem (T : L.MSTheory) :
    T.consequencesNonempty.consequencesNonempty = T.consequencesNonempty := by
  ext φ
  simp only [mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct,
    models_consequencesNonempty_iff]

/-- Fragment model-extension lemma: if `M` models `T_F` for a fragment `F`, then there exists a
nonempty-sort model `N` of `T` such that `Th_F(N) ⊆ Th_F(M)`. -/
theorem MSTheory.exists_msStruct_fragmentTheory_subset {T : L.MSTheory} {F : MSFragment L}
    {M : MSStruct L} (hM : M.Models (T.fragmentConsequences F)) :
    ∃ N : MSStruct L, N.Models T ∧ N.fragmentTheory F ⊆ M.fragmentTheory F := by
  let negM : L.MSTheory := { ψ | ∃ φ ∈ F, ¬ M.Realize φ ∧ ψ = ∼φ }
  suffices hsat : (T ∪ negM).IsSatisfiableNonempty by
    obtain ⟨N, hUN⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hsat
    obtain ⟨hNT, hNneg⟩ := (N.models_union T negM).mp hUN
    refine ⟨N, hNT, fun φ ⟨hNφ, hφF⟩ ↦ ⟨?_, hφF⟩⟩
    by_contra hMφ
    exact hNneg (∼φ) ⟨φ, hφF, hMφ, rfl⟩ hNφ
  rw [MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty]
  intro U hU
  classical
  let A : Finset L.MSSentence :=
    (U.filter (· ∈ negM)).biUnion fun ψ ↦
      if h : ψ ∈ negM then {Classical.choose h} else ∅
  have hAF : ∀ φ ∈ A, φ ∈ F ∧ ¬ M.Realize φ := by
    intro φ hφ
    rcases Finset.mem_biUnion.mp hφ with ⟨ψ, hψU, hψc⟩
    have hψneg : ψ ∈ negM := (Finset.mem_filter.mp hψU).2
    simp only [hψneg, ↓reduceDIte, Finset.mem_singleton] at hψc
    subst hψc
    exact ⟨(Classical.choose_spec hψneg).1, (Classical.choose_spec hψneg).2.1⟩
  let δ : L.MSSentence := MSBoundedFormula.listSup A.toList
  have hδF : δ ∈ F := F.listSup_mem fun φ hφ ↦ (hAF φ (Finset.mem_toList.mp hφ)).1
  have hnotMδ : ¬ M.Realize δ := by
    rw [MSStruct.realize_listSup]
    rintro ⟨φ, hφ, hreal⟩
    exact (hAF φ (Finset.mem_toList.mp hφ)).2 hreal
  have hnotTδ : ¬ T.ModelsNonempty δ := fun hTδ ↦ hnotMδ (hM δ ⟨hTδ, hδF⟩)
  have hsatδ : (T ∪ {∼δ}).IsSatisfiableNonempty := by
    by_contra hunsat
    exact hnotTδ (MSTheory.modelsNonempty_iff_not_isSatisfiableNonempty.mpr hunsat)
  obtain ⟨N, hNU⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hsatδ
  obtain ⟨hNT, hNδ⟩ := (N.models_union T {∼δ}).mp hNU
  have hNnotδ : ¬ N.Realize δ := hNδ (∼δ) rfl
  refine MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mpr ⟨N, fun ψ hψ ↦ ?_⟩
  rcases hU hψ with hψT | hψneg
  · exact hNT ψ hψT
  · have hψspec := Classical.choose_spec hψneg
    have hmemA : Classical.choose hψneg ∈ A := by
      refine Finset.mem_biUnion.mpr ⟨ψ, Finset.mem_filter.mpr ⟨hψ, hψneg⟩, ?_⟩
      simp [hψneg]
    rw [hψspec.2.2]
    change ¬ N.Realize (Classical.choose hψneg)
    intro hreal
    exact hNnotδ (by
      rw [MSStruct.realize_listSup]
      exact ⟨Classical.choose hψneg, Finset.mem_toList.mpr hmemA, hreal⟩)

/-- Relative completeness characterization: for a nonempty-satisfiable theory `T ⊆ F` with
`T = T_F`, there exists a structure `M` with `T = Th_F(M)` if and only if `T` is prime with respect
to disjunctions in `F`. -/
theorem MSTheory.exists_msStruct_fragmentTheory_eq_iff_prime {F : MSFragment L} {T : L.MSTheory}
    (hsub : T ⊆ F) (hclosed : T.fragmentConsequences F = T) (hcons : T.IsSatisfiableNonempty) :
    (∃ M : MSStruct L, M.fragmentTheory F = T) ↔
      ∀ φ ∈ F, ∀ ψ ∈ F, φ ⊔ ψ ∈ T → φ ∈ T ∨ ψ ∈ T := by
  refine ⟨fun ⟨M, hM⟩ φ hφ ψ hψ hsup ↦ ?_, fun hprime ↦ ?_⟩
  · rw [← hM] at hsup ⊢
    rcases (M.realize_sup φ ψ).mp hsup.1 with h₁ | h₂
    · exact Or.inl ⟨h₁, hφ⟩
    · exact Or.inr ⟨h₂, hψ⟩
  · let negComp : L.MSTheory := { χ | ∃ φ ∈ F, φ ∉ T ∧ χ = ∼φ }
    suffices hsat : (T ∪ negComp).IsSatisfiableNonempty by
      obtain ⟨M, hUM⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hsat
      obtain ⟨hMT, hMneg⟩ := (M.models_union T negComp).mp hUM
      refine ⟨M, Set.ext fun φ ↦ ⟨fun ⟨hMφ, hφF⟩ ↦ ?_, fun hφT ↦ ⟨hMT φ hφT, hsub hφT⟩⟩⟩
      by_contra hnotT
      exact hMneg (∼φ) ⟨φ, hφF, hnotT, rfl⟩ hMφ
    rw [MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty]
    intro U hU
    classical
    let A : Finset L.MSSentence :=
      (U.filter (· ∈ negComp)).biUnion fun χ ↦
        if h : χ ∈ negComp then {Classical.choose h} else ∅
    have hAF : ∀ φ ∈ A, φ ∈ F ∧ φ ∉ T := by
      intro φ hφ
      rcases Finset.mem_biUnion.mp hφ with ⟨χ, hχU, hχc⟩
      have hχneg : χ ∈ negComp := (Finset.mem_filter.mp hχU).2
      simp only [hχneg, ↓reduceDIte, Finset.mem_singleton] at hχc
      subst hχc
      exact ⟨(Classical.choose_spec hχneg).1, (Classical.choose_spec hχneg).2.1⟩
    have hlist_not_mem : ∀ l : List L.MSSentence, (∀ φ ∈ l, φ ∈ F ∧ φ ∉ T) →
        MSBoundedFormula.listSup l ∉ T := by
      intro l hl
      induction l with
      | nil =>
        intro hbot
        obtain ⟨M, hM⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hcons
        exact M.not_realize_bot (hM ⊥ hbot)
      | cons φ l ih =>
        intro hsup
        have hφ := hl φ List.mem_cons_self
        have hl' : ∀ ψ ∈ l, ψ ∈ F ∧ ψ ∉ T := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
        have hrestF : MSBoundedFormula.listSup l ∈ F :=
          F.listSup_mem fun ψ hψ ↦ (hl' ψ hψ).1
        rcases hprime φ hφ.1 (MSBoundedFormula.listSup l) hrestF hsup with h₁ | h₂
        · exact hφ.2 h₁
        · exact ih hl' h₂
    let δ : L.MSSentence := MSBoundedFormula.listSup A.toList
    have hδF : δ ∈ F := F.listSup_mem fun φ hφ ↦ (hAF φ (Finset.mem_toList.mp hφ)).1
    have hδnotT : δ ∉ T := hlist_not_mem A.toList fun φ hφ ↦ hAF φ (Finset.mem_toList.mp hφ)
    have hnotMod : ¬ T.ModelsNonempty δ := fun hmod ↦
      hδnotT (hclosed ▸ ⟨hmod, hδF⟩)
    have hsatδ : (T ∪ {∼δ}).IsSatisfiableNonempty := by
      by_contra hunsat
      exact hnotMod (MSTheory.modelsNonempty_iff_not_isSatisfiableNonempty.mpr hunsat)
    obtain ⟨M, hMU⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hsatδ
    obtain ⟨hMT, hMδ⟩ := (M.models_union T {∼δ}).mp hMU
    have hMnotδ : ¬ M.Realize δ := hMδ (∼δ) rfl
    refine MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mpr ⟨M, fun χ hχ ↦ ?_⟩
    rcases hU hχ with hχT | hχneg
    · exact hMT χ hχT
    · have hspec := Classical.choose_spec hχneg
      have hmemA : Classical.choose hχneg ∈ A := by
        refine Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨hχ, hχneg⟩, ?_⟩
        simp [hχneg]
      rw [hspec.2.2]
      change ¬ M.Realize (Classical.choose hχneg)
      intro hreal
      exact hMnotδ (by
        rw [MSStruct.realize_listSup]
        exact ⟨Classical.choose hχneg, Finset.mem_toList.mpr hmemA, hreal⟩)

end DeductiveClosure

/-! ### 4. Contexts, Translations, Bitranslations, and Many-One Reducibility -/

section ContextsAndTranslations

universe u₁ v₁ w₁ u₂ v₂ w₂
variable {S₁ : Type w₁} {S₂ : Type w₂}

/-- An `L`-context `C = (fragment, theory)` pairs a syntactic `L`-fragment with an `L`-theory. -/
structure MSFragTheory (L : MSLanguage.{u₁, v₁, w₁} S₁) where
  /-- Syntactic sentence fragment of the context. -/
  fragment : MSFragment L
  /-- Underlying `L`-theory of the context. -/
  theory : L.MSTheory

namespace MSFragTheory

variable {L : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}

/-- Subcontext ordering: `C₁ ≤ C₂` iff `C₁.fragment ≤ C₂.fragment` and `C₁.theory ⊆ C₂.theory`. -/
instance instPartialOrder : PartialOrder (MSFragTheory L) where
  le C₁ C₂ := C₁.fragment ≤ C₂.fragment ∧ C₁.theory ⊆ C₂.theory
  le_refl _ := ⟨le_rfl, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm := fun ⟨f₁, t₁⟩ ⟨f₂, t₂⟩ h₁₂ h₂₁ ↦ by
    congr
    · exact le_antisymm h₁₂.1 h₂₁.1
    · exact Subset.antisymm h₁₂.2 h₂₁.2

theorem le_iff {C₁ C₂ : MSFragTheory L} :
    C₁ ≤ C₂ ↔ C₁.fragment ≤ C₂.fragment ∧ C₁.theory ⊆ C₂.theory := Iff.rfl

theorem fragment_le {C₁ C₂ : MSFragTheory L} (h : C₁ ≤ C₂) : C₁.fragment ≤ C₂.fragment := h.1

theorem theory_subset {C₁ C₂ : MSFragTheory L} (h : C₁ ≤ C₂) : C₁.theory ⊆ C₂.theory := h.2

/-- Deductive consequence set `(T)_L = T^⊢ ∩ L` of a context `C = (L, T)`. -/
def deductiveSet (C : MSFragTheory L) : L.MSTheory :=
  C.theory.fragmentConsequences C.fragment

theorem deductiveSet_def (C : MSFragTheory L) :
    C.deductiveSet = C.theory.fragmentConsequences C.fragment := rfl

@[simp, grind =] lemma mem_deductiveSet {C : MSFragTheory L} {φ : L.MSSentence} :
    φ ∈ C.deductiveSet ↔ C.theory.ModelsNonempty φ ∧ φ ∈ C.fragment := Iff.rfl

/-- Lindenbaum-Tarski equivalence relation on the fragment subtype `C.fragment` modulo
`C.theory`. -/
def lindenbaumSetoid (C : MSFragTheory L) : Setoid C.fragment where
  r φ ψ := C.theory.ModelsNonempty (φ.1 ⇔ ψ.1)
  iseqv :=
    { refl := fun _ ↦ MSTheory.modelsNonempty_iff_forall_msStruct.mpr fun _ _ ↦ by simp
      symm := fun h ↦ MSTheory.modelsNonempty_iff_forall_msStruct.mpr fun M hM ↦ by
        have h' := (MSTheory.modelsNonempty_iff_forall_msStruct.mp h) M hM
        simp only [MSStruct.realize_iff] at h' ⊢
        exact h'.symm
      trans := fun h₁ h₂ ↦ MSTheory.modelsNonempty_iff_forall_msStruct.mpr fun M hM ↦ by
        have h₁' := (MSTheory.modelsNonempty_iff_forall_msStruct.mp h₁) M hM
        have h₂' := (MSTheory.modelsNonempty_iff_forall_msStruct.mp h₂) M hM
        simp only [MSStruct.realize_iff] at h₁' h₂' ⊢
        exact h₁'.trans h₂' }

/-- A translation from `C₁` to `C₂` is a map `τ : L₁.MSSentence → L₂.MSSentence` mapping
`C₁.fragment` into `C₂.fragment` and preserving and reflecting `ModelsNonempty` on `C₁.fragment`. -/
def IsTranslation (C₁ : MSFragTheory L) (C₂ : MSFragTheory L₂)
    (τ : L.MSSentence → L₂.MSSentence) : Prop :=
  MapsTo τ C₁.fragment C₂.fragment ∧
    ∀ φ ∈ C₁.fragment, C₁.theory.ModelsNonempty φ ↔ C₂.theory.ModelsNonempty (τ φ)

/-- A bitranslation between `C₁` and `C₂` is a pair `(τ₁, τ₂)` of translations whose compositions
preserve every sentence up to equivalence modulo `C₁.theory` and `C₂.theory`. -/
def IsBitranslation (C₁ : MSFragTheory L) (C₂ : MSFragTheory L₂)
    (τ₁ : L.MSSentence → L₂.MSSentence) (τ₂ : L₂.MSSentence → L.MSSentence) : Prop :=
  C₁.IsTranslation C₂ τ₁ ∧ C₂.IsTranslation C₁ τ₂ ∧
    (∀ φ ∈ C₁.fragment, C₁.theory.ModelsNonempty (φ ⇔ τ₂ (τ₁ φ))) ∧
    (∀ ψ ∈ C₂.fragment, C₂.theory.ModelsNonempty (ψ ⇔ τ₁ (τ₂ ψ)))

/-- For any translation `τ` from `C₁` to `C₂`, `C₁.deductiveSet` equals
`C₁.fragment ∩ τ ⁻¹' C₂.deductiveSet`. -/
theorem IsTranslation.preimage_deductiveSet {C₁ : MSFragTheory L} {C₂ : MSFragTheory L₂}
    {τ : L.MSSentence → L₂.MSSentence} (hτ : C₁.IsTranslation C₂ τ) :
    C₁.deductiveSet = (C₁.fragment : Set L.MSSentence) ∩ τ ⁻¹' C₂.deductiveSet := by
  ext φ
  simp only [mem_deductiveSet, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
  exact ⟨fun ⟨hm, hf⟩ ↦ ⟨hf, (hτ.2 φ hf).mp hm, hτ.1 hf⟩,
    fun ⟨hf, hm, _⟩ ↦ ⟨(hτ.2 φ hf).mpr hm, hf⟩⟩

theorem IsBitranslation.symm {C₁ : MSFragTheory L} {C₂ : MSFragTheory L₂}
    {τ₁ : L.MSSentence → L₂.MSSentence} {τ₂ : L₂.MSSentence → L.MSSentence}
    (h : C₁.IsBitranslation C₂ τ₁ τ₂) : C₂.IsBitranslation C₁ τ₂ τ₁ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end MSFragTheory

private lemma primrec_decode₂ (α : Type*) [Primcodable α] : Primrec (Encodable.decode₂ α) := by
  refine (Primrec.option_bind
    (g := fun n (a : α) ↦ if Encodable.encode a = n then some a else none) .decode <|
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
      (Primrec.option_some.comp .snd) (.const none)).of_eq fun n ↦ ?_
  simp only [Encodable.decode₂]
  cases Encodable.decode (α := α) n with | none => rfl | some a => simp [Option.guard]

private lemma computable_decode₂ (α : Type*) [Primcodable α] : Computable (Encodable.decode₂ α) :=
  (primrec_decode₂ α).to_comp

/-- Gödel code set `α(T) ⊆ ℕ` of a set of sentences in an effective multi-sorted language. -/
def godelSet {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] (T : Set L.MSSentence) : Set ℕ :=
  Encodable.encode '' T

theorem mem_godelSet_iff {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] {T : Set L.MSSentence} {n : ℕ} :
    n ∈ godelSet T ↔ ∃ φ ∈ T, Encodable.encode φ = n := Iff.rfl

/-- `Nat.pair 5 0` never lies in the Gödel code set of any set of `L`-sentences. -/
theorem pair_five_zero_not_mem_godelSet {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] (T : Set L.MSSentence) :
    Nat.pair 5 0 ∉ godelSet T := by
  rintro ⟨φ, _, hφ⟩
  have htag : (Encodable.encode φ).unpair.1 ≤ 4 := by
    change φ.encodeClosed.unpair.1 ≤ 4
    cases φ <;> simp
  rw [hφ, Nat.unpair_pair] at htag
  omega

/-- Many-one reducibility `T₁ ≤_m T₂` between sets of sentences in effective multi-sorted
languages via their Gödel code sets in `ℕ`. -/
def TheoryManyOneReducible {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    (T₁ : Set L₁.MSSentence) (T₂ : Set L₂.MSSentence) : Prop :=
  ManyOneReducible (· ∈ godelSet T₁) (· ∈ godelSet T₂)

/-- Many-one equivalence `T₁ ≃_m T₂` between sets of sentences in effective multi-sorted
languages via their Gödel code sets in `ℕ`. -/
def TheoryManyOneEquiv {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    (T₁ : Set L₁.MSSentence) (T₂ : Set L₂.MSSentence) : Prop :=
  ManyOneEquiv (· ∈ godelSet T₁) (· ∈ godelSet T₂)

theorem TheoryManyOneEquiv.refl {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] (T : Set L.MSSentence) :
    TheoryManyOneEquiv T T :=
  manyOneEquiv_refl _

theorem TheoryManyOneEquiv.symm {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence}
    (h : TheoryManyOneEquiv T₁ T₂) : TheoryManyOneEquiv T₂ T₁ :=
  ManyOneEquiv.symm h

theorem TheoryManyOneEquiv.trans {S₁ S₂ S₃ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂] [Primcodable S₃] [DecidableEq S₃]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    {L₃ : MSLanguage.{0, 0, 0} S₃}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂] [EffectiveMSLanguage S₃ L₃]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence} {T₃ : Set L₃.MSSentence}
    (h₁₂ : TheoryManyOneEquiv T₁ T₂) (h₂₃ : TheoryManyOneEquiv T₂ T₃) :
    TheoryManyOneEquiv T₁ T₃ :=
  ManyOneEquiv.trans h₁₂ h₂₃

/-- Unconditional decidability characterization via `godelSet`. -/
theorem computablePred_godelSet_iff {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] (T : Set L.MSSentence) :
    ComputablePred (· ∈ godelSet T) ↔ ComputablePred (· ∈ T) := by
  refine ⟨fun h ↦ ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Computable.encode, fun φ ↦ ?_⟩ h, fun h ↦ ?_⟩
  · simp [godelSet, Encodable.encode_inj]
  · rcases ComputablePred.computable_iff.mp h with ⟨b, hb, hbeq⟩
    refine ComputablePred.computable_iff.mpr
      ⟨fun n ↦ ((Encodable.decode₂ L.MSSentence n).map b).getD false,
       Computable.option_getD
         (Computable.option_map (computable_decode₂ L.MSSentence)
           (hb.comp Computable.snd).to₂)
         (Computable.const false), ?_⟩
    funext n
    apply propext
    dsimp only
    cases hd : Encodable.decode₂ L.MSSentence n with
    | none =>
      simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, iff_false]
      rintro ⟨φ, _, rfl⟩
      simp at hd
    | some φ =>
      have henc : Encodable.encode φ = n := Encodable.decode₂_eq_some.mp hd
      subst henc
      have hbφ : (φ ∈ T) ↔ b φ = true := Eq.to_iff (congrFun hbeq φ)
      simp [godelSet, Encodable.encode_inj, hbφ]

/-- Every computable translation `τ` from `C₁` to `C₂` with computable domain fragment
`C₁.fragment` induces a many-one reduction `C₁.deductiveSet ≤_m C₂.deductiveSet`
unconditionally. -/
theorem MSFragTheory.IsTranslation.theoryManyOneReducible {S₁ S₂ : Type}
    [Primcodable S₁] [DecidableEq S₁] [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂} {τ : L₁.MSSentence → L₂.MSSentence}
    (hτ : C₁.IsTranslation C₂ τ) (hF₁ : ComputablePred (· ∈ C₁.fragment))
    (hcomp : Computable τ) :
    TheoryManyOneReducible C₁.deductiveSet C₂.deductiveSet := by
  rcases ComputablePred.computable_iff.mp hF₁ with ⟨bF, hbF, hbFeq⟩
  let f : ℕ → ℕ := fun n ↦
    Option.casesOn (Encodable.decode₂ L₁.MSSentence n) (Nat.pair 5 0)
      fun φ ↦ if bF φ then Encodable.encode (τ φ) else Nat.pair 5 0
  have hf_comp : Computable f := by
    have hstep : Computable fun p : ℕ × L₁.MSSentence ↦
        if bF p.2 then Encodable.encode (τ p.2) else Nat.pair 5 0 :=
      (Computable.cond (hbF.comp Computable.snd)
        (Computable.encode.comp (hcomp.comp Computable.snd))
        (Computable.const (Nat.pair 5 0))).of_eq fun p ↦ by cases bF p.2 <;> rfl
    exact Computable.option_casesOn (computable_decode₂ L₁.MSSentence)
      (Computable.const (Nat.pair 5 0)) hstep.to₂
  refine ⟨f, hf_comp, fun n ↦ ?_⟩
  dsimp only [f]
  cases hd : Encodable.decode₂ L₁.MSSentence n with
  | none =>
    simp only [pair_five_zero_not_mem_godelSet, iff_false]
    rintro ⟨φ, _, rfl⟩
    simp at hd
  | some φ =>
    have henc : Encodable.encode φ = n := Encodable.decode₂_eq_some.mp hd
    subst henc
    have hbφ : (φ ∈ C₁.fragment) ↔ bF φ = true := Eq.to_iff (congrFun hbFeq φ)
    by_cases hbf : bF φ = true
    · have hφF : φ ∈ C₁.fragment := hbφ.mpr hbf
      simp only [hbf, ↓reduceIte, godelSet, Set.mem_image, Encodable.encode_inj, exists_eq_right,
        MSFragTheory.mem_deductiveSet]
      exact ⟨fun ⟨hm, _⟩ ↦ ⟨(hτ.2 φ hφF).mp hm, hτ.1 hφF⟩,
        fun ⟨hm, _⟩ ↦ ⟨(hτ.2 φ hφF).mpr hm, hφF⟩⟩
    · simp only [hbf, Bool.false_eq_true, ↓reduceIte, pair_five_zero_not_mem_godelSet, iff_false]
      rintro ⟨ψ, hψ, hψeq⟩
      cases Encodable.encode_inj.mp hψeq
      exact hbf (hbφ.mp hψ.2)

/-- Every computable bitranslation between contexts with computable fragments induces a many-one
equivalence `C₁.deductiveSet ≃_m C₂.deductiveSet`. -/
theorem MSFragTheory.IsBitranslation.theoryManyOneEquiv {S₁ S₂ : Type}
    [Primcodable S₁] [DecidableEq S₁] [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂}
    {τ₁ : L₁.MSSentence → L₂.MSSentence} {τ₂ : L₂.MSSentence → L₁.MSSentence}
    (h : C₁.IsBitranslation C₂ τ₁ τ₂)
    (hF₁ : ComputablePred (· ∈ C₁.fragment)) (hF₂ : ComputablePred (· ∈ C₂.fragment))
    (hcomp₁ : Computable τ₁) (hcomp₂ : Computable τ₂) :
    TheoryManyOneEquiv C₁.deductiveSet C₂.deductiveSet :=
  ⟨h.1.theoryManyOneReducible hF₁ hcomp₁, h.2.1.theoryManyOneReducible hF₂ hcomp₂⟩

end ContextsAndTranslations

/-! ### 5. Primitive Recursiveness of Fragment Closure and Bounded Existential Fragments -/

section FragmentComputability
open CodingAux

variable {S : Type} [Primcodable S] [DecidableEq S]
  {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]

private def isQFCodeSF (c : ℕ) : Bool :=
  if h3 : c.unpair.1 = 3 then
    have : c.unpair.2.unpair.1 < c := (unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (unpair_sub_lt (by omega)).2
    isQFCodeSF c.unpair.2.unpair.1 && isQFCodeSF c.unpair.2.unpair.2
  else decide (c.unpair.1 ≠ 4)
termination_by c

private lemma primrec_isQFCodeSF : Primrec isQFCodeSF :=
  primrec_omega isQFCodeSF Primrec.id
    (Primrec.ite (Primrec.eq.comp pTag (.const 3))
      (pCons pP1 (pCons pP2 (.const []))) (.const []))
    (Primrec.ite (Primrec.eq.comp (pTag.comp .fst) (.const 3))
      ((Primrec.dom_bool₂ (· && ·)).comp ((Primrec.list_getD false).comp .snd (.const 0))
        ((Primrec.list_getD false).comp .snd (.const 1)))
      (PrimrecPred.not (Primrec.eq.comp (pTag.comp .fst) (.const 4))).decide)
    (fun c m hm ↦ by
      split_ifs at hm with h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (unpair_sub_lt (by omega)).1
        · exact (unpair_sub_lt (by omega)).2
      · cases hm)
    fun c ↦ by rw [isQFCodeSF]; split_ifs with h3 <;> simp

private lemma isQFCodeSF_encodeClosed {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : isQFCodeSF φ.encodeClosed = true ↔ φ.IsQF := by
  induction φ with
  | imp φ₁ φ₂ ih₁ ih₂ => rw [isQFCodeSF]; simp [ih₁, ih₂, MSBoundedFormula.isQF_iff]
  | _ => rw [isQFCodeSF]; simp [MSBoundedFormula.isQF_iff]

private def unExCodeSF (c : ℕ) : Option ℕ :=
  let a := c.unpair.2.unpair.1; let b := a.unpair.2.unpair.2
  if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 4 ∧
      b.unpair.1 = 3 ∧ b.unpair.2.unpair.2 = 0 then some b.unpair.2.unpair.1 else none

private lemma primrec_unExCodeSF : Primrec unExCodeSF :=
  let pb : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.2) := pP2.comp pP1
  Primrec.ite ((Primrec.eq.comp pTag (.const 3)).and <| (Primrec.eq.comp pP2 (.const 0)).and <|
      (Primrec.eq.comp (pTag.comp pP1) (.const 4)).and <|
      (Primrec.eq.comp (pTag.comp pb) (.const 3)).and (Primrec.eq.comp (pP2.comp pb) (.const 0)))
    (Primrec.option_some.comp (pP1.comp pb)) (.const none)

private lemma unExCodeSF_encodeClosed_none {Γ : List S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : MSBoundedFormula.unEx φ = none) : unExCodeSF φ.encodeClosed = none := by
  cases φ with
  | imp φ₁ φ₂ => cases φ₂ with
    | falsum => cases φ₁ with
      | all s ψ => cases ψ with
        | imp θ χ => cases χ with
          | falsum => change MSBoundedFormula.unEx (θ.ex s) = none at h; simp at h
          | _ => simp [unExCodeSF, pair_succ_ne_zero]
        | _ => simp [unExCodeSF]
      | _ => simp [unExCodeSF]
    | _ => simp [unExCodeSF, pair_succ_ne_zero]
  | _ => simp [unExCodeSF]

private def isExBoundedCode : ℕ → ℕ → Bool
  | 0, c => isQFCodeSF c
  | n + 1, c => isQFCodeSF c || Option.casesOn (unExCodeSF c) false (isExBoundedCode n)

private lemma primrec_isExBoundedCode (n : ℕ) : Primrec (isExBoundedCode n) := by
  induction n with
  | zero => exact primrec_isQFCodeSF
  | succ _ ih =>
    exact (Primrec.dom_bool₂ (· || ·)).comp primrec_isQFCodeSF
      (Primrec.option_casesOn primrec_unExCodeSF (.const false) (Primrec₂.mk (ih.comp .snd)))

omit [Primcodable S] [DecidableEq S] [EffectiveMSLanguage S L] in
private lemma not_isQF_ex {Γ : List S} (s : S)
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)) : ¬ (ψ.ex s).IsQF := Bool.false_ne_true

omit [Primcodable S] [DecidableEq S] [EffectiveMSLanguage S L] in
private lemma isPrenexExistentialBounded_succ_iff {n : ℕ} {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.IsPrenexExistentialBounded (n + 1) ↔
      φ.IsQF ∨ ∃ (s : S) (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)),
        φ = ψ.ex s ∧ ψ.IsPrenexExistentialBounded n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim .of_isQF fun ⟨s, _, hφ, hp⟩ ↦ hφ ▸ .ex s hp⟩
  cases h with
  | of_isQF hq => exact Or.inl hq
  | ex s hp => exact Or.inr ⟨s, _, rfl, hp⟩

private lemma isExBoundedCode_encodeClosed :
    ∀ (n : ℕ) {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ),
      isExBoundedCode n φ.encodeClosed = true ↔ φ.IsPrenexExistentialBounded n
  | 0, _, φ => by
    simp only [isExBoundedCode, isQFCodeSF_encodeClosed]
    exact ⟨.of_isQF, fun h ↦ by cases h with | of_isQF hq => exact hq⟩
  | n + 1, _, φ => by
    rw [isPrenexExistentialBounded_succ_iff]
    cases hun : MSBoundedFormula.unEx φ with
    | none =>
      simp only [isExBoundedCode, unExCodeSF_encodeClosed_none hun, Bool.or_false,
        isQFCodeSF_encodeClosed]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨s, ψ, hφ, _⟩ ↦ by
        subst hφ; simp [MSBoundedFormula.unEx] at hun⟩
    | some x =>
      rcases x with ⟨s, ψ⟩
      have heq := MSBoundedFormula.unEx_eq_some_iff.mp hun
      have hexcode : unExCodeSF φ.encodeClosed = some ψ.encodeClosed := by
        subst heq; simp [unExCodeSF]
      have hnqf : ¬ φ.IsQF := by subst heq; exact not_isQF_ex s ψ
      have hnqf_code : isQFCodeSF φ.encodeClosed = false :=
        Bool.eq_false_iff.mpr fun h ↦ hnqf ((isQFCodeSF_encodeClosed φ).mp h)
      simp only [isExBoundedCode, hnqf_code, hexcode, Bool.false_or, hnqf, false_or]
      rw [isExBoundedCode_encodeClosed n ψ]
      refine ⟨fun h ↦ ⟨s, ψ, heq, h⟩, fun ⟨s', ψ', hφ', hp'⟩ ↦ ?_⟩
      have hun' : MSBoundedFormula.unEx φ = some ⟨s', ψ'⟩ := by subst hφ'; rfl
      rcases Sigma.mk.inj_iff.mp (Option.some.inj (hun.symm.trans hun')) with ⟨rfl, hψ⟩
      cases eq_of_heq hψ; exact hp'

/-- `IsPrenexExistentialBounded n` is primitive recursive on closed bounded formulas for every
`n : ℕ`. -/
theorem primrecPred_isPrenexExistentialBounded (n : ℕ) {Γ : List S} :
    PrimrecPred
      (MSBoundedFormula.IsPrenexExistentialBounded (L := L) (α := fun _ ↦ Empty) n (Γ := Γ)) :=
  (Primrec.eq.comp ((primrec_isExBoundedCode n).comp .encode) (.const true)).of_eq fun φ ↦
    isExBoundedCode_encodeClosed n φ

private lemma encodeClosed_eq_zero_iff {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.encodeClosed = 0 ↔ φ = .falsum := by
  cases φ <;> simp [pair_succ_ne_zero]

private lemma encodeClosed_eq_top_iff (φ : L.MSSentence) :
    φ.encodeClosed = Nat.pair 3 0 ↔ φ = ⊤ := by
  change φ.encodeClosed = Nat.pair 3 0 ↔ φ = MSBoundedFormula.falsum.imp .falsum
  have h0 : (0 : ℕ) ≠ Nat.pair 3 0 := by decide
  cases φ with
  | falsum => simp [h0]
  | equal _ _ | rel _ _ | all _ _ => simp [Nat.pair_eq_pair]
  | imp φ₁ φ₂ =>
    change Nat.pair 3 (Nat.pair φ₁.encodeClosed φ₂.encodeClosed) = Nat.pair 3 0 ↔ _
    have hp0 : Nat.pair φ₁.encodeClosed φ₂.encodeClosed = 0 ↔
        φ₁.encodeClosed = 0 ∧ φ₂.encodeClosed = 0 :=
      Nat.pair_eq_pair (c := 0) (d := 0)
    rw [Nat.pair_eq_pair, hp0, encodeClosed_eq_zero_iff, encodeClosed_eq_zero_iff]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; rfl, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

private def unInfCode (c : ℕ) : Option (ℕ × ℕ) :=
  let a := c.unpair.2.unpair.1; let d := a.unpair.2.unpair.2
  if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 3 ∧
      d.unpair.1 = 3 ∧ d.unpair.2.unpair.2 = 0 then some (a.unpair.2.unpair.1, d.unpair.2.unpair.1)
  else none

private def unSupCode (c : ℕ) : Option (ℕ × ℕ) :=
  let a := c.unpair.2.unpair.1
  if c.unpair.1 = 3 ∧ a.unpair.1 = 3 ∧ a.unpair.2.unpair.2 = 0 then
    some (a.unpair.2.unpair.1, c.unpair.2.unpair.2) else none

private lemma unInfCode_lt {c c₁ c₂ : ℕ} (h : unInfCode c = some (c₁, c₂)) : c₁ < c ∧ c₂ < c := by
  let a := c.unpair.2.unpair.1; let d := a.unpair.2.unpair.2
  have h' : (if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 3 ∧
      d.unpair.1 = 3 ∧ d.unpair.2.unpair.2 = 0 then
      some (a.unpair.2.unpair.1, d.unpair.2.unpair.1) else none) = some (c₁, c₂) := h
  by_cases hc : c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 3 ∧
      d.unpair.1 = 3 ∧ d.unpair.2.unpair.2 = 0
  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
    rw [← h'.1, ← h'.2]
    have ha : a < c := (unpair_sub_lt (by rw [hc.1]; decide)).1
    have hda : d < a := (unpair_sub_lt (by rw [hc.2.2.1]; decide)).2
    exact ⟨lt_trans (unpair_sub_lt (by rw [hc.2.2.1]; decide)).1 ha,
      lt_trans (unpair_sub_lt (by rw [hc.2.2.2.1]; decide)).1 (lt_trans hda ha)⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h'

private lemma unSupCode_lt {c c₁ c₂ : ℕ} (h : unSupCode c = some (c₁, c₂)) : c₁ < c ∧ c₂ < c := by
  let a := c.unpair.2.unpair.1
  have h' : (if c.unpair.1 = 3 ∧ a.unpair.1 = 3 ∧ a.unpair.2.unpair.2 = 0 then
      some (a.unpair.2.unpair.1, c.unpair.2.unpair.2) else none) = some (c₁, c₂) := h
  by_cases hc : c.unpair.1 = 3 ∧ a.unpair.1 = 3 ∧ a.unpair.2.unpair.2 = 0
  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
    rw [← h'.1, ← h'.2]
    have hc_lt := unpair_sub_lt (c := c) (by rw [hc.1]; decide)
    exact ⟨lt_trans (unpair_sub_lt (by rw [hc.2.1]; decide)).1 hc_lt.1, hc_lt.2⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h'

private lemma primrec_unInfCode : Primrec unInfCode :=
  let pd : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.2) := pP2.comp pP1
  Primrec.ite ((Primrec.eq.comp pTag (.const 3)).and <| (Primrec.eq.comp pP2 (.const 0)).and <|
      (Primrec.eq.comp (pTag.comp pP1) (.const 3)).and <|
      (Primrec.eq.comp (pTag.comp pd) (.const 3)).and (Primrec.eq.comp (pP2.comp pd) (.const 0)))
    (Primrec.option_some.comp (Primrec.pair (pP1.comp pP1) (pP1.comp pd))) (.const none)

private lemma primrec_unSupCode : Primrec unSupCode :=
  Primrec.ite ((Primrec.eq.comp pTag (.const 3)).and <|
      (Primrec.eq.comp (pTag.comp pP1) (.const 3)).and (Primrec.eq.comp (pP2.comp pP1) (.const 0)))
    (Primrec.option_some.comp (Primrec.pair (pP1.comp pP1) pP2)) (.const none)

private lemma unInfCode_encodeClosed_eq_some {φ : L.MSSentence} {c₁ c₂ : ℕ}
    (h : unInfCode φ.encodeClosed = some (c₁, c₂)) :
    ∃ ψ₁ ψ₂ : L.MSSentence, φ = ψ₁ ⊓ ψ₂ ∧ ψ₁.encodeClosed = c₁ ∧ ψ₂.encodeClosed = c₂ := by
  let c := φ.encodeClosed; let a := c.unpair.2.unpair.1; let d := a.unpair.2.unpair.2
  have h' : (if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 3 ∧
      d.unpair.1 = 3 ∧ d.unpair.2.unpair.2 = 0 then
      some (a.unpair.2.unpair.1, d.unpair.2.unpair.1) else none) = some (c₁, c₂) := h
  by_cases hc : c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 3 ∧
      d.unpair.1 = 3 ∧ d.unpair.2.unpair.2 = 0
  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
    dsimp only [c, a, d] at hc h'
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ _ => simp at hc
    | imp φ₁ φ₂ =>
      simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair] at hc h'
      cases (encodeClosed_eq_zero_iff φ₂).mp hc.2.1
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | all _ _ => simp at hc
      | imp ψ₁ χ =>
        simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair] at hc h'
        cases χ with
        | falsum | equal _ _ | rel _ _ | all _ _ => simp at hc
        | imp ψ₂ ξ =>
          simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair] at hc h'
          cases (encodeClosed_eq_zero_iff ξ).mp hc.2.2.2.2
          exact ⟨ψ₁, ψ₂, rfl, h'.1, h'.2⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h'

private lemma unSupCode_encodeClosed_eq_some {φ : L.MSSentence} {c₁ c₂ : ℕ}
    (h : unSupCode φ.encodeClosed = some (c₁, c₂)) :
    ∃ ψ₁ ψ₂ : L.MSSentence, φ = ψ₁ ⊔ ψ₂ ∧ ψ₁.encodeClosed = c₁ ∧ ψ₂.encodeClosed = c₂ := by
  let c := φ.encodeClosed; let a := c.unpair.2.unpair.1
  have h' : (if c.unpair.1 = 3 ∧ a.unpair.1 = 3 ∧ a.unpair.2.unpair.2 = 0 then
      some (a.unpair.2.unpair.1, c.unpair.2.unpair.2) else none) = some (c₁, c₂) := h
  by_cases hc : c.unpair.1 = 3 ∧ a.unpair.1 = 3 ∧ a.unpair.2.unpair.2 = 0
  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
    dsimp only [c, a] at hc h'
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ _ => simp at hc
    | imp φ₁ ψ₂ =>
      simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair] at hc h'
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | all _ _ => simp at hc
      | imp ψ₁ ξ =>
        simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair] at hc h'
        cases (encodeClosed_eq_zero_iff ξ).mp hc.2.2
        exact ⟨ψ₁, ψ₂, rfl, h'.1, h'.2⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h'

private lemma unInfCode_getD_lt {c : ℕ} (h : (unInfCode c).isSome = true) :
    ((unInfCode c).getD (0, 0)).1 < c ∧ ((unInfCode c).getD (0, 0)).2 < c := by
  obtain ⟨⟨_, _⟩, hc⟩ := Option.isSome_iff_exists.mp h; rw [hc]; exact unInfCode_lt hc

private lemma unSupCode_getD_lt {c : ℕ} (h : (unSupCode c).isSome = true) :
    ((unSupCode c).getD (0, 0)).1 < c ∧ ((unSupCode c).getD (0, 0)).2 < c := by
  obtain ⟨⟨_, _⟩, hc⟩ := Option.isSome_iff_exists.mp h; rw [hc]; exact unSupCode_lt hc

private def inClosureCode (bCode : ℕ → Bool) (c : ℕ) : Bool :=
  bCode c || decide (c = 0) || decide (c = Nat.pair 3 0) ||
  (if h1 : (unInfCode c).isSome = true then
    have : ((unInfCode c).getD (0, 0)).1 < c := (unInfCode_getD_lt h1).1
    have : ((unInfCode c).getD (0, 0)).2 < c := (unInfCode_getD_lt h1).2
    inClosureCode bCode ((unInfCode c).getD (0, 0)).1 &&
      inClosureCode bCode ((unInfCode c).getD (0, 0)).2
   else false) ||
  (if h2 : (unSupCode c).isSome = true then
    have : ((unSupCode c).getD (0, 0)).1 < c := (unSupCode_getD_lt h2).1
    have : ((unSupCode c).getD (0, 0)).2 < c := (unSupCode_getD_lt h2).2
    inClosureCode bCode ((unSupCode c).getD (0, 0)).1 &&
      inClosureCode bCode ((unSupCode c).getD (0, 0)).2
   else false)
termination_by c

private lemma inClosureCode_eq (bCode : ℕ → Bool) (c : ℕ) :
    inClosureCode bCode c =
      (bCode c || decide (c = 0) || decide (c = Nat.pair 3 0) ||
       Option.casesOn (unInfCode c) false
         (fun p ↦ inClosureCode bCode p.1 && inClosureCode bCode p.2) ||
       Option.casesOn (unSupCode c) false
         (fun p ↦ inClosureCode bCode p.1 && inClosureCode bCode p.2)) := by
  rw [inClosureCode]; split_ifs with h1 h2 <;> dsimp only <;>
    cases hi : unInfCode c <;> cases hs : unSupCode c <;> simp_all

private lemma primrec_inClosureCode {bCode : ℕ → Bool} (hb : Primrec bCode) :
    Primrec (inClosureCode bCode) := by
  let l1 : ℕ → List ℕ := fun c ↦ Option.casesOn (unInfCode c) [] fun p ↦ [p.1, p.2]
  let l2 : ℕ → List ℕ := fun c ↦ Option.casesOn (unSupCode c) [] fun p ↦ [p.1, p.2]
  have hl1 : Primrec l1 := Primrec.option_casesOn primrec_unInfCode (.const [])
    (Primrec₂.mk <| pCons (Primrec.fst.comp .snd) (pCons (Primrec.snd.comp .snd) (.const [])))
  have hl2 : Primrec l2 := Primrec.option_casesOn primrec_unSupCode (.const [])
    (Primrec₂.mk <| pCons (Primrec.fst.comp .snd) (pCons (Primrec.snd.comp .snd) (.const [])))
  let g : ℕ × List Bool → Bool := fun q ↦
    bCode q.1 || decide (q.1 = 0) || decide (q.1 = Nat.pair 3 0) ||
    (if unInfCode q.1 = none then false else (q.2.getD 0 false && q.2.getD 1 false)) ||
    (if unSupCode q.1 = none then false else
      let off := (l1 q.1).length; q.2.getD off false && q.2.getD (off + 1) false)
  have hbBot : Primrec (fun q : ℕ × List Bool ↦ decide (q.1 = 0)) :=
    (Primrec.eq.comp .fst (.const 0)).decide
  have hbTop : Primrec (fun q : ℕ × List Bool ↦ decide (q.1 = Nat.pair 3 0)) :=
    (Primrec.eq.comp .fst (.const (Nat.pair 3 0))).decide
  have hgInf : Primrec (fun q : ℕ × List Bool ↦
      if unInfCode q.1 = none then false else (q.2.getD 0 false && q.2.getD 1 false)) :=
    Primrec.ite (Primrec.eq.comp (primrec_unInfCode.comp .fst) (.const none)) (.const false)
      ((Primrec.dom_bool₂ (· && ·)).comp ((Primrec.list_getD false).comp .snd (.const 0))
        ((Primrec.list_getD false).comp .snd (.const 1)))
  have poff : Primrec (fun q : ℕ × List Bool ↦ (l1 q.1).length) :=
    Primrec.list_length.comp (hl1.comp .fst)
  have hgSup : Primrec (fun q : ℕ × List Bool ↦
      if unSupCode q.1 = none then false else
        let off := (l1 q.1).length; q.2.getD off false && q.2.getD (off + 1) false) :=
    Primrec.ite (Primrec.eq.comp (primrec_unSupCode.comp .fst) (.const none)) (.const false)
      ((Primrec.dom_bool₂ (· && ·)).comp ((Primrec.list_getD false).comp .snd poff)
        ((Primrec.list_getD false).comp .snd (Primrec.succ.comp poff)))
  have hg : Primrec g := (Primrec.dom_bool₂ (· || ·)).comp
    ((Primrec.dom_bool₂ (· || ·)).comp ((Primrec.dom_bool₂ (· || ·)).comp
      ((Primrec.dom_bool₂ (· || ·)).comp (hb.comp .fst) hbBot) hbTop) hgInf) hgSup
  refine primrec_omega (inClosureCode bCode) Primrec.id (Primrec.list_append.comp hl1 hl2) hg
    (fun c m hm ↦ ?_) fun c ↦ ?_
  · simp only [l1, l2, List.mem_append] at hm
    rcases hm with h1 | h2
    · cases hi : unInfCode c with
      | none => simp [hi] at h1
      | some p =>
        rcases p with ⟨c₁, c₂⟩; simp only [hi, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl; · exact (unInfCode_lt hi).1
        · exact (unInfCode_lt hi).2
    · cases hs : unSupCode c with
      | none => simp [hs] at h2
      | some p =>
        rcases p with ⟨c₁, c₂⟩; simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl; · exact (unSupCode_lt hs).1
        · exact (unSupCode_lt hs).2
  · rw [inClosureCode_eq]; dsimp only [g, l1, l2]
    cases hi : unInfCode c <;> cases hs : unSupCode c <;> simp

private lemma inClosureCode_encodeClosed_iff (bP : L.MSSentence → Bool) :
    let bCode : ℕ → Bool := fun c ↦ ((Encodable.decode₂ L.MSSentence c).map bP).getD false
    ∀ φ : L.MSSentence,
      inClosureCode bCode φ.encodeClosed = true ↔
        φ ∈ MSFragment.closure { ψ | bP ψ = true } := by
  intro bCode
  have hbCode : ∀ θ : L.MSSentence, bCode θ.encodeClosed = bP θ := fun θ ↦ by
    change ((Encodable.decode₂ L.MSSentence (Encodable.encode θ)).map bP).getD false = bP θ
    rw [Encodable.decode₂_encode]; rfl
  intro φ; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hstrong : ∀ (m : ℕ) (θ : L.MSSentence), θ.encodeClosed ≤ m →
        inClosureCode bCode θ.encodeClosed = true →
        θ ∈ MSFragment.closure { ψ | bP ψ = true } := by
      intro m; induction m with
      | zero =>
        intro θ hle htr; rw [inClosureCode_eq, hbCode] at htr
        have hni : unInfCode θ.encodeClosed = none := by
          cases hi : unInfCode θ.encodeClosed with
          | none => rfl | some p => have := (unInfCode_lt hi).1; omega
        have hns : unSupCode θ.encodeClosed = none := by
          cases hs : unSupCode θ.encodeClosed with
          | none => rfl | some p => have := (unSupCode_lt hs).1; omega
        rw [hni, hns] at htr
        simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at htr
        rcases htr with (hb | hz) | htop
        · exact MSFragment.subset_closure _ hb
        · rw [(encodeClosed_eq_zero_iff θ).mp hz]; exact (MSFragment.closure _).bot_mem
        · rw [(encodeClosed_eq_top_iff θ).mp htop]; exact (MSFragment.closure _).top_mem
      | succ k ih =>
        intro θ hle htr; rw [inClosureCode_eq, hbCode] at htr
        simp only [Bool.or_eq_true, decide_eq_true_eq] at htr
        rcases htr with (((hb | hz) | htop) | hinf) | hsup
        · exact MSFragment.subset_closure _ hb
        · rw [(encodeClosed_eq_zero_iff θ).mp hz]; exact (MSFragment.closure _).bot_mem
        · rw [(encodeClosed_eq_top_iff θ).mp htop]; exact (MSFragment.closure _).top_mem
        · cases hi : unInfCode θ.encodeClosed with
          | none => rw [hi] at hinf; cases hinf
          | some p =>
            rcases p with ⟨c₁, c₂⟩; rw [hi] at hinf; simp only [Bool.and_eq_true] at hinf
            have ⟨hlt₁, hlt₂⟩ := unInfCode_lt hi
            obtain ⟨ψ₁, ψ₂, rfl, rfl, rfl⟩ := unInfCode_encodeClosed_eq_some hi
            exact (MSFragment.closure _).inf_mem
              (ih ψ₁ (by omega) hinf.1) (ih ψ₂ (by omega) hinf.2)
        · cases hs : unSupCode θ.encodeClosed with
          | none => rw [hs] at hsup; cases hsup
          | some p =>
            rcases p with ⟨c₁, c₂⟩; rw [hs] at hsup; simp only [Bool.and_eq_true] at hsup
            have ⟨hlt₁, hlt₂⟩ := unSupCode_lt hs
            obtain ⟨ψ₁, ψ₂, rfl, rfl, rfl⟩ := unSupCode_encodeClosed_eq_some hs
            exact (MSFragment.closure _).sup_mem
              (ih ψ₁ (by omega) hsup.1) (ih ψ₂ (by omega) hsup.2)
    exact hstrong φ.encodeClosed φ le_rfl h
  · have hcm : MSFragment.ClosureMem { ψ | bP ψ = true } φ := h; clear h
    induction hcm with
    | of_mem hb => rw [inClosureCode_eq, hbCode]; have h' : bP _ = true := hb; simp [h']
    | top =>
      rw [inClosureCode_eq]
      have htop : (⊤ : L.MSSentence).encodeClosed = Nat.pair 3 0 := rfl; simp [htop]
    | bot =>
      rw [inClosureCode_eq]
      have hbot : (⊥ : L.MSSentence).encodeClosed = 0 := rfl; simp [hbot]
    | @inf φ₁ φ₂ _ _ ih₁ ih₂ =>
      rw [inClosureCode_eq]
      have hi : unInfCode (φ₁ ⊓ φ₂).encodeClosed = some (φ₁.encodeClosed, φ₂.encodeClosed) := by
        change unInfCode ((φ₁.imp (φ₂.imp .falsum)).imp .falsum).encodeClosed = _
        simp [unInfCode]
      simp [hi, ih₁, ih₂]
    | @sup φ₁ φ₂ _ _ ih₁ ih₂ =>
      rw [inClosureCode_eq]
      have hs : unSupCode (φ₁ ⊔ φ₂).encodeClosed = some (φ₁.encodeClosed, φ₂.encodeClosed) := by
        change unSupCode ((φ₁.imp .falsum).imp φ₂).encodeClosed = _
        simp [unSupCode]
      simp [hs, ih₁, ih₂]

/-- If `P : Set L.MSSentence` is primitive recursive, then membership in `MSFragment.closure P` is
primitive recursive. -/
theorem MSFragment.primrecPred_mem_closure {P : Set L.MSSentence}
    (hP : PrimrecPred (· ∈ P)) : PrimrecPred (· ∈ MSFragment.closure P) := by
  let _ : DecidablePred (· ∈ P) := Classical.decPred (· ∈ P)
  let bP : L.MSSentence → Bool := fun φ ↦ decide (φ ∈ P)
  let bCode : ℕ → Bool := fun c ↦ ((Encodable.decode₂ L.MSSentence c).map bP).getD false
  have hbCode : Primrec bCode := Primrec.option_getD.comp
    (Primrec.option_map (primrec_decode₂ L.MSSentence) (Primrec₂.mk (hP.decide.comp .snd)))
    (.const false)
  have hset : { ψ : L.MSSentence | bP ψ = true } = P := by ext ψ; simp [bP]
  refine (Primrec.eq.comp ((primrec_inClosureCode hbCode).comp .encode)
      (.const true)).of_eq fun φ ↦ ?_
  change inClosureCode bCode φ.encodeClosed = true ↔ φ ∈ MSFragment.closure P
  rw [inClosureCode_encodeClosed_iff bP φ, hset]

/-- Membership in `MSFragment.existential L` is primitive recursive. -/
theorem MSFragment.primrecPred_mem_existential :
    PrimrecPred (· ∈ MSFragment.existential L) :=
  MSFragment.primrecPred_mem_closure primrecPred_isPrenexExistential

/-- Membership in `MSFragment.existentialBounded L n` is primitive recursive for every `n : ℕ`. -/
theorem MSFragment.primrecPred_mem_existentialBounded (n : ℕ) :
    PrimrecPred (· ∈ MSFragment.existentialBounded L n) :=
  MSFragment.primrecPred_mem_closure (primrecPred_isPrenexExistentialBounded n)

/-- Membership in `MSFragment.existential L` is computable (`ComputablePred`). -/
theorem MSFragment.computablePred_mem_existential :
    ComputablePred (· ∈ MSFragment.existential L) := by
  let _ := Classical.decPred (· ∈ MSFragment.existential L)
  exact ComputablePred.computable_iff.mpr ⟨_, MSFragment.primrecPred_mem_existential.decide.to_comp,
    funext fun _ ↦ propext decide_eq_true_iff.symm⟩

/-- Membership in `MSFragment.existentialBounded L n` is computable (`ComputablePred`) for every
`n : ℕ`. -/
theorem MSFragment.computablePred_mem_existentialBounded (n : ℕ) :
    ComputablePred (· ∈ MSFragment.existentialBounded L n) := by
  let _ := Classical.decPred (· ∈ MSFragment.existentialBounded L n)
  exact ComputablePred.computable_iff.mpr
    ⟨_, (MSFragment.primrecPred_mem_existentialBounded n).decide.to_comp,
      funext fun _ ↦ propext decide_eq_true_iff.symm⟩

end FragmentComputability
end FirstOrder.MSLanguage
