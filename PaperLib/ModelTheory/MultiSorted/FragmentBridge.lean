module

public import PaperLib.ModelTheory.MultiSorted.SyntacticFragment

/-!
# Multi-Sorted Bridges, Interpretations, Eliminations, and Arches

This module develops bridges, fragment and theory extensions, interpretations, eliminations,
surjectivity, monotonicity, weak monotonicity, Prestel-Delzell separation elimination existence,
and arches over multi-sorted first-order contexts (`FirstOrder.MSLanguage.MSFragTheory`).

## Main declarations

- `FirstOrder.MSLanguage.MSBridge`, `FirstOrder.MSLanguage.MSBridge.IsInterpretation`,
  `FirstOrder.MSLanguage.MSBridge.IsElimination`, `FirstOrder.MSLanguage.MSBridge.Extends`,
  `FirstOrder.MSLanguage.MSBridge.IsFragmentExtension`,
  `FirstOrder.MSLanguage.MSBridge.IsTheoryExtension`: bridges, interpretations, eliminations, and
  fragment/theory extensions.
- `FirstOrder.MSLanguage.MSBridge.IsSurjective`, `FirstOrder.MSLanguage.MSBridge.IsMonotone`,
  `FirstOrder.MSLanguage.MSBridge.IsWeaklyMonotone`: surjectivity `(sur)`, monotonicity `(mon)`,
  and weak monotonicity `(wm)`.
- `FirstOrder.MSLanguage.MSBridge.isMonotone_of_isElimination`,
  `FirstOrder.MSLanguage.MSBridge.exists_isElimination_of_isMonotone`: equivalence of eliminations
  and monotonicity in the presence of an interpretation via Prestel-Delzell compactness separation.
- `FirstOrder.MSLanguage.MSArch`,
  `FirstOrder.MSLanguage.MSArch.isBitranslation_of_isSurjective`,
  `FirstOrder.MSLanguage.MSArch.iInter_fragmentConsequences_eq`,
  `FirstOrder.MSLanguage.MSBridge.IsMonotone.boolClosure`,
  `FirstOrder.MSLanguage.MSArch.fragmentConsequences_mono_of_isWeaklyMonotone`: arches,
  bitranslations over extended theories, family intersection commutation, boolean-closure
  monotonicity, and incomplete monotonicity under `(wm)`.
-/

@[expose] public section

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

section BridgesAndArches

universe u₁ v₁ w₁ u₂ v₂ w₂
variable {S₁ : Type w₁} {S₂ : Type w₂}
  {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}

/-- A bridge `B = (C₁, C₂, sigma)` connects an `L₁`-context `C₁` and an `L₂`-context `C₂` via a
structure map `sigma` sending models of `C₂.theory` to models of `C₁.theory`. -/
structure MSBridge (C₁ : MSFragTheory L₁) (C₂ : MSFragTheory L₂) where
  /-- Structure map from nonempty-sort models of `C₂.theory` to nonempty-sort models of
  `C₁.theory`. -/
  sigma : { M : MSStruct L₂ // M.Models C₂.theory } → { N : MSStruct L₁ // N.Models C₁.theory }

namespace MSBridge

variable {C₁ C₁' : MSFragTheory L₁} {C₂ C₂' : MSFragTheory L₂}

/-- Convenience accessor applying `B.sigma` to `M : MSStruct L₂` and `hM : M.Models C₂.theory`. -/
def onModel (B : MSBridge C₁ C₂) (M : MSStruct L₂) (hM : M.Models C₂.theory) : MSStruct L₁ :=
  (B.sigma ⟨M, hM⟩).1

theorem onModel_models (B : MSBridge C₁ C₂) (M : MSStruct L₂) (hM : M.Models C₂.theory) :
    (B.onModel M hM).Models C₁.theory :=
  (B.sigma ⟨M, hM⟩).2

/-- Identity bridge between two `L₁`-contexts `(F₁, T₁)` and `(F₂, T₂)` with `T₁ ⊆ T₂`. -/
def ofSubset {C₁ C₂ : MSFragTheory L₁} (hT : C₁.theory ⊆ C₂.theory) : MSBridge C₁ C₂ where
  sigma M := ⟨M.1, M.2.mono hT⟩

@[simp] lemma ofSubset_onModel {C₁ C₂ : MSFragTheory L₁} (hT : C₁.theory ⊆ C₂.theory)
    (M : MSStruct L₁) (hM : M.Models C₂.theory) :
    (ofSubset hT).onModel M hM = M := rfl

/-- An interpretation for a bridge `B` is a map `ι : L₁.MSSentence → L₂.MSSentence` mapping
`C₁.fragment` into `C₂.fragment` such that `(B.onModel M hM).Realize φ ↔ M.Realize (ι φ)` for all
`φ ∈ C₁.fragment` and `M ⊨ C₂.theory`. -/
def IsInterpretation (B : MSBridge C₁ C₂) (ι : L₁.MSSentence → L₂.MSSentence) : Prop :=
  MapsTo ι C₁.fragment C₂.fragment ∧
    ∀ ⦃φ⦄, φ ∈ C₁.fragment → ∀ (M : MSStruct L₂) (hM : M.Models C₂.theory),
      (B.onModel M hM).Realize φ ↔ M.Realize (ι φ)

/-- An elimination for a bridge `B` is a map `ε : L₂.MSSentence → L₁.MSSentence` mapping
`C₂.fragment` into `C₁.fragment` such that `(B.onModel M hM).Realize (ε ψ) ↔ M.Realize ψ` for all
`ψ ∈ C₂.fragment` and `M ⊨ C₂.theory`. -/
def IsElimination (B : MSBridge C₁ C₂) (ε : L₂.MSSentence → L₁.MSSentence) : Prop :=
  MapsTo ε C₂.fragment C₁.fragment ∧
    ∀ ⦃ψ⦄, ψ ∈ C₂.fragment → ∀ (M : MSStruct L₂) (hM : M.Models C₂.theory),
      (B.onModel M hM).Realize (ε ψ) ↔ M.Realize ψ

/-- Bridge extension `B.Extends B'` (`B ⊑ B'`): `C₁ ≤ C₁'`, `C₂ ≤ C₂'`, and `B'` agrees with `B`
on all models of `C₂'.theory`. -/
def Extends (B : MSBridge C₁ C₂) (B' : MSBridge C₁' C₂') : Prop :=
  ∃ (_ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂'),
    ∀ (M : MSStruct L₂) (hM' : M.Models C₂'.theory),
      B'.onModel M hM' = B.onModel M (hM'.mono (MSFragTheory.theory_subset h₂))

/-- Fragment extension of bridges: `B.Extends B'` with unchanged theories. -/
def IsFragmentExtension (B : MSBridge C₁ C₂) (B' : MSBridge C₁' C₂') : Prop :=
  B.Extends B' ∧ C₁.theory = C₁'.theory ∧ C₂.theory = C₂'.theory

/-- Theory extension of bridges: `B.Extends B'` with unchanged fragments. -/
def IsTheoryExtension (B : MSBridge C₁ C₂) (B' : MSBridge C₁' C₂') : Prop :=
  B.Extends B' ∧ C₁.fragment = C₁'.fragment ∧ C₂.fragment = C₂'.fragment

/-- Fragment-extended bridge obtained by enlarging fragments `C₁.fragment ≤ F₁'` and
`C₂.fragment ≤ F₂'` while keeping the same theories and `sigma`. -/
def fragmentExtend (B : MSBridge C₁ C₂) {F₁' : MSFragment L₁} {F₂' : MSFragment L₂}
    (_ : C₁.fragment ≤ F₁') (_ : C₂.fragment ≤ F₂') :
    MSBridge ⟨F₁', C₁.theory⟩ ⟨F₂', C₂.theory⟩ where
  sigma := B.sigma

theorem isFragmentExtension_fragmentExtend (B : MSBridge C₁ C₂)
    {F₁' : MSFragment L₁} {F₂' : MSFragment L₂}
    (hF₁ : C₁.fragment ≤ F₁') (hF₂ : C₂.fragment ≤ F₂') :
    B.IsFragmentExtension (B.fragmentExtend hF₁ hF₂) :=
  ⟨⟨MSFragTheory.le_iff.mpr ⟨hF₁, Subset.rfl⟩, MSFragTheory.le_iff.mpr ⟨hF₂, Subset.rfl⟩,
    fun _ _ ↦ rfl⟩, rfl, rfl⟩

/-- Restricting an interpretation of a fragment extension back to subfragments. -/
theorem IsInterpretation.goes_down {B : MSBridge C₁ C₂} {B' : MSBridge C₁' C₂'}
    (hext : B.IsFragmentExtension B') {ι : L₁.MSSentence → L₂.MSSentence}
    (hι : B'.IsInterpretation ι) (hmap : MapsTo ι C₁.fragment C₂.fragment) :
    B.IsInterpretation ι := by
  rcases hext with ⟨⟨h₁, _, hsig⟩, _, hT₂⟩
  refine ⟨hmap, fun φ hφ M hM ↦ ?_⟩
  have hM' : M.Models C₂'.theory := hT₂ ▸ hM
  have heq : B'.onModel M hM' = B.onModel M hM := hsig M hM'
  rw [← heq]
  exact hι.2 (MSFragTheory.fragment_le h₁ hφ) M hM'

/-- Restricting an elimination of a fragment extension back to subfragments. -/
theorem IsElimination.goes_down {B : MSBridge C₁ C₂} {B' : MSBridge C₁' C₂'}
    (hext : B.IsFragmentExtension B') {ε : L₂.MSSentence → L₁.MSSentence}
    (hε : B'.IsElimination ε) (hmap : MapsTo ε C₂.fragment C₁.fragment) :
    B.IsElimination ε := by
  rcases hext with ⟨⟨_, h₂, hsig⟩, _, hT₂⟩
  refine ⟨hmap, fun ψ hψ M hM ↦ ?_⟩
  have hM' : M.Models C₂'.theory := hT₂ ▸ hM
  have heq : B'.onModel M hM' = B.onModel M hM := hsig M hM'
  rw [← heq]
  exact hε.2 (MSFragTheory.fragment_le h₂ hψ) M hM'

/-- Theory-extended bridge obtained from `T₁ ⊆ T₁'` and `T₂ ⊆ T₂'` when `sigma` maps models of
`T₂'` into models of `T₁'`. -/
def theoryExtend (B : MSBridge C₁ C₂) {T₁' : L₁.MSTheory} {T₂' : L₂.MSTheory}
    (_ : C₁.theory ⊆ T₁') (hT₂ : C₂.theory ⊆ T₂')
    (hmap : ∀ (M : MSStruct L₂) (hM' : M.Models T₂'), (B.onModel M (hM'.mono hT₂)).Models T₁') :
    MSBridge ⟨C₁.fragment, T₁'⟩ ⟨C₂.fragment, T₂'⟩ where
  sigma M := ⟨B.onModel M.1 (M.2.mono hT₂), hmap M.1 M.2⟩

theorem isTheoryExtension_theoryExtend (B : MSBridge C₁ C₂) {T₁' : L₁.MSTheory}
    {T₂' : L₂.MSTheory} (hT₁ : C₁.theory ⊆ T₁') (hT₂ : C₂.theory ⊆ T₂')
    (hmap : ∀ (M : MSStruct L₂) (hM' : M.Models T₂'), (B.onModel M (hM'.mono hT₂)).Models T₁') :
    B.IsTheoryExtension (B.theoryExtend hT₁ hT₂ hmap) :=
  ⟨⟨MSFragTheory.le_iff.mpr ⟨le_rfl, hT₁⟩, MSFragTheory.le_iff.mpr ⟨le_rfl, hT₂⟩,
    fun _ _ ↦ rfl⟩, rfl, rfl⟩

/-- Lifting an interpretation along a theory extension. -/
theorem IsInterpretation.goes_up {B : MSBridge C₁ C₂} {B' : MSBridge C₁' C₂'}
    (hext : B.IsTheoryExtension B') {ι : L₁.MSSentence → L₂.MSSentence}
    (hι : B.IsInterpretation ι) : B'.IsInterpretation ι := by
  rcases hext with ⟨⟨_, h₂, hsig⟩, hF₁, hF₂⟩
  refine ⟨hF₁ ▸ hF₂ ▸ hι.1, fun φ hφ M hM' ↦ ?_⟩
  rw [hsig M hM']
  exact hι.2 (hF₁ ▸ hφ) M (hM'.mono (MSFragTheory.theory_subset h₂))

/-- Lifting an elimination along a theory extension. -/
theorem IsElimination.goes_up {B : MSBridge C₁ C₂} {B' : MSBridge C₁' C₂'}
    (hext : B.IsTheoryExtension B') {ε : L₂.MSSentence → L₁.MSSentence}
    (hε : B.IsElimination ε) : B'.IsElimination ε := by
  rcases hext with ⟨⟨_, h₂, hsig⟩, hF₁, hF₂⟩
  refine ⟨hF₁ ▸ hF₂ ▸ hε.1, fun ψ hψ M hM' ↦ ?_⟩
  rw [hsig M hM']
  exact hε.2 (hF₂ ▸ hψ) M (hM'.mono (MSFragTheory.theory_subset h₂))

/-- Surjectivity property `(sur)` of a bridge `B`: for every model `N` of `C₁.theory`, there exists
a model `M` of `C₂.theory` with `Th_{F₁}(N) = Th_{F₁}(B.onModel M hM)`. -/
def IsSurjective (B : MSBridge C₁ C₂) : Prop :=
  ∀ (N : MSStruct L₁), N.Models C₁.theory →
    ∃ (M : MSStruct L₂) (hM : M.Models C₂.theory),
      N.fragmentTheory C₁.fragment = (B.onModel M hM).fragmentTheory C₁.fragment

/-- Forward entailment transfer for an interpretation. -/
theorem IsInterpretation.modelsNonempty_imp {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι)
    {φ : L₁.MSSentence} (hφ : φ ∈ C₁.fragment) (hm : C₁.theory.ModelsNonempty φ) :
    C₂.theory.ModelsNonempty (ι φ) := by
  rw [MSTheory.modelsNonempty_iff_forall_msStruct] at hm ⊢
  intro M hM
  exact (hι.2 hφ M hM).mp (hm (B.onModel M hM) (B.onModel_models M hM))

/-- Under `(sur)`, any interpretation `ι` for `B` is a translation from `C₁` to `C₂`. -/
theorem IsInterpretation.isTranslation_of_isSurjective {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι) (hsur : B.IsSurjective) :
    C₁.IsTranslation C₂ ι := by
  refine ⟨hι.1, fun φ hφ ↦ ⟨hι.modelsNonempty_imp hφ, fun hm ↦ ?_⟩⟩
  rw [MSTheory.modelsNonempty_iff_forall_msStruct] at hm ⊢
  intro N hN
  obtain ⟨M, hM, hEq⟩ := hsur N hN
  have hBM : (B.onModel M hM).Realize φ := (hι.2 hφ M hM).mpr (hm M hM)
  have hmem : φ ∈ N.fragmentTheory C₁.fragment := by
    rw [hEq]; exact ⟨hBM, hφ⟩
  exact hmem.1

/-- Forward entailment transfer for an elimination. -/
theorem IsElimination.modelsNonempty_imp {B : MSBridge C₁ C₂}
    {ε : L₂.MSSentence → L₁.MSSentence} (hε : B.IsElimination ε)
    {ψ : L₂.MSSentence} (hψ : ψ ∈ C₂.fragment) (hm : C₁.theory.ModelsNonempty (ε ψ)) :
    C₂.theory.ModelsNonempty ψ := by
  rw [MSTheory.modelsNonempty_iff_forall_msStruct] at hm ⊢
  intro M hM
  exact (hε.2 hψ M hM).mp (hm (B.onModel M hM) (B.onModel_models M hM))

/-- Under `(sur)`, any elimination `ε` for `B` is a translation from `C₂` to `C₁`. -/
theorem IsElimination.isTranslation_of_isSurjective {B : MSBridge C₁ C₂}
    {ε : L₂.MSSentence → L₁.MSSentence} (hε : B.IsElimination ε) (hsur : B.IsSurjective) :
    C₂.IsTranslation C₁ ε := by
  refine ⟨hε.1, fun ψ hψ ↦ ⟨fun hm ↦ ?_, hε.modelsNonempty_imp hψ⟩⟩
  rw [MSTheory.modelsNonempty_iff_forall_msStruct] at hm ⊢
  intro N hN
  obtain ⟨M, hM, hEq⟩ := hsur N hN
  have hBM : (B.onModel M hM).Realize (ε ψ) := (hε.2 hψ M hM).mpr (hm M hM)
  have hmem : ε ψ ∈ N.fragmentTheory C₁.fragment := by
    rw [hEq]; exact ⟨hBM, hε.1 hψ⟩
  exact hmem.1

/-- If `B` has an interpretation `ι`, an elimination `ε`, and satisfies `(sur)`, then `(ι, ε)` is
a bitranslation between `C₁` and `C₂`. -/
theorem isBitranslation_of_isSurjective {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} {ε : L₂.MSSentence → L₁.MSSentence}
    (hι : B.IsInterpretation ι) (hε : B.IsElimination ε) (hsur : B.IsSurjective) :
    C₁.IsBitranslation C₂ ι ε := by
  refine ⟨hι.isTranslation_of_isSurjective hsur, hε.isTranslation_of_isSurjective hsur,
    fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [MSTheory.modelsNonempty_iff_forall_msStruct]
    intro N hN
    obtain ⟨M, hM, hEq⟩ := hsur N hN
    have hNφ : N.Realize φ ↔ (B.onModel M hM).Realize φ := by
      have := Set.ext_iff.mp hEq φ
      simpa [MSStruct.mem_fragmentTheory, hφ] using this
    have hNε : N.Realize (ε (ι φ)) ↔ (B.onModel M hM).Realize (ε (ι φ)) := by
      have := Set.ext_iff.mp hEq (ε (ι φ))
      simpa [MSStruct.mem_fragmentTheory, hε.1 (hι.1 hφ)] using this
    rw [MSStruct.realize_iff, hNφ, hNε, hι.2 hφ M hM, hε.2 (hι.1 hφ) M hM]
  · rw [MSTheory.modelsNonempty_iff_forall_msStruct]
    intro M hM
    rw [MSStruct.realize_iff, ← hε.2 hψ M hM, hι.2 (hε.1 hψ) M hM]

/-- Interpretations commute with conjunction `⊓` modulo `C₂.theory`. -/
theorem IsInterpretation.modelsNonempty_inf {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι)
    {φ φ' : L₁.MSSentence} (hφ : φ ∈ C₁.fragment) (hφ' : φ' ∈ C₁.fragment) :
    C₂.theory.ModelsNonempty (ι (φ ⊓ φ') ⇔ (ι φ ⊓ ι φ')) := by
  rw [MSTheory.modelsNonempty_iff_forall_msStruct]
  intro M hM
  simp only [MSStruct.realize_iff, MSStruct.realize_inf, ← hι.2 (C₁.fragment.inf_mem hφ hφ') M hM,
    ← hι.2 hφ M hM, ← hι.2 hφ' M hM]

/-- Interpretations commute with disjunction `⊔` modulo `C₂.theory`. -/
theorem IsInterpretation.modelsNonempty_sup {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι)
    {φ φ' : L₁.MSSentence} (hφ : φ ∈ C₁.fragment) (hφ' : φ' ∈ C₁.fragment) :
    C₂.theory.ModelsNonempty (ι (φ ⊔ φ') ⇔ (ι φ ⊔ ι φ')) := by
  rw [MSTheory.modelsNonempty_iff_forall_msStruct]
  intro M hM
  simp only [MSStruct.realize_iff, MSStruct.realize_sup, ← hι.2 (C₁.fragment.sup_mem hφ hφ') M hM,
    ← hι.2 hφ M hM, ← hι.2 hφ' M hM]

/-- Monotonicity property `(mon)` of a bridge `B`: inclusion of `F₁`-theories of `sigma`-images
implies inclusion of `F₂`-theories of models of `C₂.theory`. -/
def IsMonotone (B : MSBridge C₁ C₂) : Prop :=
  ∀ (M M' : MSStruct L₂) (hM : M.Models C₂.theory) (hM' : M'.Models C₂.theory),
    (B.onModel M hM).fragmentTheory C₁.fragment ⊆
      (B.onModel M' hM').fragmentTheory C₁.fragment →
    M.fragmentTheory C₂.fragment ⊆ M'.fragmentTheory C₂.fragment

/-- Every bridge admitting an elimination satisfies `(mon)`. -/
theorem isMonotone_of_isElimination {B : MSBridge C₁ C₂}
    {ε : L₂.MSSentence → L₁.MSSentence} (hε : B.IsElimination ε) : B.IsMonotone := by
  intro M M' hM hM' hsub ψ ⟨hMψ, hψF⟩
  have hBM : (B.onModel M hM).Realize (ε ψ) := (hε.2 hψF M hM).mpr hMψ
  have hBM' : (B.onModel M' hM').Realize (ε ψ) := (hsub ⟨hBM, hε.1 hψF⟩).1
  exact ⟨(hε.2 hψF M' hM').mp hBM', hψF⟩

/-- Prestel-Delzell separation theorem for bridges: if `B` admits an interpretation `ι` and
satisfies `(mon)`, then `B` admits an elimination. -/
theorem exists_isElimination_of_isMonotone {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι) (hmon : B.IsMonotone) :
    ∃ ε : L₂.MSSentence → L₁.MSSentence, B.IsElimination ε := by
  classical
  have hex : ∀ ψ ∈ C₂.fragment, ∃ φ ∈ C₁.fragment,
      ∀ (M : MSStruct L₂) (hM : M.Models C₂.theory), M.Realize ψ ↔ M.Realize (ι φ) := by
    intro ψ hψ
    have hstep1 : ∀ (M : MSStruct L₂) (hM : M.Models C₂.theory), M.Realize ψ →
        ∃ β ∈ C₁.fragment, M.Realize (ι β) ∧
          ∀ (M' : MSStruct L₂), M'.Models C₂.theory → M'.Realize (ι β) → M'.Realize ψ := by
      intro M hM hMψ
      let Sα : Set L₁.MSSentence := { α | α ∈ C₁.fragment ∧ (B.onModel M hM).Realize α }
      let imgα : L₂.MSTheory := { χ | ∃ α ∈ Sα, χ = ι α }
      let Δ : L₂.MSTheory := C₂.theory ∪ {∼ψ} ∪ imgα
      have hunsat : ¬ Δ.IsSatisfiableNonempty := by
        rw [MSTheory.isSatisfiableNonempty_iff_exists_msStruct]
        rintro ⟨M', hM'Δ⟩
        obtain ⟨hM'1, hM'α⟩ := (M'.models_union _ _).mp hM'Δ
        obtain ⟨hM'T, hM'nψ⟩ := (M'.models_union _ _).mp hM'1
        have hsub : (B.onModel M hM).fragmentTheory C₁.fragment ⊆
            (B.onModel M' hM'T).fragmentTheory C₁.fragment := by
          intro α ⟨hαM, hαF⟩
          exact ⟨(hι.2 hαF M' hM'T).mpr (hM'α (ι α) ⟨α, ⟨hαF, hαM⟩, rfl⟩), hαF⟩
        exact hM'nψ (∼ψ) rfl (hmon M M' hM hM'T hsub ⟨hMψ, hψ⟩).1
      rw [MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty] at hunsat
      push Not at hunsat
      obtain ⟨U, hU, hUunsat⟩ := hunsat
      let A : Finset L₁.MSSentence :=
        (U.filter (· ∈ imgα)).biUnion fun χ ↦
          if h : χ ∈ imgα then {Classical.choose h} else ∅
      have hAS : ∀ α ∈ A, α ∈ C₁.fragment ∧ (B.onModel M hM).Realize α := by
        intro α hα
        rcases Finset.mem_biUnion.mp hα with ⟨χ, hχU, hχc⟩
        have hχex : χ ∈ imgα := (Finset.mem_filter.mp hχU).2
        simp only [hχex, ↓reduceDIte, Finset.mem_singleton] at hχc
        subst hχc
        exact (Classical.choose_spec hχex).1
      let β : L₁.MSSentence := MSBoundedFormula.listInf A.toList
      have hβF : β ∈ C₁.fragment :=
        C₁.fragment.listInf_mem fun α hα ↦ (hAS α (Finset.mem_toList.mp hα)).1
      have hMβ : (B.onModel M hM).Realize β := by
        rw [MSStruct.realize_listInf]
        intro α hα
        exact (hAS α (Finset.mem_toList.mp hα)).2
      refine ⟨β, hβF, (hι.2 hβF M hM).mp hMβ, fun M' hM'T hM'β ↦ ?_⟩
      by_contra hM'nψ
      have hBM'β : (B.onModel M' hM'T).Realize β := (hι.2 hβF M' hM'T).mpr hM'β
      refine hUunsat (MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mpr ⟨M', fun χ hχ ↦ ?_⟩)
      rcases hU hχ with (hχT | hχnψ) | hχex
      · exact hM'T χ hχT
      · rw [Set.mem_singleton_iff.mp hχnψ]; exact hM'nψ
      · have hspec := Classical.choose_spec hχex
        have hmemA : Classical.choose hχex ∈ A := by
          refine Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨hχ, hχex⟩, ?_⟩
          simp [hχex]
        have hαM' : (B.onModel M' hM'T).Realize (Classical.choose hχex) :=
          (MSStruct.realize_listInf _ _).mp hBM'β _ (Finset.mem_toList.mpr hmemA)
        rw [hspec.2]
        exact (hι.2 hspec.1.1 M' hM'T).mp hαM'
    let Bset : Set L₁.MSSentence :=
      { β | β ∈ C₁.fragment ∧
        ∀ (M' : MSStruct L₂), M'.Models C₂.theory → M'.Realize (ι β) → M'.Realize ψ }
    let negB : L₂.MSTheory := { χ | ∃ β ∈ Bset, χ = ∼(ι β) }
    let Ω : L₂.MSTheory := C₂.theory ∪ {ψ} ∪ negB
    have hΩunsat : ¬ Ω.IsSatisfiableNonempty := by
      rw [MSTheory.isSatisfiableNonempty_iff_exists_msStruct]
      rintro ⟨M, hMΩ⟩
      obtain ⟨hM1, hMneg⟩ := (M.models_union _ _).mp hMΩ
      obtain ⟨hMT, hMψs⟩ := (M.models_union _ _).mp hM1
      obtain ⟨β, hβF, hMβ, hβimp⟩ := hstep1 M hMT (hMψs ψ rfl)
      exact hMneg (∼(ι β)) ⟨β, ⟨hβF, hβimp⟩, rfl⟩ hMβ
    rw [MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty] at hΩunsat
    push Not at hΩunsat
    obtain ⟨V, hV, hVunsat⟩ := hΩunsat
    let D : Finset L₁.MSSentence :=
      (V.filter (· ∈ negB)).biUnion fun χ ↦
        if h : χ ∈ negB then {Classical.choose h} else ∅
    have hDB : ∀ β ∈ D, β ∈ Bset := by
      intro β hβ
      rcases Finset.mem_biUnion.mp hβ with ⟨χ, hχV, hχc⟩
      have hχex : χ ∈ negB := (Finset.mem_filter.mp hχV).2
      simp only [hχex, ↓reduceDIte, Finset.mem_singleton] at hχc
      subst hχc
      exact (Classical.choose_spec hχex).1
    let φ : L₁.MSSentence := MSBoundedFormula.listSup D.toList
    have hφF : φ ∈ C₁.fragment :=
      C₁.fragment.listSup_mem fun β hβ ↦ (hDB β (Finset.mem_toList.mp hβ)).1
    refine ⟨φ, hφF, fun M hMT ↦ ⟨fun hMψ ↦ ?_, fun hMφ ↦ ?_⟩⟩
    · by_contra hMnφ
      have hBMnφ : ¬ (B.onModel M hMT).Realize φ := fun h ↦ hMnφ ((hι.2 hφF M hMT).mp h)
      refine hVunsat (MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mpr ⟨M, fun χ hχ ↦ ?_⟩)
      rcases hV hχ with (hχT | hχψ) | hχex
      · exact hMT χ hχT
      · rw [Set.mem_singleton_iff.mp hχψ]; exact hMψ
      · have hspec := Classical.choose_spec hχex
        have hmemD : Classical.choose hχex ∈ D := by
          refine Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨hχ, hχex⟩, ?_⟩
          simp [hχex]
        rw [hspec.2]
        change ¬ M.Realize (ι (Classical.choose hχex))
        intro hMβ
        exact hBMnφ ((MSStruct.realize_listSup _ _).mpr
          ⟨Classical.choose hχex, Finset.mem_toList.mpr hmemD,
            (hι.2 hspec.1.1 M hMT).mpr hMβ⟩)
    · have hBMφ : (B.onModel M hMT).Realize φ := (hι.2 hφF M hMT).mpr hMφ
      obtain ⟨β, hβl, hBMβ⟩ := (MSStruct.realize_listSup _ _).mp hBMφ
      have hβB := hDB β (Finset.mem_toList.mp hβl)
      exact hβB.2 M hMT ((hι.2 hβB.1 M hMT).mp hBMβ)
  refine ⟨fun ψ ↦ if hψ : ψ ∈ C₂.fragment then Classical.choose (hex ψ hψ) else ⊤, ?_, ?_⟩
  · intro ψ hψ
    have hψ' : ψ ∈ C₂.fragment := hψ
    change (if h : ψ ∈ C₂.fragment then Classical.choose (hex ψ h) else ⊤) ∈ C₁.fragment
    simp only [hψ', ↓reduceDIte]
    exact (Classical.choose_spec (hex ψ hψ')).1
  · intro ψ hψ M hMT
    dsimp only
    simp only [hψ, ↓reduceDIte]
    have hspec := Classical.choose_spec (hex ψ hψ)
    rw [hι.2 hspec.1 M hMT, ← hspec.2 M hMT]

/-- Theory extension of `B` along `R ⊆ C₁.fragment` via an interpretation `ι`: replaces
`C₁.theory` by `C₁.theory ∪ R` and `C₂.theory` by `C₂.theory ∪ ι '' R`. -/
def theoryExtendByImage (B : MSBridge C₁ C₂) {ι : L₁.MSSentence → L₂.MSSentence}
    (hι : B.IsInterpretation ι) {R : L₁.MSTheory} (hR : R ⊆ C₁.fragment) :
    MSBridge ⟨C₁.fragment, C₁.theory ∪ R⟩ ⟨C₂.fragment, C₂.theory ∪ ι '' R⟩ :=
  B.theoryExtend Set.subset_union_left Set.subset_union_left fun M hM' ↦ by
    obtain ⟨hMT, hMR⟩ := (M.models_union _ _).mp hM'
    refine ((B.onModel M hMT).models_union _ _).mpr ⟨B.onModel_models M hMT, fun φ hφ ↦ ?_⟩
    exact (hι.2 (hR hφ) M hMT).mpr (hMR (ι φ) ⟨φ, hφ, rfl⟩)

/-- Deductive closure equalities for `C₂.theory ∪ ι '' R`. -/
theorem theoryExtendByImage_consequences_eq (B : MSBridge C₁ C₂)
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι)
    {R : L₁.MSTheory} (hR : R ⊆ C₁.fragment) :
    (C₂.theory ∪ ι '' R).consequencesNonempty =
      (C₂.theory ∪ ι '' (R.fragmentConsequences C₁.fragment)).consequencesNonempty ∧
    (C₂.theory ∪ ι '' (R.fragmentConsequences C₁.fragment)).consequencesNonempty =
      (C₂.theory ∪
        ι '' ((C₁.theory ∪ R).fragmentConsequences C₁.fragment)).consequencesNonempty := by
  have h1 : (C₂.theory ∪ ι '' R).consequencesNonempty ⊆
      (C₂.theory ∪ ι '' (R.fragmentConsequences C₁.fragment)).consequencesNonempty :=
    MSTheory.consequencesNonempty_mono (Set.union_subset_union_right _
      (Set.image_mono fun φ hφ ↦ ⟨R.subset_consequencesNonempty hφ, hR hφ⟩))
  have h2 : (C₂.theory ∪ ι '' (R.fragmentConsequences C₁.fragment)).consequencesNonempty ⊆
      (C₂.theory ∪
        ι '' ((C₁.theory ∪ R).fragmentConsequences C₁.fragment)).consequencesNonempty :=
    MSTheory.consequencesNonempty_mono (Set.union_subset_union_right _
      (Set.image_mono fun φ ⟨hm, hf⟩ ↦
        ⟨MSTheory.consequencesNonempty_mono Set.subset_union_right hm, hf⟩))
  have h3 : (C₂.theory ∪
        ι '' ((C₁.theory ∪ R).fragmentConsequences C₁.fragment)).consequencesNonempty ⊆
      (C₂.theory ∪ ι '' R).consequencesNonempty := by
    intro ψ hψ
    rw [MSTheory.mem_consequencesNonempty, MSTheory.modelsNonempty_iff_forall_msStruct] at hψ ⊢
    intro M hMU
    obtain ⟨hMT, _⟩ := (M.models_union _ _).mp hMU
    have hBM : (B.onModel M hMT).Models (C₁.theory ∪ R) :=
      (B.theoryExtendByImage hι hR).onModel_models M hMU
    refine hψ M ((M.models_union _ _).mpr ⟨hMT, ?_⟩)
    rintro _ ⟨φ, ⟨hm, hf⟩, rfl⟩
    exact (hι.2 hf M hMT).mp ((MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) _ hBM)
  exact ⟨Subset.antisymm h1 (h2.trans h3), Subset.antisymm h2 (h3.trans h1)⟩

/-- Preservation of `(sur)` under `theoryExtendByImage`. -/
theorem theoryExtendByImage_isSurjective {B : MSBridge C₁ C₂}
    {ι : L₁.MSSentence → L₂.MSSentence} (hι : B.IsInterpretation ι)
    {R : L₁.MSTheory} (hR : R ⊆ C₁.fragment) (hsur : B.IsSurjective) :
    (B.theoryExtendByImage hι hR).IsSurjective := by
  intro N hNU
  obtain ⟨hNT, hNR⟩ := (N.models_union _ _).mp hNU
  obtain ⟨M, hMT, hEq⟩ := hsur N hNT
  have hMU : M.Models (C₂.theory ∪ ι '' R) := by
    refine (M.models_union _ _).mpr ⟨hMT, ?_⟩
    rintro _ ⟨φ, hφR, rfl⟩
    have hmem : φ ∈ (B.onModel M hMT).fragmentTheory C₁.fragment := by
      rw [← hEq]; exact ⟨hNR φ hφR, hR hφR⟩
    exact (hι.2 (hR hφR) M hMT).mp hmem.1
  exact ⟨M, hMU, hEq⟩

/-- Boolean closure of a bridge `B`: replaces `C₁.fragment` and `C₂.fragment` by their boolean
fragment closures `boolClosure`. -/
def boolClosure (B : MSBridge C₁ C₂) :
    MSBridge ⟨C₁.fragment.boolClosure, C₁.theory⟩ ⟨C₂.fragment.boolClosure, C₂.theory⟩ :=
  B.fragmentExtend C₁.fragment.le_boolClosure C₂.fragment.le_boolClosure

/-- Monotonicity `(mon)` lifts from `B` to `B.boolClosure`. -/
theorem IsMonotone.boolClosure {B : MSBridge C₁ C₂} (hmon : B.IsMonotone) :
    B.boolClosure.IsMonotone := by
  intro M M' hM hM' hsub
  have hfwd : (B.onModel M hM).fragmentTheory C₁.fragment ⊆
      (B.onModel M' hM').fragmentTheory C₁.fragment :=
    fun φ ⟨hreal, hφ⟩ ↦ ⟨(hsub ⟨hreal, C₁.fragment.le_boolClosure hφ⟩).1, hφ⟩
  have hbwd : (B.onModel M' hM').fragmentTheory C₁.fragment ⊆
      (B.onModel M hM).fragmentTheory C₁.fragment := by
    intro φ ⟨hreal', hφ⟩
    refine ⟨?_, hφ⟩
    by_contra hnot
    have hneg : (B.onModel M' hM').Realize (∼φ) :=
      (hsub ⟨hnot, C₁.fragment.neg_mem_boolClosure hφ⟩).1
    exact hneg hreal'
  have hMsub1 := hmon M M' hM hM' hfwd
  have hMsub2 := hmon M' M hM' hM hbwd
  intro ψ ⟨hMψ, hψB⟩
  refine ⟨?_, hψB⟩
  have hcm : MSFragment.ClosureMem ((C₂.fragment : Set L₂.MSSentence) ∪
      MSFragment.negSet C₂.fragment) ψ := hψB
  clear hψB
  change M.Realize ψ at hMψ
  change M'.Realize ψ
  induction hcm with
  | of_mem hu =>
    rcases hu with hψF | ⟨χ, hχF, rfl⟩
    · exact (hMsub1 ⟨hMψ, hψF⟩).1
    · change ¬ M.Realize χ at hMψ
      change ¬ M'.Realize χ
      exact fun hM'χ ↦ hMψ (hMsub2 ⟨hM'χ, hχF⟩).1
  | top => exact M'.realize_top
  | bot => exact False.elim (M.not_realize_bot hMψ)
  | inf _ _ ih₁ ih₂ =>
    rcases (M.realize_inf _ _).mp hMψ with ⟨h₁, h₂⟩
    exact (M'.realize_inf _ _).mpr ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ =>
    rcases (M.realize_sup _ _).mp hMψ with h₁ | h₂
    · exact (M'.realize_sup _ _).mpr (Or.inl (ih₁ h₁))
    · exact (M'.realize_sup _ _).mpr (Or.inr (ih₂ h₂))

/-- Weak monotonicity `(wm)` of a fragment extension `B ⊑ B_hat`: if `Th_{F₁}(N) ⊆ Th_{F₁}(σ M)`,
then there exists `M' ⊨ T₂` with `Th_{\hat{F}₁}(σ M') = Th_{\hat{F}₁}(N)` and
`Th_{F₂}(M') ⊆ Th_{F₂}(M)`. -/
def IsWeaklyMonotone (B : MSBridge C₁ C₂) (B_hat : MSBridge C₁' C₂') : Prop :=
  ∀ (M : MSStruct L₂) (hM : M.Models C₂.theory) (N : MSStruct L₁), N.Models C₁.theory →
    N.fragmentTheory C₁.fragment ⊆ (B.onModel M hM).fragmentTheory C₁.fragment →
    ∃ (M' : MSStruct L₂) (hM' : M'.Models C₂'.theory),
      M'.Models C₂.theory ∧
      (B_hat.onModel M' hM').fragmentTheory C₁'.fragment = N.fragmentTheory C₁'.fragment ∧
      M'.fragmentTheory C₂.fragment ⊆ M.fragmentTheory C₂.fragment

/-- If `B ⊑ B_hat` is a fragment extension, `B_hat` satisfies `(sur)`, and `B` satisfies `(mon)`,
then `(B, B_hat)` satisfies `(wm)`. -/
theorem isWeaklyMonotone_of_isSurjective_of_isMonotone {B : MSBridge C₁ C₂}
    {B_hat : MSBridge C₁' C₂'} (hext : B.IsFragmentExtension B_hat)
    (hsur : B_hat.IsSurjective) (hmon : B.IsMonotone) :
    B.IsWeaklyMonotone B_hat := by
  rcases hext with ⟨⟨h₁, _, hsig⟩, hT₁, hT₂⟩
  intro M hM N hN hsub
  obtain ⟨M', hM', hEq⟩ := hsur N (hT₁ ▸ hN)
  have hM'₀ : M'.Models C₂.theory := hT₂ ▸ hM'
  have hBM' : B_hat.onModel M' hM' = B.onModel M' hM'₀ := hsig M' hM'
  have hsub' : (B.onModel M' hM'₀).fragmentTheory C₁.fragment ⊆
      (B.onModel M hM).fragmentTheory C₁.fragment := by
    intro φ ⟨hreal, hφ⟩
    have hNφ : N.Realize φ := by
      have hmem : φ ∈ N.fragmentTheory C₁'.fragment := by
        rw [hEq, hBM']
        exact ⟨hreal, MSFragTheory.fragment_le h₁ hφ⟩
      exact hmem.1
    exact hsub ⟨hNφ, hφ⟩
  exact ⟨M', hM', hM'₀, hEq.symm, hmon M' M hM'₀ hM hsub'⟩

end MSBridge

/-- An arch `MSArch B B_hat ι` packages a fragment extension `B ⊑ B_hat` together with an
interpretation `ι` for `B_hat` that also maps `C₁.fragment` into `C₂.fragment` (and hence is an
interpretation for `B`). -/
structure MSArch {C₁ C₁' : MSFragTheory L₁} {C₂ C₂' : MSFragTheory L₂}
    (B : MSBridge C₁ C₂) (B_hat : MSBridge C₁' C₂') (ι : L₁.MSSentence → L₂.MSSentence) :
    Prop where
  /-- `B ⊑ B_hat` is a fragment extension. -/
  isFragmentExtension : B.IsFragmentExtension B_hat
  /-- `ι` is an interpretation for `B_hat`. -/
  isInterpretation_hat : B_hat.IsInterpretation ι
  /-- `ι` maps the smaller fragment `C₁.fragment` into `C₂.fragment`. -/
  mapsTo_base : MapsTo ι C₁.fragment C₂.fragment

namespace MSArch

variable {C₁ C₁' : MSFragTheory L₁} {C₂ C₂' : MSFragTheory L₂}
  {B : MSBridge C₁ C₂} {B_hat : MSBridge C₁' C₂'} {ι : L₁.MSSentence → L₂.MSSentence}

/-- In any arch `MSArch B B_hat ι`, `ι` is also an interpretation for `B`. -/
theorem isInterpretation_base (hA : MSArch B B_hat ι) : B.IsInterpretation ι :=
  hA.isInterpretation_hat.goes_down hA.isFragmentExtension hA.mapsTo_base

/-- Arch bitranslation theorem: if `MSArch B B_hat ι` has an elimination `ε` on `B` and `B_hat`
satisfies `(sur)`, then for every `R ⊆ C₁'.fragment`, `(ι, ε)` is a bitranslation between
`(C₁.fragment, C₁.theory ∪ R)` and `(C₂.fragment, C₂.theory ∪ ι '' R)`. -/
theorem isBitranslation_of_isSurjective (hA : MSArch B B_hat ι)
    {ε : L₂.MSSentence → L₁.MSSentence} (hε : B.IsElimination ε)
    (hsur : B_hat.IsSurjective) {R : L₁.MSTheory} (hR : R ⊆ C₁'.fragment) :
    MSFragTheory.IsBitranslation ⟨C₁.fragment, C₁.theory ∪ R⟩
      ⟨C₂.fragment, C₂.theory ∪ ι '' R⟩ ι ε := by
  rcases hA.isFragmentExtension with ⟨⟨h₁, _, hsig⟩, hT₁, hT₂⟩
  have hmapR : ∀ (M : MSStruct L₂) (hM' : M.Models (C₂.theory ∪ ι '' R)),
      (B.onModel M (hM'.mono Set.subset_union_left)).Models (C₁.theory ∪ R) := by
    intro M hM'
    have hM'_hat : M.Models (C₂'.theory ∪ ι '' R) := by rwa [← hT₂]
    have hBM_hat := (B_hat.theoryExtendByImage hA.isInterpretation_hat hR).onModel_models M hM'_hat
    have heq : (B_hat.theoryExtendByImage hA.isInterpretation_hat hR).onModel M hM'_hat =
        B.onModel M (hM'.mono Set.subset_union_left) :=
      hsig M (hM'_hat.mono Set.subset_union_left)
    rw [heq, ← hT₁] at hBM_hat
    exact hBM_hat
  let BR := B.theoryExtend (Set.subset_union_left (t := R))
    (Set.subset_union_left (t := ι '' R)) hmapR
  have hextBR : B.IsTheoryExtension BR :=
    B.isTheoryExtension_theoryExtend _ _ hmapR
  have hιBR : BR.IsInterpretation ι := hA.isInterpretation_base.goes_up hextBR
  have hεBR : BR.IsElimination ε := hε.goes_up hextBR
  have hsur_hatR := B_hat.theoryExtendByImage_isSurjective hA.isInterpretation_hat hR hsur
  have hsurBR : BR.IsSurjective := by
    intro N hNR
    obtain ⟨M, hMR_hat, hEq⟩ := hsur_hatR N (by rwa [← hT₁])
    have hMR : M.Models (C₂.theory ∪ ι '' R) := by rwa [hT₂]
    refine ⟨M, hMR, ?_⟩
    ext φ
    simp only [MSStruct.mem_fragmentTheory]
    refine ⟨fun ⟨hNφ, hφF⟩ ↦ ⟨?_, hφF⟩, fun ⟨hBMφ, hφF⟩ ↦ ⟨?_, hφF⟩⟩
    · have hmem : φ ∈ ((B_hat.theoryExtendByImage hA.isInterpretation_hat hR).onModel M
          hMR_hat).fragmentTheory C₁'.fragment := by
        rw [← hEq]; exact ⟨hNφ, MSFragTheory.fragment_le h₁ hφF⟩
      have heq : (B_hat.theoryExtendByImage hA.isInterpretation_hat hR).onModel M hMR_hat =
          BR.onModel M hMR := hsig M (hMR_hat.mono Set.subset_union_left)
      exact heq ▸ hmem.1
    · have heq : (B_hat.theoryExtendByImage hA.isInterpretation_hat hR).onModel M hMR_hat =
          BR.onModel M hMR := hsig M (hMR_hat.mono Set.subset_union_left)
      have hmem : φ ∈ N.fragmentTheory C₁'.fragment := by
        rw [hEq, heq]; exact ⟨hBMφ, MSFragTheory.fragment_le h₁ hφF⟩
      exact hmem.1
  exact MSBridge.isBitranslation_of_isSurjective hιBR hεBR hsurBR

/-- Family intersection theorem for arches: if `B_hat` satisfies `(sur)` and `B` admits an
elimination `ε`, then for every nonempty family `(R_i)_{i : I}` of subsets of `C₁'.fragment`,
`(T₂ ∪ ι(⋂_i (T₁ ∪ R_i)_{F₁}))_{F₂} = (T₂ ∪ ι(⋂_i (T₁ ∪ R_i)_{\hat{F}₁}))_{F₂}
  = ⋂_i (T₂ ∪ ι R_i)_{F₂}`. -/
theorem iInter_fragmentConsequences_eq {I : Type*} [Nonempty I] (hA : MSArch B B_hat ι)
    {ε : L₂.MSSentence → L₁.MSSentence} (hε : B.IsElimination ε)
    (hsur : B_hat.IsSurjective) (R : I → L₁.MSTheory) (hR : ∀ i, R i ⊆ C₁'.fragment) :
    (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁.fragment)).fragmentConsequences
          C₂.fragment =
      (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁'.fragment)).fragmentConsequences
          C₂.fragment ∧
    (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁'.fragment)).fragmentConsequences
          C₂.fragment =
      ⋂ i : I, (C₂.theory ∪ ι '' R i).fragmentConsequences C₂.fragment := by
  rcases hA.isFragmentExtension with ⟨⟨h₁, _, _⟩, hT₁, hT₂⟩
  have hsub12 :
      (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁.fragment)).fragmentConsequences
          C₂.fragment ⊆
      (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁'.fragment)).fragmentConsequences
          C₂.fragment := by
    intro ψ ⟨hm, hf⟩
    have himg : (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁.fragment) ⊆
        ⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁'.fragment :=
      Set.iInter_mono fun i φ hφ ↦ ⟨hφ.1, MSFragTheory.fragment_le h₁ hφ.2⟩
    exact ⟨MSTheory.consequencesNonempty_mono (Set.union_subset_union_right _
      (Set.image_mono himg)) hm, hf⟩
  have hsub23 :
      (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁'.fragment)).fragmentConsequences
          C₂.fragment ⊆
      ⋂ i : I, (C₂.theory ∪ ι '' R i).fragmentConsequences C₂.fragment := by
    intro ψ ⟨hm, hf⟩
    refine Set.mem_iInter.mpr fun i ↦ ⟨?_, hf⟩
    have hconseq := B_hat.theoryExtendByImage_consequences_eq hA.isInterpretation_hat (hR i)
    have hsub_i : C₂.theory ∪
        ι '' (⋂ j : I, (C₁.theory ∪ R j).fragmentConsequences C₁'.fragment) ⊆
      C₂'.theory ∪ ι '' ((C₁'.theory ∪ R i).fragmentConsequences C₁'.fragment) := by
      rw [← hT₁, ← hT₂]
      exact Set.union_subset_union_right _ (Set.image_mono (Set.iInter_subset _ i))
    have hm' : ψ ∈ (C₂'.theory ∪
        ι '' ((C₁'.theory ∪ R i).fragmentConsequences C₁'.fragment)).consequencesNonempty :=
      MSTheory.consequencesNonempty_mono hsub_i hm
    have heq_i : (C₂'.theory ∪
          ι '' ((C₁'.theory ∪ R i).fragmentConsequences C₁'.fragment)).consequencesNonempty =
        (C₂'.theory ∪ ι '' R i).consequencesNonempty :=
      hconseq.2.symm.trans hconseq.1.symm
    rw [heq_i, ← hT₂] at hm'
    exact hm'
  have hsub31 :
      (⋂ i : I, (C₂.theory ∪ ι '' R i).fragmentConsequences C₂.fragment) ⊆
      (C₂.theory ∪
        ι '' (⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁.fragment)).fragmentConsequences
          C₂.fragment := by
    intro ψ hψ
    have ⟨i₀⟩ := ‹Nonempty I›
    have hψF : ψ ∈ C₂.fragment := (Set.mem_iInter.mp hψ i₀).2
    have hεmem : ε ψ ∈ ⋂ i : I, (C₁.theory ∪ R i).fragmentConsequences C₁.fragment := by
      refine Set.mem_iInter.mpr fun i ↦ ⟨?_, hε.1 hψF⟩
      have hbi := hA.isBitranslation_of_isSurjective hε hsur (hR i)
      exact (hbi.2.1.2 ψ hψF).mp (Set.mem_iInter.mp hψ i).1
    refine ⟨?_, hψF⟩
    rw [MSTheory.mem_consequencesNonempty, MSTheory.modelsNonempty_iff_forall_msStruct]
    intro M hMU
    obtain ⟨hMT, hMinter⟩ := (M.models_union _ _).mp hMU
    have hMιε : M.Realize (ι (ε ψ)) := hMinter (ι (ε ψ)) ⟨ε ψ, hεmem, rfl⟩
    have hBMε : (B.onModel M hMT).Realize (ε ψ) :=
      (hA.isInterpretation_base.2 (hε.1 hψF) M hMT).mpr hMιε
    exact (hε.2 hψF M hMT).mp hBMε
  exact ⟨Subset.antisymm hsub12 (hsub23.trans hsub31),
    Subset.antisymm hsub23 (hsub31.trans hsub12)⟩

/-- Incomplete monotonicity under `(wm)`: if `MSArch B B_hat ι` satisfies `(wm)`, then for all
`R, R' ⊆ C₁'.fragment`,
`(T₁ ∪ R)_{F₁} ⊆ (T₁ ∪ R')_{F₁} → (T₂ ∪ ι R)_{F₂} ⊆ (T₂ ∪ ι R')_{F₂}`. -/
theorem fragmentConsequences_mono_of_isWeaklyMonotone (hA : MSArch B B_hat ι)
    (hwm : B.IsWeaklyMonotone B_hat) {R R' : L₁.MSTheory}
    (hR : R ⊆ C₁'.fragment) (hR' : R' ⊆ C₁'.fragment)
    (hsub : (C₁.theory ∪ R).fragmentConsequences C₁.fragment ⊆
      (C₁.theory ∪ R').fragmentConsequences C₁.fragment) :
    (C₂.theory ∪ ι '' R).fragmentConsequences C₂.fragment ⊆
      (C₂.theory ∪ ι '' R').fragmentConsequences C₂.fragment := by
  rcases hA.isFragmentExtension with ⟨⟨_, _, hsig⟩, _, hT₂⟩
  intro ψ ⟨hm, hψF⟩
  refine ⟨MSTheory.modelsNonempty_iff_forall_msStruct.mpr fun M hMR' ↦ ?_, hψF⟩
  obtain ⟨hMT, hMιR'⟩ := (M.models_union _ _).mp hMR'
  have hBMR' : (B.onModel M hMT).Models (C₁.theory ∪ R') := by
    refine ((B.onModel M hMT).models_union _ _).mpr ⟨B.onModel_models M hMT, fun φ hφR' ↦ ?_⟩
    have hM_hat : M.Models C₂'.theory := hT₂ ▸ hMT
    rw [← hsig M hM_hat]
    exact (hA.isInterpretation_hat.2 (hR' hφR') M hM_hat).mpr (hMιR' (ι φ) ⟨φ, hφR', rfl⟩)
  have hBM_R : (B.onModel M hMT).Models ((C₁.theory ∪ R).fragmentConsequences C₁.fragment) := by
    intro φ hφ
    have hφ' := hsub hφ
    exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp hφ'.1) _ hBMR'
  obtain ⟨N, hNTR, hNsub⟩ := MSTheory.exists_msStruct_fragmentTheory_subset hBM_R
  obtain ⟨hNT, hNR⟩ := (N.models_union _ _).mp hNTR
  obtain ⟨M', hM'_hat, hM'₀, hEq_hat, hM'sub⟩ := hwm M hMT N hNT hNsub
  have hM'R : M'.Models (C₂.theory ∪ ι '' R) := by
    refine (M'.models_union _ _).mpr ⟨hM'₀, ?_⟩
    rintro _ ⟨φ, hφR, rfl⟩
    have hmem : φ ∈ (B_hat.onModel M' hM'_hat).fragmentTheory C₁'.fragment := by
      rw [hEq_hat]; exact ⟨hNR φ hφR, hR hφR⟩
    exact (hA.isInterpretation_hat.2 (hR hφR) M' hM'_hat).mp hmem.1
  have hM'ψ : M'.Realize ψ := (MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) M' hM'R
  exact (hM'sub ⟨hM'ψ, hψF⟩).1

end MSArch

end BridgesAndArches

end FirstOrder.MSLanguage
