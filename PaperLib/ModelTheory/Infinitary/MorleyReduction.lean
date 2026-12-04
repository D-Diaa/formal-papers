module

public import TauCeti.ModelTheory.Infinitary.Satisfiability
public import TauCeti.ModelTheory.ModelExistence.Presentation

/-!
# Theory-Level First-Order Morley Presentation, Sharp Necessity Witnesses, and Embedding Reducts

This module develops the theory-level first-order Morley presentation of $L_{\omega_1\omega}$
theories in component-closed fragments, proves the sharp necessity of omitting Morley obstruction
types at both the fragment level and the theory-satisfiability level over `Language.empty` on
nontrivial carriers, and provides the restriction of language-homomorphism embeddings to reducts:

- **Theory-level first-order Morley presentation (`morleyTheoryOf`)**: Given `A : Fragment L` and
  `T : L.Theoryω` whose sentences lie in `A`, `PaperLib.FirstOrder.Language.morleyTheoryOf`
  adjoins the universal closures `(morleyAtom A φ _).alls` for `φ ∈ T` to `morleyTheory A`. It is
  countable whenever `A` is countable, independent of the cardinality of `L`. An expansion of `M`
  to `morleyize L A` models `morleyTheoryOf A T hT` and omits all `morleyTypes A` if and only if
  it equals `morleyExpansion A M` and `T.Model M`
  (`PaperLib.FirstOrder.Language.model_morleyTheoryOf_and_omitsType_iff`), reducing modelhood and
  satisfiability of `T` to finitary first-order modelhood and type omission
  (`PaperLib.FirstOrder.Language.Theoryω.model_iff_exists_model_morleyTheoryOf_omitsType`,
  `PaperLib.FirstOrder.Language.Theoryω.isSatisfiable_iff_exists_model_morleyTheoryOf_omitsType`).
- **Indispensability of omitting `morleyTypes`**: On `Fin 2` (`Nontrivial (Fin 2)`) over
  `Language.empty`:
  1. For `iInfTopSentence = ⋀_{k : ℕ} ⊤` and `A = Fragment.ofSentence iInfTopSentence`,
     `PaperLib.FirstOrder.Language.nonCanonicalMorleyStructure` models `morleyTheory A` while
     failing to omit `morleyInfType` and differing from `morleyExpansion A (Fin 2)`
     (`PaperLib.FirstOrder.Language.exists_nontrivial_model_morleyTheory_ne_morleyExpansion`).
  2. For `iSupBotSentence = ⋁_{k : ℕ} ⊥` and `A = Fragment.ofSentence iSupBotSentence`
     (`{⟨0, iSupBotSentence⟩, ⟨0, ⊥⟩}`), `{iSupBotSentence}` is unsatisfiable in
     `L_{ω₁ω}` yet `PaperLib.FirstOrder.Language.nonCanonicalMorleySupStructure` expands
     `Language.emptyStructure`, models `morleyTheoryOf A {iSupBotSentence} _`, fails to omit
     `morleySupType`, and differs from `morleyExpansion A (Fin 2)`
     (`PaperLib.FirstOrder.Language.exists_nontrivial_model_morleyTheoryOf_unsatisfiable`).
- **Reducts of embeddings (`LHom.embeddingReduct`)**: Any `L'`-embedding between structures
  expanding `L`-structures along `ϕ : L →ᴸ L'` restricts to an `L`-embedding with the same
  underlying map (`PaperLib.FirstOrder.Language.LHom.embeddingReduct`).

## Main definitions

- `PaperLib.FirstOrder.Language.morleyTheoryOf`: the augmented first-order Morley theory
  `morleyTheory A` together with `(morleyAtom A φ _).alls` for `φ ∈ T`.
- `PaperLib.FirstOrder.Language.iInfTopSentence`,
  `PaperLib.FirstOrder.Language.nonCanonicalMorleyStructure`: explicit non-canonical expansion
  witnessing the necessity of omitting `morleyInfType` at the fragment level.
- `PaperLib.FirstOrder.Language.iSupBotSentence`,
  `PaperLib.FirstOrder.Language.nonCanonicalMorleySupStructure`: explicit non-canonical expansion
  witnessing the necessity of omitting `morleySupType` at the theory-satisfiability level.
- `PaperLib.FirstOrder.Language.LHom.embeddingReduct`: restriction of an `L'`-embedding along
  `ϕ : L →ᴸ L'` to an `L`-embedding.

## Main results

- `PaperLib.FirstOrder.Language.countable_morleyTheoryOf`: countability of `morleyTheoryOf A T hT`
  for countable fragments `A`.
- `PaperLib.FirstOrder.Language.morleyExpansion_model_morleyTheoryOf_iff`,
  `PaperLib.FirstOrder.Language.model_morleyTheoryOf_and_omitsType_iff`: characterization of
  expansions modeling `morleyTheoryOf A T hT` and omitting `morleyTypes A`.
- `PaperLib.FirstOrder.Language.Theoryω.model_iff_exists_model_morleyTheoryOf_omitsType`,
  `PaperLib.FirstOrder.Language.Theoryω.isSatisfiable_iff_exists_model_morleyTheoryOf_omitsType`:
  reduction of `L_{ω₁ω}` modelhood and satisfiability to finitary first-order modelhood and
  type omission.
- `PaperLib.FirstOrder.Language.exists_nontrivial_model_morleyTheory_ne_morleyExpansion`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_model_morleyTheoryOf_unsatisfiable`: sharp
  indispensability witnesses on `Fin 2`.

## References

- H. J. Keisler, *Model Theory for Infinitary Logic*, North-Holland, 1971,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- M. Morley, *The number of countable models*, J. Symbolic Logic **35** (1970), 14–18,
  `doi:10.1017/s0022481200092173`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511551574`.

## Tags

model theory, infinitary logic, Morleyization, omitting types, language homomorphism
-/

public section

universe u v w w'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Theory-level first-order Morley presentation -/

section MorleyTheoryOf

variable {L : Language.{u, v}}

/-- The **first-order Morley theory of an `L_{ω₁ω}` theory `T` in a fragment `A`**:
`morleyTheory A` together with `(morleyAtom A φ _).alls` naming each sentence `φ ∈ T`. -/
def morleyTheoryOf (A : Fragment L) (T : L.Theoryω)
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (morleyize L A).Theory :=
  morleyTheory A ∪ Set.range fun φ : T ↦ (morleyAtom A φ.1 (hT φ.1 φ.2)).alls

/-- Unfolding equation for `morleyTheoryOf`. -/
theorem morleyTheoryOf_def (A : Fragment L) (T : L.Theoryω)
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    morleyTheoryOf A T hT =
      morleyTheory A ∪ Set.range fun φ : T ↦ (morleyAtom A φ.1 (hT φ.1 φ.2)).alls := by rfl

/-- Membership characterization for `morleyTheoryOf A T hT`. -/
@[grind =]
theorem mem_morleyTheoryOf_iff {A : Fragment L} {T : L.Theoryω}
    {hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A}
    {σ : (morleyize L A).Sentence} :
    σ ∈ morleyTheoryOf A T hT ↔
      σ ∈ morleyTheory A ∨
        ∃ (φ : L.Sentenceω) (hφ : φ ∈ T), (morleyAtom A φ (hT φ hφ)).alls = σ := by
  simp only [morleyTheoryOf_def, Set.mem_union, Set.mem_range, Subtype.exists]

/-- For every `φ ∈ T`, `(morleyAtom A φ _).alls` belongs to `morleyTheoryOf A T hT`. -/
theorem morleyAtom_alls_mem_morleyTheoryOf {A : Fragment L} {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    {φ : L.Sentenceω} (hφ : φ ∈ T) :
    (morleyAtom A φ (hT φ hφ)).alls ∈ morleyTheoryOf A T hT :=
  mem_morleyTheoryOf_iff.2 (Or.inr ⟨φ, hφ, rfl⟩)

/-- The structural Morley theory `morleyTheory A` is contained in `morleyTheoryOf A T hT`. -/
theorem morleyTheory_subset_morleyTheoryOf (A : Fragment L) (T : L.Theoryω)
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    morleyTheory A ⊆ morleyTheoryOf A T hT :=
  Set.subset_union_left

/-- The Morley theory of the empty `L_{ω₁ω}` theory is `morleyTheory A`. -/
@[simp]
theorem morleyTheoryOf_empty (A : Fragment L)
    {hT : ∀ φ ∈ (∅ : L.Theoryω), (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} :
    morleyTheoryOf A ∅ hT = morleyTheory A := by ext; simp [mem_morleyTheoryOf_iff]

/-- The Morley theory of a singleton `{φ}` inserts `(morleyAtom A φ _).alls` into
`morleyTheory A`. -/
@[simp]
theorem morleyTheoryOf_singleton (A : Fragment L) (φ : L.Sentenceω)
    {hT : ∀ ψ ∈ ({φ} : L.Theoryω), (⟨0, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} :
    morleyTheoryOf A {φ} hT =
      insert (morleyAtom A φ (hT φ (Set.mem_singleton φ))).alls (morleyTheory A) := by
  ext; simp [mem_morleyTheoryOf_iff, or_comm, eq_comm]

/-- Inserting a sentence `φ` into `T` inserts `(morleyAtom A φ _).alls` into `morleyTheoryOf`. -/
@[simp]
theorem morleyTheoryOf_insert (A : Fragment L) (φ : L.Sentenceω) (T : L.Theoryω)
    {hT : ∀ ψ ∈ insert φ T, (⟨0, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} :
    morleyTheoryOf A (insert φ T) hT =
      insert (morleyAtom A φ (hT φ (Set.mem_insert φ T))).alls
        (morleyTheoryOf A T fun ψ hψ ↦ hT ψ (Set.mem_insert_of_mem φ hψ)) := by
  ext σ
  simp only [mem_morleyTheoryOf_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨ψ, rfl | hψ, rfl⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨ψ, hψ, rfl⟩)
  · rintro (rfl | h | ⟨ψ, hψ, rfl⟩)
    · exact Or.inr ⟨φ, Or.inl rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨ψ, Or.inr hψ, rfl⟩

/-- `morleyTheoryOf` distributes over binary unions of `L_{ω₁ω}` theories. -/
theorem morleyTheoryOf_union (A : Fragment L) (T₁ T₂ : L.Theoryω)
    {hT : ∀ φ ∈ T₁ ∪ T₂, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} :
    morleyTheoryOf A (T₁ ∪ T₂) hT =
      morleyTheoryOf A T₁ (fun φ hφ ↦ hT φ (Set.mem_union_left T₂ hφ)) ∪
        morleyTheoryOf A T₂ (fun φ hφ ↦ hT φ (Set.mem_union_right T₁ hφ)) := by
  ext σ
  simp only [mem_morleyTheoryOf_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨φ, hφ | hφ, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨φ, hφ, rfl⟩)
    · exact Or.inr (Or.inr ⟨φ, hφ, rfl⟩)
  · rintro ((h | ⟨φ, hφ, rfl⟩) | (h | ⟨φ, hφ, rfl⟩))
    · exact Or.inl h
    · exact Or.inr ⟨φ, Or.inl hφ, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨φ, Or.inr hφ, rfl⟩

/-- `morleyTheoryOf` is monotone in the `L_{ω₁ω}` theory `T`. -/
theorem morleyTheoryOf_mono {A : Fragment L} {T₁ T₂ : L.Theoryω} (hT₁₂ : T₁ ⊆ T₂)
    {hT₁ : ∀ φ ∈ T₁, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A}
    {hT₂ : ∀ φ ∈ T₂, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} :
    morleyTheoryOf A T₁ hT₁ ⊆ morleyTheoryOf A T₂ hT₂ := by
  rintro σ hσ
  rcases mem_morleyTheoryOf_iff.1 hσ with h | ⟨φ, hφ, rfl⟩
  · exact mem_morleyTheoryOf_iff.2 (Or.inl h)
  · exact mem_morleyTheoryOf_iff.2 (Or.inr ⟨φ, hT₁₂ hφ, rfl⟩)

/-- When `A` is countable, `morleyTheoryOf A T hT` is countable, with no cardinality bound on `L`
and no separate countability assumption on `T`. -/
theorem countable_morleyTheoryOf {A : Fragment L}
    (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable)
    {T : L.Theoryω} (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (morleyTheoryOf A T hT).Countable := by
  have hTc : T.Countable :=
    (Fragment.slice_countable hA 0).mono fun φ hφ ↦ Fragment.mem_slice.2 (hT φ hφ)
  have : Countable T := hTc.to_subtype
  rw [morleyTheoryOf_def]
  exact (countable_morleyTheory A hA).union (Set.countable_range _)

/-- A `(morleyize L A)`-structure models `morleyTheoryOf A T hT` iff it models `morleyTheory A`
and satisfies `(morleyAtom A φ _).alls` for every `φ ∈ T`. -/
theorem model_morleyTheoryOf_iff {A : Fragment L} {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    {M : Type w} [S : (morleyize L A).Structure M] :
    M ⊨ morleyTheoryOf A T hT ↔
      M ⊨ morleyTheory A ∧
        ∀ (φ : L.Sentenceω) (hφ : φ ∈ T), M ⊨ (morleyAtom A φ (hT φ hφ)).alls := by
  rw [morleyTheoryOf_def, Theory.model_union_iff]
  refine and_congr_right' ?_
  simp only [Theory.model_iff, Set.mem_range, Subtype.exists, forall_exists_index]
  exact ⟨fun h φ hφ ↦ h _ φ hφ rfl, fun h _ φ hφ hσ ↦ hσ ▸ h φ hφ⟩

/-- In `morleyExpansion A M` (for any universe `w`, empty or nonempty `M`),
`(morleyAtom A φ hφ).alls` holds iff `φ` holds in `M`. -/
theorem realize_morleyAtom_alls_morleyExpansion_iff {A : Fragment L} {φ : L.Sentenceω}
    (hφ : (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) {M : Type w} [L.Structure M] :
    @Sentence.Realize (morleyize L A) M (morleyExpansion (L := L) A M)
      (morleyAtom A φ hφ).alls ↔ SentenceInf.Realize φ M := by
  let := morleyExpansion (L := L) A M
  rw [Sentence.realize_alls, SentenceInf.realize_def, FormulaInf.realize_def]
  refine ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · simpa only [realize_morleyAtom, morleyExpansion_relMap_morleyRel] using h default
  · simpa only [realize_morleyAtom, morleyExpansion_relMap_morleyRel,
      Subsingleton.elim a default] using h

/-- In `morleyExpansion A M`, `M` models `morleyTheoryOf A T hT` if and only if `T.Model M`, for
any universe `w` and any empty or nonempty carrier `M`. -/
theorem morleyExpansion_model_morleyTheoryOf_iff {A : Fragment L} {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    {M : Type w} [L.Structure M] :
    @Theory.Model (morleyize L A) M (morleyExpansion (L := L) A M)
      (morleyTheoryOf A T hT) ↔ T.Model M := by
  let := morleyExpansion (L := L) A M
  rw [model_morleyTheoryOf_iff, Theoryω.model_iff]
  refine ⟨fun ⟨_, h⟩ φ hφ ↦ ?_, fun h ↦ ⟨morleyTheory_model A, fun φ hφ ↦ ?_⟩⟩
  · exact (realize_morleyAtom_alls_morleyExpansion_iff (hT φ hφ)).1 (h φ hφ)
  · exact (realize_morleyAtom_alls_morleyExpansion_iff (hT φ hφ)).2 (h φ hφ)

/-- **Theory-level first-order Morley reduction on expansions.** For any expansion `S` of an
`L`-structure `M` to `morleyize L A`, `S` models `morleyTheoryOf A T hT` and omits every
obstruction type in `morleyTypes A` if and only if `S = morleyExpansion A M` and `M` models `T`. -/
theorem model_morleyTheoryOf_and_omitsType_iff {A : Fragment L} {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    {M : Type w} [L.Structure M] (S : (morleyize L A).Structure M)
    [@LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) M _ S] :
    (@Theory.Model (morleyize L A) M S (morleyTheoryOf A T hT) ∧
      ∀ p ∈ morleyTypes A,
        @OmitsType (morleyize L A) M S p.1 (BoundedFormula.toOmega '' p.2)) ↔
      S = morleyExpansion (L := L) A M ∧ T.Model M := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hM, hO⟩
    let := S
    have hbase : M ⊨ morleyTheory A := hM.mono (morleyTheory_subset_morleyTheoryOf A T hT)
    have hSeq : S = morleyExpansion (L := L) A M :=
      (model_morleyTheory_and_omitsType_iff_eq_morleyExpansion A).1 ⟨hbase, hO⟩
    refine ⟨hSeq, ?_⟩
    subst hSeq
    exact (morleyExpansion_model_morleyTheoryOf_iff hT).1 hM
  · rintro ⟨rfl, hTM⟩
    exact ⟨(morleyExpansion_model_morleyTheoryOf_iff hT).2 hTM,
      fun _ hp ↦ morleyExpansion_omitsType_of_mem_morleyTypes A hp⟩

/-- **Modelhood via first-order Morley presentation.** An `L`-structure `M` (empty or nonempty, in
any universe `w`) models `T` iff it admits an expansion to `morleyize L A` modeling
`morleyTheoryOf A T hT` and omitting every partial type in `morleyTypes A`. -/
theorem Theoryω.model_iff_exists_model_morleyTheoryOf_omitsType {A : Fragment L} {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    {M : Type w} [L.Structure M] :
    T.Model M ↔
      ∃ S : (morleyize L A).Structure M,
        @LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) M _ S ∧
        @Theory.Model (morleyize L A) M S (morleyTheoryOf A T hT) ∧
        ∀ p ∈ morleyTypes A,
          @OmitsType (morleyize L A) M S p.1 (BoundedFormula.toOmega '' p.2) := by
  refine ⟨fun hTM ↦ ⟨morleyExpansion (L := L) A M, isExpansionOn_morleyExpansion,
      (model_morleyTheoryOf_and_omitsType_iff hT _).2 ⟨rfl, hTM⟩⟩, ?_⟩
  rintro ⟨S, he, hM, hO⟩
  let := he
  exact ((model_morleyTheoryOf_and_omitsType_iff hT S).1 ⟨hM, hO⟩).2

/-- **Satisfiability via first-order Morley presentation.** An `L_{ω₁ω}` theory `T` in `A` is
satisfiable iff `morleyTheoryOf A T hT` has a nonempty model in `Type (max u v)` omitting every
partial type in `morleyTypes A`. -/
theorem Theoryω.isSatisfiable_iff_exists_model_morleyTheoryOf_omitsType {A : Fragment L}
    {T : L.Theoryω} (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    T.IsSatisfiable ↔
      ∃ (M : Type (max u v)) (S : (morleyize L A).Structure M),
        Nonempty M ∧
        @Theory.Model (morleyize L A) M S (morleyTheoryOf A T hT) ∧
        ∀ p ∈ morleyTypes A,
          @OmitsType (morleyize L A) M S p.1 (BoundedFormula.toOmega '' p.2) := by
  rw [Theoryω.isSatisfiable_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, _, hne, hTM⟩
    obtain ⟨S, -, hM, hO⟩ := (Theoryω.model_iff_exists_model_morleyTheoryOf_omitsType hT).1 hTM
    exact ⟨M, S, hne, hM, hO⟩
  · rintro ⟨M, S, hne, hM, hO⟩
    let R : L.Structure M := @LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) M S
    let : L.Structure M := R
    have he : @LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) M R S :=
      @LHom.isExpansionOn_reduct L (morleyize L A) (lhomMorleyize (L := L) A) M S
    exact ⟨M, R, hne,
      (Theoryω.model_iff_exists_model_morleyTheoryOf_omitsType hT).2 ⟨S, he, hM, hO⟩⟩

end MorleyTheoryOf

/-! ### Sharp necessity counterexamples for omitting `morleyTypes` -/

section Counterexample

/-- The countable conjunction sentence `⋀_{k : ℕ} ⊤` over `Language.empty`, witnessing the
necessity of omitting `morleyTypes` in the fragment-level Morley characterization. -/
def iInfTopSentence : Language.empty.Sentenceω :=
  BoundedFormulaInf.iInf fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω)

/-- Unfolding equation for `iInfTopSentence`. -/
theorem iInfTopSentence_def :
    iInfTopSentence =
      BoundedFormulaInf.iInf fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω) := by rfl

private theorem mem_ofSentence_iInfTopSentence_cases
    {p : Σ n, Language.empty.BoundedFormulaω Empty n}
    (hp : p ∈ Fragment.ofSentence iInfTopSentence) :
    p = ⟨0, iInfTopSentence⟩ ∨
      p = ⟨0, BoundedFormulaInf.not (.falsum : Language.empty.Sentenceω)⟩ ∨
      p = ⟨0, (.falsum : Language.empty.Sentenceω)⟩ := by
  rw [Fragment.ofSentence_def, Fragment.mem_generated] at hp
  induction hp with
  | base h => exact Or.inl (Set.mem_singleton_iff.1 h)
  | imp_left _ ih | imp_right _ ih =>
    rcases ih with h | h | h
    · rw [iInfTopSentence_def] at h; obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'; exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
  | iInf_comp k _ ih =>
    rcases ih with h | h | h
    · rw [iInfTopSentence_def] at h; obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
      exact Or.inr (Or.inl (congrArg (Sigma.mk 0) BoundedFormulaInf.top_def))
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
  | all_body _ ih | iSup_comp _ _ ih =>
    rcases ih with h | h | h
    · rw [iInfTopSentence_def] at h; obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'

/-- Non-canonical `(morleyize Language.empty (Fragment.ofSentence iInfTopSentence))`-structure on
`M`: implications (`⊤ = ⊥ ⟹ ⊥`) are interpreted as `True`, whereas `⋀_k ⊤` and `⊥` are
interpreted as `False`. -/
@[expose, instance_reducible]
def nonCanonicalMorleyStructure (M : Type w) :
    (morleyize Language.empty (Fragment.ofSentence iInfTopSentence)).Structure M where
  funMap f _ := Empty.elim f
  RelMap
    | Sum.inl R, _ => Empty.elim R
    | Sum.inr ⟨.imp _ _, _⟩, _ => True
    | Sum.inr ⟨.falsum, _⟩, _ => False
    | Sum.inr ⟨.equal _ _, _⟩, _ => False
    | Sum.inr ⟨.rel R _, _⟩, _ => Empty.elim R
    | Sum.inr ⟨.all _, _⟩, _ => False
    | Sum.inr ⟨.iSup _, _⟩, _ => False
    | Sum.inr ⟨.iInf _, _⟩, _ => False

/-- Evaluation of `funMap` in `nonCanonicalMorleyStructure`. -/
theorem nonCanonicalMorleyStructure_funMap (M : Type w) {n : ℕ}
    (f : Language.empty.Functions n) (a : Fin n → M) :
    (nonCanonicalMorleyStructure M).funMap f a = Empty.elim f := by rfl

/-- `nonCanonicalMorleyStructure M` interprets every `iInf` Morley relation as `False`. -/
@[simp, grind =]
theorem nonCanonicalMorleyStructure_relMap_iInf {M : Type w} {n : ℕ}
    {φs : ℕ → Language.empty.BoundedFormulaω Empty n}
    (hφ : (⟨n, .iInf φs⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
      Fragment.ofSentence iInfTopSentence)
    (a : Fin n → M) :
    (nonCanonicalMorleyStructure M).RelMap (morleyRel (.iInf φs) hφ) a ↔ False := by rfl

/-- `nonCanonicalMorleyStructure M` interprets every `imp` Morley relation as `True`. -/
@[simp, grind =]
theorem nonCanonicalMorleyStructure_relMap_imp {M : Type w} {n : ℕ}
    {φ ψ : Language.empty.BoundedFormulaω Empty n}
    (hφ : (⟨n, φ.imp ψ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
      Fragment.ofSentence iInfTopSentence)
    (a : Fin n → M) :
    (nonCanonicalMorleyStructure M).RelMap (morleyRel (φ.imp ψ) hφ) a ↔ True := by rfl

/-- `nonCanonicalMorleyStructure M` interprets the `falsum` Morley relation as `False`. -/
@[simp, grind =]
theorem nonCanonicalMorleyStructure_relMap_falsum {M : Type w} {n : ℕ}
    (hφ : (⟨n, .falsum⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
      Fragment.ofSentence iInfTopSentence)
    (a : Fin n → M) :
    (nonCanonicalMorleyStructure M).RelMap (morleyRel .falsum hφ) a ↔ False := by rfl

/-- `nonCanonicalMorleyStructure M` expands `Language.emptyStructure` along `lhomMorleyize`. -/
theorem isExpansionOn_nonCanonicalMorleyStructure (M : Type w) :
    @LHom.IsExpansionOn Language.empty
      (morleyize Language.empty (Fragment.ofSentence iInfTopSentence))
      (lhomMorleyize (L := Language.empty) (Fragment.ofSentence iInfTopSentence))
      M Language.emptyStructure (nonCanonicalMorleyStructure M) :=
  @LHom.IsExpansionOn.mk Language.empty
    (morleyize Language.empty (Fragment.ofSentence iInfTopSentence))
    (lhomMorleyize (L := Language.empty) (Fragment.ofSentence iInfTopSentence))
    M Language.emptyStructure (nonCanonicalMorleyStructure M)
    (fun f _ ↦ Empty.elim f) (fun R _ ↦ Empty.elim R)

/-- `nonCanonicalMorleyStructure M` models `morleyTheory (Fragment.ofSentence iInfTopSentence)`. -/
theorem model_morleyTheory_nonCanonicalMorleyStructure (M : Type w) :
    @Theory.Model (morleyize Language.empty (Fragment.ofSentence iInfTopSentence)) M
      (nonCanonicalMorleyStructure M)
      (morleyTheory (Fragment.ofSentence iInfTopSentence)) := by
  let A := Fragment.ofSentence iInfTopSentence
  let : (morleyize Language.empty A).Structure M := nonCanonicalMorleyStructure M
  refine ⟨fun σ hσ ↦ ?_⟩
  obtain ⟨n, φ, hφ, hσA⟩ := (mem_morleyTheory_iff A).1 hσ
  have hax : M ⊨ morleyAxioms A φ hφ := by
    rcases mem_ofSentence_iInfTopSentence_cases hφ with h | h | h
    · rw [iInfTopSentence_def] at h
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h
      refine (model_morleyAxioms_iInf_iff A _ hφ).2 fun k a ha ↦ ?_
      exact False.elim ((nonCanonicalMorleyStructure_relMap_iInf hφ a).1 ha)
    · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h
      refine (model_morleyAxioms_imp_iff A .falsum .falsum hφ).2 fun a ↦ ?_
      refine ⟨fun _ hf ↦ hf, fun _ ↦ ?_⟩
      exact (nonCanonicalMorleyStructure_relMap_imp hφ a).2 trivial
    · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h
      refine (model_morleyAxioms_falsum_iff A hφ).2 fun a ↦ ?_
      exact (nonCanonicalMorleyStructure_relMap_falsum hφ a).not.2 not_false
  exact hax.realize_of_mem σ hσA

/-- `nonCanonicalMorleyStructure M` fails to omit the conjunction obstruction type of
`iInfTopSentence`. -/
theorem not_omitsType_nonCanonicalMorleyStructure (M : Type w) :
    ¬ @OmitsType (morleyize Language.empty (Fragment.ofSentence iInfTopSentence)) M
      (nonCanonicalMorleyStructure M) 0
      (BoundedFormula.toOmega ''
        morleyInfType (Fragment.ofSentence iInfTopSentence)
          (fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω))
          (iInfTopSentence_def ▸ Fragment.mem_ofSentence iInfTopSentence)) := by
  let A := Fragment.ofSentence iInfTopSentence
  let : (morleyize Language.empty A).Structure M := nonCanonicalMorleyStructure M
  have hmem : (⟨0, BoundedFormulaInf.iInf fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω)⟩ :
      Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A :=
    iInfTopSentence_def ▸ Fragment.mem_ofSentence iInfTopSentence
  rw [omitsType_morleyInfType_iff A hmem]
  push Not
  refine ⟨default, fun k ↦ ?_, ?_⟩
  · have hk : ∀ (ψ : Language.empty.Sentenceω), ψ = BoundedFormulaInf.imp .falsum .falsum →
        ∀ hψ : (⟨0, ψ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A,
        (nonCanonicalMorleyStructure M).RelMap (morleyRel ψ hψ) default := by
      rintro _ rfl hψ
      exact (nonCanonicalMorleyStructure_relMap_imp hψ default).2 trivial
    exact hk _ BoundedFormulaInf.top_def (A.iInf_mem hmem k)
  · exact (nonCanonicalMorleyStructure_relMap_iInf hmem default).not.2 not_false

/-- `nonCanonicalMorleyStructure M` differs from `morleyExpansion A M` over `Language.empty`. -/
theorem nonCanonicalMorleyStructure_ne_morleyExpansion (M : Type w) :
    nonCanonicalMorleyStructure M ≠
      @morleyExpansion Language.empty (Fragment.ofSentence iInfTopSentence) M
        Language.emptyStructure := by
  let : Language.empty.Structure M := Language.emptyStructure
  intro h
  have hmem : (⟨0, BoundedFormulaInf.iInf fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω)⟩ :
      Σ n, Language.empty.BoundedFormulaω Empty n) ∈ Fragment.ofSentence iInfTopSentence :=
    iInfTopSentence_def ▸ Fragment.mem_ofSentence iInfTopSentence
  have hrel : (nonCanonicalMorleyStructure M).RelMap (morleyRel _ hmem) default ↔
      (morleyExpansion (L := Language.empty)
        (Fragment.ofSentence iInfTopSentence) M).RelMap (morleyRel _ hmem) default :=
    iff_of_eq (congrArg (fun S ↦ S.RelMap (morleyRel _ hmem) default) h)
  rw [nonCanonicalMorleyStructure_relMap_iInf, morleyExpansion_relMap_morleyRel,
    BoundedFormulaInf.realize_iInf] at hrel
  exact hrel.2 fun _ ↦ by simp

/-- **Sharp necessity of omitting `morleyTypes` at the fragment level.** On `Fin 2`
(`Nontrivial (Fin 2)`) over `Language.empty` for `A = Fragment.ofSentence (⋀_k ⊤)`, there is an
explicit expansion `S` of `Language.emptyStructure` modeling `morleyTheory A` yet realizing
`morleyInfType` and satisfying `S ≠ morleyExpansion A (Fin 2)`. -/
theorem exists_nontrivial_model_morleyTheory_ne_morleyExpansion :
    let A : Fragment Language.empty :=
      Fragment.ofSentence (BoundedFormulaInf.iInf fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω))
    Nontrivial (Fin 2) ∧
    ∃ S : (morleyize Language.empty A).Structure (Fin 2),
      @LHom.IsExpansionOn Language.empty (morleyize Language.empty A)
        (lhomMorleyize (L := Language.empty) A) (Fin 2) Language.emptyStructure S ∧
      @Theory.Model (morleyize Language.empty A) (Fin 2) S (morleyTheory A) ∧
      ¬ @OmitsType (morleyize Language.empty A) (Fin 2) S 0
        (BoundedFormula.toOmega ''
          morleyInfType A (fun _ : ℕ ↦ (⊤ : Language.empty.Sentenceω))
            (Fragment.mem_ofSentence _)) ∧
      S ≠ @morleyExpansion Language.empty A (Fin 2) Language.emptyStructure :=
  ⟨inferInstance, nonCanonicalMorleyStructure (Fin 2),
    isExpansionOn_nonCanonicalMorleyStructure (Fin 2),
    model_morleyTheory_nonCanonicalMorleyStructure (Fin 2),
    not_omitsType_nonCanonicalMorleyStructure (Fin 2),
    nonCanonicalMorleyStructure_ne_morleyExpansion (Fin 2)⟩

/-- The countable disjunction sentence `⋁_{k : ℕ} ⊥` over `Language.empty`, witnessing that
omission of `morleyTypes` cannot be dropped from the theory-level modelhood or satisfiability
characterizations even when the `L_{ω₁ω}` theory is unsatisfiable. -/
def iSupBotSentence : Language.empty.Sentenceω :=
  BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω)

/-- Unfolding equation for `iSupBotSentence`. -/
theorem iSupBotSentence_def :
    iSupBotSentence =
      BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω) := by rfl

/-- Membership characterization for `Fragment.ofSentence iSupBotSentence`. -/
theorem mem_ofSentence_iSupBotSentence_iff
    {p : Σ n, Language.empty.BoundedFormulaω Empty n} :
    p ∈ Fragment.ofSentence iSupBotSentence ↔
      p = ⟨0, iSupBotSentence⟩ ∨ p = ⟨0, (⊥ : Language.empty.Sentenceω)⟩ := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rw [Fragment.ofSentence_def, Fragment.mem_generated] at hp
    induction hp with
    | base h => exact Or.inl (Set.mem_singleton_iff.1 h)
    | iSup_comp _ _ ih =>
      rcases ih with h | h
      · rw [iSupBotSentence_def] at h; obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
        exact Or.inr rfl
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
    | imp_left _ ih | imp_right _ ih | all_body _ ih | iInf_comp _ _ ih =>
      rcases ih with h | h
      · rw [iSupBotSentence_def] at h; obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h; cases h'
  · rintro (rfl | rfl)
    · exact Fragment.mem_ofSentence iSupBotSentence
    · have hmem : (⟨0, BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω)⟩ :
          Σ n, Language.empty.BoundedFormulaω Empty n) ∈
          Fragment.ofSentence iSupBotSentence :=
        iSupBotSentence_def ▸ Fragment.mem_ofSentence iSupBotSentence
      exact (Fragment.ofSentence iSupBotSentence).iSup_mem hmem 0

/-- The fragment generated by `iSupBotSentence` is `{⟨0, iSupBotSentence⟩, ⟨0, ⊥⟩}`. -/
theorem coe_ofSentence_iSupBotSentence :
    (Fragment.ofSentence iSupBotSentence :
      Set (Σ n, Language.empty.BoundedFormulaω Empty n)) =
      {⟨0, iSupBotSentence⟩, ⟨0, (⊥ : Language.empty.Sentenceω)⟩} := by
  ext p
  exact mem_ofSentence_iSupBotSentence_iff

/-- The singleton `L_{ω₁ω}` theory `{iSupBotSentence}` is unsatisfiable. -/
theorem not_isSatisfiable_singleton_iSupBotSentence :
    ¬ ({iSupBotSentence} : Language.empty.Theoryω).IsSatisfiable := by
  rw [Theoryω.isSatisfiable_iff]
  rintro ⟨M, _, -, hM⟩
  have hr : SentenceInf.Realize iSupBotSentence M :=
    (Theoryω.model_iff.1 hM) iSupBotSentence (Set.mem_singleton _)
  rw [SentenceInf.realize_def, FormulaInf.realize_def, iSupBotSentence_def,
    BoundedFormulaInf.realize_iSup] at hr
  obtain ⟨_, hk⟩ := hr
  exact BoundedFormulaInf.realize_bot.1 hk

/-- Non-canonical `(morleyize Language.empty (Fragment.ofSentence iSupBotSentence))`-structure on
`M`: `R_{⋁_k ⊥}` is interpreted as `True`, whereas `R_⊥` is interpreted as `False`. -/
@[expose, instance_reducible]
def nonCanonicalMorleySupStructure (M : Type w) :
    (morleyize Language.empty (Fragment.ofSentence iSupBotSentence)).Structure M where
  funMap f _ := Empty.elim f
  RelMap
    | Sum.inl R, _ => Empty.elim R
    | Sum.inr ⟨.iSup _, _⟩, _ => True
    | Sum.inr ⟨.falsum, _⟩, _ => False
    | Sum.inr ⟨.equal _ _, _⟩, _ => False
    | Sum.inr ⟨.rel R _, _⟩, _ => Empty.elim R
    | Sum.inr ⟨.imp _ _, _⟩, _ => False
    | Sum.inr ⟨.all _, _⟩, _ => False
    | Sum.inr ⟨.iInf _, _⟩, _ => False

/-- Evaluation of `funMap` in `nonCanonicalMorleySupStructure`. -/
theorem nonCanonicalMorleySupStructure_funMap (M : Type w) {n : ℕ}
    (f : Language.empty.Functions n) (a : Fin n → M) :
    (nonCanonicalMorleySupStructure M).funMap f a = Empty.elim f := by rfl

/-- `nonCanonicalMorleySupStructure M` interprets every `iSup` Morley relation as `True`. -/
@[simp, grind =]
theorem nonCanonicalMorleySupStructure_relMap_iSup {M : Type w} {n : ℕ}
    {φs : ℕ → Language.empty.BoundedFormulaω Empty n}
    (hφ : (⟨n, .iSup φs⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
      Fragment.ofSentence iSupBotSentence)
    (a : Fin n → M) :
    (nonCanonicalMorleySupStructure M).RelMap (morleyRel (.iSup φs) hφ) a ↔ True := by rfl

/-- `nonCanonicalMorleySupStructure M` interprets the `falsum` Morley relation as `False`. -/
@[simp, grind =]
theorem nonCanonicalMorleySupStructure_relMap_falsum {M : Type w} {n : ℕ}
    (hφ : (⟨n, .falsum⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
      Fragment.ofSentence iSupBotSentence)
    (a : Fin n → M) :
    (nonCanonicalMorleySupStructure M).RelMap (morleyRel .falsum hφ) a ↔ False := by rfl

/-- `nonCanonicalMorleySupStructure M` expands `Language.emptyStructure` along `lhomMorleyize`. -/
theorem isExpansionOn_nonCanonicalMorleySupStructure (M : Type w) :
    @LHom.IsExpansionOn Language.empty
      (morleyize Language.empty (Fragment.ofSentence iSupBotSentence))
      (lhomMorleyize (L := Language.empty) (Fragment.ofSentence iSupBotSentence))
      M Language.emptyStructure (nonCanonicalMorleySupStructure M) :=
  @LHom.IsExpansionOn.mk Language.empty
    (morleyize Language.empty (Fragment.ofSentence iSupBotSentence))
    (lhomMorleyize (L := Language.empty) (Fragment.ofSentence iSupBotSentence))
    M Language.emptyStructure (nonCanonicalMorleySupStructure M)
    (fun f _ ↦ Empty.elim f) (fun R _ ↦ Empty.elim R)

/-- `nonCanonicalMorleySupStructure M` models `morleyTheory (Fragment.ofSentence iSupBotSentence)`.
-/
theorem model_morleyTheory_nonCanonicalMorleySupStructure (M : Type w) :
    @Theory.Model (morleyize Language.empty (Fragment.ofSentence iSupBotSentence)) M
      (nonCanonicalMorleySupStructure M)
      (morleyTheory (Fragment.ofSentence iSupBotSentence)) := by
  let A := Fragment.ofSentence iSupBotSentence
  let : (morleyize Language.empty A).Structure M := nonCanonicalMorleySupStructure M
  refine ⟨fun σ hσ ↦ ?_⟩
  obtain ⟨n, φ, hφ, hσA⟩ := (mem_morleyTheory_iff A).1 hσ
  have hax : M ⊨ morleyAxioms A φ hφ := by
    rcases mem_ofSentence_iSupBotSentence_iff.1 hφ with h | h
    · rw [iSupBotSentence_def] at h
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h
      refine (model_morleyAxioms_iSup_iff A _ hφ).2 fun _ a _ ↦ ?_
      exact (nonCanonicalMorleySupStructure_relMap_iSup hφ a).2 trivial
    · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h
      refine (model_morleyAxioms_falsum_iff A hφ).2 fun a ↦ ?_
      exact (nonCanonicalMorleySupStructure_relMap_falsum hφ a).not.2 not_false
  exact hax.realize_of_mem σ hσA

/-- `nonCanonicalMorleySupStructure M` models the augmented first-order Morley theory
`morleyTheoryOf (Fragment.ofSentence iSupBotSentence) {iSupBotSentence} _`. -/
theorem model_morleyTheoryOf_nonCanonicalMorleySupStructure (M : Type w) :
    @Theory.Model (morleyize Language.empty (Fragment.ofSentence iSupBotSentence)) M
      (nonCanonicalMorleySupStructure M)
      (morleyTheoryOf (Fragment.ofSentence iSupBotSentence) {iSupBotSentence}
        fun _ hφ ↦ Set.mem_singleton_iff.1 hφ ▸ Fragment.mem_ofSentence iSupBotSentence) := by
  let A := Fragment.ofSentence iSupBotSentence
  let : (morleyize Language.empty A).Structure M := nonCanonicalMorleySupStructure M
  refine (model_morleyTheoryOf_iff _).2 ⟨model_morleyTheory_nonCanonicalMorleySupStructure M, ?_⟩
  intro φ hφ
  obtain rfl : φ = iSupBotSentence := Set.mem_singleton_iff.1 hφ
  rw [Sentence.realize_alls]
  intro a
  rw [realize_morleyAtom]
  have hrel : ∀ (ψ : Language.empty.Sentenceω),
      ψ = (BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω)) →
      ∀ hψ : (⟨0, ψ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A,
      (nonCanonicalMorleySupStructure M).RelMap (morleyRel ψ hψ) a := by
    rintro _ rfl hψ
    exact (nonCanonicalMorleySupStructure_relMap_iSup hψ a).2 trivial
  exact hrel _ iSupBotSentence_def _

/-- `nonCanonicalMorleySupStructure M` fails to omit the disjunction obstruction type of
`iSupBotSentence`. -/
theorem not_omitsType_nonCanonicalMorleySupStructure (M : Type w) :
    ¬ @OmitsType (morleyize Language.empty (Fragment.ofSentence iSupBotSentence)) M
      (nonCanonicalMorleySupStructure M) 0
      (BoundedFormula.toOmega ''
        morleySupType (Fragment.ofSentence iSupBotSentence)
          (fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω))
          (iSupBotSentence_def ▸ Fragment.mem_ofSentence iSupBotSentence)) := by
  let A := Fragment.ofSentence iSupBotSentence
  let : (morleyize Language.empty A).Structure M := nonCanonicalMorleySupStructure M
  have hmem : (⟨0, BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω)⟩ :
      Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A :=
    iSupBotSentence_def ▸ Fragment.mem_ofSentence iSupBotSentence
  rw [omitsType_morleySupType_iff A hmem]
  push Not
  refine ⟨default, (nonCanonicalMorleySupStructure_relMap_iSup hmem default).2 trivial, fun k ↦ ?_⟩
  exact (nonCanonicalMorleySupStructure_relMap_falsum (A.iSup_mem hmem k) default).not.2 not_false

/-- `nonCanonicalMorleySupStructure M` differs from `morleyExpansion A M` over `Language.empty`. -/
theorem nonCanonicalMorleySupStructure_ne_morleyExpansion (M : Type w) :
    nonCanonicalMorleySupStructure M ≠
      @morleyExpansion Language.empty (Fragment.ofSentence iSupBotSentence) M
        Language.emptyStructure := by
  let : Language.empty.Structure M := Language.emptyStructure
  intro h
  have hmem : (⟨0, BoundedFormulaInf.iSup fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω)⟩ :
      Σ n, Language.empty.BoundedFormulaω Empty n) ∈ Fragment.ofSentence iSupBotSentence :=
    iSupBotSentence_def ▸ Fragment.mem_ofSentence iSupBotSentence
  have hrel : (nonCanonicalMorleySupStructure M).RelMap (morleyRel _ hmem) default ↔
      (morleyExpansion (L := Language.empty)
        (Fragment.ofSentence iSupBotSentence) M).RelMap (morleyRel _ hmem) default :=
    iff_of_eq (congrArg (fun S ↦ S.RelMap (morleyRel _ hmem) default) h)
  rw [nonCanonicalMorleySupStructure_relMap_iSup, morleyExpansion_relMap_morleyRel,
    BoundedFormulaInf.realize_iSup] at hrel
  obtain ⟨_, hk⟩ := hrel.1 trivial
  exact BoundedFormulaInf.realize_bot.1 hk

/-- **Indispensability of omitting `morleyTypes` for theory satisfiability and modelhood.** On
`Fin 2` (`Nontrivial (Fin 2)`) over `Language.empty` for `A = Fragment.ofSentence iSupBotSentence`,
`{iSupBotSentence}` is unsatisfiable in `L_{ω₁ω}`, yet there is an explicit expansion `S` of
`Language.emptyStructure` modeling `morleyTheoryOf A {iSupBotSentence} _`, failing to omit
`morleySupType`, and satisfying `S ≠ morleyExpansion A (Fin 2)`. -/
theorem exists_nontrivial_model_morleyTheoryOf_unsatisfiable :
    let A : Fragment Language.empty := Fragment.ofSentence iSupBotSentence
    Nontrivial (Fin 2) ∧
    ¬ ({iSupBotSentence} : Language.empty.Theoryω).IsSatisfiable ∧
    ∃ S : (morleyize Language.empty A).Structure (Fin 2),
      @LHom.IsExpansionOn Language.empty (morleyize Language.empty A)
        (lhomMorleyize (L := Language.empty) A) (Fin 2) Language.emptyStructure S ∧
      @Theory.Model (morleyize Language.empty A) (Fin 2) S
        (morleyTheoryOf A {iSupBotSentence}
          fun _ hφ ↦ Set.mem_singleton_iff.1 hφ ▸ Fragment.mem_ofSentence iSupBotSentence) ∧
      ¬ @OmitsType (morleyize Language.empty A) (Fin 2) S 0
        (BoundedFormula.toOmega ''
          morleySupType A (fun _ : ℕ ↦ (⊥ : Language.empty.Sentenceω))
            (iSupBotSentence_def ▸ Fragment.mem_ofSentence iSupBotSentence)) ∧
      S ≠ @morleyExpansion Language.empty A (Fin 2) Language.emptyStructure :=
  ⟨inferInstance, not_isSatisfiable_singleton_iSupBotSentence,
    nonCanonicalMorleySupStructure (Fin 2),
    isExpansionOn_nonCanonicalMorleySupStructure (Fin 2),
    model_morleyTheoryOf_nonCanonicalMorleySupStructure (Fin 2),
    not_omitsType_nonCanonicalMorleySupStructure (Fin 2),
    nonCanonicalMorleySupStructure_ne_morleyExpansion (Fin 2)⟩

end Counterexample

/-! ### Restriction of embeddings along language homomorphisms -/

section EmbeddingReduct

variable {L : Language.{u, v}} {L' : Language}

/-- Restricts an `L'`-embedding between structures expanding `L`-structures along `ϕ : L →ᴸ L'`
to an `L`-embedding with the same underlying map. -/
@[expose]
def LHom.embeddingReduct (ϕ : L →ᴸ L') {M : Type w} {N : Type w'}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [ϕ.IsExpansionOn N]
    (g : N ↪[L'] M) : N ↪[L] M where
  toEmbedding := g.toEmbedding
  map_fun' f x := by
    rw [← ϕ.map_onFunction f x]
    exact (g.map_fun' (ϕ.onFunction f) x).trans (ϕ.map_onFunction f (g.toFun ∘ x))
  map_rel' R x :=
    (iff_of_eq (ϕ.map_onRelation R (g.toFun ∘ x)).symm).trans
      ((g.map_rel' (ϕ.onRelation R) x).trans (iff_of_eq (ϕ.map_onRelation R x)))

/-- Unfolding lemma for the underlying `Function.Embedding` of `LHom.embeddingReduct`. -/
theorem LHom.embeddingReduct_def (ϕ : L →ᴸ L') {M : Type w} {N : Type w'}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [ϕ.IsExpansionOn N]
    (g : N ↪[L'] M) : (LHom.embeddingReduct ϕ g).toEmbedding = g.toEmbedding := by rfl

/-- `LHom.embeddingReduct ϕ g` has the same underlying function as `g`. -/
@[simp, grind =]
theorem LHom.coe_embeddingReduct (ϕ : L →ᴸ L') {M : Type w} {N : Type w'}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [ϕ.IsExpansionOn N]
    (g : N ↪[L'] M) : ⇑(LHom.embeddingReduct ϕ g) = ⇑g := by rfl

/-- Evaluating `LHom.embeddingReduct ϕ g` at `x : N` returns `g x`. -/
@[grind =]
theorem LHom.embeddingReduct_apply (ϕ : L →ᴸ L') {M : Type w} {N : Type w'}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [ϕ.IsExpansionOn N]
    (g : N ↪[L'] M) (x : N) : LHom.embeddingReduct ϕ g x = g x := by rfl

/-- `LHom.embeddingReduct` sends `Embedding.refl L' M` to `Embedding.refl L M`. -/
@[simp]
theorem LHom.embeddingReduct_refl (ϕ : L →ᴸ L') {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M] :
    LHom.embeddingReduct ϕ (Embedding.refl L' M) = Embedding.refl L M := by rfl

/-- `LHom.embeddingReduct` preserves composition of embeddings. -/
@[simp]
theorem LHom.embeddingReduct_comp (ϕ : L →ᴸ L') {M : Type w} {N : Type w'} {P : Type*}
    [Language.Structure L M] [Language.Structure L' M] [ϕ.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [ϕ.IsExpansionOn N]
    [Language.Structure L P] [Language.Structure L' P] [ϕ.IsExpansionOn P]
    (g₁ : N ↪[L'] M) (g₂ : P ↪[L'] N) :
    LHom.embeddingReduct ϕ (g₁.comp g₂) =
      (LHom.embeddingReduct ϕ g₁).comp (LHom.embeddingReduct ϕ g₂) := by rfl

end EmbeddingReduct

end PaperLib.FirstOrder.Language
