module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import TauCeti.ModelTheory.Counting.Vaught
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction

import PaperLib.ModelTheory.BackAndForth.GraphExpanded
import TauCeti.ModelTheory.Counting.LanguageEquiv

/-!
# Graph Translation Over Arbitrary Signatures and Polymorphic Vaught Conjectures

This module extends countable model counting from relational vocabularies to arbitrary single-sorted
languages `L : Language.{u, v}` possibly carrying function and constant symbols. We define
`StructureModelClasses V φ`, `AllCountableModelClasses φ` across `ℕ` and all `Fin n`, and
`allCountableModelCount φ`. For `[Countable (Σ k, L.Functions k)]` and `φ : L.Sentenceω`, we define
`graphTranslationSentence φ : L.graphLanguage.Sentenceω`, construct
`structureModelClassesEquivGraphTranslation` on **every** carrier `V` (including `Fin 0`), deduce
Morley's countable model dichotomy and Morley's first-order countable spectrum dichotomy over
`[Countable L.Symbols]` with no countability hypothesis on `T`, and prove 3-way polymorphic
`List.TFAE` equivalences for Vaught's conjecture and the cardinal Vaught conjecture.

## Main declarations

- `FirstOrder.Language.StructureModel`, `FirstOrder.Language.StructureModelClasses`,
  `FirstOrder.Language.AllCountableModelClasses`, `FirstOrder.Language.allCountableModelCount`,
  `FirstOrder.Language.allClassOf`, `FirstOrder.Language.graphTranslationSentence`
- `FirstOrder.Language.structureModelClassesEquivIsoSetoidOn`,
  `FirstOrder.Language.allCountableModelClassesEquiv`,
  `FirstOrder.Language.structureModelClassesEquivGraphTranslation`,
  `FirstOrder.Language.allCountableModelClassesEquivGraphTranslation`,
  `FirstOrder.Language.allCountableModelCount_eq_graphTranslation`
- `FirstOrder.Language.morley_allCountableModelCount`,
  `FirstOrder.Language.Theory.carrierModelClassesEquivStructureModelClasses`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_aleph0_le_aleph_one_or_eq_continuum`,
  `FirstOrder.Language.Theory.allCountableModelCount_conjunction_image_toOmega`
- `TauCeti.vaughtConjecture_polymorphic_tfae`, `TauCeti.cardinalVaughtConjecture_polymorphic_tfae`
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti TauCeti.RelationalConfiguration

namespace FirstOrder.Language

section ArbitrarySignatureCounting

universe u v w w' uι uκ

variable {L : Language.{u, v}} {ι : Type uι} {κ : Type uκ}

/-- Fixed-carrier models of `φ : L.SentenceInf ι` on a (possibly empty) carrier `V`. -/
def StructureModel (V : Type w) (φ : L.SentenceInf ι) : Type (max (max u v) w) :=
  { S : L.Structure V // @SentenceInf.Realize L ι φ V S }

/-- Unfolding identity for `StructureModel`. -/
theorem structureModel_def (V : Type w) (φ : L.SentenceInf ι) :
    StructureModel V φ = { S : L.Structure V // @SentenceInf.Realize L ι φ V S } := rfl

/-- Construct `StructureModel V φ` from `S : L.Structure V` and `hS : (V, S) ⊨ φ`. -/
def StructureModel.mk {V : Type w} {φ : L.SentenceInf ι} (S : L.Structure V)
    (hS : @SentenceInf.Realize L ι φ V S) : StructureModel V φ := ⟨S, hS⟩

/-- The underlying `L.Structure V` of `StructureModel.mk S hS` is `S`. -/
@[simp, grind =] theorem StructureModel.mk_fst {V : Type w} {φ : L.SentenceInf ι}
    (S : L.Structure V) (hS : @SentenceInf.Realize L ι φ V S) : (mk S hS).1 = S := rfl

/-- Two fixed-carrier models in `StructureModel V φ` are equal iff their underlying structures
coincide. -/
@[ext] theorem StructureModel.ext {V : Type w} {φ : L.SentenceInf ι}
    {S₁ S₂ : StructureModel V φ} (h : S₁.1 = S₂.1) : S₁ = S₂ := Subtype.ext h

/-- Induced fixed-carrier model on `W` obtained by transporting `M ⊨ φ` along `e : M ≃ W`. -/
def StructureModel.ofEquiv {φ : L.SentenceInf ι} {M : Type w} {W : Type w'} [SM : L.Structure M]
    (hM : φ.Realize M) (e : M ≃ W) : StructureModel W φ :=
  .mk e.inducedStructure ((@StrongHomClass.realize_sentenceInf L ι M W SM e.inducedStructure _ _ _
    e.inducedStructureEquiv φ).mp hM)

/-- The underlying structure of `StructureModel.ofEquiv hM e` is `e.inducedStructure`. -/
@[simp, grind =] theorem StructureModel.ofEquiv_fst {φ : L.SentenceInf ι} {M : Type w}
    {W : Type w'} [L.Structure M] (hM : φ.Realize M) (e : M ≃ W) :
    (ofEquiv hM e).1 = e.inducedStructure := rfl

/-- Isomorphism setoid on `StructureModel V φ` relating `L`-isomorphic models on `V`. -/
def structureModelIsoSetoid (V : Type w) (φ : L.SentenceInf ι) : Setoid (StructureModel V φ) where
  r S₁ S₂ := Nonempty (@Language.Equiv L V V S₁.1 S₂.1)
  iseqv := { refl := fun S ↦ ⟨@Language.Equiv.refl L V S.1⟩
             symm := fun {S₁ S₂} ⟨e⟩ ↦ ⟨@Language.Equiv.symm L V V S₁.1 S₂.1 e⟩
             trans := fun {S₁ S₂ S₃} ⟨e₁⟩ ⟨e₂⟩ ↦
               ⟨@Language.Equiv.comp L V V S₁.1 S₂.1 V S₃.1 e₂ e₁⟩ }

/-- Setoid equivalence characterization for `structureModelIsoSetoid V φ`. -/
@[simp, grind =] theorem structureModelIsoSetoid_rel_iff {V : Type w} {φ : L.SentenceInf ι}
    {S₁ S₂ : StructureModel V φ} :
    @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (structureModelIsoSetoid V φ)) S₁ S₂ ↔
      Nonempty (@Language.Equiv L V V S₁.1 S₂.1) := Iff.rfl

/-- Unfolding characterization of `(structureModelIsoSetoid V φ).r`. -/
theorem structureModelIsoSetoid_apply {V : Type w} {φ : L.SentenceInf ι}
    {S₁ S₂ : StructureModel V φ} :
    (structureModelIsoSetoid V φ).r S₁ S₂ ↔ Nonempty (@Language.Equiv L V V S₁.1 S₂.1) := Iff.rfl

/-- Quotient of `L`-structures on `V` satisfying `φ` modulo `L`-isomorphism. -/
def StructureModelClasses (V : Type w) (φ : L.SentenceInf ι) : Type (max (max u v) w) :=
  Quotient (structureModelIsoSetoid V φ)

/-- Unfolding identity for `StructureModelClasses`. -/
theorem structureModelClasses_def (V : Type w) (φ : L.SentenceInf ι) :
    StructureModelClasses V φ = Quotient (structureModelIsoSetoid V φ) := rfl

/-- Isomorphism class in `StructureModelClasses V φ` of `S : StructureModel V φ`. -/
def StructureModelClasses.mk {V : Type w} {φ : L.SentenceInf ι} (S : StructureModel V φ) :
    StructureModelClasses V φ := Quotient.mk (structureModelIsoSetoid V φ) S

/-- Two classes in `StructureModelClasses V φ` coincide iff their representatives are
`L`-isomorphic. -/
@[simp, grind =] theorem StructureModelClasses.mk_eq_mk_iff {V : Type w} {φ : L.SentenceInf ι}
    {S₁ S₂ : StructureModel V φ} :
    StructureModelClasses.mk S₁ = StructureModelClasses.mk S₂ ↔
      Nonempty (@Language.Equiv L V V S₁.1 S₂.1) := Quotient.eq (r := structureModelIsoSetoid V φ)

/-- Tiered countable model class space across `ℕ` and all finite carriers `Fin n` (`n : ℕ`). -/
def AllCountableModelClasses (φ : L.SentenceInf ι) : Type (max u v) :=
  StructureModelClasses ℕ φ ⊕ Σ n : ℕ, StructureModelClasses (Fin n) φ

/-- Unfolding identity for `AllCountableModelClasses`. -/
theorem allCountableModelClasses_def (φ : L.SentenceInf ι) : AllCountableModelClasses φ =
    (StructureModelClasses ℕ φ ⊕ Σ n : ℕ, StructureModelClasses (Fin n) φ) := rfl

/-- General countable model count over `L : Language.{u, v}`, finite and empty models included. -/
noncomputable def allCountableModelCount (φ : L.SentenceInf ι) : Cardinal.{max u v} :=
  #(AllCountableModelClasses φ)

/-- Unfolding identity for `allCountableModelCount`. -/
theorem allCountableModelCount_def (φ : L.SentenceInf ι) :
    allCountableModelCount φ = #(AllCountableModelClasses φ) := rfl

/-- Tiered cardinal decomposition of `allCountableModelCount φ` across `ℕ` and all `Fin n`. -/
theorem allCountableModelCount_eq_add_sum (φ : L.SentenceInf ι) : allCountableModelCount φ =
    #(StructureModelClasses ℕ φ) + Cardinal.sum fun n : ℕ ↦ #(StructureModelClasses (Fin n) φ) := by
  simp [allCountableModelCount_def, allCountableModelClasses_def, mk_sigma]

/-- Canonical class in `AllCountableModelClasses φ` of a countable model `M ⊨ φ` in universe `w`. -/
noncomputable def allClassOf (φ : L.SentenceInf ι) {M : Type w} [L.Structure M] [Countable M]
    (hM : φ.Realize M) : AllCountableModelClasses φ :=
  @dite (AllCountableModelClasses φ) (Finite M) (Classical.propDecidable (Finite M))
    (fun h ↦ show AllCountableModelClasses φ from
      have _ := h; .inr ⟨Nat.card M, .mk (.ofEquiv hM (Finite.equivFin M))⟩)
    (fun h ↦ show AllCountableModelClasses φ from
      have _ := not_finite_iff_infinite.mp h
      .inl (.mk (.ofEquiv hM nonempty_equiv_of_countable.some)))

private lemma inducedStructure_iso_iff {M : Type w} {N : Type w'} {V : Type}
    [SM : L.Structure M] [SN : L.Structure N] (eM : M ≃ V) (eN : N ≃ V) :
    Nonempty (@Language.Equiv L V V eM.inducedStructure eN.inducedStructure) ↔
      Nonempty (M ≃[L] N) :=
  ⟨fun ⟨f⟩ ↦ ⟨@Language.Equiv.comp L M V SM eM.inducedStructure N SN
    (@Language.Equiv.comp L V V eM.inducedStructure eN.inducedStructure N SN
      (@Language.Equiv.symm L N V SN eN.inducedStructure eN.inducedStructureEquiv) f)
    eM.inducedStructureEquiv⟩, fun ⟨g⟩ ↦ ⟨@Language.Equiv.comp L V M eM.inducedStructure SM V
    eN.inducedStructure (@Language.Equiv.comp L M N SM SN V eN.inducedStructure
      eN.inducedStructureEquiv g)
    (@Language.Equiv.symm L M V SM eM.inducedStructure eM.inducedStructureEquiv)⟩⟩

private lemma allClassOf_eq_inl {φ : L.SentenceInf ι} {M : Type w} [L.Structure M] [Countable M]
    (hM : φ.Realize M) (e : M ≃ ℕ) :
    allClassOf φ hM = Sum.inl (StructureModelClasses.mk (StructureModel.ofEquiv hM e)) := by
  have hinf : Infinite M := Infinite.of_injective e.symm e.symm.injective
  rw [allClassOf, dite_eq_right_of_eq_false (eq_false (not_finite_iff_infinite.mpr hinf))]
  exact congrArg Sum.inl (StructureModelClasses.mk_eq_mk_iff.mpr
    ((inducedStructure_iso_iff _ e).mpr ⟨Language.Equiv.refl L M⟩))

private lemma allClassOf_eq_inr {φ : L.SentenceInf ι} {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (hM : φ.Realize M) (e : M ≃ Fin n) :
    allClassOf φ hM = Sum.inr ⟨n, StructureModelClasses.mk (StructureModel.ofEquiv hM e)⟩ := by
  have hfin : Finite M := Finite.of_equiv (Fin n) e.symm
  obtain rfl : Nat.card M = n := (Nat.card_congr e).trans (Nat.card_fin n)
  rw [allClassOf, dite_eq_left_of_eq_true (eq_true hfin)]
  exact congrArg Sum.inr (congrArg (Sigma.mk (β := fun k ↦ StructureModelClasses (Fin k) φ) _)
    (StructureModelClasses.mk_eq_mk_iff.mpr
      ((inducedStructure_iso_iff _ e).mpr ⟨Language.Equiv.refl L M⟩)))

private lemma allClassOf_congr {φ : L.SentenceInf ι} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (g : M ≃[L] N) (hM : φ.Realize M) (hN : φ.Realize N) : allClassOf φ hM = allClassOf φ hN := by
  rcases finite_or_infinite M with hfin | hinf
  · let e := Finite.equivFin M
    rw [allClassOf_eq_inr hM e, allClassOf_eq_inr hN (g.symm.toEquiv.trans e)]
    exact congrArg Sum.inr (congrArg (Sigma.mk _)
      (StructureModelClasses.mk_eq_mk_iff.mpr ((inducedStructure_iso_iff _ _).mpr ⟨g⟩)))
  · have _ : Infinite N := Infinite.of_injective (⇑g) g.injective
    let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [allClassOf_eq_inl hM e, allClassOf_eq_inl hN (g.symm.toEquiv.trans e)]
    exact congrArg Sum.inl (StructureModelClasses.mk_eq_mk_iff.mpr
      ((inducedStructure_iso_iff _ _).mpr ⟨g⟩))

/-- Two countable models of `φ` in arbitrary universes have equal `allClassOf` if and only if they
are `L`-isomorphic. -/
@[simp, grind =]
theorem allClassOf_eq_allClassOf_iff {φ : L.SentenceInf ι} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hM : φ.Realize M) (hN : φ.Realize N) :
    allClassOf φ hM = allClassOf φ hN ↔ Nonempty (M ≃[L] N) := by
  refine ⟨fun h ↦ ?_, fun ⟨g⟩ ↦ allClassOf_congr g hM hN⟩
  let A := StructureModelClasses ℕ φ; let B := Σ k, StructureModelClasses (Fin k) φ
  rcases finite_or_infinite M with _ | _ <;> rcases finite_or_infinite N with _ | _
  · let eM := Finite.equivFin M; let eN := Finite.equivFin N
    have h₁ : (@Sum.inr A B ⟨_, .mk (.ofEquiv hM eM)⟩) = .inr ⟨_, .mk (.ofEquiv hN eN)⟩ := by
      rwa [← allClassOf_eq_inr hM eM, ← allClassOf_eq_inr hN eN]
    obtain ⟨hn, -⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h₁)
    let eN' : N ≃ Fin (Nat.card M) := eN.trans (finCongr hn.symm)
    have h₂ : (@Sum.inr A B ⟨_, .mk (.ofEquiv hM eM)⟩) = .inr ⟨_, .mk (.ofEquiv hN eN')⟩ := by
      rwa [← allClassOf_eq_inr hM eM, ← allClassOf_eq_inr hN eN']
    exact (inducedStructure_iso_iff eM eN').mp
      (StructureModelClasses.mk_eq_mk_iff.mp (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h₂)).2))
  · rw [allClassOf_eq_inr hM (Finite.equivFin M),
      allClassOf_eq_inl hN nonempty_equiv_of_countable.some] at h
    exact absurd h.symm Sum.inl_ne_inr
  · rw [allClassOf_eq_inl hM nonempty_equiv_of_countable.some,
      allClassOf_eq_inr hN (Finite.equivFin N)] at h
    exact absurd h Sum.inl_ne_inr
  · let eM : M ≃ ℕ := nonempty_equiv_of_countable.some
    let eN : N ≃ ℕ := nonempty_equiv_of_countable.some
    have h₁ : (@Sum.inl A B (.mk (.ofEquiv hM eM))) = .inl (.mk (.ofEquiv hN eN)) := by
      rwa [← allClassOf_eq_inl hM eM, ← allClassOf_eq_inl hN eN]
    exact (inducedStructure_iso_iff eM eN).mp
      (StructureModelClasses.mk_eq_mk_iff.mp (Sum.inl.inj h₁))

/-- Every class in `AllCountableModelClasses φ` arises from a countable model in universe `w`. -/
theorem allClassOf_surjective {φ : L.SentenceInf ι} (q : AllCountableModelClasses φ) :
    ∃ (M : Type w) (SM : L.Structure M) (hcnt : Countable M)
      (hM : @SentenceInf.Realize L ι φ M SM), @allClassOf L ι φ M SM hcnt hM = q := by
  have liftRep {V : Type} [Countable V] (S : StructureModel V φ) :
      ∃ (M : Type w) (SM : L.Structure M) (hcnt : Countable M)
        (hM : @SentenceInf.Realize L ι φ M SM),
        @allClassOf L ι φ M SM hcnt hM = @allClassOf L ι φ V S.1 inferInstance S.2 := by
    let _ := S.1; let e : V ≃ ULift.{w} V := _root_.Equiv.ulift.symm
    let M' := StructureModel.ofEquiv S.2 e
    exact ⟨ULift.{w} V, M'.1, inferInstance, M'.2, @allClassOf_congr L ι φ _ V M'.1 S.1
      inferInstance inferInstance (@Language.Equiv.symm L V _ S.1 M'.1 e.inducedStructureEquiv)
      M'.2 S.2⟩
  rcases q with q | ⟨n, q⟩
  · refine Quotient.inductionOn q fun S ↦ ?_
    obtain ⟨M, SM, hcnt, hM, heq⟩ := liftRep S; let _ := S.1
    exact ⟨M, SM, hcnt, hM, heq.trans ((allClassOf_eq_inl S.2 (.refl ℕ)).trans
      (congrArg Sum.inl (congrArg StructureModelClasses.mk (StructureModel.ext (by ext <;> rfl)))))⟩
  · refine Quotient.inductionOn q fun S ↦ ?_
    obtain ⟨M, SM, hcnt, hM, heq⟩ := liftRep S; let _ := S.1
    exact ⟨M, SM, hcnt, hM, heq.trans ((allClassOf_eq_inr S.2 (.refl (Fin n))).trans
      (congrArg Sum.inr (congrArg (Sigma.mk n)
        (congrArg StructureModelClasses.mk (StructureModel.ext (by ext <;> rfl))))))⟩

/-- Reindexing `φ` along `IndexCoding ι κ` preserves `StructureModelClasses` on every `V`. -/
def structureModelClassesReindexEquiv (V : Type w) (c : IndexCoding ι κ) (φ : L.SentenceInf ι) :
    StructureModelClasses V (φ.reindex c) ≃ StructureModelClasses V φ :=
  @Quotient.congr (StructureModel V (φ.reindex c)) (StructureModel V φ)
    (structureModelIsoSetoid V (φ.reindex c)) (structureModelIsoSetoid V φ)
    { toFun := fun S ↦ .mk S.1 (by
        let _ := S.1; simpa [SentenceInf.realize_def, FormulaInf.realize_def] using S.2)
      invFun := fun S ↦ .mk S.1 (by
        let _ := S.1; simpa [SentenceInf.realize_def, FormulaInf.realize_def] using S.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ _ ↦ Iff.rfl

/-- Reindexing `φ : L.SentenceInf ι` along `IndexCoding ι κ` preserves `allCountableModelCount`. -/
@[simp, grind =] theorem allCountableModelCount_reindex (c : IndexCoding ι κ)
    (φ : L.SentenceInf ι) : allCountableModelCount (φ.reindex c) = allCountableModelCount φ :=
  Cardinal.mk_congr ((structureModelClassesReindexEquiv ℕ c φ).sumCongr
    (_root_.Equiv.sigmaCongrRight fun n ↦ structureModelClassesReindexEquiv (Fin n) c φ))

/-- Recoding `φ : L.SentenceInf ι` via `BoundedFormulaInf.toOmega` preserves model counts. -/
@[simp, grind =] theorem allCountableModelCount_toOmega [Encodable ι] (φ : L.SentenceInf ι) :
    allCountableModelCount φ.toOmega = allCountableModelCount φ := by
  rw [BoundedFormulaInf.toOmega_def, allCountableModelCount_reindex]

/-- The **graph-translated sentence** of `φ : L.Sentenceω` over `[Countable (Σ k, L.Functions k)]`,
conjoining totality-and-functionality axioms over all function symbols of `L` with
`φ.relationalize`. -/
noncomputable def graphTranslationSentence [Countable (Σ k, L.Functions k)] (φ : L.Sentenceω) :
    L.graphLanguage.Sentenceω := graphAxiomsSentence Set.univ Set.countable_univ ⊓ φ.relationalize

/-- Unfolding identity for `graphTranslationSentence`. -/
theorem graphTranslationSentence_def [Countable (Σ k, L.Functions k)] (φ : L.Sentenceω) :
    graphTranslationSentence φ =
      graphAxiomsSentence Set.univ Set.countable_univ ⊓ φ.relationalize := rfl

/-- Realization of `graphTranslationSentence φ` in an `L.graphLanguage`-structure `M`. -/
@[simp, grind =] theorem realize_graphTranslationSentence [Countable (Σ k, L.Functions k)]
    (φ : L.Sentenceω) (M : Type w) [L.graphLanguage.Structure M] :
    SentenceInf.Realize (graphTranslationSentence φ) M ↔
      (∀ {k} (f : L.Functions k) (xs : Fin k → M), ∃! y : M,
        Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc xs y)) ∧
      SentenceInf.Realize φ.relationalize M := by
  rw [graphTranslationSentence_def, SentenceInf.realize_inf, realize_graphAxiomsSentence]; simp

end ArbitrarySignatureCounting
section RelationalAgreement

universe u v w uι

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι}

/-- For `[L.IsRelational]`, configuration encoding induces `StructureModel V φ ≃ modelsOf φ`. -/
noncomputable def structureModelEquivModelsOf (V : Type w) (φ : L.SentenceInf ι) :
    StructureModel V φ ≃ modelsOf (V := V) φ where
  toFun S := ⟨@ofStructure L V S.1, by rw [mem_modelsOf, toStructure_ofStructure]; exact S.2⟩
  invFun c := StructureModel.mk c.1.toStructure (mem_modelsOf.mp c.2)
  left_inv S := StructureModel.ext (toStructure_ofStructure S.1)
  right_inv c := Subtype.ext (ofStructure_toStructure c.1)

/-- The underlying configuration of `structureModelEquivModelsOf V φ S` is `ofStructure S.1`. -/
@[simp, grind =] theorem structureModelEquivModelsOf_apply_val (V : Type w) (φ : L.SentenceInf ι)
    (S : StructureModel V φ) : (structureModelEquivModelsOf V φ S).1 = @ofStructure L V S.1 := rfl

/-- For `[L.IsRelational]`, configuration encoding induces `StructureModelClasses V φ ≃
Quotient (isoSetoidOn V φ)` on every carrier `V`. -/
noncomputable def structureModelClassesEquivIsoSetoidOn (V : Type w) (φ : L.SentenceInf ι) :
    StructureModelClasses V φ ≃ Quotient (isoSetoidOn V φ) :=
  @Quotient.congr _ _ (structureModelIsoSetoid V φ) (isoSetoidOn V φ)
    (structureModelEquivModelsOf V φ) fun S₁ S₂ ↦ by
      rw [structureModelIsoSetoid_apply]
      refine Iff.trans ?_ (@isoSetoid_apply L _ V
        (structureModelEquivModelsOf V φ S₁).1 (structureModelEquivModelsOf V φ S₂).1).symm
      rw [structureModelEquivModelsOf_apply_val, structureModelEquivModelsOf_apply_val,
        toStructure_ofStructure, toStructure_ofStructure]

/-- Action of `structureModelClassesEquivIsoSetoidOn V φ` on `StructureModelClasses.mk S`. -/
@[simp, grind =] theorem structureModelClassesEquivIsoSetoidOn_mk (V : Type w)
    (φ : L.SentenceInf ι) (S : StructureModel V φ) :
    structureModelClassesEquivIsoSetoidOn V φ (.mk S) = ⟦structureModelEquivModelsOf V φ S⟧ := rfl

/-- For `[L.IsRelational]`, `AllCountableModelClasses φ ≃ ULift.{u} (CountableModelClasses φ)`. -/
noncomputable def allCountableModelClassesEquiv (φ : L.SentenceInf ι) :
    AllCountableModelClasses φ ≃ ULift.{u} (CountableModelClasses φ) :=
  ((structureModelClassesEquivIsoSetoidOn ℕ φ).sumCongr
    (_root_.Equiv.sigmaCongrRight fun n ↦
      structureModelClassesEquivIsoSetoidOn (Fin n) φ)).trans _root_.Equiv.ulift.symm

/-- Action of `allCountableModelClassesEquiv φ` on the infinite tier `.inl q`. -/
@[simp, grind =] theorem allCountableModelClassesEquiv_inl (φ : L.SentenceInf ι)
    (q : StructureModelClasses ℕ φ) : allCountableModelClassesEquiv φ (.inl q) =
      .up (.inl (structureModelClassesEquivIsoSetoidOn ℕ φ q)) := rfl

/-- Action of `allCountableModelClassesEquiv φ` on a finite tier `.inr ⟨n, q⟩`. -/
@[simp, grind =] theorem allCountableModelClassesEquiv_inr (φ : L.SentenceInf ι) {n : ℕ}
    (q : StructureModelClasses (Fin n) φ) : allCountableModelClassesEquiv φ (.inr ⟨n, q⟩) =
      .up (.inr ⟨n, structureModelClassesEquivIsoSetoidOn (Fin n) φ q⟩) := rfl

/-- For `[L.IsRelational]`, `allCountableModelCount φ = lift.{u} (countableModelCount φ)`. -/
@[simp, grind =] theorem allCountableModelCount_eq_lift (φ : L.SentenceInf ι) :
    allCountableModelCount φ = Cardinal.lift.{u} (countableModelCount φ) := by
  rw [allCountableModelCount_def, countableModelCount_def, ← Cardinal.mk_uLift]
  exact Cardinal.mk_congr (allCountableModelClassesEquiv φ)

end RelationalAgreement
section GraphTranslationBijection

universe u v w

/-- Reconstructed `L`-structure on `[IsEmpty V]` when `[IsEmpty (L.Functions 0)]`. -/
@[instance_reducible] def reconstructEmptyStructure {L : Language.{u, v}} {V : Type w} [IsEmpty V]
    [IsEmpty (L.Functions 0)] (G : L.graphLanguage.Structure V) : L.Structure V where
  funMap {n} f xs := match n with | 0 => isEmptyElim f | _ + 1 => isEmptyElim (xs 0)
  RelMap R xs := @Structure.RelMap L.graphLanguage V G _ (GraphRelation.base R) xs

/-- Base relation interpretation in `reconstructEmptyStructure G` matches `GraphRelation.base`. -/
@[simp, grind =] theorem relMap_reconstructEmptyStructure {L : Language.{u, v}} {V : Type w}
    [IsEmpty V] [IsEmpty (L.Functions 0)] (G : L.graphLanguage.Structure V) {n : ℕ}
    (R : L.Relations n) (xs : Fin n → V) :
    @Structure.RelMap L V (reconstructEmptyStructure G) n R xs ↔
      @Structure.RelMap L.graphLanguage V G n (GraphRelation.base R) xs := Iff.rfl

/-- Taking the graph expansion of `reconstructEmptyStructure G` recovers `G` on `[IsEmpty V]`. -/
@[simp, grind =] theorem graphExpansion_reconstructEmptyStructure {L : Language.{u, v}}
    {V : Type w} [IsEmpty V] [IsEmpty (L.Functions 0)] (G : L.graphLanguage.Structure V) :
    @graphExpansion L V (reconstructEmptyStructure G) = G := by
  apply Structure.ext
  · funext _ f; exact PEmpty.elim f
  · funext n S xs; cases S with
    | base R =>
      exact propext ((@graphExpansion_relMap_base L V (reconstructEmptyStructure G) n R xs).trans
        (relMap_reconstructEmptyStructure G R xs))
    | @graph k _ => exact isEmptyElim (xs (Fin.last k))

variable {L : Language.{u, v}} [Countable (Σ k, L.Functions k)]

/-- Graph expansion of `S ⊨ φ` satisfies `graphTranslationSentence φ`. -/
theorem graphExpansion_realize_graphTranslationSentence {V : Type w} (S : L.Structure V)
    {φ : L.Sentenceω} (hS : @SentenceInf.Realize L ℕ φ V S) :
    @SentenceInf.Realize L.graphLanguage ℕ (graphTranslationSentence φ) V
      (@graphExpansion L V S) := by
  let _ : L.Structure V := S; let _ : L.graphLanguage.Structure V := graphExpansion L V
  rw [graphTranslationSentence_def, SentenceInf.realize_inf]
  refine ⟨realize_graphAxiomsSentence_graphExpansion Set.univ Set.countable_univ V, ?_⟩
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_relationalize] using hS

/-- Models of `graphTranslationSentence φ` on `[IsEmpty V]` force `IsEmpty (L.Functions 0)`. -/
theorem graphModelsOf_isEmpty_functions_zero {V : Type w} [IsEmpty V] {φ : L.Sentenceω}
    (c : modelsOf (V := V) (graphTranslationSentence φ)) : IsEmpty (L.Functions 0) :=
  ⟨fun f₀ ↦ by
    obtain ⟨y, -⟩ := ((@realize_graphTranslationSentence L _ φ V c.1.toStructure).mp
      (mem_modelsOf.mp c.2)).1 f₀ Fin.elim0
    exact isEmptyElim y⟩

/-- Reconstructed structure on `Nonempty V` from `modelsOf φᵍʳ` satisfies `φ`. -/
theorem realize_reconstructStructure_of_graphModelsOf {V : Type w} (hV : Nonempty V)
    (φ : L.Sentenceω) (c : modelsOf (V := V) (graphTranslationSentence φ)) :
    @SentenceInf.Realize L ℕ φ V (@reconstructStructure L V c.1.toStructure hV) := by
  let _ := c.1.toStructure; let _ := @reconstructStructure L V c.1.toStructure hV
  have h := (realize_graphTranslationSentence φ V).mp (mem_modelsOf.mp c.2)
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using
    (@BoundedFormulaInf.realize_relationalize_reconstructStructure_of_existsUnique L Empty V
      c.1.toStructure hV 0 Set.univ (fun f _ xs ↦ h.1 f xs) φ (Set.subset_univ _) Empty.elim
      default).mp (by simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using h.2)

/-- Reconstructed structure on `IsEmpty V` from `modelsOf φᵍʳ` satisfies `φ`. -/
theorem realize_reconstructEmptyStructure_of_graphModelsOf {V : Type w} (hEV : IsEmpty V)
    (hEF : IsEmpty (L.Functions 0)) (φ : L.Sentenceω)
    (c : modelsOf (V := V) (graphTranslationSentence φ)) :
    @SentenceInf.Realize L ℕ φ V (@reconstructEmptyStructure L V hEV hEF c.1.toStructure) := by
  let S := @reconstructEmptyStructure L V hEV hEF c.1.toStructure
  have hrel : @SentenceInf.Realize L.graphLanguage ℕ φ.relationalize V (@graphExpansion L V S) :=
    (@graphExpansion_reconstructEmptyStructure L V hEV hEF c.1.toStructure).symm ▸
      ((@realize_graphTranslationSentence L _ φ V c.1.toStructure).mp (mem_modelsOf.mp c.2)).2
  let _ := S; let _ := @graphExpansion L V S
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_relationalize] using hrel

/-- Reconstructs `StructureModel V φ` from `modelsOf (V := V) φᵍʳ` on any carrier `V`. -/
noncomputable def graphModelsOfToStructureModel (V : Type w) (φ : L.Sentenceω)
    (c : modelsOf (V := V) (graphTranslationSentence φ)) : StructureModel V φ :=
  @dite (StructureModel V φ) (Nonempty V) (Classical.propDecidable (Nonempty V))
    (fun hV ↦ .mk (@reconstructStructure L V c.1.toStructure hV)
      (realize_reconstructStructure_of_graphModelsOf hV φ c))
    (fun hV ↦
      have hEV : IsEmpty V := not_nonempty_iff.mp hV
      have hEF : IsEmpty (L.Functions 0) := @graphModelsOf_isEmpty_functions_zero L _ V hEV φ c
      .mk (@reconstructEmptyStructure L V hEV hEF c.1.toStructure)
        (realize_reconstructEmptyStructure_of_graphModelsOf hEV hEF φ c))

/-- Bijection `StructureModel V φ ≃ modelsOf (V := V) φᵍʳ` on **every** carrier `V`. -/
noncomputable def structureModelEquivGraphTranslation (V : Type w) (φ : L.Sentenceω) :
    StructureModel V φ ≃ modelsOf (V := V) (graphTranslationSentence φ) where
  toFun S := ⟨@ofStructure L.graphLanguage V (@graphExpansion L V S.1), by
    rw [mem_modelsOf, toStructure_ofStructure]
    exact graphExpansion_realize_graphTranslationSentence S.1 S.2⟩
  invFun := graphModelsOfToStructureModel V φ
  left_inv S := by
    apply StructureModel.ext; by_cases hV : Nonempty V
    · rw [graphModelsOfToStructureModel, dite_eq_left_of_eq_true (eq_true hV),
        StructureModel.mk_fst, toStructure_ofStructure]
      exact @reconstructStructure_graphExpansion L V S.1 hV
    · have hEV : IsEmpty V := not_nonempty_iff.mp hV
      have hEF : IsEmpty (L.Functions 0) :=
        ⟨fun f₀ ↦ isEmptyElim (@Structure.funMap L V S.1 0 f₀ Fin.elim0)⟩
      rw [graphModelsOfToStructureModel, dite_eq_right_of_eq_false (eq_false hV),
        StructureModel.mk_fst]
      apply Structure.ext
      · funext k f xs
        cases k with | zero => exact isEmptyElim f | succ _ => exact isEmptyElim (xs 0)
      · funext k R xs; rw [eq_iff_iff, relMap_reconstructEmptyStructure, toStructure_ofStructure]
        exact @graphExpansion_relMap_base L V S.1 k R xs
  right_inv c := by
    ext1; let G : L.graphLanguage.Structure V := c.1.toStructure
    have h := (@realize_graphTranslationSentence L _ φ V G).mp (mem_modelsOf.mp c.2)
    suffices hGS : @graphExpansion L V (graphModelsOfToStructureModel V φ c).1 = G by
      dsimp only; rw [hGS]; exact ofStructure_toStructure c.1
    by_cases hV : Nonempty V
    · rw [graphModelsOfToStructureModel, dite_eq_left_of_eq_true (eq_true hV),
        StructureModel.mk_fst]
      apply Structure.ext
      · funext _ f; exact PEmpty.elim f
      · funext n S xs; cases S with
        | base R =>
          exact propext ((@graphExpansion_relMap_base L V (@reconstructStructure L V G hV) n R
            xs).trans (@relMap_reconstructStructure L V G hV n R xs))
        | @graph k f =>
          simpa only [graphExpansion_relMap_graph, Fin.snoc_init_self] using propext
            (@reconstructStructure_funMap_eq_iff L V G hV k f (h.1 f) (Fin.init xs)
              (xs (Fin.last k)))
    · have hEV : IsEmpty V := not_nonempty_iff.mp hV
      have hEF : IsEmpty (L.Functions 0) := @graphModelsOf_isEmpty_functions_zero L _ V hEV φ c
      rw [graphModelsOfToStructureModel, dite_eq_right_of_eq_false (eq_false hV),
        StructureModel.mk_fst]
      exact @graphExpansion_reconstructEmptyStructure L V hEV hEF G

/-- The underlying configuration of `structureModelEquivGraphTranslation V φ S` is the encoded
graph expansion of `S.1`. -/
@[simp, grind =] theorem structureModelEquivGraphTranslation_apply_val (V : Type w)
    (φ : L.Sentenceω) (S : StructureModel V φ) :
    (structureModelEquivGraphTranslation V φ S).1 =
      @ofStructure L.graphLanguage V (@graphExpansion L V S.1) := rfl

/-- **Exact carrier-by-carrier graph-translation bijection (including empty domains).**
For `[Countable (Σ k, L.Functions k)]`, `φ : L.Sentenceω`, and every carrier `V`, graph expansion
and configuration encoding induce `StructureModelClasses V φ ≃ Quotient (isoSetoidOn V φᵍʳ)`. -/
noncomputable def structureModelClassesEquivGraphTranslation (V : Type w) (φ : L.Sentenceω) :
    StructureModelClasses V φ ≃ Quotient (isoSetoidOn V (graphTranslationSentence φ)) :=
  @Quotient.congr _ _ (structureModelIsoSetoid V φ) (isoSetoidOn V (graphTranslationSentence φ))
    (structureModelEquivGraphTranslation V φ) fun S₁ S₂ ↦ by
      rw [structureModelIsoSetoid_apply]
      refine Iff.trans ?_ (@isoSetoid_apply L.graphLanguage _ V
        (structureModelEquivGraphTranslation V φ S₁).1
        (structureModelEquivGraphTranslation V φ S₂).1).symm
      rw [structureModelEquivGraphTranslation_apply_val,
        structureModelEquivGraphTranslation_apply_val,
        toStructure_ofStructure, toStructure_ofStructure]
      exact (@nonempty_equiv_graphExpanded_iff L V V S₁.1 S₂.1).symm

/-- Action of `structureModelClassesEquivGraphTranslation V φ` on `StructureModelClasses.mk S`. -/
@[simp, grind =] theorem structureModelClassesEquivGraphTranslation_mk (V : Type w)
    (φ : L.Sentenceω) (S : StructureModel V φ) :
    structureModelClassesEquivGraphTranslation V φ (.mk S) =
      ⟦structureModelEquivGraphTranslation V φ S⟧ := rfl

/-- Tiered bijection `AllCountableModelClasses φ ≃ CountableModelClasses φᵍʳ` in `max u v`. -/
noncomputable def allCountableModelClassesEquivGraphTranslation (φ : L.Sentenceω) :
    AllCountableModelClasses φ ≃ CountableModelClasses (graphTranslationSentence φ) :=
  (structureModelClassesEquivGraphTranslation ℕ φ).sumCongr
    (_root_.Equiv.sigmaCongrRight fun n ↦ structureModelClassesEquivGraphTranslation (Fin n) φ)

/-- Action of `allCountableModelClassesEquivGraphTranslation φ` on the infinite tier `.inl q`. -/
@[simp, grind =] theorem allCountableModelClassesEquivGraphTranslation_inl (φ : L.Sentenceω)
    (q : StructureModelClasses ℕ φ) : allCountableModelClassesEquivGraphTranslation φ (.inl q) =
      .inl (structureModelClassesEquivGraphTranslation ℕ φ q) := rfl

/-- Action of `allCountableModelClassesEquivGraphTranslation φ` on a finite tier `.inr ⟨n, q⟩`. -/
@[simp, grind =] theorem allCountableModelClassesEquivGraphTranslation_inr (φ : L.Sentenceω)
    {n : ℕ} (q : StructureModelClasses (Fin n) φ) :
    allCountableModelClassesEquivGraphTranslation φ (.inr ⟨n, q⟩) =
      .inr ⟨n, structureModelClassesEquivGraphTranslation (Fin n) φ q⟩ := rfl

/-- Graph-translation count identity `allCountableModelCount φ = countableModelCount φᵍʳ`. -/
@[simp, grind =] theorem allCountableModelCount_eq_graphTranslation (φ : L.Sentenceω) :
    allCountableModelCount φ = countableModelCount (graphTranslationSentence φ) := by
  rw [allCountableModelCount_def, countableModelCount_def]
  exact Cardinal.mk_congr (allCountableModelClassesEquivGraphTranslation φ)

end GraphTranslationBijection
section GraphTranslationWitnesses

/-- `[Nontrivial]` witness over `Language.constantsOn Bool` on `ℤ` (plus empty `⊥` witness). -/
theorem exists_nontrivial_structureModelClasses_constantsOn :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Countable V) (φ ψ : (constantsOn Bool).Sentenceω),
      Nontrivial (StructureModelClasses V φ) ∧
        Nontrivial (Quotient (isoSetoidOn V (graphTranslationSentence φ))) ∧
        IsEmpty (StructureModelClasses V ψ) := by
  let S₀ : (constantsOn Bool).Structure ℤ := constantsOn.structure fun _ ↦ (0 : ℤ)
  let S₁ : (constantsOn Bool).Structure ℤ := constantsOn.structure fun b ↦ if b then (1 : ℤ) else 0
  let M₀ : StructureModel ℤ (⊤ : (constantsOn Bool).Sentenceω) := .mk S₀ (by let _ := S₀; simp)
  let M₁ : StructureModel ℤ (⊤ : (constantsOn Bool).Sentenceω) := .mk S₁ (by let _ := S₁; simp)
  have hnt : Nontrivial (StructureModelClasses ℤ (⊤ : (constantsOn Bool).Sentenceω)) :=
    ⟨⟨.mk M₀, .mk M₁, fun heq ↦ by
      obtain ⟨e⟩ := StructureModelClasses.mk_eq_mk_iff.mp heq
      exact zero_ne_one ((@Language.Equiv.map_fun' _ ℤ ℤ M₀.1 M₁.1 e 0 false Fin.elim0).symm.trans
        (@Language.Equiv.map_fun' _ ℤ ℤ M₀.1 M₁.1 e 0 true Fin.elim0))⟩⟩
  exact ⟨ℤ, inferInstance, inferInstance, ⊤, ⊥, hnt, (structureModelClassesEquivGraphTranslation ℤ
    (⊤ : (constantsOn Bool).Sentenceω)).symm.nontrivial, ⟨fun q ↦ Quotient.inductionOn q fun S ↦ by
      let _ := S.1; exact SentenceInf.realize_bot.mp S.2⟩⟩

/-- Boundary witness: constants force `StructureModelClasses (Fin 0) ⊤` and its `φᵍʳ` quotient to be
empty. -/
theorem exists_empty_structureModelClasses_constantsOn_fin_zero :
    IsEmpty (StructureModelClasses (Fin 0) (⊤ : (constantsOn Bool).Sentenceω)) ∧
      IsEmpty (Quotient (isoSetoidOn (Fin 0)
        (graphTranslationSentence (⊤ : (constantsOn Bool).Sentenceω)))) :=
  have h : IsEmpty (StructureModelClasses (Fin 0) (⊤ : (constantsOn Bool).Sentenceω)) :=
    ⟨fun q ↦ Quotient.inductionOn q fun S ↦
      Fin.elim0 (@Structure.funMap (constantsOn Bool) (Fin 0) S.1 0 true Fin.elim0)⟩
  ⟨h, (structureModelClassesEquivGraphTranslation (Fin 0)
    (⊤ : (constantsOn Bool).Sentenceω)).symm.isEmpty⟩

/-- Constant-free unary-function witness: `StructureModelClasses ℤ ⊤` is `[Nontrivial]` and `Fin 0`
is `Nonempty`. -/
theorem exists_nonempty_structureModelClasses_unaryFunc_fin_zero :
    ∃ (L : Language.{0, 0}) (_ : Countable L.Symbols),
      Nonempty (L.Functions 1) ∧ IsEmpty (L.Functions 0) ∧
        Nontrivial (StructureModelClasses ℤ (⊤ : L.Sentenceω)) ∧
        Nonempty (StructureModelClasses (Fin 0) (⊤ : L.Sentenceω)) ∧
        Nonempty (Quotient (isoSetoidOn (Fin 0) (graphTranslationSentence (⊤ : L.Sentenceω)))) := by
  let L₁ : Language.{0, 0} :=
    { Functions := fun n ↦ match n with | 1 => Unit | _ => Empty, Relations := fun _ ↦ Empty }
  have hcntF : Countable (Σ k, L₁.Functions k) :=
    @Function.Surjective.countable Unit (Σ k, L₁.Functions k) inferInstance (fun u ↦ ⟨1, u⟩)
      fun ⟨k, f⟩ ↦ match k, f with | 0, f => f.elim | 1, f => ⟨f, rfl⟩ | _ + 2, f => f.elim
  have hcntR : Countable (Σ k, L₁.Relations k) := by
    have _ : IsEmpty (Σ k, L₁.Relations k) := ⟨fun ⟨_, r⟩ ↦ Empty.elim r⟩; infer_instance
  let Zid : L₁.Structure ℤ :=
    { funMap := fun {n} f xs ↦ match n, f with | 1, () => xs 0, RelMap := fun r _ ↦ r.elim }
  let Z0 : L₁.Structure ℤ :=
    { funMap := fun {n} f _ ↦ match n, f with | 1, () => 0, RelMap := fun r _ ↦ r.elim }
  let M₁ : StructureModel ℤ (⊤ : L₁.Sentenceω) := .mk Zid (by let _ := Zid; simp)
  let M₂ : StructureModel ℤ (⊤ : L₁.Sentenceω) := .mk Z0 (by let _ := Z0; simp)
  have hntZ : Nontrivial (StructureModelClasses ℤ (⊤ : L₁.Sentenceω)) :=
    ⟨⟨.mk M₁, .mk M₂, fun heq ↦ by
      obtain ⟨e⟩ := StructureModelClasses.mk_eq_mk_iff.mp heq
      exact zero_ne_one ((@Language.Equiv.toEquiv L₁ ℤ ℤ M₁.1 M₂.1 e).injective
        ((@Language.Equiv.map_fun' L₁ ℤ ℤ M₁.1 M₂.1 e 1 () fun _ ↦ 0).trans
          (@Language.Equiv.map_fun' L₁ ℤ ℤ M₁.1 M₂.1 e 1 () fun _ ↦ 1).symm))⟩⟩
  let S₀ : L₁.Structure (Fin 0) :=
    { funMap := fun {n} f xs ↦ match n, f with | 1, () => Fin.elim0 (xs 0)
      RelMap := fun r _ ↦ r.elim }
  have hne : Nonempty (StructureModelClasses (Fin 0) (⊤ : L₁.Sentenceω)) :=
    ⟨.mk (.mk S₀ (by let _ := S₀; simp))⟩
  exact ⟨L₁, @instCountableSum _ _ hcntF hcntR, ⟨()⟩, inferInstanceAs (IsEmpty Empty), hntZ, hne,
    (@structureModelClassesEquivGraphTranslation L₁ hcntF (Fin 0) ⊤).nonempty_congr.mp hne⟩

end GraphTranslationWitnesses
section GeneralMorleyAndSpectrum

universe u v w uι

/-- Total relation countability of `L.graphLanguage` when `L` has countable symbol totals. -/
instance instCountableSigmaRelationsGraphLanguage {L : Language.{u, v}}
    [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)] :
    Countable (Σ n, L.graphLanguage.Relations n) :=
  Function.Surjective.countable (f := Sum.elim (baseRelSym (L := L)) graphRelSym) fun S ↦ by
    rcases baseRelSym_or_graphRelSym S with ⟨R, hR⟩ | ⟨f, hf⟩
    · exact ⟨Sum.inl R, hR⟩
    · exact ⟨Sum.inr f, hf⟩

/-- Per-arity countability of `L.GraphRelation n` under countable symbol totals. -/
instance instCountableGraphRelation {L : Language.{u, v}}
    [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)] (n : ℕ) :
    Countable (L.GraphRelation n) :=
  countable_relations_of_countable_sigma (L := L.graphLanguage) n

/-- **Morley's countable model dichotomy** over `[Countable L.Symbols]` and `[Countable ι]`. -/
theorem morley_allCountableModelCount {L : Language.{u, v}} [Countable L.Symbols]
    {ι : Type uι} [Countable ι] (φ : L.SentenceInf ι) :
    allCountableModelCount φ ≤ ℵ₁ ∨ allCountableModelCount φ = 𝔠 := by
  let _ : Encodable ι := Encodable.ofCountable ι
  rw [← allCountableModelCount_toOmega φ, allCountableModelCount_eq_graphTranslation]
  exact morley_countableModelCount (graphTranslationSentence φ.toOmega)

/-- Morley's `ℕ`-tier dichotomy over `[Countable L.Symbols]` and `[Countable ι]`. -/
theorem mk_structureModelClasses_nat_le_aleph_one_or_eq_continuum {L : Language.{u, v}}
    [Countable L.Symbols] {ι : Type uι} [Countable ι] (φ : L.SentenceInf ι) :
    #(StructureModelClasses ℕ φ) ≤ ℵ₁ ∨ #(StructureModelClasses ℕ φ) = 𝔠 := by
  let _ : Encodable ι := Encodable.ofCountable ι
  have heq : #(StructureModelClasses ℕ φ) =
      #(Quotient (isoSetoidOn ℕ (graphTranslationSentence φ.toOmega))) := by
    rw [← Cardinal.mk_congr (structureModelClassesReindexEquiv ℕ (.ofEncodable ι) φ),
      ← BoundedFormulaInf.toOmega_def]
    exact Cardinal.mk_congr (structureModelClassesEquivGraphTranslation ℕ φ.toOmega)
  rw [heq]
  exact mk_quotient_isoSetoidOn_nat_le_aleph_one_or_eq_continuum
    (graphTranslationSentence φ.toOmega)

namespace Theory

open _root_.PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid carrierModelIsoSetoid_apply
    isomorphismSpectrum card_carrierModelClasses_eq_isomorphismSpectrum)

variable {L : Language.{u, v}}

/-- Over `[Countable L.Symbols]`, `BoundedFormula.toOmega '' T` is countable for any `T`. -/
theorem countable_image_toOmega [Countable L.Symbols] (T : L.Theory) :
    (BoundedFormula.toOmega '' T).Countable := (Set.to_countable T).image BoundedFormula.toOmega

/-- Bijection `CarrierModel T V ≃ StructureModel V (Theoryω.conjunction ...)` on `[Nonempty V]`. -/
noncomputable def carrierModelEquivStructureModel (T : L.Theory) (V : Type w) [hV : Nonempty V]
    (hT : (BoundedFormula.toOmega '' T).Countable) :
    CarrierModel T V ≃
      StructureModel V (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT) where
  toFun S := .mk S.1
    ((@Theoryω.realize_conjunction_iff L (BoundedFormula.toOmega '' T) V S.1 hT).mpr
      ((@Theoryω.model_image_toOmega_iff L V S.1 T).mpr S.is_model))
  invFun S := ⟨S.1, hV, (@Theoryω.model_image_toOmega_iff L V S.1 T).mp
    ((@Theoryω.realize_conjunction_iff L (BoundedFormula.toOmega '' T) V S.1 hT).mp S.2)⟩
  left_inv _ := CarrierModel.ext rfl
  right_inv _ := StructureModel.ext rfl

/-- The underlying `L.Structure V` of `T.carrierModelEquivStructureModel V hT S` is `S.1`. -/
@[simp, grind =] theorem carrierModelEquivStructureModel_apply_fst (T : L.Theory) (V : Type w)
    [Nonempty V] (hT : (BoundedFormula.toOmega '' T).Countable) (S : CarrierModel T V) :
    (T.carrierModelEquivStructureModel V hT S).1 = S.1 := rfl

/-- Bijection `CarrierModelClasses T V ≃ StructureModelClasses V (Theoryω.conjunction ...)`. -/
noncomputable def carrierModelClassesEquivStructureModelClasses (T : L.Theory) (V : Type w)
    [Nonempty V] (hT : (BoundedFormula.toOmega '' T).Countable) :
    CarrierModelClasses T V ≃
      StructureModelClasses V (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT) :=
  @Quotient.congr _ _ (carrierModelIsoSetoid T V)
    (structureModelIsoSetoid V (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT))
    (T.carrierModelEquivStructureModel V hT) fun _ _ ↦ by
      rw [carrierModelIsoSetoid_apply, structureModelIsoSetoid_apply]; rfl

/-- Action of `T.carrierModelClassesEquivStructureModelClasses V hT` on
`CarrierModelClasses.mk S`. -/
@[simp, grind =] theorem carrierModelClassesEquivStructureModelClasses_mk (T : L.Theory)
    (V : Type w) [Nonempty V] (hT : (BoundedFormula.toOmega '' T).Countable)
    (S : CarrierModel T V) :
    T.carrierModelClassesEquivStructureModelClasses V hT (.mk S) =
      .mk (T.carrierModelEquivStructureModel V hT S) := rfl

/-- Three-term decomposition of `allCountableModelCount (Theoryω.conjunction ...)` into `Fin 0`
models, `isomorphismSpectrum T ℵ₀`, and `∑ n, isomorphismSpectrum T (n + 1)`. -/
theorem allCountableModelCount_conjunction_image_toOmega (T : L.Theory)
    (hT : (BoundedFormula.toOmega '' T).Countable) :
    allCountableModelCount (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT) =
      #(StructureModelClasses (Fin 0) (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT)) +
        isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) +
        Cardinal.sum fun n : ℕ ↦ isomorphismSpectrum T ((n + 1 : ℕ) : Cardinal.{0}) := by
  have hV {V : Type} [Nonempty V] {κ : Cardinal.{0}} (hκ : #V = κ) :
      #(StructureModelClasses V (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT)) =
        isomorphismSpectrum T κ :=
    (Cardinal.mk_congr (T.carrierModelClassesEquivStructureModelClasses V hT).symm).trans
      (card_carrierModelClasses_eq_isomorphismSpectrum T hκ)
  rw [allCountableModelCount_eq_add_sum, Cardinal.sum_nat_eq_add_sum_succ, hV Cardinal.mk_nat,
    funext fun n ↦ hV (Cardinal.mk_fin (n + 1)), ← add_assoc,
    add_comm (isomorphismSpectrum T (ℵ₀ : Cardinal.{0}))]

/-- **Morley's First-Order Countable Spectrum Dichotomy** over `[Countable L.Symbols]` (with zero
extra countability hypothesis on `T`). -/
theorem isomorphismSpectrum_aleph0_le_aleph_one_or_eq_continuum [Countable L.Symbols]
    (T : L.Theory) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ ∨
      isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  have hT := T.countable_image_toOmega
  rw [(card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat).symm.trans
    (Cardinal.mk_congr (T.carrierModelClassesEquivStructureModelClasses ℕ hT))]
  exact mk_structureModelClasses_nat_le_aleph_one_or_eq_continuum
    (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT)

end Theory
end GeneralMorleyAndSpectrum
section RelationalGraphLanguageEquiv

universe u v

/-- Language equivalence `L ≃ᴸ L.graphLanguage` when `[L.IsRelational]`. -/
def baseGraphLEquiv (L : Language.{u, v}) [L.IsRelational] : L ≃ᴸ L.graphLanguage where
  toLHom := ⟨fun {_} f ↦ isEmptyElim f, fun {_} R ↦ GraphRelation.base R⟩
  invLHom := ⟨fun {_} f ↦ PEmpty.elim f, fun {_} S ↦ match S with
    | .base R => R | .graph f => isEmptyElim f⟩
  left_inv := LHom.funext (funext fun _ ↦ funext fun f ↦ isEmptyElim f)
    (funext fun _ ↦ funext fun _ ↦ rfl)
  right_inv := LHom.funext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
    (funext fun _ ↦ funext fun S ↦ by cases S with | base _ => rfl | graph f => exact isEmptyElim f)

/-- A relational language `L` automatically has countably many (namely zero) function symbols. -/
instance instCountableSigmaFunctionsOfIsRelational (L : Language.{u, v}) [L.IsRelational] :
    Countable (Σ k, L.Functions k) := by
  have _ : IsEmpty (Σ k, L.Functions k) := ⟨fun ⟨_, f⟩ ↦ isEmptyElim f⟩; infer_instance

private lemma realize_baseGraphLEquiv_iff_graphTranslationSentence {L : Language.{u, v}}
    [L.IsRelational] {W : Type*} [G : L.graphLanguage.Structure W] (φ : L.Sentenceω) :
    SentenceInf.Realize ((baseGraphLEquiv L).toLHom.onBoundedFormulaInf φ) W ↔
      SentenceInf.Realize (graphTranslationSentence φ) W := by
  let S : L.Structure W := (baseGraphLEquiv L).toLHom.reduct W
  have hGS : @graphExpansion L W S = G := by
    apply Structure.ext
    · funext _ f; exact PEmpty.elim f
    · funext n R xs; cases R with
      | base R => exact propext (@graphExpansion_relMap_base L W S n R xs)
      | graph f => exact isEmptyElim f
  have h₁ := @LHom.realize_sentenceInf_onBoundedFormulaInf L L.graphLanguage ℕ
    (baseGraphLEquiv L).toLHom W S G
    (@LHom.isExpansionOn_reduct L L.graphLanguage (baseGraphLEquiv L).toLHom W G) φ
  suffices h₂ : @SentenceInf.Realize L.graphLanguage ℕ (graphTranslationSentence φ) W G ↔
      @SentenceInf.Realize L ℕ φ W S from h₁.trans h₂.symm
  rw [← hGS]
  refine ⟨fun hgr ↦ ?_, fun hφ ↦ graphExpansion_realize_graphTranslationSentence S hφ⟩
  let _ : L.Structure W := S; let _ : L.graphLanguage.Structure W := @graphExpansion L W S
  rw [graphTranslationSentence_def] at hgr
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_relationalize] using (SentenceInf.realize_inf.mp hgr).2

/-- For `[L.IsRelational]`, `φᵍʳ` has perfectly many countable models iff `φ` does. -/
@[simp, grind =] theorem hasPerfectlyManyCountableModels_graphTranslationSentence_iff
    {L : Language.{u, v}} [L.IsRelational] (φ : L.Sentenceω) :
    HasPerfectlyManyCountableModels (graphTranslationSentence φ) ↔
      HasPerfectlyManyCountableModels φ := by
  have hmod {V : Type} : modelsOf (V := V) (graphTranslationSentence φ) =
      modelsOf (V := V) ((baseGraphLEquiv L).toLHom.onBoundedFormulaInf φ) := by
    ext c; rw [mem_modelsOf, mem_modelsOf]
    exact (@realize_baseGraphLEquiv_iff_graphTranslationSentence L _ V c.toStructure φ).symm
  have hperf : HasPerfectlyManyCountableModels (graphTranslationSentence φ) ↔
      HasPerfectlyManyCountableModels ((baseGraphLEquiv L).toLHom.onBoundedFormulaInf φ) := by
    simp only [hasPerfectlyManyCountableModels_iff, hmod]
  exact hperf.trans ((baseGraphLEquiv L).hasPerfectlyManyCountableModels_onBoundedFormulaInf_iff φ)

end RelationalGraphLanguageEquiv
end FirstOrder.Language

namespace TauCeti

section PolymorphicVaughtHelpers

universe u v u' v' uι

private def uliftLanguage (L₀ : Language.{0, 0}) : Language.{u, v} :=
  ⟨fun n ↦ ULift.{u} (L₀.Functions n), fun n ↦ ULift.{v} (L₀.Relations n)⟩

private def uliftLanguageEquiv (L₀ : Language.{0, 0}) : L₀ ≃ᴸ uliftLanguage.{u, v} L₀ where
  toLHom := ⟨fun {_} f ↦ .up f, fun {_} R ↦ .up R⟩
  invLHom := ⟨fun {_} f ↦ f.down, fun {_} R ↦ R.down⟩
  left_inv := LHom.funext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)
  right_inv := LHom.funext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)

private instance instIsRelationalUliftLanguage (L₀ : Language.{0, 0}) [L₀.IsRelational] :
    (uliftLanguage.{u, v} L₀).IsRelational := fun _ ↦ _root_.Equiv.ulift.isEmpty

private instance instCountableSigmaRelationsUliftLanguage (L₀ : Language.{0, 0})
    [Countable (Σ n, L₀.Relations n)] :
    Countable (Σ n, (uliftLanguage.{u, v} L₀).Relations n) :=
  Countable.of_equiv _ (_root_.Equiv.sigmaCongrRight fun _ ↦ _root_.Equiv.ulift.symm)

private lemma modelsOf_reindex_eq {L : Language.{u, v}} [L.IsRelational] {ι : Type uι} {κ : Type*}
    (V : Type*) (c : IndexCoding ι κ) (φ : L.SentenceInf ι) :
    modelsOf (V := V) (φ.reindex c) = modelsOf (V := V) φ := by
  ext cfg; let _ : L.Structure V := cfg.toStructure
  simp only [mem_modelsOf, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_reindex]

private lemma countableModelCount_reindex_eq {L : Language.{u, v}} [L.IsRelational] {ι : Type uι}
    {κ : Type*} (c : IndexCoding ι κ) (φ : L.SentenceInf ι) :
    countableModelCount (φ.reindex c) = countableModelCount φ :=
  have h {V} := modelsOf_reindex_eq V c φ
  le_antisymm (countableModelCount_le_of_subset h.le fun _ ↦ h.le)
    (countableModelCount_le_of_subset h.ge fun _ ↦ h.ge)

private lemma hasVaughtDichotomy_reindex_iff {L : Language.{u, v}} [L.IsRelational] {ι : Type uι}
    {κ : Type*} (c : IndexCoding ι κ) (φ : L.SentenceInf ι) :
    HasVaughtDichotomy (φ.reindex c) ↔ HasVaughtDichotomy φ := by
  simp only [hasVaughtDichotomy_iff, countableModelCount_reindex_eq,
    hasPerfectlyManyCountableModels_iff, modelsOf_reindex_eq]

private lemma hasVaughtCount_reindex_iff {L : Language.{u, v}} [L.IsRelational] {ι : Type uι}
    {κ : Type*} (c : IndexCoding ι κ) (φ : L.SentenceInf ι) :
    HasVaughtCount (φ.reindex c) ↔ HasVaughtCount φ := by
  simp only [hasVaughtCount_iff, countableModelCount_reindex_eq]

private lemma countableModelCount_onBoundedFormulaInf_le_aleph0_iff {L : Language.{u, v}}
    {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational] (e : L ≃ᴸ L')
    {ι : Type uι} (φ : L.SentenceInf ι) :
    countableModelCount (e.toLHom.onBoundedFormulaInf φ) ≤ ℵ₀ ↔ countableModelCount φ ≤ ℵ₀ := by
  rw [← Cardinal.lift_le_aleph0.{v', v}, ← e.lift_countableModelCount_onBoundedFormulaInf φ,
    Cardinal.lift_le_aleph0]

private lemma hasVaughtDichotomy_onBoundedFormulaInf_iff {L : Language.{u, v}}
    {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational] (e : L ≃ᴸ L')
    {ι : Type uι} (φ : L.SentenceInf ι) :
    HasVaughtDichotomy (e.toLHom.onBoundedFormulaInf φ) ↔ HasVaughtDichotomy φ := by
  rw [hasVaughtDichotomy_iff, hasVaughtDichotomy_iff,
    e.hasPerfectlyManyCountableModels_onBoundedFormulaInf_iff]
  exact or_congr_left (countableModelCount_onBoundedFormulaInf_le_aleph0_iff e φ)

private lemma hasVaughtCount_onBoundedFormulaInf_iff {L : Language.{u, v}}
    {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational] (e : L ≃ᴸ L')
    {ι : Type uι} (φ : L.SentenceInf ι) :
    HasVaughtCount (e.toLHom.onBoundedFormulaInf φ) ↔ HasVaughtCount φ := by
  rw [hasVaughtCount_iff, hasVaughtCount_iff]
  refine or_congr (countableModelCount_onBoundedFormulaInf_le_aleph0_iff e φ) ?_
  have h₁ : countableModelCount (e.toLHom.onBoundedFormulaInf φ) = 𝔠 ↔
      Cardinal.lift.{v} (countableModelCount (e.toLHom.onBoundedFormulaInf φ)) =
        (𝔠 : Cardinal.{max v' v}) := by rw [← Cardinal.lift_inj.{v', v}, Cardinal.lift_continuum]
  have h₂ : countableModelCount φ = 𝔠 ↔
      Cardinal.lift.{v'} (countableModelCount φ) = (𝔠 : Cardinal.{max v v'}) := by
    rw [← Cardinal.lift_inj.{v, v'}, Cardinal.lift_continuum]
  rw [h₁, h₂, e.lift_countableModelCount_onBoundedFormulaInf φ]

end PolymorphicVaughtHelpers
section PolymorphicVaught

/-- Polymorphic equivalence of Vaught's conjecture over relational signatures. -/
theorem vaughtConjecture_iff_polymorphic_relational.{u, v, uι} :
    VaughtConjecture ↔
      ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtDichotomy φ := by
  rw [vaughtConjecture_iff]; refine ⟨fun hVC L _ _ ι _ φ ↦ ?_, fun hpoly L₀ _ _ φ₀ ↦ ?_⟩
  · let _ : Encodable ι := Encodable.ofCountable ι
    rw [← hasVaughtDichotomy_reindex_iff (.ofEncodable ι) φ,
      ← hasVaughtDichotomy_onBoundedFormulaInf_iff L.smallPresentationEquiv]
    exact hVC L.smallPresentation
      (L.smallPresentationEquiv.toLHom.onBoundedFormulaInf (φ.reindex (.ofEncodable ι)))
  · let e := uliftLanguageEquiv.{u, v} L₀
    let c : IndexCoding ℕ (ULift.{uι} ℕ) := .ofEquiv _root_.Equiv.ulift.symm
    have h := hpoly (uliftLanguage.{u, v} L₀) (ULift.{uι} ℕ)
      ((e.toLHom.onBoundedFormulaInf φ₀).reindex c)
    rwa [hasVaughtDichotomy_reindex_iff, hasVaughtDichotomy_onBoundedFormulaInf_iff] at h

/-- Polymorphic equivalence of Vaught's conjecture via graph translation. -/
theorem vaughtConjecture_iff_polymorphic_graphTranslation.{u, v} :
    VaughtConjecture ↔
      ∀ (L : Language.{u, v}) [Countable L.Symbols] (φ : L.Sentenceω),
        allCountableModelCount φ ≤ ℵ₀ ∨
          HasPerfectlyManyCountableModels (graphTranslationSentence φ) := by
  refine ⟨fun hVC L _ φ ↦ ?_, fun hgr ↦ vaughtConjecture_iff.mpr fun L₀ _ _ φ₀ ↦ ?_⟩
  · have hd := vaughtConjecture_iff_polymorphic_relational.{u, max u v, 0}.mp hVC
      L.graphLanguage ℕ (graphTranslationSentence φ)
    rwa [hasVaughtDichotomy_iff, ← allCountableModelCount_eq_graphTranslation] at hd
  · let e := uliftLanguageEquiv.{u, v} L₀
    rcases hgr (uliftLanguage.{u, v} L₀) (e.toLHom.onBoundedFormulaInf φ₀) with hle | hperf
    · rw [allCountableModelCount_eq_lift, Cardinal.lift_le_aleph0,
        countableModelCount_onBoundedFormulaInf_le_aleph0_iff] at hle
      exact hasVaughtDichotomy_iff.mpr (.inl hle)
    · rw [hasPerfectlyManyCountableModels_graphTranslationSentence_iff,
        e.hasPerfectlyManyCountableModels_onBoundedFormulaInf_iff] at hperf
      exact hasVaughtDichotomy_iff.mpr (.inr hperf)

/-- Equivalence of polymorphic relational and graph-translated Vaught conjectures. -/
theorem vaughtConjecture_polymorphic_relational_iff_graphTranslation.{u, v, uι} :
    (∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
      (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtDichotomy φ) ↔
    (∀ (L : Language.{u, v}) [Countable L.Symbols] (φ : L.Sentenceω),
      allCountableModelCount φ ≤ ℵ₀ ∨
        HasPerfectlyManyCountableModels (graphTranslationSentence φ)) :=
  vaughtConjecture_iff_polymorphic_relational.{u, v, uι}.symm.trans
    vaughtConjecture_iff_polymorphic_graphTranslation.{u, v}

/-- **Three-way universe-, index-, and signature-polymorphic equivalence for Vaught's conjecture**
across `(a)` `TauCeti.VaughtConjecture`, `(b)` countable relational `L : Language.{u, v}` and
countable `ι : Type uι`, and `(c)` arbitrary countable `L : Language.{u, v}` via `φᵍʳ`. -/
theorem vaughtConjecture_polymorphic_tfae.{u, v, uι} :
    [VaughtConjecture,
      ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtDichotomy φ,
      ∀ (L : Language.{u, v}) [Countable L.Symbols] (φ : L.Sentenceω),
        allCountableModelCount φ ≤ ℵ₀ ∨
          HasPerfectlyManyCountableModels (graphTranslationSentence φ)].TFAE := by
  refine List.tfae_of_forall (b := VaughtConjecture) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact vaughtConjecture_iff_polymorphic_relational.{u, v, uι}.symm
  · exact vaughtConjecture_iff_polymorphic_graphTranslation.{u, v}.symm

/-- Polymorphic equivalence of the cardinal Vaught conjecture over relational signatures. -/
theorem cardinalVaughtConjecture_iff_polymorphic_relational.{u, v, uι} :
    CardinalVaughtConjecture ↔
      ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtCount φ := by
  rw [cardinalVaughtConjecture_iff]; refine ⟨fun hCVC L _ _ ι _ φ ↦ ?_, fun hpoly L₀ _ _ φ₀ ↦ ?_⟩
  · let _ : Encodable ι := Encodable.ofCountable ι
    rw [← hasVaughtCount_reindex_iff (.ofEncodable ι) φ,
      ← hasVaughtCount_onBoundedFormulaInf_iff L.smallPresentationEquiv]
    exact hCVC L.smallPresentation
      (L.smallPresentationEquiv.toLHom.onBoundedFormulaInf (φ.reindex (.ofEncodable ι)))
  · let e := uliftLanguageEquiv.{u, v} L₀
    let c : IndexCoding ℕ (ULift.{uι} ℕ) := .ofEquiv _root_.Equiv.ulift.symm
    have h := hpoly (uliftLanguage.{u, v} L₀) (ULift.{uι} ℕ)
      ((e.toLHom.onBoundedFormulaInf φ₀).reindex c)
    rwa [hasVaughtCount_reindex_iff, hasVaughtCount_onBoundedFormulaInf_iff] at h

/-- Polymorphic equivalence of the cardinal Vaught conjecture over arbitrary signatures. -/
theorem cardinalVaughtConjecture_iff_polymorphic_general.{u, v, uι} :
    CardinalVaughtConjecture ↔
      ∀ (L : Language.{u, v}) [Countable L.Symbols] (ι : Type uι) [Countable ι]
        (φ : L.SentenceInf ι),
        allCountableModelCount φ ≤ ℵ₀ ∨ allCountableModelCount φ = 𝔠 := by
  refine ⟨fun hCVC L _ ι _ φ ↦ ?_, fun hgen ↦ cardinalVaughtConjecture_iff.mpr fun L₀ _ _ φ₀ ↦ ?_⟩
  · let _ : Encodable ι := Encodable.ofCountable ι
    have hc := cardinalVaughtConjecture_iff_polymorphic_relational.{u, max u v, 0}.mp hCVC
      L.graphLanguage ℕ (graphTranslationSentence φ.toOmega)
    rwa [hasVaughtCount_iff, ← allCountableModelCount_eq_graphTranslation,
      allCountableModelCount_toOmega] at hc
  · let e := uliftLanguageEquiv.{u, v} L₀
    let c : IndexCoding ℕ (ULift.{uι} ℕ) := .ofEquiv _root_.Equiv.ulift.symm
    have hψ := hgen (uliftLanguage.{u, v} L₀) (ULift.{uι} ℕ)
      ((e.toLHom.onBoundedFormulaInf φ₀).reindex c)
    rw [allCountableModelCount_reindex, allCountableModelCount_eq_lift,
      Cardinal.lift_le_aleph0] at hψ
    rcases hψ with hle | heq
    · rw [countableModelCount_onBoundedFormulaInf_le_aleph0_iff] at hle
      exact hasVaughtCount_iff.mpr (.inl hle)
    · have heq' : countableModelCount (e.toLHom.onBoundedFormulaInf φ₀) = 𝔠 := by
        rw [← Cardinal.lift_inj.{v, u}, Cardinal.lift_continuum]; exact heq
      exact (hasVaughtCount_onBoundedFormulaInf_iff e φ₀).mp (hasVaughtCount_iff.mpr (.inr heq'))

/-- Equivalence of polymorphic relational and general-signature cardinal Vaught conjectures. -/
theorem cardinalVaughtConjecture_polymorphic_relational_iff_general.{u, v, uι} :
    (∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
      (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtCount φ) ↔
    (∀ (L : Language.{u, v}) [Countable L.Symbols] (ι : Type uι) [Countable ι]
      (φ : L.SentenceInf ι),
      allCountableModelCount φ ≤ ℵ₀ ∨ allCountableModelCount φ = 𝔠) :=
  cardinalVaughtConjecture_iff_polymorphic_relational.{u, v, uι}.symm.trans
    cardinalVaughtConjecture_iff_polymorphic_general.{u, v, uι}

/-- **Three-way universe-, index-, and signature-polymorphic equivalence for the cardinal Vaught
conjecture** across `(a)` `TauCeti.CardinalVaughtConjecture`, `(b)` countable relational
`L : Language.{u, v}`, and `(c)` arbitrary countable `L : Language.{u, v}` and `ι : Type uι`. -/
theorem cardinalVaughtConjecture_polymorphic_tfae.{u, v, uι} :
    [CardinalVaughtConjecture,
      ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (ι : Type uι) [Countable ι] (φ : L.SentenceInf ι), HasVaughtCount φ,
      ∀ (L : Language.{u, v}) [Countable L.Symbols] (ι : Type uι) [Countable ι]
        (φ : L.SentenceInf ι),
        allCountableModelCount φ ≤ ℵ₀ ∨ allCountableModelCount φ = 𝔠].TFAE := by
  refine List.tfae_of_forall (b := CardinalVaughtConjecture) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact cardinalVaughtConjecture_iff_polymorphic_relational.{u, v, uι}.symm
  · exact cardinalVaughtConjecture_iff_polymorphic_general.{u, v, uι}.symm

end PolymorphicVaught

end TauCeti
