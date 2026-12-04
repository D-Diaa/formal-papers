module

public import PaperLib.AlgebraicGeometry.RationalPoint.PseudoAlgebraicallyClosed
public import PaperLib.ModelTheory.Algebra.IsAlgClosed
public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
public import PaperLib.ModelTheory.MultiSorted.StratifiedTheory
public import PaperLib.ModelTheory.Saturation.Frayne
public import PaperLib.RingTheory.Henselian.Valuation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.RingTheory.LaurentSeries.LocalField

/-!
# Multi-Sorted Ring and Three-Sorted Valued Field Languages, Residue Bridges, and Field Theories

This module formalizes the multi-sorted ring language `FirstOrder.MSLanguage.ring`, the
three-sorted language of valued fields `FirstOrder.MSLanguage.ValuedFieldLanguage` and its
uniformizer expansion `FirstOrder.MSLanguage.ValuedFieldUniformizerLanguage`, the residue structure
map and primitive-recursive syntactic residue interpretation, large fields, global fields, the
place existential closedness conjecture (`Field.LargeFieldPlaceExistentialConjecture`), and
canonical first-order theories of fields and equicharacteristic henselian valued fields.

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.theoryOfClass`, `FirstOrder.MSLanguage.MSStruct.reduct`,
  `FirstOrder.MSLanguage.ring`, `FirstOrder.MSLanguage.MSStruct.ofRing`,
  `FirstOrder.MSLanguage.ringCharNeSentence`, `FirstOrder.MSLanguage.msFieldTheory`,
  `FirstOrder.MSLanguage.msFieldCharZeroTheory`: multi-sorted ring language, effective Gödel
  coding, characteristic inequality sentences, and field theories.
- `FirstOrder.MSLanguage.ValuedFieldSort`, `FirstOrder.MSLanguage.ValuedFieldLanguage`,
  `FirstOrder.MSLanguage.ValuedFieldUniformizerLanguage`,
  `FirstOrder.MSLanguage.valuedFieldToUniformizerLHom`: three-sorted valued-field languages,
  effective coding instances, and effective language inclusion.
- `FirstOrder.MSLanguage.residueMSStruct`, `FirstOrder.MSLanguage.residueUniformizerMSStruct`,
  `FirstOrder.MSLanguage.residueInterpretSentence`,
  `FirstOrder.MSLanguage.residueInterpretUniformizerSentence`,
  `FirstOrder.MSLanguage.realize_residueInterpretSentence`,
  `FirstOrder.MSLanguage.primrec_residueInterpretSentence`: residue-field structure functor and
  primitive-recursive syntactic interpretation preserving quantifier-free and bounded-existential
  fragments.
- `Valuation.HasMinimalPositiveValue`, `FirstOrder.MSLanguage.MSStruct.ofValuedField`,
  `FirstOrder.MSLanguage.MSStruct.ofValuedFieldWithUniformizer`,
  `FirstOrder.MSLanguage.laurentValuationResidueFieldEquiv`: canonical three-sorted structures
  induced by valued fields and formal Laurent series `K⸨X⸩` with uniformizer `X`.
- `Field.IsLargeField`, `Field.IsGlobalField`,
  `Field.LargeFieldPlaceExistentialConjecture`, `Field.LargeFieldPlaceExistentialConjectureOver`,
  `FirstOrder.MSLanguage.msInfiniteFieldTheory`, `FirstOrder.MSLanguage.msFiniteFieldTheory`,
  `FirstOrder.MSLanguage.msPseudofiniteFieldTheory`, `FirstOrder.MSLanguage.msPrimeFieldTheory`,
  `FirstOrder.MSLanguage.msPACFieldTheory`, `FirstOrder.MSLanguage.msLargeFieldTheory`,
  `FirstOrder.MSLanguage.msGlobalFieldTheory`, `FirstOrder.MSLanguage.msValuedFieldTheory`,
  `FirstOrder.MSLanguage.msEquicharHenselianNontrivialTheory`,
  `FirstOrder.MSLanguage.msEquicharHenselianUniformizerTheory`,
  `FirstOrder.MSLanguage.msEquicharZeroHenselianUniformizerTheory`: canonical field predicates,
  place conjecture, and field/valued-field theories with Laurent-series residue surjectivity.
-/

public section

open scoped FirstOrder FirstOrder.MSLanguage LaurentSeries PowerSeries WithZero

/-! ### 1. Multi-Sorted Ring Language, Class Theories, and Characteristic Sentences -/

namespace FirstOrder.MSLanguage

open CodingAux

section ClassTheoryAndReduct

universe u v w
variable {S : Type w} {L L' : MSLanguage.{u, v, w} S}

/-- Common `L`-theory `Th(𝒞) = ⋂_{M ∈ 𝒞} Th(M)` of a class `C` of bundled nonempty-sort
`L`-structures. -/
@[expose] def MSTheory.theoryOfClass (C : Set (MSStruct L)) : L.MSTheory :=
  ⋂ M ∈ C, M.completeTheory

theorem MSTheory.mem_theoryOfClass {C : Set (MSStruct L)} {φ : L.MSSentence} :
    φ ∈ MSTheory.theoryOfClass C ↔ ∀ M ∈ C, M.Realize φ := by
  simp [theoryOfClass, MSStruct.mem_completeTheory]

theorem MSTheory.models_theoryOfClass_of_mem {C : Set (MSStruct L)} {M : MSStruct L}
    (hM : M ∈ C) : M.Models (MSTheory.theoryOfClass C) :=
  fun _ hφ ↦ (MSTheory.mem_theoryOfClass.mp hφ) M hM

theorem MSTheory.theoryOfClass_anti {C₁ C₂ : Set (MSStruct L)} (h : C₁ ⊆ C₂) :
    MSTheory.theoryOfClass C₂ ⊆ MSTheory.theoryOfClass C₁ :=
  fun _ hφ ↦ MSTheory.mem_theoryOfClass.mpr fun M hM ↦
    (MSTheory.mem_theoryOfClass.mp hφ) M (h hM)

@[simp] theorem MSTheory.theoryOfClass_consequencesNonempty (C : Set (MSStruct L)) :
    (MSTheory.theoryOfClass C).consequencesNonempty = MSTheory.theoryOfClass C := by
  refine Set.Subset.antisymm (fun φ hm ↦ MSTheory.mem_theoryOfClass.mpr fun M hM ↦ ?_)
    (MSTheory.theoryOfClass C).subset_consequencesNonempty
  exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) M
    (MSTheory.models_theoryOfClass_of_mem hM)

/-- Reduct of a bundled nonempty-sort `L'`-structure along a language morphism `ϕ : L →ᴸ L'`. -/
@[expose] def MSStruct.reduct (ϕ : L →ᴸ L') (M : MSStruct L') : MSStruct L :=
  @MSStruct.mk S L M.carrier (ϕ.reduct M.carrier) M.nonempty

@[simp] theorem MSStruct.realize_reduct_iff (ϕ : L →ᴸ L') (M : MSStruct L')
    (φ : L.MSSentence) :
    (M.reduct ϕ).Realize φ ↔ M.Realize (ϕ.onSentence φ) := by
  let _ : L.MSStructure M.carrier := ϕ.reduct M.carrier
  let _ : L'.MSStructure M.carrier := M.struc
  have _ : @LHom.IsExpansionOn S L L' ϕ M.carrier (ϕ.reduct M.carrier) M.struc :=
    ϕ.isExpansionOn_reduct M.carrier
  change @MSSentence.Realize S L M.carrier (ϕ.reduct M.carrier) φ ↔
    @MSSentence.Realize S L' M.carrier M.struc (ϕ.onSentence φ)
  exact (ϕ.realize_onSentence (M := M.carrier) φ).symm

/-- `ϕ.onBoundedFormula` preserves `IsQF`. -/
theorem LHom.isQF_onBoundedFormula (ϕ : L →ᴸ L') {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : (ϕ.onBoundedFormula φ).IsQF := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [MSBoundedFormula.isQF_iff] at h ⊢
    rw [MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at h
    change (ϕ.onBoundedFormula φ₁).isQFBool && (ϕ.onBoundedFormula φ₂).isQFBool = true
    rw [ih₁ h.1, ih₂ h.2]
    rfl
  | all _ _ => exact Bool.noConfusion h

/-- `ϕ.onBoundedFormula` preserves `IsPrenexExistentialBounded n`. -/
theorem LHom.isPrenexExistentialBounded_onBoundedFormula (ϕ : L →ᴸ L') {α : S → Type*}
    {n : ℕ} {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexExistentialBounded n) :
    (ϕ.onBoundedFormula φ).IsPrenexExistentialBounded n := by
  induction h with
  | of_isQF hqf => exact .of_isQF (ϕ.isQF_onBoundedFormula hqf)
  | ex s _ ih =>
    change ((ϕ.onBoundedFormula _).ex s).IsPrenexExistentialBounded _
    exact .ex s ih

/-- `ϕ.onBoundedFormula` preserves `IsPrenexExistential`. -/
theorem LHom.isPrenexExistential_onBoundedFormula (ϕ : L →ᴸ L') {α : S → Type*}
    {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexExistential) :
    (ϕ.onBoundedFormula φ).IsPrenexExistential := by
  induction h with
  | of_isQF hqf => exact .of_isQF (ϕ.isQF_onBoundedFormula hqf)
  | ex s _ ih =>
    change ((ϕ.onBoundedFormula _).ex s).IsPrenexExistential
    exact .ex s ih

/-- `ϕ.onSentence` maps `existentialBounded L n` into `existentialBounded L' n`. -/
theorem LHom.mapsTo_onSentence_existentialBounded (ϕ : L →ᴸ L') (n : ℕ) :
    Set.MapsTo ϕ.onSentence (MSFragment.existentialBounded L n)
      (MSFragment.existentialBounded L' n) := by
  intro φ hφ
  have hcm : MSFragment.ClosureMem { ψ : L.MSSentence | ψ.IsPrenexExistentialBounded n } φ := hφ
  clear hφ
  induction hcm with
  | of_mem hp =>
    exact MSFragment.subset_closure _ (ϕ.isPrenexExistentialBounded_onBoundedFormula hp)
  | top => exact (MSFragment.existentialBounded L' n).top_mem
  | bot => exact (MSFragment.existentialBounded L' n).bot_mem
  | inf _ _ ih₁ ih₂ => exact (MSFragment.existentialBounded L' n).inf_mem ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact (MSFragment.existentialBounded L' n).sup_mem ih₁ ih₂

/-- `ϕ.onSentence` maps `existential L` into `existential L'`. -/
theorem LHom.mapsTo_onSentence_existential (ϕ : L →ᴸ L') :
    Set.MapsTo ϕ.onSentence (MSFragment.existential L) (MSFragment.existential L') := by
  intro φ hφ
  have hcm : MSFragment.ClosureMem { ψ : L.MSSentence | ψ.IsPrenexExistential } φ := hφ
  clear hφ
  induction hcm with
  | of_mem hp =>
    exact MSFragment.subset_closure _ (ϕ.isPrenexExistential_onBoundedFormula hp)
  | top => exact (MSFragment.existential L').top_mem
  | bot => exact (MSFragment.existential L').bot_mem
  | inf _ _ ih₁ ih₂ => exact (MSFragment.existential L').inf_mem ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact (MSFragment.existential L').sup_mem ih₁ ih₂

end ClassTheoryAndReduct

section RingLanguage

/-- The multi-sorted language of rings over the singleton sort `Unit`, canonically isomorphic to
`FirstOrder.Language.ring`. -/
abbrev ring : MSLanguage.{0, 0, 0} Unit :=
  MSLanguage.ofSingleSorted FirstOrder.Language.ring

/-- Symbol encoder for `FirstOrder.ringFunc`. -/
@[expose] def ringFuncCode : ∀ {n : ℕ}, FirstOrder.ringFunc n → ℕ
  | _, .add => 0 | _, .mul => 1 | _, .neg => 2 | _, .zero => 3 | _, .one => 4

/-- Symbol decoder for `MSLanguage.ring`. -/
@[expose] def ringFuncDecode :
    ℕ → Option (Σ (n : ℕ) (σ : Fin n → Unit) (s : Unit), MSLanguage.ring.Functions n σ s)
  | 0 => some ⟨2, fun _ ↦ (), (), FirstOrder.Ring.addFunc⟩
  | 1 => some ⟨2, fun _ ↦ (), (), FirstOrder.Ring.mulFunc⟩
  | 2 => some ⟨1, fun _ ↦ (), (), FirstOrder.Ring.negFunc⟩
  | 3 => some ⟨0, fun _ ↦ (), (), FirstOrder.Ring.zeroFunc⟩
  | 4 => some ⟨0, fun _ ↦ (), (), FirstOrder.Ring.oneFunc⟩
  | _ + 5 => none

/-- Canonical `EffectiveMSLanguage` instance on `MSLanguage.ring`. -/
instance instEffectiveMSLanguageRing : EffectiveMSLanguage Unit MSLanguage.ring :=
  EffectiveMSLanguage.ofBounded
    (fun {_ _ _} (f : FirstOrder.ringFunc _) ↦ ringFuncCode f)
    ringFuncDecode
    (fun {n σ s} f ↦ by
      have hσ : σ = fun _ ↦ () := Subsingleton.elim _ _
      have hs : s = () := Subsingleton.elim _ _
      subst hσ; subst hs
      have hdec : ∀ (m : ℕ) (f₀ : FirstOrder.ringFunc m),
          ringFuncDecode (ringFuncCode f₀) =
            some ⟨m, fun _ ↦ (), (), (f₀ : MSLanguage.ring.Functions m (fun _ ↦ ()) ())⟩ := by
        intro m f₀; cases f₀ <;> rfl
      exact hdec n f)
    5 (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩; rfl)
    (fun R ↦ R.elim) (fun _ ↦ none) (fun R ↦ R.elim) 0 (fun _ _ ↦ rfl)

/-- Bundled `MSStruct MSLanguage.ring` associated to a ring `R : Type`. -/
@[expose] def MSStruct.ofRing (R : Type) [Ring R] : MSStruct MSLanguage.ring :=
  @MSStruct.mk Unit MSLanguage.ring (fun _ ↦ R)
    (MSStructure.ofSingleSorted (FirstOrder.Ring.compatibleRingOfRing R).toStructure)
    (fun _ ↦ ⟨0⟩)

/-- Ring-isomorphic rings have identical complete theories in `MSLanguage.ring`. -/
theorem MSStruct.completeTheory_ofRing_eq_of_ringEquiv {R S : Type} [Ring R] [Ring S]
    (e : R ≃+* S) :
    (MSStruct.ofRing R).completeTheory = (MSStruct.ofRing S).completeTheory := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing S
  let eL : FirstOrder.Language.ring.Equiv R S :=
    (FirstOrder.Ring.languageEquivEquivRingEquiv (R := R) (S := S)).symm e
  let eMS : MSLanguage.Equiv MSLanguage.ring (fun _ : Unit ↦ R) (fun _ : Unit ↦ S) :=
    MSLanguage.Equiv.equivSingleSorted.symm eL
  ext φ
  exact eMS.realize_sentence φ

theorem MSStruct.fragmentTheory_ofRing_eq_of_ringEquiv {R S : Type} [Ring R] [Ring S]
    (e : R ≃+* S) (F : Set MSLanguage.ring.MSSentence) :
    (MSStruct.ofRing R).fragmentTheory F = (MSStruct.ofRing S).fragmentTheory F := by
  rw [MSStruct.fragmentTheory_def, MSStruct.fragmentTheory_def,
    MSStruct.completeTheory_ofRing_eq_of_ringEquiv e]

/-- Multi-sorted theory of fields `F` in `MSLanguage.ring`. -/
@[expose] def msFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.equivSingleSorted.symm FirstOrder.Language.Theory.field

/-- Every field `K : Type` yields a model `MSStruct.ofRing K` of `msFieldTheory`. -/
theorem models_msFieldTheory_ofRing (K : Type) [Field K] :
    (MSStruct.ofRing K).Models msFieldTheory := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have hmod : FirstOrder.Language.Theory.field.Model K := inferInstance
  have heq : MSTheory.equivSingleSorted msFieldTheory = FirstOrder.Language.Theory.field :=
    MSTheory.equivSingleSorted.apply_symm_apply FirstOrder.Language.Theory.field
  have hmod' : FirstOrder.Language.Theory.Model K
      (MSTheory.equivSingleSorted msFieldTheory) := heq.symm ▸ hmod
  exact (MSTheory.models_equivSingleSorted (M := K) msFieldTheory).mp hmod'

private lemma compatibleRing_toStructure_eq {R : Type*} [Add R] [Mul R] [Neg R] [One R] [Zero R]
    (c₁ c₂ : FirstOrder.Ring.CompatibleRing R) :
    c₁.toStructure = c₂.toStructure := by
  have hfun : @FirstOrder.Language.Structure.funMap FirstOrder.Language.ring R c₁.toStructure =
      @FirstOrder.Language.Structure.funMap FirstOrder.Language.ring R c₂.toStructure := by
    funext n f x
    cases f with
    | add => exact (c₁.funMap_add x).trans (c₂.funMap_add x).symm
    | mul => exact (c₁.funMap_mul x).trans (c₂.funMap_mul x).symm
    | neg => exact (c₁.funMap_neg x).trans (c₂.funMap_neg x).symm
    | zero => exact (c₁.funMap_zero x).trans (c₂.funMap_zero x).symm
    | one => exact (c₁.funMap_one x).trans (c₂.funMap_one x).symm
  have hrel : @FirstOrder.Language.Structure.RelMap FirstOrder.Language.ring R c₁.toStructure =
      @FirstOrder.Language.Structure.RelMap FirstOrder.Language.ring R c₂.toStructure := by
    funext n r
    exact r.elim
  cases hs₁ : c₁.toStructure with
  | mk f₁ r₁ =>
    cases hs₂ : c₂.toStructure with
    | mk f₂ r₂ =>
      rw [hs₁, hs₂] at hfun hrel
      dsimp at hfun hrel
      subst hfun; subst hrel; rfl

/-- Every model `M : MSStruct MSLanguage.ring` of `msFieldTheory` is equal to `MSStruct.ofRing K`
for a field structure on `K = M.carrier ()`. -/
theorem exists_field_of_models_msFieldTheory (M : MSStruct MSLanguage.ring)
    (hM : M.Models msFieldTheory) :
    ∃ (K : Type) (inst : Field K), M = @MSStruct.ofRing K inst.toRing := by
  cases M with
  | @mk car struc hne =>
    have hcar : car = fun _ : Unit ↦ car () := funext fun u ↦ by cases u; rfl
    revert struc hne hM
    rw [hcar]
    intro struc hne hM
    let K : Type := car ()
    let instS₀ : FirstOrder.Language.ring.Structure K := MSStructure.toSingleSorted struc
    have hstr : MSStructure.ofSingleSorted instS₀ = struc :=
      MSStructure.equivSingleSorted.left_inv struc
    have hM' : @MSTheory.Models Unit MSLanguage.ring (fun _ : Unit ↦ K)
        (MSStructure.ofSingleSorted instS₀) msFieldTheory := hstr.symm ▸ hM
    have hmod_eq : MSTheory.equivSingleSorted msFieldTheory = FirstOrder.Language.Theory.field :=
      MSTheory.equivSingleSorted.apply_symm_apply FirstOrder.Language.Theory.field
    have hmod₀ : FirstOrder.Language.Theory.field.Model K :=
      hmod_eq ▸ (MSTheory.models_equivSingleSorted (M := K) msFieldTheory).mpr hM'
    let instF : Field K := FirstOrder.Field.fieldOfModelField K
    let c₁ : @FirstOrder.Ring.CompatibleRing K instF.toAdd instF.toMul instF.toNeg
        instF.toOne instF.toZero :=
      FirstOrder.Field.compatibleRingOfModelField K
    let c₂ : @FirstOrder.Ring.CompatibleRing K instF.toAdd instF.toMul instF.toNeg
        instF.toOne instF.toZero :=
      @FirstOrder.Ring.compatibleRingOfRing K instF.toAdd instF.toMul instF.toNeg
        instF.toOne instF.toZero
    refine ⟨K, instF, ?_⟩
    congr 1
    apply MSStructure.equivSingleSorted.injective
    exact @compatibleRing_toStructure_eq K instF.toAdd instF.toMul instF.toNeg
      instF.toOne instF.toZero c₁ c₂

private abbrev ringZeroSym : MSLanguage.ring.Functions 0 (fun _ ↦ ()) () :=
  FirstOrder.Ring.zeroFunc

private abbrev ringOneSym : MSLanguage.ring.Functions 0 (fun _ ↦ ()) () :=
  FirstOrder.Ring.oneFunc

private abbrev ringAddSym : MSLanguage.ring.Functions 2 (fun _ ↦ ()) () :=
  FirstOrder.Ring.addFunc

private def ringZeroTerm : MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar [] ()) () :=
  MSTerm.func ringZeroSym Fin.elim0

private def ringOneTerm : MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar [] ()) () :=
  MSTerm.func ringOneSym Fin.elim0

private def ringAddTerm (t₁ t₂ : MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar [] ()) ()) :
    MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar [] ()) () :=
  MSTerm.func ringAddSym fun i ↦ if i.1 = 0 then t₁ else t₂

private def natOneSumTerm : ℕ → MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar [] ()) ()
  | 0 => ringZeroTerm
  | n + 1 => ringAddTerm (natOneSumTerm n) ringOneTerm

/-- Quantifier-free `MSLanguage.ring`-sentence `ρ_n` expressing `¬(1 + ⋯ + 1 = 0)` (`n` summands),
asserting that a ring does not have characteristic dividing `n`. -/
def ringCharNeSentence (n : ℕ) : MSLanguage.ring.MSSentence :=
  ∼(MSBoundedFormula.equal (natOneSumTerm n) ringZeroTerm)

theorem isQF_ringCharNeSentence (n : ℕ) : (ringCharNeSentence n).IsQF := by
  rfl

theorem isQF_neg_ringCharNeSentence (n : ℕ) : (∼(ringCharNeSentence n)).IsQF := by
  rfl

theorem ringCharNeSentence_mem_existentialBounded (n m : ℕ) :
    ringCharNeSentence n ∈ MSFragment.existentialBounded MSLanguage.ring m :=
  MSFragment.subset_closure _
    (MSBoundedFormula.IsPrenexExistentialBounded.mono (Nat.zero_le m)
      (.of_isQF (isQF_ringCharNeSentence n)))

theorem neg_ringCharNeSentence_mem_existentialBounded (n m : ℕ) :
    ∼(ringCharNeSentence n) ∈ MSFragment.existentialBounded MSLanguage.ring m :=
  MSFragment.subset_closure _
    (MSBoundedFormula.IsPrenexExistentialBounded.mono (Nat.zero_le m)
      (.of_isQF (isQF_neg_ringCharNeSentence n)))

theorem ringCharNeSentence_mem_existential (n : ℕ) :
    ringCharNeSentence n ∈ MSFragment.existential MSLanguage.ring :=
  MSFragment.subset_closure _ (.of_isQF (isQF_ringCharNeSentence n))

theorem neg_ringCharNeSentence_mem_existential (n : ℕ) :
    ∼(ringCharNeSentence n) ∈ MSFragment.existential MSLanguage.ring :=
  MSFragment.subset_closure _ (.of_isQF (isQF_neg_ringCharNeSentence n))

/-- The map `n ↦ ringCharNeSentence n` is primitive recursive. -/
theorem primrec_ringCharNeSentence : Primrec ringCharNeSentence := by
  let zCode : ℕ := ringZeroTerm.encodeClosed
  let oCode : ℕ := ringOneTerm.encodeClosed
  let step : ℕ → ℕ := fun acc ↦ Nat.pair 1 (Encodable.encode [acc, oCode])
  have hstep : Primrec step :=
    pPair (.const 1) (Primrec.encode.comp (pCons .id (pCons (.const oCode) (.const []))))
  let termCode : ℕ → ℕ := Nat.rec zCode (fun _ acc ↦ step acc)
  have htermCode : Primrec termCode :=
    Primrec.nat_rec₁ zCode (Primrec₂.mk (hstep.comp .snd))
  have hterm_eq : ∀ n : ℕ, (natOneSumTerm n).encodeClosed = termCode n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      have hfn : (List.ofFn fun i : Fin 2 ↦
          ((if i.1 = 0 then natOneSumTerm m else ringOneTerm)).encodeClosed) =
          [(natOneSumTerm m).encodeClosed, oCode] := rfl
      rw [natOneSumTerm, ringAddTerm, MSTerm.encodeClosed_func]
      have hf0 : EffectiveMSLanguage.encodeFunc (S := Unit)
          (L := MSLanguage.ring) ringAddSym = 0 := rfl
      rw [hf0, hfn, ih]
  refine Primrec.encode_iff.mp ?_
  refine (pPair (.const 3) (pPair (pPair (.const 1)
    (pPair (.const 0) (pPair htermCode (.const zCode)))) (.const 0))).of_eq fun n ↦ ?_
  change _ = ((MSBoundedFormula.equal (natOneSumTerm n) ringZeroTerm).imp .falsum).encodeClosed
  simp only [MSBoundedFormula.encodeClosed_imp, MSBoundedFormula.encodeClosed_equal,
    MSBoundedFormula.encodeClosed_falsum, hterm_eq n, zCode]
  rfl

/-- In `MSStruct.ofRing R`, `ringCharNeSentence n` holds if and only if `(n : R) ≠ 0`. -/
theorem realize_ringCharNeSentence_ofRing (R : Type) [Ring R] (n : ℕ) :
    (MSStruct.ofRing R).Realize (ringCharNeSentence n) ↔ (n : R) ≠ 0 := by
  let _ : MSLanguage.ring.MSStructure (fun _ : Unit ↦ R) :=
    MSStructure.ofSingleSorted (FirstOrder.Ring.compatibleRingOfRing R).toStructure
  let envR : ∀ s : Unit, Empty ⊕ BVar [] () → R :=
    fun _ ↦ Sum.elim Empty.elim (@BVar.elimNil Unit (fun _ ↦ R) ())
  have hterm : ∀ k : ℕ,
      (natOneSumTerm k).realize (M := fun _ : Unit ↦ R) envR = (k : R) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      rfl
    | succ m ih =>
      rw [natOneSumTerm, ringAddTerm, MSTerm.realize_func]
      change (if (0 : Fin 2).1 = 0 then (natOneSumTerm m).realize envR
          else ringOneTerm.realize envR) +
        (if (1 : Fin 2).1 = 0 then (natOneSumTerm m).realize envR
          else ringOneTerm.realize envR) = ((m + 1 : ℕ) : R)
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [ih]
      have h1 : ringOneTerm.realize (M := fun _ : Unit ↦ R) envR = (1 : R) := rfl
      rw [h1, Nat.cast_add, Nat.cast_one]
  have hz : ringZeroTerm.realize (M := fun _ : Unit ↦ R) envR = (0 : R) := rfl
  change ¬ ((natOneSumTerm n).realize (M := fun _ : Unit ↦ R) envR =
    ringZeroTerm.realize (M := fun _ : Unit ↦ R) envR) ↔ (n : R) ≠ 0
  rw [hterm n, hz]

/-- Theory `F_0` of fields of characteristic zero in `MSLanguage.ring`. -/
@[expose] def msFieldCharZeroTheory : MSLanguage.ring.MSTheory :=
  msFieldTheory ∪ { φ | ∃ n : ℕ, 1 ≤ n ∧ φ = ringCharNeSentence n }

theorem msFieldCharZeroTheory_consequencesNonempty :
    msFieldCharZeroTheory.consequencesNonempty =
      msFieldTheory.stratifiedAt ringCharNeSentence 0 := by
  rfl

end RingLanguage

/-! ### 2. Three-Sorted Valued Field Languages (`L_val` and `L_val(ϖ)`) -/

section ValuedFieldSignature

/-- The three sorts of the valued-field language: residue field `k` (encoded as `0`), valued field
`K` (encoded as `1`), and value group with infinity `Γ` (encoded as `2`). -/
inductive ValuedFieldSort : Type
  /-- Residue field sort `k`. -/
  | residueField : ValuedFieldSort
  /-- Valued field sort `K`. -/
  | field : ValuedFieldSort
  /-- Value group with infinity sort `Γ`. -/
  | valueGroup : ValuedFieldSort
  deriving DecidableEq, Repr

/-- Explicit equivalence `ValuedFieldSort ≃ Fin 3` mapping `.residueField ↦ 0`. -/
def ValuedFieldSort.equivFin3 : ValuedFieldSort ≃ Fin 3 where
  toFun
    | .residueField => 0 | .field => 1 | .valueGroup => 2
  invFun
    | ⟨0, _⟩ => .residueField | ⟨1, _⟩ => .field | ⟨2, _⟩ => .valueGroup
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instPrimcodableValuedFieldSort : Primcodable ValuedFieldSort :=
  Primcodable.ofEquiv (Fin 3) ValuedFieldSort.equivFin3

@[simp] lemma encode_valuedFieldSort_residueField :
    Encodable.encode ValuedFieldSort.residueField = 0 := by
  rfl

/-- Function symbols of the three-sorted language of valued fields `ValuedFieldLanguage`. -/
inductive ValuedFieldFunc :
    ∀ (n : ℕ), (Fin n → ValuedFieldSort) → ValuedFieldSort → Type
  | addRes : ValuedFieldFunc 2 (fun _ ↦ .residueField) .residueField
  | mulRes : ValuedFieldFunc 2 (fun _ ↦ .residueField) .residueField
  | negRes : ValuedFieldFunc 1 (fun _ ↦ .residueField) .residueField
  | zeroRes : ValuedFieldFunc 0 (fun _ ↦ .residueField) .residueField
  | oneRes : ValuedFieldFunc 0 (fun _ ↦ .residueField) .residueField
  | addK : ValuedFieldFunc 2 (fun _ ↦ .field) .field
  | mulK : ValuedFieldFunc 2 (fun _ ↦ .field) .field
  | negK : ValuedFieldFunc 1 (fun _ ↦ .field) .field
  | zeroK : ValuedFieldFunc 0 (fun _ ↦ .field) .field
  | oneK : ValuedFieldFunc 0 (fun _ ↦ .field) .field
  | addGamma : ValuedFieldFunc 2 (fun _ ↦ .valueGroup) .valueGroup
  | zeroGamma : ValuedFieldFunc 0 (fun _ ↦ .valueGroup) .valueGroup
  | inftyGamma : ValuedFieldFunc 0 (fun _ ↦ .valueGroup) .valueGroup
  | valMap : ValuedFieldFunc 1 (fun _ ↦ .field) .valueGroup
  | resMap : ValuedFieldFunc 1 (fun _ ↦ .field) .residueField

/-- Relation symbols of `ValuedFieldLanguage` (strict order `<^Γ` on `valueGroup`). -/
inductive ValuedFieldRel : ∀ (n : ℕ), (Fin n → ValuedFieldSort) → Type
  | ltGamma : ValuedFieldRel 2 (fun _ ↦ .valueGroup)

/-- The three-sorted language of valued fields `L_val`. -/
@[expose] def ValuedFieldLanguage : MSLanguage.{0, 0, 0} ValuedFieldSort where
  Functions := ValuedFieldFunc
  Relations := ValuedFieldRel

/-- Function symbols of the uniformizer-expanded valued-field language `L_val(ϖ)`. -/
inductive ValuedFieldUniformizerFunc :
    ∀ (n : ℕ), (Fin n → ValuedFieldSort) → ValuedFieldSort → Type
  | base {n : ℕ} {σ : Fin n → ValuedFieldSort} {s : ValuedFieldSort} :
      ValuedFieldFunc n σ s → ValuedFieldUniformizerFunc n σ s
  | uniformizer : ValuedFieldUniformizerFunc 0 (fun _ ↦ .field) .field

/-- The three-sorted language of valued fields with a distinguished uniformizer constant
`L_val(ϖ)`. -/
@[expose] def ValuedFieldUniformizerLanguage : MSLanguage.{0, 0, 0} ValuedFieldSort where
  Functions := ValuedFieldUniformizerFunc
  Relations := ValuedFieldRel

/-- Canonical language inclusion `L_val →ᴸ L_val(ϖ)`. -/
@[expose] def valuedFieldToUniformizerLHom :
    ValuedFieldLanguage →ᴸ ValuedFieldUniformizerLanguage where
  onFunction := ValuedFieldUniformizerFunc.base
  onRelation := id

/-- Symbol encoder for `ValuedFieldFunc`. -/
@[expose] def ValuedFieldFunc.code :
    ∀ {n : ℕ} {σ : Fin n → ValuedFieldSort} {s : ValuedFieldSort},
      ValuedFieldFunc n σ s → ℕ
  | _, _, _, .addRes => 0 | _, _, _, .mulRes => 1 | _, _, _, .negRes => 2
  | _, _, _, .zeroRes => 3 | _, _, _, .oneRes => 4
  | _, _, _, .addK => 5 | _, _, _, .mulK => 6 | _, _, _, .negK => 7
  | _, _, _, .zeroK => 8 | _, _, _, .oneK => 9
  | _, _, _, .addGamma => 10 | _, _, _, .zeroGamma => 11 | _, _, _, .inftyGamma => 12
  | _, _, _, .valMap => 13 | _, _, _, .resMap => 14

/-- Symbol decoder for `ValuedFieldFunc`. -/
@[expose] def ValuedFieldFunc.decode :
    ℕ → Option (Σ (n : ℕ) (σ : Fin n → ValuedFieldSort) (s : ValuedFieldSort),
      ValuedFieldFunc n σ s)
  | 0 => some ⟨2, fun _ ↦ .residueField, .residueField, .addRes⟩
  | 1 => some ⟨2, fun _ ↦ .residueField, .residueField, .mulRes⟩
  | 2 => some ⟨1, fun _ ↦ .residueField, .residueField, .negRes⟩
  | 3 => some ⟨0, fun _ ↦ .residueField, .residueField, .zeroRes⟩
  | 4 => some ⟨0, fun _ ↦ .residueField, .residueField, .oneRes⟩
  | 5 => some ⟨2, fun _ ↦ .field, .field, .addK⟩
  | 6 => some ⟨2, fun _ ↦ .field, .field, .mulK⟩
  | 7 => some ⟨1, fun _ ↦ .field, .field, .negK⟩
  | 8 => some ⟨0, fun _ ↦ .field, .field, .zeroK⟩
  | 9 => some ⟨0, fun _ ↦ .field, .field, .oneK⟩
  | 10 => some ⟨2, fun _ ↦ .valueGroup, .valueGroup, .addGamma⟩
  | 11 => some ⟨0, fun _ ↦ .valueGroup, .valueGroup, .zeroGamma⟩
  | 12 => some ⟨0, fun _ ↦ .valueGroup, .valueGroup, .inftyGamma⟩
  | 13 => some ⟨1, fun _ ↦ .field, .valueGroup, .valMap⟩
  | 14 => some ⟨1, fun _ ↦ .field, .residueField, .resMap⟩
  | _ + 15 => none

/-- Canonical `EffectiveMSLanguage` instance on `ValuedFieldLanguage`. -/
instance instEffectiveMSLanguageValuedField :
    EffectiveMSLanguage ValuedFieldSort ValuedFieldLanguage :=
  EffectiveMSLanguage.ofBounded
    ValuedFieldFunc.code
    ValuedFieldFunc.decode
    (fun f ↦ by cases f <;> rfl)
    15 (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 15 := ⟨k - 15, by omega⟩; rfl)
    (fun R ↦ match R with | .ltGamma => 0)
    (fun k ↦ match k with | 0 => some ⟨2, fun _ ↦ .valueGroup, .ltGamma⟩ | _ + 1 => none)
    (fun R ↦ by cases R; rfl)
    1 (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rfl)

/-- Canonical `EffectiveMSLanguage` instance on `ValuedFieldUniformizerLanguage`. -/
instance instEffectiveMSLanguageValuedFieldUniformizer :
    EffectiveMSLanguage ValuedFieldSort ValuedFieldUniformizerLanguage :=
  EffectiveMSLanguage.ofBounded
    (fun f ↦ match f with | .base g => g.code | .uniformizer => 15)
    (fun k ↦
      if k = 15 then some ⟨0, fun _ ↦ .field, .field, .uniformizer⟩
      else if k < 15 then (ValuedFieldFunc.decode k).map fun ⟨n, σ, s, f⟩ ↦ ⟨n, σ, s, .base f⟩
      else none)
    (fun f ↦ by cases f with | base g => cases g <;> rfl | uniformizer => rfl)
    16 (fun k hk ↦ by
      have hne : k ≠ 15 := by omega
      have hlt : ¬ k < 15 := by omega
      simp [hne, hlt])
    (fun R ↦ match R with | .ltGamma => 0)
    (fun k ↦ match k with | 0 => some ⟨2, fun _ ↦ .valueGroup, .ltGamma⟩ | _ + 1 => none)
    (fun R ↦ by cases R; rfl)
    1 (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rfl)

/-- The inclusion `valuedFieldToUniformizerLHom` is an effective language morphism. -/
instance instIsEffectiveValuedFieldToUniformizerLHom :
    valuedFieldToUniformizerLHom.IsEffective :=
  LHom.isEffective_of_bounded valuedFieldToUniformizerLHom
    15 (fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 15 := ⟨k - 15, by omega⟩
      rfl)
    1 (fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rfl)

end ValuedFieldSignature

/-! ### 3. Residue Structure Map `σ_k` and Syntactic Residue Interpretation `ι_k` -/

section ResidueInterpretation

/-- Extracts the residue-sort `MSLanguage.ring`-structure `σ_k(M)` from any bundled
`ValuedFieldLanguage`-structure `M`. -/
@[expose] def residueMSStruct (M : MSStruct ValuedFieldLanguage) : MSStruct MSLanguage.ring :=
  @MSStruct.mk Unit MSLanguage.ring
    (fun _ ↦ M.carrier .residueField)
    (MSStructure.ofSingleSorted
      { funMap := fun {n} f ↦
          match n, (f : FirstOrder.ringFunc n) with
          | 2, .add => M.struc.funMap ValuedFieldFunc.addRes
          | 2, .mul => M.struc.funMap ValuedFieldFunc.mulRes
          | 1, .neg => M.struc.funMap ValuedFieldFunc.negRes
          | 0, .zero => M.struc.funMap ValuedFieldFunc.zeroRes
          | 0, .one => M.struc.funMap ValuedFieldFunc.oneRes
        RelMap := fun {_} r ↦ r.elim })
    (fun _ ↦ M.nonempty .residueField)

/-- Extracts the residue-sort `MSLanguage.ring`-structure `σ_k(M)` from any bundled
`ValuedFieldUniformizerLanguage`-structure `M`. -/
@[expose] def residueUniformizerMSStruct (M : MSStruct ValuedFieldUniformizerLanguage) :
    MSStruct MSLanguage.ring :=
  residueMSStruct (M.reduct valuedFieldToUniformizerLHom)

private def bvarToResidue : ∀ {Γ : List Unit} {u : Unit},
    BVar Γ u → BVar (Γ.map fun _ ↦ ValuedFieldSort.residueField) .residueField
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ v => .succ (bvarToResidue v)

private lemma toNat_bvarToResidue : ∀ {Γ : List Unit} {u : Unit} (v : BVar Γ u),
    (bvarToResidue v).toNat = v.toNat
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ v => congrArg Nat.succ (toNat_bvarToResidue v)

private def ringFuncToResidue :
    ∀ {n : ℕ}, FirstOrder.ringFunc n →
      ValuedFieldLanguage.Functions n (fun _ ↦ .residueField) .residueField
  | _, .add => ValuedFieldFunc.addRes
  | _, .mul => ValuedFieldFunc.mulRes
  | _, .neg => ValuedFieldFunc.negRes
  | _, .zero => ValuedFieldFunc.zeroRes
  | _, .one => ValuedFieldFunc.oneRes

/-- Recursive translation of closed `MSLanguage.ring`-terms in bound context `Γ` to closed
`ValuedFieldLanguage`-terms of sort `.residueField`. -/
def residueInterpretTerm {Γ : List Unit} :
    ∀ {u : Unit}, MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar Γ ()) u →
      ValuedFieldLanguage.MSTerm
        (fun s ↦ Empty ⊕ BVar (Γ.map fun _ ↦ ValuedFieldSort.residueField) s) .residueField
  | _, .var (.inl e) => e.elim
  | _, .var (.inr v) => .var (.inr (bvarToResidue v))
  | _, .func f ts =>
      .func (ringFuncToResidue (f : FirstOrder.ringFunc _)) fun i ↦ residueInterpretTerm (ts i)

private def castBVarUnit {Γ : List Unit} :
    ∀ {t : Unit}, Empty ⊕ BVar Γ t → Empty ⊕ BVar Γ ()
  | (), x => x

/-- Recursive translation of closed `MSLanguage.ring` bounded formulas to closed
`ValuedFieldLanguage` bounded formulas with all bound variables in sort `.residueField`. -/
def residueInterpretBoundedFormula :
    ∀ {Γ : List Unit}, MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ →
      ValuedFieldLanguage.MSBoundedFormula (fun _ ↦ Empty)
        (Γ.map fun _ ↦ ValuedFieldSort.residueField)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (residueInterpretTerm (t₁.relabel fun ⦃_⦄ x ↦ castBVarUnit x))
        (residueInterpretTerm (t₂.relabel fun ⦃_⦄ x ↦ castBVarUnit x))
  | _, .rel R _ => R.elim
  | _, .imp φ₁ φ₂ => .imp (residueInterpretBoundedFormula φ₁) (residueInterpretBoundedFormula φ₂)
  | _, .all () ψ => .all .residueField (residueInterpretBoundedFormula ψ)

/-- Syntactic residue-field interpretation `ι_k : Sent(L_ring) → Sent(L_val)`. -/
def residueInterpretSentence (φ : MSLanguage.ring.MSSentence) :
    ValuedFieldLanguage.MSSentence :=
  residueInterpretBoundedFormula φ

/-- Syntactic residue-field interpretation `ι_k : Sent(L_ring) → Sent(L_val(ϖ))` into the
uniformizer-expanded language. -/
def residueInterpretUniformizerSentence (φ : MSLanguage.ring.MSSentence) :
    ValuedFieldUniformizerLanguage.MSSentence :=
  valuedFieldToUniformizerLHom.onSentence (residueInterpretSentence φ)

private lemma encodeClosed_residueInterpretTerm {Γ : List Unit} {u : Unit}
    (t : MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar Γ ()) u) :
    (residueInterpretTerm t).encodeClosed = t.encodeClosed := by
  induction t with
  | var x =>
    rcases x with e | v
    · exact e.elim
    · simp [residueInterpretTerm, toNat_bvarToResidue]
  | @func n σ s f ts ih =>
    have hσ : σ = fun _ ↦ () := Subsingleton.elim _ _
    have hs : s = () := Subsingleton.elim _ _
    subst hσ; subst hs
    have hf_code : ∀ (m : ℕ) (f₀ : FirstOrder.ringFunc m),
        EffectiveMSLanguage.encodeFunc (S := ValuedFieldSort) (L := ValuedFieldLanguage)
          (ringFuncToResidue f₀) =
        EffectiveMSLanguage.encodeFunc (S := Unit) (L := MSLanguage.ring)
          (σ := fun _ ↦ ()) (s := ()) f₀ := by
      intro m f₀; cases f₀ <;> rfl
    simp [residueInterpretTerm, MSTerm.encodeClosed_func, hf_code n f, ih]

private lemma relabel_castBVarUnit_eq {Γ : List Unit} {u : Unit}
    (t : MSLanguage.ring.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) u) :
    (t.relabel fun ⦃_⦄ x ↦ castBVarUnit x).encodeClosed = t.encodeClosed := by
  induction t with
  | var x =>
    rcases x with e | v
    · exact e.elim
    · cases u; rfl
  | @func n σ s f ts ih =>
    simp [MSTerm.encodeClosed_func, ih]

/-- `residueInterpretSentence` preserves exact Gödel codes (`encodeClosed`). -/
theorem encode_residueInterpretSentence (φ : MSLanguage.ring.MSSentence) :
    Encodable.encode (residueInterpretSentence φ) = Encodable.encode φ := by
  have hbf : ∀ {Γ : List Unit} (ψ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ),
      (residueInterpretBoundedFormula ψ).encodeClosed = ψ.encodeClosed := by
    intro Γ ψ
    induction ψ with
    | falsum => rfl
    | @equal _ s t₁ t₂ =>
      cases s
      have hs0 : Encodable.encode (() : Unit) = 0 := rfl
      simp [residueInterpretBoundedFormula, MSBoundedFormula.encodeClosed_equal,
        encodeClosed_residueInterpretTerm, relabel_castBVarUnit_eq, hs0]
    | rel R _ => exact R.elim
    | imp _ _ ih₁ ih₂ =>
      simp [residueInterpretBoundedFormula, MSBoundedFormula.encodeClosed_imp, ih₁, ih₂]
    | all s _ ih =>
      cases s
      have hs0 : Encodable.encode (() : Unit) = 0 := rfl
      simp [residueInterpretBoundedFormula, MSBoundedFormula.encodeClosed_all, ih, hs0]
  exact hbf φ

/-- `residueInterpretSentence` is primitive recursive. -/
theorem primrec_residueInterpretSentence : Primrec residueInterpretSentence :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun φ ↦ (encode_residueInterpretSentence φ).symm)

/-- `residueInterpretUniformizerSentence` is primitive recursive. -/
theorem primrec_residueInterpretUniformizerSentence :
    Primrec residueInterpretUniformizerSentence :=
  (valuedFieldToUniformizerLHom.primrec_onSentence).comp primrec_residueInterpretSentence

theorem isQF_residueInterpretBoundedFormula {Γ : List Unit}
    {φ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : φ.IsQF) :
    (residueInterpretBoundedFormula φ).IsQF := by
  induction φ with
  | falsum => rfl
  | @equal _ s _ _ => cases s; rfl
  | rel R _ => exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [MSBoundedFormula.isQF_iff] at h ⊢
    rw [MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at h
    change (residueInterpretBoundedFormula φ₁).isQFBool &&
      (residueInterpretBoundedFormula φ₂).isQFBool = true
    rw [ih₁ h.1, ih₂ h.2]
    rfl
  | all _ _ => exact Bool.noConfusion h

private lemma ex_residueInterpretBoundedFormula {Γ : List Unit}
    (φ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ)) :
    residueInterpretBoundedFormula (φ.ex ()) =
      (residueInterpretBoundedFormula φ).ex ValuedFieldSort.residueField := rfl

theorem isPrenexExistentialBounded_residueInterpretBoundedFormula {n : ℕ} {Γ : List Unit}
    {φ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : φ.IsPrenexExistentialBounded n) :
    (residueInterpretBoundedFormula φ).IsPrenexExistentialBounded n := by
  induction h with
  | of_isQF hqf => exact .of_isQF (isQF_residueInterpretBoundedFormula hqf)
  | ex s _ ih =>
    cases s
    rw [ex_residueInterpretBoundedFormula]
    exact .ex ValuedFieldSort.residueField ih

theorem isPrenexExistential_residueInterpretBoundedFormula {Γ : List Unit}
    {φ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : φ.IsPrenexExistential) :
    (residueInterpretBoundedFormula φ).IsPrenexExistential := by
  induction h with
  | of_isQF hqf => exact .of_isQF (isQF_residueInterpretBoundedFormula hqf)
  | ex s _ ih =>
    cases s
    rw [ex_residueInterpretBoundedFormula]
    exact .ex ValuedFieldSort.residueField ih

/-- `residueInterpretSentence` maps `existentialBounded MSLanguage.ring n` into
`existentialBounded ValuedFieldLanguage n`. -/
theorem mapsTo_residueInterpretSentence_existentialBounded (n : ℕ) :
    Set.MapsTo residueInterpretSentence
      (MSFragment.existentialBounded MSLanguage.ring n)
      (MSFragment.existentialBounded ValuedFieldLanguage n) := by
  intro φ hφ
  have hcm : MSFragment.ClosureMem
      { ψ : MSLanguage.ring.MSSentence | ψ.IsPrenexExistentialBounded n } φ := hφ
  clear hφ
  induction hcm with
  | of_mem hp =>
    exact MSFragment.subset_closure _
      (isPrenexExistentialBounded_residueInterpretBoundedFormula hp)
  | top => exact (MSFragment.existentialBounded ValuedFieldLanguage n).top_mem
  | bot => exact (MSFragment.existentialBounded ValuedFieldLanguage n).bot_mem
  | inf _ _ ih₁ ih₂ =>
    exact (MSFragment.existentialBounded ValuedFieldLanguage n).inf_mem ih₁ ih₂
  | sup _ _ ih₁ ih₂ =>
    exact (MSFragment.existentialBounded ValuedFieldLanguage n).sup_mem ih₁ ih₂

/-- `residueInterpretSentence` maps `existential MSLanguage.ring` into
`existential ValuedFieldLanguage`. -/
theorem mapsTo_residueInterpretSentence_existential :
    Set.MapsTo residueInterpretSentence
      (MSFragment.existential MSLanguage.ring)
      (MSFragment.existential ValuedFieldLanguage) := by
  intro φ hφ
  have hcm : MSFragment.ClosureMem
      { ψ : MSLanguage.ring.MSSentence | ψ.IsPrenexExistential } φ := hφ
  clear hφ
  induction hcm with
  | of_mem hp =>
    exact MSFragment.subset_closure _
      (isPrenexExistential_residueInterpretBoundedFormula hp)
  | top => exact (MSFragment.existential ValuedFieldLanguage).top_mem
  | bot => exact (MSFragment.existential ValuedFieldLanguage).bot_mem
  | inf _ _ ih₁ ih₂ =>
    exact (MSFragment.existential ValuedFieldLanguage).inf_mem ih₁ ih₂
  | sup _ _ ih₁ ih₂ =>
    exact (MSFragment.existential ValuedFieldLanguage).sup_mem ih₁ ih₂

theorem mapsTo_residueInterpretUniformizerSentence_existentialBounded (n : ℕ) :
    Set.MapsTo residueInterpretUniformizerSentence
      (MSFragment.existentialBounded MSLanguage.ring n)
      (MSFragment.existentialBounded ValuedFieldUniformizerLanguage n) :=
  (valuedFieldToUniformizerLHom.mapsTo_onSentence_existentialBounded n).comp
    (mapsTo_residueInterpretSentence_existentialBounded n)

theorem mapsTo_residueInterpretUniformizerSentence_existential :
    Set.MapsTo residueInterpretUniformizerSentence
      (MSFragment.existential MSLanguage.ring)
      (MSFragment.existential ValuedFieldUniformizerLanguage) :=
  valuedFieldToUniformizerLHom.mapsTo_onSentence_existential.comp
    mapsTo_residueInterpretSentence_existential

private def bvarFromResidue :
    ∀ {Γ : List Unit} {s : ValuedFieldSort},
      BVar (Γ.map fun _ ↦ ValuedFieldSort.residueField) s →
      PLift (s = ValuedFieldSort.residueField) × BVar Γ ()
  | _ :: _, .residueField, .zero => ⟨⟨rfl⟩, .zero⟩
  | _ :: _, _, .succ w =>
    let p := bvarFromResidue w
    ⟨p.1, .succ p.2⟩

private lemma bvarFromResidue_bvarToResidue :
    ∀ {Γ : List Unit} (v : BVar Γ ()),
      (bvarFromResidue (bvarToResidue v)).2 = v
  | _ :: _, .zero => rfl
  | _ :: _, .succ v => congrArg BVar.succ (bvarFromResidue_bvarToResidue v)

/-- Fundamental satisfaction theorem for `residueInterpretSentence`: for every bundled
`ValuedFieldLanguage`-structure `M` and `MSLanguage.ring`-sentence `φ`,
`(residueMSStruct M).Realize φ ↔ M.Realize (residueInterpretSentence φ)`. -/
theorem realize_residueInterpretSentence (M : MSStruct ValuedFieldLanguage)
    (φ : MSLanguage.ring.MSSentence) :
    (residueMSStruct M).Realize φ ↔ M.Realize (residueInterpretSentence φ) := by
  let _ : ValuedFieldLanguage.MSStructure M.carrier := M.struc
  let M₀ : Unit → Type := fun _ ↦ M.carrier .residueField
  let _ : MSLanguage.ring.MSStructure M₀ := (residueMSStruct M).struc
  let envLift : ∀ {Γ : List Unit},
      (∀ ⦃u : Unit⦄, BVar Γ u → M₀ u) →
      (∀ ⦃s : ValuedFieldSort⦄,
        BVar (Γ.map fun _ ↦ ValuedFieldSort.residueField) s → M.carrier s) :=
    fun xs _ w ↦ (bvarFromResidue w).1.down.symm ▸ xs (bvarFromResidue w).2
  have hterm : ∀ {Γ : List Unit} {u : Unit}
      (xs : ∀ ⦃v : Unit⦄, BVar Γ v → M₀ v)
      (t : MSLanguage.ring.MSTerm (fun _ ↦ Empty ⊕ BVar Γ ()) u),
      (residueInterpretTerm t).realize (M := M.carrier)
        (fun s ↦ Sum.elim Empty.elim (@envLift Γ xs s)) =
      MSTerm.realize (L := MSLanguage.ring) (M := M₀)
        (fun _ ↦ Sum.elim Empty.elim fun w ↦ xs w) t := by
    intro Γ u xs t
    induction t with
    | var x =>
      rcases x with e | v
      · exact e.elim
      · simp only [residueInterpretTerm, MSTerm.realize_var, Sum.elim_inr]
        dsimp only [envLift]
        rw [bvarFromResidue_bvarToResidue v]
    | @func n σ s f ts ih =>
      have hσ : σ = fun _ ↦ () := Subsingleton.elim _ _
      have hs : s = () := Subsingleton.elim _ _
      subst hσ; subst hs
      simp only [residueInterpretTerm, MSTerm.realize_func]
      have hfun : ∀ (m : ℕ) (f₀ : FirstOrder.ringFunc m),
          (residueMSStruct M).struc.funMap (L := MSLanguage.ring)
            (σ := fun _ ↦ ()) (s := ()) f₀ =
          M.struc.funMap (ringFuncToResidue f₀) := by
        intro m f₀; cases f₀ <;> rfl
      change M.struc.funMap (ringFuncToResidue f) _ = (residueMSStruct M).struc.funMap f _
      rw [hfun n f]
      congr 1; funext i; exact ih i
  have hform : ∀ {Γ : List Unit}
      (ψ : MSLanguage.ring.MSBoundedFormula (fun _ ↦ Empty) Γ)
      (xs : ∀ ⦃u : Unit⦄, BVar Γ u → M₀ u),
      ψ.Realize (M := M₀) (fun _ ↦ Empty.elim) xs ↔
      (residueInterpretBoundedFormula ψ).Realize (M := M.carrier) (fun _ ↦ Empty.elim)
        (envLift xs) := by
    intro Γ ψ
    induction ψ with
    | falsum => intro _; rfl
    | @equal Γ' s t₁ t₂ =>
      intro xs
      cases s
      simp only [residueInterpretBoundedFormula, MSBoundedFormula.realize_equal]
      have hrel : ∀ (t : MSLanguage.ring.MSTerm (fun u ↦ Empty ⊕ BVar Γ' u) ()),
          MSTerm.realize (L := MSLanguage.ring) (M := M₀)
            (fun _ : Unit ↦ Sum.elim Empty.elim (fun v : BVar Γ' () ↦ xs v))
            (t.relabel fun ⦃_⦄ x ↦ castBVarUnit x) =
          MSTerm.realize (L := MSLanguage.ring) (M := M₀)
            (fun u : Unit ↦ Sum.elim Empty.elim (fun v : BVar Γ' u ↦ xs v)) t := by
        intro t
        rw [MSTerm.realize_relabel]
        have henv : (fun (s : Unit) (a : Empty ⊕ BVar Γ' s) ↦
            Sum.elim Empty.elim (fun v : BVar Γ' () ↦ xs v) (castBVarUnit a)) =
          (fun (u : Unit) ↦ Sum.elim Empty.elim (fun v : BVar Γ' u ↦ xs v)) := by
          funext u x; cases u
          rcases x with e | _
          · exact e.elim
          · rfl
        rw [henv]
      rw [hterm xs, hterm xs, hrel t₁, hrel t₂]
    | rel R _ => exact R.elim
    | imp _ _ ih₁ ih₂ =>
      intro xs
      simp only [residueInterpretBoundedFormula, MSBoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
    | @all Γ' s χ ih =>
      intro xs
      cases s
      simp only [residueInterpretBoundedFormula, MSBoundedFormula.realize_all]
      have hcons : ∀ a : M.carrier .residueField,
          (fun ⦃s' : ValuedFieldSort⦄
            (w : BVar (ValuedFieldSort.residueField ::
              Γ'.map fun _ ↦ ValuedFieldSort.residueField) s') ↦
            BVar.cons (M := M.carrier) (s₀ := .residueField) a (envLift xs) w) =
          envLift (Γ := () :: Γ') (fun ⦃_⦄ v ↦ BVar.cons (M := M₀) (s₀ := ()) a xs v) := by
        intro a; funext s' w; cases w with
        | zero => rfl
        | succ w' => have hs' := (bvarFromResidue w').1.down; subst hs'; rfl
      refine ⟨fun hall a ↦ ?_, fun hall a ↦ ?_⟩
      · have ha := (ih fun ⦃_⦄ v ↦ BVar.cons (M := M₀) (s₀ := ()) a xs v).mp (hall a)
        rwa [← hcons a] at ha
      · refine (ih fun ⦃_⦄ v ↦ BVar.cons (M := M₀) (s₀ := ()) a xs v).mpr ?_
        rw [← hcons a]; exact hall a
  have hempty : envLift (Γ := []) BVar.elimNil = BVar.elimNil := by
    funext s w; cases w
  have hgoal := hform φ BVar.elimNil
  rw [hempty] at hgoal
  exact hgoal

/-- Satisfaction theorem for `residueInterpretUniformizerSentence` over
`ValuedFieldUniformizerLanguage`. -/
theorem realize_residueInterpretUniformizerSentence
    (M : MSStruct ValuedFieldUniformizerLanguage) (φ : MSLanguage.ring.MSSentence) :
    (residueUniformizerMSStruct M).Realize φ ↔
      M.Realize (residueInterpretUniformizerSentence φ) :=
  (realize_residueInterpretSentence (M.reduct valuedFieldToUniformizerLHom) φ).trans
    (M.realize_reduct_iff valuedFieldToUniformizerLHom (residueInterpretSentence φ))

end ResidueInterpretation

end FirstOrder.MSLanguage

/-! ### 4. Valued Field Models, Large and Global Fields, `(R4)` Conjecture, and Theories -/

/-- Rank-free uniformizer predicate: `ϖ : K` has minimal positive additive valuation for
`v : Valuation K Γ₀` if `0 < v ϖ < 1` and `v ϖ` is maximal among all values strictly less than `1`
in multiplicative notation. -/
def Valuation.HasMinimalPositiveValue {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ϖ : K) : Prop :=
  0 < v ϖ ∧ v ϖ < 1 ∧ ∀ x : K, v x < 1 → v x ≤ v ϖ

theorem Valuation.HasMinimalPositiveValue.isNontrivial {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {ϖ : K}
    (h : v.HasMinimalPositiveValue ϖ) : v.IsNontrivial where
  exists_val_nontrivial := ⟨ϖ, ne_of_gt h.1, ne_of_lt h.2.1⟩

namespace Field

universe u

/-- A field `K` is *large* (Pop 1996) if it is existentially closed in the formal Laurent series
field `K⸨X⸩` in `FirstOrder.Language.ring`. -/
@[expose] def IsLargeField (K : Type*) [Field K] : Prop :=
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing K⸨X⸩
  ((FirstOrder.Language.ringEmbeddingEquiv K K⸨X⸩).symm
    ⟨HahnSeries.C, HahnSeries.C_injective⟩).IsExistentiallyClosed

/-- Every algebraically closed field is large. -/
theorem isLargeField_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    IsLargeField K := by
  dsimp only [IsLargeField]
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing K⸨X⸩
  let L := AlgebraicClosure K⸨X⸩
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  let f : K ↪[FirstOrder.Language.ring] K⸨X⸩ :=
    (FirstOrder.Language.ringEmbeddingEquiv K K⸨X⸩).symm
      ⟨HahnSeries.C, HahnSeries.C_injective⟩
  let g : K⸨X⸩ ↪[FirstOrder.Language.ring] L :=
    (FirstOrder.Language.ringEmbeddingEquiv K⸨X⸩ L).symm
      ⟨algebraMap K⸨X⸩ L, RingHom.injective (algebraMap K⸨X⸩ L)⟩
  have hMC := FirstOrder.Language.Theory.isModelComplete_algClosed
  let helem : K ↪ₑ[FirstOrder.Language.ring] L :=
    hMC.elementaryEmbeddingOfEmbedding (g.comp f)
  have heq : helem.toEmbedding = g.comp f := by ext x; rfl
  have hec : (g.comp f).IsExistentiallyClosed := heq ▸ helem.isExistentiallyClosed
  change f.IsExistentiallyClosed
  rw [FirstOrder.Language.Embedding.isExistentiallyClosed_def]
  intro k
  exact hec.of_comp

/-- Finite field `ZMod 2` is not a large field. -/
theorem not_isLargeField_zmod_two : ¬ IsLargeField (ZMod 2) := by
  intro hL
  let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
  let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)⸨X⸩
  let f : ZMod 2 ↪[FirstOrder.Language.ring] (ZMod 2)⸨X⸩ :=
    (FirstOrder.Language.ringEmbeddingEquiv (ZMod 2) (ZMod 2)⸨X⸩).symm
      ⟨HahnSeries.C, HahnSeries.C_injective⟩
  have hfL : f.IsExistentiallyClosed := hL
  let ψ : FirstOrder.Language.ring.BoundedFormula (Fin 0) 1 :=
    ∼(&0 =' (0 : FirstOrder.Language.ring.Term _)) ⊓
      ∼(&0 =' (1 : FirstOrder.Language.ring.Term _))
  have hψ_qf : ψ.IsQF := .inf (.not (.of_isAtomic (.equal _ _)))
    (.not (.of_isAtomic (.equal _ _)))
  let tX : (ZMod 2)⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ZMod 2)
  have htX0 : tX ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun s : (ZMod 2)⸨X⸩ ↦ s.coeff 1) h0; simp [tX] at hc
  have htX1 : tX ≠ 1 := fun h1 ↦ by
    have hc := congrArg (fun s : (ZMod 2)⸨X⸩ ↦ s.coeff 1) h1
    have h1c : (1 : (ZMod 2)⸨X⸩).coeff 1 = 0 := by
      change (HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff 1 = 0; simp
    rw [h1c] at hc; simp [tX] at hc
  have hexL : ∃ xs : Fin 1 → (ZMod 2)⸨X⸩, ψ.Realize (f ∘ Fin.elim0) xs :=
    ⟨fun _ ↦ tX, by simp [ψ, htX0, htX1]⟩
  obtain ⟨ys, hys⟩ := (FirstOrder.Language.Embedding.isExistentiallyClosed_iff_exists_qf f).mp
    hfL ψ hψ_qf Fin.elim0 hexL
  have hy : ys 0 ≠ 0 ∧ ys 0 ≠ 1 := by simpa [ψ] using hys
  have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h01 (ys 0) with h0 | h1
  · exact hy.1 h0
  · exact hy.2 h1

/-- A field `K : Type u` is a *global field* if it is either an algebraic number field
(`NumberField K`) or an algebraic function field of one variable over a finite constant field
(`TauCeti.IsFunctionField F K` with `Finite F`). -/
@[expose] def IsGlobalField (K : Type u) [Field K] : Prop :=
  NumberField K ∨
    ∃ (F : Type u), ∃ (_ : Field F) (_ : Finite F) (_ : Algebra F K),
      TauCeti.IsFunctionField F K

/-- `ℚ` is a global field. -/
theorem isGlobalField_rat : IsGlobalField ℚ :=
  Or.inl inferInstance

/-- For every finite field `F`, the rational function field `RatFunc F` is a global field. -/
theorem isGlobalField_ratFunc_of_finite (F : Type u) [Field F] [Finite F] :
    IsGlobalField (RatFunc F) :=
  Or.inr ⟨F, inferInstance, inferInstance, inferInstance, TauCeti.IsFunctionField.ratFunc F⟩

/-- **Pop–Anscombe–Dittmann–Fehm Place Existential Closedness Conjecture** (`(R4)`): every large
field `K` is existentially closed in every field extension `F / K` admitting a valuation `v` on `F`
trivial on `K` whose induced canonical map `K → ResidueField v.valuationSubring` is surjective. -/
@[expose] def LargeFieldPlaceExistentialConjecture : Prop :=
  ∀ (K F Γ₀ : Type) [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀],
    IsLargeField K →
    ∀ (v : Valuation F Γ₀) (hv : ∀ x : K, algebraMap K F x ∈ v.valuationSubring),
      Function.Surjective
        (fun x : K ↦ IsLocalRing.residue v.valuationSubring ⟨algebraMap K F x, hv x⟩) →
      let _ := FirstOrder.Ring.compatibleRingOfRing K
      let _ := FirstOrder.Ring.compatibleRingOfRing F
      ((FirstOrder.Language.ringEmbeddingEquiv K F).symm
        ⟨algebraMap K F, RingHom.injective (algebraMap K F)⟩).IsExistentiallyClosed

/-- Relativized place existential closedness conjecture `(R4)_C` over a base ring `C`, restricting
`Field.LargeFieldPlaceExistentialConjecture` to large fields `K` admitting a unital ring
homomorphism `C →+* K`. -/
@[expose] def LargeFieldPlaceExistentialConjectureOver (C : Type*) [Ring C] : Prop :=
  ∀ (K F Γ₀ : Type) [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀],
    Nonempty (C →+* K) → IsLargeField K →
    ∀ (v : Valuation F Γ₀) (hv : ∀ x : K, algebraMap K F x ∈ v.valuationSubring),
      Function.Surjective
        (fun x : K ↦ IsLocalRing.residue v.valuationSubring ⟨algebraMap K F x, hv x⟩) →
      let _ := FirstOrder.Ring.compatibleRingOfRing K
      let _ := FirstOrder.Ring.compatibleRingOfRing F
      ((FirstOrder.Language.ringEmbeddingEquiv K F).symm
        ⟨algebraMap K F, RingHom.injective (algebraMap K F)⟩).IsExistentiallyClosed

theorem LargeFieldPlaceExistentialConjecture.over (C : Type*) [Ring C]
    (h : LargeFieldPlaceExistentialConjecture) :
    LargeFieldPlaceExistentialConjectureOver C :=
  fun K F Γ₀ _ _ _ _ _ hL v hv hsur ↦ h K F Γ₀ hL v hv hsur

theorem largeFieldPlaceExistentialConjecture_iff_over_int :
    LargeFieldPlaceExistentialConjecture ↔ LargeFieldPlaceExistentialConjectureOver ℤ :=
  ⟨fun h ↦ h.over ℤ, fun h K F Γ₀ _ _ _ _ hL v hv hsur ↦
    h K F Γ₀ ⟨Int.castRingHom K⟩ hL v hv hsur⟩

end Field

namespace FirstOrder.MSLanguage

section ValuedFieldStructuresAndTheories

/-- Carrier of the three-sorted valued-field structure associated to `v : Valuation K Γ₀`, using
`OrderDual (Set.range v)` for the additive value group with infinity `vK ∪ {∞}`. -/
abbrev ValuedFieldCarrier {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : ValuedFieldSort → Type
  | .residueField => IsLocalRing.ResidueField v.valuationSubring
  | .field => K
  | .valueGroup => OrderDual (Set.range v)

/-- Canonical bundled `MSStruct ValuedFieldLanguage` induced by a valued field `(K, v)`. -/
noncomputable def MSStruct.ofValuedField {K Γ₀ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    MSStruct ValuedFieldLanguage := by
  classical
  refine @MSStruct.mk ValuedFieldSort ValuedFieldLanguage (ValuedFieldCarrier v)
    { funMap := fun {_ _ _} f x ↦
        match f with
        | .addRes => x 0 + x 1 | .mulRes => x 0 * x 1 | .negRes => -x 0
        | .zeroRes => 0 | .oneRes => 1
        | .addK => x 0 + x 1 | .mulK => x 0 * x 1 | .negK => -x 0
        | .zeroK => 0 | .oneK => 1
        | .addGamma =>
            let a := OrderDual.ofDual (x 0)
            let b := OrderDual.ofDual (x 1)
            OrderDual.toDual ⟨a.1 * b.1, a.2.choose * b.2.choose,
              by rw [v.map_mul, a.2.choose_spec, b.2.choose_spec]⟩
        | .zeroGamma => OrderDual.toDual ⟨1, 1, v.map_one⟩
        | .inftyGamma => OrderDual.toDual ⟨0, 0, v.map_zero⟩
        | .valMap => OrderDual.toDual ⟨v (x 0), x 0, rfl⟩
        | .resMap =>
            if hx : x 0 ∈ v.valuationSubring then
              IsLocalRing.residue v.valuationSubring ⟨x 0, hx⟩
            else 0
      relMap := fun {_ _} r ↦ match r with | .ltGamma => { x | x 0 < x 1 } }
    (fun s ↦ match s with
      | .residueField => ⟨0⟩
      | .field => ⟨0⟩
      | .valueGroup => ⟨OrderDual.toDual ⟨0, 0, v.map_zero⟩⟩)

/-- Canonical bundled `MSStruct ValuedFieldUniformizerLanguage` induced by `(K, v, ϖ)`. -/
noncomputable def MSStruct.ofValuedFieldWithUniformizer {K Γ₀ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ϖ : K) :
    MSStruct ValuedFieldUniformizerLanguage :=
  @MSStruct.mk ValuedFieldSort ValuedFieldUniformizerLanguage (ValuedFieldCarrier v)
    { funMap := fun {_ _ _} f x ↦
        match f with
        | .base g => (MSStruct.ofValuedField v).struc.funMap g x
        | .uniformizer => ϖ
      relMap := fun {_ _} r ↦ (MSStruct.ofValuedField v).struc.relMap r }
    (MSStruct.ofValuedField v).nonempty

@[simp] theorem reduct_ofValuedFieldWithUniformizer {K Γ₀ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ϖ : K) :
    (MSStruct.ofValuedFieldWithUniformizer v ϖ).reduct valuedFieldToUniformizerLHom =
      MSStruct.ofValuedField v := by
  dsimp only [MSStruct.reduct, MSStruct.ofValuedFieldWithUniformizer]
  congr 1

@[simp] theorem residueMSStruct_ofValuedField {K Γ₀ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    residueMSStruct (MSStruct.ofValuedField v) =
      MSStruct.ofRing (IsLocalRing.ResidueField v.valuationSubring) := by
  let R := IsLocalRing.ResidueField v.valuationSubring
  let s₁ : FirstOrder.Language.ring.Structure R :=
    { funMap := fun {n} f ↦
        match n, (f : FirstOrder.ringFunc n) with
        | 2, .add => (MSStruct.ofValuedField v).struc.funMap ValuedFieldFunc.addRes
        | 2, .mul => (MSStruct.ofValuedField v).struc.funMap ValuedFieldFunc.mulRes
        | 1, .neg => (MSStruct.ofValuedField v).struc.funMap ValuedFieldFunc.negRes
        | 0, .zero => (MSStruct.ofValuedField v).struc.funMap ValuedFieldFunc.zeroRes
        | 0, .one => (MSStruct.ofValuedField v).struc.funMap ValuedFieldFunc.oneRes
      RelMap := fun {_} r ↦ r.elim }
  let c₁ : FirstOrder.Ring.CompatibleRing R :=
    { toStructure := s₁
      funMap_add := fun _ ↦ rfl
      funMap_mul := fun _ ↦ rfl
      funMap_neg := fun _ ↦ rfl
      funMap_zero := fun _ ↦ rfl
      funMap_one := fun _ ↦ rfl }
  dsimp only [residueMSStruct, MSStruct.ofRing]
  congr 1
  exact congrArg MSStructure.ofSingleSorted
    (compatibleRing_toStructure_eq c₁ (FirstOrder.Ring.compatibleRingOfRing R))

@[simp] theorem residueUniformizerMSStruct_ofValuedFieldWithUniformizer {K Γ₀ : Type}
    [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ϖ : K) :
    residueUniformizerMSStruct (MSStruct.ofValuedFieldWithUniformizer v ϖ) =
      MSStruct.ofRing (IsLocalRing.ResidueField v.valuationSubring) := by
  rw [residueUniformizerMSStruct, reduct_ofValuedFieldWithUniformizer,
    residueMSStruct_ofValuedField]

/-- Canonical ring isomorphism between `IsLocalRing.ResidueField (Valued.v).valuationSubring` on
`K⸨X⸩` and `K`. -/
noncomputable def laurentValuationResidueFieldEquiv (K : Type*) [Field K] :
    IsLocalRing.ResidueField (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).valuationSubring ≃+* K := by
  have hmem : ∀ x : K⸨X⸩, x ∈ (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).valuationSubring ↔
      x ∈ _root_.LaurentSeries.powerSeries_as_subring K := fun x ↦ by
    have hsub := Set.ext_iff.mp
      (congrArg SetLike.coe (TauCeti.Huber.LaurentSeries.powerSeries_as_subring_eq_integer K)) x
    exact hsub.symm
  let eSub : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).valuationSubring ≃+*
      _root_.LaurentSeries.powerSeries_as_subring K :=
    { toEquiv := Equiv.subtypeEquivRight hmem
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (IsLocalRing.ResidueField.mapEquiv eSub).trans (TauCeti.LaurentSeries.residueFieldEquiv K)

theorem ringChar_laurentValuationResidueField (K : Type*) [Field K] :
    ringChar (IsLocalRing.ResidueField (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).valuationSubring) =
      ringChar K := by
  have _ := charP_of_injective_ringHom
    ((laurentValuationResidueFieldEquiv K).symm.toRingHom).injective (ringChar K)
  exact ringChar.eq _ _

theorem ringChar_laurentSeries (K : Type*) [Field K] :
    ringChar K⸨X⸩ = ringChar K := by
  have _ := charP_of_injective_ringHom
    (f := (HahnSeries.C : K →+* K⸨X⸩)) HahnSeries.C_injective (ringChar K)
  exact ringChar.eq _ _

/-- The indeterminate `X = HahnSeries.single 1 1` has minimal positive additive value for
`Valued.v` on `K⸨X⸩`. -/
theorem hasMinimalPositiveValue_laurentSeries_X (K : Type*) [Field K] :
    (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).HasMinimalPositiveValue
      (HahnSeries.single (1 : ℤ) (1 : K)) := by
  have hX_eq : (HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩) =
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
    ext n; simp
  have hvX : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) (HahnSeries.single (1 : ℤ) (1 : K)) =
      WithZero.exp (-1 : ℤ) := by
    rw [hX_eq]; simpa using _root_.LaurentSeries.valuation_X_pow K 1
  rw [Valuation.HasMinimalPositiveValue, hvX]
  refine ⟨WithZero.exp_pos, by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega,
    fun f hf ↦ ?_⟩
  by_cases hf0 : f = 0
  · subst hf0; simp
  · rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hf0] at hf ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hf
    rw [WithZero.exp_le_exp]; omega

/-- Theory `F^∞` of infinite fields in `MSLanguage.ring`. -/
@[expose] def msInfiniteFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K : Type), ∃ (_ : Field K) (_ : Infinite K), M = MSStruct.ofRing K }

/-- Theory `Fin` of finite fields in `MSLanguage.ring`. -/
@[expose] def msFiniteFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K : Type), ∃ (_ : Field K) (_ : Finite K), M = MSStruct.ofRing K }

/-- Theory `Psf` of pseudofinite fields (infinite models of `msFiniteFieldTheory`). -/
@[expose] def msPseudofiniteFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | M.Models msFiniteFieldTheory ∧ Infinite (M.carrier ()) }

/-- Theory `P` of prime fields `ℚ` and `𝔽_p` (`p` prime) in `MSLanguage.ring`. -/
@[expose] def msPrimeFieldTheory : MSLanguage.ring.MSTheory :=
  (MSStruct.ofRing ℚ).completeTheory ∩
    ⋂ (p : ℕ) (_ : Fact (Nat.Prime p)), (MSStruct.ofRing (ZMod p)).completeTheory

/-- Theory `PAC` of pseudo-algebraically closed fields in `MSLanguage.ring`. -/
@[expose] def msPACFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K : Type), ∃ (_ : Field K) (_ : AlgebraicGeometry.IsPACField K),
        M = MSStruct.ofRing K }

/-- Theory `L` of large fields in `MSLanguage.ring`. -/
@[expose] def msLargeFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K : Type), ∃ (_ : Field K), Field.IsLargeField K ∧ M = MSStruct.ofRing K }

/-- Theory `G` of global fields in `MSLanguage.ring`. -/
@[expose] def msGlobalFieldTheory : MSLanguage.ring.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K : Type), ∃ (_ : Field K), Field.IsGlobalField K ∧ M = MSStruct.ofRing K }

/-- Theory `VF` of three-sorted valued fields in `ValuedFieldLanguage`. -/
@[expose] def msValuedFieldTheory : ValuedFieldLanguage.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K Γ₀ : Type), ∃ (_ : Field K) (_ : LinearOrderedCommGroupWithZero Γ₀),
        ∃ v : Valuation K Γ₀, M = MSStruct.ofValuedField v }

/-- Theory `H^{e'}` of equicharacteristic henselian nontrivially valued fields in
`ValuedFieldLanguage`. -/
@[expose] def msEquicharHenselianNontrivialTheory : ValuedFieldLanguage.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K Γ₀ : Type), ∃ (_ : Field K) (_ : LinearOrderedCommGroupWithZero Γ₀),
        ∃ v : Valuation K Γ₀,
          v.IsNontrivial ∧ HenselianLocalRing v.valuationSubring ∧
          ringChar (IsLocalRing.ResidueField v.valuationSubring) = ringChar K ∧
          M = MSStruct.ofValuedField v }

/-- Theory `H^{e,ϖ}` of equicharacteristic henselian valued fields with uniformizer `ϖ` in
`ValuedFieldUniformizerLanguage`. -/
@[expose] def msEquicharHenselianUniformizerTheory : ValuedFieldUniformizerLanguage.MSTheory :=
  MSTheory.theoryOfClass
    { M | ∃ (K Γ₀ : Type), ∃ (_ : Field K) (_ : LinearOrderedCommGroupWithZero Γ₀),
        ∃ (v : Valuation K Γ₀) (ϖ : K),
          v.HasMinimalPositiveValue ϖ ∧ HenselianLocalRing v.valuationSubring ∧
          ringChar (IsLocalRing.ResidueField v.valuationSubring) = ringChar K ∧
          M = MSStruct.ofValuedFieldWithUniformizer v ϖ }

/-- Theory `H^{e,ϖ}_0` of equicharacteristic-zero henselian valued fields with uniformizer `ϖ`,
defined as the fiber-zero stratification `(H^{e,ϖ})_0` along `ι_k ∘ ρ`. -/
@[expose] def msEquicharZeroHenselianUniformizerTheory :
    ValuedFieldUniformizerLanguage.MSTheory :=
  msEquicharHenselianUniformizerTheory.stratifiedAt
    (residueInterpretUniformizerSentence ∘ ringCharNeSentence) 0

theorem msFieldTheory_subset_msPACFieldTheory : msFieldTheory ⊆ msPACFieldTheory := by
  intro φ hφ
  refine MSTheory.mem_theoryOfClass.mpr ?_
  rintro M ⟨K, inst, _, rfl⟩
  let _ := inst
  exact models_msFieldTheory_ofRing K φ hφ

theorem msValuedFieldTheory_subset_equicharHenselianNontrivial :
    msValuedFieldTheory ⊆ msEquicharHenselianNontrivialTheory :=
  MSTheory.theoryOfClass_anti fun _ ⟨K, Γ₀, instF, instG, v, _, _, _, hM⟩ ↦
    ⟨K, Γ₀, instF, instG, v, hM⟩

/-- For every model `M` of `msValuedFieldTheory`, `residueMSStruct M` models `msFieldTheory`. -/
theorem models_msFieldTheory_residueMSStruct {M : MSStruct ValuedFieldLanguage}
    (hM : M.Models msValuedFieldTheory) :
    (residueMSStruct M).Models msFieldTheory := by
  intro φ hφ
  have hmem : residueInterpretSentence φ ∈ msValuedFieldTheory := by
    refine MSTheory.mem_theoryOfClass.mpr ?_
    rintro M₀ ⟨K, Γ₀, instF, instG, v, rfl⟩
    let _ := instF
    let _ := instG
    rw [← realize_residueInterpretSentence, residueMSStruct_ofValuedField]
    exact models_msFieldTheory_ofRing _ φ hφ
  exact (realize_residueInterpretSentence M φ).mpr (hM _ hmem)

/-- For every model `M` of `msEquicharHenselianUniformizerTheory`, `residueUniformizerMSStruct M`
models `msFieldTheory`. -/
theorem models_msFieldTheory_residueUniformizerMSStruct
    {M : MSStruct ValuedFieldUniformizerLanguage}
    (hM : M.Models msEquicharHenselianUniformizerTheory) :
    (residueUniformizerMSStruct M).Models msFieldTheory := by
  have hred : (M.reduct valuedFieldToUniformizerLHom).Models msValuedFieldTheory := by
    intro ψ hψ
    have hmem : valuedFieldToUniformizerLHom.onSentence ψ ∈
        msEquicharHenselianUniformizerTheory := by
      change valuedFieldToUniformizerLHom.onSentence ψ ∈ MSTheory.theoryOfClass _
      refine MSTheory.mem_theoryOfClass.mpr ?_
      rintro M₀ ⟨K, Γ₀, instF, instG, v, ϖ, _, _, _, rfl⟩
      let _ := instF
      let _ := instG
      rw [← MSStruct.realize_reduct_iff, reduct_ofValuedFieldWithUniformizer]
      exact (MSTheory.mem_theoryOfClass.mp hψ) _ ⟨K, Γ₀, instF, instG, v, rfl⟩
    exact (M.realize_reduct_iff valuedFieldToUniformizerLHom ψ).mpr (hM _ hmem)
  exact models_msFieldTheory_residueMSStruct hred

/-- For every model `M` of `msEquicharZeroHenselianUniformizerTheory`,
`residueUniformizerMSStruct M` models `msFieldCharZeroTheory`. -/
theorem models_msFieldCharZeroTheory_residueUniformizerMSStruct
    {M : MSStruct ValuedFieldUniformizerLanguage}
    (hM : M.Models msEquicharZeroHenselianUniformizerTheory) :
    (residueUniformizerMSStruct M).Models msFieldCharZeroTheory := by
  obtain ⟨hMH, hall⟩ := MSTheory.models_stratifiedAt_zero_iff.mp hM
  refine ((residueUniformizerMSStruct M).models_union _ _).mpr
    ⟨models_msFieldTheory_residueUniformizerMSStruct hMH, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact (realize_residueInterpretUniformizerSentence M (ringCharNeSentence n)).mpr (hall n hn)

/-- For every `K : Type` with `[Field K]`, `(K⸨X⸩, Valued.v, X)` models
`msEquicharHenselianUniformizerTheory`. -/
theorem models_equicharHenselianUniformizer_laurentSeries (K : Type) [Field K] :
    (MSStruct.ofValuedFieldWithUniformizer
      (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) (HahnSeries.single (1 : ℤ) (1 : K))).Models
      msEquicharHenselianUniformizerTheory :=
  MSTheory.models_theoryOfClass_of_mem
    ⟨K⸨X⸩, ℤᵐ⁰, inferInstance, inferInstance, Valued.v, HahnSeries.single 1 1,
      hasMinimalPositiveValue_laurentSeries_X K,
      _root_.LaurentSeries.henselianLocalRing_valuationSubring K,
      (ringChar_laurentValuationResidueField K).trans (ringChar_laurentSeries K).symm, rfl⟩

/-- For every `K : Type` with `[Field K]`, `(K⸨X⸩, Valued.v)` models
`msEquicharHenselianNontrivialTheory`. -/
theorem models_equicharHenselianNontrivial_laurentSeries (K : Type) [Field K] :
    (MSStruct.ofValuedField (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰)).Models
      msEquicharHenselianNontrivialTheory :=
  MSTheory.models_theoryOfClass_of_mem
    ⟨K⸨X⸩, ℤᵐ⁰, inferInstance, inferInstance, Valued.v,
      (hasMinimalPositiveValue_laurentSeries_X K).isNontrivial,
      _root_.LaurentSeries.henselianLocalRing_valuationSubring K,
      (ringChar_laurentValuationResidueField K).trans (ringChar_laurentSeries K).symm, rfl⟩

/-- Residue-bridge surjectivity for `msEquicharHenselianUniformizerTheory`: every model `N` of
`msFieldTheory` has the same complete theory as `residueUniformizerMSStruct M` for a Laurent-series
model `M` of `msEquicharHenselianUniformizerTheory`. -/
theorem surjective_residueBridge_equicharHenselianUniformizer
    (N : MSStruct MSLanguage.ring) (hN : N.Models msFieldTheory) :
    ∃ M : MSStruct ValuedFieldUniformizerLanguage,
      M.Models msEquicharHenselianUniformizerTheory ∧
      N.completeTheory = (residueUniformizerMSStruct M).completeTheory := by
  obtain ⟨K, instF, rfl⟩ := exists_field_of_models_msFieldTheory N hN
  let _ := instF
  refine ⟨MSStruct.ofValuedFieldWithUniformizer
      (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) (HahnSeries.single 1 1),
    models_equicharHenselianUniformizer_laurentSeries K, ?_⟩
  rw [residueUniformizerMSStruct_ofValuedFieldWithUniformizer]
  exact MSStruct.completeTheory_ofRing_eq_of_ringEquiv
    (laurentValuationResidueFieldEquiv K).symm

/-- Residue-bridge surjectivity for `msEquicharHenselianNontrivialTheory` via `K⸨X⸩`. -/
theorem surjective_residueBridge_equicharHenselianNontrivial
    (N : MSStruct MSLanguage.ring) (hN : N.Models msFieldTheory) :
    ∃ M : MSStruct ValuedFieldLanguage,
      M.Models msEquicharHenselianNontrivialTheory ∧
      N.completeTheory = (residueMSStruct M).completeTheory := by
  obtain ⟨K, instF, rfl⟩ := exists_field_of_models_msFieldTheory N hN
  let _ := instF
  refine ⟨MSStruct.ofValuedField (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰),
    models_equicharHenselianNontrivial_laurentSeries K, ?_⟩
  rw [residueMSStruct_ofValuedField]
  exact MSStruct.completeTheory_ofRing_eq_of_ringEquiv
    (laurentValuationResidueFieldEquiv K).symm

/-- Residue-bridge surjectivity for `msEquicharZeroHenselianUniformizerTheory` via `K⸨X⸩`. -/
theorem surjective_residueBridge_equicharZeroHenselianUniformizer
    (N : MSStruct MSLanguage.ring) (hN : N.Models msFieldCharZeroTheory) :
    ∃ M : MSStruct ValuedFieldUniformizerLanguage,
      M.Models msEquicharZeroHenselianUniformizerTheory ∧
      N.completeTheory = (residueUniformizerMSStruct M).completeTheory := by
  obtain ⟨hNF, hNchar⟩ := (N.models_union _ _).mp hN
  obtain ⟨M, hMH, hEq⟩ := surjective_residueBridge_equicharHenselianUniformizer N hNF
  refine ⟨M, MSTheory.models_stratifiedAt_zero_iff.mpr ⟨hMH, fun n hn ↦ ?_⟩, hEq⟩
  rw [Function.comp_apply, ← realize_residueInterpretUniformizerSentence]
  have hmem : ringCharNeSentence n ∈ N.completeTheory := hNchar _ ⟨n, hn, rfl⟩
  rw [hEq] at hmem
  exact hmem

end ValuedFieldStructuresAndTheories

end FirstOrder.MSLanguage
