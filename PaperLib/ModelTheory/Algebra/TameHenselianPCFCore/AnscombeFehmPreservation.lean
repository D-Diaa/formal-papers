module

public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import PaperLib.ModelTheory.Saturation.SpecialModel
import PaperLib.ModelTheory.Saturation.SpecialMorphism
import PaperLib.RingTheory.HahnSeries.Henselian
import PaperLib.RingTheory.HahnSeries.PClosed
import PaperLib.RingTheory.Henselian.Comparability
import PaperLib.RingTheory.Valuation.Composite
import PaperLib.RingTheory.Valuation.TameField
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Preservation Theorems, Relative Algebraic Closure, and Separably Closed Subfields

This module proves model-theoretic Łoś–Tarski preservation criteria for uniform existential and
universal $\mathcal{L}_{\mathrm{ring}}$-definability of valuation subrings, permanence of
henselianity under relative algebraic closure, and valuation-theoretic consequences of containing a
separably closed subfield (`PaperLib.Field.IsZLarge` and `PaperLib.Field.HasEmbeddedResidue`).

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.ValuedField.exists_existentialFormula_of_preserved_under_embeddings`:
  uniform existential $\mathcal{L}_{\mathrm{ring}}$-definability from preservation under field
  embeddings.
- `FirstOrder.ValuedField.exists_universalFormula_of_reflected_under_embeddings`:
  uniform universal $\mathcal{L}_{\mathrm{ring}}$-definability from reflection under field
  embeddings.
- `ValuationSubring.henselianLocalRing_comap_of_relAlgClosed`: relative algebraic closure preserves
  henselianity of valuation subrings.
- `Field.isZLarge_of_separablyClosed_subfield`,
  `Field.hasEmbeddedResidue_of_separablyClosed_subfield`: fields containing a separably closed
  subfield are $\mathbb{Z}$-large and have an embedded residue field.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Polynomial

/-! ### 1. Preservation Criteria for Uniform Existential and Universal Definability -/

open FirstOrder.ValuedField ValuationSubring Field

namespace PaperLib.FirstOrder.ValuedField

private lemma exists_isExistential_listSup {L : Language} {α : Type*}
    (l : List (L.Formula α)) (hl : ∀ φ ∈ l, φ.IsExistential) :
    ∃ ψ : L.Formula α, ψ.IsExistential ∧
      ∀ (M : Type*) [L.Structure M] [Nonempty M] (v : α → M),
        ψ.Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => exact ⟨⊥, BoundedFormula.IsQF.falsum.isExistential, fun _ _ _ _ ↦ by simp⟩
  | cons φ t ih =>
    obtain ⟨ψ, hψ, hψ_iff⟩ := ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem φ hχ)
    obtain ⟨η, hη, hη_iff⟩ :=
      BoundedFormula.IsExistential.exists_sup (hl φ List.mem_cons_self) hψ
    refine ⟨η, hη, fun M _ _ v ↦ ?_⟩
    have heq : Formula.Realize (φ ⊔ ψ) v ↔ Formula.Realize η v := hη_iff.realize_bd_iff
    rw [← heq, Formula.realize_sup, hψ_iff]; simp

private lemma isQF_formulaListInf {L : Language} {α : Type*}
    (l : List (L.Formula α)) (hl : ∀ φ ∈ l, φ.IsQF) : (formulaListInf l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum.not
  | cons φ t ih =>
    rw [formulaListInf_cons]
    exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

private def valEquivOfRingEquiv {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (e : K ≃+* L) (B : ValuationSubring L) :
    @Language.Equiv Language.valuedRing K L
      (valStructure (B.comap e.toRingHom)) (valStructure B) :=
  let _ := valStructure (B.comap e.toRingHom); let _ := valStructure B
  { toEquiv := e.toEquiv
    map_fun' := fun {n} fn xs ↦ by
      cases fn with
      | inl g =>
        cases g with
        | add => exact map_add e (xs 0) (xs 1) | mul => exact map_mul e (xs 0) (xs 1)
        | neg => exact map_neg e (xs 0) | zero => exact map_zero e | one => exact map_one e
      | inr g => exact Empty.elim g
    map_rel' := fun {n} r _ ↦ by
      cases r with
      | inl r => exact Empty.elim r
      | inr r =>
        match n, r with | 1, () => exact Iff.rfl }

/-- Positive atomic ring equations on constants from `M₁`, capturing the graph of `+`, `*`, `0`,
`1` in `Language.valuedRing[[M₁]]`. -/
private inductive PosRingEq (M₁ : Type 0) : Type 0
  | zero | one | add (a b : M₁) | mul (a b : M₁)

private def PosRingEq.toFormula {M₁ : Type 0} [_root_.Field M₁] :
    PosRingEq M₁ → Language.ring.Formula M₁
  | .zero => Term.equal (Term.var (0 : M₁)) 0 | .one => Term.equal (Term.var (1 : M₁)) 1
  | .add a b => Term.equal (Term.var (a + b)) (Term.var a + Term.var b)
  | .mul a b => Term.equal (Term.var (a * b)) (Term.var a * Term.var b)

private def PosRingEq.support {M₁ : Type 0} [_root_.Field M₁] [DecidableEq M₁] :
    PosRingEq M₁ → Finset M₁
  | .zero => {0} | .one => {1} | .add a b => {a, b, a + b} | .mul a b => {a, b, a * b}

private def PosRingEq.toSentence {M₁ : Type 0} [_root_.Field M₁] (e : PosRingEq M₁) :
    Language.valuedRing[[M₁]].Sentence :=
  Formula.equivSentence (Language.valuedRing.ringLHom.onFormula e.toFormula)

private def PosRingEq.toVarFormula {M₁ : Type 0} [_root_.Field M₁] {n : ℕ} (idx : M₁ → Fin n) :
    PosRingEq M₁ → Language.ring.Formula (Fin 1 ⊕ Fin n)
  | .zero => Term.equal (Term.var (Sum.inr (idx 0))) 0
  | .one => Term.equal (Term.var (Sum.inr (idx 1))) 1
  | .add a b => Term.equal (Term.var (Sum.inr (idx (a + b))))
      (Term.var (Sum.inr (idx a)) + Term.var (Sum.inr (idx b)))
  | .mul a b => Term.equal (Term.var (Sum.inr (idx (a * b))))
      (Term.var (Sum.inr (idx a)) * Term.var (Sum.inr (idx b)))

private lemma PosRingEq.toVarFormula_isQF {M₁ : Type 0} [_root_.Field M₁] {n : ℕ}
    (idx : M₁ → Fin n) (e : PosRingEq M₁) : (e.toVarFormula idx).IsQF := by
  cases e <;> exact (BoundedFormula.IsAtomic.equal _ _).isQF

private lemma PosRingEq.realize_toVarFormula {M₁ : Type 0} {M₂ : Type*}
    [_root_.Field M₁] [_root_.Field M₂] {n : ℕ} (idx : M₁ → Fin n)
    (e : PosRingEq M₁) (x : M₂) (ys : Fin n → M₂) :
    @Language.Formula.Realize Language.ring M₂
        (FirstOrder.Ring.compatibleRingOfRing M₂).toStructure _
        (e.toVarFormula idx) (Sum.elim ![x] ys) ↔
      @Language.Formula.Realize Language.ring M₂
        (FirstOrder.Ring.compatibleRingOfRing M₂).toStructure _
        e.toFormula (fun m ↦ ys (idx m)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing M₂
  cases e <;> simp [PosRingEq.toVarFormula, PosRingEq.toFormula]

private lemma exists_existentialFormula_of_preserved_formula
    (T : Language.valuedRing.Theory) (hT : Theory.valuedField ⊆ T)
    (θ : Language.valuedRing.Formula (Fin 1))
    (hpres : ∀ {L₁ L₂ : Type u} [_root_.Field L₁] [_root_.Field L₂]
      (B₁ : ValuationSubring L₁) (B₂ : ValuationSubring L₂),
      @Theory.Model Language.valuedRing L₁ (valStructure B₁) T →
      @Theory.Model Language.valuedRing L₂ (valStructure B₂) T →
      ∀ (f : L₁ →+* L₂) (x : L₁),
        @Language.Formula.Realize Language.valuedRing L₁ (valStructure B₁) _ θ ![x] →
        @Language.Formula.Realize Language.valuedRing L₂ (valStructure B₂) _ θ ![f x]) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsExistential phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L),
        @Theory.Model Language.valuedRing L (valStructure B) T →
        ∀ x : L,
          @Language.Formula.Realize Language.valuedRing L (valStructure B) _ θ ![x] ↔
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] := by
  classical
  have hpres0 : ∀ {M₁ M₂ : Type 0} [_root_.Field M₁] [_root_.Field M₂]
      (B₁ : ValuationSubring M₁) (B₂ : ValuationSubring M₂),
      @Theory.Model Language.valuedRing M₁ (valStructure B₁) T →
      @Theory.Model Language.valuedRing M₂ (valStructure B₂) T →
      ∀ (f : M₁ →+* M₂) (x : M₁),
        @Language.Formula.Realize Language.valuedRing M₁ (valStructure B₁) _ θ ![x] →
        @Language.Formula.Realize Language.valuedRing M₂ (valStructure B₂) _ θ ![f x] := by
    intro M₁ M₂ _ _ B₁ B₂ hM₁ hM₂ f x hx
    let e₁ : ULift.{u} M₁ ≃+* M₁ := ULift.ringEquiv
    let e₂ : ULift.{u} M₂ ≃+* M₂ := ULift.ringEquiv
    let eq₁ := valEquivOfRingEquiv e₁ B₁; let eq₂ := valEquivOfRingEquiv e₂ B₂
    let _ := valStructure (B₁.comap e₁.toRingHom); let _ := valStructure (B₂.comap e₂.toRingHom)
    let _ := valStructure B₁; let _ := valStructure B₂
    have hM₁' : @Theory.Model Language.valuedRing (ULift.{u} M₁)
        (valStructure (B₁.comap e₁.toRingHom)) T :=
      ⟨fun σ hσ ↦ (eq₁.toElementaryEmbedding.map_sentence σ).mpr (hM₁.realize_of_mem σ hσ)⟩
    have hM₂' : @Theory.Model Language.valuedRing (ULift.{u} M₂)
        (valStructure (B₂.comap e₂.toRingHom)) T :=
      ⟨fun σ hσ ↦ (eq₂.toElementaryEmbedding.map_sentence σ).mpr (hM₂.realize_of_mem σ hσ)⟩
    let f' : ULift.{u} M₁ →+* ULift.{u} M₂ := e₂.symm.toRingHom.comp (f.comp e₁.toRingHom)
    have h1 := eq₁.toElementaryEmbedding.map_formula θ ![e₁.symm x]
    have hc1 : eq₁.toElementaryEmbedding ∘ ![e₁.symm x] = ![x] := by
      ext i; fin_cases i; exact e₁.apply_symm_apply x
    have hfx' := hpres _ _ hM₁' hM₂' f' (e₁.symm x) ((hc1 ▸ h1).mp hx)
    have h2 := eq₂.toElementaryEmbedding.map_formula θ ![f' (e₁.symm x)]
    have hc2 : eq₂.toElementaryEmbedding ∘ ![f' (e₁.symm x)] = ![f x] := by
      ext i; fin_cases i; change e₂ (e₂.symm (f (e₁ (e₁.symm x)))) = f x; simp
    exact (hc2 ▸ h2).mpr hfx'
  let Δ : Set (Language.ring.Formula (Fin 1)) :=
    { φ | φ.IsExistential ∧ ∀ (M : Type 0) [_root_.Field M] (B : ValuationSubring M),
        @Theory.Model Language.valuedRing M (valStructure B) T → ∀ x : M,
          @Language.Formula.Realize Language.ring M
            (FirstOrder.Ring.compatibleRingOfRing M).toStructure _ φ ![x] →
          @Language.Formula.Realize Language.valuedRing M (valStructure B) _ θ ![x] }
  let Lc : Language.{0, 0} := Language.valuedRing[[Fin 1]]
  let negSet : Set Lc.Sentence :=
    { σ | ∃ φ ∈ Δ, σ = ∼(Formula.equivSentence (Language.valuedRing.ringLHom.onFormula φ)) }
  let Tc : Lc.Theory :=
    (Language.valuedRing.lhomWithConstants (Fin 1)).onTheory T ∪ {Formula.equivSentence θ} ∪ negSet
  have hunsat : ¬ Tc.IsSatisfiable := by
    intro ⟨M1m⟩
    let M₁ : Type 0 := M1m; let _ : Lc.Structure M₁ := M1m.struc
    let _ : Language.valuedRing.Structure M₁ :=
      (Language.valuedRing.lhomWithConstants (Fin 1)).reduct M₁
    have _ : (Language.valuedRing.lhomWithConstants (Fin 1)).IsExpansionOn M₁ :=
      LHom.isExpansionOn_reduct _ M₁
    have hM₁_Tc : M₁ ⊨ Tc := M1m.is_model
    have hM₁_T : M₁ ⊨ T := ⟨fun σ hσ ↦
      ((Language.valuedRing.lhomWithConstants (Fin 1)).realize_onSentence M₁ σ).mp
        (hM₁_Tc.realize_of_mem _ (Or.inl (Or.inl ⟨σ, hσ, rfl⟩)))⟩
    have _ : M₁ ⊨ Theory.valuedField := Theory.Model.mono hM₁_T hT
    let _ : _root_.Field M₁ := fieldOfModelValuedField M₁
    let B₁ : ValuationSubring M₁ := valuationSubringOfModel M₁
    have hval1 : valStructure B₁ = (Language.valuedRing.lhomWithConstants (Fin 1)).reduct M₁ :=
      valStructure_valuationSubringOfModel M₁
    let c₁ : M₁ := (Language.valuedRing.con (0 : Fin 1) : M₁)
    have hcon_eq : (fun i : Fin 1 ↦ (Language.valuedRing.con i : M₁)) = ![c₁] := by
      ext i; fin_cases i; rfl
    have hθ_c₁ : @Language.Formula.Realize Language.valuedRing M₁ (valStructure B₁) _ θ ![c₁] := by
      have h2 := (Formula.realize_equivSentence M₁ θ).mp
        (hM₁_Tc.realize_of_mem _ (Or.inl (Or.inr rfl)))
      rw [hcon_eq] at h2; exact hval1 ▸ h2
    have hnotΔ : ∀ φ ∈ Δ, ¬ @Language.Formula.Realize Language.ring M₁
        (FirstOrder.Ring.compatibleRingOfRing M₁).toStructure _ φ ![c₁] := fun φ hφ hreal ↦ by
      have h1 := hM₁_Tc.realize_of_mem _ (Or.inr ⟨φ, hφ, rfl⟩)
      rw [Sentence.realize_not] at h1; apply h1; rw [Formula.realize_equivSentence, hcon_eq]
      change @Language.Formula.Realize Language.valuedRing M₁
        ((Language.valuedRing.lhomWithConstants (Fin 1)).reduct M₁) _
        (Language.valuedRing.ringLHom.onFormula φ) ![c₁]
      exact hval1 ▸ ((realize_ringLHom_onFormula B₁ φ ![c₁]).mpr hreal)
    let LM : Language.{0, 0} := Language.valuedRing[[M₁]]
    let diagSet : Set LM.Sentence := Set.range (PosRingEq.toSentence (M₁ := M₁))
    let σθ : LM.Sentence := Formula.equivSentence (θ.relabel (fun _ : Fin 1 ↦ c₁))
    let Γ : LM.Theory :=
      (Language.valuedRing.lhomWithConstants M₁).onTheory T ∪ diagSet ∪ {∼σθ}
    have hΓ_sat : Γ.IsSatisfiable := by
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro F hF
      let F_D : Finset LM.Sentence := F.filter (· ∈ diagSet)
      choose eqf heqf using fun ξ : ↥F_D ↦ (Finset.mem_filter.mp ξ.2).2
      let S : Finset M₁ := insert c₁ (F_D.attach.biUnion fun ξ ↦ (eqf ξ).support)
      have hc₁_S : c₁ ∈ S := Finset.mem_insert_self c₁ _
      let eS : ↥S ≃ Fin S.card := S.equivFin
      let idx : M₁ → Fin S.card := fun m ↦ if hm : m ∈ S then eS ⟨m, hm⟩ else eS ⟨c₁, hc₁_S⟩
      have hidx_S : ∀ m (hm : m ∈ S), idx m = eS ⟨m, hm⟩ := fun _ hm ↦ by
        dsimp only [idx]; split_ifs; rfl
      let eqList : List (Language.ring.Formula (Fin 1 ⊕ Fin S.card)) :=
        F_D.attach.toList.map fun ξ ↦ (eqf ξ).toVarFormula idx
      let eqc : Language.ring.Formula (Fin 1 ⊕ Fin S.card) :=
        Term.equal (Term.var (Sum.inr (idx c₁))) (Term.var (Sum.inl (0 : Fin 1)))
      let matrix : Language.ring.Formula (Fin 1 ⊕ Fin S.card) := formulaListInf eqList ⊓ eqc
      have hmatrix_qf : matrix.IsQF :=
        (isQF_formulaListInf eqList fun _ hmem ↦ by
          rcases List.mem_map.mp hmem with ⟨ξ, _, rfl⟩
          exact (eqf ξ).toVarFormula_isQF idx).inf (BoundedFormula.IsAtomic.equal _ _).isQF
      let φ : Language.ring.Formula (Fin 1) := matrix.iExs (Fin S.card)
      have hφ_M₁ : @Language.Formula.Realize Language.ring M₁
          (FirstOrder.Ring.compatibleRingOfRing M₁).toStructure _ φ ![c₁] := by
        let _ := FirstOrder.Ring.compatibleRingOfRing M₁
        rw [Formula.realize_iExs]
        refine ⟨fun k ↦ (eS.symm k).1, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
        · rw [realize_formulaListInf]; intro χ hχ
          rcases List.mem_map.mp hχ with ⟨ξ, _, rfl⟩
          rw [PosRingEq.realize_toVarFormula]
          have hval : ∀ m ∈ (eqf ξ).support, (eS.symm (idx m)).1 = m := fun m hm ↦ by
            have hmS : m ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨ξ, Finset.mem_attach _ _, hm⟩)
            rw [hidx_S m hmS, eS.symm_apply_apply]
          cases he : eqf ξ with
          | zero => simp [PosRingEq.toFormula, hval 0 (by simp [he, PosRingEq.support])]
          | one => simp [PosRingEq.toFormula, hval 1 (by simp [he, PosRingEq.support])]
          | add a b => simp [PosRingEq.toFormula, hval a (by simp [he, PosRingEq.support]),
              hval b (by simp [he, PosRingEq.support]), hval (a +
                b) (by simp [he, PosRingEq.support])]
          | mul a b => simp [PosRingEq.toFormula, hval a (by simp [he, PosRingEq.support]),
              hval b (by simp [he, PosRingEq.support]), hval (a * b) (by simp [he,
                PosRingEq.support])]
        · dsimp only [eqc]; rw [Formula.realize_equal]; simp [hidx_S c₁ hc₁_S]
      have hex : ∃ (M₂ : Type 0) (_ : _root_.Field M₂) (B₂ : ValuationSubring M₂),
          @Theory.Model Language.valuedRing M₂ (valStructure B₂) T ∧ ∃ x₂ : M₂,
            @Language.Formula.Realize Language.ring M₂
              (FirstOrder.Ring.compatibleRingOfRing M₂).toStructure _ φ ![x₂] ∧
            ¬ @Language.Formula.Realize Language.valuedRing M₂ (valStructure B₂) _ θ ![x₂] := by
        by_contra hno; push Not at hno
        exact hnotΔ φ ⟨(hmatrix_qf.relabel _).isExistential.exs,
          fun M₂ _ B₂ hT2 x₂ hx₂ ↦ hno M₂ _ B₂ hT2 x₂ hx₂⟩ hφ_M₁
      obtain ⟨M₂, _, B₂, hT2, x₂, hφ_M₂, hnotθ_M₂⟩ := hex
      let _ := (FirstOrder.Ring.compatibleRingOfRing M₂).toStructure
      let _ := valStructure B₂
      obtain ⟨ys, hys⟩ := Formula.realize_iExs.mp hφ_M₂
      rcases Formula.realize_inf.mp hys with ⟨hys_D, hys_eq⟩
      have hys_c₁ : ys (idx c₁) = x₂ := by
        dsimp only [eqc] at hys_eq; rw [Formula.realize_equal] at hys_eq; simpa using hys_eq
      let _ : (constantsOn M₁).Structure M₂ := constantsOn.structure (fun m ↦ ys (idx m))
      have hM₂_F : @Theory.Model LM M₂ inferInstance (F : LM.Theory) := ⟨fun χ hχ ↦ by
        rcases hF hχ with (⟨σ, hσ, rfl⟩ | hFD) | hnot
        · exact ((Language.valuedRing.lhomWithConstants M₁).realize_onSentence M₂ σ).mpr
            (hT2.realize_of_mem σ hσ)
        · have hχD : χ ∈ F_D := Finset.mem_filter.mpr ⟨hχ, hFD⟩
          have heq_χ : (eqf ⟨χ, hχD⟩).toSentence = χ := heqf ⟨χ, hχD⟩
          rw [← heq_χ, PosRingEq.toSentence, Formula.realize_equivSentence,
            realize_ringLHom_onFormula]
          exact (PosRingEq.realize_toVarFormula idx (eqf ⟨χ, hχD⟩) x₂ ys).mp
            ((realize_formulaListInf eqList (Sum.elim ![x₂] ys)).mp hys_D _
              (List.mem_map.mpr ⟨⟨χ, hχD⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))
        · rw [Set.mem_singleton_iff.mp hnot, Sentence.realize_not]; intro hreal
          have h1 := (Formula.realize_equivSentence M₂ (θ.relabel (fun _ : Fin 1 ↦ c₁))).mp hreal
          rw [Formula.realize_relabel, show ((fun a : M₁ ↦ (Language.valuedRing.con a : M₂)) ∘
            (fun _ : Fin 1 ↦ c₁)) = ![x₂] by ext i; fin_cases i; exact hys_c₁] at h1
          exact hnotθ_M₂ h1⟩
      exact @Theory.Model.isSatisfiable LM (F : LM.Theory) M₂ inferInstance inferInstance hM₂_F
    obtain ⟨M2m⟩ := hΓ_sat
    let M₂ : Type 0 := M2m; let _ : LM.Structure M₂ := M2m.struc
    let _ : Language.valuedRing.Structure M₂ := (Language.valuedRing.lhomWithConstants M₁).reduct M₂
    have _ : (Language.valuedRing.lhomWithConstants M₁).IsExpansionOn M₂ :=
      LHom.isExpansionOn_reduct _ M₂
    have hM₂_Γ : M₂ ⊨ Γ := M2m.is_model
    have hM₂_T : M₂ ⊨ T := ⟨fun σ hσ ↦
      ((Language.valuedRing.lhomWithConstants M₁).realize_onSentence M₂ σ).mp
        (hM₂_Γ.realize_of_mem _ (Or.inl (Or.inl ⟨σ, hσ, rfl⟩)))⟩
    have _ : M₂ ⊨ Theory.valuedField := Theory.Model.mono hM₂_T hT
    let _ : _root_.Field M₂ := fieldOfModelValuedField M₂
    let B₂ : ValuationSubring M₂ := valuationSubringOfModel M₂
    have hval2 : valStructure B₂ = (Language.valuedRing.lhomWithConstants M₁).reduct M₂ :=
      valStructure_valuationSubringOfModel M₂
    have hpos : ∀ e : PosRingEq M₁, @Language.Formula.Realize Language.ring M₂
        (FirstOrder.Ring.compatibleRingOfRing M₂).toStructure _
        e.toFormula (fun m ↦ (Language.valuedRing.con m : M₂)) := fun e ↦
      (realize_ringLHom_onFormula B₂ e.toFormula _).mp
        (hval2.symm ▸ ((Formula.realize_equivSentence M₂
          (Language.valuedRing.ringLHom.onFormula e.toFormula)).mp
          (hM₂_Γ.realize_of_mem _ (Or.inl (Or.inr ⟨e, rfl⟩)))))
    let _ := FirstOrder.Ring.compatibleRingOfRing M₂
    let f : M₁ →+* M₂ :=
      { toFun := fun m ↦ (Language.valuedRing.con m : M₂)
        map_zero' := by simpa [PosRingEq.toFormula] using hpos .zero
        map_one' := by simpa [PosRingEq.toFormula] using hpos .one
        map_add' := fun a b ↦ by simpa [PosRingEq.toFormula] using hpos (.add a b)
        map_mul' := fun a b ↦ by simpa [PosRingEq.toFormula] using hpos (.mul a b) }
    have hθ_fc₁ := hpres0 B₁ B₂ (hval1 ▸ hM₁_T) (hval2 ▸ hM₂_T) f c₁ hθ_c₁
    have hnot_σθ : M₂ ⊨ ∼σθ := hM₂_Γ.realize_of_mem _ (Or.inr rfl)
    rw [Sentence.realize_not] at hnot_σθ; apply hnot_σθ
    rw [Formula.realize_equivSentence, Formula.realize_relabel,
      show ((fun a : M₁ ↦ (Language.valuedRing.con a : M₂)) ∘ (fun _ : Fin 1 ↦ c₁)) = ![f c₁] by
        ext i; fin_cases i; rfl]
    change @Language.Formula.Realize Language.valuedRing M₂
      ((Language.valuedRing.lhomWithConstants M₁).reduct M₂) _ θ ![f c₁]
    exact hval2 ▸ hθ_fc₁
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hunsat
  push Not at hunsat
  obtain ⟨F, hF_sub, hF_unsat⟩ := hunsat
  let F_neg : Finset Lc.Sentence := F.filter (· ∈ negSet)
  choose φf hφf_Δ hφf_eq using fun ξ : ↥F_neg ↦ (Finset.mem_filter.mp ξ.2).2
  let l : List (Language.ring.Formula (Fin 1)) := F_neg.attach.toList.map φf
  obtain ⟨psi, hpsi_ex, hpsi_iff⟩ := exists_isExistential_listSup l fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨ξ, _, rfl⟩; exact (hφf_Δ ξ).1
  refine ⟨⟨psi, hpsi_ex⟩, ?_⟩
  let equivSent : Language.valuedRing.Sentence :=
    Formula.iAlls (Fin 1)
      (Formula.relabel Sum.inr (θ ⇔ Language.valuedRing.ringLHom.onFormula psi))
  have hT_entails : T ⊨ᵇ equivSent := by
    rw [Theory.models_sentence_iff]; intro Mm
    let M : Type 0 := Mm; let _ : Language.valuedRing.Structure M := Mm.struc
    have hM_T : M ⊨ T := Mm.is_model
    have _ : M ⊨ Theory.valuedField := Theory.Model.mono hM_T hT
    let _ : _root_.Field M := fieldOfModelValuedField M
    let B : ValuationSubring M := valuationSubringOfModel M
    have hvalM : valStructure B = Mm.struc := valStructure_valuationSubringOfModel M
    have hM_T' : @Theory.Model Language.valuedRing M (valStructure B) T := hvalM ▸ hM_T
    rw [← hvalM]; let _ := valStructure B
    dsimp only [equivSent]; rw [Sentence.Realize, Formula.realize_iAlls]; intro v
    rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iff,
      show v = ![v 0] by ext i; fin_cases i; rfl, realize_ringLHom_onFormula]
    constructor
    · intro hθx; by_contra hnotpsi
      let _ : (constantsOn (Fin 1)).Structure M := constantsOn.structure ![v 0]
      have hM_F : @Theory.Model Lc M inferInstance (F : Lc.Theory) := ⟨fun σ hσ ↦ by
        rcases hF_sub hσ with (⟨τ, hτ, rfl⟩ | hEq) | hNeg
        · exact ((Language.valuedRing.lhomWithConstants (Fin 1)).realize_onSentence M τ).mpr
            (hM_T'.realize_of_mem τ hτ)
        · rw [Set.mem_singleton_iff.mp hEq, Formula.realize_equivSentence]; exact hθx
        · have hσN : σ ∈ F_neg := Finset.mem_filter.mpr ⟨hσ, hNeg⟩
          have hσ_eq : σ = ∼(Formula.equivSentence
              (Language.valuedRing.ringLHom.onFormula (φf ⟨σ, hσN⟩))) := hφf_eq ⟨σ, hσN⟩
          rw [hσ_eq, Sentence.realize_not]; intro hreal
          rw [Formula.realize_equivSentence, realize_ringLHom_onFormula] at hreal
          apply hnotpsi
          rw [@hpsi_iff M (FirstOrder.Ring.compatibleRingOfRing M).toStructure _ (![v 0])]
          exact ⟨φf ⟨σ, hσN⟩, List.mem_map.mpr
            ⟨⟨σ, hσN⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, hreal⟩⟩
      exact hF_unsat
        (@Theory.Model.isSatisfiable Lc (F : Lc.Theory) M inferInstance inferInstance hM_F)
    · intro hpsix
      rw [@hpsi_iff M (FirstOrder.Ring.compatibleRingOfRing M).toStructure _ (![v 0])] at hpsix
      obtain ⟨φ, hφl, hφx⟩ := hpsix
      rcases List.mem_map.mp hφl with ⟨ξ, _, rfl⟩
      exact (hφf_Δ ξ).2 M B hM_T' (v 0) hφx
  intro L _ B hLT x; let _ := valStructure B
  have hreal : L ⊨ equivSent := hT_entails.realize_sentence L
  dsimp only [equivSent] at hreal; rw [Sentence.Realize, Formula.realize_iAlls] at hreal
  have hx := hreal ![x]
  rwa [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iff,
    realize_ringLHom_onFormula] at hx

/-- **Łoś–Tarski Preservation for Uniform Existential Definability**: If `T` extends
`Theory.valuedField` and every field homomorphism between models of `T` maps the first valuation
ring into the second (`B₁ ≤ B₂.comap f`), then there is an existential
$\mathcal{L}_{\mathrm{ring}}$-formula uniformly defining the valuation ring across all models of
`T` in every universe. -/
theorem exists_existentialFormula_of_preserved_under_embeddings
    (T : Language.valuedRing.Theory) (hT : Theory.valuedField ⊆ T)
    (hpres : ∀ {L₁ L₂ : Type u} [_root_.Field L₁] [_root_.Field L₂]
      (B₁ : ValuationSubring L₁) (B₂ : ValuationSubring L₂),
      @Theory.Model Language.valuedRing L₁ (valStructure B₁) T →
      @Theory.Model Language.valuedRing L₂ (valStructure B₂) T →
      ∀ f : L₁ →+* L₂, B₁ ≤ B₂.comap f) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsExistential phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L),
        @Theory.Model Language.valuedRing L (valStructure B) T →
        ∀ x : L, x ∈ B ↔
          @Language.Formula.Realize Language.ring L
            (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] := by
  let θ : Language.valuedRing.Formula (Fin 1) :=
    valPred (ringTerm (Term.var (Sum.inl (0 : Fin 1))))
  obtain ⟨psi, hpsi⟩ := exists_existentialFormula_of_preserved_formula.{u, v} T hT θ
    (fun B₁ B₂ h₁ h₂ f x hx ↦
      (realize_valPred B₂ (Term.var (Sum.inl (0 : Fin 1))) ![f x] Fin.elim0).mpr
        (hpres B₁ B₂ h₁ h₂ f
          ((realize_valPred B₁ (Term.var (Sum.inl (0 : Fin 1))) ![x] Fin.elim0).mp hx)))
  exact ⟨psi, fun B hB x ↦
    (realize_valPred B (Term.var (Sum.inl (0 : Fin 1))) ![x] Fin.elim0).symm.trans
      (hpsi B hB x)⟩

/-- **Łoś–Tarski Preservation for Uniform Universal Definability**: If `T` extends
`Theory.valuedField` and every field homomorphism between models of `T` reflects the valuation ring
(`B₂.comap f ≤ B₁`), then there is a universal $\mathcal{L}_{\mathrm{ring}}$-formula uniformly
defining the valuation ring across all models of `T` in every universe. -/
theorem exists_universalFormula_of_reflected_under_embeddings
    (T : Language.valuedRing.Theory) (hT : Theory.valuedField ⊆ T)
    (hrefl : ∀ {L₁ L₂ : Type u} [_root_.Field L₁] [_root_.Field L₂]
      (B₁ : ValuationSubring L₁) (B₂ : ValuationSubring L₂),
      @Theory.Model Language.valuedRing L₁ (valStructure B₁) T →
      @Theory.Model Language.valuedRing L₂ (valStructure B₂) T →
      ∀ f : L₁ →+* L₂, B₂.comap f ≤ B₁) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsUniversal phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L),
        @Theory.Model Language.valuedRing L (valStructure B) T →
        ∀ x : L, x ∈ B ↔
          @Language.Formula.Realize Language.ring L
            (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] := by
  let θ : Language.valuedRing.Formula (Fin 1) :=
    ∼(valPred (ringTerm (Term.var (Sum.inl (0 : Fin 1)))))
  obtain ⟨χ, hχ⟩ := exists_existentialFormula_of_preserved_formula.{u, v} T hT θ
    (fun {L₁ L₂} _ _ B₁ B₂ h₁ h₂ f x hx ↦ by
      let _ : Language.valuedRing.Structure L₁ := valStructure B₁
      let _ : Language.valuedRing.Structure L₂ := valStructure B₂
      rw [Formula.realize_not] at hx ⊢
      exact fun hfx ↦ hx ((realize_valPred B₁ (Term.var (Sum.inl (0 : Fin 1))) ![x] Fin.elim0).mpr
        (hrefl B₁ B₂ h₁ h₂ f
          ((realize_valPred B₂ (Term.var (Sum.inl (0 : Fin 1))) ![f x] Fin.elim0).mp hfx))))
  refine ⟨⟨BoundedFormula.pushNeg χ.1, χ.2.isUniversal_pushNeg⟩, fun {L} _ B hB x ↦ ?_⟩
  let _ : Language.ring.Structure L := (FirstOrder.Ring.compatibleRingOfRing L).toStructure
  let _ : Language.valuedRing.Structure L := valStructure B
  have hpush : Formula.Realize (BoundedFormula.pushNeg χ.1) ![x] ↔ ¬ Formula.Realize χ.1 ![x] := by
    simp [Formula.Realize]
  rw [hpush, ← hχ B hB x, Formula.realize_not, not_not]
  exact (realize_valPred B (Term.var (Sum.inl (0 : Fin 1))) ![x] Fin.elim0).symm

end PaperLib.FirstOrder.ValuedField

/-! ### 2. Relative Algebraic Closure Preserves Henselianity -/

namespace PaperLib.ValuationSubring

private def comapRingHom {K L : Type*} [Field K] [Field L]
    (B : ValuationSubring L) (f : K →+* L) : B.comap f →+* B where
  toFun w := ⟨f w.1, w.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

private lemma isLocalHom_comapRingHom {K L : Type*} [Field K] [Field L]
    (B : ValuationSubring L) (f : K →+* L) : IsLocalHom (comapRingHom B f) := by
  refine ⟨fun w hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hw
  have hw0 : (w : K) ≠ 0 := fun h0 ↦ by
    have : f (w : K) * (u : L) = 0 := by simp [h0]
    exact zero_ne_one (this.symm.trans (congrArg Subtype.val hu))
  have hinv : (w : K)⁻¹ ∈ B.comap f := by
    change f (w : K)⁻¹ ∈ B
    have hmul : f (w : K) * (u : L) = 1 := congrArg Subtype.val hu
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hmul]
    exact u.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨(w : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hw0)⟩

/-- If `(L, B)` is a henselian valued field and `K ≤ L` is relatively algebraically closed in `L`,
then the restricted valuation subring `B.comap K.subtype` on `K` is henselian. -/
theorem henselianLocalRing_comap_of_relAlgClosed
    {L : Type u} [Field L] (B : ValuationSubring L) [HenselianLocalRing B]
    (K : Subfield L) (hK : ∀ x : L, IsIntegral K x → x ∈ K) :
    HenselianLocalRing (B.comap K.subtype) := by
  let W : ValuationSubring K := B.comap K.subtype
  let ι : W →+* B := comapRingHom B K.subtype
  have hι_inj : Function.Injective ι := fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : B ↦ (x : L)) h))
  have hι_local : IsLocalHom ι := isLocalHom_comapRingHom B K.subtype
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fB : B[X] := f.map ι
  have hfevB : fB.eval (ι a₀) ∈ IsLocalRing.maximalIdeal B := by
    rw [show fB.eval (ι a₀) = ι (f.eval a₀) from Polynomial.eval_map_apply ι a₀,
      IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hfev (hι_local.map_nonunit _ hu)
  have hderivB : IsUnit (fB.derivative.eval (ι a₀)) := by
    dsimp only [fB]; rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact hderiv.map ι
  obtain ⟨b, hb_root, hb_diff⟩ :=
    HenselianLocalRing.is_henselian fB (hmon.map ι) (ι a₀) hfevB hderivB
  have hb_int : IsIntegral K (b : L) := by
    refine ⟨f.map W.subtype, hmon.map W.subtype, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K L).comp W.subtype = B.subtype.comp ι := rfl
    rw [hcomp, ← Polynomial.eval₂_map]
    have h1 : fB.eval₂ B.subtype (B.subtype b) = B.subtype (fB.eval b) := by
      rw [← Polynomial.eval_map, Polynomial.eval_map_apply]
    have hroot : fB.eval b = 0 := hb_root
    simpa [fB, hroot] using h1
  let a : W := ⟨⟨(b : L), hK (b : L) hb_int⟩, b.2⟩
  have hιa : ι a = b := Subtype.ext rfl
  refine ⟨a, ?_, ?_⟩
  · change f.eval a = 0
    apply hι_inj; rw [map_zero, ← Polynomial.eval_map_apply, hιa]; exact hb_root
  · rw [IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hb_diff
      (by simpa [map_sub, hιa] using hu.map ι)

end PaperLib.ValuationSubring

/-! ### 3. Fields Containing a Separably Closed Subfield -/

namespace PaperLib.Field

open _root_.Cardinal _root_.FirstOrder.ValuedField PaperLib.FirstOrder.ValuedField
  PaperLib.ValuationSubring

private lemma charP_of_ringHom {R S : Type*} [_root_.Field R] [_root_.Field S]
    (f : R →+* S) (p : ℕ) [CharP R p] : CharP S p :=
  ⟨fun n ↦ by rw [← map_natCast f, map_eq_zero_iff f f.injective, CharP.cast_eq_zero_iff R p]⟩

private lemma charP_of_ringHom_target {R S : Type*} [_root_.Field R] [_root_.Field S]
    (f : R →+* S) (p : ℕ) [CharP S p] : CharP R p :=
  ⟨fun n ↦ by rw [← map_eq_zero_iff f f.injective, map_natCast, CharP.cast_eq_zero_iff S p]⟩

private lemma henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S := by
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fR : R[X] := f.map e.symm.toRingHom
  have hfevR : fR.eval (e.symm.toRingHom a₀) ∈ IsLocalRing.maximalIdeal R := by
    dsimp only [fR]; rw [Polynomial.eval_map_apply, IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hfev (by simpa using hu.map e.toRingHom)
  have hderivR : IsUnit (fR.derivative.eval (e.symm.toRingHom a₀)) := by
    dsimp only [fR]; rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact hderiv.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianLocalRing.is_henselian fR (hmon.map e.symm.toRingHom) (e.symm.toRingHom a₀)
      hfevR hderivR
  refine ⟨e a, ?_, ?_⟩
  · change f.eval (e a) = 0
    have h1 : e (fR.eval a) = f.eval (e a) := by
      dsimp only [fR]; rw [Polynomial.eval_map]
      simpa using (Polynomial.hom_eval₂ f e.symm.toRingHom e.toRingHom a)
    rw [← h1, ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp ha_diff
      (by simpa using hu.map e.symm.toRingHom)

/-- The prime subfield `⊥ : Subfield S` of any field `S` is a perfect field. -/
private lemma perfectField_bot {S : Type u} [_root_.Field S] : PerfectField (⊥ : Subfield S) := by
  let P₀ : Subfield S := ⊥
  let p := ringChar P₀
  have hchar : CharP P₀ p := ringChar.charP P₀
  rcases CharP.char_is_prime_or_zero P₀ p with hp | hp0
  · have _ : Fact p.Prime := ⟨hp⟩
    have _ : ExpChar P₀ p := ExpChar.prime hp
    have hcharS : CharP S p := charP_of_ringHom P₀.subtype p
    have hfix : ∀ x : P₀, x ^ p = x := fun x ↦ by
      let fixSub : Subfield S :=
        { carrier := {y : S | y ^ p = y}
          zero_mem' := zero_pow hp.ne_zero
          one_mem' := one_pow p
          add_mem' := fun {a b} ha hb ↦ by
            change (a + b) ^ p = a + b; rw [add_pow_char]; exact congrArg₂ (· + ·) ha hb
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) ^ p = a * b; rw [mul_pow]; exact congrArg₂ (· * ·) ha hb
          neg_mem' := fun {a} ha ↦ by
            change (-a) ^ p = -a
            have hneg : (-a) ^ p = -(a ^ p) := by
              rcases hp.eq_two_or_odd with hp2 | hodd
              · have _ : CharP S 2 := hp2 ▸ hcharS
                rw [hp2, sq, neg_mul_neg, ← sq]
                have h2 : (2 : S) = 0 := CharP.cast_eq_zero S 2
                exact eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])
              · exact Odd.neg_pow (Nat.odd_iff.mpr hodd) a
            rw [hneg]; exact congrArg Neg.neg ha
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ ^ p = a⁻¹; rw [inv_pow]; exact congrArg Inv.inv ha }
      exact Subtype.ext (bot_le (a := fixSub) x.2)
    have _ : PerfectRing P₀ p := PerfectRing.ofSurjective P₀ p fun x ↦ ⟨x, hfix x⟩
    exact PerfectRing.toPerfectField P₀ p
  · have _ : CharP P₀ 0 := hp0 ▸ hchar
    have _ : CharZero P₀ := CharP.charP_to_charZero P₀
    exact PerfectField.ofCharZero

/-- Every separably closed field contains an algebraically closed subfield. -/
private lemma exists_isAlgClosed_subfield_of_isSepClosed {S : Type u} [_root_.Field S]
    [IsSepClosed S] : ∃ A₀ : Subfield S, IsAlgClosed A₀ := by
  let P₀ : Subfield S := ⊥
  have _ : PerfectField P₀ := perfectField_bot
  let A₀ : Subfield S :=
    { (integralClosure P₀ S).toSubring with inv_mem' := fun {x} hx ↦ hx.inv }
  let _ : Algebra P₀ A₀ := RingHom.toAlgebra (Subfield.inclusion (bot_le : P₀ ≤ A₀))
  have _ : IsScalarTower P₀ A₀ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral P₀ A₀ := ⟨fun a ↦ by
    obtain ⟨q, hq_mon, hq_root⟩ := a.2
    refine ⟨q, hq_mon, ?_⟩
    apply A₀.subtype_injective
    rw [map_zero, Polynomial.hom_eval₂]
    exact hq_root⟩
  refine ⟨A₀, IsAlgClosed.of_exists_root A₀ fun f hf_mon hf_irr ↦ ?_⟩
  let L := AdjoinRoot f
  have _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let α : L := AdjoinRoot.root f
  have hα_root : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root f
  have hα_int_A₀ : IsIntegral A₀ α := ⟨f, hf_mon, hα_root⟩
  have hα_int_P₀ : IsIntegral P₀ α := isIntegral_trans α hα_int_A₀
  let g : P₀[X] := minpoly P₀ α
  have hg_sep : g.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hα_int_P₀)
  have hf_dvd : f ∣ g.map (algebraMap P₀ A₀) := by
    have hmin : minpoly A₀ α = f := by
      have h1 : minpoly A₀ α ∣ f := minpoly.dvd A₀ α hα_root
      have h2 := (hf_irr.dvd_iff.mp h1).resolve_left (minpoly.irreducible hα_int_A₀).not_isUnit
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic hα_int_A₀) hf_mon h2.symm
    rw [← hmin]; refine minpoly.dvd A₀ α ?_
    rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval P₀ α
  have hf_sep : f.Separable := (hg_sep.map (f := algebraMap P₀ A₀)).of_dvd hf_dvd
  have hf_deg : (f.map A₀.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective A₀.subtype_injective]
    intro h0
    have hdeg := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have h1 := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [← hdeg, hf_mon.coeff_natDegree] at h1
    exact hf_irr.not_isUnit (by rw [h1]; exact isUnit_one)
  obtain ⟨r, hr_root⟩ := IsSepClosed.exists_root (f.map A₀.subtype) hf_deg hf_sep.map
  have hr_int_A₀ : IsIntegral A₀ r := ⟨f, hf_mon, by
    have hcomp : algebraMap A₀ S = A₀.subtype := rfl
    rw [hcomp]; simpa [Polynomial.eval_map] using hr_root⟩
  refine ⟨⟨r, isIntegral_trans r hr_int_A₀⟩, ?_⟩
  apply A₀.subtype_injective; rw [map_zero, ← Polynomial.eval_map_apply]; exact hr_root

/-- Every infinite `∅`-definable unary subset of a special structure has the same cardinality as
the ambient structure. -/
private lemma card_pred_eq_of_isSpecial
    {L : Language.{0, 0}} {M : Type u} [L.Structure M] (hspec : L.IsSpecial M)
    (r : L.Relations 1) (hinf : ({x : M | Structure.RelMap r ![x]} : Set M).Infinite) :
    #({x : M | Structure.RelMap r ![x]} : Set M) = #M := by
  let P : Set M := {x : M | Structure.RelMap r ![x]}
  refine le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨_, B, _, _, hsat⟩ := hspec
  let lam : {c : Cardinal.{u} // c < #M} := ⟨#P, hlt⟩
  let Blam := B lam
  let X : Set Blam := {x : Blam | Structure.RelMap r ![x]}
  have hX_def : (∅ : Set Blam).Definable₁ L X :=
    ⟨Relations.boundedFormula (Sum.inl r) ![Term.var (Sum.inl (0 : Fin 1))], by
      ext x; refine iff_of_eq (congrArg (Structure.RelMap r) ?_)
      ext i; fin_cases i; rfl⟩
  have hX_inf : X.Infinite := fun hfin ↦ by
    obtain ⟨n, hn⟩ := Set.Finite.exists_finset_coe hfin
    let φn : L.Sentence :=
      Formula.iExs (Fin (n.card + 1)) (Formula.relabel Sum.inr
        (Formula.iInf (fun i : Fin (n.card + 1) ↦
          Relations.boundedFormula r ![Term.var (Sum.inl i)]) ⊓
        Formula.iInf (fun p : {p : Fin (n.card + 1) × Fin (n.card + 1) // p.1 ≠ p.2} ↦
          ∼(Term.equal (Term.var p.1.1) (Term.var p.1.2)))))
    have hM_φn : M ⊨ φn := by
      obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (n.card + 1)
      let es : Fin (n.card + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
      rw [Sentence.Realize, Formula.realize_iExs]
      refine ⟨fun i ↦ (es i).1, ?_⟩
      rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf]
      refine ⟨Formula.realize_iInf.mpr fun i ↦ by
          have hv : (fun _ : Fin 1 ↦ (es i).1) = ![(es i).1] := by ext j; fin_cases j; rfl
          simpa [Formula.Realize, BoundedFormula.realize_rel₁, hv] using hs_sub (es i).2,
        Formula.realize_iInf.mpr fun ⟨⟨i, j⟩, hij⟩ ↦ by
          rw [Formula.realize_not, Formula.realize_equal]
          exact fun heq ↦ hij (es.injective (Subtype.ext heq))⟩
    have hB_φn : Blam ⊨ φn := (Blam.subtype.map_sentence φn).mpr hM_φn
    rw [Sentence.Realize, Formula.realize_iExs] at hB_φn
    obtain ⟨f, hf⟩ := hB_φn
    rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf] at hf
    have hf_mem : ∀ i, f i ∈ n := fun i ↦ Finset.mem_coe.mp (hn ▸ (by
      have hv : (fun _ : Fin 1 ↦ f i) = ![f i] := by ext j; fin_cases j; rfl
      simpa [X, Formula.Realize, BoundedFormula.realize_rel₁, hv] using
        (Formula.realize_iInf.mp hf.1) i))
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hne' := (Formula.realize_iInf.mp hf.2) ⟨⟨i, j⟩, hne⟩
      rw [Formula.realize_not, Formula.realize_equal] at hne'; exact hne' hij
    have : n.card + 1 ≤ n.card := by
      simpa using Fintype.card_le_of_injective (fun i ↦ (⟨f i, hf_mem i⟩ : n))
        fun i j h ↦ hf_inj (congrArg Subtype.val h)
    omega
  have hle : Order.succ #P ≤ #X :=
    ((hsat lam).finite_or_le_mk_of_definable₁ hX_def).resolve_left hX_inf
  have hX_le_P : #X ≤ #P :=
    Cardinal.mk_le_of_injective (f := fun x : X ↦ (⟨x.1.1, by
      have h2 := (Blam.subtype.map_rel r ![x.1]).mpr x.2
      rwa [show Blam.subtype ∘ ![x.1] = ![x.1.1] by ext i; fin_cases i; rfl] at h2⟩ : P))
      fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P ↦ (z : M)) h))
  exact not_lt_of_ge (hle.trans hX_le_P) (Order.lt_succ #P)

/-- Relativization of an `L₀`-formula along `ι : L₀ →ᴸ L` to a unary predicate `r` of `L`. -/
private def relativizeToPred {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1) :
    ∀ {α : Type*} {n : ℕ}, L₀.BoundedFormula α n → L.BoundedFormula α n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => ι.onTerm t₁ =' ι.onTerm t₂
  | _, _, .rel s ts => Relations.boundedFormula (ι.onRelation s) (fun i ↦ ι.onTerm (ts i))
  | _, _, .imp φ₁ φ₂ => relativizeToPred ι r φ₁ ⟹ relativizeToPred ι r φ₂
  | _, n, .all φ =>
      ∀' (Relations.boundedFormula₁ r &(Fin.last n) ⟹ relativizeToPred ι r φ)

private lemma realize_onTerm_relativize {L₀ L : Language} (ι : L₀ →ᴸ L)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    {γ : Type*} (v : γ → P) :
    ∀ t : L₀.Term γ, Term.realize (fun a ↦ (v a : M)) (ι.onTerm t) = ((Term.realize v t : P) : M)
  | .var _ => rfl
  | .func f ts => by
    simp only [LHom.onTerm, Term.realize_func]
    rw [show (fun i ↦ Term.realize (fun a ↦ (v a : M)) (ι.onTerm (ts i))) =
      (fun i ↦ ((Term.realize v (ts i) : P) : M)) from
        funext fun i ↦ realize_onTerm_relativize ι P hFun v (ts i)]
    exact hFun f _

private lemma realize_relativizeToPred {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs) :
    ∀ {α : Type*} {n : ℕ} (φ : L₀.BoundedFormula α n) (v : α → P) (xs : Fin n → P),
      (relativizeToPred ι r φ).Realize (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) ↔
        φ.Realize v xs
  | _, _, .falsum, _, _ => by simp [relativizeToPred, BoundedFormula.Realize]
  | _, _, .equal t₁ t₂, v, xs => by
    simp only [relativizeToPred, BoundedFormula.realize_bdEqual]
    have hcomp : Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) =
        fun z ↦ ((Sum.elim v xs z : P) : M) := by ext z; cases z <;> rfl
    rw [hcomp, realize_onTerm_relativize ι P hFun _ t₁, realize_onTerm_relativize ι P hFun _ t₂]
    exact Subtype.val_injective.eq_iff
  | _, _, .rel s ts, v, xs => by
    simp only [relativizeToPred, BoundedFormula.realize_rel]
    have hcomp : Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) =
        fun z ↦ ((Sum.elim v xs z : P) : M) := by ext z; cases z <;> rfl
    simp_rw [hcomp, realize_onTerm_relativize ι P hFun]
    exact hRel₀ s _
  | _, _, .imp φ₁ φ₂, v, xs => by
    simp only [relativizeToPred, BoundedFormula.realize_imp]
    exact imp_congr (realize_relativizeToPred ι r P hRel hFun hRel₀ φ₁ v xs)
      (realize_relativizeToPred ι r P hRel hFun hRel₀ φ₂ v xs)
  | _, n, .all φ, v, xs => by
    simp only [relativizeToPred, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₁, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last]
    constructor
    · intro h a
      have hstep := h a.1 ((hRel a.1).mpr a.2)
      let xs' : Fin (n + 1) → P := Fin.snoc xs a
      have hsnoc : Fin.snoc (fun i ↦ (xs i : M)) (a : M) = fun i ↦ (xs' i : M) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs']
      rw [hsnoc] at hstep
      exact (realize_relativizeToPred ι r P hRel hFun hRel₀ φ v xs').mp hstep
    · intro h b hb
      let bP : P := ⟨b, (hRel b).mp hb⟩
      let xs' : Fin (n + 1) → P := Fin.snoc xs bP
      have hsnoc : Fin.snoc (fun i ↦ (xs i : M)) b = fun i ↦ (xs' i : M) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs', bP]
      rw [hsnoc]
      exact (realize_relativizeToPred ι r P hRel hFun hRel₀ φ v xs').mpr (h bP)

private lemma realize_relativizeToPred_sentence {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    (σ : L₀.Sentence) : M ⊨ relativizeToPred ι r σ ↔ P ⊨ σ := by
  have h := realize_relativizeToPred ι r P hRel hFun hRel₀ σ Empty.elim Fin.elim0
  refine (iff_of_eq ?_).trans (h.trans (iff_of_eq ?_))
  · dsimp only [Sentence.Realize, Formula.Realize]; congr <;> exact Subsingleton.elim _ _
  · dsimp only [Sentence.Realize, Formula.Realize]; congr; exact Subsingleton.elim _ _

/-- Any field `R` of the same characteristic as an uncountable algebraically closed field `A` with
`#R ≤ #A` embeds into `A`. -/
private lemma nonempty_ringHom_of_card_le_isAlgClosed
    {R A : Type u} [_root_.Field R] [_root_.Field A] [IsAlgClosed A]
    (p : ℕ) [CharP R p] [CharP A p] (hA_unc : ℵ₀ < #A) (hRA : #R ≤ #A) :
    Nonempty (R →+* A) := by
  let P := MvPolynomial A R
  let F := FractionRing P
  let Ω := AlgebraicClosure F
  have hP_card : #P = #A := by
    rw [MvPolynomial.cardinalMk_eq_max, sup_eq_right.mpr hRA, sup_eq_left.mpr hA_unc.le]
  have hF_card : #F = #A := le_antisymm (by
    have hsurj : Function.Surjective (fun pq : P × P ↦
        algebraMap P F pq.1 / algebraMap P F pq.2) := fun z ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P) z
      exact ⟨(a, b.1), by dsimp only; rw [IsFractionRing.mk'_eq_div]⟩
    calc #F ≤ #(P × P) := Cardinal.mk_le_of_surjective hsurj
      _ = #P * #P := by simp [Cardinal.mk_prod]
      _ = #A := by rw [hP_card, Cardinal.mul_eq_self hA_unc.le])
    (hP_card ▸ Cardinal.mk_le_of_injective (IsFractionRing.injective P F))
  have hΩ_card : #Ω = #A := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max F Ω).trans (by rw [hF_card, max_eq_left hA_unc.le]))
    (hF_card ▸ Cardinal.mk_le_of_injective (algebraMap F Ω).injective)
  have _ : CharP P p := ⟨fun n ↦ by
    rw [← map_natCast (MvPolynomial.C : R →+* P),
      map_eq_zero_iff (MvPolynomial.C : R →+* P) (MvPolynomial.C_injective A R),
      CharP.cast_eq_zero_iff R p]⟩
  have _ : CharP F p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap P F), map_eq_zero_iff _ (IsFractionRing.injective P F),
      CharP.cast_eq_zero_iff P p]⟩
  have _ : CharP Ω p := charP_of_ringHom (algebraMap F Ω) p
  obtain ⟨eΩ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_char_eq p (hΩ_card ▸ hA_unc)
    (Cardinal.eq.mp hΩ_card)
  exact ⟨eΩ.toRingHom.comp ((algebraMap F Ω).comp ((algebraMap P F).comp MvPolynomial.C))⟩

private lemma ringFunMap_subfield {K : Type u} [_root_.Field K] (A : Subfield K)
    {S : Language.valuedRing.Structure K}
    (hExp : @LHom.IsExpansionOn _ _ Language.valuedRing.ringLHom K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure S)
    {m : ℕ} (f : Language.ring.Functions m) (xs : Fin m → (A : Set K)) :
    @Structure.funMap _ K S m (Language.valuedRing.ringLHom.onFunction f) (fun i ↦ (xs i : K)) =
      (@Structure.funMap _ (A : Set K)
        (FirstOrder.Ring.compatibleRingOfRing A).toStructure m f xs : K) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ : Language.valuedRing.Structure K := S
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := hExp
  rw [LHom.map_onFunction]
  cases f <;> simp [FirstOrder.Ring.CompatibleRing.funMap_add,
    FirstOrder.Ring.CompatibleRing.funMap_mul, FirstOrder.Ring.CompatibleRing.funMap_neg,
    FirstOrder.Ring.CompatibleRing.funMap_zero, FirstOrder.Ring.CompatibleRing.funMap_one]

/-- Any field containing a separably closed subfield is elementarily equivalent to a field `K'`
containing an uncountable algebraically closed subfield `A*` of the same cardinality `#A* = #K'`. -/
private lemma exists_special_isAlgClosed_subfield
    {k : Type u} [_root_.Field k] (S : Subfield k) [IsSepClosed S] :
    ∃ (K' : Type u) (_ : _root_.Field K') (A_star : Subfield K'),
      RingElemEquiv k K' ∧ IsAlgClosed A_star ∧ #A_star = #K' ∧ ℵ₀ < #K' := by
  classical
  obtain ⟨A_S, _⟩ := exists_isAlgClosed_subfield_of_isSepClosed (S := S)
  let A₀ : Subfield k := A_S.map S.subtype
  let eA : A_S ≃+* A₀ := RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨(x.1 : k), x.1, x.2, rfl⟩
       map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      A_S →+* A₀)
    ⟨fun x y h ↦ Subtype.ext (S.subtype_injective (congrArg (fun z : A₀ ↦ (z : k)) h)),
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have _ : IsAlgClosed A₀ := IsAlgClosed.of_ringEquiv A_S A₀ eA
  have _ : Infinite A₀ := inferInstance
  have _ : Infinite k := Infinite.of_injective A₀.subtype A₀.subtype_injective
  let Sk : Language.valuedRing.Structure k :=
    { funMap := fun {_} f ↦ match f with
        | Sum.inl g => (FirstOrder.Ring.compatibleRingOfRing k).funMap g
        | Sum.inr g => Empty.elim g
      RelMap := fun {n} r ↦ match n, r with
        | 1, Sum.inr _ => fun x ↦ x 0 ∈ A₀
        | 0, Sum.inl e | 0, Sum.inr e | 1, Sum.inl e | _ + 2, Sum.inl e | _ + 2, Sum.inr e =>
            Empty.elim e }
  have hSk_rel : ∀ x : k, Sk.RelMap Language.valuedRing.valRel ![x] ↔ x ∈ A₀ := fun _ ↦ Iff.rfl
  have hExpk : @LHom.IsExpansionOn _ _ Language.valuedRing.ringLHom k
      (FirstOrder.Ring.compatibleRingOfRing k).toStructure Sk := by
    let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure; let _ := Sk
    exact ⟨fun _ _ ↦ rfl, fun r _ ↦ Empty.elim r⟩
  have hcard_L : Cardinal.lift.{u} Language.valuedRing.card ≤
      Cardinal.lift.{0} (Cardinal.aleph0.{u}) := by
    rw [Cardinal.lift_id'.{0, u}]; refine Cardinal.lift_le.{u}.mpr ?_
    rw [Language.card, Language.Symbols, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_nat, Cardinal.add_le_aleph0]
    refine ⟨(Cardinal.mk_le_of_injective (f := fun p : Σ n, Language.valuedRing.Functions n ↦
        match p.1, p.2 with
        | 2, Sum.inl .add => (0 : ℕ) | 2, Sum.inl .mul => 1 | 1, Sum.inl .neg => 2
        | 0, Sum.inl .zero => 3 | 0, Sum.inl .one => 4 | _, Sum.inr e => Empty.elim e) (by
          rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
          rcases f₁ with g₁ | e₁
          · rcases f₂ with g₂ | e₂
            · cases g₁ <;> cases g₂ <;> first | rfl | cases h
            · exact Empty.elim e₂
          · exact Empty.elim e₁)).trans (by rw [Cardinal.mk_nat]),
      (Cardinal.mk_le_of_injective (f := fun p : Σ n, Language.valuedRing.Relations n ↦
        match p.1, p.2 with
        | 1, Sum.inr () => () | 0, Sum.inl e | 0, Sum.inr e | 1, Sum.inl e
        | _ + 2, Sum.inl e | _ + 2, Sum.inr e => Empty.elim e) (by
          rintro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ _
          rcases r₁ with e₁ | u₁; · exact Empty.elim e₁
          rcases r₂ with e₂ | u₂; · exact Empty.elim e₂
          match n₁, u₁, n₂, u₂ with | 1, (), 1, () => rfl)).trans
        (Cardinal.lt_aleph0_of_finite Unit).le⟩
  let _ : Language.valuedRing.Structure k := Sk
  obtain ⟨K', SK', emb, hspec, hcardK'⟩ :=
    Language.valuedRing.exists_elementaryEmbedding_isSpecial_of_card_le k Cardinal.aleph0.{u}
      hcard_L
  let _ : Language.ring.Structure K' := Language.valuedRing.ringLHom.reduct K'
  have hK'_field : K' ⊨ Theory.field := ⟨fun σ hσ ↦ by
    have hkσ : k ⊨ Language.valuedRing.ringLHom.onSentence σ := by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      exact (Language.valuedRing.ringLHom.realize_onSentence k σ).mpr
        ((inferInstance : k ⊨ Theory.field).realize_of_mem σ hσ)
    exact (Language.valuedRing.ringLHom.realize_onSentence K' σ).mp
      ((emb.map_sentence _).mp hkσ)⟩
  let _ : _root_.Field K' := FirstOrder.Field.fieldOfModelField K'
  have hring_compat : (FirstOrder.Ring.compatibleRingOfRing K').toStructure =
      Language.valuedRing.ringLHom.reduct K' := by
    let _ : FirstOrder.Ring.CompatibleRing K' := FirstOrder.Field.compatibleRingOfModelField K'
    refine FirstOrder.Language.Structure.ext (funext fun n ↦ funext fun f ↦ funext fun x ↦ ?_)
      (funext fun n ↦ funext fun r ↦ Empty.elim r)
    cases f with
    | add => exact (FirstOrder.Ring.CompatibleRing.funMap_add x).symm
    | mul => exact (FirstOrder.Ring.CompatibleRing.funMap_mul x).symm
    | neg => exact (FirstOrder.Ring.CompatibleRing.funMap_neg x).symm
    | zero => exact (FirstOrder.Ring.CompatibleRing.funMap_zero x).symm
    | one => exact (FirstOrder.Ring.CompatibleRing.funMap_one x).symm
  have hExpK'_compat : @LHom.IsExpansionOn _ _ Language.valuedRing.ringLHom K'
      (FirstOrder.Ring.compatibleRingOfRing K').toStructure SK' :=
    hring_compat ▸ LHom.isExpansionOn_reduct _ K'
  have hElem_kK' : RingElemEquiv k K' := by
    rw [ringElemEquiv_iff]; intro σ
    let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
    have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
    let _ := (FirstOrder.Ring.compatibleRingOfRing K').toStructure
    have _ : Language.valuedRing.ringLHom.IsExpansionOn K' := hExpK'_compat
    exact (Language.valuedRing.ringLHom.realize_onSentence k σ).symm.trans
      ((emb.map_sentence _).trans (Language.valuedRing.ringLHom.realize_onSentence K' σ))
  let predAt : ∀ {n : ℕ}, Language.ring.Term (Empty ⊕ Fin n) →
      Language.valuedRing.BoundedFormula Empty n := fun t ↦
    Relations.boundedFormula₁ Language.valuedRing.valRel (Language.valuedRing.ringLHom.onTerm t)
  let _ := (FirstOrder.Ring.compatibleRingOfRing K').toStructure
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K' := hExpK'_compat
  have hzeroA : SK'.RelMap Language.valuedRing.valRel ![0] := by
    have h := (emb.map_sentence (predAt (0 : Language.ring.Term (Empty ⊕ Fin 0)))).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simp [predAt, hSk_rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm])
    simpa [predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
      LHom.realize_onTerm] using h
  have honeA : SK'.RelMap Language.valuedRing.valRel ![1] := by
    have h := (emb.map_sentence (predAt (1 : Language.ring.Term (Empty ⊕ Fin 0)))).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simp [predAt, hSk_rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm])
    simpa [predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
      LHom.realize_onTerm] using h
  have haddA : ∀ x y : K', SK'.RelMap Language.valuedRing.valRel ![x] →
      SK'.RelMap Language.valuedRing.valRel ![y] →
      SK'.RelMap Language.valuedRing.valRel ![x + y] := by
    let σ : Language.valuedRing.Sentence :=
      ∀' ∀' ((predAt (&0 : Language.ring.Term (Empty ⊕ Fin 2)) ⊓
        predAt (&1 : Language.ring.Term (Empty ⊕ Fin 2))) ⟹
        predAt ((&0 + &1 : Language.ring.Term (Empty ⊕ Fin 2))))
    have h := (emb.map_sentence σ).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simpa [σ, predAt, hSk_rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm, Fin.snoc] using fun x y ↦ A₀.add_mem)
    intro x y hx hy
    exact (by simpa [σ, predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
      LHom.realize_onTerm, Fin.snoc] using h :
      ∀ a b : K', SK'.RelMap Language.valuedRing.valRel ![a] →
        SK'.RelMap Language.valuedRing.valRel ![b] →
        SK'.RelMap Language.valuedRing.valRel ![a + b]) x y hx hy
  have hmulA : ∀ x y : K', SK'.RelMap Language.valuedRing.valRel ![x] →
      SK'.RelMap Language.valuedRing.valRel ![y] →
      SK'.RelMap Language.valuedRing.valRel ![x * y] := by
    let σ : Language.valuedRing.Sentence :=
      ∀' ∀' ((predAt (&0 : Language.ring.Term (Empty ⊕ Fin 2)) ⊓
        predAt (&1 : Language.ring.Term (Empty ⊕ Fin 2))) ⟹
        predAt ((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2))))
    have h := (emb.map_sentence σ).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simpa [σ, predAt, hSk_rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm, Fin.snoc] using fun x y ↦ A₀.mul_mem)
    intro x y hx hy
    exact (by simpa [σ, predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
      LHom.realize_onTerm, Fin.snoc] using h :
      ∀ a b : K', SK'.RelMap Language.valuedRing.valRel ![a] →
        SK'.RelMap Language.valuedRing.valRel ![b] →
        SK'.RelMap Language.valuedRing.valRel ![a * b]) x y hx hy
  have hnegA : ∀ x : K', SK'.RelMap Language.valuedRing.valRel ![x] →
      SK'.RelMap Language.valuedRing.valRel ![-x] := by
    let σ : Language.valuedRing.Sentence :=
      ∀' (predAt (&0 : Language.ring.Term (Empty ⊕ Fin 1)) ⟹
        predAt ((-&0 : Language.ring.Term (Empty ⊕ Fin 1))))
    have h := (emb.map_sentence σ).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simp [σ, predAt, hSk_rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm, Fin.snoc])
    intro x hx
    exact (by simpa [σ, predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁,
      LHom.realize_onTerm, Fin.snoc] using h :
      ∀ a : K', SK'.RelMap Language.valuedRing.valRel ![a] →
        SK'.RelMap Language.valuedRing.valRel ![-a]) x hx
  have hinvA : ∀ x : K', SK'.RelMap Language.valuedRing.valRel ![x] →
      SK'.RelMap Language.valuedRing.valRel ![x⁻¹] := by
    let σ : Language.valuedRing.Sentence :=
      ∀' ((predAt (&0 : Language.ring.Term (Empty ⊕ Fin 1)) ⊓
        ∼(Language.valuedRing.ringLHom.onTerm (&0 : Language.ring.Term (Empty ⊕ Fin 1)) ='
          Language.valuedRing.ringLHom.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 1)))) ⟹
        ∃' (predAt (&1 : Language.ring.Term (Empty ⊕ Fin 2)) ⊓
          (Language.valuedRing.ringLHom.onTerm ((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2))) ='
            Language.valuedRing.ringLHom.onTerm (1 : Language.ring.Term (Empty ⊕ Fin 2)))))
    have hK'σ : K' ⊨ σ := (emb.map_sentence σ).mp (by
      let _ := (FirstOrder.Ring.compatibleRingOfRing k).toStructure
      have _ : Language.valuedRing.ringLHom.IsExpansionOn k := hExpk
      simp only [σ, predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_rel₁,
        LHom.realize_onTerm, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_zero,
        FirstOrder.Ring.realize_one]
      rintro x ⟨hx, hx0⟩
      exact ⟨x⁻¹, by simpa [hSk_rel, Fin.snoc] using A₀.inv_mem (by simpa [hSk_rel,
        Fin.snoc] using hx),
        by simpa [Fin.snoc] using mul_inv_cancel₀ (by simpa [Fin.snoc] using hx0)⟩)
    simp only [σ, predAt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex,
      BoundedFormula.realize_rel₁] at hK'σ
    intro x hx; by_cases hx0 : x = 0
    · simpa [hx0] using hzeroA
    · obtain ⟨y, hy, hxy⟩ := hK'σ x ⟨by simpa [LHom.realize_onTerm, Fin.snoc] using hx,
        by simpa [LHom.realize_onTerm, Fin.snoc] using hx0⟩
      rw [← eq_inv_of_mul_eq_one_right (by simpa [LHom.realize_onTerm, Fin.snoc] using hxy)]
      simpa [LHom.realize_onTerm, Fin.snoc] using hy
  let A_star : Subfield K' :=
    { carrier := {x : K' | SK'.RelMap Language.valuedRing.valRel ![x]}
      zero_mem' := hzeroA
      one_mem' := honeA
      add_mem' := fun {x y} hx hy ↦ haddA x y hx hy
      mul_mem' := fun {x y} hx hy ↦ hmulA x y hx hy
      neg_mem' := fun {x} hx ↦ hnegA x hx
      inv_mem' := fun {x} hx ↦ hinvA x hx }
  have hElem_A : RingElemEquiv A₀ A_star := by
    rw [ringElemEquiv_iff]; intro σ
    let _ := (FirstOrder.Ring.compatibleRingOfRing A₀).toStructure
    let _ := (FirstOrder.Ring.compatibleRingOfRing A_star).toStructure
    have h1 := realize_relativizeToPred_sentence Language.valuedRing.ringLHom
      Language.valuedRing.valRel (A₀ : Set k) hSk_rel (ringFunMap_subfield A₀ hExpk)
      (fun r _ ↦ Empty.elim r) σ
    have h2 := realize_relativizeToPred_sentence Language.valuedRing.ringLHom
      Language.valuedRing.valRel (A_star : Set K') (fun _ ↦ Iff.rfl)
      (ringFunMap_subfield A_star hExpK'_compat) (fun r _ ↦ Empty.elim r) σ
    exact h1.symm.trans ((emb.map_sentence _).trans h2)
  have hA_alg : IsAlgClosed A_star := (hElem_A.isAlgClosed_iff).mp inferInstance
  have _ : Infinite A_star := inferInstance
  have hA_inf : (A_star : Set K').Infinite := Set.infinite_coe_iff.mp inferInstance
  exact ⟨K', inferInstance, A_star, hElem_kK', hA_alg,
    card_pred_eq_of_isSpecial hspec Language.valuedRing.valRel hA_inf, hcardK'⟩

/-- Given a separably closed subfield `S ≤ k`, construct an uncountable field `K' ≡ k` containing
an algebraically closed subfield `A*` of the same cardinality together with a subfield `E ≤ K'`
and a nontrivial henselian valuation subring `A` of `E` with residue field `≃+* K'`. -/
private lemma exists_special_zLarge_data
    {k : Type u} [_root_.Field k] (S : Subfield k) [IsSepClosed S] :
    ∃ (K' : Type u) (_ : _root_.Field K') (A_star E : Subfield K') (A : ValuationSubring E),
      RingElemEquiv k K' ∧ IsAlgClosed A_star ∧ #A_star = #K' ∧ ℵ₀ < #K' ∧
      A ≠ ⊤ ∧ HenselianLocalRing A ∧ Nonempty (IsLocalRing.ResidueField A ≃+* K') := by
  classical
  obtain ⟨K', _, A_star, hElem_kK', hA_alg, hcard_A, hcardK'⟩ :=
    exists_special_isAlgClosed_subfield S
  let H := HahnSeries ℤ K'
  let evPoly : K'[X] →+* H :=
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K'))
  let T₀ : Subfield H :=
    { carrier := {x : H | ∃ p q : K'[X], x = evPoly p / evPoly q}
      zero_mem' := ⟨0, 1, by simp⟩, one_mem' := ⟨1, 1, by simp⟩
      add_mem' := fun {x y} ⟨p₁, q₁, hx⟩ ⟨p₂, q₂, hy⟩ ↦ by
        by_cases hq₁ : evPoly q₁ = 0
        · exact ⟨p₂, q₂, by simp [hx, hy, hq₁]⟩
        · by_cases hq₂ : evPoly q₂ = 0
          · exact ⟨p₁, q₁, by simp [hx, hy, hq₂]⟩
          · exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by
              rw [hx, hy, map_add, map_mul, map_mul, map_mul]; field_simp⟩
      mul_mem' := fun {x y} ⟨p₁, q₁, hx⟩ ⟨p₂, q₂, hy⟩ ↦
        ⟨p₁ * p₂, q₁ * q₂, by rw [hx, hy, map_mul, map_mul]; ring⟩
      neg_mem' := fun {x} ⟨p, q, hx⟩ ↦ ⟨-p, q, by rw [hx, map_neg]; ring⟩
      inv_mem' := fun {x} ⟨p, q, hx⟩ ↦ ⟨q, p, by rw [hx, inv_div]⟩ }
  let E₀ : Subfield H :=
    { (integralClosure T₀ H).toSubring with inv_mem' := fun {x} hx ↦ hx.inv }
  let _ : Algebra T₀ E₀ :=
    RingHom.toAlgebra (Subfield.inclusion fun _ hy ↦ isIntegral_algebraMap (x := (⟨_, hy⟩ : T₀)))
  have _ : IsScalarTower T₀ E₀ H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral T₀ E₀ := ⟨fun a ↦ by
    obtain ⟨q, hq_mon, hq_root⟩ := a.2
    exact ⟨q, hq_mon, E₀.subtype_injective (by rw [map_zero, Polynomial.hom_eval₂]; exact hq_root)⟩⟩
  let O_H : ValuationSubring H := (HahnSeries.valuation ℤ K').valuationSubring
  let O₀ : ValuationSubring E₀ := O_H.comap E₀.subtype
  have _ : HenselianLocalRing O₀ :=
    ValuationSubring.henselianLocalRing_comap_of_relAlgClosed O_H E₀ fun x hx ↦
      isIntegral_trans x hx
  have hO₀_ne : O₀ ≠ ⊤ := fun htop ↦ by
    have ht_T₀ : HahnSeries.single (-1 : ℤ) (1 : K') ∈ T₀ := ⟨1, Polynomial.X, by
      show _ = evPoly 1 / evPoly Polynomial.X
      rw [map_one evPoly, one_div, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact eq_inv_of_mul_eq_one_left (by rw [HahnSeries.single_mul_single]; simp)⟩
    have hmem : (⟨_, isIntegral_algebraMap (x := (⟨_, ht_T₀⟩ : T₀))⟩ : E₀) ∈ O₀ :=
      htop ▸ ValuationSubring.mem_top _
    have hge : (0 : ℤ) ≤ -1 :=
      (HahnSeries.single_mem_nonnegSubring_iff (one_ne_zero : (1 : K') ≠ 0)).mp
        ((HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K').symm ⟨_, hmem⟩).2
    omega
  let ιO₀ : O₀ →+* O_H := ValuationSubring.comapRingHom O_H E₀.subtype
  have _ : IsLocalHom ιO₀ := ValuationSubring.isLocalHom_comapRingHom O_H E₀.subtype
  let eResH : IsLocalRing.ResidueField O_H ≃+* K' :=
    (IsLocalRing.ResidueField.mapEquiv
      (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K').symm).trans
      (HahnSeries.residueFieldNonnegSubringEquivField ℤ K')
  let resO₀ : IsLocalRing.ResidueField O₀ →+* K' :=
    eResH.toRingHom.comp (IsLocalRing.ResidueField.map ιO₀)
  have hresO₀_surj : Function.Surjective resO₀ := fun c ↦ by
    have hc_T₀ : HahnSeries.C c ∈ T₀ := ⟨Polynomial.C c, 1, by
      show _ = evPoly (Polynomial.C c) / evPoly 1
      rw [map_one evPoly, div_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]⟩
    have hc_E₀ : HahnSeries.C c ∈ E₀ := isIntegral_algebraMap (x := (⟨_, hc_T₀⟩ : T₀))
    have hc_O₀ : (⟨HahnSeries.C c, hc_E₀⟩ : E₀) ∈ O₀ :=
      (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K'
        ⟨HahnSeries.C c, HahnSeries.C_mem_nonnegSubring c⟩).2
    refine ⟨IsLocalRing.residue O₀ ⟨⟨HahnSeries.C c, hc_E₀⟩, hc_O₀⟩, ?_⟩
    dsimp only [resO₀, eResH]
    rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.trans_apply, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue]
    have hsymm : (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K').symm
        (ιO₀ ⟨⟨HahnSeries.C c, hc_E₀⟩, hc_O₀⟩) =
        ⟨HahnSeries.C c, HahnSeries.C_mem_nonnegSubring c⟩ :=
      (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K').injective
        (by rw [RingEquiv.apply_symm_apply]; rfl)
    change (HahnSeries.residueFieldNonnegSubringEquivField ℤ K')
      (IsLocalRing.residue _
        ((HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K').symm
          (ιO₀ ⟨⟨HahnSeries.C c, hc_E₀⟩, hc_O₀⟩))) = c
    rw [hsymm, HahnSeries.residueFieldNonnegSubringEquivField_residue]; simp
  let eResO₀ : IsLocalRing.ResidueField O₀ ≃+* K' :=
    RingEquiv.ofBijective resO₀ ⟨resO₀.injective, hresO₀_surj⟩
  have hcard_T₀ : #T₀ ≤ #K' := by
    have hsurj : Function.Surjective (fun pq : K'[X] × K'[X] ↦
        (⟨evPoly pq.1 / evPoly pq.2, pq.1, pq.2, rfl⟩ : T₀)) :=
      fun ⟨_, p, q, h⟩ ↦ ⟨(p, q), Subtype.ext h.symm⟩
    calc #T₀ ≤ #(K'[X] × K'[X]) := Cardinal.mk_le_of_surjective hsurj
      _ = #(K'[X]) * #(K'[X]) := by simp [Cardinal.mk_prod]
      _ ≤ max #K' ℵ₀ * max #K' ℵ₀ :=
        mul_le_mul' Polynomial.cardinalMk_le_max Polynomial.cardinalMk_le_max
      _ = #K' := by rw [max_eq_left hcardK'.le, Cardinal.mul_eq_self hcardK'.le]
  have hcard_E₀ : #E₀ ≤ #A_star := by
    have _ : Algebra.IsAlgebraic T₀ E₀ := ⟨fun a ↦ (Algebra.IsIntegral.isIntegral a).isAlgebraic⟩
    calc #E₀ ≤ max #T₀ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max T₀ E₀
      _ ≤ max #K' ℵ₀ := max_le_max_right _ hcard_T₀
      _ = #A_star := (max_eq_left hcardK'.le).trans hcard_A.symm
  let p := ringChar K'
  have _ : CharP K' p := ringChar.charP K'
  have _ : CharP A_star p := charP_of_ringHom_target A_star.subtype p
  have _ : CharP H p := charP_of_ringHom (HahnSeries.C : K' →+* H) p
  have _ : CharP E₀ p := charP_of_ringHom_target E₀.subtype p
  obtain ⟨embE₀⟩ := nonempty_ringHom_of_card_le_isAlgClosed p (hcard_A ▸ hcardK') hcard_E₀
  let ιE : E₀ →+* K' := A_star.subtype.comp embE₀
  let E : Subfield K' := ιE.fieldRange
  let eE : E₀ ≃+* E := RingEquiv.ofBijective ιE.rangeRestrictField
    ⟨fun x y h ↦ ιE.injective (congrArg (fun z : E ↦ (z : K')) h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let A : ValuationSubring E := O₀.comap eE.symm.toRingHom
  let hO₀A : O₀ ≃+* A :=
    { toFun := fun x ↦ ⟨eE x.1, by simp [A]⟩, invFun := fun y ↦ ⟨eE.symm y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (eE.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eE.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eE x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eE x.1 y.1) }
  have hA_ne : A ≠ ⊤ := fun htop ↦ hO₀_ne (by
    ext x; simp only [ValuationSubring.mem_top, iff_true]
    have h : eE x ∈ A := htop ▸ ValuationSubring.mem_top _
    change eE.symm (eE x) ∈ O₀ at h; rwa [eE.symm_apply_apply] at h)
  exact ⟨K', inferInstance, A_star, E, A, hElem_kK', hA_alg, hcard_A, hcardK', hA_ne,
    henselianLocalRing_of_ringEquiv hO₀A,
    ⟨(IsLocalRing.ResidueField.mapEquiv hO₀A.symm).trans eResO₀⟩⟩

/-- Every field containing a separably closed subfield is $\mathbb{Z}$-large. -/
theorem isZLarge_of_separablyClosed_subfield
    {k : Type u} [_root_.Field k] (S : Subfield k) [IsSepClosed S] :
    PaperLib.Field.IsZLarge k := by
  obtain ⟨K', _, _, E, A, hElem, _, _, _, hA_ne, hA_h, hRes⟩ := exists_special_zLarge_data S
  exact ⟨K', inferInstance, E, A, hElem, hA_ne, hA_h, hRes⟩

/-- Every field containing a separably closed subfield has an embedded residue field. -/
theorem hasEmbeddedResidue_of_separablyClosed_subfield
    {k : Type u} [_root_.Field k] (S : Subfield k) [IsSepClosed S] :
    PaperLib.Field.HasEmbeddedResidue k := by
  classical
  obtain ⟨K', _, A_star, E, A, hElem, hA_alg, hcard_A, hcardK', hA_ne, _, ⟨eResA⟩⟩ :=
    exists_special_zLarge_data S
  obtain ⟨V, hVA⟩ := A.exists_comap_eq (L := K')
  subst hVA
  have hV_ne : V ≠ ⊤ := fun htop ↦ hA_ne (by rw [htop]; rfl)
  let p := ringChar K'
  have _ : CharP K' p := ringChar.charP K'
  have _ : CharP A_star p := charP_of_ringHom_target A_star.subtype p
  have _ : CharP (IsLocalRing.ResidueField (V.comap E.subtype)) p :=
    charP_of_ringHom eResA.symm.toRingHom p
  have _ : IsLocalHom (ValuationSubring.comapRingHom V E.subtype) :=
    ValuationSubring.isLocalHom_comapRingHom V E.subtype
  have _ : CharP (IsLocalRing.ResidueField V) p :=
    charP_of_ringHom (IsLocalRing.ResidueField.map (ValuationSubring.comapRingHom V E.subtype)) p
  have hRes_le : #(IsLocalRing.ResidueField V) ≤ #A_star :=
    ((Cardinal.mk_le_of_surjective IsLocalRing.residue_surjective).trans
      (Cardinal.mk_le_of_injective Subtype.val_injective)).trans hcard_A.symm.le
  obtain ⟨emb⟩ := nonempty_ringHom_of_card_le_isAlgClosed p (hcard_A ▸ hcardK') hRes_le
  exact ⟨K', inferInstance, V, hElem, hV_ne, ⟨A_star.subtype.comp emb⟩⟩

end PaperLib.Field
