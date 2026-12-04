module

public import PaperLib.ModelTheory.Algebra.ValuedField

import PaperLib.ModelTheory.MultiSorted.RobinsonConsistency
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
import Mathlib.Algebra.Field.ULift
import Mathlib.ModelTheory.Satisfiability
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Parametric Beth Definability for Valued Fields

This module proves the **Parametric Beth Definability Theorem for Valued Fields** (W. Hodges,
*Model Theory*, Theorem 6.6.4, generalized to $n$ parameter constants in the language of valued
rings) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a theory $T$ in the language $\mathcal{L}_{\mathrm{val}}(c_0, \dots, c_{n-1})$ of valued
rings expanded by $n$ constant symbols extending the lifted theory of valued fields, if any two
valuation subrings $u_1, u_2$ on the same field $F$ (with the same constant interpretations
$c : \mathrm{Fin}\,n \to F$) modeling $T$ are equal, then there exists a single
$\mathcal{L}_{\mathrm{ring}}$-formula $\varphi(x, y_0, \dots, y_{n-1})$ defining $u$ uniformly
from the constants $c$ across all models $(F, u, c) \models T$ in every universe.

The proof bridges single-sorted compactness (`FirstOrder.Language.Theory.models_iff_finset_models`),
universe transfer via `ULift.ringEquiv` and syntactic entailment
(`FirstOrder.Language.Theory.ModelsBoundedFormula.realize_formula`), and the multi-sorted Craig
Interpolation Theorem (`FirstOrder.MSLanguage.Sublanguage.craig_interpolation`).

## Main definitions

* `PaperLib.FirstOrder.ValuedField.valWithConstLang`: the language
  $\mathcal{L}_{\mathrm{val}}(c_0, \dots, c_{n-1})$ of valued rings with `n` constant symbols.
* `PaperLib.FirstOrder.ValuedField.valWithConstStructure`: expansion of
  `FirstOrder.ValuedField.valStructure A` on a field `K` by constant interpretations
  `c : Fin n → K`.

## Main results

* `PaperLib.FirstOrder.ValuedField.valWithConstStructure_isExpansionOn`,
  `PaperLib.FirstOrder.ValuedField.realize_lhomWithConstants_onSentence`,
  `PaperLib.FirstOrder.ValuedField.realize_lhomWithConstants_onFormula`: realization of
  $\mathcal{L}_{\mathrm{val}}$-sentences and formulas in `valWithConstStructure A c` reduces to
  `FirstOrder.ValuedField.valStructure A`.
* `PaperLib.FirstOrder.ValuedField.valWithConstStructure_ring_isExpansionOn`,
  `PaperLib.FirstOrder.ValuedField.realize_ringLHom_withConstants_onSentence`,
  `PaperLib.FirstOrder.ValuedField.realize_ringLHom_withConstants_onFormula`: realization of
  $\mathcal{L}_{\mathrm{ring}}$-sentences and formulas in `valWithConstStructure A c` reduces to
  `FirstOrder.Ring.compatibleRingOfRing K`.
* `PaperLib.FirstOrder.ValuedField.valWithConstStructure_funMap_con`,
  `PaperLib.FirstOrder.ValuedField.realize_con_term`: interpretation of constant symbols
  `Language.valuedRing.con i` as `c i`.
* `PaperLib.FirstOrder.ValuedField.model_valuedField_withConstants`: every
  `valWithConstStructure A c` models the lifted theory of valued fields.
* `PaperLib.FirstOrder.ValuedField.exists_ringFormula_of_unique_model_withConstants`:
  explicit parametric $\mathcal{L}_{\mathrm{ring}}$-formula extraction from implicit uniqueness
  across universes.
* `PaperLib.FirstOrder.ValuedField.beth_definability_valuedField_withConstants`: equivalence
  between implicit uniqueness and uniform parametric $\mathcal{L}_{\mathrm{ring}}$-definability.

## References

* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications 42, Cambridge
  University Press, 1993, Theorem 6.6.4, doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* E. W. Beth, *On Padoa's Method in the Theory of Definition*, Indagationes Mathematicae 15,
  1953, pp. 330–339, doi:10.1016/s1385-7258(53)50042-3.
* W. Craig, *Three uses of the Herbrand–Gentzen theorem in relating model theory and proof
  theory*, Journal of Symbolic Logic 22(3), 1957, pp. 269–285, doi:10.2307/2963594.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139015417.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer,
  2005, doi:10.1007/3-540-30035-x.
-/

public section

universe u w

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Language and Structures of Valued Rings with Constants -/

/-- The first-order language of valued rings expanded by `n` constant symbols. -/
abbrev valWithConstLang (n : ℕ) : Language.{0, 0} :=
  Language.valuedRing.withConstants (Fin n)

/-- The `(Language.valuedRing.withConstants (Fin n))`-structure on a field `K` determined by a
valuation subring `A` and constant tuple `c : Fin n → K`, expanding
`FirstOrder.ValuedField.valStructure A`. -/
@[expose, instance_reducible]
def valWithConstStructure {K : Type u} [_root_.Field K] (A : ValuationSubring K) {n : ℕ}
    (c : Fin n → K) : (Language.valuedRing.withConstants (Fin n)).Structure K :=
  @Language.withConstantsStructure Language.valuedRing K
    (_root_.FirstOrder.ValuedField.valStructure A) (Fin n) (constantsOn.structure c)

/-- `valWithConstStructure A c` expands `FirstOrder.ValuedField.valStructure A` along
`Language.lhomWithConstants Language.valuedRing (Fin n)`. -/
theorem valWithConstStructure_isExpansionOn {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) :
    @LHom.IsExpansionOn _ _ (Language.valuedRing.lhomWithConstants (Fin n)) K
      (_root_.FirstOrder.ValuedField.valStructure A) (valWithConstStructure A c) :=
  @LHom.sumInl_isExpansionOn _ _ K
    (_root_.FirstOrder.ValuedField.valStructure A) (constantsOn.structure c)

/-- Realization of a lifted $\mathcal{L}_{\mathrm{val}}$-sentence in `valWithConstStructure A c`
reduces to `FirstOrder.ValuedField.valStructure A`. -/
@[simp]
theorem realize_lhomWithConstants_onSentence {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    (σ : Language.valuedRing.Sentence) :
    @Language.Sentence.Realize _ K (valWithConstStructure A c)
        ((Language.valuedRing.lhomWithConstants (Fin n)).onSentence σ) ↔
      @Language.Sentence.Realize _ K (_root_.FirstOrder.ValuedField.valStructure A) σ := by
  let _ : Language.valuedRing.Structure K := _root_.FirstOrder.ValuedField.valStructure A
  let _ : (Language.valuedRing.withConstants (Fin n)).Structure K := valWithConstStructure A c
  have _ : (Language.valuedRing.lhomWithConstants (Fin n)).IsExpansionOn K :=
    valWithConstStructure_isExpansionOn A c
  exact (Language.valuedRing.lhomWithConstants (Fin n)).realize_onSentence K σ

/-- Realization of a lifted $\mathcal{L}_{\mathrm{val}}$-formula in `valWithConstStructure A c`
reduces to `FirstOrder.ValuedField.valStructure A`. -/
@[simp]
theorem realize_lhomWithConstants_onFormula {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    {α : Type*} (φ : Language.valuedRing.Formula α) (v : α → K) :
    @Language.Formula.Realize _ K (valWithConstStructure A c) _
        ((Language.valuedRing.lhomWithConstants (Fin n)).onFormula φ) v ↔
      @Language.Formula.Realize _ K (_root_.FirstOrder.ValuedField.valStructure A) _ φ v := by
  let _ : Language.valuedRing.Structure K := _root_.FirstOrder.ValuedField.valStructure A
  let _ : (Language.valuedRing.withConstants (Fin n)).Structure K := valWithConstStructure A c
  have _ : (Language.valuedRing.lhomWithConstants (Fin n)).IsExpansionOn K :=
    valWithConstStructure_isExpansionOn A c
  exact (Language.valuedRing.lhomWithConstants (Fin n)).realize_onFormula φ

/-- `valWithConstStructure A c` expands `FirstOrder.Ring.compatibleRingOfRing K` along the
composite homomorphism `(lhomWithConstants Language.valuedRing (Fin n)).comp ringLHom`. -/
theorem valWithConstStructure_ring_isExpansionOn {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) :
    @LHom.IsExpansionOn _ _
      ((Language.valuedRing.lhomWithConstants (Fin n)).comp Language.valuedRing.ringLHom) K
      (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure (valWithConstStructure A c) := by
  let _ : Language.ring.Structure K := (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : (Language.valuedRing.withConstants (Fin n)).Structure K := valWithConstStructure A c
  exact { map_onFunction := fun _ _ ↦ rfl, map_onRelation := fun r _ ↦ Empty.elim r }

/-- Realization of a lifted $\mathcal{L}_{\mathrm{ring}}$-sentence in `valWithConstStructure A c`
reduces to `FirstOrder.Ring.compatibleRingOfRing K`. -/
@[simp]
theorem realize_ringLHom_withConstants_onSentence {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ K (valWithConstStructure A c)
        (((Language.valuedRing.lhomWithConstants (Fin n)).comp
          Language.valuedRing.ringLHom).onSentence σ) ↔
      @Language.Sentence.Realize _ K
        (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure σ := by
  let _ : Language.ring.Structure K := (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : (Language.valuedRing.withConstants (Fin n)).Structure K := valWithConstStructure A c
  have _ : ((Language.valuedRing.lhomWithConstants (Fin n)).comp
      Language.valuedRing.ringLHom).IsExpansionOn K :=
    valWithConstStructure_ring_isExpansionOn A c
  exact ((Language.valuedRing.lhomWithConstants (Fin n)).comp
    Language.valuedRing.ringLHom).realize_onSentence K σ

/-- Realization of a lifted $\mathcal{L}_{\mathrm{ring}}$-formula in `valWithConstStructure A c`
reduces to `FirstOrder.Ring.compatibleRingOfRing K`. -/
@[simp]
theorem realize_ringLHom_withConstants_onFormula {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    {α : Type*} (φ : Language.ring.Formula α) (v : α → K) :
    @Language.Formula.Realize _ K (valWithConstStructure A c) _
        (((Language.valuedRing.lhomWithConstants (Fin n)).comp
          Language.valuedRing.ringLHom).onFormula φ) v ↔
      @Language.Formula.Realize _ K
        (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ v := by
  let _ : Language.ring.Structure K := (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : (Language.valuedRing.withConstants (Fin n)).Structure K := valWithConstStructure A c
  have _ : ((Language.valuedRing.lhomWithConstants (Fin n)).comp
      Language.valuedRing.ringLHom).IsExpansionOn K :=
    valWithConstStructure_ring_isExpansionOn A c
  exact ((Language.valuedRing.lhomWithConstants (Fin n)).comp
    Language.valuedRing.ringLHom).realize_onFormula φ

/-- Evaluation of ring function symbols in `valWithConstStructure A c`. -/
@[simp]
theorem valWithConstStructure_funMap_inl_inl {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    {m : ℕ} (f : Language.ring.Functions m) (x : Fin m → K) :
    @Language.Structure.funMap _ _ (valWithConstStructure A c) m (Sum.inl (Sum.inl f)) x =
      @Language.Structure.funMap _ _
        (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure m f x :=
  rfl

/-- Evaluation of constant symbols `Language.valuedRing.con i` in `valWithConstStructure A c`. -/
@[simp]
theorem valWithConstStructure_funMap_con {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) (i : Fin n) (x : Fin 0 → K) :
    @Language.Structure.funMap _ _ (valWithConstStructure A c) 0
      (Language.valuedRing.con i) x = c i :=
  rfl

/-- Realization of the constant term `(Language.valuedRing.con i).term` in
`valWithConstStructure A c`. -/
theorem realize_con_term {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) {α : Type*} (v : α → K) (i : Fin n) :
    @Term.realize _ K (valWithConstStructure A c) _ v (Language.valuedRing.con i).term = c i :=
  rfl

/-- Evaluation of the lifted valuation predicate in `valWithConstStructure A c`. -/
@[simp]
theorem valWithConstStructure_relMap_valRel {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) (x : Fin 1 → K) :
    @Language.Structure.RelMap _ _ (valWithConstStructure A c) 1
      (Sum.inl Language.valuedRing.valRel) x ↔ x 0 ∈ A :=
  Iff.rfl

/-- Every `valWithConstStructure A c` models the lifted theory of valued fields. -/
theorem model_valuedField_withConstants {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (c : Fin n → K) :
    @Theory.Model _ K (valWithConstStructure A c)
      ((Language.valuedRing.lhomWithConstants (Fin n)).onTheory Theory.valuedField) := by
  refine (@Theory.model_iff _ K (valWithConstStructure A c) _).mpr ?_
  rintro _ ⟨σ, hσ, rfl⟩
  rw [realize_lhomWithConstants_onSentence]
  exact (_root_.FirstOrder.ValuedField.model_valuedField A).realize_of_mem σ hσ

/-! ### 2. Multi-Sorted Interpolation Bridge -/

section PrivateBridge

private abbrev LValN (n : ℕ) : Language.{0, 0} := Language.valuedRing[[Fin n]]

private abbrev LValC (n : ℕ) : Language.{0, 0} := Language.valuedRing[[Fin 1 ⊕ Fin n]]

private abbrev LRingC (n : ℕ) : Language.{0, 0} := Language.ring[[Fin 1 ⊕ Fin n]]

private abbrev LTwo (n : ℕ) : Language.{0, 0} :=
  ((Language.ring.sum valRelLang).sum valRelLang)[[Fin 1 ⊕ Fin n]]

private noncomputable def jRingToValC (n : ℕ) : LRingC n →ᴸ LValC n where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl g => Sum.inl (Sum.inl g)
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl e => Empty.elim e
    | Sum.inr e => Empty.elim e

private noncomputable def jValNToValC (n : ℕ) : LValN n →ᴸ LValC n where
  onFunction := fun {m} f ↦
    match m, f with
    | _, Sum.inl g => Sum.inl g
    | 0, Sum.inr i => Sum.inr (Sum.inr i)
    | _ + 1, Sum.inr e => PEmpty.elim e
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl s => Sum.inl s
    | Sum.inr e => Empty.elim e

private noncomputable def jValCToTwo₁ (n : ℕ) : LValC n →ᴸ LTwo n where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl (Sum.inl g))
    | Sum.inl (Sum.inr e) => Empty.elim e
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl (Sum.inl e) => Empty.elim e
    | Sum.inl (Sum.inr s) => Sum.inl (Sum.inl (Sum.inr s))
    | Sum.inr e => Empty.elim e

private noncomputable def jValCToTwo₂ (n : ℕ) : LValC n →ᴸ LTwo n where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl (Sum.inl g))
    | Sum.inl (Sum.inr e) => Empty.elim e
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl (Sum.inl e) => Empty.elim e
    | Sum.inl (Sum.inr s) => Sum.inl (Sum.inr s)
    | Sum.inr e => Empty.elim e

private noncomputable def kValNToTwo₁ (n : ℕ) : LValN n →ᴸ LTwo n :=
  (jValCToTwo₁ n).comp (jValNToValC n)

private noncomputable def kValNToTwo₂ (n : ℕ) : LValN n →ᴸ LTwo n :=
  (jValCToTwo₂ n).comp (jValNToValC n)

private noncomputable def valAtConst (n : ℕ) : (LValC n).Sentence :=
  Relations.boundedFormula₁
    (Sum.inl (Sum.inr ()) : (LValC n).Relations 1)
    (Constants.term (Sum.inr (Sum.inl (0 : Fin 1)) : (LValC n).Functions 0))

private lemma realize_valAtConst {n : ℕ} {M : Type 0} (str : (LValC n).Structure M) :
    @Sentence.Realize (LValC n) M str (valAtConst n) ↔
      str.RelMap (Sum.inl (Sum.inr ()) : (LValC n).Relations 1)
        ![str.funMap (Sum.inr (Sum.inl (0 : Fin 1)) : (LValC n).Functions 0) Fin.elim0] := by
  let _ := str
  dsimp only [valAtConst, Sentence.Realize, Formula.Realize, Relations.boundedFormula₁,
    Relations.boundedFormula, Constants.term, BoundedFormula.Realize, Term.realize]
  refine iff_of_eq (congrArg (str.RelMap _) ?_)
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
  dsimp only [Term.realize]
  congr 1
  funext j
  exact j.elim0

private abbrev LMS (n : ℕ) : MSLanguage.{0, 0, 0} Unit := MSLanguage.ofSingleSorted (LTwo n)

private def subL₁ (n : ℕ) : (LMS n).Sublanguage where
  functions _ _ _ := Set.univ
  relations m _ := {r | ∃ r₁ : valRelLang.Relations m, r = Sum.inl (Sum.inl (Sum.inr r₁))}

private def subL₂ (n : ℕ) : (LMS n).Sublanguage where
  functions _ _ _ := Set.univ
  relations m _ := {r | ∃ r₂ : valRelLang.Relations m, r = Sum.inl (Sum.inr r₂)}

private lemma subL_sup_eq_top (n : ℕ) : subL₁ n ⊔ subL₂ n = (⊤ : (LMS n).Sublanguage) := by
  apply MSLanguage.Sublanguage.ext
  · funext m σ s
    ext f
    simp [subL₁, subL₂]
  · funext m σ
    ext r
    simp only [MSLanguage.Sublanguage.sup_relations, MSLanguage.Sublanguage.top_relations,
      Set.mem_union, Set.mem_univ, iff_true]
    rcases r with ((e | r₁) | r₂) | e
    · exact Empty.elim e
    · exact Or.inl ⟨r₁, rfl⟩
    · exact Or.inr ⟨r₂, rfl⟩
    · exact Empty.elim e

private lemma subL_inf_relations_empty (n m : ℕ) (σ : Fin m → Unit) :
    (subL₁ n ⊓ subL₂ n).relations m σ = ∅ := by
  ext r
  simp only [MSLanguage.Sublanguage.inf_relations, Set.mem_inter_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
  rw [hr₁] at hr₂
  cases Sum.inl_injective hr₂

private noncomputable def equivSubL₁ (n : ℕ) :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted (LValC n)) (subL₁ n).toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦ ⟨(jValCToTwo₁ n).onFunction f, trivial⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl (Sum.inl e) => Empty.elim e
        | Sum.inl (Sum.inr r₁) => ⟨Sum.inl (Sum.inl (Sum.inr r₁)), ⟨r₁, rfl⟩⟩
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.1 with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl (Sum.inl g)
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {_ _} r ↦
        match r.1, r.2 with
        | Sum.inl (Sum.inl (Sum.inr r₁)), _ => Sum.inl (Sum.inr r₁) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with (g | e) | c
      · rfl
      · exact Empty.elim e
      · rfl
    · funext m σ r
      rcases r with (e | r₁) | e
      · exact Empty.elim e
      · rfl
      · exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext m σ r
      rcases r with ⟨_, ⟨r₁, rfl⟩⟩
      rfl

private noncomputable def equivSubL₂ (n : ℕ) :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted (LValC n)) (subL₂ n).toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦ ⟨(jValCToTwo₂ n).onFunction f, trivial⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl (Sum.inl e) => Empty.elim e
        | Sum.inl (Sum.inr r₂) => ⟨Sum.inl (Sum.inr r₂), ⟨r₂, rfl⟩⟩
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.1 with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl (Sum.inl g)
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {_ _} r ↦
        match r.1, r.2 with
        | Sum.inl (Sum.inr r₂), _ => Sum.inl (Sum.inr r₂) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with (g | e) | c
      · rfl
      · exact Empty.elim e
      · rfl
    · funext m σ r
      rcases r with (e | r₂) | e
      · exact Empty.elim e
      · rfl
      · exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext m σ r
      rcases r with ⟨_, ⟨r₂, rfl⟩⟩
      rfl

private noncomputable def equivSubLInf (n : ℕ) :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted (LRingC n))
      (subL₁ n ⊓ subL₂ n).toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦
        ⟨(jValCToTwo₁ n).onFunction ((jRingToValC n).onFunction f), ⟨trivial, trivial⟩⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl e => Empty.elim e
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.1 with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl g
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {m σ} r ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp (subL_inf_relations_empty n m σ) r.1 r.2) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with g | c <;> rfl
    · funext m σ r
      rcases r with e | e <;> exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext m σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext m σ r
      exact False.elim
        (Set.eq_empty_iff_forall_notMem.mp (subL_inf_relations_empty n m σ) r.1 r.2)

private lemma toLHom_comp_equivSubL₁ (n : ℕ) :
    (subL₁ n).toLHom.comp (equivSubL₁ n).toLHom =
      MSLanguage.LHom.equivSingleSorted.symm (jValCToTwo₁ n) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; rfl
  · funext m σ r
    rcases r with (e | r₁) | e
    · exact Empty.elim e
    · rfl
    · exact Empty.elim e

private lemma toLHom_comp_equivSubL₂ (n : ℕ) :
    (subL₂ n).toLHom.comp (equivSubL₂ n).toLHom =
      MSLanguage.LHom.equivSingleSorted.symm (jValCToTwo₂ n) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; rfl
  · funext m σ r
    rcases r with (e | r₂) | e
    · exact Empty.elim e
    · rfl
    · exact Empty.elim e

private lemma inclusion_inf_left_comp_equivSubLInf (n : ℕ) :
    (MSLanguage.Sublanguage.inclusion
      (L₁ := subL₁ n ⊓ subL₂ n) (L₂ := subL₁ n) inf_le_left).comp
      (equivSubLInf n).toLHom =
      (equivSubL₁ n).toLHom.comp (MSLanguage.LHom.equivSingleSorted.symm (jRingToValC n)) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; rcases f with g | c <;> rfl
  · funext m σ r; rcases r with e | e <;> exact Empty.elim e

private lemma inclusion_inf_right_comp_equivSubLInf (n : ℕ) :
    (MSLanguage.Sublanguage.inclusion
      (L₁ := subL₁ n ⊓ subL₂ n) (L₂ := subL₂ n) inf_le_right).comp
      (equivSubLInf n).toLHom =
      (equivSubL₂ n).toLHom.comp (MSLanguage.LHom.equivSingleSorted.symm (jRingToValC n)) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; rcases f with g | c <;> rfl
  · funext m σ r; rcases r with e | e <;> exact Empty.elim e

private def conjList {n : ℕ} : List (LValN n).Sentence → (LValN n).Sentence
  | [] => ⊤
  | σ :: l => σ ⊓ conjList l

private lemma realize_conjList {n : ℕ} {M : Type*} [(LValN n).Structure M] :
    ∀ l : List (LValN n).Sentence,
      M ⊨ conjList l ↔ ∀ σ ∈ l, M ⊨ σ
  | [] => by simp [conjList]
  | σ :: l => by
    simp only [conjList, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl (realize_conjList l)

private lemma unique_type_zero_of_unique_univ {n : ℕ} {T : (LValN n).Theory}
    (huniq : ∀ (F : Type u) [_root_.Field F] (c : Fin n → F) (u₁ u₂ : ValuationSubring F),
      @Theory.Model _ F (valWithConstStructure u₁ c) T →
      @Theory.Model _ F (valWithConstStructure u₂ c) T → u₁ = u₂)
    (F₀ : Type 0) [_root_.Field F₀] (c₀ : Fin n → F₀) (u₁ u₂ : ValuationSubring F₀)
    (h₁ : @Theory.Model _ F₀ (valWithConstStructure u₁ c₀) T)
    (h₂ : @Theory.Model _ F₀ (valWithConstStructure u₂ c₀) T) : u₁ = u₂ := by
  let e : ULift.{u} F₀ ≃+* F₀ := ULift.ringEquiv
  let c' : Fin n → ULift.{u} F₀ := fun i ↦ ULift.up (c₀ i)
  let u₁' : ValuationSubring (ULift.{u} F₀) := u₁.comap e.toRingHom
  let u₂' : ValuationSubring (ULift.{u} F₀) := u₂.comap e.toRingHom
  have heq_equiv : ∀ (B : ValuationSubring F₀),
      @Language.ElementarilyEquivalent (LValN n) (ULift.{u} F₀) F₀
        (valWithConstStructure (B.comap e.toRingHom) c')
        (valWithConstStructure B c₀) := fun B ↦ by
    let _ := valWithConstStructure (B.comap e.toRingHom) c'
    let _ := valWithConstStructure B c₀
    let eVal : (LValN n).Equiv (ULift.{u} F₀) F₀ :=
      { toEquiv := e.toEquiv
        map_fun' := fun {m} f x ↦ by
          rcases f with (g | g) | i
          · cases g with
            | add => exact map_add e (x 0) (x 1)
            | mul => exact map_mul e (x 0) (x 1)
            | neg => exact map_neg e (x 0)
            | zero => exact map_zero e
            | one => exact map_one e
          · exact Empty.elim g
          · cases m with
            | zero => rfl
            | succ _ => exact PEmpty.elim i
        map_rel' := fun {m} r _ ↦ by
          rcases r with (r | r) | r
          · exact Empty.elim r
          · cases m with
            | zero => exact Empty.elim r
            | succ k =>
              cases k with
              | zero => exact Iff.rfl
              | succ _ => exact Empty.elim r
          · exact Empty.elim r }
    exact eVal.toElementaryEmbedding.elementarilyEquivalent
  have h₁' : @Theory.Model _ (ULift.{u} F₀) (valWithConstStructure u₁' c') T := by
    let _ := valWithConstStructure u₁' c'
    let _ := valWithConstStructure u₁ c₀
    exact (heq_equiv u₁).theory_model_iff.mpr h₁
  have h₂' : @Theory.Model _ (ULift.{u} F₀) (valWithConstStructure u₂' c') T := by
    let _ := valWithConstStructure u₂' c'
    let _ := valWithConstStructure u₂ c₀
    exact (heq_equiv u₂).theory_model_iff.mpr h₂
  have hu' : u₁' = u₂' := huniq (ULift.{u} F₀) c' u₁' u₂' h₁' h₂'
  ext x
  exact ValuationSubring.ext_iff.mp hu' (ULift.up x)

private lemma msLHom_realize_equivSingleSorted {L₀ L₁ : Language.{0, 0}} (ϕ : L₀ →ᴸ L₁)
    (M : Type 0) (str₁ : L₁.Structure M) (σ : L₀.Sentence) :
    @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ M)
      (MSLanguage.MSStructure.equivSingleSorted.symm str₁)
      ((MSLanguage.LHom.equivSingleSorted.symm ϕ).onSentence
        (MSLanguage.MSSentence.equivSingleSorted.symm σ)) ↔
      @Sentence.Realize L₁ M str₁ (ϕ.onSentence σ) := by
  let _ : L₁.Structure M := str₁
  let str₀ : L₀.Structure M := @LHom.reduct _ _ ϕ M str₁
  have hexp₀ : @LHom.IsExpansionOn _ _ ϕ M str₀ str₁ := @LHom.isExpansionOn_reduct _ _ ϕ M str₁
  let strMS₁ : (MSLanguage.ofSingleSorted L₁).MSStructure (fun _ : Unit ↦ M) :=
    MSLanguage.MSStructure.equivSingleSorted.symm str₁
  let _ := strMS₁
  let ϕMS := MSLanguage.LHom.equivSingleSorted.symm ϕ
  let strMS₀ : (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M) :=
    @MSLanguage.LHom.reduct _ _ _ ϕMS (fun _ : Unit ↦ M) strMS₁
  let _ := strMS₀
  have hexpMS : @MSLanguage.LHom.IsExpansionOn _ _ _ ϕMS (fun _ : Unit ↦ M) strMS₀ strMS₁ :=
    MSLanguage.LHom.isExpansionOn_reduct ϕMS (fun _ : Unit ↦ M)
  have h₁ := @MSLanguage.LHom.realize_onSentence _ _ _ (fun _ : Unit ↦ M) strMS₀ strMS₁ ϕMS
    hexpMS (MSLanguage.MSSentence.equivSingleSorted.symm σ)
  have h₂ := @LHom.realize_onSentence L₀ L₁ M str₀ str₁ ϕ hexp₀ σ
  have hiff := @MSLanguage.MSSentence.realize_equivSingleSorted L₀ M str₀
    (MSLanguage.MSSentence.equivSingleSorted.symm σ)
  rw [Equiv.apply_symm_apply] at hiff
  exact h₁.trans (hiff.symm.trans h₂.symm)

private lemma valWithConstStructure_eq_of_reduct {n : ℕ} {M : Type*} [_root_.Field M]
    (u : ValuationSubring M) (SN : (LValN n).Structure M)
    (hfun : ∀ {m : ℕ} (f : Language.ring.Functions m) (x : Fin m → M),
      SN.funMap (Sum.inl (Sum.inl f)) x =
        (_root_.FirstOrder.Ring.compatibleRingOfRing M).funMap f x)
    (hrel : ∀ y : M, y ∈ u ↔ SN.RelMap (Sum.inl Language.valuedRing.valRel) ![y]) :
    valWithConstStructure u
      (fun i : Fin n ↦ SN.funMap (Language.valuedRing.con i) Fin.elim0) = SN := by
  cases SN with
  | mk funMapS relMapS =>
    dsimp only [valWithConstStructure, Language.withConstantsStructure,
      _root_.FirstOrder.ValuedField.valStructure, constantsOn.structure]
    congr 1
    · funext m f x
      rcases f with (g | g) | i
      · exact (hfun g x).symm
      · exact Empty.elim g
      · cases m with
        | zero =>
          have hx : Fin.elim0 = x := Subsingleton.elim _ _
          change funMapS (Language.valuedRing.con i) Fin.elim0 =
            funMapS (Language.valuedRing.con i) x
          rw [hx]
        | succ _ => exact PEmpty.elim i
    · funext m r x
      rcases r with (r | r) | r
      · exact Empty.elim r
      · cases m with
        | zero => exact Empty.elim r
        | succ k =>
          cases k with
          | zero =>
            cases r
            have hx : ![x 0] = x := by funext j; fin_cases j; rfl
            change (x 0 ∈ u) = relMapS (Sum.inl Language.valuedRing.valRel) x
            rw [← hx]
            exact propext (hrel (x 0))
          | succ _ => exact Empty.elim r
      · exact Empty.elim r

private noncomputable def defValForm {n : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) : (LValN n).Formula (Fin 1) :=
  let tf : Fin 1 ⊕ Fin n → (LValN n).Term (Fin 1) :=
    Sum.elim Term.var (fun i ↦ (Language.valuedRing.con i).term)
  let ringToValN : Language.ring →ᴸ LValN n :=
    (Language.valuedRing.lhomWithConstants (Fin n)).comp Language.valuedRing.ringLHom
  BoundedFormula.iff
    ((Language.valuedRing.lhomWithConstants (Fin n)).onFormula
      (_root_.FirstOrder.ValuedField.valPred
        (_root_.FirstOrder.ValuedField.ringTerm (Term.var (Sum.inl (0 : Fin 1))))))
    ((ringToValN.onFormula φ).subst tf)

private lemma realize_defValForm {n : ℕ} {K : Type*} [_root_.Field K]
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K) (u : ValuationSubring K)
    (v : Fin 1 → K) :
    @Language.Formula.Realize (LValN n) K (valWithConstStructure u c) _ (defValForm φ) v ↔
      (v 0 ∈ u ↔
        @Language.Formula.Realize Language.ring K
          (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ (Sum.elim v c)) := by
  let tf : Fin 1 ⊕ Fin n → (LValN n).Term (Fin 1) :=
    Sum.elim Term.var (fun i ↦ (Language.valuedRing.con i).term)
  let ringToValN : Language.ring →ᴸ LValN n :=
    (Language.valuedRing.lhomWithConstants (Fin n)).comp Language.valuedRing.ringLHom
  let _ : (LValN n).Structure K := valWithConstStructure u c
  dsimp only [defValForm]
  rw [Formula.Realize, BoundedFormula.realize_iff]
  have hlhs : @BoundedFormula.Realize _ K (valWithConstStructure u c) _ _
      ((Language.valuedRing.lhomWithConstants (Fin n)).onFormula
        (_root_.FirstOrder.ValuedField.valPred
          (_root_.FirstOrder.ValuedField.ringTerm (Term.var (Sum.inl (0 : Fin 1))))))
      v default ↔ v 0 ∈ u := by
    change @Language.Formula.Realize _ K (valWithConstStructure u c) _
      ((Language.valuedRing.lhomWithConstants (Fin n)).onFormula
        (_root_.FirstOrder.ValuedField.valPred
          (_root_.FirstOrder.ValuedField.ringTerm (Term.var (Sum.inl (0 : Fin 1)))))) v ↔ _
    rw [realize_lhomWithConstants_onFormula]
    simpa [Formula.Realize] using _root_.FirstOrder.ValuedField.realize_valPred u
      (Term.var (Sum.inl (0 : Fin 1))) v default
  have hrhs : @BoundedFormula.Realize _ K (valWithConstStructure u c) _ _
      ((ringToValN.onFormula φ).subst tf) v default ↔
      @Language.Formula.Realize Language.ring K
        (_root_.FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ (Sum.elim v c) := by
    rw [BoundedFormula.realize_subst]
    have htf : (fun z ↦ @Term.realize (LValN n) K (valWithConstStructure u c) _ v (tf z)) =
        Sum.elim v c := by
      ext z
      cases z with
      | inl j => rfl
      | inr i => exact realize_con_term u c v i
    rw [htf]
    change @Language.Formula.Realize _ K (valWithConstStructure u c) _
      (ringToValN.onFormula φ) (Sum.elim v c) ↔ _
    exact realize_ringLHom_withConstants_onFormula u c φ (Sum.elim v c)
  exact iff_congr hlhs hrhs

end PrivateBridge

/-! ### 3. Parametric Beth Definability Theorem for Valued Fields -/

/-- **Parametric Beth Definability for Valued Fields (Explicit Formula Extraction).** Let `T` be a
theory in `Language.valuedRing.withConstants (Fin n)` extending the lifted theory of valued fields.
If any two valuation subrings `u₁, u₂` on the same field `F : Type u` with the same constant tuple
`c : Fin n → F` modeling `T` are equal, then there exists an $\mathcal{L}_{\mathrm{ring}}$-formula
`φ` with free variables `Fin 1 ⊕ Fin n` uniformly defining the valuation subring from `c` in every
model `(F, u, c)` of `T` across all universes. -/
theorem exists_ringFormula_of_unique_model_withConstants {n : ℕ}
    {T : (Language.valuedRing.withConstants (Fin n)).Theory}
    (hvf : (Language.lhomWithConstants Language.valuedRing (Fin n)).onTheory
      _root_.FirstOrder.Language.Theory.valuedField ⊆ T)
    (huniq : ∀ (F : Type u) [_root_.Field F] (c : Fin n → F) (u₁ u₂ : ValuationSubring F),
      @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u₁ c) T →
      @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u₂ c) T → u₁ = u₂) :
    ∃ φ : _root_.FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin n),
      ∀ (F : Type w) [_root_.Field F] (c : Fin n → F) (u : ValuationSubring F),
        @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u c) T →
        ∀ x : F, x ∈ u ↔
          @_root_.FirstOrder.Language.Formula.Realize _root_.FirstOrder.Language.ring F
            (_root_.FirstOrder.Ring.compatibleRingOfRing F).toStructure _ φ (Sum.elim ![x] c) := by
  classical
  have huniq₀ : ∀ (F₀ : Type 0) [_root_.Field F₀] (c : Fin n → F₀) (u₁ u₂ : ValuationSubring F₀),
      @Theory.Model _ F₀ (valWithConstStructure u₁ c) T →
      @Theory.Model _ F₀ (valWithConstStructure u₂ c) T → u₁ = u₂ :=
    fun F₀ _ c u₁ u₂ h₁ h₂ ↦ unique_type_zero_of_unique_univ huniq F₀ c u₁ u₂ h₁ h₂
  -- Step 1: Semantic entailment in `LTwo n` across `Type 0` models.
  let T_joint : (LTwo n).Theory := (kValNToTwo₁ n).onTheory T ∪ (kValNToTwo₂ n).onTheory T
  have hent_two : T_joint ⊨ᵇ
      ((jValCToTwo₁ n).onSentence (valAtConst n) ⟹ (jValCToTwo₂ n).onSentence (valAtConst n)) := by
    rw [Theory.models_sentence_iff]
    intro M
    let strM : (LTwo n).Structure M := inferInstance
    let SN₁ : (LValN n).Structure M := @LHom.reduct _ _ (kValNToTwo₁ n) M strM
    let SN₂ : (LValN n).Structure M := @LHom.reduct _ _ (kValNToTwo₂ n) M strM
    have hexp_k₁ : @LHom.IsExpansionOn _ _ (kValNToTwo₁ n) M SN₁ strM :=
      @LHom.isExpansionOn_reduct _ _ (kValNToTwo₁ n) M strM
    have hexp_k₂ : @LHom.IsExpansionOn _ _ (kValNToTwo₂ n) M SN₂ strM :=
      @LHom.isExpansionOn_reduct _ _ (kValNToTwo₂ n) M strM
    let S₁ : Language.valuedRing.Structure M :=
      @LHom.reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M SN₁
    let S₂ : Language.valuedRing.Structure M :=
      @LHom.reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M SN₂
    have hexp_c₁ : @LHom.IsExpansionOn _ _
        (Language.valuedRing.lhomWithConstants (Fin n)) M S₁ SN₁ :=
      @LHom.isExpansionOn_reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M SN₁
    have hexp_c₂ : @LHom.IsExpansionOn _ _
        (Language.valuedRing.lhomWithConstants (Fin n)) M S₂ SN₂ :=
      @LHom.isExpansionOn_reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M SN₂
    let SC₁ : (LValC n).Structure M := @LHom.reduct _ _ (jValCToTwo₁ n) M strM
    let SC₂ : (LValC n).Structure M := @LHom.reduct _ _ (jValCToTwo₂ n) M strM
    have hexp_j₁ : @LHom.IsExpansionOn _ _ (jValCToTwo₁ n) M SC₁ strM :=
      @LHom.isExpansionOn_reduct _ _ (jValCToTwo₁ n) M strM
    have hexp_j₂ : @LHom.IsExpansionOn _ _ (jValCToTwo₂ n) M SC₂ strM :=
      @LHom.isExpansionOn_reduct _ _ (jValCToTwo₂ n) M strM
    have hM_T₁ : @Theory.Model _ M SN₁ T := by
      refine (@Theory.model_iff _ M SN₁ T).mpr fun σ hσ ↦ ?_
      exact (@LHom.realize_onSentence _ _ M SN₁ strM (kValNToTwo₁ n) hexp_k₁ σ).mp
        (M.is_model.realize_of_mem _ (Or.inl ⟨σ, hσ, rfl⟩))
    have hM_T₂ : @Theory.Model _ M SN₂ T := by
      refine (@Theory.model_iff _ M SN₂ T).mpr fun σ hσ ↦ ?_
      exact (@LHom.realize_onSentence _ _ M SN₂ strM (kValNToTwo₂ n) hexp_k₂ σ).mp
        (M.is_model.realize_of_mem _ (Or.inr ⟨σ, hσ, rfl⟩))
    have hM_vf₁ : @Theory.Model _ M S₁ Theory.valuedField := by
      refine (@Theory.model_iff _ M S₁ Theory.valuedField).mpr fun σ hσ ↦ ?_
      exact (@LHom.realize_onSentence _ _ M S₁ SN₁
        (Language.valuedRing.lhomWithConstants (Fin n)) hexp_c₁ σ).mp
        (hM_T₁.realize_of_mem _ (hvf ⟨σ, hσ, rfl⟩))
    have hM_vf₂ : @Theory.Model _ M S₂ Theory.valuedField := by
      refine (@Theory.model_iff _ M S₂ Theory.valuedField).mpr fun σ hσ ↦ ?_
      exact (@LHom.realize_onSentence _ _ M S₂ SN₂
        (Language.valuedRing.lhomWithConstants (Fin n)) hexp_c₂ σ).mp
        (hM_T₂.realize_of_mem _ (hvf ⟨σ, hσ, rfl⟩))
    let fldM : _root_.Field M := @_root_.FirstOrder.ValuedField.fieldOfModelValuedField M S₁ hM_vf₁
    let _ : _root_.Field M := fldM
    let u₁ : ValuationSubring M :=
      @_root_.FirstOrder.ValuedField.valuationSubringOfModel M S₁ hM_vf₁
    have hval₁_eq : @_root_.FirstOrder.ValuedField.valStructure M fldM u₁ = S₁ :=
      @_root_.FirstOrder.ValuedField.valStructure_valuationSubringOfModel M S₁ hM_vf₁
    have hfun₂ : ∀ {m : ℕ} (f : Language.ring.Functions m) (x : Fin m → M),
        S₂.funMap (Sum.inl f) x = (_root_.FirstOrder.Ring.compatibleRingOfRing M).funMap f x := by
      intro m f x
      have hf₁ := congrArg (fun S ↦ S.funMap (Sum.inl f) x) hval₁_eq
      exact hf₁.symm
    obtain ⟨u₂, hu₂_mem, _⟩ :=
      _root_.FirstOrder.ValuedField.exists_valuationSubring_eq_valStructure S₂ hfun₂ hM_vf₂
    let c_vec : Fin n → M :=
      fun i ↦ strM.funMap (Sum.inr (Sum.inr i) : (LTwo n).Functions 0) Fin.elim0
    have hSN₁_eq : valWithConstStructure u₁ c_vec = SN₁ := by
      refine valWithConstStructure_eq_of_reduct u₁ SN₁
        (fun f x ↦ (congrArg (fun S ↦ S.funMap (Sum.inl f) x) hval₁_eq).symm)
        (fun y ↦ ?_)
      change y ∈ u₁ ↔ S₁.RelMap Language.valuedRing.valRel ![y]
      rw [← hval₁_eq]
      rfl
    have hSN₂_eq : valWithConstStructure u₂ c_vec = SN₂ :=
      valWithConstStructure_eq_of_reduct u₂ SN₂ (fun f x ↦ hfun₂ f x) hu₂_mem
    have hmod₁ : @Theory.Model _ M (valWithConstStructure u₁ c_vec) T := hSN₁_eq.symm ▸ hM_T₁
    have hmod₂ : @Theory.Model _ M (valWithConstStructure u₂ c_vec) T := hSN₂_eq.symm ▸ hM_T₂
    have hu_eq : u₁ = u₂ := huniq₀ M c_vec u₁ u₂ hmod₁ hmod₂
    let c_elem : M :=
      strM.funMap (Sum.inr (Sum.inl (0 : Fin 1)) : (LTwo n).Functions 0) Fin.elim0
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
    intro hc₁
    have hc₁' : @Sentence.Realize (LValC n) M SC₁ (valAtConst n) :=
      (@LHom.realize_onSentence _ _ M SC₁ strM (jValCToTwo₁ n) hexp_j₁ (valAtConst n)).mp hc₁
    have hc_in_u₁ : c_elem ∈ u₁ := by
      have hrel₁ := (realize_valAtConst SC₁).mp hc₁'
      have hsame : SC₁.RelMap (Sum.inl (Sum.inr ()) : (LValC n).Relations 1)
          ![SC₁.funMap (Sum.inr (Sum.inl (0 : Fin 1)) : (LValC n).Functions 0) Fin.elim0] =
          (c_elem ∈ u₁) := by
        change S₁.RelMap Language.valuedRing.valRel ![c_elem] = (c_elem ∈ u₁)
        rw [← hval₁_eq]
        rfl
      exact hsame ▸ hrel₁
    have hc_in_u₂ : c_elem ∈ u₂ := hu_eq ▸ hc_in_u₁
    have hrel₂ : S₂.RelMap Language.valuedRing.valRel ![c_elem] := (hu₂_mem c_elem).mp hc_in_u₂
    have hc₂' : @Sentence.Realize (LValC n) M SC₂ (valAtConst n) :=
      (realize_valAtConst SC₂).mpr hrel₂
    exact (@LHom.realize_onSentence _ _ M SC₂ strM (jValCToTwo₂ n) hexp_j₂ (valAtConst n)).mpr hc₂'
  -- Step 2: Compactness extracts a single conjunction `σ₀` entailed by `T`.
  obtain ⟨S_fin, hS_sub, hS_ent⟩ := Theory.models_iff_finset_models.mp hent_two
  have hex_src : ∀ χ ∈ S_fin, ∃ σ ∈ T,
      χ = (kValNToTwo₁ n).onSentence σ ∨ χ = (kValNToTwo₂ n).onSentence σ := by
    intro χ hχ
    rcases hS_sub hχ with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact ⟨σ, hσ, Or.inl rfl⟩
    · exact ⟨σ, hσ, Or.inr rfl⟩
  choose f_src hf_mem hf_eq using hex_src
  let T₀ : Finset (LValN n).Sentence := S_fin.attach.image (fun x ↦ f_src x.1 x.2)
  let σ₀ : (LValN n).Sentence := conjList T₀.toList
  have hT_ent_σ₀ : ∀ (F₀ : Type 0) [(LValN n).Structure F₀] [F₀ ⊨ T], F₀ ⊨ σ₀ := by
    intro F₀ _ hFT
    rw [realize_conjList]
    intro σ hσ
    rw [Finset.mem_toList, Finset.mem_image] at hσ
    obtain ⟨⟨χ, hχ⟩, _, rfl⟩ := hσ
    exact hFT.realize_of_mem _ (hf_mem χ hχ)
  let σc : (LValC n).Sentence := (jValNToValC n).onSentence σ₀
  have hent_single_two : ∀ (M : Type 0) [(LTwo n).Structure M],
      M ⊨ (jValCToTwo₁ n).onSentence (σc ⊓ valAtConst n) →
      M ⊨ (jValCToTwo₂ n).onSentence (σc ⟹ valAtConst n) := by
    intro M strM h₁
    have _ : Nonempty M :=
      ⟨strM.funMap (Sum.inl (Sum.inl (Sum.inl .zero)) : (LTwo n).Functions 0) Fin.elim0⟩
    let SN₁ : (LValN n).Structure M := @LHom.reduct _ _ (kValNToTwo₁ n) M strM
    let SN₂ : (LValN n).Structure M := @LHom.reduct _ _ (kValNToTwo₂ n) M strM
    have hexp_k₁ : @LHom.IsExpansionOn _ _ (kValNToTwo₁ n) M SN₁ strM :=
      @LHom.isExpansionOn_reduct _ _ (kValNToTwo₁ n) M strM
    have hexp_k₂ : @LHom.IsExpansionOn _ _ (kValNToTwo₂ n) M SN₂ strM :=
      @LHom.isExpansionOn_reduct _ _ (kValNToTwo₂ n) M strM
    let SC₁ : (LValC n).Structure M := @LHom.reduct _ _ (jValCToTwo₁ n) M strM
    let SC₂ : (LValC n).Structure M := @LHom.reduct _ _ (jValCToTwo₂ n) M strM
    have hexp_j₁ : @LHom.IsExpansionOn _ _ (jValCToTwo₁ n) M SC₁ strM :=
      @LHom.isExpansionOn_reduct _ _ (jValCToTwo₁ n) M strM
    have hexp_j₂ : @LHom.IsExpansionOn _ _ (jValCToTwo₂ n) M SC₂ strM :=
      @LHom.isExpansionOn_reduct _ _ (jValCToTwo₂ n) M strM
    have h₁_red : @Sentence.Realize _ M SC₁ (σc ⊓ valAtConst n) :=
      (@LHom.realize_onSentence _ _ M SC₁ strM (jValCToTwo₁ n) hexp_j₁
        (σc ⊓ valAtConst n)).mp h₁
    refine (@LHom.realize_onSentence _ _ M SC₂ strM (jValCToTwo₂ n) hexp_j₂
      (σc ⟹ valAtConst n)).mpr ?_
    have h₁_split : @Sentence.Realize _ M SC₁ σc ∧ @Sentence.Realize _ M SC₁ (valAtConst n) := by
      simpa [Sentence.Realize, Formula.Realize] using h₁_red
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
    intro h₂_σc
    have hk₁_eq : (kValNToTwo₁ n).onSentence σ₀ = (jValCToTwo₁ n).onSentence σc :=
      congrFun (LHom.comp_onBoundedFormula (jValCToTwo₁ n) (jValNToValC n)) σ₀
    have hk₂_eq : (kValNToTwo₂ n).onSentence σ₀ = (jValCToTwo₂ n).onSentence σc :=
      congrFun (LHom.comp_onBoundedFormula (jValCToTwo₂ n) (jValNToValC n)) σ₀
    have hM_σ₀₁ : @Sentence.Realize _ M SN₁ σ₀ :=
      (@LHom.realize_onSentence _ _ M SN₁ strM (kValNToTwo₁ n) hexp_k₁ σ₀).mp
        (hk₁_eq.symm ▸
          (@LHom.realize_onSentence _ _ M SC₁ strM (jValCToTwo₁ n) hexp_j₁ σc).mpr h₁_split.1)
    have hM_σ₀₂ : @Sentence.Realize _ M SN₂ σ₀ :=
      (@LHom.realize_onSentence _ _ M SN₂ strM (kValNToTwo₂ n) hexp_k₂ σ₀).mp
        (hk₂_eq.symm ▸
          (@LHom.realize_onSentence _ _ M SC₂ strM (jValCToTwo₂ n) hexp_j₂ σc).mpr h₂_σc)
    have hM_Sfin : M ⊨ (S_fin : (LTwo n).Theory) := by
      rw [Theory.model_iff]
      intro χ hχ
      have hmem_T₀ : f_src χ hχ ∈ T₀.toList := by
        rw [Finset.mem_toList]
        exact Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩
      rcases hf_eq χ hχ with h_inl | h_inr
      · rw [h_inl]
        exact (@LHom.realize_onSentence _ _ M SN₁ strM (kValNToTwo₁ n) hexp_k₁ _).mpr
          ((@realize_conjList n M SN₁ T₀.toList).mp hM_σ₀₁ _ hmem_T₀)
      · rw [h_inr]
        exact (@LHom.realize_onSentence _ _ M SN₂ strM (kValNToTwo₂ n) hexp_k₂ _).mpr
          ((@realize_conjList n M SN₂ T₀.toList).mp hM_σ₀₂ _ hmem_T₀)
    have himp : M ⊨
        ((jValCToTwo₁ n).onSentence (valAtConst n) ⟹ (jValCToTwo₂ n).onSentence (valAtConst n)) :=
      hS_ent.realize_sentence M
    have hc₁ : M ⊨ (jValCToTwo₁ n).onSentence (valAtConst n) :=
      (@LHom.realize_onSentence _ _ M SC₁ strM (jValCToTwo₁ n) hexp_j₁ (valAtConst n)).mpr
        h₁_split.2
    have hc₂ : M ⊨ (jValCToTwo₂ n).onSentence (valAtConst n) := by
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at himp
      exact himp hc₁
    exact (@LHom.realize_onSentence _ _ M SC₂ strM (jValCToTwo₂ n) hexp_j₂ (valAtConst n)).mp hc₂
  -- Step 3: Multi-sorted Craig interpolation between `subL₁ n` and `subL₂ n`.
  let φ₁_MS : (subL₁ n).toLanguage.MSSentence :=
    (equivSubL₁ n).onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ valAtConst n))
  let φ₂_MS : (subL₂ n).toLanguage.MSSentence :=
    (equivSubL₂ n).onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst n))
  let inc₁ :=
    MSLanguage.Sublanguage.inclusion (L₁ := subL₁ n) (L₂ := subL₁ n ⊔ subL₂ n) le_sup_left
  let inc₂ :=
    MSLanguage.Sublanguage.inclusion (L₁ := subL₂ n) (L₂ := subL₁ n ⊔ subL₂ n) le_sup_right
  have hent_MS : MSLanguage.MSTheory.ModelsBoundedFormula
      ({inc₁.onSentence φ₁_MS} : (subL₁ n ⊔ subL₂ n).toLanguage.MSTheory)
      (inc₂.onSentence φ₂_MS) := by
    rw [MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff]
    intro M₀ instM₀ hM₀
    have htop_comp₁ : (subL₁ n ⊔ subL₂ n).toLHom.comp inc₁ = (subL₁ n).toLHom :=
      MSLanguage.Sublanguage.toLHom_comp_inclusion le_sup_left
    have htop_comp₂ : (subL₁ n ⊔ subL₂ n).toLHom.comp inc₂ = (subL₂ n).toLHom :=
      MSLanguage.Sublanguage.toLHom_comp_inclusion le_sup_right
    let strLMS : (LMS n).MSStructure M₀ :=
      { funMap := fun f x ↦ instM₀.funMap ⟨f, by rw [subL_sup_eq_top]; trivial⟩ x
        relMap := fun r ↦ instM₀.relMap ⟨r, by rw [subL_sup_eq_top]; trivial⟩ }
    let _ := strLMS
    have _ : (subL₁ n ⊔ subL₂ n).toLHom.IsExpansionOn M₀ := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    have hM₀_eq : (fun _ : Unit ↦ M₀ ()) = M₀ := funext fun u ↦ by cases u; rfl
    let strUnit : (LMS n).MSStructure (fun _ : Unit ↦ M₀ ()) := hM₀_eq ▸ strLMS
    let strTwo : (LTwo n).Structure (M₀ ()) :=
      MSLanguage.MSStructure.equivSingleSorted strUnit
    have h₁_raw : MSLanguage.MSSentence.Realize M₀ (inc₁.onSentence φ₁_MS) :=
      hM₀ _ (Set.mem_singleton _)
    have h₁_LMS : MSLanguage.MSSentence.Realize M₀
        ((subL₁ n ⊔ subL₂ n).toLHom.onSentence (inc₁.onSentence φ₁_MS)) :=
      ((subL₁ n ⊔ subL₂ n).toLHom.realize_onSentence _).mpr h₁_raw
    change MSLanguage.MSSentence.Realize M₀
        ((subL₁ n ⊔ subL₂ n).toLHom.onBoundedFormula (inc₁.onBoundedFormula φ₁_MS)) at h₁_LMS
    rw [← MSLanguage.LHom.comp_onBoundedFormula, htop_comp₁] at h₁_LMS
    dsimp only [φ₁_MS] at h₁_LMS
    rw [MSLanguage.LEquiv.onSentence_apply] at h₁_LMS
    change MSLanguage.MSSentence.Realize M₀
        ((subL₁ n).toLHom.onBoundedFormula ((equivSubL₁ n).toLHom.onBoundedFormula _)) at h₁_LMS
    rw [← MSLanguage.LHom.comp_onBoundedFormula, toLHom_comp_equivSubL₁] at h₁_LMS
    have h₁_two : @Sentence.Realize (LTwo n) (M₀ ()) strTwo
        ((jValCToTwo₁ n).onSentence (σc ⊓ valAtConst n)) := by
      have htr := msLHom_realize_equivSingleSorted (jValCToTwo₁ n) (M₀ ()) strTwo
        (σc ⊓ valAtConst n)
      rw [Equiv.symm_apply_apply] at htr
      cases hM₀_eq
      exact htr.mp h₁_LMS
    have h₂_two : @Sentence.Realize (LTwo n) (M₀ ()) strTwo
        ((jValCToTwo₂ n).onSentence (σc ⟹ valAtConst n)) :=
      @hent_single_two (M₀ ()) strTwo h₁_two
    have h₂_LMS : MSLanguage.MSSentence.Realize M₀
        ((MSLanguage.LHom.equivSingleSorted.symm (jValCToTwo₂ n)).onSentence
          (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst n))) := by
      have htr := msLHom_realize_equivSingleSorted (jValCToTwo₂ n) (M₀ ()) strTwo
        (σc ⟹ valAtConst n)
      rw [Equiv.symm_apply_apply] at htr
      cases hM₀_eq
      exact htr.mpr h₂_two
    change MSLanguage.MSSentence.Realize M₀
        ((MSLanguage.LHom.equivSingleSorted.symm (jValCToTwo₂ n)).onBoundedFormula
          (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst n))) at h₂_LMS
    rw [← toLHom_comp_equivSubL₂, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
    change MSLanguage.MSSentence.Realize M₀ ((subL₂ n).toLHom.onBoundedFormula φ₂_MS) at h₂_LMS
    rw [← htop_comp₂, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
    exact ((subL₁ n ⊔ subL₂ n).toLHom.realize_onSentence _).mp h₂_LMS
  obtain ⟨θ_MS, hθ₁, hθ₂⟩ := MSLanguage.Sublanguage.craig_interpolation hent_MS
  let θ_ringC : (LRingC n).Sentence :=
    MSLanguage.MSSentence.equivSingleSorted ((equivSubLInf n).symm.onSentence θ_MS)
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin n) := Formula.equivSentence.symm θ_ringC
  -- Step 4: Verify `φ` defines `u` on every `Type 0` model `(F₀, u, c)`, then lift to `Type w`.
  have hφ_zero : ∀ (F₀ : Type 0) [_root_.Field F₀] (c : Fin n → F₀) (u : ValuationSubring F₀),
      @Theory.Model _ F₀ (valWithConstStructure u c) T →
      ∀ x : F₀, x ∈ u ↔
        @Language.Formula.Realize Language.ring F₀
          (_root_.FirstOrder.Ring.compatibleRingOfRing F₀).toStructure _ φ (Sum.elim ![x] c) := by
    intro F₀ _ c u huT x
    let strRing₀ : Language.ring.Structure F₀ :=
      (_root_.FirstOrder.Ring.compatibleRingOfRing F₀).toStructure
    let _ := strRing₀
    let _ : (LValN n).Structure F₀ := valWithConstStructure u c
    let strCon : (Language.constantsOn (Fin 1 ⊕ Fin n)).Structure F₀ :=
      constantsOn.structure (Sum.elim ![x] c)
    let strValC : (LValC n).Structure F₀ :=
      @Language.withConstantsStructure Language.valuedRing F₀
        (_root_.FirstOrder.ValuedField.valStructure u) (Fin 1 ⊕ Fin n) strCon
    let strRingC : (LRingC n).Structure F₀ :=
      @Language.withConstantsStructure Language.ring F₀ strRing₀ (Fin 1 ⊕ Fin n) strCon
    have hexp_valNC : @LHom.IsExpansionOn _ _ (jValNToValC n) F₀
        (valWithConstStructure u c) strValC :=
      { map_onFunction := fun {m} f _ ↦ by
          cases f with
          | inl _ => rfl
          | inr i =>
            cases m with
            | zero => rfl
            | succ _ => exact PEmpty.elim i
        map_onRelation := fun r _ ↦ by
          cases r with
          | inl _ => rfl
          | inr e => exact Empty.elim e }
    have hreduct_j : @LHom.reduct _ _ (jRingToValC n) F₀ strValC = strRingC := by
      dsimp [strValC, strRingC, Language.withConstantsStructure, jRingToValC, LHom.reduct]
      congr 1
      · funext m f z
        rcases f with f | d
        · exact _root_.FirstOrder.ValuedField.valStructure_funMap_inl u f z
        · rfl
      · funext m r xs
        rcases r with e | e <;> exact Empty.elim e
    have hσc_true : @Sentence.Realize (LValC n) F₀ strValC σc :=
      (@LHom.realize_onSentence _ _ F₀ (valWithConstStructure u c) strValC
        (jValNToValC n) hexp_valNC σ₀).mpr (hT_ent_σ₀ F₀)
    have hvalAtConst_iff : @Sentence.Realize (LValC n) F₀ strValC (valAtConst n) ↔ x ∈ u :=
      realize_valAtConst strValC
    have hφ_iff_θ : @Language.Formula.Realize Language.ring F₀ strRing₀ _ φ (Sum.elim ![x] c) ↔
        @Sentence.Realize (LRingC n) F₀ strRingC θ_ringC :=
      @Formula.realize_equivSentence_symm Language.ring F₀ strRing₀ (Fin 1 ⊕ Fin n) θ_ringC
        (Sum.elim ![x] c)
    rw [hφ_iff_θ, ← hvalAtConst_iff]
    let strMS_ValC : (MSLanguage.ofSingleSorted (LValC n)).MSStructure (fun _ : Unit ↦ F₀) :=
      MSLanguage.MSStructure.equivSingleSorted.symm strValC
    let strSub₁ : (subL₁ n).toLanguage.MSStructure (fun _ : Unit ↦ F₀) :=
      @MSLanguage.LHom.reduct _ _ _ (equivSubL₁ n).symm.toLHom (fun _ : Unit ↦ F₀) strMS_ValC
    let strSub₂ : (subL₂ n).toLanguage.MSStructure (fun _ : Unit ↦ F₀) :=
      @MSLanguage.LHom.reduct _ _ _ (equivSubL₂ n).symm.toLHom (fun _ : Unit ↦ F₀) strMS_ValC
    have _ : @MSLanguage.LHom.IsExpansionOn _ _ _ (equivSubL₁ n).toLHom (fun _ : Unit ↦ F₀)
        strMS_ValC strSub₁ := by
      refine ⟨fun f z ↦ ?_, fun r ↦ ?_⟩
      · change strMS_ValC.funMap
          ((equivSubL₁ n).invLHom.onFunction ((equivSubL₁ n).toLHom.onFunction f)) z =
          strMS_ValC.funMap f z
        rw [← MSLanguage.LHom.comp_onFunction, (equivSubL₁ n).left_inv]; rfl
      · change strMS_ValC.relMap
          ((equivSubL₁ n).invLHom.onRelation ((equivSubL₁ n).toLHom.onRelation r)) =
          strMS_ValC.relMap r
        rw [← MSLanguage.LHom.comp_onRelation, (equivSubL₁ n).left_inv]; rfl
    have _ : @MSLanguage.LHom.IsExpansionOn _ _ _ (equivSubL₂ n).toLHom (fun _ : Unit ↦ F₀)
        strMS_ValC strSub₂ := by
      refine ⟨fun f z ↦ ?_, fun r ↦ ?_⟩
      · change strMS_ValC.funMap
          ((equivSubL₂ n).invLHom.onFunction ((equivSubL₂ n).toLHom.onFunction f)) z =
          strMS_ValC.funMap f z
        rw [← MSLanguage.LHom.comp_onFunction, (equivSubL₂ n).left_inv]; rfl
      · change strMS_ValC.relMap
          ((equivSubL₂ n).invLHom.onRelation ((equivSubL₂ n).toLHom.onRelation r)) =
          strMS_ValC.relMap r
        rw [← MSLanguage.LHom.comp_onRelation, (equivSubL₂ n).left_inv]; rfl
    have hθ_eq_MS : (equivSubLInf n).toLHom.onSentence
        (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC) = θ_MS := by
      dsimp [θ_ringC]
      rw [Equiv.symm_apply_apply]
      exact (equivSubLInf n).onSentence.apply_symm_apply θ_MS
    have hexp_j : @LHom.IsExpansionOn _ _ (jRingToValC n) F₀ strRingC strValC :=
      hreduct_j ▸ @LHom.isExpansionOn_reduct _ _ (jRingToValC n) F₀ strValC
    constructor
    · intro hvc
      have hφ₁_ValC : @Sentence.Realize (LValC n) F₀ strValC (σc ⊓ valAtConst n) := by
        simpa [Sentence.Realize, Formula.Realize] using And.intro hσc_true hvc
      have hφ₁_sub₁ :
          @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁ φ₁_MS := by
        let _ := strMS_ValC
        let _ := strSub₁
        dsimp only [φ₁_MS]
        rw [MSLanguage.LEquiv.onSentence_apply, (equivSubL₁ n).toLHom.realize_onSentence]
        have h := @MSLanguage.MSSentence.realize_equivSingleSorted (LValC n) F₀ strValC
          (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ valAtConst n))
        rw [Equiv.apply_symm_apply] at h
        exact h.mp hφ₁_ValC
      have hinc₁_θ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁
          ((MSLanguage.Sublanguage.inclusion inf_le_left).onSentence θ_MS) := by
        let _ := strSub₁
        exact MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₁ (fun _ : Unit ↦ F₀)
          fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact hφ₁_sub₁
      rw [← hθ_eq_MS] at hinc₁_θ
      change @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁
          ((MSLanguage.Sublanguage.inclusion inf_le_left).onBoundedFormula
            ((equivSubLInf n).toLHom.onBoundedFormula
              (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC))) at hinc₁_θ
      rw [← MSLanguage.LHom.comp_onBoundedFormula,
        inclusion_inf_left_comp_equivSubLInf, MSLanguage.LHom.comp_onBoundedFormula] at hinc₁_θ
      have h_in_ValC : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strMS_ValC
          ((MSLanguage.LHom.equivSingleSorted.symm (jRingToValC n)).onSentence
            (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)) := by
        let _ := strMS_ValC
        let _ := strSub₁
        exact ((equivSubL₁ n).toLHom.realize_onSentence _).mp hinc₁_θ
      have h_j : @Sentence.Realize (LValC n) F₀ strValC ((jRingToValC n).onSentence θ_ringC) :=
        (msLHom_realize_equivSingleSorted (jRingToValC n) F₀ strValC θ_ringC).mp h_in_ValC
      exact (@LHom.realize_onSentence _ _ F₀ strRingC strValC (jRingToValC n) hexp_j θ_ringC).mp
        h_j
    · intro hθ_rc
      have h_j : @Sentence.Realize (LValC n) F₀ strValC ((jRingToValC n).onSentence θ_ringC) :=
        (@LHom.realize_onSentence _ _ F₀ strRingC strValC (jRingToValC n) hexp_j θ_ringC).mpr hθ_rc
      have h_in_ValC : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strMS_ValC
          ((MSLanguage.LHom.equivSingleSorted.symm (jRingToValC n)).onSentence
            (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)) :=
        (msLHom_realize_equivSingleSorted (jRingToValC n) F₀ strValC θ_ringC).mpr h_j
      have hinc₂_θ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂
          ((MSLanguage.Sublanguage.inclusion inf_le_right).onSentence θ_MS) := by
        rw [← hθ_eq_MS]
        change @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂
            ((MSLanguage.Sublanguage.inclusion inf_le_right).onBoundedFormula
              ((equivSubLInf n).toLHom.onBoundedFormula
                (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)))
        rw [← MSLanguage.LHom.comp_onBoundedFormula,
          inclusion_inf_right_comp_equivSubLInf, MSLanguage.LHom.comp_onBoundedFormula]
        let _ := strMS_ValC
        let _ := strSub₂
        exact ((equivSubL₂ n).toLHom.realize_onSentence _).mpr h_in_ValC
      have hφ₂_sub₂ :
          @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂ φ₂_MS := by
        let _ := strSub₂
        exact MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₂ (fun _ : Unit ↦ F₀)
          fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact hinc₂_θ
      have hφ₂_ValC : @Sentence.Realize (LValC n) F₀ strValC (σc ⟹ valAtConst n) := by
        let _ := strMS_ValC
        let _ := strSub₂
        dsimp only [φ₂_MS] at hφ₂_sub₂
        rw [MSLanguage.LEquiv.onSentence_apply,
          (equivSubL₂ n).toLHom.realize_onSentence] at hφ₂_sub₂
        have h := @MSLanguage.MSSentence.realize_equivSingleSorted (LValC n) F₀ strValC
          (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst n))
        rw [Equiv.apply_symm_apply] at h
        exact h.mpr hφ₂_sub₂
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at hφ₂_ValC
      exact hφ₂_ValC hσc_true
  -- Lift `φ` from `Type 0` models of `T` to arbitrary `Type w` models of `T` via `⊨ᵇ` on formulas.
  let defForm : (LValN n).Formula (Fin 1) := defValForm φ
  have hT_ent_defForm : T ⊨ᵇ defForm := by
    rw [Theory.models_formula_iff]
    intro M v
    let strM : (LValN n).Structure M := inferInstance
    let SM : Language.valuedRing.Structure M :=
      @LHom.reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M strM
    have hexp_c : @LHom.IsExpansionOn _ _
        (Language.valuedRing.lhomWithConstants (Fin n)) M SM strM :=
      @LHom.isExpansionOn_reduct _ _ (Language.valuedRing.lhomWithConstants (Fin n)) M strM
    have hM_vf : @Theory.Model _ M SM Theory.valuedField := by
      refine (@Theory.model_iff _ M SM Theory.valuedField).mpr fun σ hσ ↦ ?_
      exact (@LHom.realize_onSentence _ _ M SM strM
        (Language.valuedRing.lhomWithConstants (Fin n)) hexp_c σ).mp
        (M.is_model.realize_of_mem _ (hvf ⟨σ, hσ, rfl⟩))
    let fldM : _root_.Field M := @_root_.FirstOrder.ValuedField.fieldOfModelValuedField M SM hM_vf
    let _ : _root_.Field M := fldM
    let uM : ValuationSubring M :=
      @_root_.FirstOrder.ValuedField.valuationSubringOfModel M SM hM_vf
    have hval_eq : @_root_.FirstOrder.ValuedField.valStructure M fldM uM = SM :=
      @_root_.FirstOrder.ValuedField.valStructure_valuationSubringOfModel M SM hM_vf
    let cM : Fin n → M := fun i ↦ strM.funMap (Language.valuedRing.con i) Fin.elim0
    have hstr_eq : valWithConstStructure uM cM = strM := by
      refine valWithConstStructure_eq_of_reduct uM strM
        (fun f x ↦ (congrArg (fun S ↦ S.funMap (Sum.inl f) x) hval_eq).symm)
        (fun y ↦ ?_)
      change y ∈ uM ↔ SM.RelMap Language.valuedRing.valRel ![y]
      rw [← hval_eq]
      rfl
    have hmod_uM : @Theory.Model _ M (valWithConstStructure uM cM) T := hstr_eq.symm ▸ M.is_model
    have hiff_uM := hφ_zero M cM uM hmod_uM (v 0)
    have hv_eq : ![v 0] = v := by ext i; fin_cases i; rfl
    rw [hv_eq] at hiff_uM
    have hreal_uM :
        @Language.Formula.Realize (LValN n) M (valWithConstStructure uM cM) _ defForm v :=
      (realize_defValForm φ cM uM v).mpr hiff_uM
    exact @Eq.ndrec _ (valWithConstStructure uM cM)
      (fun S ↦ @Language.Formula.Realize (LValN n) M S _ defForm v)
      hreal_uM strM hstr_eq
  refine ⟨φ, fun F _ c u huT x ↦ ?_⟩
  let _ : (LValN n).Structure F := valWithConstStructure u c
  have hreal : @Language.Formula.Realize (LValN n) F (valWithConstStructure u c) _ defForm ![x] :=
    hT_ent_defForm.realize_formula F (v := ![x])
  exact (realize_defValForm φ c u ![x]).mp hreal

/-- **Parametric Beth Definability Theorem for Valued Fields.** For any
$(\mathcal{L}_{\mathrm{val}} \cup \{c_0, \dots, c_{n-1}\})$-theory `T` extending the lifted
theory of valued fields, implicit uniqueness of the valuation subring on models in `Type u` is
equivalent to the existence of a single $\mathcal{L}_{\mathrm{ring}}$-formula `φ` uniformly
defining the valuation subring from the constants in every model of `T` in `Type u`. -/
theorem beth_definability_valuedField_withConstants {n : ℕ}
    {T : (Language.valuedRing.withConstants (Fin n)).Theory}
    (hvf : (Language.lhomWithConstants Language.valuedRing (Fin n)).onTheory
      _root_.FirstOrder.Language.Theory.valuedField ⊆ T) :
    (∀ (F : Type u) [_root_.Field F] (c : Fin n → F) (u₁ u₂ : ValuationSubring F),
      @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u₁ c) T →
      @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u₂ c) T → u₁ = u₂) ↔
    ∃ φ : _root_.FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin n),
      ∀ (F : Type u) [_root_.Field F] (c : Fin n → F) (u : ValuationSubring F),
        @_root_.FirstOrder.Language.Theory.Model _ F (valWithConstStructure u c) T →
        ∀ x : F, x ∈ u ↔
          @_root_.FirstOrder.Language.Formula.Realize _root_.FirstOrder.Language.ring F
            (_root_.FirstOrder.Ring.compatibleRingOfRing F).toStructure _ φ (Sum.elim ![x] c) := by
  constructor
  · exact fun huniq ↦ exists_ringFormula_of_unique_model_withConstants.{u, u} hvf huniq
  · rintro ⟨φ, hφ⟩ F _ c u₁ u₂ h₁ h₂
    ext x
    exact (hφ F c u₁ h₁ x).trans (hφ F c u₂ h₂ x).symm

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Positive non-vacuity witness: for `n = 1`, the complete theory of `(ℚ, ⊤, ![5])` extends the
lifted theory of valued fields, uniquely determines the valuation subring in every model, and
therefore admits a uniform parametric $\mathcal{L}_{\mathrm{ring}}$-defining formula. -/
example :
    let T := @Language.completeTheory (valWithConstLang 1) ℚ
      (valWithConstStructure (⊤ : ValuationSubring ℚ) ![5])
    (Language.lhomWithConstants Language.valuedRing (Fin 1)).onTheory Theory.valuedField ⊆ T ∧
    ∃ φ : Language.ring.Formula (Fin 1 ⊕ Fin 1),
      ∀ (F : Type 0) [_root_.Field F] (c : Fin 1 → F) (u : ValuationSubring F),
        @Theory.Model _ F (valWithConstStructure u c) T →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (_root_.FirstOrder.Ring.compatibleRingOfRing F).toStructure _ φ (Sum.elim ![x] c) := by
  let T := @Language.completeTheory (valWithConstLang 1) ℚ
    (valWithConstStructure (⊤ : ValuationSubring ℚ) ![5])
  have hvf : (Language.lhomWithConstants Language.valuedRing (Fin 1)).onTheory
      Theory.valuedField ⊆ T := fun σ hσ ↦
    (model_valuedField_withConstants (⊤ : ValuationSubring ℚ) ![5]).realize_of_mem σ hσ
  refine ⟨hvf, exists_ringFormula_of_unique_model_withConstants.{0, 0} hvf ?_⟩
  intro F _ c u₁ u₂ h₁ h₂
  let σ_all : Language.valuedRing.Sentence :=
    ∀' (_root_.FirstOrder.ValuedField.valPred
      (_root_.FirstOrder.ValuedField.ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 1))))
  have hσ_mem : (Language.valuedRing.lhomWithConstants (Fin 1)).onSentence σ_all ∈ T := by
    change @Language.Sentence.Realize _ ℚ
      (valWithConstStructure (⊤ : ValuationSubring ℚ) ![5]) _
    rw [realize_lhomWithConstants_onSentence]
    let _ := _root_.FirstOrder.ValuedField.valStructure (⊤ : ValuationSubring ℚ)
    simp only [σ_all, Language.Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      _root_.FirstOrder.ValuedField.realize_valPred]
    intro _
    exact ValuationSubring.mem_top _
  have htop : ∀ u : ValuationSubring F,
      @Theory.Model _ F (valWithConstStructure u c) T → u = ⊤ := by
    intro u hu
    have hreal := hu.realize_of_mem _ hσ_mem
    rw [realize_lhomWithConstants_onSentence] at hreal
    let _ := _root_.FirstOrder.ValuedField.valStructure u
    simp only [σ_all, Language.Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      _root_.FirstOrder.ValuedField.realize_valPred] at hreal
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    simpa [Fin.snoc] using hreal x
  rw [htop u₁ h₁, htop u₂ h₂]

/-- Sharpness witness: for `n = 1`, the bare lifted theory of valued fields fails implicit
uniqueness on `(ℚ, ![5])` (witnessed by the `5`-adic valuation subring versus `⊤`), and therefore
admits no uniform parametric $\mathcal{L}_{\mathrm{ring}}$-defining formula. -/
example :
    ¬ ∃ φ : Language.ring.Formula (Fin 1 ⊕ Fin 1),
      ∀ (F : Type 0) [_root_.Field F] (c : Fin 1 → F) (u : ValuationSubring F),
        @Theory.Model _ F (valWithConstStructure u c)
          ((Language.lhomWithConstants Language.valuedRing (Fin 1)).onTheory
            Theory.valuedField) →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (_root_.FirstOrder.Ring.compatibleRingOfRing F).toStructure _ φ (Sum.elim ![x] c) := by
  intro h
  have huniq := (beth_definability_valuedField_withConstants.{0} (n := 1) (Set.Subset.refl _)).mpr h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u₀ : ValuationSubring ℚ := (Rat.padicValuation 5).valuationSubring
  have hne : u₀ ≠ ⊤ := by
    intro htop
    have hmem : (5⁻¹ : ℚ) ∈ u₀ := htop ▸ ValuationSubring.mem_top _
    have hndvd : ¬ 5 ∣ (5⁻¹ : ℚ).den := Rat.padicValuation_le_one_iff.mp hmem
    norm_num at hndvd
  exact hne (huniq ℚ ![5] u₀ ⊤
    (model_valuedField_withConstants u₀ ![5])
    (model_valuedField_withConstants ⊤ ![5]))

end PaperLib.FirstOrder.ValuedField
