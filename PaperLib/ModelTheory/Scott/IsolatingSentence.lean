module

public import PaperLib.ModelTheory.Scott.Hierarchy
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import TauCeti.ModelTheory.Infinitary.Infinite

import TauCeti.ModelTheory.Complexity
import TauCeti.ModelTheory.Scott.DenseLinearOrder
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Explicit $\Pi^{\mathrm{inf}}_2$ Isolating Sentences for Classical Structures

This module constructs and characterizes explicit $\Pi^{\mathrm{inf}}_2$ sentences in
$\mathcal{L}_{\omega_1\omega}$ that isolate finite relational structures (over finite relational
languages) and the classical countably infinite $\aleph_0$-categorical structures (countably
infinite pure sets, countable nonempty dense linear orders without endpoints, and countable simple
graphs with the extension property) up to isomorphism.

## Main declarations

- `FirstOrder.Language.isInfSigma_cardGe_toInf`,
  `FirstOrder.Language.isInfPi_infiniteSentence`,
  `TauCeti.realize_infiniteSentence_empty_iff_nonempty_equiv`: syntactic $\Sigma^{\mathrm{inf}}_1$
  and $\Pi^{\mathrm{inf}}_2$ complexity bounds for `FirstOrder.Language.Sentence.cardGe` and
  `FirstOrder.Language.infiniteSentence`, and isomorphism characterization of countable models of
  `Language.empty.infiniteSentence`.
- `TauCeti.finitePiTwoSentence`, `TauCeti.finitePiTwoSentence_def`,
  `TauCeti.isInfPi_one_finitePiTwoSentence_of_isEmpty`,
  `TauCeti.isInfPi_finitePiTwoSentence`, `TauCeti.realize_finitePiTwoSentence_iff`,
  `TauCeti.realize_finitePiTwoSentence_self`: the $\Pi^{\mathrm{inf}}_2$ sentence conjoining the
  existential atomic diagram with the universal pigeonhole cardinality bound for finite structures
  over finite relational languages (sharpening to $\Pi^{\mathrm{inf}}_1$ when the carrier is empty),
  and its isomorphism characterization across arbitrary model cardinalities.
- `TauCeti.nonemptyDloSentence`, `TauCeti.nonemptyDloSentence_def`,
  `TauCeti.isInfPi_nonemptyDloSentence`, `TauCeti.realize_nonemptyDloSentence_iff`,
  `TauCeti.realize_nonemptyDloSentence_iff_nonempty_equiv`,
  `TauCeti.exists_nontrivial_realize_nonemptyDloSentence`,
  `TauCeti.exists_nontrivial_not_realize_nonemptyDloSentence`: the $\Pi^{\mathrm{inf}}_2$ sentence
  cutting out nonempty dense linear orders without endpoints, its countable isomorphism
  characterization, and nontrivial positive and negative witnesses.
- `TauCeti.randomGraphSentence`, `TauCeti.randomGraphSentence_def`,
  `TauCeti.isInfPi_randomGraphSentence`, `TauCeti.realize_randomGraphSentence_iff`,
  `SimpleGraph.HasExtensionProperty.realize_randomGraphSentence_iff_nonempty_equiv`,
  `TauCeti.exists_nontrivial_realize_randomGraphSentence`,
  `TauCeti.exists_nontrivial_not_realize_randomGraphSentence`: the $\Pi^{\mathrm{inf}}_2$ sentence
  cutting out simple graphs with the random-graph extension property, its countable isomorphism
  characterization, and nontrivial positive and negative witnesses.
-/

@[expose] public section

universe u v o uι w w'

namespace FirstOrder.Language

section Helpers

private theorem isQF_foldr_inf {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ l ih =>
    exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

private theorem isInfPi_one_toInf_of_isUniversal {L : Language.{u, v}} {ι : Type uι} {α : Type*}
    {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    (φ.toInf (ι := ι)).IsInfPi (1 : Ordinal.{o}) := by
  induction h with
  | of_isQF hqf => exact hqf.infHierarchySigned_toInf true 1
  | all _ ih =>
    rw [BoundedFormula.toInf_all, BoundedFormulaInf.isInfPi_def,
      BoundedFormulaInf.infHierarchySigned_all_true]
    exact ⟨le_rfl, ih⟩

end Helpers

/-- For every language `L` and natural number `n`, the infinitary embedding of the finitary
cardinality sentence `Sentence.cardGe L n` belongs to $\Sigma^{\mathrm{inf}}_1$. -/
theorem isInfSigma_cardGe_toInf (L : Language.{u, v}) {ι : Type uι} (n : ℕ) :
    ((Sentence.cardGe L n).toInf (ι := ι)).IsInfSigma (1 : Ordinal.{o}) := by
  rw [Sentence.cardGe, BoundedFormula.toInf_exs, BoundedFormulaInf.isInfSigma_def,
    BoundedFormulaInf.infHierarchySigned_exs_false_of_one_le le_rfl]
  refine (isQF_foldr_inf _ ?_).infHierarchySigned_toInf false 1
  intro φ hφ
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
  exact (BoundedFormula.IsAtomic.equal _ _).isQF.not

/-- For every language `L`, the countable infinitude sentence `L.infiniteSentence` belongs to
$\Pi^{\mathrm{inf}}_2$. -/
theorem isInfPi_infiniteSentence (L : Language.{u, v}) :
    L.infiniteSentence.IsInfPi (2 : Ordinal.{o}) := by
  rw [L.infiniteSentence_def, BoundedFormulaInf.isInfPi_def,
    BoundedFormulaInf.infHierarchySigned_iInf_true]
  exact ⟨one_le_two, fun n ↦ (isInfSigma_cardGe_toInf L n).isInfPi_of_lt one_lt_two⟩

end FirstOrder.Language

namespace TauCeti

open FirstOrder FirstOrder.Language Fin
open scoped Cardinal

section PureSet

/-- Over the empty language, a countable structure `N` satisfies `Language.empty.infiniteSentence`
if and only if `N` is isomorphic to any given countably infinite structure `M`. -/
theorem realize_infiniteSentence_empty_iff_nonempty_equiv
    {M : Type w} [Language.empty.Structure M] [Countable M] [Infinite M]
    {N : Type w'} [Language.empty.Structure N] [Countable N] :
    SentenceInf.Realize Language.empty.infiniteSentence N ↔
      Nonempty (M ≃[Language.empty] N) := by
  rw [Language.realize_infiniteSentence_iff, Language.empty.nonempty_equiv_iff,
    Cardinal.mk_eq_aleph0 M, Cardinal.lift_aleph0]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [Cardinal.mk_eq_aleph0 N, Cardinal.lift_aleph0]
  · have hN : Cardinal.aleph0 ≤ #N := by
      rw [← Cardinal.lift_le.{w}, Cardinal.lift_aleph0, ← h]
    exact Cardinal.infinite_iff.mpr hN

end PureSet

section FiniteStructure

private theorem isInfPi_one_cardLe_part {L : Language.{u, v}} (m : ℕ) :
    (((BoundedFormula.iSup
      fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ↦
        (&p.1.1).bdEqual &p.1.2 :
      L.BoundedFormula Empty (m + 1)).alls).toOmega).IsInfPi (1 : Ordinal.{o}) := by
  rw [BoundedFormulaInf.isInfPi_def]
  simp only [BoundedFormula.toInf_alls,
    BoundedFormulaInf.infHierarchySigned_alls_true_of_one_le le_rfl]
  have hqf :
      (BoundedFormula.iSup
        fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ↦
          (&p.1.1).bdEqual &p.1.2 :
        L.BoundedFormula Empty (m + 1)).IsQF :=
    BoundedFormula.IsQF.iSup fun _ ↦ (BoundedFormula.IsAtomic.equal _ _).isQF
  exact hqf.infHierarchySigned_toInf true 1

variable {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]

/-- The $\Pi^{\mathrm{inf}}_2$ isolating sentence of a finite structure `M` over a finite relation
language, conjoining the existential closure of the first-order atomic diagram of an enumeration of
`M` with the universal sentence asserting that every `(Nat.card M + 1)`-tuple has a duplicate
coordinate. -/
noncomputable def finitePiTwoSentence (M : Type w) [L.Structure M] [Finite M] : L.Sentenceω :=
  (firstOrderAtomicDiagram (L := L) (Finite.equivFin M).symm).exs.toOmega ⊓
    ((BoundedFormula.iSup
      fun p : {p : Fin (Nat.card M + 1) × Fin (Nat.card M + 1) // p.1 < p.2} ↦
        (&p.1.1).bdEqual &p.1.2 :
      L.BoundedFormula Empty (Nat.card M + 1)).alls).toOmega

/-- Explicit unfolding of `finitePiTwoSentence` into its existential atomic-diagram sentence and
universal pigeonhole cardinality-bound sentence. -/
theorem finitePiTwoSentence_def (M : Type w) [L.Structure M] [Finite M] :
    finitePiTwoSentence (L := L) M =
      (firstOrderAtomicDiagram (L := L) (Finite.equivFin M).symm).exs.toOmega ⊓
        ((BoundedFormula.iSup
          fun p : {p : Fin (Nat.card M + 1) × Fin (Nat.card M + 1) // p.1 < p.2} ↦
            (&p.1.1).bdEqual &p.1.2 :
          L.BoundedFormula Empty (Nat.card M + 1)).alls).toOmega :=
  rfl

/-- When `M` is empty, `finitePiTwoSentence M` belongs already to $\Pi^{\mathrm{inf}}_1$. -/
theorem isInfPi_one_finitePiTwoSentence_of_isEmpty (M : Type w) [L.Structure M] [IsEmpty M] :
    (finitePiTwoSentence (L := L) M).IsInfPi (1 : Ordinal.{o}) := by
  rw [finitePiTwoSentence_def, BoundedFormulaInf.isInfPi_def,
    BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨?_, isInfPi_one_cardLe_part (Nat.card M)⟩
  have h0 : Nat.card M = 0 := by simp
  have hgen : ∀ (k : ℕ) (a : Fin k → M), k = 0 →
      ((firstOrderAtomicDiagram (L := L) a).exs.toOmega).IsInfPi (1 : Ordinal.{o}) := by
    rintro k a rfl
    simpa using (isInfPi_firstOrderAtomicDiagram_toInf (L := L) a).mono zero_le_one
  exact hgen (Nat.card M) (Finite.equivFin M).symm h0

/-- Over a finite relation language, `finitePiTwoSentence M` belongs to $\Pi^{\mathrm{inf}}_2$ for
every finite structure `M`. -/
theorem isInfPi_finitePiTwoSentence (M : Type w) [L.Structure M] [Finite M] :
    (finitePiTwoSentence (L := L) M).IsInfPi (2 : Ordinal.{o}) := by
  rw [finitePiTwoSentence_def, BoundedFormulaInf.isInfPi_def,
    BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨?_, (isInfPi_one_cardLe_part (Nat.card M)).mono one_le_two⟩
  have hσ₁ :
      ((firstOrderAtomicDiagram (L := L) (Finite.equivFin M).symm).exs.toOmega).IsInfSigma
        (1 : Ordinal.{o}) := by
    rw [BoundedFormulaInf.isInfSigma_def]
    simp only [BoundedFormula.toInf_exs,
      BoundedFormulaInf.infHierarchySigned_exs_false_of_one_le le_rfl]
    exact (isInfSigma_firstOrderAtomicDiagram_toInf (L := L)
      (Finite.equivFin M).symm).mono zero_le_one
  exact hσ₁.isInfPi_of_lt one_lt_two

/-- Over a finite relational language, `finitePiTwoSentence M` holds in a structure `N` of any
cardinality if and only if `N` is isomorphic to `M`. -/
theorem realize_finitePiTwoSentence_iff [L.IsRelational]
    (M : Type w) [L.Structure M] [Finite M] {N : Type w'} [L.Structure N] :
    SentenceInf.Realize (finitePiTwoSentence (L := L) M) N ↔ Nonempty (M ≃[L] N) := by
  let a : Fin (Nat.card M) → M := (Finite.equivFin M).symm
  have ha_surj : Function.Surjective a := (Finite.equivFin M).symm.surjective
  have ha_inj : Function.Injective a := (Finite.equivFin M).symm.injective
  simp only [finitePiTwoSentence_def, SentenceInf.realize_inf, Sentence.realize_toInf,
    Sentence.Realize, BoundedFormula.realize_exs, BoundedFormula.realize_alls,
    BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual,
    realize_firstOrderAtomicDiagram_iff_sameAtomicType]
  constructor
  · rintro ⟨⟨b, hab⟩, hcard⟩
    obtain ⟨f, hf⟩ := hab.exists_embedding_comp_eq ha_surj
    have hsurj : Function.Surjective f := fun y ↦ by
      by_contra hy
      push Not at hy
      have hinj : Function.Injective (snoc (f ∘ a) y) := by
        intro i j hij
        induction i using lastCases <;> induction j using lastCases
        · rfl
        · simp only [snoc_last, snoc_castSucc, Function.comp_apply] at hij
          exact (hy (a _) hij.symm).elim
        · simp only [snoc_last, snoc_castSucc, Function.comp_apply] at hij
          exact (hy (a _) hij).elim
        · simp only [snoc_castSucc, Function.comp_apply] at hij
          exact congrArg castSucc (ha_inj (f.injective hij))
      obtain ⟨p, hp⟩ := hcard (snoc (f ∘ a) y)
      exact p.2.ne (hinj hp)
    exact ⟨⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, f.map_fun', f.map_rel'⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨e ∘ a, (sameAtomicType_iff _ _).mpr
      ⟨fun i j ↦ e.injective.eq_iff.symm, fun r g ↦ (e.map_rel r (a ∘ g)).symm⟩⟩, fun xs ↦ ?_⟩
    let g : Fin (Nat.card M + 1) → Fin (Nat.card M) := Finite.equivFin M ∘ e.symm ∘ xs
    obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hxs : xs i = xs j := e.symm.injective ((Finite.equivFin M).injective hg)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨⟨(i, j), hlt⟩, hxs⟩
    · exact (hij rfl).elim
    · exact ⟨⟨(j, i), hgt⟩, hxs.symm⟩

/-- Every finite structure over a finite relational language satisfies its own
`finitePiTwoSentence`. -/
@[simp]
theorem realize_finitePiTwoSentence_self [L.IsRelational]
    (M : Type w) [L.Structure M] [Finite M] :
    SentenceInf.Realize (finitePiTwoSentence (L := L) M) M :=
  (realize_finitePiTwoSentence_iff M).mpr ⟨.refl L M⟩

end FiniteStructure

section DenseLinearOrder

/-- The $\Pi^{\mathrm{inf}}_2$ sentence in `Language.order` asserting nonemptiness together with the
seven first-order axioms of dense linear orders without endpoints. -/
def nonemptyDloSentence : Language.order.Sentenceω :=
  ((BoundedFormula.equal (&0) (&0) : Language.order.BoundedFormula Empty 1).ex).toOmega ⊓
    ((leSymb : Language.order.Relations 2).reflexive.toOmega ⊓
      (leSymb : Language.order.Relations 2).antisymmetric.toOmega ⊓
      (leSymb : Language.order.Relations 2).transitive.toOmega ⊓
      (leSymb : Language.order.Relations 2).total.toOmega ⊓
      Language.order.noTopOrderSentence.toOmega ⊓
      Language.order.noBotOrderSentence.toOmega ⊓
      Language.order.denselyOrderedSentence.toOmega)

/-- Explicit unfolding of `nonemptyDloSentence` into its nonemptiness and first-order dense linear
order conjuncts. -/
theorem nonemptyDloSentence_def :
    nonemptyDloSentence =
      ((BoundedFormula.equal (&0) (&0) : Language.order.BoundedFormula Empty 1).ex).toOmega ⊓
        ((leSymb : Language.order.Relations 2).reflexive.toOmega ⊓
          (leSymb : Language.order.Relations 2).antisymmetric.toOmega ⊓
          (leSymb : Language.order.Relations 2).transitive.toOmega ⊓
          (leSymb : Language.order.Relations 2).total.toOmega ⊓
          Language.order.noTopOrderSentence.toOmega ⊓
          Language.order.noBotOrderSentence.toOmega ⊓
          Language.order.denselyOrderedSentence.toOmega) :=
  rfl

private theorem isQF_term_le {L : Language.{u, v}} [L.IsOrdered] {α : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.le t₂).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_term_lt {L : Language.{u, v}} [L.IsOrdered] {α : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.lt t₂).IsQF :=
  (isQF_term_le t₁ t₂).inf (isQF_term_le t₂ t₁).not

/-- The sentence `nonemptyDloSentence` belongs to $\Pi^{\mathrm{inf}}_2$. -/
theorem isInfPi_nonemptyDloSentence : nonemptyDloSentence.IsInfPi (2 : Ordinal.{o}) := by
  have huniv : ∀ {φ : Language.order.Sentence}, φ.IsUniversal →
      φ.toOmega.IsInfPi (2 : Ordinal.{o}) := fun h ↦
    (Language.isInfPi_one_toInf_of_isUniversal h).mono one_le_two
  have hall_ex_qf : ∀ {n : ℕ} {φ : Language.order.BoundedFormula Empty (n + 1)}, φ.IsQF →
      (φ.ex.toOmega).IsInfPi (2 : Ordinal.{o}) := by
    intro n φ hqf
    have hex : (φ.ex.toOmega).IsInfSigma (1 : Ordinal.{o}) := by
      rw [BoundedFormulaInf.isInfSigma_def]
      simp only [BoundedFormula.toInf_ex, BoundedFormulaInf.infHierarchySigned_ex_false]
      exact ⟨le_rfl, hqf.infHierarchySigned_toInf false 1⟩
    exact hex.isInfPi_of_lt one_lt_two
  rw [nonemptyDloSentence_def, BoundedFormulaInf.isInfPi_def]
  simp only [BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨hall_ex_qf (BoundedFormula.IsAtomic.equal _ _).isQF,
    ⟨⟨⟨⟨⟨⟨huniv leSymb.isUniversal_reflexive,
      huniv leSymb.isUniversal_antisymmetric⟩,
      huniv leSymb.isUniversal_transitive⟩,
      huniv leSymb.isUniversal_total⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · change BoundedFormulaInf.infHierarchySigned true 2
      ((∀' ∃' ∼((&1).le &0) : Language.order.Sentence).toOmega)
    simp only [BoundedFormula.toInf_all, BoundedFormulaInf.infHierarchySigned_all_true]
    exact ⟨one_le_two, hall_ex_qf (isQF_term_le _ _).not⟩
  · change BoundedFormulaInf.infHierarchySigned true 2
      ((∀' ∃' ∼((&0).le &1) : Language.order.Sentence).toOmega)
    simp only [BoundedFormula.toInf_all, BoundedFormulaInf.infHierarchySigned_all_true]
    exact ⟨one_le_two, hall_ex_qf (isQF_term_le _ _).not⟩
  · change BoundedFormulaInf.infHierarchySigned true 2
      ((∀' ∀' ((&0).lt &1 ⟹ ∃' ((&0).lt &2 ⊓ (&2).lt &1)) :
        Language.order.Sentence).toOmega)
    simp only [BoundedFormula.toInf_all, BoundedFormula.toInf_imp,
      BoundedFormulaInf.infHierarchySigned_all_true, BoundedFormulaInf.infHierarchySigned_imp]
    exact ⟨one_le_two, one_le_two, (isQF_term_lt _ _).infHierarchySigned_toInf false 2,
      hall_ex_qf ((isQF_term_lt _ _).inf (isQF_term_lt _ _))⟩

/-- A structure in `Language.order` satisfies `nonemptyDloSentence` if and only if it is a nonempty
model of `Language.order.dlo`. -/
@[simp, grind =]
theorem realize_nonemptyDloSentence_iff {N : Type w'} [Language.order.Structure N] :
    SentenceInf.Realize nonemptyDloSentence N ↔ Nonempty N ∧ N ⊨ Language.order.dlo := by
  rw [nonemptyDloSentence_def]
  simp only [SentenceInf.realize_inf, Sentence.realize_toInf]
  have hne : N ⊨ (BoundedFormula.equal (&0) (&0) : Language.order.BoundedFormula Empty 1).ex ↔
      Nonempty N := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, rfl⟩⟩
  have hdlo :
      (N ⊨ (leSymb : Language.order.Relations 2).reflexive ∧
        N ⊨ (leSymb : Language.order.Relations 2).antisymmetric ∧
        N ⊨ (leSymb : Language.order.Relations 2).transitive ∧
        N ⊨ (leSymb : Language.order.Relations 2).total ∧
        N ⊨ Language.order.noTopOrderSentence ∧
        N ⊨ Language.order.noBotOrderSentence ∧
        N ⊨ Language.order.denselyOrderedSentence) ↔ N ⊨ Language.order.dlo := by
    simp only [Language.dlo, Language.linearOrderTheory, Language.partialOrderTheory,
      Language.preorderTheory, Theory.model_union_iff, Theory.model_insert_iff,
      Theory.model_singleton_iff]
    tauto
  rw [hne]
  tauto

/-- For any countable nonempty dense linear order without endpoints `M`, a countable structure `N`
in `Language.order` satisfies `nonemptyDloSentence` if and only if `N` is isomorphic to `M`. -/
theorem realize_nonemptyDloSentence_iff_nonempty_equiv
    {M : Type w} [Language.order.Structure M] [M ⊨ Language.order.dlo] [Nonempty M] [Countable M]
    {N : Type w'} [Language.order.Structure N] [Countable N] :
    SentenceInf.Realize nonemptyDloSentence N ↔ Nonempty (M ≃[Language.order] N) := by
  rw [realize_nonemptyDloSentence_iff]
  refine ⟨fun ⟨_, _⟩ ↦ countable_potentialIso_iff_iso.mp (potentialIso_of_dlo M N),
    fun ⟨e⟩ ↦ ⟨e.toEquiv.symm.nonempty, StrongHomClass.theory_model e⟩⟩

/-- Nontrivial positive witness: `ℚ` equipped with its standard order structure satisfies
`nonemptyDloSentence`. -/
theorem exists_nontrivial_realize_nonemptyDloSentence :
    ∃ (M : Type) (_ : Language.order.Structure M) (_ : Nontrivial M),
      SentenceInf.Realize nonemptyDloSentence M := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  exact ⟨ℚ, inferInstance, inferInstance,
    realize_nonemptyDloSentence_iff.mpr ⟨inferInstance, inferInstance⟩⟩

/-- Nontrivial negative witness: `ℤ` equipped with its standard order structure does not satisfy
`nonemptyDloSentence` because it is not densely ordered. -/
theorem exists_nontrivial_not_realize_nonemptyDloSentence :
    ∃ (M : Type) (_ : Language.order.Structure M) (_ : Nontrivial M),
      ¬SentenceInf.Realize nonemptyDloSentence M := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  refine ⟨ℤ, inferInstance, inferInstance, ?_⟩
  rw [realize_nonemptyDloSentence_iff]
  rintro ⟨_, hdlo⟩
  have hdense : DenselyOrdered ℤ := Language.order.denselyOrdered_of_dlo ℤ
  obtain ⟨z, hz0, hz1⟩ := hdense.dense (0 : ℤ) 1 Int.zero_lt_one
  omega

end DenseLinearOrder

section RandomGraph

/-- The $\Pi^{\mathrm{inf}}_2$ sentence in `Language.graph` conjoining irreflexivity and symmetry of
adjacency with the countable conjunction over all `(k : ℕ)` and `S : Finset (Fin k)` of the
one-point extension axioms over distinct `k`-tuples. -/
noncomputable def randomGraphSentence : Language.graph.Sentenceω :=
  Language.adj.irreflexive.toOmega ⊓
    Language.adj.symmetric.toOmega ⊓
    BoundedFormulaInf.iInfAlong
      (IndexCoding.ofEncodableWith (Encodable.ofCountable (Σ k : ℕ, Finset (Fin k))))
      fun p ↦
        (((BoundedFormula.iInf fun q : {q : Fin p.1 × Fin p.1 // q.1 ≠ q.2} ↦
            ∼((&q.1.1).bdEqual &q.1.2)).imp
          (BoundedFormula.iInf fun i : Fin p.1 ↦
            ∼((&(Fin.last p.1)).bdEqual &i.castSucc) ⊓
              if i ∈ p.2 then
                Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc
              else
                ∼(Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc)).ex :
          Language.graph.BoundedFormula Empty p.1).alls).toOmega

/-- Explicit unfolding of `randomGraphSentence` into irreflexivity, symmetry, and the coded
countable conjunction of finitary one-point extension sentences. -/
theorem randomGraphSentence_def :
    randomGraphSentence =
      Language.adj.irreflexive.toOmega ⊓
        Language.adj.symmetric.toOmega ⊓
        BoundedFormulaInf.iInfAlong
          (IndexCoding.ofEncodableWith (Encodable.ofCountable (Σ k : ℕ, Finset (Fin k))))
          fun p ↦
            (((BoundedFormula.iInf fun q : {q : Fin p.1 × Fin p.1 // q.1 ≠ q.2} ↦
                ∼((&q.1.1).bdEqual &q.1.2)).imp
              (BoundedFormula.iInf fun i : Fin p.1 ↦
                ∼((&(Fin.last p.1)).bdEqual &i.castSucc) ⊓
                  if i ∈ p.2 then
                    Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc
                  else
                    ∼(Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc)).ex :
              Language.graph.BoundedFormula Empty p.1).alls).toOmega :=
  rfl

/-- The sentence `randomGraphSentence` belongs to $\Pi^{\mathrm{inf}}_2$. -/
theorem isInfPi_randomGraphSentence : randomGraphSentence.IsInfPi (2 : Ordinal.{o}) := by
  rw [randomGraphSentence_def, BoundedFormulaInf.isInfPi_def,
    BoundedFormulaInf.infHierarchySigned_inf,
    BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨⟨(Language.isInfPi_one_toInf_of_isUniversal
      Language.adj.isUniversal_irreflexive).mono one_le_two,
    (Language.isInfPi_one_toInf_of_isUniversal
      Language.adj.isUniversal_symmetric).mono one_le_two⟩, ?_⟩
  rw [BoundedFormulaInf.infHierarchySigned_iInfAlong_true]
  refine ⟨one_le_two, fun p ↦ ?_⟩
  simp only [BoundedFormula.toInf_alls,
    BoundedFormulaInf.infHierarchySigned_alls_true_of_one_le one_le_two,
    BoundedFormula.toInf_imp, BoundedFormulaInf.infHierarchySigned_imp]
  have hqf₁ :
      (BoundedFormula.iInf fun q : {q : Fin p.1 × Fin p.1 // q.1 ≠ q.2} ↦
        ∼((&q.1.1).bdEqual &q.1.2) :
        Language.graph.BoundedFormula Empty p.1).IsQF :=
    BoundedFormula.IsQF.iInf fun _ ↦ (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hqf₂ :
      (BoundedFormula.iInf fun i : Fin p.1 ↦
        ∼((&(Fin.last p.1)).bdEqual &i.castSucc) ⊓
          if i ∈ p.2 then
            Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc
          else
            ∼(Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc) :
        Language.graph.BoundedFormula Empty (p.1 + 1)).IsQF := by
    refine BoundedFormula.IsQF.iInf fun i ↦ (BoundedFormula.IsAtomic.equal _ _).isQF.not.inf ?_
    by_cases hi : i ∈ p.2
    · simp only [hi, ↓reduceIte]
      exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · simp only [hi, ↓reduceIte]
      exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  refine ⟨hqf₁.infHierarchySigned_toInf false 2, ?_⟩
  have hex :
      (((BoundedFormula.iInf fun i : Fin p.1 ↦
        ∼((&(Fin.last p.1)).bdEqual &i.castSucc) ⊓
          if i ∈ p.2 then
            Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc
          else
            ∼(Language.adj.boundedFormula₂ (&(Fin.last p.1)) &i.castSucc) :
        Language.graph.BoundedFormula Empty (p.1 + 1)).ex).toOmega).IsInfSigma
          (1 : Ordinal.{o}) := by
    rw [BoundedFormulaInf.isInfSigma_def]
    simp only [BoundedFormula.toInf_ex, BoundedFormulaInf.infHierarchySigned_ex_false]
    exact ⟨le_rfl, hqf₂.infHierarchySigned_toInf false 1⟩
  exact hex.isInfPi_of_lt one_lt_two

/-- A structure `W` in `Language.graph` satisfies `randomGraphSentence` if and only if `W` models
`Language.Theory.simpleGraph` and the induced simple graph has the extension property. -/
theorem realize_randomGraphSentence_iff {W : Type w'} [Language.graph.Structure W] :
    SentenceInf.Realize randomGraphSentence W ↔
      ∃ h : W ⊨ Language.Theory.simpleGraph,
        (@Language.simpleGraphOfStructure W _ h).HasExtensionProperty := by
  rw [randomGraphSentence_def, SentenceInf.realize_inf, SentenceInf.realize_inf,
    Sentence.realize_toInf, Sentence.realize_toInf, SentenceInf.realize_def,
    FormulaInf.realize_def, BoundedFormulaInf.realize_iInfAlong]
  have hsg : (W ⊨ Language.adj.irreflexive ∧ W ⊨ Language.adj.symmetric) ↔
      W ⊨ Language.Theory.simpleGraph := by
    simp only [Language.Theory.simpleGraph, Theory.model_insert_iff, Theory.model_singleton_iff]
  constructor
  · rintro ⟨hW0, hext⟩
    have hW : W ⊨ Language.Theory.simpleGraph := hsg.mp hW0
    refine ⟨hW, ?_⟩
    let H : SimpleGraph W := @Language.simpleGraphOfStructure W _ hW
    classical
    refine SimpleGraph.hasExtensionProperty_def.mpr fun s t hst ↦ ?_
    let u : Finset W := s ∪ t
    let e : u ≃ Fin u.card := u.equivFin
    let xs : Fin u.card → W := Subtype.val ∘ e.symm
    have hxs_inj : Function.Injective xs := Subtype.val_injective.comp e.symm.injective
    let S : Finset (Fin u.card) := Finset.univ.filter fun i ↦ xs i ∈ s
    have hp := hext ⟨u.card, S⟩
    simp only [BoundedFormula.toInf_alls, BoundedFormulaInf.realize_alls,
      BoundedFormula.realize_toInf] at hp
    have hp' := hp xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iInf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var,
      Sum.elim_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      snoc_last, snoc_castSucc] at hp'
    obtain ⟨y, hy⟩ := hp' fun q hq ↦ q.2 (hxs_inj hq)
    have hmem {v : W} (hv : v ∈ u) : ∃ i, xs i = v :=
      ⟨e ⟨v, hv⟩, by simp [xs, e]⟩
    have hy_ne (i : Fin u.card) : y ≠ xs i := (hy i).1
    have hy_adj (i : Fin u.card) : H.Adj y (xs i) ↔ xs i ∈ s := by
      have h2 := (hy i).2
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, BoundedFormula.realize_rel₂, Term.realize_var,
          Sum.elim_inr, snoc_last, snoc_castSucc] at h2
        have his : xs i ∈ s := (Finset.mem_filter.mp hi).2
        exact iff_of_true h2 his
      · simp only [hi, ↓reduceIte, BoundedFormula.realize_not,
          BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr,
          snoc_last, snoc_castSucc] at h2
        have his : xs i ∉ s := fun hs ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)
        exact iff_of_false h2 his
    refine ⟨y, fun hyt ↦ ?_, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hmem (Finset.mem_union_right s hyt)
      exact hy_ne i hi.symm
    · obtain ⟨i, rfl⟩ := hmem (Finset.mem_union_left t hv)
      exact (hy_adj i).mpr hv
    · obtain ⟨i, rfl⟩ := hmem (Finset.mem_union_right s hw)
      exact fun hadj ↦ Finset.disjoint_right.mp hst hw ((hy_adj i).mp hadj)
  · rintro ⟨hW, hH⟩
    refine ⟨hsg.mpr hW, fun ⟨k, S⟩ ↦ ?_⟩
    simp only [BoundedFormula.toInf_alls, BoundedFormulaInf.realize_alls,
      BoundedFormula.realize_toInf]
    intro xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iInf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var,
      Sum.elim_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      snoc_last, snoc_castSucc]
    intro hdist
    have hxs_inj : Function.Injective xs := fun i j hij ↦ by
      by_contra hne
      exact hdist ⟨(i, j), hne⟩ hij
    obtain ⟨y, hy_ne, hy_adj⟩ :=
      hH.exists_adj_iff xs (fun i ↦ i ∈ S) fun i j hij ↦ by rw [hxs_inj hij]
    refine ⟨y, fun i ↦ ⟨hy_ne i, ?_⟩⟩
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, BoundedFormula.realize_rel₂, Term.realize_var,
        Sum.elim_inr, snoc_last, snoc_castSucc]
      exact (hy_adj i).mpr hi
    · simp only [hi, ↓reduceIte, BoundedFormula.realize_not,
        BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr,
        snoc_last, snoc_castSucc]
      exact fun hadj ↦ hi ((hy_adj i).mp hadj)

/-- Nontrivial positive witness: the Rado graph on `ℕ` satisfies `randomGraphSentence`. -/
theorem exists_nontrivial_realize_randomGraphSentence :
    ∃ (V : Type) (_ : Language.graph.Structure V) (_ : Nontrivial V),
      SentenceInf.Realize randomGraphSentence V := by
  let _ : Language.graph.Structure ℕ := radoGraph.structure
  refine ⟨ℕ, inferInstance, inferInstance, ?_⟩
  rw [realize_randomGraphSentence_iff]
  refine ⟨Language.simpleGraph_model radoGraph, ?_⟩
  rw [SimpleGraph.simpleGraphOfStructure]
  exact hasExtensionProperty_radoGraph

/-- Nontrivial negative witness: the complete graph on `Fin 2` does not satisfy
`randomGraphSentence` because no vertex lies outside `Finset.univ`. -/
theorem exists_nontrivial_not_realize_randomGraphSentence :
    ∃ (V : Type) (_ : Language.graph.Structure V) (_ : Nontrivial V),
      ¬SentenceInf.Realize randomGraphSentence V := by
  let G : SimpleGraph (Fin 2) := ⊤
  let _ : Language.graph.Structure (Fin 2) := G.structure
  refine ⟨Fin 2, inferInstance, inferInstance, ?_⟩
  rw [realize_randomGraphSentence_iff]
  rintro ⟨hV, hG⟩
  rw [SimpleGraph.simpleGraphOfStructure] at hG
  obtain ⟨z, hzt, -⟩ :=
    SimpleGraph.hasExtensionProperty_def.mp hG ∅ Finset.univ (Finset.disjoint_empty_left _)
  exact hzt (Finset.mem_univ z)

end RandomGraph

end TauCeti

namespace SimpleGraph.HasExtensionProperty

open FirstOrder FirstOrder.Language TauCeti

/-- For any countable simple graph `G` with the extension property, a countable structure `W` in
`Language.graph` satisfies `randomGraphSentence` if and only if `W` is isomorphic to
`G.structure`. -/
theorem realize_randomGraphSentence_iff_nonempty_equiv
    {V : Type w} [Countable V] {G : SimpleGraph V} (hG : G.HasExtensionProperty)
    {W : Type w'} [Language.graph.Structure W] [Countable W] :
    let := G.structure
    SentenceInf.Realize randomGraphSentence W ↔ Nonempty (V ≃[Language.graph] W) := by
  let := G.structure
  rw [realize_randomGraphSentence_iff]
  constructor
  · rintro ⟨hW, hH⟩
    obtain ⟨e⟩ := hG.nonempty_iso hH
    have heqv := e.toLanguageEquiv
    have hS : (@Language.simpleGraphOfStructure W _ hW).structure = ‹_› :=
      @Language.structure_simpleGraphOfStructure W _ hW
    rw [hS] at heqv
    exact ⟨heqv⟩
  · rintro ⟨e⟩
    have hW : W ⊨ Language.Theory.simpleGraph := StrongHomClass.theory_model e
    refine ⟨hW, hG.of_potentialIso ?_⟩
    have hS : (@Language.simpleGraphOfStructure W _ hW).structure = ‹_› :=
      @Language.structure_simpleGraphOfStructure W _ hW
    rw [hS]
    exact e.potentialIso

end SimpleGraph.HasExtensionProperty
