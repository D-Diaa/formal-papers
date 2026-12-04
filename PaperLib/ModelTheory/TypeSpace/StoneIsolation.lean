module

public import Mathlib.ModelTheory.Topology.Types

import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
import PaperLib.ModelTheory.Semantics.Lindenbaum.Examples
import PaperLib.ModelTheory.Semantics.Lindenbaum.Quantifiers
import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.Semantics

/-!
# Stone-Space Isolation, Atom Formulas, and Baire Category Density

This module develops Stone-space isolation in spaces of complete types `T.CompleteType α` and
finitary atom formulas over a first-order theory `T`:

1. **Stone-Space Isolation and Baire Category Density**:
   `PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated` characterizes isolated points in
   the Stone space `T.CompleteType α` via basic clopen singletons `T.typesWith φ = {p}`, openness
   of `{p}`, and syntactic implication over `(L.lhomWithConstants α).onTheory T`, packaged as an
   equivalence list in `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_tfae`.
   Topological density of isolated complete `α`-types is characterized syntactically by
   `PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_iff` and holds
   automatically whenever `T.CompleteType α` is countable by the Baire category theorem
   (`PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_of_countable`).
2. **Atom Formulas and Mandatory Realization**:
   `PaperLib.FirstOrder.Language.Theory.IsAtomFormula` defines consistent formulas deciding all
   formulas of the same arity modulo `T`, bridged to Stone-space isolation on `Fin n` via
   `PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence` and
   `PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin`
   (`PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_fin_iff_exists_isAtomFormula`,
   `PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_fin_iff`). Over
   complete theories, isolated `n`-types are realized in every nonempty model
   (`PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated.exists_typeOf_eq`).
3. **Nontrivial Positive and Negative Witnesses**:
   Domain-authentic `[Nontrivial]` witnesses for `Theory.CompleteType.IsIsolated` and
   `Theory.IsAtomFormula` (`Fin 2` over `Language.empty` vs `ℤ` over `Language.empty[[ℕ]]`).

## Main definitions

- `PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated`: topological isolation in
  `T.CompleteType α`.
- `PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence`: converts `L.BoundedFormula Empty n`
  to `L[[Fin n]].Sentence`.
- `PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin`: converts `L[[Fin n]].Sentence` to
  `L.BoundedFormula Empty n`.
- `PaperLib.FirstOrder.Language.Theory.IsAtomFormula`: consistent finitary formulas deciding all
  formulas of the same arity modulo `T`.
- `PaperLib.FirstOrder.Language.Theory.IsAtomFormula.isolatedType`: the unique complete
  `Fin n`-type isolated by an atom formula.

## Main results

- `PaperLib.FirstOrder.Language.Theory.typesWith_nonempty_iff`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_exists_models_imp`,
  and the satisfiability variant
  `Theory.CompleteType.isIsolated_iff_exists_satisfiable_and_models_imp`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_tfae`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_iff`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_of_countable`.
- `PaperLib.FirstOrder.Language.Theory.IsAtomFormula.existsUnique_mem`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated.exists_isAtomFormula`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_fin_iff_exists_isAtomFormula`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated.exists_typeOf_eq`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_fin_iff`.
- `PaperLib.FirstOrder.Language.isAtomFormula_empty_fin_two_eq01`,
  `PaperLib.FirstOrder.Language.typesWith_eq01_empty_fin_two`,
  `PaperLib.FirstOrder.Language.isIsolated_typeOf_empty_fin_two_zero_zero`,
  `PaperLib.FirstOrder.Language.not_isAtomFormula_empty_fin_two_top`,
  `PaperLib.FirstOrder.Language.not_isIsolated_typeOf_empty_withConstants_nat_int_neg_one`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_isIsolated`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_not_isIsolated`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_isAtomFormula`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_not_isAtomFormula`.

## References

- R. L. Vaught, *Denumerable models of complete theories*, in *Infinitistic Methods* (Warsaw,
  1959), Pergamon Press / PWN, 1961; reprinted in *Classic Papers in Logic* (2003),
  `doi:10.1142/9789812564894_0028`.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42,
  Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`.
- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217, Springer,
  2002, `doi:10.1007/b98860`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, 2012, `doi:10.1017/cbo9781139015417`.

## Tags

model theory, type space, Stone topology, isolated type, atom formula, Baire category theorem
-/

public section

open Set FirstOrder FirstOrder.Language TopologicalSpace

universe u v w w'

namespace PaperLib.FirstOrder.Language

/-! ### 1. Stone-Space Isolation and Baire Category Density -/

section StoneIsolation

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- The basic clopen set `T.typesWith φ` in `T.CompleteType α` is nonempty if and only if
`insert φ ((L.lhomWithConstants α).onTheory T)` is satisfiable. -/
theorem Theory.typesWith_nonempty_iff (φ : L[[α]].Sentence) :
    (T.typesWith φ).Nonempty ↔
      (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable := by
  have heq : T.typesWith φ = {p : T.CompleteType α | ({φ} : L[[α]].Theory) ⊆ ↑p} := by
    ext p
    simp [singleton_subset_iff]
  rw [heq, nonempty_iff_ne_empty, Ne,
    Language.Theory.CompleteType.setOfPred_subset_eq_empty_iff, not_not, union_singleton]

namespace Theory.CompleteType

/-- A complete type `p : T.CompleteType α` is *isolated* if some sentence `φ : L[[α]].Sentence`
cuts out `{p}` as its basic clopen neighborhood `T.typesWith φ` in the Stone space
`T.CompleteType α`. -/
@[expose]
def IsIsolated (p : T.CompleteType α) : Prop :=
  ∃ φ : L[[α]].Sentence, T.typesWith φ = {p}

/-- Definitional unfolding of `Theory.CompleteType.IsIsolated`. -/
theorem isIsolated_def (p : T.CompleteType α) :
    IsIsolated p = (∃ φ : L[[α]].Sentence, T.typesWith φ = {p}) := rfl

/-- Characterization of `Theory.CompleteType.IsIsolated` as a singleton basic clopen
`T.typesWith φ`. -/
@[grind =]
theorem isIsolated_iff {p : T.CompleteType α} :
    IsIsolated p ↔ ∃ φ : L[[α]].Sentence, T.typesWith φ = {p} := Iff.rfl

private lemma mem_of_mem_imp (p : T.CompleteType α) {φ ψ : L[[α]].Sentence}
    (himp : φ.imp ψ ∈ p) (hφ : φ ∈ p) : ψ ∈ p := by
  refine p.isMaximal.mem_of_models (Language.Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have h1 := M.is_model.realize_of_mem _ himp
  rw [Language.Sentence.realize_imp] at h1
  exact h1 (M.is_model.realize_of_mem _ hφ)

private lemma onTheory_models_imp_of_typesWith_eq_singleton {p : T.CompleteType α}
    {φ τ : L[[α]].Sentence} (htypes : T.typesWith φ = {p}) (hτ : τ ∈ p) :
    (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp τ := by
  rw [← Language.Theory.CompleteType.setOfPred_mem_eq_univ_iff]
  ext q
  simp only [mem_ofPred_eq, mem_univ, iff_true]
  rcases q.mem_or_not_mem φ with hqφ | hqφn
  · obtain rfl : q = p := mem_singleton_iff.mp
      (htypes ▸ (Language.Theory.CompleteType.mem_typesWith_iff φ q).mpr hqφ)
    refine q.isMaximal.mem_of_models (Language.Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Language.Sentence.realize_imp]
    exact fun _ ↦ M.is_model.realize_of_mem τ hτ
  · refine q.isMaximal.mem_of_models (Language.Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Language.Sentence.realize_imp]
    exact fun hMφ ↦
      absurd hMφ ((Language.Sentence.realize_not M).mp (M.is_model.realize_of_mem φ.not hqφn))

/-- A complete type `p : T.CompleteType α` is isolated if and only if `{p}` is open in the Stone
topology on `T.CompleteType α`. -/
theorem isIsolated_iff_isOpen_singleton {p : T.CompleteType α} :
    IsIsolated p ↔ IsOpen ({p} : Set (T.CompleteType α)) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ _root_.CompleteType.isOpen_typesWith φ, fun ho ↦ ?_⟩
  obtain ⟨_, ⟨⟨φ, rfl⟩, hpφ, hsub⟩⟩ :=
    _root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp ho p (mem_singleton p)
  exact ⟨φ, Subset.antisymm hsub (singleton_subset_iff.mpr hpφ)⟩

/-- Syntactic characterization of Stone-space isolation: `p : T.CompleteType α` is isolated if
and only if some sentence `φ ∈ p` entails every `ψ ∈ p` modulo
`(L.lhomWithConstants α).onTheory T`. -/
theorem isIsolated_iff_exists_models_imp {p : T.CompleteType α} :
    IsIsolated p ↔
      ∃ φ : L[[α]].Sentence,
        φ ∈ p ∧ ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (Language.Theory.CompleteType.mem_typesWith_iff φ p).mp (hφ.symm ▸ mem_singleton p),
      fun _ hψ ↦ onTheory_models_imp_of_typesWith_eq_singleton hφ hψ⟩
  · rintro ⟨φ, hpφ, himp⟩
    refine ⟨φ, Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.mpr hpφ)⟩
    rw [mem_singleton_iff]
    have hsub : (p : L[[α]].Theory) ⊆ (q : L[[α]].Theory) := fun ψ hψ ↦
      mem_of_mem_imp q (q.mem_of_models (himp ψ hψ)) hq
    refine SetLike.ext fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ hsub hψ⟩
    by_contra hnp
    exact ((q.not_mem_iff ψ).mp (hsub ((p.not_mem_iff ψ).mpr hnp))) hψ

/-- Deductive characterization of Stone-space isolation: `p : T.CompleteType α` is isolated if
and only if some sentence `φ : L[[α]].Sentence` is satisfiable with
`(L.lhomWithConstants α).onTheory T` and entails every `ψ ∈ p` modulo
`(L.lhomWithConstants α).onTheory T`. -/
theorem isIsolated_iff_exists_satisfiable_and_models_imp {p : T.CompleteType α} :
    IsIsolated p ↔
      ∃ φ : L[[α]].Sentence,
        (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable ∧
          ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ := by
  rw [isIsolated_iff_exists_models_imp]
  refine ⟨fun ⟨φ, hpφ, himp⟩ ↦
    ⟨φ, p.isMaximal.1.mono (insert_subset hpφ p.subset), himp⟩,
    fun ⟨φ, hsat, himp⟩ ↦ ⟨φ, ?_, himp⟩⟩
  by_contra hnp
  obtain ⟨M⟩ := hsat
  have hM := Language.Theory.model_insert_iff.mp M.is_model
  have : M ⊨ (L.lhomWithConstants α).onTheory T := hM.2
  have h1 := (himp φ.not ((p.not_mem_iff φ).mpr hnp)).realize_sentence M
  rw [Language.Sentence.realize_imp] at h1
  exact (Language.Sentence.realize_not M).mp (h1 hM.1) hM.1

/-- Equivalence of clopen-singleton, open-singleton, and syntactic characterizations of isolated
complete types in `T.CompleteType α`. -/
theorem isIsolated_tfae (p : T.CompleteType α) :
    List.TFAE [
      IsIsolated p,
      IsOpen ({p} : Set (T.CompleteType α)),
      ∃ φ : L[[α]].Sentence,
        φ ∈ p ∧ ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ,
      ∃ φ : L[[α]].Sentence,
        (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable ∧
          ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ] := by
  tfae_have 1 ↔ 2 := isIsolated_iff_isOpen_singleton
  tfae_have 1 ↔ 3 := isIsolated_iff_exists_models_imp
  tfae_have 1 ↔ 4 := isIsolated_iff_exists_satisfiable_and_models_imp
  tfae_finish

/-- **Syntactic Density Criterion for Isolated Complete Types**: isolated complete `α`-types are
dense in `T.CompleteType α` if and only if every sentence `φ : L[[α]].Sentence` satisfiable with
`(L.lhomWithConstants α).onTheory T` belongs to some isolated complete type
`p : T.CompleteType α`. -/
theorem dense_setOf_isIsolated_iff :
    Dense {p : T.CompleteType α | IsIsolated p} ↔
      ∀ φ : L[[α]].Sentence, (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable →
        ∃ p : T.CompleteType α, IsIsolated p ∧ φ ∈ p := by
  rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  constructor
  · intro hd φ hsat
    obtain ⟨p, hpφ, hp_iso⟩ :=
      hd (T.typesWith φ) ⟨φ, rfl⟩ ((typesWith_nonempty_iff φ).mpr hsat)
    exact ⟨p, hp_iso, (Language.Theory.CompleteType.mem_typesWith_iff φ p).mp hpφ⟩
  · rintro h U ⟨φ, rfl⟩ hUne
    obtain ⟨p, hp_iso, hpφ⟩ := h φ ((typesWith_nonempty_iff φ).mp hUne)
    exact ⟨p, (Language.Theory.CompleteType.mem_typesWith_iff φ p).mpr hpφ, hp_iso⟩

/-- **Baire Category Density of Isolated Types**: whenever `T.CompleteType α` is countable, its
isolated points `{p : T.CompleteType α | IsIsolated p}` form a topologically dense subset. -/
theorem dense_setOf_isIsolated_of_countable [Countable (T.CompleteType α)] :
    Dense {p : T.CompleteType α | IsIsolated p} := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  by_contra hdisj
  have hopen : ∀ q : U, IsOpen ({q.1}ᶜ : Set (T.CompleteType α)) :=
    fun _ ↦ isClosed_singleton.isOpen_compl
  have hdense : ∀ q : U, Dense ({q.1}ᶜ : Set (T.CompleteType α)) :=
    fun q ↦ dense_compl_singleton_iff_not_open.mpr fun hqo ↦
      hdisj ⟨q.1, q.2, isIsolated_iff_isOpen_singleton.mpr hqo⟩
  obtain ⟨x, hxU, hxI⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty U hUo hUne
  exact (mem_iInter.mp hxI ⟨x, hxU⟩) rfl

end Theory.CompleteType

end StoneIsolation

/-! ### 2. Atom Formulas and Mandatory Realization -/

section AtomFormulas

variable {L : Language.{u, v}} {T : L.Theory}

/-- Converts `φ : L.BoundedFormula Empty n` into the corresponding constant sentence in
`L[[Fin n]].Sentence` via `BoundedFormula.toFormula`, `Formula.relabel`, and
`Formula.equivSentence`. -/
@[expose]
def BoundedFormula.toFinSentence {n : ℕ} (φ : L.BoundedFormula Empty n) : L[[Fin n]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id))

/-- Definitional unfolding of `BoundedFormula.toFinSentence`. -/
theorem BoundedFormula.toFinSentence_def {n : ℕ} (φ : L.BoundedFormula Empty n) :
    BoundedFormula.toFinSentence φ =
      Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id)) := rfl

/-- `BoundedFormula.toFinSentence` preserves implication. -/
@[simp, grind =]
theorem BoundedFormula.toFinSentence_imp {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    BoundedFormula.toFinSentence (φ.imp ψ) =
      (BoundedFormula.toFinSentence φ).imp (BoundedFormula.toFinSentence ψ) := rfl

/-- `BoundedFormula.toFinSentence` preserves negation. -/
@[simp, grind =]
theorem BoundedFormula.toFinSentence_not {n : ℕ} (φ : L.BoundedFormula Empty n) :
    BoundedFormula.toFinSentence φ.not = (BoundedFormula.toFinSentence φ).not := rfl

/-- `BoundedFormula.toFinSentence` preserves `⊥`. -/
@[simp, grind =]
theorem BoundedFormula.toFinSentence_bot {n : ℕ} :
    BoundedFormula.toFinSentence (⊥ : L.BoundedFormula Empty n) = ⊥ := rfl

/-- `BoundedFormula.toFinSentence` preserves `⊤`. -/
@[simp, grind =]
theorem BoundedFormula.toFinSentence_top {n : ℕ} :
    BoundedFormula.toFinSentence (⊤ : L.BoundedFormula Empty n) = ⊤ := rfl

/-- Converts a constant sentence `σ : L[[Fin n]].Sentence` into `L.BoundedFormula Empty n` via
`Formula.equivSentence.symm` and `BoundedFormula.relabel Sum.inr`. -/
@[expose]
def Sentence.toBoundedFormulaFin {n : ℕ} (σ : L[[Fin n]].Sentence) : L.BoundedFormula Empty n :=
  Language.BoundedFormula.relabel Sum.inr (Formula.equivSentence.symm σ)

/-- Definitional unfolding of `Sentence.toBoundedFormulaFin`. -/
theorem Sentence.toBoundedFormulaFin_def {n : ℕ} (σ : L[[Fin n]].Sentence) :
    Sentence.toBoundedFormulaFin σ =
      Language.BoundedFormula.relabel Sum.inr (Formula.equivSentence.symm σ) :=
  rfl

/-- Realizing `BoundedFormula.toFinSentence φ` in `M` with `Fin n` interpreted by `a` is equivalent
to realizing `φ` at `a`. -/
theorem BoundedFormula.realize_toFinSentence {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (a : Fin n → M) :
    (let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
     M ⊨ BoundedFormula.toFinSentence φ) ↔ φ.Realize Empty.elim a := by
  dsimp only
  let : (constantsOn (Fin n)).Structure M := constantsOn.structure a
  have : (L.lhomWithConstants (Fin n)).IsExpansionOn M := inferInstance
  rw [BoundedFormula.toFinSentence, Formula.realize_equivSentence, Formula.realize_relabel,
    Language.BoundedFormula.realize_toFormula]
  have h1 :
      ((fun i : Fin n ↦ (L.con i : M)) ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim :=
    Subsingleton.elim _ _
  have h2 : ((fun i : Fin n ↦ (L.con i : M)) ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by
    ext i; rfl
  rw [h1, h2]

/-- Membership of `BoundedFormula.toFinSentence φ` in `T.typeOf a` is equivalent to realizing `φ`
at `a`. -/
theorem Theory.CompleteType.mem_typeOf_toFinSentence {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {n : ℕ} (φ : L.BoundedFormula Empty n) (a : Fin n → M) :
    BoundedFormula.toFinSentence φ ∈ T.typeOf a ↔ φ.Realize Empty.elim a := by
  rw [BoundedFormula.toFinSentence, Language.Theory.CompleteType.formula_mem_typeOf,
    Formula.realize_relabel, Language.BoundedFormula.realize_toFormula]
  have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
  have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
  rw [h1, h2]

/-- Realizing `Sentence.toBoundedFormulaFin σ` at `a` is equivalent to realizing `σ` in `M` with
`Fin n` interpreted by `a`. -/
theorem Sentence.realize_toBoundedFormulaFin {M : Type w} [L.Structure M] {n : ℕ}
    (σ : L[[Fin n]].Sentence) (a : Fin n → M) :
    (Sentence.toBoundedFormulaFin σ).Realize Empty.elim a ↔
      (let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
       M ⊨ σ) := by
  rw [Sentence.toBoundedFormulaFin, Formula.realize_relabel_sumInr,
    Formula.realize_equivSentence_symm]

/-- `(L.lhomWithConstants (Fin n)).onTheory T` models `BoundedFormula.toFinSentence φ` iff
`T ⊨ᵇ φ.alls`. -/
theorem Theory.onTheory_models_toFinSentence_iff {n : ℕ} (φ : L.BoundedFormula Empty n) :
    (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ BoundedFormula.toFinSentence φ ↔
      T ⊨ᵇ φ.alls := by
  rw [BoundedFormula.toFinSentence,
    ← Language.Theory.models_formula_iff_onTheory_models_equivSentence]
  constructor
  · intro h
    refine Language.Theory.models_sentence_iff.mpr fun M ↦
      (Language.Sentence.realize_alls φ).mpr fun a ↦ ?_
    have ha := h.realize_formula M (v := a)
    rw [Formula.realize_relabel, Language.BoundedFormula.realize_toFormula] at ha
    have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
    rwa [h1, h2] at ha
  · intro h
    refine Language.Theory.models_formula_iff.mpr fun M a ↦ ?_
    rw [Formula.realize_relabel, Language.BoundedFormula.realize_toFormula]
    have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
    rw [h1, h2]
    exact (Language.Sentence.realize_alls φ).mp (h.realize_sentence M) a

/-- `T.typesWith (BoundedFormula.toFinSentence φ)` is nonempty if and only if `insert φ.exs T` is
satisfiable. -/
theorem Theory.typesWith_toFinSentence_nonempty_iff {n : ℕ} (φ : L.BoundedFormula Empty n) :
    (T.typesWith (BoundedFormula.toFinSentence φ)).Nonempty ↔
      (insert φ.exs T).IsSatisfiable := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
    rw [Language.Theory.CompleteType.mem_typesWith_iff,
      Theory.CompleteType.mem_typeOf_toFinSentence] at hp
    have hex : M ⊨ φ.exs := by
      rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_exs]
      exact ⟨a, hp⟩
    have : M ⊨ insert φ.exs T := Language.Theory.model_insert_iff.mpr ⟨hex, M.is_model⟩
    exact Language.Theory.Model.isSatisfiable M
  · rintro ⟨M⟩
    have hM := Language.Theory.model_insert_iff.mp M.is_model
    have hex : ∃ a : Fin n → M, φ.Realize Empty.elim a := by
      have h1 := hM.1
      rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_exs] at h1
    obtain ⟨a, ha⟩ := hex
    have : M ⊨ T := hM.2
    exact ⟨T.typeOf a, (Language.Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((Theory.CompleteType.mem_typeOf_toFinSentence φ a).mpr ha)⟩

/-- Converting `σ : L[[Fin n]].Sentence` to a bounded formula and back preserves membership in any
complete `Fin n`-type `p`. -/
@[simp]
theorem Theory.CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff {n : ℕ}
    (p : T.CompleteType (Fin n)) (σ : L[[Fin n]].Sentence) :
    BoundedFormula.toFinSentence (Sentence.toBoundedFormulaFin σ) ∈ p ↔ σ ∈ p := by
  obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
  rw [Theory.CompleteType.mem_typeOf_toFinSentence, Sentence.realize_toBoundedFormulaFin,
    Language.Theory.CompleteType.mem_typeOf, Formula.realize_equivSentence_symm]

/-- Converting `σ : L[[Fin n]].Sentence` to a bounded formula and back preserves `T.typesWith`. -/
@[simp]
theorem Theory.typesWith_toBoundedFormulaFin_toFinSentence {n : ℕ} (σ : L[[Fin n]].Sentence) :
    T.typesWith (BoundedFormula.toFinSentence (Sentence.toBoundedFormulaFin σ)) =
      T.typesWith σ := by
  ext p
  exact Theory.CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff p σ

namespace Theory

/-- A bounded formula `θ : L.BoundedFormula Empty n` is an *atom formula* over `T` if
`insert θ.exs T` is satisfiable and `T` models `(θ.imp ψ).alls` or `(θ.imp ψ.not).alls` for all
`ψ`. -/
@[expose]
def IsAtomFormula (T : L.Theory) {n : ℕ} (θ : L.BoundedFormula Empty n) : Prop :=
  (insert θ.exs T).IsSatisfiable ∧
    ∀ ψ : L.BoundedFormula Empty n, T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls

/-- Definitional unfolding of `Theory.IsAtomFormula`. -/
theorem isAtomFormula_def (T : L.Theory) {n : ℕ} (θ : L.BoundedFormula Empty n) :
    IsAtomFormula T θ = ((insert θ.exs T).IsSatisfiable ∧
      ∀ ψ : L.BoundedFormula Empty n,
        T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls) :=
  rfl

/-- Unfolding characterization of `Theory.IsAtomFormula`. -/
@[grind =]
theorem isAtomFormula_iff {n : ℕ} {θ : L.BoundedFormula Empty n} :
    IsAtomFormula T θ ↔ (insert θ.exs T).IsSatisfiable ∧
      ∀ ψ : L.BoundedFormula Empty n,
        T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls :=
  Iff.rfl

/-- Every atom formula `θ` cuts out a singleton basic clopen set
`T.typesWith (BoundedFormula.toFinSentence θ)`. -/
theorem IsAtomFormula.exists_typesWith_toFinSentence {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) :
    ∃ p : T.CompleteType (Fin n), T.typesWith (BoundedFormula.toFinSentence θ) = {p} := by
  obtain ⟨p, hp⟩ := (typesWith_toFinSentence_nonempty_iff (T := T) θ).mpr hθ.1
  rw [Language.Theory.CompleteType.mem_typesWith_iff] at hp
  refine ⟨p, Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.mpr hp)⟩
  rw [mem_singleton_iff]
  rw [Language.Theory.CompleteType.mem_typesWith_iff] at hq
  refine SetLike.ext fun σ ↦ ?_
  rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff p σ,
    ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff q σ]
  let ψ := Sentence.toBoundedFormulaFin σ
  rcases hθ.2 ψ with h1 | h2
  · have hm := (onTheory_models_toFinSentence_iff (T := T) (θ.imp ψ)).mpr h1
    exact iff_of_true (CompleteType.mem_of_mem_imp q (q.mem_of_models hm) hq)
      (CompleteType.mem_of_mem_imp p (p.mem_of_models hm) hp)
  · have hm := (onTheory_models_toFinSentence_iff (T := T) (θ.imp ψ.not)).mpr h2
    exact iff_of_false
      ((q.not_mem_iff _).mp (CompleteType.mem_of_mem_imp q (q.mem_of_models hm) hq))
      ((p.not_mem_iff _).mp (CompleteType.mem_of_mem_imp p (p.mem_of_models hm) hp))

/-- The unique complete type in `T.CompleteType (Fin n)` isolated by an atom formula `θ`. -/
@[expose]
noncomputable def IsAtomFormula.isolatedType {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) : T.CompleteType (Fin n) :=
  Classical.choose hθ.exists_typesWith_toFinSentence

/-- The basic clopen set `T.typesWith (BoundedFormula.toFinSentence θ)` of an atom formula `θ`
is the singleton `{hθ.isolatedType}`. -/
theorem IsAtomFormula.typesWith_toFinSentence_eq {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) :
    T.typesWith (BoundedFormula.toFinSentence θ) = {hθ.isolatedType} :=
  Classical.choose_spec hθ.exists_typesWith_toFinSentence

/-- An atom formula `θ` (as `BoundedFormula.toFinSentence θ`) belongs to its isolated type
`hθ.isolatedType`. -/
@[simp]
theorem IsAtomFormula.toFinSentence_mem_isolatedType {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) : BoundedFormula.toFinSentence θ ∈ hθ.isolatedType :=
  (Language.Theory.CompleteType.mem_typesWith_iff _ _).mp
    (hθ.typesWith_toFinSentence_eq.symm ▸ mem_singleton hθ.isolatedType)

/-- The complete type `hθ.isolatedType` isolated by `θ` is isolated in `T.CompleteType (Fin n)`.
-/
theorem IsAtomFormula.isIsolated_isolatedType {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) : CompleteType.IsIsolated hθ.isolatedType :=
  ⟨BoundedFormula.toFinSentence θ, hθ.typesWith_toFinSentence_eq⟩

/-- Every atom formula `θ` belongs (via `BoundedFormula.toFinSentence θ`) to a unique
`p : T.CompleteType (Fin n)`. -/
theorem IsAtomFormula.existsUnique_mem {n : ℕ} {θ : L.BoundedFormula Empty n}
    (hθ : IsAtomFormula T θ) :
    ∃! p : T.CompleteType (Fin n), BoundedFormula.toFinSentence θ ∈ p :=
  ⟨hθ.isolatedType, hθ.toFinSentence_mem_isolatedType, fun q hq ↦
    mem_singleton_iff.mp
      (hθ.typesWith_toFinSentence_eq ▸
        (Language.Theory.CompleteType.mem_typesWith_iff _ q).mpr hq)⟩

/-- Conversely, if `p : T.CompleteType (Fin n)` is isolated, some atom formula `θ` satisfies
`T.typesWith (BoundedFormula.toFinSentence θ) = {p}` (and hence
`BoundedFormula.toFinSentence θ ∈ p`). -/
theorem CompleteType.IsIsolated.exists_isAtomFormula {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : CompleteType.IsIsolated p) :
    ∃ θ : L.BoundedFormula Empty n,
      IsAtomFormula T θ ∧ T.typesWith (BoundedFormula.toFinSentence θ) = {p} := by
  obtain ⟨σ, hσ⟩ := hp
  let θ : L.BoundedFormula Empty n := Sentence.toBoundedFormulaFin σ
  have htypes : T.typesWith (BoundedFormula.toFinSentence θ) = {p} :=
    (typesWith_toBoundedFormulaFin_toFinSentence (T := T) σ).trans hσ
  have hsat : (insert θ.exs T).IsSatisfiable :=
    (typesWith_toFinSentence_nonempty_iff (T := T) θ).mp (htypes ▸ singleton_nonempty p)
  refine ⟨θ, ⟨hsat, fun ψ ↦ ?_⟩, htypes⟩
  rcases p.mem_or_not_mem (BoundedFormula.toFinSentence ψ) with hψ | hψn
  · exact Or.inl ((onTheory_models_toFinSentence_iff (T := T) (θ.imp ψ)).mp
      (CompleteType.onTheory_models_imp_of_typesWith_eq_singleton htypes hψ))
  · exact Or.inr ((onTheory_models_toFinSentence_iff (T := T) (θ.imp ψ.not)).mp
      (CompleteType.onTheory_models_imp_of_typesWith_eq_singleton htypes hψn))

/-- A complete `n`-type `p : T.CompleteType (Fin n)` is isolated if and only if `p` contains the
constant sentence `BoundedFormula.toFinSentence θ` of some atom formula
`θ : L.BoundedFormula Empty n`. -/
theorem CompleteType.isIsolated_fin_iff_exists_isAtomFormula {n : ℕ}
    {p : T.CompleteType (Fin n)} :
    CompleteType.IsIsolated p ↔
      ∃ θ : L.BoundedFormula Empty n,
        IsAtomFormula T θ ∧ BoundedFormula.toFinSentence θ ∈ p := by
  refine ⟨fun hp ↦ ?_, fun ⟨θ, hθ, hmem⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ, htypes⟩ := hp.exists_isAtomFormula
    exact ⟨θ, hθ, (Language.Theory.CompleteType.mem_typesWith_iff _ _).mp
      (htypes.symm ▸ mem_singleton p)⟩
  · obtain rfl : p = hθ.isolatedType := mem_singleton_iff.mp
      (hθ.typesWith_toFinSentence_eq ▸
        (Language.Theory.CompleteType.mem_typesWith_iff _ p).mpr hmem)
    exact hθ.isIsolated_isolatedType

/-- **Mandatory Realization of Isolated Types**: over a complete theory `T`, every isolated
complete `n`-type `p : T.CompleteType (Fin n)` is realized in every nonempty model `N` of `T`. -/
theorem CompleteType.IsIsolated.exists_typeOf_eq (hT : T.IsComplete) {n : ℕ}
    {p : T.CompleteType (Fin n)} (hp : CompleteType.IsIsolated p) {N : Type w'}
    [L.Structure N] [Nonempty N] [N ⊨ T] : ∃ b : Fin n → N, T.typeOf b = p := by
  obtain ⟨θ, hθ, htypes⟩ := hp.exists_isAtomFormula
  have hNθ : N ⊨ θ.exs := by
    rcases hT.2 θ.exs with h1 | h2
    · exact h1.realize_sentence N
    · exfalso
      obtain ⟨M⟩ := hθ.1
      have hM := Language.Theory.model_insert_iff.mp M.is_model
      have : M ⊨ T := hM.2
      exact (Language.Sentence.realize_not M).mp (h2.realize_sentence M) hM.1
  obtain ⟨b, hb⟩ : ∃ b : Fin n → N, θ.Realize Empty.elim b := by
    rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
      Language.BoundedFormula.realize_exs] at hNθ
  exact ⟨b, mem_singleton_iff.mp (htypes ▸
    (Language.Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((CompleteType.mem_typeOf_toFinSentence θ b).mpr hb))⟩

/-- **Syntactic Density Criterion**: isolated `n`-types are dense in `T.CompleteType (Fin n)` iff
every `T`-consistent `φ : L.BoundedFormula Empty n` is implied modulo `T` by an atom formula `θ`.
-/
theorem CompleteType.dense_setOf_isIsolated_fin_iff {n : ℕ} :
    Dense {p : T.CompleteType (Fin n) | CompleteType.IsIsolated p} ↔
      ∀ φ : L.BoundedFormula Empty n, (insert φ.exs T).IsSatisfiable →
        ∃ θ : L.BoundedFormula Empty n, IsAtomFormula T θ ∧ T ⊨ᵇ (θ.imp φ).alls := by
  rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  constructor
  · intro hd φ hsat
    obtain ⟨p, hpφ, hp_iso⟩ :=
      hd (T.typesWith (BoundedFormula.toFinSentence φ))
        ⟨BoundedFormula.toFinSentence φ, rfl⟩
        ((typesWith_toFinSentence_nonempty_iff (T := T) φ).mpr hsat)
    obtain ⟨θ, hθ_atom, htypes⟩ := hp_iso.exists_isAtomFormula
    exact ⟨θ, hθ_atom, (onTheory_models_toFinSentence_iff (T := T) (θ.imp φ)).mp
      (CompleteType.onTheory_models_imp_of_typesWith_eq_singleton htypes
        ((Language.Theory.CompleteType.mem_typesWith_iff _ _).mp hpφ))⟩
  · rintro h U ⟨σ, rfl⟩ hUne
    let φ : L.BoundedFormula Empty n := Sentence.toBoundedFormulaFin σ
    have hUeq := typesWith_toBoundedFormulaFin_toFinSentence (T := T) σ
    obtain ⟨θ, hθ_atom, hθφ⟩ := h φ
      ((typesWith_toFinSentence_nonempty_iff (T := T) φ).mp (hUeq.symm ▸ hUne))
    let p := hθ_atom.isolatedType
    have hm := (onTheory_models_toFinSentence_iff (T := T) (θ.imp φ)).mpr hθφ
    have hpφ := CompleteType.mem_of_mem_imp p (p.mem_of_models hm)
      hθ_atom.toFinSentence_mem_isolatedType
    exact ⟨p, (Language.Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff p σ).mp hpφ),
      hθ_atom.isIsolated_isolatedType⟩

end Theory

end AtomFormulas

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

attribute [local instance] Language.emptyStructure

/-- Positive witness: over `Language.empty.completeTheory (Fin 2)`, the diagonal formula
`x₀ = x₁` is an atom formula of arity `2`. -/
theorem isAtomFormula_empty_fin_two_eq01 :
    Theory.IsAtomFormula (Language.empty.completeTheory (Fin 2))
      ((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr 1))) := by
  let T := Language.empty.completeTheory (Fin 2)
  let eq01 : Language.empty.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
  have hT : T.IsComplete := completeTheory.isComplete Language.empty (Fin 2)
  have heq01_exs : Fin 2 ⊨ eq01.exs := by
    rw [Language.Sentence.Realize, Language.BoundedFormula.realize_exs]
    exact ⟨![0, 0], rfl⟩
  have hsat : (insert eq01.exs T).IsSatisfiable := by
    have : Fin 2 ⊨ insert eq01.exs T :=
      Language.Theory.model_insert_iff.mpr ⟨heq01_exs, inferInstance⟩
    exact Language.Theory.Model.isSatisfiable (Fin 2)
  have hall_of_zero : ∀ {χ : Language.empty.BoundedFormula Empty 2},
      χ.Realize Empty.elim ![(0 : Fin 2), 0] → T ⊨ᵇ (eq01.imp χ).alls := by
    intro χ hχ0
    refine (hT.realize_sentence_iff _ (Fin 2)).mp
      ((Language.Sentence.realize_alls _).mpr fun b ↦
        Language.BoundedFormula.realize_imp.mpr fun hb ↦ ?_)
    have hb01 : b 0 = b 1 := hb
    rcases eq_or_ne (b 0) 0 with hb0 | hb0
    · have hb_eq : b = ![(0 : Fin 2), 0] := funext fun ⟨i, hi⟩ ↦ by
        rcases i with _ | _ | i
        · exact hb0
        · exact hb01.symm.trans hb0
        · omega
      rwa [hb_eq]
    · replace hb0 : b 0 = 1 := Fin.eq_one_of_ne_zero _ hb0
      let e : Fin 2 ≃[Language.empty] Fin 2 := { toEquiv := _root_.Equiv.swap 0 1 }
      have hb_eq : b = e.toElementaryEmbedding ∘ ![(0 : Fin 2), 0] :=
        funext fun ⟨i, hi⟩ ↦ by
          rcases i with _ | _ | i
          · exact hb0.trans (_root_.Equiv.swap_apply_left (0 : Fin 2) 1).symm
          · exact (hb01.symm.trans hb0).trans (_root_.Equiv.swap_apply_left (0 : Fin 2) 1).symm
          · omega
      have he :=
        (e.toElementaryEmbedding.map_boundedFormula χ Empty.elim ![(0 : Fin 2), 0]).mpr hχ0
      rw [Subsingleton.elim (e.toElementaryEmbedding ∘ (Empty.elim : Empty → Fin 2)) Empty.elim,
        ← hb_eq] at he
      exact he
  refine ⟨hsat, fun ψ ↦ ?_⟩
  by_cases hψ : ψ.Realize Empty.elim ![(0 : Fin 2), 0]
  · exact Or.inl (hall_of_zero hψ)
  · exact Or.inr (hall_of_zero (Language.BoundedFormula.realize_not.mpr hψ))

/-- Positive witness: over `Language.empty.completeTheory (Fin 2)`, the basic clopen set cut out by
`BoundedFormula.toFinSentence (x₀ = x₁)` is the singleton `{typeOf ![0, 0]}`. -/
theorem typesWith_eq01_empty_fin_two :
    (Language.empty.completeTheory (Fin 2)).typesWith
      (BoundedFormula.toFinSentence
        ((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr 1)) :
          Language.empty.BoundedFormula Empty 2)) =
      {(Language.empty.completeTheory (Fin 2)).typeOf ![(0 : Fin 2), 0]} := by
  let T := Language.empty.completeTheory (Fin 2)
  let eq01 : Language.empty.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
  have hmem : BoundedFormula.toFinSentence eq01 ∈ T.typeOf ![(0 : Fin 2), 0] :=
    (Theory.CompleteType.mem_typeOf_toFinSentence eq01 ![(0 : Fin 2), 0]).mpr rfl
  ext q
  simp only [Language.Theory.CompleteType.mem_typesWith_iff, mem_singleton_iff]
  exact ⟨fun hq ↦ isAtomFormula_empty_fin_two_eq01.existsUnique_mem.unique hq hmem,
    fun hq ↦ hq ▸ hmem⟩

/-- Positive witness: on `Fin 2` (`Nontrivial (Fin 2)`) over `Language.empty`, the complete
`2`-type of `![0, 0]` is isolated. -/
theorem isIsolated_typeOf_empty_fin_two_zero_zero :
    Theory.CompleteType.IsIsolated
      ((Language.empty.completeTheory (Fin 2)).typeOf ![(0 : Fin 2), 0]) :=
  ⟨_, typesWith_eq01_empty_fin_two⟩

/-- Negative witness: over `Language.empty.completeTheory (Fin 2)` at arity `2`, `⊤` is
satisfiable with the theory yet is not an atom formula because `(0, 0)` and `(0, 1)` disagree on
`x₀ = x₁`. -/
theorem not_isAtomFormula_empty_fin_two_top :
    (insert (⊤ : Language.empty.BoundedFormula Empty 2).exs
      (Language.empty.completeTheory (Fin 2))).IsSatisfiable ∧
      ¬ Theory.IsAtomFormula (Language.empty.completeTheory (Fin 2))
        (⊤ : Language.empty.BoundedFormula Empty 2) := by
  let T := Language.empty.completeTheory (Fin 2)
  have htop_exs : Fin 2 ⊨ (⊤ : Language.empty.BoundedFormula Empty 2).exs := by
    change Language.BoundedFormula.Realize (⊤ : Language.empty.BoundedFormula Empty 2).exs
      (default : Empty → Fin 2) default
    rw [Formula.boundedFormula_realize_eq_realize, Language.BoundedFormula.realize_exs]
    exact ⟨![0, 0], Language.BoundedFormula.realize_top.mpr trivial⟩
  have hsat : (insert (⊤ : Language.empty.BoundedFormula Empty 2).exs T).IsSatisfiable := by
    have : Fin 2 ⊨ insert (⊤ : Language.empty.BoundedFormula Empty 2).exs T :=
      Language.Theory.model_insert_iff.mpr ⟨htop_exs, inferInstance⟩
    exact Language.Theory.Model.isSatisfiable (Fin 2)
  refine ⟨hsat, fun hatom ↦ ?_⟩
  let eq01 : Language.empty.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
  rcases hatom.2 eq01 with h1 | h2
  · have ha :=
      (Language.Sentence.realize_alls _).mp (h1.realize_sentence (Fin 2)) ![(0 : Fin 2), 1]
    exact Fin.zero_ne_one
      (Language.BoundedFormula.realize_imp.mp ha
        (Language.BoundedFormula.realize_top.mpr trivial))
  · have ha :=
      (Language.Sentence.realize_alls _).mp (h2.realize_sentence (Fin 2)) ![(0 : Fin 2), 0]
    exact Language.BoundedFormula.realize_not.mp
      (Language.BoundedFormula.realize_imp.mp ha
        (Language.BoundedFormula.realize_top.mpr trivial)) rfl

private lemma exists_nat_realize_of_realize_neg_one
    (φ : (Language.empty[[ℕ]]).BoundedFormula Empty 1)
    (hφ :
      let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
      φ.Realize Empty.elim ![(-1 : ℤ)]) :
    ∃ m : ℕ,
      let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
      φ.Realize Empty.elim ![(m : ℤ)] := by
  dsimp only at hφ ⊢
  let : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  have : (Language.empty.lhomWithConstants ℕ).IsExpansionOn ℤ := inferInstance
  let φ₀ : Language.empty.BoundedFormula (ℕ ⊕ Empty) 1 :=
    Language.BoundedFormula.constantsVarsEquiv φ
  let F : Finset ℕ := φ₀.freeVarFinset.biUnion fun s ↦ match s with
    | Sum.inl k => {k}
    | Sum.inr e => e.elim
  let m : ℕ := F.sup id + 1
  have hmF : m ∉ F := fun hm ↦ by
    have hle : m ≤ F.sup id := Finset.le_sup (f := id) hm
    omega
  let σ : _root_.Equiv.Perm ℤ := _root_.Equiv.swap (-1 : ℤ) (m : ℤ)
  have hσ_fix : ∀ k ∈ F, σ (k : ℤ) = (k : ℤ) := fun k hk ↦
    _root_.Equiv.swap_apply_of_ne_of_ne (by omega) fun hkm ↦ hmF (Int.ofNat.inj hkm ▸ hk)
  have hφ_eq : ∀ xs : Fin 1 → ℤ,
      φ.Realize Empty.elim xs ↔
        φ₀.Realize (Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) xs :=
    fun xs ↦ (Language.BoundedFormula.realize_constantsVarsEquiv (M := ℤ) (φ := φ)
      (v := Empty.elim) (xs := xs)).symm
  refine ⟨m, ?_⟩
  rw [hφ_eq] at hφ ⊢
  let e : ℤ ≃[Language.empty] ℤ := { toEquiv := σ }
  have he := (e.toElementaryEmbedding.map_boundedFormula φ₀
    (Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) ![-1]).symm.mp hφ
  have hag : ∀ x : ↥φ₀.freeVarFinset,
      (e.toElementaryEmbedding ∘ Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) x.1 =
        Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim x.1 := by
    rintro ⟨k | emp, hx⟩
    · exact hσ_fix k (Finset.mem_biUnion.mpr ⟨Sum.inl k, hx, Finset.mem_singleton_self k⟩)
    · exact emp.elim
  have hrestr1 := Language.BoundedFormula.realize_restrictFreeVar' (φ := φ₀) Set.Subset.rfl
    (v := e.toElementaryEmbedding ∘ Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim)
    (xs := e.toElementaryEmbedding ∘ ![-1])
  have hrestr2 := Language.BoundedFormula.realize_restrictFreeVar' (φ := φ₀) Set.Subset.rfl
    (v := Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) (xs := ![(m : ℤ)])
  have hv_eq : ((e.toElementaryEmbedding ∘
      Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) ∘ Subtype.val :
      ↥(↑φ₀.freeVarFinset : Set (ℕ ⊕ Empty)) → ℤ) =
      (Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim) ∘ Subtype.val :=
    funext fun ⟨s, hs⟩ ↦ hag ⟨s, hs⟩
  have hxs_eq : (e.toElementaryEmbedding ∘ ![-1] : Fin 1 → ℤ) = ![(m : ℤ)] := by
    ext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
    exact _root_.Equiv.swap_apply_left (-1 : ℤ) (m : ℤ)
  rw [← hrestr2, ← hv_eq, ← hxs_eq]
  exact hrestr1.mpr he

/-- Negative witness: on `ℤ` (`Nontrivial ℤ`) expanded to `Language.empty[[ℕ]]` via
`constantsOn.structure (fun k : ℕ ↦ (k : ℤ))`, the complete `1`-type of `![-1]` is not
isolated. -/
theorem not_isIsolated_typeOf_empty_withConstants_nat_int_neg_one :
    let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
    ¬ Theory.CompleteType.IsIsolated
      ((Language.empty[[ℕ]].completeTheory ℤ).typeOf ![(-1 : ℤ)]) := by
  dsimp only
  let : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  let L₀ : Language.{0, 0} := Language.empty[[ℕ]]
  let T : L₀.Theory := L₀.completeTheory ℤ
  intro hiso
  obtain ⟨θ, _, htypes⟩ := hiso.exists_isAtomFormula
  have hθ_neg1 : θ.Realize Empty.elim ![(-1 : ℤ)] :=
    (Theory.CompleteType.mem_typeOf_toFinSentence θ ![(-1 : ℤ)]).mp
      ((Language.Theory.CompleteType.mem_typesWith_iff _ _).mp (htypes.symm ▸ mem_singleton _))
  obtain ⟨m, hθ_m⟩ := exists_nat_realize_of_realize_neg_one θ hθ_neg1
  have htype_eq : T.typeOf ![(m : ℤ)] = T.typeOf ![(-1 : ℤ)] :=
    mem_singleton_iff.mp (htypes ▸ (Language.Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((Theory.CompleteType.mem_typeOf_toFinSentence θ ![(m : ℤ)]).mpr hθ_m))
  let eqCm : L₀.Formula (Fin 1) :=
    (Term.var (Sum.inl 0)).bdEqual (Constants.term (Sum.inr m))
  have hcm := (Language.Theory.CompleteType.formula_mem_typeOf
    (T := T) (v := ![(m : ℤ)]) (φ := eqCm)).mpr rfl
  rw [htype_eq, Language.Theory.CompleteType.formula_mem_typeOf] at hcm
  have hneg1_eq : (-1 : ℤ) = (m : ℤ) := hcm
  omega

/-- Non-vacuity witness: on the nontrivial Stone space of `2`-types of `Fin 2` over
`Language.empty`, there exists an isolated complete type. -/
theorem exists_nontrivial_isIsolated :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (n : ℕ) (_ : Nontrivial (T.CompleteType (Fin n)))
      (p : T.CompleteType (Fin n)), Theory.CompleteType.IsIsolated p := by
  let T := Language.empty.completeTheory (Fin 2)
  have hnt : Nontrivial (T.CompleteType (Fin 2)) := by
    refine ⟨⟨T.typeOf ![(0 : Fin 2), 0], T.typeOf ![(0 : Fin 2), 1], fun h ↦ ?_⟩⟩
    let eqF : Language.empty.Formula (Fin 2) :=
      (Term.var (Sum.inl 0)).bdEqual (Term.var (Sum.inl 1))
    have hmem := (Language.Theory.CompleteType.formula_mem_typeOf
      (T := T) (v := ![(0 : Fin 2), 0]) (φ := eqF)).mpr rfl
    rw [h, Language.Theory.CompleteType.formula_mem_typeOf] at hmem
    exact Fin.zero_ne_one hmem
  exact ⟨Language.empty, T, 2, hnt, T.typeOf ![(0 : Fin 2), 0],
    isIsolated_typeOf_empty_fin_two_zero_zero⟩

/-- Non-tautology witness: on the nontrivial Stone space of `1`-types of `ℤ` over
`Language.empty[[ℕ]]`, the `1`-type of `-1` is not isolated. -/
theorem exists_nontrivial_not_isIsolated :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (n : ℕ) (_ : Nontrivial (T.CompleteType (Fin n)))
      (p : T.CompleteType (Fin n)), ¬ Theory.CompleteType.IsIsolated p := by
  let : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  let L₀ : Language.{0, 0} := Language.empty[[ℕ]]
  let T : L₀.Theory := L₀.completeTheory ℤ
  have hnt : Nontrivial (T.CompleteType (Fin 1)) := by
    refine ⟨⟨T.typeOf ![(0 : ℤ)], T.typeOf ![(1 : ℤ)], fun h ↦ ?_⟩⟩
    let eqC0 : L₀.Formula (Fin 1) :=
      (Term.var (Sum.inl 0)).bdEqual (Constants.term (Sum.inr (0 : ℕ)))
    have hmem := (Language.Theory.CompleteType.formula_mem_typeOf
      (T := T) (v := ![(0 : ℤ)]) (φ := eqC0)).mpr rfl
    rw [h, Language.Theory.CompleteType.formula_mem_typeOf] at hmem
    have h01 : (1 : ℤ) = 0 := hmem
    omega
  exact ⟨L₀, T, 1, hnt, T.typeOf ![(-1 : ℤ)],
    not_isIsolated_typeOf_empty_withConstants_nat_int_neg_one⟩

/-- Non-vacuity witness: there exists an atom formula on a nontrivial bounded-formula carrier. -/
theorem exists_nontrivial_isAtomFormula :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (n : ℕ)
      (_ : Nontrivial (L.BoundedFormula Empty n)) (θ : L.BoundedFormula Empty n),
      Theory.IsAtomFormula T θ := by
  have hnt : Nontrivial (Language.empty.BoundedFormula Empty 2) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have h1 := congr_arg (fun ψ : Language.empty.BoundedFormula Empty 2 ↦
        ψ.Realize (Empty.elim : Empty → Fin 2) ![(0 : Fin 2), 0]) h
      simp at h1⟩⟩
  exact ⟨Language.empty, Language.empty.completeTheory (Fin 2), 2, hnt, _,
    isAtomFormula_empty_fin_two_eq01⟩

/-- Non-tautology witness: there exists a satisfiable bounded formula on a nontrivial carrier that
is not an atom formula. -/
theorem exists_nontrivial_not_isAtomFormula :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (n : ℕ)
      (_ : Nontrivial (L.BoundedFormula Empty n)) (θ : L.BoundedFormula Empty n),
      (insert θ.exs T).IsSatisfiable ∧ ¬ Theory.IsAtomFormula T θ := by
  have hnt : Nontrivial (Language.empty.BoundedFormula Empty 2) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have h1 := congr_arg (fun ψ : Language.empty.BoundedFormula Empty 2 ↦
        ψ.Realize (Empty.elim : Empty → Fin 2) ![(0 : Fin 2), 0]) h
      simp at h1⟩⟩
  exact ⟨Language.empty, Language.empty.completeTheory (Fin 2), 2, hnt, ⊤,
    not_isAtomFormula_empty_fin_two_top⟩

end Witnesses

end PaperLib.FirstOrder.Language
