module

public import Mathlib.ModelTheory.Topology.Types

import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import Mathlib.Data.Finset.Fold
import Mathlib.ModelTheory.Equivalence
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.ModelExistence.LowenheimSkolem
import TauCeti.ModelTheory.ModelExistence.OmittingTypes
import TauCeti.ModelTheory.Semantics

/-!
# Isolated Types, Omitting Types, Atomic Structures, and Prime Models

This module provides a self-contained, universe-polymorphic formalization of Stone-space isolation
in spaces of complete first-order types, the countable Henkin–Orey omitting types theorem, and
Vaught's theory of atomic and prime models under standard Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.TypesNIPSimple.CompleteTypeSpace`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsIsolatedType`,
  `PaperLib.ModelTheory.TypesNIPSimple.boundedToFinSentence`,
  `PaperLib.ModelTheory.TypesNIPSimple.finSentenceToBounded`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsIsolatingFormula`: Stone type spaces, isolated types, and
  isolating $n$-formulas.
- `PaperLib.ModelTheory.TypesNIPSimple.IsAtomicModel`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsPrimeModel`: atomic structures and prime models of
  first-order theories.

## Main results

- `PaperLib.ModelTheory.TypesNIPSimple.isIsolatedType_tfae`,
  `PaperLib.ModelTheory.TypesNIPSimple.dense_isIsolatedType_of_countable`,
  `PaperLib.ModelTheory.TypesNIPSimple.finite_completeTypeSpace_iff_forall_isIsolatedType`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsIsolatedType.exists_realization`: topological and syntactic
  characterizations of isolated types, Baire density, finiteness, and mandatory realization.
- `PaperLib.ModelTheory.TypesNIPSimple.henkinOmittingTypes_countable_partial`,
  `PaperLib.ModelTheory.TypesNIPSimple.henkinOmittingTypes_countable`,
  `PaperLib.ModelTheory.TypesNIPSimple.isIsolatedType_iff_realized_in_every_countable_model`: the
  countable Henkin–Orey omitting types theorem and its converse.
- `PaperLib.ModelTheory.TypesNIPSimple.IsAtomicModel.nonempty_equiv`,
  `PaperLib.ModelTheory.TypesNIPSimple.isPrimeModel_iff_countable_and_isAtomicModel`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsPrimeModel.nonempty_equiv`,
  `PaperLib.ModelTheory.TypesNIPSimple.exists_countable_atomicModel_iff_dense_isolatedTypes`,
  `PaperLib.ModelTheory.TypesNIPSimple.exists_primeModel_iff_dense_isolatedTypes`,
  `PaperLib.ModelTheory.TypesNIPSimple.exists_primeModel_of_countable_typeSpace`: Vaught's atomic
  and prime model theorems, plus canonical witnesses on `Fin 2` and $(\mathbb{Z}, 0, 1, 2, \dots)$.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, North-Holland (1966).
- L. Henkin, *A generalization of the concept of $\omega$-consistency*, J. Symbolic Logic 19 (1954),
  `doi:10.2307/2268617`.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), `doi:10.1017/cbo9780511551574`.
- D. Marker, *Model Theory: An Introduction*, Springer (2002), `doi:10.1007/b98860`.
- S. Orey, *On $\omega$-consistency and related properties*, J. Symbolic Logic 21 (1956),
  `doi:10.2307/2269096`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  `doi:10.1017/cbo9781139015417`.
- R. L. Vaught, *Denumerable models of complete theories*, in *Infinitistic Methods*, Pergamon /
  PWN (1961), `doi:10.1142/9789812564894_0028`.
-/

public section

open FirstOrder FirstOrder.Language Set TopologicalSpace

namespace PaperLib.ModelTheory.TypesNIPSimple

universe u v w w'

/-! ### 1. Complete Type Spaces, Stone Isolation, and Isolating Formulas -/

section IsolatedTypes

variable {L : Language.{u, v}}

/-- The Stone space $S_\alpha(T)$ of complete $\alpha$-types over a first-order $L$-theory $T$. -/
abbrev CompleteTypeSpace (T : L.Theory) (α : Type w) : Type (max u v w) :=
  T.CompleteType α

/-- A complete type $p \in S_\alpha(T)$ is isolated (principal) if $\{p\} = T.\mathrm{typesWith}\,
\varphi$ for some sentence $\varphi \in L[[\alpha]].\mathrm{Sentence}$. -/
def IsIsolatedType {T : L.Theory} {α : Type w} (p : CompleteTypeSpace T α) : Prop :=
  ∃ φ : L[[α]].Sentence, T.typesWith φ = {p}

/-- Definitional unfolding of `IsIsolatedType`. -/
theorem isIsolatedType_def {T : L.Theory} {α : Type w} (p : CompleteTypeSpace T α) :
    IsIsolatedType p = (∃ φ : L[[α]].Sentence, T.typesWith φ = {p}) :=
  propext Iff.rfl

/-- Characterization of `IsIsolatedType`. -/
theorem isIsolatedType_iff {T : L.Theory} {α : Type w} {p : CompleteTypeSpace T α} :
    IsIsolatedType p ↔ ∃ φ : L[[α]].Sentence, T.typesWith φ = {p} :=
  Iff.rfl

private lemma typesWith_nonempty_iff_sat {T : L.Theory} {α : Type w} (φ : L[[α]].Sentence) :
    (T.typesWith φ).Nonempty ↔
      (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable := by
  have heq : T.typesWith φ = {p : T.CompleteType α | ({φ} : L[[α]].Theory) ⊆ ↑p} := by
    ext p
    simp [singleton_subset_iff]
  rw [heq, nonempty_iff_ne_empty, Ne, Theory.CompleteType.setOfPred_subset_eq_empty_iff, not_not,
    union_singleton]

private lemma mem_of_mem_imp {T : L.Theory} {α : Type w} (p : CompleteTypeSpace T α)
    {φ ψ : L[[α]].Sentence} (himp : φ.imp ψ ∈ p) (hφ : φ ∈ p) : ψ ∈ p := by
  refine p.isMaximal.mem_of_models (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have h1 := M.is_model.realize_of_mem _ himp
  rw [Sentence.realize_imp] at h1
  exact h1 (M.is_model.realize_of_mem _ hφ)

private lemma onTheory_models_imp_of_typesWith_eq_singleton {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} {φ τ : L[[α]].Sentence}
    (htypes : T.typesWith φ = {p}) (hτ : τ ∈ p) :
    (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp τ := by
  rw [← Theory.CompleteType.setOfPred_mem_eq_univ_iff]
  ext q
  simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
  rcases q.mem_or_not_mem φ with hqφ | hqφn
  · obtain rfl : q = p :=
      mem_singleton_iff.mp (htypes ▸ (Theory.CompleteType.mem_typesWith_iff φ q).mpr hqφ)
    refine q.isMaximal.mem_of_models (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Sentence.realize_imp]
    exact fun _ ↦ M.is_model.realize_of_mem τ hτ
  · refine q.isMaximal.mem_of_models (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Sentence.realize_imp]
    exact fun hMφ ↦
      absurd hMφ (Formula.realize_not.mp (M.is_model.realize_of_mem φ.not hqφn))

/-- A complete type $p$ is isolated iff the singleton $\{p\}$ is open in `CompleteTypeSpace T α`. -/
theorem isIsolatedType_iff_isOpen_singleton {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} :
    IsIsolatedType p ↔ IsOpen ({p} : Set (CompleteTypeSpace T α)) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ _root_.CompleteType.isOpen_typesWith φ, fun ho ↦ ?_⟩
  obtain ⟨_, ⟨⟨φ, rfl⟩, hpφ, hsub⟩⟩ :=
    _root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp ho p (mem_singleton p)
  exact ⟨φ, Subset.antisymm hsub (singleton_subset_iff.mpr hpφ)⟩

private lemma isIsolatedType_iff_exists_models_imp {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} :
    IsIsolatedType p ↔
      ∃ φ : L[[α]].Sentence,
        φ ∈ p ∧ ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (Theory.CompleteType.mem_typesWith_iff φ p).mp (hφ.symm ▸ mem_singleton p),
      fun _ hψ ↦ onTheory_models_imp_of_typesWith_eq_singleton hφ hψ⟩
  · rintro ⟨φ, hpφ, himp⟩
    refine ⟨φ, Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.mpr hpφ)⟩
    rw [mem_singleton_iff]
    have hsub : (p : L[[α]].Theory) ⊆ (q : L[[α]].Theory) := fun ψ hψ ↦
      mem_of_mem_imp q (q.mem_of_models (himp ψ hψ)) hq
    refine SetLike.ext fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ hsub hψ⟩
    by_contra hnp
    exact ((q.not_mem_iff ψ).mp (hsub ((p.not_mem_iff ψ).mpr hnp))) hψ

private lemma isIsolatedType_iff_exists_satisfiable_and_models_imp {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} :
    IsIsolatedType p ↔
      ∃ φ : L[[α]].Sentence,
        (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable ∧
          ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ := by
  rw [isIsolatedType_iff_exists_models_imp]
  refine ⟨fun ⟨φ, hpφ, himp⟩ ↦
    ⟨φ, p.isMaximal.1.mono (insert_subset hpφ p.subset), himp⟩,
    fun ⟨φ, hsat, himp⟩ ↦ ⟨φ, ?_, himp⟩⟩
  by_contra hnp
  obtain ⟨M⟩ := hsat
  have hM := Theory.model_insert_iff.mp M.is_model
  have _ : M ⊨ (L.lhomWithConstants α).onTheory T := hM.2
  have h1 := (himp φ.not ((p.not_mem_iff φ).mpr hnp)).realize_sentence M
  rw [Sentence.realize_imp] at h1
  exact Formula.realize_not.mp (h1 hM.1) hM.1

/-- Four-way topological and syntactic characterization of isolated complete types. -/
theorem isIsolatedType_tfae {T : L.Theory} {α : Type w} (p : CompleteTypeSpace T α) :
    List.TFAE [
      IsIsolatedType p,
      IsOpen ({p} : Set (CompleteTypeSpace T α)),
      ∃ φ : L[[α]].Sentence, φ ∈ p ∧
        ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ,
      ∃ φ : L[[α]].Sentence, (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable ∧
        ∀ ψ ∈ p, (L.lhomWithConstants α).onTheory T ⊨ᵇ φ.imp ψ] := by
  tfae_have 1 ↔ 2 := isIsolatedType_iff_isOpen_singleton
  tfae_have 1 ↔ 3 := isIsolatedType_iff_exists_models_imp
  tfae_have 1 ↔ 4 := isIsolatedType_iff_exists_satisfiable_and_models_imp
  tfae_finish

/-- Density of isolated types in `CompleteTypeSpace T α`: every consistent sentence belongs to an
isolated complete type. -/
theorem dense_isIsolatedType_iff {T : L.Theory} {α : Type w} :
    Dense {p : CompleteTypeSpace T α | IsIsolatedType p} ↔
      ∀ φ : L[[α]].Sentence, (insert φ ((L.lhomWithConstants α).onTheory T)).IsSatisfiable →
        ∃ p : CompleteTypeSpace T α, IsIsolatedType p ∧ φ ∈ p := by
  rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  constructor
  · intro hd φ hsat
    obtain ⟨p, hpφ, hp_iso⟩ :=
      hd (T.typesWith φ) ⟨φ, rfl⟩ ((typesWith_nonempty_iff_sat φ).mpr hsat)
    exact ⟨p, hp_iso, (Theory.CompleteType.mem_typesWith_iff φ p).mp hpφ⟩
  · rintro h U ⟨φ, rfl⟩ hUne
    obtain ⟨p, hp_iso, hpφ⟩ := h φ ((typesWith_nonempty_iff_sat φ).mp hUne)
    exact ⟨p, (Theory.CompleteType.mem_typesWith_iff φ p).mpr hpφ, hp_iso⟩

/-- In any countable Stone type space `CompleteTypeSpace T α`, the isolated types are dense. -/
theorem dense_isIsolatedType_of_countable (T : L.Theory) (α : Type w)
    [Countable (CompleteTypeSpace T α)] :
    Dense {p : CompleteTypeSpace T α | IsIsolatedType p} := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  by_contra hdisj
  have hopen : ∀ q : U, IsOpen ({q.1}ᶜ : Set (CompleteTypeSpace T α)) :=
    fun _ ↦ isClosed_singleton.isOpen_compl
  have hdense : ∀ q : U, Dense ({q.1}ᶜ : Set (CompleteTypeSpace T α)) :=
    fun q ↦ dense_compl_singleton_iff_not_open.mpr fun hqo ↦
      hdisj ⟨q.1, q.2, isIsolatedType_iff_isOpen_singleton.mpr hqo⟩
  have _ : BaireSpace (CompleteTypeSpace T α) := Theory.CompleteType.instBaireSpace
  obtain ⟨x, hxU, hxI⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty U hUo hUne
  exact (mem_iInter.mp hxI ⟨x, hxU⟩) rfl

/-- A Stone type space `CompleteTypeSpace T α` is finite iff every type in it is isolated. -/
theorem finite_completeTypeSpace_iff_forall_isIsolatedType (T : L.Theory) (α : Type w) :
    Finite (CompleteTypeSpace T α) ↔ ∀ p : CompleteTypeSpace T α, IsIsolatedType p := by
  constructor
  · intro _ p
    rw [isIsolatedType_iff_isOpen_singleton]
    have hcl : IsClosed (({p} : Set (CompleteTypeSpace T α))ᶜ) := (Set.toFinite _).isClosed
    exact compl_compl ({p} : Set (CompleteTypeSpace T α)) ▸ hcl.isOpen_compl
  · intro hiso
    have hcomp : IsCompact (Set.univ : Set (CompleteTypeSpace T α)) :=
      (Theory.CompleteType.instCompactSpace (T := T) (α := α)).isCompact_univ
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
      (fun p : CompleteTypeSpace T α ↦ ({p} : Set (CompleteTypeSpace T α)))
      (fun p ↦ isIsolatedType_iff_isOpen_singleton.mp (hiso p))
      fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Set.mem_singleton p⟩
    refine Set.finite_univ_iff.mp (s.finite_toSet.subset fun p _ ↦ ?_)
    rcases Set.mem_iUnion₂.mp (hs (Set.mem_univ p)) with ⟨q, hq, hpq⟩
    exact (Set.mem_singleton_iff.mp hpq) ▸ hq

/-- Convert a finitary bounded formula `L.BoundedFormula Empty n` to an `L[[Fin n]]`-sentence. -/
def boundedToFinSentence {n : ℕ} (φ : L.BoundedFormula Empty n) : L[[Fin n]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id))

/-- Definitional unfolding of `boundedToFinSentence`. -/
theorem boundedToFinSentence_def {n : ℕ} (φ : L.BoundedFormula Empty n) :
    boundedToFinSentence φ =
      Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id)) := by
  simp only [boundedToFinSentence]

private lemma boundedToFinSentence_imp {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    boundedToFinSentence (φ.imp ψ) =
      (boundedToFinSentence φ).imp (boundedToFinSentence ψ) :=
  rfl

private lemma realize_boundedToFinSentence {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (a : Fin n → M) :
    (let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
     M ⊨ boundedToFinSentence φ) ↔ φ.Realize Empty.elim a := by
  dsimp only
  let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
  have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn M := inferInstance
  rw [boundedToFinSentence_def, Formula.realize_equivSentence, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have h1 :
      ((fun i : Fin n ↦ (L.con i : M)) ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim :=
    Subsingleton.elim _ _
  have h2 : ((fun i : Fin n ↦ (L.con i : M)) ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by
    ext i; rfl
  rw [h1, h2]

/-- Membership of `boundedToFinSentence φ` in `T.typeOf a` is realization of `φ` at `a`. -/
theorem mem_typeOf_boundedToFinSentence {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {n : ℕ} (φ : L.BoundedFormula Empty n) (a : Fin n → M) :
    boundedToFinSentence φ ∈ T.typeOf a ↔ φ.Realize Empty.elim a := by
  rw [boundedToFinSentence_def, Theory.CompleteType.formula_mem_typeOf,
    Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
  have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
  rw [h1, h2]

/-- Convert an `L[[Fin n]]`-sentence to a finitary bounded formula `L.BoundedFormula Empty n`. -/
def finSentenceToBounded {n : ℕ} (σ : L[[Fin n]].Sentence) : L.BoundedFormula Empty n :=
  BoundedFormula.relabel Sum.inr (Formula.equivSentence.symm σ)

/-- Definitional unfolding of `finSentenceToBounded`. -/
theorem finSentenceToBounded_def {n : ℕ} (σ : L[[Fin n]].Sentence) :
    finSentenceToBounded σ =
      BoundedFormula.relabel Sum.inr (Formula.equivSentence.symm σ) := by
  simp only [finSentenceToBounded]

/-- Realizing `finSentenceToBounded σ` at `a` is equivalent to realizing `σ` in `M` with
`Fin n` interpreted by `a`. -/
theorem realize_finSentenceToBounded {M : Type w} [L.Structure M] {n : ℕ}
    (σ : L[[Fin n]].Sentence) (a : Fin n → M) :
    (finSentenceToBounded σ).Realize Empty.elim a ↔
      (let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
       M ⊨ σ) := by
  rw [finSentenceToBounded_def, Formula.realize_relabel_sumInr,
    Formula.realize_equivSentence_symm]

private lemma onTheory_models_boundedToFinSentence_iff {T : L.Theory} {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ boundedToFinSentence φ ↔ T ⊨ᵇ φ.alls := by
  rw [boundedToFinSentence_def, ← Theory.models_formula_iff_onTheory_models_equivSentence]
  constructor
  · intro h
    refine Theory.models_sentence_iff.mpr fun M ↦ (Sentence.realize_alls φ).mpr fun a ↦ ?_
    have ha := h.realize_formula M (v := a)
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula] at ha
    have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
    rwa [h1, h2] at ha
  · intro h
    refine Theory.models_formula_iff.mpr fun M a ↦ ?_
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have h1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have h2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
    rw [h1, h2]
    exact (Sentence.realize_alls φ).mp (h.realize_sentence M) a

/-- `T.typesWith (boundedToFinSentence φ)` is nonempty iff `insert φ.exs T` is satisfiable. -/
theorem typesWith_boundedToFinSentence_nonempty_iff {T : L.Theory} {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    (T.typesWith (boundedToFinSentence φ)).Nonempty ↔ (insert φ.exs T).IsSatisfiable := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
    rw [Theory.CompleteType.mem_typesWith_iff, mem_typeOf_boundedToFinSentence] at hp
    have hex : M ⊨ φ.exs := by
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        BoundedFormula.realize_exs]
      exact ⟨a, hp⟩
    have _ : M ⊨ insert φ.exs T := Theory.model_insert_iff.mpr ⟨hex, M.is_model⟩
    exact Theory.Model.isSatisfiable M
  · rintro ⟨M⟩
    have hM := Theory.model_insert_iff.mp M.is_model
    have hex : ∃ a : Fin n → M, φ.Realize Empty.elim a := by
      have h1 := hM.1
      rwa [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        BoundedFormula.realize_exs] at h1
    obtain ⟨a, ha⟩ := hex
    have _ : M ⊨ T := hM.2
    exact ⟨T.typeOf a, (Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((mem_typeOf_boundedToFinSentence φ a).mpr ha)⟩

/-- Converting `σ : L[[Fin n]].Sentence` to a bounded formula and back preserves membership in any
complete `Fin n`-type `p`. -/
@[simp]
theorem mem_boundedToFinSentence_finSentenceToBounded_iff {T : L.Theory} {n : ℕ}
    (p : CompleteTypeSpace T (Fin n)) (σ : L[[Fin n]].Sentence) :
    boundedToFinSentence (finSentenceToBounded σ) ∈ p ↔ σ ∈ p := by
  obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
  rw [mem_typeOf_boundedToFinSentence, realize_finSentenceToBounded,
    Theory.CompleteType.mem_typeOf, Formula.realize_equivSentence_symm]

/-- Converting `σ : L[[Fin n]].Sentence` to a bounded formula and back preserves `T.typesWith`. -/
@[simp]
theorem typesWith_boundedToFinSentence_finSentenceToBounded {T : L.Theory} {n : ℕ}
    (σ : L[[Fin n]].Sentence) :
    T.typesWith (boundedToFinSentence (finSentenceToBounded σ)) = T.typesWith σ := by
  ext p
  exact mem_boundedToFinSentence_finSentenceToBounded_iff p σ

/-- An isolating (atom) $n$-formula over $T$: a formula $\theta \in L.\mathrm{BoundedFormula}\,
\mathrm{Empty}\,n$ whose existential closure is consistent with $T$ and which decides every
$n$-formula modulo $T$. -/
def IsIsolatingFormula (T : L.Theory) {n : ℕ} (θ : L.BoundedFormula Empty n) : Prop :=
  (insert θ.exs T).IsSatisfiable ∧
    ∀ ψ : L.BoundedFormula Empty n, T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls

/-- Definitional unfolding of `IsIsolatingFormula`. -/
theorem isIsolatingFormula_def (T : L.Theory) {n : ℕ} (θ : L.BoundedFormula Empty n) :
    IsIsolatingFormula T θ =
      ((insert θ.exs T).IsSatisfiable ∧
        ∀ ψ : L.BoundedFormula Empty n, T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls) :=
  propext Iff.rfl

/-- Characterization of `IsIsolatingFormula`. -/
theorem isIsolatingFormula_iff {T : L.Theory} {n : ℕ} {θ : L.BoundedFormula Empty n} :
    IsIsolatingFormula T θ ↔
      (insert θ.exs T).IsSatisfiable ∧
        ∀ ψ : L.BoundedFormula Empty n, T ⊨ᵇ (θ.imp ψ).alls ∨ T ⊨ᵇ (θ.imp ψ.not).alls :=
  Iff.rfl

private lemma exists_typesWith_boundedToFinSentence_of_isIsolating {T : L.Theory} {n : ℕ}
    {θ : L.BoundedFormula Empty n} (hθ : IsIsolatingFormula T θ) :
    ∃ p : CompleteTypeSpace T (Fin n), T.typesWith (boundedToFinSentence θ) = {p} := by
  obtain ⟨p, hp⟩ := (typesWith_boundedToFinSentence_nonempty_iff θ).mpr hθ.1
  rw [Theory.CompleteType.mem_typesWith_iff] at hp
  refine ⟨p, Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.mpr hp)⟩
  rw [mem_singleton_iff]
  rw [Theory.CompleteType.mem_typesWith_iff] at hq
  refine SetLike.ext fun σ ↦ ?_
  rw [← mem_boundedToFinSentence_finSentenceToBounded_iff p σ,
    ← mem_boundedToFinSentence_finSentenceToBounded_iff q σ]
  let ψ := finSentenceToBounded σ
  rcases hθ.2 ψ with h1 | h2
  · have hm := (onTheory_models_boundedToFinSentence_iff (θ.imp ψ)).mpr h1
    exact iff_of_true (mem_of_mem_imp q (q.mem_of_models hm) hq)
      (mem_of_mem_imp p (p.mem_of_models hm) hp)
  · have hm := (onTheory_models_boundedToFinSentence_iff (θ.imp ψ.not)).mpr h2
    exact iff_of_false
      ((q.not_mem_iff _).mp (mem_of_mem_imp q (q.mem_of_models hm) hq))
      ((p.not_mem_iff _).mp (mem_of_mem_imp p (p.mem_of_models hm) hp))

private lemma exists_isIsolatingFormula_typesWith_of_isIsolatedType {T : L.Theory} {n : ℕ}
    {p : CompleteTypeSpace T (Fin n)} (hp : IsIsolatedType p) :
    ∃ θ : L.BoundedFormula Empty n,
      IsIsolatingFormula T θ ∧ T.typesWith (boundedToFinSentence θ) = {p} := by
  obtain ⟨σ, hσ⟩ := hp
  let θ : L.BoundedFormula Empty n := finSentenceToBounded σ
  have htypes : T.typesWith (boundedToFinSentence θ) = {p} :=
    (typesWith_boundedToFinSentence_finSentenceToBounded σ).trans hσ
  have hsat : (insert θ.exs T).IsSatisfiable :=
    (typesWith_boundedToFinSentence_nonempty_iff θ).mp (htypes ▸ singleton_nonempty p)
  refine ⟨θ, ⟨hsat, fun ψ ↦ ?_⟩, htypes⟩
  rcases p.mem_or_not_mem (boundedToFinSentence ψ) with hψ | hψn
  · exact Or.inl ((onTheory_models_boundedToFinSentence_iff (θ.imp ψ)).mp
      (onTheory_models_imp_of_typesWith_eq_singleton htypes hψ))
  · exact Or.inr ((onTheory_models_boundedToFinSentence_iff (θ.imp ψ.not)).mp
      (onTheory_models_imp_of_typesWith_eq_singleton htypes hψn))

/-- A complete $n$-type $p \in S_n(T)$ is isolated iff it contains an isolating $n$-formula. -/
theorem isIsolatedType_fin_iff_exists_isIsolatingFormula {T : L.Theory} {n : ℕ}
    {p : CompleteTypeSpace T (Fin n)} :
    IsIsolatedType p ↔
      ∃ θ : L.BoundedFormula Empty n, IsIsolatingFormula T θ ∧ boundedToFinSentence θ ∈ p := by
  refine ⟨fun hp ↦ ?_, fun ⟨θ, hθ, hmem⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ, htypes⟩ := exists_isIsolatingFormula_typesWith_of_isIsolatedType hp
    exact ⟨θ, hθ,
      (Theory.CompleteType.mem_typesWith_iff _ _).mp (htypes.symm ▸ mem_singleton p)⟩
  · obtain ⟨q, hq⟩ := exists_typesWith_boundedToFinSentence_of_isIsolating hθ
    obtain rfl : p = q := mem_singleton_iff.mp
      (hq ▸ (Theory.CompleteType.mem_typesWith_iff _ p).mpr hmem)
    exact ⟨boundedToFinSentence θ, hq⟩

/-- Every isolated complete $n$-type over a complete theory $T$ is realized in every nonempty model
of $T$. -/
theorem IsIsolatedType.exists_realization {T : L.Theory} (hT : T.IsComplete) {n : ℕ}
    {p : CompleteTypeSpace T (Fin n)} (hp : IsIsolatedType p) (N : Type w')
    [L.Structure N] [Nonempty N] [N ⊨ T] :
    ∃ b : Fin n → N, T.typeOf b = p := by
  obtain ⟨θ, hθ, htypes⟩ := exists_isIsolatingFormula_typesWith_of_isIsolatedType hp
  have hNθ : N ⊨ θ.exs := by
    rcases hT.2 θ.exs with h1 | h2
    · exact h1.realize_sentence N
    · exfalso
      obtain ⟨M⟩ := hθ.1
      have hM := Theory.model_insert_iff.mp M.is_model
      have _ : M ⊨ T := hM.2
      exact Formula.realize_not.mp (h2.realize_sentence M) hM.1
  obtain ⟨b, hb⟩ : ∃ b : Fin n → N, θ.Realize Empty.elim b := by
    rwa [Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
      BoundedFormula.realize_exs] at hNθ
  exact ⟨b, mem_singleton_iff.mp (htypes ▸
    (Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((mem_typeOf_boundedToFinSentence θ b).mpr hb))⟩

private lemma dense_isIsolatedType_fin_iff {T : L.Theory} {n : ℕ} :
    Dense {p : CompleteTypeSpace T (Fin n) | IsIsolatedType p} ↔
      ∀ φ : L.BoundedFormula Empty n, (insert φ.exs T).IsSatisfiable →
        ∃ θ : L.BoundedFormula Empty n, IsIsolatingFormula T θ ∧ T ⊨ᵇ (θ.imp φ).alls := by
  rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  constructor
  · intro hd φ hsat
    obtain ⟨p, hpφ, hp_iso⟩ := hd (T.typesWith (boundedToFinSentence φ))
      ⟨boundedToFinSentence φ, rfl⟩ ((typesWith_boundedToFinSentence_nonempty_iff φ).mpr hsat)
    obtain ⟨θ, hθ_atom, htypes⟩ := exists_isIsolatingFormula_typesWith_of_isIsolatedType hp_iso
    exact ⟨θ, hθ_atom, (onTheory_models_boundedToFinSentence_iff (θ.imp φ)).mp
      (onTheory_models_imp_of_typesWith_eq_singleton htypes
        ((Theory.CompleteType.mem_typesWith_iff _ _).mp hpφ))⟩
  · rintro h U ⟨σ, rfl⟩ hUne
    let φ : L.BoundedFormula Empty n := finSentenceToBounded σ
    have hUeq := typesWith_boundedToFinSentence_finSentenceToBounded (T := T) σ
    obtain ⟨θ, hθ_atom, hθφ⟩ := h φ
      ((typesWith_boundedToFinSentence_nonempty_iff φ).mp (hUeq.symm ▸ hUne))
    obtain ⟨p, htypes⟩ := exists_typesWith_boundedToFinSentence_of_isIsolating hθ_atom
    have hpθ : boundedToFinSentence θ ∈ p :=
      (Theory.CompleteType.mem_typesWith_iff _ _).mp (htypes.symm ▸ mem_singleton p)
    have hm := (onTheory_models_boundedToFinSentence_iff (θ.imp φ)).mpr hθφ
    have hpφ := mem_of_mem_imp p (p.mem_of_models hm) hpθ
    exact ⟨p, (Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((mem_boundedToFinSentence_finSentenceToBounded_iff p σ).mp hpφ),
      ⟨boundedToFinSentence θ, htypes⟩⟩

end IsolatedTypes

/-! ### 2. Countable Henkin–Orey Omitting Types Theorem -/

section OmittingTypes

variable {L : Language.{u, v}}

/-- **Countable Henkin–Orey Omitting Types Theorem (partial-type form)**: over a countable language,
any satisfiable theory `T` has a countable nonempty model (in any universe `w`) omitting any
countable family of non-isolated partial types. -/
theorem henkinOmittingTypes_countable_partial
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsSatisfiable) {ι : Type*} [Countable ι] {n : ι → ℕ}
    (p : ∀ i, Set (L.BoundedFormula Empty (n i)))
    (hnp : ∀ i, ¬ ∃ φ : L.BoundedFormula Empty (n i),
      (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p i, T ⊨ᵇ (φ.imp ψ).alls) :
    ∃ (M : Type w) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
      ∀ i (a : Fin (n i) → M), ∃ ψ ∈ p i, ¬ ψ.Realize Empty.elim a :=
  Theory.exists_countable_model_omitting.{u, v, w} hT p hnp

private lemma realize_finSentenceToBounded_iff_models {L' : Language.{u, v}} {n : ℕ}
    (N : Type*) [S : L'[[Fin n]].Structure N] (σ : L'[[Fin n]].Sentence) :
    (let _ : L'.Structure N := (L'.lhomWithConstants (Fin n)).reduct N
     (finSentenceToBounded σ).Realize Empty.elim (fun i : Fin n ↦ (L'.con i : N))) ↔
      N ⊨ σ := by
  let _ : L'.Structure N := (L'.lhomWithConstants (Fin n)).reduct N
  let cN : Fin n → N := fun i ↦ (L'.con i : N)
  have h := realize_finSentenceToBounded (L := L') (M := N) σ cN
  dsimp only at h
  have hstruct : @withConstantsStructure L' N ((L'.lhomWithConstants (Fin n)).reduct N)
      (Fin n) (constantsOn.structure cN) = S := @withConstantsStructure_reduct_eq L' (Fin n) N S
  exact h.trans (by rw [hstruct])

private lemma models_of_models_boundedToFinSentence_finSentenceToBounded {L' : Language.{u, v}}
    {n : ℕ} (N : Type*) [S : L'[[Fin n]].Structure N] (σ : L'[[Fin n]].Sentence)
    (hψ : N ⊨ boundedToFinSentence (finSentenceToBounded σ)) : N ⊨ σ := by
  let _ : L'.Structure N := (L'.lhomWithConstants (Fin n)).reduct N
  let cN : Fin n → N := fun k ↦ (L'.con k : N)
  have hstruct : @withConstantsStructure L' N ((L'.lhomWithConstants (Fin n)).reduct N) (Fin n)
      (constantsOn.structure cN) = S := @withConstantsStructure_reduct_eq L' (Fin n) N S
  have hbf : (finSentenceToBounded σ).Realize Empty.elim cN := by
    have h1 := realize_boundedToFinSentence (L := L') (M := N) (finSentenceToBounded σ) cN
    dsimp only at h1; rw [hstruct] at h1; exact h1.mp hψ
  exact (realize_finSentenceToBounded_iff_models (L' := L') N σ).mp hbf

/-- **Countable Henkin–Orey Omitting Types Theorem (complete-type form)**: over a countable
language, any satisfiable theory `T` has a countable nonempty model (in any universe `w`) omitting
every member of a countable family of non-isolated complete types. -/
theorem henkinOmittingTypes_countable
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsSatisfiable) {ι : Type*} [Countable ι] {n : ι → ℕ}
    (p : ∀ i, CompleteTypeSpace T (Fin (n i)))
    (hnp : ∀ i, ¬ IsIsolatedType (p i)) :
    ∃ (M : Type w) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M) (_ : M ⊨ T),
      ∀ i (a : Fin (n i) → M), T.typeOf a ≠ p i := by
  let q : ∀ i, Set (L.BoundedFormula Empty (n i)) :=
    fun i ↦ {ψ : L.BoundedFormula Empty (n i) | boundedToFinSentence ψ ∈ p i}
  have hnq : ∀ i, ¬ ∃ φ : L.BoundedFormula Empty (n i),
      (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ q i, T ⊨ᵇ (φ.imp ψ).alls := by
    intro i ⟨φ, hsat, himp⟩
    apply hnp i
    refine isIsolatedType_iff_exists_satisfiable_and_models_imp.mpr
      ⟨boundedToFinSentence φ, ?_, ?_⟩
    · exact (typesWith_nonempty_iff_sat (boundedToFinSentence φ)).mp
        ((typesWith_boundedToFinSentence_nonempty_iff φ).mpr hsat)
    · intro σ hσ
      let ψ : L.BoundedFormula Empty (n i) := finSentenceToBounded σ
      have hψ_q : ψ ∈ q i :=
        (mem_boundedToFinSentence_finSentenceToBounded_iff (p i) σ).mpr hσ
      have hmod : (L.lhomWithConstants (Fin (n i))).onTheory T ⊨ᵇ
          (boundedToFinSentence φ).imp (boundedToFinSentence ψ) := by
        rw [← boundedToFinSentence_imp]
        exact (onTheory_models_boundedToFinSentence_iff (φ.imp ψ)).mpr (himp ψ hψ_q)
      rw [Theory.models_sentence_iff] at hmod ⊢
      intro M
      rw [Sentence.Realize, Formula.realize_imp]
      intro hφM
      have hψM : M ⊨ boundedToFinSentence ψ :=
        Formula.realize_imp.mp (hmod M) hφM
      exact models_of_models_boundedToFinSentence_finSentenceToBounded (L' := L) M σ hψM
  obtain ⟨M, _, hMc, hMne, hMT, homit⟩ :=
    henkinOmittingTypes_countable_partial.{u, v, w} hT q hnq
  refine ⟨M, inferInstance, hMc, hMne, hMT, fun i a heq ↦ ?_⟩
  obtain ⟨ψ, hψ_q, hψ_not⟩ := homit i a
  have hmem : boundedToFinSentence ψ ∈ T.typeOf a := heq.symm ▸ hψ_q
  exact hψ_not ((mem_typeOf_boundedToFinSentence ψ a).mp hmem)

/-- Over a countable language and a complete theory `T`, a complete `n`-type is isolated iff it is
realized in every countable nonempty model of `T` (in any fixed universe `w`). -/
theorem isIsolatedType_iff_realized_in_every_countable_model
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) {n : ℕ} (p : CompleteTypeSpace T (Fin n)) :
    IsIsolatedType p ↔
      ∀ (M : Type w) [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T],
        ∃ a : Fin n → M, T.typeOf a = p := by
  constructor
  · intro hp M _ _ _ _
    exact hp.exists_realization hT M
  · intro hreal
    by_contra hnp
    obtain ⟨M, _, hMc, hMne, hMT, homit⟩ :=
      henkinOmittingTypes_countable.{u, v, w} hT.1 (ι := Unit) (n := fun _ ↦ n)
        (fun _ ↦ p) (fun _ ↦ hnp)
    obtain ⟨a, ha⟩ := hreal M
    exact homit () a ha

end OmittingTypes

/-! ### 3. Atomic and Prime Models -/

section AtomicAndPrime

variable {L : Language.{u, v}}

/-- An $L$-structure $M$ is atomic if every finite tuple in $M$ satisfies an isolating formula over
$\mathrm{Th}(M)$. -/
def IsAtomicModel (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
    φ.Realize Empty.elim a ∧
      ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls

/-- Definitional unfolding of `IsAtomicModel`. -/
theorem isAtomicModel_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsAtomicModel L M =
      (∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
        φ.Realize Empty.elim a ∧
          ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) :=
  propext Iff.rfl

/-- Characterization of `IsAtomicModel`. -/
theorem isAtomicModel_iff {M : Type w} [L.Structure M] :
    IsAtomicModel L M ↔
      ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
        φ.Realize Empty.elim a ∧
          ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls :=
  Iff.rfl

/-- Atomicity is inherited along elementary embeddings. -/
theorem IsAtomicModel.of_elementaryEmbedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : N ↪ₑ[L] M) (hM : IsAtomicModel L M) :
    IsAtomicModel L N := by
  intro n a
  obtain ⟨φ, hφfa, hiso⟩ := hM n (f ∘ a)
  have hφa : φ.Realize Empty.elim a := by
    rwa [← f.map_boundedFormula φ Empty.elim a,
      Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim]
  refine ⟨φ, hφa, fun ψ hψa ↦ (f.map_sentence _).mpr (hiso ψ ?_)⟩
  rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim,
    f.map_boundedFormula ψ Empty.elim a]

/-- Atomicity is invariant under $L$-isomorphisms. -/
theorem isAtomicModel_iff_of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsAtomicModel L M ↔ IsAtomicModel L N :=
  ⟨IsAtomicModel.of_elementaryEmbedding e.symm.toElementaryEmbedding,
    IsAtomicModel.of_elementaryEmbedding e.toElementaryEmbedding⟩

/-- Over a complete theory `T`, a nonempty model `M ⊨ T` is atomic iff every finite tuple in `M`
satisfies an isolating formula over `T`. -/
theorem isAtomicModel_iff_exists_isIsolatingFormula {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicModel L M ↔
      ∀ (n : ℕ) (a : Fin n → M), ∃ θ : L.BoundedFormula Empty n,
        IsIsolatingFormula T θ ∧ θ.Realize Empty.elim a := by
  rw [isAtomicModel_iff]
  refine forall₂_congr fun n a ↦ ⟨fun ⟨φ, hφa, hiso⟩ ↦ ?_, fun ⟨θ, hθ, hθa⟩ ↦ ?_⟩
  · have hφ_exs : M ⊨ φ.exs := by
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        BoundedFormula.realize_exs]
      exact ⟨a, hφa⟩
    have hsat : (insert φ.exs T).IsSatisfiable := by
      have _ : M ⊨ insert φ.exs T := Theory.model_insert_iff.mpr ⟨hφ_exs, ‹M ⊨ T›⟩
      exact Theory.Model.isSatisfiable M
    refine ⟨φ, isIsolatingFormula_iff.mpr ⟨hsat, fun ψ ↦ ?_⟩, hφa⟩
    by_cases hψa : ψ.Realize Empty.elim a
    · exact Or.inl ((hT.realize_sentence_iff _ M).mp (hiso ψ hψa))
    · exact Or.inr
        ((hT.realize_sentence_iff _ M).mp (hiso ψ.not (BoundedFormula.realize_not.mpr hψa)))
  · obtain ⟨_, hdec⟩ := isIsolatingFormula_iff.mp hθ
    refine ⟨θ, hθa, fun ψ hψa ↦ ?_⟩
    rcases hdec ψ with h1 | h2
    · exact h1.realize_sentence M
    · exfalso
      have hall := (Sentence.realize_alls _).mp (h2.realize_sentence M) a
      exact BoundedFormula.realize_not.mp (BoundedFormula.realize_imp.mp hall hθa) hψa

/-- Over a complete theory `T`, a nonempty model `M ⊨ T` is atomic iff every finite tuple in `M`
realizes an isolated complete type over `T`. -/
theorem isAtomicModel_iff_typeOf_isIsolated {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicModel L M ↔ ∀ (n : ℕ) (a : Fin n → M), IsIsolatedType (T.typeOf a) := by
  rw [isAtomicModel_iff_exists_isIsolatingFormula hT]
  refine forall₂_congr fun n a ↦ ?_
  rw [isIsolatedType_fin_iff_exists_isIsolatingFormula]
  exact exists_congr fun θ ↦ and_congr_right fun _ ↦
    (mem_typeOf_boundedToFinSentence θ a).symm

/-- One-step atomic realization lemma: if `M` is atomic, `M ≅[L] N`, and finite tuples
`a : Fin n → M` and `b : Fin n → N` realize the same `n`-formulas, then every `x : M` matches
some `y : N` preserving all `(n + 1)`-formulas. -/
theorem IsAtomicModel.exists_snoc_realize_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsAtomicModel L M) (hMN : M ≅[L] N) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N}
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    (x : M) :
    ∃ y : N, ∀ ψ : L.BoundedFormula Empty (n + 1),
      ψ.Realize Empty.elim (Fin.snoc a x) ↔ ψ.Realize Empty.elim (Fin.snoc b y) := by
  obtain ⟨φ, hφax, hiso⟩ := hM (n + 1) (Fin.snoc a x)
  obtain ⟨y, hφby⟩ := BoundedFormula.realize_ex.mp
    ((hab φ.ex).mp (BoundedFormula.realize_ex.mpr ⟨x, hφax⟩))
  refine ⟨y, fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩⟩
  · have hallN := (elementarilyEquivalent_iff.mp hMN _).mp (hiso ψ hψ)
    exact BoundedFormula.realize_imp.mp ((Sentence.realize_alls _).mp hallN _) hφby
  · by_contra hnot
    have hallN := (elementarilyEquivalent_iff.mp hMN _).mp
      (hiso ψ.not (BoundedFormula.realize_not.mpr hnot))
    exact BoundedFormula.realize_not.mp
      (BoundedFormula.realize_imp.mp ((Sentence.realize_alls _).mp hallN _) hφby) hψ

private lemma realize_zero_iff_sentence {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (hMN : M ≅[L] N) (φ : L.BoundedFormula Empty 0) :
    φ.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔
      φ.Realize (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N) := by
  rw [Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M),
    Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N),
    Subsingleton.elim (Empty.elim : Empty → M) default,
    Subsingleton.elim (Empty.elim : Empty → N) default]
  exact elementarilyEquivalent_iff.mp hMN φ

private noncomputable def atomicForthChain {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsAtomicModel L M) (hMN : M ≅[L] N)
    (enum : ℕ → M) :
    ∀ m : ℕ, { p : (Fin m → M) × (Fin m → N) //
      ∀ φ : L.BoundedFormula Empty m,
        φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2 }
  | 0 => ⟨(Fin.elim0, Fin.elim0), realize_zero_iff_sentence hMN⟩
  | m + 1 =>
    let prev := atomicForthChain hM hMN enum m
    let hex := hM.exists_snoc_realize_iff hMN prev.2 (enum m)
    ⟨(Fin.snoc prev.1.1 (enum m), Fin.snoc prev.1.2 (Classical.choose hex)),
      Classical.choose_spec hex⟩

private lemma atomicForthChain_castLE {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsAtomicModel L M) (hMN : M ≅[L] N)
    (enum : ℕ → M) {k : ℕ} :
    ∀ {m : ℕ} (h : k ≤ m),
      ((atomicForthChain hM hMN enum m).1.1 ∘ Fin.castLE h =
        (atomicForthChain hM hMN enum k).1.1) ∧
      ((atomicForthChain hM hMN enum m).1.2 ∘ Fin.castLE h =
        (atomicForthChain hM hMN enum k).1.2)
  | 0, h => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; exact ⟨rfl, rfl⟩
  | m + 1, h => by
    rcases Nat.of_le_succ h with hle | rfl
    · obtain ⟨ih1, ih2⟩ := atomicForthChain_castLE hM hMN enum hle
      have hcast : ∀ i : Fin k, Fin.castLE h i = (Fin.castLE hle i).castSucc := fun _ ↦ rfl
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · rw [Function.comp_apply, hcast i]
        simp only [atomicForthChain, Fin.snoc_castSucc]
        exact congrFun ih1 i
      · rw [Function.comp_apply, hcast i]
        simp only [atomicForthChain, Fin.snoc_castSucc]
        exact congrFun ih2 i
    · exact ⟨rfl, rfl⟩

private lemma nonempty_elementaryEmbedding_of_isAtomicModel {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Nonempty M]
    (hM : IsAtomicModel L M) (hMN : M ≅[L] N) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat M
  let ch := atomicForthChain hM hMN enum
  let seqN : ℕ → N := fun k ↦ (ch (k + 1)).1.2 (Fin.last k)
  have hatM : ∀ {m k : ℕ} (hk : k < m), (ch m).1.1 ⟨k, hk⟩ = enum k := fun {m k} hk ↦ by
    have hle : k + 1 ≤ m := hk
    have hi : (⟨k, hk⟩ : Fin m) = Fin.castLE hle (Fin.last k) := by ext; rfl
    refine (congrArg (ch m).1.1 hi).trans ?_
    exact (congrFun (atomicForthChain_castLE hM hMN enum hle).1 (Fin.last k)).trans
      (by simp [atomicForthChain])
  have hatN : ∀ {m k : ℕ} (hk : k < m), (ch m).1.2 ⟨k, hk⟩ = seqN k := fun {m k} hk ↦ by
    have hle : k + 1 ≤ m := hk
    have hi : (⟨k, hk⟩ : Fin m) = Fin.castLE hle (Fin.last k) := by ext; rfl
    exact (congrArg (ch m).1.2 hi).trans
      (congrFun (atomicForthChain_castLE hM hMN enum hle).2 (Fin.last k))
  let toFun : M → N := fun x ↦ seqN (Classical.choose (henum x))
  have hmap : ∀ (r : ℕ) (φ : L.Formula (Fin r)) (x : Fin r → M),
      φ.Realize (toFun ∘ x) ↔ φ.Realize x := fun r φ x ↦ by
    let g : Fin r → ℕ := fun j ↦ Classical.choose (henum (x j))
    let m : ℕ := (Finset.univ.image g).sup id + 1
    have hgm : ∀ j : Fin r, g j < m := fun j ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ j)))
    let idx : Fin r → Fin m := fun j ↦ ⟨g j, hgm j⟩
    let ψ : L.BoundedFormula Empty (m + 0) := BoundedFormula.relabel (Sum.inr ∘ idx) φ
    have hMψ : ψ.Realize Empty.elim (ch m).1.1 ↔ φ.Realize x := by
      rw [BoundedFormula.realize_relabel, Formula.Realize]
      have h1 : Sum.elim Empty.elim (ch m).1.1 ∘ (Sum.inr ∘ idx) = x := by
        ext j; simp [idx, hatM (hgm j), g, Classical.choose_spec (henum (x j))]
      have h0 : (ch m).1.1 ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default :=
        Subsingleton.elim _ _
      rw [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, h1, h0]
    have hNψ : ψ.Realize Empty.elim (ch m).1.2 ↔ φ.Realize (toFun ∘ x) := by
      rw [BoundedFormula.realize_relabel, Formula.Realize]
      have h1 : Sum.elim Empty.elim (ch m).1.2 ∘ (Sum.inr ∘ idx) = toFun ∘ x := by
        ext j; simp [idx, hatN (hgm j), toFun, g]
      have h0 : (ch m).1.2 ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default :=
        Subsingleton.elim _ _
      rw [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, h1, h0]
    exact hNψ.symm.trans (((ch m).2 ψ).symm.trans hMψ)
  exact ⟨⟨toFun, hmap⟩⟩

private noncomputable def bfAtomChain {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsAtomicModel L M) (hN : IsAtomicModel L N)
    (hMN : M ≅[L] N) (enumM : ℕ → M) (enumN : ℕ → N) :
    ∀ n : ℕ, { p : (Fin (2 * n) → M) × (Fin (2 * n) → N) //
      ∀ φ : L.BoundedFormula Empty (2 * n), φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2 }
  | 0 => ⟨(Fin.elim0, Fin.elim0), realize_zero_iff_sentence hMN⟩
  | n + 1 =>
    let prev := bfAtomChain hM hN hMN enumM enumN n
    let hex1 := hM.exists_snoc_realize_iff hMN prev.2 (enumM n)
    let y := Classical.choose hex1
    let hy : ∀ ψ : L.BoundedFormula Empty (2 * n + 1),
        ψ.Realize Empty.elim (Fin.snoc prev.1.2 y) ↔
          ψ.Realize Empty.elim (Fin.snoc prev.1.1 (enumM n)) :=
      fun ψ ↦ (Classical.choose_spec hex1 ψ).symm
    let hex2 := hN.exists_snoc_realize_iff hMN.symm hy (enumN n)
    let x := Classical.choose hex2
    ⟨(Fin.snoc (Fin.snoc prev.1.1 (enumM n)) x, Fin.snoc (Fin.snoc prev.1.2 y) (enumN n)),
      fun ψ ↦ (Classical.choose_spec hex2 ψ).symm⟩

private lemma bfAtomChain_castLE {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsAtomicModel L M) (hN : IsAtomicModel L N)
    (hMN : M ≅[L] N) (enumM : ℕ → M) (enumN : ℕ → N) {m : ℕ} :
    ∀ {n : ℕ} (h : m ≤ n),
      ((bfAtomChain hM hN hMN enumM enumN n).1.1 ∘ Fin.castLE (Nat.mul_le_mul_left 2 h) =
        (bfAtomChain hM hN hMN enumM enumN m).1.1) ∧
      ((bfAtomChain hM hN hMN enumM enumN n).1.2 ∘ Fin.castLE (Nat.mul_le_mul_left 2 h) =
        (bfAtomChain hM hN hMN enumM enumN m).1.2)
  | 0, h => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact ⟨rfl, rfl⟩
  | n + 1, h => by
    rcases Nat.of_le_succ h with hle | rfl
    · obtain ⟨ih1, ih2⟩ := bfAtomChain_castLE hM hN hMN enumM enumN hle
      have hcast : ∀ i : Fin (2 * m), Fin.castLE (Nat.mul_le_mul_left 2 h) i =
          ((Fin.castLE (Nat.mul_le_mul_left 2 hle) i).castSucc).castSucc := fun _ ↦ rfl
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · rw [Function.comp_apply, hcast i]; simp only [bfAtomChain, Fin.snoc_castSucc]
        exact congrFun ih1 i
      · rw [Function.comp_apply, hcast i]; simp only [bfAtomChain, Fin.snoc_castSucc]
        exact congrFun ih2 i
    · exact ⟨rfl, rfl⟩

private lemma chain_coord_eq_at {P : Type*} (tup : ∀ n : ℕ, Fin (2 * n) → P)
    (hcoh : ∀ {m n : ℕ} (h : m ≤ n), tup n ∘ Fin.castLE (Nat.mul_le_mul_left 2 h) = tup m)
    {n : ℕ} (i : Fin (2 * n)) : tup n i = tup (i.1 + 1) ⟨i.1, by omega⟩ := by
  by_cases hle : i.1 + 1 ≤ n
  · have hi : i = Fin.castLE (Nat.mul_le_mul_left 2 hle) ⟨i.1, by omega⟩ := by ext; rfl
    exact (congrArg (tup n) hi).trans (congrFun (hcoh hle) ⟨i.1, by omega⟩)
  · have hle' : n ≤ i.1 + 1 := by omega
    have hi' : Fin.castLE (Nat.mul_le_mul_left 2 hle') i = ⟨i.1, by omega⟩ := by ext; rfl
    exact (congrFun (hcoh hle') i).symm.trans (congrArg (tup (i.1 + 1)) hi')

/-- Back-and-forth uniqueness of countable atomic models: any two countable nonempty elementarily
equivalent atomic $L$-structures are isomorphic. -/
theorem IsAtomicModel.nonempty_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    (hM : IsAtomicModel L M) (hN : IsAtomicModel L N) (hMN : M ≅[L] N) :
    Nonempty (M ≃[L] N) := by
  obtain ⟨enumM, henumM⟩ := exists_surjective_nat M
  obtain ⟨enumN, henumN⟩ := exists_surjective_nat N
  let ch := bfAtomChain hM hN hMN enumM enumN
  let seqM : ℕ → M := fun k ↦ (ch (k + 1)).1.1 ⟨k, by omega⟩
  let seqN : ℕ → N := fun k ↦ (ch (k + 1)).1.2 ⟨k, by omega⟩
  have hatM : ∀ {n : ℕ} (i : Fin (2 * n)), (ch n).1.1 i = seqM i.1 :=
    chain_coord_eq_at (fun n ↦ (ch n).1.1) fun h ↦ (bfAtomChain_castLE hM hN hMN enumM enumN h).1
  have hatN : ∀ {n : ℕ} (i : Fin (2 * n)), (ch n).1.2 i = seqN i.1 :=
    chain_coord_eq_at (fun n ↦ (ch n).1.2) fun h ↦ (bfAtomChain_castLE hM hN hMN enumM enumN h).2
  have hsurjM : Function.Surjective seqM := fun x ↦ by
    obtain ⟨k, rfl⟩ := henumM x
    let i : Fin (2 * (k + 1)) := (Fin.last (2 * k)).castSucc
    exact ⟨i.1, (hatM i).symm.trans (by simp [ch, bfAtomChain, i])⟩
  have hsurjN : Function.Surjective seqN := fun y ↦ by
    obtain ⟨k, rfl⟩ := henumN y
    let i : Fin (2 * (k + 1)) := Fin.last (2 * k + 1)
    exact ⟨i.1, (hatN i).symm.trans (by simp [ch, bfAtomChain, i])⟩
  have heq_iff : ∀ k l : ℕ, seqM k = seqM l ↔ seqN k = seqN l := fun k l ↦ by
    let m := max k l + 1
    let ik : Fin (2 * m) := ⟨k, by omega⟩
    let il : Fin (2 * m) := ⟨l, by omega⟩
    simpa [hatM, hatN, ik, il] using
      (ch m).2 ((Term.var (Sum.inr ik)).bdEqual (Term.var (Sum.inr il)))
  let toFun : M → N := fun x ↦ seqN (Classical.choose (hsurjM x))
  let invFun : N → M := fun y ↦ seqM (Classical.choose (hsurjN y))
  have htoFun_seq : ∀ k : ℕ, toFun (seqM k) = seqN k :=
    fun k ↦ (heq_iff _ _).mp (Classical.choose_spec (hsurjM (seqM k)))
  have hinvFun_seq : ∀ k : ℕ, invFun (seqN k) = seqM k :=
    fun k ↦ (heq_iff _ _).mpr (Classical.choose_spec (hsurjN (seqN k)))
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by obtain ⟨k, rfl⟩ := hsurjM x; rw [htoFun_seq, hinvFun_seq]
    right_inv := fun y ↦ by obtain ⟨k, rfl⟩ := hsurjN y; rw [hinvFun_seq, htoFun_seq]
    map_fun' := fun {r} f x ↦ ?_
    map_rel' := fun {r} R x ↦ ?_ }⟩
  · let g : Fin r → ℕ := fun i ↦ Classical.choose (hsurjM (x i))
    let k0 : ℕ := Classical.choose (hsurjM (Structure.funMap f x))
    let m : ℕ := max k0 ((Finset.univ.image g).sup id) + 1
    have hgm : ∀ i : Fin r, g i < 2 * m := fun i ↦ by
      have hi : g i ≤ (Finset.univ.image g).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ i))
      omega
    let i0 : Fin (2 * m) := ⟨k0, by omega⟩
    let idx : Fin r → Fin (2 * m) := fun i ↦ ⟨g i, hgm i⟩
    let grF : L.BoundedFormula Empty (2 * m) :=
      (Term.var (Sum.inr i0)).bdEqual (Term.func f fun i ↦ Term.var (Sum.inr (idx i)))
    have hM_gr : grF.Realize Empty.elim (ch m).1.1 := by
      simp only [grF, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        Term.realize_func, hatM, i0, idx]
      have hx : (fun i ↦ seqM (g i)) = x := funext fun i ↦ Classical.choose_spec (hsurjM (x i))
      rw [hx]
      exact Classical.choose_spec (hsurjM (Structure.funMap f x))
    have hN_gr : grF.Realize Empty.elim (ch m).1.2 := ((ch m).2 grF).mp hM_gr
    simp only [grF, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      Term.realize_func, hatN, i0, idx] at hN_gr
    exact hN_gr
  · let g : Fin r → ℕ := fun i ↦ Classical.choose (hsurjM (x i))
    let m : ℕ := (Finset.univ.image g).sup id + 1
    have hgm : ∀ i : Fin r, g i < 2 * m := fun i ↦ by
      have hi : g i ≤ (Finset.univ.image g).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ i))
      omega
    let idx : Fin r → Fin (2 * m) := fun i ↦ ⟨g i, hgm i⟩
    let relF : L.BoundedFormula Empty (2 * m) :=
      Relations.boundedFormula R fun i ↦ Term.var (Sum.inr (idx i))
    have hiff := ((ch m).2 relF).symm
    simp only [relF, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr,
      hatM, hatN, idx] at hiff
    have hx : (fun i ↦ seqM (g i)) = x := funext fun i ↦ Classical.choose_spec (hsurjM (x i))
    have htx : (fun i ↦ seqN (g i)) = toFun ∘ x := rfl
    rwa [hx, htx] at hiff

/-- A prime model of an $L$-theory $T$ is a nonempty model $M \models T$ that embeds elementarily
into every nonempty model of $T$. -/
def IsPrimeModel (T : L.Theory) (M : Type w) [L.Structure M] : Prop :=
  Nonempty M ∧ M ⊨ T ∧
    ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)

/-- Definitional unfolding of `IsPrimeModel`. -/
theorem isPrimeModel_def (T : L.Theory) (M : Type w) [L.Structure M] :
    IsPrimeModel T M =
      (Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) :=
  propext Iff.rfl

/-- Characterization of `IsPrimeModel`. -/
theorem isPrimeModel_iff {T : L.Theory} {M : Type w} [L.Structure M] :
    IsPrimeModel T M ↔
      Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N) :=
  Iff.rfl

/-- A prime model of `T` embeds elementarily into every nonempty model of `T` in any universe. -/
theorem IsPrimeModel.nonempty_elementaryEmbedding {T : L.Theory} {M : Type w} [L.Structure M]
    (hM : IsPrimeModel T M) (N : Type w') [L.Structure N] [Nonempty N] (hN : N ⊨ T) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨S, _⟩ := L.exists_small_elementarySubstructure N
  have _ : Nonempty S := S.subtype.elementarilyEquivalent.symm.nonempty
  let e : S ≃ Shrink.{max u v} S := equivShrink.{max u v} S
  let _ : L.Structure (Shrink.{max u v} S) := e.inducedStructure
  have _ : Nonempty (Shrink.{max u v} S) := e.symm.surjective.nonempty
  have hST : S ⊨ T := (S.subtype.theory_model_iff T).mpr hN
  have hShrinkT : Shrink.{max u v} S ⊨ T :=
    (e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff T).mp hST
  obtain ⟨f⟩ := hM.2.2 (Shrink.{max u v} S) hShrinkT
  exact ⟨S.subtype.comp (e.inducedStructureEquiv.symm.toElementaryEmbedding.comp f)⟩

/-- Being a prime model of `T` is invariant under $L$-isomorphisms. -/
theorem isPrimeModel_iff_of_equiv {T : L.Theory} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsPrimeModel T M ↔ IsPrimeModel T N := by
  refine ⟨fun ⟨hneM, hMT, hemb⟩ ↦ ?_, fun ⟨hneN, hNT, hemb⟩ ↦ ?_⟩
  · have _ : Nonempty M := hneM
    have _ : Nonempty N := hneM.map e
    refine ⟨‹Nonempty N›, (e.toElementaryEmbedding.theory_model_iff T).mp hMT, fun P _ _ hPT ↦ ?_⟩
    obtain ⟨f⟩ := hemb P hPT
    exact ⟨f.comp e.symm.toElementaryEmbedding⟩
  · have _ : Nonempty N := hneN
    have _ : Nonempty M := hneN.map e.symm
    refine ⟨‹Nonempty M›, (e.toElementaryEmbedding.theory_model_iff T).mpr hNT, fun P _ _ hPT ↦ ?_⟩
    obtain ⟨f⟩ := hemb P hPT
    exact ⟨f.comp e.toElementaryEmbedding⟩

private lemma false_of_satisfiable_and_models_imp_not {T : L.Theory} {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hsat : (insert φ.exs T).IsSatisfiable)
    (hall : T ⊨ᵇ (φ.imp φ.not).alls) : False := by
  obtain ⟨P⟩ := hsat
  have hP := Theory.model_insert_iff.mp P.is_model
  have _ : P ⊨ T := hP.2
  obtain ⟨b, hb⟩ : ∃ b : Fin n → P, φ.Realize Empty.elim b := by
    have h1 := hP.1
    rwa [Sentence.Realize, Subsingleton.elim (default : Empty → P) Empty.elim,
      BoundedFormula.realize_exs] at h1
  have hbn : φ.not.Realize Empty.elim b :=
    BoundedFormula.realize_imp.mp ((Sentence.realize_alls _).mp (hall.realize_sentence P) b) hb
  exact BoundedFormula.realize_not.mp hbn hb

private lemma isPrimeModel_of_isAtomicModel {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T]
    (hM : IsAtomicModel L M) : IsPrimeModel T M :=
  ⟨‹Nonempty M›, ‹M ⊨ T›, fun P _ _ hPT ↦
    nonempty_elementaryEmbedding_of_isAtomicModel hM (hT.models_elementarily_equivalent M P)⟩

/-- **Vaught's Characterization of Prime Models**: over a countable language and a complete theory
`T`, `M` is a prime model of `T` iff `M` is a countable nonempty atomic model of `T`. -/
theorem isPrimeModel_iff_countable_and_isAtomicModel
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) {M : Type w} [L.Structure M] :
    IsPrimeModel T M ↔ Nonempty M ∧ M ⊨ T ∧ Countable M ∧ IsAtomicModel L M := by
  constructor
  · intro hM
    have _ : Nonempty M := hM.1
    have _ : M ⊨ T := hM.2.1
    have hcnt : Countable M := by
      obtain ⟨m⟩ := hM.1
      obtain ⟨S, _, hSelem, hScnt⟩ := exists_countable_aElementary_substructure
        (Fragment.firstOrder L) Fragment.firstOrder_countable (Set.countable_singleton m)
      have _ : Nonempty S :=
        (hSelem.toElementaryEmbedding le_rfl).elementarilyEquivalent.symm.nonempty
      let e : S ≃ Shrink.{max u v} S := equivShrink.{max u v} S
      let _ : L.Structure (Shrink.{max u v} S) := e.inducedStructure
      have _ : Nonempty (Shrink.{max u v} S) := e.symm.surjective.nonempty
      have hST : S ⊨ T := ((hSelem.toElementaryEmbedding le_rfl).theory_model_iff T).mpr hM.2.1
      have hShT : Shrink.{max u v} S ⊨ T :=
        (e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff T).mp hST
      obtain ⟨f⟩ := hM.2.2 (Shrink.{max u v} S) hShT
      have _ : Countable (Shrink.{max u v} S) := e.symm.injective.countable
      exact f.injective.countable
    refine ⟨hM.1, hM.2.1, hcnt, fun n a ↦ ?_⟩
    by_contra hnot_iso
    let p : Set (L.BoundedFormula Empty n) := {ψ | ψ.Realize Empty.elim a}
    have hnp : ¬∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls := by
      rintro ⟨φ, hsat, himp⟩
      refine hnot_iso ⟨φ, ?_, fun ψ hψ ↦ (himp ψ hψ).realize_sentence M⟩
      by_contra hφn
      exact false_of_satisfiable_and_models_imp_not hsat
        (himp φ.not (BoundedFormula.realize_not.mpr hφn))
    obtain ⟨P, _, _, hPne, hPT, hPo⟩ := henkinOmittingTypes_countable_partial.{u, v, max u v}
      hT.1 (fun _ : Unit ↦ p) (fun _ ↦ hnp)
    obtain ⟨f⟩ := hM.2.2 P hPT
    obtain ⟨ψ, hψa, hψfa⟩ := hPo () (f ∘ a)
    exact hψfa (by
      rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → M)) Empty.elim,
        f.map_boundedFormula ψ Empty.elim a])
  · rintro ⟨hne, hMT, hcnt, hatom⟩
    exact isPrimeModel_of_isAtomicModel hT hatom

/-- Uniqueness of prime models up to isomorphism over a countable language and complete theory. -/
theorem IsPrimeModel.nonempty_equiv
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (hM : IsPrimeModel T M) (hN : IsPrimeModel T N) :
    Nonempty (M ≃[L] N) := by
  obtain ⟨hMne, hMT, hMc, hMa⟩ := (isPrimeModel_iff_countable_and_isAtomicModel hT).mp hM
  obtain ⟨hNne, hNT, hNc, hNa⟩ := (isPrimeModel_iff_countable_and_isAtomicModel hT).mp hN
  exact hMa.nonempty_equiv hNa (hT.models_elementarily_equivalent M N)

/-- Over a countable language and a complete theory `T`, a countable nonempty atomic model of `T`
exists (in any universe `w`) iff isolated types are dense in `CompleteTypeSpace T (Fin n)` for
every `n : ℕ`. -/
theorem exists_countable_atomicModel_iff_dense_isolatedTypes
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ (M : Type w) (_ : L.Structure M),
        Countable M ∧ Nonempty M ∧ M ⊨ T ∧ IsAtomicModel L M) ↔
      ∀ n : ℕ, Dense {p : CompleteTypeSpace T (Fin n) | IsIsolatedType p} := by
  simp_rw [dense_isIsolatedType_fin_iff]
  constructor
  · rintro ⟨M, _, _, hMne, hMT, hMa⟩ n φ hsat
    have hMφ : M ⊨ φ.exs := by
      rcases hT.2 φ.exs with h1 | h2
      · exact h1.realize_sentence M
      · exfalso
        obtain ⟨P⟩ := hsat
        have hP := Theory.model_insert_iff.mp P.is_model
        have _ : P ⊨ T := hP.2
        exact Formula.realize_not.mp (h2.realize_sentence P) hP.1
    obtain ⟨a, hφa⟩ : ∃ a : Fin n → M, φ.Realize Empty.elim a := by
      rwa [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        BoundedFormula.realize_exs] at hMφ
    obtain ⟨θ, hθ_atom, hθa⟩ := (isAtomicModel_iff_exists_isIsolatingFormula hT).mp hMa n a
    refine ⟨θ, hθ_atom, ?_⟩
    rcases (isIsolatingFormula_iff.mp hθ_atom).2 φ with h1 | h2
    · exact h1
    · exfalso
      have hall := (Sentence.realize_alls _).mp (h2.realize_sentence M) a
      exact BoundedFormula.realize_not.mp (BoundedFormula.realize_imp.mp hall hθa) hφa
  · intro hdense
    let nonAtoms (n : ℕ) : Set (L.BoundedFormula Empty n) :=
      BoundedFormula.not '' {θ : L.BoundedFormula Empty n | IsIsolatingFormula T θ}
    have hnp : ∀ n : ℕ, ¬∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ nonAtoms n, T ⊨ᵇ (φ.imp ψ).alls := by
      rintro n ⟨φ, hsat, himp⟩
      obtain ⟨θ, hθ_atom, hθφ⟩ := hdense n φ hsat
      have hφ_not_θ : T ⊨ᵇ (φ.imp θ.not).alls := himp θ.not ⟨θ, hθ_atom, rfl⟩
      have hθ_not_θ : T ⊨ᵇ (θ.imp θ.not).alls :=
        Theory.models_sentence_iff.mpr fun P ↦ (Sentence.realize_alls _).mpr fun b ↦
          BoundedFormula.realize_imp.mpr fun hbθ ↦
            BoundedFormula.realize_imp.mp
              ((Sentence.realize_alls _).mp (hφ_not_θ.realize_sentence P) b)
              (BoundedFormula.realize_imp.mp
                ((Sentence.realize_alls _).mp (hθφ.realize_sentence P) b) hbθ)
      exact false_of_satisfiable_and_models_imp_not (isIsolatingFormula_iff.mp hθ_atom).1 hθ_not_θ
    obtain ⟨M, _, hMc, hMne, hMT, hMo⟩ := henkinOmittingTypes_countable_partial.{u, v, w}
      hT.1 nonAtoms hnp
    refine ⟨M, inferInstance, hMc, hMne, hMT,
      (isAtomicModel_iff_exists_isIsolatingFormula hT).mpr fun n a ↦ ?_⟩
    obtain ⟨_, ⟨θ, hθ_atom, rfl⟩, hnot_neg⟩ := hMo n a
    exact ⟨θ, hθ_atom,
      Classical.byContradiction fun hna ↦ hnot_neg (BoundedFormula.realize_not.mpr hna)⟩

/-- Over a countable language and a complete theory `T`, a prime model of `T` exists (in any
universe `w`) iff isolated types are dense in `CompleteTypeSpace T (Fin n)` for every `n : ℕ`. -/
theorem exists_primeModel_iff_dense_isolatedTypes
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ (M : Type w) (_ : L.Structure M), IsPrimeModel T M) ↔
      ∀ n : ℕ, Dense {p : CompleteTypeSpace T (Fin n) | IsIsolatedType p} := by
  rw [← exists_countable_atomicModel_iff_dense_isolatedTypes.{u, v, w} hT]
  refine exists₂_congr fun M _ ↦ ?_
  rw [isPrimeModel_iff_countable_and_isAtomicModel hT]
  tauto

/-- Every small complete theory over a countable language (i.e. with countable Stone spaces
`CompleteTypeSpace T (Fin n)` for all `n`) has a prime model in every universe `w`. -/
theorem exists_primeModel_of_countable_typeSpace
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (CompleteTypeSpace T (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M), IsPrimeModel T M :=
  (exists_primeModel_iff_dense_isolatedTypes.{u, v, w} hT).mpr fun n ↦ by
    have _ := hsmall n
    exact dense_isIsolatedType_of_countable T (Fin n)

end AtomicAndPrime

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

attribute [local instance] Language.emptyStructure

/-- Positive witness: `Fin 2` is an atomic model in `Language.empty`. -/
theorem isAtomicModel_empty_fin_two : IsAtomicModel Language.empty (Fin 2) := by
  intro n a
  classical
  let eqPair (p : Fin n × Fin n) : Language.empty.BoundedFormula Empty n :=
    if a p.1 = a p.2 then (Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))
    else ((Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))).not
  let φ : Language.empty.BoundedFormula Empty n := BoundedFormula.iInf eqPair
  refine ⟨φ, BoundedFormula.realize_iInf.mpr fun ⟨i, j⟩ ↦ ?_, fun ψ hψa ↦ ?_⟩
  · dsimp only [eqPair]; split_ifs with h <;> simp [h]
  · refine (Sentence.realize_alls _).mpr fun b ↦ BoundedFormula.realize_imp.mpr fun hφb ↦ ?_
    have hker : ∀ i j : Fin n, a i = a j ↔ b i = b j := fun i j ↦ by
      have hij := BoundedFormula.realize_iInf.mp hφb (i, j)
      dsimp only [eqPair] at hij
      split_ifs at hij with h
      · simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hij
        exact iff_of_true h hij
      · simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inr] at hij
        exact iff_of_false h hij
    have hex_perm : ∃ σ : _root_.Equiv.Perm (Fin 2), σ ∘ a = b := by
      by_cases h0 : ∃ i, a i = 0
      · obtain ⟨i0, hi0⟩ := h0
        by_cases h1 : ∃ j, a j = 1
        · obtain ⟨j1, hj1⟩ := h1
          have hne : b i0 ≠ b j1 := fun heq ↦
            Fin.zero_ne_one (hi0.symm.trans (((hker i0 j1).mpr heq).trans hj1))
          rcases eq_or_ne (b i0) 0 with hb0 | hb0
          · have hb1 : b j1 = 1 := Fin.eq_one_of_ne_zero _ fun hbj ↦ hne (hb0.trans hbj.symm)
            refine ⟨_root_.Equiv.refl (Fin 2), funext fun k ↦ ?_⟩
            rcases eq_or_ne (a k) 0 with hak | hak
            · simp [hak, ((hker k i0).mp (hak.trans hi0.symm)).trans hb0]
            · replace hak := Fin.eq_one_of_ne_zero _ hak
              simp [hak, ((hker k j1).mp (hak.trans hj1.symm)).trans hb1]
          · replace hb0 := Fin.eq_one_of_ne_zero _ hb0
            have hb1 : b j1 = 0 :=
              by_contra fun hbj ↦ hne (hb0.trans (Fin.eq_one_of_ne_zero _ hbj).symm)
            refine ⟨_root_.Equiv.swap 0 1, funext fun k ↦ ?_⟩
            rcases eq_or_ne (a k) 0 with hak | hak
            · simp [hak, ((hker k i0).mp (hak.trans hi0.symm)).trans hb0]
            · replace hak := Fin.eq_one_of_ne_zero _ hak
              simp [hak, ((hker k j1).mp (hak.trans hj1.symm)).trans hb1]
        · push Not at h1
          have ha_all : ∀ k, a k = 0 :=
            fun k ↦ by_contra fun hak ↦ h1 k (Fin.eq_one_of_ne_zero _ hak)
          refine ⟨_root_.Equiv.swap 0 (b i0), funext fun k ↦ ?_⟩
          simp [ha_all k, (hker k i0).mp ((ha_all k).trans (ha_all i0).symm)]
      · push Not at h0
        by_cases hn : n = 0
        · subst hn; exact ⟨_root_.Equiv.refl (Fin 2), Subsingleton.elim _ _⟩
        · let i1 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
          have ha_all : ∀ k, a k = 1 := fun k ↦ Fin.eq_one_of_ne_zero _ (h0 k)
          refine ⟨_root_.Equiv.swap 1 (b i1), funext fun k ↦ ?_⟩
          simp [ha_all k, (hker k i1).mp ((ha_all k).trans (ha_all i1).symm)]
    obtain ⟨σ, rfl⟩ := hex_perm
    let e : Fin 2 ≃[Language.empty] Fin 2 := { toEquiv := σ }
    have he := (e.toElementaryEmbedding.map_boundedFormula ψ Empty.elim a).mpr hψa
    have h0 : e.toElementaryEmbedding ∘ (Empty.elim : Empty → Fin 2) = Empty.elim :=
      Subsingleton.elim _ _
    rwa [h0] at he

/-- Positive witness: in `Language.empty`, the complete $2$-type of `![0, 0]` in `Fin 2` is
isolated. -/
theorem isIsolatedType_empty_fin_two_zero_zero :
    IsIsolatedType ((Language.empty.completeTheory (Fin 2)).typeOf ![(0 : Fin 2), 0]) :=
  (isAtomicModel_iff_typeOf_isIsolated (completeTheory.isComplete Language.empty (Fin 2))).mp
    isAtomicModel_empty_fin_two 2 ![(0 : Fin 2), 0]

/-- Positive witness: `Fin 2` is a prime model of `Language.empty.completeTheory (Fin 2)`. -/
theorem isPrimeModel_empty_fin_two :
    IsPrimeModel (Language.empty.completeTheory (Fin 2)) (Fin 2) :=
  isPrimeModel_of_isAtomicModel (completeTheory.isComplete Language.empty (Fin 2))
    isAtomicModel_empty_fin_two

private lemma exists_nat_realize_of_realize_neg_one
    (φ : (Language.empty[[ℕ]]).BoundedFormula Empty 1)
    (hφ :
      let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
      φ.Realize Empty.elim ![(-1 : ℤ)]) :
    ∃ m : ℕ,
      let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
      φ.Realize Empty.elim ![(m : ℤ)] := by
  dsimp only at hφ ⊢
  let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  have _ : (Language.empty.lhomWithConstants ℕ).IsExpansionOn ℤ := inferInstance
  let φ₀ : Language.empty.BoundedFormula (ℕ ⊕ Empty) 1 :=
    BoundedFormula.constantsVarsEquiv φ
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
    fun xs ↦ (BoundedFormula.realize_constantsVarsEquiv (M := ℤ) (φ := φ)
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
  have hrestr1 := BoundedFormula.realize_restrictFreeVar' (φ := φ₀) Set.Subset.rfl
    (v := e.toElementaryEmbedding ∘ Sum.elim (fun k : ℕ ↦ (k : ℤ)) Empty.elim)
    (xs := e.toElementaryEmbedding ∘ ![-1])
  have hrestr2 := BoundedFormula.realize_restrictFreeVar' (φ := φ₀) Set.Subset.rfl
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

/-- Negative witness: on $(\mathbb{Z}, 0, 1, 2, \dots)$ in `Language.empty[[ℕ]]`, the complete
$1$-type of `![(-1 : ℤ)]` is not isolated. -/
theorem not_isIsolatedType_empty_withConstants_nat_int_neg_one :
    let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
    ¬ IsIsolatedType ((Language.empty[[ℕ]].completeTheory ℤ).typeOf ![(-1 : ℤ)]) := by
  dsimp only
  let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  let L₀ : Language.{0, 0} := Language.empty[[ℕ]]
  let T : L₀.Theory := L₀.completeTheory ℤ
  intro hiso
  obtain ⟨θ, _, htypes⟩ := exists_isIsolatingFormula_typesWith_of_isIsolatedType hiso
  have hθ_neg1 : θ.Realize Empty.elim ![(-1 : ℤ)] :=
    (mem_typeOf_boundedToFinSentence θ ![(-1 : ℤ)]).mp
      ((Theory.CompleteType.mem_typesWith_iff _ _).mp (htypes.symm ▸ mem_singleton _))
  obtain ⟨m, hθ_m⟩ := exists_nat_realize_of_realize_neg_one θ hθ_neg1
  have htype_eq : T.typeOf ![(m : ℤ)] = T.typeOf ![(-1 : ℤ)] :=
    mem_singleton_iff.mp (htypes ▸ (Theory.CompleteType.mem_typesWith_iff _ _).mpr
      ((mem_typeOf_boundedToFinSentence θ ![(m : ℤ)]).mpr hθ_m))
  let eqCm : L₀.Formula (Fin 1) :=
    (Term.var (Sum.inl 0)).bdEqual (Constants.term (Sum.inr m))
  have hcm := (Theory.CompleteType.formula_mem_typeOf
    (T := T) (v := ![(m : ℤ)]) (φ := eqCm)).mpr rfl
  rw [htype_eq, Theory.CompleteType.formula_mem_typeOf] at hcm
  have hneg1_eq : (-1 : ℤ) = (m : ℤ) := hcm
  omega

/-- Negative witness: $(\mathbb{Z}, 0, 1, 2, \dots)$ in `Language.empty[[ℕ]]` is not atomic. -/
theorem not_isAtomicModel_empty_withConstants_nat_int :
    let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
    ¬ IsAtomicModel (Language.empty[[ℕ]]) ℤ := by
  dsimp only
  let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  have hT := completeTheory.isComplete (Language.empty[[ℕ]]) ℤ
  rw [isAtomicModel_iff_typeOf_isIsolated hT]
  exact fun h ↦ not_isIsolatedType_empty_withConstants_nat_int_neg_one (h 1 ![-1])

end Witnesses

end PaperLib.ModelTheory.TypesNIPSimple
