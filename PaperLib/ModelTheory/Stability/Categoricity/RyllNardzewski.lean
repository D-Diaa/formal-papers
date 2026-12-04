module

public import PaperLib.ModelTheory.Stability.Categoricity.Basic
public import PaperLib.ModelTheory.TypeSpace.PrimeModel
public import PaperLib.ModelTheory.Saturation.Basic

import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.ModelExistence.OmittingTypes

/-!
# Ryll–Nardzewski's Theorem and Oligomorphic Automorphism Groups

This module formalizes Ryll–Nardzewski's characterization (independently due to Engeler and
Svenonius) of $\aleph_0$-categorical complete first-order theories over countable languages,
together with language-cardinally-unrestricted Stone-space, Lindenbaum–Tarski, atomicity,
$\aleph_0$-saturation, homogeneity, and automorphism-orbit bridges:

1. **Tuple Automorphism Orbits and Formula Equivalence Modulo $T$**:
   `PaperLib.FirstOrder.Language.tupleAutOrbitSetoid` defines the $\mathrm{Aut}_L(M)$-orbit
   equivalence relation on $I$-tuples $I \to M$, functorial under `FirstOrder.Language.Equiv`,
   preserving `ElementarilyEquivalentOnTuples` and `Theory.typeOf`.
   `PaperLib.FirstOrder.Language.Theory.formulaEquivSetoid` defines $T$-equivalence on finitary
   bounded $n$-formulas $L.\mathrm{BoundedFormula}\ \mathrm{Empty}\ n$.
2. **Stone Isolation, Lindenbaum–Tarski Quotients, and Orbit Finiteness**:
   Over arbitrary languages (without any cardinality restriction on $L$), finiteness of the Stone
   space `T.CompleteType α` is equivalent to universal Stone-space isolation
   (`PaperLib.FirstOrder.Language.Theory.CompleteType.finite_iff_forall_isIsolated`), finiteness
   of the Lindenbaum–Tarski quotient `Quotient (formulaEquivSetoid T n)` is equivalent to
   finiteness of `T.CompleteType (Fin n)`
   (`PaperLib.FirstOrder.Language.Theory.finite_formulaEquivSetoid_iff`), and over a complete
   theory $T$ finiteness of `Quotient (tupleAutOrbitSetoid L M (Fin n))` on any nonempty model
   $M \models T$ implies finiteness of `T.CompleteType (Fin n)`
   (`Theory.IsComplete.finite_completeType_of_finite_tupleAutOrbitSetoid` under
   `PaperLib.FirstOrder.Language`).
3. **Consequences of Finite Stone Spaces and Ryll–Nardzewski's Theorem**:
   Over arbitrary languages, if `T` is complete and `T.CompleteType (Fin n)` is finite for all `n`,
   every nonempty model `M ⊨ T` is atomic, every model `M ⊨ T` is $\aleph_0$-saturated, `T` is
   $\aleph_0$-categorical in every universe, and every countable model `M ⊨ T` is strongly
   elementarily $\aleph_0$-homogeneous, with `Quotient (tupleAutOrbitSetoid L M (Fin n)) ≃
   T.CompleteType (Fin n)` finite whenever `M` is countable and nonempty. Over countable languages,
   establishes the full eight-way equivalence (uniformly covering both finite and infinite models of
   complete theories), specialized to countable nonempty structures in
   `categorical_aleph0_completeTheory_iff_forall_finite_tupleAutOrbitSetoid` (under
   `PaperLib.FirstOrder.Language`) and witnessed on $(\mathbb{Q}, \le)$, finite nonempty
   structures, and $(\mathbb{Z}, \le)$.

## Main declarations

- `PaperLib.FirstOrder.Language.tupleAutOrbitSetoid`,
  `PaperLib.FirstOrder.Language.Equiv.tupleAutOrbitEquiv`,
  `PaperLib.FirstOrder.Language.Theory.formulaEquivSetoid`.
- `PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_of_finite`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.finite_of_forall_isIsolated`,
  `PaperLib.FirstOrder.Language.Theory.CompleteType.finite_iff_forall_isIsolated`,
  `PaperLib.FirstOrder.Language.Theory.formulaEquivToCompleteTypeSet`,
  `PaperLib.FirstOrder.Language.Theory.completeTypeToFormulaEquivSet`,
  `PaperLib.FirstOrder.Language.Theory.finite_formulaEquivSetoid_iff`.
- `PaperLib.FirstOrder.Language.IsAtomicStructure.of_forall_finite_completeType`,
  `PaperLib.FirstOrder.Language.IsLambdaSaturated.aleph0_of_forall_finite_completeType`.
- Under `PaperLib.FirstOrder.Language.Theory.IsComplete`:
  `finite_completeType_of_finite_tupleAutOrbitSetoid`,
  `categorical_aleph0_of_forall_finite_completeType`,
  `isStronglyElementarilyHomogeneous_of_forall_finite_completeType`,
  `tupleAutOrbitEquivCompleteType`,
  `finite_tupleAutOrbitSetoid_of_forall_finite_completeType`,
  `isIsolated_of_categorical_aleph0`,
  `isIsolated_of_forall_isLambdaSaturated_aleph0`,
  `ryllNardzewski_tfae`,
  `categorical_aleph0_iff_forall_finite_completeType`,
  `categorical_aleph0_iff_forall_isIsolated`,
  `categorical_aleph0_iff_forall_finite_formulaEquivSetoid`,
  `categorical_aleph0_iff_forall_isLambdaSaturated_aleph0`.
- Under `PaperLib.FirstOrder.Language`:
  `categorical_aleph0_completeTheory_iff_forall_finite_tupleAutOrbitSetoid`,
  `finite_tupleAutOrbitSetoid_order_rat`,
  `finite_tupleAutOrbitSetoid_of_finite`,
  `categorical_aleph0_completeTheory_of_finite`,
  `infinite_tupleAutOrbitSetoid_order_int_two`,
  `not_categorical_aleph0_completeTheory_order_int`.

## References

- E. Engeler, *Äquivalenzklassen von $n$-Tupeln*, Zeitschrift für mathematische Logik und
  Grundlagen der Mathematik (1959), `doi:10.1002/malq.19590051411`.
- L. Svenonius, *$\aleph_0$-categoricity in first-order predicate calculus*, Theoria (1959),
  `doi:10.1111/j.1755-2567.1959.tb00294.x`.
- P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series, Cambridge University Press, 1990, `doi:10.1017/cbo9780511549809`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, 2012, `doi:10.1017/cbo9781139015417`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set TopologicalSpace

namespace PaperLib

namespace FirstOrder.Language

/-! ### 1. Tuple Automorphism Orbits and Formula Equivalence Modulo `T` -/

section OrbitsAndFormulaEquiv

universe u v w w' uI

variable {L : Language.{u, v}}

/-- Orbit relation `∃ σ : M ≃[L] M, σ ∘ a = b` on `I → M` is an equivalence relation. -/
theorem tupleAutOrbit_equivalence (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (I : Type uI) : Equivalence (fun a b : I → M ↦ ∃ σ : M ≃[L] M, σ ∘ a = b) where
  refl _ := ⟨Language.Equiv.refl L M, rfl⟩
  symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, funext fun i ↦ by
    simpa using congr_arg σ.symm (congr_fun hσ i).symm⟩
  trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂.comp σ₁, funext fun i ↦
    (congr_arg σ₂ (congr_fun h₁ i)).trans (congr_fun h₂ i)⟩

/-- Equivalence relation on $I$-tuples in an $L$-structure $M$ relating $a, b : I \to M$ when some
first-order $L$-automorphism $\sigma \in \mathrm{Aut}_L(M)$ satisfies $\sigma \circ a = b$. -/
@[expose]
def tupleAutOrbitSetoid (L : Language.{u, v}) (M : Type w) [L.Structure M] (I : Type uI) :
    Setoid (I → M) where
  r a b := ∃ σ : M ≃[L] M, σ ∘ a = b
  iseqv := tupleAutOrbit_equivalence L M I

/-- Definitional unfolding of the relation of `tupleAutOrbitSetoid`. -/
theorem tupleAutOrbitSetoid_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (I : Type uI)
    (a b : I → M) :
    (tupleAutOrbitSetoid L M I).r a b = (∃ σ : M ≃[L] M, σ ∘ a = b) :=
  rfl

/-- Unfolding characterization of `(tupleAutOrbitSetoid L M I).r`. -/
theorem tupleAutOrbitSetoid_rel_iff {M : Type w} [L.Structure M] {I : Type uI} {a b : I → M} :
    (tupleAutOrbitSetoid L M I).r a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b :=
  Iff.rfl

/-- Tuples in the same $\mathrm{Aut}_L(M)$-orbit are elementarily equivalent in $M$. -/
theorem elementarilyEquivalentOnTuples_of_tupleAutOrbitSetoid {M : Type w} [L.Structure M]
    {I : Type uI} {a b : I → M} (hab : (tupleAutOrbitSetoid L M I).r a b) :
    L.ElementarilyEquivalentOnTuples a b := by
  obtain ⟨σ, rfl⟩ := hab
  exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding σ.toElementaryEmbedding a).symm

/-- Tuples in the same $\mathrm{Aut}_L(M)$-orbit have the same complete type over any theory `T`
modeled by a nonempty structure `M`. -/
theorem typeOf_eq_of_tupleAutOrbitSetoid {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {I : Type uI} {a b : I → M} (hab : (tupleAutOrbitSetoid L M I).r a b) :
    T.typeOf a = T.typeOf b := by
  have helem := elementarilyEquivalentOnTuples_of_tupleAutOrbitSetoid hab
  refine SetLike.ext fun σ ↦ ?_
  rw [Language.Theory.CompleteType.mem_typeOf, Language.Theory.CompleteType.mem_typeOf]
  exact elementarilyEquivalentOnTuples_iff.mp helem (Formula.equivSentence.symm σ)

/-- A first-order $L$-isomorphism $e : M \simeq_L N$ induces a canonical bijection between the
$\mathrm{Aut}_L$-orbit quotients of $I$-tuples in $M$ and $N$. -/
@[expose]
def Equiv.tupleAutOrbitEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (I : Type uI) :
    Quotient (tupleAutOrbitSetoid L M I) ≃ Quotient (tupleAutOrbitSetoid L N I) where
  toFun := Quotient.map (fun a ↦ e ∘ a) fun a b ⟨σ, hσ⟩ ↦
    ⟨(e.comp σ).comp e.symm, funext fun i ↦ by
      change e (σ (e.symm (e (a i)))) = e (b i)
      rw [e.symm_apply_apply]
      exact congr_arg e (congr_fun hσ i)⟩
  invFun := Quotient.map (fun b ↦ e.symm ∘ b) fun a b ⟨τ, hτ⟩ ↦
    ⟨(e.symm.comp τ).comp e, funext fun i ↦ by
      change e.symm (τ (e (e.symm (a i)))) = e.symm (b i)
      rw [e.apply_symm_apply]
      exact congr_arg e.symm (congr_fun hτ i)⟩
  left_inv q := Quotient.inductionOn q fun a ↦ Quotient.sound
    ⟨Language.Equiv.refl L M, funext fun i ↦ e.symm_apply_apply (a i)⟩
  right_inv q := Quotient.inductionOn q fun b ↦ Quotient.sound
    ⟨Language.Equiv.refl L N, funext fun i ↦ e.apply_symm_apply (b i)⟩

@[simp, grind =]
theorem Equiv.tupleAutOrbitEquiv_mk {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (I : Type uI) (a : I → M) :
    Equiv.tupleAutOrbitEquiv e I (Quotient.mk (tupleAutOrbitSetoid L M I) a) =
      Quotient.mk (tupleAutOrbitSetoid L N I) (e ∘ a) :=
  rfl

@[simp]
theorem Equiv.tupleAutOrbitEquiv_symm {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (I : Type uI) :
    (Equiv.tupleAutOrbitEquiv e I).symm = Equiv.tupleAutOrbitEquiv e.symm I :=
  rfl

namespace Theory

/-- Semantic equivalence modulo `T` (`T ⊨ᵇ (φ.iff ψ).alls`) on `L.BoundedFormula Empty n` is an
equivalence relation. -/
theorem formulaEquiv_equivalence (T : L.Theory) (n : ℕ) :
    Equivalence (fun φ ψ : L.BoundedFormula Empty n ↦ T ⊨ᵇ (φ.iff ψ).alls) where
  refl φ := Language.Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls]
    intro a
    exact Language.BoundedFormula.realize_iff.mpr Iff.rfl
  symm h := Language.Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls]
    intro a
    have hM := h.realize_sentence M
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls] at hM
    exact Language.BoundedFormula.realize_iff.mpr
      (Language.BoundedFormula.realize_iff.mp (hM a)).symm
  trans h₁ h₂ := Language.Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls]
    intro a
    have hM₁ := h₁.realize_sentence M
    have hM₂ := h₂.realize_sentence M
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls] at hM₁ hM₂
    exact Language.BoundedFormula.realize_iff.mpr
      ((Language.BoundedFormula.realize_iff.mp (hM₁ a)).trans
        (Language.BoundedFormula.realize_iff.mp (hM₂ a)))

/-- Equivalence relation on finitary bounded $n$-formulas `L.BoundedFormula Empty n` modulo a
first-order theory `T`, relating `φ` and `ψ` when `T ⊨ᵇ (φ.iff ψ).alls`. -/
@[expose]
def formulaEquivSetoid (T : L.Theory) (n : ℕ) : Setoid (L.BoundedFormula Empty n) where
  r φ ψ := T ⊨ᵇ (φ.iff ψ).alls
  iseqv := formulaEquiv_equivalence T n

/-- Definitional unfolding of the relation of `Theory.formulaEquivSetoid`. -/
theorem formulaEquivSetoid_def (T : L.Theory) (n : ℕ) (φ ψ : L.BoundedFormula Empty n) :
    (formulaEquivSetoid T n).r φ ψ = (T ⊨ᵇ (φ.iff ψ).alls) :=
  rfl

/-- Unfolding characterization of `(formulaEquivSetoid T n).r`. -/
@[simp]
theorem formulaEquivSetoid_rel_iff {T : L.Theory} {n : ℕ} {φ ψ : L.BoundedFormula Empty n} :
    (formulaEquivSetoid T n).r φ ψ ↔ T ⊨ᵇ (φ.iff ψ).alls :=
  Iff.rfl

end Theory

end OrbitsAndFormulaEquiv

/-! ### 2. Stone Isolation, Lindenbaum–Tarski Quotients, and Orbit Finiteness -/

section StoneAndOrbitBridges

universe u v w w'

variable {L : Language.{u, v}} {T : L.Theory}

namespace Theory.CompleteType

/-- In a finite Stone space `T.CompleteType α`, every complete type `p` is isolated. -/
theorem isIsolated_of_finite {α : Type w} [Finite (T.CompleteType α)] (p : T.CompleteType α) :
    IsIsolated p := by
  rw [isIsolated_iff_isOpen_singleton, ← isClosed_compl_iff]
  exact (Set.toFinite ({p}ᶜ : Set (T.CompleteType α))).isClosed

/-- If every complete type in `T.CompleteType α` is isolated, then `T.CompleteType α` is finite. -/
theorem finite_of_forall_isIsolated {α : Type w}
    (h : ∀ p : T.CompleteType α, IsIsolated p) :
    Finite (T.CompleteType α) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : T.CompleteType α ↦ ({p} : Set (T.CompleteType α)))
    (fun p ↦ isIsolated_iff_isOpen_singleton.mp (h p))
    (fun p _ ↦ mem_iUnion.mpr ⟨p, mem_singleton p⟩)
  refine Finite.of_surjective (fun q : s ↦ q.1) fun q ↦ ?_
  have hq := hs (mem_univ q)
  simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hq
  obtain ⟨p, hps, rfl⟩ := hq
  exact ⟨⟨q, hps⟩, rfl⟩

/-- The Stone space `T.CompleteType α` is finite if and only if every `p : T.CompleteType α` is
isolated. -/
theorem finite_iff_forall_isIsolated {α : Type w} :
    Finite (T.CompleteType α) ↔ ∀ p : T.CompleteType α, IsIsolated p :=
  ⟨fun _ ↦ isIsolated_of_finite, finite_of_forall_isIsolated⟩

end Theory.CompleteType

namespace Theory

/-- Two bounded `n`-formulas `φ` and `ψ` cut out the same basic clopen set in
`T.CompleteType (Fin n)` if and only if they are `T`-equivalent (`T ⊨ᵇ (φ.iff ψ).alls`). -/
theorem typesWith_toFinSentence_eq_iff {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    T.typesWith (BoundedFormula.toFinSentence φ) =
      T.typesWith (BoundedFormula.toFinSentence ψ) ↔ T ⊨ᵇ (φ.iff ψ).alls := by
  constructor
  · intro heq
    by_contra hnot
    rw [Language.Theory.models_sentence_iff, not_forall] at hnot
    obtain ⟨M, hM⟩ := hnot
    have hM' : ∃ a : Fin n → M, (φ.iff ψ).not.Realize Empty.elim a := by
      rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_alls, not_forall] at hM
      obtain ⟨a, ha⟩ := hM
      exact ⟨a, Language.BoundedFormula.realize_not.mpr ha⟩
    obtain ⟨a, ha⟩ := hM'
    have hiff : φ.Realize Empty.elim a ↔ ψ.Realize Empty.elim a := by
      rw [← CompleteType.mem_typeOf_toFinSentence (T := T),
        ← CompleteType.mem_typeOf_toFinSentence (T := T),
        ← Language.Theory.CompleteType.mem_typesWith_iff,
        ← Language.Theory.CompleteType.mem_typesWith_iff, heq]
    exact Language.BoundedFormula.realize_not.mp ha (Language.BoundedFormula.realize_iff.mpr hiff)
  · intro h
    ext p
    obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
    rw [Language.Theory.CompleteType.mem_typesWith_iff,
      Language.Theory.CompleteType.mem_typesWith_iff,
      CompleteType.mem_typeOf_toFinSentence, CompleteType.mem_typeOf_toFinSentence]
    have hM := h.realize_sentence M
    rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Language.BoundedFormula.realize_alls] at hM
    exact Language.BoundedFormula.realize_iff.mp (hM a)

variable (T) in
/-- Clopen-set map sending a $T$-equivalence class $[\varphi]_{\equiv_T}$ in
`Quotient (formulaEquivSetoid T n)` to `{p : T.CompleteType (Fin n) | φ.toFinSentence ∈ p}`. -/
@[expose]
def formulaEquivToCompleteTypeSet (n : ℕ) :
    Quotient (formulaEquivSetoid T n) → Set (T.CompleteType (Fin n)) :=
  Quotient.lift (fun φ ↦ T.typesWith (BoundedFormula.toFinSentence φ))
    fun φ ψ h ↦ (typesWith_toFinSentence_eq_iff (T := T) φ ψ).mpr h

/-- Evaluation of `Theory.formulaEquivToCompleteTypeSet` on a formula representative. -/
@[simp]
theorem formulaEquivToCompleteTypeSet_mk (T : L.Theory) (n : ℕ)
    (φ : L.BoundedFormula Empty n) :
    formulaEquivToCompleteTypeSet T n (Quotient.mk (formulaEquivSetoid T n) φ) =
      T.typesWith (BoundedFormula.toFinSentence φ) :=
  rfl

/-- `Theory.formulaEquivToCompleteTypeSet` injects `Quotient (formulaEquivSetoid T n)` into
`Set (T.CompleteType (Fin n))`. -/
theorem formulaEquivToCompleteTypeSet_injective (T : L.Theory) (n : ℕ) :
    Function.Injective (formulaEquivToCompleteTypeSet T n) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun φ ψ heq ↦ Quotient.sound ?_
  exact (typesWith_toFinSentence_eq_iff (T := T) φ ψ).mp heq

variable (T) in
/-- Formula-class-set map sending a complete $n$-type `p : T.CompleteType (Fin n)` to the set of
$T$-equivalence classes `{[φ]_{≡_T} | φ.toFinSentence ∈ p}`. -/
@[expose]
def completeTypeToFormulaEquivSet (n : ℕ) :
    T.CompleteType (Fin n) → Set (Quotient (formulaEquivSetoid T n)) :=
  fun p ↦ { c | Quotient.lift
    (fun φ ↦ BoundedFormula.toFinSentence φ ∈ p)
    (fun φ ψ h ↦ by
      have heq := (typesWith_toFinSentence_eq_iff (T := T) φ ψ).mpr h
      simpa [Language.Theory.CompleteType.mem_typesWith_iff] using congr_arg (p ∈ ·) heq) c }

/-- Membership of `Quotient.mk (formulaEquivSetoid T n) φ` in
`completeTypeToFormulaEquivSet T n p`. -/
@[simp]
theorem mk_mem_completeTypeToFormulaEquivSet_iff {n : ℕ} (p : T.CompleteType (Fin n))
    (φ : L.BoundedFormula Empty n) :
    Quotient.mk (formulaEquivSetoid T n) φ ∈ completeTypeToFormulaEquivSet T n p ↔
      BoundedFormula.toFinSentence φ ∈ p :=
  Iff.rfl

/-- `Theory.completeTypeToFormulaEquivSet` injects `T.CompleteType (Fin n)` into
`Set (Quotient (formulaEquivSetoid T n))`. -/
theorem completeTypeToFormulaEquivSet_injective (T : L.Theory) (n : ℕ) :
    Function.Injective (completeTypeToFormulaEquivSet T n) := by
  intro p q heq
  refine SetLike.ext fun σ ↦ ?_
  rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff p σ,
    ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff q σ,
    ← mk_mem_completeTypeToFormulaEquivSet_iff, ← mk_mem_completeTypeToFormulaEquivSet_iff, heq]

/-- The Lindenbaum–Tarski quotient `Quotient (formulaEquivSetoid T n)` is finite if and only if the
Stone space `T.CompleteType (Fin n)` is finite (over any language `L`, without cardinality
restrictions). -/
theorem finite_formulaEquivSetoid_iff {n : ℕ} :
    Finite (Quotient (formulaEquivSetoid T n)) ↔ Finite (T.CompleteType (Fin n)) :=
  ⟨fun _ ↦ Finite.of_injective _ (completeTypeToFormulaEquivSet_injective T n),
    fun _ ↦ Finite.of_injective _ (formulaEquivToCompleteTypeSet_injective T n)⟩

/-- Over a complete theory `T`, if a nonempty model `M ⊨ T` has finitely many
`Aut_L(M)`-orbits on `Fin n → M`, then every complete `n`-type in `T.CompleteType (Fin n)` is
realized in `M`. -/
theorem IsComplete.typeOf_surjective_of_finite_tupleAutOrbitSetoid (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ}
    (hfin : Finite (Quotient (tupleAutOrbitSetoid L M (Fin n)))) :
    Function.Surjective (fun a : Fin n → M ↦ T.typeOf a) := by
  let desc : Quotient (tupleAutOrbitSetoid L M (Fin n)) → T.CompleteType (Fin n) :=
    Quotient.lift (fun a ↦ T.typeOf a) fun a b hab ↦ typeOf_eq_of_tupleAutOrbitSetoid hab
  have hrange_eq : range (fun a : Fin n → M ↦ T.typeOf a) = range desc := by
    ext p
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨Quotient.mk _ a, ha⟩,
      fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun a ha ↦ ⟨a, ha⟩) hq⟩
  have hfin_range : (range (fun a : Fin n → M ↦ T.typeOf a)).Finite := by
    rw [hrange_eq]
    exact Set.finite_range desc
  have hdense : Dense (range (fun a : Fin n → M ↦ T.typeOf a)) := by
    rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
    rintro U ⟨σ, rfl⟩ hUne
    let φ : L.BoundedFormula Empty n := Sentence.toBoundedFormulaFin σ
    have hUeq := typesWith_toBoundedFormulaFin_toFinSentence (T := T) σ
    have hsat : (insert φ.exs T).IsSatisfiable :=
      (typesWith_toFinSentence_nonempty_iff (T := T) φ).mp (hUeq.symm ▸ hUne)
    have hMφ : M ⊨ φ.exs := by
      rcases hT.2 φ.exs with h1 | h2
      · exact h1.realize_sentence M
      · exfalso
        obtain ⟨P⟩ := hsat
        have hP := Language.Theory.model_insert_iff.mp P.is_model
        have : P ⊨ T := hP.2
        exact (Language.Sentence.realize_not P).mp (h2.realize_sentence P) hP.1
    obtain ⟨a, ha⟩ : ∃ a : Fin n → M, φ.Realize Empty.elim a := by
      rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_exs] at hMφ
    refine ⟨T.typeOf a, ?_, ⟨a, rfl⟩⟩
    rw [← hUeq, Language.Theory.CompleteType.mem_typesWith_iff,
      CompleteType.mem_typeOf_toFinSentence]
    exact ha
  have huniv : range (fun a : Fin n → M ↦ T.typeOf a) = Set.univ :=
    hfin_range.isClosed.closure_eq.symm.trans hdense.closure_eq
  exact range_eq_univ.mp huniv

/-- Over a complete theory `T` (over any language `L`, of arbitrary cardinality), if a nonempty
model `M ⊨ T` has finitely many `Aut_L(M)`-orbits on `Fin n → M`, then `T.CompleteType (Fin n)` is
finite. -/
theorem IsComplete.finite_completeType_of_finite_tupleAutOrbitSetoid (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ}
    (hfin : Finite (Quotient (tupleAutOrbitSetoid L M (Fin n)))) :
    Finite (T.CompleteType (Fin n)) := by
  let desc : Quotient (tupleAutOrbitSetoid L M (Fin n)) → T.CompleteType (Fin n) :=
    Quotient.lift (fun a ↦ T.typeOf a) fun a b hab ↦ typeOf_eq_of_tupleAutOrbitSetoid hab
  refine Finite.of_surjective desc fun p ↦ ?_
  obtain ⟨a, rfl⟩ := IsComplete.typeOf_surjective_of_finite_tupleAutOrbitSetoid hT hfin p
  exact ⟨Quotient.mk _ a, rfl⟩

end Theory

/-! ### 3. Consequences of Finite Stone Spaces (Arbitrary Language) -/

/-- Over a complete theory `T` whose finitary Stone spaces `T.CompleteType (Fin n)` are all finite,
every nonempty model `M ⊨ T` is atomic (`PaperLib.FirstOrder.Language.IsAtomicStructure L M`). -/
theorem IsAtomicStructure.of_forall_finite_completeType (hT : T.IsComplete)
    (hfin : ∀ n : ℕ, Finite (T.CompleteType (Fin n)))
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicStructure L M := by
  rw [isAtomicStructure_iff_typeOf_isIsolated hT]
  intro n a
  have := hfin n
  exact Theory.CompleteType.isIsolated_of_finite (T.typeOf a)

/-- Characterization of tuple elementary equivalence on `Fin n`-tuples via finitary bounded
formulas `L.BoundedFormula Empty n`. -/
theorem elementarilyEquivalentOnTuples_fin_iff
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.ElementarilyEquivalentOnTuples a b ↔
      ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b := by
  rw [elementarilyEquivalentOnTuples_iff]
  constructor
  · intro hab φ
    have h := hab (φ.toFormula.relabel (Sum.elim Empty.elim id))
    rw [Formula.realize_relabel, Formula.realize_relabel,
      Language.BoundedFormula.realize_toFormula, Language.BoundedFormula.realize_toFormula] at h
    have hM1 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have hM2 : (a ∘ Sum.elim Empty.elim id) ∘ Sum.inr = a := by ext i; rfl
    have hN1 : (b ∘ Sum.elim Empty.elim id) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have hN2 : (b ∘ Sum.elim Empty.elim id) ∘ Sum.inr = b := by ext i; rfl
    rwa [hM1, hM2, hN1, hN2] at h
  · intro hab φ
    have h := hab (Language.BoundedFormula.relabel Sum.inr φ)
    rwa [Formula.realize_relabel_sumInr, Formula.realize_relabel_sumInr] at h

/-- Over a complete theory `T` whose finitary Stone spaces `T.CompleteType (Fin n)` are all finite,
every model `M ⊨ T` is $\aleph_0$-saturated (`L.IsLambdaSaturated M ℵ₀`). -/
theorem IsLambdaSaturated.aleph0_of_forall_finite_completeType (hT : T.IsComplete)
    (hfin : ∀ n : ℕ, Finite (T.CompleteType (Fin n)))
    {M : Type w} [L.Structure M] [M ⊨ T] :
    L.IsLambdaSaturated M ℵ₀ := by
  rw [isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples]
  intro N _ I hI a b hab d
  have : Nonempty N := ⟨d⟩
  have hI_fin : Finite I := _root_.Cardinal.lt_aleph0_iff_finite.mp hI
  cases nonempty_fintype I
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let a' : Fin m → M := a ∘ e
  let b' : Fin m → N := b ∘ e
  have hab' : ∀ φ : L.BoundedFormula Empty m,
      φ.Realize Empty.elim a' ↔ φ.Realize Empty.elim b' := by
    refine elementarilyEquivalentOnTuples_fin_iff.mp
      (elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_)
    have h := elementarilyEquivalentOnTuples_iff.mp hab (φ.relabel ⇑e)
    rwa [Formula.realize_relabel, Formula.realize_relabel] at h
  have hMN : M ≅[L] N := elementarilyEquivalent_iff.mpr fun σ ↦ by
    have h := elementarilyEquivalentOnTuples_iff.mp hab (σ.relabel Empty.elim)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h
    simpa [Language.Sentence.Realize, Subsingleton.elim (a ∘ Empty.elim) default,
      Subsingleton.elim (b ∘ Empty.elim) default] using h
  have hNT : N ⊨ T := hMN.theory_model
  have hN_atom : IsAtomicStructure L N :=
    IsAtomicStructure.of_forall_finite_completeType hT hfin
  obtain ⟨c, hc⟩ := hN_atom.exists_snoc_realize_iff hMN.symm (fun φ ↦ (hab' φ).symm) d
  have hc_elem : L.ElementarilyEquivalentOnTuples (Fin.snoc a' c) (Fin.snoc b' d) :=
    elementarilyEquivalentOnTuples_fin_iff.mpr fun φ ↦ (hc φ).symm
  refine ⟨c, elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
  let g : I ⊕ Unit → Fin (m + 1) := Sum.elim (fun i ↦ (e.symm i).castSucc) (fun _ ↦ Fin.last m)
  have hgM : Fin.snoc a' c ∘ g = Sum.elim a (fun _ : Unit ↦ c) := by
    ext (i | _)
    · simp [g, a']
    · simp [g]
  have hgN : Fin.snoc b' d ∘ g = Sum.elim b (fun _ : Unit ↦ d) := by
    ext (i | _)
    · simp [g, b']
    · simp [g]
  have h := elementarilyEquivalentOnTuples_iff.mp hc_elem (φ.relabel g)
  rwa [Formula.realize_relabel, Formula.realize_relabel, hgM, hgN] at h

namespace Theory.IsComplete

/-- Over any language `L` (without cardinality restrictions), if `T` is complete and
`T.CompleteType (Fin n)` is finite for every `n : ℕ`, then `T` is $\aleph_0$-categorical in any
universe `w`. -/
theorem categorical_aleph0_of_forall_finite_completeType (hT : T.IsComplete)
    (hfin : ∀ n : ℕ, Finite (T.CompleteType (Fin n))) :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical T := by
  rw [PaperLib.Cardinal.categorical_iff]
  intro M N _ _ _ _ _ _ hM hN
  have : Countable M := _root_.Cardinal.mk_le_aleph0_iff.mp hM.le
  have : Countable N := _root_.Cardinal.mk_le_aleph0_iff.mp hN.le
  exact (IsAtomicStructure.of_forall_finite_completeType hT hfin).nonempty_equiv
    (IsAtomicStructure.of_forall_finite_completeType hT hfin)
    (hT.models_elementarily_equivalent M N)

/-- Over any language `L`, if `T` is complete and `T.CompleteType (Fin n)` is finite for every
`n : ℕ`, then every countable model `M ⊨ T` is strongly elementarily $\aleph_0$-homogeneous. -/
theorem isStronglyElementarilyHomogeneous_of_forall_finite_completeType (hT : T.IsComplete)
    (hfin : ∀ n : ℕ, Finite (T.CompleteType (Fin n)))
    {M : Type w} [L.Structure M] [Countable M] [M ⊨ T] :
    L.IsStronglyElementarilyHomogeneous M ℵ₀ :=
  (IsLambdaSaturated.aleph0_of_forall_finite_completeType hT hfin)
    |>.isStronglyElementarilyHomogeneous_aleph0

/-- Over any language `L`, if `T` is complete and `T.CompleteType (Fin n)` is finite for every
`n : ℕ`, then on any countable nonempty model `M ⊨ T`, `T.typeOf` induces a canonical bijection
between `Quotient (tupleAutOrbitSetoid L M (Fin n))` and `T.CompleteType (Fin n)`. -/
@[expose]
noncomputable def tupleAutOrbitEquivCompleteType (hT : T.IsComplete)
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T] (n : ℕ) :
    Quotient (tupleAutOrbitSetoid L M (Fin n)) ≃ T.CompleteType (Fin n) := by
  refine _root_.Equiv.ofBijective
    (Quotient.lift (fun a : Fin n → M ↦ T.typeOf a)
      fun a b hab ↦ typeOf_eq_of_tupleAutOrbitSetoid hab) ⟨?_, ?_⟩
  · intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun a b heq ↦ Quotient.sound ?_
    have htp : T.typeOf a = T.typeOf b := heq
    have hab_elem : L.ElementarilyEquivalentOnTuples a b := by
      refine elementarilyEquivalentOnTuples_fin_iff.mpr fun φ ↦ ?_
      rw [← CompleteType.mem_typeOf_toFinSentence (T := T), htp,
        CompleteType.mem_typeOf_toFinSentence]
    let e : ULift.{w} (Fin n) ≃ Fin n := _root_.Equiv.ulift
    have hab_lift : L.ElementarilyEquivalentOnTuples (a ∘ e) (b ∘ e) :=
      elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ by
        have h := elementarilyEquivalentOnTuples_iff.mp hab_elem (φ.relabel ⇑e)
        rwa [Formula.realize_relabel, Formula.realize_relabel] at h
    have hhom := isStronglyElementarilyHomogeneous_of_forall_finite_completeType hT hfin (M := M)
    obtain ⟨σ, hσ⟩ := isStronglyElementarilyHomogeneous_iff.mp hhom
      (_root_.Cardinal.lt_aleph0_of_finite (ULift.{w} (Fin n))) (a ∘ e) (b ∘ e) hab_lift
    exact ⟨σ, funext fun i ↦ congr_fun hσ (e.symm i)⟩
  · intro p
    have := hfin n
    obtain ⟨a, rfl⟩ := (CompleteType.isIsolated_of_finite p).exists_typeOf_eq hT (N := M)
    exact ⟨Quotient.mk _ a, rfl⟩

/-- Evaluation of `tupleAutOrbitEquivCompleteType` on an orbit representative. -/
@[simp]
theorem tupleAutOrbitEquivCompleteType_mk (hT : T.IsComplete)
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T] (n : ℕ) (a : Fin n → M) :
    tupleAutOrbitEquivCompleteType hT hfin M n (Quotient.mk (tupleAutOrbitSetoid L M (Fin n)) a) =
      T.typeOf a :=
  rfl

/-- Any representative of `(tupleAutOrbitEquivCompleteType hT hfin M n).symm p` realizes `p`. -/
@[simp]
theorem typeOf_out_tupleAutOrbitEquivCompleteType_symm (hT : T.IsComplete)
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T] (n : ℕ)
    (p : T.CompleteType (Fin n)) :
    T.typeOf (Quotient.out ((tupleAutOrbitEquivCompleteType hT hfin M n).symm p)) = p := by
  rw [← tupleAutOrbitEquivCompleteType_mk hT hfin M n, Quotient.out_eq,
    _root_.Equiv.apply_symm_apply]

/-- Over any language `L`, if `T` is complete and `T.CompleteType (Fin k)` is finite for every
`k : ℕ`, then every countable nonempty model `M ⊨ T` has finitely many `Aut_L(M)`-orbits on
`Fin n → M`. -/
theorem finite_tupleAutOrbitSetoid_of_forall_finite_completeType (hT : T.IsComplete)
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T] (n : ℕ) :
    Finite (Quotient (tupleAutOrbitSetoid L M (Fin n))) :=
  have := hfin n
  Finite.of_equiv (T.CompleteType (Fin n)) (tupleAutOrbitEquivCompleteType hT hfin M n).symm

end Theory.IsComplete

end StoneAndOrbitBridges

/-! ### 4. Ryll–Nardzewski's Theorem over Countable Languages -/

section RyllNardzewski

universe u v w w'

variable {L : Language.{u, v}} [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]

namespace Theory

private lemma exists_countable_model_realizing_type {T : L.Theory} (_hT : T.IsComplete) {n : ℕ}
    (p : T.CompleteType (Fin n)) :
    ∃ (M : Type w) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : Fin n → M), T.typeOf b = p := by
  obtain ⟨P, a, rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨p₀⟩ : Nonempty P := inferInstance
  let X : Set P := insert p₀ (range a)
  have hX : X.Countable := (countable_range a).insert p₀
  obtain ⟨S, hXS, hSelem, hScnt⟩ := exists_countable_aElementary_substructure
    (Fragment.firstOrder L) Fragment.firstOrder_countable hX
  let embS : S ↪ₑ[L] P := hSelem.toElementaryEmbedding le_rfl
  have : Nonempty S := ⟨⟨p₀, hXS (mem_insert p₀ _)⟩⟩
  have hST : S ⊨ T := (embS.theory_model_iff T).mpr P.is_model
  let bS : Fin n → S := fun i ↦ ⟨a i, hXS (mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hbS : T.typeOf bS = T.typeOf a := by
    refine SetLike.ext fun σ ↦ ?_
    rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf bS) σ,
      ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf a) σ,
      CompleteType.mem_typeOf_toFinSentence, CompleteType.mem_typeOf_toFinSentence]
    have heq : embS ∘ bS = a := by ext i; simp [embS, bS]
    have h0 : embS ∘ (Empty.elim : Empty → S) = Empty.elim := Subsingleton.elim _ _
    have hmap := embS.map_boundedFormula (Sentence.toBoundedFormulaFin σ) Empty.elim bS
    rw [h0, heq] at hmap
    exact hmap.symm
  let e0 : S ≃ Shrink.{0} S := equivShrink.{0} S
  let e : S ≃ ULift.{w} (Shrink.{0} S) := e0.trans _root_.Equiv.ulift.symm
  let : L.Structure (ULift.{w} (Shrink.{0} S)) := e.inducedStructure
  let iso : S ≃[L] ULift.{w} (Shrink.{0} S) := e.inducedStructureEquiv
  have hMcnt : Countable (ULift.{w} (Shrink.{0} S)) := e.symm.injective.countable
  have hMne : Nonempty (ULift.{w} (Shrink.{0} S)) := e.symm.surjective.nonempty
  have hMT : ULift.{w} (Shrink.{0} S) ⊨ T :=
    (iso.toElementaryEmbedding.theory_model_iff T).mp hST
  refine ⟨ULift.{w} (Shrink.{0} S), inferInstance, hMcnt, hMne, hMT, iso ∘ bS, ?_⟩
  refine (SetLike.ext fun σ ↦ ?_).trans hbS
  rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf (iso ∘ bS)) σ,
    ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf bS) σ,
    CompleteType.mem_typeOf_toFinSentence, CompleteType.mem_typeOf_toFinSentence]
  have h0 : iso.toElementaryEmbedding ∘ (Empty.elim : Empty → S) = Empty.elim :=
    Subsingleton.elim _ _
  have hmap :=
    iso.toElementaryEmbedding.map_boundedFormula (Sentence.toBoundedFormulaFin σ) Empty.elim bS
  rwa [h0] at hmap

private lemma exists_countable_model_omitting_nonIsolated_completeType
    {T : L.Theory} (hT : T.IsComplete) {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : ¬ CompleteType.IsIsolated p) :
    ∃ (M : Type w) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M) (_ : M ⊨ T),
      ∀ a : Fin n → M, T.typeOf a ≠ p := by
  let q : Set (L.BoundedFormula Empty n) := { ψ | BoundedFormula.toFinSentence ψ ∈ p }
  have hnp : ¬ ∃ φ : L.BoundedFormula Empty n,
      (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ q, T ⊨ᵇ (φ.imp ψ).alls := by
    rintro ⟨φ, hsat, himp⟩
    refine hp (CompleteType.isIsolated_fin_iff_exists_isAtomFormula.mpr ⟨φ, ⟨hsat, fun ψ ↦ ?_⟩, ?_⟩)
    · rcases p.mem_or_not_mem (BoundedFormula.toFinSentence ψ) with hψ | hψn
      · exact Or.inl (himp ψ hψ)
      · refine Or.inr (himp ψ.not ?_)
        change BoundedFormula.toFinSentence ψ.not ∈ p
        rwa [BoundedFormula.toFinSentence_not]
    · by_contra hφn
      have hnot := himp φ.not (by
        change BoundedFormula.toFinSentence φ.not ∈ p
        rw [BoundedFormula.toFinSentence_not]
        exact (p.not_mem_iff _).mpr hφn)
      obtain ⟨P⟩ := hsat
      have hP := Language.Theory.model_insert_iff.mp P.is_model
      have : P ⊨ T := hP.2
      obtain ⟨a, ha⟩ : ∃ a : Fin n → P, φ.Realize Empty.elim a := by
        have h1 := hP.1
        rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → P) Empty.elim,
          Language.BoundedFormula.realize_exs] at h1
      have hPa := hnot.realize_sentence P
      rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → P) Empty.elim,
        Language.BoundedFormula.realize_alls] at hPa
      exact Language.BoundedFormula.realize_not.mp
        (Language.BoundedFormula.realize_imp.mp (hPa a) ha) ha
  obtain ⟨M, _, hMc, hMne, hMT, hMo⟩ :=
    Language.Theory.exists_countable_model_omitting.{u, v, w} (L := L) hT.1
      (fun _ : Unit ↦ q) (fun _ ↦ hnp)
  refine ⟨M, inferInstance, hMc, hMne, hMT, fun a heq ↦ ?_⟩
  obtain ⟨ψ, hψq, hψa⟩ := hMo () a
  change BoundedFormula.toFinSentence ψ ∈ p at hψq
  rw [← heq, CompleteType.mem_typeOf_toFinSentence] at hψq
  exact hψa hψq

namespace IsComplete

/-- Over a countable language `L`, if a complete theory `T` is $\aleph_0$-categorical (in any
universe `w`), then every complete `n`-type `p : T.CompleteType (Fin n)` is isolated. -/
theorem isIsolated_of_categorical_aleph0 {T : L.Theory} (hT : T.IsComplete)
    (hcat : (ℵ₀ : _root_.Cardinal.{w}).Categorical T) (n : ℕ) (p : T.CompleteType (Fin n)) :
    CompleteType.IsIsolated p := by
  have hcat0 : (ℵ₀ : _root_.Cardinal.{0}).Categorical T := by
    have h1 : (_root_.Cardinal.lift.{0} (ℵ₀ : _root_.Cardinal.{w})).Categorical T :=
      PaperLib.Cardinal.categorical_lift_iff.mpr hcat
    rw [_root_.Cardinal.lift_aleph0] at h1
    have h2 : (_root_.Cardinal.lift.{w} (ℵ₀ : _root_.Cardinal.{0})).Categorical T := by
      rwa [_root_.Cardinal.lift_aleph0]
    exact PaperLib.Cardinal.categorical_lift_iff.mp h2
  by_cases hfin_mod : ∃ (M₀ : Type 0) (_ : L.Structure M₀),
      Nonempty M₀ ∧ Finite M₀ ∧ M₀ ⊨ T
  · obtain ⟨M₀, _, hM₀ne, hM₀fin, hM₀T⟩ := hfin_mod
    have hfin_orb : Finite (Quotient (tupleAutOrbitSetoid L M₀ (Fin n))) :=
      Quotient.finite (tupleAutOrbitSetoid L M₀ (Fin n))
    have := finite_completeType_of_finite_tupleAutOrbitSetoid hT hfin_orb
    exact CompleteType.isIsolated_of_finite p
  · push Not at hfin_mod
    have hinf_all : ∀ (M : Type 0) [L.Structure M] [Nonempty M], M ⊨ T → Infinite M := by
      intro M _ _ hMT
      by_contra hnot_inf
      exact hfin_mod M inferInstance ‹Nonempty M› (not_infinite_iff_finite.mp hnot_inf) hMT
    by_contra hp
    obtain ⟨M₀, _, hM₀c, hM₀ne, hM₀T, homit⟩ :=
      exists_countable_model_omitting_nonIsolated_completeType.{u, v, 0} (L := L) hT hp
    obtain ⟨M₁, _, hM₁c, hM₁ne, hM₁T, b, rfl⟩ :=
      exists_countable_model_realizing_type.{u, v, 0} (L := L) hT p
    have : Infinite M₀ := hinf_all M₀ hM₀T
    have : Infinite M₁ := hinf_all M₁ hM₁T
    have hcard₀ : #M₀ = ℵ₀ := _root_.Cardinal.mk_eq_aleph0 M₀
    have hcard₁ : #M₁ = ℵ₀ := _root_.Cardinal.mk_eq_aleph0 M₁
    obtain ⟨f⟩ := PaperLib.Cardinal.Categorical.nonempty_equiv hcat0 M₁ M₀ hcard₁ hcard₀
    refine homit (f ∘ b) ?_
    refine SetLike.ext fun σ ↦ ?_
    rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf (f ∘ b)) σ,
      ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf b) σ,
      CompleteType.mem_typeOf_toFinSentence, CompleteType.mem_typeOf_toFinSentence]
    have h0 : f.toElementaryEmbedding ∘ (Empty.elim : Empty → M₁) = Empty.elim :=
      Subsingleton.elim _ _
    have hmap :=
      f.toElementaryEmbedding.map_boundedFormula (Sentence.toBoundedFormulaFin σ) Empty.elim b
    rwa [h0] at hmap

/-- Over a countable language `L`, if every countable nonempty model `M : Type w'` of a complete
theory `T` is $\aleph_0$-saturated (`L.IsLambdaSaturated M ℵ₀`), then every complete `n`-type
`p : T.CompleteType (Fin n)` is isolated. -/
theorem isIsolated_of_forall_isLambdaSaturated_aleph0 {T : L.Theory} (hT : T.IsComplete)
    (hsat : ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T],
      L.IsLambdaSaturated M ℵ₀)
    (n : ℕ) (p : T.CompleteType (Fin n)) :
    CompleteType.IsIsolated p := by
  by_contra hp
  obtain ⟨M₀, _, hM₀c, hM₀ne, hM₀T, homit⟩ :=
    exists_countable_model_omitting_nonIsolated_completeType.{u, v, w'} (L := L) hT hp
  obtain ⟨M₁, _, _hM₁c, hM₁ne, hM₁T, b, rfl⟩ :=
    exists_countable_model_realizing_type.{u, v, w'} (L := L) hT p
  have hM₀sat : L.IsLambdaSaturated M₀ ℵ₀ := hsat M₀
  have hM₀M₁ : M₀ ≅[L] M₁ := hT.models_elementarily_equivalent M₀ M₁
  have hex : ∀ (k : ℕ) (s : Fin k → M₁),
      ∃ a : Fin k → M₀, L.ElementarilyEquivalentOnTuples a s := by
    intro k
    induction k with
    | zero =>
      intro s
      refine ⟨Fin.elim0, elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
      have hσ := elementarilyEquivalent_iff.mp hM₀M₁ (φ.relabel Fin.elim0)
      rw [Language.Sentence.Realize, Language.Sentence.Realize, Formula.realize_relabel,
        Formula.realize_relabel] at hσ
      have h0 : (default : Empty → M₀) ∘ Fin.elim0 = Fin.elim0 := Subsingleton.elim _ _
      have h1 : (default : Empty → M₁) ∘ Fin.elim0 = s := Subsingleton.elim _ _
      rwa [h0, h1] at hσ
    | succ k ih =>
      intro s
      obtain ⟨a', hab'⟩ := ih (s ∘ Fin.castSucc)
      let e : ULift.{w'} (Fin k) ≃ Fin k := _root_.Equiv.ulift
      have hab_lift : L.ElementarilyEquivalentOnTuples (a' ∘ e) ((s ∘ Fin.castSucc) ∘ e) :=
        elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ by
          have h := elementarilyEquivalentOnTuples_iff.mp hab' (φ.relabel ⇑e)
          rwa [Formula.realize_relabel, Formula.realize_relabel] at h
      obtain ⟨c, hc⟩ := hM₀sat.exists_elementarilyEquivalentOnTuples_extend
        (κ := Unit) (_root_.Cardinal.lt_aleph0_of_finite (ULift.{w'} (Fin k)))
        (a' ∘ e) ((s ∘ Fin.castSucc) ∘ e) hab_lift (s (Fin.last k))
      refine ⟨Fin.snoc a' c, elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
      let g : Fin (k + 1) → ULift.{w'} (Fin k) ⊕ Unit :=
        Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (e.symm i))
      have hg₀ : Sum.elim (a' ∘ e) (fun _ : Unit ↦ c) ∘ g = Fin.snoc a' c := by
        ext i
        exact Fin.lastCases (by simp [g]) (fun j ↦ by simp [g]) i
      have hg₁ : Sum.elim ((s ∘ Fin.castSucc) ∘ e) (fun _ : Unit ↦ s (Fin.last k)) ∘ g = s := by
        ext i
        exact Fin.lastCases (by simp [g]) (fun j ↦ by simp [g]) i
      have h := elementarilyEquivalentOnTuples_iff.mp hc (φ.relabel g)
      rwa [Formula.realize_relabel, Formula.realize_relabel, hg₀, hg₁] at h
  obtain ⟨a, hab⟩ := hex n b
  refine homit a (SetLike.ext fun σ ↦ ?_)
  rw [← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf a) σ,
    ← CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff (T.typeOf b) σ,
    CompleteType.mem_typeOf_toFinSentence, CompleteType.mem_typeOf_toFinSentence]
  exact elementarilyEquivalentOnTuples_fin_iff.mp hab (Sentence.toBoundedFormulaFin σ)

/-- **Ryll–Nardzewski, Engeler, Svenonius Theorem**: over a countable language `L`, for any
complete theory `T : L.Theory`, the following eight conditions are equivalent (for arbitrary
independent cardinal and model universes `w` and `w'`):
1. `T` is $\aleph_0$-categorical in universe `w` (`(ℵ₀ : Cardinal.{w}).Categorical T`);
2. `T.CompleteType (Fin n)` is finite for every `n : ℕ`;
3. every complete `n`-type `p : T.CompleteType (Fin n)` is isolated for every `n : ℕ`;
4. the Lindenbaum–Tarski quotient `Quotient (formulaEquivSetoid T n)` is finite for every `n : ℕ`;
5. every countable nonempty model `M : Type w'` of `T` is atomic
   (`PaperLib.FirstOrder.Language.IsAtomicStructure L M`);
6. every countable nonempty model `M : Type w'` of `T` is $\aleph_0$-saturated
   (`L.IsLambdaSaturated M ℵ₀`);
7. there exists a countable nonempty model `M : Type w'` of `T` with finitely many `Aut_L(M)`-orbits
   on `Fin n → M` for every `n : ℕ`;
8. every countable nonempty model `M : Type w'` of `T` has finitely many `Aut_L(M)`-orbits on
   `Fin n → M` for every `n : ℕ`. -/
theorem ryllNardzewski_tfae {T : L.Theory} (hT : T.IsComplete) :
    List.TFAE [
      (ℵ₀ : _root_.Cardinal.{w}).Categorical T,
      ∀ n : ℕ, Finite (T.CompleteType (Fin n)),
      ∀ (n : ℕ) (p : T.CompleteType (Fin n)), CompleteType.IsIsolated p,
      ∀ n : ℕ, Finite (Quotient (formulaEquivSetoid T n)),
      ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T], IsAtomicStructure L M,
      ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T], L.IsLambdaSaturated M ℵ₀,
      ∃ (M : Type w') (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
        ∀ n : ℕ, Finite (Quotient (tupleAutOrbitSetoid L M (Fin n))),
      ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T] (n : ℕ),
        Finite (Quotient (tupleAutOrbitSetoid L M (Fin n)))] := by
  tfae_have 1 → 3 := isIsolated_of_categorical_aleph0 hT
  tfae_have 3 → 2 := fun h n ↦ CompleteType.finite_of_forall_isIsolated (h n)
  tfae_have 2 → 1 := categorical_aleph0_of_forall_finite_completeType hT
  tfae_have 2 ↔ 4 := forall_congr' fun _ ↦ (finite_formulaEquivSetoid_iff (T := T)).symm
  tfae_have 2 → 5 := fun hfin M _ _ _ _ ↦ IsAtomicStructure.of_forall_finite_completeType hT hfin
  tfae_have 5 → 3 := fun hatom n p ↦ by
    obtain ⟨M, _, hMc, hMne, hMT, b, rfl⟩ :=
      exists_countable_model_realizing_type.{u, v, w'} (L := L) hT p
    exact (isAtomicStructure_iff_typeOf_isIsolated hT).mp (hatom M) n b
  tfae_have 2 → 6 := fun hfin M _ _ _ _ ↦
    IsLambdaSaturated.aleph0_of_forall_finite_completeType hT hfin
  tfae_have 6 → 3 := isIsolated_of_forall_isLambdaSaturated_aleph0 hT
  tfae_have 2 → 8 := fun hfin M _ _ _ _ n ↦
    finite_tupleAutOrbitSetoid_of_forall_finite_completeType hT hfin M n
  tfae_have 8 → 7 := fun hall ↦ by
    have hp : Nonempty (T.CompleteType (Fin 0)) :=
      Language.Theory.CompleteType.nonempty_iff.mpr hT.1
    obtain ⟨p₀⟩ := hp
    obtain ⟨M, _, hMc, hMne, hMT, -⟩ :=
      exists_countable_model_realizing_type.{u, v, w'} (L := L) hT p₀
    exact ⟨M, inferInstance, hMc, hMne, hMT, hall M⟩
  tfae_have 7 → 2 := fun ⟨M, _, _, hMne, hMT, horb⟩ n ↦
    finite_completeType_of_finite_tupleAutOrbitSetoid hT (horb n)
  tfae_finish

/-- Over a countable language, a complete theory `T` is $\aleph_0$-categorical iff
`T.CompleteType (Fin n)` is finite for every `n : ℕ`. -/
theorem categorical_aleph0_iff_forall_finite_completeType {T : L.Theory} (hT : T.IsComplete) :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical T ↔ ∀ n : ℕ, Finite (T.CompleteType (Fin n)) :=
  ⟨fun hcat n ↦ CompleteType.finite_of_forall_isIsolated
      (isIsolated_of_categorical_aleph0 hT hcat n),
    categorical_aleph0_of_forall_finite_completeType hT⟩

/-- Over a countable language, a complete theory `T` is $\aleph_0$-categorical iff every complete
`n`-type `p : T.CompleteType (Fin n)` is isolated for every `n : ℕ`. -/
theorem categorical_aleph0_iff_forall_isIsolated {T : L.Theory} (hT : T.IsComplete) :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical T ↔
      ∀ (n : ℕ) (p : T.CompleteType (Fin n)), CompleteType.IsIsolated p :=
  ⟨isIsolated_of_categorical_aleph0 hT,
    fun h ↦ categorical_aleph0_of_forall_finite_completeType hT
      fun n ↦ CompleteType.finite_of_forall_isIsolated (h n)⟩

/-- Over a countable language, a complete theory `T` is $\aleph_0$-categorical iff the
Lindenbaum–Tarski quotient `Quotient (formulaEquivSetoid T n)` is finite for every `n : ℕ`. -/
theorem categorical_aleph0_iff_forall_finite_formulaEquivSetoid {T : L.Theory}
    (hT : T.IsComplete) :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical T ↔
      ∀ n : ℕ, Finite (Quotient (formulaEquivSetoid T n)) :=
  (categorical_aleph0_iff_forall_finite_completeType hT).trans
    (forall_congr' fun _ ↦ (finite_formulaEquivSetoid_iff (T := T)).symm)

/-- Over a countable language, a complete theory `T` is $\aleph_0$-categorical in universe `w` iff
every countable nonempty model `M : Type w'` of `T` is $\aleph_0$-saturated. -/
theorem categorical_aleph0_iff_forall_isLambdaSaturated_aleph0 {T : L.Theory}
    (hT : T.IsComplete) :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical T ↔
      ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T],
        L.IsLambdaSaturated M ℵ₀ :=
  ⟨fun hcat _ _ _ _ _ ↦ IsLambdaSaturated.aleph0_of_forall_finite_completeType hT
      ((categorical_aleph0_iff_forall_finite_completeType hT).mp hcat),
    fun hsat ↦ (categorical_aleph0_iff_forall_isIsolated hT).mpr
      (isIsolated_of_forall_isLambdaSaturated_aleph0 hT hsat)⟩

end IsComplete

end Theory

/-- **Structure-Level Ryll–Nardzewski Criterion**: over a countable language `L`, for any countable
nonempty `L`-structure `M`, its complete theory `L.completeTheory M` is $\aleph_0$-categorical (in
any universe `w`) if and only if `M` has finitely many `Aut_L(M)`-orbits on `Fin n → M` for every
`n : ℕ`. -/
theorem categorical_aleph0_completeTheory_iff_forall_finite_tupleAutOrbitSetoid
    (M : Type w') [L.Structure M] [Countable M] [Nonempty M] :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical (L.completeTheory M) ↔
      ∀ n : ℕ, Finite (Quotient (tupleAutOrbitSetoid L M (Fin n))) := by
  have hT : (L.completeTheory M).IsComplete := completeTheory.isComplete L M
  rw [Theory.IsComplete.categorical_aleph0_iff_forall_finite_completeType hT]
  exact ⟨fun hfin ↦ Theory.IsComplete.finite_tupleAutOrbitSetoid_of_forall_finite_completeType
      hT hfin M,
    fun horb n ↦ Theory.IsComplete.finite_completeType_of_finite_tupleAutOrbitSetoid hT (horb n)⟩

end RyllNardzewski

/-! ### 5. Canonical Instantiations and Sharpness Witnesses -/

section Witnesses

universe u v w w'

/-- For any finite `L`-structure `M` (over any language `L`), `M` has finitely many
`Aut_L(M)`-orbits on `Fin n → M` for every `n : ℕ`. -/
theorem finite_tupleAutOrbitSetoid_of_finite {L : Language.{u, v}}
    (M : Type w') [L.Structure M] [Finite M] (n : ℕ) :
    Finite (Quotient (tupleAutOrbitSetoid L M (Fin n))) :=
  Quotient.finite (tupleAutOrbitSetoid L M (Fin n))

/-- Positive finite-model witness: for any finite nonempty `L`-structure `M` (over any language `L`,
of arbitrary cardinality), `L.completeTheory M` is $\aleph_0$-categorical in every universe `w`
(since complete theories of finite nonempty structures have finite Stone spaces and no infinite
models). -/
theorem categorical_aleph0_completeTheory_of_finite {L : Language.{u, v}}
    (M : Type w') [L.Structure M] [Finite M] [Nonempty M] :
    (ℵ₀ : _root_.Cardinal.{w}).Categorical (L.completeTheory M) := by
  have hT : (L.completeTheory M).IsComplete := completeTheory.isComplete L M
  exact Theory.IsComplete.categorical_aleph0_of_forall_finite_completeType hT fun n ↦
    Theory.IsComplete.finite_completeType_of_finite_tupleAutOrbitSetoid hT
      (finite_tupleAutOrbitSetoid_of_finite M n)

attribute [local instance] _root_.FirstOrder.Language.orderStructure

private lemma instOrderedStructureOfLE (α : Type*) [LE α] :
    Language.order.OrderedStructure α :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- Positive countably infinite witness on $(\mathbb{Q}, \le)$: `Language.order.completeTheory ℚ` is
$\aleph_0$-categorical and `ℚ` has finitely many order-automorphism orbits on `Fin n → ℚ` for every
`n : ℕ`. -/
theorem finite_tupleAutOrbitSetoid_order_rat (n : ℕ) :
    Finite (Quotient (tupleAutOrbitSetoid Language.order ℚ (Fin n))) := by
  have : Language.order.OrderedStructure ℚ := instOrderedStructureOfLE ℚ
  have hdlo : ℚ ⊨ Language.order.dlo := inferInstance
  have hcat : (ℵ₀ : _root_.Cardinal.{0}).Categorical (Language.order.completeTheory ℚ) :=
    PaperLib.Cardinal.Categorical.mono Language.aleph0_categorical_dlo.{0}
      (fun φ hφ ↦ (mem_completeTheory.mpr
        (Language.Theory.realize_sentence_of_mem Language.order.dlo hφ)))
  exact (categorical_aleph0_completeTheory_iff_forall_finite_tupleAutOrbitSetoid.{0, 0, 0, 0}
    ℚ).mp hcat n

/-- Negative non-tautology witness on $(\mathbb{Z}, \le)$: the quotient of $2$-tuples
`Fin 2 → ℤ` by `Aut_{Language.order}(ℤ)` is infinite, witnessed by the pairs `![0, (k : ℤ)]` whose
closed intervals `Set.Icc 0 (k : ℤ)` have pairwise distinct finite cardinalities `k + 1`. -/
theorem infinite_tupleAutOrbitSetoid_order_int_two :
    Infinite (Quotient (tupleAutOrbitSetoid Language.order ℤ (Fin 2))) := by
  have : Language.order.OrderedStructure ℤ := instOrderedStructureOfLE ℤ
  let f : ℕ → Quotient (tupleAutOrbitSetoid Language.order ℤ (Fin 2)) :=
    fun k ↦ Quotient.mk _ ![0, (k : ℤ)]
  refine Infinite.of_injective f fun j k hjk ↦ ?_
  obtain ⟨σ, hσ⟩ := Quotient.exact hjk
  have hσ0 : σ 0 = 0 := congr_fun hσ 0
  have hσj : σ (j : ℤ) = (k : ℤ) := congr_fun hσ 1
  let oiso : ℤ ≃o ℤ :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := @fun x y ↦ by
        have hrel := σ.map_rel Language.orderRel.le ![x, y]
        exact hrel }
  have himg : oiso '' Set.Icc (0 : ℤ) (j : ℤ) = Set.Icc (0 : ℤ) (k : ℤ) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx0, hxj⟩, rfl⟩
      exact ⟨hσ0 ▸ oiso.monotone hx0, hσj ▸ oiso.monotone hxj⟩
    · rintro ⟨hz0, hzk⟩
      refine ⟨oiso.symm z, ⟨?_, ?_⟩, oiso.apply_symm_apply z⟩
      · have h0' : oiso.symm 0 = 0 := oiso.symm_apply_eq.mpr hσ0.symm
        exact h0' ▸ oiso.symm.monotone hz0
      · have hj' : oiso.symm (k : ℤ) = (j : ℤ) := oiso.symm_apply_eq.mpr hσj.symm
        exact hj' ▸ oiso.symm.monotone hzk
  have hncard := congr_arg Set.ncard himg
  rw [Set.ncard_image_of_injective _ oiso.injective] at hncard
  have hcard_eq : ∀ m : ℕ, (Set.Icc (0 : ℤ) (m : ℤ)).ncard = m + 1 := fun m ↦ by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [hcard_eq j, hcard_eq k] at hncard
  omega

/-- Negative witness on $(\mathbb{Z}, \le)$: `Language.order.completeTheory ℤ` is not
$\aleph_0$-categorical. -/
theorem not_categorical_aleph0_completeTheory_order_int :
    ¬ (ℵ₀ : _root_.Cardinal.{0}).Categorical (Language.order.completeTheory ℤ) := by
  intro hcat
  have hfin :=
    (categorical_aleph0_completeTheory_iff_forall_finite_tupleAutOrbitSetoid.{0, 0, 0, 0}
      ℤ).mp hcat 2
  exact not_finite_iff_infinite.mpr infinite_tupleAutOrbitSetoid_order_int_two hfin

end Witnesses

end FirstOrder.Language

end PaperLib
