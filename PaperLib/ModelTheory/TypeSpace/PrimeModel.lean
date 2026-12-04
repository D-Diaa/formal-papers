module

public import PaperLib.ModelTheory.TypeSpace.StoneIsolation

import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.ModelExistence.OmittingTypes
import TauCeti.ModelTheory.Semantics

/-!
# Atomic Structures and Vaught's Prime Model Theorems

This module develops atomic first-order structures, prime models, and Vaught's structural
characterization, uniqueness, and existence theorems, building on the Stone-space isolation and
atom-formula infrastructure in `PaperLib.ModelTheory.TypeSpace.StoneIsolation`:

1. **Atomic Structures and Prime Models**:
   `PaperLib.FirstOrder.Language.IsAtomicStructure` defines atomic `L`-structures via isolation
   of every finite tuple over `M`, characterized for nonempty models of a complete theory `T` by
   Stone-space isolation of `T.typeOf a`
   (`PaperLib.FirstOrder.Language.isAtomicStructure_iff_typeOf_isIsolated`) and realization of
   `T`-atom formulas (`PaperLib.FirstOrder.Language.isAtomicStructure_iff_exists_isAtomFormula`).
   `PaperLib.FirstOrder.Language.Theory.IsPrimeModel` formalizes prime models of `T`, with
   universe-polymorphic elementary embeddings into arbitrary nonempty models
   (`PaperLib.FirstOrder.Language.Theory.IsPrimeModel.nonempty_elementaryEmbedding`) and
   isomorphism invariance (`PaperLib.FirstOrder.Language.Equiv.isPrimeModel_iff`).
2. **Vaught's Forth, Uniqueness, Prime–Atomic Equivalence, and Existence Theorems**:
   Over arbitrary languages, countable nonempty atomic structures satisfy the tuple-preserving
   elementary forth theorem
   (`PaperLib.FirstOrder.Language.IsAtomicStructure.exists_elementaryEmbedding_comp_eq`,
   `PaperLib.FirstOrder.Language.IsAtomicStructure.exists_elementaryEmbedding_of_typeOf_eq`),
   embed elementarily into elementarily equivalent structures
   (`PaperLib.FirstOrder.Language.IsAtomicStructure.nonempty_elementaryEmbedding`), give prime
   models of complete theories
   (`PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure`), and are
   unique up to isomorphism (`PaperLib.FirstOrder.Language.IsAtomicStructure.nonempty_equiv`).
   Over countable languages and complete theories, prime models coincide with countable nonempty
   atomic models
   (`PaperLib.FirstOrder.Language.Theory.isPrimeModel_iff_countable_and_isAtomicStructure`), are
   unique up to isomorphism (`PaperLib.FirstOrder.Language.Theory.IsPrimeModel.nonempty_equiv`),
   exist if and only if isolated `n`-types are dense in `T.CompleteType (Fin n)` for all `n`
   (`PaperLib.FirstOrder.Language.Theory.exists_countable_atomic_model_iff_dense`,
   `PaperLib.FirstOrder.Language.Theory.exists_primeModel_iff_dense`), and always exist for small
   complete theories
   (`PaperLib.FirstOrder.Language.Theory.exists_primeModel_of_countable_completeType`).
3. **Nontrivial Positive and Negative Witnesses**:
   Domain-authentic `[Nontrivial]` witnesses for `IsAtomicStructure` (`Fin 2` over
   `Language.empty` vs `ℤ` over `Language.empty[[ℕ]]`) and `Theory.IsPrimeModel` (`Fin 2` vs
   `Set ℕ`).

## Main definitions

- `PaperLib.FirstOrder.Language.IsAtomicStructure`: atomic `L`-structures via single-formula
  isolation of every finite tuple.
- `PaperLib.FirstOrder.Language.Theory.IsPrimeModel`: prime models of an `L`-theory `T`.

## Main results

- `PaperLib.FirstOrder.Language.IsAtomicStructure.of_elementaryEmbedding`,
  `PaperLib.FirstOrder.Language.Equiv.isAtomicStructure_iff`,
  `PaperLib.FirstOrder.Language.isAtomicStructure_iff_exists_isAtomFormula`,
  `PaperLib.FirstOrder.Language.isAtomicStructure_iff_typeOf_isIsolated`,
  `PaperLib.FirstOrder.Language.Theory.IsPrimeModel.nonempty_elementaryEmbedding`,
  `PaperLib.FirstOrder.Language.Equiv.isPrimeModel_iff`.
- `PaperLib.FirstOrder.Language.IsAtomicStructure.exists_snoc_realize_iff`,
  `PaperLib.FirstOrder.Language.IsAtomicStructure.exists_elementaryEmbedding_comp_eq`,
  `PaperLib.FirstOrder.Language.IsAtomicStructure.exists_elementaryEmbedding_of_typeOf_eq`,
  `PaperLib.FirstOrder.Language.IsAtomicStructure.nonempty_elementaryEmbedding`,
  `PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure`,
  `PaperLib.FirstOrder.Language.IsAtomicStructure.nonempty_equiv`,
  `PaperLib.FirstOrder.Language.Theory.isPrimeModel_iff_countable_and_isAtomicStructure`,
  `PaperLib.FirstOrder.Language.Theory.IsPrimeModel.nonempty_equiv`,
  `PaperLib.FirstOrder.Language.Theory.exists_countable_atomic_model_iff_dense`,
  `PaperLib.FirstOrder.Language.Theory.exists_primeModel_iff_dense`,
  `PaperLib.FirstOrder.Language.Theory.exists_primeModel_of_countable_completeType`.
- `PaperLib.FirstOrder.Language.isAtomicStructure_empty_fin_two`,
  `PaperLib.FirstOrder.Language.not_isAtomicStructure_empty_withConstants_nat_int`,
  `PaperLib.FirstOrder.Language.isPrimeModel_empty_fin_two`,
  `PaperLib.FirstOrder.Language.not_isPrimeModel_empty_infiniteTheory_set_nat`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_isAtomicStructure`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_not_isAtomicStructure`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_isPrimeModel`,
  `PaperLib.FirstOrder.Language.exists_nontrivial_not_isPrimeModel`.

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

model theory, atomic structure, prime model, Vaught theorem, type space
-/

public section

open Set FirstOrder FirstOrder.Language TopologicalSpace

universe u v w w'

namespace PaperLib.FirstOrder.Language

/-! ### 1. Atomic Structures and Prime Models -/

section AtomicAndPrimeModels

variable {L : Language.{u, v}}

/-- An `L`-structure `M` is *atomic* if the complete type of every finite tuple `a : Fin n → M` is
isolated over `L.completeTheory M` by a single finitary formula `φ : L.BoundedFormula Empty n`. -/
@[expose]
def IsAtomicStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
    φ.Realize Empty.elim a ∧ ∀ ψ : L.BoundedFormula Empty n,
      ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls

/-- Definitional unfolding of `IsAtomicStructure`. -/
theorem isAtomicStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsAtomicStructure L M = (∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
      φ.Realize Empty.elim a ∧ ∀ ψ : L.BoundedFormula Empty n,
        ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) := rfl

/-- Unfolding characterization of `IsAtomicStructure`. -/
@[grind =]
theorem isAtomicStructure_iff {M : Type w} [L.Structure M] :
    IsAtomicStructure L M ↔ ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
      φ.Realize Empty.elim a ∧ ∀ ψ : L.BoundedFormula Empty n,
        ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls := Iff.rfl

/-- Atomicity descends along elementary embeddings `N ↪ₑ[L] M`. -/
theorem IsAtomicStructure.of_elementaryEmbedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : N ↪ₑ[L] M) (hM : IsAtomicStructure L M) :
    IsAtomicStructure L N := by
  intro n a
  obtain ⟨φ, hφfa, hiso⟩ := hM n (f ∘ a)
  have hφa : φ.Realize Empty.elim a := by
    rwa [← f.map_boundedFormula φ Empty.elim a,
      Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim]
  refine ⟨φ, hφa, fun ψ hψa ↦ (f.map_sentence _).mpr (hiso ψ ?_)⟩
  rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim,
    f.map_boundedFormula ψ Empty.elim a]

/-- Being an atomic structure is invariant under `L`-isomorphism. -/
theorem Equiv.isAtomicStructure_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsAtomicStructure L M ↔ IsAtomicStructure L N :=
  ⟨IsAtomicStructure.of_elementaryEmbedding e.symm.toElementaryEmbedding,
    IsAtomicStructure.of_elementaryEmbedding e.toElementaryEmbedding⟩

/-- Over a complete theory `T`, a nonempty model `M` of `T` is atomic if and only if every finite
tuple `a : Fin n → M` realizes some `T`-atom formula `θ : L.BoundedFormula Empty n`. -/
theorem isAtomicStructure_iff_exists_isAtomFormula {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicStructure L M ↔ ∀ (n : ℕ) (a : Fin n → M),
      ∃ θ : L.BoundedFormula Empty n, Theory.IsAtomFormula T θ ∧ θ.Realize Empty.elim a := by
  rw [isAtomicStructure_iff]
  refine forall₂_congr fun n a ↦ ⟨fun ⟨φ, hφa, hiso⟩ ↦ ?_, fun ⟨θ, hθ, hθa⟩ ↦ ?_⟩
  · have hφ_exs : M ⊨ φ.exs := by
      rw [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_exs]
      exact ⟨a, hφa⟩
    have hsat : (insert φ.exs T).IsSatisfiable := by
      have : M ⊨ insert φ.exs T := Language.Theory.model_insert_iff.mpr ⟨hφ_exs, ‹M ⊨ T›⟩
      exact Language.Theory.Model.isSatisfiable M
    refine ⟨φ, Theory.isAtomFormula_iff.mpr ⟨hsat, fun ψ ↦ ?_⟩, hφa⟩
    by_cases hψa : ψ.Realize Empty.elim a
    · exact Or.inl ((hT.realize_sentence_iff _ M).mp (hiso ψ hψa))
    · exact Or.inr ((hT.realize_sentence_iff _ M).mp
        (hiso ψ.not (Language.BoundedFormula.realize_not.mpr hψa)))
  · obtain ⟨_, hdec⟩ := Theory.isAtomFormula_iff.mp hθ
    refine ⟨θ, hθa, fun ψ hψa ↦ ?_⟩
    rcases hdec ψ with h1 | h2
    · exact h1.realize_sentence M
    · exfalso
      have hall := (Language.Sentence.realize_alls _).mp (h2.realize_sentence M) a
      exact Language.BoundedFormula.realize_not.mp
        (Language.BoundedFormula.realize_imp.mp hall hθa) hψa

/-- Over a complete theory `T`, a nonempty model `M` of `T` is atomic if and only if the complete
type `T.typeOf a` of every finite tuple `a : Fin n → M` is isolated in `T.CompleteType (Fin n)`. -/
theorem isAtomicStructure_iff_typeOf_isIsolated {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicStructure L M ↔
      ∀ (n : ℕ) (a : Fin n → M), Theory.CompleteType.IsIsolated (T.typeOf a) := by
  rw [isAtomicStructure_iff_exists_isAtomFormula hT]
  refine forall₂_congr fun n a ↦ ?_
  rw [Theory.CompleteType.isIsolated_fin_iff_exists_isAtomFormula]
  exact exists_congr fun θ ↦ and_congr_right fun _ ↦
    (Theory.CompleteType.mem_typeOf_toFinSentence θ a).symm

namespace Theory

/-- An `L`-structure `M` is a *prime model* of `T` if `M` is a nonempty model of `T` that embeds
elementarily into every nonempty model `N : Type (max u v)` of `T`. -/
@[expose]
def IsPrimeModel (T : L.Theory) (M : Type w) [L.Structure M] : Prop :=
  Nonempty M ∧ M ⊨ T ∧
    ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)

/-- Definitional unfolding of `Theory.IsPrimeModel`. -/
theorem isPrimeModel_def (T : L.Theory) (M : Type w) [L.Structure M] :
    IsPrimeModel T M = (Nonempty M ∧ M ⊨ T ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) := rfl

/-- Unfolding characterization of `Theory.IsPrimeModel`. -/
@[grind =]
theorem isPrimeModel_iff {T : L.Theory} {M : Type w} [L.Structure M] :
    IsPrimeModel T M ↔ Nonempty M ∧ M ⊨ T ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N) := Iff.rfl

/-- **Universe-Polymorphic Elementary Embedding of Prime Models**: if `M` is a prime model of `T`,
then `M` embeds elementarily into every nonempty model `N : Type w'` of `T` in any universe `w'`. -/
theorem IsPrimeModel.nonempty_elementaryEmbedding {T : L.Theory} {M : Type w} [L.Structure M]
    (hM : IsPrimeModel T M) (N : Type w') [L.Structure N] [Nonempty N] (hN : N ⊨ T) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨S, _⟩ := L.exists_small_elementarySubstructure N
  have : Nonempty S := S.subtype.elementarilyEquivalent.symm.nonempty
  let e : S ≃ Shrink.{max u v} S := equivShrink.{max u v} S
  let : L.Structure (Shrink.{max u v} S) := e.inducedStructure
  have : Nonempty (Shrink.{max u v} S) := e.symm.surjective.nonempty
  have hST : S ⊨ T := (S.subtype.theory_model_iff T).mpr hN
  have hShrinkT : Shrink.{max u v} S ⊨ T :=
    (e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff T).mp hST
  obtain ⟨f⟩ := hM.2.2 (Shrink.{max u v} S) hShrinkT
  exact ⟨S.subtype.comp (e.inducedStructureEquiv.symm.toElementaryEmbedding.comp f)⟩

end Theory

/-- Being a prime model of `T` is invariant under `L`-isomorphism. -/
theorem Equiv.isPrimeModel_iff {T : L.Theory} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    Theory.IsPrimeModel T M ↔ Theory.IsPrimeModel T N := by
  refine ⟨fun ⟨hneM, hMT, hemb⟩ ↦ ?_, fun ⟨hneN, hNT, hemb⟩ ↦ ?_⟩
  · have : Nonempty M := hneM
    have : Nonempty N := hneM.map e
    refine ⟨‹Nonempty N›, (e.toElementaryEmbedding.theory_model_iff T).mp hMT, fun P _ _ hPT ↦ ?_⟩
    obtain ⟨f⟩ := hemb P hPT
    exact ⟨f.comp e.symm.toElementaryEmbedding⟩
  · have : Nonempty N := hneN
    have : Nonempty M := hneN.map e.symm
    refine ⟨‹Nonempty M›, (e.toElementaryEmbedding.theory_model_iff T).mpr hNT, fun P _ _ hPT ↦ ?_⟩
    obtain ⟨f⟩ := hemb P hPT
    exact ⟨f.comp e.toElementaryEmbedding⟩

end AtomicAndPrimeModels

/-! ### 2. Vaught's Forth, Uniqueness, Prime–Atomic Equivalence, and Existence Theorems -/

section VaughtTheorems

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- **One-Step Atomic Realization Lemma**: if `M` is atomic, `M ≅[L] N`, and finite tuples
`a : Fin n → M` and `b : Fin n → N` realize the same `n`-formulas, then for every `x : M` there
exists `y : N` such that `Fin.snoc a x` and `Fin.snoc b y` realize the same `(n + 1)`-formulas. -/
theorem IsAtomicStructure.exists_snoc_realize_iff
    (hM : IsAtomicStructure L M) (hMN : M ≅[L] N) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    (x : M) :
    ∃ y : N, ∀ ψ : L.BoundedFormula Empty (n + 1),
      ψ.Realize Empty.elim (Fin.snoc a x) ↔ ψ.Realize Empty.elim (Fin.snoc b y) := by
  obtain ⟨φ, hφax, hiso⟩ := hM (n + 1) (Fin.snoc a x)
  obtain ⟨y, hφby⟩ := Language.BoundedFormula.realize_ex.mp
    ((hab φ.ex).mp (Language.BoundedFormula.realize_ex.mpr ⟨x, hφax⟩))
  refine ⟨y, fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩⟩
  · have hallN := (elementarilyEquivalent_iff.mp hMN _).mp (hiso ψ hψ)
    exact Language.BoundedFormula.realize_imp.mp
      ((Language.Sentence.realize_alls _).mp hallN _) hφby
  · by_contra hnot
    have hallN := (elementarilyEquivalent_iff.mp hMN _).mp
      (hiso ψ.not (Language.BoundedFormula.realize_not.mpr hnot))
    exact Language.BoundedFormula.realize_not.mp
      (Language.BoundedFormula.realize_imp.mp
        ((Language.Sentence.realize_alls _).mp hallN _) hφby) hψ

private lemma realize_zero_iff_sentence (hMN : M ≅[L] N) (φ : L.BoundedFormula Empty 0) :
    φ.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔
      φ.Realize (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N) := by
  rw [Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M),
    Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N),
    Subsingleton.elim (Empty.elim : Empty → M) default,
    Subsingleton.elim (Empty.elim : Empty → N) default]
  exact elementarilyEquivalent_iff.mp hMN φ

private noncomputable def forthChain
    (hM : IsAtomicStructure L M) (hMN : M ≅[L] N) {n₀ : ℕ} {a : Fin n₀ → M} {b : Fin n₀ → N}
    (hab : ∀ φ : L.BoundedFormula Empty n₀, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    (enum : ℕ → M) :
    ∀ m : ℕ, { p : (Fin (n₀ + m) → M) × (Fin (n₀ + m) → N) //
      ∀ φ : L.BoundedFormula Empty (n₀ + m),
        φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2 }
  | 0 => ⟨(a, b), hab⟩
  | m + 1 =>
    let prev := forthChain hM hMN hab enum m
    let hex := hM.exists_snoc_realize_iff hMN prev.2 (enum m)
    ⟨(Fin.snoc prev.1.1 (enum m), Fin.snoc prev.1.2 (Classical.choose hex)),
      Classical.choose_spec hex⟩

private lemma forthChain_castLE
    (hM : IsAtomicStructure L M) (hMN : M ≅[L] N) {n₀ : ℕ} {a : Fin n₀ → M} {b : Fin n₀ → N}
    (hab : ∀ φ : L.BoundedFormula Empty n₀, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    (enum : ℕ → M) {k : ℕ} :
    ∀ {m : ℕ} (h : k ≤ m),
      ((forthChain hM hMN hab enum m).1.1 ∘ Fin.castLE (Nat.add_le_add_left h n₀) =
        (forthChain hM hMN hab enum k).1.1) ∧
      ((forthChain hM hMN hab enum m).1.2 ∘ Fin.castLE (Nat.add_le_add_left h n₀) =
        (forthChain hM hMN hab enum k).1.2)
  | 0, h => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; exact ⟨rfl, rfl⟩
  | m + 1, h => by
    rcases Nat.of_le_succ h with hle | rfl
    · obtain ⟨ih1, ih2⟩ := forthChain_castLE hM hMN hab enum hle
      have hcast : ∀ i : Fin (n₀ + k), Fin.castLE (Nat.add_le_add_left h n₀) i =
          (Fin.castLE (Nat.add_le_add_left hle n₀) i).castSucc := fun _ ↦ rfl
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · rw [Function.comp_apply, hcast i]
        simp only [forthChain, Fin.snoc_castSucc]
        exact congr_fun ih1 i
      · rw [Function.comp_apply, hcast i]
        simp only [forthChain, Fin.snoc_castSucc]
        exact congr_fun ih2 i
    · exact ⟨rfl, rfl⟩

/-- **Vaught's Atomic Forth Theorem (Tuple-Preserving Form)**: over any first-order language `L`
(of arbitrary cardinality), if `M` is a countable nonempty atomic `L`-structure, `N` is an
`L`-structure with `M ≅[L] N`, and `a : Fin n → M` and `b : Fin n → N` realize the same bounded
`n`-formulas, then there exists an elementary embedding `f : M ↪ₑ[L] N` with `f ∘ a = b`. -/
theorem IsAtomicStructure.exists_elementaryEmbedding_comp_eq [Countable M] [Nonempty M]
    (hM : IsAtomicStructure L M) (hMN : M ≅[L] N) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) :
    ∃ f : M ↪ₑ[L] N, f ∘ a = b := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat M
  let ch := forthChain hM hMN hab enum
  let seqN : ℕ → N := fun k ↦ (ch (k + 1)).1.2 (Fin.last (n + k))
  have hatM : ∀ {m k : ℕ} (hk : k < m), (ch m).1.1 ⟨n + k, by omega⟩ = enum k :=
    fun {m k} hk ↦ by
      have hle : k + 1 ≤ m := hk
      have hi : (⟨n + k, by omega⟩ : Fin (n + m)) =
          Fin.castLE (Nat.add_le_add_left hle n) (Fin.last (n + k)) := by ext; rfl
      refine (congr_arg (ch m).1.1 hi).trans ?_
      exact (congr_fun (forthChain_castLE hM hMN hab enum hle).1 (Fin.last (n + k))).trans
        (by simp [forthChain])
  have hatN : ∀ {m k : ℕ} (hk : k < m), (ch m).1.2 ⟨n + k, by omega⟩ = seqN k :=
    fun {m k} hk ↦ by
      have hle : k + 1 ≤ m := hk
      have hi : (⟨n + k, by omega⟩ : Fin (n + m)) =
          Fin.castLE (Nat.add_le_add_left hle n) (Fin.last (n + k)) := by ext; rfl
      exact (congr_arg (ch m).1.2 hi).trans
        (congr_fun (forthChain_castLE hM hMN hab enum hle).2 (Fin.last (n + k)))
  let toFun : M → N := fun x ↦ seqN (Classical.choose (henum x))
  have hmap : ∀ (r : ℕ) (φ : L.Formula (Fin r)) (x : Fin r → M),
      φ.Realize (toFun ∘ x) ↔ φ.Realize x := fun r φ x ↦ by
    let g : Fin r → ℕ := fun j ↦ Classical.choose (henum (x j))
    let m : ℕ := (Finset.univ.image g).sup id + 1
    have hgm : ∀ j : Fin r, g j < m := fun j ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ j)))
    let idx : Fin r → Fin (n + m) := fun j ↦ ⟨n + g j, Nat.add_lt_add_left (hgm j) n⟩
    let ψ : L.BoundedFormula Empty ((n + m) + 0) :=
      Language.BoundedFormula.relabel (Sum.inr ∘ idx) φ
    have hMψ : ψ.Realize Empty.elim (ch m).1.1 ↔ φ.Realize x := by
      rw [Language.BoundedFormula.realize_relabel, Formula.Realize]
      have h1 : Sum.elim Empty.elim (ch m).1.1 ∘ (Sum.inr ∘ idx) = x := by
        ext j; simp [idx, hatM (hgm j), g, Classical.choose_spec (henum (x j))]
      have h0 : (ch m).1.1 ∘ (Fin.natAdd (n + m) : Fin 0 → Fin ((n + m) + 0)) = default :=
        Subsingleton.elim _ _
      rw [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, h1, h0]
    have hNψ : ψ.Realize Empty.elim (ch m).1.2 ↔ φ.Realize (toFun ∘ x) := by
      rw [Language.BoundedFormula.realize_relabel, Formula.Realize]
      have h1 : Sum.elim Empty.elim (ch m).1.2 ∘ (Sum.inr ∘ idx) = toFun ∘ x := by
        ext j; simp [idx, hatN (hgm j), toFun, g]
      have h0 : (ch m).1.2 ∘ (Fin.natAdd (n + m) : Fin 0 → Fin ((n + m) + 0)) = default :=
        Subsingleton.elim _ _
      rw [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, h1, h0]
    exact hNψ.symm.trans (((ch m).2 ψ).symm.trans hMψ)
  refine ⟨⟨toFun, hmap⟩, funext fun i ↦ ?_⟩
  let k : ℕ := Classical.choose (henum (a i))
  let m : ℕ := k + 1
  let i₀ : Fin (n + m) := Fin.castLE (Nat.add_le_add_left (Nat.zero_le m) n) i
  let i₁ : Fin (n + m) := ⟨n + k, by omega⟩
  have hi₀M : (ch m).1.1 i₀ = a i :=
    congr_fun (forthChain_castLE hM hMN hab enum (Nat.zero_le m)).1 i
  have hi₀N : (ch m).1.2 i₀ = b i :=
    congr_fun (forthChain_castLE hM hMN hab enum (Nat.zero_le m)).2 i
  have hi₁M : (ch m).1.1 i₁ = a i :=
    (hatM (Nat.lt_succ_self k)).trans (Classical.choose_spec (henum (a i)))
  have hi₁N : (ch m).1.2 i₁ = toFun (a i) := hatN (Nat.lt_succ_self k)
  let eqF : L.BoundedFormula Empty (n + m) :=
    (Term.var (Sum.inr i₁)).bdEqual (Term.var (Sum.inr i₀))
  have hMeq : eqF.Realize Empty.elim (ch m).1.1 := by
    simp only [eqF, Language.BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      hi₁M, hi₀M]
  have hNeq : eqF.Realize Empty.elim (ch m).1.2 := ((ch m).2 eqF).mp hMeq
  simp only [eqF, Language.BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    hi₁N, hi₀N] at hNeq
  exact hNeq

/-- **Vaught's Atomic Forth Theorem (`CompleteType` Form)**: over any first-order language `L` and
theory `T`, if `M` is a countable nonempty atomic model of `T`, `N` is a nonempty model of `T`, and
`a : Fin n → M` and `b : Fin n → N` satisfy `T.typeOf a = T.typeOf b`, then there exists an
elementary embedding `f : M ↪ₑ[L] N` with `f ∘ a = b`. -/
theorem IsAtomicStructure.exists_elementaryEmbedding_of_typeOf_eq
    [Countable M] [Nonempty M] [Nonempty N] {T : L.Theory} [M ⊨ T] [N ⊨ T]
    (hM : IsAtomicStructure L M) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : T.typeOf a = T.typeOf b) :
    ∃ f : M ↪ₑ[L] N, f ∘ a = b := by
  have hMN : M ≅[L] N := elementarilyEquivalent_iff.mpr fun σ ↦ by
    let ψ : L.Formula (Fin n) := Formula.relabel Empty.elim σ
    have hMσ : M ⊨ σ ↔ ψ.Realize a := by
      rw [Formula.realize_relabel, Language.Sentence.Realize,
        Subsingleton.elim (default : Empty → M) (a ∘ Empty.elim)]
    have hNσ : N ⊨ σ ↔ ψ.Realize b := by
      rw [Formula.realize_relabel, Language.Sentence.Realize,
        Subsingleton.elim (default : Empty → N) (b ∘ Empty.elim)]
    rw [hMσ, hNσ, ← Language.Theory.CompleteType.formula_mem_typeOf (T := T), hab,
      Language.Theory.CompleteType.formula_mem_typeOf]
  refine hM.exists_elementaryEmbedding_comp_eq hMN fun φ ↦ ?_
  rw [← Theory.CompleteType.mem_typeOf_toFinSentence (T := T), hab,
    Theory.CompleteType.mem_typeOf_toFinSentence]

/-- **Vaught's Forth Theorem**: over any first-order language `L` (of arbitrary cardinality), every
countable nonempty atomic `L`-structure `M` embeds elementarily into every `L`-structure `N`
elementarily equivalent to `M`. -/
theorem IsAtomicStructure.nonempty_elementaryEmbedding [Countable M] [Nonempty M]
    (hM : IsAtomicStructure L M) (hMN : M ≅[L] N) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨f, _⟩ := hM.exists_elementaryEmbedding_comp_eq hMN (realize_zero_iff_sentence hMN)
  exact ⟨f⟩

/-- Every countable nonempty atomic model of a complete theory `T` (over any language `L`, of
arbitrary cardinality) is a prime model of `T`. -/
theorem Theory.IsComplete.isPrimeModel_of_isAtomicStructure {T : L.Theory} (hT : T.IsComplete)
    [Countable M] [Nonempty M] [M ⊨ T] (hM : IsAtomicStructure L M) :
    Theory.IsPrimeModel T M :=
  ⟨‹Nonempty M›, ‹M ⊨ T›, fun P _ _ hPT ↦
    hM.nonempty_elementaryEmbedding (hT.models_elementarily_equivalent M P)⟩

private noncomputable def bfAtomChain
    (hM : IsAtomicStructure L M) (hN : IsAtomicStructure L N) (hMN : M ≅[L] N)
    (enumM : ℕ → M) (enumN : ℕ → N) :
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

private lemma bfAtomChain_castLE
    (hM : IsAtomicStructure L M) (hN : IsAtomicStructure L N) (hMN : M ≅[L] N)
    (enumM : ℕ → M) (enumN : ℕ → N) {m : ℕ} :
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
        exact congr_fun ih1 i
      · rw [Function.comp_apply, hcast i]; simp only [bfAtomChain, Fin.snoc_castSucc]
        exact congr_fun ih2 i
    · exact ⟨rfl, rfl⟩

private lemma chain_coord_eq_at {P : Type*} (tup : ∀ n : ℕ, Fin (2 * n) → P)
    (hcoh : ∀ {m n : ℕ} (h : m ≤ n), tup n ∘ Fin.castLE (Nat.mul_le_mul_left 2 h) = tup m)
    {n : ℕ} (i : Fin (2 * n)) : tup n i = tup (i.1 + 1) ⟨i.1, by omega⟩ := by
  by_cases hle : i.1 + 1 ≤ n
  · have hi : i = Fin.castLE (Nat.mul_le_mul_left 2 hle) ⟨i.1, by omega⟩ := by ext; rfl
    exact (congr_arg (tup n) hi).trans (congr_fun (hcoh hle) ⟨i.1, by omega⟩)
  · have hle' : n ≤ i.1 + 1 := by omega
    have hi' : Fin.castLE (Nat.mul_le_mul_left 2 hle') i = ⟨i.1, by omega⟩ := by ext; rfl
    exact (congr_fun (hcoh hle') i).symm.trans (congr_arg (tup (i.1 + 1)) hi')

/-- **Vaught's Uniqueness Theorem**: over any first-order language `L` (of arbitrary cardinality),
any two countable nonempty elementarily equivalent atomic `L`-structures `M` and `N` are
isomorphic (`Nonempty (M ≃[L] N)`). -/
theorem IsAtomicStructure.nonempty_equiv [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    (hM : IsAtomicStructure L M) (hN : IsAtomicStructure L N) (hMN : M ≅[L] N) :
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
      simp only [grF, Language.BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        Term.realize_func, hatM, i0, idx]
      have hx : (fun i ↦ seqM (g i)) = x := funext fun i ↦ Classical.choose_spec (hsurjM (x i))
      rw [hx]
      exact Classical.choose_spec (hsurjM (Structure.funMap f x))
    have hN_gr : grF.Realize Empty.elim (ch m).1.2 := ((ch m).2 grF).mp hM_gr
    simp only [grF, Language.BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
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
    simp only [relF, Language.BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr,
      hatM, hatN, idx] at hiff
    have hx : (fun i ↦ seqM (g i)) = x := funext fun i ↦ Classical.choose_spec (hsurjM (x i))
    have htx : (fun i ↦ seqN (g i)) = toFun ∘ x := rfl
    rwa [hx, htx] at hiff

namespace Theory

private lemma false_of_satisfiable_and_models_imp_not {T : L.Theory} {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hsat : (insert φ.exs T).IsSatisfiable)
    (hall : T ⊨ᵇ (φ.imp φ.not).alls) : False := by
  obtain ⟨P⟩ := hsat
  have hP := Language.Theory.model_insert_iff.mp P.is_model
  have : P ⊨ T := hP.2
  obtain ⟨b, hb⟩ : ∃ b : Fin n → P, φ.Realize Empty.elim b := by
    have h1 := hP.1
    rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → P) Empty.elim,
      Language.BoundedFormula.realize_exs] at h1
  have hbn : φ.not.Realize Empty.elim b :=
    Language.BoundedFormula.realize_imp.mp
      ((Language.Sentence.realize_alls _).mp (hall.realize_sentence P) b) hb
  exact Language.BoundedFormula.realize_not.mp hbn hb

/-- **Vaught's Prime–Atomic Equivalence**: over a countable language, `M` is a prime model of a
complete theory `T` iff `M` is nonempty, models `T`, is countable, and is atomic. -/
theorem isPrimeModel_iff_countable_and_isAtomicStructure
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    IsPrimeModel T M ↔ Nonempty M ∧ M ⊨ T ∧ Countable M ∧ IsAtomicStructure L M := by
  constructor
  · intro hM
    have : Nonempty M := hM.1
    have : M ⊨ T := hM.2.1
    have hcnt : Countable M := by
      obtain ⟨m⟩ := hM.1
      obtain ⟨S, _, hSelem, hScnt⟩ := exists_countable_aElementary_substructure
        (Fragment.firstOrder L) Fragment.firstOrder_countable (Set.countable_singleton m)
      have : Nonempty S :=
        (hSelem.toElementaryEmbedding le_rfl).elementarilyEquivalent.symm.nonempty
      let e : S ≃ Shrink.{max u v} S := equivShrink.{max u v} S
      let : L.Structure (Shrink.{max u v} S) := e.inducedStructure
      have : Nonempty (Shrink.{max u v} S) := e.symm.surjective.nonempty
      have hST : S ⊨ T := ((hSelem.toElementaryEmbedding le_rfl).theory_model_iff T).mpr hM.2.1
      have hShT : Shrink.{max u v} S ⊨ T :=
        (e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff T).mp hST
      obtain ⟨f⟩ := hM.2.2 (Shrink.{max u v} S) hShT
      have : Countable (Shrink.{max u v} S) := e.symm.injective.countable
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
        (himp φ.not (Language.BoundedFormula.realize_not.mpr hφn))
    obtain ⟨P, _, _, hPne, hPT, hPo⟩ :=
      Language.Theory.exists_countable_model_omitting.{u, v, max u v}
        hT.1 (fun _ : Unit ↦ p) (fun _ ↦ hnp)
    obtain ⟨f⟩ := hM.2.2 P hPT
    obtain ⟨ψ, hψa, hψfa⟩ := hPo () (f ∘ a)
    exact hψfa (by
      rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → M)) Empty.elim,
        f.map_boundedFormula ψ Empty.elim a])
  · rintro ⟨hne, hMT, hcnt, hatom⟩
    exact IsComplete.isPrimeModel_of_isAtomicStructure hT hatom

/-- **Uniqueness of Prime Models up to Isomorphism**: over a countable language, any two prime
models of a complete theory `T` (in possibly different universes) are isomorphic. -/
theorem IsPrimeModel.nonempty_equiv
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) (hM : IsPrimeModel T M) (hN : IsPrimeModel T N) :
    Nonempty (M ≃[L] N) := by
  obtain ⟨hMne, hMT, hMc, hMa⟩ := (isPrimeModel_iff_countable_and_isAtomicStructure hT).mp hM
  obtain ⟨hNne, hNT, hNc, hNa⟩ := (isPrimeModel_iff_countable_and_isAtomicStructure hT).mp hN
  exact hMa.nonempty_equiv hNa (hT.models_elementarily_equivalent M N)

/-- **Atomic Model Existence Criterion**: over a countable language, a complete theory `T` admits a
countable nonempty atomic model (in universe `w`) if and only if isolated `n`-types are dense in
`T.CompleteType (Fin n)` for every `n : ℕ`. -/
theorem exists_countable_atomic_model_iff_dense
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ (M : Type w) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
      IsAtomicStructure L M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) | CompleteType.IsIsolated p} := by
  simp_rw [CompleteType.dense_setOf_isIsolated_fin_iff]
  constructor
  · rintro ⟨M, _, _, hMne, hMT, hMa⟩ n φ hsat
    have hMφ : M ⊨ φ.exs := by
      rcases hT.2 φ.exs with h1 | h2
      · exact h1.realize_sentence M
      · exfalso
        obtain ⟨P⟩ := hsat
        have hP := Language.Theory.model_insert_iff.mp P.is_model
        have : P ⊨ T := hP.2
        exact (Language.Sentence.realize_not P).mp (h2.realize_sentence P) hP.1
    obtain ⟨a, hφa⟩ : ∃ a : Fin n → M, φ.Realize Empty.elim a := by
      rwa [Language.Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Language.BoundedFormula.realize_exs] at hMφ
    obtain ⟨θ, hθ_atom, hθa⟩ := (isAtomicStructure_iff_exists_isAtomFormula hT).mp hMa n a
    refine ⟨θ, hθ_atom, ?_⟩
    rcases (isAtomFormula_iff.mp hθ_atom).2 φ with h1 | h2
    · exact h1
    · exfalso
      have hall := (Language.Sentence.realize_alls _).mp (h2.realize_sentence M) a
      exact Language.BoundedFormula.realize_not.mp
        (Language.BoundedFormula.realize_imp.mp hall hθa) hφa
  · intro hdense
    let nonAtoms (n : ℕ) : Set (L.BoundedFormula Empty n) :=
      Language.BoundedFormula.not '' {θ : L.BoundedFormula Empty n | IsAtomFormula T θ}
    have hnp : ∀ n : ℕ, ¬∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ nonAtoms n, T ⊨ᵇ (φ.imp ψ).alls := by
      rintro n ⟨φ, hsat, himp⟩
      obtain ⟨θ, hθ_atom, hθφ⟩ := hdense n φ hsat
      have hφ_not_θ : T ⊨ᵇ (φ.imp θ.not).alls := himp θ.not ⟨θ, hθ_atom, rfl⟩
      have hθ_not_θ : T ⊨ᵇ (θ.imp θ.not).alls :=
        Language.Theory.models_sentence_iff.mpr fun P ↦
          (Language.Sentence.realize_alls _).mpr fun b ↦
            Language.BoundedFormula.realize_imp.mpr fun hbθ ↦
              Language.BoundedFormula.realize_imp.mp
                ((Language.Sentence.realize_alls _).mp (hφ_not_θ.realize_sentence P) b)
                (Language.BoundedFormula.realize_imp.mp
                  ((Language.Sentence.realize_alls _).mp (hθφ.realize_sentence P) b) hbθ)
      exact false_of_satisfiable_and_models_imp_not (isAtomFormula_iff.mp hθ_atom).1 hθ_not_θ
    obtain ⟨M, _, hMc, hMne, hMT, hMo⟩ :=
      Language.Theory.exists_countable_model_omitting.{u, v, w} hT.1 nonAtoms hnp
    refine ⟨M, inferInstance, hMc, hMne, hMT,
      (isAtomicStructure_iff_exists_isAtomFormula hT).mpr fun n a ↦ ?_⟩
    obtain ⟨_, ⟨θ, hθ_atom, rfl⟩, hnot_neg⟩ := hMo n a
    exact ⟨θ, hθ_atom,
      Classical.byContradiction fun hna ↦ hnot_neg (Language.BoundedFormula.realize_not.mpr hna)⟩

/-- **Prime Model Existence Criterion**: over a countable language, a complete theory `T` admits a
prime model (in universe `w`) if and only if isolated `n`-types are dense in
`T.CompleteType (Fin n)` for every `n : ℕ`. -/
theorem exists_primeModel_iff_dense
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ (M : Type w) (_ : L.Structure M), IsPrimeModel T M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) | CompleteType.IsIsolated p} := by
  rw [← exists_countable_atomic_model_iff_dense.{u, v, w} hT]
  refine exists₂_congr fun M _ ↦ ?_
  rw [isPrimeModel_iff_countable_and_isAtomicStructure hT]
  tauto

/-- **Small-Theory Prime Model Theorem**: over a countable language, if `T` is complete and
`T.CompleteType (Fin n)` is countable for every `n : ℕ`, then `T` admits a prime model in any
universe `w`. -/
theorem exists_primeModel_of_countable_completeType
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M), IsPrimeModel T M :=
  (exists_primeModel_iff_dense.{u, v, w} hT).mpr fun n ↦ by
    have := hsmall n
    exact CompleteType.dense_setOf_isIsolated_of_countable

end Theory

end VaughtTheorems

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

attribute [local instance] Language.emptyStructure

/-- Positive witness: `Fin 2` (`Nontrivial (Fin 2)`) over `Language.empty` is atomic, as equality
patterns determine every `Fin 2` tuple up to `Language.empty`-automorphism. -/
theorem isAtomicStructure_empty_fin_two :
    IsAtomicStructure Language.empty (Fin 2) := by
  intro n a
  classical
  let eqPair (p : Fin n × Fin n) : Language.empty.BoundedFormula Empty n :=
    if a p.1 = a p.2 then (Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))
    else ((Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))).not
  let φ : Language.empty.BoundedFormula Empty n := Language.BoundedFormula.iInf eqPair
  refine ⟨φ, Language.BoundedFormula.realize_iInf.mpr fun ⟨i, j⟩ ↦ ?_, fun ψ hψa ↦ ?_⟩
  · dsimp only [eqPair]; split_ifs with h <;> simp [h]
  · refine (Language.Sentence.realize_alls _).mpr fun b ↦
      Language.BoundedFormula.realize_imp.mpr fun hφb ↦ ?_
    have hker : ∀ i j : Fin n, a i = a j ↔ b i = b j := fun i j ↦ by
      have hij := Language.BoundedFormula.realize_iInf.mp hφb (i, j)
      dsimp only [eqPair] at hij
      split_ifs at hij with h
      · simp only [Language.BoundedFormula.realize_bdEqual, Term.realize_var,
          Sum.elim_inr] at hij
        exact iff_of_true h hij
      · simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual,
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

/-- Negative witness: `ℤ` (`Nontrivial ℤ`) expanded to `Language.empty[[ℕ]]` via
`constantsOn.structure (fun k : ℕ ↦ (k : ℤ))` is not atomic, as `![-1]` is non-isolated. -/
theorem not_isAtomicStructure_empty_withConstants_nat_int :
    let _ : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
    ¬ IsAtomicStructure (Language.empty[[ℕ]]) ℤ := by
  dsimp only
  let : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  have hT := completeTheory.isComplete (Language.empty[[ℕ]]) ℤ
  rw [isAtomicStructure_iff_typeOf_isIsolated hT]
  exact fun h ↦ not_isIsolated_typeOf_empty_withConstants_nat_int_neg_one (h 1 ![-1])

/-- Non-vacuity witness: there exists a nontrivial atomic structure. -/
theorem exists_nontrivial_isAtomicStructure :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      IsAtomicStructure L M :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, isAtomicStructure_empty_fin_two⟩

/-- Non-tautology witness: there exists a nontrivial structure that is not atomic. -/
theorem exists_nontrivial_not_isAtomicStructure :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      ¬ IsAtomicStructure L M := by
  let : (constantsOn ℕ).Structure ℤ := constantsOn.structure (fun k : ℕ ↦ (k : ℤ))
  exact ⟨Language.empty[[ℕ]], ℤ, inferInstance, inferInstance,
    not_isAtomicStructure_empty_withConstants_nat_int⟩

/-- Positive witness: `Fin 2` (`Nontrivial (Fin 2)`) is a prime model of its complete theory over
`Language.empty`. -/
theorem isPrimeModel_empty_fin_two :
    Theory.IsPrimeModel (Language.empty.completeTheory (Fin 2)) (Fin 2) :=
  Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    (completeTheory.isComplete Language.empty (Fin 2)) isAtomicStructure_empty_fin_two

/-- Negative witness: `Set ℕ` (`Nontrivial (Set ℕ)`) models `Language.empty.infiniteTheory` yet is
not a prime model of `Language.empty.infiniteTheory` because it is uncountable. -/
theorem not_isPrimeModel_empty_infiniteTheory_set_nat :
    Set ℕ ⊨ Language.empty.infiniteTheory ∧
      ¬ Theory.IsPrimeModel Language.empty.infiniteTheory (Set ℕ) := by
  have hT : Language.empty.infiniteTheory.IsComplete := Cardinal.empty_infinite_Theory_isComplete
  refine ⟨(Language.model_infiniteTheory_iff Language.empty).mpr inferInstance, fun hprime ↦ ?_⟩
  have : Countable (Set ℕ) :=
    ((Theory.isPrimeModel_iff_countable_and_isAtomicStructure hT).mp hprime).2.2.1
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_injective (Function.surjInv hf)
    (Function.LeftInverse.injective (Function.rightInverse_surjInv hf))

/-- Non-vacuity witness: there exists a nontrivial prime model of a complete theory. -/
theorem exists_nontrivial_isPrimeModel :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      T.IsComplete ∧ Theory.IsPrimeModel T M :=
  ⟨Language.empty, Language.empty.completeTheory (Fin 2), Fin 2, inferInstance, inferInstance,
    completeTheory.isComplete Language.empty (Fin 2), isPrimeModel_empty_fin_two⟩

/-- Non-tautology witness: there exists a nontrivial model of a complete theory that is not a prime
model. -/
theorem exists_nontrivial_not_isPrimeModel :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      T.IsComplete ∧ M ⊨ T ∧ ¬ Theory.IsPrimeModel T M :=
  ⟨Language.empty, Language.empty.infiniteTheory, Set ℕ, inferInstance, inferInstance,
    Cardinal.empty_infinite_Theory_isComplete, not_isPrimeModel_empty_infiniteTheory_set_nat.1,
    not_isPrimeModel_empty_infiniteTheory_set_nat.2⟩

end Witnesses

end PaperLib.FirstOrder.Language
