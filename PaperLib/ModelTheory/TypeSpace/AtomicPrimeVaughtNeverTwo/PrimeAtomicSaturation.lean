module

public import PaperLib.ModelTheory.TypeSpace.StoneIsolation
public import PaperLib.ModelTheory.Saturation.CountablyIncomplete

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import PaperLib.ModelTheory.TypeSpace.CantorBendixsonPrimeVaught.CantorBendixsonTypes
import PaperLib.ModelTheory.TypeSpace.CantorBendixsonPrimeVaught.VaughtPrimeModels
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.LanguageMap
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Substructures
import Mathlib.ModelTheory.Types
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Atomic and Prime Models, Weak Saturation, and Countable $\aleph_0$-Saturated Models

This module synthesizes Vaught's prime and atomic model theory for complete countable theories,
defines weak saturation over a first-order theory, and constructs countable weakly saturated,
$\aleph_0$-saturated, and $\omega$-saturated models of small complete theories together with their
universality and isomorphism uniqueness.

## Main definitions

- `PaperLib.ModelTheory.GrothendieckKeislerVaught.IsWeaklySaturated`: weak saturation of a model
  over a first-order theory (realizing every finitary complete $n$-type).

## Main results

- `PaperLib.ModelTheory.GrothendieckKeislerVaught.forall_typeOf_isIsolated_iff_atomic`:
  equivalence between atomicity and isolation of all realized finitary types.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.isPrimeModel_iff_omits_all_nonIsolated`:
  a countable model of a complete theory over a countable language is prime iff it omits every
  non-isolated finitary type.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.countablePrimeModel_iff_atomic_isolatedDense`:
  Vaught's prime--atomic synthesis (characterization, uniqueness, and density criterion).
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.smallTheory_countableTypeSpaces_hasPrimeModel`:
  every small complete theory over a countable language admits a prime model.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.exists_countable_weaklySaturated_of_isSmall`
  and `PaperLib.ModelTheory.GrothendieckKeislerVaught.exists_countable_isOmegaSaturated_of_isSmall`:
  every small complete theory over a countable language admits countable weakly saturated,
  $\aleph_0$-saturated, and $\omega$-saturated models.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.countable_isLambdaSaturated_aleph0_universal`
  and `PaperLib.ModelTheory.GrothendieckKeislerVaught.countable_isLambdaSaturated_aleph0_unique`:
  countable universality and isomorphism uniqueness of countable $\aleph_0$-saturated models.

## References

- R. L. Vaught, *Denumerable models of complete theories*, Infinitistic Methods (1961), 303--321.
- C. C. Chang and H. J. Keisler, *Model Theory*, North-Holland (1966).
- D. Marker, *Model Theory: An Introduction*, Springer (2002), DOI: 10.1007/b98860.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), DOI: 10.1017/CBO9780511551574.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  DOI: 10.1017/CBO9781139015417.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set TopologicalSpace

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u v w w'

/-! ### 1. Vaught's Prime–Atomic Characterization and Type-Omitting Synthesis -/

section PrimeAtomicSynthesis

/-- Over a language with countably many symbols, the type of function symbols across all arities
is countable. -/
theorem countable_functions_of_symbols {L : Language.{u, v}} [Countable L.Symbols] :
    Countable (Σ l, L.Functions l) :=
  (Sum.inl_injective :
    Function.Injective (Sum.inl : (Σ l, L.Functions l) → L.Symbols)).countable

/-- Over a language with countably many symbols, the type of relation symbols across all arities
is countable. -/
theorem countable_relations_of_symbols {L : Language.{u, v}} [Countable L.Symbols] :
    Countable (Σ l, L.Relations l) :=
  (Sum.inr_injective :
    Function.Injective (Sum.inr : (Σ l, L.Relations l) → L.Symbols)).countable

/-- Adjoining a countable type of constants `α` to a language `L` with countably many symbols
preserves countability of `Symbols`. -/
theorem countable_symbols_withConstants {L : Language.{u, v}} [Countable L.Symbols]
    {α : Type*} [Countable α] : Countable (L[[α]].Symbols) := by
  let encF : (Σ l, L[[α]].Functions l) → (Σ l, L.Functions l) ⊕ α
    | ⟨_, .inl f⟩ => .inl ⟨_, f⟩
    | ⟨0, .inr a⟩ => .inr a
    | ⟨_ + 1, .inr a⟩ => PEmpty.elim a
  let encR : (Σ l, L[[α]].Relations l) → Σ l, L.Relations l
    | ⟨l, .inl R⟩ => ⟨l, R⟩
    | ⟨_, .inr r⟩ => isEmptyElim r
  have hf : Function.Injective encF := by
    rintro ⟨lx, fx | ax⟩ ⟨ly, fy | ay⟩ h
    · cases h; rfl
    · cases ly with | zero => cases h | succ _ => exact PEmpty.elim ay
    · cases lx with | zero => cases h | succ _ => exact PEmpty.elim ax
    · cases lx with
      | zero => cases ly with | zero => cases h; rfl | succ _ => exact PEmpty.elim ay
      | succ _ => exact PEmpty.elim ax
  have hr : Function.Injective encR := by
    rintro ⟨_, rx | r⟩ ⟨_, ry | s⟩ h
    · cases h; rfl
    all_goals exact isEmptyElim (by first | exact r | exact s)
  have _ := countable_functions_of_symbols (L := L)
  have _ := countable_relations_of_symbols (L := L)
  exact @instCountableSum _ _ hf.countable hr.countable

private lemma realize_alls_iff_local {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      M ⊨ φ.alls ↔ ∀ a : Fin n → M, φ.Realize Empty.elim a
  | 0, φ => by
    simp only [BoundedFormula.alls, Sentence.Realize, Formula.Realize]
    have he : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
    exact ⟨fun h a ↦ by rwa [he, Subsingleton.elim a default],
      fun h ↦ by simpa [he] using h default⟩
  | n + 1, φ => by
    change M ⊨ φ.all.alls ↔ _
    rw [realize_alls_iff_local φ.all]
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a ↦ ?_, fun h a x ↦ h (Fin.snoc a x)⟩
    have := h (Fin.init a) (a (Fin.last n))
    rwa [Fin.snoc_init_self] at this

private lemma isPrimeModel_iff_of_equiv_local {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    (Nonempty M ∧ M ⊨ T ∧
      ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (M ↪ₑ[L] P)) ↔
    (Nonempty N ∧ N ⊨ T ∧
      ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) := by
  refine ⟨fun ⟨_, hMT, hMemb⟩ ↦ ⟨⟨e (Classical.arbitrary M)⟩,
      e.toElementaryEmbedding.elementarilyEquivalent.theory_model (MT := hMT),
      fun P _ _ hPT ↦ let ⟨f⟩ := hMemb P hPT; ⟨f.comp e.symm.toElementaryEmbedding⟩⟩,
    fun ⟨_, hNT, hNemb⟩ ↦ ⟨⟨e.symm (Classical.arbitrary N)⟩,
      e.symm.toElementaryEmbedding.elementarilyEquivalent.theory_model (MT := hNT),
      fun P _ _ hPT ↦ let ⟨f⟩ := hNemb P hPT; ⟨f.comp e.toElementaryEmbedding⟩⟩⟩

/-- For a nonempty model `M` of a complete theory `T`, every finite tuple `a : Fin n → M`
realizes an isolated complete `n`-type in `T.CompleteType (Fin n)` if and only if `M` is atomic
(every finite tuple is isolated by a single `L`-formula in `M`). -/
theorem forall_typeOf_isIsolated_iff_atomic {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    (∀ (n : ℕ) (a : Fin n → M),
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated (T.typeOf a)) ↔
      (∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
        φ.Realize Empty.elim a ∧
        ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) := by
  constructor
  · intro hiso n a
    obtain ⟨θ, hθ_atom, hθ_mem⟩ :=
      PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_fin_iff_exists_isAtomFormula.mp
        (hiso n a)
    refine ⟨θ,
      (PaperLib.FirstOrder.Language.Theory.CompleteType.mem_typeOf_toFinSentence θ a).mp hθ_mem,
      fun ψ hψ ↦ ?_⟩
    rcases (PaperLib.FirstOrder.Language.Theory.isAtomFormula_iff.mp hθ_atom).2 ψ with h1 | h2
    · exact h1.realize_sentence M
    · exact absurd hψ (BoundedFormula.realize_not.mp
        (BoundedFormula.realize_imp.mp
          ((realize_alls_iff_local _).mp (h2.realize_sentence M) a)
          ((PaperLib.FirstOrder.Language.Theory.CompleteType.mem_typeOf_toFinSentence θ a).mp
            hθ_mem)))
  · intro hM n a
    obtain ⟨φ, hφa, himp⟩ := hM n a
    rw [PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_exists_models_imp]
    refine ⟨PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence φ,
      (PaperLib.FirstOrder.Language.Theory.CompleteType.mem_typeOf_toFinSentence φ a).mpr hφa,
      fun ψ hψ ↦ ?_⟩
    have hmem :
        PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence
          (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ) ∈ T.typeOf a :=
      (PaperLib.FirstOrder.Language.Theory.CompleteType.toBoundedFormulaFin_toFinSentence_mem_iff
        (T.typeOf a) ψ).mpr hψ
    have hψ' :
        (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ).Realize Empty.elim a :=
      (PaperLib.FirstOrder.Language.Theory.CompleteType.mem_typeOf_toFinSentence
        (T := T) _ a).mp hmem
    have hMimp :
        M ⊨ (φ.imp (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ)).alls :=
      himp _ hψ'
    have hTimp :
        T ⊨ᵇ (φ.imp (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ)).alls := by
      rcases hT.2 (φ.imp (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ)).alls with
        h1 | h2
      · exact h1
      · exact absurd hMimp ((Sentence.realize_not M).mp (h2.realize_sentence M))
    have hOn : (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ
        (PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence φ).imp
          (PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence
            (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ)) := by
      rw [← PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence_imp]
      exact (PaperLib.FirstOrder.Language.Theory.onTheory_models_toFinSentence_iff _).mpr hTimp
    rw [Theory.models_sentence_iff] at hOn ⊢
    intro P
    have hP := hOn P
    rw [Sentence.realize_imp] at hP ⊢
    intro hφP
    have hsub := hP hφP
    let _ : L.Structure P := (L.lhomWithConstants (Fin n)).reduct P
    let aP : Fin n → P := fun i ↦ (L.con i : P)
    have hstr : (@withConstantsStructure L P _ (Fin n)
        (constantsOn.structure aP)) = P.struc := by
      ext m f x
      · rcases f with f | c
        · rfl
        · cases m with
          | zero =>
            rw [Subsingleton.elim x Fin.elim0]
            rfl
          | succ m => exact PEmpty.elim c
      · rcases f with r | r
        · rfl
        · exact isEmptyElim r
    have h1 :
        (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ).Realize Empty.elim aP := by
      have hr := PaperLib.FirstOrder.Language.BoundedFormula.realize_toFinSentence (M := P)
        (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ) aP
      have hr' : @Sentence.Realize L[[Fin n]] P
          (@withConstantsStructure L P _ (Fin n) (constantsOn.structure aP))
          (PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence
            (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ)) ↔
          (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ).Realize
            Empty.elim aP := hr
      rw [hstr] at hr'
      exact hr'.mp hsub
    have h2 := PaperLib.FirstOrder.Language.Sentence.realize_toBoundedFormulaFin (M := P) ψ aP
    have h2' :
        (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin ψ).Realize Empty.elim aP ↔
          @Sentence.Realize L[[Fin n]] P
            (@withConstantsStructure L P _ (Fin n) (constantsOn.structure aP)) ψ := h2
    rw [hstr] at h2'
    exact h2'.mp h1

/-- Every nonempty atomic model of a complete theory `T` omits every non-isolated `n`-type. -/
theorem omits_nonIsolated_of_isAtomicStructure {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hM : ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
      φ.Realize Empty.elim a ∧
      ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls)
    {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : ¬ PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p) (a : Fin n → M) :
    T.typeOf a ≠ p := by
  intro heq; apply hp; rw [← heq]
  exact (forall_typeOf_isIsolated_iff_atomic hT).mpr hM n a

/-- Over a countable language, every prime model of a complete theory `T` omits every
non-isolated `n`-type. -/
theorem omits_nonIsolated_of_isPrimeModel {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hM : Nonempty M ∧ M ⊨ T ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N))
    {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : ¬ PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p) (a : Fin n → M) :
    T.typeOf a ≠ p := by
  have hchar :=
    (PaperLib.ModelTheory.MorleyKPTValued.vaught_atomicPrimeModel_exists_unique.{u, v, w} hT).1 M
  obtain ⟨_, _, _, hMa⟩ := hchar.mp hM
  exact omits_nonIsolated_of_isAtomicStructure hT hMa hp a

/-- Over a countable language, a countable nonempty model `M` of a complete theory `T` is a prime
model of `T` if and only if `M` omits every non-isolated complete `n`-type for every `n : ℕ`. -/
theorem isPrimeModel_iff_omits_all_nonIsolated {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) {M : Type w} [L.Structure M] [Countable M] [Nonempty M]
    [M ⊨ T] :
    (Nonempty M ∧ M ⊨ T ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ↔
      ∀ (n : ℕ) (p : T.CompleteType (Fin n)),
        ¬ PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p →
          ∀ a : Fin n → M, T.typeOf a ≠ p := by
  have hchar :=
    (PaperLib.ModelTheory.MorleyKPTValued.vaught_atomicPrimeModel_exists_unique.{u, v, w} hT).1 M
  refine ⟨fun hM n p hp a ↦ omits_nonIsolated_of_isPrimeModel hT hM hp a, fun homit ↦ ?_⟩
  refine hchar.mpr ⟨inferInstance, inferInstance, inferInstance,
    (forall_typeOf_isIsolated_iff_atomic hT).mp fun n a ↦ ?_⟩
  by_contra hni; exact homit n (T.typeOf a) hni a rfl

private lemma isPrimeModel_nonempty_equiv_cross.{u₁, v₁, w₁, w₂} {L : Language.{u₁, v₁}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (hM : Nonempty M ∧ M ⊨ T ∧
      ∀ (P : Type (max u₁ v₁)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (M ↪ₑ[L] P))
    (hN : Nonempty N ∧ N ⊨ T ∧
      ∀ (P : Type (max u₁ v₁)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) :
    Nonempty (M ≃[L] N) := by
  let M' : Type (max w₁ w₂) := ULift.{w₂} M
  let N' : Type (max w₁ w₂) := ULift.{w₁} N
  let eM : M ≃ M' := _root_.Equiv.ulift.symm
  let eN : N ≃ N' := _root_.Equiv.ulift.symm
  let sM' : L.Structure M' := eM.inducedStructure
  let sN' : L.Structure N' := eN.inducedStructure
  let eML : M ≃[L] M' :=
    { toEquiv := eM
      map_fun' := fun f x ↦ by
        change eM (Structure.funMap f x) = eM (Structure.funMap f (eM.symm ∘ (eM ∘ x)))
        simp [Function.comp_def]
      map_rel' := fun r x ↦ by
        change Structure.RelMap r (eM.symm ∘ (eM ∘ x)) ↔ Structure.RelMap r x
        simp [Function.comp_def] }
  let eNL : N ≃[L] N' :=
    { toEquiv := eN
      map_fun' := fun f x ↦ by
        change eN (Structure.funMap f x) = eN (Structure.funMap f (eN.symm ∘ (eN ∘ x)))
        simp [Function.comp_def]
      map_rel' := fun r x ↦ by
        change Structure.RelMap r (eN.symm ∘ (eN ∘ x)) ↔ Structure.RelMap r x
        simp [Function.comp_def] }
  have hM' := (isPrimeModel_iff_of_equiv_local eML).mp hM
  have hN' := (isPrimeModel_iff_of_equiv_local eNL).mp hN
  obtain ⟨f⟩ :=
    (PaperLib.ModelTheory.MorleyKPTValued.vaught_atomicPrimeModel_exists_unique.{u₁, v₁,
        max w₁ w₂} hT).2.1
      M' N' hM' hN'
  exact ⟨eNL.symm.comp (f.comp eML)⟩

/-- **Vaught's Prime–Atomic Synthesis Theorem**: over a countable language, for any complete
theory `T`, being a prime model coincides with being countable, nonempty, modeling `T`, and being
atomic; any two prime models of `T` (in arbitrary universes) are isomorphic; and a prime model
exists in universe `w` if and only if isolated `n`-types are dense in `T.CompleteType (Fin n)`
for every `n : ℕ`. -/
theorem countablePrimeModel_iff_atomic_isolatedDense {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) :
    (∀ (M : Type w) [L.Structure M],
      (Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ↔
        Nonempty M ∧ M ⊨ T ∧ Countable M ∧
          ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
            φ.Realize Empty.elim a ∧
            ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) ∧
    (∀ (M : Type w) (N : Type w') [L.Structure M] [L.Structure N],
      (Nonempty M ∧ M ⊨ T ∧
        ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (M ↪ₑ[L] P)) →
      (Nonempty N ∧ N ⊨ T ∧
        ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) →
      Nonempty (M ≃[L] N)) ∧
    ((∃ (M : Type w) (_ : L.Structure M),
      Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
        PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p}) := by
  have hv :=
    PaperLib.ModelTheory.MorleyKPTValued.vaught_atomicPrimeModel_exists_unique.{u, v, w} hT
  exact ⟨fun M _ ↦ hv.1 M,
    fun _ _ _ _ hM hN ↦ isPrimeModel_nonempty_equiv_cross hT hM hN,
    hv.2.2.1⟩

end PrimeAtomicSynthesis

/-! ### 2. Small Theories, Weakly Saturated and $\aleph_0$-Saturated Countable Models -/

section SmallTheoriesAndSaturation

/-- A nonempty model `M` of a theory `T` is *weakly saturated* over `T` if it realizes every
finitary complete type `p : T.CompleteType (Fin n)` for every `n : ℕ`. -/
@[expose]
def IsWeaklySaturated {L : Language.{u, v}} (T : L.Theory) (M : Type w)
    [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ (n : ℕ) (p : T.CompleteType (Fin n)), ∃ a : Fin n → M, T.typeOf a = p

/-- Definitional unfolding of `IsWeaklySaturated`. -/
theorem isWeaklySaturated_def {L : Language.{u, v}} (T : L.Theory) (M : Type w)
    [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsWeaklySaturated T M =
      (∀ (n : ℕ) (p : T.CompleteType (Fin n)), ∃ a : Fin n → M, T.typeOf a = p) := rfl

/-- Characterization of `IsWeaklySaturated`. -/
theorem isWeaklySaturated_iff {L : Language.{u, v}} {T : L.Theory} {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsWeaklySaturated T M ↔
      ∀ (n : ℕ) (p : T.CompleteType (Fin n)), ∃ a : Fin n → M, T.typeOf a = p := Iff.rfl

/-- Cross-universe isomorphism invariance of weak saturation (`IsWeaklySaturated`). -/
theorem isWeaklySaturated_iff_of_equiv {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (e : M ≃[L] N) :
    IsWeaklySaturated T M ↔ IsWeaklySaturated T N := by
  refine ⟨fun hM n p ↦ ?_, fun hN n p ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hM n p
    refine ⟨e ∘ a, ?_⟩
    rw [← ha]
    exact SetLike.ext fun σ ↦ by
      obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
      exact e.toElementaryEmbedding.map_formula φ a
  · obtain ⟨b, hb⟩ := hN n p
    refine ⟨e.symm ∘ b, ?_⟩
    rw [← hb]
    exact SetLike.ext fun σ ↦ by
      obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
      exact e.symm.toElementaryEmbedding.map_formula φ b

/-- Over `[Countable L.Symbols]`, a complete small theory (having countably many `n`-types for
every `n : ℕ`) has dense isolated types in every `T.CompleteType (Fin n)` and admits a prime
model in any universe `w`. -/
theorem smallTheory_countableTypeSpaces_hasPrimeModel {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    (∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p}) ∧
      (∃ (M : Type w) (_ : L.Structure M),
        Nonempty M ∧ M ⊨ T ∧
          ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) := by
  have hdense : ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p} := fun n ↦ by
    have _ := hsmall n
    exact PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_of_countable
  exact ⟨hdense, (countablePrimeModel_iff_atomic_isolatedDense.{u, v, w, w} hT).2.2.mpr hdense⟩

/-- Two finite `n`-tuples in nonempty models `M` and `N` of `T` are elementarily equivalent if and
only if they realize the same complete `n`-type over `T`. -/
theorem elementarilyEquivalentOnTuples_fin_iff_typeOf_eq {L : Language.{u, v}}
    {T : L.Theory} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.ElementarilyEquivalentOnTuples a b ↔ T.typeOf a = T.typeOf b := by
  rw [elementarilyEquivalentOnTuples_iff]
  refine ⟨fun hab ↦ SetLike.ext fun σ ↦ ?_, fun htp φ ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
    simpa only [Theory.CompleteType.formula_mem_typeOf] using hab φ
  · simpa only [Theory.CompleteType.formula_mem_typeOf] using
      SetLike.ext_iff.mp htp (Formula.equivSentence φ)

private lemma elemEquivOnTuples_relabel {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {α β : Type*} {p : α → M} {q : α → N}
    (hpq : L.ElementarilyEquivalentOnTuples p q) (i : β → α)
    {a : β → M} {b : β → N} (ha : p ∘ i = a) (hb : q ∘ i = b) :
    L.ElementarilyEquivalentOnTuples a b := by
  rw [← ha, ← hb]
  exact elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ by
    simpa only [Formula.realize_relabel] using
      elementarilyEquivalentOnTuples_iff.mp hpq (φ.relabel i)

private lemma exists_snoc_extend_finite {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hsat : L.IsLambdaSaturated M ℵ₀) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) (hab : L.ElementarilyEquivalentOnTuples a b) (d : N) :
    ∃ c : M, L.ElementarilyEquivalentOnTuples (Fin.snoc a c) (Fin.snoc b d) := by
  let e : ULift.{w} (Fin n) ≃ Fin n := _root_.Equiv.ulift
  obtain ⟨c, hc⟩ := hsat.exists_elementarilyEquivalentOnTuples_extend
    (Cardinal.lt_aleph0_of_finite _) (a ∘ e) (b ∘ e)
    (elemEquivOnTuples_relabel hab e rfl rfl) d
  let g : Fin (n + 1) → ULift.{w} (Fin n) ⊕ Unit :=
    Fin.lastCases (.inr ()) fun i ↦ .inl (e.symm i)
  exact ⟨c, elemEquivOnTuples_relabel hc g
    (funext (Fin.lastCases (by simp [g]) fun j ↦ by simp [g, e]))
    (funext (Fin.lastCases (by simp [g]) fun j ↦ by simp [g, e]))⟩

private lemma equiv_isLambdaSaturated_aleph0_mp.{u₁, v₁, w₁, w₂} {L : Language.{u₁, v₁}}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (f : A ≃[L] B) (hsat : L.IsLambdaSaturated A ℵ₀) : L.IsLambdaSaturated B ℵ₀ := by
  intro Q _ g I hI a b; have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  let eI : ULift.{w₁} (Fin (Nat.card I)) ≃ I :=
    _root_.Equiv.ulift.trans (Finite.equivFin I).symm
  have hab : L.ElementarilyEquivalentOnTuples (f.symm ∘ a ∘ eI) (g ∘ a ∘ eI) :=
    (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
      f.symm.toElementaryEmbedding _).trans
      (ElementarilyEquivalentOnTuples.of_elementaryEmbedding g _).symm
  obtain ⟨c, hc⟩ := hsat.exists_elementarilyEquivalentOnTuples_extend
    (Cardinal.lt_aleph0_of_finite _) (f.symm ∘ a ∘ eI) (g ∘ a ∘ eI) hab b
  let h : I ⊕ Unit → ULift.{w₁} (Fin (Nat.card I)) ⊕ Unit := Sum.map eI.symm id
  have h1 : Sum.elim (f.symm ∘ a ∘ eI) (fun _ : Unit ↦ c) ∘ h =
      f.symm.toElementaryEmbedding ∘ Sum.elim a (fun _ : Unit ↦ f c) := by
    ext (_ | _) <;> simp [h]
  have h2 : Sum.elim (g ∘ a ∘ eI) (fun _ : Unit ↦ b) ∘ h =
      Sum.elim (g ∘ a) (fun _ : Unit ↦ b) := by
    ext (_ | _) <;> simp [h]
  refine ⟨f c, elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
  exact (f.symm.toElementaryEmbedding.map_formula φ _).symm.trans
    (elementarilyEquivalentOnTuples_iff.mp (elemEquivOnTuples_relabel hc h h1 h2) φ)

/-- Cross-universe isomorphism invariance of $\aleph_0$-saturation over arbitrary languages. -/
theorem equiv_isLambdaSaturated_aleph0_iff {L : Language.{u, v}} {M : Type w} {P : Type w'}
    [L.Structure M] [L.Structure P] (e : M ≃[L] P) :
    L.IsLambdaSaturated M ℵ₀ ↔ L.IsLambdaSaturated P ℵ₀ :=
  ⟨equiv_isLambdaSaturated_aleph0_mp e, equiv_isLambdaSaturated_aleph0_mp e.symm⟩

/-- Every $\aleph_0$-saturated model of a complete theory `T` is weakly saturated over `T`. -/
theorem isLambdaSaturated_aleph0_realizes_all_types {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hsat : L.IsLambdaSaturated M ℵ₀) : IsWeaklySaturated T M := by
  intro n p; obtain ⟨N, b, rfl⟩ := T.exists_modelType_is_realized_in p
  have hMN : M ≅[L] N := hT.models_elementarily_equivalent M N
  have hex : ∀ (k : ℕ) (s : Fin k → N),
      ∃ a : Fin k → M, L.ElementarilyEquivalentOnTuples a s := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦
        ⟨Fin.elim0, (elementarilyEquivalentOnTuples_of_isEmpty_iff _ _).mpr hMN⟩
    | succ k ih =>
      intro s; obtain ⟨a', hab'⟩ := ih (s ∘ Fin.castSucc)
      obtain ⟨c, hc⟩ := exists_snoc_extend_finite hsat a' _ hab' (s (Fin.last k))
      exact ⟨Fin.snoc a' c, (funext (Fin.lastCases (Fin.snoc_last _ _)
        (Fin.snoc_castSucc _ _)) : Fin.snoc (s ∘ Fin.castSucc) (s (Fin.last k)) = s) ▸ hc⟩
  obtain ⟨a, ha⟩ := hex n b
  exact ⟨a, (elementarilyEquivalentOnTuples_fin_iff_typeOf_eq a b).mp ha⟩

private lemma exists_countable_elementarySubstructure_containing {L : Language.{u, v}}
    [Countable L.Symbols] {M : Type w} [L.Structure M] [Nonempty M]
    (X : Set M) (hX : X.Countable) :
    ∃ E : L.ElementarySubstructure M, X ⊆ E ∧ Nonempty E ∧ Countable E := by
  rcases finite_or_infinite M with _ | _
  · exact ⟨⊤, fun _ _ ↦ trivial, inferInstance, inferInstance⟩
  · have _ : Countable X := hX.to_subtype
    have hL : Cardinal.lift.{0, max u v} L.card ≤
        Cardinal.lift.{max u v, 0} (ℵ₀ : Cardinal.{0}) := by
      simp only [Cardinal.lift_uzero, Cardinal.lift_aleph0]; exact Cardinal.mk_le_aleph0
    obtain ⟨E, hXE, hEcard⟩ := exists_elementarySubstructure_card_eq L X (ℵ₀ : Cardinal.{0})
      le_rfl (by simp) hL (by simp)
    rw [Cardinal.lift_uzero, Cardinal.lift_aleph0] at hEcard
    have _ : Infinite E := Cardinal.infinite_iff.mpr hEcard.ge
    exact ⟨E, hXE, inferInstance, Cardinal.mk_le_aleph0_iff.mp hEcard.le⟩

private lemma elementarySubstructure_iSup_of_monotone {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S : ℕ → L.ElementarySubstructure M)
    (hmono : Monotone fun n ↦ (S n).toSubstructure) :
    ∃ E : L.ElementarySubstructure M,
      E.toSubstructure = ⨆ n : ℕ, (S n).toSubstructure := by
  have hdir : Directed (· ≤ ·) fun n ↦ (S n).toSubstructure := hmono.directed_le
  refine ⟨(⨆ n : ℕ, (S n).toSubstructure).toElementarySubstructure
    fun n φ x a hx ↦ ?_, rfl⟩
  choose k hk using fun i : Fin n ↦ (Substructure.mem_iSup_of_directed hdir).mp (x i).2
  let N : ℕ := Finset.univ.sup k
  let xN : Fin n → S N := fun i ↦ ⟨x i, hmono (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩
  have h0 : (S N).subtype ∘ (Empty.elim : Empty → S N) = Empty.elim := Subsingleton.elim _ _
  have h0' : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  obtain ⟨bN, hbN⟩ := BoundedFormula.realize_ex.mp <|
    ((S N).subtype.map_boundedFormula φ.ex Empty.elim xN).mp <| by
      rw [h0]; refine BoundedFormula.realize_ex.mpr ⟨a, ?_⟩; rwa [h0']
  have hmap :=
    ((S N).subtype.map_boundedFormula φ Empty.elim (Fin.snoc xN bN)).mpr hbN
  have hs : (S N).subtype ∘ Fin.snoc xN bN = Fin.snoc (Subtype.val ∘ x) (bN : M) :=
    funext (Fin.lastCases (by simp [Fin.snoc_last])
      fun j ↦ by simp [Fin.snoc_castSucc, xN])
  rw [h0, h0', hs] at hmap
  exact ⟨⟨bN, (Substructure.mem_iSup_of_directed hdir).mpr ⟨N, bN.2⟩⟩, hmap⟩

/-- Over `[Countable L.Symbols]`, every small complete theory `T` admits a countable nonempty
$\aleph_0$-saturated model in any universe `w`. -/
theorem exists_countable_isLambdaSaturated_aleph0_of_isSmall {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M),
      Countable M ∧ Nonempty M ∧ M ⊨ T ∧ L.IsLambdaSaturated M ℵ₀ := by
  obtain ⟨M₀⟩ := hT.1; let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let M_sat := (U : Filter ℕ).Product (fun _ : ℕ ↦ (M₀ : Type (max u v)))
  have _ : ∀ _ : ℕ, Nonempty (M₀ : Type (max u v)) := fun _ ↦ inferInstance
  have hMsat_T : M_sat ⊨ T := Theory.Model.mk fun σ hσ ↦
    (Ultraproduct.sentence_realize
      (M := fun _ : ℕ ↦ (M₀ : Type (max u v))) (u := U) σ).mpr
      (Filter.Eventually.of_forall fun _ ↦ Theory.realize_sentence_of_mem T hσ)
  have hMsat_sat : L.IsLambdaSaturated M_sat ℵ₀ :=
    Ultraproduct.isLambdaSaturated_aleph0_of_isCountablyIncomplete
      (Ultrafilter.isCountablyIncomplete_of_le_cofinite Filter.hyperfilter_le_cofinite)
      (fun _ : ℕ ↦ (M₀ : Type (max u v)))
  let SData := { S : L.ElementarySubstructure M_sat // Countable S ∧ Nonempty S }
  have hstep : ∀ S : SData, ∃ S' : SData, S.1.toSubstructure ≤ S'.1.toSubstructure ∧
      ∀ (k : ℕ) (a : Fin k → S.1) (p : T.CompleteType (Fin (k + 1))),
        (∃ m : M_sat, T.typeOf (Fin.snoc (S.1.subtype ∘ a) m) = p) →
        ∃ m : M_sat, m ∈ S'.1.toSubstructure ∧
          T.typeOf (Fin.snoc (S.1.subtype ∘ a) m) = p := by
    intro S
    classical
    have _ := S.2.1; have _ := S.2.2
    have _ : ∀ k : ℕ, Countable ((Fin k → S.1) × T.CompleteType (Fin (k + 1))) := fun k ↦
      have _ := hsmall (k + 1); inferInstance
    let chosen : (Σ k : ℕ, (Fin k → S.1) × T.CompleteType (Fin (k + 1))) → M_sat :=
      fun q ↦
        if h : ∃ m : M_sat, T.typeOf (Fin.snoc (S.1.subtype ∘ q.2.1) m) = q.2.2
        then Classical.choose h else Classical.arbitrary M_sat
    obtain ⟨E, hXE, hEne, hEcnt⟩ := exists_countable_elementarySubstructure_containing
      (L := L) (M := M_sat) ((S.1 : Set M_sat) ∪ Set.range chosen)
      ((Set.countable_coe_iff.mp S.2.1).union (Set.countable_range chosen))
    refine ⟨⟨E, hEcnt, hEne⟩, fun x hx ↦ hXE (Or.inl hx), fun k a p hex ↦
      ⟨chosen ⟨k, a, p⟩, hXE (Or.inr ⟨⟨k, a, p⟩, rfl⟩), ?_⟩⟩
    dsimp only [chosen]; split_ifs; exact Classical.choose_spec hex
  have hex0 : ∃ _ : SData, True :=
    let ⟨E₀, _, hE₀ne, hE₀cnt⟩ := exists_countable_elementarySubstructure_containing
      (L := L) (M := M_sat) (∅ : Set M_sat) Set.countable_empty
    ⟨⟨E₀, hE₀cnt, hE₀ne⟩, trivial⟩
  let ch : ℕ → SData := Nat.rec hex0.choose fun _ prev ↦ (hstep prev).choose
  have hmono : Monotone fun n ↦ (ch n).1.toSubstructure :=
    monotone_nat_of_le_succ fun n ↦ (hstep (ch n)).choose_spec.1
  obtain ⟨S_ω, hSω_eq⟩ := elementarySubstructure_iSup_of_monotone (fun n ↦ (ch n).1) hmono
  have hmem_iff (x : M_sat) :
      x ∈ S_ω.toSubstructure ↔ ∃ n : ℕ, x ∈ (ch n).1.toSubstructure := by
    rw [hSω_eq, Substructure.mem_iSup_of_directed hmono.directed_le]
  have hSω_cnt : Countable S_ω := Set.countable_coe_iff.mp <| by
    rw [show (S_ω : Set M_sat) = ⋃ n : ℕ, ((ch n).1 : Set M_sat) from
      Set.ext fun x ↦ by simp only [SetLike.mem_coe, Set.mem_iUnion]; exact hmem_iff x]
    exact Set.countable_iUnion fun n ↦ Set.countable_coe_iff.mp (ch n).2.1
  have hSω_ne : Nonempty S_ω :=
    let ⟨x₀⟩ := (ch 0).2.2; ⟨⟨x₀.1, (hmem_iff x₀.1).mpr ⟨0, x₀.2⟩⟩⟩
  have hSω_T : S_ω ⊨ T := (S_ω.subtype.theory_model_iff T).mpr hMsat_T
  have hSω_sat : L.IsLambdaSaturated S_ω ℵ₀ := by
    rw [isLambdaSaturated_iff]; intro N _ e I hI a b
    have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    have _ : Nonempty N := ⟨b⟩; have _ : N ⊨ T := (e.theory_model_iff T).mp hSω_T
    let k := Nat.card I; let σ : Fin k ≃ I := (Finite.equivFin I).symm
    choose ni hni using fun i : Fin k ↦ (hmem_iff _).mp (a (σ i)).2
    let n : ℕ := Finset.univ.sup ni
    let a_n : Fin k → (ch n).1 := fun i ↦
      ⟨(a (σ i) : M_sat), hmono (Finset.le_sup (Finset.mem_univ i)) (hni i)⟩
    have hab_n :
        L.ElementarilyEquivalentOnTuples ((ch n).1.subtype ∘ a_n) (e ∘ a ∘ σ) :=
      (ElementarilyEquivalentOnTuples.of_elementaryEmbedding S_ω.subtype (a ∘ σ)).trans
        (ElementarilyEquivalentOnTuples.of_elementaryEmbedding e (a ∘ σ)).symm
    obtain ⟨m₀, hm₀⟩ :=
      exists_snoc_extend_finite hMsat_sat ((ch n).1.subtype ∘ a_n) (e ∘ a ∘ σ) hab_n b
    obtain ⟨m, hm_mem, hm_tp⟩ := (hstep (ch n)).choose_spec.2 k a_n
      (T.typeOf (Fin.snoc (e ∘ a ∘ σ) b))
      ⟨m₀, (elementarilyEquivalentOnTuples_fin_iff_typeOf_eq _ _).mp hm₀⟩
    let c : S_ω := ⟨m, (hmem_iff m).mpr ⟨n + 1, hm_mem⟩⟩
    have hsnoc :
        L.ElementarilyEquivalentOnTuples (Fin.snoc (a ∘ σ) c) (Fin.snoc (e ∘ a ∘ σ) b) :=
      (elementarilyEquivalentOnTuples_fin_iff_typeOf_eq (T := T) _ _).mpr <|
        ((elementarilyEquivalentOnTuples_fin_iff_typeOf_eq (T := T)
          (Fin.snoc (a ∘ σ) c) (S_ω.subtype ∘ Fin.snoc (a ∘ σ) c)).mp
          (ElementarilyEquivalentOnTuples.of_elementaryEmbedding S_ω.subtype _).symm).trans
          ((show S_ω.subtype ∘ Fin.snoc (a ∘ σ) c =
              Fin.snoc ((ch n).1.subtype ∘ a_n) m from
            funext (Fin.lastCases (by simp [c]) fun j ↦ by simp [a_n])) ▸ hm_tp)
    let g : I ⊕ Unit → Fin (k + 1) :=
      Sum.elim (fun i ↦ (σ.symm i).castSucc) (fun _ ↦ Fin.last k)
    exact ⟨c, elementarilyEquivalentOnTuples_iff.mp <| elemEquivOnTuples_relabel hsnoc g
      (by ext (_ | _) <;> simp [g]) (by ext (_ | _) <;> simp [g])⟩
  let e : S_ω ≃ ULift.{w} (Shrink.{0} S_ω) :=
    (equivShrink.{0} S_ω).trans _root_.Equiv.ulift.symm
  let _ : L.Structure (ULift.{w} (Shrink.{0} S_ω)) := e.inducedStructure
  let iso : S_ω ≃[L] ULift.{w} (Shrink.{0} S_ω) := e.inducedStructureEquiv
  exact ⟨_, inferInstance, e.symm.injective.countable, e.symm.surjective.nonempty,
    (iso.toElementaryEmbedding.theory_model_iff T).mp hSω_T,
    (equiv_isLambdaSaturated_aleph0_iff iso).mp hSω_sat⟩

/-- Over `[Countable L.Symbols]`, every small complete theory `T` admits a countable nonempty
weakly saturated model in any universe `w`. -/
theorem exists_countable_weaklySaturated_of_isSmall {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M) (_ : M ⊨ T),
      IsWeaklySaturated T M :=
  let ⟨M, _, hMc, hMne, hMT, hMsat⟩ :=
    exists_countable_isLambdaSaturated_aleph0_of_isSmall.{u, v, w} hT hsmall
  ⟨M, inferInstance, hMc, hMne, hMT, isLambdaSaturated_aleph0_realizes_all_types hT hMsat⟩

/-- Over `[Countable L.Symbols]`, every small complete theory `T` admits a countable nonempty
$\omega$-saturated model in any universe `w`. -/
theorem exists_countable_isOmegaSaturated_of_isSmall {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
      L.IsOmegaSaturated M :=
  let ⟨M, _, hMc, hMne, hMT, hMsat⟩ :=
    exists_countable_isLambdaSaturated_aleph0_of_isSmall.{u, v, w} hT hsmall
  ⟨M, inferInstance, hMc, hMne, hMT, isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr hMsat⟩

private lemma elementaryEmbedding_of_isEmpty {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsEmpty M) (hMN : M ≅[L] N) :
    Nonempty (M ↪ₑ[L] N) := by
  have _ : IsEmpty N := not_nonempty_iff.mp fun _ ↦ hM.false hMN.symm.nonempty.some
  refine ⟨⟨isEmptyElim, fun {r} φ x ↦ ?_⟩⟩
  rcases r with _ | r
  · have hσ := hMN.realize_sentence (Formula.relabel isEmptyElim φ)
    simp only [Sentence.Realize, Formula.realize_relabel] at hσ
    rw [Subsingleton.elim (isEmptyElim ∘ x)
        (default ∘ (isEmptyElim : Fin 0 → Empty)),
      Subsingleton.elim x
        (default ∘ (isEmptyElim : Fin 0 → Empty))]
    exact hσ.symm
  · exact (hM.false (x 0)).elim

private lemma elemEmbedding_of_seq {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (seqM : ℕ → M) (seqN : ℕ → N)
    (hsurjM : Function.Surjective seqM)
    (heq : ∀ (r : ℕ) (idx : Fin r → ℕ),
      L.ElementarilyEquivalentOnTuples (seqM ∘ idx) (seqN ∘ idx)) :
    ∃ f : M ↪ₑ[L] N, ∀ k : ℕ, f (seqM k) = seqN k := by
  classical
  let toFun : M → N := fun x ↦ seqN (Classical.choose (hsurjM x))
  have heq_iff : ∀ k l : ℕ, seqM k = seqM l ↔ seqN k = seqN l := fun k l ↦ by
    let eqF : L.Formula (Fin 2) := (Term.var (Sum.inl 0)).bdEqual (Term.var (Sum.inl 1))
    simpa only [eqF, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] using
      elementarilyEquivalentOnTuples_iff.mp (heq 2 ![k, l]) eqF
  refine ⟨⟨toFun, fun {r} φ x ↦ ?_⟩,
    fun k ↦ (heq_iff _ _).mp (Classical.choose_spec (hsurjM (seqM k)))⟩
  have h := (elementarilyEquivalentOnTuples_iff.mp
    (heq r fun i ↦ Classical.choose (hsurjM (x i))) φ).symm
  rwa [show seqM ∘ (fun i ↦ Classical.choose (hsurjM (x i))) = x from
    funext fun i ↦ Classical.choose_spec (hsurjM (x i))] at h

private noncomputable def extChain {M : Type w} {N : Type w'}
    (step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N)
    {n₀ : ℕ} (p₀ : (Fin n₀ → M) × (Fin n₀ → N)) :
    ∀ k : ℕ, (Fin (n₀ + k) → M) × (Fin (n₀ + k) → N)
  | 0 => p₀
  | k + 1 =>
    let q := extChain step p₀ k; let xy := step (n₀ + k) q
    (Fin.snoc q.1 xy.1, Fin.snoc q.2 xy.2)

private lemma extChain_castLE {M : Type w} {N : Type w'}
    (step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N)
    {n₀ : ℕ} (p₀ : (Fin n₀ → M) × (Fin n₀ → N)) {k : ℕ} :
    ∀ {m : ℕ} (h : k ≤ m),
      ((extChain step p₀ m).1 ∘ Fin.castLE (Nat.add_le_add_left h n₀) =
        (extChain step p₀ k).1) ∧
      ((extChain step p₀ m).2 ∘ Fin.castLE (Nat.add_le_add_left h n₀) =
        (extChain step p₀ k).2)
  | 0, h => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; exact ⟨rfl, rfl⟩
  | m + 1, h => by
    rcases Nat.of_le_succ h with hle | rfl
    · obtain ⟨ih1, ih2⟩ := extChain_castLE step p₀ hle
      have hcast : ∀ i : Fin (n₀ + k), Fin.castLE (Nat.add_le_add_left h n₀) i =
          (Fin.castLE (Nat.add_le_add_left hle n₀) i).castSucc := fun _ ↦ rfl
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
      · rw [Function.comp_apply, hcast i]; simp only [extChain, Fin.snoc_castSucc]
        first | exact congr_fun ih1 i | exact congr_fun ih2 i
    · exact ⟨rfl, rfl⟩

private lemma extChain_elem {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N)
    {n₀ : ℕ} {p₀ : (Fin n₀ → M) × (Fin n₀ → N)}
    (hp₀ : L.ElementarilyEquivalentOnTuples p₀.1 p₀.2)
    (hstep : ∀ m p, L.ElementarilyEquivalentOnTuples p.1 p.2 →
      L.ElementarilyEquivalentOnTuples (Fin.snoc p.1 (step m p).1)
        (Fin.snoc p.2 (step m p).2)) :
    ∀ k : ℕ,
      L.ElementarilyEquivalentOnTuples (extChain step p₀ k).1 (extChain step p₀ k).2
  | 0 => hp₀
  | k + 1 => hstep _ _ (extChain_elem step hp₀ hstep k)

private lemma elemEmbedding_of_extChain {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N)
    {n₀ : ℕ} {p₀ : (Fin n₀ → M) × (Fin n₀ → N)}
    (hp₀ : L.ElementarilyEquivalentOnTuples p₀.1 p₀.2)
    (hstep : ∀ m p, L.ElementarilyEquivalentOnTuples p.1 p.2 →
      L.ElementarilyEquivalentOnTuples (Fin.snoc p.1 (step m p).1)
        (Fin.snoc p.2 (step m p).2))
    (hsurj : Function.Surjective (fun k ↦ if h : k < n₀ then p₀.1 ⟨k, h⟩
      else (extChain step p₀ (k - n₀ + 1)).1 (Fin.last (n₀ + (k - n₀))))) :
    ∃ f : M ↪ₑ[L] N,
      (∀ i : Fin n₀, f (p₀.1 i) = p₀.2 i) ∧
      (∀ k : ℕ, f ((extChain step p₀ (k + 1)).1 (Fin.last (n₀ + k))) =
        (extChain step p₀ (k + 1)).2 (Fin.last (n₀ + k))) := by
  let seqM : ℕ → M := fun k ↦ if h : k < n₀ then p₀.1 ⟨k, h⟩
    else (extChain step p₀ (k - n₀ + 1)).1 (Fin.last (n₀ + (k - n₀)))
  let seqN : ℕ → N := fun k ↦ if h : k < n₀ then p₀.2 ⟨k, h⟩
    else (extChain step p₀ (k - n₀ + 1)).2 (Fin.last (n₀ + (k - n₀)))
  have hat : ∀ {m k : ℕ} (hk : k < n₀ + m),
      (extChain step p₀ m).1 ⟨k, hk⟩ = seqM k ∧
        (extChain step p₀ m).2 ⟨k, hk⟩ = seqN k := by
    intro m k hk; by_cases hkn : k < n₀
    · let i : Fin n₀ := ⟨k, hkn⟩; have h1 := extChain_castLE step p₀ (Nat.zero_le m)
      exact ⟨(congr_fun h1.1 i).trans (by simp [extChain, seqM, hkn, i]),
        (congr_fun h1.2 i).trans (by simp [extChain, seqN, hkn, i])⟩
    · have hle : k - n₀ + 1 ≤ m := by omega
      have hn : n₀ + (k - n₀) + 1 = n₀ + (k - n₀ + 1) := by omega
      have hi : (⟨k, hk⟩ : Fin (n₀ + m)) =
          Fin.castLE (Nat.add_le_add_left hle n₀)
            (Fin.cast hn (Fin.last (n₀ + (k - n₀)))) := by
        ext; simp; omega
      have hcast := extChain_castLE step p₀ hle; rw [hi]; refine ⟨?_, ?_⟩
      · simpa [seqM, hkn, show k - n₀ + 1 = (k - n₀).succ from rfl] using
          congr_fun hcast.1 (Fin.cast hn (Fin.last (n₀ + (k - n₀))))
      · simpa [seqN, hkn] using congr_fun hcast.2 (Fin.cast hn (Fin.last (n₀ + (k - n₀))))
  obtain ⟨f, hf⟩ := elemEmbedding_of_seq seqM seqN hsurj fun r idx ↦ by
    let m := Finset.univ.sup idx + 1
    have hgm : ∀ j : Fin r, idx j < n₀ + m := fun j ↦
      Nat.lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) (by omega)
    exact elemEquivOnTuples_relabel (extChain_elem step hp₀ hstep m)
      (fun j ↦ ⟨idx j, hgm j⟩)
      (funext fun j ↦ (hat (hgm j)).1) (funext fun j ↦ (hat (hgm j)).2)
  exact ⟨f, fun i ↦ by simpa [seqM, seqN, i.2] using hf i.1, fun k ↦ by
    have h1 := hf (n₀ + k); dsimp only [seqM, seqN] at h1
    have hnot : ¬ n₀ + k < n₀ := by omega
    simp only [hnot, ↓reduceDIte] at h1
    rwa [Nat.add_sub_cancel_left] at h1⟩

/-- **Universality of $\aleph_0$-Saturated Models (Tuple-Preserving Form)**: any countable
`L`-structure `M` elementarily embeds into any $\aleph_0$-saturated `L`-structure `N` elementarily
equivalent to `M`, extending any elementary equivalence of finite tuples `a : Fin n → M` and
`b : Fin n → N`. -/
theorem countable_isLambdaSaturated_aleph0_exists_embedding_comp_eq {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M]
    (hsat : L.IsLambdaSaturated N ℵ₀) (hMN : M ≅[L] N) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (hab : L.ElementarilyEquivalentOnTuples a b) :
    ∃ f : M ↪ₑ[L] N, f ∘ a = b := by
  classical
  rcases isEmpty_or_nonempty M with hemp | _
  · obtain ⟨f⟩ := elementaryEmbedding_of_isEmpty hemp hMN
    exact ⟨f, funext fun i ↦ (hemp.false (a i)).elim⟩
  · have _ : Nonempty N := hMN.nonempty
    obtain ⟨enum, henum⟩ := exists_surjective_nat M
    let step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N := fun m p ↦ (enum (m - n),
      if h : L.ElementarilyEquivalentOnTuples p.1 p.2
      then (exists_snoc_extend_finite hsat p.2 p.1 h.symm (enum (m - n))).choose
      else Classical.arbitrary N)
    obtain ⟨f, ha, _⟩ := elemEmbedding_of_extChain step (n₀ := n) (p₀ := (a, b)) hab
      (fun m p hp ↦ by
        dsimp only [step]; split_ifs
        exact (exists_snoc_extend_finite hsat p.2 p.1 hp.symm (enum (m - n))).choose_spec.symm)
      fun x ↦ let ⟨k, hk⟩ := henum x; ⟨n + k, by
        have hnk : ¬ n + k < n := by omega
        simp [extChain, step, hnk, hk]⟩
    exact ⟨f, funext ha⟩

/-- **Universality of Countable $\aleph_0$-Saturated Models**: every countable `L`-structure `M`
elementarily embeds into any $\aleph_0$-saturated `L`-structure `N` elementarily equivalent
to `M`. -/
theorem countable_isLambdaSaturated_aleph0_universal {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M]
    (hsat : L.IsLambdaSaturated N ℵ₀) (hMN : M ≅[L] N) : Nonempty (M ↪ₑ[L] N) :=
  let ⟨f, _⟩ := countable_isLambdaSaturated_aleph0_exists_embedding_comp_eq hsat hMN
    ((elementarilyEquivalentOnTuples_of_isEmpty_iff
      (Fin.elim0 : Fin 0 → M) Fin.elim0).mpr hMN)
  ⟨f⟩

/-- **Universality of Countable $\omega$-Saturated Models**: every countable `L`-structure `M`
elementarily embeds into any $\omega$-saturated `L`-structure `N` elementarily equivalent
to `M`. -/
theorem countable_isOmegaSaturated_universal {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M]
    (hsat : L.IsOmegaSaturated N) (hMN : M ≅[L] N) : Nonempty (M ↪ₑ[L] N) :=
  countable_isLambdaSaturated_aleph0_universal
    (isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp hsat) hMN

/-- **Uniqueness of Countable $\aleph_0$-Saturated Models**: over an arbitrary language `L`, any two
countable elementarily equivalent $\aleph_0$-saturated structures `M` and `N` (in arbitrary
universes) are isomorphic. -/
theorem countable_isLambdaSaturated_aleph0_unique {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hsatM : L.IsLambdaSaturated M ℵ₀) (hsatN : L.IsLambdaSaturated N ℵ₀)
    (hMN : M ≅[L] N) :
    Nonempty (M ≃[L] N) := by
  classical
  rcases isEmpty_or_nonempty M with hemp | _
  · have _ : IsEmpty N := not_nonempty_iff.mp fun _ ↦ hemp.false hMN.symm.nonempty.some
    obtain ⟨f⟩ := elementaryEmbedding_of_isEmpty hemp hMN
    exact ⟨{ toEquiv := _root_.Equiv.equivOfIsEmpty M N
             map_fun' := @fun _ g x ↦ (hemp.false (Structure.funMap g x)).elim
             map_rel' := @fun _ R x ↦ by
               rw [← show f ∘ x = ((_root_.Equiv.equivOfIsEmpty M N).toFun ∘ x) from
                 funext fun i ↦ (hemp.false (x i)).elim]
               exact f.map_rel R x }⟩
  · have _ : Nonempty N := hMN.nonempty
    obtain ⟨enumM, henumM⟩ := exists_surjective_nat M
    obtain ⟨enumN, henumN⟩ := exists_surjective_nat N
    let step : ∀ m : ℕ, (Fin m → M) × (Fin m → N) → M × N := fun m p ↦
      if h : L.ElementarilyEquivalentOnTuples p.1 p.2 then
        if m % 2 = 0 then (enumM (m / 2),
          (exists_snoc_extend_finite hsatN p.2 p.1 h.symm (enumM (m / 2))).choose)
        else
          ((exists_snoc_extend_finite hsatM p.1 p.2 h (enumN (m / 2))).choose, enumN (m / 2))
      else (enumM 0, enumN 0)
    have hp₀ : L.ElementarilyEquivalentOnTuples (Fin.elim0 : Fin 0 → M) Fin.elim0 :=
      (elementarilyEquivalentOnTuples_of_isEmpty_iff _ _).mpr hMN
    have hstep : ∀ m p, L.ElementarilyEquivalentOnTuples p.1 p.2 →
        L.ElementarilyEquivalentOnTuples (Fin.snoc p.1 (step m p).1)
          (Fin.snoc p.2 (step m p).2) := by
      intro m p hp; dsimp only [step]; split_ifs
      · exact (exists_snoc_extend_finite hsatN p.2 p.1 hp.symm (enumM (m / 2))).choose_spec.symm
      · exact (exists_snoc_extend_finite hsatM p.1 p.2 hp (enumN (m / 2))).choose_spec
    have helem := extChain_elem step (n₀ := 0) (p₀ := (Fin.elim0, Fin.elim0)) hp₀ hstep
    have hsucc_l : ∀ k : ℕ,
        (extChain step (Fin.elim0, Fin.elim0) (k + 1)).1 (Fin.last (0 + k)) =
          (step (0 + k) (extChain step (Fin.elim0, Fin.elim0) k)).1 := fun _ ↦ by
      dsimp only [extChain]; exact Fin.snoc_last _ _
    have hsucc_r : ∀ k : ℕ,
        (extChain step (Fin.elim0, Fin.elim0) (k + 1)).2 (Fin.last (0 + k)) =
          (step (0 + k) (extChain step (Fin.elim0, Fin.elim0) k)).2 := fun _ ↦ by
      dsimp only [extChain]; exact Fin.snoc_last _ _
    obtain ⟨f, _, hlast⟩ :=
      elemEmbedding_of_extChain step (n₀ := 0) (p₀ := (Fin.elim0, Fin.elim0))
        hp₀ hstep fun x ↦ by
      obtain ⟨k, hk⟩ := henumM x; refine ⟨2 * k, ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
      rw [hsucc_l (2 * k)]; dsimp only [step]; split_ifs with h1 h2
      · rw [show (0 + 2 * k) / 2 = k by omega, hk]
      · omega
      · exact absurd (helem (2 * k)) h1
    have hfsurj : Function.Surjective f := fun y ↦ by
      obtain ⟨k, hk⟩ := henumN y
      refine ⟨(extChain step (Fin.elim0, Fin.elim0) (2 * k + 2)).1
        (Fin.last (0 + (2 * k + 1))), (hlast (2 * k + 1)).trans ?_⟩
      rw [hsucc_r (2 * k + 1)]; dsimp only [step]; split_ifs with h1 h2
      · omega
      · rw [show (0 + (2 * k + 1)) / 2 = k by omega, hk]
      · exact absurd (helem (2 * k + 1)) h1
    exact ⟨{ toEquiv := _root_.Equiv.ofBijective f ⟨f.injective, hfsurj⟩
             map_fun' := f.map_fun, map_rel' := f.map_rel }⟩

/-- **Uniqueness of Countable $\omega$-Saturated Models**: over an arbitrary language `L`, any two
countable elementarily equivalent $\omega$-saturated structures `M` and `N` (in arbitrary
universes) are isomorphic. -/
theorem countable_isOmegaSaturated_unique {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hsatM : L.IsOmegaSaturated M) (hsatN : L.IsOmegaSaturated N) (hMN : M ≅[L] N) :
    Nonempty (M ≃[L] N) :=
  countable_isLambdaSaturated_aleph0_unique
    (isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp hsatM)
    (isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp hsatN) hMN

/-- Positive non-degenerate witness for `IsWeaklySaturated`: `ℕ` is weakly saturated over
`Language.empty.infiniteTheory`. -/
theorem isWeaklySaturated_empty_infiniteTheory_nat :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    IsWeaklySaturated Language.empty.infiniteTheory ℕ := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  dsimp only
  intro n p
  obtain ⟨M, b, rfl⟩ := Language.empty.infiniteTheory.exists_modelType_is_realized_in p
  have _ : Infinite M := (@FirstOrder.Language.model_infiniteTheory_iff Language.empty M _).mp
    M.is_model
  have hrange_le : Cardinal.lift.{0, 0} #(Set.range b) ≤ Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) :=
    by simp
  have hcardL : Cardinal.lift.{0, 0} Language.empty.card ≤
      Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) := by
    simp [Language.card]
  obtain ⟨S, hsub, hScard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq
    Language.empty (Set.range b) (ℵ₀ : Cardinal.{0}) le_rfl hrange_le hcardL (by simp)
  have hS_nat : #S = #ℕ := by simpa [Cardinal.mk_nat] using hScard
  obtain ⟨e⟩ := Cardinal.eq.mp hS_nat
  let eL : S ≃[Language.empty] ℕ :=
    { toEquiv := e
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun r _ ↦ Empty.elim r }
  let bS : Fin n → S := fun i ↦ ⟨b i, hsub ⟨i, rfl⟩⟩
  refine ⟨e ∘ bS, SetLike.ext fun σ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  have h1 := eL.toElementaryEmbedding.map_formula φ bS
  have h2 := S.subtype.map_formula φ bS
  have hcomp : (S.subtype : S → M) ∘ bS = b := rfl
  rw [hcomp] at h2
  exact h1.trans h2.symm

/-- Negative non-degenerate witness for `IsWeaklySaturated`: over `Language.constantsOn ℕ` with the
standard interpretation on `ℕ`, `ℕ` is not weakly saturated over its complete theory (it omits the
non-isolated type `{x ≠ c_k | k ∈ ℕ}`). -/
theorem not_isWeaklySaturated_constantsOn_nat :
    let _ : (Language.constantsOn ℕ).Structure ℕ := Language.constantsOn.structure id
    ¬ IsWeaklySaturated ((Language.constantsOn ℕ).completeTheory ℕ) ℕ := by
  let _ : (Language.constantsOn ℕ).Structure ℕ := Language.constantsOn.structure id
  let L := Language.constantsOn ℕ
  let T := L.completeTheory ℕ
  dsimp only
  intro hws
  let neqForm (k : ℕ) : L.Formula (Fin 1) :=
    ∼((Term.var (0 : Fin 1)).equal (Term.func (L := L) (l := 0) k Fin.elim0))
  let neqSent (k : ℕ) : L[[Fin 1]].Sentence := Formula.equivSentence (neqForm k)
  have hreal_neq : ∀ (a : Fin 1 → ℕ) (k : ℕ),
      (let _ : (Language.constantsOn (Fin 1)).Structure ℕ := Language.constantsOn.structure a
       ℕ ⊨ neqSent k) ↔ a 0 ≠ k := fun a k ↦ by
    let _ : (Language.constantsOn (Fin 1)).Structure ℕ := Language.constantsOn.structure a
    have hr := Formula.realize_equivSentence (L := L) (M := ℕ) (φ := neqForm k)
    change (ℕ ⊨ Formula.equivSentence (neqForm k)) ↔ a 0 ≠ k
    rw [hr]
    simp only [neqForm, Formula.Realize, BoundedFormula.realize_not, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var]
    rfl
  let T' : L[[Fin 1]].Theory :=
    (L.lhomWithConstants (Fin 1)).onTheory T ∪ Set.range neqSent
  have hT'_sat : T'.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    classical
    let ks : Finset ℕ := F.biUnion fun σ ↦
      if h : ∃ k : ℕ, neqSent k = σ then {Classical.choose h} else ∅
    let N : ℕ := ks.sup id + 1
    let _ : (Language.constantsOn (Fin 1)).Structure ℕ := Language.constantsOn.structure fun _ ↦ N
    have hF_mod : ℕ ⊨ (F : L[[Fin 1]].Theory) := Theory.Model.mk fun σ hσ ↦ by
      rcases hF hσ with ⟨τ, hτ, rfl⟩ | ⟨k, rfl⟩
      · exact (LHom.realize_onSentence ℕ (L.lhomWithConstants (Fin 1)) τ).mpr hτ
      · have hk_mem : k ∈ ks := by
          refine Finset.mem_biUnion.mpr ⟨neqSent k, hσ, ?_⟩
          have hex : ∃ m : ℕ, neqSent m = neqSent k := ⟨k, rfl⟩
          rw [dite_eq_left hex, Finset.mem_singleton]
          have heq := Classical.choose_spec hex
          by_contra hne
          have h1 := (hreal_neq (fun _ ↦ k) (Classical.choose hex)).mpr hne
          rw [heq] at h1
          exact (hreal_neq (fun _ ↦ k) k).mp h1 rfl
        have hlt : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk_mem)
        exact (hreal_neq (fun _ ↦ N) k).mpr (Nat.ne_of_gt hlt)
    exact ⟨Theory.ModelType.of (F : L[[Fin 1]].Theory) ℕ⟩
  obtain ⟨M⟩ := hT'_sat
  have hM_T : M ⊨ (L.lhomWithConstants (Fin 1)).onTheory T :=
    Theory.Model.mono M.is_model Set.subset_union_left
  let p : T.CompleteType (Fin 1) :=
    ⟨L[[Fin 1]].completeTheory M,
      fun σ hσ ↦ hM_T.realize_of_mem σ hσ,
      completeTheory.isMaximal L[[Fin 1]] M⟩
  obtain ⟨a, ha⟩ := hws 1 p
  have hneq_mem : neqSent (a 0) ∈ p :=
    M.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨a 0, rfl⟩)
  rw [← ha] at hneq_mem
  exact (hreal_neq a (a 0)).mp hneq_mem rfl

end SmallTheoriesAndSaturation

end PaperLib.ModelTheory.GrothendieckKeislerVaught
