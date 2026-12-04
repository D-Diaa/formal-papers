/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.TypeSpace.CantorBendixsonPrimeVaught.CantorBendixsonTypes

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import PaperLib.ModelTheory.Stability.Categoricity.Defs
import PaperLib.ModelTheory.TypeSpace.StoneIsolation
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.ElementaryChain
import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import PaperLib.ModelTheory.Saturation.SpecialModel
import PaperLib.ModelTheory.Saturation.SpecialMorphism
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.LanguageMap
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Types
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Basic
import TauCeti.ModelTheory.Semantics

/-!
# Vaught's Atomic and Prime Model Theorem, Countable Saturation, and Vaught's Never-Two Theorem

Develops Vaught's countable-model theorems on top of `CantorBendixsonTypes` under standard Lean
axioms, together with positive and negative sharpness witnesses.

## Main results

All declarations lie in `PaperLib.ModelTheory.MorleyKPTValued`:

- `vaught_atomicPrimeModel_exists_unique`: Vaught's atomic and prime model characterization,
  uniqueness, and existence criterion (primality and atomicity stated unbundled via `M ↪ₑ[L] N`
  and `L.BoundedFormula Empty n`).
- `exists_countable_saturated_model_of_isSmall` and
  `nonempty_equiv_of_countable_isLambdaSaturated_aleph0`: existence and uniqueness of countable
  $\aleph_0$-saturated models of small complete theories.
- `forall_countable_completeType_of_isomorphismSpectrum_aleph0_lt_continuum`: sub-continuum
  countable isomorphism spectrum implies smallness.
- `vaught_neverTwoCountableModels_preliminary` and
  `cantorBendixson_scattered_prime_and_saturated_of_small`: Vaught's never-two theorem
  $I(T, \aleph_0) \ne 2$ and synthesis for small theories.
- `stoneCBRank_empty_fin_two`, `empty_infiniteTheory_scattered_prime_saturated`, and
  `not_isScatteredSpace_natPredicate_set_nat`: positive and negative sharpness witnesses.

## References

- R. L. Vaught, *Denumerable models of complete theories*, in *Infinitistic Methods*, 1961.
- D. Marker, *Model Theory: An Introduction*, Springer, 2002.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012.
- C. C. Chang and H. J. Keisler, *Model Theory*, North-Holland, 1966.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid carrierModelEquivOfEquiv
   isomorphismSpectrum isomorphismSpectrum_def card_carrierModelClasses_eq_isomorphismSpectrum
   isomorphismSpectrum_pos_iff_exists_structure
   isomorphismSpectrum_empty_infiniteTheory_of_aleph0_le)
open Set TopologicalSpace
open scoped Cardinal Topology

universe u v w w₁ w₂

namespace PaperLib.ModelTheory.MorleyKPTValued

/-! ### Private Categoricity, Atomic, and Omitting-Types Helpers -/

section PrivateHelpers

private abbrev IsAtomicStruc (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
    φ.Realize Empty.elim a ∧
    ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls

private abbrev IsPrimeStruc {L : Language.{u, v}} (T : L.Theory) (M : Type w)
    [L.Structure M] : Prop :=
  Nonempty M ∧ M ⊨ T ∧
    ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)

private lemma countable_functions_of_symbols {L : Language.{u, v}} [Countable L.Symbols] :
    Countable (Σ l, L.Functions l) :=
  Function.Injective.countable (f := (Sum.inl : (Σ l, L.Functions l) → L.Symbols))
    fun _ _ h ↦ Sum.inl.inj h

private lemma countable_relations_of_symbols {L : Language.{u, v}} [Countable L.Symbols] :
    Countable (Σ l, L.Relations l) :=
  Function.Injective.countable (f := (Sum.inr : (Σ l, L.Relations l) → L.Symbols))
    fun _ _ h ↦ Sum.inr.inj h

private lemma realize_exs_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula Empty n} : M ⊨ φ.exs ↔ ∃ a : Fin n → M, φ.Realize Empty.elim a := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_exs]

private lemma realize_alls_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula Empty n} : M ⊨ φ.alls ↔ ∀ a : Fin n → M, φ.Realize Empty.elim a := by
  simp [Sentence.realize_alls]

private lemma elementarilyEquivalent_of_isComplete {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr fun σ ↦ by
    rw [hT.realize_sentence_iff σ M, hT.realize_sentence_iff σ N]

private lemma finite_completeType_of_forall_isIsolated {L : Language.{u, v}} {T : L.Theory}
    {α : Type w}
    (h : ∀ p : T.CompleteType α,
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p) :
    Finite (T.CompleteType α) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : T.CompleteType α ↦ ({p} : Set (T.CompleteType α)))
    (fun p ↦ PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton.mp
      (h p))
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Set.mem_singleton p⟩)
  refine Finite.of_surjective (fun q : s ↦ q.1) fun q ↦ ?_; have hq := hs (Set.mem_univ q)
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hq
  obtain ⟨_, hps, rfl⟩ := hq; exact ⟨⟨q, hps⟩, rfl⟩

private lemma finite_completeType_of_finite_model {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) (M : Type*) [L.Structure M] [Finite M] [Nonempty M] [M ⊨ T] (n : ℕ) :
    Finite (T.CompleteType (Fin n)) := by
  refine Finite.of_surjective (fun a : Fin n → M ↦ T.typeOf a) fun p ↦ ?_
  obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨e⟩ := PaperLib.FirstOrder.Language.ElementarilyEquivalent.nonempty_equiv_of_finite
    (elementarilyEquivalent_of_isComplete hT M N)
  refine ⟨e.symm ∘ v, SetLike.ext fun σ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf]
  exact e.symm.toElementaryEmbedding.map_formula ψ v

private lemma isAtomic_of_emb {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : N ↪ₑ[L] M) (hM : IsAtomicStruc L M) :
    IsAtomicStruc L N := fun n a ↦ by
  obtain ⟨φ, hφfa, hiso⟩ := hM n (f ∘ a)
  refine ⟨φ, by rwa [← f.map_boundedFormula φ Empty.elim a,
    Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim], fun ψ hψa ↦
    (f.map_sentence _).mpr (hiso ψ (by rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → N))
      Empty.elim, f.map_boundedFormula ψ Empty.elim a]))⟩

private lemma equiv_isAtomic_iff {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : IsAtomicStruc L M ↔ IsAtomicStruc L N :=
  ⟨isAtomic_of_emb e.symm.toElementaryEmbedding, isAtomic_of_emb e.toElementaryEmbedding⟩

private lemma isAtomic_iff_exists_isAtomFormula {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicStruc L M ↔ ∀ (n : ℕ) (a : Fin n → M),
      ∃ θ : L.BoundedFormula Empty n,
        PaperLib.FirstOrder.Language.Theory.IsAtomFormula T θ ∧ θ.Realize Empty.elim a := by
  refine forall₂_congr fun n a ↦ ⟨fun ⟨φ, hφa, hiso⟩ ↦ ?_, fun ⟨θ, hθ, hθa⟩ ↦ ?_⟩
  · have _ : M ⊨ insert φ.exs T :=
      Theory.model_insert_iff.mpr ⟨realize_exs_iff.mpr ⟨a, hφa⟩, ‹M ⊨ T›⟩
    refine ⟨φ, PaperLib.FirstOrder.Language.Theory.isAtomFormula_iff.mpr
      ⟨Theory.Model.isSatisfiable M, fun ψ ↦ ?_⟩, hφa⟩
    by_cases hψa : ψ.Realize Empty.elim a
    · exact Or.inl ((hT.realize_sentence_iff _ M).mp (hiso ψ hψa))
    · exact Or.inr
        ((hT.realize_sentence_iff _ M).mp (hiso ψ.not (BoundedFormula.realize_not.mpr hψa)))
  · obtain ⟨_, hdec⟩ := PaperLib.FirstOrder.Language.Theory.isAtomFormula_iff.mp hθ
    refine ⟨θ, hθa, fun ψ hψa ↦ ?_⟩; rcases hdec ψ with h1 | h2
    · exact h1.realize_sentence M
    · exact absurd hψa (BoundedFormula.realize_not.mp
        (BoundedFormula.realize_imp.mp (realize_alls_iff.mp (h2.realize_sentence M) a) hθa))

private lemma isAtomic_iff_typeOf_isIsolated {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsAtomicStruc L M ↔ ∀ (n : ℕ) (a : Fin n → M),
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated (T.typeOf a) := by
  rw [isAtomic_iff_exists_isAtomFormula hT]; refine forall₂_congr fun n a ↦ ?_
  rw [PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_fin_iff_exists_isAtomFormula]
  exact exists_congr fun θ ↦ and_congr_right fun _ ↦
    (PaperLib.FirstOrder.Language.Theory.CompleteType.mem_typeOf_toFinSentence θ a).symm

private lemma isAtomic_exists_snoc {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hM : IsAtomicStruc L M) (hMN : M ≅[L] N)
    {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    (x : M) :
    ∃ y : N, ∀ ψ : L.BoundedFormula Empty (n + 1),
      ψ.Realize Empty.elim (Fin.snoc a x) ↔ ψ.Realize Empty.elim (Fin.snoc b y) := by
  obtain ⟨φ, hφax, hiso⟩ := hM (n + 1) (Fin.snoc a x)
  obtain ⟨y, hφby⟩ := BoundedFormula.realize_ex.mp
    ((hab φ.ex).mp (BoundedFormula.realize_ex.mpr ⟨x, hφax⟩))
  refine ⟨y, fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩⟩
  · exact BoundedFormula.realize_imp.mp
      (realize_alls_iff.mp ((elementarilyEquivalent_iff.mp hMN _).mp (hiso ψ hψ)) _) hφby
  · by_contra hnot
    exact BoundedFormula.realize_not.mp (BoundedFormula.realize_imp.mp (realize_alls_iff.mp
      ((elementarilyEquivalent_iff.mp hMN _).mp (hiso ψ.not (BoundedFormula.realize_not.mpr hnot)))
      _) hφby) hψ

private lemma realize_zero_iff_sentence {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hMN : M ≅[L] N) (φ : L.BoundedFormula Empty 0) :
    φ.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔
      φ.Realize (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N) := by
  rw [Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M),
    Formula.boundedFormula_realize_eq_realize φ (Empty.elim : Empty → N) (Fin.elim0 : Fin 0 → N),
    Subsingleton.elim (Empty.elim : Empty → M) default,
    Subsingleton.elim (Empty.elim : Empty → N) default]; exact elementarilyEquivalent_iff.mp hMN φ

private noncomputable def forthChain {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hM : IsAtomicStruc L M) (hMN : M ≅[L] N) (enum : ℕ → M) :
    ∀ m : ℕ, { p : (Fin m → M) × (Fin m → N) //
      ∀ φ : L.BoundedFormula Empty m, φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2 }
  | 0 => ⟨(Fin.elim0, Fin.elim0), realize_zero_iff_sentence hMN⟩
  | m + 1 =>
    let prev := forthChain hM hMN enum m; let hex := isAtomic_exists_snoc hM hMN prev.2 (enum m)
    ⟨(Fin.snoc prev.1.1 (enum m), Fin.snoc prev.1.2 (Classical.choose hex)),
      Classical.choose_spec hex⟩

private lemma forthChain_at {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hM : IsAtomicStruc L M) (hMN : M ≅[L] N) (enum : ℕ → M) :
    ∀ {m k : ℕ} (hk : k < m),
      ((forthChain hM hMN enum m).1.1 ⟨k, hk⟩ = enum k) ∧
      ((forthChain hM hMN enum m).1.2 ⟨k, hk⟩ = (forthChain hM hMN enum (k + 1)).1.2 (Fin.last k))
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | m + 1, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · obtain ⟨h1, h2⟩ := forthChain_at hM hMN enum hlt
      have hcast : (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hlt⟩ : Fin m).castSucc := rfl
      refine ⟨?_, ?_⟩ <;> rw [hcast] <;> simp only [forthChain, Fin.snoc_castSucc]; exacts [h1, h2]
    · exact ⟨by change (forthChain hM hMN enum (k + 1)).1.1 (Fin.last k) = _; simp [forthChain],
        rfl⟩

private def emb_of_seq_elem {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (toFun : M → N)
    (hmatch : ∀ {r} (x : Fin r → M), ∃ m, ∃ (p : Fin m → M) (q : Fin m → N) (idx : Fin r → Fin m),
      p ∘ idx = x ∧ q ∘ idx = toFun ∘ x ∧
      (∀ φ : L.BoundedFormula Empty m, φ.Realize Empty.elim p ↔ φ.Realize Empty.elim q)) :
    M ↪ₑ[L] N := ⟨toFun, fun {r} φ x ↦ by
  obtain ⟨m, p, q, idx, hp, hq, hiff⟩ := hmatch x
  let ψ : L.BoundedFormula Empty (m + 0) := BoundedFormula.relabel (Sum.inr ∘ idx) φ
  have hM : ψ.Realize Empty.elim p ↔ φ.Realize x := by
    rw [BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id,
      Formula.Realize, Subsingleton.elim (p ∘ Fin.natAdd m (m := 0)) default,
      show Sum.elim Empty.elim p ∘ (Sum.inr ∘ idx) = x from hp]
  have hN : ψ.Realize Empty.elim q ↔ φ.Realize (toFun ∘ x) := by
    rw [BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id,
      Formula.Realize, Subsingleton.elim (q ∘ Fin.natAdd m (m := 0)) default,
      show Sum.elim Empty.elim q ∘ (Sum.inr ∘ idx) = toFun ∘ x from hq]
  exact hN.symm.trans ((hiff ψ).symm.trans hM)⟩

private lemma isAtomic_nonempty_elementaryEmbedding {L : Language.{u, v}}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] [Countable M] [Nonempty M]
    (hM : IsAtomicStruc L M) (hMN : M ≅[L] N) : Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat M; let ch := forthChain hM hMN enum
  refine ⟨emb_of_seq_elem
    (fun x ↦ (ch (Classical.choose (henum x) + 1)).1.2 (Fin.last (Classical.choose (henum x))))
    fun {r} x ↦ ?_⟩
  let g : Fin r → ℕ := fun j ↦ Classical.choose (henum (x j))
  let m := (Finset.univ.image g).sup id + 1
  have hgm : ∀ j : Fin r, g j < m := fun j ↦ Nat.lt_succ_of_le
    (Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ j)))
  exact ⟨m, (ch m).1.1, (ch m).1.2, fun j ↦ ⟨g j, hgm j⟩,
    funext fun j ↦ ((forthChain_at hM hMN enum (hgm j)).1).trans
      (Classical.choose_spec (henum (x j))),
    funext fun j ↦ (forthChain_at hM hMN enum (hgm j)).2, (ch m).2⟩

private noncomputable def bfAtomChain {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hM : IsAtomicStruc L M) (hN : IsAtomicStruc L N)
    (hMN : M ≅[L] N) (enumM : ℕ → M) (enumN : ℕ → N) :
    ∀ n : ℕ, { p : (Fin (2 * n) → M) × (Fin (2 * n) → N) //
      ∀ φ : L.BoundedFormula Empty (2 * n), φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2 }
  | 0 => ⟨(Fin.elim0, Fin.elim0), realize_zero_iff_sentence hMN⟩
  | n + 1 =>
    let prev := bfAtomChain hM hN hMN enumM enumN n
    let hex1 := isAtomic_exists_snoc hM hMN prev.2 (enumM n)
    let hex2 := isAtomic_exists_snoc hN hMN.symm
      (fun ψ ↦ (Classical.choose_spec hex1 ψ).symm) (enumN n)
    ⟨(Fin.snoc (Fin.snoc prev.1.1 (enumM n)) (Classical.choose hex2),
      Fin.snoc (Fin.snoc prev.1.2 (Classical.choose hex1)) (enumN n)),
      fun ψ ↦ (Classical.choose_spec hex2 ψ).symm⟩

private lemma bfAtomChain_at {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hM : IsAtomicStruc L M) (hN : IsAtomicStruc L N)
    (hMN : M ≅[L] N) (enumM : ℕ → M) (enumN : ℕ → N) :
    ∀ {m n : ℕ} (_ : m ≤ n) (i : ℕ) (hi : i < 2 * m),
      ((bfAtomChain hM hN hMN enumM enumN n).1.1 ⟨i, by omega⟩ =
        (bfAtomChain hM hN hMN enumM enumN m).1.1 ⟨i, hi⟩) ∧
      ((bfAtomChain hM hN hMN enumM enumN n).1.2 ⟨i, by omega⟩ =
        (bfAtomChain hM hN hMN enumM enumN m).1.2 ⟨i, hi⟩)
  | m, 0, hm, _, _ => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact ⟨rfl, rfl⟩
  | m, n + 1, hm, i, hi => by
    rcases Nat.of_le_succ hm with hle | rfl
    · obtain ⟨h1, h2⟩ := bfAtomChain_at hM hN hMN enumM enumN hle i hi
      have hcast : (⟨i, by omega⟩ : Fin (2 * (n + 1))) =
          ((⟨i, by omega⟩ : Fin (2 * n)).castSucc).castSucc := rfl
      refine ⟨?_, ?_⟩ <;> rw [hcast] <;> simp only [bfAtomChain, Fin.snoc_castSucc]; exacts [h1, h2]
    · exact ⟨rfl, rfl⟩

private lemma isAtomic_nonempty_equiv {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    (hM : IsAtomicStruc L M) (hN : IsAtomicStruc L N) (hMN : M ≅[L] N) : Nonempty (M ≃[L] N) := by
  obtain ⟨enumM, henumM⟩ := exists_surjective_nat M
  obtain ⟨enumN, henumN⟩ := exists_surjective_nat N
  let ch := bfAtomChain hM hN hMN enumM enumN
  let seqM : ℕ → M := fun k ↦ (ch (k + 1)).1.1 ⟨k, by omega⟩
  let seqN : ℕ → N := fun k ↦ (ch (k + 1)).1.2 ⟨k, by omega⟩
  have hat : ∀ {n} (i : Fin (2 * n)), (ch n).1.1 i = seqM i.1 ∧ (ch n).1.2 i = seqN i.1 :=
    fun {n} i ↦ by
      by_cases hle : i.1 + 1 ≤ n
      · exact bfAtomChain_at hM hN hMN enumM enumN hle i.1 (by omega)
      · have h := bfAtomChain_at hM hN hMN enumM enumN (by omega : n ≤ i.1 + 1) i.1 i.2
        exact ⟨h.1.symm, h.2.symm⟩
  have hsurjM : Function.Surjective seqM := fun x ↦ by
    obtain ⟨k, rfl⟩ := henumM x; let i : Fin (2 * (k + 1)) := (Fin.last (2 * k)).castSucc
    exact ⟨i.1, (hat i).1.symm.trans (by simp [ch, bfAtomChain, i])⟩
  have hsurjN : Function.Surjective seqN := fun y ↦ by
    obtain ⟨k, rfl⟩ := henumN y; let i : Fin (2 * (k + 1)) := Fin.last (2 * k + 1)
    exact ⟨i.1, (hat i).2.symm.trans (by simp [ch, bfAtomChain, i])⟩
  let toFun : M → N := fun x ↦ seqN (Classical.choose (hsurjM x))
  let eEmb : M ↪ₑ[L] N := emb_of_seq_elem toFun fun {r} x ↦ by
    let g : Fin r → ℕ := fun j ↦ Classical.choose (hsurjM (x j))
    let m := (Finset.univ.image g).sup id + 1
    have hgm : ∀ j : Fin r, g j < 2 * m := fun j ↦ by
      have hle : g j ≤ (Finset.univ.image g).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ j))
      omega
    exact ⟨2 * m, (ch m).1.1, (ch m).1.2, fun j ↦ ⟨g j, hgm j⟩,
      funext fun j ↦ (hat ⟨g j, hgm j⟩).1.trans (Classical.choose_spec (hsurjM (x j))),
      funext fun j ↦ (hat ⟨g j, hgm j⟩).2, (ch m).2⟩
  have hsurj : Function.Surjective eEmb := fun y ↦ by
    obtain ⟨k, rfl⟩ := hsurjN y; refine ⟨seqM k, ?_⟩
    let k' := Classical.choose (hsurjM (seqM k)); let m := max k k' + 1
    have hM_eq : (ch m).1.1 ⟨k', by omega⟩ = (ch m).1.1 ⟨k, by omega⟩ :=
      (hat ⟨k', by omega⟩).1.trans
        ((Classical.choose_spec (hsurjM (seqM k))).trans (hat ⟨k, by omega⟩).1.symm)
    have hN_eq : (ch m).1.2 ⟨k', by omega⟩ = (ch m).1.2 ⟨k, by omega⟩ := by
      have h1 := (ch m).2 ((Term.var (Sum.inr ⟨k', by omega⟩)).bdEqual
        (Term.var (Sum.inr ⟨k, by omega⟩)))
      simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at h1
      exact h1.mp hM_eq
    change seqN k' = seqN k
    exact (hat ⟨k', by omega⟩).2.symm.trans (hN_eq.trans (hat ⟨k, by omega⟩).2)
  exact ⟨{
    toEquiv := Equiv.ofBijective eEmb ⟨eEmb.injective, hsurj⟩
    map_fun' := eEmb.map_fun, map_rel' := eEmb.map_rel }⟩

private lemma boundedFormula_realize_congr_freeVarFinset {L : Language.{u, v}} {α : Type*}
    [DecidableEq α] {M : Type w₁} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) {v v' : α → M}
      (_ : Set.EqOn v v' φ.freeVarFinset) (xs : Fin n → M), φ.Realize v xs ↔ φ.Realize v' xs
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, v', h, xs => by
    simp only [BoundedFormula.freeVarFinset, Finset.coe_union, Set.eqOn_union] at h
    exact congrArg₂ (· = ·) (Term.realize_congr_varFinsetLeft h.1 xs)
      (Term.realize_congr_varFinsetLeft h.2 xs) |>.to_iff
  | _, .rel R ts, v, v', h, xs => by
    simp only [BoundedFormula.freeVarFinset, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_univ, Set.iUnion_true] at h
    have hfun : (fun i ↦ (ts i).realize (Sum.elim v xs)) =
        fun i ↦ (ts i).realize (Sum.elim v' xs) := funext fun i ↦
      Term.realize_congr_varFinsetLeft
        (h.mono (Set.subset_iUnion (fun j ↦ ((ts j).varFinsetLeft : Set α)) i)) xs
    change Structure.RelMap R _ ↔ Structure.RelMap R _; rw [hfun]
  | _, .imp φ ψ, v, v', h, xs => by
    simp only [BoundedFormula.freeVarFinset, Finset.coe_union, Set.eqOn_union] at h
    exact imp_congr (boundedFormula_realize_congr_freeVarFinset φ h.1 xs)
      (boundedFormula_realize_congr_freeVarFinset ψ h.2 xs)
  | _, .all φ, v, v', h, xs =>
    forall_congr' fun x ↦ boundedFormula_realize_congr_freeVarFinset φ h (Fin.snoc xs x)

private lemma false_of_satisfiable_and_models_imp_not {L : Language.{u, v}} {T : L.Theory}
    {n : ℕ} {φ : L.BoundedFormula Empty n} (hsat : (insert φ.exs T).IsSatisfiable)
    (hall : T ⊨ᵇ (φ.imp φ.not).alls) : False := by
  obtain ⟨P⟩ := hsat; have hP := Theory.model_insert_iff.mp P.is_model; have : P ⊨ T := hP.2
  obtain ⟨b, hb⟩ := realize_exs_iff.mp hP.1
  exact BoundedFormula.realize_not.mp
    (BoundedFormula.realize_imp.mp (realize_alls_iff.mp (hall.realize_sentence P) b) hb) hb

private lemma dense_completeType_of_basic_inter {L : Language.{u, v}} {T : L.Theory}
    {U : Set (T.CompleteType ℕ)}
    (hbasic : ∀ δ : L[[ℕ]].Sentence, (T.typesWith δ).Nonempty → (T.typesWith δ ∩ U).Nonempty) :
    Dense U := by
  rw [dense_iff_inter_open]; intro V hV ⟨q, hq⟩
  obtain ⟨_, ⟨⟨δ, rfl⟩, hqδ, hsub⟩⟩ :=
    _root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp hV q hq
  obtain ⟨r, hrδ, hrU⟩ := hbasic δ ⟨q, hqδ⟩; exact ⟨r, hsub hrδ, hrU⟩

private theorem exists_countable_model_omitting {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hTsat : T.IsSatisfiable) {k : ℕ → ℕ}
    (p : ∀ i : ℕ, Set (L.BoundedFormula Empty (k i)))
    (hnp : ∀ i : ℕ, ¬∃ φ : L.BoundedFormula Empty (k i),
      (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p i, T ⊨ᵇ (φ.imp ψ).alls) :
    ∃ (M : Type w) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
      ∀ i : ℕ, ∀ a : Fin (k i) → M, ∃ ψ ∈ p i, ¬ ψ.Realize Empty.elim a := by
  classical
  have _ := countable_functions_of_symbols (L := L)
  have _ := countable_relations_of_symbols (L := L)
  have _ : Countable (L.BoundedFormula ℕ 1) := Function.Injective.countable
    (f := fun φ : L.BoundedFormula ℕ 1 ↦ (⟨1, φ⟩ : Σ n, L.BoundedFormula ℕ n))
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let witF (φ : L.BoundedFormula ℕ 1) (c : ℕ) : L.Formula ℕ :=
    φ.ex.imp (φ.toFormula.subst (Sum.elim Term.var fun _ : Fin 1 ↦ Term.var c))
  let U (φ : L.BoundedFormula ℕ 1) := ⋃ c : ℕ, T.typesWith (Formula.equivSentence (witF φ c))
  let omitSent {n : ℕ} (b : Fin n → ℕ) (ψ : L.BoundedFormula Empty n) : L[[ℕ]].Sentence :=
    (Formula.equivSentence (ψ.toFormula.relabel (Sum.elim Empty.elim b))).not
  let V (ib : Σ i : ℕ, Fin (k i) → ℕ) := ⋃ ψ ∈ p ib.1, T.typesWith (omitSent ib.2 ψ)
  have hwitF : ∀ {N : Type (max u v)} [L.Structure N] (v : ℕ → N) (φ : L.BoundedFormula ℕ 1)
      (c : ℕ), (witF φ c).Realize v ↔
        (Formula.Realize φ.ex v → φ.Realize v (fun _ : Fin 1 ↦ v c)) := fun {N} _ v φ c ↦ by
    simp only [witF, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_subst]
    refine imp_congr_right fun _ ↦ ?_
    rw [show (fun a ↦ Term.realize v (Sum.elim Term.var (fun _ : Fin 1 ↦ Term.var c) a)) =
      Sum.elim v fun _ : Fin 1 ↦ v c from by ext (z | _) <;> rfl]
    change Formula.Realize φ.toFormula (Sum.elim v fun _ : Fin 1 ↦ v c) ↔ _
    rw [BoundedFormula.realize_toFormula]; rfl
  have hU_dense : ∀ φ, Dense (U φ) := fun φ ↦ dense_completeType_of_basic_inter fun δ ⟨q, hq⟩ ↦ by
    obtain ⟨M, v, rfl⟩ := T.exists_modelType_is_realized_in q
    have hδv : (Formula.equivSentence.symm δ).Realize v := by
      simpa [CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf] using hq
    let s := (Formula.equivSentence.symm δ).freeVarFinset ∪ φ.freeVarFinset; let c := s.sup id + 1
    by_cases hex : Formula.Realize φ.ex v
    · obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.mp hex; let v' := Function.update v c x
      have hv'_eq : Set.EqOn v' v s := fun z hz ↦ Function.update_of_ne
        (ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hz))) x v
      refine ⟨T.typeOf v', ?_, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩
      · rw [CompleteType.mem_typesWith_iff,
          ← _root_.Equiv.apply_symm_apply Formula.equivSentence δ, CompleteType.formula_mem_typeOf]
        exact (boundedFormula_realize_congr_freeVarFinset _
          (hv'_eq.mono Finset.subset_union_left) _).mpr hδv
      · rw [CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf, hwitF]
        intro _; dsimp only [v']; rw [Function.update_self,
          show (fun _ : Fin 1 ↦ x) = Fin.snoc default x from by ext i; fin_cases i; rfl]
        exact (boundedFormula_realize_congr_freeVarFinset φ
          (hv'_eq.mono Finset.subset_union_right) _).mpr hx
    · refine ⟨T.typeOf v, hq, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩
      rw [CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf, hwitF]
      exact (absurd · hex)
  have hV_dense : ∀ ib, Dense (V ib) := fun ⟨i, b⟩ ↦
    dense_completeType_of_basic_inter fun δ ⟨q, hq⟩ ↦ by
      by_contra hdisj
      have hnone : ∀ r ∈ T.typesWith δ, r ∉ V ⟨i, b⟩ := fun r hr hrV ↦ hdisj ⟨r, hr, hrV⟩
      let δ₀ := Formula.equivSentence.symm δ
      let m := max (δ₀.freeVarFinset.sup id) ((Finset.univ.image b).sup id) + 1
      let idx : ℕ → Fin m := fun z ↦ ⟨min z (m - 1), by omega⟩
      let φ : L.BoundedFormula Empty (k i) := BoundedFormula.relabel Sum.inr
        ((BoundedFormula.relabel (Sum.inr ∘ idx) δ₀) ⊓ BoundedFormula.iInf fun j : Fin (k i) ↦
          (Term.var (Sum.inl j)).bdEqual (Term.var (Sum.inr (idx (b j))))).exs
      have hφ_iff : ∀ {N : Type (max u v)} [L.Structure N] (a : Fin (k i) → N),
          φ.Realize Empty.elim a ↔
            ∃ w : Fin m → N, δ₀.Realize (w ∘ idx) ∧ ∀ j, a j = w (idx (b j)) := fun {N} _ a ↦ by
        rw [BoundedFormula.realize_relabel,
          Subsingleton.elim (a ∘ Fin.natAdd (k i) (m := 0)) default,
          ← Formula.Realize, BoundedFormula.realize_exs]
        refine exists_congr fun w ↦ ?_
        have ha0 : (Sum.elim (Empty.elim : Empty → N) (a ∘ Fin.castAdd 0) ∘ Sum.inr) = a := by
          ext j; simp [Fin.castAdd_zero]
        rw [ha0, BoundedFormula.realize_inf, BoundedFormula.realize_relabel, Formula.Realize,
          Subsingleton.elim (w ∘ Fin.natAdd m (m := 0)) default, BoundedFormula.realize_iInf]
        exact and_congr (by rw [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]; rfl)
          (forall_congr' fun j ↦ by simp [Term.realize_var])
      refine hnp i ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
      · obtain ⟨M, v, rfl⟩ := T.exists_modelType_is_realized_in q
        have hδv : δ₀.Realize v := by
          simpa [δ₀, CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf] using hq
        let w : Fin m → M := fun t ↦ v t.1
        have hidx_lt : ∀ z < m, (idx z).1 = z := fun z hz ↦ by dsimp [idx]; omega
        have heq : Set.EqOn (w ∘ idx) v δ₀.freeVarFinset := fun z hz ↦ by
          simp [w, hidx_lt z (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hz)
            (le_max_left _ _)))]
        have hφa : φ.Realize Empty.elim (v ∘ b) := (hφ_iff (v ∘ b)).mpr
          ⟨w, (boundedFormula_realize_congr_freeVarFinset δ₀ heq default).mpr hδv, fun j ↦ by
            simp [w, hidx_lt (b j) (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id)
              (Finset.mem_image_of_mem b (Finset.mem_univ j))) (le_max_right _ _)))]⟩
        have _ : M ⊨ insert φ.exs T :=
          Theory.model_insert_iff.mpr ⟨realize_exs_iff.mpr ⟨v ∘ b, hφa⟩, M.is_model⟩
        exact Theory.Model.isSatisfiable M
      · refine Theory.models_sentence_iff.mpr fun N ↦ realize_alls_iff.mpr fun a ↦
          BoundedFormula.realize_imp.mpr fun hφa ↦ ?_
        obtain ⟨w, hδw, heqw⟩ := (hφ_iff a).mp hφa
        have _ : Nonempty N := ⟨w ⟨0, Nat.succ_pos _⟩⟩; let v' := w ∘ idx
        have hmemδ : T.typeOf v' ∈ T.typesWith δ := by
          rw [CompleteType.mem_typesWith_iff,
            ← _root_.Equiv.apply_symm_apply Formula.equivSentence δ,
            CompleteType.formula_mem_typeOf]; exact hδw
        have hnot_omit : Formula.equivSentence
            (ψ.toFormula.relabel (Sum.elim Empty.elim b)) ∈ T.typeOf v' := by
          by_contra hm
          refine hnone (T.typeOf v') hmemδ (Set.mem_biUnion hψ ?_)
          dsimp only [omitSent]; rwa [CompleteType.mem_typesWith_iff, CompleteType.not_mem_iff]
        rw [CompleteType.formula_mem_typeOf, Formula.realize_relabel,
          BoundedFormula.realize_toFormula] at hnot_omit
        rwa [show (v' ∘ Sum.elim Empty.elim b) ∘ Sum.inl = Empty.elim from Subsingleton.elim _ _,
          show (v' ∘ Sum.elim Empty.elim b) ∘ Sum.inr = a from funext fun j ↦ (heqw j).symm]
          at hnot_omit
  have hF_dense : Dense (⋂ x : L.BoundedFormula ℕ 1 ⊕ (Σ i : ℕ, Fin (k i) → ℕ), Sum.elim U V x) :=
    dense_iInter_of_isOpen (Sum.rec (fun _ ↦ isOpen_iUnion fun _ ↦
      _root_.CompleteType.isOpen_typesWith _) (fun _ ↦ isOpen_biUnion fun _ _ ↦
      _root_.CompleteType.isOpen_typesWith _)) (Sum.rec hU_dense hV_dense)
  have _ : Nonempty (T.CompleteType ℕ) :=
    let ⟨M⟩ := hTsat; ⟨T.typeOf (fun _ : ℕ ↦ Classical.arbitrary M)⟩
  obtain ⟨q, hqF⟩ := hF_dense.nonempty; obtain ⟨M, v, rfl⟩ := T.exists_modelType_is_realized_in q
  have hU_wit : ∀ (φ : L.BoundedFormula ℕ 1), (∃ y : M, φ.Realize v (fun _ ↦ y)) →
      ∃ c : ℕ, φ.Realize v (fun _ : Fin 1 ↦ v c) := fun φ ⟨y, hy⟩ ↦ by
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp ((Set.mem_iInter.mp hqF) (Sum.inl φ))
    rw [CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf, hwitF] at hc
    exact ⟨c, hc (BoundedFormula.realize_ex.mpr ⟨y, by
      rw [show (Fin.snoc default y : Fin 1 → M) = fun _ ↦ y from funext fun i ↦ by fin_cases i; rfl]
      exact hy⟩)⟩
  let S : L.Substructure M := {
    carrier := Set.range v
    fun_mem := fun {n} f x hx ↦ by
      choose b hb using hx; let φ : L.BoundedFormula ℕ 1 :=
        (Term.var (Sum.inr 0)).bdEqual (Term.func f fun j ↦ Term.var (Sum.inl (b j)))
      obtain ⟨c, hc⟩ := hU_wit φ ⟨Structure.funMap f x, by simp [φ, hb]⟩
      simp only [φ, BoundedFormula.realize_bdEqual, Term.realize_var, Term.realize_func,
        Sum.elim_inr, Sum.elim_inl, hb] at hc; exact ⟨c, hc⟩ }
  have hSelem : S.IsElementary := S.isElementary_of_exists fun n φ x a hφ ↦ by
    choose b hb using fun j : Fin n ↦ (x j).2
    let φ1 : L.BoundedFormula ℕ 1 := toBoundedFormula1
      (φ.toFormula.relabel (Sum.elim Empty.elim (Fin.snoc (Sum.inl ∘ b) (Sum.inr ()))))
    have hreal : ∀ y : M, φ1.Realize v (fun _ ↦ y) ↔
        φ.Realize Empty.elim (Fin.snoc (Subtype.val ∘ x) y) := fun y ↦ by
      rw [realize_toBoundedFormula1, Formula.realize_relabel, BoundedFormula.realize_toFormula]
      refine iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [hb]
    rw [Subsingleton.elim (default : Empty → M) Empty.elim] at hφ
    obtain ⟨c, hc⟩ := hU_wit φ1 ⟨a, (hreal a).mpr hφ⟩; exact ⟨⟨v c, ⟨c, rfl⟩⟩, by
      simpa [Subsingleton.elim (default : Empty → M) Empty.elim] using (hreal (v c)).mp hc⟩
  let E : L.ElementarySubstructure M := ⟨S, hSelem⟩
  have _ : Countable E := ((Set.countable_range v).to_subtype : Countable S)
  have _ : Nonempty E := ⟨⟨v 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨_, hf_nat⟩ := Countable.exists_injective_nat E
  have _ : Small.{0} E := small_of_injective hf_nat
  let eW : E ≃ ULift.{w} (Shrink.{0} E) := (equivShrink.{0} E).trans Equiv.ulift.symm
  let _ : L.Structure (ULift.{w} (Shrink.{0} E)) := eW.inducedStructure
  have _ : Nonempty (ULift.{w} (Shrink.{0} E)) := ⟨eW ⟨v 0, ⟨0, rfl⟩⟩⟩
  let eWE : E ≃[L] ULift.{w} (Shrink.{0} E) := eW.inducedStructureEquiv
  refine ⟨ULift.{w} (Shrink.{0} E), inferInstance, eW.symm.injective.countable, inferInstance,
    (eWE.toElementaryEmbedding.theory_model_iff T).mp
      ((E.subtype.theory_model_iff T).mpr M.is_model), fun i a ↦ ?_⟩
  let aE : Fin (k i) → E := fun j ↦ eW.symm (a j); choose b hb using fun j : Fin (k i) ↦ (aE j).2
  obtain ⟨ψ, hψ, hnom⟩ := Set.mem_iUnion₂.mp ((Set.mem_iInter.mp hqF) (Sum.inr ⟨i, b⟩))
  dsimp only [omitSent] at hnom; rw [CompleteType.mem_typesWith_iff, CompleteType.not_mem_iff,
    CompleteType.formula_mem_typeOf] at hnom
  refine ⟨ψ, hψ, fun ha ↦ hnom ?_⟩; rw [Formula.realize_relabel, BoundedFormula.realize_toFormula,
    show (v ∘ Sum.elim Empty.elim b) ∘ Sum.inl = Empty.elim from Subsingleton.elim _ _,
    show (v ∘ Sum.elim Empty.elim b) ∘ Sum.inr = E.subtype ∘ aE from funext hb,
    ← Subsingleton.elim (E.subtype ∘ (Empty.elim : Empty → E)) Empty.elim,
    E.subtype.map_boundedFormula ψ Empty.elim aE]
  have heq : a = eWE.toElementaryEmbedding ∘ aE := funext fun j ↦ (eW.apply_symm_apply (a j)).symm
  rwa [heq, ← Subsingleton.elim (eWE.toElementaryEmbedding ∘ (Empty.elim : Empty → E)) Empty.elim,
    eWE.toElementaryEmbedding.map_boundedFormula ψ Empty.elim aE] at ha

private lemma isPrime_iff_countable_and_isAtomic {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) {M : Type w} [L.Structure M] :
    IsPrimeStruc T M ↔ Nonempty M ∧ M ⊨ T ∧ Countable M ∧ IsAtomicStruc L M := by
  have _ := countable_functions_of_symbols (L := L)
  have _ := countable_relations_of_symbols (L := L); constructor
  · rintro ⟨⟨m₀⟩, hMT, hMemb⟩; have _ : Nonempty M := ⟨m₀⟩
    have hcnt : Countable M := by
      rcases finite_or_infinite M with _ | _
      · infer_instance
      · have hLcard : L.card ≤ (ℵ₀ : Cardinal.{max u v}) :=
          Cardinal.mk_le_aleph0_iff.mpr inferInstance
        obtain ⟨S, hS, hScard⟩ := L.exists_elementarySubstructure_card_eq ({m₀} : Set M)
          (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simp [hLcard])
          (by simp [Cardinal.aleph0_le_mk M])
        have hScnt : Countable S := by
          rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lift_le.{0, w}, hScard]; simp
        obtain ⟨_, hfn⟩ := Countable.exists_injective_nat S
        have _ : Small.{max u v} S := small_of_injective (β := ℕ) hfn
        have _ : Nonempty S := ⟨⟨m₀, hS (Set.mem_singleton m₀)⟩⟩; let e := equivShrink.{max u v} S
        let _ : L.Structure (Shrink.{max u v} S) := e.inducedStructure
        have _ : Nonempty (Shrink.{max u v} S) := e.symm.surjective.nonempty
        obtain ⟨f⟩ := hMemb (Shrink.{max u v} S)
          ((e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff T).mp
            ((S.subtype.theory_model_iff T).mpr hMT))
        have _ : Countable (Shrink.{max u v} S) := e.symm.injective.countable
        exact f.injective.countable
    refine ⟨⟨m₀⟩, hMT, hcnt, fun n a ↦ ?_⟩
    by_contra hnot_iso; let p : Set (L.BoundedFormula Empty n) := {ψ | ψ.Realize Empty.elim a}
    have hnp : ¬∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls := by
      rintro ⟨φ, hsat, himp⟩
      refine hnot_iso ⟨φ, ?_, fun ψ hψ ↦ (himp ψ hψ).realize_sentence M⟩; by_contra hφn
      exact false_of_satisfiable_and_models_imp_not hsat
        (himp φ.not (BoundedFormula.realize_not.mpr hφn))
    obtain ⟨P, _, _, hPne, hPT, hPo⟩ := exists_countable_model_omitting.{u, v, max u v}
      hT.1 (k := fun _ : ℕ ↦ n) (fun _ ↦ p) (fun _ ↦ hnp)
    have _ := hPne; obtain ⟨f⟩ := hMemb P hPT; obtain ⟨ψ, hψa, hψfa⟩ := hPo 0 (f ∘ a)
    exact hψfa (by rwa [← Subsingleton.elim (f ∘ (Empty.elim : Empty → M)) Empty.elim,
      f.map_boundedFormula ψ Empty.elim a])
  · rintro ⟨_, _, _, hatom⟩; exact ⟨‹Nonempty M›, ‹M ⊨ T›, fun N _ _ _ ↦
      isAtomic_nonempty_elementaryEmbedding hatom (elementarilyEquivalent_of_isComplete hT M N)⟩

private lemma exists_countable_atomic_iff_dense {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ (M : Type w) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧ IsAtomicStruc L M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
        PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p} := by
  simp_rw [PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_fin_iff]
  constructor
  · rintro ⟨M, _, _, _, _, hMa⟩ n φ hsat; have hMφ : M ⊨ φ.exs := by
      rcases hT.2 φ.exs with h1 | h2
      · exact h1.realize_sentence M
      · obtain ⟨P⟩ := hsat; have hP := Theory.model_insert_iff.mp P.is_model
        have : P ⊨ T := hP.2
        exact absurd hP.1 ((Sentence.realize_not P).mp (h2.realize_sentence P))
    obtain ⟨a, hφa⟩ := realize_exs_iff.mp hMφ
    obtain ⟨θ, hθ_atom, hθa⟩ := (isAtomic_iff_exists_isAtomFormula hT).mp hMa n a
    refine ⟨θ, hθ_atom, ?_⟩
    rcases (PaperLib.FirstOrder.Language.Theory.isAtomFormula_iff.mp hθ_atom).2 φ with h1 | h2
    · exact h1
    · exact absurd hφa (BoundedFormula.realize_not.mp
        (BoundedFormula.realize_imp.mp (realize_alls_iff.mp (h2.realize_sentence M) a) hθa))
  · intro hdense
    let nonAtoms (n : ℕ) : Set (L.BoundedFormula Empty n) :=
      BoundedFormula.not '' {θ : L.BoundedFormula Empty n |
        PaperLib.FirstOrder.Language.Theory.IsAtomFormula T θ}
    have hnp : ∀ n : ℕ, ¬∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ nonAtoms n, T ⊨ᵇ (φ.imp ψ).alls := by
      rintro n ⟨φ, hsat, himp⟩; obtain ⟨θ, hθ_atom, hθφ⟩ := hdense n φ hsat
      have hφ_not_θ : T ⊨ᵇ (φ.imp θ.not).alls := himp θ.not ⟨θ, hθ_atom, rfl⟩
      exact false_of_satisfiable_and_models_imp_not
        (PaperLib.FirstOrder.Language.Theory.isAtomFormula_iff.mp hθ_atom).1
        (models_sentence_iff.mpr fun P ↦ realize_alls_iff.mpr fun b ↦ BoundedFormula.realize_imp.mpr
          fun hbθ ↦ BoundedFormula.realize_imp.mp
            (realize_alls_iff.mp (hφ_not_θ.realize_sentence P) b)
            (BoundedFormula.realize_imp.mp (realize_alls_iff.mp (hθφ.realize_sentence P) b) hbθ))
    obtain ⟨M, _, hMc, hMne, hMT, hMo⟩ :=
      exists_countable_model_omitting.{u, v, w} hT.1 (k := id) nonAtoms hnp
    refine ⟨M, inferInstance, hMc, hMne, hMT,
      (isAtomic_iff_exists_isAtomFormula hT).mpr fun n a ↦ ?_⟩
    obtain ⟨_, ⟨θ, hθ_atom, rfl⟩, hnot_neg⟩ := hMo n a; exact ⟨θ, hθ_atom,
      Classical.byContradiction fun hna ↦ hnot_neg (BoundedFormula.realize_not.mpr hna)⟩

private lemma exists_prime_of_countable_completeType {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type w) (_ : L.Structure M), IsPrimeStruc T M := by
  obtain ⟨M, sM, hMc, hMne, hMT, hMa⟩ := (exists_countable_atomic_iff_dense.{u, v, w} hT).mpr
    fun n ↦ let _ := hsmall n
      PaperLib.FirstOrder.Language.Theory.CompleteType.dense_setOf_isIsolated_of_countable
  exact ⟨M, sM, (isPrime_iff_countable_and_isAtomic hT).mpr ⟨hMne, hMT, hMc, hMa⟩⟩

private lemma categorical_aleph0_of_forall_isIsolated {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete)
    (hiso : ∀ (n : ℕ) (p : T.CompleteType (Fin n)),
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p) :
    (ℵ₀ : Cardinal.{0}).Categorical T := by
  rw [PaperLib.Cardinal.categorical_iff]; intro M N _ _ _ _ _ _ hM hN
  have _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  have _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  exact isAtomic_nonempty_equiv
    ((isAtomic_iff_typeOf_isIsolated hT).mpr fun n a ↦ hiso n (T.typeOf a))
    ((isAtomic_iff_typeOf_isIsolated hT).mpr fun n a ↦ hiso n (T.typeOf a))
    (elementarilyEquivalent_of_isComplete hT M N)

end PrivateHelpers

/-! ### 1. Vaught's Atomic and Prime Model Theorem -/

section VaughtPrimeAtomic

variable {L : Language.{u, v}}

/-- **Vaught's Atomic and Prime Model Theorem**: for a complete theory $T$ in a countable language:
(a) a model $M$ is prime iff it is nonempty, models $T$, is countable, and is atomic;
(b) any two prime models of $T$ are isomorphic;
(c) $T$ admits a prime model iff isolated types are dense in every $S_n(T)$;
(d) if every $S_n(T)$ is scattered (equivalently $T$ is small), then a countable atomic prime
    model of $T$ exists and is unique up to isomorphism. -/
theorem vaught_atomicPrimeModel_exists_unique [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) :
    (∀ (M : Type w) [L.Structure M],
      (Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ↔
      Nonempty M ∧ M ⊨ T ∧ Countable M ∧
        ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
          φ.Realize Empty.elim a ∧
          ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) ∧
    (∀ (M N : Type w) [L.Structure M] [L.Structure N],
      (Nonempty M ∧ M ⊨ T ∧
        ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (M ↪ₑ[L] P)) →
      (Nonempty N ∧ N ⊨ T ∧
        ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) →
      Nonempty (M ≃[L] N)) ∧
    ((∃ (M : Type w) (_ : L.Structure M),
      Nonempty M ∧ M ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
        PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p}) ∧
    ((∀ n : ℕ, IsScatteredSpace (T.CompleteType (Fin n))) →
      ∃ (M : Type w) (_ : L.Structure M),
        (Nonempty M ∧ M ⊨ T ∧
          ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M ↪ₑ[L] N)) ∧
        Countable M ∧
        (∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
          φ.Realize Empty.elim a ∧
          ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls) ∧
        ∀ (N : Type w) [L.Structure N],
          (Nonempty N ∧ N ⊨ T ∧
            ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) →
          Nonempty (M ≃[L] N)) := by
  have huniq : ∀ (M N : Type w) [L.Structure M] [L.Structure N],
      IsPrimeStruc T M → IsPrimeStruc T N → Nonempty (M ≃[L] N) := fun M N _ _ hM hN ↦ by
    obtain ⟨_, _, _, hMa⟩ := (isPrime_iff_countable_and_isAtomic hT).mp hM
    obtain ⟨_, _, _, hNa⟩ := (isPrime_iff_countable_and_isAtomic hT).mp hN
    exact isAtomic_nonempty_equiv hMa hNa (elementarilyEquivalent_of_isComplete hT M N)
  have hex : (∃ (M : Type w) (_ : L.Structure M), IsPrimeStruc T M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) |
        PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p} := by
    rw [← exists_countable_atomic_iff_dense.{u, v, w} hT]
    refine exists₂_congr fun M _ ↦ ?_; rw [isPrime_iff_countable_and_isAtomic hT]; tauto
  refine ⟨fun M _ ↦ isPrime_iff_countable_and_isAtomic hT, huniq, hex, fun hsc ↦ ?_⟩
  obtain ⟨M, sM, hMp⟩ := exists_prime_of_countable_completeType.{u, v, w} hT
    fun n ↦ countable_completeType_of_isScatteredSpace (hsc n)
  have ⟨_, _, hMcnt, hMatom⟩ := (isPrime_iff_countable_and_isAtomic hT).mp hMp
  exact ⟨M, sM, hMp, hMcnt, hMatom, fun N _ hNp ↦ huniq M N hMp hNp⟩

end VaughtPrimeAtomic

/-! ### 2. Countable Saturated Models of Small Theories and Vaught's Never-Two Theorem -/

section CountableSaturatedAndVaught

variable {L : Language.{u, v}}

private lemma realize_constantsVarsEquiv_symm_formula
    {M : Type*} {sL : L.Structure M} {α β : Type*} [sA : L[[α]].Structure M]
    (hexp : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) M sL sA)
    (ψ : L.Formula (α ⊕ β)) (v : β → M) :
    Formula.Realize (BoundedFormula.constantsVarsEquiv.symm ψ : L[[α]].Formula β) v ↔
      @Formula.Realize L M sL (α ⊕ β) ψ (Sum.elim (fun a ↦ (L.con a : M)) v) := by
  let _ := sL; have _ := hexp
  have h := BoundedFormula.realize_constantsVarsEquiv (L := L) (α := α) (M := M)
    (φ := (BoundedFormula.constantsVarsEquiv.symm ψ : L[[α]].Formula β)) (v := v) (xs := default)
  simpa [Formula.Realize] using h.symm

private lemma isLambdaSaturated_withConstants_fin_aleph0 {M : Type w} {sL : L.Structure M}
    {k : ℕ} [sA : L[[Fin k]].Structure M]
    (hexp : @LHom.IsExpansionOn L L[[Fin k]] (L.lhomWithConstants (Fin k)) M sL sA)
    (hsat : @IsLambdaSaturated L M sL ℵ₀) : L[[Fin k]].IsLambdaSaturated M ℵ₀ := by
  let _ := sL; have _ := hexp
  rw [isLambdaSaturated_iff_forall_isDirectedOneType] at hsat ⊢; intro I hI b p hp
  have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  let eAssoc : Fin k ⊕ (I ⊕ Unit) ≃ (ULift.{w} (Fin k) ⊕ I) ⊕ Unit :=
    (Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _).symm
  let trans : L[[Fin k]].Formula (I ⊕ Unit) → L.Formula ((ULift.{w} (Fin k) ⊕ I) ⊕ Unit) :=
    fun φ ↦ Formula.relabel eAssoc (BoundedFormula.constantsVarsEquiv φ)
  let cParam : ULift.{w} (Fin k) → M := fun j ↦ (L.con j.down : M)
  have hreal : ∀ (φ : L[[Fin k]].Formula (I ⊕ Unit)) (m : M),
      (trans φ).Realize (Sum.elim (Sum.elim cParam b) (fun _ : Unit ↦ m)) ↔
        φ.Realize (Sum.elim b (fun _ : Unit ↦ m)) := fun φ m ↦ by
    have hcomp : Sum.elim (Sum.elim cParam b) (fun _ : Unit ↦ m) ∘ eAssoc =
        Sum.elim (fun a : Fin k ↦ (L.con a : M)) (Sum.elim b (fun _ : Unit ↦ m)) := by
      ext (a | i | u) <;> simp [eAssoc, cParam]
    rw [Formula.realize_relabel, hcomp]
    exact BoundedFormula.realize_constantsVarsEquiv (L := L) (α := Fin k) (M := M) (φ := φ)
      (v := Sum.elim b (fun _ : Unit ↦ m)) (xs := default)
  obtain ⟨c, hc⟩ := hsat (Cardinal.lt_aleph0_iff_finite.mpr inferInstance) (Sum.elim cParam b)
    (trans '' p) (isDirectedOneType_iff.mpr ⟨⟨⊤, hp.top_mem, rfl⟩,
      by rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩; exact ⟨φ ⊓ ψ, hp.inf_mem hφ hψ, rfl⟩,
      by rintro _ ⟨φ, hφ, rfl⟩; obtain ⟨m, hm⟩ := hp.exists_realize hφ
         exact ⟨m, (hreal φ m).mpr hm⟩⟩)
  exact ⟨c, fun φ hφ ↦ (hreal φ c).mp (hc _ ⟨φ, hφ, rfl⟩)⟩

private lemma exists_typeOf_eq_of_isLambdaSaturated_aleph0 {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hsat : L.IsLambdaSaturated M ℵ₀) {n : ℕ} (p : T.CompleteType (Fin n)) :
    ∃ a : Fin n → M, T.typeOf a = p := by
  obtain ⟨Mp, vp, hvp⟩ := T.exists_modelType_is_realized_in p
  have hrec : ∀ k : ℕ, ∀ b : Fin k → Mp,
      ∃ a : Fin k → M, L.ElementarilyEquivalentOnTuples a b := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨Fin.elim0, (elementarilyEquivalentOnTuples_of_isEmpty_iff _ _).mpr
        (elementarilyEquivalent_of_isComplete hT M Mp)⟩
    | succ m ih =>
      intro b; obtain ⟨a₀, ha₀⟩ := ih (Fin.init b)
      have ha₀L : L.ElementarilyEquivalentOnTuples (a₀ ∘ Equiv.ulift) (Fin.init b ∘ Equiv.ulift) :=
        elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ by
          simpa [Formula.realize_relabel] using
            (elementarilyEquivalentOnTuples_iff.mp ha₀) (φ.relabel Equiv.ulift)
      obtain ⟨c, hc⟩ := hsat.exists_elementarilyEquivalentOnTuples_extend (κ := Unit)
        (by simp : #(ULift.{w} (Fin m)) < (ℵ₀ : Cardinal.{w}))
        (a₀ ∘ Equiv.ulift) (Fin.init b ∘ Equiv.ulift) ha₀L (b (Fin.last m))
      refine ⟨Fin.snoc a₀ c, elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
      let eFin : Fin (m + 1) → ULift.{w} (Fin m) ⊕ Unit :=
        Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (ULift.up i))
      have hA : Sum.elim (a₀ ∘ Equiv.ulift) (fun _ : Unit ↦ c) ∘ eFin = Fin.snoc a₀ c := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [eFin]
      have hB : Sum.elim (Fin.init b ∘ Equiv.ulift) (fun _ : Unit ↦ b (Fin.last m)) ∘ eFin = b := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [eFin, Fin.init]
      have h1 := (elementarilyEquivalentOnTuples_iff.mp hc) (φ.relabel eFin)
      rwa [Formula.realize_relabel, Formula.realize_relabel, hA, hB] at h1
  obtain ⟨a, ha⟩ := hrec n vp; refine ⟨a, hvp ▸ SetLike.ext fun σ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf]
  exact (elementarilyEquivalentOnTuples_iff.mp ha) ψ

private lemma model_reduct_of_withConstants {T : L.Theory} {M N : Type*}
    {sM : L.Structure M} (hM : @Theory.Model L M sM T) {α : Type*} [sMA : L[[α]].Structure M]
    (hexp : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) M sM sMA)
    [L[[α]].Structure N] [N ⊨ L[[α]].completeTheory M] :
    @Theory.Model L N ((L.lhomWithConstants α).reduct N) T := by
  let _ := sM; have _ := hM; have _ := hexp
  let sNL : L.Structure N := (L.lhomWithConstants α).reduct N
  have _ : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) N sNL inferInstance :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩; let _ := sNL; rw [Theory.model_iff]
  exact fun σ hσ ↦ (LHom.realize_onSentence N (L.lhomWithConstants α) σ).mp <|
    Theory.realize_sentence_of_mem (L[[α]].completeTheory M) <|
      (LHom.realize_onSentence M (L.lhomWithConstants α) σ).mpr
        (Theory.realize_sentence_of_mem T hσ)

private lemma countable_completeTypes_mono {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    (h₁ : ∀ n : ℕ, Countable (T₁.CompleteType (Fin n))) :
    ∀ n : ℕ, Countable (T₂.CompleteType (Fin n)) := fun n ↦ by
  have _ := h₁ n
  exact Function.Injective.countable (f := fun p : T₂.CompleteType (Fin n) ↦
      (⟨p.toTheory, (Set.image_mono hsub).trans p.subset, p.isMaximal⟩ : T₁.CompleteType (Fin n)))
    fun _ _ hpq ↦ SetLike.ext (Set.ext_iff.mp (congrArg (CompleteType.toTheory (T := T₁)) hpq))

private lemma withConstants_fin_countable_completeTypes {M : Type w} [L.Structure M]
    (h : ∀ n : ℕ, Countable ((L.completeTheory M).CompleteType (Fin n)))
    {k : ℕ} [L[[Fin k]].Structure M] [(L.lhomWithConstants (Fin k)).IsExpansionOn M] :
    ∀ m : ℕ, Countable ((L[[Fin k]].completeTheory M).CompleteType (Fin m)) := fun m ↦ by
  have _ := h (k + m)
  let fmap : (L[[Fin k]].completeTheory M).CompleteType (Fin m) →
      (L.completeTheory M).CompleteType (Fin (k + m)) := fun p ↦
    let hr := (L[[Fin k]].completeTheory M).exists_modelType_is_realized_in p
    @Theory.typeOf L (L.completeTheory M) (Fin (k + m)) hr.choose
      ((L.lhomWithConstants (Fin k)).reduct hr.choose) hr.choose.nonempty'
      (model_reduct_of_withConstants (T := L.completeTheory M) (M := M) inferInstance inferInstance)
      (Fin.addCases (fun i ↦ (@Language.con L (Fin k) i : hr.choose)) hr.choose_spec.choose)
  have hmem : ∀ (p : (L[[Fin k]].completeTheory M).CompleteType (Fin m))
      (ψ : L[[Fin k]].Formula (Fin m)),
      Formula.equivSentence (Formula.relabel finSumFinEquiv
        (BoundedFormula.constantsVarsEquiv ψ)) ∈ fmap p ↔
        Formula.equivSentence ψ ∈ p := fun p ψ ↦ by
    let hr := (L[[Fin k]].completeTheory M).exists_modelType_is_realized_in p
    let _ : L.Structure hr.choose := (L.lhomWithConstants (Fin k)).reduct hr.choose
    have _ : (L.lhomWithConstants (Fin k)).IsExpansionOn hr.choose :=
      (L.lhomWithConstants (Fin k)).isExpansionOn_reduct hr.choose
    have _ : (hr.choose : Type _) ⊨ L.completeTheory M :=
      model_reduct_of_withConstants (T := L.completeTheory M) (M := M) inferInstance inferInstance
    change Formula.equivSentence (Formula.relabel finSumFinEquiv
      (BoundedFormula.constantsVarsEquiv ψ)) ∈ (L.completeTheory M).typeOf
        (Fin.addCases (fun i ↦ (@Language.con L (Fin k) i : hr.choose)) hr.choose_spec.choose) ↔ _
    have h2 : Formula.equivSentence ψ ∈ (L[[Fin k]].completeTheory M).typeOf
        hr.choose_spec.choose ↔ Formula.Realize ψ hr.choose_spec.choose :=
      CompleteType.formula_mem_typeOf
    rw [hr.choose_spec.choose_spec] at h2
    rw [CompleteType.formula_mem_typeOf, h2, Formula.realize_relabel,
      show Fin.addCases (fun i ↦ (@Language.con L (Fin k) i : hr.choose)) hr.choose_spec.choose ∘
        finSumFinEquiv =
        Sum.elim (fun i ↦ (@Language.con L (Fin k) i : hr.choose)) hr.choose_spec.choose from
        funext (Sum.rec (fun i ↦ by simp [Fin.addCases_left])
          (fun j ↦ by simp [Fin.addCases_right]))]
    simpa [Formula.Realize] using BoundedFormula.realize_constantsVarsEquiv (L := L)
      (α := Fin k) (M := hr.choose) (φ := ψ) (v := hr.choose_spec.choose) (xs := default)
  refine Function.Injective.countable (f := fmap) fun p₁ p₂ hp ↦ SetLike.ext fun σ ↦ ?_
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  have h1 := (hmem p₁ ψ).symm; rw [hp] at h1; exact h1.trans (hmem p₂ ψ)

private structure SatModelNode (L : Language.{u, v}) (T : L.Theory) where
  carrier : Type (max u v)
  struc : L.Structure carrier
  cnt : Countable carrier
  nonempty : Nonempty carrier
  models : @Theory.Model L carrier struc T

private lemma exists_countable_oneStep_realizing_all [Countable L.Symbols]
    {T : L.Theory} (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n)))
    (X : SatModelNode L T) :
    ∃ (Y : SatModelNode L T) (e : @ElementaryEmbedding L X.carrier Y.carrier X.struc Y.struc),
      ∀ {n : ℕ} (a : Fin n → X.carrier) (p : Set (L.Formula (Fin n ⊕ Unit))),
        @IsDirectedOneType L X.carrier X.struc _ a p →
        ∃ c : Y.carrier, ∀ φ ∈ p,
          @Formula.Realize L Y.carrier Y.struc _ φ (Sum.elim (e ∘ a) (fun _ : Unit ↦ c)) := by
  classical
  let M := X.carrier; let _ := X.struc; let _ := X.cnt; let _ := X.nonempty
  have hMT : M ⊨ T := X.models
  have hsmallM : ∀ n : ℕ, Countable ((L.completeTheory M).CompleteType (Fin n)) :=
    countable_completeTypes_mono (fun σ hσ ↦ Theory.realize_sentence_of_mem T hσ) hsmall
  obtain ⟨K, sK, eK, hKsat⟩ :=
    L.exists_elementaryEmbedding_isLambdaSaturated M (ℵ₀ : Cardinal.{max u v})
  have hKne : Nonempty K := eK.nonempty_iff.mpr inferInstance
  have hKT : K ⊨ T := (eK.theory_model_iff T).mp hMT
  have hKreal : ∀ {n : ℕ} (a : Fin n → M) (p : Set (L.Formula (Fin n ⊕ Unit))),
      L.IsDirectedOneType a p →
      ∃ c : K, ∀ φ ∈ p, φ.Realize (Sum.elim (eK ∘ a) (fun _ : Unit ↦ c)) := fun {n} a p hp ↦ by
    let pLift := Formula.relabel (Sum.map Equiv.ulift.symm id) '' p
    have hdirLift : L.IsDirectedOneType ((eK ∘ a) ∘ Equiv.ulift) pLift := by
      simpa [pLift] using
        ((eK.isDirectedOneType_comp_iff a p).mpr hp).image_relabel Equiv.ulift.symm
    obtain ⟨c, hc⟩ := (isLambdaSaturated_iff_forall_isDirectedOneType.mp hKsat)
      (by simp : #(ULift.{max u v} (Fin n)) < (ℵ₀ : Cardinal.{max u v}))
      ((eK ∘ a) ∘ Equiv.ulift) pLift hdirLift
    refine ⟨c, fun φ hφ ↦ ?_⟩
    have h1 := hc _ ⟨φ, hφ, rfl⟩; rw [Formula.realize_relabel, Sum.elim_comp_map] at h1
    convert h1 using 1; ext (i | u) <;> rfl
  rcases finite_or_infinite K with _ | _
  · exact ⟨⟨K, sK, inferInstance, hKne, hKT⟩, eK, fun a p hp ↦ hKreal a p hp⟩
  let TOf {n : ℕ} (a : Fin n → M) : L[[Fin n]].Theory :=
    let _ := constantsOn.structure a; L[[Fin n]].completeTheory M
  let Q := Σ (n : ℕ) (a : Fin n → M), (TOf a).CompleteType (Fin 1)
  have _ : Countable Q := @instCountableSigma ℕ _ inferInstance fun n ↦
    @instCountableSigma (Fin n → M) _ inferInstance fun a ↦
      let _ := constantsOn.structure a; withConstants_fin_countable_completeTypes hsmallM 1
  have hKexp : ∀ {n : ℕ} (a : Fin n → M),
      let _ := constantsOn.structure a; let _ := constantsOn.structure (eK ∘ a); K ⊨ TOf a := by
    intro n a; let _ := constantsOn.structure a; let _ := constantsOn.structure (eK ∘ a)
    rw [Theory.model_iff]; intro σ hσ
    have hcomp : Sum.elim (fun i : Fin n ↦ (L.con i : K)) (default : Empty → K) =
        eK ∘ Sum.elim (fun i : Fin n ↦ (L.con i : M)) default := by
      ext (i | e); exacts [rfl, e.elim]
    change BoundedFormula.Realize σ default default
    rw [← BoundedFormula.realize_constantsVarsEquiv (L := L) (α := Fin n) (M := K), hcomp]
    exact (eK.map_formula (BoundedFormula.constantsVarsEquiv σ) _).mpr
      ((BoundedFormula.realize_constantsVarsEquiv (L := L) (α := Fin n) (M := M)).mpr hσ)
  have hwit : ∀ q : Q, ∃ y : K,
      let _ := constantsOn.structure q.2.1; let _ := constantsOn.structure (eK ∘ q.2.1)
      have _ : K ⊨ TOf q.2.1 := hKexp q.2.1; (TOf q.2.1).typeOf (fun _ : Fin 1 ↦ y) = q.2.2 := by
    rintro ⟨n, a, r⟩; let _ := constantsOn.structure a; let _ := constantsOn.structure (eK ∘ a)
    have _ : K ⊨ TOf a := hKexp a; obtain ⟨v, hv⟩ := exists_typeOf_eq_of_isLambdaSaturated_aleph0
      (completeTheory.isComplete L[[Fin n]] M)
      (isLambdaSaturated_withConstants_fin_aleph0 inferInstance hKsat) r
    exact ⟨v 0, by convert hv using 2; ext i; fin_cases i; rfl⟩
  choose wit hwit using hwit
  have hLcard : L.card ≤ (ℵ₀ : Cardinal.{max u v}) :=
    Cardinal.mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨S, hsS, hScard⟩ := L.exists_elementarySubstructure_card_eq
    (Set.range eK ∪ Set.range wit) (ℵ₀ : Cardinal.{max u v}) le_rfl (by
      simpa using Cardinal.le_aleph0_iff_set_countable.mpr
        ((Set.countable_range eK).union (Set.countable_range wit)))
    (by simp [hLcard]) (by simp [Cardinal.aleph0_le_mk K])
  have hScnt : Countable S := by
    rw [Cardinal.lift_id, Cardinal.lift_id] at hScard; exact Cardinal.mk_le_aleph0_iff.mp hScard.le
  let eS : M ↪ₑ[L] S :=
    { toFun := fun m ↦ ⟨eK m, hsS (Or.inl ⟨m, rfl⟩)⟩
      map_formula' := fun {n} φ x ↦ (S.subtype.map_formula φ _).symm.trans (eK.map_formula φ x) }
  refine ⟨⟨S, inferInstance, hScnt, ⟨eS (Classical.arbitrary M)⟩,
    (S.subtype.theory_model_iff T).mpr hKT⟩, eS, fun {n} a p hp ↦ ?_⟩
  obtain ⟨cK, hcK⟩ := hKreal a p hp
  let _ := constantsOn.structure a; let _ := constantsOn.structure (eK ∘ a)
  have _ : K ⊨ TOf a := hKexp a; let q : Q := ⟨n, a, (TOf a).typeOf (fun _ : Fin 1 ↦ cK)⟩
  refine ⟨⟨wit q, hsS (Or.inr ⟨q, rfl⟩)⟩, fun φ hφ ↦ ?_⟩; let τ : L[[Fin n]].Formula (Fin 1) :=
    BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.map id fun _ ↦ (0 : Fin 1)))
  have hrτ : Formula.equivSentence τ ∈ q.2.2 := by
    rw [CompleteType.formula_mem_typeOf, realize_constantsVarsEquiv_symm_formula inferInstance,
      Formula.realize_relabel]; convert hcK φ hφ using 1; ext (i | u) <;> rfl
  have hKwit : φ.Realize (Sum.elim (eK ∘ a) (fun _ : Unit ↦ wit q)) := by
    rw [← hwit q, CompleteType.formula_mem_typeOf,
      realize_constantsVarsEquiv_symm_formula inferInstance, Formula.realize_relabel] at hrτ
    convert hrτ using 1; ext (i | u) <;> rfl
  rw [← S.subtype.map_formula φ _]; convert hKwit using 1; ext (i | u) <;> rfl

private noncomputable def satChainStep [Countable L.Symbols] {T : L.Theory}
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) (X : SatModelNode L T) :
    Σ' (Y : SatModelNode L T) (e : @ElementaryEmbedding L X.carrier Y.carrier X.struc Y.struc),
      ∀ {n : ℕ} (a : Fin n → X.carrier) (p : Set (L.Formula (Fin n ⊕ Unit))),
        @IsDirectedOneType L X.carrier X.struc _ a p →
        ∃ c : Y.carrier, ∀ φ ∈ p,
          @Formula.Realize L Y.carrier Y.struc _ φ (Sum.elim (e ∘ a) (fun _ : Unit ↦ c)) :=
  let h := exists_countable_oneStep_realizing_all hsmall X
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

private noncomputable def satChainSeq [Countable L.Symbols] {T : L.Theory}
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) (X₀ : SatModelNode L T) :
    ℕ → SatModelNode L T
  | 0 => X₀
  | k + 1 => (satChainStep hsmall (satChainSeq hsmall X₀ k)).1

/-- **Existence of Countable Saturated Models for Small Theories**:
every complete theory $T$ in a countable language with countable finite type spaces $S_n(T)$ admits
a countable nonempty model $M \models T$ that is $\aleph_0$-saturated (and hence saturated). -/
theorem exists_countable_saturated_model_of_isSmall [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ (M : Type (max u v)) (_ : L.Structure M),
      Nonempty M ∧ Countable M ∧ M ⊨ T ∧ L.IsLambdaSaturated M ℵ₀ ∧ L.IsSaturated M := by
  have _ := countable_functions_of_symbols (L := L)
  have _ := countable_relations_of_symbols (L := L)
  obtain ⟨M₀, sM₀, hM₀p⟩ := exists_prime_of_countable_completeType.{u, v, max u v} hT hsmall
  obtain ⟨hM₀ne, hM₀mod, hM₀cnt, -⟩ := (isPrime_iff_countable_and_isAtomic hT).mp hM₀p
  let seq := satChainSeq hsmall ⟨M₀, sM₀, hM₀cnt, hM₀ne, hM₀mod⟩
  let G : ℕ → Type (max u v) := fun k ↦ (seq k).carrier
  let _ : ∀ k, L.Structure (G k) := fun k ↦ (seq k).struc
  let stepEmb : ∀ k, G k ↪ₑ[L] G (k + 1) := fun k ↦ (satChainStep hsmall (seq k)).2.1
  let f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j := natElementaryChain stepEmb
  let M := Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding)
  have hMne : Nonempty M :=
    let _ := (seq 0).nonempty; ⟨DirectLimit.ofElementary L ℕ G f 0 (Classical.arbitrary (G 0))⟩
  have hMcnt : Countable M := by
    have _ : Countable (Σ k : ℕ, G k) := @instCountableSigma ℕ G inferInstance fun k ↦ (seq k).cnt
    exact Function.Surjective.countable
      (f := fun x : Σ k : ℕ, G k ↦ DirectLimit.ofElementary L ℕ G f x.1 x.2) fun y ↦
        let ⟨k, x, hx⟩ := DirectLimit.exists_of y; ⟨⟨k, x⟩, hx⟩
  have hMmod : M ⊨ T := by
    have _ := (seq 0).models; rw [Theory.model_iff]
    exact fun σ hσ ↦ ((DirectLimit.ofElementary L ℕ G f 0).elementarilyEquivalent.realize_sentence
      σ).mp (Theory.realize_sentence_of_mem T hσ)
  have hMsat0 : L.IsLambdaSaturated M ℵ₀ := by
    rw [isLambdaSaturated_iff_forall_isDirectedOneType]; intro I hI a p hp
    have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI; let eI := Finite.equivFin I
    obtain ⟨k, x, hx⟩ := DirectLimit.exists_tuple_ofElementary G f (a ∘ eI.symm)
    obtain ⟨c, hc⟩ := (satChainStep hsmall (seq k)).2.2 x (Formula.relabel (Sum.map eI id) '' p)
      (by rw [← (DirectLimit.ofElementary L ℕ G f k).isDirectedOneType_comp_iff x _, hx]
          exact hp.image_relabel eI)
    refine ⟨DirectLimit.ofElementary L ℕ G f (k + 1) c, fun φ hφ ↦ ?_⟩
    have hMφ := ((DirectLimit.ofElementary L ℕ G f (k + 1)).map_formula
      (φ.relabel (Sum.map eI id)) (Sum.elim (stepEmb k ∘ x) (fun _ : Unit ↦ c))).mpr
        (hc _ ⟨φ, hφ, rfl⟩)
    rw [Formula.realize_relabel] at hMφ
    have hstep_eq : stepEmb k = f k (k + 1) (Nat.le_succ k) := by
      ext z; simp [f, natElementaryChain_succ, natElementaryChain_self]
    convert hMφ using 1; ext (i | u)
    · have hf1 : DirectLimit.ofElementary L ℕ G f (k + 1) (stepEmb k (x (eI i))) =
          DirectLimit.ofElementary L ℕ G f k (x (eI i)) :=
        hstep_eq ▸ DirectLimit.ofElementary_f G f (Nat.le_succ k) (x (eI i))
      change a i = DirectLimit.ofElementary L ℕ G f (k + 1) (stepEmb k (x (eI i)))
      rw [hf1]; simpa using (congrFun hx (eI i)).symm
    · rfl
  exact ⟨M, inferInstance, hMne, hMcnt, hMmod, hMsat0,
    isSaturated_iff.mpr (hMsat0.mono (Cardinal.mk_le_aleph0_iff.mpr hMcnt))⟩

/-- **Uniqueness of Countable Saturated Models**: any two countable elementarily equivalent
$\aleph_0$-saturated $L$-structures are isomorphic (`Nonempty (M ≃[L] N)`). -/
theorem nonempty_equiv_of_countable_isLambdaSaturated_aleph0
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hMN : M ≅[L] N) (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀) :
    Nonempty (M ≃[L] N) := by
  rcases finite_or_infinite M with hMfin | hMinf
  · exact PaperLib.FirstOrder.Language.ElementarilyEquivalent.nonempty_equiv_of_finite hMN
  · have hNinf : Infinite N := not_finite_iff_infinite.mp fun hNfin ↦
      (not_finite_iff_infinite.mpr hMinf)
        ((PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff hMN).mpr hNfin)
    have hMcard : #M = (ℵ₀ : Cardinal.{w}) :=
      le_antisymm (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (Cardinal.aleph0_le_mk M)
    have hNcard : #N = (ℵ₀ : Cardinal.{w}) :=
      le_antisymm (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (Cardinal.aleph0_le_mk N)
    exact (isSaturated_iff.mpr (hMcard.symm ▸ hM)).isSpecial.nonempty_equiv_of_sentence_imp
      (isSaturated_iff.mpr (hNcard.symm ▸ hN)).isSpecial (hMcard.trans hNcard.symm)
      fun σ hσ ↦ (hMN.realize_sentence σ).mp hσ

private def carrierModelNatOfEquiv (T : L.Theory) {M : Type (max u v)} [L.Structure M] [M ⊨ T]
    (e : M ≃ ℕ) : CarrierModel T ℕ :=
  ⟨e.inducedStructure, inferInstance, by
    let _ : L.Structure ℕ := e.inducedStructure; rw [Theory.model_iff]
    exact fun σ hσ ↦
      (e.inducedStructureEquiv.toElementaryEmbedding.elementarilyEquivalent.realize_sentence σ).mp
        (Theory.realize_sentence_of_mem T hσ)⟩

private lemma pigeonhole_three_models_of_spectrum_two {T : L.Theory}
    (hspec : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 2)
    {M₀ M₁ M₂ : Type (max u v)} [s₀ : L.Structure M₀] [s₁ : L.Structure M₁] [s₂ : L.Structure M₂]
    [Countable M₀] [Countable M₁] [Countable M₂] [Infinite M₀] [Infinite M₁] [Infinite M₂]
    [M₀ ⊨ T] [M₁ ⊨ T] [M₂ ⊨ T]
    (h01 : IsEmpty (M₀ ≃[L] M₁)) (h02 : IsEmpty (M₀ ≃[L] M₂)) : Nonempty (M₂ ≃[L] M₁) := by
  have mkEquivNat : ∀ (M : Type (max u v)) [Countable M] [Infinite M], Nonempty (M ≃ ℕ) :=
    fun M _ _ ↦ let ⟨g⟩ := Cardinal.eq.mp ((le_antisymm
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (Cardinal.aleph0_le_mk M)).trans
      (by simp : #(ULift.{max u v} ℕ) = ℵ₀).symm)
      ⟨g.trans Equiv.ulift⟩
  obtain ⟨e0⟩ := mkEquivNat M₀; obtain ⟨e1⟩ := mkEquivNat M₁; obtain ⟨e2⟩ := mkEquivNat M₂
  let c0 := CarrierModelClasses.mk (carrierModelNatOfEquiv T e0)
  let c1 := CarrierModelClasses.mk (carrierModelNatOfEquiv T e1)
  let c2 := CarrierModelClasses.mk (carrierModelNatOfEquiv T e2)
  have pullEquiv : ∀ {A B : Type (max u v)} {sA : L.Structure A} {sB : L.Structure B}
      [hA : @Theory.Model L A sA T] [hB : @Theory.Model L B sB T] (eA : A ≃ ℕ) (eB : B ≃ ℕ),
      CarrierModelClasses.mk (@carrierModelNatOfEquiv L T A sA hA eA) =
        CarrierModelClasses.mk (@carrierModelNatOfEquiv L T B sB hB eB) →
      Nonempty (@Language.Equiv L A B sA sB) := by
    intro A B sA sB hA hB eA eB heq
    obtain ⟨e⟩ := CarrierModelClasses.mk_eq_mk_iff.mp heq
    exact ⟨@Language.Equiv.comp L A ℕ sA eA.inducedStructure B sB
      (@Language.Equiv.comp L ℕ ℕ eA.inducedStructure eB.inducedStructure B sB
        (@Language.Equiv.symm L B ℕ sB eB.inducedStructure eB.inducedStructureEquiv) e)
      eA.inducedStructureEquiv⟩
  have hc01 : c0 ≠ c1 := fun heq ↦ (pullEquiv e0 e1 heq).elim h01.false
  have hc02 : c0 ≠ c2 := fun heq ↦ (pullEquiv e0 e2 heq).elim h02.false
  by_contra hnot; have hc21 : c2 ≠ c1 := fun heq ↦ hnot (pullEquiv e2 e1 heq)
  let f3 : Fin 3 → CarrierModelClasses T ℕ := fun | 0 => c0 | 1 => c1 | 2 => c2
  have hf3 : Function.Injective f3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f3] at hij <;>
      first | rfl | exact absurd hij hc01 | exact absurd hij.symm hc01 |
        exact absurd hij hc02 | exact absurd hij.symm hc02 |
        exact absurd hij hc21 | exact absurd hij.symm hc21
  have h32 : (3 : Cardinal.{max u v}) ≤ 2 := by
    simpa [card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat, hspec] using
      Cardinal.lift_mk_le_lift_mk_of_injective hf3
  exact (by norm_num : ¬ ((3 : Cardinal.{max u v}) ≤ 2)) h32

private lemma finite_completeType_of_withConstants_finite
    {T : L.Theory} (hT : T.IsComplete) {M : Type (max u v)} {sM : L.Structure M} [Nonempty M]
    (hM : @Theory.Model L M sM T) (hMsat : @IsLambdaSaturated L M sM ℵ₀) {α : Type*}
    [sMA : L[[α]].Structure M]
    (hexp : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) M sM sMA)
    (k : ℕ) (hfin : Finite ((L[[α]].completeTheory M).CompleteType (Fin k))) :
    Finite (T.CompleteType (Fin k)) := by
  let _ := sM; have _ := hM; have _ := hexp
  let T' : L[[α]].Theory := L[[α]].completeTheory M
  let proj : T'.CompleteType (Fin k) → T.CompleteType (Fin k) := fun q ↦
    let hr := T'.exists_modelType_is_realized_in q
    @Theory.typeOf L T (Fin k) hr.choose ((L.lhomWithConstants α).reduct hr.choose)
      inferInstance (model_reduct_of_withConstants (T := T) (M := M) hM hexp) hr.choose_spec.choose
  refine Finite.of_surjective proj fun r ↦ ?_
  obtain ⟨d, hd⟩ := exists_typeOf_eq_of_isLambdaSaturated_aleph0 hT hMsat r
  refine ⟨T'.typeOf d, hd ▸ SetLike.ext fun σ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ; dsimp only [proj]
  have hr := T'.exists_modelType_is_realized_in (T'.typeOf d)
  let N := hr.choose; let v := hr.choose_spec.choose
  let sNL : L.Structure N := (L.lhomWithConstants α).reduct N
  have _ : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) N sNL N.struc :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have h1 : Formula.equivSentence ((L.lhomWithConstants α).onFormula ψ) ∈ T'.typeOf v ↔
      Formula.equivSentence ((L.lhomWithConstants α).onFormula ψ) ∈ T'.typeOf d := by
    rw [hr.choose_spec.choose_spec]
  rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf] at h1
  have hNmod := model_reduct_of_withConstants (T := T) (M := M) (N := N) hM hexp
  have h4 : Formula.equivSentence ψ ∈ @Theory.typeOf L T (Fin k) N sNL inferInstance hNmod v ↔
      @Formula.Realize L N sNL (Fin k) ψ v := by
    let _ := sNL; exact CompleteType.formula_mem_typeOf
  exact h4.trans ((@LHom.realize_onFormula L L[[α]] N sNL (Fin k) N.struc
    (L.lhomWithConstants α) _ ψ v).symm.trans (h1.trans
    ((LHom.realize_onFormula (L.lhomWithConstants α) (M := M) ψ (v := d)).trans
      CompleteType.formula_mem_typeOf.symm)))

/-- Over a countable language, a complete theory `T` with `isomorphismSpectrum T ℵ₀ < 𝔠` has
countable finite type spaces `S_n(T)` for all `n : ℕ`. -/
theorem forall_countable_completeType_of_isomorphismSpectrum_aleph0_lt_continuum
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠) :
    ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := fun n ↦ by
  obtain ⟨M₀⟩ := hT.1; rcases finite_or_infinite M₀ with hM₀fin | hM₀inf
  · have _ := finite_completeType_of_finite_model hT M₀ n; infer_instance
  · by_contra hncnt; have hcont : (𝔠 : Cardinal.{max u v}) ≤ #(T.CompleteType (Fin n)) :=
      continuum_le_card_completeType_of_not_isScatteredSpace
        fun hsc ↦ hncnt (countable_completeType_of_isScatteredSpace hsc)
    have hsub {A B : CarrierModel T ℕ} (g : @Language.Equiv L ℕ ℕ A.1 B.1) :
        @Theory.realizedTypes L T ℕ A.1 A.nonempty A.is_model (Fin n) ⊆
          @Theory.realizedTypes L T ℕ B.1 B.nonempty B.is_model (Fin n) := by
      rintro _ ⟨v, rfl⟩; refine ⟨g ∘ v, SetLike.ext fun σ ↦ ?_⟩
      obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [@CompleteType.formula_mem_typeOf L T (Fin n) ℕ A.1 A.nonempty A.is_model v ψ,
        @CompleteType.formula_mem_typeOf L T (Fin n) ℕ B.1 B.nonempty B.is_model (g ∘ v) ψ]
      exact @ElementaryEmbedding.map_formula L ℕ ℕ A.1 B.1
        (@Language.Equiv.toElementaryEmbedding L ℕ ℕ A.1 B.1 g) (Fin n) ψ v
    let clsTypes : CarrierModelClasses T ℕ → Set (T.CompleteType (Fin n)) :=
      Quotient.lift (s := carrierModelIsoSetoid T ℕ)
        (fun S ↦ @Theory.realizedTypes L T ℕ S.1 S.nonempty S.is_model (Fin n))
        fun S₁ S₂ ⟨e⟩ ↦ Set.Subset.antisymm (hsub e)
          (hsub (@Language.Equiv.symm L ℕ ℕ S₁.1 S₂.1 e))
    have hcov : (⋃ q : CarrierModelClasses T ℕ, clsTypes q) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
      obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
      have hEE := elementarilyEquivalent_of_isComplete hT M₀ N
      have _ : Infinite N := not_finite_iff_infinite.mp fun hNfin ↦
        not_finite_iff_infinite.mpr hM₀inf
          ((PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff hEE).mpr hNfin)
      have _ : Countable (Set.range v) := (Set.countable_range v).to_subtype
      have hLcard : L.card ≤ (ℵ₀ : Cardinal.{max u v}) :=
        Cardinal.mk_le_aleph0_iff.mpr inferInstance
      obtain ⟨E, hvE, hEcard⟩ := L.exists_elementarySubstructure_card_eq (Set.range v)
        (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simp [hLcard]) (by simp [Cardinal.aleph0_le_mk])
      rw [← Cardinal.mk_nat] at hEcard; obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hEcard
      let SE : L.Structure ℕ := e.inducedStructure
      have hSET : @Theory.Model L ℕ SE T := @StrongHomClass.theory_model L E ℕ _ SE T _ _ _
        e.inducedStructureEquiv ((E.subtype.theory_model_iff T).mpr N.is_model)
      let vE : Fin n → E := fun i ↦ ⟨v i, hvE ⟨i, rfl⟩⟩
      refine Set.mem_iUnion.mpr ⟨CarrierModelClasses.mk ⟨SE, inferInstance, hSET⟩,
        e ∘ vE, SetLike.ext fun σ ↦ ?_⟩
      obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [@CompleteType.formula_mem_typeOf L T (Fin n) ℕ SE inferInstance hSET (e ∘ vE) ψ,
        CompleteType.formula_mem_typeOf]
      exact (@ElementaryEmbedding.map_formula L E ℕ _ SE
        (@Language.Equiv.toElementaryEmbedding L E ℕ _ SE e.inducedStructureEquiv)
        (Fin n) ψ vE).trans (E.subtype.map_formula ψ vE).symm
    have hsurj : Function.Surjective
        (fun x : Σ q : CarrierModelClasses T ℕ, clsTypes q ↦ x.2.1) := fun p ↦
      let ⟨q, hpq⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ p); ⟨⟨q, ⟨p, hpq⟩⟩, rfl⟩
    have hcls_le : ∀ q : CarrierModelClasses T ℕ, #(clsTypes q) ≤ (ℵ₀ : Cardinal.{max u v}) :=
      fun q ↦ Quotient.inductionOn q fun S ↦ by
        have hcnt : (@Theory.realizedTypes L T ℕ S.1 S.nonempty S.is_model (Fin n)).Countable :=
          Set.countable_range (@Theory.typeOf L T (Fin n) ℕ S.1 S.nonempty S.is_model)
        have _ := hcnt.to_subtype
        change #(@Theory.realizedTypes L T ℕ S.1 S.nonempty S.is_model (Fin n)) ≤ _
        exact Cardinal.mk_le_aleph0
    have hmul : (𝔠 : Cardinal.{max u v}) ≤ isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ :=
      calc (𝔠 : Cardinal.{max u v}) ≤ #(T.CompleteType (Fin n)) := hcont
        _ ≤ #(Σ q : CarrierModelClasses T ℕ, clsTypes q) := Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum (fun q ↦ #(clsTypes q)) := Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : CarrierModelClasses T ℕ ↦ (ℵ₀ : Cardinal.{max u v})) :=
            Cardinal.sum_le_sum _ _ hcls_le
        _ = isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
            simp [card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat]
    rcases le_or_gt (ℵ₀ : Cardinal.{max u v}) (isomorphismSpectrum T (ℵ₀ : Cardinal.{0})) with
        hinf | hfin
    · rw [Cardinal.mul_eq_max hinf le_rfl, max_eq_left hinf] at hmul; exact hlt.not_ge hmul
    · have h1 : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * (ℵ₀ : Cardinal.{max u v}) ≤
          ℵ₀ * ℵ₀ :=
        mul_le_mul' hfin.le le_rfl
      rw [Cardinal.mul_eq_max le_rfl le_rfl, max_self] at h1
      exact Cardinal.aleph0_lt_continuum.not_ge (hmul.trans h1)

/-- **Vaught's Never-Two Theorem**: no complete theory $T$ in a countable language has exactly two
non-isomorphic countable models, i.e., $I(T, \aleph_0) \ne 2$. -/
theorem vaught_neverTwoCountableModels_preliminary [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≠ 2 := by
  intro hspec
  have hpos : 0 < isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) := by rw [hspec]; norm_num
  have hsmall := forall_countable_completeType_of_isomorphismSpectrum_aleph0_lt_continuum hT
    (by rw [hspec]; exact lt_trans (by norm_num) Cardinal.aleph0_lt_continuum)
  have _ := countable_functions_of_symbols (L := L)
  have _ := countable_relations_of_symbols (L := L)
  obtain ⟨Minf, _, _, _, hMinfCard⟩ := isomorphismSpectrum_pos_iff_exists_structure.mp hpos
  have hMinfInf : Infinite Minf := Cardinal.infinite_iff.mpr (by rw [hMinfCard])
  obtain ⟨M₀, sM₀, hM₀p⟩ := exists_prime_of_countable_completeType.{u, v, max u v} hT hsmall
  obtain ⟨hM₀ne, hM₀mod, hM₀cnt, hM₀atom⟩ := (isPrime_iff_countable_and_isAtomic hT).mp hM₀p
  obtain ⟨M₁, sM₁, hM₁ne, hM₁cnt, hM₁mod, hM₁sat0, -⟩ :=
    exists_countable_saturated_model_of_isSmall hT hsmall
  have hInfOfMod : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M :=
    fun M _ _ _ ↦ not_finite_iff_infinite.mp fun hfin ↦ (not_finite_iff_infinite.mpr hMinfInf)
      ((PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff
        (elementarilyEquivalent_of_isComplete hT Minf M)).mpr hfin)
  have hnotcat : ¬ (ℵ₀ : Cardinal.{0}).Categorical T := fun hcat ↦ by
    have hle := PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_le_one.mp hcat
    rw [hspec] at hle; exact (by norm_num : ¬ ((2 : Cardinal.{max u v}) ≤ 1)) hle
  have hnotallIso : ¬ ∀ (n : ℕ) (p : T.CompleteType (Fin n)),
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p :=
    fun hall ↦ hnotcat (categorical_aleph0_of_forall_isIsolated hT hall)
  push Not at hnotallIso; obtain ⟨n, p, hp_noniso⟩ := hnotallIso
  obtain ⟨a, ha⟩ := exists_typeOf_eq_of_isLambdaSaturated_aleph0 hT hM₁sat0 p
  have hM₀_ne_M₁ : IsEmpty (M₀ ≃[L] M₁) := ⟨fun e ↦
    hp_noniso (ha ▸ (isAtomic_iff_typeOf_isIsolated hT).mp ((equiv_isAtomic_iff e).mp hM₀atom) n a)⟩
  let _ : (constantsOn (Fin n)).Structure M₁ := constantsOn.structure a
  let T' : L[[Fin n]].Theory := L[[Fin n]].completeTheory M₁
  have hT'comp : T'.IsComplete := completeTheory.isComplete L[[Fin n]] M₁
  have hT'small : ∀ m : ℕ, Countable (T'.CompleteType (Fin m)) :=
    withConstants_fin_countable_completeTypes
      (countable_completeTypes_mono (fun σ hσ ↦ Theory.realize_sentence_of_mem T hσ) hsmall)
  obtain ⟨M₂, sM₂, hM₂p⟩ := exists_prime_of_countable_completeType.{u, v, max u v} hT'comp hT'small
  obtain ⟨hM₂ne, hM₂mod, hM₂cnt, hM₂atom⟩ := (isPrime_iff_countable_and_isAtomic hT'comp).mp hM₂p
  let sM₂L : L.Structure M₂ := (L.lhomWithConstants (Fin n)).reduct M₂
  have hM₂exp : @LHom.IsExpansionOn L L[[Fin n]] (L.lhomWithConstants (Fin n)) M₂ sM₂L sM₂ :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hM₂modL : @Theory.Model L M₂ sM₂L T :=
    model_reduct_of_withConstants (T := T) (M := M₁) hM₁mod inferInstance
  have hM₂_ne_M₀ : IsEmpty (@Language.Equiv L M₀ M₂ sM₀ sM₂L) := ⟨fun e ↦ by
    let _ := sM₂L; have hM₂atomL := (equiv_isAtomic_iff e).mp hM₀atom
    let c : Fin n → M₂ := fun i ↦ (L.con i : M₂)
    have hc_type : @Theory.typeOf L T (Fin n) M₂ sM₂L hM₂ne hM₂modL c = p := by
      rw [← ha]; apply SetLike.ext; intro σ; obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf]
      let τ : L[[Fin n]].Sentence := BoundedFormula.constantsVarsEquiv.symm (ψ.relabel Sum.inl)
      have hM₁τ : M₁ ⊨ τ ↔ ψ.Realize a := by
        change Formula.Realize τ default ↔ _
        rw [realize_constantsVarsEquiv_symm_formula inferInstance, Formula.realize_relabel]; rfl
      have hM₂τ : M₂ ⊨ τ ↔ @Formula.Realize L M₂ sM₂L (Fin n) ψ c := by
        change Formula.Realize τ default ↔ _
        rw [realize_constantsVarsEquiv_symm_formula hM₂exp, Formula.realize_relabel]; rfl
      exact hM₂τ.symm.trans
        (((elementarilyEquivalent_of_isComplete hT'comp M₁ M₂).realize_sentence τ).symm.trans hM₁τ)
    exact hp_noniso (hc_type ▸ (isAtomic_iff_typeOf_isIsolated hT).mp hM₂atomL n c)⟩
  obtain ⟨e21⟩ := @pigeonhole_three_models_of_spectrum_two L T hspec M₀ M₁ M₂ sM₀ sM₁ sM₂L
    hM₀cnt hM₁cnt hM₂cnt (hInfOfMod M₀) (hInfOfMod M₁) (by let _ := sM₂L; exact hInfOfMod M₂)
    hM₀mod hM₁mod hM₂modL hM₀_ne_M₁ hM₂_ne_M₀
  have hM₂satT' : L[[Fin n]].IsLambdaSaturated M₂ ℵ₀ :=
    isLambdaSaturated_withConstants_fin_aleph0 hM₂exp ((e21.isLambdaSaturated_iff).mpr hM₁sat0)
  exact hnotcat (categorical_aleph0_of_forall_isIsolated hT fun k r ↦ by
    have _ : Finite (T.CompleteType (Fin k)) :=
      finite_completeType_of_withConstants_finite hT hM₁mod hM₁sat0 inferInstance k
        (finite_completeType_of_forall_isIsolated fun q ↦ by
          obtain ⟨d, hd⟩ := exists_typeOf_eq_of_isLambdaSaturated_aleph0 hT'comp hM₂satT' q
          exact hd ▸ (isAtomic_iff_typeOf_isIsolated hT'comp).mp hM₂atom k d)
    rw [PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton,
      ← isClosed_compl_iff]
    exact (Set.toFinite ({r}ᶜ : Set (T.CompleteType (Fin k)))).isClosed)

/-- **Cantor–Bendixson, Prime, Saturated, and Never-Two Synthesis for Small Complete Theories**:
for any complete theory $T$ in a countable language $L$ with countable finite type spaces $S_n(T)$:
(a) every finite type space $S_n(T)$ is scattered and every type $p \in S_n(T)$ has ordinal
    Cantor–Bendixson rank $< \top$;
(b) $T$ admits a countable atomic prime model, unique up to isomorphism;
(c) $T$ admits a countable $\aleph_0$-saturated (hence saturated) model, unique up to
    isomorphism among countable $\aleph_0$-saturated models of $T$;
(d) $I(T, \aleph_0) \ne 2$. -/
theorem cantorBendixson_scattered_prime_and_saturated_of_small [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hsmall : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    (∀ n : ℕ, IsScatteredSpace (T.CompleteType (Fin n)) ∧
      ∀ p : T.CompleteType (Fin n), stoneCBRankPoint p < ⊤) ∧
    (∃ (M₀ : Type (max u v)) (_ : L.Structure M₀),
      (Nonempty M₀ ∧ M₀ ⊨ T ∧
        ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → Nonempty (M₀ ↪ₑ[L] N)) ∧
      Countable M₀ ∧
      (∀ (n : ℕ) (a : Fin n → M₀), ∃ φ : L.BoundedFormula Empty n,
        φ.Realize Empty.elim a ∧
        ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M₀ ⊨ (φ.imp ψ).alls) ∧
      ∀ (N : Type (max u v)) [L.Structure N],
        (Nonempty N ∧ N ⊨ T ∧
          ∀ (P : Type (max u v)) [L.Structure P] [Nonempty P], P ⊨ T → Nonempty (N ↪ₑ[L] P)) →
        Nonempty (M₀ ≃[L] N)) ∧
    (∃ (M₁ : Type (max u v)) (_ : L.Structure M₁),
      Nonempty M₁ ∧ Countable M₁ ∧ M₁ ⊨ T ∧ L.IsLambdaSaturated M₁ ℵ₀ ∧ L.IsSaturated M₁ ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] [Countable N] [N ⊨ T],
        L.IsLambdaSaturated N ℵ₀ → Nonempty (M₁ ≃[L] N)) ∧
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≠ 2 := by
  have hcb : ∀ n : ℕ, IsScatteredSpace (T.CompleteType (Fin n)) ∧
      ∀ p : T.CompleteType (Fin n), stoneCBRankPoint p < ⊤ :=
    fun n ↦ (countableTypeSpaces_iff_scattered_allCBFinite T n).mp (hsmall n)
  have hprime := (vaught_atomicPrimeModel_exists_unique.{u, v, max u v} hT).2.2.2 fun n ↦ (hcb n).1
  obtain ⟨M₁, sM₁, hM₁ne, hM₁cnt, hM₁mod, hM₁sat0, hM₁sat⟩ :=
    exists_countable_saturated_model_of_isSmall hT hsmall
  refine ⟨hcb, hprime, ⟨M₁, sM₁, hM₁ne, hM₁cnt, hM₁mod, hM₁sat0, hM₁sat,
    fun N _ _ _ _ hNsat ↦ nonempty_equiv_of_countable_isLambdaSaturated_aleph0
      (elementarilyEquivalent_of_isComplete hT M₁ N) hM₁sat0 hNsat⟩,
    vaught_neverTwoCountableModels_preliminary hT⟩

end CountableSaturatedAndVaught

/-! ### 3. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness: in the empty language on `Fin 2`, every type space `S_n` is finite, hence
scattered with Cantor–Bendixson rank `0` and positive degree. -/
theorem stoneCBRank_empty_fin_two (n : ℕ) :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    IsScatteredSpace ((Language.empty.completeTheory (Fin 2)).CompleteType (Fin n)) ∧
    stoneCBRank (Set.univ : Set ((Language.empty.completeTheory (Fin 2)).CompleteType (Fin n))) =
      (0 : Ordinal.{0}) ∧
    1 ≤ stoneCBDegree
      (Set.univ : Set ((Language.empty.completeTheory (Fin 2)).CompleteType (Fin n))) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let T₂ := Language.empty.completeTheory (Fin 2); have _ : Finite (T₂.CompleteType (Fin n)) :=
    finite_completeType_of_finite_model (completeTheory.isComplete Language.empty (Fin 2)) (Fin 2) n
  have hne : (Set.univ : Set (T₂.CompleteType (Fin n))).Nonempty :=
    ⟨T₂.typeOf (fun _ ↦ (0 : Fin 2)), Set.mem_univ _⟩
  have hrank : stoneCBRank (Set.univ : Set (T₂.CompleteType (Fin n))) = (0 : Ordinal.{0}) :=
    (stoneCBRank_eq_zero_of_nonempty_iff isClosed_univ hne).mpr Set.finite_univ
  refine ⟨isScatteredSpace_iff_perfectKernel_eq_empty.mpr ((isScatteredStoneSet_iff _).mp
    ((stoneCBRank_lt_top_iff isClosed_univ).mp (hrank ▸ WithTop.coe_lt_top _))), hrank, ?_⟩
  rw [stoneCBDegree_of_eq_coe hrank, stoneCBDerivative_zero]
  exact Nat.succ_le_of_lt ((Set.ncard_pos Set.finite_univ).mpr hne)

/-- Positive witness: `Language.empty.infiniteTheory` has scattered countable type spaces,
a countable model that is simultaneously prime and saturated, and `I(T, ℵ₀) = 1 ≠ 2`. -/
theorem empty_infiniteTheory_scattered_prime_saturated :
    (∀ n : ℕ, IsScatteredSpace (Language.empty.infiniteTheory.CompleteType (Fin n))) ∧
    (∃ (M : Type) (_ : Language.empty.Structure M),
      Nonempty M ∧ M ⊨ Language.empty.infiniteTheory ∧
      (∀ (N : Type) [Language.empty.Structure N] [Nonempty N],
        N ⊨ Language.empty.infiniteTheory → Nonempty (M ↪ₑ[Language.empty] N)) ∧
      Language.empty.IsSaturated M) ∧
    isomorphismSpectrum Language.empty.infiniteTheory (ℵ₀ : Cardinal.{0}) ≠ 2 := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have hcomp : Language.empty.infiniteTheory.IsComplete :=
    PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_infinite_models
      ⟨⟨ℕ⟩⟩ fun M _ hM _ ↦ (Language.model_infiniteTheory_iff Language.empty).mp hM
  have hEq : isomorphismSpectrum Language.empty.infiniteTheory (ℵ₀ : Cardinal.{0}) = 1 :=
    isomorphismSpectrum_empty_infiniteTheory_of_aleph0_le le_rfl
  have hsmall := forall_countable_completeType_of_isomorphismSpectrum_aleph0_lt_continuum hcomp
    (by rw [hEq]; exact lt_trans (by norm_num) Cardinal.aleph0_lt_continuum)
  obtain ⟨M, sM, hMne, hMcnt, hMmod, -, hMsat⟩ :=
    exists_countable_saturated_model_of_isSmall hcomp hsmall
  obtain ⟨M₀, sM₀, hM₀p⟩ := exists_prime_of_countable_completeType.{0, 0, 0} hcomp hsmall
  obtain ⟨hM₀ne, hM₀mod, hM₀cnt, -⟩ := (isPrime_iff_countable_and_isAtomic hcomp).mp hM₀p
  have _ : Infinite M₀ := (Language.model_infiniteTheory_iff Language.empty).mp hM₀mod
  have _ : Infinite M := (Language.model_infiniteTheory_iff Language.empty).mp hMmod
  have hcat : (ℵ₀ : Cardinal.{0}).Categorical Language.empty.infiniteTheory := by
    rw [PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_le_one, hEq]
  obtain ⟨e⟩ := PaperLib.Cardinal.Categorical.nonempty_equiv hcat M₀ M
    (le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hM₀cnt) (Cardinal.aleph0_le_mk M₀))
    (le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hMcnt) (Cardinal.aleph0_le_mk M))
  exact ⟨fun n ↦ ((countableTypeSpaces_iff_scattered_allCBFinite _ n).mp (hsmall n)).1,
    ⟨M, sM, hMne, hMmod, fun N _ _ hNT ↦
      let ⟨f⟩ := hM₀p.2.2 N hNT; ⟨f.comp e.symm.toElementaryEmbedding⟩, hMsat⟩,
    vaught_neverTwoCountableModels_preliminary hcomp⟩

/-- Negative sharpness witness: in `TauCeti.natPredicateLanguage` on `Set ℕ` with unary predicates
$P_i(S) \iff i \in S$, the $1$-type space is NOT scattered and admits a continuous surjection onto
`ℕ → Bool`. -/
theorem not_isScatteredSpace_natPredicate_set_nat :
    let _ : TauCeti.natPredicateLanguage.Structure (Set ℕ) :=
      { RelMap := fun | .pred i => fun xs ↦ i ∈ xs 0 }
    ¬ IsScatteredSpace
        ((TauCeti.natPredicateLanguage.completeTheory (Set ℕ)).CompleteType (Fin 1)) ∧
    ∃ g : (TauCeti.natPredicateLanguage.completeTheory (Set ℕ)).CompleteType (Fin 1) →
        (ℕ → Bool),
      Continuous g ∧ Function.Surjective g := by
  let _ : TauCeti.natPredicateLanguage.Structure (Set ℕ) :=
    { RelMap := fun | .pred i => fun xs ↦ i ∈ xs 0 }
  let L₀ := TauCeti.natPredicateLanguage; let T₀ := L₀.completeTheory (Set ℕ)
  have _ : IsEmpty (Σ k, L₀.Functions k) := ⟨fun ⟨_, f⟩ ↦ Empty.elim f⟩
  have _ : Countable L₀.Symbols := @instCountableSum _ _ inferInstance inferInstance
  have hncnt : ¬ Countable (T₀.CompleteType (Fin 1)) := fun _ ↦ by
    have hinj : Function.Injective (fun S : Set ℕ ↦ T₀.typeOf (fun _ : Fin 1 ↦ S)) := by
      intro S₁ S₂ hEq; ext i
      let φi : L₀.Formula (Fin 1) :=
        BoundedFormula.rel (TauCeti.NatPredicateRel.pred i : L₀.Relations 1)
          (fun _ ↦ Term.var (Sum.inl 0))
      have hmem (S : Set ℕ) : Formula.equivSentence φi ∈ T₀.typeOf (fun _ : Fin 1 ↦ S) ↔ i ∈ S :=
        CompleteType.formula_mem_typeOf
      have h₁ := hmem S₁; rw [dsimp% hEq] at h₁; exact h₁.symm.trans (hmem S₂)
    have _ : Countable (Set ℕ) := hinj.countable; obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_injective (Function.surjInv hf)
      (Function.LeftInverse.injective (Function.rightInverse_surjInv hf))
  have hns : ¬ IsScatteredSpace (T₀.CompleteType (Fin 1)) :=
    fun hsc ↦ hncnt (countable_completeType_of_isScatteredSpace hsc)
  exact ⟨hns, exists_continuous_surjection_cantor_of_not_isScatteredSpace hns⟩

end Witnesses

end PaperLib.ModelTheory.MorleyKPTValued
