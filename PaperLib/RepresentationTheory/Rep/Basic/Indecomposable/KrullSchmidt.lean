/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Rep.Basic.Indecomposable.FittingLemma
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.KrullSchmidt.Cancellation
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import TauCeti.RingTheory.KrullSchmidt.Exchange
import TauCeti.RingTheory.KrullSchmidt.Existence
import TauCeti.RingTheory.KrullSchmidt.Uniqueness

/-!
# The Krull–Schmidt–Remak–Azumaya Theorem for Modules

This module establishes the full Krull–Schmidt–Remak–Azumaya decomposition, exchange, uniqueness,
and cancellation theory for modules over an arbitrary ring `R`.

## Main declarations

* `PaperLib.Module.Indecomp.exists_indecomp_directSum`: every module that is either Noetherian
  or Artinian decomposes as a finite internal direct sum of indecomposable submodules.
* `PaperLib.Module.Indecomp.exists_indecomp_linearEquiv_directSum`: external direct-sum form of
  existence for any Noetherian or Artinian module.
* `PaperLib.Module.Indecomp.exists_indecomp_summand`: every nontrivial Noetherian or Artinian
  module admits an indecomposable direct summand.
* `PaperLib.Module.Indecomp.krull_schmidt_exchange`: Azumaya's exchange lemma for an internal
  direct sum of indecomposable submodules against a direct summand with local endomorphism ring.
* `PaperLib.Module.Indecomp.krull_schmidt_exchange_directSum`: external direct-sum exchange lemma
  producing both `A ≃ₗ[R] N j₀` and `B ≃ₗ[R] ⨁ j ≠ j₀, N j` from `(A × B) ≃ₗ[R] ⨁ j, N j`.
* `PaperLib.Module.Indecomp.krull_schmidt_uniqueness`: Azumaya's uniqueness theorem: if
  `(⨁ i : I, M i) ≃ₗ[R] (⨁ j : J, N j)` with `J` finite, each `M i` having local
  endomorphism ring and each `N j` indecomposable, then there is a bijection `σ : I ≃ J` with
  `M i ≃ₗ[R] N (σ i)` for all `i`.
* `PaperLib.Module.Indecomp.krull_schmidt_remak`: combined existence and uniqueness for
  finite-length modules.
* `PaperLib.Module.Indecomp.directSum_cancel_left_of_isLocalRing_end`,
  `PaperLib.Module.Indecomp.directSum_cancel_right_of_isLocalRing_end`,
  `PaperLib.Module.Indecomp.directSum_cancel_left_of_isFiniteLength`, and
  `PaperLib.Module.Indecomp.directSum_cancel_right_of_isFiniteLength`: direct-sum cancellation
  for summands with local endomorphism rings and for finite-length summands.
-/

public section

namespace PaperLib.Module.Indecomp

open DirectSum

universe u v w x y z

/-! ### Existence of finite indecomposable direct-sum decompositions -/

section Existence

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Every direct summand of a Noetherian module decomposes as a finite internal direct sum of
indecomposable submodules, proved by well-founded induction on the complementary submodule under
the ascending chain condition. -/
private theorem exists_finset_indecomp_of_isCompl_noetherian [IsNoetherian R M] :
    ∀ (K Q : Submodule R M), IsCompl Q K →
      ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
        s.SupIndep id ∧ s.sup id = Q := by
  classical
  intro K
  induction K using WellFoundedGT.induction with
  | ind K ih =>
  intro Q hQK
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · exact ⟨∅, by simp, Finset.supIndep_empty _, by simp⟩
  by_cases hind : IsIndecomposableModule R Q
  · exact ⟨{Q}, by simpa using hind, Finset.supIndep_singleton _ _, by simp⟩
  obtain ⟨Q₁, Q₂, hQ₁Q, hQ₂Q, hd, hs⟩ :=
    TauCeti.exists_lt_lt_of_not_isIndecomposableModule hQ hind
  have hQ₁_ne : Q₁ ≠ ⊥ := fun h ↦ hQ₂Q.ne (by simpa [h] using hs)
  have hQ₂_ne : Q₂ ≠ ⊥ := fun h ↦ hQ₁Q.ne (by simpa [h] using hs)
  have hcompl1 : IsCompl Q₁ (K ⊔ Q₂) := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx₁ hxK₂
      obtain ⟨k, hk, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hxK₂
      have hkQ : k ∈ Q := by
        have hsub : (k + q₂) - q₂ ∈ Q := Q.sub_mem (hQ₁Q.le hx₁) (hQ₂Q.le hq₂)
        simpa using hsub
      have hk0 : k = 0 := Submodule.disjoint_def.mp hQK.disjoint k hkQ hk
      subst hk0
      rw [zero_add] at hx₁ ⊢
      exact Submodule.disjoint_def.mp hd q₂ hx₁ hq₂
    · rw [sup_comm K Q₂, ← sup_assoc, hs, hQK.sup_eq_top]
  have hcompl2 : IsCompl Q₂ (K ⊔ Q₁) := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx₂ hxK₁
      obtain ⟨k, hk, q₁, hq₁, rfl⟩ := Submodule.mem_sup.mp hxK₁
      have hkQ : k ∈ Q := by
        have hsub : (k + q₁) - q₁ ∈ Q := Q.sub_mem (hQ₂Q.le hx₂) (hQ₁Q.le hq₁)
        simpa using hsub
      have hk0 : k = 0 := Submodule.disjoint_def.mp hQK.disjoint k hkQ hk
      subst hk0
      rw [zero_add] at hx₂ ⊢
      exact Submodule.disjoint_def.mp hd.symm q₁ hx₂ hq₁
    · rw [sup_comm K Q₁, ← sup_assoc, sup_comm Q₂ Q₁, hs, hQK.sup_eq_top]
  have hKlt1 : K < K ⊔ Q₂ := lt_of_le_of_ne le_sup_left fun heq ↦
    hQ₂_ne (eq_bot_iff.mpr (hQK.disjoint hQ₂Q.le (heq ▸ le_sup_right)))
  have hKlt2 : K < K ⊔ Q₁ := lt_of_le_of_ne le_sup_left fun heq ↦
    hQ₁_ne (eq_bot_iff.mpr (hQK.disjoint hQ₁Q.le (heq ▸ le_sup_right)))
  obtain ⟨s₁, hs₁, hs₁i, hs₁s⟩ := ih (K ⊔ Q₂) hKlt1 Q₁ hcompl1
  obtain ⟨s₂, hs₂, hs₂i, hs₂s⟩ := ih (K ⊔ Q₁) hKlt2 Q₂ hcompl2
  refine ⟨s₁ ∪ s₂, fun P hP ↦ ?_, hs₁i.union hs₂i ?_, ?_⟩
  · rcases Finset.mem_union.mp hP with h | h
    exacts [hs₁ P h, hs₂ P h]
  · rwa [hs₁s, hs₂s]
  · rw [Finset.sup_union, hs₁s, hs₂s, hs]

/-- **Existence of an indecomposable decomposition (Artinian case)**: every Artinian module is
the internal direct sum of a finite set of indecomposable submodules. -/
theorem exists_indecomp_directSum_of_isArtinian [IsArtinian R M] :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule R M) :=
  TauCeti.exists_isInternal_isIndecomposableModule

/-- **Existence of an indecomposable decomposition (Noetherian case)**: every Noetherian module
is the internal direct sum of a finite set of indecomposable submodules. -/
theorem exists_indecomp_directSum_of_isNoetherian [IsNoetherian R M] :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule R M) := by
  obtain ⟨s, hs, hsi, hss⟩ := exists_finset_indecomp_of_isCompl_noetherian (⊥ : Submodule R M)
    (⊤ : Submodule R M) isCompl_top_bot
  refine ⟨s, hs, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hsi.independent, ?_⟩⟩
  simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hss

/-- **Existence of an indecomposable direct-sum decomposition**: any module that is either
Noetherian or Artinian decomposes as a finite internal direct sum of indecomposable submodules. -/
theorem exists_indecomp_directSum (hM : IsNoetherian R M ∨ IsArtinian R M) :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule R M) := by
  rcases hM with hN | hA
  · exact exists_indecomp_directSum_of_isNoetherian
  · exact exists_indecomp_directSum_of_isArtinian

/-- **External direct-sum existence**: any module that is either Noetherian or Artinian is
linearly equivalent to a finite external direct sum of indecomposable submodules. -/
theorem exists_indecomp_linearEquiv_directSum (hM : IsNoetherian R M ∨ IsArtinian R M) :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      Nonempty (M ≃ₗ[R] ⨁ P : s, (P : Submodule R M)) := by
  obtain ⟨s, hs, hsi⟩ := exists_indecomp_directSum hM
  exact ⟨s, hs, ⟨(LinearEquiv.ofBijective (coeLinearMap fun P : s ↦ (P : Submodule R M)) hsi).symm⟩⟩

/-- Every module of finite length decomposes as a finite internal direct sum of indecomposable
submodules. -/
theorem exists_indecomp_directSum_of_isFiniteLength (hM : IsFiniteLength R M) :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule R M) :=
  exists_indecomp_directSum (Or.inr (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).2)

/-- Every module that is finite-dimensional over a division ring acting via a scalar tower
decomposes as a finite internal direct sum of indecomposable submodules. -/
theorem exists_indecomp_directSum_of_finiteDimensional (k : Type*) [DivisionRing k]
    [SMul k R] [Module k M] [IsScalarTower k R M] [FiniteDimensional k M] :
    ∃ s : Finset (Submodule R M), (∀ P ∈ s, IsIndecomposableModule R P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule R M) :=
  TauCeti.exists_isInternal_isIndecomposableModule_of_finiteDimensional k

/-- Every nontrivial Noetherian or Artinian module admits an indecomposable direct summand. -/
theorem exists_indecomp_summand (hM : IsNoetherian R M ∨ IsArtinian R M) [Nontrivial M] :
    ∃ P Q : Submodule R M, IsCompl P Q ∧ IsIndecomposableModule R P := by
  classical
  obtain ⟨s, hs, hsi⟩ := exists_indecomp_directSum hM
  obtain ⟨P, hP⟩ : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have htop : (⊤ : Submodule R M) = ⊥ := by
      rw [← hsi.submodule_iSup_eq_top]
      simp
    exact top_ne_bot htop
  have hsup : (⨆ Q : s, (Q : Submodule R M)) = ⊤ := hsi.submodule_iSup_eq_top
  refine ⟨P, ⨆ (Q : s) (_ : Q ≠ ⟨P, hP⟩), (Q : Submodule R M), ?_, hs P hP⟩
  exact hsi.submodule_iSupIndep.isCompl_biSup_ne hsup ⟨P, hP⟩

end Existence

/-! ### Azumaya's exchange lemma -/

section Exchange

variable {R : Type u} [Ring R]

/-- **Azumaya / Krull–Schmidt exchange lemma (internal form)**: if `M` is the internal direct sum
of a finite family `Q : I → Submodule R M` of indecomposable submodules and `N` is a direct
summand of `M` (with complement `S`) whose endomorphism ring `Module.End R N` is local, then
there exists `i₀ : I` such that `N ≃ₗ[R] Q i₀` and `N` is complementary to `⨆ j ≠ i₀, Q j`. -/
theorem krull_schmidt_exchange {M : Type v} [AddCommGroup M] [Module R M]
    {I : Type w} [Finite I] {Q : I → Submodule R M}
    (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤)
    (hQind : ∀ i, IsIndecomposableModule R (Q i))
    {N S : Submodule R M} [IsLocalRing (Module.End R N)] (hNS : IsCompl N S) :
    ∃ i₀ : I, Nonempty (N ≃ₗ[R] Q i₀) ∧ IsCompl N (⨆ j, ⨆ (_ : j ≠ i₀), Q j) :=
  TauCeti.exists_linearEquiv_and_isCompl_biSup_ne hQi hQt hQind hNS

/-- **Azumaya / Krull–Schmidt exchange lemma (external direct-sum form)**: if
`A × B ≃ₗ[R] ⨁ j : J, N j` with `J` finite, `Module.End R A` local, and each `N j`
indecomposable, then there exists `j₀ : J` such that `A ≃ₗ[R] N j₀` and
`B ≃ₗ[R] ⨁ j : {j : J // j ≠ j₀}, N j`. -/
theorem krull_schmidt_exchange_directSum
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {J : Type x} [Finite J]
    {N : J → Type y} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [IsLocalRing (Module.End R A)]
    (hN : ∀ j, IsIndecomposableModule R (N j))
    (e : (A × B) ≃ₗ[R] ⨁ j, N j) :
    ∃ j₀ : J, Nonempty (A ≃ₗ[R] N j₀) ∧
      Nonempty (B ≃ₗ[R] ⨁ j : {j : J // j ≠ j₀}, N j.1) := by
  classical
  obtain ⟨Q, hQi, hQt, hQe⟩ := TauCeti.exists_iSupIndep_linearEquiv_of_directSum e
  let N' : Submodule R (A × B) := LinearMap.range (LinearMap.inl R A B)
  let S' : Submodule R (A × B) := LinearMap.range (LinearMap.inr R A B)
  have eA : A ≃ₗ[R] N' := LinearEquiv.ofInjective (LinearMap.inl R A B) LinearMap.inl_injective
  have eB : B ≃ₗ[R] S' := LinearEquiv.ofInjective (LinearMap.inr R A B) LinearMap.inr_injective
  have hNS : IsCompl N' S' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      rintro ⟨a, b⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
      exact Prod.ext (Prod.ext_iff.mp hb').1.symm (Prod.ext_iff.mp ha').2.symm
    · rw [Submodule.eq_top_iff']
      rintro ⟨a, b⟩
      rw [Submodule.mem_sup]
      exact ⟨(a, 0), ⟨a, rfl⟩, (0, b), ⟨b, rfl⟩, by simp⟩
  have : IsLocalRing (Module.End R N') := eA.conjRingEquiv.isLocalRing
  obtain ⟨j₀, ⟨eN'Q⟩, hexch⟩ := krull_schmidt_exchange hQi hQt
    (fun j ↦ (hN j).of_linearEquiv (hQe j).some) hNS
  let s : Set J := {j | j ≠ j₀}
  let T : Submodule R (A × B) := ⨆ j ∈ s, Q j
  have hST : S' ≃ₗ[R] T :=
    (Submodule.quotientEquivOfIsCompl N' S' hNS).symm ≪≫ₗ
      Submodule.quotientEquivOfIsCompl N' T hexch
  have hT_int : DirectSum.IsInternal (fun j : s ↦ (Q j).comap T.subtype) :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep s (hQi.comp Subtype.val_injective)
  have hT_equiv : T ≃ₗ[R] ⨁ j : s, ((Q j).comap T.subtype) :=
    (LinearEquiv.ofBijective (coeLinearMap fun j : s ↦ (Q j).comap T.subtype) hT_int).symm
  have hQ_equiv : ∀ j : s, ((Q j).comap T.subtype) ≃ₗ[R] N j.1 := fun j ↦
    Submodule.comapSubtypeEquivOfLe (le_biSup Q j.2) ≪≫ₗ (hQe j.1).some.symm
  have hsum_equiv : (⨁ j : s, ((Q j).comap T.subtype)) ≃ₗ[R] ⨁ j : s, N j.1 :=
    DFinsupp.mapRange.linearEquiv hQ_equiv
  refine ⟨j₀, ⟨eA ≪≫ₗ eN'Q ≪≫ₗ (hQe j₀).some.symm⟩, ⟨eB ≪≫ₗ hST ≪≫ₗ hT_equiv ≪≫ₗ hsum_equiv⟩⟩

end Exchange

/-! ### Krull–Schmidt–Remak–Azumaya uniqueness -/

section Uniqueness

variable {R : Type u} [Ring R]

/-- **Krull–Schmidt–Remak–Azumaya uniqueness theorem (external direct-sum form)**: if
`(⨁ i : I, M i) ≃ₗ[R] (⨁ j : J, N j)` with `J` finite, where each `M i` has a local
endomorphism ring and each `N j` is indecomposable, then there exists a bijection `σ : I ≃ J`
such that `M i ≃ₗ[R] N (σ i)` for every `i : I`. -/
theorem krull_schmidt_uniqueness
    {I : Type w} {J : Type x} [Finite J]
    {M : I → Type y} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : J → Type z} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (e : (⨁ i, M i) ≃ₗ[R] ⨁ j, N j)
    (hM : ∀ i, IsLocalRing (Module.End R (M i)))
    (hN : ∀ j, IsIndecomposableModule R (N j)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (M i ≃ₗ[R] N (σ i)) :=
  TauCeti.exists_equiv_linearEquiv_of_directSumEquiv e hM hN

/-- Under the hypotheses of `krull_schmidt_uniqueness`, the index types `I` and `J` have the
same cardinality. -/
theorem krull_schmidt_card_eq
    {I : Type w} {J : Type x} [Finite J]
    {M : I → Type y} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : J → Type z} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (e : (⨁ i, M i) ≃ₗ[R] ⨁ j, N j)
    (hM : ∀ i, IsLocalRing (Module.End R (M i)))
    (hN : ∀ j, IsIndecomposableModule R (N j)) :
    Nat.card I = Nat.card J :=
  let ⟨σ, _⟩ := krull_schmidt_uniqueness e hM hN
  Nat.card_eq_of_bijective σ σ.bijective

/-- **Krull–Schmidt–Azumaya uniqueness (internal form)**: for two internal direct-sum
decompositions of a module `X`, where the first family has local endomorphism rings and the
second is finite and consists of indecomposable submodules, there is an index bijection matching
isomorphic summands. -/
theorem krull_schmidt_uniqueness_internal {X : Type v} [AddCommGroup X] [Module R X]
    {I : Type w} {J : Type x} [Finite J]
    {P : I → Submodule R X} {Q : J → Submodule R X}
    (hPi : iSupIndep P) (hPt : ⨆ i, P i = ⊤)
    (hPloc : ∀ i, IsLocalRing (Module.End R (P i)))
    (hQi : iSupIndep Q) (hQt : ⨆ j, Q j = ⊤)
    (hQind : ∀ j, IsIndecomposableModule R (Q j)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (P i ≃ₗ[R] Q (σ i)) :=
  TauCeti.exists_equiv_linearEquiv_of_isLocalRing_end hPi hPt hPloc hQi hQt hQind

/-- **Krull–Schmidt–Remak uniqueness for finite-length modules (external form)**: any two
external direct-sum decompositions of a finite-length module into indecomposable modules have
matching summands up to a bijection of their index types (which are automatically finite). -/
theorem krull_schmidt_uniqueness_of_isFiniteLength {X : Type v} [AddCommGroup X] [Module R X]
    (hX : IsFiniteLength R X)
    {I : Type w} {J : Type x}
    {M : I → Type y} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : J → Type z} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (eM : X ≃ₗ[R] ⨁ i, M i) (eN : X ≃ₗ[R] ⨁ j, N j)
    (hM : ∀ i, IsIndecomposableModule R (M i))
    (hN : ∀ j, IsIndecomposableModule R (N j)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (M i ≃ₗ[R] N (σ i)) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hX
  exact TauCeti.exists_equiv_linearEquiv_of_directSum eM eN hM hN

/-- **The Krull–Schmidt–Remak theorem (combined existence and uniqueness)**: every module `M`
of finite length decomposes as a finite internal direct sum of indecomposable submodules, and
any two such decompositions are matched by a bijection preserving isomorphism classes. -/
theorem krull_schmidt_remak {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) :
    ∃ s : Finset (Submodule R M),
      (∀ P ∈ s, IsIndecomposableModule R P) ∧
      (DirectSum.IsInternal fun P : s ↦ (P : Submodule R M)) ∧
      ∀ t : Finset (Submodule R M),
        (∀ Q ∈ t, IsIndecomposableModule R Q) →
        (DirectSum.IsInternal fun Q : t ↦ (Q : Submodule R M)) →
        ∃ σ : s ≃ t, ∀ P : s, Nonempty ((P : Submodule R M) ≃ₗ[R] (σ P : Submodule R M)) := by
  obtain ⟨s, hs, hsi⟩ := exists_indecomp_directSum_of_isFiniteLength hM
  refine ⟨s, hs, hsi, fun t ht hti ↦ ?_⟩
  exact TauCeti.exists_equiv_linearEquiv_of_finset hM hs hsi ht hti

/-- Any direct summand `A` with local endomorphism ring of a finite direct sum of indecomposable
modules `⨁ j : J, N j` is isomorphic to one of the summands `N j`. -/
theorem krull_schmidt_summand_of_directSum
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {J : Type x} [Finite J]
    {N : J → Type y} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [IsLocalRing (Module.End R A)]
    (hN : ∀ j, IsIndecomposableModule R (N j))
    (e : (A × B) ≃ₗ[R] ⨁ j, N j) :
    ∃ j : J, Nonempty (A ≃ₗ[R] N j) :=
  let ⟨j₀, hiso, _⟩ := krull_schmidt_exchange_directSum hN e
  ⟨j₀, hiso⟩

end Uniqueness

/-! ### Direct-sum cancellation -/

section Cancellation

variable {R : Type u} [Ring R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {M : Type w} [AddCommMonoid M] [Module R M]
variable {N : Type x} [AddCommMonoid N] [Module R N]

/-- **Right direct-sum cancellation for a summand with local endomorphism ring**: if
`Module.End R A` is local and `M × A ≃ₗ[R] N × A`, then `M ≃ₗ[R] N`. -/
theorem directSum_cancel_right_of_isLocalRing_end [IsLocalRing (Module.End R A)]
    (h : Nonempty ((M × A) ≃ₗ[R] (N × A))) : Nonempty (M ≃ₗ[R] N) :=
  TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end h

/-- **Left direct-sum cancellation for a summand with local endomorphism ring**: if
`Module.End R A` is local and `A × M ≃ₗ[R] A × N`, then `M ≃ₗ[R] N`. -/
theorem directSum_cancel_left_of_isLocalRing_end [IsLocalRing (Module.End R A)]
    (h : Nonempty ((A × M) ≃ₗ[R] (A × N))) : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨e⟩ := h
  exact directSum_cancel_right_of_isLocalRing_end
    ⟨(LinearEquiv.prodComm R M A).trans (e.trans (LinearEquiv.prodComm R A N))⟩

/-- **Right direct-sum cancellation for a finite-length summand**: if `A` has finite length
and `M × A ≃ₗ[R] N × A`, then `M ≃ₗ[R] N` (with no finiteness hypothesis on `M` or `N`). -/
theorem directSum_cancel_right_of_isFiniteLength (hA : IsFiniteLength R A)
    (h : Nonempty ((M × A) ≃ₗ[R] (N × A))) : Nonempty (M ≃ₗ[R] N) :=
  TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength hA h

/-- **Left direct-sum cancellation for a finite-length summand**: if `A` has finite length
and `A × M ≃ₗ[R] A × N`, then `M ≃ₗ[R] N` (with no finiteness hypothesis on `M` or `N`). -/
theorem directSum_cancel_left_of_isFiniteLength (hA : IsFiniteLength R A)
    (h : Nonempty ((A × M) ≃ₗ[R] (A × N))) : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨e⟩ := h
  exact directSum_cancel_right_of_isFiniteLength hA
    ⟨(LinearEquiv.prodComm R M A).trans (e.trans (LinearEquiv.prodComm R A N))⟩

end Cancellation

/-! ### Non-vacuity and concrete applications -/

section Examples

/-- Application of `krull_schmidt_uniqueness` over the non-field finite local ring `ZMod 4`:
two free `ZMod 4`-modules of finite ranks `m` and `n` are isomorphic only if `m = n`. -/
theorem directSum_fin_zmod_four_card_eq {m n : ℕ}
    (e : (⨁ _ : Fin m, ZMod 4) ≃ₗ[ZMod 4] ⨁ _ : Fin n, ZMod 4) : m = n := by
  have hcard := krull_schmidt_card_eq e
    (fun _ ↦ isLocalRing_end_zmod_four) (fun _ ↦ isIndecomposable_zmod_four)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard

/-- Application of `directSum_cancel_left_of_isFiniteLength` to the non-simple finite-length
module `ZMod 4`. -/
theorem directSum_cancel_zmod_four_example {M : Type v} {N : Type w}
    [AddCommMonoid M] [Module (ZMod 4) M] [AddCommMonoid N] [Module (ZMod 4) N]
    (e : (ZMod 4 × M) ≃ₗ[ZMod 4] (ZMod 4 × N)) : Nonempty (M ≃ₗ[ZMod 4] N) :=
  directSum_cancel_left_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) ⟨e⟩

/-- Non-Artinian Noetherian witness for `exists_indecomp_directSum`: `ℤ` over `ℤ` admits a
finite internal direct-sum decomposition into indecomposable submodules. -/
theorem exists_indecomp_directSum_int :
    ∃ s : Finset (Submodule ℤ ℤ), (∀ P ∈ s, IsIndecomposableModule ℤ P) ∧
      DirectSum.IsInternal fun P : s ↦ (P : Submodule ℤ ℤ) :=
  exists_indecomp_directSum (Or.inl inferInstance)

/-- Indecomposability distinguishes `ZMod 4` from `ZMod 2 × ZMod 2` as `ℤ`-modules: there is
no `ℤ`-linear equivalence between them. -/
theorem isEmpty_linearEquiv_zmod_four_prod_zmod_two :
    IsEmpty (ZMod 4 ≃ₗ[ℤ] ZMod 2 × ZMod 2) := by
  refine ⟨fun e ↦ ?_⟩
  have hind4 : IsIndecomposableModule ℤ (ZMod 4) :=
    (TauCeti.isIndecomposableModule_iff_isIndecomposableModule_of_algebraMap_surjective
      (R := ℤ) (A := ZMod 4) (ZMod.intCast_surjective (n := 4))).mpr isIndecomposable_zmod_four
  have hprod : IsIndecomposableModule ℤ (ZMod 2 × ZMod 2) :=
    (isIndecomposableModule_congr e).mp hind4
  have : Fact (1 < 2) := ⟨by decide⟩
  exact not_isIndecomposableModule_prod hprod

end Examples

end PaperLib.Module.Indecomp
