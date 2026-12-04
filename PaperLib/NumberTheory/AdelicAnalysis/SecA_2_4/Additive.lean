/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Fundamental domain for the additive `S`-adelic action of `𝒪_{K,S}` on `A_{K,S}`

Let `K` be a number field and `S` a finite set of finite places of `K` (together with all
Archimedean places of `K`). This file defines the `S`-adele ring
`A_{K,S} = K_∞ × ∏_{v ∈ S} K_v` (`NumberField.AdelicAnalysis.SAdeleRing K S`), the diagonal
embedding of the `S`-integers `𝒪_{K,S}` into `A_{K,S}`, and the `S`-adelic fundamental domain

`D_{K,S} = D_{K,∞} × ∏_{v ∈ S} 𝒪_{K_v} ⊂ A_{K,S}`,

where `D_{K,∞} ⊂ K_∞` is the half-open fundamental parallelepiped of the Minkowski lattice of
`𝒪_K` with respect to a `ℤ`-basis of `𝒪_K`
(canonically `NumberField.mixedEmbedding.latticeBasis K`).

## Main definitions

* `NumberField.AdelicAnalysis.SAdeleRing`: the `S`-adele ring `InfiniteAdeleRing K × ∀ v : S, K_v`.
* `NumberField.AdelicAnalysis.sAdeleDiag`: the diagonal ring homomorphism `K →+* SAdeleRing K S`.
* `NumberField.AdelicAnalysis.sAdeleIntegerDiag`: the restriction of `sAdeleDiag` to the ring of
  `S`-integers `𝒪_{K,S}`.
* `NumberField.AdelicAnalysis.infiniteAdeleFundamentalDomain`: the half-open unit cube `D_{K,∞}`
  in `InfiniteAdeleRing K` relative to `NumberField.mixedEmbedding.latticeBasis K`.
* `NumberField.AdelicAnalysis.sAdeleFundamentalDomain`: the `S`-adelic fundamental domain
  `D_{K,S} = D_{K,∞} × ∏_{v ∈ S} 𝒪_{K_v} ⊂ SAdeleRing K S`.

## Main results

* `NumberField.AdelicAnalysis.existsUnique_sub_sAdeleIntegerDiag_mem`: every `S`-adele has a
  unique `𝒪_{K,S}`-translate in `D_{K,S}`.
* `NumberField.AdelicAnalysis.iUnion_sAdeleFundamentalDomain_add_sAdeleIntegerDiag`: the
  `𝒪_{K,S}`-translates of `D_{K,S}` cover `A_{K,S}` (`A_{K,S} = 𝒪_{K,S} + D_{K,S}`).
* `NumberField.AdelicAnalysis.disjoint_sAdeleFundamentalDomain_add`: distinct `𝒪_{K,S}`-translates
  of `D_{K,S}` are disjoint.
* `NumberField.AdelicAnalysis.isCompact_closure_sAdeleFundamentalDomain`: the closure of `D_{K,S}`
  in `A_{K,S}` is compact.
* `NumberField.AdelicAnalysis.discreteTopology_sIntegerAddSubgroup` and
  `NumberField.AdelicAnalysis.isClosed_sIntegerAddSubgroup`: `𝒪_{K,S}` embeds as a discrete
  closed additive subgroup of `A_{K,S}`.
* `NumberField.AdelicAnalysis.finite_closure_sAdeleFundamentalDomain_inter_isCompact`: for every
  compact subset `L ⊂ A_{K,S}`, only finitely many `ξ ∈ 𝒪_{K,S}` satisfy
  `(ξ + closure D_{K,S}) ∩ L ≠ ∅`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing

namespace NumberField.AdelicAnalysis

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `S`-adele ring `A_{K,S} = K_∞ × ∏_{v ∈ S} K_v` of a number field `K` for a finite set `S`
of finite places (all Archimedean places are always included). -/
abbrev SAdeleRing :=
  InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)

/-- The diagonal embedding `K →+* A_{K,S}` sending `x ∈ K` to its image in the infinite adele
ring and in each `v`-adic completion for `v ∈ S`. -/
def sAdeleDiag : K →+* SAdeleRing K S :=
  RingHom.prod (algebraMap K (InfiniteAdeleRing K))
    (RingHom.pi fun v : S ↦ algebraMap K (v.1.adicCompletion K))

@[simp]
theorem sAdeleDiag_fst (x : K) :
    (sAdeleDiag K S x).1 = algebraMap K (InfiniteAdeleRing K) x := by
  simp [sAdeleDiag]

@[simp]
theorem sAdeleDiag_snd (x : K) (v : S) :
    (sAdeleDiag K S x).2 v = algebraMap K (v.1.adicCompletion K) x := by
  simp [sAdeleDiag]

/-- The diagonal embedding `K →+* A_{K,S}` is injective (already on the infinite component). -/
theorem sAdeleDiag_injective : Function.Injective (sAdeleDiag K S) := by
  intro x y h
  have h1 : algebraMap K (InfiniteAdeleRing K) x = algebraMap K (InfiniteAdeleRing K) y := by
    simpa [sAdeleDiag_fst] using congrArg Prod.fst h
  exact (algebraMap K (InfiniteAdeleRing K)).injective h1

/-- The diagonal embedding `𝒪_{K,S} →+* A_{K,S}` of the ring of `S`-integers into the `S`-adele
ring. -/
def sAdeleIntegerDiag : (S : Set (HeightOneSpectrum (𝓞 K))).integer K →+* SAdeleRing K S :=
  (sAdeleDiag K S).comp ((S : Set (HeightOneSpectrum (𝓞 K))).integer K).subtype

@[simp]
theorem sAdeleIntegerDiag_apply (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    sAdeleIntegerDiag K S ξ = sAdeleDiag K S (ξ : K) := by
  simp [sAdeleIntegerDiag]

/-- The diagonal embedding of `𝒪_{K,S}` into `A_{K,S}` is injective. -/
theorem sAdeleIntegerDiag_injective : Function.Injective (sAdeleIntegerDiag K S) :=
  (sAdeleDiag_injective K S).comp Subtype.val_injective

/-- The additive subgroup of `A_{K,S}` given by the diagonal image of `𝒪_{K,S}`. -/
def sIntegerAddSubgroup : AddSubgroup (SAdeleRing K S) :=
  (sAdeleIntegerDiag K S).toAddMonoidHom.range

@[simp]
theorem mem_sIntegerAddSubgroup_iff {a : SAdeleRing K S} :
    a ∈ sIntegerAddSubgroup K S ↔
      ∃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, sAdeleIntegerDiag K S ξ = a :=
  Iff.rfl

/-! ### The infinite and `S`-adelic fundamental domains -/

/-- The half-open unit cube `D_{K,∞} ⊂ InfiniteAdeleRing K` relative to the integral `ℤ`-basis
`NumberField.mixedEmbedding.latticeBasis K` of `𝓞 K`: elements whose coordinates in
`latticeBasis K` all lie in `[0, 1)`. -/
def infiniteAdeleFundamentalDomain : Set (InfiniteAdeleRing K) :=
  {z | ∀ i, (mixedEmbedding.latticeBasis K).repr (InfiniteAdeleRing.ringEquiv_mixedSpace K z) i ∈
    Set.Ico (0 : ℝ) 1}

@[simp]
theorem mem_infiniteAdeleFundamentalDomain_iff {z : InfiniteAdeleRing K} :
    z ∈ infiniteAdeleFundamentalDomain K ↔
      ∀ i, (mixedEmbedding.latticeBasis K).repr (InfiniteAdeleRing.ringEquiv_mixedSpace K z) i ∈
        Set.Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- The `S`-adelic fundamental domain `D_{K,S} = D_{K,∞} × ∏_{v ∈ S} 𝒪_{K_v} ⊂ A_{K,S}`. -/
def sAdeleFundamentalDomain : Set (SAdeleRing K S) :=
  infiniteAdeleFundamentalDomain K ×ˢ
    Set.univ.pi (fun v : S ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)))

@[simp]
theorem mem_sAdeleFundamentalDomain_iff {a : SAdeleRing K S} :
    a ∈ sAdeleFundamentalDomain K S ↔
      a.1 ∈ infiniteAdeleFundamentalDomain K ∧
        ∀ v : S, a.2 v ∈ v.1.adicCompletionIntegers K := by
  simp [sAdeleFundamentalDomain]

/-- The local integer box `∏_{v ∈ S} 𝒪_{K_v}` in `∏_{v ∈ S} K_v` is compact. -/
theorem isCompact_sFiniteIntegralBox :
    IsCompact (Set.univ.pi fun v : S ↦
      (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))) := by
  refine isCompact_univ_pi fun v ↦ ?_
  have : CompactSpace (v.1.adicCompletionIntegers K) :=
    v.1.compactSpace_adicCompletionIntegers
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- The local integer box `∏_{v ∈ S} 𝒪_{K_v}` in `∏_{v ∈ S} K_v` is open. -/
theorem isOpen_sFiniteIntegralBox :
    IsOpen (Set.univ.pi fun v : S ↦
      (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))) := by
  refine isOpen_set_pi Set.finite_univ fun v _ ↦ ?_
  exact Valued.isOpen_integer (v.1.adicCompletion K)

/-- The closure of the half-open unit cube `D_{K,∞}` in `InfiniteAdeleRing K` is compact. -/
theorem isCompact_closure_infiniteAdeleFundamentalDomain :
    IsCompact (closure (infiniteAdeleFundamentalDomain K)) := by
  classical
  have hbdd : Bornology.IsBounded
      (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)) :=
    ZSpan.fundamentalDomain_isBounded (mixedEmbedding.latticeBasis K)
  have hcomp : IsCompact
      (closure (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K))) :=
    hbdd.isCompact_closure
  have hpre : closure (infiniteAdeleFundamentalDomain K) =
      InfiniteAdeleRing.homeomorphMixedSpace K ⁻¹'
        closure (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)) := by
    have heq : infiniteAdeleFundamentalDomain K =
        InfiniteAdeleRing.homeomorphMixedSpace K ⁻¹'
          ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
      ext x
      rw [mem_infiniteAdeleFundamentalDomain_iff, Set.mem_preimage, ZSpan.mem_fundamentalDomain,
        InfiniteAdeleRing.homeomorphMixedSpace_apply]
    rw [heq, (InfiniteAdeleRing.homeomorphMixedSpace K).preimage_closure]
  rw [hpre]
  exact (InfiniteAdeleRing.homeomorphMixedSpace K).isCompact_preimage.mpr hcomp

/-- The closure of the `S`-adelic fundamental domain `D_{K,S}` in `A_{K,S}` is compact. -/
theorem isCompact_closure_sAdeleFundamentalDomain :
    IsCompact (closure (sAdeleFundamentalDomain K S)) := by
  rw [sAdeleFundamentalDomain, closure_prod_eq,
    (isCompact_sFiniteIntegralBox K S).isClosed.closure_eq]
  exact (isCompact_closure_infiniteAdeleFundamentalDomain K).prod
    (isCompact_sFiniteIntegralBox K S)

/-! ### Exact fundamental domain property: covering and uniqueness (Lemma A.2.4.2(1)) -/

/-- Every infinite adele has a unique algebraic-integer translate in `D_{K,∞}`. -/
theorem existsUnique_sub_integer_mem_infiniteAdeleFundamentalDomain (z : InfiniteAdeleRing K) :
    ∃! ω : 𝓞 K,
      z - algebraMap K (InfiniteAdeleRing K) (ω : K) ∈ infiniteAdeleFundamentalDomain K := by
  classical
  let b := mixedEmbedding.latticeBasis K
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  obtain ⟨⟨v, hv⟩, hmem, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (e z)
  have hv' : -v ∈ mixedEmbedding.integerLattice K := by
    rw [← mixedEmbedding.span_latticeBasis K]
    exact neg_mem hv
  obtain ⟨ω, hω⟩ := hv'
  have hω_eq : e (algebraMap K (InfiniteAdeleRing K) (ω : K)) = -v := by
    rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    simpa using hω
  refine ⟨ω, ?_, ?_⟩
  · dsimp only
    rw [mem_infiniteAdeleFundamentalDomain_iff]
    have hsub : e (z - algebraMap K (InfiniteAdeleRing K) (ω : K)) =
        (⟨v, hv⟩ : Submodule.span ℤ (Set.range b)) +ᵥ e z := by
      rw [map_sub, hω_eq, sub_neg_eq_add, add_comm]
      rfl
    exact (ZSpan.mem_fundamentalDomain b).mp (hsub.symm ▸ hmem)
  · intro ω' hω'
    have hlat : -e (algebraMap K (InfiniteAdeleRing K) (ω' : K)) ∈
        Submodule.span ℤ (Set.range b) := by
      rw [mixedEmbedding.span_latticeBasis K, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      exact neg_mem ⟨ω', rfl⟩
    have hmem' : (⟨-e (algebraMap K (InfiniteAdeleRing K) (ω' : K)), hlat⟩ :
        Submodule.span ℤ (Set.range b)) +ᵥ e z ∈ ZSpan.fundamentalDomain b := by
      rw [mem_infiniteAdeleFundamentalDomain_iff, map_sub] at hω'
      have hsub : (⟨-e (algebraMap K (InfiniteAdeleRing K) (ω' : K)), hlat⟩ :
          Submodule.span ℤ (Set.range b)) +ᵥ e z =
          e z - e (algebraMap K (InfiniteAdeleRing K) (ω' : K)) := by
        change -e (algebraMap K (InfiniteAdeleRing K) (ω' : K)) + e z = _
        abel
      rw [hsub, ZSpan.mem_fundamentalDomain]
      exact hω'
    have heq := congrArg Subtype.val (huniq ⟨-e (algebraMap K (InfiniteAdeleRing K) (ω' : K)), hlat⟩
      hmem')
    have hneg : e (algebraMap K (InfiniteAdeleRing K) (ω' : K)) =
        e (algebraMap K (InfiniteAdeleRing K) (ω : K)) := by
      rw [hω_eq]
      simpa using congrArg Neg.neg heq
    have hK : (ω' : K) = (ω : K) :=
      (algebraMap K (InfiniteAdeleRing K)).injective (e.injective hneg)
    exact RingOfIntegers.coe_injective hK

/-- Every `S`-adele has a unique `𝒪_{K,S}`-translate in the `S`-adelic fundamental domain
`D_{K,S}`. -/
theorem existsUnique_sub_sAdeleIntegerDiag_mem (a : SAdeleRing K S) :
    ∃! ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
      a - sAdeleIntegerDiag K S ξ ∈ sAdeleFundamentalDomain K S := by
  classical
  -- Step 1: lift the finite coordinates on `S` to a finite adele (zero outside `S`) and apply
  -- strong approximation to get an `S`-integer matching `a.2` modulo `𝒪_v` at all `v ∈ S`.
  let af : FiniteAdeleRing (𝓞 K) K := RestrictedProduct.mk
    (fun v : HeightOneSpectrum (𝓞 K) ↦ if hv : v ∈ S then a.2 ⟨v, hv⟩ else 0)
    (by
      filter_upwards [S.eventually_cofinite_notMem] with v hv
      simp [hv])
  have haf (v : HeightOneSpectrum (𝓞 K)) :
      af v = if hv : v ∈ S then a.2 ⟨v, hv⟩ else 0 :=
    RestrictedProduct.mk_apply _ _ _ _ v
  obtain ⟨x, hx⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers af
  have hx_S : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    intro v hv
    have hv' : v ∉ S := by simpa using hv
    have hmem := neg_mem (hx v)
    have haf0 : af v = 0 := by rw [haf v, dite_eq_right_iff]; exact fun h ↦ (hv' h).elim
    rw [haf0, zero_sub, neg_neg, HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply] at hmem
    exact hmem
  -- Step 2: adjust the infinite part by an algebraic integer `ω ∈ 𝓞 K` without disturbing any
  -- finite integrality condition.
  obtain ⟨ω, hω, -⟩ := existsUnique_sub_integer_mem_infiniteAdeleFundamentalDomain K
    (a.1 - algebraMap K (InfiniteAdeleRing K) x)
  have hω_S : (ω : K) ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    intro v _
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one ω
  let ξ₀ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K :=
    ⟨x + (ω : K), add_mem hx_S hω_S⟩
  have hξ₀_mem : a - sAdeleIntegerDiag K S ξ₀ ∈ sAdeleFundamentalDomain K S := by
    rw [mem_sAdeleFundamentalDomain_iff]
    refine ⟨?_, fun v ↦ ?_⟩
    · simp only [Prod.fst_sub, sAdeleIntegerDiag_apply, sAdeleDiag_fst, ξ₀, map_add,
        sub_add_eq_sub_sub]
      exact hω
    · have h1 : a.2 v - algebraMap K (v.1.adicCompletion K) x ∈ v.1.adicCompletionIntegers K := by
        simpa [haf v.1, v.2] using hx v.1
      have h2 : algebraMap K (v.1.adicCompletion K) (ω : K) ∈ v.1.adicCompletionIntegers K := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 K) K]
        exact v.1.coe_mem_adicCompletionIntegers ω
      simp only [Prod.snd_sub, Pi.sub_apply, sAdeleIntegerDiag_apply, sAdeleDiag_snd, ξ₀, map_add,
        sub_add_eq_sub_sub]
      exact sub_mem h1 h2
  refine ⟨ξ₀, hξ₀_mem, ?_⟩
  · -- Uniqueness: the difference `ξ - ξ₀` lies in `𝒪_{K,S}` and is integral at all `v ∈ S`, hence
    -- lies in `𝓞 K`, and then uniqueness of the `𝓞 K`-translate in `D_{K,∞}` forces `ξ = ξ₀`.
    intro ξ hξ
    rw [mem_sAdeleFundamentalDomain_iff] at hξ hξ₀_mem
    have hdiff_int : ((ξ : K) - (ξ₀ : K)) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
      intro v _
      by_cases hv : v ∈ S
      · have hsub := sub_mem (hξ₀_mem.2 ⟨v, hv⟩) (hξ.2 ⟨v, hv⟩)
        have heq : (a - sAdeleIntegerDiag K S ξ₀).2 ⟨v, hv⟩ -
            (a - sAdeleIntegerDiag K S ξ).2 ⟨v, hv⟩ =
            algebraMap K (v.adicCompletion K) ((ξ : K) - (ξ₀ : K)) := by
          simp only [Prod.snd_sub, Pi.sub_apply, sAdeleIntegerDiag_apply, sAdeleDiag_snd, map_sub]
          abel
        rw [heq, HeightOneSpectrum.mem_adicCompletionIntegers,
          HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          Algebra.algebraMap_self_apply] at hsub
        exact hsub
      · exact sub_mem ξ.2 ξ₀.2 v (by simpa using hv)
    obtain ⟨δ, hδ⟩ := (Set.mem_integer_empty_iff K).mp hdiff_int
    have h0 := existsUnique_sub_integer_mem_infiniteAdeleFundamentalDomain K
      (a.1 - algebraMap K (InfiniteAdeleRing K) (ξ₀ : K))
    have hδ_mem : (a.1 - algebraMap K (InfiniteAdeleRing K) (ξ₀ : K)) -
        algebraMap K (InfiniteAdeleRing K) (δ : K) ∈ infiniteAdeleFundamentalDomain K := by
      have hsub : (a.1 - algebraMap K (InfiniteAdeleRing K) (ξ₀ : K)) -
          algebraMap K (InfiniteAdeleRing K) (δ : K) =
          (a - sAdeleIntegerDiag K S ξ).1 := by
        simp only [Prod.fst_sub, sAdeleIntegerDiag_apply, sAdeleDiag_fst]
        rw [RingOfIntegers.coe_eq_algebraMap, hδ, map_sub]
        abel
      rw [hsub]
      exact hξ.1
    have hzero_mem : (a.1 - algebraMap K (InfiniteAdeleRing K) (ξ₀ : K)) -
        algebraMap K (InfiniteAdeleRing K) ((0 : 𝓞 K) : K) ∈ infiniteAdeleFundamentalDomain K := by
      simpa using hξ₀_mem.1
    have hδ0 : δ = 0 := h0.unique hδ_mem hzero_mem
    apply Subtype.ext
    have hdiff0 : (ξ : K) - (ξ₀ : K) = 0 := by
      rw [← hδ, hδ0, map_zero]
    exact sub_eq_zero.mp hdiff0

/-- **Lemma A.2.4.2(1)**: the additive `𝒪_{K,S}`-translates of the `S`-adelic fundamental domain
`D_{K,S}` cover `A_{K,S}`: `A_{K,S} = 𝒪_{K,S} + D_{K,S}`. -/
theorem iUnion_sAdeleFundamentalDomain_add_sAdeleIntegerDiag :
    (⋃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
      (fun a : SAdeleRing K S ↦ sAdeleIntegerDiag K S ξ + a) '' sAdeleFundamentalDomain K S) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sub_sAdeleIntegerDiag_mem K S a
  exact Set.mem_iUnion.mpr ⟨ξ, a - sAdeleIntegerDiag K S ξ, hξ, add_sub_cancel _ _⟩

/-- Distinct `𝒪_{K,S}`-translates of the `S`-adelic fundamental domain `D_{K,S}` are disjoint. -/
theorem disjoint_sAdeleFundamentalDomain_add
    {ξ₁ ξ₂ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K} (hne : ξ₁ ≠ ξ₂) :
    Disjoint
      ((fun a : SAdeleRing K S ↦ sAdeleIntegerDiag K S ξ₁ + a) '' sAdeleFundamentalDomain K S)
      ((fun a : SAdeleRing K S ↦ sAdeleIntegerDiag K S ξ₂ + a) '' sAdeleFundamentalDomain K S) := by
  rw [Set.disjoint_left]
  rintro x ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, hEq⟩
  dsimp only at hEq
  have h1 : (sAdeleIntegerDiag K S ξ₁ + d₁) - sAdeleIntegerDiag K S ξ₁ ∈
      sAdeleFundamentalDomain K S := by
    rwa [add_sub_cancel_left]
  have h2 : (sAdeleIntegerDiag K S ξ₁ + d₁) - sAdeleIntegerDiag K S ξ₂ ∈
      sAdeleFundamentalDomain K S := by
    rwa [← hEq, add_sub_cancel_left]
  exact hne ((existsUnique_sub_sAdeleIntegerDiag_mem K S _).unique h1 h2)

/-! ### Discreteness of `𝒪_{K,S}` in `A_{K,S}` and local finiteness (Lemma A.2.4.2(2)) -/

/-- The only `S`-integer whose norm at every infinite place is `< 1` and which is integral at
every place in `S` is `0`. -/
theorem eq_zero_of_sInteger_norm_lt_one_and_mem_adicCompletionIntegers
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K}
    (hinf : ∀ w : InfinitePlace K, ‖(sAdeleIntegerDiag K S ξ).1 w‖ < 1)
    (hfin : ∀ v : S, (sAdeleIntegerDiag K S ξ).2 v ∈ v.1.adicCompletionIntegers K) :
    ξ = 0 := by
  apply Subtype.ext
  apply TauCeti.GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles (K := K)
  · intro w
    simpa [AdeleRing.algebraMap_fst_def] using hinf w
  · refine FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_
    change algebraMap K (v.adicCompletion K) (ξ : K) ∈ v.adicCompletionIntegers K
    by_cases hv : v ∈ S
    · exact hfin ⟨v, hv⟩
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
      exact ξ.2 v (by simpa using hv)

/-- The diagonal image of `𝒪_{K,S}` is a discrete additive subgroup of `A_{K,S}`. -/
instance discreteTopology_sIntegerAddSubgroup :
    DiscreteTopology (sIntegerAddSubgroup K S) := by
  let U : Set (SAdeleRing K S) :=
    (⋂ w : InfinitePlace K, {a : SAdeleRing K S | ‖a.1 w‖ < 1}) ∩
      (Set.univ ×ˢ Set.univ.pi fun v : S ↦
        (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)))
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun w ↦
        isOpen_lt (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const
    · exact isOpen_univ.prod (isOpen_sFiniteIntegralBox K S)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hU.preimage continuous_subtype_val
  ext ⟨_, ξ, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi, Set.mem_ofPred_eq, U]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hξ0 : ξ = 0 := sAdeleIntegerDiag_injective K S <| by
      simpa using congrArg Subtype.val h
    subst hξ0
    refine ⟨fun w ↦ ?_, fun v _ ↦ ?_⟩
    · change ‖(algebraMap K w.Completion) 0‖ < 1
      simp
    · simp
  · have hξ0 : ξ = 0 :=
      eq_zero_of_sInteger_norm_lt_one_and_mem_adicCompletionIntegers K S h.1 (fun v ↦ h.2 v trivial)
    subst hξ0
    simp

/-- The diagonal image of `𝒪_{K,S}` is a closed additive subgroup of `A_{K,S}`. -/
theorem isClosed_sIntegerAddSubgroup :
    IsClosed (sIntegerAddSubgroup K S : Set (SAdeleRing K S)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- Every compact subset of `A_{K,S}` contains only finitely many diagonal images of
`S`-integers. -/
theorem finite_preimage_sAdeleIntegerDiag_of_isCompact {L : Set (SAdeleRing K S)}
    (hL : IsCompact L) :
    (sAdeleIntegerDiag K S ⁻¹' L).Finite := by
  have hcomp : IsCompact (L ∩ (sIntegerAddSubgroup K S : Set (SAdeleRing K S))) :=
    hL.inter_right (isClosed_sIntegerAddSubgroup K S)
  have hdisc : IsDiscrete (L ∩ (sIntegerAddSubgroup K S : Set (SAdeleRing K S))) :=
    (isDiscrete_iff_discreteTopology.mpr (discreteTopology_sIntegerAddSubgroup K S)).mono
      Set.inter_subset_right
  have hfin : (L ∩ (sIntegerAddSubgroup K S : Set (SAdeleRing K S))).Finite :=
    hcomp.finite hdisc
  refine hfin.preimage (sAdeleIntegerDiag_injective K S).injOn |>.subset ?_
  intro ξ hξ
  exact ⟨hξ, ⟨ξ, rfl⟩⟩

/-- **Lemma A.2.4.2(2)**: for every compact subset `L ⊂ A_{K,S}`, there are at most finitely many
`ξ ∈ 𝒪_{K,S}` such that `(ξ + closure D_{K,S}) ∩ L ≠ ∅`. -/
theorem finite_closure_sAdeleFundamentalDomain_inter_isCompact
    {L : Set (SAdeleRing K S)} (hL : IsCompact L) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).integer K |
      (((fun a : SAdeleRing K S ↦ sAdeleIntegerDiag K S ξ + a) ''
        closure (sAdeleFundamentalDomain K S)) ∩ L).Nonempty}.Finite := by
  have hdiff : IsCompact
      ((fun p : SAdeleRing K S × SAdeleRing K S ↦ p.1 - p.2) ''
        (L ×ˢ closure (sAdeleFundamentalDomain K S))) :=
    (hL.prod (isCompact_closure_sAdeleFundamentalDomain K S)).image
      (continuous_fst.sub continuous_snd)
  refine (finite_preimage_sAdeleIntegerDiag_of_isCompact K S hdiff).subset ?_
  rintro ξ ⟨y, ⟨d, hd, rfl⟩, hyL⟩
  exact ⟨(sAdeleIntegerDiag K S ξ + d, d), ⟨hyL, hd⟩, add_sub_cancel_right _ _⟩

end NumberField.AdelicAnalysis
