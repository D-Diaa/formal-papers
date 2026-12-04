/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.StrictLF
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Adelic and Local-Field Schwartz–Bruhat Function Spaces

This module proves second-countability and total disconnectedness for restricted products of
second-countable and totally disconnected spaces over countable index sets, countability of the
height-one spectrum of a countable Noetherian ring, nontriviality of spaces of locally constant
compactly supported functions when a nonempty compact open subset exists, and applies these to the
four canonical non-Archimedean Schwartz–Bruhat spaces of a number field $K$:

- a single finite completion $K_v$;
- a finite product $\prod_{v \in S} K_v$ over a finite set $S$ of finite places;
- the finite adele ring $\mathbb{A}_K^f$;
- the restricted product $\prod'_{v \notin S} (K_v, \mathcal{O}_{K_v})$ outside a set $S$ of
  finite places.

## Main declarations

- `RestrictedProduct.secondCountableTopology_of_cofinite`,
  `RestrictedProduct.totallyDisconnectedSpace`: general topological permanence for restricted
  products over the cofinite filter and arbitrary filters.
- `IsDedekindDomain.countable_heightOneSpectrum`: countability of `HeightOneSpectrum R` for a
  countable Noetherian ring `R`.
- `LocallyConvex.nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen`:
  nontriviality of `LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜 X` whenever `X` admits a
  nonempty compact open subset.
- `IsDedekindDomain.FiniteAdeleRing.secondCountableTopology`,
  `IsDedekindDomain.FiniteAdeleRing.totallyDisconnectedSpace`: topological theorems on
  `FiniteAdeleRing R K`.
- `NumberField.exists_countable_span_locallyConstantCompactSupport_adicCompletion`,
  `NumberField.exists_countable_span_locallyConstantCompactSupport_finsetProd_adicCompletion`,
  `NumberField.exists_countable_span_locallyConstantCompactSupport_finiteAdeleRing`,
  `NumberField.exists_countable_span_locallyConstantCompactSupport_adicCompletion_compl` and their
  corresponding `nontrivial_*` companions: countable linear generation and nontriviality of the
  four canonical number-field Schwartz–Bruhat spaces.
-/

@[expose] public section

open Filter Set Topology
open scoped NumberField RestrictedProduct

/-! ### Second-countability and total disconnectedness of restricted products -/

namespace RestrictedProduct

/-- A restricted product over the cofinite filter on a countable index type is second-countable
whenever every factor is second-countable and every reference set is open. -/
theorem secondCountableTopology_of_cofinite {ι : Type*} [Countable ι]
    {X : ι → Type*} {A : ∀ i, Set (X i)} [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] (hAopen : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (Πʳ i, [X i, A i]) := by
  classical
  let hS : ∀ s : Finset ι, (cofinite : Filter ι) ≤ 𝓟 (s : Set ι)ᶜ := fun s ↦
    le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite
  let U : Finset ι → Set (Πʳ i, [X i, A i]) := fun s ↦
    Set.range (RestrictedProduct.inclusion X A (hS s))
  have hU_open : ∀ s : Finset ι, IsOpen (U s) := fun s ↦
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen (hS s)).isOpen_range
  have hU_cover : ⋃ s : Finset ι, U s = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hfin : {i : ι | x i ∉ A i}.Finite := x.2
    let s : Finset ι := hfin.toFinset
    refine Set.mem_iUnion.mpr ⟨s, ⟨⟨x, eventually_principal.mpr fun i hi ↦ ?_⟩, rfl⟩⟩
    by_contra hnot
    exact hi (Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hnot))
  have _ : ∀ s : Finset ι, SecondCountableTopology (U s) := fun s ↦ by
    have _ : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (RestrictedProduct.isEmbedding_inclusion_principal
      (hS s)).toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover

/-- A restricted product of totally disconnected spaces is totally disconnected. -/
theorem totallyDisconnectedSpace {ι : Type*} {X : ι → Type*}
    {A : ∀ i, Set (X i)} {𝓕 : Filter ι}
    [∀ i, TopologicalSpace (X i)] [∀ i, TotallyDisconnectedSpace (X i)] :
    TotallyDisconnectedSpace (Πʳ i, [X i, A i]_[𝓕]) where
  isTotallyDisconnected_univ := fun s _ hs ↦ by
    have hsub : (((↑) : Πʳ i, [X i, A i]_[𝓕] → ∀ i, X i) '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _)
        (hs.image _ RestrictedProduct.continuous_coe.continuousOn)
    intro x hx y hy
    exact DFunLike.coe_injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

end RestrictedProduct

/-! ### Countability of height-one spectra and nontriviality of Schwartz–Bruhat spaces -/

namespace IsDedekindDomain

/-- Every countable Noetherian commutative ring has a countable height-one prime spectrum. -/
theorem countable_heightOneSpectrum {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Countable R] : Countable (HeightOneSpectrum R) := by
  have hfg : ∀ I : Ideal R, ∃ s : Finset R, Ideal.span (s : Set R) = I := fun I ↦
    IsNoetherian.noetherian I
  choose gen hgen using hfg
  have hgen_inj : Function.Injective gen := fun I J hIJ ↦ by
    rw [← hgen I, ← hgen J, hIJ]
  have : Countable (Ideal R) := hgen_inj.countable
  exact Function.Injective.countable fun _ _ h ↦ HeightOneSpectrum.ext h

end IsDedekindDomain

namespace LocallyConvex

/-- If a Hausdorff space `X` admits a nonempty compact open subset, then the space
`locallyConstantCompactSupportSubmodule 𝕜 X` of locally constant compactly supported `𝕜`-valued
functions is nontrivial. -/
theorem nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen
    {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace X] [T2Space X]
    (hK : ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧ IsOpen K) :
    Nontrivial (locallyConstantCompactSupportSubmodule 𝕜 X) := by
  classical
  obtain ⟨K, ⟨x₀, hx₀⟩, hKc, hKo⟩ := hK
  have hK_cl : IsClosed K := hKc.isClosed
  let f : locallyConstantCompactSupportSubmodule 𝕜 X :=
    ⟨Set.indicator K (1 : X → 𝕜),
      (LocallyConstant.charFn 𝕜 ⟨hK_cl, hKo⟩).isLocallyConstant,
      HasCompactSupport.intro' hKc hK_cl fun _ hx ↦ Set.indicator_of_notMem hx _⟩
  refine ⟨⟨f, 0, fun h ↦ ?_⟩⟩
  have hx := congrArg (fun g : locallyConstantCompactSupportSubmodule 𝕜 X ↦ g.1 x₀) h
  simp [f, hx₀] at hx

end LocallyConvex

/-! ### Finite adeles and restricted products of finite completions -/

namespace IsDedekindDomain

section DedekindAdeles

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The finite adele ring of a countable Dedekind domain with finite residue fields is
second-countable. -/
theorem FiniteAdeleRing.secondCountableTopology [Countable R]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    SecondCountableTopology (FiniteAdeleRing R K) := by
  have _ : Countable (HeightOneSpectrum R) := countable_heightOneSpectrum
  have _ : ∀ v : HeightOneSpectrum R, SecondCountableTopology (v.adicCompletion K) := fun _ ↦
    inferInstance
  exact RestrictedProduct.secondCountableTopology_of_cofinite
    (fun _ ↦ Valued.isOpen_valuationSubring _)

/-- The finite adele ring of any Dedekind domain is totally disconnected. -/
theorem FiniteAdeleRing.totallyDisconnectedSpace :
    TotallyDisconnectedSpace (FiniteAdeleRing R K) := by
  have _ : ∀ v : HeightOneSpectrum R, TotallyDisconnectedSpace (v.adicCompletion K) := fun _ ↦
    inferInstance
  exact RestrictedProduct.totallyDisconnectedSpace

/-- The restricted product of completions outside a set `S` of finite places of a countable
Dedekind domain with finite residue fields is locally compact, Hausdorff, second-countable, and
totally disconnected. -/
theorem restrictedProduct_adicCompletion_compl_topologicalProperties [Countable R]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] (S : Set (HeightOneSpectrum R)) :
    let X := Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
      [v.1.adicCompletion K, v.1.adicCompletionIntegers K]
    LocallyCompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧ TotallyDisconnectedSpace X := by
  have _ : Countable (HeightOneSpectrum R) := countable_heightOneSpectrum
  have _ : ∀ v : {v : HeightOneSpectrum R // v ∉ S},
      IsNonarchimedeanLocalField (v.1.adicCompletion K) := fun _ ↦ inferInstance
  have _ : Fact (∀ v : {v : HeightOneSpectrum R // v ∉ S},
      IsOpen (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  have _ : ∀ v : {v : HeightOneSpectrum R // v ∉ S},
      SecondCountableTopology (v.1.adicCompletion K) := fun _ ↦ inferInstance
  have _ : ∀ v : {v : HeightOneSpectrum R // v ∉ S},
      TotallyDisconnectedSpace (v.1.adicCompletion K) := fun _ ↦ inferInstance
  refine ⟨inferInstance, inferInstance,
    RestrictedProduct.secondCountableTopology_of_cofinite
      (fun _ ↦ Valued.isOpen_valuationSubring _),
    RestrictedProduct.totallyDisconnectedSpace⟩

end DedekindAdeles

end IsDedekindDomain

/-! ### Number-field Schwartz–Bruhat spaces -/

namespace NumberField

section SchwartzBruhat

variable {𝕜 K : Type*} [DivisionRing 𝕜] [Field K] [NumberField K]

private lemma finite_residue_ringOfIntegers (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private lemma countable_ringOfIntegers : Countable (𝓞 K) :=
  Countable.of_moduleFinite (R := ℤ)

/-- For a number field `K` and a finite place `v`, the Schwartz–Bruhat space of locally constant
compactly supported `𝕜`-valued functions on `K_v` is countably `𝕜`-linearly generated. -/
theorem exists_countable_span_locallyConstantCompactSupport_adicCompletion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ s : Set (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜 (v.adicCompletion K)),
      s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := finite_residue_ringOfIntegers v
  have _ : SecondCountableTopology (v.adicCompletion K) := inferInstance
  exact LocallyConvex.exists_countable_span_locallyConstantCompactSupport

/-- For a number field `K` and a finite place `v`, the Schwartz–Bruhat space on `K_v` is
nontrivial. -/
theorem nontrivial_locallyConstantCompactSupport_adicCompletion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nontrivial (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜 (v.adicCompletion K)) := by
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := finite_residue_ringOfIntegers v
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
  refine LocallyConvex.nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen
    ⟨(v.adicCompletionIntegers K : Set (v.adicCompletion K)), ⟨0, zero_mem _⟩,
      isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))),
      Valued.isOpen_valuationSubring _⟩

/-- For a number field `K` and a finite set `S` of finite places, the Schwartz–Bruhat space on
`∏_{v ∈ S} K_v` is countably `𝕜`-linearly generated. -/
theorem exists_countable_span_locallyConstantCompactSupport_finsetProd_adicCompletion
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ s : Set (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
        (∀ v : S, v.1.adicCompletion K)),
      s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  have _ : ∀ v : S, Finite (𝓞 K ⧸ v.1.asIdeal) := fun v ↦ finite_residue_ringOfIntegers v.1
  have _ : ∀ v : S, SecondCountableTopology (v.1.adicCompletion K) := fun _ ↦ inferInstance
  exact LocallyConvex.exists_countable_span_locallyConstantCompactSupport

/-- For a number field `K` and a finite set `S` of finite places, the Schwartz–Bruhat space on
`∏_{v ∈ S} K_v` is nontrivial. -/
theorem nontrivial_locallyConstantCompactSupport_finsetProd_adicCompletion
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Nontrivial (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
      (∀ v : S, v.1.adicCompletion K)) := by
  have _ : ∀ v : S, Finite (𝓞 K ⧸ v.1.asIdeal) := fun v ↦ finite_residue_ringOfIntegers v.1
  have _ : ∀ v : S, IsNonarchimedeanLocalField (v.1.adicCompletion K) := fun _ ↦ inferInstance
  refine LocallyConvex.nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen
    ⟨Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)),
      ⟨0, fun _ _ ↦ zero_mem _⟩,
      isCompact_univ_pi fun v ↦
        isCompact_iff_compactSpace.mpr
          (inferInstanceAs (CompactSpace (v.1.adicCompletionIntegers K))),
      isOpen_set_pi Set.finite_univ fun _ _ ↦ Valued.isOpen_valuationSubring _⟩

/-- For a number field `K`, the Schwartz–Bruhat space on the finite adele ring `𝔸ᶠ[K]` is
countably `𝕜`-linearly generated. -/
theorem exists_countable_span_locallyConstantCompactSupport_finiteAdeleRing :
    ∃ s : Set (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
        (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)),
      s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers
  have _ : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    finite_residue_ringOfIntegers
  have _ : SecondCountableTopology (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) :=
    IsDedekindDomain.FiniteAdeleRing.secondCountableTopology
  exact LocallyConvex.exists_countable_span_locallyConstantCompactSupport

/-- For a number field `K`, the Schwartz–Bruhat space on the finite adele ring `𝔸ᶠ[K]` is
nontrivial. -/
theorem nontrivial_locallyConstantCompactSupport_finiteAdeleRing :
    Nontrivial (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
      (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)) := by
  have _ : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    finite_residue_ringOfIntegers
  have _ : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      IsNonarchimedeanLocalField (v.adicCompletion K) := fun _ ↦ inferInstance
  refine LocallyConvex.nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen
    ⟨(IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K : Set _),
      ⟨0, zero_mem _⟩,
      IsDedekindDomain.FiniteAdeleRing.isCompact_integralAdeles,
      IsDedekindDomain.FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K⟩

/-- For a number field `K` and any set `S` of finite places, the Schwartz–Bruhat space on the
restricted product `∏'_{v ∉ S} (K_v, 𝒪_{K_v})` is countably `𝕜`-linearly generated. -/
theorem exists_countable_span_locallyConstantCompactSupport_adicCompletion_compl
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ s : Set (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
        (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S},
          [v.1.adicCompletion K, v.1.adicCompletionIntegers K])),
      s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers
  have _ : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    finite_residue_ringOfIntegers
  obtain ⟨_, _, _, _⟩ :=
    IsDedekindDomain.restrictedProduct_adicCompletion_compl_topologicalProperties
      (R := 𝓞 K) (K := K) S
  exact LocallyConvex.exists_countable_span_locallyConstantCompactSupport

/-- For a number field `K` and any set `S` of finite places, the Schwartz–Bruhat space on the
restricted product `∏'_{v ∉ S} (K_v, 𝒪_{K_v})` is nontrivial. -/
theorem nontrivial_locallyConstantCompactSupport_adicCompletion_compl
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Nontrivial (LocallyConvex.locallyConstantCompactSupportSubmodule 𝕜
      (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S},
        [v.1.adicCompletion K, v.1.adicCompletionIntegers K])) := by
  have _ : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    finite_residue_ringOfIntegers
  have _ : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S},
      IsNonarchimedeanLocalField (v.1.adicCompletion K) := fun _ ↦ inferInstance
  have _ : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S},
      CompactSpace (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)) := fun v ↦
    inferInstanceAs (CompactSpace (v.1.adicCompletionIntegers K))
  let f := RestrictedProduct.structureMap
    (fun v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ v.1.adicCompletion K)
    (fun v ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))) Filter.cofinite
  refine LocallyConvex.nontrivial_locallyConstantCompactSupportSubmodule_of_exists_isCompact_isOpen
    ⟨Set.range f, ⟨f (fun _ ↦ ⟨0, zero_mem _⟩), ⟨_, rfl⟩⟩,
      isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous,
      (RestrictedProduct.isOpenEmbedding_structureMap
        (fun _ ↦ Valued.isOpen_valuationSubring _)).isOpen_range⟩

end SchwartzBruhat

end NumberField
