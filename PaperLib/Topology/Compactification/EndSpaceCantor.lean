/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Metrizable.Urysohn
public import PaperLib.Topology.Compactification.EndSpace
public import PaperLib.Topology.Instances.BrouwerCantor

import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Metrizability, Separability, and Cantor-Subspace Embeddings of Freudenthal End Spaces

This module establishes closed topological embeddings of compact, Hausdorff, zero-dimensional,
second-countable spaces into the dyadic Cantor cube `ℕ → Bool` and the ternary Cantor set
`cantorSet ⊆ ℝ`, and specializes them to Freudenthal end spaces `TauCeti.EndComponents X`:

1. **Cantor closed-embedding theorem**: for every compact, Hausdorff, zero-dimensional,
   second-countable space `Y`, the clopen indicator map `PaperLib.clopenIndicatorMap` along a
   countable enumeration of `TopologicalSpace.Clopens Y` gives a closed embedding into `ℕ → Bool`
   and into `↥cantorSet`, showing `Y` is separable, metrizable, and homeomorphic to a closed
   subset of `cantorSet`.
2. **Countability of open-set components**: in any locally connected, second-countable space `X`,
   every family of pairwise disjoint nonempty open sets is countable, and every open subset
   `U ⊆ X` has countably many connected components.
3. **Freudenthal end space `TauCeti.EndComponents X`**: when `X` is Hausdorff, weakly locally
   compact, locally connected, preconnected, and second-countable, `TauCeti.EndComponents X` is
   second-countable, separable, metrizable, and admits a closed embedding into `↥cantorSet`.

## Main declarations

- `PaperLib.clopenIndicatorMap`
- `PaperLib.isClosedEmbedding_nat_bool_of_zeroDimensional`
- `PaperLib.isClosedEmbedding_cantorSet_of_zeroDimensional`
- `PaperLib.exists_isClosed_subset_cantorSet_homeomorph`
- `PaperLib.countable_connectedComponents_compl_of_secondCountable_locallyConnected`
- `PaperLib.secondCountableTopology_endComponents`
- `PaperLib.separableSpace_endComponents`
- `PaperLib.metrizableSpace_endComponents`
- `PaperLib.exists_isClosedEmbedding_endComponents_cantorSet`
- `PaperLib.exists_isClosed_cantorSet_homeomorph_endComponents`
-/

public section

noncomputable section

open Function Set Topology

universe u

namespace PaperLib

/-! ### 1. Closed Cantor-Subspace Embeddings of Compact Zero-Dimensional Second-Countable Spaces -/

section ZeroDimensionalCantor

/-- The clopen indicator map `Y → (ℕ → Bool)` sending `y` to the sequence of characteristic
truth values `decide (y ∈ f n)` for a sequence `f : ℕ → TopologicalSpace.Clopens Y`. -/
@[expose]
def clopenIndicatorMap {Y : Type*} [TopologicalSpace Y]
    (f : ℕ → TopologicalSpace.Clopens Y) (y : Y) (n : ℕ) : Bool :=
  by classical exact decide (y ∈ (f n : Set Y))

@[simp]
theorem clopenIndicatorMap_apply {Y : Type*} [TopologicalSpace Y]
    (f : ℕ → TopologicalSpace.Clopens Y) (y : Y) (n : ℕ) :
    clopenIndicatorMap f y n = by classical exact decide (y ∈ (f n : Set Y)) := rfl

theorem continuous_clopenIndicatorMap {Y : Type*} [TopologicalSpace Y]
    (f : ℕ → TopologicalSpace.Clopens Y) : Continuous (clopenIndicatorMap f) := by
  classical
  refine continuous_pi fun n ↦ continuous_discrete_rng.2 fun b ↦ ?_
  rcases b with _ | _
  · convert (f n).isClopen.isClosed.isOpen_compl using 1
    ext y; simp [clopenIndicatorMap]
  · convert (f n).isClopen.isOpen using 1
    ext y; simp [clopenIndicatorMap]

theorem injective_clopenIndicatorMap_of_surjective {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [ZeroDimensionalSpace Y] {f : ℕ → TopologicalSpace.Clopens Y}
    (hf : Surjective f) : Injective (clopenIndicatorMap f) := by
  classical
  intro y₁ y₂ h
  by_contra hne
  obtain ⟨W, hWcl, hy₁, hy₂⟩ :=
    totallySeparatedSpace_iff_exists_isClopen.mp inferInstance hne
  obtain ⟨n, hn⟩ := hf ⟨W, hWcl⟩
  have hfn := congrFun h n
  simp only [clopenIndicatorMap_apply, hn] at hfn
  change decide (y₁ ∈ W) = decide (y₂ ∈ W) at hfn
  have h1 : decide (y₁ ∈ W) = true := decide_eq_true hy₁
  have h2 : decide (y₂ ∈ W) = false := decide_eq_false hy₂
  rw [h1, h2] at hfn
  cases hfn

/-- Every compact, Hausdorff, zero-dimensional, second-countable space admits a closed topological
embedding into Cantor's dyadic cube `ℕ → Bool`. -/
theorem isClosedEmbedding_nat_bool_of_zeroDimensional
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] [SecondCountableTopology Y] :
    ∃ φ : Y → (ℕ → Bool), IsClosedEmbedding φ := by
  have : Countable (TopologicalSpace.Clopens Y) :=
    TopologicalSpace.countable_clopens_of_compact_secondCountable Y
  obtain ⟨f, hf⟩ := exists_surjective_nat (TopologicalSpace.Clopens Y)
  refine ⟨clopenIndicatorMap f, ?_⟩
  exact (continuous_clopenIndicatorMap f).isClosedEmbedding
    (injective_clopenIndicatorMap_of_surjective hf)

/-- Every compact, Hausdorff, zero-dimensional, second-countable space admits a closed topological
embedding into the ternary Cantor set `↥cantorSet`. -/
theorem isClosedEmbedding_cantorSet_of_zeroDimensional
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] [SecondCountableTopology Y] :
    ∃ φ : Y → ↥cantorSet, IsClosedEmbedding φ := by
  obtain ⟨ψ, hψ⟩ := isClosedEmbedding_nat_bool_of_zeroDimensional Y
  exact ⟨cantorSetHomeomorphNatToBool.symm ∘ ψ,
    cantorSetHomeomorphNatToBool.symm.isClosedEmbedding.comp hψ⟩

/-- Every compact, Hausdorff, zero-dimensional, second-countable space is homeomorphic to a closed
subset `K ⊆ cantorSet` of `ℝ`. -/
theorem exists_isClosed_subset_cantorSet_homeomorph
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] [SecondCountableTopology Y] :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ cantorSet ∧ Nonempty (Y ≃ₜ ↥K) := by
  obtain ⟨φ, hφ⟩ := isClosedEmbedding_cantorSet_of_zeroDimensional Y
  refine ⟨Subtype.val '' Set.range φ, ?_, ?_, ?_⟩
  · exact isClosed_cantorSet.isClosedEmbedding_subtypeVal.isClosedMap _ hφ.isClosed_range
  · rintro _ ⟨y, _, rfl⟩; exact y.2
  · let e₁ : Y ≃ₜ Set.range φ := hφ.toIsEmbedding.toHomeomorph
    let e₂ : Set.range φ ≃ₜ (Subtype.val '' Set.range φ : Set ℝ) :=
      IsEmbedding.subtypeVal.homeomorphImage (Set.range φ)
    exact ⟨e₁.trans e₂⟩

end ZeroDimensionalCantor

/-! ### 2. Countable Component Families of Open Sets -/

section OpenComponents

/-- In any second-countable topological space, every pairwise disjoint family of nonempty open sets
is countable. -/
theorem countable_of_pairwise_disjoint_isOpen {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {ι : Type*} {U : ι → Set X}
    (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hUdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) : Countable ι := by
  let B := TopologicalSpace.countableBasis X
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  have hpick : ∀ i : ι, ∃ b ∈ B, b.Nonempty ∧ b ⊆ U i := fun i ↦ by
    obtain ⟨x, hx⟩ := hUne i
    obtain ⟨b, hbB, hxb, hbU⟩ := hB.mem_nhds_iff.mp ((hUo i).mem_nhds hx)
    exact ⟨b, hbB, ⟨x, hxb⟩, hbU⟩
  choose b hbB hbne hbU using hpick
  refine Function.Injective.countable (f := fun i ↦ (⟨b i, hbB i⟩ : B)) ?_
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := hbne i
  have hxj : x ∈ b j := by
    have : b i = b j := congrArg Subtype.val hij
    rwa [← this]
  exact (hUdisj hne).le_bot ⟨hbU i hx, hbU j hxj⟩

/-- In a locally connected, second-countable topological space, every open subset has countably many
connected components. -/
theorem countable_connectedComponents_compl_of_secondCountable_locallyConnected
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) : Countable (ConnectedComponents ↥U) := by
  have : LocallyConnectedSpace ↥U := hU.locallyConnectedSpace
  let compSet : ConnectedComponents ↥U → Set X := fun c ↦
    Subtype.val '' ((ConnectedComponents.mk : ↥U → ConnectedComponents ↥U) ⁻¹' {c})
  refine countable_of_pairwise_disjoint_isOpen (U := compSet) ?_ ?_ ?_
  · intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hopenU : IsOpen (connectedComponent x) := isOpen_connectedComponent
    have hpre : (ConnectedComponents.mk : ↥U → ConnectedComponents ↥U) ⁻¹'
        {ConnectedComponents.mk x} = connectedComponent x := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe,
        connectedComponent_eq_iff_mem]
    have hset : compSet (ConnectedComponents.mk x) = Subtype.val '' connectedComponent x := by
      simp [compSet, hpre]
    change IsOpen (compSet (ConnectedComponents.mk x))
    rw [hset]
    exact hU.isOpenMap_subtype_val _ hopenU
  · intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨x.1, x, rfl, rfl⟩
  · intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    subst hx
    exact hne (hx₁.symm.trans hx₂)

end OpenComponents

/-! ### 3. Metrizability, Separability, and Cantor Embeddings of `TauCeti.EndComponents X` -/

section EndSpaceCantor

variable (X : Type u) [TopologicalSpace X]
  [T2Space X] [WeaklyLocallyCompactSpace X] [SecondCountableTopology X]
  [LocallyConnectedSpace X] [PreconnectedSpace X]

omit [PreconnectedSpace X] in
/-- When `X` is Hausdorff, weakly locally compact, locally connected, and second-countable, its
Freudenthal end space `TauCeti.EndComponents X` is second-countable. -/
theorem secondCountableTopology_endComponents :
    SecondCountableTopology (TauCeti.EndComponents X) := by
  have : SigmaCompactSpace X := inferInstance
  let K := CompactExhaustion.choice X
  have hKmono : Monotone K := fun _ _ hmn ↦ K.subset hmn
  have hKc : ∀ n, IsCompact (K n) := K.isCompact
  have hcof : ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n :=
    fun _ hL ↦ K.exists_superset_of_isCompact hL
  have hcompCount : ∀ n : ℕ,
      Countable (WithDiscreteTopology (ConnectedComponents ↥(K n)ᶜ)) := fun n ↦ by
    have hopen : IsOpen (K n)ᶜ := (hKc n).isClosed.isOpen_compl
    have := countable_connectedComponents_compl_of_secondCountable_locallyConnected hopen
    exact (WithTopology.equiv (ConnectedComponents ↥(K n)ᶜ)
      (⊥ : TopologicalSpace _)).injective.countable
  have _ : ∀ n : ℕ, SecondCountableTopology
      (WithDiscreteTopology (ConnectedComponents ↥(K n)ᶜ)) := fun n ↦ by
    have _ := hcompCount n
    infer_instance
  let eOp : (∀ n : ℕᵒᵖ, WithDiscreteTopology (ConnectedComponents ↥(K n.unop)ᶜ)) ≃ₜ
      (∀ n : ℕ, WithDiscreteTopology (ConnectedComponents ↥(K n)ᶜ)) :=
    Homeomorph.piCongrLeft
      (Y := fun n : ℕ ↦ WithDiscreteTopology (ConnectedComponents ↥(K n)ᶜ))
      Opposite.equivToOpposite.symm
  have _ : SecondCountableTopology
      (∀ n : ℕᵒᵖ, WithDiscreteTopology (ConnectedComponents ↥(K n.unop)ᶜ)) :=
    eOp.secondCountableTopology
  have _ : SecondCountableTopology (TauCeti.DiscreteComponentComplSections (⇑K) hKmono) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : TauCeti.DiscreteComponentComplSections (⇑K) hKmono →
        ∀ n : ℕᵒᵖ, WithDiscreteTopology
          (ConnectedComponents ↥(K n.unop)ᶜ))).secondCountableTopology
  exact (TauCeti.endComponentsHomeomorphDiscreteSections hKmono hKc hcof).secondCountableTopology

omit [PreconnectedSpace X] in
/-- When `X` is Hausdorff, weakly locally compact, locally connected, and second-countable,
`TauCeti.EndComponents X` is separable. -/
theorem separableSpace_endComponents :
    TopologicalSpace.SeparableSpace (TauCeti.EndComponents X) := by
  have := secondCountableTopology_endComponents X
  infer_instance

/-- When `X` is Hausdorff, weakly locally compact, locally connected, preconnected, and
second-countable, `TauCeti.EndComponents X` is metrizable. -/
theorem metrizableSpace_endComponents :
    TopologicalSpace.MetrizableSpace (TauCeti.EndComponents X) := by
  have := secondCountableTopology_endComponents X
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (TauCeti.EndComponents X)

/-- When `X` is Hausdorff, weakly locally compact, locally connected, preconnected, and
second-countable, `TauCeti.EndComponents X` admits a closed topological embedding into
`↥cantorSet`. -/
theorem exists_isClosedEmbedding_endComponents_cantorSet :
    ∃ φ : TauCeti.EndComponents X → ↥cantorSet, IsClosedEmbedding φ := by
  have := secondCountableTopology_endComponents X
  exact isClosedEmbedding_cantorSet_of_zeroDimensional (TauCeti.EndComponents X)

/-- When `X` is Hausdorff, weakly locally compact, locally connected, preconnected, and
second-countable, `TauCeti.EndComponents X` is homeomorphic to a closed subset of `cantorSet`. -/
theorem exists_isClosed_cantorSet_homeomorph_endComponents :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ cantorSet ∧
      Nonempty (TauCeti.EndComponents X ≃ₜ ↥K) := by
  have := secondCountableTopology_endComponents X
  exact exists_isClosed_subset_cantorSet_homeomorph (TauCeti.EndComponents X)

end EndSpaceCantor

end PaperLib
