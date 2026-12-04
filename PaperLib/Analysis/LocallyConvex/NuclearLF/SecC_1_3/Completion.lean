/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Topology.Algebra.UniformMulAction

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Completions of Hausdorff TVS, Non-Metrizability of Strict LF-Spaces, and Fréchet Quotients

This module collects three core structural results on completions, strict countable LF-spaces,
and quotients of Fréchet spaces:

1. **Completion of a Hausdorff uniform topological vector space**:
   the canonical inclusion `UniformSpace.Completion.toComplL` is an injective topological embedding,
   closures of `0`-neighborhoods form a closed `0`-neighborhood basis of
   `UniformSpace.Completion E`, `(UniformSpace.Completion E, toComplL)` satisfies the initial-object
   universal property for continuous linear maps into complete Hausdorff uniform modules, and local
   convexity over `ℝ` passes to the uniform completion.
2. **Baire–Fréchet stabilization and non-metrizability of strict countable LF-spaces**:
   if a Hausdorff first-countable Baire topological vector space over $\mathbb{K} \in \{\mathbb{R},
   \mathbb{C}\}$ is covered by the ranges of countably many continuous linear maps from Fréchet
   spaces, then one of the maps is already surjective and open. Consequently, no complete Hausdorff
   uniform topological vector space covered strictly by countably many Fréchet spaces is
   first-countable or metrizable. We also construct the canonical countable-dimensional strict
   LF-space $\bigoplus_{n \in \mathbb{N}} \mathbb{R}$ (`ℕ →₀ ℝ` with the final locally convex
   topology of the finite-dimensional inclusions `Fin n → ℝ`) and prove that it is Hausdorff,
   locally convex, embeds every finite-dimensional step topologically, and is neither
   first-countable nor metrizable.
3. **Quotient permanence for locally convex and Fréchet spaces**:
   every quotient of a locally convex space by a submodule is locally convex, and the quotient of a
   Fréchet space by a closed submodule is Hausdorff, metrizable, complete, and Fréchet, illustrated
   by a nontrivial quotient of `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `UniformSpace.Completion.isEmbedding_toComplL`,
  `UniformSpace.Completion.injective_toComplL`,
  `UniformSpace.Completion.hasBasis_closed_nhds_zero`,
  `UniformSpace.Completion.existsUnique_continuousLinearMap_extension`,
  `UniformSpace.Completion.locallyConvexSpace`: completion embedding, closed `0`-neighborhood basis,
  universal initial-object extension property, and local convexity permanence.
- `LocallyConvex.exists_surjective_and_isOpenMap_of_iUnion_range_eq_univ`,
  `LocallyConvex.not_firstCountableTopology_of_complete_strict_frechet_cover`,
  `LocallyConvex.not_metrizableSpace_of_complete_strict_frechet_cover`: Baire–Fréchet stabilization
  and non-metrizability of complete strict countable Fréchet covers.
- `LocallyConvex.finSupportIncl`, `LocallyConvex.finSupportIncl_apply`,
  `LocallyConvex.countableDirectSumTopology`,
  `LocallyConvex.t2Space_countableDirectSumTopology`,
  `LocallyConvex.locallyConvexSpace_countableDirectSumTopology`,
  `LocallyConvex.isEmbedding_finSupportIncl`,
  `LocallyConvex.not_firstCountableTopology_countableDirectSumTopology`,
  `LocallyConvex.not_metrizableSpace_countableDirectSumTopology`: canonical countable-dimensional
  strict LF-space $\bigoplus_{n \in \mathbb{N}} \mathbb{R}$ and its non-metrizability.
- `LocallyConvex.locallyConvexSpace_quotient`,
  `IsFrechetSpace.quotient_t2Space`,
  `IsFrechetSpace.quotient_metrizableSpace`,
  `IsFrechetSpace.quotient_completeSpace`,
  `LocallyConvex.frechet_quotient_summary`,
  `LocallyConvex.euclideanSpace_quotient_frechet_witness`: locally convex and Fréchet quotient
  permanence and nontrivial witness.

## Source correspondence

- Nuclear LF-space notes, Section C.1.3:
  - Completion universal property, closed `0`-neighborhood basis, and local convexity permanence:
    `UniformSpace.Completion.isEmbedding_toComplL`,
    `UniformSpace.Completion.injective_toComplL`,
    `UniformSpace.Completion.hasBasis_closed_nhds_zero`,
    `UniformSpace.Completion.existsUnique_continuousLinearMap_extension`,
    `UniformSpace.Completion.locallyConvexSpace`.
  - Non-metrizability of strict countable LF-spaces and canonical witness
    $\bigoplus_{n \in \mathbb{N}} \mathbb{R}$:
    `LocallyConvex.exists_surjective_and_isOpenMap_of_iUnion_range_eq_univ`,
    `LocallyConvex.not_firstCountableTopology_of_complete_strict_frechet_cover`,
    `LocallyConvex.not_metrizableSpace_of_complete_strict_frechet_cover`,
    `LocallyConvex.finSupportIncl`,
    `LocallyConvex.countableDirectSumTopology`,
    `LocallyConvex.t2Space_countableDirectSumTopology`,
    `LocallyConvex.locallyConvexSpace_countableDirectSumTopology`,
    `LocallyConvex.isEmbedding_finSupportIncl`,
    `LocallyConvex.not_firstCountableTopology_countableDirectSumTopology`,
    `LocallyConvex.not_metrizableSpace_countableDirectSumTopology`.
  - Fréchet quotient permanence (Remark C.1.3.4):
    `LocallyConvex.locallyConvexSpace_quotient`,
    `IsFrechetSpace.quotient_t2Space`,
    `IsFrechetSpace.quotient_metrizableSpace`,
    `IsFrechetSpace.quotient_completeSpace`,
    `LocallyConvex.frechet_quotient_summary`,
    `LocallyConvex.euclideanSpace_quotient_frechet_witness`.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped NNReal Pointwise Uniformity

/-! ### Completion of a Hausdorff topological vector space -/

namespace UniformSpace.Completion

section CompletionEmbedding

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E]

/-- For a Hausdorff uniform topological module `E`, the canonical continuous linear map
`UniformSpace.Completion.toComplL : E →L[𝕜] UniformSpace.Completion E` is a topological
embedding. -/
theorem isEmbedding_toComplL [T2Space E] :
    Topology.IsEmbedding (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)) :=
  (UniformSpace.Completion.isUniformEmbedding_coe E).isEmbedding

/-- For a Hausdorff uniform topological module `E`, the canonical continuous linear map
`UniformSpace.Completion.toComplL : E →L[𝕜] UniformSpace.Completion E` is injective. -/
theorem injective_toComplL [T2Space E] :
    Function.Injective (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)) :=
  UniformSpace.Completion.coe_injective E

end CompletionEmbedding

section ClosedNhdsBasis

variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]

/-- The closures of `0`-neighborhoods of `E` form a closed `0`-neighborhood basis of the uniform
completion `UniformSpace.Completion E`. -/
theorem hasBasis_closed_nhds_zero :
    (𝓝 (0 : UniformSpace.Completion E)).HasBasis (fun U : Set E ↦ U ∈ 𝓝 (0 : E))
      (fun U ↦ closure (((↑) : E → UniformSpace.Completion E) '' U)) := by
  simpa only [UniformSpace.Completion.coe_zero, id_eq] using
    (Filter.basis_sets (𝓝 (0 : E))).hasBasis_of_isDenseInducing
      (UniformSpace.Completion.isDenseInducing_coe (α := E))

end ClosedNhdsBasis

section UniversalProperty

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul 𝕜 F] [T2Space F] [CompleteSpace F]

/-- **Universal initial-object property of the uniform completion**: every continuous `𝕜`-linear
map `f : E →L[𝕜] F` into a complete Hausdorff uniform `𝕜`-module `F` factors uniquely through
`UniformSpace.Completion.toComplL : E →L[𝕜] UniformSpace.Completion E`. -/
theorem existsUnique_continuousLinearMap_extension (f : E →L[𝕜] F) :
    ∃! g : UniformSpace.Completion E →L[𝕜] F,
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) = f := by
  refine ⟨f.fromCompletion, ?_, fun g hg ↦ ?_⟩
  · ext x
    exact f.fromCompletion_apply_coe x
  · symm
    refine f.fromCompletion_unique g fun x ↦ ?_
    have hx := DFunLike.congr_fun hg x
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using hx.symm

end UniversalProperty

section LocalConvexityPermanence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Local convexity permanence under completion**: the separated uniform completion of a locally
convex real uniform topological vector space is locally convex. -/
theorem locallyConvexSpace :
    LocallyConvexSpace ℝ (UniformSpace.Completion E) := by
  let ι : E →ₗ[ℝ] UniformSpace.Completion E :=
    (UniformSpace.Completion.toComplL (S := ℝ) (α := E)).toLinearMap
  have hbasis : (𝓝 (0 : UniformSpace.Completion E)).HasBasis
      (fun U : Set E ↦ U ∈ 𝓝 (0 : E) ∧ Convex ℝ U)
      (fun U ↦ closure (ι '' U)) := by
    simpa only [UniformSpace.Completion.coe_zero, id_eq, ι, ContinuousLinearMap.coe_coe,
      UniformSpace.Completion.coe_toComplL] using
      (LocallyConvexSpace.convex_basis_zero ℝ E).hasBasis_of_isDenseInducing
        (UniformSpace.Completion.isDenseInducing_coe (α := E))
  exact LocallyConvexSpace.ofBasisZero ℝ (UniformSpace.Completion E)
    (fun U ↦ closure (ι '' U)) (fun U ↦ U ∈ 𝓝 (0 : E) ∧ Convex ℝ U) hbasis
    fun _ hU ↦ (hU.2.linear_image ι).closure

end LocalConvexityPermanence

end UniformSpace.Completion

/-! ### Baire–Fréchet stabilization and strict countable LF-spaces -/

namespace LocallyConvex

section BaireFrechetStabilization

variable {𝕜 : Type*} [RCLike 𝕜] {F : ℕ → Type*}
  [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)] [∀ n, UniformSpace (F n)]
  [∀ n, IsFrechetSpace 𝕜 (F n)]

/-- **Baire–Fréchet stabilization**: if a Hausdorff first-countable Baire topological vector space
`E` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is covered by the ranges of countably many
continuous linear maps `f n : F n →L[𝕜] E` from Fréchet spaces, then at least one `f n` is
surjective and an open mapping. -/
theorem exists_surjective_and_isOpenMap_of_iUnion_range_eq_univ
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FirstCountableTopology E] [BaireSpace E]
    (f : ∀ n : ℕ, F n →L[𝕜] E) (hcov : (⋃ n : ℕ, Set.range (f n)) = Set.univ) :
    ∃ n : ℕ, Function.Surjective (f n) ∧ IsOpenMap (f n) := by
  have huniv_nm : ¬ IsMeagre (Set.univ : Set E) :=
    not_isMeagre_of_isOpen isOpen_univ ⟨(0 : E), trivial⟩
  have hex : ∃ n : ℕ, ¬ IsMeagre (Set.range (f n)) := by
    by_contra h
    push Not at h
    exact huniv_nm (hcov ▸ isMeagre_iUnion h)
  obtain ⟨n, hnm⟩ := hex
  exact ⟨n, (f n).surjective_of_not_isMeagre_range_frechet hnm,
    (f n).isOpenMap_of_not_isMeagre_range_frechet hnm⟩

/-- A complete Hausdorff uniform topological vector space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ covered strictly by countably many continuous linear images of Fréchet spaces cannot
be first-countable. -/
theorem not_firstCountableTopology_of_complete_strict_frechet_cover
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] [CompleteSpace E]
    (f : ∀ n : ℕ, F n →L[𝕜] E) (hcov : (⋃ n : ℕ, Set.range (f n)) = Set.univ)
    (hstrict : ∀ n : ℕ, ¬ Function.Surjective (f n)) :
    ¬ FirstCountableTopology E := by
  intro hfc
  have _ : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace E := inferInstance
  have _ : BaireSpace E := inferInstance
  obtain ⟨n, hsurj, -⟩ := exists_surjective_and_isOpenMap_of_iUnion_range_eq_univ f hcov
  exact hstrict n hsurj

/-- **Non-metrizability of complete strict countable Fréchet covers**: a complete Hausdorff uniform
topological vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ covered strictly by
countably many continuous linear images of Fréchet spaces is not metrizable. -/
theorem not_metrizableSpace_of_complete_strict_frechet_cover
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] [CompleteSpace E]
    (f : ∀ n : ℕ, F n →L[𝕜] E) (hcov : (⋃ n : ℕ, Set.range (f n)) = Set.univ)
    (hstrict : ∀ n : ℕ, ¬ Function.Surjective (f n)) :
    ¬ TopologicalSpace.MetrizableSpace E := fun hmet ↦
  not_firstCountableTopology_of_complete_strict_frechet_cover f hcov hstrict
    (let _ : TopologicalSpace.MetrizableSpace E := hmet; inferInstance)

end BaireFrechetStabilization

/-! ### Canonical countable-dimensional strict LF-space `⨁_{n : ℕ} ℝ` -/

section CountableDirectSumLF

/-- The canonical `ℝ`-linear inclusion of `Fin n → ℝ` into the countable direct sum `ℕ →₀ ℝ`
supported on `{0, ..., n - 1}`. -/
noncomputable def finSupportIncl (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun v := ∑ i : Fin n, Finsupp.single (i : ℕ) (v i)
  map_add' v w := by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, ← Finsupp.smul_single]

/-- Coordinate evaluation formula for `LocallyConvex.finSupportIncl`. -/
@[simp]
theorem finSupportIncl_apply (n : ℕ) (v : Fin n → ℝ) (k : ℕ) :
    finSupportIncl n v k = if h : k < n then v ⟨k, h⟩ else 0 := by
  classical
  change (Finsupp.applyAddHom (M := ℝ) k) (∑ i : Fin n, Finsupp.single (i : ℕ) (v i)) = _
  rw [map_sum]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℕ) ≠ k := fun h ↦ hk (h ▸ j.isLt)
    simp [hne]

/-- The strict LF-space topology on `ℕ →₀ ℝ` defined as the final locally convex topology of the
finite-dimensional step inclusions `LocallyConvex.finSupportIncl n : (Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)`.
-/
@[instance_reducible]
noncomputable def countableDirectSumTopology : TopologicalSpace (ℕ →₀ ℝ) :=
  TauCeti.finalLocallyConvexTopology finSupportIncl

/-- Projection from `ℕ →₀ ℝ` onto the first `n` coordinates `Fin n → ℝ`. -/
private def finSupportProj (n : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_coordEval_countableDirectSumTopology (k : ℕ) :
    @Continuous (ℕ →₀ ℝ) ℝ countableDirectSumTopology _
      (Finsupp.lapply (R := ℝ) (M := ℝ) k) := by
  rw [countableDirectSumTopology,
    TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
  intro n
  have heq : ((Finsupp.lapply (R := ℝ) (M := ℝ) k) ∘ finSupportIncl n) =
      fun v : Fin n → ℝ ↦ if h : k < n then v ⟨k, h⟩ else 0 := by
    funext v
    exact finSupportIncl_apply n v k
  rw [heq]
  split_ifs with hk
  · exact continuous_apply (⟨k, hk⟩ : Fin n)
  · exact continuous_const

private lemma continuous_finSupportProj_countableDirectSumTopology (n : ℕ) :
    @Continuous (ℕ →₀ ℝ) (Fin n → ℝ) countableDirectSumTopology _ (finSupportProj n) := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := countableDirectSumTopology
  refine continuous_pi fun i ↦ ?_
  exact continuous_coordEval_countableDirectSumTopology i

/-- The countable direct sum topology on `ℕ →₀ ℝ` is locally convex over `ℝ`. -/
theorem locallyConvexSpace_countableDirectSumTopology :
    @LocallyConvexSpace ℝ (ℕ →₀ ℝ) _ _ _ _ countableDirectSumTopology :=
  show @LocallyConvexSpace ℝ (ℕ →₀ ℝ) _ _ _ _ (TauCeti.finalLocallyConvexTopology finSupportIncl)
    from inferInstance

/-- The countable direct sum topology on `ℕ →₀ ℝ` is Hausdorff: the coordinate evaluations are
continuous and separate points. -/
theorem t2Space_countableDirectSumTopology :
    @T2Space (ℕ →₀ ℝ) countableDirectSumTopology := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := countableDirectSumTopology
  refine ⟨fun x y hxy ↦ ?_⟩
  have hex : ∃ k : ℕ, x k ≠ y k := by
    by_contra h
    push Not at h
    exact hxy (Finsupp.ext h)
  obtain ⟨k, hk⟩ := hex
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hk
  have hc : Continuous (Finsupp.lapply (R := ℝ) (M := ℝ) k) :=
    continuous_coordEval_countableDirectSumTopology k
  exact ⟨Finsupp.lapply (R := ℝ) (M := ℝ) k ⁻¹' U, Finsupp.lapply (R := ℝ) (M := ℝ) k ⁻¹' V,
    hU.preimage hc, hV.preimage hc, hxU, hyV, hUV.preimage _⟩

/-- Every finite-dimensional step inclusion `finSupportIncl n : (Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)` is a
topological embedding for `countableDirectSumTopology`. -/
theorem isEmbedding_finSupportIncl (n : ℕ) :
    @Topology.IsEmbedding (Fin n → ℝ) (ℕ →₀ ℝ) _ countableDirectSumTopology (finSupportIncl n) := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := countableDirectSumTopology
  have hcont : Continuous (finSupportIncl n) :=
    TauCeti.FinalLocallyConvexTopology.continuous finSupportIncl n
  have hproj : Continuous (finSupportProj n) :=
    continuous_finSupportProj_countableDirectSumTopology n
  have hleft : Function.LeftInverse (finSupportProj n) (finSupportIncl n) := fun v ↦ by
    funext i
    change finSupportIncl n v i = v i
    rw [finSupportIncl_apply, dite_eq_left i.isLt]
  exact hleft.isEmbedding hproj hcont

/-- Diagonal weighted `ℓ¹`-seminorm on `ℕ →₀ ℝ` with nonnegative weight sequence `w : ℕ → ℝ`. -/
private noncomputable def weightedL1Seminorm (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    Seminorm ℝ (ℕ →₀ ℝ) where
  toFun x := x.sum fun k a ↦ w k * |a|
  map_zero' := by simp
  add_le' x y := by
    classical
    let s : Finset ℕ := x.support ∪ y.support
    have hx : (x.sum fun k a ↦ w k * |a|) = ∑ k ∈ s, w k * |x k| :=
      Finsupp.sum_of_support_subset x Finset.subset_union_left _ fun _ _ ↦ by simp
    have hy : (y.sum fun k a ↦ w k * |a|) = ∑ k ∈ s, w k * |y k| :=
      Finsupp.sum_of_support_subset y Finset.subset_union_right _ fun _ _ ↦ by simp
    have hxy : ((x + y).sum fun k a ↦ w k * |a|) = ∑ k ∈ s, w k * |x k + y k| :=
      Finsupp.sum_of_support_subset (x + y) Finsupp.support_add _ fun _ _ ↦ by simp
    rw [hx, hy, hxy, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le (x k) (y k)) (hw k)
  neg' x := by
    classical
    have hneg : ((-x).sum fun k a ↦ w k * |a|) = ∑ k ∈ x.support, w k * |-x k| :=
      Finsupp.sum_of_support_subset (-x) (by simp) _ fun _ _ ↦ by simp
    rw [hneg, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  smul' c x := by
    classical
    have hsm : ((c • x).sum fun k a ↦ w k * |a|) = ∑ k ∈ x.support, w k * |c * x k| :=
      Finsupp.sum_of_support_subset (c • x) Finsupp.support_smul _ fun _ _ ↦ by simp
    rw [hsm, Finsupp.sum, Real.norm_eq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul]
    ring

private lemma continuous_weightedL1Seminorm_countableDirectSumTopology
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    @Continuous (ℕ →₀ ℝ) ℝ countableDirectSumTopology _ (weightedL1Seminorm w hw) := by
  rw [countableDirectSumTopology,
    TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_real]
  intro n
  have heq : ((weightedL1Seminorm w hw).comp (finSupportIncl n) : (Fin n → ℝ) → ℝ) =
      fun v ↦ ∑ i : Fin n, w i * |v i| := by
    funext v
    classical
    change (finSupportIncl n v).sum (fun k a ↦ w k * |a|) = _
    have hsub : (finSupportIncl n v).support ⊆ Finset.range n := by
      intro k hk
      rw [Finsupp.mem_support_iff, finSupportIncl_apply] at hk
      by_contra hnot
      rw [Finset.mem_range] at hnot
      exact hk (dite_eq_right hnot)
    rw [Finsupp.sum_of_support_subset (finSupportIncl n v) hsub _ (fun _ _ ↦ by simp),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ w k * |finSupportIncl n v k|) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [finSupportIncl_apply, i.isLt]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_abs.comp (continuous_apply i))

/-- **Non-first-countability of `⨁_{n : ℕ} ℝ`**: the countable direct sum topology on `ℕ →₀ ℝ`
is not first-countable. -/
theorem not_firstCountableTopology_countableDirectSumTopology :
    ¬ @FirstCountableTopology (ℕ →₀ ℝ) countableDirectSumTopology := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := countableDirectSumTopology
  have _ : IsTopologicalAddGroup (ℕ →₀ ℝ) :=
    show @IsTopologicalAddGroup (ℕ →₀ ℝ) (TauCeti.finalLocallyConvexTopology finSupportIncl) _
      from inferInstance
  have _ : ContinuousSMul ℝ (ℕ →₀ ℝ) :=
    show @ContinuousSMul ℝ (ℕ →₀ ℝ) _ _ (TauCeti.finalLocallyConvexTopology finSupportIncl)
      from inferInstance
  intro hfc
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : ℕ →₀ ℝ))
  have hchoose : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ c • Finsupp.single k (1 : ℝ) ∈ U k := fun k ↦ by
    have hcont_smul : Continuous (fun t : ℝ ↦ t • Finsupp.single k (1 : ℝ)) :=
      continuous_id.smul continuous_const
    have hlim : Tendsto (fun t : ℝ ↦ t • Finsupp.single k (1 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hcont_smul.tendsto (0 : ℝ)
    have hpre : (fun t : ℝ ↦ t • Finsupp.single k (1 : ℝ)) ⁻¹' U k ∈ 𝓝 (0 : ℝ) :=
      hlim (hU.mem k)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨ε / 2, half_pos hε_pos, hε_sub ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  choose c hc_pos hc_mem using hchoose
  let w : ℕ → ℝ := fun k ↦ 2 / c k
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp only [w]
    exact div_nonneg zero_le_two (hc_pos k).le
  let p : Seminorm ℝ (ℕ →₀ ℝ) := weightedL1Seminorm w hw_nonneg
  have hp_cont : Continuous p :=
    continuous_weightedL1Seminorm_countableDirectSumTopology w hw_nonneg
  have hball_nhds : p.ball 0 1 ∈ 𝓝 (0 : ℕ →₀ ℝ) := p.ball_mem_nhds hp_cont one_pos
  obtain ⟨k, hk_sub⟩ := hU.mem_iff.mp hball_nhds
  have hk_lt : p (c k • Finsupp.single k (1 : ℝ)) < 1 :=
    (p.mem_ball_zero).mp (hk_sub (hc_mem k))
  have hp_val : p (c k • Finsupp.single k (1 : ℝ)) = 2 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (hc_pos k)]
    change c k * ((Finsupp.single k (1 : ℝ)).sum fun j a ↦ w j * |a|) = 2
    rw [Finsupp.sum_single_index (by simp)]
    simp only [w, abs_one, mul_one]
    exact mul_div_cancel₀ 2 (hc_pos k).ne'
  linarith

/-- **Non-metrizability of `⨁_{n : ℕ} ℝ`**: the canonical countable-dimensional strict LF-space
`ℕ →₀ ℝ` with `countableDirectSumTopology` is not metrizable. -/
theorem not_metrizableSpace_countableDirectSumTopology :
    ¬ @TopologicalSpace.MetrizableSpace (ℕ →₀ ℝ) countableDirectSumTopology := fun hmet ↦
  not_firstCountableTopology_countableDirectSumTopology
    (let _ : TopologicalSpace (ℕ →₀ ℝ) := countableDirectSumTopology
     let _ : TopologicalSpace.MetrizableSpace (ℕ →₀ ℝ) := hmet
     inferInstance)

end CountableDirectSumLF

/-! ### Quotients of locally convex and Fréchet spaces -/

section LocallyConvexQuotient

/-- Every quotient `E ⧸ N` of a locally convex real topological vector space `E` by a
`𝕜`-submodule `N` (over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) is locally convex over `ℝ`.
-/
theorem locallyConvexSpace_quotient {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

end LocallyConvexQuotient

end LocallyConvex

section FrechetQuotientProperties

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E]

/-- The quotient `E ⧸ N` of a Fréchet space `E` by a closed submodule `N` is Hausdorff. -/
theorem IsFrechetSpace.quotient_t2Space [h : IsFrechetSpace 𝕜 E] (N : Submodule 𝕜 E)
    (hN : IsClosed (N : Set E)) : T2Space (E ⧸ N) := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  have hQ := IsFrechetSpace.quotient N hN
  exact hQ.t2Space

/-- The quotient `E ⧸ N` of a Fréchet space `E` by a closed submodule `N` is metrizable. -/
theorem IsFrechetSpace.quotient_metrizableSpace [h : IsFrechetSpace 𝕜 E] (N : Submodule 𝕜 E)
    (hN : IsClosed (N : Set E)) : TopologicalSpace.MetrizableSpace (E ⧸ N) := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  let _ : UniformSpace (E ⧸ N) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)
  have hQ : IsFrechetSpace 𝕜 (E ⧸ N) := IsFrechetSpace.quotient N hN
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace (E ⧸ N) :=
    hQ.isCompletelyMetrizableSpace
  infer_instance

/-- The quotient `E ⧸ N` of a Fréchet space `E` by a closed submodule `N` is complete for its
canonical topological-group uniformity `IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)`. -/
theorem IsFrechetSpace.quotient_completeSpace [h : IsFrechetSpace 𝕜 E] (N : Submodule 𝕜 E)
    (hN : IsClosed (N : Set E)) :
    let _ : IsUniformAddGroup E := h.isUniformAddGroup
    @CompleteSpace (E ⧸ N) (IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)) := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  have hQ := IsFrechetSpace.quotient N hN
  exact hQ.completeSpace

end FrechetQuotientProperties

namespace LocallyConvex

/-- **Fréchet quotient permanence summary**: the quotient `E ⧸ N` of a Fréchet space `E` by a
closed submodule `N` over a nontrivially normed field `𝕜` is a Hausdorff, metrizable, complete
Fréchet space for `IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)`. -/
theorem frechet_quotient_summary {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E]
    (N : Submodule 𝕜 E) (hN : IsClosed (N : Set E)) :
    let _ : IsUniformAddGroup E := h.isUniformAddGroup
    T2Space (E ⧸ N) ∧
      TopologicalSpace.MetrizableSpace (E ⧸ N) ∧
      @CompleteSpace (E ⧸ N) (IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)) ∧
      @IsFrechetSpace 𝕜 (E ⧸ N) _ _ _ (IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)) := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  exact ⟨IsFrechetSpace.quotient_t2Space N hN,
    IsFrechetSpace.quotient_metrizableSpace N hN,
    IsFrechetSpace.quotient_completeSpace N hN,
    IsFrechetSpace.quotient N hN⟩

/-- Nontrivial witness for Fréchet quotient permanence: the quotient of
`EuclideanSpace ℝ (Fin 2)` by the closed line spanned by `EuclideanSpace.single 0 1` is a
nontrivial, Hausdorff, metrizable, complete, locally convex Fréchet space. -/
theorem euclideanSpace_quotient_frechet_witness :
    let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    Nontrivial (EuclideanSpace ℝ (Fin 2) ⧸ N) ∧
      T2Space (EuclideanSpace ℝ (Fin 2) ⧸ N) ∧
      TopologicalSpace.MetrizableSpace (EuclideanSpace ℝ (Fin 2) ⧸ N) ∧
      @CompleteSpace (EuclideanSpace ℝ (Fin 2) ⧸ N)
        (IsTopologicalAddGroup.rightUniformSpace (EuclideanSpace ℝ (Fin 2) ⧸ N)) ∧
      LocallyConvexSpace ℝ (EuclideanSpace ℝ (Fin 2) ⧸ N) ∧
      @IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2) ⧸ N) _ _ _
        (IsTopologicalAddGroup.rightUniformSpace (EuclideanSpace ℝ (Fin 2) ⧸ N)) := by
  let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
  have _ : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  have hN_closed : IsClosed (N : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional N
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2) ⧸ N) := by
    refine ⟨⟨0, N.mkQ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)), fun h ↦ ?_⟩⟩
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp h.symm
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    simp at h1
  obtain ⟨ht2, hmet, hcomp, hfrech⟩ := frechet_quotient_summary N hN_closed
  exact ⟨hnt, ht2, hmet, hcomp, locallyConvexSpace_quotient N, hfrech⟩

end LocallyConvex
