/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Strong Operator Topology on Bounded Linear Operators

This module develops the locally convex, metrizability, quasi-completeness, non-completeness,
and unitary-subgroup properties of the strong operator topology (`PointwiseConvergenceCLM`,
denoted `E →SLₚₜ[σ] F` and `E →Lₚₜ[𝕜] F`) on continuous linear maps between normed, Banach, and
Hilbert spaces.

## Main declarations

- `PointwiseConvergenceCLM.locallyConvexSpace_rclike`: local convexity of `E →SLₚₜ[σ] F` over
  $\mathbb{K}_2 \in \{\mathbb{R}, \mathbb{C}\}$.
- `PointwiseConvergenceCLM.isVonNBounded_iff_exists_norm_le`,
  `PointwiseConvergenceCLM.isVonNBounded_iff_isBounded`,
  `PointwiseConvergenceCLM.isVonNBounded_image_toPointwiseConvergenceCLM_iff`: coincidence of
  strong-operator von Neumann boundedness with uniform operator-norm boundedness on Banach
  domains (Banach–Steinhaus).
- `PointwiseConvergenceCLM.isEmbedding_restrict_of_dense_of_norm_le`,
  `PointwiseConvergenceCLM.metrizableSpace_of_norm_le`,
  `PointwiseConvergenceCLM.secondCountableTopology_of_norm_le`,
  `PointwiseConvergenceCLM.metrizableSpace_of_isVonNBounded`,
  `PointwiseConvergenceCLM.secondCountableTopology_of_isVonNBounded`,
  `PointwiseConvergenceCLM.metrizableSpace_closedBall`,
  `PointwiseConvergenceCLM.secondCountableTopology_closedBall`: metrizability and
  second-countability of norm-bounded and von Neumann bounded subsets in the strong operator
  topology when the domain is separable.
- `PointwiseConvergenceCLM.isClosed_norm_le`, `PointwiseConvergenceCLM.isComplete_norm_le`,
  `PointwiseConvergenceCLM.quasiCompleteSpace`,
  `PointwiseConvergenceCLM.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail`: closedness and
  completeness of operator-norm balls, quasi-completeness of `E →SLₚₜ[σ] F` for Banach `E` and
  `F`, and convergence of Cauchy nets with a von Neumann bounded tail.
- `PointwiseConvergenceCLM.not_completeSpace_hilbert_of_infiniteDimensional`: failure of full
  completeness of `H →Lₚₜ[𝕜] H` for every infinite-dimensional Hilbert space `H`.
- `Unitary.opNorm_le_one`, `PointwiseConvergenceCLM.isVonNBounded_image_unitary`,
  `PointwiseConvergenceCLM.metrizableSpace_image_unitary`,
  `PointwiseConvergenceCLM.secondCountableTopology_image_unitary`,
  `Unitary.isTopologicalGroup_sot`, `Unitary.metrizableSpace_sot`,
  `Unitary.secondCountableTopology_sot`: uniform norm bound, boundedness, topological group
  structure, metrizability, and second-countability of the unitary group in the strong operator
  topology.
- `MeasureTheory.Lp.quasiCompleteSpace_sot`, `MeasureTheory.Lp.isTopologicalGroup_unitary_sot`,
  `MeasureTheory.Lp.separableSpace_haar`, `MeasureTheory.Lp.metrizableSpace_sot_of_isVonNBounded`,
  `MeasureTheory.Lp.secondCountableTopology_sot_of_isVonNBounded`,
  `MeasureTheory.Lp.metrizableSpace_unitary_sot`,
  `MeasureTheory.Lp.secondCountableTopology_unitary_sot`: specialization to $L^2(\alpha, \mu)$ and
  to $L^2(G, \mu)$ for a Haar measure $\mu$ on a second-countable locally compact topological
  group $G$.
- `PointwiseConvergenceCLM.witness_lp_two_complex`: concrete intended-domain witness on
  $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

- Section C.3.3 (operator norm vs. strong operator topology, Lemma C.3.3.1 (1)–(2),
  non-completeness for infinite-dimensional Hilbert spaces, and Remark 4.3.1.6 pointer to
  $L^2(G, \mu)$ and its unitary group):
  - Boundedness equivalence (`[Scha, Ch. III, 3.4]`):
    `PointwiseConvergenceCLM.isVonNBounded_iff_exists_norm_le`,
    `PointwiseConvergenceCLM.isVonNBounded_iff_isBounded`,
    `PointwiseConvergenceCLM.isVonNBounded_image_toPointwiseConvergenceCLM_iff`.
  - Metrizability of bounded subsets for separable domain (`[Cnw-a, Ch. IX, Prop. 1.3(e)]`,
    Lemma C.3.3.1(1)):
    `PointwiseConvergenceCLM.isEmbedding_restrict_of_dense_of_norm_le`,
    `PointwiseConvergenceCLM.metrizableSpace_of_norm_le`,
    `PointwiseConvergenceCLM.secondCountableTopology_of_norm_le`,
    `PointwiseConvergenceCLM.metrizableSpace_of_isVonNBounded`,
    `PointwiseConvergenceCLM.secondCountableTopology_of_isVonNBounded`,
    `PointwiseConvergenceCLM.metrizableSpace_closedBall`,
    `PointwiseConvergenceCLM.secondCountableTopology_closedBall`.
  - Quasi-completeness and bounded Cauchy nets (Lemma C.3.3.1(2)):
    `PointwiseConvergenceCLM.isClosed_norm_le`, `PointwiseConvergenceCLM.isComplete_norm_le`,
    `PointwiseConvergenceCLM.quasiCompleteSpace`,
    `PointwiseConvergenceCLM.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail`.
  - Failure of full completeness for infinite-dimensional Hilbert spaces:
    `PointwiseConvergenceCLM.not_completeSpace_hilbert_of_infiniteDimensional`,
    `PointwiseConvergenceCLM.witness_lp_two_complex`.
  - Unitary group in the strong operator topology and $L^2(G, \mu)$ specialization:
    `Unitary.opNorm_le_one`, `PointwiseConvergenceCLM.isVonNBounded_image_unitary`,
    `PointwiseConvergenceCLM.metrizableSpace_image_unitary`,
    `PointwiseConvergenceCLM.secondCountableTopology_image_unitary`,
    `Unitary.isTopologicalGroup_sot`, `Unitary.metrizableSpace_sot`,
    `Unitary.secondCountableTopology_sot`, `MeasureTheory.Lp.separableSpace_haar`,
    `MeasureTheory.Lp.metrizableSpace_sot_of_isVonNBounded`,
    `MeasureTheory.Lp.secondCountableTopology_sot_of_isVonNBounded`,
    `MeasureTheory.Lp.quasiCompleteSpace_sot`, `MeasureTheory.Lp.isTopologicalGroup_unitary_sot`,
    `MeasureTheory.Lp.metrizableSpace_unitary_sot`,
    `MeasureTheory.Lp.secondCountableTopology_unitary_sot`.
-/

@[expose] public section

open Bornology Filter Set TopologicalSpace Topology
open scoped ComplexOrder ENNReal Uniformity

namespace PointwiseConvergenceCLM

section LocallyConvexRCLike

variable {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [RCLike 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- The strong operator topology on `E →SLₚₜ[σ] F` is locally convex over
$\mathbb{K}_2 \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem locallyConvexSpace_rclike : LocallyConvexSpace 𝕜₂ (E →SLₚₜ[σ] F) := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜₂ F
  exact LocallyConvexSpace.of_real

end LocallyConvexRCLike

section Boundedness

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

private lemma isVonNBounded_of_exists_norm_le {s : Set (E →SLₚₜ[σ] F)}
    (h : ∃ C : ℝ, ∀ T ∈ s, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ C) :
    IsVonNBounded 𝕜₂ s := by
  obtain ⟨C, hC⟩ := h
  rw [(PointwiseConvergenceCLM.withSeminorms (σ := σ) (E := E)
    (F := F)).isVonNBounded_iff_seminorm_bounded]
  intro x
  refine ⟨max C 0 * ‖x‖ + 1, by positivity, fun T hT ↦ ?_⟩
  have hle : ‖T x‖ ≤ ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ * ‖x‖ :=
    ((ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T).le_opNorm x
  have hC' : ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ max C 0 :=
    (hC T hT).trans (le_max_left C 0)
  have hmul : ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ * ‖x‖ ≤
      max C 0 * ‖x‖ := mul_le_mul_of_nonneg_right hC' (norm_nonneg x)
  change ‖T x‖ < max C 0 * ‖x‖ + 1
  linarith

/-- On a Banach space `E`, a subset of `E →SLₚₜ[σ] F` is von Neumann bounded for the strong
operator topology if and only if it is uniformly bounded in operator norm. -/
theorem isVonNBounded_iff_exists_norm_le [CompleteSpace E] {s : Set (E →SLₚₜ[σ] F)} :
    IsVonNBounded 𝕜₂ s ↔
      ∃ C : ℝ, ∀ T ∈ s, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ C := by
  constructor
  · intro hs
    rw [(PointwiseConvergenceCLM.withSeminorms (σ := σ) (E := E)
      (F := F)).isVonNBounded_iff_seminorm_bounded] at hs
    have hbd : ∃ C : ℝ, ∀ T : s,
        ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T.1‖ ≤ C := by
      refine banach_steinhaus (g := fun T : s ↦
        (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T.1) fun x ↦ ?_
      obtain ⟨r, _, hr⟩ := hs x
      exact ⟨r, fun T ↦ (hr T.1 T.2).le⟩
    obtain ⟨C, hC⟩ := hbd
    exact ⟨C, fun T hT ↦ hC ⟨T, hT⟩⟩
  · exact isVonNBounded_of_exists_norm_le

/-- On a Banach space `E`, a subset of `E →SLₚₜ[σ] F` is von Neumann bounded in the strong
operator topology if and only if its underlying set of operators is bounded in operator norm. -/
theorem isVonNBounded_iff_isBounded [CompleteSpace E] {s : Set (E →SLₚₜ[σ] F)} :
    IsVonNBounded 𝕜₂ s ↔
      IsBounded ((ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm '' s) := by
  rw [isVonNBounded_iff_exists_norm_le, isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_image]

/-- On a Banach space `E`, the image of `s : Set (E →SL[σ] F)` under the canonical inclusion into
`E →SLₚₜ[σ] F` is von Neumann bounded if and only if `s` is bounded in operator norm. -/
theorem isVonNBounded_image_toPointwiseConvergenceCLM_iff [CompleteSpace E] {s : Set (E →SL[σ] F)} :
    IsVonNBounded 𝕜₂ (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜₂ σ E F '' s) ↔
      IsBounded s := by
  rw [isVonNBounded_iff_isBounded]
  have himg : (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm ''
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜₂ σ E F '' s) = s := by
    ext T
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact hS
    · intro hT
      exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜₂ σ E F T, ⟨T, hT, rfl⟩, rfl⟩
  rw [himg]

end Boundedness

section Metrizability

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- On any operator-norm-bounded subset `s` of `E →SLₚₜ[σ] F`, restriction to a dense subset
`D ⊆ E` is a topological embedding into the product space `D → F`. -/
theorem isEmbedding_restrict_of_dense_of_norm_le {D : Set E} (hD : Dense D)
    {s : Set (E →SLₚₜ[σ] F)}
    (hs : ∃ C : ℝ, ∀ T ∈ s, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ C) :
    Topology.IsEmbedding (fun (T : s) (d : D) ↦ (T : E →SLₚₜ[σ] F) d.1) := by
  obtain ⟨C, hC⟩ := hs
  refine Topology.IsEmbedding.mk ?_ ?_
  · refine Topology.isInducing_iff_nhds.mpr fun T₀ ↦ ?_
    refine le_antisymm ?_ ?_
    · exact ((continuous_pi fun d : D ↦
        (continuous_eval_const d.1).comp continuous_subtype_val).continuousAt).tendsto.le_comap
    · have hnhds : ∀ (l : Filter s),
          Tendsto (fun (T : s) (d : D) ↦ (T : E →SLₚₜ[σ] F) d.1) l
            (𝓝 fun d : D ↦ (T₀ : E →SLₚₜ[σ] F) d.1) →
          Tendsto id l (𝓝 T₀) := by
        intro l hl
        rw [tendsto_pi_nhds] at hl
        rw [tendsto_subtype_rng, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
        intro x
        exact ContinuousLinearMap.tendsto_apply_of_dense hD
          (f := fun T : s ↦ (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T.1)
          (g := (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₀.1)
          (Eventually.of_forall fun T ↦ hC T.1 T.2)
          (fun d hd ↦ hl ⟨d, hd⟩) x
      exact hnhds _ tendsto_comap
  · intro T₁ T₂ hEq
    apply Subtype.ext
    apply (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm.injective
    have hfun : ∀ d ∈ D,
        (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₁.1 d =
          (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₂.1 d := fun d hd ↦
      congr_fun hEq ⟨d, hd⟩
    exact ContinuousLinearMap.ext fun x ↦
      congr_fun (Continuous.ext_on hD
        ((ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₁.1).continuous
        ((ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₂.1).continuous hfun) x

/-- If `E` is separable, every operator-norm-bounded subset of `E →SLₚₜ[σ] F` is metrizable in the
strong operator topology (without requiring completeness of `E`). -/
theorem metrizableSpace_of_norm_le [SeparableSpace E] {s : Set (E →SLₚₜ[σ] F)}
    (hs : ∃ C : ℝ, ∀ T ∈ s, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ C) :
    MetrizableSpace s := by
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense E
  have _ : Countable D := hD_count.to_subtype
  exact (isEmbedding_restrict_of_dense_of_norm_le hD_dense hs).metrizableSpace

/-- If both `E` and `F` are separable, every operator-norm-bounded subset of `E →SLₚₜ[σ] F` is
second-countable in the strong operator topology. -/
theorem secondCountableTopology_of_norm_le [SeparableSpace E] [SeparableSpace F]
    {s : Set (E →SLₚₜ[σ] F)}
    (hs : ∃ C : ℝ, ∀ T ∈ s, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ C) :
    SecondCountableTopology s := by
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense E
  have _ : Countable D := hD_count.to_subtype
  have _ : SecondCountableTopology F := UniformSpace.secondCountable_of_separable F
  exact (isEmbedding_restrict_of_dense_of_norm_le hD_dense hs).secondCountableTopology

/-- On a separable Banach space `E`, every von Neumann bounded subset of `E →SLₚₜ[σ] F` is
metrizable in the strong operator topology. -/
theorem metrizableSpace_of_isVonNBounded [CompleteSpace E] [SeparableSpace E]
    {s : Set (E →SLₚₜ[σ] F)} (hs : IsVonNBounded 𝕜₂ s) :
    MetrizableSpace s :=
  metrizableSpace_of_norm_le (isVonNBounded_iff_exists_norm_le.mp hs)

/-- On a separable Banach space `E` with separable target `F`, every von Neumann bounded subset of
`E →SLₚₜ[σ] F` is second-countable in the strong operator topology. -/
theorem secondCountableTopology_of_isVonNBounded [CompleteSpace E] [SeparableSpace E]
    [SeparableSpace F] {s : Set (E →SLₚₜ[σ] F)} (hs : IsVonNBounded 𝕜₂ s) :
    SecondCountableTopology s :=
  secondCountableTopology_of_norm_le (isVonNBounded_iff_exists_norm_le.mp hs)

/-- For a separable domain `E`, every closed operator-norm ball in `E →SLₚₜ[σ] F` is metrizable in
the strong operator topology. -/
theorem metrizableSpace_closedBall [SeparableSpace E] (r : ℝ) :
    MetrizableSpace
      {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} :=
  metrizableSpace_of_norm_le ⟨r, fun _ hT ↦ hT⟩

/-- For separable `E` and `F`, every closed operator-norm ball in `E →SLₚₜ[σ] F` is
second-countable in the strong operator topology. -/
theorem secondCountableTopology_closedBall [SeparableSpace E] [SeparableSpace F] (r : ℝ) :
    SecondCountableTopology
      {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} :=
  secondCountableTopology_of_norm_le ⟨r, fun _ hT ↦ hT⟩

end Metrizability

section QuasiCompleteness

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- Every closed operator-norm ball `{T | ‖T‖ ≤ r}` is closed in the strong operator topology. -/
theorem isClosed_norm_le (r : ℝ) :
    IsClosed
      {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} := by
  by_cases hr : 0 ≤ r
  · have heq :
        {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} =
          ⋂ x : E, {T : E →SLₚₜ[σ] F | ‖T x‖ ≤ r * ‖x‖} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ContinuousLinearMap.opNorm_le_iff hr
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    exact isClosed_le ((continuous_eval_const x).norm) continuous_const
  · have hempty :
        {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} =
          ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (norm_nonneg _)
    rw [hempty]
    exact isClosed_empty

private lemma exists_limit_of_cauchy_of_norm_le [CompleteSpace F] {l : Filter (E →SLₚₜ[σ] F)}
    (hl : Cauchy l) {r : ℝ}
    (hr : ∀ᶠ T in l, ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r) :
    ∃ T₀ : E →SLₚₜ[σ] F,
      ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T₀‖ ≤ r ∧ l ≤ 𝓝 T₀ := by
  have _ : l.NeBot := hl.1
  have hr_nonneg : 0 ≤ r := by
    obtain ⟨T, hT⟩ := hr.exists
    exact (norm_nonneg _).trans hT
  have heval_cauchy : ∀ x : E, Cauchy (l.map fun T : E →SLₚₜ[σ] F ↦ T x) := fun x ↦
    hl.map ((uniformContinuous_pi.mp
      (PointwiseConvergenceCLM.isUniformEmbedding_coeFn σ E F).uniformContinuous) x)
  have heval_lim : ∀ x : E, ∃ y : F, Tendsto (fun T : E →SLₚₜ[σ] F ↦ T x) l (𝓝 y) := fun x ↦
    CompleteSpace.complete (heval_cauchy x)
  choose f hf using heval_lim
  let L : E →ₛₗ[σ] F :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (hf (x + y)) <| by
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun c x ↦ tendsto_nhds_unique (hf (c • x)) <| by
        simpa only [map_smulₛₗ] using (hf x).const_smul (σ c) }
  have hbound : ∀ x : E, ‖L x‖ ≤ r * ‖x‖ := fun x ↦ by
    refine le_of_tendsto (hf x).norm ?_
    filter_upwards [hr] with T hT
    exact ((ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T).le_of_opNorm_le hT x
  let T₀_clm : E →SL[σ] F := L.mkContinuous r hbound
  let T₀ : E →SLₚₜ[σ] F := ContinuousLinearMap.toUniformConvergenceCLM σ F _ T₀_clm
  refine ⟨T₀, LinearMap.mkContinuous_norm_le L hr_nonneg hbound, ?_⟩
  exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦ hf x

/-- When `F` is a Banach space, every closed operator-norm ball in `E →SLₚₜ[σ] F` is complete in
the strong operator topology. -/
theorem isComplete_norm_le [CompleteSpace F] (r : ℝ) :
    IsComplete
      {T : E →SLₚₜ[σ] F | ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} := by
  intro l hl hle
  obtain ⟨T₀, hT₀_norm, hT₀_lim⟩ :=
    exists_limit_of_cauchy_of_norm_le hl (Filter.le_principal_iff.mp hle)
  exact ⟨T₀, hT₀_norm, hT₀_lim⟩

/-- When `E` and `F` are Banach spaces, `E →SLₚₜ[σ] F` is quasi-complete in the strong operator
topology: every closed and von Neumann bounded subset is complete. -/
theorem quasiCompleteSpace [CompleteSpace E] [CompleteSpace F] :
    QuasiCompleteSpace 𝕜₂ (E →SLₚₜ[σ] F) where
  quasiComplete s hs_bdd hs_closed := by
    obtain ⟨r, hr⟩ := isVonNBounded_iff_exists_norm_le.mp hs_bdd
    intro l hl hle
    have hball : l ≤ 𝓟 {T : E →SLₚₜ[σ] F |
        ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm T‖ ≤ r} :=
      hle.trans (Filter.principal_mono.mpr hr)
    obtain ⟨T₀, -, hT₀_lim⟩ := isComplete_norm_le r l hl hball
    have _ : l.NeBot := hl.1
    have hT₀_mem : T₀ ∈ s := hs_closed.mem_of_tendsto hT₀_lim (Filter.le_principal_iff.mp hle)
    exact ⟨T₀, hT₀_mem, hT₀_lim⟩

/-- Every Cauchy net in `E →SLₚₜ[σ] F` (with Banach spaces `E` and `F`) that admits a von Neumann
bounded tail converges in the strong operator topology to a unique continuous linear map. -/
theorem exists_tendsto_of_cauchySeq_of_isVonNBounded_tail [CompleteSpace E] [CompleteSpace F]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {T : ι → E →SLₚₜ[σ] F} (hT : CauchySeq T)
    (htail : ∃ i₀ : ι, IsVonNBounded 𝕜₂ (T '' Set.Ici i₀)) :
    ∃! T₀ : E →SLₚₜ[σ] F, Tendsto T atTop (𝓝 T₀) := by
  obtain ⟨i₀, hi₀⟩ := htail
  obtain ⟨r, hr⟩ := isVonNBounded_iff_exists_norm_le.mp hi₀
  have hmap_cauchy : Cauchy (Filter.map T atTop) := hT
  have hev : ∀ᶠ S in Filter.map T atTop,
      ‖(ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm S‖ ≤ r := by
    rw [Filter.eventually_map]
    exact Filter.eventually_atTop.mpr ⟨i₀, fun j hj ↦ hr (T j) ⟨j, hj, rfl⟩⟩
  obtain ⟨T₀, -, hT₀_lim⟩ := exists_limit_of_cauchy_of_norm_le hmap_cauchy hev
  exact ⟨T₀, hT₀_lim, fun T₁ hT₁ ↦ tendsto_nhds_unique hT₁ hT₀_lim⟩

end QuasiCompleteness

section NonCompletenessHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An infinite-dimensional inner product space admits a discontinuous linear endomorphism. -/
private lemma exists_not_continuous_linearMap_of_not_finite (hinf : ¬ Module.Finite 𝕜 H) :
    ∃ L : H →ₗ[𝕜] H, ¬ Continuous L := by
  let b := Module.Basis.ofVectorSpace 𝕜 H
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 H) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis b)
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex 𝕜 H :=
    Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex 𝕜 H)
  let x₀ : H := b (e 0)
  have hx₀_ne : x₀ ≠ 0 := b.ne_zero (e 0)
  classical
  let g : Module.Basis.ofVectorSpaceIndex 𝕜 H → H := fun i ↦
    if h : ∃ n : ℕ, e n = i then
      (((h.choose : ℝ) * ‖b i‖ : ℝ) : 𝕜) • x₀
    else 0
  let L : H →ₗ[𝕜] H := b.constr 𝕜 g
  refine ⟨L, fun hcont ↦ ?_⟩
  let T : H →L[𝕜] H := ⟨L, hcont⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (‖T‖ / ‖x₀‖)
  have hbi_ne : b (e n) ≠ 0 := b.ne_zero (e n)
  have hbi_pos : 0 < ‖b (e n)‖ := norm_pos_iff.mpr hbi_ne
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hchoose : (⟨n, rfl⟩ : ∃ m : ℕ, e m = e n).choose = n :=
    e.injective (⟨n, rfl⟩ : ∃ m : ℕ, e m = e n).choose_spec
  have hLval : L (b (e n)) = (((n : ℝ) * ‖b (e n)‖ : ℝ) : 𝕜) • x₀ := by
    change b.constr 𝕜 g (b (e n)) = _
    rw [Module.Basis.constr_basis]
    simp only [g, exists_apply_eq_apply, ↓reduceDIte, hchoose]
  have hnorm_eq : ‖T (b (e n))‖ = (n : ℝ) * ‖b (e n)‖ * ‖x₀‖ := by
    change ‖L (b (e n))‖ = _
    rw [hLval, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hle : (n : ℝ) * ‖b (e n)‖ * ‖x₀‖ ≤ ‖T‖ * ‖b (e n)‖ := by
    rw [← hnorm_eq]
    exact T.le_opNorm (b (e n))
  have hle' : (n : ℝ) * ‖x₀‖ ≤ ‖T‖ := by
    nlinarith
  have hlt : ‖T‖ < (n : ℝ) * ‖x₀‖ := by
    rwa [div_lt_iff₀ hx₀_pos] at hn
  linarith

private noncomputable def finsetProjComp (L : H →ₗ[𝕜] H) (s : Finset H) : H →Lₚₜ[𝕜] H :=
  let K : Submodule 𝕜 H := Submodule.span 𝕜 (s : Set H)
  have _ : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  have _ : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let fK : K →L[𝕜] H := (L.comp K.subtype).toContinuousLinearMap
  ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
    (fK.comp K.orthogonalProjectionOnto)

private lemma finsetProjComp_apply_of_mem (L : H →ₗ[𝕜] H) {s : Finset H} {x : H} (hx : x ∈ s) :
    finsetProjComp L s x = L x := by
  let K : Submodule 𝕜 H := Submodule.span 𝕜 (s : Set H)
  have _ : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  have _ : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hxK : x ∈ K := Submodule.subset_span hx
  change L (K.orthogonalProjectionOnto x : H) = L x
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hxK]

/-- For every infinite-dimensional inner product space `H` (in particular, every
infinite-dimensional Hilbert space), the space `H →Lₚₜ[𝕜] H` of bounded linear operators equipped
with the strong operator topology is not complete. -/
theorem not_completeSpace_hilbert_of_infiniteDimensional
    (hinf : ¬ Module.Finite 𝕜 H) :
    ¬ CompleteSpace (H →Lₚₜ[𝕜] H) := by
  intro hcomp
  obtain ⟨L, hL_not_cont⟩ := exists_not_continuous_linearMap_of_not_finite (𝕜 := 𝕜) (H := H) hinf
  have hnet_ev : ∀ x : H, ∀ᶠ s : Finset H in atTop, finsetProjComp L s x = L x := fun x ↦
    Filter.eventually_atTop.mpr
      ⟨{x}, fun s hs ↦ finsetProjComp_apply_of_mem L (hs (Finset.mem_singleton_self x))⟩
  have hnet_tendsto_eval : ∀ x : H, Tendsto (fun s ↦ finsetProjComp L s x) atTop (𝓝 (L x)) :=
    fun x ↦ tendsto_const_nhds.congr' ((hnet_ev x).mono fun _ h ↦ h.symm)
  have hnet_cauchy : CauchySeq (finsetProjComp L) := by
    have h_emb := PointwiseConvergenceCLM.isUniformEmbedding_coeFn (RingHom.id 𝕜) H H
    refine ⟨inferInstance, ?_⟩
    rw [Filter.prod_map_map_eq, ← h_emb.comap_uniformity]
    change Tendsto (fun p : Finset H × Finset H ↦ (finsetProjComp L p.1, finsetProjComp L p.2))
      (atTop ×ˢ atTop) (Filter.comap _ (𝓤 (H → H)))
    rw [Filter.tendsto_comap_iff]
    change Tendsto (fun p : Finset H × Finset H ↦
      ((finsetProjComp L p.1 : H → H), (finsetProjComp L p.2 : H → H)))
      (atTop ×ˢ atTop) (𝓤 (H → H))
    rw [Pi.uniformity, Filter.tendsto_iInf]
    intro x
    rw [Filter.tendsto_comap_iff, Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    have hev := (hnet_ev x).prod_mk (hnet_ev x)
    filter_upwards [hev] with p hp
    simp only [Function.comp_apply, hp.1, hp.2, dist_self, hε]
  obtain ⟨T₀, hT₀⟩ := cauchySeq_tendsto_of_complete hnet_cauchy
  have hT₀_eval := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hT₀
  have hL_eq : ∀ x : H, L x = T₀ x := fun x ↦
    tendsto_nhds_unique (hnet_tendsto_eval x) (hT₀_eval x)
  have hcont : Continuous L := by
    have hfun : (L : H → H) = ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) H _).symm
        T₀ : H → H) := funext hL_eq
    rw [hfun]
    exact ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) H _).symm T₀).continuous
  exact hL_not_cont hcont

end NonCompletenessHilbert

end PointwiseConvergenceCLM

namespace Unitary

section HilbertUnitary

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every unitary operator on a Hilbert space has operator norm at most `1`. -/
theorem opNorm_le_one {u : H →L[𝕜] H} (hu : u ∈ unitary (H →L[𝕜] H)) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound u zero_le_one fun x ↦ ?_
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary hu x]

/-- Equipping `unitary (H →L[𝕜] H)` with the strong operator topology induced from `H →Lₚₜ[𝕜] H`
makes it a topological group. -/
theorem isTopologicalGroup_sot :
    @IsTopologicalGroup (unitary (H →L[𝕜] H))
      (TopologicalSpace.induced
        (fun u : unitary (H →L[𝕜] H) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
        inferInstance) _ := by
  let ι : unitary (H →L[𝕜] H) → H →Lₚₜ[𝕜] H := fun u ↦
    ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H)
  let _ : TopologicalSpace (unitary (H →L[𝕜] H)) := TopologicalSpace.induced ι inferInstance
  have hι_ind : Topology.IsInducing ι := ⟨rfl⟩
  have hι_cont : Continuous ι := hι_ind.continuous
  refine
    { continuous_mul := ?_
      continuous_inv := ?_ }
  · rw [hι_ind.continuous_iff]
    have hcomp := ContinuousLinearMap.continuousOn_pointwise_comp_of_norm_le
      (𝕜 := 𝕜) (E := H) (F := H) (G := H) (X := unitary (H →L[𝕜] H) × unitary (H →L[𝕜] H))
      (S := fun p ↦ (p.1 : H →L[𝕜] H)) (T := fun p ↦ (p.2 : H →L[𝕜] H))
      (s := Set.univ) (C := 1)
      (hι_cont.comp continuous_fst).continuousOn
      (hι_cont.comp continuous_snd).continuousOn
      (fun p _ ↦ opNorm_le_one p.1.2)
    have hcomp' : Continuous (fun p : unitary (H →L[𝕜] H) × unitary (H →L[𝕜] H) ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          ((p.1 : H →L[𝕜] H).comp (p.2 : H →L[𝕜] H))) := by
      simpa only [continuousOn_univ] using hcomp
    exact hcomp'
  · rw [hι_ind.continuous_iff]
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro x
    let y₀ : H := ((u₀⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) x
    have hbase : Tendsto (fun u : unitary (H →L[𝕜] H) ↦ (u : H →L[𝕜] H) y₀) (𝓝 u₀)
        (𝓝 ((u₀ : H →L[𝕜] H) y₀)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hι_cont.continuousAt.tendsto) y₀
    rw [Metric.tendsto_nhds] at hbase ⊢
    intro ε hε
    filter_upwards [hbase ε hε] with u hu
    rw [dist_eq_norm] at hu ⊢
    have hnorm_eq :
        ‖((u⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) x - y₀‖ =
        ‖(u₀ : H →L[𝕜] H) y₀ - (u : H →L[𝕜] H) y₀‖ := by
      have hunit := ContinuousLinearMap.norm_map_of_mem_unitary u.2
        (((u⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) x - y₀)
      rw [← hunit, map_sub]
      have h1 : (u : H →L[𝕜] H) (((u⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) x) = x := by
        change ((u : H →L[𝕜] H) * ((star u : unitary (H →L[𝕜] H)) : H →L[𝕜] H)) x = x
        rw [Unitary.coe_mul_star_self]
        rfl
      have h2 : (u₀ : H →L[𝕜] H) y₀ = x := by
        change ((u₀ : H →L[𝕜] H) * ((star u₀ : unitary (H →L[𝕜] H)) : H →L[𝕜] H)) x = x
        rw [Unitary.coe_mul_star_self]
        rfl
      rw [h1, h2]
    change ‖((u⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) x - y₀‖ < ε
    rw [hnorm_eq, norm_sub_rev]
    exact hu

private lemma isEmbedding_toClosedBall_sot :
    @Topology.IsEmbedding (unitary (H →L[𝕜] H))
      {T : H →Lₚₜ[𝕜] H |
        ‖(ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) H _).symm T‖ ≤ 1}
      (TopologicalSpace.induced
        (fun u : unitary (H →L[𝕜] H) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
        inferInstance)
      inferInstance
      (fun u ↦ ⟨ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
        (u : H →L[𝕜] H), opNorm_le_one u.2⟩) := by
  let _ : TopologicalSpace (unitary (H →L[𝕜] H)) := TopologicalSpace.induced
    (fun u : unitary (H →L[𝕜] H) ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
    inferInstance
  let B : Set (H →Lₚₜ[𝕜] H) :=
    {T : H →Lₚₜ[𝕜] H |
      ‖(ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) H _).symm T‖ ≤ 1}
  refine Topology.IsEmbedding.mk ⟨?_⟩ fun u₁ u₂ hEq ↦ ?_
  · change TopologicalSpace.induced
      (fun u : unitary (H →L[𝕜] H) ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H)) _ =
      TopologicalSpace.induced _ (TopologicalSpace.induced (Subtype.val : B → _) _)
    rw [induced_compose]
    rfl
  · apply Subtype.ext
    exact ContinuousLinearMap.toPointwiseConvergenceCLM_injective
      (congrArg (Subtype.val : B → _) hEq)

/-- On a separable Hilbert space `H`, the unitary group `unitary (H →L[𝕜] H)` equipped with the
induced strong operator topology is metrizable. -/
theorem metrizableSpace_sot [SeparableSpace H] :
    @MetrizableSpace (unitary (H →L[𝕜] H))
      (TopologicalSpace.induced
        (fun u : unitary (H →L[𝕜] H) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
        inferInstance) := by
  let _ : TopologicalSpace (unitary (H →L[𝕜] H)) := TopologicalSpace.induced
    (fun u : unitary (H →L[𝕜] H) ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
    inferInstance
  have _ := PointwiseConvergenceCLM.metrizableSpace_closedBall (σ := RingHom.id 𝕜) (E := H)
    (F := H) 1
  exact (isEmbedding_toClosedBall_sot (𝕜 := 𝕜) (H := H)).metrizableSpace

/-- On a separable Hilbert space `H`, the unitary group `unitary (H →L[𝕜] H)` equipped with the
induced strong operator topology is second-countable. -/
theorem secondCountableTopology_sot [SeparableSpace H] :
    @SecondCountableTopology (unitary (H →L[𝕜] H))
      (TopologicalSpace.induced
        (fun u : unitary (H →L[𝕜] H) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
        inferInstance) := by
  let _ : TopologicalSpace (unitary (H →L[𝕜] H)) := TopologicalSpace.induced
    (fun u : unitary (H →L[𝕜] H) ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (u : H →L[𝕜] H))
    inferInstance
  have _ := PointwiseConvergenceCLM.secondCountableTopology_closedBall (σ := RingHom.id 𝕜) (E := H)
    (F := H) 1
  exact (isEmbedding_toClosedBall_sot (𝕜 := 𝕜) (H := H)).secondCountableTopology

end HilbertUnitary

end Unitary

namespace PointwiseConvergenceCLM

section UnitaryImage

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The image of the unitary operators on a Hilbert space `H` in `H →Lₚₜ[𝕜] H` is von Neumann
bounded in the strong operator topology. -/
theorem isVonNBounded_image_unitary :
    IsVonNBounded 𝕜
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
        (unitary (H →L[𝕜] H) : Set (H →L[𝕜] H))) := by
  rw [isVonNBounded_iff_exists_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact Unitary.opNorm_le_one hu

/-- For a separable Hilbert space `H`, the image of the unitary operators in `H →Lₚₜ[𝕜] H` is
metrizable in the strong operator topology. -/
theorem metrizableSpace_image_unitary [SeparableSpace H] :
    MetrizableSpace
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
        (unitary (H →L[𝕜] H) : Set (H →L[𝕜] H))) :=
  metrizableSpace_of_isVonNBounded (isVonNBounded_image_unitary (𝕜 := 𝕜) (H := H))

/-- For a separable Hilbert space `H`, the image of the unitary operators in `H →Lₚₜ[𝕜] H` is
second-countable in the strong operator topology. -/
theorem secondCountableTopology_image_unitary [SeparableSpace H] :
    SecondCountableTopology
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
        (unitary (H →L[𝕜] H) : Set (H →L[𝕜] H))) :=
  secondCountableTopology_of_isVonNBounded (isVonNBounded_image_unitary (𝕜 := 𝕜) (H := H))

end UnitaryImage

end PointwiseConvergenceCLM

namespace MeasureTheory.Lp

section GeneralL2

variable {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)

/-- For any measure space $(\alpha, \mu)$, the space of bounded linear operators on
$L^2(\alpha, \mu; \mathbb{C})$ equipped with the strong operator topology is quasi-complete. -/
theorem quasiCompleteSpace_sot :
    QuasiCompleteSpace ℂ (MeasureTheory.Lp ℂ 2 μ →Lₚₜ[ℂ] MeasureTheory.Lp ℂ 2 μ) :=
  PointwiseConvergenceCLM.quasiCompleteSpace

/-- For any measure space $(\alpha, \mu)$, the unitary group of $L^2(\alpha, \mu; \mathbb{C})$
equipped with the induced strong operator topology is a topological group. -/
theorem isTopologicalGroup_unitary_sot :
    @IsTopologicalGroup (unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
      (TopologicalSpace.induced
        (fun u : unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (MeasureTheory.Lp ℂ 2 μ) (MeasureTheory.Lp ℂ 2 μ)
            (u : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
        inferInstance) _ :=
  Unitary.isTopologicalGroup_sot

end GeneralL2

section HaarL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [_root_.SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]

/-- For a Haar measure $\mu$ on a second-countable locally compact topological group $G$,
the Hilbert space $L^2(G, \mu; \mathbb{C})$ is separable. -/
theorem separableSpace_haar : SeparableSpace (MeasureTheory.Lp ℂ 2 μ) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have _ : _root_.SecondCountableTopology (MeasureTheory.Lp ℂ 2 μ) := inferInstance
  infer_instance

/-- Every von Neumann bounded subset of bounded linear operators on $L^2(G, \mu; \mathbb{C})$ is
metrizable in the strong operator topology when $\mu$ is a Haar measure on a second-countable
locally compact topological group $G$. -/
theorem metrizableSpace_sot_of_isVonNBounded
    {s : Set (MeasureTheory.Lp ℂ 2 μ →Lₚₜ[ℂ] MeasureTheory.Lp ℂ 2 μ)}
    (hs : IsVonNBounded ℂ s) :
    MetrizableSpace s := by
  have _ : SeparableSpace (MeasureTheory.Lp ℂ 2 μ) := separableSpace_haar μ
  exact PointwiseConvergenceCLM.metrizableSpace_of_isVonNBounded hs

/-- Every von Neumann bounded subset of bounded linear operators on $L^2(G, \mu; \mathbb{C})$ is
second-countable in the strong operator topology when $\mu$ is a Haar measure on a second-countable
locally compact topological group $G$. -/
theorem secondCountableTopology_sot_of_isVonNBounded
    {s : Set (MeasureTheory.Lp ℂ 2 μ →Lₚₜ[ℂ] MeasureTheory.Lp ℂ 2 μ)}
    (hs : IsVonNBounded ℂ s) :
    _root_.SecondCountableTopology s := by
  have _ : SeparableSpace (MeasureTheory.Lp ℂ 2 μ) := separableSpace_haar μ
  exact PointwiseConvergenceCLM.secondCountableTopology_of_isVonNBounded hs

/-- For a Haar measure $\mu$ on a second-countable locally compact topological group $G$, the
unitary group of $L^2(G, \mu; \mathbb{C})$ equipped with the induced strong operator topology is
metrizable. -/
theorem metrizableSpace_unitary_sot :
    @MetrizableSpace
      (unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
      (TopologicalSpace.induced
        (fun u : unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (MeasureTheory.Lp ℂ 2 μ) (MeasureTheory.Lp ℂ 2 μ)
            (u : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
        inferInstance) := by
  have _ : SeparableSpace (MeasureTheory.Lp ℂ 2 μ) := separableSpace_haar μ
  exact Unitary.metrizableSpace_sot

/-- For a Haar measure $\mu$ on a second-countable locally compact topological group $G$, the
unitary group of $L^2(G, \mu; \mathbb{C})$ equipped with the induced strong operator topology is
second-countable. -/
theorem secondCountableTopology_unitary_sot :
    @_root_.SecondCountableTopology
      (unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
      (TopologicalSpace.induced
        (fun u : unitary (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (MeasureTheory.Lp ℂ 2 μ) (MeasureTheory.Lp ℂ 2 μ)
            (u : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
        inferInstance) := by
  have _ : SeparableSpace (MeasureTheory.Lp ℂ 2 μ) := separableSpace_haar μ
  exact Unitary.secondCountableTopology_sot

end HaarL2

end MeasureTheory.Lp

namespace PointwiseConvergenceCLM

section Witness

/-- Concrete intended-domain witness on $H = \ell^2(\mathbb{N}, \mathbb{C})$: $H$ is a nontrivial,
separable, infinite-dimensional complex Hilbert space whose strong operator topology on
$\mathcal{B}(H)$ is Hausdorff, locally convex, quasi-complete, and not complete, while its closed
unit ball is nontrivial, closed, complete, metrizable, and second-countable in the strong operator
topology. -/
theorem witness_lp_two_complex :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let B : Set (H →Lₚₜ[ℂ] H) :=
      {T : H →Lₚₜ[ℂ] H |
        ‖(ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) H _).symm T‖ ≤ 1}
    Nontrivial H ∧ SeparableSpace H ∧ ¬ Module.Finite ℂ H ∧
      T2Space (H →Lₚₜ[ℂ] H) ∧ LocallyConvexSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) ∧ ¬ CompleteSpace (H →Lₚₜ[ℂ] H) ∧
      Nontrivial B ∧ IsClosed B ∧ IsComplete B ∧
      MetrizableSpace B ∧ SecondCountableTopology B := by
  intro H B
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hsep : SeparableSpace H := lp.separableSpace (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)
  have hnotfin : ¬ Module.Finite ℂ H := by
    intro hfin
    have hli := lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2)
    have _ : Finite ℕ := hli.finite
    exact not_finite ℕ
  have hnt_H : Nontrivial H := by
    refine ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ ?_⟩⟩
    have h0 := congr_fun (congr_arg Subtype.val h) 0
    simp at h0
  have hnt_B : Nontrivial B := by
    let zeroT : H →Lₚₜ[ℂ] H := 0
    let idT : H →Lₚₜ[ℂ] H :=
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (ContinuousLinearMap.id ℂ H)
    have hzero_mem : zeroT ∈ B := by
      change ‖(0 : H →L[ℂ] H)‖ ≤ 1
      simp
    have hid_mem : idT ∈ B := by
      change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    refine ⟨⟨⟨idT, hid_mem⟩, ⟨zeroT, hzero_mem⟩, fun h ↦ ?_⟩⟩
    have heq : idT = zeroT := congr_arg Subtype.val h
    have hval := congr_arg (fun T : H →Lₚₜ[ℂ] H ↦ T (lp.single 2 0 (1 : ℂ))) heq
    have h0 := congr_fun (congr_arg Subtype.val hval) 0
    change ((lp.single 2 0 (1 : ℂ) : H) : ℕ → ℂ) 0 = 0 at h0
    simp at h0
  exact ⟨hnt_H, hsep, hnotfin, inferInstance, locallyConvexSpace_rclike, quasiCompleteSpace,
    not_completeSpace_hilbert_of_infiniteDimensional hnotfin, hnt_B, isClosed_norm_le 1,
    isComplete_norm_le 1, metrizableSpace_closedBall 1, secondCountableTopology_closedBall 1⟩

end Witness

end PointwiseConvergenceCLM
