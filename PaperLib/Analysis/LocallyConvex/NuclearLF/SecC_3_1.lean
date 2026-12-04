/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_1.NuclearIso
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_1.NuclearOperators
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_1.StrongTopology

/-!
# Locally Convex Tensor Products, Banach Discs, and Nuclear Operators

This module assembles the locally convex foundations for strong operator topologies, completed
projective tensor maps into spaces of continuous linear operators, the nuclear dual topological
isomorphism, Minkowski local Banach spaces and Banach discs, and nuclear operators between
Hausdorff locally convex spaces over `[RCLike 𝕜]` (in particular over `ℂ`).

## Main declarations

### Strong operator topology and projective tensor maps (`SecC_3_1.StrongTopology`)

- `ContinuousLinearMap.strongSeminorm`, `ContinuousLinearMap.withSeminorms_strongSeminorm`:
  strong operator seminorms generating the topology of bounded convergence on `E →L[𝕜] F`.
- `StrongDual.strongDualSeminorm`, `StrongDual.withSeminorms_strongDualSeminorm`,
  `StrongDual.strongDualSeminorm_closedBall_eq_norm`: strong dual seminorms and coincidence with
  the dual operator norm `‖φ‖ = sup_{‖x‖ ≤ 1} ‖φ x‖` for normed spaces.
- `ContinuousLinearMap.completeSpace_of_barrelled_complete_strongDual`: completeness of `L_β(E, F)`
  when `E` is barrelled with complete strong dual and `F` is complete Hausdorff polynormable.
- `LocallyConvex.projectiveTensorToCLM`, `LocallyConvex.completedProjectiveTensorToCLM`,
  `LocallyConvex.completedProjectiveTensorToCLM_unique`,
  `LocallyConvex.strongSeminorm_projectiveTensorToCLM_eq_injectiveTensor`:
  the canonical continuous linear map `E'_β ⊗_π F → L_β(E, F)`, its unique continuous linear
  extension `E'_β ⊗̂_π F → L_β(E, F)`, and the exact injective cross-seminorm identity.
- `LocallyConvex.range_completedProjectiveTensorToCLM_eq_nuclearOperators`:
  identification of the Banach range of `completedProjectiveTensorToCLM` with nuclear operators
  between Banach spaces.

### Nuclear dual tensor isomorphism (`SecC_3_1.NuclearIso`)

- `LocallyConvex.isUniformEmbedding_projectiveTensorToCLM`,
  `LocallyConvex.isUniformEmbedding_completedProjectiveTensorToCLM`,
  `LocallyConvex.isClosed_range_completedProjectiveTensorToCLM`:
  injective uniform embedding and closed range when `StrongDual 𝕜 E` is nuclear.
- `IsNuclearSpace.isTotallyBounded_of_isVonNBounded_of_strongDual`,
  `IsNuclearSpace.isCompact_closure_of_isVonNBounded_of_strongDual`,
  `IsNuclearSpace.exists_eval_eq_of_strongDual`:
  Montel property and semi-reflexivity for complete spaces with nuclear strong dual.
- `LocallyConvex.denseRange_projectiveTensorToCLM_of_nuclear_strongDual`,
  `LocallyConvex.surjective_completedProjectiveTensorToCLM`,
  `LocallyConvex.completedProjectiveTensorEquivCLM`:
  the topological linear isomorphism `E'_β ⊗̂_π F ≃L[𝕜] L_β(E, F)` under completeness,
  barrelledness, and nuclearity/completeness of `StrongDual 𝕜 E`.

### Minkowski local Banach spaces, Banach discs, and nuclear operators (`SecC_3_1.NuclearOperators`)

- `Seminorm.toLocalCompletionCLM`, `LocallyConvex.span_eq_top_of_absorbent`,
  `LocallyConvex.continuous_gaugeSeminorm`: Minkowski seminorms and local Banach completions `Ê_U`.
- `LocallyConvex.IsBoundedDisk`, `LocallyConvex.DiskSpan`, `LocallyConvex.IsBanachDisk`,
  `LocallyConvex.span_eq_iUnion_nat_smul`, `LocallyConvex.diskSpanEquivReal`,
  `LocallyConvex.isBanachDisk_iff_real`, `LocallyConvex.diskSpanInclusion`,
  `LocallyConvex.isBanachDisk_closedBall`: `𝕜`-Banach discs and Minkowski-gauge Banach spaces `F_B`.
- `LocallyConvex.inducedBanachMap`, `LocallyConvex.inducedBanachMap_factorization`,
  `LocallyConvex.IsNuclearOperator`, `LocallyConvex.isNuclearOperator_iff_mem_nuclearOperators`,
  `LocallyConvex.isNuclearOperator_iff_mem_range_completedProjectiveTensorToCLM`:
  general nuclear operators between locally convex spaces and coincidence with Banach nuclearity.
- `LocallyConvex.exists_hasSum_of_nuclear_series`,
  `LocallyConvex.isNuclearOperator_iff_exists_series`,
  `LocallyConvex.exists_series_tendsto_zero_of_isNuclearOperator`,
  `LocallyConvex.isNuclearOperator_iff_exists_series_tendsto_zero`,
  `LocallyConvex.mem_closure_finiteRank_of_isNuclearOperator`:
  strong convergence of nuclear series, equicontinuous/Banach-disc series characterization with
  vanishing refinements, and finite-rank approximation in `L_β(E, F)`.
- `LocallyConvex.isCompactOperator_of_isNuclearOperator`,
  `LocallyConvex.exists_nhds_isCompact_closure_image_of_isNuclearOperator`,
  `LocallyConvex.isNuclearOperator_id_euclideanSpace_complex_fin_two`,
  `LocallyConvex.not_isNuclearOperator_id_lp_two_complex`:
  compactness of nuclear operators and positive/negative separation witnesses.

### Banach nuclear specialization

- `LocallyConvex.isNuclearSpace_strongDual_of_normed`:
  automatic nuclearity of the strong dual of a nuclear normed space over `[RCLike 𝕜]`.
- `LocallyConvex.completedProjectiveTensorEquivCLMOfBanachNuclear`,
  `LocallyConvex.completedProjectiveTensorEquivCLMOfBanachNuclear_toContinuousLinearMap`,
  `LocallyConvex.isNuclearOperator_of_banach_nuclear`:
  Banach nuclear specialization of `E'_β ⊗̂_π F ≃L[𝕜] L_β(E, F)` and automatic nuclearity of
  continuous linear operators out of a nuclear Banach space into a Banach space.
-/

namespace LocallyConvex

section BanachNuclearSpecialization

/-- Every nuclear normed space over `[RCLike 𝕜]` is finite-dimensional, so its strong dual is
automatically nuclear. -/
public theorem isNuclearSpace_strongDual_of_normed {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := by
  have : FiniteDimensional 𝕜 E := IsNuclearSpace.finiteDimensional_of_normed (𝕜 := 𝕜) (E := E)
  exact IsNuclearSpace.of_finiteDimensional

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [IsNuclearSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

variable (𝕜 E F) in
/-- **Banach nuclear specialization of the nuclear dual tensor isomorphism**: when `E` and `F` are
Banach spaces over `[RCLike 𝕜]` and `E` is nuclear, the canonical map
`completedProjectiveTensorToCLM 𝕜 E F` is a topological linear isomorphism
`CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`. -/
@[expose] public noncomputable def completedProjectiveTensorEquivCLMOfBanachNuclear :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F) := by
  have : IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := isNuclearSpace_strongDual_of_normed
  exact completedProjectiveTensorEquivCLM 𝕜 E F

/-- The Banach nuclear specialization agrees with `completedProjectiveTensorToCLM 𝕜 E F`. -/
@[simp, grind =]
public theorem completedProjectiveTensorEquivCLMOfBanachNuclear_toContinuousLinearMap :
    (completedProjectiveTensorEquivCLMOfBanachNuclear 𝕜 E F).toContinuousLinearMap =
      completedProjectiveTensorToCLM 𝕜 E F := by
  ext u
  rfl

/-- Every continuous linear operator out of a nuclear Banach space into a Banach space is
nuclear. -/
public theorem isNuclearOperator_of_banach_nuclear [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (T : E →L[𝕜] F) :
    IsNuclearOperator T := by
  rw [isNuclearOperator_iff_mem_range_completedProjectiveTensorToCLM]
  refine ⟨(completedProjectiveTensorEquivCLMOfBanachNuclear 𝕜 E F).symm T, ?_⟩
  change completedProjectiveTensorToCLM 𝕜 E F
    ((completedProjectiveTensorEquivCLMOfBanachNuclear 𝕜 E F).symm T) = T
  rw [← completedProjectiveTensorEquivCLMOfBanachNuclear_toContinuousLinearMap]
  exact (completedProjectiveTensorEquivCLMOfBanachNuclear 𝕜 E F).apply_symm_apply T

end BanachNuclearSpecialization

end LocallyConvex
