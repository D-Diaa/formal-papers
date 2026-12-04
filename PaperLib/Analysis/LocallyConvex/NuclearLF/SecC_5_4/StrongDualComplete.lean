module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Completeness and Quasi-Completeness of Strong Duals

This module establishes completeness and quasi-completeness of strong dual spaces
`StrongDual 𝕜 X` for bornological, first-countable, Fréchet, and barrelled topological vector
spaces and their quotients, together with concrete Schwartz, tempered-distribution, and sequence
space witnesses for the Hausdorff quasi-complete complex locally convex ambient stack.

## Main declarations

- `LocallyConvex.strongDual_completeSpace_of_bornologicalSpace`,
  `LocallyConvex.strongDual_quasiCompleteSpace_of_bornologicalSpace`: the strong dual of any
  bornological space over `𝕜` (`[RCLike 𝕜]`) is complete and hence quasi-complete.
- `LocallyConvex.bornologicalSpace_quotient`,
  `LocallyConvex.strongDual_quotient_completeSpace_of_bornologicalSpace`,
  `LocallyConvex.strongDual_quotient_quasiCompleteSpace_of_bornologicalSpace`,
  `LocallyConvex.strongDual_quotient_completeSpace_of_firstCountable`,
  `LocallyConvex.strongDual_quotient_quasiCompleteSpace_of_firstCountable`,
  `LocallyConvex.strongDual_completeSpace_of_isFrechetSpace`,
  `LocallyConvex.strongDual_quotient_completeSpace_of_isFrechetSpace`: permanence under quotients
  and specializations to first-countable and Fréchet spaces.
- `LocallyConvex.strongDual_quasiCompleteSpace_of_barrelledSpace`,
  `LocallyConvex.barrelledSpace_quotient`,
  `LocallyConvex.strongDual_quotient_quasiCompleteSpace_of_barrelledSpace`: the strong dual of any
  barrelled locally convex space (and of any quotient thereof) is quasi-complete.
- `LocallyConvex.bornologicalSpace_schwartzMap`,
  `LocallyConvex.strongDual_schwartzMap_completeSpace`,
  `LocallyConvex.strongDual_schwartzMap_quasiCompleteSpace`,
  `LocallyConvex.strongDual_schwartzMap_quotient_completeSpace`,
  `LocallyConvex.strongDual_schwartzMap_quotient_quasiCompleteSpace`: completeness and
  quasi-completeness of tempered distributions `StrongDual ℂ (SchwartzMap E ℂ)` and strong duals
  of arbitrary quotients of `SchwartzMap E ℂ`.
- `LocallyConvex.schwartzDiracZero`, `LocallyConvex.schwartzDiracZero_apply`,
  `LocallyConvex.schwartzDiracZero_ne_zero`: the Dirac delta tempered distribution at `0 : ℝ`.
- `LocallyConvex.strongDual_schwartzMap_real_ambientStack`,
  `LocallyConvex.strongDual_schwartzMap_quotient_ambientStack`,
  `LocallyConvex.seqSpace_complex_ambientStack`,
  `LocallyConvex.strongDual_seqSpace_complex_ambientStack`: verification of the full Hausdorff
  quasi-complete locally convex ambient stack on tempered distributions, quotient duals, and the
  non-normable Fréchet space `ℕ → ℂ`.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped UniformConvergence

namespace LocallyConvex

section InternalHelpers

/-- A linear functional bounded by `1` on a `0`-neighborhood is continuous. -/
private lemma continuous_linearMap_of_norm_le_one_on_nhds {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (L : X →ₗ[𝕜] 𝕜) {U : Set X} (hU : U ∈ 𝓝 (0 : X))
    (hL : ∀ x ∈ U, ‖L x‖ ≤ 1) : Continuous L := by
  refine continuous_of_continuousAt_zero L ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
  filter_upwards [(set_smul_mem_nhds_zero_iff hc_ne).mpr hU] with x hx
  rcases hx with ⟨u, hu, rfl⟩
  rw [dist_zero_right, map_smul, norm_smul]
  exact (mul_le_of_le_one_right hc0.le (hL u hu)).trans_lt hcε

/-- Any Cauchy filter on `StrongDual 𝕜 X` converges in the uniform-on-bounded-sets function space
to a `𝕜`-linear functional `L : X →ₗ[𝕜] 𝕜`. -/
private lemma exists_linearMap_tendsto_toUniformOnFun {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {ℱ : Filter (StrongDual 𝕜 X)} (hℱ : Cauchy ℱ) :
    ∃ L : X →ₗ[𝕜] 𝕜,
      Tendsto (fun φ : StrongDual 𝕜 X ↦ UniformOnFun.ofFun {s | IsVonNBounded 𝕜 s} φ) ℱ
        (𝓝 (UniformOnFun.ofFun {s | IsVonNBounded 𝕜 s} L)) := by
  have _ : ℱ.NeBot := hℱ.1
  let 𝔖 : Set (Set X) := {s | IsVonNBounded 𝕜 s}
  let e : StrongDual 𝕜 X → (X →ᵤ[𝔖] 𝕜) := fun φ ↦ UniformOnFun.ofFun 𝔖 φ
  have he : IsUniformEmbedding e := ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
  obtain ⟨f, hf⟩ := CompleteSpace.complete (hℱ.map he.uniformContinuous)
  have hf' : Tendsto e ℱ (𝓝 f) := hf
  have hpt : Tendsto (fun φ : StrongDual 𝕜 X ↦ (φ : X → 𝕜)) ℱ (𝓝 (UniformOnFun.toFun 𝔖 f)) :=
    (UniformOnFun.uniformContinuous_toFun
      (sUnion_isVonNBounded_eq_univ (𝕜 := 𝕜) (E := X))).continuous.tendsto f |>.comp hf'
  let L : X →ₗ[𝕜] 𝕜 := linearMapOfTendsto (UniformOnFun.toFun 𝔖 f)
    (fun φ : StrongDual 𝕜 X ↦ φ.toLinearMap) hpt
  exact ⟨L, hf'⟩

/-- A quotient of a real locally convex topological vector space by a `𝕜`-submodule is locally
convex over `ℝ`. -/
private lemma locallyConvexSpace_quotient {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyConvexSpace ℝ X]
    (M : Submodule 𝕜 X) : LocallyConvexSpace ℝ (X ⧸ M) := by
  let qR : X →ₗ[ℝ] X ⧸ M := M.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (X ⧸ M) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using M.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ X).mem_iff.mp
    (M.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

end InternalHelpers

section BornologicalDualCompleteness

/-- The strong dual of a bornological topological vector space over `𝕜` (`[RCLike 𝕜]`) is
complete. -/
theorem strongDual_completeSpace_of_bornologicalSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BornologicalSpace 𝕜 X] : CompleteSpace (StrongDual 𝕜 X) := by
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  let 𝔖 : Set (Set X) := {s | IsVonNBounded 𝕜 s}
  let e : StrongDual 𝕜 X → (X →ᵤ[𝔖] 𝕜) := fun φ ↦ UniformOnFun.ofFun 𝔖 φ
  have he : IsUniformEmbedding e := ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
  obtain ⟨L, hL⟩ := exists_linearMap_tendsto_toUniformOnFun hℱ
  have hL_cont : Continuous L := by
    refine BornologicalSpace.continuous_of_isVonNBounded_image L fun B hB ↦ ?_
    have hmem : {φ : StrongDual 𝕜 X | ∀ x ∈ B, dist (L x) (φ x) < 1} ∈ ℱ :=
      hL (UniformOnFun.gen_mem_nhds 𝕜 𝔖 (UniformOnFun.ofFun 𝔖 L) hB
        (Metric.dist_mem_uniformity one_pos))
    obtain ⟨φ₀, hφ₀⟩ := hne.nonempty_of_mem hmem
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      ((NormedSpace.isVonNBounded_iff 𝕜).mp (hB.image φ₀))
    rw [NormedSpace.isVonNBounded_iff 𝕜, isBounded_iff_forall_norm_le]
    refine ⟨C + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖L x - φ₀ x‖ < 1 := by
      simpa [dist_eq_norm] using hφ₀ x hx
    have h2 : ‖φ₀ x‖ ≤ C := hC (φ₀ x) (mem_image_of_mem φ₀ hx)
    calc ‖L x‖ = ‖(L x - φ₀ x) + φ₀ x‖ := by abel_nf
      _ ≤ ‖L x - φ₀ x‖ + ‖φ₀ x‖ := norm_add_le _ _
      _ ≤ C + 1 := by linarith
  exact ⟨⟨L, hL_cont⟩, he.isInducing.tendsto_nhds_iff.mpr hL⟩

/-- The strong dual of a bornological topological vector space over `𝕜` (`[RCLike 𝕜]`) is
quasi-complete. -/
theorem strongDual_quasiCompleteSpace_of_bornologicalSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BornologicalSpace 𝕜 X] : QuasiCompleteSpace 𝕜 (StrongDual 𝕜 X) :=
  let _ : CompleteSpace (StrongDual 𝕜 X) := strongDual_completeSpace_of_bornologicalSpace
  inferInstance

/-- Any quotient of a bornological topological vector space by a submodule is bornological. -/
theorem bornologicalSpace_quotient {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [BornologicalSpace 𝕜 X] (M : Submodule 𝕜 X) :
    BornologicalSpace 𝕜 (X ⧸ M) :=
  BornologicalSpace.of_isOpenMap_surjective M.mkQ M.continuous_mkQ M.isOpenMap_mkQ M.mkQ_surjective

/-- The strong dual of any quotient of a bornological topological vector space is complete. -/
theorem strongDual_quotient_completeSpace_of_bornologicalSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BornologicalSpace 𝕜 X] (M : Submodule 𝕜 X) :
    CompleteSpace (StrongDual 𝕜 (X ⧸ M)) :=
  have _ : BornologicalSpace 𝕜 (X ⧸ M) := bornologicalSpace_quotient M
  strongDual_completeSpace_of_bornologicalSpace

/-- The strong dual of any quotient of a bornological topological vector space is
quasi-complete. -/
theorem strongDual_quotient_quasiCompleteSpace_of_bornologicalSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BornologicalSpace 𝕜 X] (M : Submodule 𝕜 X) :
    QuasiCompleteSpace 𝕜 (StrongDual 𝕜 (X ⧸ M)) :=
  have _ : BornologicalSpace 𝕜 (X ⧸ M) := bornologicalSpace_quotient M
  strongDual_quasiCompleteSpace_of_bornologicalSpace

/-- The strong dual of any quotient of a first-countable topological vector space is complete. -/
theorem strongDual_quotient_completeSpace_of_firstCountable {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [FirstCountableTopology X] (M : Submodule 𝕜 X) :
    CompleteSpace (StrongDual 𝕜 (X ⧸ M)) :=
  strongDual_quotient_completeSpace_of_bornologicalSpace M

/-- The strong dual of any quotient of a first-countable topological vector space is
quasi-complete. -/
theorem strongDual_quotient_quasiCompleteSpace_of_firstCountable {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [FirstCountableTopology X] (M : Submodule 𝕜 X) :
    QuasiCompleteSpace 𝕜 (StrongDual 𝕜 (X ⧸ M)) :=
  strongDual_quotient_quasiCompleteSpace_of_bornologicalSpace M

/-- The strong dual of any Fréchet space over `𝕜` is complete. -/
theorem strongDual_completeSpace_of_isFrechetSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] :
    CompleteSpace (StrongDual 𝕜 X) := by
  have _ := hX.isUniformAddGroup
  have _ := hX.firstCountableTopology
  exact strongDual_completeSpace_of_bornologicalSpace

/-- The strong dual of any quotient of a Fréchet space over `𝕜` is complete. -/
theorem strongDual_quotient_completeSpace_of_isFrechetSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] (M : Submodule 𝕜 X) :
    CompleteSpace (StrongDual 𝕜 (X ⧸ M)) := by
  have _ := hX.isUniformAddGroup
  have _ := hX.firstCountableTopology
  exact strongDual_quotient_completeSpace_of_firstCountable M

end BornologicalDualCompleteness

section BarrelledDualQuasiCompleteness

/-- The strong dual of a barrelled locally convex space over `𝕜` (`[RCLike 𝕜]`) is
quasi-complete. -/
theorem strongDual_quasiCompleteSpace_of_barrelledSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] [BarrelledSpace 𝕜 X] :
    QuasiCompleteSpace 𝕜 (StrongDual 𝕜 X) := by
  refine ⟨fun B hB_bdd hB_closed ℱ hℱ hℱB ↦ ?_⟩
  have _ : ℱ.NeBot := hℱ.1
  let 𝔖 : Set (Set X) := {s | IsVonNBounded 𝕜 s}
  let e : StrongDual 𝕜 X → (X →ᵤ[𝔖] 𝕜) := fun φ ↦ UniformOnFun.ofFun 𝔖 φ
  have he : IsUniformEmbedding e := ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
  obtain ⟨L, hL⟩ := exists_linearMap_tendsto_toUniformOnFun hℱ
  have hB_pt : ∀ x : X, BddAbove ((fun φ : StrongDual 𝕜 X ↦ ‖φ x‖) '' B) := fun x ↦ by
    have hv := ContinuousLinearMap.isVonNBounded_image2_apply hB_bdd
      (isVonNBounded_singleton (𝕜 := 𝕜) x)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hv)
    exact ⟨C, forall_mem_image.mpr fun φ hφ ↦ hC (φ x) (mem_image2_of_mem hφ (mem_singleton x))⟩
  obtain ⟨U, hU, hBU⟩ := barrelledSpace_iff_polar_of_pointwise_bddAbove.mp inferInstance B hB_pt
  have hpt : Tendsto (fun φ : StrongDual 𝕜 X ↦ (φ : X → 𝕜)) ℱ (𝓝 (L : X → 𝕜)) :=
    (UniformOnFun.uniformContinuous_toFun
      (𝔖 := 𝔖) (sUnion_isVonNBounded_eq_univ (𝕜 := 𝕜) (E := X))).continuous.tendsto _ |>.comp hL
  have hL_le : ∀ x ∈ U, ‖L x‖ ≤ 1 := fun x hx ↦
    le_of_tendsto ((tendsto_pi_nhds.mp hpt) x).norm
      (Filter.eventually_of_mem (le_principal_iff.mp hℱB) fun φ hφ ↦ hBU hφ x hx)
  let L' : StrongDual 𝕜 X := ⟨L, continuous_linearMap_of_norm_le_one_on_nhds L hU hL_le⟩
  have hℱL' : ℱ ≤ 𝓝 L' := he.isInducing.tendsto_nhds_iff.mpr hL
  exact ⟨L', hB_closed.mem_of_tendsto hℱL' (le_principal_iff.mp hℱB), hℱL'⟩

/-- Any quotient of a barrelled topological vector space by a submodule is barrelled. -/
theorem barrelledSpace_quotient {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [BarrelledSpace 𝕜 X] (M : Submodule 𝕜 X) :
    BarrelledSpace 𝕜 (X ⧸ M) :=
  BarrelledSpace.of_isOpenMap_surjective M.mkQ M.continuous_mkQ M.isOpenMap_mkQ M.mkQ_surjective

/-- The strong dual of any quotient of a barrelled locally convex space is quasi-complete. -/
theorem strongDual_quotient_quasiCompleteSpace_of_barrelledSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] [BarrelledSpace 𝕜 X]
    (M : Submodule 𝕜 X) : QuasiCompleteSpace 𝕜 (StrongDual 𝕜 (X ⧸ M)) :=
  have _ : BarrelledSpace 𝕜 (X ⧸ M) := barrelledSpace_quotient M
  have _ : LocallyConvexSpace ℝ (X ⧸ M) := locallyConvexSpace_quotient M
  strongDual_quasiCompleteSpace_of_barrelledSpace

end BarrelledDualQuasiCompleteness

section SchwartzAndConcreteWitnesses

/-- The Schwartz space `SchwartzMap E ℂ` on any real normed space `E` is bornological over `ℂ`. -/
theorem bornologicalSpace_schwartzMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BornologicalSpace ℂ (SchwartzMap E ℂ) :=
  inferInstance

/-- The space of complex tempered distributions `StrongDual ℂ (SchwartzMap E ℂ)` is complete. -/
theorem strongDual_schwartzMap_completeSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : CompleteSpace (StrongDual ℂ (SchwartzMap E ℂ)) :=
  strongDual_completeSpace_of_bornologicalSpace

/-- The space of complex tempered distributions `StrongDual ℂ (SchwartzMap E ℂ)` is
quasi-complete. -/
theorem strongDual_schwartzMap_quasiCompleteSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap E ℂ)) :=
  strongDual_quasiCompleteSpace_of_bornologicalSpace

/-- For any submodule `M` of `SchwartzMap E ℂ`, the strong dual of `SchwartzMap E ℂ ⧸ M` is
complete. -/
theorem strongDual_schwartzMap_quotient_completeSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℂ (SchwartzMap E ℂ)) :
    CompleteSpace (StrongDual ℂ (SchwartzMap E ℂ ⧸ M)) :=
  strongDual_quotient_completeSpace_of_firstCountable M

/-- For any submodule `M` of `SchwartzMap E ℂ`, the strong dual of `SchwartzMap E ℂ ⧸ M` is
quasi-complete. -/
theorem strongDual_schwartzMap_quotient_quasiCompleteSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℂ (SchwartzMap E ℂ)) :
    QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap E ℂ ⧸ M)) :=
  strongDual_quotient_quasiCompleteSpace_of_firstCountable M

/-- The Dirac delta tempered distribution at `0 : ℝ`, defined on `SchwartzMap ℝ ℂ` by
`φ ↦ φ 0`. -/
noncomputable def schwartzDiracZero : StrongDual ℂ (SchwartzMap ℝ ℂ) :=
  let L : SchwartzMap ℝ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨L, WithSeminorms.continuous_normedSpace_rng ℂ (schwartz_withSeminorms ℂ ℝ ℂ) L
    ⟨{(0, 0)}, 1, fun φ ↦ by
      simpa [L] using SchwartzMap.norm_le_seminorm ℂ φ 0⟩⟩

/-- Evaluation formula for `schwartzDiracZero`. -/
@[simp]
theorem schwartzDiracZero_apply (φ : SchwartzMap ℝ ℂ) : schwartzDiracZero φ = φ 0 := rfl

/-- The Dirac delta tempered distribution `schwartzDiracZero` is nonzero. -/
theorem schwartzDiracZero_ne_zero : schwartzDiracZero ≠ 0 := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hsupp : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : SchwartzMap ℝ ℂ := hsupp.toSchwartzMap hsmooth
  have h0 : schwartzDiracZero φ = 0 := by rw [h]; rfl
  have h1 : φ 0 = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_cast
  rw [schwartzDiracZero_apply, h1] at h0
  exact one_ne_zero h0

/-- The strong dual of `SchwartzMap ℝ ℂ` satisfies the full Hausdorff quasi-complete complex
locally convex ambient stack: nontrivial, uniform additive group, continuous `ℂ`-scalar
multiplication, real locally convex, Hausdorff, quasi-complete, and complete. -/
theorem strongDual_schwartzMap_real_ambientStack :
    Nontrivial (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      IsUniformAddGroup (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      ContinuousSMul ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      LocallyConvexSpace ℝ (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      T2Space (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ)) ∧
      CompleteSpace (StrongDual ℂ (SchwartzMap ℝ ℂ)) :=
  ⟨⟨schwartzDiracZero, 0, schwartzDiracZero_ne_zero⟩, inferInstance, inferInstance, inferInstance,
    inferInstance, strongDual_schwartzMap_quasiCompleteSpace,
    strongDual_schwartzMap_completeSpace⟩

/-- For any submodule `M` of `SchwartzMap ℝ ℂ` (closed or not), the strong dual
`StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)` satisfies the Hausdorff quasi-complete complex locally convex
ambient stack, including Hausdorffness (`T2Space`) and completeness. -/
theorem strongDual_schwartzMap_quotient_ambientStack (M : Submodule ℂ (SchwartzMap ℝ ℂ)) :
    IsUniformAddGroup (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) ∧
      ContinuousSMul ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) ∧
      LocallyConvexSpace ℝ (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) ∧
      T2Space (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) ∧
      QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) ∧
      CompleteSpace (StrongDual ℂ (SchwartzMap ℝ ℂ ⧸ M)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    strongDual_schwartzMap_quotient_quasiCompleteSpace M,
    strongDual_schwartzMap_quotient_completeSpace M⟩

/-- The concrete non-normable Fréchet space `ℕ → ℂ` satisfies the full Hausdorff quasi-complete
complex locally convex ambient stack. -/
theorem seqSpace_complex_ambientStack :
    Nontrivial (ℕ → ℂ) ∧ IsFrechetSpace ℂ (ℕ → ℂ) ∧ IsUniformAddGroup (ℕ → ℂ) ∧
      ContinuousSMul ℂ (ℕ → ℂ) ∧ LocallyConvexSpace ℝ (ℕ → ℂ) ∧ T2Space (ℕ → ℂ) ∧
      QuasiCompleteSpace ℂ (ℕ → ℂ) ∧ CompleteSpace (ℕ → ℂ) := by
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  have hF : IsFrechetSpace ℂ (ℕ → ℂ) := IsFrechetSpace.pi
  exact ⟨inferInstance, hF, inferInstance, inferInstance, hF.locallyConvexSpace, inferInstance,
    inferInstance, inferInstance⟩

/-- The strong dual `StrongDual ℂ (ℕ → ℂ)` of the Fréchet space `ℕ → ℂ` satisfies the full
Hausdorff quasi-complete complex locally convex ambient stack, including completeness and
quasi-completeness. -/
theorem strongDual_seqSpace_complex_ambientStack :
    Nontrivial (StrongDual ℂ (ℕ → ℂ)) ∧
      IsUniformAddGroup (StrongDual ℂ (ℕ → ℂ)) ∧
      ContinuousSMul ℂ (StrongDual ℂ (ℕ → ℂ)) ∧
      LocallyConvexSpace ℝ (StrongDual ℂ (ℕ → ℂ)) ∧
      T2Space (StrongDual ℂ (ℕ → ℂ)) ∧
      QuasiCompleteSpace ℂ (StrongDual ℂ (ℕ → ℂ)) ∧
      CompleteSpace (StrongDual ℂ (ℕ → ℂ)) := by
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  have _ : IsFrechetSpace ℂ (ℕ → ℂ) := IsFrechetSpace.pi
  have hcomp : CompleteSpace (StrongDual ℂ (ℕ → ℂ)) :=
    strongDual_completeSpace_of_isFrechetSpace
  have hnt : Nontrivial (StrongDual ℂ (ℕ → ℂ)) := by
    refine ⟨ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) 0, 0, fun h ↦ ?_⟩
    have h1 := congr_arg (fun φ : StrongDual ℂ (ℕ → ℂ) ↦ φ (fun _ ↦ 1)) h
    exact one_ne_zero h1
  exact ⟨hnt, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hcomp⟩

end SchwartzAndConcreteWitnesses

end LocallyConvex
