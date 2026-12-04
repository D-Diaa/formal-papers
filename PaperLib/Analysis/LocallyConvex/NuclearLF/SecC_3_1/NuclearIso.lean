/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_1.StrongTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.LocallyConvex.BanachDisk
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Nuclear Dual Isomorphism `E'_β ⊗̂_π F ≃L[𝕜] L_β(E, F)`

This module establishes the nuclear dual tensor isomorphism: whenever `E` is a complete,
Hausdorff, barrelled, polynormable locally convex space over `[RCLike 𝕜]` whose strong dual
`StrongDual 𝕜 E` is complete and nuclear, and `F` is a complete, Hausdorff, polynormable space
with uniformly continuous scalar multiplication, the canonical extension
`LocallyConvex.completedProjectiveTensorToCLM 𝕜 E F` is a topological linear isomorphism
`CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`.

## Main declarations

- `LocallyConvex.projectiveTensor_le_mul_strongSeminorm_of_nuclear_strongDual`:
  Grothendieck's `π = ε` domination specialized to `StrongDual 𝕜 E ⊗_π F` and strong operator
  seminorms on `E →L[𝕜] F`.
- `LocallyConvex.isUniformInducing_projectiveTensorToCLM`,
  `LocallyConvex.isUniformEmbedding_projectiveTensorToCLM`:
  `projectiveTensorToCLM 𝕜 E F` is a uniform embedding when `StrongDual 𝕜 E` is nuclear and
  `F` is a polynormable uniform topological vector space.
- `LocallyConvex.isUniformEmbedding_completedProjectiveTensorToCLM`,
  `LocallyConvex.injective_completedProjectiveTensorToCLM`,
  `LocallyConvex.isClosed_range_completedProjectiveTensorToCLM`:
  the completion extension `completedProjectiveTensorToCLM 𝕜 E F` is an injective uniform
  embedding with closed range in `E →L[𝕜] F`.
- `IsNuclearSpace.isTotallyBounded_of_isVonNBounded_of_strongDual`,
  `IsNuclearSpace.isCompact_closure_of_isVonNBounded_of_strongDual`:
  Montel property for spaces with nuclear strong dual (bounded sets are totally bounded, and
  closures of bounded sets are compact when `E` is complete).
- `IsNuclearSpace.exists_eval_eq_of_strongDual`:
  semi-reflexivity of complete Hausdorff polynormable spaces with nuclear strong dual.
- `LocallyConvex.denseRange_projectiveTensorToCLM_of_nuclear_strongDual`,
  `LocallyConvex.surjective_completedProjectiveTensorToCLM`:
  density of finite-rank operators in `L_β(E, F)` and surjectivity of
  `completedProjectiveTensorToCLM 𝕜 E F`.
- `LocallyConvex.completedProjectiveTensorEquivCLM`,
  `LocallyConvex.completedProjectiveTensorEquivCLM_toContinuousLinearMap`,
  `LocallyConvex.completedProjectiveTensorEquivCLM_coe`,
  `LocallyConvex.completedProjectiveTensorEquivCLM_tmul`:
  the topological linear isomorphism
  `CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`.
- `LocallyConvex.completedProjectiveTensorEquivCLM_euclideanSpace_complex_fin_two_witness`:
  nontrivial finite-dimensional witness on `E = F = EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels*, nuclear dual tensor
  isomorphism for `L_β(E, F)`: `LocallyConvex.completedProjectiveTensorEquivCLM`.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped BigOperators ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Helper lemmas for strong dual seminorms and nuclear linking -/

section StrongDualNuclearHelper

section Bound

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Any continuous seminorm `q` on `StrongDual 𝕜 E` is bounded by `C * strongDualSeminorm hB` for
some von Neumann bounded set `B ⊆ E` and `C ≥ 0`. -/
private lemma exists_bound_strongDualSeminorm_of_continuous {q : Seminorm 𝕜 (StrongDual 𝕜 E)}
    (hq : Continuous q) :
    ∃ (B : Set E) (hB : IsVonNBounded 𝕜 B) (C : ℝ≥0),
      q ≤ C • StrongDual.strongDualSeminorm hB := by
  obtain ⟨s, C, -, hle⟩ :=
    Seminorm.bound_of_continuous StrongDual.withSeminorms_strongDualSeminorm q hq
  let B : Set E := ⋃ b ∈ s, b.1
  have hB : IsVonNBounded 𝕜 B :=
    (isVonNBounded_biUnion (Finset.finite_toSet s)).2 fun b _ ↦ b.2
  refine ⟨B, hB, C, fun φ ↦ (hle φ).trans ?_⟩
  change (C : ℝ) * (s.sup (fun b : {B : Set E // IsVonNBounded 𝕜 B} ↦
      StrongDual.strongDualSeminorm b.2)) φ ≤ (C : ℝ) * StrongDual.strongDualSeminorm hB φ
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  exact (Finset.sup_le fun b hb ↦ StrongDual.strongDualSeminorm_mono b.2 hB
    (Set.subset_biUnion_of_mem hb)) φ

end Bound

section ScalingAndNuclear

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- Scaling a von Neumann bounded set `B ⊆ E` by a scalar `c : 𝕜` scales `strongDualSeminorm` by
`‖c‖`. -/
private lemma strongDualSeminorm_smul_set {B : Set E} (hB : IsVonNBounded 𝕜 B) (c : 𝕜) :
    StrongDual.strongDualSeminorm (hB.image (c • ContinuousLinearMap.id 𝕜 E)) =
      ‖c‖₊ • StrongDual.strongDualSeminorm hB := by
  ext φ
  have himg : (fun x ↦ ‖φ x‖) '' ((c • ContinuousLinearMap.id 𝕜 E) '' B) =
      ‖c‖ • ((fun x ↦ ‖φ x‖) '' B) := by
    ext r
    simp [Set.mem_smul_set, smul_eq_mul, map_smul]
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [StrongDual.strongDualSeminorm_apply]
  · change sSup ((fun x ↦ ‖φ x‖) '' ((c • ContinuousLinearMap.id 𝕜 E) '' B)) =
      ‖c‖ * sSup ((fun x ↦ ‖φ x‖) '' B)
    rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c)]
    rfl

/-- Scaling a von Neumann bounded set `B ⊆ E` by a nonnegative real scalar `C : ℝ≥0` embedded in
`𝕜` yields `C • strongDualSeminorm hB`. -/
private lemma strongDualSeminorm_nnreal_smul_set {B : Set E} (hB : IsVonNBounded 𝕜 B) (C : ℝ≥0) :
    StrongDual.strongDualSeminorm (hB.image (((C : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E)) =
      C • StrongDual.strongDualSeminorm hB := by
  rw [strongDualSeminorm_smul_set hB ((C : ℝ) : 𝕜)]
  congr 1
  ext
  simp

/-- On a space `E` with nuclear `StrongDual 𝕜 E`, every von Neumann bounded `B ⊆ E` is contained in
a von Neumann bounded `B₁ ⊇ B` whose local linking map
`localLinkingOfLe (strongDualSeminorm_mono hB hB₁ hsub)` is nuclear. -/
private lemma exists_superset_nuclear_strongDualSeminorm [hN : IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    ∃ (B₁ : Set E) (hB₁ : IsVonNBounded 𝕜 B₁) (hsub : B ⊆ B₁),
      Seminorm.localLinkingOfLe (StrongDual.strongDualSeminorm_mono hB hB₁ hsub) ∈
        TauCeti.nuclearOperators 𝕜 (StrongDual.strongDualSeminorm hB₁).LocalCompletion
          (StrongDual.strongDualSeminorm hB).LocalCompletion := by
  obtain ⟨q, hq_cont, hpq, hnuc⟩ :=
    hN.exists_le_mem_nuclearOperators (StrongDual.strongDualSeminorm hB)
      (StrongDual.continuous_strongDualSeminorm hB)
  obtain ⟨B₀, hB₀, C, hq_le⟩ := exists_bound_strongDualSeminorm_of_continuous hq_cont
  let B₁ : Set E := B ∪ (((C : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E) '' B₀
  have hB₁ : IsVonNBounded 𝕜 B₁ := hB.union (hB₀.image _)
  have hsub : B ⊆ B₁ := Set.subset_union_left
  have hq_le_B₁ : q ≤ StrongDual.strongDualSeminorm hB₁ := by
    refine hq_le.trans ?_
    rw [← strongDualSeminorm_nnreal_smul_set hB₀ C]
    exact StrongDual.strongDualSeminorm_mono _ hB₁ Set.subset_union_right
  have hfac : Seminorm.localLinkingOfLe (StrongDual.strongDualSeminorm_mono hB hB₁ hsub) =
      (Seminorm.localLinkingOfLe hpq).comp (Seminorm.localLinkingOfLe hq_le_B₁) :=
    (Seminorm.localLinking_comp (C₁ := 1) (C₂ := 1) (C₃ := 1)
      (by simpa only [one_smul] using hpq) (by simpa only [one_smul] using hq_le_B₁)
      (by simpa only [one_smul] using StrongDual.strongDualSeminorm_mono hB hB₁ hsub)).symm
  refine ⟨B₁, hB₁, hsub, ?_⟩
  rw [hfac]
  exact TauCeti.comp_right_mem_nuclearOperators hnuc _

end ScalingAndNuclear

end StrongDualNuclearHelper

/-! ### Part 1: Uniform embedding of `E'_β ⊗_π F` and `E'_β ⊗̂_π F` into `L_β(E, F)` -/

namespace LocallyConvex

section Domination

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]

/-- **Nuclear projective-to-strong domination**: when `StrongDual 𝕜 E` is nuclear, every
continuous projective cross-seminorm `ProjectiveTensor.seminorm p q` on
`ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F` is dominated by `C * strongSeminorm hB q hq` composed with
`projectiveTensorToCLM 𝕜 E F` for some von Neumann bounded `B ⊆ E` and `C ≥ 0`. -/
theorem projectiveTensor_le_mul_strongSeminorm_of_nuclear_strongDual
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    {p : Seminorm 𝕜 (StrongDual 𝕜 E)} (hp : Continuous p)
    {q : Seminorm 𝕜 F} (hq : Continuous q) :
    ∃ (B : Set E) (hB : IsVonNBounded 𝕜 B) (C : ℝ) (_ : 0 ≤ C),
      ∀ u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F,
        ProjectiveTensor.seminorm p q u ≤
          C * ContinuousLinearMap.strongSeminorm hB q hq (projectiveTensorToCLM 𝕜 E F u) := by
  obtain ⟨r, hr_cont, -, C₁, hC₁, hdom⟩ :=
    IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (F := F) hp q
  obtain ⟨B, hB, C₂, hr_le⟩ := exists_bound_strongDualSeminorm_of_continuous hr_cont
  let B' : Set E := (((C₂ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E) '' B
  have hB' : IsVonNBounded 𝕜 B' := hB.image _
  have hr_le_B' : r ≤ StrongDual.strongDualSeminorm hB' := by
    refine hr_le.trans ?_
    rw [← strongDualSeminorm_nnreal_smul_set hB C₂]
  refine ⟨B', hB', C₁, hC₁, fun u ↦ ?_⟩
  rw [strongSeminorm_projectiveTensorToCLM_eq_injectiveTensor hB' q hq u]
  calc ProjectiveTensor.seminorm p q u
      = (p.projectiveTensor q) u.toTensorProduct := rfl
    _ ≤ C₁ * (r.injectiveTensor q) u.toTensorProduct := hdom u.toTensorProduct
    _ ≤ C₁ * ((StrongDual.strongDualSeminorm hB').injectiveTensor q) u.toTensorProduct :=
        mul_le_mul_of_nonneg_left (Seminorm.injectiveTensor_mono hr_le_B' le_rfl _) hC₁

omit [ContinuousSMul 𝕜 E] in
/-- Algebraic injectivity of `projectiveTensorToCLM 𝕜 E F`. -/
private lemma projectiveTensorToCLM_injective :
    Function.Injective (projectiveTensorToCLM 𝕜 E F) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext
  change u.toTensorProduct = 0
  let v : StrongDual 𝕜 E ⊗[𝕜] F := u.toTensorProduct
  -- Use a `𝕜`-basis of `F` to expand `v = ∑ φ_i ⊗ y_i` with `y_i` linearly independent.
  let b := Module.Basis.ofVectorSpace 𝕜 F
  let e : StrongDual 𝕜 E ⊗[𝕜] F ≃ₗ[𝕜] (Module.Basis.ofVectorSpaceIndex 𝕜 F →₀ StrongDual 𝕜 E) :=
    (TensorProduct.congr (LinearEquiv.refl 𝕜 (StrongDual 𝕜 E)) b.repr).trans
      (TensorProduct.finsuppScalarRight 𝕜 𝕜 (StrongDual 𝕜 E) _)
  apply e.injective
  rw [map_zero]
  ext i x
  change e v i x = 0
  have hev : ∀ w : StrongDual 𝕜 E ⊗[𝕜] F,
      b.repr (tensorToCLMLinear w x) i = e w i x := fun w ↦ by
    induction w with
    | tmul φ y =>
      simp only [tensorToCLMLinear_tmul, ContinuousLinearMap.smulRight_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, e, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.finsuppScalarRight_apply_tmul_apply, FunLike.coe_smul, mul_comm]
    | add a c ha hc =>
      simp only [map_add, add_apply, Finsupp.coe_add, Pi.add_apply, ha, hc]
  rw [← hev v]
  have hzero : tensorToCLMLinear v = 0 := hu
  simp [hzero]

end Domination

section UniformEmbeddingProjective

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]

/-- When `StrongDual 𝕜 E` is nuclear and `F` is a polynormable uniform space over `[RCLike 𝕜]`,
`projectiveTensorToCLM 𝕜 E F` is a uniform inducing map into `E →L[𝕜] F`. -/
theorem isUniformInducing_projectiveTensorToCLM :
    IsUniformInducing (projectiveTensorToCLM 𝕜 E F) := by
  have hind : IsInducing (projectiveTensorToCLM 𝕜 E F) := by
    refine isInducing_iff_nhds.2 fun u ↦ ?_
    refine le_antisymm ((projectiveTensorToCLM 𝕜 E F).continuous.continuousAt.tendsto.le_comap) ?_
    rw [← nhds_translation_add_neg u, ← nhds_translation_add_neg (projectiveTensorToCLM 𝕜 E F u)]
    intro U hU
    rw [Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨⟨s, r⟩, hr, hsV⟩ := ProjectiveTensor.withSeminorms.hasBasis_zero_ball.mem_iff.1 hV
    have hfin : ∀ pq ∈ s, ∃ (B : Set E) (hB : IsVonNBounded 𝕜 B) (C : ℝ) (_ : 0 ≤ C),
        ∀ v : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F,
          ProjectiveTensor.seminorm pq.1.1 pq.2.1 v ≤
            C * ContinuousLinearMap.strongSeminorm hB pq.2.1 pq.2.2
              (projectiveTensorToCLM 𝕜 E F v) := fun pq _ ↦
      projectiveTensor_le_mul_strongSeminorm_of_nuclear_strongDual pq.1.2 pq.2.2
    classical
    choose Bf hBf Cf hCf_nonneg hdom using fun pq : s ↦ hfin pq.1 pq.2
    let B : Set E := ⋃ pq : s, Bf pq
    have hB : IsVonNBounded 𝕜 B :=
      isVonNBounded_iUnion.2 fun pq ↦ hBf pq
    let C : ℝ := 1 + ∑ pq : s, Cf pq
    have hC_pos : 0 < C := by
      have hsum : 0 ≤ ∑ pq : s, Cf pq := Finset.sum_nonneg fun pq _ ↦ hCf_nonneg pq
      linarith
    have hCf_le : ∀ pq : s, Cf pq ≤ C := fun pq ↦ by
      have hle : Cf pq ≤ ∑ pq' : s, Cf pq' :=
        Finset.single_le_sum (fun pq' _ ↦ hCf_nonneg pq') (Finset.mem_univ pq)
      linarith
    let q : Seminorm 𝕜 F := Finset.univ.sup fun pq : s ↦ pq.1.2.1
    have hq : Continuous q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2.2
    let W : Set (E →L[𝕜] F) :=
      (ContinuousLinearMap.strongSeminorm hB q hq).ball 0 (r / C)
    have hW_mem : W ∈ 𝓝 (0 : E →L[𝕜] F) := by
      dsimp only [W]
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact (ContinuousLinearMap.continuous_strongSeminorm hB q hq).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hC_pos))
    refine Filter.mem_comap.2 ⟨(fun T ↦ T + -projectiveTensorToCLM 𝕜 E F u) ⁻¹' W,
      Filter.preimage_mem_comap hW_mem, fun v hv ↦ hVU ?_⟩
    change v + -u ∈ V
    refine hsV ?_
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun pq hpq ↦ ?_
    let pq' : s := ⟨pq, hpq⟩
    have h1 := hdom pq' (v + -u)
    have hsub : Bf pq' ⊆ B := Set.subset_iUnion _ pq'
    have hq_le : pq.2.1 ≤ q := Finset.le_sup (f := fun a : s ↦ a.1.2.1) (Finset.mem_univ pq')
    have hsm := ContinuousLinearMap.strongSeminorm_mono (hBf pq') hB hsub pq.2.2 hq hq_le
      (projectiveTensorToCLM 𝕜 E F (v + -u))
    have hv' : ContinuousLinearMap.strongSeminorm hB q hq
        (projectiveTensorToCLM 𝕜 E F (v + -u)) < r / C := by
      have : projectiveTensorToCLM 𝕜 E F v + -projectiveTensorToCLM 𝕜 E F u ∈ W := hv
      rw [Seminorm.mem_ball_zero] at this
      simpa only [map_add, map_neg] using this
    calc ProjectiveTensor.seminorm pq.1.1 pq.2.1 (v + -u)
        ≤ Cf pq' * ContinuousLinearMap.strongSeminorm (hBf pq') pq.2.1 pq.2.2
            (projectiveTensorToCLM 𝕜 E F (v + -u)) := h1
      _ ≤ Cf pq' * ContinuousLinearMap.strongSeminorm hB q hq
            (projectiveTensorToCLM 𝕜 E F (v + -u)) :=
          mul_le_mul_of_nonneg_left hsm (hCf_nonneg _)
      _ ≤ C * ContinuousLinearMap.strongSeminorm hB q hq
            (projectiveTensorToCLM 𝕜 E F (v + -u)) :=
          mul_le_mul_of_nonneg_right (hCf_le _) (apply_nonneg _ _)
      _ < C * (r / C) := mul_lt_mul_of_pos_left hv' hC_pos
      _ = r := mul_div_cancel₀ r hC_pos.ne'
  exact AddMonoidHom.isUniformInducing_of_isInducing
    (f := (projectiveTensorToCLM 𝕜 E F).toAddMonoidHom) hind

/-- **Uniform embedding of `E'_β ⊗_π F` into `L_β(E, F)`**: when `StrongDual 𝕜 E` is nuclear and
`F` is a polynormable uniform space over `[RCLike 𝕜]`, `projectiveTensorToCLM 𝕜 E F` is a
uniform embedding. -/
theorem isUniformEmbedding_projectiveTensorToCLM :
    IsUniformEmbedding (projectiveTensorToCLM 𝕜 E F) :=
  { toIsUniformInducing := isUniformInducing_projectiveTensorToCLM
    injective := projectiveTensorToCLM_injective }

end UniformEmbeddingProjective

section UniformEmbeddingCompleted

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F]
  [CompleteSpace (E →L[𝕜] F)]

/-- **Uniform embedding of `E'_β ⊗̂_π F` into `L_β(E, F)`**: when `StrongDual 𝕜 E` is nuclear, `F`
is Hausdorff polynormable with uniformly continuous scalar multiplication, and `E →L[𝕜] F` is
complete, `completedProjectiveTensorToCLM 𝕜 E F` is a uniform embedding. -/
theorem isUniformEmbedding_completedProjectiveTensorToCLM :
    IsUniformEmbedding (completedProjectiveTensorToCLM 𝕜 E F) := by
  have hind : IsUniformInducing (completedProjectiveTensorToCLM 𝕜 E F) := by
    change IsUniformInducing (UniformSpace.Completion.extension (projectiveTensorToCLM 𝕜 E F))
    exact UniformSpace.Completion.isUniformInducing_extension
      isUniformInducing_projectiveTensorToCLM
  exact hind.isUniformEmbedding

/-- Injectivity of `completedProjectiveTensorToCLM 𝕜 E F` under nuclear `StrongDual 𝕜 E`. -/
theorem injective_completedProjectiveTensorToCLM :
    Function.Injective (completedProjectiveTensorToCLM 𝕜 E F) :=
  isUniformEmbedding_completedProjectiveTensorToCLM.injective

/-- Closedness of the range of `completedProjectiveTensorToCLM 𝕜 E F` in `E →L[𝕜] F`. -/
theorem isClosed_range_completedProjectiveTensorToCLM :
    IsClosed (Set.range (completedProjectiveTensorToCLM 𝕜 E F)) :=
  isUniformEmbedding_completedProjectiveTensorToCLM.isClosedEmbedding.isClosed_range

end UniformEmbeddingCompleted

end LocallyConvex

/-! ### Part 2: Montel property and semi-reflexivity for spaces with nuclear strong dual -/

section MontelAndSemiReflexivity

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E]

/-- **Total boundedness of bounded sets under nuclear strong dual**: if `E` is a polynormable
space over `[RCLike 𝕜]` whose strong dual `StrongDual 𝕜 E` is nuclear, then every von Neumann
bounded subset `B ⊆ E` is totally bounded. -/
theorem IsNuclearSpace.isTotallyBounded_of_isVonNBounded_of_strongDual
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)] {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    TotallyBounded B := by
  have hbasis_nhds : (𝓝 (0 : E)).HasBasis (fun r : Seminorm 𝕜 E ↦ Continuous r)
      (fun r ↦ r.ball 0 1) :=
    PolynormableSpace.hasBasis_zero_ball 𝕜 E
  have hbasis_unif : (𝓤 E).HasBasis (fun r : Seminorm 𝕜 E ↦ Continuous r)
      (fun r ↦ {xy : E × E | xy.2 - xy.1 ∈ r.ball 0 1}) := by
    rw [uniformity_eq_comap_nhds_zero E]
    exact hbasis_nhds.comap _
  rw [hbasis_unif.totallyBounded_iff]
  intro r hr
  obtain ⟨B₁, hB₁, hsub, hnuc⟩ := exists_superset_nuclear_strongDualSeminorm hB
  have hcomp : IsCompactOperator
      (Seminorm.localLinkingOfLe (StrongDual.strongDualSeminorm_mono hB hB₁ hsub)) :=
    TauCeti.isCompactOperator_of_mem_nuclearOperators hnuc
  -- `r` is bounded on `B₁`, so `H_r = {φ | ∀ x, ‖φ x‖ ≤ r x}` lies in a closed ball of `p_{B₁}`.
  obtain ⟨R, hR_pos, hR⟩ :=
    ((PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.1 hB₁) ⟨r, hr⟩
  let Hr : Set (StrongDual 𝕜 E) := {φ | ∀ x, ‖φ x‖ ≤ r x}
  let pB := StrongDual.strongDualSeminorm hB
  let pB₁ := StrongDual.strongDualSeminorm hB₁
  have htot_Hr : TotallyBounded (pB.toLocalCompletion '' Hr) := by
    refine (hcomp.totallyBounded_image_closedBall R).subset ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨pB₁.toLocalCompletion φ, ?_,
      Seminorm.localLinkingOfLe_apply_toLocalCompletion _ φ⟩
    rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion]
    exact (StrongDual.strongDualSeminorm_le_iff hB₁ hR_pos.le).2 fun x hx ↦
      (hφ x).trans (hR x hx).le
  -- Cover `pB.toLocalCompletion '' Hr` by finitely many balls of radius `1/4`.
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htot_Hr (1 / 4) (by norm_num)
  choose φ_cov hφ_Hr hφ_eq using fun z : t ↦ ht_sub z.2
  have : Fintype t := ht_fin.fintype
  -- Map `B` into the finite-dimensional normed space `t → 𝕜`.
  let evalT : E →L[𝕜] (t → 𝕜) :=
    ContinuousLinearMap.pi fun z : t ↦ φ_cov z
  have hB_img_bdd : Bornology.IsBounded (evalT '' B) :=
    (NormedSpace.isVonNBounded_iff 𝕜).1 (hB.image evalT)
  have hB_img_tot : TotallyBounded (evalT '' B) :=
    hB_img_bdd.isCompact_closure.totallyBounded.subset subset_closure
  -- Cover `evalT '' B` by finitely many balls of radius `1/4`.
  obtain ⟨u, hu_sub, hu_fin, hu_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hB_img_tot (1 / 4) (by norm_num)
  choose x_cov hx_B hx_eq using fun w : u ↦ hu_sub w.2
  have : Finite u := hu_fin.to_subtype
  refine ⟨Set.range x_cov, Set.finite_range x_cov, fun x hxB ↦ ?_⟩
  obtain ⟨w, hwu, hxw⟩ := Set.mem_iUnion₂.1 (hu_cov ⟨x, hxB, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨x_cov ⟨w, hwu⟩, ⟨⟨w, hwu⟩, rfl⟩, ?_⟩
  change x_cov ⟨w, hwu⟩ - x ∈ r.ball 0 1
  rw [Seminorm.mem_ball_zero]
  have hle : r (x_cov ⟨w, hwu⟩ - x) ≤ 3 / 4 := by
    refine Seminorm.le_of_forall_strongDual_le hr fun φ hφ ↦ ?_
    obtain ⟨z, hzt, hφz⟩ := Set.mem_iUnion₂.1 (ht_cov ⟨φ, hφ, rfl⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hφz hxw
    have h1 : ‖(φ - φ_cov ⟨z, hzt⟩) (x_cov ⟨w, hwu⟩)‖ < 1 / 4 := by
      have hle1 := StrongDual.norm_apply_le_strongDualSeminorm hB
        (φ - φ_cov ⟨z, hzt⟩) (hx_B ⟨w, hwu⟩)
      have hnorm : pB (φ - φ_cov ⟨z, hzt⟩) = ‖pB.toLocalCompletion φ - z‖ := by
        rw [← Seminorm.norm_toLocalCompletion pB, map_sub, hφ_eq ⟨z, hzt⟩]
      exact hle1.trans_lt (hnorm ▸ hφz)
    have h2 : ‖(φ - φ_cov ⟨z, hzt⟩) x‖ < 1 / 4 := by
      have hle2 := StrongDual.norm_apply_le_strongDualSeminorm hB (φ - φ_cov ⟨z, hzt⟩) hxB
      have hnorm : pB (φ - φ_cov ⟨z, hzt⟩) = ‖pB.toLocalCompletion φ - z‖ := by
        rw [← Seminorm.norm_toLocalCompletion pB, map_sub, hφ_eq ⟨z, hzt⟩]
      exact hle2.trans_lt (hnorm ▸ hφz)
    have h3 : ‖φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x)‖ < 1 / 4 := by
      have heval : evalT (x_cov ⟨w, hwu⟩) = w := hx_eq ⟨w, hwu⟩
      have happly : (evalT (x_cov ⟨w, hwu⟩) - evalT x) ⟨z, hzt⟩ =
          φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x) := by
        simp [evalT, map_sub]
      rw [← happly]
      calc ‖(evalT (x_cov ⟨w, hwu⟩) - evalT x) ⟨z, hzt⟩‖
          ≤ ‖evalT (x_cov ⟨w, hwu⟩) - evalT x‖ := norm_le_pi_norm _ _
        _ = ‖evalT x - w‖ := by rw [heval, norm_sub_rev]
        _ < 1 / 4 := hxw
    have hsplit : φ (x_cov ⟨w, hwu⟩ - x) =
        (φ - φ_cov ⟨z, hzt⟩) (x_cov ⟨w, hwu⟩) - (φ - φ_cov ⟨z, hzt⟩) x +
          φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x) := by
      simp only [sub_apply, map_sub]
      ring
    rw [hsplit]
    calc ‖(φ - φ_cov ⟨z, hzt⟩) (x_cov ⟨w, hwu⟩) - (φ - φ_cov ⟨z, hzt⟩) x +
            φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x)‖
        ≤ ‖(φ - φ_cov ⟨z, hzt⟩) (x_cov ⟨w, hwu⟩) - (φ - φ_cov ⟨z, hzt⟩) x‖ +
            ‖φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x)‖ := norm_add_le _ _
      _ ≤ ‖(φ - φ_cov ⟨z, hzt⟩) (x_cov ⟨w, hwu⟩)‖ + ‖(φ - φ_cov ⟨z, hzt⟩) x‖ +
            ‖φ_cov ⟨z, hzt⟩ (x_cov ⟨w, hwu⟩ - x)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 3 / 4 := by linarith
  linarith

/-- **Montel compactness under nuclear strong dual**: if `E` is complete, polynormable, and
`StrongDual 𝕜 E` is nuclear, then the closure of every von Neumann bounded subset `B ⊆ E` is
compact. -/
theorem IsNuclearSpace.isCompact_closure_of_isVonNBounded_of_strongDual
    [CompleteSpace E] [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    {B : Set E} (hB : IsVonNBounded 𝕜 B) : IsCompact (closure B) :=
  (IsNuclearSpace.isTotallyBounded_of_isVonNBounded_of_strongDual hB).closure.isCompact_of_isClosed
    isClosed_closure

/-- **Semi-reflexivity under nuclear strong dual**: if `E` is complete, Hausdorff, polynormable
over `[RCLike 𝕜]` and `StrongDual 𝕜 E` is nuclear, then every continuous linear functional
`Φ : StrongDual 𝕜 (StrongDual 𝕜 E)` is given by evaluation at a point `x : E`. -/
theorem IsNuclearSpace.exists_eval_eq_of_strongDual
    [CompleteSpace E] [T2Space E] [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    ∃ x : E, ∀ φ : StrongDual 𝕜 E, φ x = Φ φ := by
  classical
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  -- Continuity of `Φ` gives a bounded set `B ⊆ E` and `C ≥ 0` with `‖Φ φ‖ ≤ C * p_B(φ)`.
  obtain ⟨B₀, hB₀, C, hΦ_le⟩ :=
    exists_bound_strongDualSeminorm_of_continuous (q := (normSeminorm 𝕜 𝕜).comp Φ.toLinearMap)
      Φ.continuous.norm
  let B₁ : Set E := insert 0 ((((C : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E) '' B₀)
  have hB₁ : IsVonNBounded 𝕜 B₁ := (hB₀.image _).insert 0
  let K : Set E := closedAbsConvexHull 𝕜 B₁
  have hK_bdd : IsVonNBounded 𝕜 K := hB₁.closedAbsConvexHull
  have hK_compact : IsCompact K := by
    have hcl : closure K = K := isClosed_closedAbsConvexHull.closure_eq
    simpa only [hcl] using IsNuclearSpace.isCompact_closure_of_isVonNBounded_of_strongDual hK_bdd
  have hK_abs : AbsConvex 𝕜 K := absConvex_convexClosedHull
  have hK_ne : K.Nonempty := ⟨0, subset_closedAbsConvexHull (Set.mem_insert 0 _)⟩
  have hΦ_K : ∀ φ : StrongDual 𝕜 E, (∀ x ∈ K, ‖φ x‖ ≤ 1) → ‖Φ φ‖ ≤ 1 := fun φ hφ ↦ by
    have hle1 : ‖Φ φ‖ ≤ (C • StrongDual.strongDualSeminorm hB₀) φ := hΦ_le φ
    rw [← strongDualSeminorm_nnreal_smul_set hB₀ C] at hle1
    refine hle1.trans ?_
    refine (StrongDual.strongDualSeminorm_le_iff _ zero_le_one).2 fun x hx ↦ ?_
    exact hφ x (subset_closedAbsConvexHull (Set.mem_insert_of_mem 0 hx))
  -- Apply the finite intersection property on the compact set `K` to the family of closed sets
  -- `Z φ = {x : E | φ x = Φ φ}`.
  let Z : StrongDual 𝕜 E → Set E := fun φ ↦ {x : E | φ x = Φ φ}
  have hZ_closed : ∀ φ, IsClosed (Z φ) := fun φ ↦
    isClosed_eq φ.continuous continuous_const
  by_contra hno
  have hdisj : Disjoint K (⋂ φ : StrongDual 𝕜 E, Z φ) := by
    rw [Set.disjoint_left]
    intro x _ hx
    exact hno ⟨x, fun φ ↦ Set.mem_iInter.1 hx φ⟩
  obtain ⟨S, hS_disj⟩ := hK_compact.elim_finite_subfamily_closed Z hZ_closed hdisj
  -- Consider the evaluation image `evS '' K ⊆ (S → 𝕜)`.
  let evS : E →L[𝕜] (S → 𝕜) := ContinuousLinearMap.pi fun φ : S ↦ φ.1
  let imgK : Set (S → 𝕜) := evS '' K
  have himgK_compact : IsCompact imgK := hK_compact.image evS.continuous
  have himgK_closed : IsClosed imgK := himgK_compact.isClosed
  have himgK_abs : AbsConvex 𝕜 imgK := by
    refine ⟨?_, ?_⟩
    · rw [balanced_iff_smul_mem]
      rintro c hc _ ⟨x, hxK, rfl⟩
      exact ⟨c • x, hK_abs.1.smul_mem hc hxK, map_smul evS c x⟩
    · exact hK_abs.2.linear_image evS.toLinearMap
  have himgK_ne : imgK.Nonempty := hK_ne.image evS
  let target : S → 𝕜 := fun φ ↦ Φ φ.1
  have htarget_not_mem : target ∉ closure imgK := by
    rw [himgK_closed.closure_eq]
    rintro ⟨x, hxK, hx_eq⟩
    refine Set.disjoint_left.1 hS_disj hxK ?_
    rw [Set.mem_iInter₂]
    intro φ hφ
    exact congr_fun hx_eq ⟨φ, hφ⟩
  -- Separate `target` from `imgK` via `AbsConvex.exists_mem_polar_norm_apply_gt_one`.
  obtain ⟨L, hL_pol, hL_gt⟩ := himgK_abs.exists_mem_polar_norm_apply_gt_one himgK_ne htarget_not_mem
  let eBasis : S → (S → 𝕜) := fun φ ↦ Pi.single (M := fun _ : S ↦ 𝕜) φ 1
  let c : S → 𝕜 := fun φ ↦ L (eBasis φ)
  have hL_eq : ∀ v : S → 𝕜, L v = ∑ φ : S, c φ * v φ := fun v ↦ by
    have hv : v = ∑ φ : S, v φ • eBasis φ := by
      ext ψ
      simp [eBasis, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let ψ : StrongDual 𝕜 E := ∑ φ : S, c φ • φ.1
  have hψ_K : ∀ x ∈ K, ‖ψ x‖ ≤ 1 := fun x hxK ↦ by
    have hval : ψ x = L (evS x) := by
      rw [hL_eq (evS x)]
      simp [ψ, evS]
    rw [hval]
    exact (StrongDual.mem_polar_iff 𝕜 imgK).1 hL_pol (evS x) ⟨x, hxK, rfl⟩
  have hΦψ : Φ ψ = L target := by
    rw [hL_eq target]
    simp [ψ, target, map_sum, map_smul, smul_eq_mul]
  have hle := hΦ_K ψ hψ_K
  rw [hΦψ] at hle
  exact hL_gt.not_ge hle

end MontelAndSemiReflexivity

/-! ### Part 3: Density of finite-rank operators and the nuclear isomorphism -/

namespace LocallyConvex

section DensityAndIso

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]

/-- **Density of finite-rank operators in `L_β(E, F)`**: if `E` is complete, Hausdorff,
polynormable over `[RCLike 𝕜]` with nuclear strong dual `StrongDual 𝕜 E`, and `F` is polynormable,
then the range of `projectiveTensorToCLM 𝕜 E F` is dense in `E →L[𝕜] F`. -/
theorem denseRange_projectiveTensorToCLM_of_nuclear_strongDual
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)] :
    DenseRange (projectiveTensorToCLM 𝕜 E F) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro T
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [← nhds_translation_add_neg T, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨⟨B, q⟩, ⟨hB, hq⟩, hsubV⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (PolynormableSpace.hasBasis_zero_ball 𝕜 F)).mem_iff.1 hV
  -- Obtain a larger bounded `B₁ ⊇ B` with nuclear linking map `p_{B₁} → p_B`.
  obtain ⟨B₁, hB₁, hsubB, hnuc⟩ := exists_superset_nuclear_strongDualSeminorm hB
  let pB := StrongDual.strongDualSeminorm hB
  let pB₁ := StrongDual.strongDualSeminorm hB₁
  obtain ⟨Φ, ψ, hsum, hrep⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnuc
  -- Represent each `Φ n ∘ pB₁.toLocalCompletion` by a point `x n : E` via semi-reflexivity.
  have hrepE : ∀ n : ℕ, ∃ x : E,
      ∀ φ : StrongDual 𝕜 E, φ x = Φ n (pB₁.toLocalCompletion φ) := fun n ↦ by
    let Λn : StrongDual 𝕜 (StrongDual 𝕜 E) :=
      (Φ n).comp
        { toLinearMap := pB₁.toLocalCompletion
          cont := pB₁.continuous_toLocalCompletion (StrongDual.continuous_strongDualSeminorm hB₁) }
    exact IsNuclearSpace.exists_eval_eq_of_strongDual Λn
  choose x hx using hrepE
  let M : ℝ := ContinuousLinearMap.strongSeminorm hB₁ q hq T
  have hM_nonneg : 0 ≤ M := apply_nonneg _ T
  -- Choose truncation `N` so the nuclear tail `∑'_{k} ‖Φ (k+N)‖ * ‖ψ (k+N)‖ < 1 / (4 * (M + 1))`.
  let δ : ℝ := 1 / (4 * (M + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k, ‖Φ (k + N)‖ * ‖ψ (k + N)‖ < δ := by
    have htend := tendsto_sum_nat_add (fun n ↦ ‖Φ n‖ * ‖ψ n‖)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds hδ_pos))
    exact ⟨N, hN N le_rfl⟩
  -- Approximate `ψ n` for each `n < N` by `φ n ∈ StrongDual 𝕜 E`.
  have happrox : ∀ n : ℕ, ∃ φ : StrongDual 𝕜 E,
      ‖pB.toLocalCompletion φ - ψ n‖ < δ * (1 / 2 : ℝ) ^ (n + 1) / (‖Φ n‖ + 1) := fun n ↦ by
    have hr_pos : 0 < δ * (1 / 2 : ℝ) ^ (n + 1) / (‖Φ n‖ + 1) := by positivity
    obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.1 pB.denseRange_toLocalCompletion (ψ n) _ hr_pos
    rw [dist_eq_norm, norm_sub_rev] at hφ
    exact ⟨φ, hφ⟩
  choose φ hφ using happrox
  let u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F :=
    ∑ n ∈ Finset.range N, ProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F (φ n) (T (x n))
  refine ⟨projectiveTensorToCLM 𝕜 E F u, hVU ?_, ⟨u, rfl⟩⟩
  change projectiveTensorToCLM 𝕜 E F u + -T ∈ V
  refine hsubV fun y hyB ↦ ?_
  rw [Seminorm.mem_ball_zero]
  have hval : (projectiveTensorToCLM 𝕜 E F u + -T) y =
      (∑ n ∈ Finset.range N, φ n y • T (x n)) - T y := by
    simp only [u, map_sum, add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      projectiveTensorToCLM_apply_tmul, sub_eq_add_neg]
  rw [hval]
  have hle : q ((∑ n ∈ Finset.range N, φ n y • T (x n)) - T y) ≤ 1 / 2 := by
    refine Seminorm.le_of_forall_strongDual_le hq fun g hg ↦ ?_
    let ξ : StrongDual 𝕜 E := g.comp T
    have hξ_pB₁ : pB₁ ξ ≤ M :=
      (StrongDual.strongDualSeminorm_le_iff hB₁ hM_nonneg).2 fun z hz ↦
        (hg (T z)).trans (ContinuousLinearMap.apply_le_strongSeminorm hB₁ q hq T hz)
    have hhas : HasSum (fun n ↦ Φ n (pB₁.toLocalCompletion ξ) • ψ n)
        (pB.toLocalCompletion ξ) := by
      simpa only [pB, pB₁, Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
        hrep (pB₁.toLocalCompletion ξ)
    have htail_has : HasSum (fun k ↦ Φ (k + N) (pB₁.toLocalCompletion ξ) • ψ (k + N))
        (pB.toLocalCompletion ξ -
          ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n) :=
      (hasSum_nat_add_iff' N).2 hhas
    have htail_sum : Summable (fun k ↦ ‖Φ (k + N) (pB₁.toLocalCompletion ξ) • ψ (k + N)‖) :=
      (((summable_nat_add_iff N).2 hsum).mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by
          rw [norm_smul]
          calc ‖Φ (k + N) (pB₁.toLocalCompletion ξ)‖ * ‖ψ (k + N)‖
              ≤ (‖Φ (k + N)‖ * ‖pB₁.toLocalCompletion ξ‖) * ‖ψ (k + N)‖ :=
                mul_le_mul_of_nonneg_right ((Φ (k + N)).le_opNorm _) (norm_nonneg _)
            _ ≤ (‖Φ (k + N)‖ * M) * ‖ψ (k + N)‖ := by
                rw [Seminorm.norm_toLocalCompletion]
                gcongr
            _ = ‖Φ (k + N)‖ * ‖ψ (k + N)‖ * M := by ring
    have htail_le : ‖pB.toLocalCompletion ξ -
        ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ ≤ δ * M := by
      calc ‖pB.toLocalCompletion ξ -
              ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖
          = ‖∑' k, Φ (k + N) (pB₁.toLocalCompletion ξ) • ψ (k + N)‖ := by rw [htail_has.tsum_eq]
        _ ≤ ∑' k, ‖Φ (k + N) (pB₁.toLocalCompletion ξ) • ψ (k + N)‖ :=
            norm_tsum_le_tsum_norm htail_sum
        _ ≤ ∑' k, (‖Φ (k + N)‖ * ‖ψ (k + N)‖) * M := by
            refine htail_sum.tsum_le_tsum (fun k ↦ ?_)
              (((summable_nat_add_iff N).2 hsum).mul_right M)
            rw [norm_smul]
            calc ‖Φ (k + N) (pB₁.toLocalCompletion ξ)‖ * ‖ψ (k + N)‖
                ≤ (‖Φ (k + N)‖ * ‖pB₁.toLocalCompletion ξ‖) * ‖ψ (k + N)‖ :=
                  mul_le_mul_of_nonneg_right ((Φ (k + N)).le_opNorm _) (norm_nonneg _)
              _ ≤ (‖Φ (k + N)‖ * M) * ‖ψ (k + N)‖ := by
                  rw [Seminorm.norm_toLocalCompletion]
                  gcongr
              _ = (‖Φ (k + N)‖ * ‖ψ (k + N)‖) * M := by ring
        _ = (∑' k, ‖Φ (k + N)‖ * ‖ψ (k + N)‖) * M := tsum_mul_right
        _ ≤ δ * M := mul_le_mul_of_nonneg_right hN.le hM_nonneg
    have hgeom_sum : Summable (fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ (n + 1)) := by
      simpa only [pow_succ', ← mul_assoc] using
        (summable_nat_add_iff 1).2 ((summable_geometric_two).mul_left δ)
    have hgeom_tsum : ∑' n : ℕ, δ * (1 / 2 : ℝ) ^ (n + 1) = δ := by
      calc ∑' n : ℕ, δ * (1 / 2 : ℝ) ^ (n + 1)
          = δ * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by
              simp only [pow_succ, tsum_mul_left]
        _ = δ := by rw [tsum_mul_right, tsum_geometric_two]; ring
    have hgeom_partial : ∑ n ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ (n + 1) ≤ δ :=
      (hgeom_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq hgeom_tsum
    have happrox_le : ‖∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) •
          pB.toLocalCompletion (φ n) -
        ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ ≤ δ * M := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Finset.range N, (Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n) -
              Φ n (pB₁.toLocalCompletion ξ) • ψ n)‖
          ≤ ∑ n ∈ Finset.range N, ‖Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n) -
              Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, (δ * (1 / 2 : ℝ) ^ (n + 1)) * M := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [← smul_sub, norm_smul]
            have hΦξ : ‖Φ n (pB₁.toLocalCompletion ξ)‖ ≤ ‖Φ n‖ * M := by
              calc ‖Φ n (pB₁.toLocalCompletion ξ)‖
                  ≤ ‖Φ n‖ * ‖pB₁.toLocalCompletion ξ‖ := (Φ n).le_opNorm _
                _ = ‖Φ n‖ * pB₁ ξ := by rw [Seminorm.norm_toLocalCompletion]
                _ ≤ ‖Φ n‖ * M := mul_le_mul_of_nonneg_left hξ_pB₁ (norm_nonneg _)
            have hfrac : ‖Φ n‖ / (‖Φ n‖ + 1) ≤ 1 :=
              (div_le_one (by positivity)).2 (by linarith [norm_nonneg (Φ n)])
            calc ‖Φ n (pB₁.toLocalCompletion ξ)‖ * ‖pB.toLocalCompletion (φ n) - ψ n‖
                ≤ (‖Φ n‖ * M) * (δ * (1 / 2 : ℝ) ^ (n + 1) / (‖Φ n‖ + 1)) :=
                  mul_le_mul hΦξ (hφ n).le (norm_nonneg _) (by positivity)
              _ = (‖Φ n‖ / (‖Φ n‖ + 1)) * ((δ * (1 / 2 : ℝ) ^ (n + 1)) * M) := by ring
              _ ≤ 1 * ((δ * (1 / 2 : ℝ) ^ (n + 1)) * M) :=
                  mul_le_mul_of_nonneg_right hfrac (by positivity)
              _ = (δ * (1 / 2 : ℝ) ^ (n + 1)) * M := one_mul _
        _ = (∑ n ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ (n + 1)) * M := by rw [Finset.sum_mul]
        _ ≤ δ * M := mul_le_mul_of_nonneg_right hgeom_partial hM_nonneg
    -- Rewrite `g ((∑ φ_n y • T x_n) - T y)` as `(∑ ξ(x_n) • φ_n - ξ) y` and bound via `pB`.
    let η : StrongDual 𝕜 E := (∑ n ∈ Finset.range N, ξ (x n) • φ n) - ξ
    have hη_y : g ((∑ n ∈ Finset.range N, φ n y • T (x n)) - T y) = η y := by
      simp only [η, map_sub, map_sum, map_smul, sub_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, smul_eq_mul, ξ, ContinuousLinearMap.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    have hpB_η : pB η ≤ 2 * δ * M := by
      rw [← Seminorm.norm_toLocalCompletion pB]
      have hmap : pB.toLocalCompletion η =
          (∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n)) -
            pB.toLocalCompletion ξ := by
        simp only [η, map_sub, map_sum, LinearMap.map_smul, hx]
      rw [hmap]
      calc ‖(∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n)) -
              pB.toLocalCompletion ξ‖
          ≤ ‖(∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n)) -
              ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ +
            ‖(∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n) -
              pB.toLocalCompletion ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖(∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • pB.toLocalCompletion (φ n)) -
              ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ +
            ‖pB.toLocalCompletion ξ -
              ∑ n ∈ Finset.range N, Φ n (pB₁.toLocalCompletion ξ) • ψ n‖ := by
              congr 1
              exact norm_sub_rev _ _
        _ ≤ δ * M + δ * M := add_le_add happrox_le htail_le
        _ = 2 * δ * M := by ring
    have hbound : 2 * δ * M ≤ 1 / 2 := by
      have hM1 : 0 < M + 1 := by linarith
      have hle' : 2 * δ * M ≤ 2 * δ * (M + 1) := by nlinarith
      have heq : 2 * δ * (M + 1) = 1 / 2 := by
        dsimp only [δ]
        field_simp [hM1.ne']
        ring
      linarith
    rw [hη_y]
    exact (StrongDual.norm_apply_le_strongDualSeminorm hB η hyB).trans (hpB_η.trans hbound)
  linarith

end DensityAndIso

section Surjectivity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]
  [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F]
  [CompleteSpace (E →L[𝕜] F)]

/-- Surjectivity of `completedProjectiveTensorToCLM 𝕜 E F` when `E` is complete Hausdorff
polynormable with nuclear strong dual and `E →L[𝕜] F` is complete. -/
theorem surjective_completedProjectiveTensorToCLM :
    Function.Surjective (completedProjectiveTensorToCLM 𝕜 E F) := by
  have hclosed : IsClosed (Set.range (completedProjectiveTensorToCLM 𝕜 E F)) :=
    isClosed_range_completedProjectiveTensorToCLM
  have hdense : Dense (Set.range (completedProjectiveTensorToCLM 𝕜 E F)) := by
    refine denseRange_projectiveTensorToCLM_of_nuclear_strongDual.mono ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨u, completedProjectiveTensorToCLM_coe u⟩
  rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

end Surjectivity

section MainIso

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]
  [BarrelledSpace 𝕜 E] [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)] [CompleteSpace (StrongDual 𝕜 E)]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F]
  [CompleteSpace F]

variable (𝕜 E F) in
/-- **Nuclear Dual Tensor Isomorphism**: if `E` is complete, Hausdorff, barrelled, and
polynormable over `[RCLike 𝕜]` with complete nuclear strong dual `StrongDual 𝕜 E`, and `F` is
complete, Hausdorff, and polynormable with uniformly continuous scalar multiplication, then
`completedProjectiveTensorToCLM 𝕜 E F` is a topological linear isomorphism
`CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`. -/
noncomputable def completedProjectiveTensorEquivCLM :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F) := by
  have : CompleteSpace (E →L[𝕜] F) :=
    ContinuousLinearMap.completeSpace_of_barrelled_complete_strongDual
  let f := completedProjectiveTensorToCLM 𝕜 E F
  have hf_emb : IsUniformEmbedding f := isUniformEmbedding_completedProjectiveTensorToCLM
  have hf_bij : Function.Bijective f :=
    ⟨hf_emb.injective, surjective_completedProjectiveTensorToCLM⟩
  let eLin : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃ₗ[𝕜] (E →L[𝕜] F) :=
    LinearEquiv.ofBijective f.toLinearMap hf_bij
  let eHomeo : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃ₜ (E →L[𝕜] F) :=
    eLin.toEquiv.toHomeomorphOfIsInducing hf_emb.isEmbedding.isInducing
  exact
    { toLinearEquiv := eLin
      continuous_toFun := eHomeo.continuous_toFun
      continuous_invFun := eHomeo.continuous_invFun }

/-- The underlying continuous linear map of `completedProjectiveTensorEquivCLM 𝕜 E F` is
`completedProjectiveTensorToCLM 𝕜 E F`. -/
@[simp, grind =]
theorem completedProjectiveTensorEquivCLM_toContinuousLinearMap [CompleteSpace (E →L[𝕜] F)] :
    (completedProjectiveTensorEquivCLM 𝕜 E F).toContinuousLinearMap =
      completedProjectiveTensorToCLM 𝕜 E F := by
  ext u
  rfl

/-- Evaluation of `completedProjectiveTensorEquivCLM 𝕜 E F` on an algebraic projective tensor. -/
@[simp, grind =]
theorem completedProjectiveTensorEquivCLM_coe (u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    completedProjectiveTensorEquivCLM 𝕜 E F u = projectiveTensorToCLM 𝕜 E F u := by
  have : CompleteSpace (E →L[𝕜] F) :=
    ContinuousLinearMap.completeSpace_of_barrelled_complete_strongDual
  exact completedProjectiveTensorToCLM_coe u

/-- Evaluation of `completedProjectiveTensorEquivCLM 𝕜 E F` on a pure tensor `φ ⊗ₜ y`. -/
@[grind =]
theorem completedProjectiveTensorEquivCLM_tmul (φ : StrongDual 𝕜 E) (y : F) :
    completedProjectiveTensorEquivCLM 𝕜 E F
        (CompletedProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  have : CompleteSpace (E →L[𝕜] F) :=
    ContinuousLinearMap.completeSpace_of_barrelled_complete_strongDual
  exact completedProjectiveTensorToCLM_tmul φ y

end MainIso

/-! ### Nontrivial witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- Positive nontrivial witness: all hypotheses of `completedProjectiveTensorEquivCLM` are
jointly satisfied on `E = F = EuclideanSpace ℂ (Fin 2)`, and the resulting topological linear
isomorphism sends the pure tensor of the first coordinate functional and first basis vector to a
nonzero rank-one operator. -/
theorem completedProjectiveTensorEquivCLM_euclideanSpace_complex_fin_two_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    have : IsNuclearSpace ℂ (StrongDual ℂ E) := IsNuclearSpace.of_finiteDimensional
    Nontrivial (E →L[ℂ] E) ∧
      ∃ (e : CompletedProjectiveTensor ℂ (StrongDual ℂ E) E ≃L[ℂ] (E →L[ℂ] E))
        (u : CompletedProjectiveTensor ℂ (StrongDual ℂ E) E),
        e u ≠ 0 := by
  let E := EuclideanSpace ℂ (Fin 2)
  have : IsNuclearSpace ℂ (StrongDual ℂ E) := IsNuclearSpace.of_finiteDimensional
  let e : CompletedProjectiveTensor ℂ (StrongDual ℂ E) E ≃L[ℂ] (E →L[ℂ] E) :=
    completedProjectiveTensorEquivCLM ℂ E E
  let v₀ : E := WithLp.toLp 2 ![1, 0]
  let φ₀ : StrongDual ℂ E := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
  let u : CompletedProjectiveTensor ℂ (StrongDual ℂ E) E :=
    CompletedProjectiveTensor.tmul ℂ (StrongDual ℂ E) E φ₀ v₀
  have hne : e u ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 v₀
    rw [completedProjectiveTensorEquivCLM_tmul, ContinuousLinearMap.smulRight_apply,
      zero_apply] at hval
    have h0' := congr_arg (fun z : E ↦ z.ofLp 0) hval
    have hφ : φ₀ v₀ = (1 : ℂ) := rfl
    have hv : v₀.ofLp 0 = (1 : ℂ) := rfl
    change φ₀ v₀ * v₀.ofLp 0 = 0 at h0'
    rw [hφ, hv, mul_one] at h0'
    exact one_ne_zero h0'
  exact ⟨⟨⟨e u, 0, hne⟩⟩, e, u, hne⟩

end Witness

end LocallyConvex
