/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import TauCeti.Analysis.Normed.Operator.Nuclear

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Analysis.Normed.Module.TensorProduct.Approximable

/-!
# Strong Operator Seminorms, Completeness, and Projective Tensor Maps

This module develops the locally convex strong-topology infrastructure for spaces of continuous
linear operators `E →L[𝕜] F` and strong duals `StrongDual 𝕜 E`, together with the canonical
continuous linear map `E'_β ⊗_π F → L_β(E, F)` and its completion extension
`E'_β ⊗̂_π F → L_β(E, F)`.

## Main declarations

- `ContinuousLinearMap.strongSeminorm`, `ContinuousLinearMap.withSeminorms_strongSeminorm`:
  strong operator seminorms `T ↦ sup_{x ∈ B} q (T x)` generating the topology of bounded
  convergence on `E →L[𝕜] F`.
- `StrongDual.strongDualSeminorm`, `StrongDual.withSeminorms_strongDualSeminorm`,
  `StrongDual.strongDualSeminorm_closedBall_eq_norm`: strong dual seminorms and coincidence with
  the dual operator norm on normed spaces.
- `Seminorm.exists_strongDual_le_and_apply_eq`, `Seminorm.le_of_forall_strongDual_le`:
  Hahn–Banach dual realization of continuous seminorms over `[RCLike 𝕜]`.
- `ContinuousLinearMap.completeSpace_of_barrelled_complete_strongDual`: completeness of
  `E →L[𝕜] F` when `E` is barrelled, `F` is complete Hausdorff polynormable, and `StrongDual 𝕜 E`
  is complete.
- `LocallyConvex.projectiveTensorToCLM`,
  `LocallyConvex.strongSeminorm_projectiveTensorToCLM_eq_injectiveTensor`:
  the canonical continuous linear map `E'_β ⊗_π F → L_β(E, F)` and its exact injective
  cross-seminorm identity.
- `LocallyConvex.completedProjectiveTensorToCLM`,
  `LocallyConvex.completedProjectiveTensorToCLM_unique`:
  the unique continuous linear extension `E'_β ⊗̂_π F → L_β(E, F)`.
- `LocallyConvex.projectiveTensorEquivTauCeti`,
  `LocallyConvex.completedProjectiveTensorEquivTauCeti`,
  `LocallyConvex.completedProjectiveTensorToCLM_eq_tauCeti`,
  `LocallyConvex.range_completedProjectiveTensorToCLM_eq_nuclearOperators`:
  equivalence with `TauCeti`'s normed projective tensor product and identification of the range
  in the Banach setting with `TauCeti.nuclearOperators 𝕜 E F`.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped NNReal Pointwise TensorProduct Uniformity

/-! ### Strong seminorms on `E →L[𝕜] F` and `StrongDual 𝕜 E` -/

namespace ContinuousLinearMap

section StrongSeminorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

omit [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] in
private lemma bddAbove_image_apply_of_isVonNBounded
    {B : Set E} (hB : IsVonNBounded 𝕜 B) (q : Seminorm 𝕜 F) (hq : Continuous q)
    (T : E →L[𝕜] F) : BddAbove ((fun x ↦ q (T x)) '' B) := by
  have hV : q.ball 0 1 ∈ 𝓝 (0 : F) := by
    rw [Seminorm.ball_zero_eq_preimage_ball]
    exact hq.continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨r, hr, habs⟩ := ((hB.image T) hV).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨x, hxB, rfl⟩
  obtain ⟨y, hy, hxy⟩ := habs c hc.le ⟨x, hxB, rfl⟩
  rw [Seminorm.mem_ball_zero] at hy
  dsimp only at hxy ⊢
  rw [← hxy, map_smul_eq_mul]
  exact mul_le_of_le_one_right (norm_nonneg c) hy.le

/-- The strong operator seminorm `T ↦ sup_{x ∈ B} q (T x)` on `E →L[𝕜] F` associated to a
von Neumann bounded subset `B ⊆ E` and a continuous seminorm `q` on `F`. -/
noncomputable def strongSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) : Seminorm 𝕜 (E →L[𝕜] F) where
  toFun T := sSup ((fun x ↦ q (T x)) '' B)
  map_zero' := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, _, rfl⟩
        simp
      · obtain ⟨x, hx⟩ := hne
        exact (apply_nonneg q (0 : F)).trans <|
          le_csSup (bddAbove_image_apply_of_isVonNBounded hB q hq 0) ⟨x, hx, by simp⟩
  add_le' S T := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hS : q (S x) ≤ sSup ((fun x ↦ q (S x)) '' B) :=
        le_csSup (bddAbove_image_apply_of_isVonNBounded hB q hq S) ⟨x, hx, rfl⟩
      have hT : q (T x) ≤ sSup ((fun x ↦ q (T x)) '' B) :=
        le_csSup (bddAbove_image_apply_of_isVonNBounded hB q hq T) ⟨x, hx, rfl⟩
      exact (map_add_le_add q (S x) (T x)).trans (add_le_add hS hT)
  neg' T := by
    congr 1
    ext r
    simp [map_neg_eq_map]
  smul' c T := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · have himg : (fun x ↦ q ((c • T) x)) '' B =
          ‖c‖ • ((fun x ↦ q (T x)) '' B) := by
        ext r
        simp [Set.mem_smul_set, smul_eq_mul, map_smul_eq_mul]
      rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c)]
      rfl

/-- Definitional formula for `ContinuousLinearMap.strongSeminorm`. -/
theorem strongSeminorm_def {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) (T : E →L[𝕜] F) :
    strongSeminorm hB q hq T = sSup ((fun x ↦ q (T x)) '' B) := rfl

/-- The strong operator seminorm over the empty set vanishes identically. -/
@[simp]
theorem strongSeminorm_empty (q : Seminorm 𝕜 F) (hq : Continuous q) :
    strongSeminorm (E := E) (isVonNBounded_empty 𝕜 E) q hq = 0 := by
  ext T
  simp [strongSeminorm_def]

/-- Pointwise evaluation bound `q (T x) ≤ strongSeminorm hB q hq T` for `x ∈ B`. -/
theorem apply_le_strongSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) (T : E →L[𝕜] F) {x : E} (hx : x ∈ B) :
    q (T x) ≤ strongSeminorm hB q hq T :=
  le_csSup (bddAbove_image_apply_of_isVonNBounded hB q hq T) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `ContinuousLinearMap.strongSeminorm` for `0 ≤ r`. -/
theorem strongSeminorm_le_iff {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) {T : E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    strongSeminorm hB q hq T ≤ r ↔ ∀ x ∈ B, q (T x) ≤ r := by
  refine ⟨fun h x hx ↦ (apply_le_strongSeminorm hB q hq T hx).trans h, fun h ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simpa [strongSeminorm_def] using hr
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Monotonicity of `ContinuousLinearMap.strongSeminorm` in both the bounded set and the target
seminorm. -/
theorem strongSeminorm_mono {B₁ B₂ : Set E} (hB₁ : IsVonNBounded 𝕜 B₁) (hB₂ : IsVonNBounded 𝕜 B₂)
    (hsub : B₁ ⊆ B₂) {q₁ q₂ : Seminorm 𝕜 F} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hq : q₁ ≤ q₂) : strongSeminorm hB₁ q₁ hq₁ ≤ strongSeminorm hB₂ q₂ hq₂ := fun T ↦
  (strongSeminorm_le_iff hB₁ q₁ hq₁ (apply_nonneg _ T)).2 fun x hx ↦
    (hq (T x)).trans (apply_le_strongSeminorm hB₂ q₂ hq₂ T (hsub hx))

/-- Every strong operator seminorm is continuous for the topology of bounded convergence. -/
@[fun_prop]
theorem continuous_strongSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) : Continuous (strongSeminorm hB q hq) := by
  refine Seminorm.continuous' (r := 1) ?_
  have hV : q.closedBall 0 1 ∈ 𝓝 (0 : F) := by
    have hball : q.ball 0 1 ∈ 𝓝 (0 : F) := by
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact hq.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    exact Filter.mem_of_superset hball (q.ball_subset_closedBall 0 1)
  refine Filter.mem_of_superset (eventually_nhds_zero_mapsTo hB hV) fun T hT ↦ ?_
  rw [Seminorm.mem_closedBall_zero]
  refine (strongSeminorm_le_iff hB q hq zero_le_one).2 fun x hx ↦ ?_
  simpa [Seminorm.mem_closedBall_zero] using hT hx

/-- The strong operator seminorms `strongSeminorm hB q hq` generate the topology of bounded
convergence on `E →L[𝕜] F` whenever `F` is polynormable over `𝕜`. -/
theorem withSeminorms_strongSeminorm [PolynormableSpace 𝕜 F] :
    WithSeminorms (fun p : {B : Set E // IsVonNBounded 𝕜 B} × {q : Seminorm 𝕜 F // Continuous q} ↦
      strongSeminorm p.1.2 p.2.1 p.2.2) := by
  let fam : SeminormFamily 𝕜 (E →L[𝕜] F)
      ({B : Set E // IsVonNBounded 𝕜 B} × {q : Seminorm 𝕜 F // Continuous q}) :=
    fun p ↦ strongSeminorm p.1.2 p.2.1 p.2.2
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun p ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_strongSeminorm p.1.2 p.2.1 p.2.2).tendsto' 0 0 (map_zero _)
  · obtain ⟨⟨B, q⟩, ⟨hB, hq⟩, hsub⟩ :=
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
        (PolynormableSpace.hasBasis_zero_ball 𝕜 F)).mem_iff.1 hU
    let p₀ : {B : Set E // IsVonNBounded 𝕜 B} × {q : Seminorm 𝕜 F // Continuous q} :=
      (⟨B, hB⟩, ⟨q, hq⟩)
    have hmem : (fam p₀).ball 0 1 ∈ ⨅ p, (𝓝 0).comap (fam p) := by
      refine Filter.mem_iInf_of_mem p₀ ?_
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 zero_lt_one)
    refine Filter.mem_of_superset hmem fun T hT ↦ ?_
    refine hsub fun x hx ↦ ?_
    rw [Seminorm.mem_ball_zero] at hT ⊢
    exact (apply_le_strongSeminorm hB q hq T hx).trans_lt hT

end StrongSeminorm

end ContinuousLinearMap

namespace StrongDual

section StrongDualSeminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The strong dual seminorm `φ ↦ sup_{x ∈ B} ‖φ x‖` on `StrongDual 𝕜 E` associated to a
von Neumann bounded subset `B ⊆ E`. -/
noncomputable def strongDualSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    Seminorm 𝕜 (StrongDual 𝕜 E) :=
  ContinuousLinearMap.strongSeminorm hB (normSeminorm 𝕜 𝕜) continuous_norm

/-- Definitional formula for `StrongDual.strongDualSeminorm`. -/
@[simp, grind =]
theorem strongDualSeminorm_apply {B : Set E} (hB : IsVonNBounded 𝕜 B) (φ : StrongDual 𝕜 E) :
    strongDualSeminorm hB φ = sSup ((fun x ↦ ‖φ x‖) '' B) := rfl

/-- Pointwise evaluation bound `‖φ x‖ ≤ strongDualSeminorm hB φ` for `x ∈ B`. -/
theorem norm_apply_le_strongDualSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (φ : StrongDual 𝕜 E) {x : E} (hx : x ∈ B) :
    ‖φ x‖ ≤ strongDualSeminorm hB φ :=
  ContinuousLinearMap.apply_le_strongSeminorm hB (normSeminorm 𝕜 𝕜) continuous_norm φ hx

/-- Upper-bound characterization of `StrongDual.strongDualSeminorm` for `0 ≤ r`. -/
theorem strongDualSeminorm_le_iff {B : Set E} (hB : IsVonNBounded 𝕜 B)
    {φ : StrongDual 𝕜 E} {r : ℝ} (hr : 0 ≤ r) :
    strongDualSeminorm hB φ ≤ r ↔ ∀ x ∈ B, ‖φ x‖ ≤ r :=
  ContinuousLinearMap.strongSeminorm_le_iff hB (normSeminorm 𝕜 𝕜) continuous_norm hr

/-- Monotonicity of `StrongDual.strongDualSeminorm` with respect to set inclusion. -/
theorem strongDualSeminorm_mono {B₁ B₂ : Set E} (hB₁ : IsVonNBounded 𝕜 B₁)
    (hB₂ : IsVonNBounded 𝕜 B₂) (hsub : B₁ ⊆ B₂) :
    strongDualSeminorm hB₁ ≤ strongDualSeminorm hB₂ :=
  ContinuousLinearMap.strongSeminorm_mono hB₁ hB₂ hsub continuous_norm continuous_norm le_rfl

/-- Every strong dual seminorm is continuous on `StrongDual 𝕜 E`. -/
@[fun_prop]
theorem continuous_strongDualSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    Continuous (strongDualSeminorm hB) :=
  ContinuousLinearMap.continuous_strongSeminorm hB (normSeminorm 𝕜 𝕜) continuous_norm

/-- The strong dual seminorms `strongDualSeminorm hB` generate the strong dual topology on
`StrongDual 𝕜 E`. -/
theorem withSeminorms_strongDualSeminorm :
    WithSeminorms (fun B : {B : Set E // IsVonNBounded 𝕜 B} ↦ strongDualSeminorm B.2) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun B ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_strongDualSeminorm B.2).tendsto' 0 0 (map_zero _)
  · obtain ⟨⟨B, r⟩, ⟨hB, hr⟩, hsub⟩ :=
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
        (Metric.nhds_basis_ball (x := (0 : 𝕜)))).mem_iff.1 hU
    have hmem : (strongDualSeminorm hB).ball 0 r ∈
        ⨅ B : {B : Set E // IsVonNBounded 𝕜 B}, (𝓝 0).comap (strongDualSeminorm B.2) := by
      refine Filter.mem_iInf_of_mem ⟨B, hB⟩ ?_
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hr)
    refine Filter.mem_of_superset hmem fun φ hφ ↦ ?_
    refine hsub fun x hx ↦ ?_
    rw [Seminorm.mem_ball_zero] at hφ
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_apply_le_strongDualSeminorm hB φ hx).trans_lt hφ

end StrongDualSeminorm

/-- For a normed space `E` over a densely normed field `𝕜` (in particular `[RCLike 𝕜]`), the strong
dual seminorm on the closed unit ball equals the dual operator norm
`‖φ‖ = sup_{‖x‖ ≤ 1} ‖φ x‖`. -/
theorem strongDualSeminorm_closedBall_eq_norm {𝕜 E : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    strongDualSeminorm (NormedSpace.isVonNBounded_closedBall 𝕜 E 1) =
      normSeminorm 𝕜 (StrongDual 𝕜 E) := by
  ext φ
  simpa [strongDualSeminorm_apply] using φ.sSup_unitClosedBall_eq_norm

end StrongDual

/-! ### Hahn–Banach dual realization of continuous seminorms -/

namespace Seminorm

section HahnBanach

variable {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Every continuous seminorm `q` on a topological vector space over `[RCLike 𝕜]` is attained at
each point `y` by a `q`-contractive continuous linear functional `ψ : StrongDual 𝕜 F`. -/
theorem exists_strongDual_le_and_apply_eq {q : Seminorm 𝕜 F} (hq : Continuous q) (y : F) :
    ∃ ψ : StrongDual 𝕜 F, (∀ z, ‖ψ z‖ ≤ q z) ∧ ψ y = (q y : 𝕜) := by
  obtain ⟨g, hg_norm, hgy⟩ := exists_dual_vector'' 𝕜 (q.toPre y)
  let toPreL : F →L[𝕜] q.Pre := ⟨q.toPre.toLinearMap, q.continuous_toPre hq⟩
  refine ⟨g.comp toPreL, fun z ↦ ?_, ?_⟩
  · calc ‖(g.comp toPreL) z‖ = ‖g (q.toPre z)‖ := rfl
      _ ≤ ‖g‖ * ‖q.toPre z‖ := g.le_opNorm _
      _ ≤ 1 * q z := by
        rw [Seminorm.norm_toPre]
        exact mul_le_mul_of_nonneg_right hg_norm (apply_nonneg q z)
      _ = q z := one_mul _
  · simpa [toPreL, Seminorm.norm_toPre] using hgy

/-- Dual characterization of upper bounds for a continuous seminorm `q` over `[RCLike 𝕜]`. -/
theorem le_of_forall_strongDual_le {q : Seminorm 𝕜 F} (hq : Continuous q) {y : F} {r : ℝ}
    (h : ∀ ψ : StrongDual 𝕜 F, (∀ z, ‖ψ z‖ ≤ q z) → ‖ψ y‖ ≤ r) : q y ≤ r := by
  obtain ⟨ψ, hψ_le, hψ_eq⟩ := exists_strongDual_le_and_apply_eq hq y
  have hnorm : ‖ψ y‖ = q y := by
    rw [hψ_eq, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q y)]
  exact hnorm ▸ h ψ hψ_le

end HahnBanach

end Seminorm

/-! ### Completeness of `L_β(E, F)` under barrelledness and dual completeness -/

namespace ContinuousLinearMap

section Completeness

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [PolynormableSpace 𝕜 F] [T2Space F] [CompleteSpace F]

/-- **Completeness of `L_β(E, F)`**: if `E` is barrelled, `F` is a complete Hausdorff polynormable
space over `[RCLike 𝕜]`, and `StrongDual 𝕜 E` is complete, then `E →L[𝕜] F` with the topology of
bounded convergence is complete. -/
theorem completeSpace_of_barrelled_complete_strongDual [CompleteSpace (StrongDual 𝕜 E)] :
    CompleteSpace (E →L[𝕜] F) := by
  refine CompleteSpace.mk fun {ℱ} hℱ ↦ ?_
  have hne : ℱ.NeBot := hℱ.1
  -- Pointwise limits in the complete space `F`.
  have hpt : ∀ x : E, ∃ y : F, Tendsto (fun T : E →L[𝕜] F ↦ T x) ℱ (𝓝 y) := fun x ↦ by
    let evx : (E →L[𝕜] F) →+ F :=
      { toFun := fun T ↦ T x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have huc : UniformContinuous evx :=
      uniformContinuous_of_continuousAt_zero evx (continuous_eval_const x).continuousAt
    exact CompleteSpace.complete (hℱ.map huc)
  choose f hf using hpt
  -- Linearity of the pointwise limit `f`.
  let T₀ : E →ₗ[𝕜] F :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (hf (x + y))
        (by simpa [map_add] using (hf x).add (hf y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hf (c • x))
        (by simpa [map_smul] using (hf x).const_smul c) }
  -- Continuity of `q ∘ T₀` for every continuous seminorm `q` on `F`, hence continuity of `T₀`.
  have hT₀_cont : Continuous T₀ := by
    refine continuous_of_continuousAt_zero T₀ ?_
    rw [ContinuousAt, map_zero, (PolynormableSpace.hasBasis_zero_ball 𝕜 F).tendsto_right_iff]
    intro q hq
    let H := {ψ : StrongDual 𝕜 F // ∀ y : F, ‖ψ y‖ ≤ q y}
    have hdual : ∀ ψ : H, ∃ φ : StrongDual 𝕜 E,
        Tendsto (fun T : E →L[𝕜] F ↦ ψ.1.comp T) ℱ (𝓝 φ) := fun ψ ↦
      CompleteSpace.complete (hℱ.map (ContinuousLinearMap.postcomp E ψ.1).uniformContinuous)
    choose φ hφ using hdual
    have hφ_eq : ∀ (ψ : H) (x : E), φ ψ x = ψ.1 (T₀ x) := fun ψ x ↦ by
      have h1 : Tendsto (fun T : E →L[𝕜] F ↦ ψ.1 (T x)) ℱ (𝓝 (φ ψ x)) :=
        ((continuous_eval_const x).tendsto (φ ψ)).comp (hφ ψ)
      have h2 : Tendsto (fun T : E →L[𝕜] F ↦ ψ.1 (T x)) ℱ (𝓝 (ψ.1 (T₀ x))) :=
        (ψ.1.continuous.tendsto (f x)).comp (hf x)
      exact tendsto_nhds_unique h1 h2
    have hbdd : BddAbove (range fun ψ : H ↦ (φ ψ).toLinearMap.toSeminorm) := by
      rw [Seminorm.bddAbove_range_iff]
      intro x
      refine ⟨q (T₀ x), ?_⟩
      rintro _ ⟨ψ, rfl⟩
      change ‖φ ψ x‖ ≤ q (T₀ x)
      rw [hφ_eq ψ x]
      exact ψ.2 (T₀ x)
    have hsup_eq : q.comp T₀ = ⨆ ψ : H, (φ ψ).toLinearMap.toSeminorm := by
      ext x
      rw [Seminorm.iSup_apply hbdd]
      have hneH : Nonempty H := ⟨⟨0, fun y ↦ by simp [apply_nonneg]⟩⟩
      have hbddx : BddAbove (range fun ψ : H ↦ ((φ ψ).toLinearMap.toSeminorm) x) :=
        (Seminorm.bddAbove_range_iff.1 hbdd) x
      refine le_antisymm ?_ ?_
      · obtain ⟨ψ, hψ_le, hψ_eq⟩ := Seminorm.exists_strongDual_le_and_apply_eq hq (T₀ x)
        have hval : ((φ ⟨ψ, hψ_le⟩).toLinearMap.toSeminorm) x = q (T₀ x) := by
          change ‖φ ⟨ψ, hψ_le⟩ x‖ = q (T₀ x)
          rw [hφ_eq ⟨ψ, hψ_le⟩ x, hψ_eq, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q _)]
        exact hval ▸ le_ciSup hbddx ⟨ψ, hψ_le⟩
      · refine ciSup_le fun ψ ↦ ?_
        change ‖φ ψ x‖ ≤ q (T₀ x)
        rw [hφ_eq ψ x]
        exact ψ.2 (T₀ x)
    have hcomp_cont : Continuous (q.comp T₀) := by
      rw [hsup_eq]
      have hci := Seminorm.continuous_iSup (fun ψ : H ↦ (φ ψ).toLinearMap.toSeminorm)
        (fun ψ ↦ continuous_norm.comp (φ ψ).continuous) hbdd
      rwa [Seminorm.coe_iSup_eq hbdd]
    have hpre : (q.comp T₀).ball 0 1 ∈ 𝓝 (0 : E) := by
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact hcomp_cont.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    simpa [Seminorm.mem_ball_zero] using hx
  -- Bundle `T₀` as a continuous linear map and verify uniform convergence on bounded sets.
  let T₀L : E →L[𝕜] F := ⟨T₀, hT₀_cont⟩
  refine ⟨T₀L, ?_⟩
  rw [← nhds_translation_add_neg T₀L, ← Filter.tendsto_iff_comap]
  intro U hU
  obtain ⟨⟨B, q⟩, ⟨hB, hq⟩, hsub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (PolynormableSpace.hasBasis_zero_ball 𝕜 F)).mem_iff.1 hU
  let W : Set ((E →L[𝕜] F) × (E →L[𝕜] F)) :=
    {p | ∀ x ∈ B, q ((p.2 - p.1) x) < 1 / 2}
  have hW_mem : W ∈ 𝓤 (E →L[𝕜] F) := by
    rw [uniformity_eq_comap_nhds_zero (E →L[𝕜] F)]
    refine Filter.mem_comap.2 ⟨{S | ∀ x ∈ B, q (S x) < 1 / 2}, ?_, fun p hp ↦ hp⟩
    have hball : q.ball 0 (1 / 2) ∈ 𝓝 (0 : F) := by
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact hq.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    refine Filter.mem_of_superset (eventually_nhds_zero_mapsTo (σ := RingHom.id 𝕜) hB hball) ?_
    intro S hS x hx
    simpa [Seminorm.mem_ball_zero] using hS hx
  obtain ⟨A, hA_mem, hAW⟩ := Filter.mem_prod_self_iff.1 (hℱ.2 hW_mem)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hA_mem fun S hSA ↦ ?_
  change S + (-T₀L) ∈ U
  refine hsub fun x hxB ↦ ?_
  rw [Seminorm.mem_ball_zero]
  have hle : q ((S + -T₀L) x) ≤ 1 / 2 := by
    have htend : Tendsto (fun T : E →L[𝕜] F ↦ q (S x - T x)) ℱ (𝓝 (q (S x - T₀L x))) :=
      (hq.comp (continuous_const.sub continuous_id)).tendsto (f x) |>.comp (hf x)
    have hev : ∀ᶠ T in ℱ, q (S x - T x) ≤ 1 / 2 := by
      filter_upwards [hA_mem] with T hTA
      have hlt : q ((T - S) x) < 1 / 2 := hAW (Set.mk_mem_prod hSA hTA) x hxB
      have hneg : q (S x - T x) = q ((T - S) x) := by
        simpa [sub_eq_add_neg, add_comm] using map_neg_eq_map q ((T - S) x)
      exact hneg ▸ hlt.le
    simpa [add_apply, neg_apply, sub_eq_add_neg] using le_of_tendsto htend hev
  linarith

end Completeness

end ContinuousLinearMap

/-! ### Canonical map `E'_β ⊗_π F → L_β(E, F)` and its completion extension -/

namespace LocallyConvex

section CanonicalMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

/-- Bilinear rank-one operator map `E' →ₗ[𝕜] F →ₗ[𝕜] (E →L[𝕜] F)` over general topological vector
spaces. -/
def smulRightBil : StrongDual 𝕜 E →ₗ[𝕜] F →ₗ[𝕜] (E →L[𝕜] F) where
  toFun φ := ContinuousLinearMap.smulRightₗ φ
  map_add' φ₁ φ₂ := by
    ext y x
    simp [add_smul]
  map_smul' c φ := by
    ext y x
    simp [smul_smul]

@[simp, grind =]
theorem smulRightBil_apply (φ : StrongDual 𝕜 E) (y : F) :
    smulRightBil φ y = φ.smulRight y := rfl

/-- Algebraic linear map `E' ⊗[𝕜] F →ₗ[𝕜] (E →L[𝕜] F)` sending `φ ⊗ₜ y` to `φ.smulRight y`. -/
noncomputable def tensorToCLMLinear : StrongDual 𝕜 E ⊗[𝕜] F →ₗ[𝕜] (E →L[𝕜] F) :=
  TensorProduct.lift smulRightBil

@[simp, grind =]
theorem tensorToCLMLinear_tmul (φ : StrongDual 𝕜 E) (y : F) :
    tensorToCLMLinear (φ ⊗ₜ[𝕜] y) = φ.smulRight y := by
  simp [tensorToCLMLinear]

/-- Strong seminorm estimate on pure tensors `φ ⊗ₜ y`. -/
theorem strongSeminorm_smulRight_le {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) (φ : StrongDual 𝕜 E) (y : F) :
    ContinuousLinearMap.strongSeminorm hB q hq (φ.smulRight y) ≤
      StrongDual.strongDualSeminorm hB φ * q y := by
  refine (ContinuousLinearMap.strongSeminorm_le_iff hB q hq
    (mul_nonneg (apply_nonneg _ φ) (apply_nonneg q y))).2 fun x hx ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (StrongDual.norm_apply_le_strongDualSeminorm hB φ hx) (apply_nonneg q y)

/-- Strong seminorm estimate on algebraic tensors via the projective cross-seminorm. -/
theorem strongSeminorm_tensorToCLMLinear_le {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) (u : StrongDual 𝕜 E ⊗[𝕜] F) :
    ContinuousLinearMap.strongSeminorm hB q hq (tensorToCLMLinear u) ≤
      ((StrongDual.strongDualSeminorm hB).projectiveTensor q) u := by
  simpa only [tensorToCLMLinear, one_mul] using
    Seminorm.apply_lift_le_mul_projectiveTensor (StrongDual.strongDualSeminorm hB) q
      (ContinuousLinearMap.strongSeminorm hB q hq) smulRightBil
      (C := 1) (fun φ y ↦ by
        simpa only [smulRightBil_apply, one_mul] using strongSeminorm_smulRight_le hB q hq φ y) u

variable (𝕜 E F) in
/-- **Canonical continuous linear map `E'_β ⊗_π F → L_β(E, F)`** sending `φ ⊗ₜ y` to the rank-one
operator `x ↦ φ x • y`. -/
noncomputable def projectiveTensorToCLM [PolynormableSpace 𝕜 F] :
    ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F) where
  toLinearMap := tensorToCLMLinear.comp (ProjectiveTensor.equiv 𝕜 (StrongDual 𝕜 E) F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      ContinuousLinearMap.withSeminorms_strongSeminorm _ fun ⟨⟨B, hB⟩, ⟨q, hq⟩⟩ ↦ ?_
    refine ⟨{(⟨StrongDual.strongDualSeminorm hB, StrongDual.continuous_strongDualSeminorm hB⟩,
      ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact strongSeminorm_tensorToCLMLinear_le hB q hq u.toTensorProduct

/-- Value of `LocallyConvex.projectiveTensorToCLM` on a pure tensor. -/
@[grind =]
theorem projectiveTensorToCLM_tmul [PolynormableSpace 𝕜 F] (φ : StrongDual 𝕜 E) (y : F) :
    projectiveTensorToCLM 𝕜 E F (ProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  simp [projectiveTensorToCLM]

/-- Pointwise evaluation of `LocallyConvex.projectiveTensorToCLM` on a pure tensor. -/
@[grind =]
theorem projectiveTensorToCLM_apply_tmul [PolynormableSpace 𝕜 F]
    (φ : StrongDual 𝕜 E) (y : F) (x : E) :
    projectiveTensorToCLM 𝕜 E F (ProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y) x =
      φ x • y := by
  rw [projectiveTensorToCLM_tmul, ContinuousLinearMap.smulRight_apply]

/-- Strong seminorm estimate for `LocallyConvex.projectiveTensorToCLM`. -/
theorem strongSeminorm_projectiveTensorToCLM_le [PolynormableSpace 𝕜 F]
    {B : Set E} (hB : IsVonNBounded 𝕜 B) (q : Seminorm 𝕜 F) (hq : Continuous q)
    (u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    ContinuousLinearMap.strongSeminorm hB q hq (projectiveTensorToCLM 𝕜 E F u) ≤
      ProjectiveTensor.seminorm (StrongDual.strongDualSeminorm hB) q u :=
  strongSeminorm_tensorToCLMLinear_le hB q hq u.toTensorProduct

end CanonicalMap

section InjectiveIdentity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

private lemma apply_contractStrongDual_congr_eq {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (hq : Continuous q) (u : StrongDual 𝕜 E ⊗[𝕜] F)
    (Φ : StrongDual 𝕜 (StrongDual.strongDualSeminorm hB).Pre) (g : StrongDual 𝕜 q.Pre) :
    g (TensorProduct.contractStrongDual 𝕜 (StrongDual.strongDualSeminorm hB).Pre q.Pre
      (TensorProduct.congr (StrongDual.strongDualSeminorm hB).toPre q.toPre u) Φ) =
      Φ ((StrongDual.strongDualSeminorm hB).toPre
        ((g.comp ⟨q.toPre.toLinearMap, q.continuous_toPre hq⟩).comp (tensorToCLMLinear u))) := by
  let gF : StrongDual 𝕜 F := g.comp ⟨q.toPre.toLinearMap, q.continuous_toPre hq⟩
  induction u with
  | tmul φ y =>
    have hcomp : gF.comp (φ.smulRight y) = (g (q.toPre y)) • φ := by
      ext x
      simp [gF, mul_comm]
    simp [gF, hcomp, mul_comm]
  | add u v hu hv =>
    simp [map_add, ContinuousLinearMap.comp_add, hu, hv]

private lemma toPre_tensorToCLMLinear_apply_eq {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (q : Seminorm 𝕜 F) (u : StrongDual 𝕜 E ⊗[𝕜] F) {x : E} (hx : x ∈ B) :
    q.toPre (tensorToCLMLinear u x) =
      TensorProduct.contractStrongDual 𝕜 (StrongDual.strongDualSeminorm hB).Pre q.Pre
        (TensorProduct.congr (StrongDual.strongDualSeminorm hB).toPre q.toPre u)
        (LinearMap.mkContinuous
          { toFun := fun φ ↦ φ.toCarrier x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun φ ↦ by
            change ‖φ.toCarrier x‖ ≤ 1 * (StrongDual.strongDualSeminorm hB) φ.toCarrier
            rw [one_mul]
            exact StrongDual.norm_apply_le_strongDualSeminorm hB φ.toCarrier hx) := by
  induction u with
  | tmul φ y => simp
  | add u v hu hv => simp [map_add, hu, hv]

/-- **Exact injective cross-seminorm identity**: over `[RCLike 𝕜]`, for every bounded `B ⊆ E` and
continuous seminorm `q` on `F`, the strong operator seminorm of `projectiveTensorToCLM u` equals
the injective cross-seminorm `((strongDualSeminorm hB).injectiveTensor q) u.toTensorProduct`. -/
theorem strongSeminorm_projectiveTensorToCLM_eq_injectiveTensor [PolynormableSpace 𝕜 F]
    {B : Set E} (hB : IsVonNBounded 𝕜 B) (q : Seminorm 𝕜 F) (hq : Continuous q)
    (u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    ContinuousLinearMap.strongSeminorm hB q hq (projectiveTensorToCLM 𝕜 E F u) =
      ((StrongDual.strongDualSeminorm hB).injectiveTensor q) u.toTensorProduct := by
  let p := StrongDual.strongDualSeminorm hB
  let z := u.toTensorProduct
  change ContinuousLinearMap.strongSeminorm hB q hq (tensorToCLMLinear z) =
    (p.injectiveTensor q) z
  refine le_antisymm ?_ ?_
  · refine (ContinuousLinearMap.strongSeminorm_le_iff hB q hq (apply_nonneg _ z)).2 fun x hx ↦ ?_
    let ev : StrongDual 𝕜 p.Pre := LinearMap.mkContinuous
      { toFun := fun φ ↦ φ.toCarrier x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun φ ↦ by
        change ‖φ.toCarrier x‖ ≤ 1 * p φ.toCarrier
        rw [one_mul]
        exact StrongDual.norm_apply_le_strongDualSeminorm hB φ.toCarrier hx
    have hev_norm : ‖ev‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    rw [← Seminorm.norm_toPre q, toPre_tensorToCLMLinear_apply_eq hB q z hx]
    calc ‖TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z) ev‖
        ≤ TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre
            (TensorProduct.congr p.toPre q.toPre z) * ‖ev‖ :=
          TensorProduct.norm_contractStrongDual_apply_le _ ev
      _ ≤ (p.injectiveTensor q) z * 1 := by
        rw [Seminorm.injectiveTensor_def]
        exact mul_le_mul_of_nonneg_left hev_norm (apply_nonneg _ _)
      _ = (p.injectiveTensor q) z := mul_one _
  · rw [Seminorm.injectiveTensor_def]
    refine (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one
      (apply_nonneg (ContinuousLinearMap.strongSeminorm hB q hq) _)).2 fun Φ g hΦ hg ↦ ?_
    rw [apply_contractStrongDual_congr_eq hB q hq z Φ g]
    let gF : StrongDual 𝕜 F := g.comp ⟨q.toPre.toLinearMap, q.continuous_toPre hq⟩
    have hgF_le : ∀ y : F, ‖gF y‖ ≤ q y := fun y ↦ by
      calc ‖g (q.toPre y)‖ ≤ ‖g‖ * ‖q.toPre y‖ := g.le_opNorm _
        _ ≤ 1 * q y := by
          rw [Seminorm.norm_toPre]
          exact mul_le_mul_of_nonneg_right hg (apply_nonneg q y)
        _ = q y := one_mul _
    have hp_le : p (gF.comp (tensorToCLMLinear z)) ≤
        ContinuousLinearMap.strongSeminorm hB q hq (tensorToCLMLinear z) :=
      (StrongDual.strongDualSeminorm_le_iff hB (apply_nonneg _ _)).2 fun x hx ↦
        (hgF_le (tensorToCLMLinear z x)).trans
          (ContinuousLinearMap.apply_le_strongSeminorm hB q hq (tensorToCLMLinear z) hx)
    calc ‖Φ (p.toPre (gF.comp (tensorToCLMLinear z)))‖
        ≤ ‖Φ‖ * ‖p.toPre (gF.comp (tensorToCLMLinear z))‖ := Φ.le_opNorm _
      _ ≤ 1 * ContinuousLinearMap.strongSeminorm hB q hq (tensorToCLMLinear z) := by
        rw [Seminorm.norm_toPre]
        exact mul_le_mul hΦ hp_le (apply_nonneg p _) zero_le_one
      _ = ContinuousLinearMap.strongSeminorm hB q hq (tensorToCLMLinear z) := one_mul _

end InjectiveIdentity

section CompletedMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F] [CompleteSpace (E →L[𝕜] F)]

variable (𝕜 E F) in
/-- **Canonical continuous linear extension `E'_β ⊗̂_π F → L_β(E, F)`** of
`LocallyConvex.projectiveTensorToCLM` when `E →L[𝕜] F` is complete. -/
noncomputable def completedProjectiveTensorToCLM :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F) :=
  (projectiveTensorToCLM 𝕜 E F).fromCompletion

/-- On algebraic projective tensors, `completedProjectiveTensorToCLM` agrees with
`projectiveTensorToCLM`. -/
@[simp, grind =]
theorem completedProjectiveTensorToCLM_coe (u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    completedProjectiveTensorToCLM 𝕜 E F u = projectiveTensorToCLM 𝕜 E F u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- On pure tensors `φ ⊗ₜ y`, `completedProjectiveTensorToCLM` produces `φ.smulRight y`. -/
@[grind =]
theorem completedProjectiveTensorToCLM_tmul (φ : StrongDual 𝕜 E) (y : F) :
    completedProjectiveTensorToCLM 𝕜 E F
        (CompletedProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  rw [CompletedProjectiveTensor.tmul_apply, completedProjectiveTensorToCLM_coe,
    projectiveTensorToCLM_tmul]

/-- Uniqueness of the continuous linear extension `E'_β ⊗̂_π F → L_β(E, F)` agreeing with
`LocallyConvex.projectiveTensorToCLM` on `E'_β ⊗_π F`. -/
theorem completedProjectiveTensorToCLM_unique
    {G : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F)}
    (hG : ∀ u : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F, G u = projectiveTensorToCLM 𝕜 E F u) :
    G = completedProjectiveTensorToCLM 𝕜 E F :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun φ y ↦ by
    simpa [CompletedProjectiveTensor.tmul_apply] using
      hG (ProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y)

end CompletedMap

/-! ### Equivalence with `TauCeti` normed projective tensor products -/

section BanachBridge

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma normSeminorm_projectiveTensor_eq (u : E ⊗[𝕜] F) :
    ((normSeminorm 𝕜 E).projectiveTensor (normSeminorm 𝕜 F)) u =
      TensorProduct.projectiveSeminorm 𝕜 E F u := by
  let f₁ : E →L[𝕜] (normSeminorm 𝕜 E).Pre :=
    (normSeminorm 𝕜 E).toPre.toLinearMap.mkContinuous 1 fun x ↦ by simp
  let f₂ : (normSeminorm 𝕜 E).Pre →L[𝕜] E :=
    (normSeminorm 𝕜 E).ofPre.toLinearMap.mkContinuous 1 fun x ↦ by
      simp [Seminorm.Pre.norm_def]
  let g₁ : F →L[𝕜] (normSeminorm 𝕜 F).Pre :=
    (normSeminorm 𝕜 F).toPre.toLinearMap.mkContinuous 1 fun y ↦ by simp
  let g₂ : (normSeminorm 𝕜 F).Pre →L[𝕜] F :=
    (normSeminorm 𝕜 F).ofPre.toLinearMap.mkContinuous 1 fun y ↦ by
      simp [Seminorm.Pre.norm_def]
  have hf₁ : ‖f₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hf₂ : ‖f₂‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hg₁ : ‖g₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hg₂ : ‖g₂‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h1 : TensorProduct.map f₁.toLinearMap g₁.toLinearMap u =
      TensorProduct.congr (normSeminorm 𝕜 E).toPre (normSeminorm 𝕜 F).toPre u := by
    induction u with
    | tmul x y => simp [f₁, g₁]
    | add a b ha hb => simp [ha, hb]
  have h2 : ∀ v : E ⊗[𝕜] F, TensorProduct.map f₂.toLinearMap g₂.toLinearMap
      (TensorProduct.congr (normSeminorm 𝕜 E).toPre (normSeminorm 𝕜 F).toPre v) = v := fun v ↦ by
    induction v with
    | tmul x y =>
      change f₂ ((normSeminorm 𝕜 E).toPre x) ⊗ₜ[𝕜] g₂ ((normSeminorm 𝕜 F).toPre y) = x ⊗ₜ[𝕜] y
      rfl
    | add a b ha hb => simp [ha, hb]
  refine le_antisymm ?_ ?_
  · rw [Seminorm.projectiveTensor_def, ← h1]
    calc TensorProduct.projectiveSeminorm 𝕜 _ _ (TensorProduct.map f₁.toLinearMap g₁.toLinearMap u)
        ≤ ‖f₁‖ * ‖g₁‖ * TensorProduct.projectiveSeminorm 𝕜 E F u :=
          TensorProduct.projectiveSeminorm_map_le f₁ g₁ u
      _ ≤ 1 * 1 * TensorProduct.projectiveSeminorm 𝕜 E F u := by gcongr
      _ = TensorProduct.projectiveSeminorm 𝕜 E F u := by ring
  · calc TensorProduct.projectiveSeminorm 𝕜 E F u
        = TensorProduct.projectiveSeminorm 𝕜 E F
            (TensorProduct.map f₂.toLinearMap g₂.toLinearMap
              (TensorProduct.congr (normSeminorm 𝕜 E).toPre (normSeminorm 𝕜 F).toPre u)) := by
            rw [h2 u]
      _ ≤ ‖f₂‖ * ‖g₂‖ * ((normSeminorm 𝕜 E).projectiveTensor (normSeminorm 𝕜 F)) u :=
          TensorProduct.projectiveSeminorm_map_le f₂ g₂ _
      _ ≤ 1 * 1 * ((normSeminorm 𝕜 E).projectiveTensor (normSeminorm 𝕜 F)) u := by gcongr
      _ = ((normSeminorm 𝕜 E).projectiveTensor (normSeminorm 𝕜 F)) u := by ring

/-- For normed spaces `E, F`, the single projective cross-seminorm of the factor norms generates
the topology on `LocallyConvex.ProjectiveTensor 𝕜 E F`. -/
theorem withSeminorms_projectiveTensor_normed :
    WithSeminorms (fun _ : Unit ↦
      ProjectiveTensor.seminorm (normSeminorm 𝕜 E) (normSeminorm 𝕜 F)) := by
  have hprod := (norm_withSeminorms 𝕜 E).projectiveTensor (norm_withSeminorms 𝕜 F)
    (fun _ ↦ ⟨(), 1, by rw [one_smul]; exact Finset.sup_le fun _ _ ↦ le_rfl⟩)
    (fun _ ↦ ⟨(), 1, by rw [one_smul]; exact Finset.sup_le fun _ _ ↦ le_rfl⟩)
  exact hprod.congr_equiv ⟨fun _ ↦ ((), ()), fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (𝕜 E F) in
/-- For normed spaces `E, F`, the locally convex projective tensor product
`LocallyConvex.ProjectiveTensor 𝕜 E F` is topologically linearly isomorphic to `TauCeti`'s normed
`TauCeti.ProjectiveTensor 𝕜 E F`. -/
noncomputable def projectiveTensorEquivTauCeti :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] TauCeti.ProjectiveTensor 𝕜 E F :=
  let e : ProjectiveTensor 𝕜 E F ≃ₗ[𝕜] TauCeti.ProjectiveTensor 𝕜 E F :=
    (ProjectiveTensor.equiv 𝕜 E F).trans (TauCeti.ProjectiveTensor.linearEquiv 𝕜 E F).symm
  have he_to : ∀ u : ProjectiveTensor 𝕜 E F, (e u).toTensorProduct = u.toTensorProduct :=
    fun u ↦ by
      simp [e, TauCeti.ProjectiveTensor.linearEquiv_symm_apply]
  have he_inv : ∀ u : TauCeti.ProjectiveTensor 𝕜 E F,
      (e.symm u).toTensorProduct = u.toTensorProduct := fun u ↦ by
      simp [e, TauCeti.ProjectiveTensor.linearEquiv_apply]
  { toLinearEquiv := e
    continuous_toFun :=
      WithSeminorms.continuous_of_isBounded (withSeminorms_projectiveTensor_normed (𝕜 := 𝕜) (E := E)
        (F := F)) (norm_withSeminorms 𝕜 (TauCeti.ProjectiveTensor 𝕜 E F)) e.toLinearMap fun _ ↦
        ⟨{()}, 1, fun u ↦ by
          change ‖e u‖ ≤ (1 : ℝ≥0) *
            (Finset.sup ({()} : Finset Unit)
              (fun _ ↦ ProjectiveTensor.seminorm (normSeminorm 𝕜 E) (normSeminorm 𝕜 F))) u
          rw [Finset.sup_singleton, NNReal.coe_one, one_mul, TauCeti.ProjectiveTensor.norm_def,
            he_to u, ProjectiveTensor.seminorm_apply]
          exact (normSeminorm_projectiveTensor_eq u.toTensorProduct).ge⟩
    continuous_invFun :=
      WithSeminorms.continuous_of_isBounded (norm_withSeminorms 𝕜 (TauCeti.ProjectiveTensor 𝕜 E F))
        (withSeminorms_projectiveTensor_normed (𝕜 := 𝕜) (E := E) (F := F))
        e.symm.toLinearMap fun _ ↦
        ⟨{()}, 1, fun u ↦ by
          change ((normSeminorm 𝕜 E).projectiveTensor (normSeminorm 𝕜 F))
              (e.symm u).toTensorProduct ≤
            (1 : ℝ≥0) * (Finset.sup ({()} : Finset Unit)
              (fun _ ↦ normSeminorm 𝕜 (TauCeti.ProjectiveTensor 𝕜 E F))) u
          rw [Finset.sup_singleton, NNReal.coe_one, one_mul, coe_normSeminorm,
            TauCeti.ProjectiveTensor.norm_def, he_inv u]
          exact (normSeminorm_projectiveTensor_eq u.toTensorProduct).le⟩ }

@[grind =]
theorem projectiveTensorEquivTauCeti_tmul (x : E) (y : F) :
    projectiveTensorEquivTauCeti 𝕜 E F (ProjectiveTensor.tmul 𝕜 E F x y) = ⟨x ⊗ₜ[𝕜] y⟩ := by
  change (TauCeti.ProjectiveTensor.linearEquiv 𝕜 E F).symm (x ⊗ₜ[𝕜] y) = ⟨x ⊗ₜ[𝕜] y⟩
  exact TauCeti.ProjectiveTensor.linearEquiv_symm_apply (x ⊗ₜ[𝕜] y)

@[simp]
theorem projectiveTensorEquivTauCeti_symm_mk (u : E ⊗[𝕜] F) :
    (projectiveTensorEquivTauCeti 𝕜 E F).symm ⟨u⟩ = ⟨u⟩ := by
  change (ProjectiveTensor.equiv 𝕜 E F).symm
    (TauCeti.ProjectiveTensor.linearEquiv 𝕜 E F ⟨u⟩) = ⟨u⟩
  rw [TauCeti.ProjectiveTensor.linearEquiv_apply]
  rfl

variable (𝕜 E F) in
/-- For normed spaces `E, F`, the completed locally convex projective tensor product
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F` is topologically linearly isomorphic to
`TauCeti.CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def completedProjectiveTensorEquivTauCeti :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] TauCeti.CompletedProjectiveTensor 𝕜 E F :=
  let e := projectiveTensorEquivTauCeti 𝕜 E F
  ContinuousLinearEquiv.equivOfInverse e.toContinuousLinearMap.completion
    e.symm.toContinuousLinearMap.completion
    (fun u ↦ by
      induction u using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (e.symm.toContinuousLinearMap.completion.continuous.comp
            e.toContinuousLinearMap.completion.continuous)
          continuous_id
      | ih a =>
        simp [ContinuousLinearMap.completion_apply_coe])
    (fun u ↦ by
      induction u using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (e.toContinuousLinearMap.completion.continuous.comp
            e.symm.toContinuousLinearMap.completion.continuous)
          continuous_id
      | ih a =>
        simp [ContinuousLinearMap.completion_apply_coe])

@[grind =]
theorem completedProjectiveTensorEquivTauCeti_tmul (x : E) (y : F) :
    completedProjectiveTensorEquivTauCeti 𝕜 E F (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.ProjectiveTensor 𝕜 E F) :
        TauCeti.CompletedProjectiveTensor 𝕜 E F) := by
  change (projectiveTensorEquivTauCeti 𝕜 E F).toContinuousLinearMap.completion
    (ProjectiveTensor.tmul 𝕜 E F x y : CompletedProjectiveTensor 𝕜 E F) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  exact congr_arg _ (projectiveTensorEquivTauCeti_tmul x y)

/-- For a normed space `E` and Banach space `F`, `LocallyConvex.completedProjectiveTensorToCLM`
factors through `TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E F` along
`completedProjectiveTensorEquivTauCeti`. -/
theorem completedProjectiveTensorToCLM_eq_tauCeti [CompleteSpace F] :
    completedProjectiveTensorToCLM 𝕜 E F =
      (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E F).comp
        (completedProjectiveTensorEquivTauCeti 𝕜 (StrongDual 𝕜 E) F).toContinuousLinearMap :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun φ y ↦ by
    rw [completedProjectiveTensorToCLM_tmul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, completedProjectiveTensorEquivTauCeti_tmul,
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul]

/-- For a normed space `E` and Banach space `F`, the range of the canonical extension
`E'_β ⊗̂_π F → L_β(E, F)` equals `TauCeti.nuclearOperators 𝕜 E F`. -/
theorem range_completedProjectiveTensorToCLM_eq_nuclearOperators [CompleteSpace F] :
    LinearMap.range (completedProjectiveTensorToCLM 𝕜 E F).toLinearMap =
      TauCeti.nuclearOperators 𝕜 E F := by
  ext T
  rw [LinearMap.mem_range, completedProjectiveTensorToCLM_eq_tauCeti, TauCeti.mem_nuclearOperators]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨completedProjectiveTensorEquivTauCeti 𝕜 (StrongDual 𝕜 E) F u, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(completedProjectiveTensorEquivTauCeti 𝕜 (StrongDual 𝕜 E) F).symm v, ?_⟩
    simp

end BanachBridge

end LocallyConvex
